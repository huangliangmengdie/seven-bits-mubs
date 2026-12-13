module

public import Physics.Pauli

/-!
# The complete set of five mutually unbiased bases

The first bound includes an explicit state-dependent nonnegative term.
In this file the edge angles have been absorbed in the phases. Angles and
the value of the minimum are handled in the following modules.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_add normSq_sub normSq_neg normSq_mul normSq_nonneg I)
open Real (negMulLog)
open scoped ComplexConjugate
namespace Physics.Pauli
open Binary Blocks Fourier Vertex

def bound (x y z : ℝ) :=
  2-energy x y z + correction x y z + (slack x+slack y+slack z)/120

/-- A second remainder whose vanishing forces each Pauli bias to be 0 or ±1. -/
def totalSlack (a b c d : ℂ) :=
  (slack (P01 a b c d) + slack (P04 a b c d) + slack (P05 a b c d)) +
  (slack (P07 a b c d) + slack (P10 a b c d) + slack (P13 a b c d)) +
  (slack (P06 a b c d) + slack (P09 a b c d) + slack (P15 a b c d)) +
  (slack (P02 a b c d) + slack (P12 a b c d) + slack (P14 a b c d)) +
  (slack (P03 a b c d) + slack (P08 a b c d) + slack (P11 a b c d))

theorem totalSlack_nonneg (a b c d : ℂ) : 0 ≤ totalSlack a b c d := by
  unfold totalSlack slack
  positivity

/-- The additive contribution of one edge, including its share of the block entropy. -/
def edge (w a b : ℂ) : ℝ :=
  (negMulLog (normSq (plus (a+b) (w*(a-b)))) +
   negMulLog (normSq (minus (a+b) (w*(a-b))))) / bit

lemma edge_neg (w a b : ℂ) : edge (-w) a b = edge w a b := by
  simp only [edge,neg_mul,plus,minus,← sub_eq_add_neg,sub_neg_eq_add,add_comm]

lemma mix_edges (w v a b c d : ℂ) :
    mix (a+b) (w*(a-b)) (c+d) (v*(c-d)) = edge w a b + edge v c d := by
  unfold mix h4 edge;ring

lemma scalar_mix {a b c d : ℂ} (hn : weight a b + weight c d = 1) :
    bound (weight a b - weight c d) ((cross a b + cross c d)/2)
      ((cross a b - cross c d)/2) ≤ mix a b c d := by
  have e (x y : ℂ) :
      normSq (plus x y) + normSq (minus x y) = weight x y ∧
      normSq (plus x y) - normSq (minus x y) = cross x y/2 := by
    rw [norm_plus,norm_minus,weight]
    constructor
    · ring
    · linarith only [Xmean_mul x y]
  obtain ⟨p,q⟩ := e a b
  obtain ⟨r,s⟩ := e c d
  unfold mix h4 bound
  exact scalar_strong (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _)
    (by linarith) (by linarith) (by linarith) (by linarith)

variable {a b c d : ℂ}

lemma balanced_split (a b : ℂ) :
    weight (a+b) (I*(a-b)) = mass a b ∧ cross (a+b) (I*(a-b)) = 2*sine a b := by
  constructor
  · rw [weight,mass,mass,normSq_mul,Complex.normSq_I,normSq_add,normSq_sub];ring
  · simp only [cross,sine,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
    ring

lemma balanced_pair (nv : unit a b c d) :
    bound (mass a b - mass c d) (sine a b+sine c d) (sine a b-sine c d) ≤
      edge I a b + edge I c d := by
  obtain ⟨e,f⟩ := balanced_split a b
  obtain ⟨g,k⟩ := balanced_split c d
  have h : weight (a+b) (I*(a-b)) + weight (c+d) (I*(c-d)) = 1 := by
    rw [e,g,mass,mass]
    unfold unit at nv
    linarith
  have M := scalar_mix h
  rw [e,g,f,k,show (2*sine a b+2*sine c d)/2=sine a b+sine c d by ring,
    show (2*sine a b-2*sine c d)/2=sine a b-sine c d by ring,mix_edges] at M
  exact M

lemma row_I (nv : unit a b c d) :
    bound (P01 a b c d) (P04 a b c d) (P05 a b c d) ≤ info (V a b c d) := by
  obtain ⟨p,q⟩ := weights nv
  obtain ⟨u,v⟩ := x_conditionals a b c d
  have L (x y : ℂ) : weight x y * Xmean x y = cross x y/2 := by
    unfold weight;linarith only [Xmean_mul x y]
  rw [L,L,← add_div] at u
  rw [L,L,← sub_div] at v
  have B := scalar_mix (show weight (a+d) (b+c)+weight (a-d) (b-c)=1 by linarith)
  rw [← u,← v,p,q,show (1+xx a b c d)/2-(1-xx a b c d)/2=xx a b c d by ring] at B
  rw [I_info]
  change bound (x₂ a b c d) (x₁ a b c d) (xx a b c d) ≤ _
  exact le_trans (le_of_eq (by unfold bound energy correction pairs slack;ring)) B

lemma row_F (nv : unit a b c d) :
    bound (P07 a b c d) (P10 a b c d) (P13 a b c d) ≤
      info (act (F (-1)) (V a b c d)) := by
  have hn : weight (a+d) (b-c) + weight (-(a-d)) (b+c) = 1 ∧
      weight (a+d) (b-c) - weight (-(a-d)) (b+c) = -P10 a b c d := by
    unfold weight mass P10 cross
    rw [normSq_neg,normSq_add,normSq_sub,normSq_sub,normSq_add]
    unfold unit at nv
    exact ⟨by linarith,by ring⟩
  have hy : (cross (a+d) (b-c) + cross (-(a-d)) (b+c))/2 = -P07 a b c d ∧
      (cross (a+d) (b-c) - cross (-(a-d)) (b+c))/2 = P13 a b c d := by
    simp only [P07,P13,cross,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.neg_re,
      Complex.neg_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
    constructor <;> ring
  have B := scalar_mix hn.1
  rw [hn.2,hy.1,hy.2] at B
  rw [F_info,neg_one_mul,neg_neg]
  exact le_trans (le_of_eq (by unfold bound energy correction pairs slack;ring)) B

lemma row_H (nv : unit a b c d) :
    bound (P06 a b c d) (P09 a b c d) (P15 a b c d) ≤ edge I b c + edge I a d := by
  have B := balanced_pair (a:=a) (b:=d) (c:=b) (d:=c) (by unfold unit at *;linarith)
  rw [add_comm]
  apply le_trans _ B
  exact le_of_eq (by unfold P06 P09 P15 bound energy correction pairs slack;ring)

lemma row_J (nv : unit a b c d) :
    bound (P02 a b c d) (P12 a b c d) (P14 a b c d) ≤ edge I a b + edge I c d := by
  apply le_trans _ (balanced_pair nv)
  exact le_of_eq (by unfold P02 P12 P14 bound energy correction pairs slack;ring)

lemma row_K (nv : unit a b c d) :
    bound (P03 a b c d) (P08 a b c d) (P11 a b c d) ≤ edge I a c + edge I b d :=
  balanced_pair (a:=a) (b:=c) (c:=b) (d:=d) (by unfold unit at *;linarith)

/-- All five measurements in the vertex frame. The certificate is a genuine remainder. -/
theorem complete_strong (nv : unit a b c d) :
    7 + certificate a b c d / 2 + totalSlack a b c d / 120 ≤ info (V a b c d) + info (act (F (-1)) (V a b c d)) +
      (edge I b c + edge I a d) + (edge I a b + edge I c d) + (edge I a c + edge I b d) := by
  have P := parseval a b c d
  have E := exact_certificate a b c d
  have C := correction_eq a b c d
  rw [show size a b c d = 1 from nv] at P E
  have S : 7 + certificate a b c d / 2 = 10-totalEnergy a b c d+totalCorrection a b c d :=
    by linarith only [P,E,C]
  have L := add_le_add (add_le_add (add_le_add (add_le_add (row_I nv) (row_F nv))
    (row_H nv)) (row_J nv)) (row_K nv)
  rw [S]
  apply le_trans _ L
  exact le_of_eq (by unfold totalEnergy totalCorrection totalSlack bound;ring)

theorem complete_remainder (nv : unit a b c d) :
    7 + certificate a b c d / 2 ≤ info (V a b c d) + info (act (F (-1)) (V a b c d)) +
      (edge I b c + edge I a d) + (edge I a b + edge I c d) + (edge I a c + edge I b d) :=
  le_trans (le_add_of_nonneg_right (div_nonneg (totalSlack_nonneg a b c d) (by norm_num)))
    (complete_strong nv)

end Physics.Pauli
