module

public import Physics.Blocks

/-!
# Exact changes of basis in the real vertex frame

The amplitudes a,b,c,d label the vertices A,B,C,D (in this order).
The letter B used for a matrix always denotes the paper's H basis.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_mul normSq_add normSq_sub normSq_nonneg normSq_neg)
open scoped ComplexConjugate
namespace Physics.Vertex
open Physics.Binary Physics.Blocks

/-- Column expansion in the real vertex basis of §2.3, equation (18). -/
def V (a b c d : ℂ) : State :=
  ![plus (a+d) (b+c), -minus (a+d) (b+c), -plus (a-d) (b-c), -minus (a-d) (b-c)]

def unit (a b c d : ℂ) : Prop := normSq a + normSq b + normSq c + normSq d = 1

def z₁ (a b c d : ℂ) := mass a b - mass c d
def z₂ (a b c d : ℂ) := mass a c - mass b d
def zz (a b c d : ℂ) := mass a d - mass b c
def x₁ (a b c d : ℂ) := cross a c + cross b d
def x₂ (a b c d : ℂ) := cross a b + cross c d
def xx (a b c d : ℂ) := cross a d + cross b c
def parity (a b c d : ℂ) := cross a d - cross b c

variable {a b c d X Y Z R S : ℂ}

/-- The vertex frame covers every normalized complex state, including zero coordinates. -/
lemma normalized_iff : Normalized (V a b c d) ↔ unit a b c d := by
  have E (x y : ℂ) : normSq (plus x y) + normSq (minus x y) = mass x y/2 := by
    rw [norm_plus,norm_minus,weight]; ring
  simp only [Normalized,Fin.sum_univ_four,V,prob,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,normSq_neg]
  rw [add_assoc (_ + _),E,E,unit]
  unfold mass
  rw [normSq_add,normSq_add,normSq_sub,normSq_sub]
  constructor <;> intro h <;> linarith

theorem represent {v : State} (hv : Normalized v) :
    ∃ a b c d, v = V a b c d ∧ unit a b c d := by
  let a := (v 0 - v 1 - v 2 - v 3)/2
  let b := (v 0 + v 1 - v 2 + v 3)/2
  let c := (v 0 + v 1 + v 2 - v 3)/2
  let d := (v 0 - v 1 + v 2 + v 3)/2
  have e : v = V a b c d := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [V,a,b,c,d,plus,minus] <;> ring
  exact ⟨a,b,c,d,e,normalized_iff.mp (e ▸ hv)⟩

theorem I_info (a b c d : ℂ) :
    info (V a b c d) = mix (a+d) (b+c) (a-d) (b-c) := by
  rw [V,h4_vec,h4_neg,mix]

lemma mix_comm_tail (a b c d : ℂ) : mix a b c d = mix a b d c := by
  unfold mix
  rw [show plus c d = plus d c by unfold plus;ring,
    show minus c d = -minus d c by unfold minus;ring]
  simp [h4]

theorem F_info (X a b c d : ℂ) :
    info (act (F X) (V a b c d)) = mix (a+d) (-(X*(b-c))) (-(a-d)) (b+c) := by
  have e : act (F X) (V a b c d) =
      ![plus (b+c) (-(a-d)), minus (b+c) (-(a-d)),
        plus (a+d) (-(X*(b-c))), minus (a+d) (-(X*(b-c)))] := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [V,action_F,plus,minus] <;> ring
  rw [e,h4_vec,h4_swap,mix_comm_tail,mix]

theorem J_info (R S a b c d : ℂ) :
    info (act (J R S) (V a b c d)) = mix (a+b) (-(R*(a-b))) (c+d) (S*(c-d)) := by
  have e : act (J R S) (V a b c d) =
      ![plus (a+b) (-(R*(a-b))), minus (a+b) (-(R*(a-b))),
        plus (c+d) (S*(c-d)), minus (c+d) (S*(c-d))] := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [V,action_J,plus,minus] <;> ring
  rw [e,h4_vec,mix]

theorem K_info (R S a b c d : ℂ) :
    info (act (K R S) (V a b c d)) = mix (a+c) (-(R*(a-c))) (b+d) (S*(b-d)) := by
  have e : act (K R S) (V a b c d) =
      ![plus (a+c) (-(R*(a-c))), minus (a+c) (-(R*(a-c))),
        plus (b+d) (S*(b-d)), minus (b+d) (S*(b-d))] := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [V,K,act,Fin.sum_univ_four,plus,minus] <;> ring
  rw [e,h4_vec,mix]

theorem B_info (Y Z a b c d : ℂ) :
    info (act (B Y Z) (V a b c d)) = mix (b+c) (-(Y*(b-c))) (a+d) (-(Z*(a-d))) := by
  have e : act (B Y Z) (V a b c d) =
      ![plus (b+c) (-(Y*(b-c))), minus (b+c) (-(Y*(b-c))),
        plus (a+d) (-(Z*(a-d))), minus (a+d) (-(Z*(a-d)))] := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [V,action_B,plus,minus] <;> ring
  rw [e,h4_vec,mix]

/-- An edge measurement, with an arbitrary phase on each of the two edges. -/
theorem edge_estimate (hr : Phase R) (hs : Phase S) (nv : unit a b c d) :
    h (z₁ a b c d) + quart (x₂ a b c d) ≤
      mix (a+b) (R*(a-b)) (c+d) (S*(c-d)) := by
  have E (w x y : ℂ) (hw : Phase w) :
      weight (x+y) (w*(x-y)) = mass x y ∧ diff (x+y) (w*(x-y)) = 2*cross x y := by
    unfold weight mass diff cross
    rw [normSq_mul,show normSq w = 1 from hw,normSq_add,normSq_sub]
    constructor <;> ring
  obtain ⟨m1,d1⟩ := E R a b hr
  obtain ⟨m2,d2⟩ := E S c d hs
  have n : weight (a+b) (R*(a-b)) + weight (c+d) (S*(c-d)) = 1 := by
    rw [m1,m2,mass,mass]
    unfold unit at nv
    linarith only [nv]
  have L := mix_quart n
  rw [m1,m2,d1,d2,show (2*cross a b+2*cross c d)/2 = x₂ a b c d by unfold x₂;ring] at L
  exact L

theorem J_lower (hr : Phase R) (hs : Phase S) (nv : unit a b c d) :
    h (z₁ a b c d) + quart (x₂ a b c d) ≤ info (act (J R S) (V a b c d)) := by
  rw [J_info,← neg_mul]
  exact edge_estimate hr.neg hs nv

theorem K_lower (hr : Phase R) (hs : Phase S) (nv : unit a b c d) :
    h (z₂ a b c d) + quart (x₁ a b c d) ≤ info (act (K R S) (V a b c d)) := by
  rw [K_info,← neg_mul]
  exact edge_estimate hr.neg hs (a:=a) (b:=c) (c:=b) (d:=d)
    (by unfold unit at *; linarith only [nv])

theorem F_lower (hx : Phase X) (nv : unit a b c d) :
    1 + h (parity a b c d) - h (zz a b c d) ≤ info (act (F X) (V a b c d)) := by
  rw [F_info]
  have eqs :
      weight (a+d) (-(X*(b-c))) + weight (-(a-d)) (b+c) = 1 ∧
      weight (a+d) (-(X*(b-c))) - weight (-(a-d)) (b+c) = parity a b c d ∧
      (diff (a+d) (-(X*(b-c))) + diff (-(a-d)) (b+c))/2 = zz a b c d := by
    unfold weight diff zz mass parity cross
    simp only [normSq_neg,normSq_mul,show normSq X = 1 from hx,one_mul,normSq_add,normSq_sub]
    unfold unit at nv
    exact ⟨by linarith only [nv],by ring,by ring⟩
  exact (eqs.2.1 ▸ eqs.2.2 ▸ mix_lower eqs.1)

end Physics.Vertex
