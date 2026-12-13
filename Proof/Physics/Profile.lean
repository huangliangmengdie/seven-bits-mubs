module

public import Physics.Grid

/-!
# Equality in the complete-basis inequality

A four-point probability distribution with all three Walsh coefficients in
{0,±1} is uniform on either one, two or four entries. Its entropy is a
polynomial on this discrete set. This turns the equality case into a purely
algebraic condition.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_add normSq_sub normSq_neg normSq_mul normSq_nonneg I)
open Real (negMulLog)
open scoped Real
namespace Physics
open Binary Blocks Fourier Vertex Pauli

lemma quantized.neg {x : ℝ} (h : quantized x) : quantized (-x) := by
  rcases h with h|h|h <;> simp [h,quantized]

namespace Fourier

def simple (a b c d : ℝ) : Prop :=
  (a=1 ∧ b=0 ∧ c=0 ∧ d=0) ∨
  (a=0 ∧ b=1 ∧ c=0 ∧ d=0) ∨
  (a=0 ∧ b=0 ∧ c=1 ∧ d=0) ∨
  (a=0 ∧ b=0 ∧ c=0 ∧ d=1) ∨
  (a=1/2 ∧ b=1/2 ∧ c=0 ∧ d=0) ∨
  (a=1/2 ∧ b=0 ∧ c=1/2 ∧ d=0) ∨
  (a=1/2 ∧ b=0 ∧ c=0 ∧ d=1/2) ∨
  (a=0 ∧ b=1/2 ∧ c=1/2 ∧ d=0) ∨
  (a=0 ∧ b=1/2 ∧ c=0 ∧ d=1/2) ∨
  (a=0 ∧ b=0 ∧ c=1/2 ∧ d=1/2) ∨
  (a=1/4 ∧ b=1/4 ∧ c=1/4 ∧ d=1/4)

variable {a b c d x y z : ℝ}

set_option maxHeartbeats 1800000 in
theorem simple_of_quantized (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d)
    (qx : quantized x) (qy : quantized y) (qz : quantized z) : simple a b c d := by
  have A : a=(1+x+y+z)/4 := by linarith
  have B : b=(1+x-y-z)/4 := by linarith
  have C : c=(1-x+y-z)/4 := by linarith
  have D : d=(1-x-y+z)/4 := by linarith
  rw [A] at ha ⊢
  rw [B] at hb ⊢
  rw [C] at hc ⊢
  rw [D] at hd ⊢
  rcases qx with rfl|rfl|rfl <;> rcases qy with rfl|rfl|rfl <;> rcases qz with rfl|rfl|rfl
  all_goals norm_num at ha
  all_goals norm_num at hb
  all_goals norm_num at hc
  all_goals norm_num at hd
  all_goals norm_num [simple]

def discrete (x y z : ℝ) := 2-energy x y z + pairs x y z/3

set_option maxHeartbeats 1800000 in
theorem sh_discrete (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d)
    (qx : quantized x) (qy : quantized y) (qz : quantized z) :
    sh a b c d = discrete x y z := by
  have h := simple_of_quantized ha hb hc hd hn hx hy hz qx qy qz
  rw [hx,hy,hz,sh,div_eq_iff bit_pos.ne']
  rcases h with h|h|h|h|h|h|h|h|h|h|h
  all_goals
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h
    simp only [Real.negMulLog_def,log_half,log_quarter,Real.log_one,Real.log_zero,
      discrete,energy,pairs]
    ring

end Fourier

/-- All five bases at the complete, pairwise unbiased point. -/
def mub (v : State) := five (π/2) (π/2) (π/2) (π/2) (π/2) (π/2) (π/2) v

namespace Pauli

lemma mix_discrete {a b c d : ℂ} (hn : weight a b + weight c d = 1)
    (qx : quantized (weight a b - weight c d))
    (qy : quantized ((cross a b + cross c d)/2))
    (qz : quantized ((cross a b - cross c d)/2)) :
    mix a b c d = discrete (weight a b - weight c d) ((cross a b + cross c d)/2)
      ((cross a b - cross c d)/2) := by
  have e (x y : ℂ) :
      normSq (plus x y) + normSq (minus x y) = weight x y ∧
      normSq (plus x y) - normSq (minus x y) = cross x y/2 := by
    rw [norm_plus,norm_minus,weight]
    constructor
    · ring
    · linarith only [Xmean_mul x y]
  obtain ⟨p,q⟩ := e a b
  obtain ⟨r,s⟩ := e c d
  exact sh_discrete (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _)
    (by linarith) (by linarith) (by linarith) (by linarith) qx qy qz

variable {a b c d : ℂ}

lemma edge_discrete (nv : unit a b c d) (qx : quantized (mass a b - mass c d))
    (qy : quantized (sine a b+sine c d)) (qz : quantized (sine a b-sine c d)) :
    edge I a b + edge I c d = discrete (mass a b - mass c d)
      (sine a b+sine c d) (sine a b-sine c d) := by
  obtain ⟨e,f⟩ := balanced_split a b
  obtain ⟨g,k⟩ := balanced_split c d
  have h : weight (a+b) (I*(a-b)) + weight (c+d) (I*(c-d)) = 1 := by
    rw [e,g,mass,mass]
    unfold unit at nv
    linarith
  have M := mix_discrete h
  rw [e,g,f,k,show (2*sine a b+2*sine c d)/2=sine a b+sine c d by ring,
    show (2*sine a b-2*sine c d)/2=sine a b-sine c d by ring,mix_edges] at M
  exact M qx qy qz

lemma I_discrete (nv : unit a b c d) (q1 : quantized (P01 a b c d))
    (q4 : quantized (P04 a b c d)) (q5 : quantized (P05 a b c d)) :
    info (V a b c d) = discrete (P01 a b c d) (P04 a b c d) (P05 a b c d) := by
  obtain ⟨p,q⟩ := weights nv
  obtain ⟨u,v⟩ := x_conditionals a b c d
  have L (x y : ℂ) : weight x y * Xmean x y = cross x y/2 := by
    unfold weight;linarith only [Xmean_mul x y]
  rw [L,L,← add_div] at u
  rw [L,L,← sub_div] at v
  have B := mix_discrete (show weight (a+d) (b+c)+weight (a-d) (b-c)=1 by linarith)
  rw [← u,← v,p,q,show (1+xx a b c d)/2-(1-xx a b c d)/2=xx a b c d by ring] at B
  rw [I_info,B q5 q1 q4]
  change discrete (P05 a b c d) (P01 a b c d) (P04 a b c d) = _
  unfold discrete energy pairs; ring

lemma F_discrete (nv : unit a b c d) (q7 : quantized (P07 a b c d))
    (q10 : quantized (P10 a b c d)) (q13 : quantized (P13 a b c d)) :
    info (act (F (-1)) (V a b c d)) = discrete (P07 a b c d) (P10 a b c d) (P13 a b c d) := by
  have hn : weight (a+d) (b-c) + weight (-(a-d)) (b+c) = 1 ∧
      weight (a+d) (b-c) - weight (-(a-d)) (b+c) = -P10 a b c d := by
    unfold weight mass P10 cross
    rw [normSq_neg,normSq_add,normSq_sub,normSq_sub,normSq_add]
    unfold unit at nv
    exact ⟨by linarith,by ring⟩
  have hy : (cross (a+d) (b-c) + cross (-(a-d)) (b+c))/2 = -P07 a b c d ∧
      (cross (a+d) (b-c) - cross (-(a-d)) (b+c))/2 = P13 a b c d := by
    simp only [P07,P13,cross,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,
      Complex.sub_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im]
    constructor <;> ring
  have B := mix_discrete hn.1
  rw [hn.2,hy.1,hy.2] at B
  rw [F_info,neg_one_mul,neg_neg,B q10.neg q7.neg q13]
  unfold discrete energy pairs;ring

lemma half_edge (a b : ℂ) : edge (cisBar (π/2)) a b = edge I a b := by
  rcases balanced_phase halfPi_quarter with h|h
  · rw [h]
  · rw [h,edge_neg]

/-- Polynomial evaluation of the full sum on quantized states. -/
theorem mub_discrete (nv : unit a b c d) (hq : pauliQuantized a b c d) :
    mub (V a b c d) = 7 + totalPairs a b c d / 3 := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15⟩ := hq
  have E := parseval a b c d
  rw [show size a b c d = 1 from nv] at E
  have A := edge_discrete nv q12 q2 q14
  have B := edge_discrete (a:=a) (b:=c) (c:=b) (d:=d)
    (by unfold unit at *; linarith) q3 q8 q11
  have C := edge_discrete (a:=a) (b:=d) (c:=b) (d:=c)
    (by unfold unit at *; linarith) q15 q9 q6
  rw [mub,five_as_edges,f_quarter halfPi_quarter,I_discrete nv q1 q4 q5,F_discrete nv q7 q10 q13]
  simp only [half_edge]
  rw [add_comm (edge I b c),A,B,C]
  unfold totalEnergy energy at E
  simp only [discrete,totalPairs,pairs,energy,P02,P03,P06,P08,P09,P11,P12,P14,P15] at E ⊢
  linarith only [E]

/-- Exact algebraic criterion, valid on all normalized complex amplitudes. -/
theorem mub_eq_iff (nv : unit a b c d) :
    mub (V a b c d) = 7 ↔ pauliQuantized a b c d ∧ totalPairs a b c d = 0 := by
  constructor
  · intro h
    have G : Grid (π/2) := Or.inr halfPi_quarter
    have Q := grid_quantized halfPi_quarter G G G G G G nv (h.trans qFive_mub.symm)
    exact ⟨Q,by linarith only [h,mub_discrete nv Q]⟩
  · rintro ⟨Q,e⟩
    rw [mub_discrete nv Q,e]
    ring

end Pauli
end Physics
