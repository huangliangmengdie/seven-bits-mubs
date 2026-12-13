module

public import Physics.Grid

/-!
# Entropy concentration and resolution of a single edge

A large outcome of an edge measurement forces both concentration on the
edge and a bound involving the mass at either end. The latter estimate
is the elementary two-component version of a projector norm inequality.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_add normSq_sub normSq_div normSq_ofNat normSq_nonneg
  normSq_eq_norm_sq)
open Real
open scoped ComplexConjugate
namespace Physics.Stability
open Binary Blocks Fourier Vertex Pauli

section Entropy
variable {x a b c d : ℝ}

private lemma term {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) :
    -p*Real.log q ≤ negMulLog p := by
  rcases hp.eq_or_lt with e|e
  · simp [← e]
  rw [negMulLog_def]
  exact mul_le_mul_of_nonpos_left (Real.log_le_log e h) (neg_nonpos.mpr hp)

lemma h_antitone {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : h t ≤ h s := by
  have E := phi_mono (sq_nonneg s) (pow_le_pow_left₀ hs hst 2)
    (pow_le_one₀ (hs.trans hst) ht)
  rw [phi_sq,phi_sq,defect,defect] at E
  linarith

private lemma if_heavy (hx : x ≤ 1) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hl : 1/2 ≤ a) (hu : a ≤ (1+x)/2) : h x ≤ sh a b c d := by
  apply (h_antitone (show 0 ≤ 2*a-1 by linarith) (by linarith) hx).trans
  rw [h,show (1+(2*a-1))/2=a by ring,binEntropy_eq_negMulLog_add_negMulLog_one_sub,sh]
  refine div_le_div_of_nonneg_right ?_ bit_pos.le
  have H : negMulLog (1-a) = -b*Real.log (1-a)-c*Real.log (1-a)-d*Real.log (1-a) := by
    simp only [negMulLog_def]
    linarith only [congrArg (fun t => t * Real.log (1-a)) hn]
  rw [H]
  linarith only [term hb (show b ≤ 1-a by linarith),term hc (show c ≤ 1-a by linarith),
    term hd (show d ≤ 1-a by linarith)]

/-- An entropy below h(x) forces an atom larger than (1+x)/2. -/
theorem peak (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hsh : sh a b c d < h x) :
    (1+x)/2 < a ∨ (1+x)/2 < b ∨ (1+x)/2 < c ∨ (1+x)/2 < d := by
  by_contra! H
  apply (not_le.mpr hsh)
  by_cases A : 1/2 ≤ a
  · exact if_heavy hx' hb hc hd hn A H.1
  by_cases B : 1/2 ≤ b
  · rw [show sh a b c d = sh b a c d by unfold sh;ring]
    exact if_heavy hx' ha hc hd (by linarith) B H.2.1
  by_cases C : 1/2 ≤ c
  · rw [show sh a b c d = sh c a b d by unfold sh;ring]
    exact if_heavy hx' ha hb hd (by linarith) C H.2.2.1
  by_cases D : 1/2 ≤ d
  · rw [show sh a b c d = sh d a b c by unfold sh;ring]
    exact if_heavy hx' ha hb hc (by linarith) D H.2.2.2
  apply (h_between (pow_le_one₀ hx hx' (n:=2))).2.trans
  rw [sh,le_div_iff₀ bit_pos]
  have W (r : ℝ) (hr : 0 ≤ r) (hr' : ¬ 1/2 ≤ r) : r * bit ≤ negMulLog r := by
    have E := term hr (le_of_not_ge hr')
    rw [log_half] at E
    linarith only [E]
  linarith only [W a ha A,W b hb B,W c hc C,W d hd D,congrArg (fun t => t*bit) hn]

end Entropy

def overlap (t : ℝ) := √((1+|Real.cos t|)/2)

lemma overlap_bounds (t : ℝ) : 1/2 ≤ overlap t ∧ overlap t ≤ 1 := by
  have h : 0 ≤ (1+|Real.cos t|)/2 := by positivity
  constructor
  · unfold overlap
    exact le_of_sq_le_sq (by rw [sq_sqrt h];linarith [abs_nonneg (Real.cos t)]) (sqrt_nonneg _)
  · exact sqrt_le_one.mpr (by linarith [abs_cos_le_one t])

lemma overlap_sq (t : ℝ) : overlap t ^ 2 = (1+|Real.cos t|)/2 := sq_sqrt (by positivity)

private lemma real_projector {A B c v : ℝ} (hc : 0 ≤ c)
    (hn : c^2+v^2=1) :
    (c*A+v*B)^2 ≤ c*(A^2+B^2)+B^2 := by
  have ht : c ≤ 1 := le_of_sq_le_sq (by linarith [sq_nonneg v]) zero_le_one
  have L : 2*v*A*B ≤ (1-c)*A^2 + (1+c)*B^2 := by
    apply le_of_sq_le_sq _ (add_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _)))
    linarith only [sq_nonneg ((1-c)*A^2-(1+c)*B^2),
      congrArg (fun t => t*A^2*B^2) hn]
  linarith only [mul_le_mul_of_nonneg_left L hc,congrArg (fun t => t*B^2) hn]

lemma projector {a b u v : ℂ} (hn : normSq u+normSq v=1) (hm : mass a b ≤ 1) :
    normSq (u*a+v*b) ≤ ‖u‖ + normSq b := by
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq]
  have L := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u*a) (v*b)) 2
  rw [norm_mul,norm_mul] at L
  rw [normSq_eq_norm_sq,normSq_eq_norm_sq] at hn
  rw [mass,normSq_eq_norm_sq,normSq_eq_norm_sq] at hm
  have T := real_projector (A:=‖a‖) (B:=‖b‖) (norm_nonneg u) hn
  linarith only [L,T,mul_le_mul_of_nonneg_left hm (norm_nonneg u)]

lemma projector_coeff {w : ℂ} (hw : Phase w) :
    normSq (plus 1 w) = (1+w.re)/2 ∧ normSq (minus 1 w) = (1-w.re)/2 := by
  unfold plus minus
  rw [normSq_div,normSq_div,normSq_ofNat,normSq_add,normSq_sub,map_one,
    show normSq w=1 from hw,one_mul,Complex.conj_re]
  constructor <;> ring

def first (w a b : ℂ) := plus (a+b) (w*(a-b))
def second (w a b : ℂ) := minus (a+b) (w*(a-b))

lemma first_mass {w : ℂ} (hw : Phase w) (a b : ℂ) :
    normSq (first w a b) + normSq (second w a b) = mass a b := by
  rw [first,second,norm_plus,norm_minus]
  have E : weight (a+b) (w*(a-b)) = mass a b := by
    rw [weight,mass,mass,Complex.normSq_mul,show normSq w=1 from hw,normSq_add,normSq_sub]; ring
  rw [E]; ring

lemma first_bound {w a b : ℂ} {t : ℝ} (hw : Phase w) (ht : |w.re| ≤ |Real.cos t|)
    (hm : mass a b ≤ 1) :
    normSq (first w a b) ≤ overlap t + normSq a ∧
    normSq (first w a b) ≤ overlap t + normSq b := by
  obtain ⟨p,q⟩ := projector_coeff hw
  have A : ‖plus 1 w‖ ≤ overlap t := by
    apply le_of_sq_le_sq _ (le_trans (by norm_num) (overlap_bounds t).1)
    rw [←normSq_eq_norm_sq,p,overlap_sq]
    linarith only [ht,le_abs_self w.re]
  have B : ‖minus 1 w‖ ≤ overlap t := by
    apply le_of_sq_le_sq _ (le_trans (by norm_num) (overlap_bounds t).1)
    rw [←normSq_eq_norm_sq,q,overlap_sq]
    linarith only [ht,neg_le_abs w.re]
  have e : first w a b = plus 1 w * a + minus 1 w * b := by unfold first plus minus;ring
  rw [e]
  constructor
  · rw [add_comm (plus 1 w * a)]
    have M : mass b a ≤ 1 := by unfold mass at *;linarith only [hm]
    exact (projector (by rw [q,p];ring) M).trans (by linarith only [B])
  · exact (projector (by rw [p,q];ring) hm).trans (by linarith only [A])

end Physics.Stability
