module

public import Physics.Curve

/-!
# A real-determinant identity for a two-by-two table of complex amplitudes

The table is arranged by the X₂ outcome, with X₁ labelling the columns.
The curve of concurrence converts its row products to conditional entropy.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_nonneg normSq_eq_norm_sq)
open Real Set
open scoped ComplexConjugate
namespace Physics.Blocks
open Binary

def vis (a b : ℂ) : ℝ := 2 * ‖a*b‖ / mass a b
def span2 (a b c d : ℂ) : ℝ := 2*(‖a*b‖ + ‖c*d‖)

theorem determinant_identity (a b c d : ℂ) :
    (cross a b + cross c d)^2 + (cross a d - cross b c)^2 - (cross a d + cross b c)^2 =
    4 * (normSq (a*b - c*d) - ((a * conj b).im - (c * conj d).im)^2) := by
  simp only [cross,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,
    Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

theorem determinant_bound (a b c d : ℂ) :
    (cross a b + cross c d)^2 + (cross a d - cross b c)^2 ≤
    (cross a d + cross b c)^2 + span2 a b c d ^ 2 := by
  have H := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (a*b) (c*d)) 2
  have E := determinant_identity a b c d
  rw [normSq_eq_norm_sq] at E
  unfold span2
  linarith only [H,E,sq_nonneg ((a * conj b).im - (c * conj d).im)]

lemma double_product (a b : ℂ) :
    (2 * ‖a*b‖)^2 + diff a b ^ 2 = mass a b ^ 2 := by
  unfold diff mass
  rw [mul_pow,← normSq_eq_norm_sq,Complex.normSq_mul]
  ring

lemma vis_mem (a b : ℂ) : vis a b ∈ Icc (0:ℝ) 1 := by
  have h := mass_nonneg a b
  by_cases hz : mass a b = 0
  · simp [vis,hz]
  have ht := lt_of_le_of_ne h (Ne.symm hz)
  refine ⟨by unfold vis;positivity,(div_le_one ht).mpr ?_⟩
  apply le_of_sq_le_sq _ h
  linarith only [double_product a b,sq_nonneg (diff a b)]

lemma vis_mul (a b : ℂ) : mass a b * vis a b = 2 * ‖a*b‖ := by
  by_cases hz : mass a b = 0
  · have H := double_product a b
    rw [hz] at H
    rw [hz,zero_mul]
    nlinarith only [H,sq_nonneg (diff a b)]
  exact mul_div_cancel₀ _ hz

lemma vis_cost (a b : ℂ) :
    mass a b * curve (vis a b) = mass a b * h (Zmean a b) := by
  by_cases hz : mass a b = 0
  · rw [hz,zero_mul,zero_mul]
  have E : vis a b ^ 2 + Zmean a b ^ 2 = 1 := by
    rw [vis,Zmean,div_pow,div_pow,← add_div,double_product,div_self (pow_ne_zero _ hz)]
  rw [curve_formula,show 1 - vis a b ^ 2 = Zmean a b ^ 2 by linarith,
    phi_sq,defect,sub_sub_cancel]

lemma weighted_vis (a b c d : ℂ) :
    mass a b * vis a b + mass c d * vis c d = span2 a b c d := by
  rw [vis_mul,vis_mul,span2]; ring

variable {a b c d : ℂ}

lemma span2_mem (hs : mass a b + mass c d = 1) : span2 a b c d ∈ Icc (0:ℝ) 1 := by
  rw [← weighted_vis]
  exact curve_convex.1 (vis_mem a b) (vis_mem c d)
    (mass_nonneg a b) (mass_nonneg c d) hs

lemma cond_curve (hs : mass a b + mass c d = 1) :
    curve (span2 a b c d) ≤ mass a b * h (Zmean a b) + mass c d * h (Zmean c d) := by
  rw [← weighted_vis,← vis_cost,← vis_cost]
  exact curve_convex.2 (vis_mem a b) (vis_mem c d)
    (mass_nonneg a b) (mass_nonneg c d) hs

lemma pair_row (a b : ℂ) :
    negMulLog (normSq a) + negMulLog (normSq b) =
    negMulLog (mass a b) + mass a b * binEntropy ((1+Zmean a b)/2) := by
  have H := Zmean_mul a b
  have e : normSq a = mass a b * ((1+Zmean a b)/2) := by
    unfold mass diff at *; linarith only [H]
  have e' : normSq b = mass a b * (1-(1+Zmean a b)/2) := by
    unfold mass diff at *; linarith only [H]
  rw [e,e',chain_pair]

lemma row_chain (hs : mass a b + mass c d = 1) :
    h4 a b c d = h (mass a b - mass c d) +
      mass a b * h (Zmean a b) + mass c d * h (Zmean c d) := by
  unfold h4 h
  rw [add_assoc (_ + _),pair_row,pair_row,
    show (1+(mass a b-mass c d))/2 = mass a b by linarith,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub (mass a b),
    show 1-mass a b = mass c d by linarith]
  ring

theorem row_bound {z e f : ℝ} (hs : mass a b + mass c d = 1)
    (hz : z^2 ≤ 1) (he : e^2 ≤ 1) (hf : f^2 ≤ 1)
    (hdet : z^2 + f^2 ≤ e^2 + span2 a b c d ^ 2) :
    1 + h (mass a b - mass c d) + h e ≤ h4 a b c d + h z + h f := by
  obtain ⟨hm,hm'⟩ := span2_mem hs
  have h2 := pow_le_one₀ hm hm' (n:=2)
  have M := phi_three (sq_nonneg z) (sq_nonneg f) (sub_nonneg.mpr h2)
    (sq_nonneg e) hz hf (sub_le_self _ (sq_nonneg _)) he (by linarith only [hdet])
  have A := cond_curve hs
  rw [curve_formula] at A
  rw [phi_sq,phi_sq,phi_sq,defect,defect,defect] at M
  rw [row_chain hs]
  linarith only [A,M]

end Physics.Blocks
