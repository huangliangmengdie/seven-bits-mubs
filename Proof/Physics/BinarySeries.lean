module

public import Physics.Angles
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Tactic.FieldSimp

/-!
# Binary entropy as a series with positive coefficients

The endpoints are included. This matters both for states with vanishing
probabilities and for the comparison of coefficients used later.
-/
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Physics.Binary

/-- Entropy in bits of a ±1 variable of mean x. -/
def h (x : ℝ) : ℝ := binEntropy ((1+x)/2) / bit

def defect (x : ℝ) : ℝ := 1 - h x

def phi (s : ℝ) : ℝ := defect (√s)

/-- Weight of the power x^(2n+2). -/
def w (n : ℕ) : ℝ := 1 / (bit * (2*(n:ℝ)+1) * (2*(n:ℝ)+2))

lemma wpos (n : ℕ) : 0 < w n := by
  unfold w
  have := bit_pos
  positivity

lemma w0 : w 0 ≤ 29/40 := by
  have h0 := log_two_gt_d9
  have hp := bit_pos
  unfold bit at hp
  norm_num only [w,Nat.cast_zero,bit, mul_zero,zero_add,mul_one]
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma w1 : w 1 ≤ 1/8 := by
  have h0 := log_two_gt_d9
  have hp := bit_pos
  unfold bit at hp
  norm_num only [w,Nat.cast_one,bit, mul_one]
  rw [div_le_iff₀ (by positivity)]
  linarith

lemma h_neg (x : ℝ) : h (-x) = h x := by
  rw [h,h,show (1 + -x)/2 = 1 - (1+x)/2 by ring, binEntropy_one_sub]

lemma defect_neg (x : ℝ) : defect (-x) = defect x := by simp only [defect,h_neg]

lemma phi_sq (x : ℝ) : phi (x^2) = defect x := by
  rw [phi,sqrt_sq_eq_abs]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos hx, defect_neg]

lemma defect_one : defect 1 = 1 := by
  simp [defect,h,show ((1:ℝ)+1)/2 = 1 by norm_num]

lemma defect_zero : defect 0 = 0 := by
  simp [defect,h,one_div,bit,div_self (ne_of_gt (Real.log_pos (by norm_num : (1:ℝ)<2)))]

lemma deficit_formula {x : ℝ} (hx : |x| < 1) :
    defect x = (x * (log (1+x) - log (1-x)) + log (1-x^2)) / (2*bit) := by
  obtain ⟨a,b⟩ := abs_lt.mp hx
  have l : 0 < 1+x := by linarith
  have r : 0 < 1-x := by linarith
  simp only [defect,h,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_def]
  rw [show 1-(1+x)/2 = (1-x)/2 by ring,
    log_div l.ne' (by norm_num), log_div r.ne' (by norm_num),
    show 1-x^2 = (1+x)*(1-x) by ring,log_mul l.ne' r.ne']
  rw [show log 2 = bit from rfl]
  have hb := bit_pos.ne'
  field_simp
  ring

lemma series_inside {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ => w n * (x^2)^(n+1)) (defect x) := by
  have hx2 : |x^2| < 1 := by
    rw [← sq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [abs_nonneg x]
  have A := (hasSum_log_sub_log_of_abs_lt_one hx).mul_left x
  have B := hasSum_pow_div_log_of_abs_lt_one hx2
  rw [deficit_formula hx, ← sub_neg_eq_add (x * _)]
  convert (A.sub B).div_const (2*bit) using 1
  funext n
  change w n * (x^2)^(n+1) =
    (x * (2 * (1 / (2*n + 1)) * x^(2*n+1)) - (x^2)^(n+1) / ((n:ℝ) + 1)) / (2*bit)
  rw [w,pow_succ,←pow_mul,pow_succ]
  have hb := bit_pos.ne'
  have A₁ : 0 < (2*(n:ℝ)+1) := by positivity
  have A₂ : 0 < (2*(n:ℝ)+2) := by positivity
  have A₃ : 0 < ((n:ℝ)+1) := by positivity
  field_simp
  ring

lemma w_summable : Summable w := by
  have M : Summable (fun n : ℕ => 1 / ((n:ℝ)+1)^2) := by
    simpa using (summable_nat_add_iff (f := fun n : ℕ => 1/(n:ℝ)^2) 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le (fun n => (wpos n).le) _ M
  intro n
  rw [w]
  apply one_div_le_one_div_of_le (by positivity)
  have h0 : 1/2 ≤ bit := by unfold bit; linarith [log_two_gt_d9]
  calc
    _ ≤ 1/2 * (2*(n:ℝ)+1) * (2*n+2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h0 (by positivity))
      (by positivity)

theorem w_sum : HasSum w 1 := by
  have lim : Tendsto (fun x : ℝ => ∑' n, w n * (x^2)^(n+1)) (𝓝[<] (1:ℝ)) (𝓝 (∑' n, w n)) := by
    apply tendsto_tsum_of_dominated_convergence (f := fun (x : ℝ) n => w n * (x^2)^(n+1))
      w_summable
    · intro n
      have H : Continuous (fun x : ℝ => w n * (x^2)^(n+1)) := by fun_prop
      simpa using (H.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with x hx n
      have a : 0 ≤ x := hx.1.le
      have b : x ≤ 1 := hx.2.le
      have hw := wpos n
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right hw.le (pow_le_one₀ (sq_nonneg x) (pow_le_one₀ a b))
  have hc : Continuous defect := by
    unfold defect h
    exact continuous_const.sub ((binEntropy_continuous.comp
      ((continuous_const.add continuous_id').div_const _)).div_const _)
  have lim' : Tendsto defect (𝓝[<] (1:ℝ)) (𝓝 1) := by
    simpa only [defect_one] using (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1:ℝ)))
  have hsum : (∑' n, w n) = 1 := by
    apply tendsto_nhds_unique _ lim'
    apply lim.congr'
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with x hx
    exact (series_inside (show |x| < 1 by rw [abs_of_pos hx.1]; exact hx.2)).tsum_eq
  exact hsum ▸ w_summable.hasSum

theorem series {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ => w n * (x^2)^(n+1)) (defect x) := by
  rcases hx.eq_or_lt with e|e
  · have e₂ : x^2 = 1 := by rw [← sq_abs,e,one_pow]
    have e₁ : defect x = 1 := by rw [← phi_sq,e₂,phi,sqrt_one,defect_one]
    simpa only [e₁,e₂,one_pow,mul_one] using w_sum
  · exact series_inside e

theorem phi_series {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    HasSum (fun n : ℕ => w n * s^(n+1)) (phi s) := by
  have h : |√s| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg s)]; exact sqrt_le_one.mpr hs'
  simpa only [phi,sq_sqrt hs] using series h

end Physics.Binary
