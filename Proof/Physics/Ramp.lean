module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# A real-variable kernel for entropic uncertainty

A translate of a clipped straight line represents the even function `kernel`
as a squared distance. All integrals are on finite intervals.
-/
@[expose] public section
noncomputable section
open MeasureTheory Set intervalIntegral
namespace Physics

def ramp (s : ℝ) : ℝ := min 3 (max 0 s)

def kernel (s : ℝ) : ℝ := |s| - 1 + (max 0 (1 - |s| / 3)) ^ 3

def window (a b t : ℝ) : ℝ := (ramp (t - a) - ramp (t - b)) ^ 2

@[fun_prop] lemma ramp_cont : Continuous ramp := by unfold ramp; fun_prop

@[fun_prop] lemma window_cont {a b : ℝ} : Continuous (window a b) := by
  unfold window
  fun_prop

lemma ramp_low {s : ℝ} (h : s ≤ 0) : ramp s = 0 := by
  simp [ramp, max_eq_left h]

lemma ramp_high {s : ℝ} (h : 3 ≤ s) : ramp s = 3 := by
  exact min_eq_left (h.trans (le_max_right _ _))

lemma ramp_mid {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 3) : ramp s = s := by
  simp [ramp, max_eq_right h₀, min_eq_right h₁]

private lemma window_cut {a b l u : ℝ} (hab : a ≤ b) (hl : l ≤ a) (hu : b+3 ≤ u) :
    ∫ t in l..u, window a b t = ∫ t in a..(b+3), window a b t := by
  have H (x y : ℝ) : IntervalIntegrable (window a b) volume x y :=
    window_cont.intervalIntegrable _ _
  have h₁ : ∫ t in l..a, window a b t = 0 := by
    calc
      _ = ∫ _t in l..a, (0 : ℝ) := by
        apply integral_congr
        rw [uIcc_of_le hl]
        intro x hx
        simp [window, ramp_low (sub_nonpos.mpr hx.2),
          ramp_low (sub_nonpos.mpr (hx.2.trans hab))]
      _ = _ := by simp
  have h₂ : ∫ t in (b+3)..u, window a b t = 0 := by
    calc
      _ = ∫ _t in (b+3)..u, (0 : ℝ) := by
        apply integral_congr
        rw [uIcc_of_le hu]
        intro x hx
        have hx' := hx.1
        simp [window, ramp_high (show 3 ≤ x - a by linarith),
          ramp_high (show 3 ≤ x - b by linarith)]
      _ = _ := by simp
  rw [← integral_add_adjacent_intervals (H l a) (H a u), h₁,
    ← integral_add_adjacent_intervals (H a (b+3)) (H (b+3) u), h₂, zero_add, add_zero]

private lemma window_first {a b z : ℝ} (haz : a ≤ z) (hza : z ≤ a+3) (hzb : z ≤ b) :
    ∫ t in a..z, window a b t = (z-a)^3/3 := by
  calc
    _ = ∫ t in a..z, (t - a)^2 := by
      apply integral_congr
      rw [uIcc_of_le haz]
      intro x hx
      have h := hx.2
      simp [window, ramp_mid (sub_nonneg.mpr hx.1) (show x-a ≤ 3 by linarith),
        ramp_low (sub_nonpos.mpr (h.trans hzb))]
    _ = _ := by
      rw [integral_comp_sub_right (fun x : ℝ => x^2) a, integral_pow]
      norm_num

private lemma window_last {a b z : ℝ} (hzb : z ≤ b+3) (haz : a+3 ≤ z) (hbz : b ≤ z) :
    ∫ t in z..(b+3), window a b t = (b+3-z)^3/3 := by
  calc
    _ = ∫ t in z..(b+3), (b+3 - t)^2 := by
      apply integral_congr
      rw [uIcc_of_le hzb]
      intro x hx
      obtain ⟨h₁,h₂⟩ := hx
      rw [window, ramp_high (show 3 ≤ x - a by linarith),
        ramp_mid (show 0 ≤ x-b by linarith) (show x-b ≤ 3 by linarith)]
      ring
    _ = _ := by
      rw [integral_comp_sub_left (fun x : ℝ => x^2) (b+3), integral_pow]
      norm_num

private lemma window_integral_le {a b l u : ℝ} (hab : a ≤ b) (hl : l ≤ a) (hu : b+3 ≤ u) :
    ∫ t in l..u, window a b t = 9 * kernel (b-a) := by
  have H (x y : ℝ) : IntervalIntegrable (window a b) volume x y :=
    window_cont.intervalIntegrable _ _
  rw [window_cut hab hl hu, kernel, abs_of_nonneg (sub_nonneg.mpr hab)]
  rcases le_total b (a+3) with h | h
  · have mid : ∫ t in b..(a+3), window a b t = (a+3-b)*(b-a)^2 := by
      calc
        _ = ∫ _t in b..(a+3), (b-a)^2 := by
          apply integral_congr
          rw [uIcc_of_le h]
          intro x hx
          obtain ⟨h₁,h₂⟩ := hx
          rw [window, ramp_mid (show 0 ≤ x-a by linarith) (show x-a ≤ 3 by linarith),
            ramp_mid (show 0 ≤ x-b by linarith) (show x-b ≤ 3 by linarith)]
          ring
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← integral_add_adjacent_intervals (H a b) (H b (b+3)),
      ← integral_add_adjacent_intervals (H b (a+3)) (H (a+3) (b+3)),
      window_first hab h le_rfl, mid, window_last (by linarith) le_rfl h,
      max_eq_right (show 0 ≤ 1 - (b-a)/3 by linarith)]
    ring
  · have mid : ∫ t in (a+3)..b, window a b t = (b-(a+3))*9 := by
      calc
        _ = ∫ _t in (a+3)..b, (9 : ℝ) := by
          apply integral_congr
          rw [uIcc_of_le h]
          intro x hx
          obtain ⟨h₁,h₂⟩ := hx
          rw [window, ramp_high (show 3 ≤ x-a by linarith), ramp_low (sub_nonpos.mpr h₂)]
          norm_num
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← integral_add_adjacent_intervals (H a (a+3)) (H (a+3) (b+3)),
      ← integral_add_adjacent_intervals (H (a+3) b) (H b (b+3)),
      window_first (by linarith) le_rfl h, mid, window_last (by linarith) h le_rfl,
      max_eq_left (show 1 - (b-a)/3 ≤ 0 by linarith)]
    ring

theorem window_integral {a b l u : ℝ} (ha : l ≤ a) (hb : l ≤ b)
    (ha' : a+3 ≤ u) (hb' : b+3 ≤ u) :
    ∫ t in l..u, window a b t = 9 * kernel (b-a) := by
  rcases le_total a b with h | h
  · exact window_integral_le h ha hb'
  · have e : window a b = window b a := by
      funext t
      unfold window
      ring
    rw [e, window_integral_le h hb ha', kernel, kernel, abs_sub_comm a b]

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The entries of a signed array need not be positive. Testing all two-sided
    squared differences suffices for testing the integrated kernel. -/
theorem kernel_sum_nonneg (R : ι → κ → ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (hR : ∀ (f : ι → ℝ) (g : κ → ℝ), 0 ≤ ∑ i, ∑ j, R i j * (f i - g j)^2) :
    0 ≤ ∑ i, ∑ j, R i j * kernel (b j - a i) := by
  let A := ∑ i, |a i|
  let B := ∑ j, |b j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ha (i : ι) : |a i| ≤ A :=
    Finset.single_le_sum (f := fun k => |a k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hb (j : κ) : |b j| ≤ B :=
    Finset.single_le_sum (f := fun k => |b k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  let l := -(A+B)
  let u := A+B+3
  have hwin (i : ι) (j : κ) :
      ∫ t in l..u, window (a i) (b j) t = 9 * kernel (b j - a i) := by
    obtain ⟨ai,ai'⟩ := abs_le.mp (ha i)
    obtain ⟨bj,bj'⟩ := abs_le.mp (hb j)
    apply window_integral <;> simp only [l, u] <;> linarith
  have hint : 0 ≤ ∫ t in l..u, ∑ i, ∑ j, R i j * window (a i) (b j) t := by
    apply intervalIntegral.integral_nonneg (show l ≤ u by unfold l u; linarith)
    intro t _
    exact hR (fun i => ramp (t-a i)) (fun j => ramp (t-b j))
  have formula : (∫ t in l..u, ∑ i, ∑ j, R i j * window (a i) (b j) t) =
      9 * ∑ i, ∑ j, R i j * kernel (b j - a i) := by
    rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [intervalIntegral.integral_finsetSum, Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [intervalIntegral.integral_const_mul, hwin]
        ring
      · intro j _
        exact (continuous_const.mul window_cont).intervalIntegrable _ _
    · intro i _
      apply Continuous.intervalIntegrable
      exact continuous_finsetSum _ fun j _ => continuous_const.mul window_cont
  linarith

/-- A simple upper envelope which is strictly below the exponential off 0. -/
def cap (t : ℝ) : ℝ := (max 0 (1 + t / 3)) ^ 3

lemma kernel_envelope (t : ℝ) :
    0 ≤ t + 1 + kernel t ∧ t + 1 + kernel t ≤ cap t := by
  unfold kernel cap
  rcases le_total t 0 with h | h
  · rw [abs_of_nonpos h, show 1 - -t/3 = 1 + t/3 by ring]
    have hn : 0 ≤ (max 0 (1 + t/3))^3 := by positivity
    constructor <;> linarith
  · rw [abs_of_nonneg h, max_eq_right (show 0 ≤ 1 + t/3 by linarith)]
    constructor
    · have hn : 0 ≤ (max 0 (1 - t/3))^3 := by positivity
      linarith
    · rcases le_total t 3 with ht | ht
      · rw [max_eq_right (show 0 ≤ 1 - t/3 by linarith)]
        linarith [show 0 ≤ t^3 by positivity]
      · rw [max_eq_left (show 1 - t/3 ≤ 0 by linarith)]
        linarith [sq_nonneg (t - 3/2), show 0 ≤ t^3 by positivity]

lemma cap_lt_exp {t : ℝ} (h : t ≠ 0) : cap t < Real.exp t := by
  have H : max 0 (1+t/3) < Real.exp (t/3) := by
    exact max_lt (Real.exp_pos _) (by rw [add_comm]; exact Real.add_one_lt_exp (div_ne_zero h (by norm_num)))
  have H' := pow_lt_pow_left₀ H (le_max_left _ _) (by decide : (3:ℕ) ≠ 0)
  rw [← Real.exp_nat_mul, show (3:ℕ) * (t/3) = t by push_cast; ring] at H'
  exact H'

lemma cap_le_exp (t : ℝ) : cap t ≤ Real.exp t := by
  by_cases h : t = 0
  · simp [h, cap]
  exact (cap_lt_exp h).le

end Physics
