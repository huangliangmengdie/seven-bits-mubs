module

public import Physics.BinarySeries

/-!
# Inequalities used in the four-measurement argument

A pair of scalar weights can be moved outwards. A signed difference of
powers also admits a useful scaled comparison. No entropy inequalities are
assumed here: all assertions follow from the series in BinarySeries.
-/
@[expose] public section
noncomputable section
open Real Set
namespace Physics.Binary

lemma abs_of_square {x : ℝ} (hx : x^2 ≤ 1) : |x| ≤ 1 :=
  le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact hx) zero_le_one

lemma square_of_abs {x : ℝ} (hx : |x| ≤ 1) : x^2 ≤ 1 := by
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) hx

lemma phi_zero : phi 0 = 0 := by rw [phi,sqrt_zero,defect_zero]

lemma phi_one : phi 1 = 1 := by rw [phi,sqrt_one,defect_one]

lemma phi_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) :
    phi s ≤ phi t := by
  refine hasSum_le ?_ (phi_series hs (hst.trans ht)) (phi_series (hs.trans hst) ht)
  exact fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs hst _) (wpos n).le

lemma phi_le {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : phi s ≤ s := by
  have L : phi s ≤ 1 * s := by
    refine hasSum_le ?_ (phi_series hs hs') (w_sum.mul_right s)
    intro n
    apply mul_le_mul_of_nonneg_left _ (wpos n).le
    rw [pow_succ]
    exact mul_le_of_le_one_left hs (pow_le_one₀ hs hs')
  simpa using L

lemma defect_le {x : ℝ} (hx : x^2 ≤ 1) : defect x ≤ x^2 :=
  (phi_sq x) ▸ phi_le (sq_nonneg x) hx

lemma phi_lower {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : w 0 * s ≤ phi s := by
  have hn := (phi_series hs hs').summable
  have hh := hn.sum_le_tsum {0} (fun n _ => mul_nonneg (wpos n).le (pow_nonneg hs _))
  rw [(phi_series hs hs').tsum_eq] at hh
  simpa using hh

/-- Concentrating a pair of masses increases every positive integral power. -/
private lemma pow_major_aux {x y M t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 ≤ t) (hxy : y ≤ x) (hM : x ≤ M) (hs : x+y ≤ M+t) (n : ℕ) :
    x^n + y^n ≤ M^n + t^n := by
  have hmp := hx.trans hM
  by_cases h : y ≤ t
  · exact add_le_add (pow_le_pow_left₀ hx hM _) (pow_le_pow_left₀ hy h _)
  have hty := le_of_not_ge h
  have htM := hty.trans (hxy.trans hM)
  induction n with
  | zero => simp
  | succ n ih =>
    have A := mul_le_mul_of_nonneg_right ih hy
    have B := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hM n) (sub_nonneg.mpr hxy)
    have C := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htM n) (sub_nonneg.mpr hty)
    have D := mul_le_mul_of_nonneg_right hs (pow_nonneg hmp n)
    simp only [pow_succ]
    linarith only [A,B,C,D]

lemma pow_major {x y M t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hM : x ≤ M) (hM' : y ≤ M) (hs : x+y ≤ M+t) (n : ℕ) :
    x^n + y^n ≤ M^n + t^n := by
  rcases le_total y x with h|h
  · exact pow_major_aux hx hy ht h hM hs n
  · rw [add_comm]
    exact pow_major_aux hy hx ht h hM' (by linarith) n

lemma phi_major {x y M t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hM : x ≤ M) (hM' : y ≤ M) (hs : x+y ≤ M+t) (hm : M ≤ 1) (ht' : t ≤ 1) :
    phi x + phi y ≤ phi M + phi t := by
  refine hasSum_le ?_ ((phi_series hx (hM.trans hm)).add (phi_series hy (hM'.trans hm)))
    ((phi_series (hx.trans hM) hm).add (phi_series ht ht'))
  intro n
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (pow_major hx hy ht hM hM' hs _) (wpos n).le

lemma phi_super {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hs : x + y ≤ z) (hz : z ≤ 1) :
    phi x + phi y ≤ phi z := by
  simpa only [phi_zero,add_zero] using phi_major hx hy (le_refl 0)
    (show x ≤ z by linarith) (by linarith) (by linarith) hz zero_le_one

/-- If a pair has smaller sum and proportionally smaller separation, so do
    its powers. This is also a way of avoiding a binomial-coefficient sum. -/
lemma pow_gap {x y M t r : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hxy : y ≤ x) (htM : t ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : x+y ≤ M+t) (hd : x-y = r * (M-t)) (n : ℕ) :
    x^n - y^n ≤ r * (M^n - t^n) := by
  have hx := hy.trans hxy
  have hm := ht.trans htM
  have hM : x ≤ M := by nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr htM) hr']
  induction n with
  | zero => simp
  | succ n ih =>
    have A := mul_le_mul_of_nonneg_left ih (add_nonneg hx hy)
    have B := mul_le_mul_of_nonneg_right hs
      (mul_nonneg hr (sub_nonneg.mpr (pow_le_pow_left₀ ht htM n)))
    have C := mul_le_mul_of_nonneg_left (pow_major hx hy ht hM (hxy.trans hM) hs n)
      (sub_nonneg.mpr hxy)
    have D := congrArg (fun z => z * (M^n + t^n)) hd
    simp only [pow_succ]
    linarith only [A,B,C,D]

lemma phi_gap {x y M t r : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hxy : y ≤ x) (htM : t ≤ M) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : x+y ≤ M+t) (hd : x-y = r * (M-t)) (hm : M ≤ 1) :
    phi x - phi y ≤ r * (phi M - phi t) := by
  have hM : x ≤ M := by nlinarith [mul_le_of_le_one_left (sub_nonneg.mpr htM) hr']
  refine hasSum_le ?_ ((phi_series (hy.trans hxy) (hM.trans hm)).sub
    (phi_series hy (hxy.trans (hM.trans hm))))
    (((phi_series (ht.trans htM) hm).sub (phi_series ht (htM.trans hm))).mul_left r)
  intro n
  rw [← mul_sub, ← mul_sub, mul_left_comm r]
  exact mul_le_mul_of_nonneg_left (pow_gap hy ht hxy htM hr hr' hs hd _) (wpos n).le

/-- A contraction estimate that retains the first coefficient exactly. -/
theorem phi_scale {m r : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    phi (m*(1-r)) ≤ (1-r)*phi m - r*(1-r)*(phi m - w 0*m) := by
  have hu : 0 ≤ 1-r := by linarith
  have hu' : 1-r ≤ 1 := by linarith
  have p := (hasSum_nat_add_iff' 1).mpr
    (phi_series (mul_nonneg hm hu) ((mul_le_of_le_one_right hm hu').trans hm'))
  have q := (hasSum_nat_add_iff' 1).mpr (phi_series hm hm')
  have e : phi (m*(1-r)) - w 0 * (m*(1-r)) ≤ (phi m - w 0 * m) * (1-r)^2 := by
    simpa only [Finset.sum_range_one,zero_add,pow_one] using
      (hasSum_le (fun n => by
        rw [mul_pow, ← mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hu hu' (by omega)) (mul_nonneg (wpos _).le (pow_nonneg hm _)))
        p (q.mul_right ((1-r)^2)))
  linarith only [e]

/-- Cubic polynomial majorant from the first two weights. -/
theorem phi_cubic {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    phi m ≤ w 0*m + w 1*m^2 + (1-w 0-w 1)*m^3 := by
  have p := (hasSum_nat_add_iff' 2).mpr (phi_series hm hm')
  have q := (hasSum_nat_add_iff' 2).mpr w_sum
  have e : phi m - (w 0*m + w 1*m^2) ≤ (1 - (w 0+w 1))*m^3 := by
    have aux : (phi m - ∑ i ∈ Finset.range 2, w i * m^(i+1)) ≤
        (1 - ∑ i ∈ Finset.range 2, w i) * m^3 := by
      refine hasSum_le ?_ p (q.mul_right _)
      intro n
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm hm' (by omega)) (wpos _).le
    simpa [Finset.sum_range_succ] using aux
  linarith only [e]

end Physics.Binary
