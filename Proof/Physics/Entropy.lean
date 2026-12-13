module

public import Physics.Ramp

/-!
# A remainder in the Shannon uncertainty inequality

The proof works with a signed array having given marginals and a quadratic
positivity property. The next module obtains just such an array from amplitudes.
All entropies within this module are in nats.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace Physics

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Shannon entropy in nats. The convention `Real.log 0 = 0` implements 0 log 0 = 0. -/
def entropy (p : ι → ℝ) : ℝ := -∑ i, p i * log (p i)

/-- On nonzero entries this is log (√(xy)/c).
    Keeping the logarithms separate allows summation across empty rows or columns. -/
def offset (x y c : ℝ) : ℝ := log y / 2 - log c - (-(log x / 2))

/-- A nonnegative penalty on a logarithmic mismatch. -/
def penalty (t : ℝ) : ℝ := 1 - cap t / exp t

lemma penalty_nonneg (t : ℝ) : 0 ≤ penalty t :=
  sub_nonneg.mpr ((div_le_one (exp_pos t)).mpr (cap_le_exp t))

lemma penalty_pos {t : ℝ} (ht : t ≠ 0) : 0 < penalty t :=
  sub_pos.mpr ((div_lt_one (exp_pos t)).mpr (cap_lt_exp ht))

lemma offset_exp_sq {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    exp (offset x y c) ^ 2 = x*y / c^2 := by
  rw [sq, ← Real.exp_add, show offset x y c + offset x y c =
      log x + log y - (log c + log c) by unfold offset; ring,
    Real.exp_sub, Real.exp_add, Real.exp_add, exp_log hx, exp_log hy, exp_log hc, sq]

lemma offset_zero_imp {x y c : ℝ} (hx : 0 < x) (hy : 0 < y) (hc : 0 < c)
    (h : offset x y c = 0) : x*y = c^2 := by
  have hx' := offset_exp_sq hx hy hc
  rw [h, exp_zero, one_pow] at hx'
  exact (div_eq_iff (by positivity : (c:ℝ)^2 ≠ 0)).mp hx'.symm |>.trans (one_mul _)

/-- Pointwise part of the certificate. It also handles the axes x=0 and y=0. -/
theorem entry_bound {x y c r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 < c)
    (hr : r^2 ≤ (x*y)*c^2) :
    x * y * penalty (offset x y c) ≤
      x * y - r * (offset x y c + 1 + kernel (offset x y c)) := by
  let t := offset x y c
  have hxy := mul_nonneg hx hy
  have hdiv : r ≤ x * y / exp t := by
    apply (le_div_iff₀ (exp_pos t)).mpr
    apply le_of_sq_le_sq _ hxy
    rw [mul_pow]
    rcases eq_or_lt_of_le hxy with hz | hp
    · rw [← hz] at hr ⊢
      simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hr ⊢
      exact mul_nonpos_of_nonpos_of_nonneg hr (sq_nonneg _)
    · have hxp : 0 < x := lt_of_le_of_ne hx (by intro h; rw [← h,zero_mul] at hp; exact lt_irrefl _ hp)
      have hyp : 0 < y := lt_of_le_of_ne hy (by intro h; rw [← h,mul_zero] at hp; exact lt_irrefl _ hp)
      rw [offset_exp_sq hxp hyp hc]
      calc
        _ ≤ x * y * c^2 * (x * y / c^2) :=
          mul_le_mul_of_nonneg_right hr (by positivity)
        _ = _ := by rw [mul_assoc, mul_div_cancel₀ _ (by positivity), sq (x*y)]
  have E := kernel_envelope t
  have hmul := (mul_le_mul_of_nonneg_right hdiv E.1).trans
    (mul_le_mul_of_nonneg_left E.2 (div_nonneg hxy (exp_pos t).le))
  change x*y*(1 - cap t / exp t) ≤ x*y - r * (t+1+kernel t)
  rw [mul_sub, mul_one, ← mul_div_assoc, ← div_mul_eq_mul_div]
  exact sub_le_sub_left hmul _

/-- Testable properties of a signed array. -/
structure Coupling (p : ι → ℝ) (q : κ → ℝ) (c : ℝ) where
  R : ι → κ → ℝ
  pnonneg : ∀ i, 0 ≤ p i
  qnonneg : ∀ j, 0 ≤ q j
  ptotal : ∑ i, p i = 1
  qtotal : ∑ j, q j = 1
  cpos : 0 < c
  rows : ∀ i, ∑ j, R i j = p i
  cols : ∀ j, ∑ i, R i j = q j
  entries : ∀ i j, R i j ^ 2 ≤ p i * q j * c^2
  test : ∀ (f : ι → ℝ) (g : κ → ℝ), 0 ≤ ∑ i, ∑ j, R i j * (f i - g j)^2

namespace Coupling
variable {p : ι → ℝ} {q : κ → ℝ} {c : ℝ} (D : Coupling p q c)
include D

lemma avg_offset :
    (∑ i, ∑ j, D.R i j * offset (p i) (q j) c) =
    -(entropy p + entropy q)/2 - log c := by
  have L (f : ι → ℝ) : (∑ i, ∑ j, D.R i j * f i) = ∑ i, p i * f i := by
    simp only [← Finset.sum_mul, D.rows]
  have R (g : κ → ℝ) : (∑ i, ∑ j, D.R i j * g j) = ∑ j, q j * g j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, D.cols]
  calc
    _ = (∑ i, ∑ j, D.R i j * log (p i)) / 2 +
        (∑ i, ∑ j, D.R i j * log (q j)) / 2 -
        (∑ i, ∑ j, D.R i j * log c) := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      unfold offset
      ring
    _ = _ := by
      rw [L (fun i => log (p i)), R (fun j => log (q j)), L (fun _ => log c)]
      simp only [entropy, ← Finset.sum_mul, D.ptotal]
      ring

/-- Quantitative Maassen–Uffink inequality. -/
theorem remainder :
    2 * (∑ i, ∑ j, p i * q j * penalty (offset (p i) (q j) c)) ≤
      entropy p + entropy q + 2*log c := by
  have K : 0 ≤ ∑ i, ∑ j, D.R i j * kernel (offset (p i) (q j) c) :=
    kernel_sum_nonneg D.R (fun i => -(log (p i) / 2)) (fun j => log (q j) / 2 - log c) D.test
  have M : (∑ i, ∑ j, p i * q j) = 1 := by
    simp only [← Finset.mul_sum, D.qtotal, mul_one, D.ptotal]
  have N : (∑ i, ∑ j, D.R i j) = 1 := by simp only [D.rows, D.ptotal]
  have B : (∑ i, ∑ j, p i * q j * penalty (offset (p i) (q j) c)) ≤
      (∑ i, ∑ j, (p i * q j - D.R i j * (offset (p i) (q j) c + 1 +
          kernel (offset (p i) (q j) c)))) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      entry_bound (D.pnonneg i) (D.qnonneg j) D.cpos (D.entries i j)
  simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, M, N,
    D.avg_offset] at B
  linarith

theorem lower : -2 * log c ≤ entropy p + entropy q := by
  have W : 0 ≤ ∑ i, ∑ j, p i * q j * penalty (offset (p i) (q j) c) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (D.pnonneg i) (D.qnonneg j)) (penalty_nonneg _)
  linarith [D.remainder]

/-- At equality, the independent product of any two occupied weights is fixed. -/
theorem product_at_equality (h : entropy p + entropy q = -2 * log c)
    {i : ι} {j : κ} (hp : 0 < p i) (hq : 0 < q j) : p i * q j = c^2 := by
  apply offset_zero_imp hp hq D.cpos
  by_contra hne
  have hn (a : ι) (b : κ) : 0 ≤ p a * q b * penalty (offset (p a) (q b) c) :=
    mul_nonneg (mul_nonneg (D.pnonneg a) (D.qnonneg b)) (penalty_nonneg _)
  have hpos : 0 < ∑ a, ∑ b, p a * q b * penalty (offset (p a) (q b) c) := by
    apply Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hn a b)
    refine ⟨i, mem_univ _, Finset.sum_pos' (fun b _ => hn i b) ?_⟩
    exact ⟨j, mem_univ _, mul_pos (mul_pos hp hq) (penalty_pos hne)⟩
  linarith [D.remainder]

end Coupling
end Physics
