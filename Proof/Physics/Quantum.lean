module

public import Physics.Entropy

/-!
# From a finite isometry to a signed array

The real part of the Kirkwood–Dirac array is sufficient. The quadratic
condition is Parseval's identity applied to two different real masks.
-/
@[expose] public section
noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Physics
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A change of coordinates. -/
def act (U : ι → κ → ℂ) (y : κ → ℂ) (i : ι) := ∑ j, U i j * y j

def back (U : ι → κ → ℂ) (x : ι → ℂ) (j : κ) := ∑ i, x i * conj (U i j)

def prob (x : ι → ℂ) (i : ι) := normSq (x i)

def Normalized (x : ι → ℂ) : Prop := ∑ i, prob x i = 1

def H (x : ι → ℂ) : ℝ := entropy (prob x)

/-- Orthonormal columns, in the form U* U = I. -/
def Ortho (U : ι → κ → ℂ) : Prop := ∀ y : κ → ℂ, back U (act U y) = y

variable {U : ι → κ → ℂ}

theorem Ortho.parseval (h : Ortho U) (y : κ → ℂ) :
    ∑ i, prob (act U y) i = ∑ j, prob y j := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, prob, normSq_eq_conj_mul_self]
  calc
    _ = ∑ i, ∑ j, (conj (U i j) * act U y i) * conj (y j) := by
      refine sum_congr rfl fun i _ => ?_
      rw [show conj (act U y i) = ∑ j, conj (U i j) * conj (y j) by
        simp [act, map_sum], Finset.sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, conj (y j) * back U (act U y) j := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [back, Finset.mul_sum]
      exact sum_congr rfl fun i _ => by ring
    _ = _ := by rw [h y]

theorem Ortho.normalized (h : Ortho U) {y : κ → ℂ} (hy : Normalized y) :
    Normalized (act U y) := (h.parseval y).trans hy

def kd (U : ι → κ → ℂ) (y : κ → ℂ) (i : ι) (j : κ) : ℝ :=
  (U i j * y j * conj (act U y i)).re

omit [Fintype ι] in
lemma kd_row (U : ι → κ → ℂ) (y : κ → ℂ) (i : ι) :
    ∑ j, kd U y i j = prob (act U y) i := by
  unfold kd prob
  rw [← re_sum, ← Finset.sum_mul]
  change (act U y i * conj (act U y i)).re = _
  rw [mul_conj, ofReal_re]

lemma kd_col (h : Ortho U) (y : κ → ℂ) (j : κ) :
    ∑ i, kd U y i j = prob y j := by
  unfold kd prob
  rw [← re_sum]
  have hs : (∑ i, U i j * y j * conj (act U y i)) = y j * conj (back U (act U y) j) := by
    simp only [back, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [hs, h y, mul_conj, ofReal_re]

omit [Fintype ι] in
lemma kd_bound {c : ℝ} (hu : ∀ i j, normSq (U i j) ≤ c^2) (y : κ → ℂ) (i : ι) (j : κ) :
    kd U y i j ^ 2 ≤ prob (act U y) i * prob y j * c^2 := by
  let z := U i j * y j * conj (act U y i)
  calc
    _ = z.re ^ 2 := rfl
    _ ≤ normSq z := by rw [normSq_apply]; nlinarith [sq_nonneg z.im]
    _ = prob (act U y) i * prob y j * normSq (U i j) := by
      unfold z prob
      rw [normSq_mul, normSq_mul, normSq_conj]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu i j)
      (mul_nonneg (normSq_nonneg _) (normSq_nonneg _))

private lemma mask_re (z : ℂ) (a b : ℝ) :
    ((a:ℂ) * b * z).re = a * b * z.re := by simp [mul_re, mul_im]

lemma kd_test (h : Ortho U) (y : κ → ℂ) (f : ι → ℝ) (g : κ → ℝ) :
    0 ≤ ∑ i, ∑ j, kd U y i j * (f i - g j)^2 := by
  let x := act U y
  let v := fun j => (g j : ℂ) * y j
  let w := fun i => (f i : ℂ) * x i
  have A : (∑ i, normSq (w i)) = ∑ i, ∑ j, kd U y i j * f i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, kd_row]
    unfold w x prob
    rw [normSq_mul, normSq_ofReal]
    ring
  have B : (∑ i, normSq (act U v i)) = ∑ i, ∑ j, kd U y i j * g j ^ 2 := by
    change (∑ i, prob (act U v) i) = _
    rw [h.parseval v, Finset.sum_comm (f := fun i j => kd U y i j * g j ^ 2)]
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, kd_col h]
    unfold prob v
    rw [normSq_mul, normSq_ofReal]
    ring
  have C (i : ι) : (act U v i * conj (w i)).re = ∑ j, f i * g j * kd U y i j := by
    change ((∑ j, U i j * v j) * conj (w i)).re = _
    rw [Finset.sum_mul, re_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold kd
    rw [← mask_re]
    unfold w v x
    rw [map_mul, conj_ofReal]
    congr 1
    ring
  have pos : 0 ≤ ∑ i, normSq (act U v i - w i) := sum_nonneg fun i _ => normSq_nonneg _
  rw [show (∑ i, normSq (act U v i - w i)) =
      ∑ i, ∑ j, kd U y i j * (f i - g j)^2 by
    simp only [normSq_sub, C, Finset.sum_sub_distrib, Finset.sum_add_distrib, A, B]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring] at pos
  exact pos

/-- The quantitative and equality results apply to any finite complex isometry. -/
def quantumCoupling (h : Ortho U) {c : ℝ} (hc : 0 < c)
    (hu : ∀ i j, normSq (U i j) ≤ c^2) {y : κ → ℂ} (hy : Normalized y) :
    Coupling (prob (act U y)) (prob y) c where
  R := kd U y
  pnonneg _ := normSq_nonneg _
  qnonneg _ := normSq_nonneg _
  ptotal := h.normalized hy
  qtotal := hy
  cpos := hc
  rows := kd_row U y
  cols := kd_col h y
  entries := kd_bound hu y
  test := kd_test h y

theorem quantum_remainder (h : Ortho U) {c : ℝ} (hc : 0 < c)
    (hu : ∀ i j, normSq (U i j) ≤ c^2) {y : κ → ℂ} (hy : Normalized y) :
    2 * (∑ i, ∑ j, prob (act U y) i * prob y j *
       penalty (offset (prob (act U y) i) (prob y j) c)) ≤
       H (act U y) + H y + 2*Real.log c :=
  (quantumCoupling h hc hu hy).remainder

end Physics
