module

public import Physics.Bases

/-! # Consequences of support sizes one and two for the four-amplitude problem. -/

@[expose] public section
noncomputable section
open Complex Finset
open scoped ComplexConjugate
namespace Physics

def supp (v : State) : Finset Four := univ.filter fun i => v i ≠ 0

@[simp] lemma mem_supp {i : Four} {v : State} : i ∈ supp v ↔ v i ≠ 0 := by
  simp [supp]

variable {v : State} {A : Mat4} {a : ℝ}

lemma Flat.on_supp (h : Flat v a) {i : Four} (hi : i ∈ supp v) : prob v i = a :=
  (h i).resolve_left fun hp => mem_supp.mp hi (normSq_eq_zero.mp hp)

lemma Flat.count (hv : Normalized v) (h : Flat v a) : (#(supp v) : ℝ) * a = 1 := by
  calc
    _ = ∑ _i ∈ supp v, a := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ supp v, prob v i := sum_congr rfl fun _ hi => (h.on_supp hi).symm
    _ = ∑ i, prob v i := by
      apply sum_subset (subset_univ _)
      intro i _ hi
      simp only [mem_supp, not_not] at hi
      simp [prob, hi]
    _ = 1 := hv

lemma Flat.single (hv : Normalized v) (h : Flat v 1) : ∃ i, supp v = {i} := by
  apply card_eq_one.mp
  apply @Nat.cast_injective ℝ
  push_cast
  linarith [h.count hv]

lemma Flat.double (hv : Normalized v) (h : Flat v (1/2)) :
    ∃ i j, i ≠ j ∧ supp v = {i,j} := by
  apply card_eq_two.mp
  apply @Nat.cast_injective ℝ
  push_cast
  linarith [h.count hv]

/-- A deterministic outcome recovers the vector as a single conjugate row. -/
theorem single_row (u : Ortho A) (hv : Normalized v) (h : Flat (act A v) 1) :
    ∃ i, ∀ k, v k = act A v i * conj (A i k) := by
  obtain ⟨i,hi⟩ := h.single (u.normalized hv)
  refine ⟨i, fun k => ?_⟩
  calc
    v k = back A (act A v) k := by rw [u v]
    _ = _ := by
      unfold back
      apply Finset.sum_eq_single_of_mem i (mem_univ i)
      intro b _ hbi
      have hb : b ∉ supp (act A v) := by simp [hi,hbi]
      simp only [mem_supp, not_not] at hb
      rw [hb,zero_mul]

lemma two_term_sum {i j : Four} (hne : i ≠ j) (hs : supp v = {i,j}) (A : Mat4) (k : Four) :
    act A v k = A k i * v i + A k j * v j := by
  unfold act
  rw [← sum_subset (f := fun l => A k l * v l) (subset_univ (supp v)), hs, sum_pair hne]
  intro l _ h
  simp only [mem_supp, not_not] at h
  rw [h, mul_zero]

/-- The parallelogram identity forces equal or opposite summands.
    This lemma does not assume that the entries are real. -/
lemma two_terms {a b : ℂ} (ha : normSq a ≤ 1/8) (hb : normSq b ≤ 1/8)
    (h : normSq (a+b) = 0 ∨ normSq (a+b) = 1/2) : a^2 = b^2 := by
  rcases h with h|h
  · rw [eq_neg_of_add_eq_zero_left (normSq_eq_zero.mp h), neg_sq]
  · have hz : normSq (a-b) = 0 := by
      have e : normSq (a-b) + normSq (a+b) = 2*normSq a + 2*normSq b := by
        rw [normSq_sub, normSq_add]
        ring
      linarith [normSq_nonneg (a-b)]
    rw [sub_eq_zero.mp (normSq_eq_zero.mp hz)]

lemma square_pair {i j : Four} (hne : i ≠ j) (hs : supp v = {i,j})
    (h : Flat v (1/2)) (u : Unbiased A) (b : Flat (act A v) (1/2)) (k : Four) :
    A k i ^ 2 * v i ^ 2 = A k j ^ 2 * v j ^ 2 := by
  have ht (l : Four) (hl : l ∈ supp v) : normSq (A k l * v l) ≤ 1/8 := by
    rw [normSq_mul, show normSq (v l) = 1/2 from h.on_supp hl]
    linarith [u.small k l]
  rw [← mul_pow, ← mul_pow]
  apply two_terms (ht i (by simp [hs])) (ht j (by simp [hs]))
  rw [← two_term_sum hne hs]
  exact b k

theorem row_squares {i j : Four} (hne : i ≠ j) (hs : supp v = {i,j})
    (h : Flat v (1/2)) (e : v i ^ 2 = v j ^ 2)
    (u : Unbiased A) (b : Flat (act A v) (1/2)) (k : Four) :
    A k i ^ 2 = A k j ^ 2 := by
  have r := square_pair hne hs h u b k
  rw [e] at r
  exact mul_right_cancel₀ (pow_ne_zero _ (mem_supp.mp (show j ∈ supp v by simp [hs]))) r

end Physics
