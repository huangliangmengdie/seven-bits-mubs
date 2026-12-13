module

public import Physics.Quantum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination

/-! # Equality patterns of unbiased pairs in dimension four -/

@[expose] public section
noncomputable section
open Complex Finset
open scoped ComplexConjugate

namespace Physics
abbrev Four := Fin 4
abbrev State := Four → ℂ
abbrev Mat4 := Four → Four → ℂ

/-- One bit in natural-log units. -/
def bit : ℝ := Real.log 2

theorem bit_pos : 0 < bit := Real.log_pos (by norm_num)

lemma log_half : Real.log (1/2) = - bit := by
  rw [one_div, Real.log_inv]; rfl

lemma log_quarter : Real.log (1/4) = - (2*bit) := by
  rw [one_div, Real.log_inv, show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num [bit]

/-- All occupied outcomes have weight p. -/
def Flat (x : State) (p : ℝ) : Prop := ∀ i, prob x i = 0 ∨ prob x i = p

variable {x y : State} {a b : ℝ}

lemma Normalized.sum4 (h : Normalized x) :
    prob x 0 + prob x 1 + prob x 2 + prob x 3 = 1 := by
  simpa only [Normalized, Fin.sum_univ_four] using h

lemma Normalized.exists_pos (h : Normalized x) : ∃ i, 0 < prob x i := by
  by_contra! hn
  linarith [h.sum4, hn 0, hn 1, hn 2, hn 3]

lemma Flat.value (hx : Normalized x) (h : Flat x a) : H x = -Real.log a := by
  unfold H entropy
  have e (i : Four) : prob x i * Real.log (prob x i) = prob x i * Real.log a := by
    rcases h i with hi | hi <;> rw [hi]; simp
  simp only [e, ← Finset.sum_mul, show ∑ i, prob x i = 1 from hx, one_mul]

lemma Flat.options (hx : Normalized x) (h : Flat x a) :
    a = 1 ∨ a = 1/2 ∨ a = 1/3 ∨ a = 1/4 := by
  have h0 := hx.sum4
  rcases h 0 with z0 | z0 <;> rcases h 1 with z1 | z1 <;>
    rcases h 2 with z2 | z2 <;> rcases h 3 with z3 | z3 <;>
    rw [z0,z1,z2,z3] at h0 <;> first
    | left; linarith
    | right; left; linarith
    | right; right; left; linarith
    | right; right; right; linarith

lemma Flat.zero (hx : Normalized x) (h : Flat x 1) : H x = 0 := by
  rw [h.value hx, Real.log_one, neg_zero]

lemma Flat.one (hx : Normalized x) (h : Flat x (1/2)) : H x = bit := by
  rw [h.value hx, log_half, neg_neg]

lemma Flat.two (hx : Normalized x) (h : Flat x (1/4)) : H x = 2*bit := by
  rw [h.value hx, log_quarter, neg_neg]

lemma Flat.all (hx : Normalized x) (h : Flat x (1/4)) (i : Four) :
    prob x i = 1/4 := by
  have u (j : Four) : prob x j ≤ 1/4 := by rcases h j with e|e <;> linarith
  have hh := hx.sum4
  have e0 := u 0
  have e1 := u 1
  have e2 := u 2
  have e3 := u 3
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  rcases e with rfl|rfl|rfl|rfl <;> linarith

/-- Only these three patterns are compatible with saturation. -/
def Patterns (x y : State) : Prop :=
  (Flat x 1 ∧ Flat y (1/4)) ∨ (Flat x (1/2) ∧ Flat y (1/2)) ∨ (Flat x (1/4) ∧ Flat y 1)

structure PairBound (x y : State) : Prop where
  lower : 2*bit ≤ H x + H y
  eqcase : H x + H y = 2*bit → Patterns x y

theorem PairBound.swap (h : PairBound x y) : PairBound y x where
  lower := add_comm (H x) (H y) ▸ h.lower
  eqcase e := by
    rw [add_comm] at e
    rcases h.eqcase e with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
    · exact Or.inr (Or.inr ⟨b,a⟩)
    · exact Or.inr (Or.inl ⟨b,a⟩)
    · exact Or.inl ⟨b,a⟩

theorem PairBound.of_coupling (D : Coupling (prob x) (prob y) (1/2)) :
    PairBound x y := by
  have val : -2 * Real.log (1/2) = 2*bit := by rw [log_half]; ring
  have hx : Normalized x := D.ptotal
  have hy : Normalized y := D.qtotal
  refine ⟨val ▸ D.lower, ?_⟩
  intro e
  have e' : entropy (prob x) + entropy (prob y) = -2 * Real.log (1/2) := e.trans val.symm
  obtain ⟨i,hi⟩ := hx.exists_pos
  obtain ⟨j,hj⟩ := hy.exists_pos
  have prod := D.product_at_equality e' hi hj
  have px : Flat x (prob x i) := by
    intro k
    rcases (D.pnonneg k).eq_or_lt with hk | hk
    · exact Or.inl hk.symm
    exact Or.inr (mul_right_cancel₀ hj.ne' ((D.product_at_equality e' hk hj).trans prod.symm))
  have py : Flat y (prob y j) := by
    intro k
    rcases (D.qnonneg k).eq_or_lt with hk | hk
    · exact Or.inl hk.symm
    exact Or.inr (mul_left_cancel₀ hi.ne' ((D.product_at_equality e' hi hk).trans prod.symm))
  rcases px.options hx with a|a|a|a
  · rw [a] at px prod
    exact Or.inl ⟨px, by rwa [show (1:ℝ)/4 = prob y j by linarith]⟩
  · rw [a] at px prod
    exact Or.inr (Or.inl ⟨px, by rwa [show (1:ℝ)/2 = prob y j by linarith]⟩)
  · rw [a] at prod
    rcases py.options hy with b|b|b|b <;> linarith
  · rw [a] at px prod
    exact Or.inr (Or.inr ⟨px, by rwa [show (1:ℝ) = prob y j by linarith]⟩)

structure Unbiased (U : Mat4) : Prop where
  ortho : Ortho U
  small : ∀ i j, normSq (U i j) ≤ (1/2:ℝ)^2

theorem Unbiased.pair {U : Mat4} (h : Unbiased U) (hx : Normalized x) :
    PairBound x (act U x) :=
  (PairBound.of_coupling (quantumCoupling h.ortho (by norm_num) h.small hx)).swap

/-- If both inputs have entropy at least one bit, saturation requires two fair outcomes. -/
theorem PairBound.halves (h : PairBound x y) (hx : Normalized x) (hy : Normalized y)
    (ex : H x = bit) (ey : H y = bit) : Flat x (1/2) ∧ Flat y (1/2) := by
  rcases h.eqcase (by linarith) with ⟨a,b⟩|a|⟨a,b⟩
  · linarith [a.zero hx, bit_pos]
  · exact a
  · linarith [b.zero hy, bit_pos]

end Physics
