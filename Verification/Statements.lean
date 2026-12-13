import Physics

/-!
Run from Proof with
    lake env lean ../Verification/Statements.lean

This file prints definitions and exact theorem types. The examples at the
end state the entropy minimum and counts using only the measurement maps,
ordinary PSD matrices of trace one, and the natural logarithm.
-/

open Physics Physics.Density
open scoped Real ComplexOrder

#print Physics.entropy
#print Physics.bit
#print Physics.Density.DM
#print Physics.Density.Valid
#print Physics.Density.family
#print Physics.F
#print Physics.B
#print Physics.J
#print Physics.K
#print Physics.twist
#print Physics.cisBar
#print Physics.Density.entry
#print Physics.Density.distribution
#print Physics.Density.measured
#print Physics.Density.total
#print Physics.Density.purity
#check Physics.Density.overlaps
#check Physics.Density.exact_seven
#check Physics.Density.count
#check Physics.Density.purity_bound
#check Physics.Density.exact_five
#check Physics.Density.count_four
#check Physics.Density.four_purity_bound
#check Physics.Density.eq_seven
#check Physics.Rays.classify
#check Physics.Rays.entropy_profile
#check Physics.Fourier.scalar_strong
#check Physics.Pauli.exact_certificate
#check Physics.Matching.matching_nonneg
#check Physics.qFive_mub
#print Physics.maxDegree
#check Physics.qFive_grid
#check Physics.grid_eq_iff
#check Physics.qIFJ_ge_three
#check Physics.qIFK_ge_three
#check Physics.qIFJK_ge_four
#print Physics.Locus
#check Physics.qJ_eq_four_iff
#check Physics.qK_eq_four_iff
#check Physics.Stability.angle_bound

namespace MeasureCheck

noncomputable def shannonSum (M : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  ∑ b : Fin 5, (-(∑ j : Fin 4, let p :=
    (∑ i : Fin 4, ∑ k : Fin 4, family b j i * M i k * star (family b j k)).re
    p * Real.log p)) / Real.log 2

def states : Set (Matrix (Fin 4) (Fin 4) ℂ) := {M | M.PosSemidef ∧ M.trace = 1}

lemma as_set : states = {M | Valid M} := by
  ext M
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.psd,h.unitTrace⟩⟩

example : IsLeast (shannonSum '' states) 7 := by
  rw [as_set]
  exact Physics.Density.exact_seven

example (M : Matrix (Fin 4) (Fin 4) ℂ) (hp : M.PosSemidef) (ht : M.trace = 1) :
    7 + (1 - (M*M).trace.re) / Real.log 2 ≤ shannonSum M :=
  Physics.Density.purity_bound ⟨hp,ht⟩

example : {M ∈ states | shannonSum M = 7}.ncard = 40 := by
  rw [as_set]
  exact Physics.Density.count

end MeasureCheck

/- Arbitrary families. Use columns as in the paper, without putting them
   into any normal form. The measured probabilities below are ⟨u|M|u⟩. -/
namespace Arbitrary
open MeasureCheck

#print Physics.Canonical.ON
#print Physics.Canonical.MU
#print Physics.Canonical.Family
#check Physics.Canonical.classification
#check Physics.Canonical.exact_seven
#check Physics.Canonical.exact_five
#check Physics.Canonical.count
#check Physics.Canonical.count_four
#check Physics.Canonical.rank_one
#check Physics.Canonical.entropy_profile
#check Physics.Canonical.purity_bound
#check Physics.Canonical.four_purity_bound

abbrev BasisColumns := Fin 4 → Fin 4 → ℂ

/-- Columns U b · j are the ket vectors. -/
def UnbiasedColumns {n : ℕ} (U : Fin n → BasisColumns) : Prop :=
  (∀ b i j, (∑ k, star (U b k i) * U b k j) = if i=j then 1 else 0) ∧
  (∀ b c, b ≠ c → ∀ i j, Complex.normSq (∑ k, star (U b k i) * U c k j) = 1/4)

noncomputable def measuredSum {n : ℕ} (U : Fin n → BasisColumns)
    (M : Matrix (Fin 4) (Fin 4) ℂ) : ℝ :=
  ∑ b, (-(∑ j, let p := (∑ i, ∑ k, star (U b i j) * M i k * U b k j).re
            p * Real.log p)) / Real.log 2

def rows {n : ℕ} (U : Fin n → BasisColumns) : Fin n → Mat4 :=
  fun b i k => star (U b k i)

lemma to_rows {n : ℕ} {U : Fin n → BasisColumns} (h : UnbiasedColumns U) :
    Canonical.Family (rows U) := by
  constructor
  · intro b i j
    simpa [Canonical.pair,rows,Complex.star_def] using h.1 b i j
  · intro b c bc i j
    simpa [Canonical.pair,rows,Complex.star_def] using h.2 b c bc i j

lemma sum_eq {n : ℕ} (U : Fin n → BasisColumns) :
    measuredSum U = Canonical.sumEntropy (rows U) := by
  funext M
  simp [Canonical.sumEntropy,Canonical.measure,rows,entry,entropy,measuredSum,bit]

/-- No distinguished basis is assumed. -/
example (U : Fin 5 → BasisColumns) (h : UnbiasedColumns U) :
    IsLeast (measuredSum U '' states) 7 ∧
      {M ∈ states | measuredSum U M = 7}.ncard = 40 := by
  rw [as_set,sum_eq]
  exact ⟨Canonical.exact_seven (to_rows h),Canonical.count (to_rows h)⟩

example (U : Fin 4 → BasisColumns) (h : UnbiasedColumns U) :
    IsLeast (measuredSum U '' states) 5 ∧
      {M ∈ states | measuredSum U M = 5}.ncard = 16 := by
  rw [as_set,sum_eq]
  exact ⟨Canonical.exact_five (to_rows h),Canonical.count_four (to_rows h)⟩

example (U : Fin 5 → BasisColumns) (h : UnbiasedColumns U)
    (M : Matrix (Fin 4) (Fin 4) ℂ) (hp : M.PosSemidef) (ht : M.trace = 1) :
    7 + (1 - (M*M).trace.re) / Real.log 2 ≤ measuredSum U M := by
  rw [sum_eq]
  exact Canonical.purity_bound (to_rows h) ⟨hp,ht⟩

end Arbitrary
