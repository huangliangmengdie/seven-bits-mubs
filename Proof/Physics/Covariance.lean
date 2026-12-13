module

public import Physics.Coordinates
public import Physics.DensityCount

/-!
# Born probabilities, unitary covariance and transport of minima

This file connects row equivalence and unitary changes of coordinates
to the entropy of arbitrary density matrices, including degeneracies.
-/
@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate Matrix ComplexOrder
namespace Physics.Canonical
open Density (DM Valid entry purity)
variable {A B T : Mat4}

def conjugateBy (T : Mat4) (M : DM) := mat T * M * (mat T)ᴴ

def measure (A : Mat4) (M : DM) := entropy (fun k => (entry M A k).re) / bit

def sumEntropy {α : Type*} [Fintype α] (U : α → Mat4) (M : DM) :=
  ∑ i, measure (U i) M

lemma born (M : DM) (k : Four) :
    entry M A k = conjugateBy A M k k := by
  unfold conjugateBy
  rw [Matrix.mul_apply,entry,sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,sum_mul]
  exact sum_congr rfl fun _ _ => by simp [mat]

lemma Same.measure_eq (h : Same A B) (M : DM) : measure A M = measure B M := by
  obtain ⟨p,hp⟩ := h
  have e (k : Four) : entry M A k = entry M B (p k) := by
    obtain ⟨z,hz,w⟩ := hp k
    rw [entry,entry,w]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    linear_combination (B (p k) i * M i j * conj (B (p k) j)) * hz.inv
  unfold measure entropy
  simp only [e]
  rw [Equiv.sum_comp p (fun i => (entry M B i).re * Real.log (entry M B i).re)]

lemma ON.measure_coords (ht : ON T) (A : Mat4) (M : DM) :
    measure A M = measure (coords A T) (conjugateBy T M) := by
  have e : conjugateBy (coords A T) (conjugateBy T M) = conjugateBy A M := by
    simp only [conjugateBy,coords_matrix,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,←Matrix.mul_assoc]
    rw [Matrix.mul_assoc (mat A) _ (mat T),ht.reverse,Matrix.mul_one,
      Matrix.mul_assoc (mat A * M) _ (mat T),ht.reverse,Matrix.mul_one]
  simp only [measure,born,e]

lemma ON.valid (ht : ON T) {M : DM} (hm : Valid M) : Valid (conjugateBy T M) := by
  refine ⟨hm.psd.mul_mul_conjTranspose_same _,?_⟩
  rw [conjugateBy,Matrix.trace_mul_cycle,ht.reverse,Matrix.one_mul,hm.unitTrace]

lemma ON.purity (ht : ON T) (M : DM) : purity (conjugateBy T M) = purity M := by
  have e : conjugateBy T M * conjugateBy T M = conjugateBy T (M*M) := by
    simp only [conjugateBy,←Matrix.mul_assoc]
    rw [Matrix.mul_assoc (mat T * M) _ (mat T),ht.reverse,Matrix.mul_one]
  rw [Density.purity,e,conjugateBy,Matrix.trace_mul_cycle,ht.reverse,Matrix.one_mul]
  rfl

def rotate {T : Mat4} (h : ON T) : Equiv.Perm DM where
  toFun := conjugateBy T
  invFun M := (mat T)ᴴ * M * mat T
  left_inv M := by
    simp only [conjugateBy,←Matrix.mul_assoc,h.reverse,Matrix.one_mul]
    rw [Matrix.mul_assoc,h.reverse,Matrix.mul_one]
  right_inv M := by
    simp only [conjugateBy,←Matrix.mul_assoc,h.unitary,Matrix.one_mul]
    rw [Matrix.mul_assoc,h.unitary,Matrix.mul_one]

lemma ON.valid_iff (h : ON T) (M : DM) : Valid (rotate h M) ↔ Valid M := by
  refine ⟨fun g => ?_,h.valid⟩
  have e : Valid ((rotate h).symm (rotate h M)) := by
    refine ⟨g.psd.conjTranspose_mul_mul_same _,?_⟩
    change ((mat T)ᴴ * rotate h M * mat T).trace = 1
    rw [Matrix.trace_mul_cycle,h.unitary,Matrix.one_mul,g.unitTrace]
  simpa using e

lemma ON.valueSet (h : ON T) {f g : DM → ℝ} (e : ∀ M, f M = g (rotate h M)) :
    f '' {M | Valid M} = g '' {M | Valid M} := by
  ext x
  constructor
  · rintro ⟨M,hM,rfl⟩
    exact ⟨_,h.valid hM,(e M).symm⟩
  · rintro ⟨M,hM,rfl⟩
    refine ⟨(rotate h).symm M,(h.valid_iff _).mp ?_,?_⟩
    · simpa
    rw [e,Equiv.apply_symm_apply]

lemma ON.count_transfer (h : ON T) {f g : DM → ℝ} (e : ∀ M, f M = g (rotate h M)) (r : ℝ) :
    {M | Valid M ∧ f M = r}.ncard = {M | Valid M ∧ g M = r}.ncard := by
  have u (M : DM) : (Valid M ∧ f M = r) ↔ (Valid (rotate h M) ∧ g (rotate h M) = r) := by
    rw [h.valid_iff,e]
  refine Set.BijOn.ncard_eq (f:=rotate h)
    ⟨fun M hm => (u M).mp hm,(rotate h).injective.injOn,?_⟩
  intro N hn
  obtain ⟨M,rfl⟩ := (rotate h).surjective N
  exact ⟨M,(u M).mpr hn,rfl⟩

end Physics.Canonical
