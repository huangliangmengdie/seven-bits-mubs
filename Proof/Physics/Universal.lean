module

public import Physics.Classification
public import Physics.Covariance

/-!
# Universal four- and five-basis uncertainty theorems in dimension four

The input consists only of arbitrary orthonormal bases, their pairwise
unbiasedness and, for the pointwise estimates, a density matrix. Neither
a selected representative nor a classification is assumed.
-/
@[expose] public section
noncomputable section
open Finset
namespace Physics.Canonical
open Density (DM Valid family purity dropOne)

lemma normalized_values {α : Type*} [Fintype α] {U : α → Mat4} {label : α → Fin 5}
    {T : Mat4} (ht : ON T) (h : ∀ i, Same (coords (U i) T) (family (label i))) (M : DM) :
    sumEntropy U M = ∑ i, Density.measured (rotate ht M) (label i) := by
  unfold sumEntropy
  refine sum_congr rfl fun i _ => ?_
  rw [ht.measure_coords,(h i).measure_eq]
  rfl

theorem complete_reduction {U : Fin 5 → Mat4} (h : Family U) :
    ∃ (T : Mat4) (ht : ON T), ∀ M, sumEntropy U M = Density.total (rotate ht M) := by
  obtain ⟨T,f,ht,hf,e⟩ := classification h 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let p := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  exact ⟨T,ht,fun M => (normalized_values ht e M).trans
    (Equiv.sum_comp p (Density.measured (rotate ht M)))⟩

lemma missing_basis (f : Four → Fin 5) (hf : Function.Injective f) :
    ∃ i, univ.image f = univ.erase i := by
  have c : (univ.image f).card = 4 := by rw [card_image_of_injective _ hf];simp [Four]
  obtain ⟨i,ne⟩ : ∃ i, i ∉ univ.image f := by
    by_contra! h
    have e : univ.image f = univ := eq_univ_of_forall h
    rw [e] at c
    norm_num at c
  refine ⟨i,eq_of_subset_of_card_le ?_ ?_⟩
  · intro j hj
    exact mem_erase.mpr ⟨fun a => ne (a ▸ hj),mem_univ _⟩
  rw [c,card_erase_of_mem (mem_univ i)]
  norm_num

theorem four_reduction {U : Fin 4 → Mat4} (h : Family U) :
    ∃ (T : Mat4) (ht : ON T) (b : Fin 5), ∀ M, sumEntropy U M = dropOne b (rotate ht M) := by
  obtain ⟨T,f,ht,hf,e⟩ := classification h 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨b,hb⟩ := missing_basis f hf
  refine ⟨T,ht,b,fun M => ?_⟩
  rw [normalized_values ht e M, ←sum_image (f:=Density.measured (rotate ht M)) hf.injOn,
    hb,dropOne,Density.total,eq_sub_iff_add_eq]
  exact sum_erase_add _ _ (mem_univ _)

section Complete
variable {U : Fin 5 → Mat4} (h : Family U)
include h

theorem purity_bound {M : DM} (hm : Valid M) :
    7 + (1 - purity M)/bit ≤ sumEntropy U M := by
  obtain ⟨T,ht,e⟩ := complete_reduction h
  rw [e,←ht.purity M]
  exact Density.purity_bound (ht.valid hm)

/-- The global minimum, attained, for any complete family in dimension four. -/
theorem exact_seven : IsLeast (sumEntropy U '' {M : DM | Valid M}) 7 := by
  obtain ⟨T,ht,e⟩ := complete_reduction h
  rw [ht.valueSet e]
  exact Density.exact_seven

theorem count : {M : DM | Valid M ∧ sumEntropy U M = 7}.ncard = 40 := by
  obtain ⟨T,ht,e⟩ := complete_reduction h
  exact (ht.count_transfer e 7).trans Density.count

theorem rank_one {M : DM} (hm : Valid M) (e : sumEntropy U M = 7) :
    ∃ v : State, Normalized v ∧ M = Density.projector v := by
  have b := purity_bound h hm
  rw [e,add_le_iff_nonpos_right,div_le_iff₀ bit_pos,zero_mul,sub_nonpos] at b
  exact hm.rank_one (le_antisymm hm.purity_le_one b)

/-- The entropy profile, up to permutation, for an arbitrary complete family. -/
theorem profile {M : DM} (hm : Valid M) (e : sumEntropy U M = 7) :
    ∃ p : Equiv.Perm (Fin 5), ∃ v, Normalized v ∧ mub v = 7 ∧
      ∀ i, measure (U i) M = Rays.measurements v (p i) := by
  obtain ⟨T,f,ht,hf,hs⟩ := classification h 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  let p := Equiv.ofBijective f ⟨hf,Finite.surjective_of_injective hf⟩
  have a : Density.total (conjugateBy T M) = 7 :=
    ((normalized_values ht hs M).trans
      (Equiv.sum_comp p (Density.measured (rotate ht M)))).symm.trans e
  obtain ⟨v,hv,eq,r⟩ := (Density.eq_seven (ht.valid hm)).mp a
  refine ⟨p,v,hv,r,fun i => ?_⟩
  rw [ht.measure_coords,(hs i).measure_eq,eq]
  exact Density.pure_measured v (p i)

theorem entropy_profile {M : DM} (hm : Valid M) (e : sumEntropy U M = 7) :
    (∀ i, measure (U i) M = 1 ∨ measure (U i) M = 2) ∧
      (univ.filter (fun i => measure (U i) M = 2)).card = 2 := by
  obtain ⟨p,v,hv,d,w⟩ := profile h hm e
  obtain ⟨g,r⟩ := Rays.entropy_profile hv d
  refine ⟨fun i => by rw [w];exact g (p i),?_⟩
  have a : (univ.filter (fun i => measure (U i) M = 2)).image p =
      univ.filter (fun i => Rays.measurements v i = 2) := by
    ext i
    simp only [mem_image,mem_filter,mem_univ,true_and,w]
    exact ⟨by rintro ⟨j,hj,rfl⟩;exact hj,fun hi =>
      ⟨p.symm i,by simpa using hi, p.apply_symm_apply i⟩⟩
  rw [←card_image_of_injective _ p.injective,a,r]

end Complete

section Four
variable {U : Fin 4 → Mat4} (h : Family U)
include h

theorem four_purity_bound {M : DM} (hm : Valid M) :
    5 + (1 - purity M)/bit ≤ sumEntropy U M := by
  obtain ⟨T,ht,b,e⟩ := four_reduction h
  rw [e,←ht.purity M]
  exact Density.four_purity_bound (ht.valid hm) b

theorem exact_five : IsLeast (sumEntropy U '' {M : DM | Valid M}) 5 := by
  obtain ⟨T,ht,b,e⟩ := four_reduction h
  rw [ht.valueSet e]
  exact Density.exact_five b

theorem count_four : {M : DM | Valid M ∧ sumEntropy U M = 5}.ncard = 16 := by
  obtain ⟨T,ht,b,e⟩ := four_reduction h
  exact (ht.count_transfer e 5).trans (Density.count_four b)

theorem rank_one_four {M : DM} (hm : Valid M) (e : sumEntropy U M = 5) :
    ∃ v : State, Normalized v ∧ M = Density.projector v := by
  have b := four_purity_bound h hm
  rw [e,add_le_iff_nonpos_right,div_le_iff₀ bit_pos,zero_mul,sub_nonpos] at b
  exact hm.rank_one (le_antisymm hm.purity_le_one b)

end Four
end Physics.Canonical
