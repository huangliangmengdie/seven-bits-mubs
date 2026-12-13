module

public import Physics.Patterns

/-!
# Any four out of the complete five

Dropping one measurement subtracts at most two bits. Exactly sixteen of
the forty optimal rays are uniform in that measurement.
-/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_nonneg)
open scoped Real
namespace Physics.Rays
open Binary Fourier Pauli Blocks Vertex

lemma info_le_two {v : State} (hn : Normalized v) : info v ≤ 2 := by
  have A (i : Four) : 0 ≤ prob v i := normSq_nonneg _
  let x := prob v 0+prob v 1-prob v 2-prob v 3
  have hx := bias_fit (A 0) (A 1) (A 2) (A 3) hn.sum4 (x:=x) rfl
  obtain ⟨u,w,hu,hw,_,_,s⟩ := split_sh (A 0) (A 1) (A 2) (A 3) hn.sum4 (x:=x) rfl rfl rfl
  rw [info_coords]
  change sh (prob v 0) (prob v 1) (prob v 2) (prob v 3) ≤ 2
  rw [s]
  linarith only [hn.sum4,(h_between hx).2,
    mul_le_of_le_one_right (add_nonneg (A 0) (A 1)) (h_between hu).2,
    mul_le_of_le_one_right (add_nonneg (A 2) (A 3)) (h_between hw).2]

theorem measure_le_two (i : Fin 5) {v : State} (hv : Normalized v) :
    measurements v i ≤ 2 := by
  have W := cisBar_phase (π/2)
  have E : act (J (cisBar (π/2)) (cisBar (π/2))) (flip23 v) =
      act (K (cisBar (π/2)) (cisBar (π/2))) v := by
    funext j
    fin_cases j <;> simp [flip23,act,J,K,Fin.sum_univ_four] <;> ring
  fin_cases i
  · exact info_le_two hv
  · exact info_le_two ((F_unbiased (twist_phase _)).ortho.normalized hv)
  · exact info_le_two ((B_unbiased W.neg W).ortho.normalized hv)
  · exact info_le_two ((J_unbiased W W).ortho.normalized hv)
  · exact info_le_two (E ▸ (J_unbiased W W).ortho.normalized (flip23_normalized hv) :
      Normalized (act (K (cisBar (π/2)) (cisBar (π/2))) v))

theorem mub_lower {v : State} (hv : Normalized v) : 7 ≤ mub v := by
  have G : Grid (π/2) := Or.inr halfPi_quarter
  have T := grid_lower halfPi_quarter G G G G G G hv
  rw [←qFive_grid halfPi_quarter G G G G G G,qFive_mub] at T
  exact T

/-- The sum of the four measurements other than i. -/
def omitOne (i : Fin 5) (v : State) := mub v - measurements v i

theorem omit_sum (i : Fin 5) (v : State) :
    omitOne i v = ∑ j ∈ Finset.univ.erase i, measurements v j := by
  rw [omitOne,←measurements_sum,sub_eq_iff_eq_add]
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

theorem omit_lower (i : Fin 5) {v : State} (hv : Normalized v) : 5 ≤ omitOne i v := by
  unfold omitOne
  linarith only [mub_lower hv,measure_le_two i hv]

theorem omit_eq (i : Fin 5) {v : State} (hv : Normalized v) :
    omitOne i v = 5 ↔ mub v = 7 ∧ measurements v i = 2 := by
  unfold omitOne
  constructor
  · intro h
    constructor <;> linarith only [h,mub_lower hv,measure_le_two i hv]
  · rintro ⟨h,g⟩
    rw [h,g];norm_num

abbrev Reduced (i : Fin 5) := {l : Label // allowed l = true ∧ flags l i = true}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem reduced_size (i : Fin 5) : Fintype.card (Reduced i) = 16 := by
  fin_cases i <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
lemma flag_count : ∀ l : Catalogue,
    (Finset.univ.filter (fun i => flags l.val i = true)).card = 2 := by
  decide +kernel

theorem entropy_profile {v : State} (hv : Normalized v) (h : mub v = 7) :
    (∀ i, measurements v i = 1 ∨ measurements v i = 2) ∧
    (Finset.univ.filter (fun i => measurements v i = 2)).card = 2 := by
  obtain ⟨l,hl,_⟩ := (classify hv).mp h
  rw [profile (l:=l) hl]
  constructor
  · intro i
    unfold expected
    split <;> simp
  · have eq (i : Fin 5) : expected l.val i = 2 ↔ flags l.val i = true := by
      unfold expected
      split <;> simp_all
    simpa only [eq] using flag_count l

lemma omit_witness (i : Fin 5) (l : Reduced i) {v : State} (hl : v ∈ ray l.val) :
    omitOne i v = 5 := by
  have h := profile (l:=⟨l.val,l.property.1⟩) hl
  obtain ⟨hn,a,rfl⟩ := hl
  apply (omit_eq i hn).mpr
  exact ⟨(selected hn).mpr l.property.1,by rw [h];simp [expected,l.property.2]⟩

theorem q_four (i : Fin 5) :
    sInf (omitOne i '' {v : State | Normalized v}) = 5 := by
  obtain ⟨l⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (Reduced i) by rw [reduced_size];decide)
  obtain ⟨a,h⟩ := vector_exists l.val
  apply IsLeast.csInf_eq
  exact ⟨⟨_,h,omit_witness i l ⟨h,a,rfl⟩⟩,by rintro _ ⟨w,hw,rfl⟩;exact omit_lower i hw⟩

def fourRays (i : Fin 5) := orbit '' {v : State | Normalized v ∧ omitOne i v = 5}

theorem fourRays_eq (i : Fin 5) :
    fourRays i = Set.range (fun l : Reduced i => ray l.val) := by
  ext s
  constructor
  · rintro ⟨v,⟨hv,h⟩,rfl⟩
    obtain ⟨m,t⟩ := (omit_eq i hv).mp h
    obtain ⟨l,hl,_⟩ := (classify hv).mp m
    rw [profile (l:=l) hl,expected] at t
    have ht : flags l.val i = true := by split at t <;> first | assumption | norm_num at t
    obtain ⟨_,z,rfl⟩ := hl
    exact ⟨⟨l.val,l.property,ht⟩,(orbit_eq_ray hv).symm⟩
  · rintro ⟨l,rfl⟩
    obtain ⟨a,h⟩ := vector_exists l.val
    exact ⟨vector l.val a,⟨h,omit_witness i l ⟨h,a,rfl⟩⟩,orbit_eq_ray h⟩

theorem count_four (i : Fin 5) : (fourRays i).ncard = 16 := by
  rw [fourRays_eq,Set.ncard_range_of_injective
    (fun _ _ e => Subtype.ext (ray_injective e)),Nat.card_eq_fintype_card,reduced_size]

end Physics.Rays
