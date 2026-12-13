module

public import Physics.Density

/-!
# Counting density matrices without any phase convention

Fibres of the projector map on unit vectors are exactly phase orbits.
The earlier pure-state counts therefore give exact counts of matrices.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_pos normSq_div normSq_conj normSq_eq_conj_mul_self)
open scoped ComplexConjugate ComplexOrder
namespace Physics.Density

def fibre (M : DM) := {v : State | projector v = M}

lemma diag (v : State) (i : Four) : projector v i i = (prob v i : ℂ) := by
  rw [projector,Matrix.vecMulVec_apply,prob,normSq_eq_conj_mul_self,mul_comm]

lemma fibre_eq_orbit {v : State} (hv : Normalized v) :
    fibre (projector v) = Rays.orbit v := by
  ext w
  constructor
  · intro he
    change projector w = projector v at he
    obtain ⟨i,hi⟩ := hv.exists_pos
    have eq : normSq (w i) = normSq (v i) := by
      apply Complex.ofReal_injective
      exact (diag w i).symm.trans (he ▸ diag v i : projector w i i = (prob v i:ℂ))
    have hw : conj (w i) ≠ 0 := normSq_pos.mp (by rw [normSq_conj,eq];exact hi)
    refine ⟨conj (v i) / conj (w i),?_,?_⟩
    · rw [Phase,normSq_div,normSq_conj,normSq_conj,eq,div_self (show normSq (v i) ≠ 0 from hi.ne')]
    funext j
    rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hw,
      mul_comm (conj (v i))]
    exact congrArg (fun M : DM => M j i) he
  · rintro ⟨z,hz,rfl⟩
    change projector (z • v) = projector v
    ext i j
    simp only [projector,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,map_mul]
    linear_combination (v i * conj (v j)) * hz.inv

lemma transfer_count (f : DM → ℝ) (g : State → ℝ) (c : ℝ)
    (ht : ∀ M, Valid M → (f M = c ↔ ∃ v, Normalized v ∧ M = projector v ∧ g v = c)) :
    {M : DM | Valid M ∧ f M = c}.ncard =
      (Rays.orbit '' {v : State | Normalized v ∧ g v = c}).ncard := by
  apply Set.ncard_congr (fun M _ => fibre M)
  · rintro M ⟨hm,eq⟩
    obtain ⟨v,hv,rfl,hg⟩ := (ht M hm).mp eq
    exact ⟨v,⟨hv,hg⟩,(fibre_eq_orbit hv).symm⟩
  · rintro M N ⟨hm,eq⟩ _ e
    obtain ⟨v,_,rfl,_⟩ := (ht M hm).mp eq
    have a : v ∈ fibre (projector v) := rfl
    rw [e] at a
    exact a
  · rintro _ ⟨v,⟨hv,hg⟩,rfl⟩
    refine ⟨projector v,⟨pure_valid hv,?_⟩,fibre_eq_orbit hv⟩
    exact (ht _ (pure_valid hv)).mpr ⟨v,hv,rfl,hg⟩

theorem count : {M : DM | Valid M ∧ total M = 7}.ncard = 40 :=
  (transfer_count total mub 7 (fun _ h => eq_seven h)).trans Rays.count

theorem count_four (b : Fin 5) : {M : DM | Valid M ∧ dropOne b M = 5}.ncard = 16 :=
  (transfer_count (dropOne b) (Rays.omitOne b) 5 (fun _ h => eq_five h b)).trans
    (Rays.count_four b)

theorem exact_seven : IsLeast (total '' {M : DM | Valid M}) 7 := by
  have a := count
  obtain ⟨M,hm,e⟩ := Set.nonempty_of_ncard_ne_zero (a.trans_ne (by decide))
  exact ⟨⟨M,hm,e⟩,by rintro _ ⟨N,hn,rfl⟩;exact seven hn⟩

theorem exact_five (b : Fin 5) : IsLeast (dropOne b '' {M : DM | Valid M}) 5 := by
  have a := count_four b
  obtain ⟨M,hm,e⟩ := Set.nonempty_of_ncard_ne_zero (a.trans_ne (by decide))
  exact ⟨⟨M,hm,e⟩,by rintro _ ⟨N,hn,rfl⟩;exact five hn b⟩

end Physics.Density
