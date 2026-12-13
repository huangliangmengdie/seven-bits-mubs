module

public import Physics.Selection
public import Physics.Representation

/-!
# Exactly forty pure-state rays minimize the full entropy sum

Rays are sets of normalized vectors, not vectors modulo a chosen
floating-point tolerance. The identity of two such sets follows from
an explicit common complex phase with squared modulus one.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_mul normSq_div)
namespace Physics.Rays
open Pauli Vertex

def vector (l : Label) (a : ℂ) : State := frame (rep l a)
def orbit (v : State) : Set State := {w | ∃ z : ℂ, Phase z ∧ w = z • v}
def ray (l : Label) : Set State := {v | Normalized v ∧ ∃ a, v = vector l a}
def minimizingRays : Set (Set State) :=
  orbit '' {v : State | Normalized v ∧ mub v = 7}

lemma width_pos (l : Label) : 0 < width l := by cases l <;> norm_num [width]

lemma scale_ne {l : Label} {z : ℂ} (hv : Normalized (vector l z)) : z ≠ 0 := by
  apply Complex.normSq_pos.mp
  rw [(normalized_rep l z).mp hv]
  exact one_div_pos.mpr (width_pos l)

lemma vector_exists (l : Label) : ∃ a, Normalized (vector l a) := by
  refine ⟨(Real.sqrt (1 / width l) : ℂ),(normalized_rep _ _).mpr ?_⟩
  rw [Complex.normSq_ofReal,← pow_two,Real.sq_sqrt (one_div_pos.mpr (width_pos l)).le]

lemma vector_scale (l : Label) (t a : ℂ) : t • vector l a = vector l (t*a) := by
  have T (i : Fin 4) : turn i (t*a) = t*turn i a := by fin_cases i <;> simp [turn] <;> ring
  have R (i : Fin 4) : rep l (t*a) i = t * rep l a i := by
    cases l with
    | vertex k => fin_cases k <;> fin_cases i <;> simp [rep]
    | pair k p => fin_cases k <;> fin_cases i <;> simp [rep,T]
    | full _ _ _ => fin_cases i <;> simp [rep,T]
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;>
    simp [vector,frame,V,R,Blocks.plus,Blocks.minus] <;> ring

lemma orbit_eq_ray {l : Label} {z : ℂ} (hv : Normalized (vector l z)) :
    orbit (vector l z) = ray l := by
  have h := (normalized_rep l z).mp hv
  ext w
  constructor
  · rintro ⟨t,hp,rfl⟩
    rw [vector_scale]
    exact ⟨(normalized_rep _ _).mpr (by rw [normSq_mul,show normSq t = 1 from hp,one_mul,h]),
      t*z,rfl⟩
  · rintro ⟨hw,y,rfl⟩
    have g := (normalized_rep l y).mp hw
    have hn := scale_ne hv
    refine ⟨y/z,?_,by rw [vector_scale,div_mul_cancel₀ _ hn]⟩
    rw [Phase,normSq_div,g,h,div_self (one_div_pos.mpr (width_pos l)).ne']

lemma member_unique {v : State} {l m : Label} (hl : v ∈ ray l) (hm : v ∈ ray m) : l=m := by
  obtain ⟨hv,z,rfl⟩ := hl
  obtain ⟨_,y,e⟩ := hm
  have hw : Normalized (vector m y) := e ▸ hv
  have h := frame_injective e
  have hz := scale_ne hv
  have hy := scale_ne hw
  have eq := same_scale hz hy h
  subst y
  exact rep_injective hz h

lemma ray_injective : Function.Injective ray := by
  intro l m e
  obtain ⟨z,hz⟩ := vector_exists l
  have h : vector l z ∈ ray l := ⟨hz,z,rfl⟩
  exact member_unique h (e ▸ h)

/-- The algebraic test, pulled back to the original measurement matrices. -/
theorem selected {l : Label} {a : ℂ} (hv : Normalized (vector l a)) :
    mub (vector l a) = 7 ↔ allowed l = true :=
  (mub_eq_iff (normalized_iff.mp hv)).trans (test_words l a ((normalized_rep l a).mp hv))

theorem classify {v : State} (hv : Normalized v) :
    mub v = 7 ↔ ∃! l : Catalogue, v ∈ ray l.val := by
  constructor
  · intro h
    obtain ⟨a,b,c,d,rfl,nv⟩ := represent hv
    obtain ⟨l,z,e⟩ := represented nv ((mub_eq_iff nv).mp h).1
    have e' : V a b c d = vector l z := congrArg frame e
    have hv' : Normalized (vector l z) := e' ▸ hv
    have hl := (selected hv').mp (by rw [←e'];exact h)
    have H : V a b c d ∈ ray l := ⟨hv,z,e'⟩
    exact ⟨⟨l,hl⟩,H,fun _ hc => Subtype.ext (member_unique hc H)⟩
  · rintro ⟨l,⟨_,z,rfl⟩,_⟩
    exact (selected hv).mpr l.property

theorem minimizingRays_eq :
    minimizingRays = Set.range (fun l : Catalogue => ray l.val) := by
  ext s
  constructor
  · rintro ⟨v,⟨hv,h⟩,rfl⟩
    obtain ⟨l,⟨_,z,rfl⟩,_⟩ := (classify hv).mp h
    exact ⟨l,(orbit_eq_ray hv).symm⟩
  · rintro ⟨l,rfl⟩
    obtain ⟨a,h⟩ := vector_exists l.val
    exact ⟨vector l.val a,⟨h,(selected h).mpr l.property⟩,orbit_eq_ray h⟩

theorem count : minimizingRays.ncard = 40 := by
  rw [minimizingRays_eq,Set.ncard_range_of_injective
    (fun _ _ e => Subtype.ext (ray_injective e)),Nat.card_eq_fintype_card,catalogue_size]

end Physics.Rays
