module

public import Physics.Mutual

/-!
# Orthonormal row frames, changes of coordinates and phase equivalence

A row is the bra of an outcome vector. Multiplication on the right by
the adjoint of an orthonormal frame changes coordinates for all rows.
Outcome permutations and row phases are recorded separately.
-/
@[expose] public section
noncomputable section
open Finset
open Complex (normSq normSq_nonneg normSq_pos normSq_mul normSq_conj normSq_eq_zero)
open scoped ComplexConjugate Matrix
namespace Physics.Canonical

def pair (v w : State) := ∑ i, v i * conj (w i)
def coords (A B : Mat4) : Mat4 := fun i j => pair (A i) (B j)
def ON (A : Mat4) := ∀ i j, pair (A i) (A j) = if i=j then 1 else 0
def MU (A B : Mat4) := ∀ i j, normSq (pair (A i) (B j)) = 1/4
def Line (v w : State) : Prop := ∃ z, Phase z ∧ v = z • w
def Same (A B : Mat4) : Prop :=
  ∃ p : Equiv.Perm Four, ∀ i, Line (A i) (B (p i))

/-- A family of orthonormal bases with the stated mutual overlap. -/
structure Family {α : Type*} (U : α → Mat4) : Prop where
  orth : ∀ a, ON (U a)
  unbiased : ∀ a b, a ≠ b → MU (U a) (U b)

variable {A B C T : Mat4} {v w u : State}

lemma ph_conj {z : ℂ} (h : Phase z) : Phase (conj z) := by
  rw [Phase,normSq_conj]; exact h

lemma ph_mul {z t : ℂ} (h : Phase z) (k : Phase t) : Phase (z*t) := by
  rw [Phase,normSq_mul,show normSq z=1 from h,one_mul]; exact k

lemma pair_self (v : State) : pair v v = ((∑ i, prob v i : ℝ) : ℂ) := by
  simp only [pair,prob,Complex.mul_conj,Complex.ofReal_sum]

lemma pair_flip (v w : State) : pair v w = conj (pair w v) := by
  simp [pair,map_sum,mul_comm]

lemma pair_scale (z t : ℂ) (v w : State) :
    pair (z • v) (t • w) = (z * conj t) * pair v w := by
  simp only [pair,Pi.smul_apply,smul_eq_mul,map_mul,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma pair_left (z : ℂ) (v w : State) : pair (z • v) w = z * pair v w := by
  simpa using pair_scale z 1 v w

lemma pair_right (z : ℂ) (v w : State) : pair v (z • w) = conj z * pair v w := by
  simpa using pair_scale 1 z v w

lemma same_line_pair {x y : State} (h : Line v w) (g : Line x y) :
    normSq (pair v x) = normSq (pair w y) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := g
  rw [pair_scale,normSq_mul,show normSq (z*conj t) = 1 from hz.mul_conj ht,one_mul]

lemma Line.refl (v : State) : Line v v := ⟨1,by simp [Phase],by simp⟩

lemma Line.symm (h : Line v w) : Line w v := by
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨_,ph_conj hz,by rw [smul_smul,hz.inv,one_smul]⟩

lemma Line.trans (h : Line u v) (g : Line v w) : Line u w := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨t,ht,rfl⟩ := g
  exact ⟨_,ph_mul hz ht,by rw [smul_smul]⟩

lemma MU.symm (h : MU A B) : MU B A := fun i j => by
  rw [pair_flip,normSq_conj,h]

lemma ON.row (h : ON A) (i : Four) : Normalized (A i) := by
  apply Complex.ofReal_injective
  rw [←pair_self,h,ite_eq_left rfl,Complex.ofReal_one]

lemma ON.not_line (h : ON A) {i j : Four} (e : Line (A i) (A j)) : i = j := by
  have u := same_line_pair e (Line.refl (A j))
  by_contra ne
  simp [h i j,ne,h j j] at u

lemma Same.of_rows (h : ON A) (g : ∀ i, ∃ j, Line (A i) (B j)) : Same A B := by
  choose p hp using g
  have inj : Function.Injective p := by
    intro i j e
    exact h.not_line ((hp i).trans (by rw [e]; exact (hp j).symm))
  exact ⟨Equiv.ofBijective p ⟨inj,Finite.surjective_of_injective inj⟩,hp⟩

lemma Same.refl (A : Mat4) : Same A A := ⟨Equiv.refl _,fun _ => Line.refl _⟩

lemma Same.symm (h : Same A B) : Same B A := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.symm,fun i => by simpa using (hp (p.symm i)).symm⟩

lemma Same.trans (h : Same A B) (g : Same B C) : Same A C := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := g
  exact ⟨p.trans q,fun i => (hp i).trans (hq _)⟩

lemma Same.orth (h : Same A B) (g : ON B) : ON A := by
  obtain ⟨p,hp⟩ := h
  intro i j
  by_cases e : i = j
  · subst j
    obtain ⟨z,hz,w⟩ := hp i
    rw [w,pair_scale,g,ite_eq_left rfl,ite_eq_left rfl,mul_one,mul_comm,hz.inv]
  obtain ⟨z,_,w⟩ := hp i
  obtain ⟨t,_,u⟩ := hp j
  rw [w,u,pair_scale,g,ite_eq_right (p.injective.ne e),ite_eq_right e,mul_zero]

lemma Same.unbiased (h : Same A B) (g : MU B C) : MU A C := by
  obtain ⟨p,hp⟩ := h
  intro i j
  rw [same_line_pair (hp i) (Line.refl (C j)),g]

def mat (A : Mat4) : Density.DM := Matrix.of A

lemma coords_matrix (A B : Mat4) : mat (coords A B) = mat A * (mat B)ᴴ := by
  ext i j
  simp [Matrix.mul_apply,mat,coords,pair]

lemma ON.unitary (h : ON A) : mat A * (mat A)ᴴ = 1 := by
  rw [←coords_matrix]
  ext i j
  exact (h i j).trans Matrix.one_apply.symm

lemma ON.reverse (h : ON A) : (mat A)ᴴ * mat A = 1 := mul_eq_one_comm.mp h.unitary

lemma ON.column (h : ON A) (i : Four) : ∑ j, normSq (A j i) = 1 := by
  apply Complex.ofReal_injective
  have a := congrArg (fun M : Density.DM => M i i) h.reverse
  simpa [mat,Matrix.mul_apply,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self] using a

lemma ON.pair_coords (h : ON T) (A B : Mat4) (i j : Four) :
    pair (coords A T i) (coords B T j) = pair (A i) (B j) := by
  have d : mat (coords (coords A T) (coords B T)) = mat (coords A B) := by
    rw [coords_matrix,coords_matrix,coords_matrix,coords_matrix,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,←Matrix.mul_assoc,Matrix.mul_assoc (mat A) _
        (mat T),h.reverse,Matrix.mul_one]
  exact congrArg (fun M : Density.DM => M i j) d

lemma ON.in_coords (ha : ON A) (ht : ON T) : ON (coords A T) := fun i j => by
  rw [ht.pair_coords,ha]

lemma MU.in_coords (ha : MU A B) (ht : ON T) : MU (coords A T) (coords B T) := fun i j => by
  rw [ht.pair_coords,ha]

lemma Same.in_coords (ha : Same A B) (T : Mat4) : Same (coords A T) (coords B T) := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨p,fun i => ?_⟩
  obtain ⟨z,hz,e⟩ := hp i
  refine ⟨_,hz,?_⟩
  funext j
  simp only [coords,e,pair_left,Pi.smul_apply,smul_eq_mul]

lemma Same.out_coords (ha : Same (coords A T) (coords B T)) (ht : ON T) : Same A B := by
  obtain ⟨p,hp⟩ := ha
  refine ⟨p,fun i => ?_⟩
  obtain ⟨z,hz,e⟩ := hp i
  have back (D : Mat4) : mat (coords D T) * mat T = mat D := by
    rw [coords_matrix,Matrix.mul_assoc,ht.reverse,Matrix.mul_one]
  refine ⟨z,hz,?_⟩
  funext j
  change mat A i j = z * mat B (p i) j
  rw [←back A,←back B,Matrix.mul_apply,Matrix.mul_apply]
  simp only [mat,Matrix.of_apply,e,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

lemma ON.self_coords (h : ON A) : coords A A = Density.family 0 := by
  funext i j
  exact h i j

end Physics.Canonical
