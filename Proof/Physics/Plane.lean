module

public import Physics.Hadamard

/-!
# A common unbiased row has at most two occupied vertices

In the real vertex frame, the four complex coordinates are vectors in the
real plane. The first two rows of the dephased Hadamard matrix suffice to
make the coordinates pairwise orthogonal over the reals.
-/
@[expose] public section
noncomputable section
open Finset
open Complex (normSq normSq_mul normSq_ofNat normSq_eq_zero normSq_apply)
open scoped ComplexConjugate
namespace Physics.Canonical

def vertices : Mat4 :=
  ![![1/2,-1/2,-1/2,-1/2], ![1/2,1/2,-1/2,1/2],
    ![1/2,1/2,1/2,-1/2], ![1/2,-1/2,1/2,1/2]]

lemma vertices_on : ON vertices := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [vertices,pair,Fin.sum_univ_four,map_ofNat]

def dot (a b : ℂ) : ℝ := a.re*b.re+a.im*b.im

lemma dot_comm (a b : ℂ) : dot a b = dot b a := by unfold dot;ring
lemma dot_add (a b c : ℂ) : dot a (b+c) = dot a b + dot a c := by
  simp only [dot,Complex.add_re,Complex.add_im]
  ring

lemma plane_three {a b c : ℂ} (p : dot a b = 0) (q : dot a c = 0) (r : dot b c = 0) :
    a = 0 ∨ b = 0 ∨ c = 0 := by
  have e : normSq a * normSq b * normSq c =
      normSq a * (dot b c)^2 + normSq b * (dot a c)^2 + normSq c * (dot a b)^2
      - 2*dot a b*dot a c*dot b c := by
    simp only [normSq_apply,dot]
    ring
  simp only [p,q,r,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
    add_zero,sub_zero,mul_eq_zero,normSq_eq_zero,or_assoc] at e
  exact e

structure Perpendicular (v : State) : Prop where
  orth : ∀ i j, i ≠ j → dot (v i) (v j) = 0

lemma perpendicular_of_six {v : State}
    (p : dot (v 0) (v 1) = 0) (q : dot (v 0) (v 2) = 0)
    (r : dot (v 0) (v 3) = 0) (s : dot (v 1) (v 2) = 0)
    (t : dot (v 1) (v 3) = 0) (u : dot (v 2) (v 3) = 0) : Perpendicular v := by
  constructor
  intro i j ne
  fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim | assumption |
    rwa [dot_comm]

lemma perpendicular_of_constraints {v : State}
    (p : dot (v 0) (v 1) + dot (v 2) (v 3) = 0)
    (q : dot (v 0) (v 2) + dot (v 1) (v 3) = 0)
    (r : dot (v 0) (v 3) = 0) (s : dot (v 1) (v 2) = 0)
    (t : dot (v 0) (v 1) + dot (v 0) (v 2) = 0) : Perpendicular v := by
  have a : dot (v 0) (v 1 + v 2) = 0 := by rw [dot_add,t]
  have b : dot (v 3) (v 1 + v 2) = 0 := by
    rw [dot_add,dot_comm (v 3),dot_comm (v 3)]
    linarith only [p,q,t]
  have z : dot (v 0) (v 1) = 0 := by
    rcases plane_three r a b with e|e|e
    · simp [e,dot]
    · simpa [e,dot] using p
    · have g : normSq (v 1) = 0 := by
        rw [eq_neg_of_add_eq_zero_right e] at s
        simp [dot] at s
        rw [normSq_apply]
        linarith only [s]
      simp [dot,normSq_eq_zero.mp g]
  exact perpendicular_of_six z (by linarith only [t,z]) r s
    (by linarith only [t,z,q]) (by linarith only [p,z])

variable {A : Mat4} {X : ℂ}

set_option maxHeartbeats 1600000 in
lemma row_constraints (a : MU A (Density.family 0)) (b : MU A (F X)) (i : Four) :
    Perpendicular (coords A vertices i) := by
  have q (j : Four) : normSq (A i j) = 1/4 := by
    simpa [pair,Density.family] using a i j
  have e0 := q 0
  have e1 := q 1
  have e2 := q 2
  have e3 := q 3
  have f0 := b i 0
  have f1 := b i 1
  simp [pair,F,Fin.sum_univ_four,map_ofNat] at f0 f1
  apply perpendicular_of_constraints
  all_goals
    simp [coords,vertices,pair,Fin.sum_univ_four,map_ofNat,dot,Complex.mul_re,
      Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,normSq_apply] at *
    linarith only [e0,e1,e2,e3,f0,f1]

/-- This formulation of support at most two needs no choice of an ordering. -/
def Sparse (v : State) : Prop :=
  ∀ i j, i ≠ j → v i ≠ 0 → v j ≠ 0 → ∀ k, k ≠ i → k ≠ j → v k = 0

theorem Perpendicular.sparse {v : State} (h : Perpendicular v) : Sparse v := by
  intro i j ij hi hj k ki kj
  exact ((plane_three (h.orth i j ij) (h.orth i k ki.symm) (h.orth j k kj.symm)).resolve_left hi
    ).resolve_left hj

end Physics.Canonical
