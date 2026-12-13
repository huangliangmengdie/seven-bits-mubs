module

public import Physics.Dephase

/-!
# A pair of unbiased bases has only one free phase in dimension four

The proof uses a dephased, unscaled Hadamard matrix. Orthogonality forces
a second +1 somewhere in its lower three by three block.
-/
@[expose] public section
noncomputable section
open Finset
open scoped ComplexConjugate
namespace Physics.Canonical

variable {D : Mat4}

lemma Standard.row_sum (h : Standard D) (i : Four) (hi : i ≠ 0) :
    1+D i 1+D i 2+D i 3 = 0 := by
  simpa [h.first,Fin.sum_univ_four] using h.sum i hi

def InteriorOne (D : Mat4) := ∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ D i j = 1

lemma Standard.with_minus (h : Standard D) (ne : D 1 1 = -1) : InteriorOne D := by
  have p : D 1 3 = -D 1 2 := by linear_combination h.row_sum 1 (by decide) - ne
  have e := h.orth 1 2 (by decide)
  simp only [pair,Fin.sum_univ_four,ne,p,h.first,map_one,one_mul] at e
  rcases h.alternatives 2 (by decide) with q|q|q
  · refine ⟨3,1,by decide,by decide,?_⟩
    have a := h.col 1 (by decide)
    rw [Fin.sum_univ_four,h.top,ne,q] at a
    linear_combination a
  · have r : D 2 3 = -D 2 1 := by linear_combination h.row_sum 2 (by decide) - q
    simp only [q,r,map_neg,map_one] at e
    have a : (1-D 1 2)*(1-conj (D 2 1)) = 0 := by linear_combination e
    rcases mul_eq_zero.mp a with u|u
    · exact ⟨1,2,by decide,by decide,(sub_eq_zero.mp u).symm⟩
    · exact ⟨2,1,by decide,by decide,by simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp u).symm⟩
  · have r : D 2 2 = -D 2 1 := by linear_combination h.row_sum 2 (by decide) - q
    simp only [q,r,map_neg,map_one] at e
    have a : (1+D 1 2)*(1-conj (D 2 1)) = 0 := by linear_combination e
    rcases mul_eq_zero.mp a with u|u
    · exact ⟨1,3,by decide,by decide,by linear_combination p - u⟩
    · exact ⟨2,1,by decide,by decide,by simpa using congrArg (starRingEnd ℂ) (sub_eq_zero.mp u).symm⟩

lemma Standard.interior (h : Standard D) : InteriorOne D := by
  obtain ⟨k,hk,hv⟩ : ∃ k : Four, k ≠ 0 ∧ D 1 k = -1 := by
    rcases h.alternatives 1 (by decide) with a|a|a
    · exact ⟨1,by decide,a⟩
    · exact ⟨2,by decide,a⟩
    exact ⟨3,by decide,a⟩
  let q := Equiv.swap (1:Four) k
  have hq : q 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hk.symm
  have g := h.permute_zero (p:=Equiv.refl _) rfl hq
  obtain ⟨i,j,hi,hj,e⟩ := g.with_minus (by simp [permute,q,hv])
  exact ⟨i,q j,hi,fun eq => hj (q.injective (eq.trans hq.symm)),e⟩

lemma Standard.normal (h : Standard D) (e : D 1 1 = 1) :
    ∃ X : ℂ, Phase X ∧ ∀ i j, D i j = 2 * F X i j := by
  have r : D 1 2 = -1 ∧ D 1 3 = -1 := by
    have a := h.row_sum 1 (by decide)
    rcases h.alternatives 1 (by decide) with q|q|q
    · norm_num [e] at q
    · exact ⟨q,by linear_combination a-e-q⟩
    · exact ⟨by linear_combination a-e-q,q⟩
  have rows (i : Four) (h0 : i ≠ 0) (h1 : i ≠ 1) :
      D i 1 = -1 ∧ D i 3 = -D i 2 := by
    have a := h.row_sum i h0
    have b := h.orth i 1 h1
    simp only [pair,Fin.sum_univ_four,h.first,e,r.1,r.2,map_one,map_neg] at b
    exact ⟨by linear_combination (a+b)/2, by linear_combination (a-b)/2⟩
  obtain ⟨w,g⟩ := rows 2 (by decide) (by decide)
  obtain ⟨y,u⟩ := rows 3 (by decide) (by decide)
  have c : D 3 2 = -D 2 2 := by
    have a := h.col 2 (by decide)
    rw [Fin.sum_univ_four,h.top,r.1] at a
    linear_combination a
  refine ⟨D 2 2,h.unit _ _,?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [F,h.first,h.top,e,r.1,r.2,w,g,y,u,c] <;> ring

theorem Standard.canonical (h : Standard D) : ∃ (p q : Equiv.Perm Four) (X : ℂ),
    Phase X ∧ ∀ i j, D (p i) (q j) = 2 * F X i j := by
  obtain ⟨i,j,hi,hj,e⟩ := h.interior
  let p := Equiv.swap (1:Four) i
  let q := Equiv.swap (1:Four) j
  have hp : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi.symm
  have hq : q 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hj.symm
  obtain ⟨X,hx,eq⟩ := (h.permute_zero hp hq).normal (by simp [permute,p,q,e])
  exact ⟨p,q,X,hx,eq⟩

theorem pair_reduction {A B : Mat4} (ha : ON A) (hb : ON B) (h : MU A B) :
    ∃ (T : Mat4) (X : ℂ), Same T A ∧ Phase X ∧ Same (coords B T) (F X) := by
  obtain ⟨U,V,hu,hv,s⟩ := dephase ha hb h
  obtain ⟨p,q,X,hx,e⟩ := s.canonical
  let T : Mat4 := fun j => U (q j)
  have t : Same T U := ⟨q,fun j => Line.refl _⟩
  have g : Same (coords V T) (F X) := by
    refine ⟨p.symm,fun i => ?_⟩
    have a : coords V T i = F X (p.symm i) := by
      funext j
      have eq := e (p.symm i) j
      rw [Equiv.apply_symm_apply,timesTwo] at eq
      exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) eq
    rw [a]
    exact Line.refl _
  exact ⟨T,X,t.trans hu,hx,(hv.symm.in_coords T).trans g⟩

end Physics.Canonical
