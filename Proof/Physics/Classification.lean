module

public import Physics.EdgeRays

/-! # Completing a pair of unbiased bases

Any two extra mutually unbiased bases must use different perfect
matchings. At least one tests the free phase of the original pair,
forcing it to be real.
-/
@[expose] public section
noncomputable section
open Complex (normSq)
open scoped ComplexConjugate
namespace Physics.Canonical
open Density (family)
variable {A B C : Mat4} {X : ℂ}

lemma MU.distinct (h : MU A B) (ha : ON A) (cb : Same A C) (db : Same B C) : False := by
  obtain ⟨p,hp⟩ := db.trans cb.symm
  have e := same_line_pair (hp 0) (Line.refl (A (p 0)))
  rw [h.symm,ha,ite_eq_left rfl] at e
  norm_num at e

theorem extra (ha : ON A) (hb : ON B) (h : MU A B)
    (ai : MU A (family 0)) (af : MU A (F X))
    (bi : MU B (family 0)) (bf : MU B (F X)) :
    ∃ b : Fin 5, 2 ≤ b ∧ Same A (family b) := by
  have u := ha.in_coords vertices_on
  have v := hb.in_coords vertices_on
  have p := thin_partner v (fun i => (row_constraints bi bf i).sparse) (h.in_coords vertices_on)
  have all (i : Four) := edge_row (u.row i) (row_constraints ai af i) (p i)
  obtain ⟨b,k,lb,hk⟩ := all 0
  refine ⟨b,lb,Same.out_coords (Same.of_rows u ?_) vertices_on⟩
  intro i
  obtain ⟨c,j,_,hj⟩ := all i
  refine ⟨j,?_⟩
  suffices c = b by rwa [←this]
  by_contra ne
  have eq := same_line_pair hj hk
  rw [u,(canonical_family.unbiased c b ne).in_coords vertices_on] at eq
  split at eq <;> norm_num at eq

lemma phase_test (hx : Phase X) {b : Fin 5} (h : 3 ≤ b) (u : MU (F X) (family b)) :
    Sign X := by
  apply hx.sign_iff.mpr
  have e := u 2 0
  rw [Phase,Complex.normSq_apply] at hx
  rcases (show b=3 ∨ b=4 by omega) with rfl|rfl <;>
    norm_num [F,family,Density.angle,J,K,pair,Fin.sum_univ_four,map_ofNat,
      Complex.normSq_apply,Complex.mul_re,Complex.mul_im] at e <;>
    linarith only [hx,e]

lemma phase_real (hx : Sign X) : Same (F X) (family 1) := by
  rcases hx with rfl|rfl
  · refine ⟨Equiv.swap 2 3,fun i => ⟨1,by simp [Phase],?_⟩⟩
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [family,F,Density.pivot,Equiv.swap_apply_def]
  · have e : family 1 = F (-1) := by
      change F _ = _
      rw [Density.pivot]
    rw [e]
    exact Same.refl _


variable {α : Type*} {U : α → Mat4}

lemma Family.normalize (h : Family U) {T : Mat4} (ht : ON T) :
    Family (fun i => coords (U i) T) :=
  ⟨fun i => (h.orth i).in_coords ht,fun i j ne => (h.unbiased i j ne).in_coords ht⟩

lemma two_extras {a b c d : α} (h : Family U)
    (ha : Same (U a) (family 0)) (hb : Same (U b) (F X)) (hx : Phase X)
    (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) (cd : c ≠ d) :
    Sign X := by
  have ai := (ha.symm.unbiased (h.unbiased c a ca).symm).symm
  have af := (hb.symm.unbiased (h.unbiased c b cb).symm).symm
  have bi := (ha.symm.unbiased (h.unbiased d a da).symm).symm
  have bf := (hb.symm.unbiased (h.unbiased d b db).symm).symm
  obtain ⟨i,hi,si⟩ := extra (h.orth c) (h.orth d) (h.unbiased c d cd) ai af bi bf
  obtain ⟨j,hj,sj⟩ := extra (h.orth d) (h.orth c) (h.unbiased d c cd.symm) bi bf ai af
  have ij : i ≠ j := by
    rintro rfl
    exact (h.unbiased c d cd).distinct (h.orth c) si sj
  rcases (show 3 ≤ i ∨ 3 ≤ j by omega) with g|g
  · exact phase_test hx g (si.symm.unbiased af).symm
  exact phase_test hx g (sj.symm.unbiased bf).symm

theorem classification (h : Family U) (a b c d : α)
    (ab : a ≠ b) (ca : c ≠ a) (cb : c ≠ b) (da : d ≠ a) (db : d ≠ b) (cd : c ≠ d) :
    ∃ (T : Mat4) (label : α → Fin 5), ON T ∧ Function.Injective label ∧
      ∀ i, Same (coords (U i) T) (family (label i)) := by
  obtain ⟨T,X,ta,hx,xb⟩ := pair_reduction (h.orth a) (h.orth b) (h.unbiased a b ab)
  let W := fun i => coords (U i) T
  have ton := ta.orth (h.orth a)
  have g : Family W := h.normalize ton
  have zero : Same (W a) (family 0) := ton.self_coords ▸ ta.symm.in_coords T
  have one := two_extras (U:=W) g zero xb hx ca cb da db cd
  have goal (i : α) : ∃ j, Same (W i) (family j) := by
    by_cases ia : i = a
    · exact ⟨0,ia.symm ▸ zero⟩
    by_cases ib : i = b
    · subst i
      exact ⟨1,xb.trans (phase_real one)⟩
    obtain ⟨k,ka,kb,ik⟩ : ∃ k, k ≠ a ∧ k ≠ b ∧ i ≠ k := by
      by_cases ic : i=c
      · exact ⟨d,da,db,ic.symm ▸ cd⟩
      exact ⟨c,ca,cb,ic⟩
    have qi (x : α) (ne : x ≠ a) := (zero.symm.unbiased (g.unbiased x a ne).symm).symm
    have qf (x : α) (ne : x ≠ b) := (xb.symm.unbiased (g.unbiased x b ne).symm).symm
    obtain ⟨j,_,eq⟩ := extra (g.orth i) (g.orth k) (g.unbiased i k ik)
      (qi i ia) (qf i ib) (qi k ka) (qf k kb)
    exact ⟨j,eq⟩
  choose label hs using goal
  refine ⟨T,label,ton,?_,hs⟩
  intro i j e
  by_contra ne
  exact (g.unbiased i j ne).distinct (g.orth i) (hs i) (by rw [e];exact hs j)

end Physics.Canonical
