module

public import Physics.Plane

/-!
# Two-sparse bases and their unbiased partners

A unitary matrix with at most two occupied entries in each row has the
same property in each column. Cauchy--Schwarz then bounds every coordinate
of a vector unbiased to it by 1/√2 in modulus.
-/
@[expose] public section
noncomputable section
open Finset
open Complex (normSq normSq_nonneg normSq_pos normSq_eq_zero sq_norm)
open scoped ComplexConjugate Matrix
namespace Physics.Canonical

variable {A B : Mat4} {v w : State}

lemma second_site {k : Four} (e : pair v w = 0) (a : v k ≠ 0) (b : w k ≠ 0) :
    ∃ j, j ≠ k ∧ v j ≠ 0 ∧ w j ≠ 0 := by
  by_contra! contra
  rw [pair,sum_eq_single_of_mem k (mem_univ k)] at e
  · exact mul_ne_zero a (by simpa using b : conj (w k) ≠ 0) e
  · intro i _ ne
    by_cases h : v i = 0
    · rw [h,zero_mul]
    rw [contra i ne h,map_zero,mul_zero]

lemma two_mass (h : Normalized v) {k j : Four} (ne : k ≠ j)
    (s : ∀ i, i ≠ k → i ≠ j → v i = 0) :
    normSq (v k)+normSq (v j) = 1 := by
  have e : ∑ i ∈ ({k,j} : Finset Four), prob v i = ∑ i, prob v i := by
    apply sum_subset (subset_univ _)
    intro i _ a
    simp only [mem_insert,mem_singleton,not_or] at a
    simp [prob,s _ a.1 a.2]
  rw [sum_pair ne] at e
  exact e.trans h

def active (A : Mat4) (k : Four) := univ.filter (fun i => A i k ≠ 0)

lemma active_entry {k i : Four} (h : i ∈ active A k) : A i k ≠ 0 := (mem_filter.mp h).2

lemma thin_column (ha : ON A) (hs : ∀ i, Sparse (A i)) (k : Four) :
    (active A k).card ≤ 2 := by
  by_cases h : (active A k).card ≤ 1
  · exact h.trans (by decide)
  have hn := lt_of_not_ge h
  obtain ⟨i,hi⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) hn)
  obtain ⟨l,hl,li⟩ := exists_mem_ne hn i
  obtain ⟨j,jk,q,_⟩ := second_site ((ha i l).trans (ite_eq_right li.symm))
    (active_entry hi) (active_entry hl)
  have lock (m : Four) (hm : m ∈ active A k) : A m j ≠ 0 := by
    by_cases im : i = m
    · exact im ▸ q
    obtain ⟨z,zk,zi,zm⟩ := second_site ((ha i m).trans (ite_eq_right im))
      (active_entry hi) (active_entry hm)
    have zj : z = j := by
      by_contra ne
      exact zi (hs i k j jk.symm (active_entry hi) q z zk ne)
    exact zj ▸ zm
  have weight (m : Four) (hm : m ∈ active A k) :
      normSq (A m k)+normSq (A m j) = 1 :=
    two_mass (ha.row m) jk.symm (hs m k j jk.symm (active_entry hm) (lock m hm))
  have w : ((active A k).card : ℝ) ≤ 1+1 := by
    calc
      _ = ∑ m ∈ active A k, (normSq (A m k)+normSq (A m j)) := by
        rw [sum_congr rfl weight]; simp
      _ ≤ ∑ m, (normSq (A m k)+normSq (A m j)) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ =>
          add_nonneg (normSq_nonneg _) (normSq_nonneg _))
      _ = 1+1 := by rw [sum_add_distrib,ha.column,ha.column]
  norm_num at w
  exact w

lemma resolve (ha : ON A) (B : Mat4) (l k : Four) :
    B l k = ∑ i ∈ active A k, pair (B l) (A i) * A i k := by
  have e : mat (coords B A) * mat A = mat B := by
    rw [coords_matrix, Matrix.mul_assoc,ha.reverse,Matrix.mul_one]
  change mat B l k = _
  rw [←e,Matrix.mul_apply]
  symm
  refine sum_subset (f:=fun i => pair (B l) (A i) * A i k) (subset_univ _) ?_
  intro i _ g
  simp [active] at g
  rw [g,mul_zero]

theorem thin_partner (ha : ON A) (hs : ∀ i, Sparse (A i)) (hb : MU B A) (l k : Four) :
    normSq (B l k) ≤ 1/2 := by
  let S := active A k
  have eq : (∑ i ∈ S, ‖pair (B l) (A i)‖^2) ≤ 1/2 := by
    have c : (S.card:ℝ) ≤ 2 := by exact_mod_cast thin_column ha hs k
    simp only [sq_norm,fun i => hb l i,sum_const,nsmul_eq_mul]
    linarith
  have q : ∑ i ∈ S, ‖A i k‖^2 ≤ 1 := by
    simp only [sq_norm]
    exact le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ => normSq_nonneg _)) (ha.column k).le
  rw [←sq_norm,resolve ha B l k]
  have e := norm_sum_le S (fun i => pair (B l) (A i) * A i k)
  apply le_trans (pow_le_pow_left₀ (norm_nonneg _) e 2)
  simp only [norm_mul]
  apply le_trans (sum_mul_sq_le_sq_mul_sq S (fun i => ‖pair (B l) (A i)‖)
    (fun i => ‖A i k‖))
  exact le_trans (mul_le_mul eq q (sum_nonneg (fun _ _ => sq_nonneg _)) (by norm_num))
    (by norm_num)

theorem split_evenly (hv : Normalized v) (hs : Sparse v)
    (hp : ∀ i, normSq (v i) ≤ 1/2) :
    ∃ i j, i < j ∧ normSq (v i) = 1/2 ∧ normSq (v j) = 1/2 ∧
      ∀ k, k ≠ i → k ≠ j → v k = 0 := by
  obtain ⟨i,hi⟩ := hv.exists_pos
  obtain ⟨j,ji,hj⟩ : ∃ j, j ≠ i ∧ v j ≠ 0 := by
    by_contra! g
    have a := hv
    rw [Normalized,sum_eq_single_of_mem i (mem_univ i)] at a
    · unfold prob at a
      linarith only [a,hp i]
    · intro j _ ne
      simp [prob,g j ne]
  have s := hs i j ji.symm (normSq_pos.mp hi) hj
  have m := two_mass hv ji.symm s
  have a : normSq (v i) = 1/2 := by linarith only [hp i,hp j,m]
  have b : normSq (v j) = 1/2 := by linarith only [hp i,hp j,m]
  rcases lt_or_gt_of_ne ji with g|g
  · exact ⟨j,i,g,b,a,fun k x y => s k y x⟩
  exact ⟨i,j,g,a,b,s⟩

end Physics.Canonical
