module

public import Physics.Coordinates

/-! # The order-four Hadamard reduction, first step

Dephase the relative matrix with row and column phases. All entries of
twice the new matrix have modulus one, with first row and column all one.
-/
@[expose] public section
noncomputable section
open Finset
open Complex (normSq normSq_mul normSq_ofNat)
open scoped ComplexConjugate Matrix
namespace Physics.Canonical

def timesTwo (A B : Mat4) : Mat4 := fun i j => 2 * pair (B i) (A j)

structure Standard (D : Mat4) : Prop where
  unit : ∀ i j, Phase (D i j)
  top : ∀ j, D 0 j = 1
  first : ∀ i, D i 0 = 1
  orth : ∀ i j, i ≠ j → pair (D i) (D j) = 0
  col : ∀ j, j ≠ 0 → ∑ i, D i j = 0

variable {A B : Mat4} {D : Mat4}

lemma timesTwo_unit (h : MU A B) (i j : Four) : Phase (timesTwo A B i j) := by
  rw [timesTwo,Phase,normSq_mul,normSq_ofNat,h.symm]
  norm_num

lemma standard_of (ha : ON A) (hb : ON B) (h : MU A B)
    (ht : ∀ j, timesTwo A B 0 j = 1) (hf : ∀ i, timesTwo A B i 0 = 1) :
    Standard (timesTwo A B) := by
  refine ⟨timesTwo_unit h, ht, hf, ?_, ?_⟩
  · intro i j ne
    change pair ((2:ℂ) • coords B A i) ((2:ℂ) • coords B A j) = 0
    rw [pair_scale,ha.pair_coords,hb,ite_eq_right ne,mul_zero]
  · intro j ne
    have he := congrArg (fun M : Density.DM => M 0 j) (hb.in_coords ha).reverse
    have eq : ∑ i, conj (coords B A i 0) * coords B A i j = 0 := by
      simpa [mat,Matrix.mul_apply,ne.symm] using he
    have ef (i : Four) : coords B A i 0 = 1/2 := by
      have s : 2 * coords B A i 0 = 1 := hf i
      linear_combination s/2
    have eb : (1/2:ℂ) * (∑ i, coords B A i j) = 0 := by
      rw [mul_sum]
      simpa [ef,map_ofNat] using eq
    change ∑ i, 2 * coords B A i j = 0
    rw [←mul_sum]
    linear_combination 4 * eb

lemma Standard.sum (h : Standard D) (i : Four) (ne : i ≠ 0) : ∑ j, D i j = 0 := by
  simpa [pair,h.top] using h.orth i 0 ne

lemma dephase (ha : ON A) (hb : ON B) (h : MU A B) :
    ∃ T U : Mat4, Same T A ∧ Same U B ∧ Standard (timesTwo T U) := by
  let d := timesTwo A B
  have hd : ∀ i j, Phase (d i j) := timesTwo_unit h
  let e := fun j => conj (d 0 0) * d 0 j
  let T : Mat4 := fun j => e j • A j
  let U : Mat4 := fun i => conj (d i 0) • B i
  have u : Same U B := ⟨Equiv.refl _, fun i => ⟨_,ph_conj (hd i 0),rfl⟩⟩
  have t : Same T A := ⟨Equiv.refl _, fun j =>
    ⟨_,ph_mul (ph_conj (hd 0 0)) (hd 0 j),rfl⟩⟩
  have a (i j : Four) : timesTwo T U i j = conj (e j) * (conj (d i 0) * d i j) := by
    change 2 * pair (conj (d i 0) • B i) (e j • A j) =
      conj (e j) * (conj (d i 0) * (2 * pair (B i) (A j)))
    rw [pair_scale]
    ring
  refine ⟨T,U,t,u,standard_of (t.orth ha) (u.orth hb)
    (t.unbiased (u.unbiased h.symm).symm) ?_ ?_⟩
  · intro j
    rw [a]
    exact (ph_mul (ph_conj (hd 0 0)) (hd 0 j)).inv
  · intro i
    rw [a,(hd i 0).inv,show e 0=1 from (hd 0 0).inv,map_one,mul_one]

/-- A vanishing sum of four complex units contains an antipodal pair. -/
lemma opposite {a b c : ℂ} (ha : Phase a) (hb : Phase b) (hc : Phase c)
    (h : 1 + a + b + c = 0) : a = -1 ∨ b = -1 ∨ c = -1 := by
  have e := congrArg (starRingEnd ℂ) h
  simp only [map_add,map_one,map_zero] at e
  have m : (a+1)*(b+1)*(c+1) = 0 := by
    linear_combination h + a*b*c*e - b*c*ha.inv - a*c*hb.inv - a*b*hc.inv
  simpa only [mul_eq_zero,add_eq_zero_iff_eq_neg,or_assoc] using m

lemma Standard.alternatives (h : Standard D) (i : Four) (ne : i ≠ 0) :
    D i 1 = -1 ∨ D i 2 = -1 ∨ D i 3 = -1 := by
  apply opposite (h.unit _ _) (h.unit _ _) (h.unit _ _)
  simpa [Fin.sum_univ_four,h.first] using h.sum i ne

def permute (D : Mat4) (p q : Equiv.Perm Four) : Mat4 := fun i j => D (p i) (q j)

lemma Standard.permute_zero (h : Standard D) {p q : Equiv.Perm Four}
    (hp : p 0 = 0) (hq : q 0 = 0) : Standard (permute D p q) := by
  refine ⟨fun _ _ => h.unit _ _,fun j => by simp [permute,hp,h.top],
    fun i => by simp [permute,hq,h.first],?_,?_⟩
  · intro i j ij
    exact (Equiv.sum_comp q (fun k => D (p i) k * conj (D (p j) k))).trans
      (h.orth _ _ (p.injective.ne ij))
  · intro j hj
    exact (Equiv.sum_comp p (fun i => D i (q j))).trans (h.col _ (by
      intro e;exact hj (q.injective (e.trans hq.symm))))

end Physics.Canonical
