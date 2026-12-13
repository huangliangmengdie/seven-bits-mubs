module

public import Physics.Mixtures
public import Mathlib.Analysis.Convex.Deriv

/-!
# A concave correction on the probability simplex

In natural-log units the Shannon entropy plus the collision probability is
concave. Along a segment, coordinates vanishing at both ends are constant.
The second derivative on its relative interior is bounded by Cauchy--Schwarz
and the zero-sum condition on the tangent direction.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace Physics.Simplex

variable {ι : Type*} [Fintype ι]

def domain (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

lemma convex_domain : Convex ℝ (domain ι) := by
  intro x hx y hy a b ha hb h
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ←mul_sum,
      hx.2, hy.2, mul_one, h]

def score (p : ι → ℝ) := ∑ i, (negMulLog (p i) + p i ^ 2)

lemma tangent (d : ι → ℝ) (h : ∑ i, d i = 0) :
    2 * ∑ i, (d i)^2 ≤ (∑ i, |d i|)^2 := by
  classical
  have one (i : ι) : 2 * |d i| ≤ ∑ j, |d j| := by
    have e := sum_erase_add univ d (mem_univ i)
    rw [h] at e
    have a := abs_sum_le_sum_abs d (univ.erase i)
    rw [eq_neg_of_add_eq_zero_left e, abs_neg] at a
    rw [← sum_erase_add univ (fun j => |d j|) (mem_univ i)]
    linarith only [a]
  rw [Finset.mul_sum, sq (∑ i, |d i|), Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [←sq_abs (d i),sq,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (one i) (abs_nonneg _)

lemma curvature (p d : ι → ℝ) (hp : p ∈ domain ι)
    (h : ∑ i, d i = 0) (hz : ∀ i, p i = 0 → d i = 0) :
    ∑ i, (2 * (d i)^2 - (d i)^2 / p i) ≤ 0 := by
  have h1 (i : ι) : (√(p i))^2 = p i := sq_sqrt (hp.1 i)
  have h2 (i : ι) : √(p i) * (|d i| / √(p i)) = |d i| := by
    rcases (hp.1 i).eq_or_lt with e|e
    · simp [hz i e.symm]
    · exact mul_div_cancel₀ _ (sqrt_pos.mpr e).ne'
  have u := sum_mul_sq_le_sq_mul_sq univ (fun i => √(p i)) (fun i => |d i|/√(p i))
  simp only [h2,div_pow,sq_abs,h1,hp.2,one_mul] at u
  rw [sum_sub_distrib, ←Finset.mul_sum, sub_nonpos]
  exact (tangent d h).trans u

def path (x y t : ℝ) := (1-t)*x+t*y
def slope (x y t : ℝ) := (-log (path x y t) - 1 + 2*path x y t) * (y-x)
def accel (x y t : ℝ) := 2*(y-x)^2 - (y-x)^2 / path x y t

lemma path_zero {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Set.Ioo (0:ℝ) 1)
    (h : path x y t = 0) : x = 0 ∧ y = 0 := by
  have hp := ht.1
  have hq := sub_pos.mpr ht.2
  unfold path at h
  constructor
  · by_contra! c
    have := hx.lt_of_ne (Ne.symm c)
    linarith only [h,mul_pos hq this,mul_nonneg hp.le hy]
  · by_contra! c
    have := hy.lt_of_ne (Ne.symm c)
    linarith only [h,mul_pos hp this,mul_nonneg hq.le hx]

lemma derivatives {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : t ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (fun s => negMulLog (path x y s) + path x y s ^ 2) (slope x y t) t ∧
    HasDerivAt (slope x y) (accel x y t) t := by
  by_cases z : path x y t = 0
  · obtain ⟨rfl,rfl⟩ := path_zero hx hy ht z
    simp [show slope 0 0 = fun _ => 0 by funext x; simp [slope],path,accel,hasDerivAt_const]
  have p : HasDerivAt (path x y) (y-x) t := by
    convert (((hasDerivAt_id' t).const_sub 1).mul_const x).add
      ((hasDerivAt_id' t).mul_const y) using 1
    · rfl
    ring
  constructor
  · convert ((hasDerivAt_negMulLog z).comp t p).add (p.pow 2) using 1
    · rfl
    unfold slope
    ring
  · convert ((((p.log z).neg.sub_const 1).add (p.const_mul 2)).mul_const (y-x)) using 1
    · rfl
    unfold accel
    ring

theorem concave : ConcaveOn ℝ (domain ι) score := by
  refine ⟨convex_domain, ?_⟩
  intro x hx y hy a b ha hb hab
  let f := fun t : ℝ => score (fun i => path (x i) (y i) t)
  let g := fun t : ℝ => ∑ i, slope (x i) (y i) t
  let k := fun t : ℝ => ∑ i, accel (x i) (y i) t
  have hf : ConcaveOn ℝ (Set.Icc 0 1) f := by
    apply concaveOn_of_hasDerivWithinAt2_nonpos (f':=g) (f'':=k) (convex_Icc _ _)
    · unfold f score path
      fun_prop
    · rw [interior_Icc]
      intro t ht
      have e := HasDerivAt.sum (u:=univ) (fun i _ => (derivatives (hx.1 i) (hy.1 i) ht).1)
      simp only [Finset.sum_fn] at e
      exact e.hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have e := HasDerivAt.sum (u:=univ) (fun i _ => (derivatives (hx.1 i) (hy.1 i) ht).2)
      simp only [Finset.sum_fn] at e
      exact e.hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      refine curvature (fun i => path (x i) (y i) t) (fun i => y i-x i) ?_ ?_ ?_
      · exact (convex_domain) hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _)
      · rw [sum_sub_distrib, hx.2, hy.2, sub_self]
      · intro i hi
        obtain ⟨a',b'⟩ := path_zero (hx.1 i) (hy.1 i) ht hi
        rw [a',b', sub_self]
  have e := hf.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa [f,path,show 1-b=a by linarith,Pi.smul_def,Pi.add_def] using e

end Physics.Simplex
