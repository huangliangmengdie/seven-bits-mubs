module

public import Physics.Triples

/-!
# A quartic correction to the collision estimate in dimension four

For the three nontrivial Fourier coefficients of a four-outcome distribution,
the correction T = 3xyz - (x²y² + y²z² + z²x²) need not be positive.
This module supplies the algebraic estimate behind the scalar entropy bound.
-/
@[expose] public section
noncomputable section
namespace Physics.Fourier

def energy (x y z : ℝ) := x^2+y^2+z^2
def pairs (x y z : ℝ) := x^2*y^2+y^2*z^2+z^2*x^2
def correction (x y z : ℝ) := 3*x*y*z-pairs x y z
def slack (x : ℝ) := x^2*(1-x^2)^2

lemma pairs_nonneg (x y z : ℝ) : 0 ≤ pairs x y z := by unfold pairs;positivity

lemma cauchy (x y z : ℝ) :
    9*(x*y*z)^2 ≤ energy x y z * pairs x y z := by
  unfold energy pairs
  linarith only [sq_nonneg (x*(y^2-z^2)),sq_nonneg (y*(z^2-x^2)),sq_nonneg (z*(x^2-y^2))]

lemma amgm (x y z t : ℝ) : 4*t*(x*y*z) ≤ pairs x y z + t^4 := by
  have E : (4*t*(x*y*z))^2 ≤ (pairs x y z + t^4)^2 := by
    have h : 4 * ((x*y)^2 * (y*z)^2 * ((z*x)^2*t^4)) ≤
        ((x*y)^2+(y*z)^2)^2 * ((z*x)^2+t^4)^2 / 4 := by
      have h1 : 4*((x*y)^2 * (y*z)^2) ≤ ((x*y)^2+(y*z)^2)^2 := by
        linarith only [sq_nonneg ((x*y)^2-(y*z)^2)]
      have h2 : 4*((z*x)^2*t^4) ≤ ((z*x)^2+t^4)^2 := by
        linarith only [sq_nonneg ((z*x)^2-t^4)]
      linarith only [mul_le_mul h1 h2 (by positivity) (sq_nonneg _)]
    have h3 : 4*(((x*y)^2+(y*z)^2)*((z*x)^2+t^4)) ≤ (pairs x y z + t^4)^2 := by
      unfold pairs
      linarith only [sq_nonneg ((x*y)^2+(y*z)^2-((z*x)^2+t^4))]
    have h4 : ((4*t*(x*y*z))^2)^2 ≤ ((pairs x y z + t^4)^2)^2 := by
      linarith only [h,pow_le_pow_left₀ (by positivity) h3 2]
    exact le_of_sq_le_sq h4 (sq_nonneg _)
  exact le_of_sq_le_sq E (add_nonneg (pairs_nonneg _ _ _) (by positivity))

private lemma small {s p q : ℝ} (hs : 0 ≤ s) (hu : s ≤ 3/5) (hq : 0 ≤ q)
    (h : 9*p^2 ≤ s*q) :
    12*(1-s)*p ≤ s*(1-s)^2+(1+7*(1-s))*q+3*p^2 := by
  rcases hs.eq_or_lt with e|e
  · rw [← e,zero_mul] at h
    have hp : p = 0 := by nlinarith
    rw [hp,← e]; linarith
  apply le_of_mul_le_mul_left _ e
  have A := mul_le_mul_of_nonneg_left h (show 0 ≤ 1+7*(1-s) by linarith)
  linarith only [A,sq_nonneg (s*(1-s)-6*p),
    mul_nonneg (show 0 ≤ 36-60*s by linarith) (sq_nonneg p)]

private lemma middle {s p q : ℝ} (hs : 3/5 ≤ s) (hu : s ≤ 1)
    (h : ∀ t : ℝ, 4*t*p ≤ q+t^4) :
    12*(1-s)*p ≤ s*(1-s)^2+(1+7*(1-s))*q+3*p^2 := by
  let a := 1-s
  let b := 1+7*a
  have ha : 0 ≤ a := sub_nonneg.mpr hu
  have hb : 0 < b := by unfold b; positivity
  have hc : 81*a^2 ≤ s*b^3 := by
    have A : 147*a^2 ≤ b^3 := by unfold b;linarith only [ha,pow_nonneg ha 3]
    linarith only [mul_le_mul hs A (by positivity) (by linarith : 0 ≤ s),sq_nonneg a]
  have H := mul_le_mul_of_nonneg_left (h (3*a/b)) hb.le
  have L : b*(3*a/b)^4 ≤ s*a^2 := by
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg a)]
  have k : b*(4*(3*a/b)*p) = 12*a*p := by field_simp;ring
  rw [k,mul_add] at H
  change 12*a*p ≤ s*a^2+b*q+3*p^2
  linarith only [H,L,sq_nonneg p]

private lemma below_one {x y z : ℝ} (h : energy x y z ≤ 1) :
    4*(1-energy x y z)*correction x y z ≤ slack x+slack y+slack z := by
  let s := energy x y z
  let p := x*y*z
  let q := pairs x y z
  have L : 12*(1-s)*p ≤ s*(1-s)^2+(1+7*(1-s))*q+3*p^2 := by
    rcases le_total s (3/5) with h1|h1
    · exact small (by unfold s energy;positivity) h1 (pairs_nonneg _ _ _) (cauchy x y z)
    · exact middle h1 h (amgm x y z)
  unfold s p q energy pairs at L
  unfold correction pairs energy slack
  linarith only [L]

lemma weighted_correction {x y z : ℝ} (hu : energy x y z ≤ 3)
    (h3 : 0 ≤ 1-energy x y z+2*x*y*z)
    (h4 : 0 ≤ (1-energy x y z)^2+8*x*y*z-4*pairs x y z) :
    (1-energy x y z)*correction x y z ≤ (slack x+slack y+slack z)/4 := by
  rcases le_total (energy x y z) 1 with h|h
  · linarith only [below_one h]
  have ht : 0 ≤ correction x y z := by
    unfold correction
    linarith only [h3,h4,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu)]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) ht).trans
    (by unfold slack; positivity)

end Physics.Fourier
