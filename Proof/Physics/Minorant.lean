module

public import Physics.BinaryBounds
public import Mathlib.Analysis.Convex.Deriv

/-!
# Polynomial lower bounds for a complementary binary measurement

The sextic is convex on the whole line. The quartic need only hold after
averaging over the two conditional states.
-/
@[expose] public section
noncomputable section
open Real Set
namespace Physics.Binary

/-- Remainder after subtracting the linear part of the power series. -/
def tail (s : ℝ) := phi s - w 0 * s

def gap (c : ℝ) := 1 - phi (c^2) - phi (1-c^2)

def budget (c : ℝ) := max 0 ((1-c)*(6*c-1)/10)

def quart (x : ℝ) := x^2 + (4/15)*x^2*(1-x^2)

def sext (x : ℝ) := (21*x^2 - 8*x^4 + 2*x^6) / 15

lemma phi_est {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1) :
    phi m ≤ m - 11/40*m*(1-m) - 3/20*m^2*(1-m) := by
  have A := mul_le_mul_of_nonneg_right w0 (mul_nonneg hm (sub_nonneg.mpr hm'))
  have B := mul_le_mul_of_nonneg_right (add_le_add w0 w1)
    (mul_nonneg (sq_nonneg m) (sub_nonneg.mpr hm'))
  linarith only [A,B,phi_cubic hm hm']

lemma quart_le_sext (x : ℝ) : quart x ≤ sext x := by
  unfold quart sext
  linarith only [sq_nonneg (x*(1-x^2))]

lemma sext_le_comp {x : ℝ} (hx : x^2 ≤ 1) : sext x ≤ 1 - phi (1-x^2) := by
  have h0 : 0 ≤ 1-x^2 := by linarith
  have h1 : 1-x^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have A := mul_nonneg (sq_nonneg x) h0
  have B := mul_nonneg (sq_nonneg x) (sq_nonneg (1-x^2))
  unfold sext
  linarith only [A,B,phi_est h0 h1]

/-- An anticommuting pair gives an entropy lower bound in terms of the other bias. -/
lemma h_lower {x y : ℝ} (hc : x^2+y^2 ≤ 1) : sext x ≤ h y := by
  have hx : x^2 ≤ 1 := by nlinarith [sq_nonneg y]
  have H := phi_mono (sq_nonneg y) (show y^2 ≤ 1-x^2 by linarith)
    (show 1-x^2 ≤ 1 by nlinarith [sq_nonneg x])
  rw [phi_sq,defect] at H
  linarith only [H,sext_le_comp hx]

private def ds (x : ℝ) := (42*x - 32*x^3 + 12*x^5) / 15
private def dds (x : ℝ) := (42 - 96*x^2 + 60*x^4) / 15

private lemma sext_deriv (x : ℝ) : HasDerivAt sext (ds x) x := by
  unfold sext ds
  convert ((((hasDerivAt_pow 2 x).const_mul 21).sub
      ((hasDerivAt_pow 4 x).const_mul 8)).add
      ((hasDerivAt_pow 6 x).const_mul 2)).div_const 15 using 1
  norm_num
  ring

private lemma ds_deriv (x : ℝ) : HasDerivAt ds (dds x) x := by
  unfold ds dds
  convert ((((hasDerivAt_id' x).const_mul 42).sub
      ((hasDerivAt_pow 3 x).const_mul 32)).add
      ((hasDerivAt_pow 5 x).const_mul 12)).div_const 15 using 1
  norm_num
  ring

theorem sext_convex : ConvexOn ℝ univ sext := by
  have d : deriv sext = ds := funext fun x => (sext_deriv x).deriv
  refine convexOn_of_deriv2_nonneg' convex_univ
    (fun x _ => (sext_deriv x).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [d]
    exact fun x _ => (ds_deriv x).differentiableAt.differentiableWithinAt
  · intro x _
    change 0 ≤ deriv (deriv sext) x
    rw [d,(ds_deriv x).deriv,dds]
    linarith only [sq_nonneg (5*x^2-4)]

lemma conditional_quart {p q x y a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1)
    (ha : x^2 + a^2 ≤ 1) (hb : y^2 + b^2 ≤ 1) :
    quart (p*x+q*y) ≤ p*h a + q*h b := by
  have C : sext (p*x+q*y) ≤ p*sext x+q*sext y :=
    sext_convex.2 (mem_univ x) (mem_univ y) hp hq hs
  exact (quart_le_sext _).trans (C.trans (add_le_add
    (mul_le_mul_of_nonneg_left (h_lower ha) hp)
    (mul_le_mul_of_nonneg_left (h_lower hb) hq)))

lemma gap_ge {c : ℝ} (hc : c^2 ≤ 1) :
    7/10*c^2*(1-c^2) ≤ gap c := by
  have A := phi_est (sq_nonneg c) hc
  have B := phi_est (show 0 ≤ 1-c^2 by linarith) (by nlinarith [sq_nonneg c])
  unfold gap
  linarith only [A,B]

lemma gap_add_ge {c : ℝ} (hc : c^2 ≤ 1) :
    11/40*(1+c^2)*(1-c^2) ≤ gap c + tail (1-c^2) := by
  have A := phi_est (sq_nonneg c) hc
  have B := mul_le_mul_of_nonneg_right w0 (sub_nonneg.mpr hc)
  have C := mul_nonneg (sq_nonneg (c^2)) (sub_nonneg.mpr hc)
  unfold gap tail
  linarith only [A,B,C]

/-- Exact cubic checks. Tangents to x³ at 3/10 and 3/4 suffice. -/
lemma budget_bounds {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) :
    budget c ≤ gap c ∧ 2*budget c ≤ gap c + tail (1-c^2) := by
  have sqc := pow_le_one₀ hc hc' (n := 2)
  have pos := sub_nonneg.mpr hc'
  have e : 0 ≤ 7*c^3 + 7*c^2 - 6*c + 1 := by
    linarith only [mul_nonneg (sq_nonneg (c - 3/10)) (show 0 ≤ c+6/10 by linarith),
      sq_nonneg (c - 411/1400)]
  have f : 0 ≤ 11*c^3 + 11*c^2 - 37*c + 19 := by
    linarith only [mul_nonneg (sq_nonneg (c - 3/4)) (show 0 ≤ c+3/2 by linarith),
      sq_nonneg (c - 295/352)]
  constructor
  · apply le_trans _ (gap_ge sqc)
    exact max_le (by have := sub_nonneg.mpr sqc; positivity)
      (by linarith only [mul_nonneg e pos])
  · apply le_trans _ (gap_add_ge sqc)
    rw [budget,mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    exact max_le (by rw [mul_zero]; have := sub_nonneg.mpr sqc; positivity)
      (by linarith only [mul_nonneg f pos])

end Physics.Binary
