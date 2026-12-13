module

public import Physics.Quad
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The binary entropy curve of concurrence

A self-contained convexity proof on the closed interval, including the
two endpoints where we only use continuity. This is the same curve that
occurs in Wootters' two-qubit entanglement of formation.
-/
@[expose] public section
noncomputable section
open Real Set Filter Topology
namespace Physics.Binary

def radius (x : ℝ) := √(1-x^2)
def curve (x : ℝ) := h (radius x)

private def odds (x : ℝ) := log (1+x) - log (1-x)
private def slope (x : ℝ) := x * odds (radius x) / radius x / (2*bit)

variable {x : ℝ}

private lemma rad_info (hx : x ∈ Ioo (0:ℝ) 1) :
    0 < radius x ∧ radius x < 1 ∧ radius x ^ 2 = 1-x^2 := by
  have ht := hx.1
  have hs : 0 < 1-x^2 := by nlinarith [hx.2]
  exact ⟨sqrt_pos.mpr hs,by unfold radius; nlinarith [sq_pos_of_pos ht,sq_sqrt hs.le],sq_sqrt hs.le⟩

private lemma radius_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt radius (-x / radius x) x := by
  have hs : 0 < 1-x^2 := by nlinarith [hx.1,hx.2]
  unfold radius
  convert (((hasDerivAt_pow 2 x).const_sub 1).sqrt hs.ne') using 1
  norm_num
  ring

private lemma h_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt h (-odds x / (2*bit)) x := by
  obtain ⟨hx1,hx2⟩ := hx
  have h1 : 0 < (1+x)/2 := by linarith
  have h2 : (1+x)/2 < 1 := by linarith
  have hh := (hasDerivAt_binEntropy h1.ne' h2.ne).comp x
    (((hasDerivAt_id' x).const_add 1).div_const 2)
  convert hh.div_const bit using 1
  · rfl
  unfold odds
  rw [show 1-(1+x)/2 = (1-x)/2 by ring,
    log_div (by linarith : 1-x ≠ 0) (by norm_num),
    log_div (by linarith : 1+x ≠ 0) (by norm_num)]
  ring

private lemma curve_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt curve (slope x) x := by
  obtain ⟨a,b,_⟩ := rad_info hx
  convert (h_deriv (x := radius x) ⟨a,b⟩).comp x (radius_deriv hx) using 1
  · rfl
  unfold slope
  ring

private lemma odds_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun y => odds (radius y)) (-2 / (x*radius x)) x := by
  obtain ⟨a,b,e⟩ := rad_info hx
  have d := radius_deriv hx
  have p : 0 < 1 + radius x := by linarith
  have q : 0 < 1 - radius x := by linarith
  have xp : 0 < x := hx.1
  convert ((d.const_add 1).log p.ne').sub ((d.const_sub 1).log q.ne') using 1
  all_goals try rfl
  field_simp
  linarith only [e]

private lemma slope_deriv (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt slope ((odds (radius x)-2*radius x)/(radius x^3)/(2*bit)) x := by
  obtain ⟨a,_,e⟩ := rad_info hx
  have xp := hx.1
  convert ((((hasDerivAt_id' x).mul (odds_deriv hx)).div (radius_deriv hx) a.ne').div_const
    (2*bit)) using 1
  all_goals try rfl
  simp only [Pi.mul_apply]
  have hb := bit_pos
  field_simp
  linarith only [congrArg (fun z => z * odds (radius x)) e]

private lemma odds_bound (hx : x ∈ Ioo (0:ℝ) 1) : 2*x ≤ odds x := by
  have A := hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rw [abs_of_pos hx.1];exact hx.2)
  have hp := hx.1
  have B := A.summable.sum_le_tsum {0} (by intro n _; positivity)
  rw [A.tsum_eq] at B
  simpa [odds] using B

private lemma curve_second (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (deriv curve) ((odds (radius x)-2*radius x)/(radius x^3)/(2*bit)) x := by
  apply (slope_deriv hx).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (curve_deriv hy).deriv

theorem curve_convex : ConvexOn ℝ (Icc (0:ℝ) 1) curve := by
  have hc : Continuous curve := by
    unfold curve h radius
    exact (binEntropy_continuous.comp (show Continuous
      (fun x : ℝ => (1+√(1-x^2))/2) by fun_prop)).div_const _
  apply convexOn_of_deriv2_nonneg (convex_Icc _ _) hc.continuousOn
  · rw [interior_Icc]
    exact fun _ hx => (curve_deriv hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    exact fun _ hx => (curve_second hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    change 0 ≤ deriv (deriv curve) x
    rw [(curve_second hx).deriv]
    obtain ⟨a,b,_⟩ := rad_info hx
    have h0 := sub_nonneg.mpr (odds_bound (x := radius x) ⟨a,b⟩)
    have := bit_pos
    positivity

lemma curve_formula (x : ℝ) : curve x = 1-phi (1-x^2) := by
  simp [curve,phi,defect,radius]

/-- Three masses packed into two bins. -/
theorem phi_three {a b c e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (ha' : a ≤ 1) (hb' : b ≤ 1) (hc' : c ≤ 1) (he' : e ≤ 1) (hs : a+b+c ≤ 1+e) :
    phi a + phi b + phi c ≤ 1 + phi e := by
  rcases le_total (a+b) 1 with h|h
  · have H := phi_major (add_nonneg ha hb) hc he h hc' hs le_rfl he'
    rw [phi_one] at H
    linarith only [H,phi_super ha hb (le_refl _) h]
  · have H := phi_major ha hb (sub_nonneg.mpr h) ha' hb'
      (by linarith) le_rfl (by linarith)
    rw [phi_one] at H
    linarith only [H,phi_super (sub_nonneg.mpr h) hc (show a+b-1+c ≤ e by linarith) he']

end Physics.Binary
