module

public import Physics.Minorant

/-!
# The two parity sectors

Let C be the product of the two X outcomes, oriented to have nonnegative
mean c. Write p and q for its two probabilities. The conditional X means
are u,v, and the conditional ZZ means are s,t. A large v costs t²+v² ≤ 1.
This constraint connects the two inequalities proved here.
-/
@[expose] public section
noncomputable section
namespace Physics.Binary

def surplus (a b c d e : ℝ) : ℝ :=
  1 + phi (e^2) - phi (a^2) - phi (b^2) - phi (c^2) - phi (d^2)

/-- The part of the X entropy deficit not covered by the two fine measurements. -/
def loss (p q u v : ℝ) : ℝ :=
  p*defect u + q*defect v - quart (p*u+q*v) - quart (p*u-q*v)

variable {a b c d e p q u v s t r : ℝ}

lemma quart_sq (x : ℝ) (h : x^2 ≤ 1) : x^2 ≤ quart x := by
  unfold quart
  linarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]

lemma budget_nonneg (x : ℝ) : 0 ≤ budget x := le_max_left _ _

private lemma interp (p q u v : ℝ) (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) :
    p*u^2 + q*v^2 - quart (p*u+q*v) - quart (p*u-q*v) ≤
    u^2*(1-v^2)*(p-2*quart p) + (1-u^2)*v^2*(q-2*quart q) +
      u^2*v^2*(p+q-quart (p+q)-quart (p-q)) := by
  have A := mul_nonneg (sq_nonneg (p^2*u)) (sub_nonneg.mpr hu)
  have B := mul_nonneg (sq_nonneg (q^2*v)) (sub_nonneg.mpr hv)
  unfold quart
  linarith only [A,B]

/-- Bilinear interpolation in u²,v². Three of the four corners are nonpositive. -/
theorem loss_le (hc : 0 ≤ c) (hc' : c ≤ 1) (hp : p = (1+c)/2) (hq : q = (1-c)/2)
    (hu : u^2 ≤ 1) (hv : v^2 ≤ 1) : loss p q u v ≤ budget c * v^2 := by
  have hp₀ : 0 ≤ p := by linarith
  have hq₀ : 0 ≤ q := by linarith
  have hq₁ : q ≤ 1/2 := by linarith
  have corner₁ : p - 2*quart p ≤ 0 := by
    have hp₁ : p^2 ≤ 1 := pow_le_one₀ hp₀ (by linarith)
    nlinarith [quart_sq p hp₁]
  have corner₂ : q - 2*quart q ≤ budget c := by
    apply le_trans _ (le_max_right _ _)
    have hb : 0 ≤ 1/4 - q^2 := by nlinarith
    have ec : (1-c)*(6*c-1)/10 = q-12*q^2/5 := by rw [hq]; ring
    rw [ec,quart]
    linarith only [mul_nonneg (sq_nonneg q) hb]
  have corner₃ : p+q-quart (p+q)-quart (p-q) ≤ 0 := by
    rw [show p+q=1 by linarith, show p-q=c by linarith, show quart 1 = 1 by norm_num [quart]]
    linarith only [quart_sq c (pow_le_one₀ hc hc'), sq_nonneg c]
  have A := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hv)) corner₁
  have B := mul_le_mul_of_nonneg_left corner₂ (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg v))
  have C := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg u) (sq_nonneg v)) corner₃
  have D := mul_nonneg (mul_nonneg (sq_nonneg u) (sq_nonneg v)) (budget_nonneg c)
  unfold loss
  linarith only [A,B,C,D,interp p q u v hu hv,
    mul_le_mul_of_nonneg_left (defect_le hu) hp₀, mul_le_mul_of_nonneg_left (defect_le hv) hq₀]

lemma surplus_easy (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : a^2+c^2 ≤ 1) (hb : b^2+c^2 ≤ 1)
    (hs : a^2+b^2+c^2+d^2 ≤ 1+e^2) (he : e^2 ≤ 1)
    (h : d^2 ≤ e^2) : budget c ≤ surplus a b c d e := by
  have D := phi_major (sq_nonneg a) (sq_nonneg b) (sub_nonneg.mpr h)
    (show a^2 ≤ 1-c^2 by linarith) (by linarith) (by linarith)
    (by nlinarith [sq_nonneg c]) (by linarith [sq_nonneg d])
  have S := phi_super (sq_nonneg d) (sub_nonneg.mpr h) (show d^2+(e^2-d^2) ≤ e^2 by ring_nf; exact le_rfl) he
  apply le_trans (budget_bounds hc hc').1
  unfold gap surplus
  linarith only [D,S]

lemma surplus_hard (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hs : a^2+b^2+c^2+d^2 ≤ 1+e^2)
    (hS : d^2+e^2 ≤ 1+c^2) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hD : d^2-e^2 = r*(1-c^2)) :
    (1-r^2)*budget c ≤ surplus a b c d e := by
  have hc2 : c^2 ≤ 1 := pow_le_one₀ hc hc'
  have hde : e^2 ≤ d^2 := sub_nonneg.mp (hD.symm ▸
    (mul_nonneg hr (sub_nonneg.mpr hc2) : 0 ≤ r*(1-c^2)))
  have E := phi_gap (sq_nonneg e) (sq_nonneg c) hde hc2 hr hr' hS hD le_rfl
  rw [phi_one] at E
  have hsum : a^2+b^2 ≤ (1-c^2)*(1-r) := by linarith only [hs,hD]
  have M := phi_super (sq_nonneg a) (sq_nonneg b) hsum
    (by linarith [mul_nonneg hr (sub_nonneg.mpr hc2), sq_nonneg c])
  have B := phi_scale (sub_nonneg.mpr hc2) (by linarith [sq_nonneg c]) hr hr'
  have F : (1-r)*(gap c + r*tail (1-c^2)) ≤ surplus a b c d e := by
    unfold gap tail surplus
    linarith only [B,E,M]
  apply le_trans _ F
  have ⟨G,H⟩ := budget_bounds hc hc'
  have A := mul_le_mul_of_nonneg_left G (sq_nonneg (1-r))
  have D := mul_le_mul_of_nonneg_left H (mul_nonneg hr (sub_nonneg.mpr hr'))
  linarith only [A,D]

/-- The second conditional ZZ mean supplies precisely the factor needed here. -/
theorem surplus_ge (hc : 0 ≤ c) (hc' : c ≤ 1)
    (ha : a^2+c^2 ≤ 1) (hb : b^2+c^2 ≤ 1)
    (hs : a^2+b^2+c^2+d^2 ≤ 1+e^2) (he : e^2 ≤ 1)
    (hs' : s^2 ≤ 1) (ht : t^2 ≤ 1)
    (hed : e+d = (1+c)*s) (hed' : e-d = (1-c)*t) :
    budget c * (1-t^2) ≤ surplus a b c d e := by
  rcases le_or_gt (d^2) (e^2) with h|h
  · exact le_trans (mul_le_of_le_one_right (budget_nonneg c) (by linarith [sq_nonneg t]))
      (surplus_easy hc hc' ha hb hs he h)
  have hD : d^2-e^2 = -(s*t)*(1-c^2) := by
    calc
      _ = -(e+d)*(e-d) := by ring
      _ = _ := by rw [hed,hed']; ring
  have hr : 0 ≤ -(s*t) := by
    by_contra! hn
    linarith only [h,hD,mul_nonpos_of_nonpos_of_nonneg hn.le (sub_nonneg.mpr (pow_le_one₀ hc hc' (n:=2)))]
  have ht' : (-(s*t))^2 ≤ t^2 := by
    rw [neg_sq,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t) hs'
  have hr' := le_of_sq_le_sq (by rw [one_pow]; exact ht'.trans ht : (-(s*t))^2 ≤ (1:ℝ)^2) zero_le_one
  have hS : d^2+e^2 ≤ 1+c^2 := by
    have A : (e+d)^2 ≤ (1+c)^2 := by
      rw [hed,mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hs'
    have B : (e-d)^2 ≤ (1-c)^2 := by
      rw [hed',mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) ht
    linarith only [A,B]
  rw [mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left ht' 1) (budget_nonneg c))
    (surplus_hard hc hc' hs hS hr hr' hD)

end Physics.Binary
