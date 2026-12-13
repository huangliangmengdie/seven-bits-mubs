module

public import Physics.Moment

/-!
# A scalar bound for any distribution on four points

We use all three binary splittings of a row. There is no need to divide
by a bias-dependent quantity at a boundary of the probability simplex.
-/
@[expose] public section
noncomputable section
open Real
namespace Physics.Fourier
open Binary Blocks

def sh (a b c d : ℝ) :=
  (negMulLog a + negMulLog b + negMulLog c + negMulLog d) / bit

section
variable {a b c d x y z : ℝ}

lemma diff_sq (ha : 0 ≤ a) (hb : 0 ≤ b) (hn : a+b=1) : (a-b)^2 ≤ 1 :=
  square_of_abs (abs_le.mpr ⟨by linarith,by linarith⟩)

lemma cond_pair (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ u : ℝ, u^2 ≤ 1 ∧ (a+b)*u = a-b ∧
      negMulLog a + negMulLog b = negMulLog (a+b) + (a+b)*binEntropy ((1+u)/2) := by
  let u := (a-b)/(a+b)
  have E : (a+b)*u = a-b := by
    rcases (add_nonneg ha hb).eq_or_lt with h|h
    · rw [← h,zero_mul];linarith
    exact mul_div_cancel₀ _ h.ne'
  have U : u^2 ≤ 1 := by
    rcases (add_nonneg ha hb).eq_or_lt with h|h
    · simp [u,← h]
    exact square_of_abs (abs_le.mpr
      ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩)
  refine ⟨u,U,E,?_⟩
  have C := chain_pair (a+b) u
  rw [show (a+b)*((1+u)/2)=a by linarith only [E],
      show (a+b)*(1-(1+u)/2)=b by linarith only [E]] at C
  exact C

lemma split_sh (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d) :
    ∃ u v : ℝ, u^2 ≤ 1 ∧ v^2 ≤ 1 ∧
      (a+b)*u=(y+z)/2 ∧ (c+d)*v=(y-z)/2 ∧
      sh a b c d = h x + (a+b)*h u + (c+d)*h v := by
  obtain ⟨u,hu,eu,cu⟩ := cond_pair ha hb
  obtain ⟨v,hv,ev,cv⟩ := cond_pair hc hd
  refine ⟨u,v,hu,hv,by linarith,by linarith,?_⟩
  unfold sh h
  rw [add_assoc (_+_),cu,cv,binEntropy_eq_negMulLog_add_negMulLog_one_sub ((1+x)/2),
    show (1+x)/2=a+b by linarith,show 1-(a+b)=c+d by linarith]
  ring

lemma defect_quartic (hx : x^2 ≤ 1) : defect x ≤ x^2-11/40*x^2*(1-x^2) := by
  have H := phi_est (sq_nonneg x) hx
  rw [phi_sq] at H
  linarith only [H,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx),
    mul_nonneg (sq_nonneg (x^2)) (sub_nonneg.mpr hx)]

lemma axis (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d) :
    2*x*y*z-x^2*(y^2+z^2)+11/40*slack x ≤
      (1-x^2)*(energy x y z - (2-sh a b c d)) := by
  obtain ⟨u,v,hu,hv,eu,ev,e⟩ := split_sh ha hb hc hd hn hx hy hz
  let p := a+b
  let q := c+d
  have hp : 0 ≤ p := add_nonneg ha hb
  have hq : 0 ≤ q := add_nonneg hc hd
  have hs : p+q = 1 := by unfold p q; linarith
  have hx' : x = p-q := by unfold p q; linarith
  have h1 : x^2 ≤ 1 := hx' ▸ diff_sq hp hq hs
  have l : 1-x^2 = 4*p*q := by
    rw [hx']; linarith only [show (p+q)^2=1 by rw [hs,one_pow]]
  have E : (1-x^2)*(p*u^2+q*v^2)=y^2+z^2-2*x*y*z := by
    calc
      _ = 4*q*(p*u)^2+4*p*(q*v)^2 := by rw [l];ring
      _ = _ := by
        rw [show p*u=(y+z)/2 from eu,show q*v=(y-z)/2 from ev]
        linarith only [congrArg (fun r => r*(y^2+z^2)) hs,
          congrArg (fun r => r*y*z) hx']
  have H : 2-sh a b c d ≤ x^2-11/40*x^2*(1-x^2)+p*u^2+q*v^2 := by
    have H1 := defect_quartic h1
    have H2 := mul_le_mul_of_nonneg_left (defect_le hu) hp
    have H3 := mul_le_mul_of_nonneg_left (defect_le hv) hq
    unfold defect at H1 H2 H3
    change sh a b c d = h x + p*h u + q*h v at e
    linarith only [H1,H2,H3,e,hs]
  unfold energy slack
  linarith only [E,mul_le_mul_of_nonneg_left H (sub_nonneg.mpr h1)]

lemma bias_fit (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) : x^2 ≤ 1 := by
  rw [show x=a+b-(c+d) by linarith]
  exact diff_sq (add_nonneg ha hb) (add_nonneg hc hd) (by linarith)

lemma feasible (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d) :
    0 ≤ 1-energy x y z+2*x*y*z ∧ 0 ≤ (1-energy x y z)^2+8*x*y*z-4*pairs x y z := by
  have A : 0 ≤ 16*(a*b*c+a*b*d+a*c*d+b*c*d) := by positivity
  have B : 0 ≤ 256*a*b*c*d := by positivity
  rw [show a=(1+x+y+z)/4 by linarith,show b=(1+x-y-z)/4 by linarith,
    show c=(1-x+y-z)/4 by linarith,show d=(1-x-y+z)/4 by linarith] at A B
  unfold energy pairs
  exact ⟨by linarith only [A],by linarith only [B]⟩

/-- For one arbitrary four-outcome distribution. The correction can have either sign. -/
theorem scalar_strong (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d) :
    2-energy x y z+correction x y z + (slack x+slack y+slack z)/120 ≤ sh a b c d := by
  have H1 := bias_fit ha hb hc hd hn hx
  have H2 := bias_fit ha hc hd hb (by linarith) (show y = _ by linarith)
  have H3 := bias_fit ha hd hb hc (by linarith) (show z = _ by linarith)
  have L : energy x y z ≤ 3 := by unfold energy; linarith only [H1,H2,H3]
  rcases L.eq_or_lt with he|hl
  · have he' := he
    unfold energy at he'
    have a1 : x^2=1 := by linarith
    have b1 : y^2=1 := by linarith
    have c1 : z^2=1 := by linarith
    have hxyz : x*y*z ≤ 1 := by
      apply le_of_sq_le_sq _ zero_le_one
      rw [mul_pow,mul_pow,a1,b1,c1];norm_num
    have hnsh : 0 ≤ sh a b c d :=
      div_nonneg (add_nonneg (add_nonneg (add_nonneg
        (negMulLog_nonneg ha (by linarith)) (negMulLog_nonneg hb (by linarith)))
        (negMulLog_nonneg hc (by linarith))) (negMulLog_nonneg hd (by linarith))) bit_pos.le
    rw [he,correction,pairs,slack,slack,slack,a1,b1,c1]
    linarith only [hxyz,hnsh]
  obtain ⟨i,j⟩ := feasible ha hb hc hd hn hx hy hz
  have W := weighted_correction hl.le i j
  have A := axis ha hb hc hd hn hx hy hz
  have B := axis ha hc hd hb (by linarith) (x:=y) (y:=z) (z:=x)
    (by linarith) (by linarith) (by linarith)
  have C := axis ha hd hb hc (by linarith) (x:=z) (y:=x) (z:=y)
    (by linarith) (by linarith) (by linarith)
  rw [show sh a c d b = sh a b c d by unfold sh;ring] at B
  rw [show sh a d b c = sh a b c d by unfold sh;ring] at C
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
  have Z := mul_nonneg (show 0 ≤ energy x y z by unfold energy;positivity)
    (show 0 ≤ slack x+slack y+slack z by unfold slack;positivity)
  unfold correction pairs energy at W ⊢
  unfold energy at Z
  unfold energy at A B C
  linarith only [A,B,C,W,Z]

theorem scalar (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hx : x=a+b-c-d) (hy : y=a-b+c-d) (hz : z=a-b-c+d) :
    2-energy x y z+correction x y z ≤ sh a b c d :=
  le_trans (le_add_of_nonneg_right (by unfold slack; positivity))
    (scalar_strong ha hb hc hd hn hx hy hz)

end
end Physics.Fourier
