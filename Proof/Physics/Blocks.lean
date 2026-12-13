module

public import Physics.Core

/-! # Two-outcome blocks and binary conditional entropy -/
@[expose] public section
noncomputable section
open Real Set
open scoped ComplexConjugate
namespace Physics
open Complex (normSq normSq_nonneg normSq_add normSq_sub normSq_mul normSq_div normSq_ofNat)
open Binary

def info (v : State) := H v / bit

def h4 (a b c d : ℂ) : ℝ :=
  (negMulLog (normSq a) + negMulLog (normSq b) +
   negMulLog (normSq c) + negMulLog (normSq d)) / bit

theorem info_coords (v : State) : info v = h4 (v 0) (v 1) (v 2) (v 3) := by
  simp only [info,H,entropy,prob,Fin.sum_univ_four,h4,negMulLog_def]
  ring

lemma h4_vec (a b c d : ℂ) : info ![a,b,c,d] = h4 a b c d :=
  info_coords _

lemma h4_neg (a b c d : ℂ) :
    h4 a (-b) (-c) (-d) = h4 a b c d := by simp [h4]

lemma h4_swap (a b c d : ℂ) : h4 a b c d = h4 c d a b := by unfold h4; ring

lemma h4_reverse (a b c d : ℂ) : h4 b a d c = h4 a b c d := by unfold h4; ring

lemma h4_first (a b c d : ℂ) : h4 b a c d = h4 a b c d := by unfold h4; ring

lemma h4_last (a b c d : ℂ) : h4 a b d c = h4 a b c d := by unfold h4; ring

namespace Blocks
def mass (x y : ℂ) := normSq x + normSq y
def diff (x y : ℂ) := normSq x - normSq y
def cross (x y : ℂ) := 2 * (x * conj y).re
def Xmean (x y : ℂ) := cross x y / mass x y
def Zmean (x y : ℂ) := diff x y / mass x y
def weight (x y : ℂ) := mass x y / 2

def plus (x y : ℂ) := (x+y)/2
def minus (x y : ℂ) := (x-y)/2
def mix (a b c d : ℂ) := h4 (plus a b) (minus a b) (plus c d) (minus c d)

variable {p q u v x y : ℝ}

lemma mass_nonneg (a b : ℂ) : 0 ≤ mass a b := add_nonneg (normSq_nonneg _) (normSq_nonneg _)
lemma wt_nonneg (a b : ℂ) : 0 ≤ weight a b := div_nonneg (mass_nonneg a b) (by norm_num)

lemma disk (a b : ℂ) : cross a b ^ 2 + diff a b ^ 2 ≤ mass a b ^ 2 := by
  unfold cross diff mass
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [sq_nonneg (a.re*b.im-a.im*b.re)]

/-- Totalized division at zero gives both conditional means zero in an empty block. -/
lemma means_disk (a b : ℂ) : Xmean a b ^ 2 + Zmean a b ^ 2 ≤ 1 := by
  by_cases h : mass a b = 0
  · simp [Xmean,Zmean,h]
  rw [Xmean,Zmean,div_pow,div_pow,← add_div, div_le_one (sq_pos_of_ne_zero h)]
  exact disk a b

lemma Xmean_mul (a b : ℂ) : mass a b * Xmean a b = cross a b := by
  rw [Xmean]
  by_cases h : mass a b = 0
  · rw [h,zero_mul]
    have h₀ := disk a b
    rw [h] at h₀
    nlinarith [sq_nonneg (diff a b)]
  exact mul_div_cancel₀ _ h

lemma Zmean_mul (a b : ℂ) : mass a b * Zmean a b = diff a b := by
  rw [Zmean]
  by_cases h : mass a b = 0
  · rw [h,zero_mul]
    have h₀ := disk a b
    rw [h] at h₀
    nlinarith [sq_nonneg (cross a b)]
  exact mul_div_cancel₀ _ h

lemma norm_plus (a b : ℂ) :
    normSq (plus a b) = weight a b * ((1+Xmean a b)/2) := by
  rw [plus,normSq_div,normSq_ofNat,normSq_add,weight]
  have hh := Xmean_mul a b
  unfold mass cross at *
  linarith only [hh]

lemma norm_minus (a b : ℂ) :
    normSq (minus a b) = weight a b * (1-(1+Xmean a b)/2) := by
  rw [minus,normSq_div,normSq_ofNat,normSq_sub,weight]
  have hh := Xmean_mul a b
  unfold mass cross at *
  linarith only [hh]

lemma chain_pair (p x : ℝ) :
    negMulLog (p*((1+x)/2)) + negMulLog (p*(1-(1+x)/2)) =
    negMulLog p + p * binEntropy ((1+x)/2) := by
  rw [negMulLog_mul,negMulLog_mul,binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  ring

lemma mix_chain {a b c d : ℂ} (hs : weight a b + weight c d = 1) :
    mix a b c d = h (weight a b - weight c d) +
      weight a b * h (Xmean a b) + weight c d * h (Xmean c d) := by
  unfold mix h4 h
  have e : binEntropy ((1+(weight a b-weight c d))/2) =
      negMulLog (weight a b) + negMulLog (weight c d) := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      show (1+(weight a b-weight c d))/2 = weight a b by linarith,
      show 1-weight a b = weight c d by linarith]
  rw [norm_plus,norm_minus,norm_plus,norm_minus,add_assoc (_ + _),chain_pair,chain_pair,e]
  ring

lemma h_concave (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : p+q=1) (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    p*h x + q*h y ≤ h (p*x+q*y) := by
  have A := abs_le.mp (abs_of_square hx)
  have B := abs_le.mp (abs_of_square hy)
  have H := Real.strictConcave_binEntropy.concaveOn.2
    (show (1+x)/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩)
    (show (1+y)/2 ∈ Icc (0:ℝ) 1 from ⟨by linarith,by linarith⟩) hp hq hs
  simp only [smul_eq_mul] at H
  rw [show p*((1+x)/2)+q*((1+y)/2) = (1+(p*x+q*y))/2 by linarith] at H
  unfold h
  rw [← mul_div_assoc,← mul_div_assoc,←add_div]
  exact div_le_div_of_nonneg_right H bit_pos.le

lemma pair_comp (a b : ℂ) : 1 ≤ h (Xmean a b) + h (Zmean a b) := by
  have H := means_disk a b
  have e := defect_le (show Xmean a b ^ 2 ≤ 1 by linarith [sq_nonneg (Zmean a b)])
  have f := defect_le (show Zmean a b ^ 2 ≤ 1 by linarith [sq_nonneg (Xmean a b)])
  unfold defect at e f
  linarith

/-- A lower bound for the F measurement, with the two parity labels. -/
theorem mix_lower {a b c d : ℂ} (hs : weight a b + weight c d = 1) :
    1 + h (weight a b - weight c d) - h ((diff a b + diff c d)/2) ≤ mix a b c d := by
  have hp := wt_nonneg a b
  have hq := wt_nonneg c d
  have A := pair_comp a b
  have B := pair_comp c d
  have C := h_concave hp hq hs
    (show Zmean a b ^ 2 ≤ 1 by linarith [means_disk a b,sq_nonneg (Xmean a b)])
    (show Zmean c d ^ 2 ≤ 1 by linarith [means_disk c d,sq_nonneg (Xmean c d)])
  have e : weight a b * Zmean a b + weight c d * Zmean c d =
      (diff a b + diff c d)/2 := by
    unfold weight
    linarith only [Zmean_mul a b,Zmean_mul c d]
  rw [e] at C
  rw [mix_chain hs]
  linarith only [hs,C,mul_le_mul_of_nonneg_left A hp,mul_le_mul_of_nonneg_left B hq]

/-- A lower bound for J or K, keeping the bias of the other local X. -/
theorem mix_quart {a b c d : ℂ} (hs : weight a b + weight c d = 1) :
    h (weight a b - weight c d) + quart ((diff a b + diff c d)/2) ≤ mix a b c d := by
  have C := conditional_quart (wt_nonneg a b) (wt_nonneg c d) hs
    (show Zmean a b ^ 2 + Xmean a b ^ 2 ≤ 1 by rw [add_comm]; exact means_disk a b)
    (show Zmean c d ^ 2 + Xmean c d ^ 2 ≤ 1 by rw [add_comm]; exact means_disk c d)
  have e : weight a b * Zmean a b + weight c d * Zmean c d =
      (diff a b + diff c d)/2 := by
    unfold weight
    linarith only [Zmean_mul a b,Zmean_mul c d]
  rw [e] at C
  rw [mix_chain hs]
  linarith only [C]

end Blocks
end Physics
