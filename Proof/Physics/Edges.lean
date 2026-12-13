module

public import Physics.Complete

/-! # Edge costs and arbitrary real angles -/
@[expose] public section
noncomputable section
open Complex (normSq normSq_neg normSq_add normSq_sub normSq_mul normSq_div normSq_ofNat
  normSq_nonneg I)
open scoped ComplexConjugate
namespace Physics
open Binary Blocks Vertex Pauli

/-- Entropy sum over all five bases, in bits. -/
def five (x y z r s t u : ℝ) (v : State) :=
  info v + info (act (F (twist x)) v) + info (act (B (-cisBar y) (cisBar z)) v) +
  info (act (J (cisBar r) (cisBar s)) v) + info (act (K (cisBar t) (cisBar u)) v)

def qFive (x y z r s t u : ℝ) :=
  sInf (five x y z r s t u '' {v : State | Normalized v})

/-- A closed edge or a balanced edge, i.e. an integer multiple of π/2. -/
def Grid (a : ℝ) : Prop := Closed a ∨ Quarter a

lemma halfPi_quarter : Quarter (Real.pi / 2) := ⟨0,by simp⟩
lemma zero_closed : Closed 0 := ⟨0,by simp⟩

namespace Pauli
open Real (negMulLog binEntropy)

/-- The coefficient is exactly the indicator of a closed edge on the grid. -/
def cost (a : ℝ) : ℝ := Real.cos a ^ 2

lemma cos_cis (a : ℝ) : (cisBar a).re = Real.cos a := by
  rw [cisBar,Complex.conj_re,Complex.exp_ofReal_mul_I_re]

lemma balanced_phase {a : ℝ} (h : Quarter a) : cisBar a = I ∨ cisBar a = -I := by
  have hs := (twist_sign a).mpr h
  unfold twist at hs
  have e : I * (-I*cisBar a) = cisBar a := by rw [←mul_assoc,mul_neg,Complex.I_mul_I];ring
  rcases hs with g|g
  · rw [g] at e;left;simpa using e.symm
  · rw [g] at e;right;simpa using e.symm

lemma cost_closed {a : ℝ} (h : Closed a) : cost a = 1 := by
  rw [cost,← cos_cis]
  rcases (cisBar_sign a).mpr h with e|e <;> simp [e]

lemma cost_balanced {a : ℝ} (h : Quarter a) : cost a = 0 := by
  rw [cost,← cos_cis]
  rcases balanced_phase h with e|e <;> simp [e]

lemma f_quarter {x : ℝ} (h : Quarter x) (a b c d : ℂ) :
    info (act (F (twist x)) (V a b c d)) = info (act (F (-1)) (V a b c d)) := by
  rcases (twist_sign x).mpr h with e|e
  · rw [e,F_info,F_info,one_mul,neg_one_mul,neg_neg,mix,mix]
    rw [show plus (a+d) (-(b-c)) = minus (a+d) (b-c) by unfold plus minus;ring,
      show minus (a+d) (-(b-c)) = plus (a+d) (b-c) by unfold plus minus;ring,h4_first]
  · rw [e]

/-- An exact expression at arbitrary angles. -/
lemma five_as_edges (x y z r s t u : ℝ) (a b c d : ℂ) :
    five x y z r s t u (V a b c d) =
      info (V a b c d) + info (act (F (twist x)) (V a b c d)) +
      (edge (cisBar y) b c + edge (cisBar z) a d) +
      (edge (cisBar r) a b + edge (cisBar s) c d) +
      (edge (cisBar t) a c + edge (cisBar u) b d) := by
  rw [five,B_info,J_info,K_info]
  simp only [←neg_mul,neg_neg,mix_edges,edge_neg]

lemma h_between {x : ℝ} (hx : x^2 ≤ 1) : 0 ≤ h x ∧ h x ≤ 1 := by
  have A := defect_le hx
  have B := phi_mono (le_refl 0) (sq_nonneg x) hx
  rw [phi_zero,phi_sq,defect] at B
  unfold defect at A
  exact ⟨by linarith,by linarith⟩

lemma edge_range {w : ℂ} (hw : Phase w) (a b : ℂ) :
    negMulLog (mass a b) / bit ≤ edge w a b ∧
    edge w a b ≤ negMulLog (mass a b) / bit + mass a b := by
  let x := a+b
  let y := w*(a-b)
  have H : weight x y = mass a b := by
    unfold x y weight mass
    rw [normSq_mul,show normSq w = 1 from hw,normSq_add,normSq_sub];ring
  have E : edge w a b = negMulLog (mass a b)/bit + mass a b * h (Xmean x y) := by
    unfold edge
    rw [norm_plus,norm_minus,chain_pair]
    change (negMulLog (weight x y)+weight x y * binEntropy ((1+Xmean x y)/2))/bit = _
    rw [H,h];ring
  have h0 : Xmean x y ^ 2 ≤ 1 := by linarith only [means_disk x y,sq_nonneg (Zmean x y)]
  obtain ⟨l,r⟩ := h_between h0
  rw [E]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (mass_nonneg _ _) l),
    add_le_add_right (mul_le_of_le_one_right (mass_nonneg _ _) r) _⟩

lemma edge_loss {t : ℝ} (ht : Grid t) (a b : ℂ) :
    edge I a b - cost t * mass a b ≤ edge (cisBar t) a b := by
  rcases ht with e|e
  · rw [cost_closed e]
    linarith only [(edge_range (show Phase I from Complex.normSq_I) a b).2,
      (edge_range (cisBar_phase t) a b).1]
  · rw [cost_balanced e,zero_mul,sub_zero]
    rcases balanced_phase e with g|g <;> simp only [g,edge_neg,le_refl]

lemma edge_empty (w : ℂ) : edge w 0 0 = 0 := by simp [edge,plus,minus]

lemma edge_swap (w a b : ℂ) : edge w b a = edge w a b := by
  rw [← edge_neg w a b]
  simp only [edge,add_comm b a,show w*(b-a) = -w*(a-b) by ring]

lemma edge_vertex (t : ℝ) : edge (cisBar t) 1 0 = h (Real.cos t) := by
  have E := cisBar_phase t
  have T : Xmean 1 (cisBar t) = Real.cos t := by
    rw [Xmean,cross,mass,one_mul,Complex.conj_re,cos_cis,map_one,show normSq (cisBar t)=1 from E]
    ring
  have W : weight 1 (cisBar t) = 1 := by
    rw [weight,mass,map_one,show normSq (cisBar t)=1 from E]
    norm_num
  rw [edge,add_zero,sub_zero,mul_one,norm_plus,norm_minus,chain_pair,T,W,h]
  simp

lemma edge_grid {t : ℝ} (ht : Grid t) : h (Real.cos t) = 1 - cost t := by
  have H : 1-h (Real.cos t) = phi (cost t) := (phi_sq (Real.cos t)).symm
  rcases ht with e|e
  · rw [cost_closed e,phi_one] at H
    rw [cost_closed e];linarith
  · rw [cost_balanced e,phi_zero] at H
    rw [cost_balanced e];linarith

end Pauli
end Physics
