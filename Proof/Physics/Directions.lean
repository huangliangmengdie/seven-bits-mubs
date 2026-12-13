module

public import Physics.Profile

/-!
# Recovering a ray from its Pauli data

In the vertex frame the diagonal probabilities of a minimizing state are
uniform on one, two or four vertices. Two occupied coordinates have a ratio
in {1,-1,i,-i}. No division by a zero coordinate is necessary.
-/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_sub normSq_add normSq_conj normSq_eq_zero normSq_mul)
open scoped ComplexConjugate
namespace Physics.Rays
open Pauli Blocks Vertex

def sign (v w : ℂ) : Prop := w=v ∨ w = -v
def axis (v w : ℂ) : Prop := sign v w ∨ sign (I*v) w

variable {a b c d : ℂ}

lemma axis_of_cross (h : normSq b = normSq a)
    (e : cross a b = 0 ∨ cross a b = 2*normSq a ∨ cross a b = -(2*normSq a)) :
    axis a b := by
  unfold cross at e
  rcases e with e|e|e
  · right
    have z : (a*conj b).re = 0 := by linarith
    have s : (a*conj b).im ^ 2 = normSq a ^ 2 := by
      have w := normSq_mul a (conj b)
      rw [normSq_conj,h,Complex.normSq_apply (a * conj b),z] at w
      linarith
    have norm₁ : normSq (I*a) = normSq a := by rw [normSq_mul,Complex.normSq_I,one_mul]
    have r : (I*a*conj b).re = -(a*conj b).im := by rw [mul_assoc,Complex.I_mul_re]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with l|l
    · right
      have g : normSq (I*a+b)=0 := by rw [normSq_add,norm₁,h,r,l];ring
      exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (normSq_eq_zero.mp g))
    · left
      have g : normSq (I*a-b)=0 := by rw [normSq_sub,norm₁,h,r,l];ring
      exact (sub_eq_zero.mp (normSq_eq_zero.mp g)).symm
  · left;left
    have g : normSq (a-b)=0 := by rw [normSq_sub,h,e];ring
    exact (sub_eq_zero.mp (normSq_eq_zero.mp g)).symm
  · left;right
    have g : normSq (a+b)=0 := by rw [normSq_add,h,e];ring
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (normSq_eq_zero.mp g))

lemma axis_half (ha : normSq a = 1/2) (hb : normSq b = 1/2)
    (h : quantized (cross a b)) : axis a b := by
  apply axis_of_cross (hb.trans ha.symm)
  rw [ha]
  norm_num
  exact h

lemma axis_quarter (ha : normSq a = 1/4) (hb : normSq b = 1/4)
    {w : ℝ} (hp : quantized (cross a b+w)) (hm : quantized (cross a b-w)) :
    axis a b := by
  apply axis_of_cross (hb.trans ha.symm)
  have h := disk a b
  rw [diff,mass,ha,hb] at h
  have k : |cross a b| ≤ 1/2 := le_of_sq_le_sq (by rw [sq_abs];linarith) (by norm_num)
  have ⟨l,r⟩ := abs_le.mp k
  rw [ha]
  rcases hp with hp|hp|hp <;> rcases hm with hm|hm|hm
  all_goals first | left; linarith | right; left; linarith | right; right; linarith

theorem support (hv : unit a b c d) (q : pauliQuantized a b c d) :
    Fourier.simple (normSq a) (normSq b) (normSq c) (normSq d) := by
  obtain ⟨_,_,q3,_,_,_,_,_,_,_,_,q12,_,_,q15⟩ := q
  exact Fourier.simple_of_quantized (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) hv
    (by unfold P12 mass;ring) (by unfold P03 mass;ring) (by unfold P15 mass;ring)
    q12 q3 q15

theorem full_axes (ha : normSq a = 1/4) (hb : normSq b = 1/4)
    (hc : normSq c = 1/4) (hd : normSq d = 1/4) (q : pauliQuantized a b c d) :
    axis a b ∧ axis a c ∧ axis a d := by
  obtain ⟨q1,_,_,q4,q5,_,q7,_,_,q10,_,_,q13,_,_⟩ := q
  exact ⟨axis_quarter ha hb q1 q13,axis_quarter ha hc q4 q7,
    axis_quarter ha hd q5 (by simpa only [P10,neg_add_rev,neg_neg,sub_eq_neg_add] using q10.neg)⟩

end Physics.Rays
