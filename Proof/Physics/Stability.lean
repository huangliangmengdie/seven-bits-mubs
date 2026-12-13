module

public import Physics.Star

/-!
# Stability in all three directions H, J, K

If d is the minimum over vertices of the largest angular detuning on an
incident edge, C = cos(d/2) = closest y z r s t u. The resulting sandwich is
g(d/2) ≤ q - 4 ≤ 3 g(d). These bounds apply to all seven real parameters.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_nonneg)
open Real
namespace Physics
open Binary Blocks Vertex Pauli

namespace Stability
lemma bits_lower {v : State} (hv : Normalized v) {X Y Z : ℂ} {M : Mat4}
    (h : 4 ≤ q X Y Z M) :
    4 ≤ info v + info (act (F X) v) + info (act (B Y Z) v) + info (act M v) := by
  obtain ⟨w,_,e,l⟩ := q_attained X Y Z M
  rw [e] at h
  simpa only [bits,total,info,add_div] using h.trans (l v hv)

theorem three_costs (x y z r s t u : ℝ) {v : State} (hv : Normalized v) :
    4 + info (act (B (-cisBar y) (cisBar z)) v) ≤ five x y z r s t u v ∧
    4 + info (act (J (cisBar r) (cisBar s)) v) ≤ five x y z r s t u v ∧
    4 + info (act (K (cisBar t) (cisBar u)) v) ≤ five x y z r s t u v := by
  have H := IFJK_ge_four x r s t u hv
  unfold IFJK at H
  have j := qJ_ge_four x y z r s
  have k := qK_ge_four x y z t u
  unfold qJ at j
  unfold qK at k
  unfold five
  exact ⟨by linarith only [H],by linarith only [bits_lower hv k],by linarith only [bits_lower hv j]⟩

theorem lower (x y z r s t u : ℝ) {v : State} (hv : Normalized v) :
    4 + h (closest y z r s t u) ≤ five x y z r s t u v := by
  by_contra! hlt
  obtain ⟨A,B,C⟩ := three_costs x y z r s t u hv
  obtain ⟨a,b,c,d,e,nv⟩ := represent hv
  have le₁ := lt_of_le_of_lt A hlt
  have le₂ := lt_of_le_of_lt B hlt
  have le₃ := lt_of_le_of_lt C hlt
  rw [e,B_info] at le₁
  rw [e,J_info] at le₂
  rw [e,K_info] at le₃
  simp only [←neg_mul,neg_neg,mix_edges,edge_neg,add_lt_add_iff_left] at le₁ le₂ le₃
  obtain ⟨p,q⟩ := closest_bounds y z r s t u
  have w : 0 ≤ closest y z r s t u := by linarith
  have h₁ := match_peak w q (by unfold unit at *;linarith only [nv]) le₁
  have h₂ := match_peak w q nv le₂
  have h₃ := match_peak w q (by unfold unit at *;linarith only [nv]) le₃
  exact (lt_irrefl _) (common_star (normSq_nonneg a) (normSq_nonneg b)
    (normSq_nonneg c) (normSq_nonneg d) nv p h₁ h₂ h₃)

lemma h_abs (x : ℝ) : h |x| = h x := by
  rcases le_total 0 x with e|e
  · rw [abs_of_nonneg e]
  · rw [abs_of_nonpos e,h_neg]

private lemma edge_compare {C t : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ 2*C^2-1) (e : C ≤ overlap t) :
    h (Real.cos t) ≤ h (2*C^2-1) := by
  rw [← h_abs]
  apply h_antitone hC' _ (abs_cos_le_one _)
  have J := pow_le_pow_left₀ hC e 2
  rw [overlap_sq] at J
  linarith

lemma star_upper (u v w : ℝ) :
    h (Real.cos u)+h (Real.cos v)+h (Real.cos w) ≤ 3*h (2*(star u v w)^2-1) := by
  have p : 0 ≤ star u v w := (by norm_num : (0:ℝ) ≤ 1/2).trans (star_bounds u v w).1
  have q : 0 ≤ 2*(star u v w)^2-1 := by
    have L (t : ℝ) : 0 ≤ 2*(overlap t)^2-1 := by rw [overlap_sq];linarith [abs_nonneg (Real.cos t)]
    unfold star
    rcases min_choice (overlap u) (min (overlap v) (overlap w)) with e|e
    · rw [e];exact L u
    · rw [e]
      rcases min_choice (overlap v) (overlap w) with f|f
      · rw [f];exact L v
      · rw [f];exact L w
  have E : star u v w ≤ min (overlap v) (overlap w) := min_le_right _ _
  linarith only [edge_compare p q (show star u v w ≤ overlap u from min_le_left _ _),
    edge_compare p q (E.trans (min_le_left _ _)),edge_compare p q (E.trans (min_le_right _ _))]

theorem trial (x y z r s t u : ℝ) :
    ∃ v, Normalized v ∧ five x y z r s t u v ≤ 4+3*h (2*(closest y z r s t u)^2-1) := by
  obtain ⟨A,B,C,D⟩ := vertex_values x y z r s t u
  obtain ⟨a,b,c,d⟩ := vertices_normalized
  unfold closest
  rcases max_choice (max (star z r t) (star y r u)) (max (star y s t) (star z s u)) with e|e
  · rw [e]
    rcases max_choice (star z r t) (star y r u) with f|f
    · exact ⟨_,a,by rw [f,A];linarith only [star_upper z r t]⟩
    · exact ⟨_,b,by rw [f,B];linarith only [star_upper y r u]⟩
  · rw [e]
    rcases max_choice (star y s t) (star z s u) with f|f
    · exact ⟨_,c,by rw [f,C];linarith only [star_upper y s t]⟩
    · exact ⟨_,d,by rw [f,D];linarith only [star_upper z s u]⟩

end Stability

open Stability

/-- Two-sided stability, now including H. -/
theorem qFive_stability (x y z r s t u : ℝ) :
    h (closest y z r s t u) ≤ qFive x y z r s t u - 4 ∧
    qFive x y z r s t u - 4 ≤ 3*h (2*(closest y z r s t u)^2-1) := by
  have L : ∀ w ∈ five x y z r s t u '' {v : State | Normalized v},
      4 + h (closest y z r s t u) ≤ w := by
    rintro _ ⟨v,hv,rfl⟩; exact Stability.lower x y z r s t u hv
  have l := le_csInf (state_nonempty.image (five x y z r s t u)) L
  obtain ⟨v,hv,ev⟩ := trial x y z r s t u
  have m : qFive x y z r s t u ≤ five x y z r s t u v :=
    csInf_le ⟨_,L⟩ ⟨v,hv,rfl⟩
  exact ⟨by unfold qFive;linarith only [l],by linarith only [m,ev]⟩

end Physics
