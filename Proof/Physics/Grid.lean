module

public import Physics.Edges

/-!
# Closed and balanced edges, including all five mutually unbiased bases

This file proves Conjecture 5.3 for all 64 assignments at once.
The pointwise lower bound keeps both the weighted vertex degree and
the nonnegative polynomial remainder.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_nonneg normSq_neg normSq_mul normSq_div normSq_ofNat I)
open scoped Real
namespace Physics
open Binary Blocks Vertex Pauli

/-- Closed degrees at A,B,C,D when every angle lies on the grid. -/
def degA (z r t : ℝ) := cost z + cost r + cost t
def degB (y r u : ℝ) := cost y + cost r + cost u
def degC (y s t : ℝ) := cost y + cost s + cost t
def degD (z s u : ℝ) := cost z + cost s + cost u

def maxDegree (y z r s t u : ℝ) : ℝ :=
  max (max (degA z r t) (degB y r u)) (max (degC y s t) (degD z s u))

variable {x y z r s t u : ℝ}
  (hx : Quarter x) (hy : Grid y) (hz : Grid z) (hr : Grid r) (hs : Grid s)
  (ht : Grid t) (hu : Grid u)

include hx hy hz hr hs ht hu in
theorem grid_strong {a b c d : ℂ} (nv : unit a b c d) :
    7 - (normSq a * degA z r t + normSq b * degB y r u +
      normSq c * degC y s t + normSq d * degD z s u) + certificate a b c d/2 +
      totalSlack a b c d / 120 ≤
      five x y z r s t u (V a b c d) := by
  rw [five_as_edges,f_quarter hx]
  have A := edge_loss hy b c
  have B := edge_loss hz a d
  have C := edge_loss hr a b
  have D := edge_loss hs c d
  have E := edge_loss ht a c
  have F := edge_loss hu b d
  unfold mass at A B C D E F
  unfold degA degB degC degD
  linarith only [A,B,C,D,E,F,complete_strong nv]

include hx hy hz hr hs ht hu in
theorem grid_remainder {a b c d : ℂ} (nv : unit a b c d) :
    7 - (normSq a * degA z r t + normSq b * degB y r u +
      normSq c * degC y s t + normSq d * degD z s u) + certificate a b c d/2 ≤
      five x y z r s t u (V a b c d) :=
  le_trans (le_add_of_nonneg_right (div_nonneg (totalSlack_nonneg a b c d) (by norm_num)))
    (grid_strong hx hy hz hr hs ht hu nv)

include hx hy hz hr hs ht hu in
theorem grid_rigidity {a b c d : ℂ} (nv : unit a b c d) :
    7 - maxDegree y z r s t u + totalSlack a b c d / 120 ≤
      five x y z r s t u (V a b c d) := by
  apply le_trans _ (grid_strong hx hy hz hr hs ht hu nv)
  let M := maxDegree y z r s t u
  have A : degA z r t ≤ M := le_max_of_le_left (le_max_left _ _)
  have B : degB y r u ≤ M := le_max_of_le_left (le_max_right _ _)
  have C : degC y s t ≤ M := le_max_of_le_right (le_max_left _ _)
  have D : degD z s u ≤ M := le_max_of_le_right (le_max_right _ _)
  have H := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left A (normSq_nonneg a))
    (mul_le_mul_of_nonneg_left B (normSq_nonneg b)))
    (mul_le_mul_of_nonneg_left C (normSq_nonneg c)))
    (mul_le_mul_of_nonneg_left D (normSq_nonneg d))
  rw [←add_mul,←add_mul,←add_mul,show normSq a+normSq b+normSq c+normSq d=1 from nv,
    one_mul] at H
  change 7-M + _ ≤ _
  linarith only [H,certificate_nonneg a b c d]

include hx hy hz hr hs ht hu in
theorem grid_lower {v : State} (hv : Normalized v) :
    7 - maxDegree y z r s t u ≤ five x y z r s t u v := by
  obtain ⟨a,b,c,d,e,nv⟩ := represent hv
  rw [e]
  exact le_trans (le_add_of_nonneg_right
    (div_nonneg (totalSlack_nonneg a b c d) (by norm_num)))
    (grid_rigidity hx hy hz hr hs ht hu nv)

/-- Each Pauli observable is deterministic or fair in a minimizing pure state. -/
def quantized (x : ℝ) := x = 0 ∨ x = 1 ∨ x = -1

def pauliQuantized (a b c d : ℂ) :=
  quantized (P01 a b c d) ∧
  quantized (P02 a b c d) ∧
  quantized (P03 a b c d) ∧
  quantized (P04 a b c d) ∧
  quantized (P05 a b c d) ∧
  quantized (P06 a b c d) ∧
  quantized (P07 a b c d) ∧
  quantized (P08 a b c d) ∧
  quantized (P09 a b c d) ∧
  quantized (P10 a b c d) ∧
  quantized (P11 a b c d) ∧
  quantized (P12 a b c d) ∧
  quantized (P13 a b c d) ∧
  quantized (P14 a b c d) ∧
  quantized (P15 a b c d)

lemma slack_zero {x : ℝ} (e : Fourier.slack x ≤ 0) : quantized x := by
  have E : x^2*(1-x^2)^2 = 0 := le_antisymm e (by positivity)
  rcases mul_eq_zero.mp E with hx|hx
  · exact Or.inl (sq_eq_zero_iff.mp hx)
  · exact Or.inr (sq_eq_one_iff.mp (by linarith [sq_eq_zero_iff.mp hx]))

lemma uniform_h4 {a b c d : ℂ} (ha : normSq a = 1/4) (hb : normSq b = 1/4)
    (hc : normSq c = 1/4) (hd : normSq d = 1/4) : h4 a b c d = 2 := by
  simp only [h4,ha,hb,hc,hd,Real.negMulLog_def,log_quarter]
  rw [div_eq_iff bit_pos.ne']
  ring

/-- Entropy evaluated on the four vertices, at all real angles. -/
theorem vertex_values (x y z r s t u : ℝ) :
    five x y z r s t u (V 1 0 0 0) = 4+h (Real.cos z)+h (Real.cos r)+h (Real.cos t) ∧
    five x y z r s t u (V 0 1 0 0) = 4+h (Real.cos y)+h (Real.cos r)+h (Real.cos u) ∧
    five x y z r s t u (V 0 0 1 0) = 4+h (Real.cos y)+h (Real.cos s)+h (Real.cos t) ∧
    five x y z r s t u (V 0 0 0 1) = 4+h (Real.cos z)+h (Real.cos s)+h (Real.cos u) := by
  have HX : normSq (twist x) = 1 := twist_phase x
  have backward (a : ℝ) : edge (cisBar a) 0 1 = h (Real.cos a) :=
    (edge_swap _ _ _).trans (edge_vertex a)
  simp only [five_as_edges,edge_empty,edge_vertex,backward,zero_add,add_zero,I_info,F_info,mix]
  refine ⟨?_,?_,?_,?_⟩ <;>
    rw [uniform_h4,uniform_h4] <;>
    first | ring1 | norm_num [plus,minus,normSq_div,normSq_ofNat,normSq_mul,HX]

lemma vertices_normalized :
    Normalized (V 1 0 0 0) ∧ Normalized (V 0 1 0 0) ∧
    Normalized (V 0 0 1 0) ∧ Normalized (V 0 0 0 1) := by
  simp [normalized_iff,unit]

include hy hz hr hs ht hu in
theorem grid_witness (x : ℝ) :
    ∃ v, Normalized v ∧ five x y z r s t u v = 7 - maxDegree y z r s t u := by
  obtain ⟨A,B,C,D⟩ := vertex_values x y z r s t u
  obtain ⟨a,b,c,d⟩ := vertices_normalized
  rw [edge_grid hz,edge_grid hr,edge_grid ht] at A
  rw [edge_grid hy,edge_grid hr,edge_grid hu] at B
  rw [edge_grid hy,edge_grid hs,edge_grid ht] at C
  rw [edge_grid hz,edge_grid hs,edge_grid hu] at D
  unfold maxDegree
  rcases max_choice (max (degA z r t) (degB y r u)) (max (degC y s t) (degD z s u)) with e|e
  · rw [e]
    rcases max_choice (degA z r t) (degB y r u) with f|f
    · exact ⟨_,a,by rw [f,degA,A];ring⟩
    · exact ⟨_,b,by rw [f,degB,B];ring⟩
  · rw [e]
    rcases max_choice (degC y s t) (degD z s u) with f|f
    · exact ⟨_,c,by rw [f,degC,C];ring⟩
    · exact ⟨_,d,by rw [f,degD,D];ring⟩

include hx hy hz hr hs ht hu in
/-- Conjecture 5.3, including the previously unsettled one-edge and no-edge cases. -/
theorem qFive_grid : qFive x y z r s t u = 7 - maxDegree y z r s t u := by
  obtain ⟨v,hv,e⟩ := grid_witness hy hz hr hs ht hu x
  apply IsLeast.csInf_eq
  exact ⟨⟨v,hv,e⟩,by rintro _ ⟨w,hw,rfl⟩; exact grid_lower hx hy hz hr hs ht hu hw⟩

include hx hy hz hr hs ht hu in
theorem grid_quantized {a b c d : ℂ} (nv : unit a b c d)
    (e : five x y z r s t u (V a b c d) = qFive x y z r s t u) :
    pauliQuantized a b c d := by
  have opt := qFive_grid hx hy hz hr hs ht hu
  have H := grid_rigidity hx hy hz hr hs ht hu nv
  have Q : totalSlack a b c d ≤ 0 := by linarith only [H,e,opt]
  have W (w : ℝ) : 0 ≤ Fourier.slack w := by unfold Fourier.slack; positivity
  unfold totalSlack at Q
  have w1 := W (P01 a b c d)
  have w2 := W (P02 a b c d)
  have w3 := W (P03 a b c d)
  have w4 := W (P04 a b c d)
  have w5 := W (P05 a b c d)
  have w6 := W (P06 a b c d)
  have w7 := W (P07 a b c d)
  have w8 := W (P08 a b c d)
  have w9 := W (P09 a b c d)
  have w10 := W (P10 a b c d)
  have w11 := W (P11 a b c d)
  have w12 := W (P12 a b c d)
  have w13 := W (P13 a b c d)
  have w14 := W (P14 a b c d)
  have w15 := W (P15 a b c d)
  unfold pauliQuantized
  repeat' apply And.intro
  all_goals apply slack_zero
  all_goals linarith only [Q,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15]

/-- In particular, the tight Shannon bound for the complete set of five MUBs. -/
theorem qFive_mub : qFive (π/2) (π/2) (π/2) (π/2) (π/2) (π/2) (π/2) = 7 := by
  have H : Grid (π/2) := Or.inr halfPi_quarter
  rw [qFive_grid halfPi_quarter H H H H H H]
  simp [maxDegree,degA,degB,degC,degD,cost_balanced halfPi_quarter]

/-- An example with a single closed edge. -/
theorem qFive_single : qFive (π/2) 0 (π/2) (π/2) (π/2) (π/2) (π/2) = 6 := by
  have H : Grid (π/2) := Or.inr halfPi_quarter
  rw [qFive_grid halfPi_quarter (Or.inl zero_closed) H H H H H]
  norm_num [maxDegree,degA,degB,degC,degD,cost_balanced halfPi_quarter,cost_closed zero_closed]

end Physics
