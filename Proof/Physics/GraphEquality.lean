module

public import Physics.Subsets

/-!
# Exact equality criterion at every closed/balanced graph

An optimal state is an optimal full-MUB state. Its support consists of
maximum-degree vertices, and no closed edge joins two occupied vertices.
-/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_add normSq_sub normSq_div normSq_nonneg normSq_ofNat)
open Real (negMulLog)
open scoped ComplexConjugate
namespace Physics
open Vertex Pauli Blocks

lemma edge_one (a b : ℂ) :
    edge 1 a b = (negMulLog (normSq a)+negMulLog (normSq b))/bit := by
  rw [edge,one_mul,show plus (a+b) (a-b) = a by unfold plus;ring,
    show minus (a+b) (a-b) = b by unfold minus;ring]

lemma edge_vertex_loss (a : ℂ) : edge 1 a 0 = edge I a 0 - mass a 0 := by
  have e : (a * conj (I*a)).re = 0 := by
    simp [Complex.mul_re,Complex.mul_im];ring
  have p : normSq (plus a (I*a)) = normSq a * (1/2) := by
    rw [plus,normSq_div,normSq_add,normSq_ofNat,e,Complex.normSq_mul,Complex.normSq_I]
    ring
  have q : normSq (minus a (I*a)) = normSq a * (1/2) := by
    rw [minus,normSq_div,normSq_sub,normSq_ofNat,e,Complex.normSq_mul,Complex.normSq_I]
    ring
  rw [edge_one,edge,add_zero,sub_zero,p,q,mass,map_zero,Real.negMulLog_zero,
    Real.negMulLog_mul]
  simp only [Real.negMulLog_def,log_half]
  have B := bit_pos.ne'
  field_simp
  ring

lemma edge_closed_strict {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    edge I a b - mass a b < edge 1 a b := by
  apply lt_of_le_of_lt (sub_le_iff_le_add.mpr
    (edge_range (show Phase I from Complex.normSq_I) a b).2)
  rw [edge_one,mass]
  apply div_lt_div_of_pos_right _ bit_pos
  have p := Complex.normSq_pos.mpr ha
  have q := Complex.normSq_pos.mpr hb
  have P := mul_lt_mul_of_pos_left (Real.log_lt_log p (lt_add_of_pos_right _ q)) p
  have Q := mul_lt_mul_of_pos_left (Real.log_lt_log q (lt_add_of_pos_left _ p)) q
  simp only [Real.negMulLog_def]
  linarith

theorem edge_loss_eq {t : ℝ} (ht : Grid t) (a b : ℂ) :
    edge (cisBar t) a b = edge I a b - cost t * mass a b ↔ (Closed t → a=0 ∨ b=0) := by
  rcases ht with g|g
  · have e : edge (cisBar t) a b = edge 1 a b := by
      rcases (cisBar_sign t).mpr g with k|k
      · rw [k]
      · rw [k,edge_neg]
    rw [e,cost_closed g,one_mul]
    constructor
    · intro u _
      by_contra! h
      exact (edge_closed_strict h.1 h.2).ne u.symm
    · intro u
      rcases u g with rfl|rfl
      · rw [edge_swap,edge_swap I,mass,add_comm,←mass]
        exact edge_vertex_loss _
      · exact edge_vertex_loss _
  · have c : ¬Closed t := by
      intro o
      have e := cost_closed o
      rw [cost_balanced g] at e
      norm_num at e
    rw [cost_balanced g,zero_mul,sub_zero]
    rcases balanced_phase g with v|v <;> simp [v,edge_neg,c]

lemma degree_gap {z : ℂ} {d m : ℝ} (h : d ≤ m) :
    0 ≤ normSq z * (m-d) ∧ (normSq z * (m-d) = 0 ↔ z=0 ∨ d=m) :=
  ⟨mul_nonneg (normSq_nonneg z) (sub_nonneg.mpr h), by
    rw [mul_eq_zero,Complex.normSq_eq_zero,sub_eq_zero,eq_comm (a:=m)]⟩

def premium (t : ℝ) (a b : ℂ) := edge (cisBar t) a b - (edge I a b - cost t * mass a b)

lemma premium_spec {t : ℝ} (ht : Grid t) (a b : ℂ) :
    0 ≤ premium t a b ∧ (premium t a b = 0 ↔ (Closed t → a=0 ∨ b=0)) :=
  ⟨sub_nonneg.mpr (edge_loss ht a b),by rw [premium,sub_eq_zero,edge_loss_eq ht]⟩

theorem grid_decomposition {x : ℝ} (hx : Quarter x) (y z r s t u : ℝ)
    {a b c d : ℂ} (nv : unit a b c d) :
    let m := maxDegree y z r s t u
    five x y z r s t u (V a b c d) - (7-m) =
      (mub (V a b c d) - 7) +
      normSq a*(m-degA z r t)+normSq b*(m-degB y r u)+
      normSq c*(m-degC y s t)+normSq d*(m-degD z s u)+
      premium y b c+premium z a d+premium r a b+premium s c d+premium t a c+premium u b d := by
  dsimp only
  rw [five_as_edges,f_quarter hx,mub,five_as_edges,f_quarter halfPi_quarter]
  simp only [half_edge,premium,mass,degA,degB,degC,degD]
  unfold unit at nv
  linear_combination -maxDegree y z r s t u * nv

/-- The support is an independent subset of the vertices of maximum closed degree. -/
def optimalSupport (y z r s t u : ℝ) (a b c d : ℂ) : Prop :=
  let m := maxDegree y z r s t u
  (a=0 ∨ degA z r t=m) ∧ (b=0 ∨ degB y r u=m) ∧
  (c=0 ∨ degC y s t=m) ∧ (d=0 ∨ degD z s u=m) ∧
  (Closed y → b=0 ∨ c=0) ∧ (Closed z → a=0 ∨ d=0) ∧
  (Closed r → a=0 ∨ b=0) ∧ (Closed s → c=0 ∨ d=0) ∧
  (Closed t → a=0 ∨ c=0) ∧ (Closed u → b=0 ∨ d=0)

set_option maxHeartbeats 1600000 in
theorem grid_eq_iff {x y z r s t u : ℝ} (hx : Quarter x) (hy : Grid y) (hz : Grid z)
    (hr : Grid r) (hs : Grid s) (ht : Grid t) (hu : Grid u)
    {a b c d : ℂ} (nv : unit a b c d) :
    five x y z r s t u (V a b c d) = qFive x y z r s t u ↔
    mub (V a b c d) = 7 ∧ optimalSupport y z r s t u a b c d := by
  have E := grid_decomposition hx y z r s t u nv
  let m := maxDegree y z r s t u
  obtain ⟨A,A'⟩ := degree_gap (z:=a) (show degA z r t ≤ m from le_max_of_le_left (le_max_left _ _))
  obtain ⟨B,B'⟩ := degree_gap (z:=b) (show degB y r u ≤ m from le_max_of_le_left (le_max_right _ _))
  obtain ⟨C,C'⟩ := degree_gap (z:=c) (show degC y s t ≤ m from le_max_of_le_right (le_max_left _ _))
  obtain ⟨D,D'⟩ := degree_gap (z:=d) (show degD z s u ≤ m from le_max_of_le_right (le_max_right _ _))
  obtain ⟨Y,Y'⟩ := premium_spec hy b c
  obtain ⟨Z,Z'⟩ := premium_spec hz a d
  obtain ⟨R,R'⟩ := premium_spec hr a b
  obtain ⟨S,S'⟩ := premium_spec hs c d
  obtain ⟨T,T'⟩ := premium_spec ht a c
  obtain ⟨U,U'⟩ := premium_spec hu b d
  have L := Rays.mub_lower (normalized_iff.mpr nv)
  rw [qFive_grid hx hy hz hr hs ht hu]
  dsimp only [optimalSupport]
  rw [←A',←B',←C',←D',←Y',←Z',←R',←S',←T',←U']
  constructor
  · intro h
    repeat' apply And.intro
    all_goals linarith only [E,h,L,A,B,C,D,Y,Z,R,S,T,U]
  · rintro ⟨g,a0,b0,c0,d0,y0,z0,r0,s0,t0,u0⟩
    linarith only [E,g,a0,b0,c0,d0,y0,z0,r0,s0,t0,u0]

end Physics
