module

public import Physics.Peak

/-! # Selecting a common star of the tetrahedron -/
@[expose] public section
noncomputable section
open Complex (normSq normSq_nonneg)
open Real
namespace Physics.Stability
open Binary Blocks Fourier Vertex Pauli

/-- Necessary conditions for one of two edge outcomes to carry mass above (1+C)/2. -/
def active (C t a b : ℝ) : Prop :=
  (1+C)/2 < a+b ∧ (1+C)/2 < overlap t + a ∧ (1+C)/2 < overlap t + b

private lemma on_edge {C t : ℝ} {a b : ℂ} (hm : mass a b ≤ 1)
    (hp : (1+C)/2 < normSq (first (cisBar t) a b) ∨
      (1+C)/2 < normSq (second (cisBar t) a b)) :
    active C t (normSq a) (normSq b) := by
  have hw := cisBar_phase t
  have E := first_mass hw a b
  have A := normSq_nonneg (first (cisBar t) a b)
  have B := normSq_nonneg (second (cisBar t) a b)
  rcases hp with p|p
  · have ⟨l,r⟩ := first_bound hw (t:=t) (by rw [cos_cis]) hm
    exact ⟨show (1+C)/2 < mass a b by linarith only [E,p,B],p.trans_le l,p.trans_le r⟩
  · have ⟨l,r⟩ := first_bound hw.neg (t:=t) (by rw [Complex.neg_re,abs_neg,cos_cis]) hm
    have e : first (-cisBar t) a b = second (cisBar t) a b := by unfold first second plus minus;ring
    rw [e] at l r
    exact ⟨show (1+C)/2 < mass a b by linarith only [E,p,A],p.trans_le l,p.trans_le r⟩

lemma match_peak {C t u : ℝ} {a b c d : ℂ} (hC : 0 ≤ C) (hC' : C ≤ 1)
    (nv : unit a b c d) (hp : edge (cisBar t) a b + edge (cisBar u) c d < h C) :
    active C t (normSq a) (normSq b) ∨ active C u (normSq c) (normSq d) := by
  have M : mass a b + mass c d = 1 := by unfold mass;unfold unit at nv;linarith
  have h1 := first_mass (cisBar_phase t) a b
  have h2 := first_mass (cisBar_phase u) c d
  have H : sh (normSq (first (cisBar t) a b)) (normSq (second (cisBar t) a b))
      (normSq (first (cisBar u) c d)) (normSq (second (cisBar u) c d)) < h C := by
    unfold edge at hp
    unfold sh first second
    rw [add_assoc (_+_),add_div (_+_)]
    exact hp
  have r := peak hC hC' (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _) (normSq_nonneg _)
    (by linarith only [h1,h2,M]) H
  rw [←or_assoc] at r
  exact r.imp (on_edge (by linarith only [M,mass_nonneg c d]))
    (on_edge (by linarith only [M,mass_nonneg a b]))

def star (u v w : ℝ) := min (overlap u) (min (overlap v) (overlap w))

/-- cos(d★/2), where d★ is the least, over vertices, of the largest incident
    angular distance from πℤ. The overlap form avoids any branch convention. -/
def closest (y z r s t u : ℝ) :=
  max (max (star z r t) (star y r u)) (max (star y s t) (star z s u))

lemma star_bounds (u v w : ℝ) : 1/2 ≤ star u v w ∧ star u v w ≤ 1 := by
  unfold star
  exact ⟨le_min (overlap_bounds u).1 (le_min (overlap_bounds v).1 (overlap_bounds w).1),
    le_trans (min_le_left _ _) (overlap_bounds u).2⟩

lemma closest_bounds (y z r s t u : ℝ) :
    1/2 ≤ closest y z r s t u ∧ closest y z r s t u ≤ 1 := by
  unfold closest
  exact ⟨le_max_of_le_left (le_max_of_le_left (star_bounds z r t).1),
    max_le (max_le (star_bounds z r t).2 (star_bounds y r u).2)
      (max_le (star_bounds y s t).2 (star_bounds z s u).2)⟩

/-- Three high-mass edges cannot form a triangle. At their common vertex
    all three overlaps exceed the threshold, a contradiction. -/
theorem common_star {a b c d y z r s t u C : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hn : a+b+c+d=1) (hC : 1/2 ≤ C)
    (H : active C y b c ∨ active C z a d)
    (J : active C r a b ∨ active C s c d)
    (K : active C t a c ∨ active C u b d) : C < closest y z r s t u := by
  rcases H with H|H <;> rcases J with J|J <;> rcases K with K|K
  · exfalso;linarith only [H.1,J.1,K.1,hn,hd,hC]
  · refine lt_max_of_lt_left (lt_max_of_lt_right (lt_min ?_ (lt_min ?_ ?_)))
    all_goals linarith only [H.1,J.1,K.1,H.2.2,J.2.1,K.2.2,hn,ha,hb,hc,hd]
  · refine lt_max_of_lt_right (lt_max_of_lt_left (lt_min ?_ (lt_min ?_ ?_)))
    all_goals linarith only [H.1,J.1,K.1,H.2.1,J.2.2,K.2.1,hn,ha,hb,hc,hd]
  · exfalso;linarith only [H.1,J.1,K.1,hn,ha,hC]
  · refine lt_max_of_lt_left (lt_max_of_lt_left (lt_min ?_ (lt_min ?_ ?_)))
    all_goals linarith only [H.1,J.1,K.1,H.2.2,J.2.2,K.2.2,hn,ha,hb,hc,hd]
  · exfalso;linarith only [H.1,J.1,K.1,hn,hc,hC]
  · exfalso;linarith only [H.1,J.1,K.1,hn,hb,hC]
  · refine lt_max_of_lt_right (lt_max_of_lt_right (lt_min ?_ (lt_min ?_ ?_)))
    all_goals linarith only [H.1,J.1,K.1,H.2.1,J.2.1,K.2.1,hn,ha,hb,hc,hd]

end Physics.Stability
