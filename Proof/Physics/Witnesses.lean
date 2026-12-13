module

public import Physics.Necessity

/-! # Explicit normalized states attaining the bound -/
@[expose] public section
noncomputable section
open Complex
namespace Physics

variable {X Y Z R S : ℂ} {v : State}

lemma action_F (X : ℂ) (a b c d : ℂ) :
    act (F X) ![a,b,c,d] =
      ![(a+b+(c+d))/2, (a+b-(c+d))/2, (a-b+X*(c-d))/2, (a-b-X*(c-d))/2] := by
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [act,F,Fin.sum_univ_four] <;> ring

lemma action_B (Y Z : ℂ) (a b c d : ℂ) :
    act (B Y Z) ![a,b,c,d] =
      ![(a+b+Y*(c-d))/2, (a+b-Y*(c-d))/2, (a-b+Z*(c+d))/2, (a-b-Z*(c+d))/2] := by
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [act,B,Fin.sum_univ_four] <;> ring

lemma action_J (R S : ℂ) (a b c d : ℂ) :
    act (J R S) ![a,b,c,d] =
      ![(a-c+R*(b+d))/2, (a-c-R*(b+d))/2, (a+c+S*(b-d))/2, (a+c-S*(b-d))/2] := by
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [act,J,Fin.sum_univ_four] <;> ring

lemma flat_vec {a b c d : ℂ} {p : ℝ} :
    Flat ![a,b,c,d] p ↔
    (normSq a = 0 ∨ normSq a = p) ∧ (normSq b = 0 ∨ normSq b = p) ∧
    (normSq c = 0 ∨ normSq c = p) ∧ (normSq d = 0 ∨ normSq d = p) := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨ha,hb,hc,hd⟩ i
    rcases four_cases i with rfl|rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
    · exact hd

theorem mid_witness (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (hv : Normalized v)
    (hi : Flat v (1/2)) (hf : Flat (act (F X) v) (1/2))
    (hb : Flat (act (B Y Z) v) (1/2)) (hj : Flat (act (J R S) v) (1/2)) :
    total X Y Z (J R S) v = 4*bit := by
  rw [total, hi.one hv, hf.one ((F_unbiased hx).ortho.normalized hv),
    hb.one ((B_unbiased hy hz).ortho.normalized hv), hj.one ((J_unbiased hr hs).ortho.normalized hv)]
  ring

theorem vertex_witness (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (hv : Normalized v)
    (hi : Flat v (1/4)) (hf : Flat (act (F X) v) (1/4))
    (hb : Flat (act (B Y Z) v) 1) (hj : Flat (act (J R S) v) 1) :
    total X Y Z (J R S) v = 4*bit := by
  rw [total, hi.two hv, hf.two ((F_unbiased hx).ortho.normalized hv),
    hb.zero ((B_unbiased hy hz).ortho.normalized hv), hj.zero ((J_unbiased hr hs).ortho.normalized hv)]
  ring

def halfAmp : ℂ := (Real.sqrt (1/2) : ℝ)
lemma halfAmp_sq : normSq halfAmp = 1/2 := by
  rw [halfAmp, normSq_ofReal, ← sq, Real.sq_sqrt (by norm_num)]

/-- The two families of binary witnesses. -/
theorem case_one (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (r : Sign R) (s : Sign S) :
    ∃ v, Normalized v ∧ total X Y Z (J R S) v = 4*bit := by
  have hv : Normalized ![halfAmp,halfAmp,0,0] := by
    norm_num [Normalized, Fin.sum_univ_four, prob, halfAmp_sq]
  refine ⟨_, hv, mid_witness hx hy hz hr hs hv ?_ ?_ ?_ ?_⟩
  · norm_num [flat_vec,halfAmp_sq]
  · rw [action_F,flat_vec]; ring_nf; norm_num [halfAmp_sq]
  · rw [action_B,flat_vec]; ring_nf; norm_num [halfAmp_sq]
  · rcases r with rfl|rfl <;> rcases s with rfl|rfl <;>
      rw [action_J,flat_vec] <;> ring_nf <;> norm_num [halfAmp_sq]

theorem case_two (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (x : Sign X) (y : Sign Y) (z : Sign Z) :
    ∃ v, Normalized v ∧ total X Y Z (J R S) v = 4*bit := by
  have hv : Normalized ![halfAmp,0,halfAmp,0] := by
    norm_num [Normalized, Fin.sum_univ_four, prob, halfAmp_sq]
  refine ⟨_, hv, mid_witness hx hy hz hr hs hv ?_ ?_ ?_ ?_⟩
  · norm_num [flat_vec,halfAmp_sq]
  · rcases x with rfl|rfl <;> rw [action_F,flat_vec] <;> ring_nf <;> norm_num [halfAmp_sq]
  · rcases y with rfl|rfl <;> rcases z with rfl|rfl <;>
      rw [action_B,flat_vec] <;> ring_nf <;> norm_num [halfAmp_sq]
  · rw [action_J,flat_vec]; ring_nf; norm_num [halfAmp_sq]

/-- Intersect the two closed edges. R/Y, R/Z, S/Y and S/Z give the four
    vertices of the real tetrahedron, respectively, up to the paper's order. -/
theorem case_three (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (j : Sign R ∨ Sign S) (b : Sign Y ∨ Sign Z) :
    ∃ v, Normalized v ∧ total X Y Z (J R S) v = 4*bit := by
  have nx : normSq X = 1 := hx
  rcases j with j|j <;> rcases b with b|b
  · have hv : Normalized ![1/2,1/2,-1/2,1/2] := by
      norm_num [Normalized,Fin.sum_univ_four,prob,normSq_div,normSq_ofNat]
    refine ⟨_,hv,vertex_witness hx hy hz hr hs hv ?_ ?_ ?_ ?_⟩
    · norm_num [flat_vec,normSq_div,normSq_ofNat]
    · rw [action_F,flat_vec]
      ring_nf
      norm_num [normSq_div,normSq_mul,normSq_ofNat,nx]
    · rcases b with rfl|rfl <;> rw [action_B,flat_vec] <;> ring_nf <;> norm_num
    · rcases j with rfl|rfl <;> rw [action_J,flat_vec] <;> ring_nf <;> norm_num
  · have hv : Normalized ![1/2,-1/2,-1/2,-1/2] := by
      norm_num [Normalized,Fin.sum_univ_four,prob,normSq_div,normSq_ofNat]
    refine ⟨_,hv,vertex_witness hx hy hz hr hs hv ?_ ?_ ?_ ?_⟩
    · norm_num [flat_vec,normSq_div,normSq_ofNat]
    · rw [action_F,flat_vec]
      ring_nf
      norm_num [normSq_div,normSq_mul,normSq_ofNat,nx]
    · rcases b with rfl|rfl <;> rw [action_B,flat_vec] <;> ring_nf <;> norm_num
    · rcases j with rfl|rfl <;> rw [action_J,flat_vec] <;> ring_nf <;> norm_num
  · have hv : Normalized ![1/2,1/2,1/2,-1/2] := by
      norm_num [Normalized,Fin.sum_univ_four,prob,normSq_div,normSq_ofNat]
    refine ⟨_,hv,vertex_witness hx hy hz hr hs hv ?_ ?_ ?_ ?_⟩
    · norm_num [flat_vec,normSq_div,normSq_ofNat]
    · rw [action_F,flat_vec]
      ring_nf
      norm_num [normSq_div,normSq_mul,normSq_ofNat,nx]
    · rcases b with rfl|rfl <;> rw [action_B,flat_vec] <;> ring_nf <;> norm_num
    · rcases j with rfl|rfl <;> rw [action_J,flat_vec] <;> ring_nf <;> norm_num
  · have hv : Normalized ![1/2,-1/2,1/2,1/2] := by
      norm_num [Normalized,Fin.sum_univ_four,prob,normSq_div,normSq_ofNat]
    refine ⟨_,hv,vertex_witness hx hy hz hr hs hv ?_ ?_ ?_ ?_⟩
    · norm_num [flat_vec,normSq_div,normSq_ofNat]
    · rw [action_F,flat_vec]
      ring_nf
      norm_num [normSq_div,normSq_mul,normSq_ofNat,nx]
    · rcases b with rfl|rfl <;> rw [action_B,flat_vec] <;> ring_nf <;> norm_num
    · rcases j with rfl|rfl <;> rw [action_J,flat_vec] <;> ring_nf <;> norm_num
theorem sufficient_J (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (c : Conditions X Y Z R S) :
    ∃ v, Normalized v ∧ total X Y Z (J R S) v = 4*bit := by
  rcases c with ⟨r,s⟩|⟨x,y,z⟩|⟨j,b⟩
  · exact case_one hx hy hz hr hs r s
  · exact case_two hx hy hz hr hs x y z
  · exact case_three hx hy hz hr hs j b

end Physics
