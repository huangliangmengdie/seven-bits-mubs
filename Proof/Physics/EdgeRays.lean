module

public import Physics.Thin

/-!
# The twelve possible rows of additional unbiased bases

Every such row is an equal-modulus pair on an edge of the vertex
tetrahedron. Its relative phase must be i or -i.
-/
@[expose] public section
noncomputable section
open Finset
open Complex (I normSq normSq_nonneg normSq_mul normSq_conj normSq_eq_zero normSq_apply)
open scoped ComplexConjugate
namespace Physics.Canonical
open Density (family)

lemma canonical_family : Family family := by
  constructor
  · intro b k j
    have h : normSq (pair (family b k) (family b j)) =
        if k = j then 1 else 0 := by
      simpa [pair] using Density.overlaps b b j k
    by_cases e : k = j
    · subst j
      rw [ite_eq_left rfl,pair_self]
      exact Complex.ofReal_one ▸ congrArg (fun x : ℝ => (x:ℂ))
        (Density.ket_norm b k |> fun hv => by
          simpa [Normalized,prob,Density.ket] using hv : ∑ i, prob (family b k) i = 1)
    rw [ite_eq_right e]
    rw [ite_eq_right e,normSq_eq_zero] at h
    exact h
  · intro b c ne k j
    simpa [pair,ne] using Density.overlaps c b j k

lemma quarter_turn {a b : ℂ} (ha : normSq a = 1/2) (hb : normSq b = 1/2)
    (p : dot a b = 0) : b = I*a ∨ b = -I*a := by
  let z := b * conj a
  have r : z.re = 0 := by
    simp only [z,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    unfold dot at p
    linarith only [p]
  have n : normSq z = 1/4 := by
    rw [show z=b*conj a from rfl,normSq_mul,normSq_conj,hb,ha]
    norm_num
  rw [normSq_apply,r] at n
  have s : z.im^2 = (1/2:ℝ)^2 := by linarith
  have g : conj a ≠ 0 := Complex.normSq_pos.mp (by rw [normSq_conj,ha]; norm_num)
  have c : a * conj a = (1/2:ℂ) := by rw [Complex.mul_conj,ha];norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp s with y|y
  · left
    apply mul_right_cancel₀ g
    rw [mul_assoc,c]
    change z = _
    apply Complex.ext <;> simp [r,y]
  · right
    apply mul_right_cancel₀ g
    rw [mul_assoc,c]
    change z = _
    apply Complex.ext <;> simp [r,y]

def doublet (i j : Four) (z t : ℂ) : State :=
  fun k => if k=i then t else if k=j then z*t else 0

lemma line_doublet (i j : Four) {z t : ℂ} (hz : z = I ∨ z = -I) (ht : normSq t = 1/2) :
    Line (doublet i j z t) (doublet i j z ((1-z)/2)) := by
  let w := (1-z)/2
  have hw : normSq w = 1/2 := by
    rcases hz with rfl|rfl <;> norm_num [w,Complex.normSq_div,Complex.normSq_ofNat,normSq_apply]
  have n : w ≠ 0 := Complex.normSq_pos.mp (by rw [hw];norm_num)
  refine ⟨t/w,?_,?_⟩
  · rw [Phase,Complex.normSq_div,ht,hw];norm_num
  · funext k
    change doublet i j z t k = (t/w) * doublet i j z w k
    unfold doublet
    split
    · exact (div_mul_cancel₀ t n).symm
    split
    · rw [mul_left_comm, div_mul_cancel₀ t n]
    rw [mul_zero]

local macro "finishTable" : tactic => `(tactic|
  (funext k
   fin_cases k <;> apply Complex.ext <;>
     norm_num [doublet,coords,family,vertices,Density.angle,B,J,K,pair,
       Fin.sum_univ_four,map_ofNat,Complex.mul_re,Complex.mul_im] <;> ring))

set_option maxHeartbeats 4000000 in
lemma doublet_table (i j : Four) (hij : i < j) {z : ℂ} (hz : z = I ∨ z = -I) :
    ∃ (b : Fin 5) (k : Four), 2 ≤ b ∧
      doublet i j z ((1-z)/2) = coords (family b) vertices k := by
  have cases : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 0 ∧ j = 3) ∨
      (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
    revert hij
    revert i j
    decide +kernel
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rcases hz with rfl|rfl
  · refine ⟨3,1,by decide,?_⟩
    finishTable
  · refine ⟨3,0,by decide,?_⟩
    finishTable
  · refine ⟨4,1,by decide,?_⟩
    finishTable
  · refine ⟨4,0,by decide,?_⟩
    finishTable
  · refine ⟨2,3,by decide,?_⟩
    finishTable
  · refine ⟨2,2,by decide,?_⟩
    finishTable
  · refine ⟨2,0,by decide,?_⟩
    finishTable
  · refine ⟨2,1,by decide,?_⟩
    finishTable
  · refine ⟨4,2,by decide,?_⟩
    finishTable
  · refine ⟨4,3,by decide,?_⟩
    finishTable
  · refine ⟨3,2,by decide,?_⟩
    finishTable
  · refine ⟨3,3,by decide,?_⟩
    finishTable

theorem edge_row {v : State} (hv : Normalized v) (h : Perpendicular v)
    (hp : ∀ i, normSq (v i) ≤ 1/2) :
    ∃ (b : Fin 5) (k : Four), 2 ≤ b ∧ Line v (coords (family b) vertices k) := by
  obtain ⟨i,j,lt,hi,hj,e⟩ := split_evenly hv h.sparse hp
  obtain ⟨z,hz,eq⟩ : ∃ z : ℂ, (z=I ∨ z = -I) ∧ v j = z*v i := by
    rcases quarter_turn hi hj (h.orth _ _ lt.ne) with p|p
    · exact ⟨I,Or.inl rfl,p⟩
    exact ⟨-I,Or.inr rfl,p⟩
  have g : v = doublet i j z (v i) := by
    funext k
    by_cases a : k=i
    · simp [doublet,a]
    by_cases b : k=j
    · simp [doublet,b,lt.ne',eq]
    simp [doublet,a,b,e k a b]
  obtain ⟨b,k,lb,w⟩ := doublet_table i j lt hz
  refine ⟨b,k,lb,?_⟩
  rw [←w]
  exact g.symm ▸ line_doublet i j hz hi

end Physics.Canonical
