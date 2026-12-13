module

public import Physics.Tomography

/-!
# Spectral ensembles and purity

A state is a positive semidefinite complex matrix of trace one.
The weights and normalized vectors used below come from the spectral
theorem, with no assumptions on multiplicities or rank.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Real ComplexConjugate ComplexOrder
namespace Physics.Density

structure Valid (M : DM) : Prop where
  psd : M.PosSemidef
  unitTrace : M.trace = 1

variable {M : DM}

lemma pure_trace {v : State} (hv : Normalized v) : (projector v).trace = 1 := by
  have h := congrArg (fun r : ℝ => (r:ℂ)) hv
  simp only [Complex.ofReal_sum,prob,Complex.normSq_eq_conj_mul_self,Complex.ofReal_one] at h
  simpa [projector, Matrix.trace, Matrix.vecMulVec_apply, mul_comm] using h

lemma idempotent {v : State} (hv : Normalized v) :
    projector v * projector v = projector v := by
  ext i j
  rw [Matrix.mul_apply]
  conv_rhs => rw [←one_mul (projector v i j), ←pure_trace hv]
  simp only [Matrix.trace,Matrix.diag_apply,projector,Matrix.vecMulVec_apply,sum_mul]
  exact sum_congr rfl fun k _ => by ring

lemma pure_valid {v : State} (hv : Normalized v) : Valid (projector v) := by
  refine ⟨?_,pure_trace hv⟩
  exact Matrix.posSemidef_vecMulVec_self_star v

lemma pure_purity {v : State} (hv : Normalized v) : purity (projector v) = 1 := by
  rw [purity,idempotent hv,pure_trace hv,Complex.one_re]

namespace Valid

variable (h : Valid M)

def w (h : Valid M) : Four → ℝ := h.psd.1.eigenvalues
def vec (h : Valid M) (i : Four) : State := fun j => h.psd.1.eigenvectorUnitary j i

lemma nonneg (i : Four) : 0 ≤ h.w i := h.psd.eigenvalues_nonneg i

lemma sum_w : ∑ i, h.w i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one,←h.unitTrace]
  exact h.psd.1.trace_eq_sum_eigenvalues.symm

lemma norm (i : Four) : Normalized (h.vec i) := by
  have a := congrArg (fun N : DM => N i i)
    (Unitary.coe_star_mul_self h.psd.1.eigenvectorUnitary)
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  simpa [Matrix.mul_apply,Matrix.star_eq_conjTranspose,prob,vec,
    Complex.normSq_eq_conj_mul_self] using a

lemma decompose (j k : Four) :
    M j k = ∑ i, (h.w i : ℂ) * projector (h.vec i) j k := by
  have e := h.psd.1.spectral_theorem
  conv_lhs => rw [e,Unitary.conjStarAlgAut_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Function.comp_apply,Complex.star_def,projector,Matrix.vecMulVec_apply,w,vec]
  refine sum_congr rfl fun i _ => ?_
  change (_ : ℂ) * (h.psd.1.eigenvalues i : ℂ) * _ = _
  ring

lemma spectral_purity : purity M = ∑ i, h.w i ^ 2 := by
  let U := h.psd.1.eigenvectorUnitary
  let D := Matrix.diagonal (RCLike.ofReal ∘ h.psd.1.eigenvalues : Four → ℂ)
  have e : M = Unitary.conjStarAlgAut ℂ DM U D := h.psd.1.spectral_theorem
  unfold purity
  conv_lhs => rw [e,←map_mul,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self,one_mul]
  dsimp only [D]
  rw [Matrix.diagonal_mul_diagonal,Matrix.trace_diagonal, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  change ((h.w i:ℂ)*h.w i).re = _
  simp [sq]

lemma entry_mixed (U : Mat4) (k : Four) :
    entry M U k = ∑ i, (h.w i : ℂ) * (prob (act U (h.vec i)) k : ℂ) := by
  simp only [←entry_projector,entry]
  simp_rw [h.decompose]
  simp only [mul_sum,sum_mul]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  refine sum_congr rfl fun i _ => ?_
  ring

lemma probability (b : Fin 5) :
    distribution M b = ∑ i, h.w i • distribution (projector (h.vec i)) b := by
  funext k
  rw [distribution,h.entry_mixed,Complex.re_sum,Finset.sum_apply]
  simp [pure_probability]

include h in
lemma entry_real (b : Fin 5) (k : Four) :
    entry M (family b) k = (distribution M b k : ℂ) := by
  rw [distribution,h.entry_mixed,Complex.re_sum,Complex.ofReal_sum]
  simp

include h in
theorem collision : ∑ b, ∑ k, distribution M b k ^ 2 = 1 + purity M := by
  have a := congrArg Complex.re (frame_identity M)
  simp only [h.entry_real,h.unitTrace,one_pow,← Complex.ofReal_pow,
    Complex.re_sum,Complex.add_re,Complex.one_re,Complex.ofReal_re] at a
  exact a

lemma weight_le_one (i : Four) : h.w i ≤ 1 := by
  rw [←h.sum_w]
  exact single_le_sum (f:=h.w) (fun j _ => h.nonneg j) (mem_univ i)

include h in
theorem purity_le_one : purity M ≤ 1 := by
  rw [h.spectral_purity,←h.sum_w]
  exact sum_le_sum fun i _ => pow_two (h.w i) ▸
    mul_le_of_le_one_right (h.nonneg i) (h.weight_le_one i)

include h in
theorem rank_one (eq : purity M = 1) :
    ∃ v : State, Normalized v ∧ M = projector v := by
  have a : ∑ i, (h.w i - h.w i ^ 2) = 0 := by
    rw [sum_sub_distrib,h.sum_w,←h.spectral_purity,eq,sub_self]
  have ww (i : Four) : h.w i = 0 ∨ h.w i = 1 := by
    have z := (sum_eq_zero_iff_of_nonneg (f:=fun j => h.w j - h.w j ^ 2)
      (fun j _ => sub_nonneg.mpr (by rw [sq]; exact mul_le_of_le_one_right (h.nonneg j) (h.weight_le_one j)))).mp a i (mem_univ i)
    rcases mul_eq_zero.mp (show h.w i * (h.w i - 1) = 0 by linarith only [z]) with r|r
    · exact Or.inl r
    exact Or.inr (sub_eq_zero.mp r)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, h.w i ≠ 0 by rw [h.sum_w]; norm_num)
  have hi' := (ww i).resolve_left hi
  refine ⟨h.vec i, h.norm i, ?_⟩
  have rest : ∑ j ∈ univ.erase i, h.w j = 0 := by
    have a' := sum_erase_add univ h.w (mem_univ i)
    rw [hi',h.sum_w] at a'
    linarith
  ext j k
  rw [h.decompose, sum_eq_single_of_mem i (mem_univ i)]
  · rw [hi',Complex.ofReal_one,one_mul]
  · intro l _ hl
    have e := (sum_eq_zero_iff_of_nonneg (fun l _ => h.nonneg l)).mp rest l
      (mem_erase.mpr ⟨hl,mem_univ _⟩)
    rw [e,Complex.ofReal_zero,zero_mul]

end Valid
end Physics.Density
