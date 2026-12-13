module

public import Physics.Subsets
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Projective measurements of a complex density matrix

The row maps are the same as in the pure-state theorem. The frame identity
is a polynomial identity valid even for a non-Hermitian input matrix.
-/
@[expose] public section
noncomputable section
open Finset
open Complex (I normSq)
open scoped Real ComplexConjugate ComplexOrder
namespace Physics.Density

abbrev DM := Matrix Four Four ℂ

def family : Fin 5 → Mat4 :=
  ![fun i j => if i = j then 1 else 0, F (twist (π/2)),
    B (-cisBar (π/2)) (cisBar (π/2)), J (cisBar (π/2)) (cisBar (π/2)),
    K (cisBar (π/2)) (cisBar (π/2))]

def entry (M : DM) (U : Mat4) (k : Four) :=
  ∑ i, ∑ j, U k i * M i j * conj (U k j)

def distribution (M : DM) (b : Fin 5) (k : Four) := (entry M (family b) k).re
def projector (v : State) : DM := Matrix.vecMulVec v (fun i => conj (v i))
def purity (M : DM) := (M * M).trace.re
def measured (M : DM) (b : Fin 5) := entropy (distribution M b) / bit
def total (M : DM) := ∑ b, measured M b

lemma angle : cisBar (π/2) = -I := by
  rw [cisBar, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I,Complex.conj_I]

lemma pivot : twist (π/2) = -1 := by rw [twist,angle,neg_mul_neg,Complex.I_mul_I]

lemma identity_act (v : State) : act (family 0) v = v := by
  funext i
  simp [family,act]

lemma act_norm (b : Fin 5) {v : State} (hv : Normalized v) :
    Normalized (act (family b) v) := by
  have W := cisBar_phase (π/2)
  fin_cases b
  · exact (identity_act v).symm ▸ hv
  · exact (F_unbiased (twist_phase _)).ortho.normalized hv
  · exact (B_unbiased W.neg W).ortho.normalized hv
  · exact (J_unbiased W W).ortho.normalized hv
  · have E : act (J (cisBar (π/2)) (cisBar (π/2))) (flip23 v) = act (family 4) v := by
      funext i
      fin_cases i <;> simp [flip23,act,J,K,family,Fin.sum_univ_four] <;> ring
    exact (E ▸ (J_unbiased W W).ortho.normalized (flip23_normalized hv) :
      Normalized (act (family 4) v))

lemma entry_projector (v : State) (U : Mat4) (k : Four) :
    entry (projector v) U k = (prob (act U v) k : ℂ) := by
  rw [prob,Complex.normSq_eq_conj_mul_self]
  simp only [entry,projector,Matrix.vecMulVec_apply,act,map_sum,map_mul,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

lemma pure_probability (v : State) (b : Fin 5) :
    distribution (projector v) b = prob (act (family b) v) := by
  funext k
  rw [distribution, entry_projector, Complex.ofReal_re]

lemma pure_measured (v : State) (b : Fin 5) :
    measured (projector v) b = Rays.measurements v b := by
  rw [measured,pure_probability]
  fin_cases b
  · change entropy (prob (act (family 0) v)) / bit = info v
    rw [identity_act]
    rfl
  all_goals rfl

theorem pure_total (v : State) : total (projector v) = mub v := by
  simp only [total,pure_measured,Rays.measurements_sum]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
theorem frame_identity (M : DM) :
    ∑ b, ∑ k, (entry M (family b) k)^2 = M.trace^2 + (M * M).trace := by
  simp [entry,family,Fin.sum_univ_five,Fin.sum_univ_four,angle,pivot,F,B,J,K,
    Matrix.trace, Matrix.mul_apply, Matrix.diag_apply, map_ofNat]
  ring_nf
  norm_num [Complex.I_sq,show I^4 = 1 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Complex.I_sq];norm_num]
  ring

end Physics.Density
