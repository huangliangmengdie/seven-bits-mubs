module

public import Physics.Stability

/-!
# Arbitrary finite ensembles of pure states

This is the operational form of the mixed-state extension: first mix the
Born probabilities at each outcome, then evaluate the Shannon entropy.
The spectral decomposition of a density matrix supplies such an ensemble.
-/
@[expose] public section
noncomputable section
open Finset Real
open scoped Real
namespace Physics

structure Ensemble (ι : Type*) [Fintype ι] where
  weight : ι → ℝ
  state : ι → State
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1
  norm : ∀ i, Normalized (state i)

abbrev Measurement := State → State

namespace Ensemble
variable {ι : Type*} [Fintype ι] (e : Ensemble ι)

def outcome (A : Measurement) (k : Four) : ℝ :=
  ∑ i, e.weight i * prob (A (e.state i)) k

def measured (A : Measurement) : ℝ := (∑ k, negMulLog (e.outcome A k)) / bit

lemma info_as_sum (x : State) : info x = (∑ i, negMulLog (prob x i)) / bit := by
  simp only [info,H,entropy,negMulLog_def,neg_mul,sum_neg_distrib]

lemma concavity (A : Measurement) :
    ∑ i, e.weight i * info (A (e.state i)) ≤ e.measured A := by
  have L (k : Four) :
      ∑ i, e.weight i * negMulLog (prob (A (e.state i)) k) ≤ negMulLog (e.outcome A k) := by
    have W := Real.concaveOn_negMulLog.le_map_sum (t:=univ) (w:=e.weight)
      (p:=fun i => prob (A (e.state i)) k) (fun i _ => e.nonneg i) e.total
      (fun i _ => Complex.normSq_nonneg _)
    simpa only [smul_eq_mul,outcome] using W
  simp only [info_as_sum, measured,←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun i _ => L i)) bit_pos.le

def pureSum (L : List Measurement) (v : State) := (L.map (fun A => info (A v))).sum

def measureSum (L : List Measurement) := (L.map e.measured).sum

theorem jensen (L : List Measurement) :
    ∑ i, e.weight i * pureSum L (e.state i) ≤ e.measureSum L := by
  induction L with
  | nil => simp [pureSum,measureSum]
  | cons A L ih =>
    simp only [pureSum,measureSum,List.map_cons,List.sum_cons,mul_add,sum_add_distrib]
    exact add_le_add (e.concavity A) ih

theorem lift_lower {r : ℝ} {L : List Measurement}
    (h : ∀ v, Normalized v → r ≤ pureSum L v) : r ≤ e.measureSum L := by
  apply le_trans _ (e.jensen L)
  have W : ∑ i, e.weight i * r ≤ ∑ i, e.weight i * pureSum L (e.state i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h _ (e.norm i)) (e.nonneg i)
  rwa [←sum_mul,e.total,one_mul] at W

def fiveBases (x y z r s t u : ℝ) : List Measurement :=
  [id,act (F (twist x)),act (B (-cisBar y) (cisBar z)),act (J (cisBar r) (cisBar s)),
    act (K (cisBar t) (cisBar u))]

lemma five_pure (x y z r s t u : ℝ) (v : State) :
    pureSum (fiveBases x y z r s t u) v = five x y z r s t u v := by
  simp only [pureSum,fiveBases,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    id_eq,five,add_zero,add_assoc]

theorem grid {x y z r s t u : ℝ}
    (hx : Quarter x) (hy : Grid y) (hz : Grid z) (hr : Grid r) (hs : Grid s)
    (ht : Grid t) (hu : Grid u) :
    7-maxDegree y z r s t u ≤ e.measureSum (fiveBases x y z r s t u) := by
  apply e.lift_lower
  intro v hv
  rw [five_pure]
  exact grid_lower hx hy hz hr hs ht hu hv

theorem mub :
    7 ≤ e.measureSum (fiveBases (π/2) (π/2) (π/2) (π/2) (π/2) (π/2) (π/2)) := by
  have H : Grid (π/2) := Or.inr halfPi_quarter
  simpa only [←qFive_grid halfPi_quarter H H H H H H,qFive_mub] using
    e.grid halfPi_quarter H H H H H H

theorem stability (x y z r s t u : ℝ) :
    4 + Binary.h (Stability.closest y z r s t u) ≤ e.measureSum (fiveBases x y z r s t u) := by
  apply e.lift_lower
  intro v hv
  rw [five_pure]
  exact Stability.lower x y z r s t u hv

theorem four (x r s t u : ℝ) :
    4 ≤ e.measureSum [id,act (F (twist x)),act (J (cisBar r) (cisBar s)),
      act (K (cisBar t) (cisBar u))] := by
  apply e.lift_lower
  intro v hv
  simpa only [pureSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    id_eq,IFJK,add_zero,add_assoc] using IFJK_ge_four x r s t u hv

theorem threeJ (x r s : ℝ) :
    3 ≤ e.measureSum [id,act (F (twist x)),act (J (cisBar r) (cisBar s))] := by
  apply e.lift_lower
  intro v hv
  simpa only [pureSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    id_eq,add_zero,add_assoc] using triple_J (twist_phase x) (cisBar_phase r) (cisBar_phase s) hv

theorem threeK (x t u : ℝ) :
    3 ≤ e.measureSum [id,act (F (twist x)),act (K (cisBar t) (cisBar u))] := by
  apply e.lift_lower
  intro v hv
  simpa only [pureSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    id_eq,add_zero,add_assoc] using triple_K (twist_phase x) (cisBar_phase t) (cisBar_phase u) hv

end Ensemble
end Physics
