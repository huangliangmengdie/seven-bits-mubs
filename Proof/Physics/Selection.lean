module

public import Physics.Catalogue

/-!
# Exact test of the 92 candidate support-and-phase patterns

All logarithms have already disappeared by Pauli.mub_eq_iff. Each remaining
test normalizes a rational expression. The scale a remains an arbitrary
complex number with a prescribed squared modulus.
-/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_eq_zero)
namespace Physics.Rays
open Pauli Blocks Vertex

def algebraic (w : State) :=
  pauliQuantized (w 0) (w 1) (w 2) (w 3) ∧ totalPairs (w 0) (w 1) (w 2) (w 3) = 0

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 5000 in
theorem test_words (l : Label) (a : ℂ) (h : normSq a = 1 / width l) :
    algebraic (rep l a) ↔ allowed l = true := by
  cases l
  case' vertex i => fin_cases i
  case' pair i p => fin_cases i <;> fin_cases p
  case' full p q r => fin_cases p <;> fin_cases q <;> fin_cases r
  all_goals
    simp [algebraic,rep,turn]
    simp only [pauliQuantized,quantized,totalPairs,Fourier.pairs, P01,P02,P03,P04,P05,
      P06,P07,P08,P09,P10,P11,P12,P13,P14,P15,mass,
      cross_neg_left,cross_neg_right,sine_neg_left,sine_neg_right,cross_I_left,
      cross_I_right,sine_I_left,sine_I_right,cross_self,sine_self,cross_l,cross_r,sine_l,sine_r,
      Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_I,map_zero,h]
    norm_num [allowed,width]

end Physics.Rays
