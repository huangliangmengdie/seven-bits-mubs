module

public import Physics.Pauli

/-!
# A second proof of the sign of the total correction via K₆

Identify the fifteen Pauli labels with the edges of K₆. The five rows
give a one-factorization, oriented so all six-tuples have positive sign.
For a real skew matrix an unconstrained polynomial identity regroups the
terms by opposite vertices of four-cycles. Only complementary Pfaffians
of order four and row orthogonality use the hypothesis of a pure state.

This module does not use Pauli.exact_certificate.
-/
@[expose] public section
noncomputable section
open Complex (normSq)
namespace Physics.Matching
open Fourier Pauli Blocks

abbrev Biases := Fin 16 → ℝ
abbrev Six := Fin 6
abbrev Array6 := Six → Six → ℝ
abbrev Edge := Six × Six
abbrev Triple := Edge × Edge × Edge

/-- Vertices are numbered 0 through 5 here, and 1 through 6 in the paper. -/
def skew (x : Biases) : Array6 :=
  ![![0,-x 12,x 8,x 5,x 6,x 7],
    ![x 12,0,-x 4,x 9,x 10,x 11],
    ![-x 8,x 4,0,x 13,x 14,x 15],
    ![-x 5,-x 9,-x 13,0,-x 3,x 2],
    ![-x 6,-x 10,-x 14,x 3,0,-x 1],
    ![-x 7,-x 11,-x 15,-x 2,x 1,0]]

def rowI : Triple := ((4,5),(1,2),(0,3))
def rowF : Triple := ((0,5),(1,4),(2,3))
def rowH : Triple := ((0,4),(1,3),(2,5))
def rowJ : Triple := ((3,5),(1,0),(2,4))
def rowK : Triple := ((4,3),(0,2),(1,5))

def atEdge (A : Array6) (e : Edge) := A e.1 e.2

/-- The Pfaffian of the four-by-four block on e and f, in that order. -/
def minor4 (A : Array6) (e f : Edge) :=
  atEdge A e * atEdge A f - A e.1 f.1 * A e.2 f.2 + A e.1 f.2 * A e.2 f.1

/-- Inner product of rows u and v restricted to a pair of columns. -/
def part (A : Array6) (g e : Edge) := A g.1 e.1 * A g.2 e.1 + A g.1 e.2 * A g.2 e.2

def regrouped (A : Array6) (s : ℝ) (e f g : Edge) :=
  2 * atEdge A e * atEdge A f * (s * atEdge A g - minor4 A e f) -
    part A g e * part A g f

def cyclic (L : Edge → Edge → Edge → ℝ) (t : Triple) :=
  L t.1 t.2.1 t.2.2 + L t.2.1 t.2.2 t.1 + L t.2.2 t.1 t.2.1

def allEdges (L : Edge → Edge → Edge → ℝ) :=
  cyclic L rowI + cyclic L rowF + cyclic L rowH + cyclic L rowJ + cyclic L rowK

def term (s x y z : ℝ) := 3*s*x*y*z-pairs x y z

def target (x : Biases) :=
  term (x 0) (x 1) (x 4) (x 5) + term (x 0) (x 7) (x 10) (x 13) +
  term (x 0) (x 6) (x 9) (x 15) + term (x 0) (x 2) (x 12) (x 14) +
  term (x 0) (x 3) (x 8) (x 11)

set_option maxHeartbeats 2400000 in
/-- This identity is valid for 16 *independent* real variables. -/
theorem four_cycle_regrouping (x : Biases) :
    2*target x = allEdges (regrouped (skew x) (x 0)) := by
  simp [target,term,pairs,allEdges,cyclic,rowI,rowF,rowH,rowJ,rowK,
    regrouped,minor4,atEdge,part,skew]
  ring

def correct (A : Array6) (s : ℝ) (e f g : Edge) : Prop :=
  s * atEdge A g = minor4 A e f ∧ part A g e + part A g f = 0

def good (A : Array6) (s : ℝ) (t : Triple) : Prop :=
  correct A s t.1 t.2.1 t.2.2 ∧ correct A s t.2.1 t.2.2 t.1 ∧
  correct A s t.2.2 t.1 t.2.1

def valid (x : Biases) :=
  let A := skew x
  good A (x 0) rowI ∧ good A (x 0) rowF ∧ good A (x 0) rowH ∧
    good A (x 0) rowJ ∧ good A (x 0) rowK

def squareTerm (A : Array6) (e _f g : Edge) := part A g e ^ 2

lemma one_square {A : Array6} {s : ℝ} {e f g : Edge} (h : correct A s e f g) :
    regrouped A s e f g = squareTerm A e f g := by
  unfold regrouped squareTerm
  rw [h.1,show part A g f = -part A g e by linarith only [h.2]]
  ring

lemma row_squares {A : Array6} {s : ℝ} {t : Triple} (h : good A s t) :
    cyclic (regrouped A s) t = cyclic (squareTerm A) t := by
  rw [cyclic,cyclic,one_square h.1,one_square h.2.1,one_square h.2.2]

theorem factorization {x : Biases} (h : valid x) :
    2 * target x = allEdges (squareTerm (skew x)) := by
  obtain ⟨a,b,c,d,e⟩ := h
  rw [four_cycle_regrouping,allEdges,allEdges,row_squares a,row_squares b,
    row_squares c,row_squares d,row_squares e]

def fromState (a b c d : ℂ) : Biases :=
  ![size a b c d,P01 a b c d,P02 a b c d,P03 a b c d,P04 a b c d,P05 a b c d,
    P06 a b c d,P07 a b c d,P08 a b c d,P09 a b c d,P10 a b c d,P11 a b c d,
    P12 a b c d,P13 a b c d,P14 a b c d,P15 a b c d]

set_option maxHeartbeats 7000000 in
/-- All 30 constraints reduce to polynomials of degree four in the amplitudes. -/
theorem pure_constraints (a b c d : ℂ) : valid (fromState a b c d) := by
  simp [valid,good,correct,rowI,rowF,rowH,rowJ,rowK,atEdge,minor4,part,skew,fromState]
  simp only [size,P01,P02,P03,P04,P05,P06,P07,P08,P09,P10,P11,P12,P13,P14,P15,
    mass,cross,sine,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  repeat' apply And.intro
  all_goals ring

theorem matching_certificate (a b c d : ℂ) :
    2 * (3 * size a b c d * totalTriple a b c d - totalPairs a b c d) =
      allEdges (squareTerm (skew (fromState a b c d))) := by
  rw [←factorization (pure_constraints a b c d)]
  simp [target,term,fromState,totalTriple,totalPairs,cubic]
  ring

theorem matching_nonneg {a b c d : ℂ} (nv : Vertex.unit a b c d) :
    0 ≤ totalCorrection a b c d := by
  have h := matching_certificate a b c d
  have k : 0 ≤ allEdges (squareTerm (skew (fromState a b c d))) := by
    unfold allEdges cyclic squareTerm
    positivity
  rw [show size a b c d = 1 from nv] at h
  rw [correction_eq]
  linarith only [k,h]

end Physics.Matching
