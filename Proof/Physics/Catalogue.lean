module
public import Physics.Directions

/-!
# A finite catalogue of directions in the vertex basis

Labels have an ordered support and fix the first nonzero coefficient.
The complex scale accounts for the arbitrary common phase.
-/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_sub normSq_add normSq_conj normSq_eq_zero normSq_mul)
open scoped ComplexConjugate
namespace Physics.Rays
open Pauli Blocks Vertex

lemma cross_neg_left (a b : ℂ) : cross (-a) b = -cross a b := by simp [cross]; ring
lemma cross_neg_right (a b : ℂ) : cross a (-b) = -cross a b := by simp [cross]; ring
lemma sine_neg_left (a b : ℂ) : sine (-a) b = -sine a b := by simp [sine]; ring
lemma sine_neg_right (a b : ℂ) : sine a (-b) = -sine a b := by simp [sine]; ring
lemma cross_I_left (a b : ℂ) : cross (I*a) b = sine a b := by
  simp [cross,sine,Complex.mul_re,Complex.mul_im]; ring
lemma cross_I_right (a b : ℂ) : cross a (I*b) = -sine a b := by
  simp [cross,sine,Complex.mul_re,Complex.mul_im]; ring
lemma sine_I_left (a b : ℂ) : sine (I*a) b = -cross a b := by
  simp [cross,sine,Complex.mul_re,Complex.mul_im]; ring
lemma sine_I_right (a b : ℂ) : sine a (I*b) = cross a b := by
  simp [cross,sine,Complex.mul_re,Complex.mul_im]
lemma cross_self (a : ℂ) : cross a a = 2*normSq a := by simp [cross,Complex.mul_conj]
lemma sine_self (a : ℂ) : sine a a = 0 := by simp [sine,Complex.mul_im];ring
lemma cross_l (a : ℂ) : cross 0 a = 0 := by simp [cross]
lemma cross_r (a : ℂ) : cross a 0 = 0 := by simp [cross]
lemma sine_l (a : ℂ) : sine 0 a = 0 := by simp [sine]
lemma sine_r (a : ℂ) : sine a 0 = 0 := by simp [sine]

inductive Label where
  | vertex (i : Fin 4)
  | pair (i : Fin 6) (p : Fin 4)
  | full (p q r : Fin 4)
  deriving DecidableEq, Fintype

def turn (p : Fin 4) (a : ℂ) : ℂ := ![a,-a,I*a,-(I*a)] p

def rep : Label → ℂ → State
  | .vertex i, a =>
    ![![a,0,0,0],![0,a,0,0],![0,0,a,0],![0,0,0,a]] i
  | .pair i p, a =>
    let b := turn p a
    ![![a,b,0,0],![a,0,b,0],![a,0,0,b],![0,a,b,0],![0,a,0,b],![0,0,a,b]] i
  | .full p q r, a => ![a,turn p a,turn q a,turn r a]

def width : Label → ℝ
  | .vertex _ => 1
  | .pair _ _ => 2
  | .full _ _ _ => 4

/-- Vertices, real midpoints and full-support words with two imaginary signs. -/
def allowed : Label → Bool
  | .vertex _ => true
  | .pair _ p => decide (p.val < 2)
  | .full p q r => decide (p.val / 2 + q.val / 2 + r.val / 2 = 2)

abbrev Catalogue := {l : Label // allowed l = true}

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem catalogue_size : Fintype.card Catalogue = 40 := by
  decide +kernel

def frame (w : State) := V (w 0) (w 1) (w 2) (w 3)

lemma turn_norm (p : Fin 4) (a : ℂ) : normSq (turn p a) = normSq a := by
  fin_cases p <;> simp [turn,normSq_mul]

lemma normalized_rep (l : Label) (a : ℂ) :
    Normalized (frame (rep l a)) ↔ normSq a = 1/width l := by
  rw [frame,normalized_iff,unit]
  cases l with
  | vertex i => fin_cases i <;> simp [rep,width]
  | pair i p =>
    fin_cases i <;> simp [rep,width,turn_norm] <;>
      constructor <;> intro h <;> linarith
  | full p q r =>
    simp [rep,width,turn_norm]
    constructor <;> intro h <;> linarith

lemma turn_of_axis {a b : ℂ} (h : axis a b) : ∃ p, b=turn p a := by
  rcases h with (e|e)|(e|e)
  · exact ⟨0,e⟩
  · exact ⟨1,e⟩
  · exact ⟨2,e⟩
  · exact ⟨3,e⟩

end Physics.Rays
