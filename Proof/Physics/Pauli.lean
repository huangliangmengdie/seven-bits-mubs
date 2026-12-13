module

public import Physics.Scalar

/-!
# A sum of squares for the complete set in dimension four

Pᵢ denotes the bias of Pauli number i, in lexicographic order I, X, Y, Z
on each factor, with the identity at 0 omitted. The five triples below
are precisely the five commuting classes in the vertex frame.

The purely algebraic certificate is homogeneous. No normalization,
positivity or division is needed in its verification.
-/
@[expose] public section
noncomputable section
open Complex (normSq)
open scoped ComplexConjugate
namespace Physics.Pauli
open Blocks Fourier

def sine (a b : ℂ) := 2 * (conj a * b).im
def size (a b c d : ℂ) := normSq a + normSq b + normSq c + normSq d

def P01 (a b c d : ℂ) := cross a b + cross c d
def P02 (a b c d : ℂ) := sine a b + sine c d
def P03 (a b c d : ℂ) := mass a c - mass b d
def P04 (a b c d : ℂ) := cross a c + cross b d
def P05 (a b c d : ℂ) := cross a d + cross b c
def P06 (a b c d : ℂ) := sine a d - sine b c
def P07 (a b c d : ℂ) := cross a c - cross b d
def P08 (a b c d : ℂ) := sine a c + sine b d
def P09 (a b c d : ℂ) := sine a d + sine b c
def P10 (a b c d : ℂ) := -cross a d + cross b c
def P11 (a b c d : ℂ) := sine a c - sine b d
def P12 (a b c d : ℂ) := mass a b - mass c d
def P13 (a b c d : ℂ) := cross a b - cross c d
def P14 (a b c d : ℂ) := sine a b - sine c d
def P15 (a b c d : ℂ) := mass a d - mass b c

def cubic (x y z : ℝ) := x*y*z

def totalEnergy (a b c d : ℂ) :=
  energy (P01 a b c d) (P04 a b c d) (P05 a b c d) +
  energy (P07 a b c d) (P10 a b c d) (P13 a b c d) +
  energy (P06 a b c d) (P09 a b c d) (P15 a b c d) +
  energy (P02 a b c d) (P12 a b c d) (P14 a b c d) +
  energy (P03 a b c d) (P08 a b c d) (P11 a b c d)

def totalTriple (a b c d : ℂ) :=
  cubic (P01 a b c d) (P04 a b c d) (P05 a b c d) +
  cubic (P07 a b c d) (P10 a b c d) (P13 a b c d) +
  cubic (P06 a b c d) (P09 a b c d) (P15 a b c d) +
  cubic (P02 a b c d) (P12 a b c d) (P14 a b c d) +
  cubic (P03 a b c d) (P08 a b c d) (P11 a b c d)

def totalPairs (a b c d : ℂ) :=
  pairs (P01 a b c d) (P04 a b c d) (P05 a b c d) +
  pairs (P07 a b c d) (P10 a b c d) (P13 a b c d) +
  pairs (P06 a b c d) (P09 a b c d) (P15 a b c d) +
  pairs (P02 a b c d) (P12 a b c d) (P14 a b c d) +
  pairs (P03 a b c d) (P08 a b c d) (P11 a b c d)

def totalCorrection (a b c d : ℂ) :=
  correction (P01 a b c d) (P04 a b c d) (P05 a b c d) +
  correction (P07 a b c d) (P10 a b c d) (P13 a b c d) +
  correction (P06 a b c d) (P09 a b c d) (P15 a b c d) +
  correction (P02 a b c d) (P12 a b c d) (P14 a b c d) +
  correction (P03 a b c d) (P08 a b c d) (P11 a b c d)

/-- The fifteen quadratic forms are squared individually. -/
def certificate (a b c d : ℂ) :=
  (P02 a b c d*P03 a b c d - P06 a b c d*P07 a b c d)^2 +
  (P01 a b c d*P03 a b c d - P13 a b c d*P15 a b c d)^2 +
  (P01 a b c d*P02 a b c d - P09 a b c d*P10 a b c d)^2 +
  (P08 a b c d*P12 a b c d - P09 a b c d*P13 a b c d)^2 +
  (P02 a b c d*P07 a b c d - P03 a b c d*P06 a b c d)^2 +
  (P01 a b c d*P07 a b c d + P08 a b c d*P14 a b c d)^2 +
  (P01 a b c d*P06 a b c d + P11 a b c d*P12 a b c d)^2 +
  (P04 a b c d*P12 a b c d - P07 a b c d*P15 a b c d)^2 +
  (P02 a b c d*P11 a b c d + P04 a b c d*P13 a b c d)^2 +
  (P01 a b c d*P11 a b c d + P06 a b c d*P12 a b c d)^2 +
  (P01 a b c d*P10 a b c d - P02 a b c d*P09 a b c d)^2 +
  (P04 a b c d*P08 a b c d - P06 a b c d*P10 a b c d)^2 +
  (P02 a b c d*P15 a b c d + P05 a b c d*P08 a b c d)^2 +
  (P01 a b c d*P15 a b c d - P03 a b c d*P13 a b c d)^2 +
  (P01 a b c d*P14 a b c d + P07 a b c d*P08 a b c d)^2

theorem certificate_nonneg (a b c d : ℂ) : 0 ≤ certificate a b c d := by
  unfold certificate
  positivity

theorem correction_eq (a b c d : ℂ) :
    totalCorrection a b c d = 3 * totalTriple a b c d - totalPairs a b c d := by
  unfold totalCorrection totalTriple totalPairs correction cubic
  ring

theorem parseval (a b c d : ℂ) : totalEnergy a b c d = 3 * size a b c d ^ 2 := by
  unfold totalEnergy energy size
  simp only [P01, P02, P03, P04, P05,
    P06, P07, P08, P09, P10,
    P11, P12, P13, P14, P15,
    mass, cross, sine, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

set_option maxHeartbeats 16000000 in
/-- The polynomial identity that turns five signed corrections into a sum of squares. -/
theorem exact_certificate (a b c d : ℂ) :
    2 * (3 * size a b c d * totalTriple a b c d - totalPairs a b c d) =
      certificate a b c d := by
  unfold totalTriple totalPairs certificate cubic pairs size
  simp only [P01, P02, P03, P04, P05,
    P06, P07, P08, P09, P10,
    P11, P12, P13, P14, P15,
    mass, cross, sine, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

theorem totalCorrection_nonneg {a b c d : ℂ} (nv : Vertex.unit a b c d) :
    0 ≤ totalCorrection a b c d := by
  have H := exact_certificate a b c d
  rw [show size a b c d = 1 from nv] at H
  rw [correction_eq]
  linarith only [H,certificate_nonneg a b c d]

end Physics.Pauli
