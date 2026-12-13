module

public import Physics.Mixtures

/-! # The stability theorem in angular form -/
@[expose] public section
noncomputable section
open Real
namespace Physics.Stability
open Binary

/-- Angular distance to πℤ, folded to [0,π/2]. -/
def detuning (a : ℝ) := arccos |cos a|

def worst (a b c : ℝ) := max (detuning a) (max (detuning b) (detuning c))

def dStar (y z r s t u : ℝ) :=
  min (min (worst z r t) (worst y r u)) (min (worst y s t) (worst z s u))

def g (a : ℝ) := binEntropy (sin (a/2)^2) / bit

private def foldOverlap (s : ℝ) := 2*arccos s

private lemma decreasing : Antitone foldOverlap :=
  fun _ _ h => mul_le_mul_of_nonneg_left (arccos_le_arccos h) (by norm_num)

lemma g_cos (a : ℝ) : g a = h (cos a) := by
  rw [g,sin_sq_eq_half_sub,show 2*(a/2)=a by ring,
    show 1/2-cos a/2=1-(1+cos a)/2 by ring,binEntropy_one_sub,h]

lemma half_angle (t : ℝ) : cos (detuning t / 2) = overlap t := by
  unfold detuning
  rw [cos_half (by linarith [arccos_nonneg |cos t|,pi_pos]) (arccos_le_pi _),
    cos_arccos ((by norm_num : (-1:ℝ) ≤ 0).trans (abs_nonneg _)) (abs_cos_le_one _),overlap]

private lemma fold_one (t : ℝ) : foldOverlap (overlap t) = detuning t := by
  have l : 0 ≤ detuning t := arccos_nonneg _
  have r : detuning t ≤ π := arccos_le_pi _
  rw [foldOverlap,←half_angle,arccos_cos (by linarith) (by linarith [pi_pos])]
  ring

lemma dStar_eq (y z r s t u : ℝ) :
    dStar y z r s t u = 2*arccos (closest y z r s t u) := by
  change _ = foldOverlap _
  simp only [dStar,closest,worst,star,decreasing.map_max,decreasing.map_min,fold_one]

theorem angle_bound (x y z r s t u : ℝ) :
    g (dStar y z r s t u / 2) ≤ qFive x y z r s t u - 4 ∧
    qFive x y z r s t u - 4 ≤ 3*g (dStar y z r s t u) := by
  have L := closest_bounds y z r s t u
  rw [g_cos,g_cos,dStar_eq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    cos_two_mul,cos_arccos (by linarith : -1 ≤ closest y z r s t u) L.2]
  exact qFive_stability x y z r s t u

end Physics.Stability
