module

public import Physics.Four

/-!
# The Brierley–Weigert–Bengtsson measurements

All matrices below act on a state to give *outcome amplitudes*. Their rows
are conjugate transposes of the columns in the paper. Parameters are unit
complex numbers, so no numerical approximation to any angle is involved.
-/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace Physics

def Phase (z : ℂ) : Prop := normSq z = 1
def Sign (z : ℂ) : Prop := z = 1 ∨ z = -1

lemma Phase.inv {z : ℂ} (hz : Phase z) : conj z * z = 1 := by
  rw [← normSq_eq_conj_mul_self, show normSq z = 1 from hz, ofReal_one]

lemma Phase.ne {z : ℂ} (hz : Phase z) : z ≠ 0 :=
  normSq_pos.mp (by rw [show normSq z = 1 from hz]; norm_num)

lemma Phase.neg {z : ℂ} (hz : Phase z) : Phase (-z) := by
  simpa [Phase] using hz

lemma Phase.mul_conj {w z : ℂ} (hw : Phase w) (hz : Phase z) : Phase (w * conj z) := by
  unfold Phase
  rw [normSq_mul, normSq_conj, show normSq w = 1 from hw, show normSq z = 1 from hz, one_mul]

lemma sign_neg (z : ℂ) : Sign (-z) ↔ Sign z := by
  simp [Sign, or_comm, neg_eq_iff_eq_neg]

def F (X : ℂ) : Mat4 := fun i j =>
  ![![(1:ℂ), 1, 1, 1],
    ![1, 1, -1, -1],
    ![1, -1, X, -X],
    ![1, -1, -X, X]] i j / 2

def B (Y Z : ℂ) : Mat4 := fun i j =>
  ![![(1:ℂ), 1, Y, -Y],
    ![1, 1, -Y, Y],
    ![1, -1, Z, Z],
    ![1, -1, -Z, -Z]] i j / 2

def J (R S : ℂ) : Mat4 := fun i j =>
  ![![(1:ℂ), R, -1, R],
    ![1, -R, -1, -R],
    ![1, S, 1, -S],
    ![1, -S, 1, S]] i j / 2

def K (R S : ℂ) : Mat4 := fun i j =>
  ![![(1:ℂ), R, R, -1],
    ![1, -R, -R, -1],
    ![1, S, -S, 1],
    ![1, -S, S, 1]] i j / 2

/-- The transition from F coordinates to B (= the H basis of the paper). -/
def W (L Z : ℂ) : Mat4 := fun i j =>
  ![![(1:ℂ), 1, L, -L],
    ![1, 1, -L, L],
    ![Z, -Z, 1, 1],
    ![-Z, Z, 1, 1]] i j / 2

lemma four_cases (i : Four) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

variable {X Y Z R S L : ℂ}

theorem F_unbiased (hx : Phase X) : Unbiased (F X) := by
  constructor
  · intro v
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [back, act, F, Fin.sum_univ_four, map_ofNat]
    · ring
    · ring
    · linear_combination (v 2 - v 3)/2 * hx.inv
    · linear_combination (v 3 - v 2)/2 * hx.inv
  · intro i j
    unfold Phase at hx
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      rcases four_cases j with rfl|rfl|rfl|rfl <;>
      norm_num [F, normSq_div, normSq_neg, normSq_ofNat, hx]

theorem B_unbiased (hy : Phase Y) (hz : Phase Z) : Unbiased (B Y Z) := by
  constructor
  · intro v
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [back, act, B, Fin.sum_univ_four, map_ofNat]
    · ring
    · ring
    · linear_combination (v 2 - v 3)/2 * hy.inv + (v 2 + v 3)/2 * hz.inv
    · linear_combination (v 3 - v 2)/2 * hy.inv + (v 2 + v 3)/2 * hz.inv
  · intro i j
    unfold Phase at hy hz
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      rcases four_cases j with rfl|rfl|rfl|rfl <;>
      norm_num [B, normSq_div, normSq_neg, normSq_ofNat, hy, hz]

theorem J_unbiased (hr : Phase R) (hs : Phase S) : Unbiased (J R S) := by
  constructor
  · intro v
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [back, act, J, Fin.sum_univ_four, map_ofNat]
    · ring
    · linear_combination (v 1 + v 3)/2 * hr.inv + (v 1 - v 3)/2 * hs.inv
    · ring
    · linear_combination (v 1 + v 3)/2 * hr.inv + (v 3 - v 1)/2 * hs.inv
  · intro i j
    unfold Phase at hr hs
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      rcases four_cases j with rfl|rfl|rfl|rfl <;>
      norm_num [J, normSq_div, normSq_neg, normSq_ofNat, hr, hs]

theorem W_unbiased (hl : Phase L) (hz : Phase Z) : Unbiased (W L Z) := by
  constructor
  · intro v
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      simp [back, act, W, Fin.sum_univ_four, map_ofNat]
    · linear_combination (v 0 - v 1)/2 * hz.inv
    · linear_combination (v 1 - v 0)/2 * hz.inv
    · linear_combination (v 2 - v 3)/2 * hl.inv
    · linear_combination (v 3 - v 2)/2 * hl.inv
  · intro i j
    unfold Phase at hl hz
    rcases four_cases i with rfl|rfl|rfl|rfl <;>
      rcases four_cases j with rfl|rfl|rfl|rfl <;>
      norm_num [W, normSq_div, normSq_neg, normSq_ofNat, hl, hz]

theorem transition (hx : Phase X) (Y Z : ℂ) (v : State) :
    act (W (Y * conj X) Z) (act (F X) v) = act (B Y Z) v := by
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;>
    simp [act, W, F, B, Fin.sum_univ_four]
  · linear_combination Y * (v 2 - v 3)/2 * hx.inv
  · linear_combination Y * (v 3 - v 2)/2 * hx.inv
  · ring
  · ring

theorem FB_pair (hx : Phase X) (hy : Phase Y) (hz : Phase Z) {v : State} (hv : Normalized v) :
    PairBound (act (F X) v) (act (B Y Z) v) := by
  rw [← transition hx]
  exact (W_unbiased (hy.mul_conj hx) hz).pair ((F_unbiased hx).ortho.normalized hv)

end Physics
