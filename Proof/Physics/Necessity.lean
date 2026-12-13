module

public import Physics.Support

/-!
# Necessity of Scacchetti's three conditions

B is the measurement called H in the source. To avoid confusing it with
Shannon entropy, H is reserved for the entropy function in this development.
-/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate
namespace Physics

def Conditions (X Y Z R S : ℂ) : Prop :=
  (Sign R ∧ Sign S) ∨ (Sign X ∧ Sign Y ∧ Sign Z) ∨
  ((Sign R ∨ Sign S) ∧ (Sign Y ∨ Sign Z))

def total (X Y Z : ℂ) (M : Mat4) (v : State) : ℝ :=
  H v + H (act (F X) v) + H (act (B Y Z) v) + H (act M v)

variable {X Y Z R S : ℂ} {v : State}

lemma first_F (X : ℂ) (i : Four) : F X 0 i = 1/2 := by
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rfl

/-- If all four distributions are binary and flat, a pair of rows can be
    tested directly. In a fixed half of the coordinates the J phases matter,
    across the two halves the F and B phases matter. -/
theorem binary_necessity (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (hv : Normalized v)
    (hi : Flat v (1/2)) (hf : Flat (act (F X) v) (1/2))
    (hb : Flat (act (B Y Z) v) (1/2)) (hj : Flat (act (J R S) v) (1/2)) :
    (Sign R ∧ Sign S) ∨ (Sign X ∧ Sign Y ∧ Sign Z) := by
  obtain ⟨i,j,d,s⟩ := hi.double hv
  have e : v i ^ 2 = v j ^ 2 := by
    have r := square_pair d s hi (F_unbiased hx) hf 0
    rw [first_F,first_F] at r
    exact mul_left_cancel₀ (by norm_num : (1/2:ℂ)^2 ≠ 0) r
  have f := row_squares d s hi e (F_unbiased hx) hf 2
  have b0 := row_squares d s hi e (B_unbiased hy hz) hb 0
  have b2 := row_squares d s hi e (B_unbiased hy hz) hb 2
  have j0 := row_squares d s hi e (J_unbiased hr hs) hj 0
  have j2 := row_squares d s hi e (J_unbiased hr hs) hj 2
  have halves : ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∨
      (((i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3)) ∨ ((j = 0 ∨ j = 1) ∧ (i = 2 ∨ i = 3))) := by
    rcases four_cases i with rfl|rfl|rfl|rfl <;> rcases four_cases j with rfl|rfl|rfl|rfl <;>
      first | exact False.elim (d rfl) | decide
  rcases halves with h|h
  · left
    change (R = 1 ∨ R = -1) ∧ (S = 1 ∨ S = -1)
    rw [← sq_eq_one_iff, ← sq_eq_one_iff]
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      norm_num [J,div_pow,-sq_eq_one_iff] at j0 j2 <;> constructor <;> first
      | exact j0 | exact j0.symm | exact j2 | exact j2.symm
  · right
    simp only [Sign, ← sq_eq_one_iff]
    rcases h with ⟨rfl|rfl,rfl|rfl⟩|⟨rfl|rfl,rfl|rfl⟩ <;>
      norm_num [F,B,div_pow,-sq_eq_one_iff] at f b0 b2 <;>
      first | exact ⟨f,b0,b2⟩ | exact ⟨f.symm,b0.symm,b2.symm⟩

lemma sign_of_square {z a b : ℂ} (ha : a ≠ 0) (h : b^2 = a^2)
    (e : b^2 = (a * conj z)^2) : Sign z := by
  rw [mul_pow, h] at e
  have ee : (conj z)^2 = 1 := mul_left_cancel₀ (pow_ne_zero 2 ha)
    (e.symm.trans (mul_one _).symm)
  have eq : z^2 = 1 := by simpa using congrArg (fun w : ℂ => conj w) ee
  exact sq_eq_one_iff.mp eq

private lemma J_shape (hr : Phase R) (hs : Phase S) (hv : Normalized v)
    (hj : Flat (act (J R S) v) 1) :
    ((v 2 = -v 0 ∧ v 3 = v 1) ∨ (v 2 = v 0 ∧ v 3 = -v 1)) ∧
    ((v 1)^2 = (v 0 * conj R)^2 ∨ (v 1)^2 = (v 0 * conj S)^2) := by
  obtain ⟨i,hi⟩ := single_row (J_unbiased hr hs).ortho hv hj
  rw [hi 0, hi 1, hi 2, hi 3]
  rcases four_cases i with rfl|rfl|rfl|rfl <;>
    simp only [J, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      map_div₀, map_ofNat, map_one, map_neg]
  · exact ⟨Or.inl ⟨by ring,trivial⟩,Or.inl (by ring)⟩
  · exact ⟨Or.inl ⟨by ring,trivial⟩,Or.inl (by ring)⟩
  · exact ⟨Or.inr ⟨trivial,by ring⟩,Or.inr (by ring)⟩
  · exact ⟨Or.inr ⟨trivial,by ring⟩,Or.inr (by ring)⟩

private lemma B_shape (hy : Phase Y) (hz : Phase Z) (hv : Normalized v)
    (hb : Flat (act (B Y Z) v) 1) :
    (v 1)^2 = (v 0)^2 ∧
    ((v 2)^2 = (v 0 * conj Y)^2 ∨ (v 2)^2 = (v 0 * conj Z)^2) := by
  obtain ⟨i,hi⟩ := single_row (B_unbiased hy hz).ortho hv hb
  rw [hi 0, hi 1, hi 2]
  rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [B, map_ofNat]
  · exact Or.inl (by ring)
  · exact Or.inl (by ring)
  · exact ⟨by ring,Or.inr (by ring)⟩
  · exact ⟨by ring,Or.inr (by ring)⟩

/-- A J column has an F outcome with probability 1/4. Thus at equality
    the entire F distribution is uniform and the B outcome is certain. -/
theorem sharp_necessity (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (hv : Normalized v)
    (hi : Flat v (1/4)) (hj : Flat (act (J R S) v) 1)
    (ef : H (act (F X) v) + H (act (B Y Z) v) = 2 * bit) :
    (Sign R ∨ Sign S) ∧ (Sign Y ∨ Sign Z) := by
  obtain ⟨rel,e⟩ := J_shape hr hs hv hj
  have p : prob (act (F X) v) 0 = 1/4 := by
    have aux : act (F X) v 0 = v 1 ∨ act (F X) v 0 = v 0 := by
      simp only [act, Fin.sum_univ_four, first_F]
      rcases rel with ⟨a,b⟩|⟨a,b⟩
      · left; rw [a,b]; ring
      · right; rw [a,b]; ring
    rcases aux with a|a <;> unfold prob <;> rw [a] <;> exact hi.all hv _
  have hb : Flat (act (B Y Z) v) 1 := by
    rcases (FB_pair hx hy hz hv).eqcase ef with ⟨u,_⟩|⟨u,_⟩|⟨_,u⟩
    · rcases u 0 with q|q <;> linarith
    · rcases u 0 with q|q <;> linarith
    · exact u
  obtain ⟨b1,b2⟩ := B_shape hy hz hv hb
  have a0 : v 0 ≠ 0 := normSq_pos.mp (by
    rw [show normSq (v 0) = 1/4 from hi.all hv 0]
    norm_num)
  have a2 : v 2 ^ 2 = v 0 ^ 2 := by
    rcases rel with ⟨t,_⟩|⟨t,_⟩ <;> simp [t]
  exact ⟨e.imp (sign_of_square a0 b1) (sign_of_square a0 b1),
    b2.imp (sign_of_square a0 a2) (sign_of_square a0 a2)⟩

theorem lower_J (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (hv : Normalized v) :
    4 * bit ≤ total X Y Z (J R S) v := by
  unfold total
  linarith [(FB_pair hx hy hz hv).lower, ((J_unbiased hr hs).pair hv).lower]

/-- Main necessity argument. -/
theorem necessary_J (hx : Phase X) (hy : Phase Y) (hz : Phase Z)
    (hr : Phase R) (hs : Phase S) (hv : Normalized v)
    (e : total X Y Z (J R S) v = 4 * bit) : Conditions X Y Z R S := by
  have ij := (J_unbiased hr hs).pair hv
  have fb := FB_pair hx hy hz hv
  have fi := (F_unbiased hx).pair hv
  have bi := (B_unbiased hy hz).pair hv
  unfold total at e
  have eij : H v + H (act (J R S) v) = 2 * bit := by linarith [ij.lower, fb.lower]
  have efb : H (act (F X) v) + H (act (B Y Z) v) = 2 * bit := by linarith
  rcases ij.eqcase eij with ⟨hi,_⟩|⟨hi,hj⟩|⟨hi,hj⟩
  · linarith [hi.zero hv, fi.lower, bi.lower, bit_pos]
  · have e1 := hi.one hv
    have e2 : H (act (F X) v) = bit := by linarith [fi.lower, bi.lower]
    have e3 : H (act (B Y Z) v) = bit := by linarith
    have ⟨hf,hb⟩ := fb.halves ((F_unbiased hx).ortho.normalized hv)
      ((B_unbiased hy hz).ortho.normalized hv) e2 e3
    rcases binary_necessity hx hy hz hr hs hv hi hf hb hj with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (sharp_necessity hx hy hz hr hs hv hi hj efb))

end Physics
