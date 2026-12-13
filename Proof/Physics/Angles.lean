module

public import Physics.Minimum

/-!
# Statement in the original real angles, including arbitrary multiples of π

The outcome maps are the adjoints of the bases I, F₄, H₄, J₄ and K₄ in
Scacchetti, arXiv:2612.00039v1, §2.1. The unused pair of angles drops out.
-/
@[expose] public section
noncomputable section
open Complex
open scoped ComplexConjugate Real
namespace Physics

def cisBar (a : ℝ) : ℂ := conj (Complex.exp ((a:ℂ) * I))
def twist (x : ℝ) : ℂ := -I * cisBar x

def Closed (a : ℝ) : Prop := ∃ k : ℤ, (k:ℝ) * Real.pi = a
def Quarter (x : ℝ) : Prop := ∃ k : ℤ, x = Real.pi / 2 + (k:ℝ) * Real.pi

def Locus (x y z r s : ℝ) : Prop :=
  (Closed r ∧ Closed s) ∨
  (Quarter x ∧ Closed y ∧ Closed z) ∨
  ((Closed r ∨ Closed s) ∧ (Closed y ∨ Closed z))

def qJ (x y z r s : ℝ) : ℝ :=
  q (twist x) (-cisBar y) (cisBar z) (J (cisBar r) (cisBar s))

def qK (x y z t u : ℝ) : ℝ :=
  q (twist x) (-cisBar y) (cisBar z) (K (cisBar t) (cisBar u))

lemma cisBar_phase (a : ℝ) : Phase (cisBar a) := by
  rw [Phase,cisBar,normSq_conj,normSq_eq_norm_sq,norm_exp_ofReal_mul_I,one_pow]

lemma twist_phase (x : ℝ) : Phase (twist x) := by
  rw [Phase,twist,normSq_mul,normSq_neg,normSq_I,
    show normSq (cisBar x) = 1 from cisBar_phase x,one_mul]

lemma Phase.sign_iff {w : ℂ} (h : Phase w) : Sign w ↔ w.im = 0 := by
  constructor
  · rintro (rfl|rfl) <;> simp
  · intro hi
    rw [Phase,normSq_apply,hi,zero_mul,add_zero,←sq] at h
    rcases sq_eq_one_iff.mp h with hr|hr
    · left; apply Complex.ext <;> simp [hi,hr]
    · right; apply Complex.ext <;> simp [hi,hr]

lemma cisBar_sign (a : ℝ) : Sign (cisBar a) ↔ Closed a := by
  rw [(cisBar_phase a).sign_iff,cisBar,conj_im,exp_ofReal_mul_I_im,neg_eq_zero,
    Real.sin_eq_zero_iff]
  rfl

lemma twist_sign (x : ℝ) : Sign (twist x) ↔ Quarter x := by
  rw [(twist_phase x).sign_iff, twist, cisBar]
  simp only [mul_im,neg_re,I_re,neg_zero,zero_mul,neg_im,I_im,conj_re,
    exp_ofReal_mul_I_re,neg_one_mul,zero_add,neg_eq_zero,Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [hk]; ring⟩
  · rintro ⟨k,hk⟩
    exact ⟨k,by rw [hk]; ring⟩

theorem locus_iff (x y z r s : ℝ) :
    Conditions (twist x) (-cisBar y) (cisBar z) (cisBar r) (cisBar s) ↔ Locus x y z r s := by
  simp only [Conditions, Locus, sign_neg, cisBar_sign, twist_sign]

theorem qJ_ge_four (x y z r s : ℝ) : 4 ≤ qJ x y z r s :=
  q_J_ge (twist_phase x) (cisBar_phase y).neg (cisBar_phase z) (cisBar_phase r) (cisBar_phase s)

theorem qK_ge_four (x y z t u : ℝ) : 4 ≤ qK x y z t u :=
  q_K_ge (twist_phase x) (cisBar_phase y).neg (cisBar_phase z) (cisBar_phase t) (cisBar_phase u)

/-- Converse and sufficiency of Proposition 4.1, M = J. -/
theorem qJ_eq_four_iff (x y z r s : ℝ) : qJ x y z r s = 4 ↔ Locus x y z r s :=
  (q_J_eq_iff (twist_phase x) (cisBar_phase y).neg (cisBar_phase z)
    (cisBar_phase r) (cisBar_phase s)).trans (locus_iff x y z r s)

/-- Converse and sufficiency of Proposition 4.1, M = K. -/
theorem qK_eq_four_iff (x y z t u : ℝ) : qK x y z t u = 4 ↔ Locus x y z t u :=
  (q_K_eq_iff (twist_phase x) (cisBar_phase y).neg (cisBar_phase z)
    (cisBar_phase t) (cisBar_phase u)).trans (locus_iff x y z t u)

theorem qJ_strict {x y z r s : ℝ} (h : ¬ Locus x y z r s) : 4 < qJ x y z r s :=
  lt_of_le_of_ne (qJ_ge_four _ _ _ _ _) fun e => h ((qJ_eq_four_iff _ _ _ _ _).mp e.symm)

theorem qK_strict {x y z t u : ℝ} (h : ¬ Locus x y z t u) : 4 < qK x y z t u :=
  lt_of_le_of_ne (qK_ge_four _ _ _ _ _) fun e => h ((qK_eq_four_iff _ _ _ _ _).mp e.symm)

end Physics
