module

public import Physics.Rows

/-!
# The two triple bounds from §8 of arXiv:2612.00039v1

The J inequality retains a classical mutual information as a remainder.
Interchanging the factors gives the K inequality.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_add normSq_sub normSq_neg normSq_mul)
open scoped ComplexConjugate
namespace Physics
open Binary Blocks

namespace Vertex
variable {a b c d X R S : ℂ}

lemma parity_sq (nv : unit a b c d) : parity a b c d ^ 2 ≤ 1 := by
  have e : mass a d + mass b c = 1 := by unfold mass;unfold unit at nv;linarith
  have L (r s : ℂ) : -mass r s ≤ cross r s ∧ cross r s ≤ mass r s := by
    have h := disk r s
    exact abs_le.mp (le_of_sq_le_sq (by rw [sq_abs];linarith [sq_nonneg (diff r s)]) (mass_nonneg r s))
  apply square_of_abs
  unfold parity
  exact abs_le.mpr ⟨by linarith [L a d,L b c],by linarith [L a d,L b c]⟩

theorem conditional_I (nv : unit a b c d) :
    1 + h (x₂ a b c d) + h (zz a b c d) ≤
      info (V a b c d) + h (z₁ a b c d) + h (parity a b c d) := by
  let A := plus (a+d) (b+c)
  let B' := plus (a-d) (b-c)
  let C := minus (a-d) (b-c)
  let D := minus (a+d) (b+c)
  have r : info (V a b c d) = h4 A B' C D := by
    rw [I_info,mix]
    unfold h4 A B' C D; ring
  have e : mass A B' + mass C D = 1 := by
    have N := (normalized_iff.mpr nv).sum4
    simp only [V,prob,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.head_cons,Matrix.tail_cons,normSq_neg] at N
    unfold mass A B' C D
    linarith only [N]
  have E : mass A B' - mass C D = x₂ a b c d ∧
      cross A B' + cross C D = z₁ a b c d ∧
      cross A D - cross B' C = parity a b c d ∧
      cross A D + cross B' C = zz a b c d := by
    simp only [A,B',C,D,plus,minus,mass,x₂,z₁,parity,zz,cross,
      Complex.normSq_apply,Complex.mul_re,Complex.conj_re,Complex.conj_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    exact ⟨by ring,by ring,by ring,by ring⟩
  obtain ⟨x,z,f,g⟩ := E
  have hdet := determinant_bound A B' C D
  rw [z,f,g] at hdet
  obtain ⟨i,_,_,l⟩ := four_squares nv
  rw [r,← x]
  exact row_bound e (by linarith only [i,sq_nonneg (xx a b c d)]) l (parity_sq nv) hdet

/-- The information shared by Z₁ and X₂, two commuting observables. -/
def sharedZX (a b c d : ℂ) : ℝ :=
  h (x₂ a b c d) - mass a b * h (Xmean a b) - mass c d * h (Xmean c d)

lemma sharedZX_nonneg (nv : unit a b c d) : 0 ≤ sharedZX a b c d := by
  have e : mass a b + mass c d = 1 := by unfold mass;unfold unit at nv;linarith
  have L (r s : ℂ) : Xmean r s ^ 2 ≤ 1 := by
    linarith only [means_disk r s,sq_nonneg (Zmean r s)]
  have h := h_concave (mass_nonneg a b) (mass_nonneg c d) e (L a b) (L c d)
  rw [Xmean_mul,Xmean_mul] at h
  unfold sharedZX x₂
  linarith

lemma J_coarse (hr : Phase R) (hs : Phase S) (nv : unit a b c d) :
    1 + h (z₁ a b c d) - h (x₂ a b c d) + sharedZX a b c d ≤
      info (act (J R S) (V a b c d)) := by
  have L (x y w : ℂ) (hw : Phase w) :
      weight (x+y) (w*(x-y)) = mass x y ∧ Zmean (x+y) (w*(x-y)) = Xmean x y := by
    have B : mass (x+y) (w*(x-y)) = 2*mass x y ∧
        diff (x+y) (w*(x-y)) = 2*cross x y := by
      unfold mass diff cross
      rw [normSq_mul,show normSq w = 1 from hw,normSq_add,normSq_sub]
      constructor <;> ring
    rw [weight,Zmean,B.1,B.2,Xmean,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    exact ⟨by ring,rfl⟩
  obtain ⟨p,i⟩ := L a b _ hr.neg
  obtain ⟨q,j⟩ := L c d _ hs
  have A := pair_comp (a+b) (-R*(a-b))
  have B := pair_comp (c+d) (S*(c-d))
  rw [i] at A
  rw [j] at B
  have e : mass a b + mass c d = 1 := by unfold mass;unfold unit at nv;linarith
  rw [J_info,←neg_mul,mix_chain (by rw [p,q,e]),p,q]
  unfold sharedZX z₁
  linarith only [e,mul_le_mul_of_nonneg_left A (mass_nonneg a b),
    mul_le_mul_of_nonneg_left B (mass_nonneg c d)]

/-- Strong form for I,F,J in the vertex frame. -/
theorem triple_remainder (hx : Phase X) (hr : Phase R) (hs : Phase S) (nv : unit a b c d) :
    3 + sharedZX a b c d ≤ info (V a b c d) + info (act (F X) (V a b c d)) +
      info (act (J R S) (V a b c d)) := by
  linarith only [conditional_I nv,J_coarse hr hs nv,F_lower hx nv]

end Vertex

theorem triple_J (hx : Phase X) (hr : Phase R) (hs : Phase S) {v : State} (hv : Normalized v) :
    3 ≤ info v + info (act (F X) v) + info (act (J R S) v) := by
  obtain ⟨a,b,c,d,e,nv⟩ := Vertex.represent hv
  rw [e]
  linarith only [Vertex.triple_remainder hx hr hs nv,Vertex.sharedZX_nonneg nv]

theorem triple_K (hx : Phase X) (hr : Phase R) (hs : Phase S) {v : State} (hv : Normalized v) :
    3 ≤ info v + info (act (F X) v) + info (act (K R S) v) := by
  have e1 : info (flip23 v) = info v := by
    simp [info,H,entropy,Fin.sum_univ_four,prob,flip23];ring
  have e2 : act (F (-X)) (flip23 v) = act (F X) v := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [flip23,act,F,Fin.sum_univ_four] <;> ring
  have e4 : act (J R S) (flip23 v) = act (K R S) v := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [flip23,act,J,K,Fin.sum_univ_four] <;> ring
  simpa only [e1,e2,e4] using triple_J hx.neg hr hs (flip23_normalized hv)

def IFJ (x r s : ℝ) (v : State) :=
  info v + info (act (F (twist x)) v) + info (act (J (cisBar r) (cisBar s)) v)

def IFK (x t u : ℝ) (v : State) :=
  info v + info (act (F (twist x)) v) + info (act (K (cisBar t) (cisBar u)) v)

def qIFJ (x r s : ℝ) : ℝ := sInf (IFJ x r s '' {v : State | Normalized v})
def qIFK (x t u : ℝ) : ℝ := sInf (IFK x t u '' {v : State | Normalized v})

theorem qIFJ_ge_three (x r s : ℝ) : 3 ≤ qIFJ x r s := by
  apply le_csInf (state_nonempty.image (IFJ x r s))
  rintro _ ⟨v,hv,rfl⟩
  exact triple_J (twist_phase x) (cisBar_phase r) (cisBar_phase s) hv

theorem qIFK_ge_three (x t u : ℝ) : 3 ≤ qIFK x t u := by
  apply le_csInf (state_nonempty.image (IFK x t u))
  rintro _ ⟨v,hv,rfl⟩
  exact triple_K (twist_phase x) (cisBar_phase t) (cisBar_phase u) hv

end Physics
