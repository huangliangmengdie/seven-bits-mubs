module

public import Physics.Vertex

/-!
# Four bases I, F, J, K

This module proves Conjecture 4.3 of arXiv:2612.00039v1 as a universal
inequality on arbitrary pure states, then takes the infimum in bits.
-/
@[expose] public section
noncomputable section
open Complex (normSq normSq_add normSq_sub)
open scoped ComplexConjugate
namespace Physics
open Binary Blocks

namespace Vertex

private lemma disk_add {u v x y p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : p+q=1)
    (h1 : u^2+x^2 ≤ p^2) (h2 : v^2+y^2 ≤ q^2) :
    (x+y)^2+(u+v)^2 ≤ 1 := by
  have h : (u*v+x*y)^2 ≤ (p*q)^2 := by
    rw [mul_pow]
    apply le_trans _ (mul_le_mul h1 h2 (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg p))
    linarith only [sq_nonneg (u*y-x*v)]
  have hc := le_of_sq_le_sq h (mul_nonneg hp hq)
  have hsq : (p+q)^2 = 1 := by rw [n,one_pow]
  linarith only [h1,h2,hc,hsq]

variable {a b c d : ℂ}

/-- The two Z-parity blocks control four simultaneous biases. -/
theorem four_squares (nv : unit a b c d) :
    z₁ a b c d ^ 2 + xx a b c d ^ 2 ≤ 1 ∧
    z₂ a b c d ^ 2 + xx a b c d ^ 2 ≤ 1 ∧
    z₁ a b c d ^ 2 + z₂ a b c d ^ 2 + xx a b c d ^ 2 + parity a b c d ^ 2 ≤
      1 + zz a b c d ^ 2 ∧ zz a b c d ^ 2 ≤ 1 := by
  have n : mass a d + mass b c = 1 := by
    unfold mass; unfold unit at nv; linarith
  have ea : z₁ a b c d = diff a d + diff b c := by unfold z₁ mass diff; ring
  have eb : z₂ a b c d = diff a d + -diff b c := by unfold z₂ mass diff; ring
  have hp := mass_nonneg a d
  have hq := mass_nonneg b c
  have e1 := disk a d
  have e2 := disk b c
  rw [ea,eb,xx,parity,zz]
  refine ⟨disk_add hp hq n e1 e2,disk_add hp hq n e1 ?_,?_,?_⟩
  · rw [neg_sq]; exact e2
  · have hsq : (mass a d + mass b c)^2 = 1 := by rw [n,one_pow]
    linarith only [e1,e2,hsq]
  · exact square_of_abs (abs_le.mpr ⟨by linarith only [n,hp],by linarith only [n,hq]⟩)

lemma weights (nv : unit a b c d) :
    weight (a+d) (b+c) = (1+xx a b c d)/2 ∧
    weight (a-d) (b-c) = (1-xx a b c d)/2 := by
  unfold weight mass xx cross
  rw [normSq_add,normSq_add,normSq_sub,normSq_sub]
  unfold unit at nv
  constructor <;> linarith only [nv]

lemma z_conditionals (nv : unit a b c d) :
    zz a b c d + parity a b c d = (1+xx a b c d)*Zmean (a+d) (b+c) ∧
    zz a b c d - parity a b c d = (1-xx a b c d)*Zmean (a-d) (b-c) := by
  have ⟨p,q⟩ := weights nv
  unfold weight at p q
  rw [← show mass (a+d) (b+c) = 1+xx a b c d by linarith only [p],
    ← show mass (a-d) (b-c) = 1-xx a b c d by linarith only [q],
    Zmean_mul,Zmean_mul]
  unfold zz mass parity cross diff
  rw [normSq_add,normSq_add,normSq_sub,normSq_sub]
  constructor <;> ring

lemma x_conditionals (a b c d : ℂ) :
    x₂ a b c d = weight (a+d) (b+c) * Xmean (a+d) (b+c) +
      weight (a-d) (b-c) * Xmean (a-d) (b-c) ∧
    x₁ a b c d = weight (a+d) (b+c) * Xmean (a+d) (b+c) -
      weight (a-d) (b-c) * Xmean (a-d) (b-c) := by
  have U (r s : ℂ) : weight r s * Xmean r s = cross r s / 2 := by
    unfold weight; linarith only [Xmean_mul r s]
  rw [U,U]
  unfold x₁ x₂ cross
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.add_re,
    Complex.add_im,Complex.sub_re,Complex.sub_im]
  constructor <;> ring

lemma I_chain (nv : unit a b c d) :
    info (V a b c d) = h (xx a b c d) +
      weight (a+d) (b+c) * h (Xmean (a+d) (b+c)) +
      weight (a-d) (b-c) * h (Xmean (a-d) (b-c)) := by
  obtain ⟨p,q⟩ := weights nv
  have e : weight (a+d) (b+c) + weight (a-d) (b-c) = 1 := by linarith
  rw [I_info,mix_chain e,show weight (a+d) (b+c) - weight (a-d) (b-c) =
    xx a b c d by linarith]

theorem four_in_frame {X R S T U : ℂ} (hx : Phase X) (hr : Phase R) (hs : Phase S)
    (ht : Phase T) (hu : Phase U) (nv : unit a b c d) :
    4 ≤ info (V a b c d) + info (act (F X) (V a b c d)) +
      info (act (J R S) (V a b c d)) + info (act (K T U) (V a b c d)) := by
  obtain ⟨i,j,k,l⟩ := four_squares nv
  obtain ⟨p,q⟩ := weights nv
  obtain ⟨z,s⟩ := z_conditionals nv
  have main := two_sectors i j k l p q (means_disk (a+d) (b+c)) (means_disk (a-d) (b-c)) z s
  obtain ⟨x1,x2⟩ := x_conditionals a b c d
  rw [← I_chain nv,← x1,← x2] at main
  linarith only [main,F_lower hx nv,J_lower hr hs nv,K_lower ht hu nv]

end Vertex

/-- Sum of the four measurement entropies, with the physical angles. -/
def IFJK (x r s t u : ℝ) (v : State) :=
  info v + info (act (F (twist x)) v) +
  info (act (J (cisBar r) (cisBar s)) v) + info (act (K (cisBar t) (cisBar u)) v)

def qIFJK (x r s t u : ℝ) : ℝ :=
  sInf (IFJK x r s t u '' {v : State | Normalized v})

theorem IFJK_ge_four (x r s t u : ℝ) {v : State} (hv : Normalized v) :
    4 ≤ IFJK x r s t u v := by
  obtain ⟨a,b,c,d,e,nv⟩ := Vertex.represent hv
  rw [e]
  exact Vertex.four_in_frame (twist_phase x) (cisBar_phase r) (cisBar_phase s)
    (cisBar_phase t) (cisBar_phase u) nv

/-- Conjecture 4.3. All angles are arbitrary, and y,z do not occur. -/
theorem qIFJK_ge_four (x r s t u : ℝ) : 4 ≤ qIFJK x r s t u := by
  apply le_csInf (state_nonempty.image (IFJK x r s t u))
  rintro _ ⟨v,hv,rfl⟩
  exact IFJK_ge_four x r s t u hv

end Physics
