module

public import Physics.Rays

/-!
# The per-basis entropy profile of every minimizer

The five slots are in the order I,F,H,J,K. A true entry indicates two bits.
-/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_nonneg)
open scoped Real
namespace Physics.Rays
open Fourier Pauli Blocks Vertex

def measurements (v : State) : Fin 5 → ℝ :=
  ![info v,info (act (F (twist (π/2))) v),
    info (act (B (-cisBar (π/2)) (cisBar (π/2))) v),
    info (act (J (cisBar (π/2)) (cisBar (π/2))) v),
    info (act (K (cisBar (π/2)) (cisBar (π/2))) v)]

lemma measurements_sum (v : State) : ∑ i, measurements v i = mub v := by
  simp [measurements,Fin.sum_univ_succ,mub,five]
  ring

def polynomials (a b c d : ℂ) : Fin 5 → ℝ :=
  ![discrete (P01 a b c d) (P04 a b c d) (P05 a b c d),
    discrete (P07 a b c d) (P10 a b c d) (P13 a b c d),
    discrete (P06 a b c d) (P09 a b c d) (P15 a b c d),
    discrete (P02 a b c d) (P12 a b c d) (P14 a b c d),
    discrete (P03 a b c d) (P08 a b c d) (P11 a b c d)]

theorem measurements_discrete {a b c d : ℂ} (nv : unit a b c d)
    (hq : pauliQuantized a b c d) : measurements (V a b c d) = polynomials a b c d := by
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8,q9,q10,q11,q12,q13,q14,q15⟩ := hq
  have A := edge_discrete nv q12 q2 q14
  have B' := edge_discrete (a:=a) (b:=c) (c:=b) (d:=d)
    (by unfold unit at *;linarith) q3 q8 q11
  have C := edge_discrete (a:=a) (b:=d) (c:=b) (d:=c)
    (by unfold unit at *;linarith) q15 q9 q6
  have H : discrete (mass a d - mass b c) (sine a d+sine b c) (sine a d-sine b c) =
      discrete (P06 a b c d) (P09 a b c d) (P15 a b c d) := by
    unfold P06 P09 P15 discrete pairs energy; ring
  have J' : discrete (mass a b - mass c d) (sine a b+sine c d) (sine a b-sine c d) =
      discrete (P02 a b c d) (P12 a b c d) (P14 a b c d) := by
    unfold P02 P12 P14 discrete pairs energy; ring
  unfold measurements polynomials
  rw [f_quarter halfPi_quarter,I_discrete nv q1 q4 q5,F_discrete nv q7 q10 q13,
    B_info,J_info,K_info]
  simp only [←neg_mul,neg_neg,mix_edges,edge_neg,half_edge]
  rw [add_comm (edge I b c),A,B',C,H,J']
  rfl

def flags : Label → Fin 5 → Bool
  | .vertex _ => ![true,true,false,false,false]
  | .pair i _ =>
    ![false,false,decide (i.val ≠ 2 ∧ i.val ≠ 3),
       decide (i.val ≠ 0 ∧ i.val ≠ 5), decide (i.val ≠ 1 ∧ i.val ≠ 4)]
  | .full p q r =>
    ![decide ((p.val+q.val+r.val)%2=1),decide ((p.val+q.val+r.val)%2=0),
       decide (r.val < 2), decide (p.val < 2), decide (q.val < 2)]

def expected (k : Label) (i : Fin 5) : ℝ := if flags k i then 2 else 1

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 5000 in
lemma expected_ok (l : Label) (a : ℂ) (h : normSq a = 1 / width l) (ok : allowed l = true) :
    polynomials (rep l a 0) (rep l a 1) (rep l a 2) (rep l a 3) = expected l := by
  cases l
  case' vertex i => fin_cases i
  case' pair i p => fin_cases i <;> fin_cases p
  case' full p q r => fin_cases p <;> fin_cases q <;> fin_cases r
  all_goals norm_num [allowed] at ok
  all_goals
    simp [polynomials,rep,turn]
    simp only [discrete,energy,pairs,P01,P02,P03,P04,P05,
      P06,P07,P08,P09,P10,P11,P12,P13,P14,P15,mass,
      cross_neg_left,cross_neg_right,sine_neg_left,sine_neg_right,cross_I_left,
      cross_I_right,sine_I_left,sine_I_right,cross_self,sine_self,cross_l,cross_r,sine_l,sine_r,
      Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_I,map_zero,h]
    norm_num [width]
    funext i
    fin_cases i <;> norm_num [expected,flags]

theorem profile {v : State} {l : Catalogue} (hv : v ∈ ray l.val) :
    measurements v = expected l.val := by
  obtain ⟨hn,z,rfl⟩ := hv
  have Q := (mub_eq_iff (normalized_iff.mp hn)).mp ((selected hn).mpr l.property)
  exact (measurements_discrete (normalized_iff.mp hn) Q.1).trans
    (expected_ok l.val z ((normalized_rep l.val z).mp hn) l.property)

end Physics.Rays
