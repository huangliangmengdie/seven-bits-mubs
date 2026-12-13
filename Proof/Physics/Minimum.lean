module

public import Physics.Witnesses
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! # Attainment, the K symmetry, and exact equality of the minima in bits -/

@[expose] public section
noncomputable section
open Complex Set
namespace Physics

def bits (X Y Z : ℂ) (M : Mat4) (v : State) : ℝ := total X Y Z M v / bit

/-- Minimum of the sum of the four Shannon entropies in bits over pure states. -/
def q (X Y Z : ℂ) (M : Mat4) : ℝ :=
  sInf (bits X Y Z M '' {v : State | Normalized v})

lemma state_nonempty : {v : State | Normalized v}.Nonempty := by
  refine ⟨![1,0,0,0],?_⟩
  change Normalized ![1,0,0,0]
  norm_num [Normalized,prob,Fin.sum_univ_four]

lemma state_compact : IsCompact {v : State | Normalized v} := by
  have hc : IsClosed {v : State | Normalized v} := by
    apply isClosed_eq _ continuous_const
    exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)
  apply (isCompact_closedBall (0 : State) 1).of_isClosed_subset hc
  intro v hv
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have a : prob v i ≤ ∑ j, prob v j :=
    Finset.single_le_sum (f := prob v) (fun _ _ => normSq_nonneg _) (Finset.mem_univ i)
  rw [show ∑ j, prob v j = 1 from hv, prob, normSq_eq_norm_sq] at a
  exact le_of_sq_le_sq (by simpa using a : ‖v i‖^2 ≤ (1:ℝ)^2) zero_le_one

lemma continuous_H : Continuous (H : State → ℝ) := by
  refine (continuous_finsetSum (f := fun (i : Four) (v : State) =>
    prob v i * Real.log (prob v i)) Finset.univ (fun i _ => ?_)).neg
  exact Real.continuous_mul_log.comp (Complex.continuous_normSq.comp
    (show Continuous (fun x : State => x i) from continuous_apply i))

lemma continuous_act (M : Mat4) : Continuous (act M) := by
  apply continuous_pi
  intro i
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)

lemma continuous_bits (X Y Z : ℂ) (M : Mat4) : Continuous (bits X Y Z M) := by
  exact (((continuous_H.add (continuous_H.comp (continuous_act (F X)))).add
    (continuous_H.comp (continuous_act (B Y Z)))).add
    (continuous_H.comp (continuous_act M))).div_const _

theorem q_attained (X Y Z : ℂ) (M : Mat4) :
    ∃ v, Normalized v ∧ q X Y Z M = bits X Y Z M v ∧
      ∀ w, Normalized w → bits X Y Z M v ≤ bits X Y Z M w := by
  obtain ⟨v,hv,hmin⟩ := state_compact.exists_isMinOn state_nonempty
    (continuous_bits X Y Z M).continuousOn
  have low : ∀ w, Normalized w → bits X Y Z M v ≤ bits X Y Z M w := fun _ hw => hmin hw
  refine ⟨v,hv,?_,low⟩
  apply IsLeast.csInf_eq
  exact ⟨⟨v,hv,rfl⟩,by rintro _ ⟨w,hw,rfl⟩; exact low w hw⟩

variable {X Y Z R S : ℂ} {v : State}

/-- Swap the last two coordinates; the signs of X and Y are absorbed in column swaps. -/
def flip23 (v : State) : State := ![v 0,v 1,v 3,v 2]

lemma flip23_twice (v : State) : flip23 (flip23 v) = v := by
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rfl

lemma flip23_normalized (hv : Normalized v) : Normalized (flip23 v) := by
  rw [Normalized, Fin.sum_univ_four]
  change prob v 0 + prob v 1 + prob v 3 + prob v 2 = 1
  linarith [hv.sum4]

lemma bits_K_eq (X Y Z R S : ℂ) (v : State) :
    bits X Y Z (K R S) v = bits (-X) (-Y) Z (J R S) (flip23 v) := by
  have e1 : H (flip23 v) = H v := by
    simp [H,entropy,Fin.sum_univ_four,prob,flip23]
    ring
  have e2 : act (F (-X)) (flip23 v) = act (F X) v := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [flip23,act,F,Fin.sum_univ_four] <;> ring
  have e3 : act (B (-Y) Z) (flip23 v) = act (B Y Z) v := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [flip23,act,B,Fin.sum_univ_four] <;> ring
  have e4 : act (J R S) (flip23 v) = act (K R S) v := by
    funext i
    rcases four_cases i with rfl|rfl|rfl|rfl <;> simp [flip23,act,J,K,Fin.sum_univ_four] <;> ring
  rw [bits,bits,total,total,e1,e2,e3,e4]

lemma q_K_eq (X Y Z R S : ℂ) :
    q X Y Z (K R S) = q (-X) (-Y) Z (J R S) := by
  unfold q
  apply congrArg (sInf : Set ℝ → ℝ)
  apply Set.Subset.antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨flip23 v,flip23_normalized hv,(bits_K_eq X Y Z R S v).symm⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨flip23 v,flip23_normalized hv,by rw [bits_K_eq, flip23_twice]⟩

theorem q_J_ge (hx : Phase X) (hy : Phase Y) (hz : Phase Z) (hr : Phase R) (hs : Phase S) :
    4 ≤ q X Y Z (J R S) := by
  obtain ⟨v,hv,e,_⟩ := q_attained X Y Z (J R S)
  rw [e,bits,le_div_iff₀ bit_pos]
  exact lower_J hx hy hz hr hs hv

theorem q_J_eq_iff (hx : Phase X) (hy : Phase Y) (hz : Phase Z) (hr : Phase R) (hs : Phase S) :
    q X Y Z (J R S) = 4 ↔ Conditions X Y Z R S := by
  obtain ⟨v,hv,e,l⟩ := q_attained X Y Z (J R S)
  constructor
  · intro h
    rw [e,bits,div_eq_iff bit_pos.ne'] at h
    exact necessary_J hx hy hz hr hs hv h
  · intro h
    obtain ⟨w,hw,ew⟩ := sufficient_J hx hy hz hr hs h
    refine le_antisymm ?_ (q_J_ge hx hy hz hr hs)
    rw [e]
    apply (l w hw).trans
    rw [bits,div_le_iff₀ bit_pos,ew]

theorem q_K_ge (hx : Phase X) (hy : Phase Y) (hz : Phase Z) (hr : Phase R) (hs : Phase S) :
    4 ≤ q X Y Z (K R S) := by
  rw [q_K_eq]
  exact q_J_ge hx.neg hy.neg hz hr hs

theorem q_K_eq_iff (hx : Phase X) (hy : Phase Y) (hz : Phase Z) (hr : Phase R) (hs : Phase S) :
    q X Y Z (K R S) = 4 ↔ Conditions X Y Z R S := by
  rw [q_K_eq, q_J_eq_iff hx.neg hy.neg hz hr hs]
  simp only [Conditions, sign_neg]

end Physics
