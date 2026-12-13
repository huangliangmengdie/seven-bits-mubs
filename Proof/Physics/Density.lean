module

public import Physics.Spectrum
public import Physics.Simplex

/-!
# Entropy bounds with an explicit purity gap

Each measured basis contributes Shannon entropy in bits.
The entropy sum for the five bases is at least
7 + (1 - tr(ρ²))/log 2, and the bound for any four is
5 + (1 - tr(ρ²))/log 2. A nontrivial mixture is therefore
excluded from the equality sets at seven and five.
-/
@[expose] public section
noncomputable section
open Finset Real
open scoped Real ComplexConjugate ComplexOrder
namespace Physics.Density

def dropOne (b : Fin 5) (M : DM) := total M - measured M b

lemma pure_omit (b : Fin 5) (v : State) :
    dropOne b (projector v) = Rays.omitOne b v := by rw [dropOne,pure_total,pure_measured,Rays.omitOne]

lemma prob_mem (b : Fin 5) {v : State} (hv : Normalized v) :
    distribution (projector v) b ∈ Simplex.domain Four := by
  rw [pure_probability]
  exact ⟨fun _ => Complex.normSq_nonneg _,act_norm b hv⟩

variable {M : DM} (h : Valid M)
include h

theorem distribution_mem (b : Fin 5) : distribution M b ∈ Simplex.domain Four := by
  rw [h.probability]
  exact Simplex.convex_domain.sum_mem (fun i _ => h.nonneg i) h.sum_w
    (fun i _ => prob_mem b (h.norm i))

lemma score_total :
    ∑ b, Simplex.score (distribution M b) = total M * bit + (1 + purity M) := by
  have r (b : Fin 5) : Simplex.score (distribution M b) =
      measured M b * bit + ∑ i, distribution M b i ^ 2 := by
    simp only [Simplex.score,sum_add_distrib,measured,div_mul_cancel₀ _ bit_pos.ne',
      negMulLog_def,entropy, neg_mul,sum_neg_distrib]
  simp only [r,sum_add_distrib,←sum_mul,total,h.collision]

lemma score_lower :
    7 * bit + 2 ≤ ∑ b, Simplex.score (distribution M b) := by
  have jensen (b : Fin 5) :
      ∑ i, h.w i * Simplex.score (distribution (projector (h.vec i)) b) ≤
        Simplex.score (distribution M b) := by
    rw [h.probability]
    exact Simplex.concave.le_map_sum (fun i _ => h.nonneg i) h.sum_w
      (fun i _ => prob_mem b (h.norm i))
  apply le_trans _ (sum_le_sum (fun b _ => jensen b))
  rw [sum_comm]
  simp only [←Finset.mul_sum]
  calc
    7 * bit + 2 = ∑ i, h.w i * (7 * bit + 2) := by rw [←sum_mul,h.sum_w,one_mul]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (h.nonneg i)
      rw [score_total (pure_valid (h.norm i)), pure_total, pure_purity (h.norm i)]
      nlinarith only [mul_le_mul_of_nonneg_right (Rays.mub_lower (h.norm i)) bit_pos.le]

theorem purity_bound : 7 + (1 - purity M) / bit ≤ total M := by
  have a := score_lower h
  rw [score_total h] at a
  rw [←le_sub_iff_add_le',div_le_iff₀ bit_pos]
  linarith only [a]

theorem seven : 7 ≤ total M :=
  le_trans (le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr h.purity_le_one)
    bit_pos.le)) (purity_bound h)

theorem eq_seven :
    total M = 7 ↔ ∃ v, Normalized v ∧ M = projector v ∧ mub v = 7 := by
  constructor
  · intro e
    have p := purity_bound h
    rw [e,add_le_iff_nonpos_right,div_le_iff₀ bit_pos,zero_mul,sub_nonpos] at p
    obtain ⟨v,hv,d⟩ := h.rank_one (le_antisymm h.purity_le_one p)
    exact ⟨v,hv,d,by rw [←pure_total,←d,e]⟩
  · rintro ⟨v,_,rfl,e⟩
    rw [pure_total,e]

lemma measured_le_two (b : Fin 5) : measured M b ≤ 2 := by
  let v : State := fun i => (√(distribution M b i) : ℂ)
  have hd := distribution_mem h b
  have e : prob v = distribution M b := by
    funext i
    simp only [prob,v,Complex.normSq_ofReal,←sq,sq_sqrt (hd.1 i)]
  have hv : Normalized v := by rw [Normalized,e];exact hd.2
  have a := Rays.info_le_two hv
  rwa [info,H,e] at a

theorem four_purity_bound (b : Fin 5) : 5 + (1 - purity M) / bit ≤ dropOne b M := by
  unfold dropOne
  linarith only [purity_bound h,measured_le_two h b]

theorem five (b : Fin 5) : 5 ≤ dropOne b M := by
  unfold dropOne
  linarith only [seven h,measured_le_two h b]

theorem eq_five (b : Fin 5) :
    dropOne b M = 5 ↔ ∃ v, Normalized v ∧ M = projector v ∧ Rays.omitOne b v = 5 := by
  constructor
  · intro e
    have p : total M = 7 := by
      unfold dropOne at e
      linarith only [seven h,measured_le_two h b,e]
    obtain ⟨v,hv,d,_⟩ := (eq_seven h).mp p
    exact ⟨v,hv,d,by rw [←pure_omit,←d,e]⟩
  · rintro ⟨v,_,rfl,e⟩
    rw [pure_omit,e]

end Physics.Density
