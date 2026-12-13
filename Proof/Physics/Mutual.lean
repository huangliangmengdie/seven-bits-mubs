module

public import Physics.Density

/-!
# Verification of the full overlap table

Unit rows and the frame identity imply the squared overlaps. This checks
the identification of the particular measured family with a complete set
of mutually unbiased projective bases, independently of any classification.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Real ComplexConjugate
namespace Physics.Density

def ket (b : Fin 5) (k : Four) : State := fun i => conj (family b k i)

lemma ket_norm (b : Fin 5) (k : Four) : Normalized (ket b k) := by
  fin_cases b <;> fin_cases k <;>
    norm_num [Normalized,prob,ket,family,pivot,angle,F,B,J,K,Fin.sum_univ_four,
      Complex.normSq_div,Complex.normSq_ofNat]

lemma input_unit (b : Fin 5) (k : Four) :
    prob (act (family b) (ket b k)) k = 1 := by
  have q := congrArg (fun r : ℝ => (r:ℂ)) (ket_norm b k)
  simp only [Complex.ofReal_sum,Complex.ofReal_one,prob,ket,Complex.normSq_eq_conj_mul_self,
    starRingEnd_self_apply] at q
  have p : act (family b) (ket b k) k = 1 := q
  rw [prob,p,Complex.normSq_one]

lemma point_mass {p : Four → ℝ} (hp : p ∈ Simplex.domain Four) {k : Four}
    (h : p k = 1) (j : Four) : p j = if j = k then 1 else 0 := by
  by_cases eq : j = k
  · simp [eq,h]
  have e := sum_erase_add univ p (mem_univ k)
  rw [h,hp.2,add_eq_right] at e
  rw [ite_eq_right eq]
  exact (sum_eq_zero_iff_of_nonneg (fun i _ => hp.1 i)).mp e j
    (mem_erase.mpr ⟨eq,mem_univ _⟩)

lemma deviations {p : Four → ℝ} (hp : p ∈ Simplex.domain Four) :
    ∑ j, (p j-1/4)^2 = ∑ j, (p j)^2 - 1/4 := by
  have e := hp.2
  rw [Fin.sum_univ_four] at e
  simp only [Fin.sum_univ_four]
  linarith only [e]

/-- All 400 squared overlaps, including the diagonal blocks. -/
theorem overlaps (b c : Fin 5) (k j : Four) :
    Complex.normSq (∑ i, family c j i * conj (family b k i)) =
      if c = b then (if j = k then 1 else 0) else 1/4 := by
  let v := ket b k
  have hv := ket_norm b k
  let p := distribution (projector v)
  have hp (d : Fin 5) : p d ∈ Simplex.domain Four := prob_mem d hv
  have one : p b k = 1 := by rw [show p b = prob (act (family b) v) from pure_probability _ _]
                             exact input_unit b k
  have diag (l : Four) := point_mass (hp b) one l
  change prob (act (family c) v) j = _
  rw [←pure_probability]
  change p c j = _
  split
  · next e => rw [e,diag]
  next ne =>
    have row : ∑ l, (p b l)^2 = 1 := by simp [diag,ite_pow]
    have a : ∑ d, ∑ l, (p d l)^2 = 2 := by
      have e := (pure_valid hv).collision
      rw [pure_purity hv] at e
      exact e.trans (by norm_num)
    have rest := sum_erase_add univ (fun d => ∑ l, (p d l)^2) (mem_univ b)
    rw [a,row] at rest
    have z : ∑ d ∈ univ.erase b, ∑ l, (p d l-1/4)^2 = 0 := by
      simp only [fun d => deviations (hp d),sum_sub_distrib,sum_const,card_erase_of_mem
        (mem_univ b),card_univ,Fintype.card_fin]
      norm_num
      linarith
    have u := (sum_eq_zero_iff_of_nonneg (fun d _ =>
      sum_nonneg (fun l _ => sq_nonneg (p d l-1/4)))).mp z c
      (mem_erase.mpr ⟨ne,mem_univ _⟩)
    have w := (sum_eq_zero_iff_of_nonneg (fun l _ => sq_nonneg (p c l-1/4))).mp u j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp w)

end Physics.Density
