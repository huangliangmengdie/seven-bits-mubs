module

public import Physics.Catalogue

/-! # Existence and uniqueness of a canonical label -/
@[expose] public section
noncomputable section
open Complex (I normSq normSq_eq_zero)
namespace Physics.Rays
open Pauli Blocks Vertex

/-- Quantized Pauli data always produce one of the 92 labels, including
states which do not end up minimizing. -/
theorem represented {a b c d : ℂ} (nv : unit a b c d) (hq : pauliQuantized a b c d) :
    ∃ l z, ![a,b,c,d] = rep l z := by
  have H := support nv hq
  have ⟨q1,_,_,q4,q5,_⟩ := hq
  unfold Fourier.simple at H
  simp only [normSq_eq_zero] at H
  rcases H with h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨_,rfl,rfl,rfl⟩ := h
    exact ⟨.vertex 0,a,rfl⟩
  · obtain ⟨rfl,_,rfl,rfl⟩ := h
    exact ⟨.vertex 1,b,rfl⟩
  · obtain ⟨rfl,rfl,_,rfl⟩ := h
    exact ⟨.vertex 2,c,rfl⟩
  · obtain ⟨rfl,rfl,rfl,_⟩ := h
    exact ⟨.vertex 3,d,rfl⟩
  · obtain ⟨x,y,rfl,rfl⟩ := h
    obtain ⟨p,e⟩ := turn_of_axis (axis_half x y (by simpa only [P01,cross_l,add_zero] using q1))
    exact ⟨.pair 0 p,a,by rw [e];rfl⟩
  · obtain ⟨x,rfl,y,rfl⟩ := h
    obtain ⟨p,e⟩ := turn_of_axis (axis_half x y (by simpa only [P04,cross_l,add_zero] using q4))
    exact ⟨.pair 1 p,a,by rw [e];rfl⟩
  · obtain ⟨x,rfl,rfl,y⟩ := h
    obtain ⟨p,e⟩ := turn_of_axis (axis_half x y (by simpa only [P05,cross_l,add_zero] using q5))
    exact ⟨.pair 2 p,a,by rw [e];rfl⟩
  · obtain ⟨rfl,x,y,rfl⟩ := h
    obtain ⟨p,e⟩ := turn_of_axis (axis_half x y (by simpa only [P05,cross_l,zero_add] using q5))
    exact ⟨.pair 3 p,b,by rw [e];rfl⟩
  · obtain ⟨rfl,x,rfl,y⟩ := h
    obtain ⟨p,e⟩ := turn_of_axis (axis_half x y (by simpa only [P04,cross_l,zero_add] using q4))
    exact ⟨.pair 4 p,b,by rw [e];rfl⟩
  · obtain ⟨rfl,rfl,x,y⟩ := h
    obtain ⟨p,e⟩ := turn_of_axis (axis_half x y (by simpa only [P01,cross_l,zero_add] using q1))
    exact ⟨.pair 5 p,c,by rw [e];rfl⟩
  · have ⟨u,v,w⟩ := full_axes h.1 h.2.1 h.2.2.1 h.2.2.2 hq
    obtain ⟨p,ep⟩ := turn_of_axis u
    obtain ⟨q,eq⟩ := turn_of_axis v
    obtain ⟨r,er⟩ := turn_of_axis w
    exact ⟨.full p q r,a,by rw [ep,eq,er];rfl⟩

lemma frame_injective : Function.Injective frame := by
  intro u v e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  have e2 := congrFun e 2
  have e3 := congrFun e 3
  simp [frame,V,plus,minus] at e0 e1 e2 e3
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl
  · linear_combination (e0+e1+e2+e3)/4
  · linear_combination (e0-e1+e2-e3)/4
  · linear_combination (e0-e1-e2+e3)/4
  · linear_combination (e0+e1-e2-e3)/4

lemma turn_nonzero {a : ℂ} (h : a ≠ 0) (p : Fin 4) : turn p a ≠ 0 := by
  apply Complex.normSq_pos.mp
  rw [turn_norm]
  exact Complex.normSq_pos.mpr h

lemma turn_injective {a : ℂ} (h : a ≠ 0) (p q : Fin 4) :
    turn p a = turn q a ↔ p=q := by
  have e (i : Fin 4) : turn i a = turn i 1 * a := by
    fin_cases i <;> simp [turn]
  rw [e p,e q,mul_left_inj' h]
  fin_cases p <;> fin_cases q <;> norm_num [turn,Complex.ext_iff]

lemma same_scale {l m : Label} {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (e : rep l a = rep m b) : a = b := by
  let first : Label → Fin 4
    | .vertex i => i
    | .pair i _ => ![0,0,0,1,1,2] i
    | .full _ _ _ => 0
  have lead (k : Label) (z : ℂ) : rep k z (first k) = z := by
    cases k with
    | vertex i => fin_cases i <;> rfl
    | pair i p => fin_cases i <;> rfl
    | full _ _ _ => rfl
  have zero (k : Label) (z : ℂ) (j : Fin 4) (hj : j < first k) : rep k z j = 0 := by
    cases k with
    | vertex i =>
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [first] at hj
    | pair i p =>
      fin_cases i <;> fin_cases j <;> first | rfl | norm_num [first] at hj
    | full _ _ _ => simp [first] at hj
  rcases lt_trichotomy (first l) (first m) with ht|ht|ht
  · exact (ha ((lead l a).symm.trans ((congrFun e _).trans (zero _ _ _ ht)))).elim
  · rw [←lead l a, e, ht,lead]
  · exact (hb ((lead m b).symm.trans ((congrFun e.symm _).trans (zero _ _ _ ht)))).elim

set_option maxHeartbeats 3500000 in
lemma rep_injective {a : ℂ} (h : a ≠ 0) : Function.Injective (fun l => rep l a) := by
  intro l m e
  have E : rep l a 0 = rep m a 0 ∧ rep l a 1 = rep m a 1 ∧
      rep l a 2 = rep m a 2 ∧ rep l a 3 = rep m a 3 :=
    ⟨congrFun e 0,congrFun e 1,congrFun e 2,congrFun e 3⟩
  have ht (p : Fin 4) : 0 ≠ turn p a := (turn_nonzero h p).symm
  cases l
  case' vertex i => fin_cases i
  case' pair i p => fin_cases i
  all_goals
    cases m
    case' vertex j => fin_cases j
    case' pair j q => fin_cases j
  all_goals simp [rep,h,h.symm,turn_nonzero h,ht,turn_injective h] at E ⊢
  all_goals exact E

end Physics.Rays
