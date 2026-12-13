module

public import Physics.Parity

/-! # A scalar entropy inequality for two binary sectors -/
@[expose] public section
noncomputable section
namespace Physics.Binary

variable {a b c d e p q u v s t : ℝ}

lemma quart_neg (x : ℝ) : quart (-x) = quart x := by simp only [quart,neg_sq]

private theorem oriented
    (hc : 0 ≤ c) (hc' : c^2 ≤ 1)
    (ha : a^2+c^2 ≤ 1) (hb : b^2+c^2 ≤ 1)
    (hs : a^2+b^2+c^2+d^2 ≤ 1+e^2) (he : e^2 ≤ 1)
    (hp : p = (1+c)/2) (hq : q = (1-c)/2)
    (hu : u^2+s^2 ≤ 1) (hv : v^2+t^2 ≤ 1)
    (hed : e+d = (1+c)*s) (hed' : e-d = (1-c)*t) :
    4 ≤ (h c + p*h u + q*h v) + (1 + h d - h e) +
      (h a + quart (p*u-q*v)) + (h b + quart (p*u+q*v)) := by
  have hu' : u^2 ≤ 1 := by linarith [sq_nonneg s]
  have hv' : v^2 ≤ 1 := by linarith [sq_nonneg t]
  have hs' : s^2 ≤ 1 := by linarith [sq_nonneg u]
  have ht' : t^2 ≤ 1 := by linarith [sq_nonneg v]
  have h1 := (le_abs_self c).trans (abs_of_square hc')
  have L := loss_le hc h1 hp hq hu' hv'
  have G := surplus_ge hc h1 ha hb hs he hs' ht' hed hed'
  have D : loss p q u v ≤ surplus a b c d e :=
    L.trans ((mul_le_mul_of_nonneg_left (by linarith : v^2 ≤ 1-t^2) (budget_nonneg c)).trans G)
  unfold loss surplus at D
  simp only [phi_sq,defect] at D
  linarith only [D,hp,hq]

/-- The sign of c is arbitrary. This is the algebraic core of Conjecture 4.3. -/
theorem two_sectors
    (ha : a^2+c^2 ≤ 1) (hb : b^2+c^2 ≤ 1)
    (hs : a^2+b^2+c^2+d^2 ≤ 1+e^2) (he : e^2 ≤ 1)
    (hp : p = (1+c)/2) (hq : q = (1-c)/2)
    (hu : u^2+s^2 ≤ 1) (hv : v^2+t^2 ≤ 1)
    (hed : e+d = (1+c)*s) (hed' : e-d = (1-c)*t) :
    4 ≤ (h c + p*h u + q*h v) + (1 + h d - h e) +
      (h a + quart (p*u-q*v)) + (h b + quart (p*u+q*v)) := by
  have hc' : c^2 ≤ 1 := by linarith [sq_nonneg a]
  rcases le_total 0 c with hc | hc
  · exact oriented hc hc' ha hb hs he hp hq hu hv hed hed'
  have A := oriented (a:=a) (b:=b) (d:= -d) (e:=e) (p:=q) (q:=p)
    (neg_nonneg.mpr hc) (by rw [neg_sq];exact hc') (by simpa) (by simpa) (by simpa) he
    (by linarith) (by linarith) hv hu (by linarith) (by linarith)
  rw [h_neg,h_neg,show q*v-p*u = -(p*u-q*v) by ring,quart_neg,add_comm (q*v)] at A
  linarith only [A]

end Physics.Binary
