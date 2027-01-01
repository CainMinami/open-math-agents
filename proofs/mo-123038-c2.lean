import OMAStatements.S_mo_123038_c2

open OMA.S_mo_123038_c2
noncomputable section

private def w (z : ℝ × ℝ) := Real.sqrt (1 + z.1^2 + z.2^2)
private lemma wp (z : ℝ × ℝ) : 0 < w z := by unfold w; positivity

private lemma reflect {X Y U R S T : ℝ × ℝ → ℝ}
    (h : IntegralSheet X Y U R S T) :
    IntegralSheet (-X) (-Y) (-U) (-R) (-S) (-T) := by
  obtain ⟨hx,hy,hu,hr,hs,ht,h⟩ := h
  refine ⟨hx.neg,hy.neg,hu.neg,hr.neg,hs.neg,ht.neg,?_⟩
  intro p q
  obtain ⟨e,d⟩ := h p q
  constructor
  · simpa using e
  intro a b
  obtain ⟨du,da,db⟩ := d a b
  have hn (f : ℝ × ℝ → ℝ) : tangent (-f) p q a b = -tangent f p q a b := by
    unfold tangent
    simp
  simp only [hn, Pi.neg_apply, neg_mul, mul_neg, neg_neg, du, neg_add, true_and]
  exact ⟨da, db⟩

set_option maxHeartbeats 800000 in
private lemma upper :
    IntegralSheet (fun z => -z.1 / w z) (fun z => -z.2 / w z)
      (fun z => 1 / w z) (fun z => -w z * (1+z.1^2))
      (fun z => -w z * z.1 * z.2) (fun z => -w z * (1+z.2^2)) := by
  have hw : ContDiff ℝ ⊤ w := by
    unfold w
    apply ContDiff.sqrt
    · fun_prop
    · intro z; positivity
  have nz (z : ℝ × ℝ) := (wp z).ne'
  refine ⟨ContDiff.div (by fun_prop) hw nz, ContDiff.div (by fun_prop) hw nz,
    ContDiff.div (by fun_prop) hw nz, by fun_prop, by fun_prop, by fun_prop, ?_⟩
  intro p q
  have sq : w (p,q)^2 = 1+p^2+q^2 := Real.sq_sqrt (by positivity)
  constructor
  · linear_combination (1+p^2+q^2) * sq
  intro a b
  have hp : HasDerivAt (fun t : ℝ => p+t*a) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const a).const_add p
  have hq : HasDerivAt (fun t : ℝ => q+t*b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const b).const_add q
  have h1 := hasDerivAt_const (0 : ℝ) (1 : ℝ)
  have dw : HasDerivAt (fun t : ℝ => w (p+t*a,q+t*b)) ((p*a+q*b)/w (p,q)) 0 := by
    have d := ((h1.add (hp.pow 2)).add (hq.pow 2)).sqrt (by simp; positivity)
    convert d using 1 <;> simp [w, Pi.add_apply, Pi.pow_apply]
    ring
  have n : w (p+0*a,q+0*b) ≠ 0 := nz _
  unfold tangent
  erw [(h1.div dw n).deriv, (hp.neg.div dw n).deriv, (hq.neg.div dw n).deriv]
  simp only [Pi.neg_apply, zero_mul, add_zero]
  have wn := nz (p,q)
  generalize w (p,q) = r at sq wn ⊢
  refine ⟨?_,?_,?_⟩ <;> field_simp <;> simp only [sq] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_123038_c2.main := by
  refine ⟨_,_,_,_,_,_,upper,reflect upper,?_⟩
  intro z
  exact ⟨one_div_pos.mpr (wp z), by simp [w, neg_div], by simp [w, neg_div]⟩
