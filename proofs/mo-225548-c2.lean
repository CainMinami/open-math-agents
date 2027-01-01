import OMAStatements.S_mo_225548_c2

open OMA.S_mo_225548_c2 MvPolynomial
open scoped ComplexConjugate
noncomputable section

private lemma locus {R : Set (ℝ × ℝ)} {p : Poly} (h : ∀ q, Vanishes R q ↔ p ∣ q)
    {x y : ℂ} (e : val p x y = 0) : ComplexLocus R x y := by
  intro q hq
  obtain ⟨r, rfl⟩ := (h q).mp hq
  unfold val at *
  rw [map_mul, e, zero_mul]

private lemma ratio (x y : ℂ) (hx : x ≠ 0) (h : x.re * y.im = x.im * y.re) :
    ∃ k : ℝ, y = k * x := by
  by_cases e : x.re = 0
  · have hi : x.im ≠ 0 := fun a => hx (Complex.ext e a)
    have hy : y.re = 0 := (mul_eq_zero.mp (by rw [← h, e, zero_mul] : x.im * y.re = 0)).resolve_left hi
    exact ⟨y.im / x.im, by apply Complex.ext <;> simp [e, hy, hi]⟩
  · refine ⟨y.re / x.re, ?_⟩
    apply Complex.ext <;> simp [e]
    field_simp
    nlinarith

private lemma radial (p : Poly) (x y : ℂ) :
    ∃ q : Polynomial ℂ, ∀ z : ℂ, q.eval z = val p (z*x) (z*y) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C (a : ℂ), by simp [val]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a+b, by simp [ha,hb,val]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a * (Polynomial.X * Polynomial.C (if i then y else x)),
      by cases i <;> simp [ha,val] <;> intro z <;> exact Or.inl (mul_comm _ _)⟩

private lemma scale (p : Poly) (t : ℝ) :
    ∃ q : Poly, ∀ x y : ℂ, val q x y = val p (t*x) (t*y) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, by simp [val]⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    exact ⟨a+b, by unfold val at ha hb; simp [ha,hb,val]⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp
    exact ⟨a * (C t * X i), by unfold val at ha; cases i <;> simp [ha,val]⟩

private lemma extendScale {R : Set (ℝ × ℝ)} {p : Poly} (d : Defines R p)
    (h : ∀ q, Vanishes R q ↔ p ∣ q)
    (cone : ∀ x y t : ℝ, (x,y) ∈ R → (t*x,t*y) ∈ R)
    (x y : ℂ) (e : val p x y = 0) (w : ℂ) : val p (w*x) (w*y) = 0 := by
  obtain ⟨q,hq⟩ := radial p x y
  rw [← hq]
  suffices q = 0 by simp [this]
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
  rintro _ ⟨t,rfl⟩
  change q.eval _ = 0
  obtain ⟨a,ha⟩ := scale p t
  rw [hq, ← ha]
  apply locus h e
  intro u v huv
  rw [ha]
  simpa using (d _ _).mp (cone u v t huv)

private lemma orbit {R : Set (ℝ × ℝ)} {f : Poly} (d : Defines R f)
    (inv : ∀ x y : ℝ, (x,y) ∈ R → x^2 + y^2 ≠ 0 →
      (x / (x^2 + y^2), y / (x^2 + y^2)) ∈ R)
    (symm : ∀ k z, z ≠ 0 → sectionAt f k z = 0 → sectionAt f k (conj z)⁻¹ = 0)
    (x k : ℝ) (hx : x ≠ 0) (hk : k ≠ 0) (hr : (x,k*x) ∈ R) :
    ∀ u : ℝ, (u,k*u) ∈ R := by
  let a := 1 + k^2
  have ha : 1 < a := by unfold a; nlinarith [sq_pos_of_ne_zero hk]
  have hp : 0 < a := by linarith
  have step (v : ℝ) (hv : v ≠ 0) (r : (v,k*v) ∈ R) : (a*v,k*(a*v)) ∈ R := by
    have hn : v^2 + (k*v)^2 ≠ 0 := by positivity
    have hi := inv v _ r hn
    let b := v / (v^2 + (k*v)^2)
    have hb : b ≠ 0 := div_ne_zero hv hn
    have he : (b,k*b) ∈ R := by unfold b; rw [← mul_div_assoc]; exact hi
    have hi' : (b⁻¹,k*b⁻¹) ∈ R := by
      apply (d _ _).mpr
      simpa [sectionAt] using symm (some k) (b : ℂ) (by exact_mod_cast hb)
        (by simpa [sectionAt] using (d _ _).mp he)
    rwa [show b⁻¹ = a*v by unfold b a; rw [inv_div]; field_simp] at hi'
  have all (n : ℕ) : (a^n*x,k*(a^n*x)) ∈ R := by
    induction n with
    | zero => simpa
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact step _ (mul_ne_zero (pow_ne_zero _ hp.ne') hx) ih
  obtain ⟨q,hq⟩ := radial f 1 k
  have hz : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have inj : Function.Injective (fun n : ℕ => ((a^n*x : ℝ) : ℂ)) :=
      fun _ _ e => (pow_right_strictMono₀ ha).injective
        (mul_right_cancel₀ hx (Complex.ofReal_injective e))
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    change q.eval _ = 0
    rw [hq, mul_one, mul_comm _ (k : ℂ)]
    simpa using (d _ _).mp (all n)
  intro u
  apply (d _ _).mpr
  simpa [hz, mul_comm] using (hq u).symm


private lemma finiteBad (R : Set (ℝ × ℝ)) (f : Poly) (d : Defines R f)
    (x y t : ℝ) :
    {a : ℝ × ℝ | a ∈ R ∧ (t*a.1,t*a.2) ∉ R ∧
      ∃ u : ℝ, a = (u*x,u*y)}.Finite := by
  obtain ⟨q,hq⟩ := radial f x y
  by_cases hz : q = 0
  · apply Set.finite_empty.subset
    rintro _ ⟨_, hn, u, rfl⟩
    apply False.elim (hn _)
    apply (d _ _).mpr
    simpa [hz,mul_assoc] using (hq (↑(t*u : ℝ))).symm
  · apply ((Polynomial.finite_setOfPred_isRoot hz).image (fun z : ℂ => (z.re*x,z.re*y))).subset
    rintro _ ⟨hr, _, u, rfl⟩
    refine ⟨u, ?_, by simp⟩
    change q.eval _ = 0
    rw [hq]
    simpa using (d _ _).mp hr

private lemma cont (p : Poly) (t : ℝ) :
    Continuous (fun a : ℝ × ℝ => val p (↑(t*a.1)) (↑(t*a.2))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [val]; exact continuous_const
  | add p q hp hq => unfold val at *; simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    unfold val at *
    simp only [map_mul, aeval_X]
    apply hp.mul
    cases i <;> simp <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_225548_c2.main := by
  intro R h
  obtain ⟨⟨p, _, d, gen⟩, dense, inv⟩ := h
  constructor
  · constructor
    · rintro ⟨f, df, real⟩ x y hl det
      have e := hl f (fun a b => (df a b).mp)
      by_cases hx : x = 0
      · subst x
        exact ⟨by simp, real none y e⟩
      obtain ⟨k,rfl⟩ := ratio x y hx det
      have hi := real (some k) x e
      exact ⟨hi, by simp [hi]⟩
    · intro geom
      refine ⟨p,d,?_⟩
      rintro (_|k) z e
      · exact (geom 0 z (locus gen e) (by simp)).2
      · exact (geom z (k*z) (locus gen e) (by simp; ring)).1
  constructor
  · rintro ⟨f,df,symm⟩ x y t hr
    let B := {a : ℝ × ℝ | a ∈ R ∧ (t*a.1,t*a.2) ∉ R}
    have fin : B.Finite := by
      apply ((finiteBad R f df 1 0 t).union (finiteBad R f df 0 1 t)).subset
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      by_cases h₁ : u = 0
      · exact Or.inr ⟨hu,hv,v,by simp [h₁]⟩
      by_cases h₂ : v = 0
      · exact Or.inl ⟨hu,hv,u,by simp [h₂]⟩
      exfalso
      apply hv
      have he : v/u*u = v := div_mul_cancel₀ _ h₁
      have hh := orbit df inv symm u (v/u) h₁ (div_ne_zero h₂ h₁)
        (by rwa [he]) (t*u)
      rwa [mul_left_comm, he] at hh
    by_contra hn
    let U := {a : ℝ × ℝ | val f (↑(t*a.1)) (↑(t*a.2)) ≠ 0}
    have op : IsOpen U := isOpen_ne_fun (cont f t) continuous_const
    have mem : (x,y) ∈ U := fun e => hn ((df _ _).mpr e)
    obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp
      (op.inter (fin.sdiff (t := {(x,y)})).isClosed.isOpen_compl) (x,y)
      ⟨mem,fun e => e.2 rfl⟩
    obtain ⟨b,hb,ne,dist⟩ := dense _ hr ε hε
    obtain ⟨hu,hb'⟩ := sub (show b ∈ Metric.ball (x,y) ε from by
      rw [Metric.mem_ball, dist_comm]; exact dist)
    exact hb' ⟨⟨hb,fun e => hu ((df _ _).mp e)⟩,ne⟩
  · intro cone
    refine ⟨p,d,?_⟩
    rintro (_|k) z hz e
    · have hh := extendScale d gen cone 0 z e ((conj z)⁻¹ / z)
      simpa [sectionAt,hz] using hh
    · have hh := extendScale d gen cone z (k*z) e ((conj z)⁻¹ / z)
      rw [mul_left_comm _ (k : ℂ), div_mul_cancel₀ _ hz] at hh
      exact hh

