import OMAStatements.S_mo_126546_c2

namespace CRRParity
open OMA.S_mo_126546_c2
variable {K u v a b : ℝ}

private theorem floorPut (K u a b : ℝ) (m : ℕ) (x : ℝ) :
    put K x ≤ tree K u a b m x := by
  cases m; exacts [le_rfl, le_max_left _ _]

private theorem mix (ha : 0 < a) (hb : 0 < b) {p q r s : ℝ} (h : p ≤ r) (i : q ≤ s) :
    a*p+b*q < a*r+b*s ↔ p < r ∨ q < s := by
  refine ⟨?_, fun H => H.elim (fun H => add_lt_add_of_lt_of_le (by gcongr) (by gcongr))
    fun H => add_lt_add_of_le_of_lt (by gcongr) (by gcongr)⟩
  contrapose!
  rintro ⟨h, i⟩
  gcongr

private theorem monoTree (ha : 0 < a) (hb : 0 < b) (m : ℕ) (x : ℝ) :
    tree K u a b m x ≤ tree K u a b (m+1) x := by
  induction m generalizing x with
  | zero => exact le_max_left _ _
  | succ m ih => exact max_le_max le_rfl (by gcongr <;> apply ih)

private theorem strictStep (ha : 0 < a) (hb : 0 < b) (m : ℕ) (x : ℝ) :
    tree K u a b m x < tree K u a b (m+1) x ↔ live K u a b m x := by
  induction m generalizing x with
  | zero => simp [tree, live]
  | succ m ih =>
    show max _ _ < max _ _ ↔ _
    rw [lt_max_iff, or_iff_right (le_max_left _ _).not_gt, max_lt_iff,
      mix ha hb (monoTree ha hb _ _) (monoTree ha hb _ _), ih, ih]
    rfl

private theorem base (hK : 0 < K) (hu : 1 < u) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) (x : ℝ) :
    live K u a b 0 x ↔ strip K u b x := by
  have h : 0 < u := by linarith
  unfold live strip put
  rcases le_or_gt (x*u) K with h1 | h1
  · have h2 : x/u ≤ K := (div_le_iff₀ h).2
      (by nlinarith [mul_pos hK (sub_pos.2 hu), mul_pos (mul_pos hK h) (sub_pos.2 hu)])
    have e : a*(K-x*u)+b*(K-x/u) = (a+b)*K-x := by linear_combination -x*hm
    rw [max_eq_left (sub_nonneg.2 h1), max_eq_left (sub_nonneg.2 h2), e]
    exact iff_of_false (not_lt.2 (le_max_of_le_left (by nlinarith))) fun H => H.1.not_ge h1
  rw [max_eq_right (sub_nonpos.2 h1.le), mul_zero, zero_add, max_lt_iff]
  rcases lt_or_ge x (K*u) with h2 | h2
  · have := sub_pos.2 ((div_lt_iff₀ h).2 h2)
    rw [max_eq_left this.le]
    simp [h1, h2, mul_pos hb this]
  · rw [max_eq_right (sub_nonpos.2 ((le_div_iff₀ h).2 h2)), mul_zero]
    simp [h2.not_gt]

private theorem reach (hK : 0 < K) (hu : 1 < u) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) (m : ℕ) (s : ℝ)
    (H : live K u a b m s) :
    ∃ i j : ℕ, i+j = m ∧ ∃ x : ℝ, s*u^i = x*u^j ∧ strip K u b x := by
  induction m generalizing s with
  | zero => exact ⟨0,0,rfl,s,rfl,(base hK hu hb hs hm s).1 H⟩
  | succ m ih =>
    rcases H.2 with H|H <;> obtain ⟨i,j,rfl,x,f,g⟩ := ih _ H
    · exact ⟨i+1,j,by omega,x,by rw [pow_succ', ← mul_assoc, f],g⟩
    · refine ⟨i,j+1,rfl,x,?_,g⟩
      rw [pow_succ, ← mul_assoc, ← f, mul_right_comm, div_mul_cancel₀]
      linarith

private theorem above {x : ℝ} (hK : 0 < K) (hu : 1 < u) (hx : K < x*u)
    {j : ℕ} (hj : j ≠ 0) : K < x*u^j :=
  hx.trans_le (mul_le_mul_of_nonneg_left (le_self_pow₀ hu.le hj)
    (pos_of_mul_pos_left (hK.trans hx) (by linarith)).le)

private theorem lift (ha : 0 < a) (hb : 0 < b) {m : ℕ} {s : ℝ} (h : K ≤ s)
    (H : live K u a b m (s*u) ∨ live K u a b m (s/u)) : live K u a b (m+1) s := by
  have nn (y : ℝ) : 0 ≤ tree K u a b m y := (le_max_right _ _).trans (floorPut K u a b m y)
  refine ⟨?_,H⟩
  rw [← strictStep ha hb, ← strictStep ha hb,
    ← mix ha hb (monoTree ha hb _ _) (monoTree ha hb _ _)] at H
  rw [show put K s = 0 from max_eq_right (sub_nonpos.2 h)]
  exact (add_nonneg (mul_nonneg ha.le (nn _)) (mul_nonneg hb.le (nn _))).trans_lt H

private theorem route (hK : 0 < K) (hu : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) {x : ℝ} (g : strip K u b x) (k j : ℕ) (h : K ≤ x*u^j) :
    live K u a b (j+2*k) (x*u^j) := by
  have H (j : ℕ) : live K u a b j (x*u^j) := by
    induction j with
    | zero => simpa using (base hK hu hb hs hm x).2 g
    | succ j ih =>
      refine lift ha hb (above hK hu g.1 j.succ_ne_zero).le (.inr ?_)
      rwa [pow_succ, ← mul_assoc, mul_div_cancel_right₀]
      positivity
  induction k generalizing j with
  | zero => exact H j
  | succ k ih =>
    have := ih (j+1) (above hK hu g.1 j.succ_ne_zero).le
    rw [add_right_comm, pow_succ, ← mul_assoc] at this
    exact lift ha hb h (.inl this)

private theorem phase (hK : 0 < K) (hu : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1)
    (m : ℕ) (s : ℝ) (h : K ≤ s) :
    live K u a b m s ↔ ∃ j k : ℕ, j + 2*k = m ∧ ∃ x : ℝ,
        s = x*u^j ∧ strip K u b x := by
  constructor
  · intro H
    obtain ⟨i,j,rfl,x,f,g⟩ := reach hK hu hb hs hm m s H
    have hp : 0 < u := by linarith
    have hij : i ≤ j := by
      by_contra! hn
      refine (mul_lt_mul_of_pos_right g.2.1 (pow_pos hp j)).not_ge ?_
      rw [← f, mul_assoc, ← pow_succ']
      exact mul_le_mul h (pow_le_pow_right₀ hu.le hn) (by positivity) (by linarith)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact ⟨d,i,by omega,x,mul_right_cancel₀ (pow_pos hp i).ne' (by rw [f, pow_add]; ring),g⟩
  · rintro ⟨j,k,rfl,x,rfl,g⟩
    exact route hK hu ha hb hs hm g k j h

private theorem atm (hK : 0 < K) (hu : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) (m : ℕ) :
    live K u a b m K ↔ Odd (m+1) := by
  rw [phase hK hu ha hb hs hm m K le_rfl]
  constructor
  · rintro ⟨j,k,e,x,f,g⟩
    have hj : j = 0 := by
      by_contra hn
      exact (above hK hu g.1 hn).ne f
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    have h : K < K*u := by nlinarith
    refine ⟨0,k,by omega,K,by simp,h,h,?_⟩
    rw [sub_self]
    exact mul_pos hb (sub_pos.2 ((div_lt_iff₀ (by linarith)).2 h))

noncomputable section

private def step (u : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (1/(1+u))*f (x*u) + (u/(1+u))*f (x/u)

private def iter (K u : ℝ) := tree K u (1/(1+u)) (u/(1+u))

private theorem one (hK : 0 < K) (hu : 1 < u) {x : ℝ} (hx : 0 < x) :
    step u (put K) x = max (put K x) ((K*u-x)/(1+u)) := by
  have h : 0 < u := by linarith
  have d : 0 < 1+u := by linarith
  have e : u*max (K-x/u) 0 = max (K*u-x) 0 := by
    rw [mul_max_of_nonneg _ _ h.le, mul_zero]; congr 1; field_simp
  have l : K-x*u ≤ K*u-x := by nlinarith
  unfold step put
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, ← add_div, e, div_eq_iff d.ne',
    max_mul_of_nonneg _ _ d.le, max_mul_of_nonneg _ _ d.le, div_mul_cancel₀ _ d.ne', zero_mul,
    show (K-x)*(1+u) = (K-x*u)+(K*u-x) by ring]
  simp only [max_def]
  split_ifs <;> linarith

private theorem cmp (hu : 1 < u) {f g : ℝ → ℝ} {x : ℝ}
    (h : f (x*u) ≤ g (x*u)) (i : f (x/u) ≤ g (x/u)) : step u f x ≤ step u g x := by
  have : 0 < u := by linarith
  unfold step; gcongr

private theorem E (hK : 0 < K) (hu : 1 < u) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iter K u (m+1) x = step u (iter K u m) x :=
  max_eq_right <| (le_max_left _ _).trans <| (one hK hu hx).ge.trans <|
    cmp hu (floorPut ..) (floorPut ..)

private theorem swap (u v : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    step u (step v f) x = step v (step u f) x := by
  unfold step
  ring_nf

private theorem replaceOne (hK : 0 < K) (hv : 1 < v) (hvu : v < u)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    step v (iter K u m) x ≤ iter K u (m+1) x := by
  have hu := hv.trans hvu
  have h : 0 < v := by linarith
  induction m generalizing x with
  | zero =>
    have H : (K*v-x)/(1+v) ≤ (K*u-x)/(1+u) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact (one hK hv hx).trans_le <| (max_le_max le_rfl H).trans <| (one hK hu hx).ge.trans <|
      (E hK hu 0 hx).ge
  | succ m ih =>
    have e : step v (iter K u (m+1)) x = step v (step u (iter K u m)) x :=
      congrArg₂ (fun p q => 1/(1+v)*p+v/(1+v)*q) (E hK hu m (mul_pos hx h)) (E hK hu m (div_pos hx h))
    rw [e, swap, E hK hu _ hx]
    exact cmp hu (ih (mul_pos hx (h.trans hvu))) (ih (div_pos hx (h.trans hvu)))

private theorem wider (hK : 0 < K) (hv : 1 < v) (hvu : v < u)
    (m : ℕ) {x : ℝ} (hx : 0 < x) : iter K v m x ≤ iter K u m x := by
  have h : 0 < v := by linarith
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    rw [E hK hv _ hx]
    exact (cmp hv (ih (mul_pos hx h)) (ih (div_pos hx h))).trans (replaceOne hK hv hvu m hx)

private theorem strictWider (hK : 0 < K) (hv : 1 < v) (hvu : v < u)
    (k : ℕ) : iter K v (2*k+1) K < iter K u (2*k+1) K := by
  have hu := hv.trans hvu
  have h : 0 < v := by linarith
  have key (n : ℕ) {x : ℝ} (hx : 0 < x)
      (H : iter K v n (x*v) < iter K u n (x*v) ∨ iter K v n (x/v) < iter K u n (x/v)) :
      iter K v (n+1) x < iter K u (n+1) x := by
    rw [E hK hv n hx]
    exact ((mix (by positivity) (by positivity) (wider hK hv hvu n (mul_pos hx h))
      (wider hK hv hvu n (div_pos hx h))).2 H).trans_le (replaceOne hK hv hvu n hx)
  induction k with
  | zero =>
    show iter K v 1 K < iter K u 1 K
    rw [E hK hv 0 hK, E hK hu 0 hK]
    refine (one hK hv hK).trans_lt (.trans_eq ?_ (one hK hu hK).symm)
    refine (max_lt ?_ ?_).trans_le (le_max_right _ _)
    · rw [put, sub_self, max_self]
      exact div_pos (by nlinarith) (by linarith)
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  | succ k ih =>
    exact key (2*k+2) hK (.inl (key (2*k+1) (mul_pos hK h)
      (.inr (by rwa [mul_div_cancel_right₀ _ h.ne']))))

private theorem zeroPrice {σ t : ℝ} {n : ℕ} (hu : 1 < up σ t n) (m : ℕ) (x : ℝ) :
    price K σ 0 t n m x = iter K (up σ t n) m x := by
  generalize e : up σ t n = u at hu ⊢
  have h : 0 < u := by linarith
  have p : prob u 1 = 1/(1+u) := by
    rw [prob, show u-1/u = (1-1/u)*(1+u) by field_simp; ring,
      div_mul_cancel_left₀ (sub_pos.2 ((div_lt_one h).2 hu)).ne', one_div]
  have q : 1-1/(1+u) = u/(1+u) := by
    rw [one_sub_div (by positivity), add_sub_cancel_left]
  have g : growth 0 t n = 1 := by simp [growth]
  simp only [price, e, g, p, q, div_one]
  rfl

end

private theorem contTree (K u : ℝ) {A B X : ℝ × ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hx : Continuous X) (m : ℕ) :
    Continuous (fun z => tree K u (A z) (B z) m (X z)) := by
  induction m generalizing X with
  | zero => simp only [tree, put]; fun_prop
  | succ m ih =>
    simp only [tree, put]
    exact .max (by fun_prop) ((ha.mul (ih (by fun_prop))).add (hb.mul (ih (by fun_prop))))

private theorem contPrice (K σ t : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => price K σ z.1 t n n z.2) := by
  refine contTree K _ ?_ ?_ continuous_snd n <;> unfold prob growth <;> fun_prop (disch := simp)

end CRRParity

open CRRParity OMA.S_mo_126546_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_126546_c2.main := by
  intro K s σ r t m hK _ hσ ht n u R p V gain
  have hn : 0 < (n:ℝ) := Nat.cast_pos.2 m.succ_pos
  have hu : 1 < u := Real.one_lt_exp_iff.2
    (mul_pos hσ (Real.sqrt_pos.2 (div_pos ht hn)))
  refine ⟨fun ho => ?_, fun hd hr => ?_⟩
  · have huw : u < up σ t m := Real.exp_lt_exp.2 <| mul_lt_mul_of_pos_left
      (Real.sqrt_lt_sqrt (div_pos ht hn).le
        (div_lt_div_of_pos_left ht (Nat.cast_pos.2 ho.pos) (Nat.cast_lt.2 m.lt_succ_self))) hσ
    have hw := hu.trans huw
    have h₀ : price K σ 0 t n n K < price K σ 0 t m m K := by
      rw [zeroPrice hu, zeroPrice hw]
      refine (not_lt.1 fun H : iter K u m K < iter K u n K => ?_).trans_lt ?_
      · have h : 0 < u := by linarith
        exact Nat.not_odd_iff_even.2 ho.add_one <| (atm hK hu (by positivity) (by positivity)
          (by rw [← add_div, div_self (by positivity)]) (by field_simp; ring) m).1
          ((strictStep (by positivity) (by positivity) m K).1 H)
      · obtain ⟨k,rfl⟩ := ho
        exact strictWider hK hu huw k
    have hi (l : ℕ) (hl : 1 < up σ t l) :
        ∀ᶠ w : ℝ × ℝ in 𝓝 (0,K), growth w.1 t l ∈ Set.Ioo (1/up σ t l) (up σ t l) := by
      have : Continuous (fun w : ℝ × ℝ => growth w.1 t l) := by unfold growth; fun_prop
      apply this.continuousAt.eventually_mem (Ioo_mem_nhds _ _) <;>
        simp [growth, inv_lt_one_of_one_lt₀ hl, hl]
    obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.1 <|
      ((continuousAt_snd (p := ((0:ℝ),K))).eventually (eventually_gt_nhds hK)).and <|
      (hi m hw).and <| (hi n hu).and <|
        (contPrice K σ t n).continuousAt.eventually_lt (contPrice K σ t m).continuousAt h₀
    exact ⟨ε,hε,fun ρ y hρ hy => H (y := (ρ,y)) (max_lt (by simpa) hy)⟩
  · have hR : 0 < R := Real.exp_pos _
    have hden := sub_pos.2 (hd.trans hr)
    have hq : p < 1 := (div_lt_one hden).2 (by linarith)
    let a := p/R
    let b := (1-p)/R
    have ha : 0 < a := div_pos (div_pos (sub_pos.2 hd) hden) hR
    have hb : 0 < b := div_pos (sub_pos.2 hq) hR
    have he : gain = tree K u a b n s - tree K u a b m s := sub_sub_sub_cancel_right _ _ _
    have iffG : 0 < gain ↔ live K u a b m s := by
      rw [he, sub_pos]; exact strictStep ha hb m s
    have nn : 0 ≤ gain := he.symm ▸ sub_nonneg.2 (monoTree ha hb m s)
    refine ⟨nn, iffG, fun hrate => ?_⟩
    have hs : a+b ≤ 1 := (add_div p (1-p) R).ge.trans <| (div_le_one hR).2 <|
      (add_sub_cancel p 1).trans_le <|
        Real.one_le_exp_iff.2 (div_nonneg (mul_nonneg hrate ht.le) hn.le)
    have hm : a*u+b/u = 1 := by
      have e : p * (u - 1/u) = R - 1/u := div_mul_cancel₀ _ hden.ne'
      rw [show a*u+b/u = (p*(u-1/u)+1/u)/R by dsimp [a,b]; ring, e, sub_add_cancel, div_self hR.ne']
    refine ⟨fun H => reach hK hu hb hs hm m s (iffG.1 H),
      fun h => iffG.trans (phase hK hu ha hb hs hm m s h), fun h => ?_⟩
    have ho : 0 < gain ↔ Odd n := by
      rw [iffG, h]; exact atm hK hu ha hb hs hm m
    refine ⟨ho, ?_⟩
    rw [← Nat.not_odd_iff_even, ← ho, not_lt]
    exact nn.ge_iff_eq'.symm
