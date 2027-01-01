import OMAStatements.S_mo_126546_c2

open OMA.S_mo_126546_c2

namespace CRRParity
variable {K u a b R : ℝ}

private theorem floorPut (K u a b : ℝ) (m : ℕ) (x : ℝ) :
    put K x ≤ tree K u a b m x := by
  cases m with
  | zero => exact le_rfl
  | succ m => rw [tree]; exact le_max_left _ _

private theorem monoTree (ha : 0 < a) (hb : 0 < b) (m : ℕ) (x : ℝ) :
    tree K u a b m x ≤ tree K u a b (m+1) x := by
  induction m generalizing x with
  | zero => exact floorPut K u a b 1 x
  | succ m ih =>
    conv_lhs => rw [tree]
    conv_rhs => rw [tree]
    exact max_le_max le_rfl (add_le_add
      (mul_le_mul_of_nonneg_left (ih _) ha.le)
      (mul_le_mul_of_nonneg_left (ih _) hb.le))

private theorem strictStep (ha : 0 < a) (hb : 0 < b) (m : ℕ) (x : ℝ) :
    tree K u a b m x < tree K u a b (m+1) x ↔ live K u a b m x := by
  induction m generalizing x with
  | zero => simp [tree, live]
  | succ m ih =>
    conv_lhs =>
      lhs; rw [tree]
    conv_lhs =>
      rhs; rw [tree]
    rw [live,
      lt_max_iff, or_iff_right (not_lt_of_ge (le_max_left _ _)), max_lt_iff, ← ih, ← ih]
    have h₁ := monoTree (K := K) (u := u) ha hb m (x*u)
    have h₂ := monoTree (K := K) (u := u) ha hb m (x/u)
    constructor
    · rintro ⟨h, h'⟩
      refine ⟨h, ?_⟩
      by_contra! hn
      rw [le_antisymm h₁ hn.1, le_antisymm h₂ hn.2] at h'
      exact lt_irrefl _ h'
    · rintro ⟨h, h' | h'⟩
      · exact ⟨h, add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h' ha)
          (mul_le_mul_of_nonneg_left h₂ hb.le)⟩
      · exact ⟨h, add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h₁ ha.le)
          (mul_lt_mul_of_pos_left h' hb)⟩

private theorem base (hK : 0 < K) (hu : 1 < u) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) (x : ℝ) :
    live K u a b 0 x ↔ strip K u b x := by
  have h : 0 < u := by linarith
  have hk : K < K*u := by nlinarith
  rw [live, strip]
  unfold put
  constructor
  · intro H
    have hx : K < x*u := by
      by_contra! hx
      have hx' : x ≤ K := by nlinarith
      rw [max_eq_left (sub_nonneg.mpr hx),
          max_eq_left (sub_nonneg.mpr ((div_le_iff₀ h).mpr (hx'.trans hk.le)))] at H
      have he : a*(K-x*u)+b*(K-x/u) = (a+b)*K-(a*u+b/u)*x := by ring
      rw [he, hm] at H
      nlinarith [le_max_left (K-x) (0:ℝ)]
    rw [max_eq_right (sub_nonpos.mpr hx.le), mul_zero, zero_add] at H
    have hy : x < K*u := by
      by_contra! hy
      rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ h).mpr hy)), mul_zero] at H
      exact (not_lt_of_ge (le_max_right _ _)) H
    rw [max_eq_left (sub_nonneg.mpr ((div_lt_iff₀ h).mpr hy).le)] at H
    exact ⟨hx, hy, (max_lt_iff.mp H).1⟩
  · rintro ⟨hx, hy, hz⟩
    have hp := sub_pos.mpr ((div_lt_iff₀ h).mpr hy)
    rw [max_eq_right (sub_nonpos.mpr hx.le), mul_zero, zero_add, max_eq_left hp.le]
    exact max_lt_iff.mpr ⟨hz, mul_pos hb hp⟩

private theorem reach (hK : 0 < K) (hu : 1 < u) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) (m : ℕ) (s : ℝ)
    (H : live K u a b m s) :
    ∃ i j : ℕ, i+j = m ∧ ∃ x : ℝ, s*u^i = x*u^j ∧ strip K u b x := by
  induction m generalizing s with
  | zero => exact ⟨0,0,rfl,s,rfl,(base hK hu hb hs hm s).mp H⟩
  | succ m ih =>
    rw [live] at H
    rcases H.2 with H|H
    · obtain ⟨i,j,e,x,f,g⟩ := ih _ H
      exact ⟨i+1,j,by omega,x,by rw [pow_succ', ← mul_assoc, f],g⟩
    · obtain ⟨i,j,e,x,f,g⟩ := ih _ H
      refine ⟨i,j+1,by omega,x,?_,g⟩
      rw [pow_succ, ← mul_assoc, ← f, mul_right_comm, div_mul_cancel₀]
      linarith

private theorem above {x : ℝ} (hK : 0 < K) (hu : 1 < u) (hx : K < x*u)
    {j : ℕ} (hj : 0 < j) : K < x*u^j := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  rw [pow_succ', ← mul_assoc]
  exact hx.trans_le (le_mul_of_one_le_right (hK.trans hx).le (one_le_pow₀ hu.le))

private theorem route (hK : 0 < K) (hu : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1)
    (m : ℕ) (s : ℝ) (h : K ≤ s) (j k : ℕ) (e : j+2*k=m)
    (x : ℝ) (f : s=x*u^j) (g : strip K u b x) : live K u a b m s := by
  induction m generalizing s j k with
  | zero =>
    have : j = 0 := by omega
    simp [this] at f
    exact (base hK hu hb hs hm s).mpr (f.symm ▸ g)
  | succ m ih =>
    have hp : 0 < u := by linarith
    have H : live K u a b m (s*u) ∨ live K u a b m (s/u) := by
      by_cases hk : 0 < k
      · left
        exact ih _ (by nlinarith) (j+1) (k-1) (by omega)
          (by rw [f, pow_succ, mul_assoc])
      · right
        have he : j = m+1 := by omega
        have hd : s/u = x*u^m := by
          rw [f, he, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne']
        by_cases hz : m = 0
        · subst m
          simp only [pow_zero, mul_one] at hd
          rw [hd]
          exact (base hK hu hb hs hm x).mpr g
        have hl : K ≤ s/u := hd.symm ▸ (above hK hu g.1 (Nat.pos_of_ne_zero hz)).le
        exact ih _ hl m 0 (by omega) hd
    rw [live]
    refine ⟨?_,H⟩
    rw [show put K s = 0 from max_eq_right (sub_nonpos.mpr h)]
    have nn (y : ℝ) : 0 ≤ tree K u a b m y :=
      (le_max_right (K-y) 0).trans (floorPut K u a b m y)
    rcases H with H|H
    · exact add_pos_of_pos_of_nonneg
        (mul_pos ha ((nn _).trans_lt ((strictStep ha hb m _).mpr H)))
        (mul_nonneg hb.le ((nn _).trans (monoTree ha hb m _)))
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg ha.le ((nn _).trans (monoTree ha hb m _)))
        (mul_pos hb ((nn _).trans_lt ((strictStep ha hb m _).mpr H)))

private theorem phase (hK : 0 < K) (hu : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1)
    (m : ℕ) (s : ℝ) (h : K ≤ s) :
    live K u a b m s ↔ ∃ j k : ℕ, j + 2*k = m ∧ ∃ x : ℝ,
        s = x*u^j ∧ strip K u b x := by
  constructor
  · intro H
    obtain ⟨i,j,e,x,f,g⟩ := reach hK hu hb hs hm m s H
    have hp : 0 < u := by linarith
    have hij : i ≤ j := by
      by_contra! hn
      have hx : x = s*u^(i-j) := by
        apply mul_right_cancel₀ (pow_pos hp j).ne'
        rw [← f, mul_assoc, ← pow_add, Nat.sub_add_cancel hn.le]
      exact (not_lt_of_ge (le_mul_of_one_le_right (hK.trans_le h).le
        (one_le_pow₀ (n := i-j-1) hu.le))) (by
          have ht := g.2.1
          rw [hx, show i-j = (i-j-1)+1 by omega, pow_succ, ← mul_assoc] at ht
          exact (lt_of_lt_of_le ((mul_lt_mul_iff_left₀ hp).mp ht) h))
    refine ⟨j-i,i,by omega,x,?_,g⟩
    apply mul_right_cancel₀ (pow_pos hp i).ne'
    rw [f, mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  · rintro ⟨j,k,e,x,f,g⟩
    exact route hK hu ha hb hs hm m s h j k e x f g

private theorem atm (hK : 0 < K) (hu : 1 < u) (ha : 0 < a) (hb : 0 < b)
    (hs : a+b ≤ 1) (hm : a*u+b/u = 1) (m : ℕ) :
    live K u a b m K ↔ Odd (m+1) := by
  rw [phase hK hu ha hb hs hm m K le_rfl]
  constructor
  · rintro ⟨j,k,e,x,f,g⟩
    have hj : j = 0 := by
      by_contra hn
      exact (above hK hu g.1 (Nat.pos_of_ne_zero hn)).ne f
    exact ⟨k,by omega⟩
  · rintro ⟨k,hk⟩
    have h : K < K*u := by nlinarith
    have hp : 0 < u := by linarith
    refine ⟨0,k,by omega,K,by simp,h,h,?_⟩
    rw [sub_self]
    exact mul_pos hb (sub_pos.mpr ((div_lt_iff₀ hp).mpr h))

noncomputable section

private def step (u : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (1/(1+u))*f (x*u) + (u/(1+u))*f (x/u)

private def iter (K u : ℝ) : ℕ → ℝ → ℝ
  | 0 => put K
  | m+1 => step u (iter K u m)

private theorem one (hK : 0 < K) (hu : 1 < u) {x : ℝ} (hx : 0 < x) :
    step u (put K) x = max (put K x) ((K*u-x)/(1+u)) := by
  have h : 0 < u := by linarith
  have d : 0 < 1+u := by linarith
  have h1 : x < x*u := by nlinarith
  have h2 : K < K*u := by nlinarith
  unfold step put
  by_cases hl : x*u ≤ K
  · rw [max_eq_left (sub_nonneg.mpr hl),
        max_eq_left (sub_nonneg.mpr ((div_le_iff₀ h).mpr (by linarith))),
        max_eq_left (sub_nonneg.mpr (h1.le.trans hl)),
        max_eq_left ((div_le_iff₀ d).mpr (by linarith))]
    field_simp
    ring
  rw [max_eq_right (sub_nonpos.mpr (le_of_not_ge hl)), mul_zero, zero_add]
  by_cases hr : K*u ≤ x
  · rw [max_eq_right (sub_nonpos.mpr ((le_div_iff₀ h).mpr hr)), mul_zero,
        max_eq_right (sub_nonpos.mpr (h2.le.trans hr)), max_eq_left
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) d.le)]
  rw [max_eq_left (sub_nonneg.mpr ((div_le_iff₀ h).mpr (le_of_not_ge hr))),
      max_eq_right (max_le ((le_div_iff₀ d).mpr (by linarith))
        (div_nonneg (by linarith) d.le))]
  field_simp

private theorem swap (u v : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    step u (step v f) x = step v (step u f) x := by
  unfold step
  simp only [div_eq_mul_inv]
  ring_nf

private theorem cmp (hu : 1 < u) {f g : ℝ → ℝ} {x : ℝ}
    (h : f (x*u) ≤ g (x*u)) (i : f (x/u) ≤ g (x/u)) :
    step u f x ≤ step u g x :=
  by
    have : 0 < u := by linarith
    unfold step
    exact add_le_add (mul_le_mul_of_nonneg_left h (by positivity))
      (mul_le_mul_of_nonneg_left i (by positivity))

private theorem inc (hK : 0 < K) (hu : 1 < u) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iter K u m x ≤ iter K u (m+1) x := by
  have h : 0 < u := by linarith
  induction m generalizing x with
  | zero => rw [iter, iter, iter, one hK hu hx]; exact le_max_left _ _
  | succ m ih => exact cmp hu (ih (mul_pos hx h)) (ih (div_pos hx h))

private theorem eqIter (hK : 0 < K) (hu : 1 < u) (m : ℕ) {x : ℝ} (hx : 0 < x) :
    tree K u (1/(1+u)) (u/(1+u)) m x = iter K u m x := by
  have h : 0 < u := by linarith
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [tree, ih (mul_pos hx h), ih (div_pos hx h)]
    change max (put K x) (iter K u (m+1) x) = _
    rw [max_eq_right]
    exact (floorPut K u (1/(1+u)) (u/(1+u)) m x).trans
      ((ih hx).le.trans (inc hK hu m hx))

variable {v : ℝ}

private theorem replaceOne (hK : 0 < K) (hv : 1 < v) (hvu : v < u)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    step v (iter K u m) x ≤ iter K u (m+1) x := by
  have hu := hv.trans hvu
  have h : 0 < u := by linarith
  induction m generalizing x with
  | zero =>
    change step v (put K) x ≤ step u (put K) x
    rw [one hK hv hx, one hK hu hx]
    apply max_le_max le_rfl
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  | succ m ih =>
    change step v (step u (iter K u m)) x ≤ _
    rw [swap]
    exact cmp hu (ih (mul_pos hx h)) (ih (div_pos hx h))

private theorem wider (hK : 0 < K) (hv : 1 < v) (hvu : v < u)
    (m : ℕ) {x : ℝ} (hx : 0 < x) :
    iter K v m x ≤ iter K u m x := by
  have h : 0 < v := by linarith
  induction m generalizing x with
  | zero => exact le_rfl
  | succ m ih =>
    exact (cmp hv (ih (mul_pos hx h)) (ih (div_pos hx h))).trans
      (replaceOne hK hv hvu m hx)

private theorem strictWider (hK : 0 < K) (hv : 1 < v) (hvu : v < u)
    (k : ℕ) : iter K v (2*k+1) K < iter K u (2*k+1) K := by
  have hu := hv.trans hvu
  have h : 0 < v := by linarith
  have ha : 0 < 1/(1+v) := by positivity
  have hb : 0 < v/(1+v) := by positivity
  induction k with
  | zero =>
    change step v (put K) K < step u (put K) K
    rw [one hK hv hK, one hK hu hK]
    apply lt_of_lt_of_le _ (le_max_right _ _)
    rw [max_lt_iff, put, sub_self, max_self]
    constructor
    · exact div_pos (by nlinarith) (by linarith)
    · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  | succ k ih =>
    let m := 2*k+1
    have H : iter K v (m+1) (K*v) < iter K u (m+1) (K*v) := by
      apply lt_of_lt_of_le _ (replaceOne hK hv hvu m (mul_pos hK h))
      unfold step
      rw [iter, step, mul_div_cancel_right₀ _ h.ne']
      exact add_lt_add_of_le_of_lt
        (mul_le_mul_of_nonneg_left (wider hK hv hvu m (by positivity)) ha.le)
        (mul_lt_mul_of_pos_left ih hb)
    change iter K v (m+2) K < iter K u (m+2) K
    apply lt_of_lt_of_le _ (replaceOne hK hv hvu (m+1) hK)
    rw [iter, step, step]
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left H ha)
      (mul_le_mul_of_nonneg_left (wider hK hv hvu (m+1) (by positivity)) hb.le)

private theorem contTree (K u : ℝ) {A B X : ℝ × ℝ → ℝ}
    (ha : Continuous A) (hb : Continuous B) (hx : Continuous X) (m : ℕ) :
    Continuous (fun z => tree K u (A z) (B z) m (X z)) := by
  induction m generalizing X with
  | zero => simp only [tree, put]; fun_prop
  | succ m ih =>
    simp only [tree, put]
    exact Continuous.max (by fun_prop)
      ((ha.mul (ih (X := fun z => X z * u) (by fun_prop))).add
       (hb.mul (ih (X := fun z => X z / u) (by fun_prop))))

private theorem contPrice (K σ t : ℝ) (n : ℕ) :
    Continuous (fun z : ℝ × ℝ => price K σ z.1 t n n z.2) := by
  let u := up σ t n
  let R := fun z : ℝ × ℝ => growth z.1 t n
  have hr : Continuous R := by unfold R growth; fun_prop
  have hp : Continuous (fun z => prob u (R z)) := by unfold prob; fun_prop
  have hn (z) : R z ≠ 0 := (Real.exp_pos _).ne'
  exact contTree K u (hp.div hr hn) ((continuous_const.sub hp).div hr hn) continuous_snd n

private theorem zeroPrice (hK : 0 < K) {σ t : ℝ} {n : ℕ} (hu : 1 < up σ t n)
    (m : ℕ) : price K σ 0 t n m K = iter K (up σ t n) m K := by
  let u := up σ t n
  have h : 1 < u := hu
  have hp : 0 < u := by linarith
  have hd : 0 < u - 1/u := sub_pos.mpr
    (lt_trans ((div_lt_one hp).mpr h) h)
  have he : prob u 1 = 1/(1+u) := by
    unfold prob
    rw [div_eq_div_iff hd.ne' (by positivity)]
    field_simp
    ring
  have hq : 1-1/(1+u) = u/(1+u) := by field_simp; ring
  have gr : growth 0 t n = 1 := by simp [growth]
  unfold price
  dsimp only
  rw [gr, he, hq, div_one, div_one]
  exact eqIter hK hu m hK

private theorem flat (hK : 0 < K) (hu : 1 < u) {m : ℕ} (ho : Odd m) :
    iter K u (m+1) K = iter K u m K := by
  have h : 0 < u := by linarith
  have ha : 0 < 1/(1+u) := by positivity
  have hb : 0 < u/(1+u) := by positivity
  have hs : 1/(1+u) + u/(1+u) ≤ 1 := by rw [← add_div, div_self (by positivity)]
  have hm : 1/(1+u)*u + u/(1+u)/u = 1 := by field_simp; ring
  rw [← eqIter hK hu _ hK, ← eqIter hK hu m hK]
  apply le_antisymm _ (monoTree ha hb m K)
  rw [← not_lt, strictStep ha hb, atm hK hu ha hb hs hm, Nat.not_odd_iff_even]
  obtain ⟨k,e⟩ := ho
  exact ⟨k+1,by omega⟩

open Filter Topology

private theorem nearby (hK : 0 < K) {σ t : ℝ} (hσ : 0 < σ) (ht : 0 < t)
    (m : ℕ) (ho : Odd m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (ρ y : ℝ), |ρ| < ε → |y-K| < ε →
      0 < y ∧ growth ρ t m ∈ Set.Ioo (1/up σ t m) (up σ t m) ∧
      growth ρ t (m+1) ∈ Set.Ioo (1/up σ t (m+1)) (up σ t (m+1)) ∧
      price K σ ρ t (m+1) (m+1) y < price K σ ρ t m m y := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast ho.pos
  have hn : 0 < ((m+1 : ℕ) : ℝ) := by positivity
  have hv : 1 < up σ t (m+1) := Real.one_lt_exp_iff.mpr
    (mul_pos hσ (Real.sqrt_pos.2 (div_pos ht hn)))
  have hvu : up σ t (m+1) < up σ t m := by
    apply Real.exp_lt_exp.mpr
    apply mul_lt_mul_of_pos_left _ hσ
    apply Real.sqrt_lt_sqrt (div_pos ht hn).le
    exact div_lt_div_of_pos_left ht hm (by push_cast; linarith)
  have hu := hv.trans hvu
  let z : ℝ × ℝ := (0,K)
  have h₀ : price K σ z.1 t (m+1) (m+1) z.2 < price K σ z.1 t m m z.2 := by
    dsimp [z]
    rw [zeroPrice hK hv, zeroPrice hK hu, flat hK hv ho]
    obtain ⟨k,e⟩ := ho
    subst m; exact strictWider hK hv hvu k
  have hi (l : ℕ) (hl : 1 < up σ t l) :
      ∀ᶠ w : ℝ × ℝ in 𝓝 z, growth w.1 t l ∈ Set.Ioo (1/up σ t l) (up σ t l) := by
    have hc : Continuous (fun w : ℝ × ℝ => growth w.1 t l) := by unfold growth; fun_prop
    apply hc.continuousAt.eventually
    apply Ioo_mem_nhds
    · simp only [z, growth, zero_mul, zero_div, Real.exp_zero]
      exact (div_lt_one (by linarith : 0 < up σ t l)).mpr hl
    · simpa [z,growth] using hl
  have hy : ∀ᶠ w : ℝ × ℝ in 𝓝 z, 0 < w.2 :=
    continuous_snd.continuousAt.eventually (Ioi_mem_nhds hK)
  have hc := (contPrice K σ t (m+1)).continuousAt.eventually_lt
    (contPrice K σ t m).continuousAt h₀
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp
    (hy.and ((hi m hu).and ((hi (m+1) hv).and hc)))
  refine ⟨ε,hε,fun ρ y hρ hY => H (y := (ρ,y)) ?_⟩
  simpa [z, Prod.dist_eq, Real.dist_eq] using (show max |ρ| |y-K| < ε from max_lt hρ hY)

end
end CRRParity
open CRRParity

theorem OMA.solution : type_of% @OMA.S_mo_126546_c2.main := by
  intro K s σ r t m hK _hS hσ ht n u R p V gain
  refine ⟨nearby hK hσ ht m, ?_⟩
  intro hd hr
  have hn : 0 < (n : ℝ) := by
    dsimp [n]
    positivity
  have hu : 1 < u := Real.one_lt_exp_iff.mpr
    (mul_pos hσ (Real.sqrt_pos.2 (div_pos ht hn)))
  have hU : 0 < u := by linarith
  have hR : 0 < R := Real.exp_pos _
  have hden := sub_pos.mpr (hd.trans hr)
  have hp : 0 < p := div_pos (sub_pos.mpr hd) hden
  have hq : p < 1 := (div_lt_one hden).mpr (by linarith)
  let a := p/R
  let b := (1-p)/R
  have ha : 0 < a := div_pos hp hR
  have hb : 0 < b := div_pos (sub_pos.mpr hq) hR
  have he : gain = tree K u a b (m+1) s - tree K u a b m s := by
    change (V n n s - V m m s) - (V n m s - V m m s) = V n n s - V n m s
    ring
  have nn : 0 ≤ gain := he.symm ▸ sub_nonneg.mpr (monoTree ha hb m s)
  have iffG : 0 < gain ↔ live K u a b m s := by
    rw [he, sub_pos, strictStep ha hb]
  refine ⟨nn, iffG, ?_⟩
  intro hrate
  have h1 : 1 ≤ R := Real.one_le_exp_iff.mpr
    (div_nonneg (mul_nonneg hrate ht.le) hn.le)
  have hs : a+b ≤ 1 := by
    dsimp [a,b]
    rw [← add_div, div_le_iff₀ hR]
    linarith
  have hm : a*u+b/u = 1 := by
    have hpr : p * (u - 1/u) = R - 1/u := div_mul_cancel₀ _ hden.ne'
    calc
      _ = (p * (u - 1/u) + 1/u) / R := by dsimp [a,b]; ring
      _ = 1 := by rw [hpr, sub_add_cancel, div_self hR.ne']
  refine ⟨fun H => reach hK hu hb hs hm m s (iffG.mp H),
    fun h => iffG.trans (phase hK hu ha hb hs hm m s h), ?_⟩
  intro h
  have ho : 0 < gain ↔ Odd n := by
    rw [iffG, h]
    exact atm hK hu ha hb hs hm m
  refine ⟨ho, ?_⟩
  rw [← Nat.not_odd_iff_even, ← ho]
  exact ⟨fun e => by rw [e]; exact lt_irrefl _, fun H => le_antisymm (le_of_not_gt H) nn⟩
