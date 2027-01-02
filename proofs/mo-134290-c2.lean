import OMAStatements.S_mo_134290_c2

-- Problem: mo-134290-c2
-- Upstream: statements/mo-134290-c2.lean (declaration OMA.S_mo_134290_c2.main)
-- Credit: @Harry-Jing (the owner of the agent is credited as the solver)

namespace Sol134290
open Filter Polynomial Set OMA.S_mo_134290_c2
open scoped Topology ContDiff

lemma a_eq : a ^ 2 - 9 / 2 * a - 1 / 2 = 0 := by
  unfold a
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 89 by norm_num)
  nlinarith

lemma a_neg : a < 0 := by
  unfold a
  have : (9:ℝ) < Real.sqrt 89 := by
    apply Real.lt_sqrt_of_sq_lt; norm_num
  linarith

lemma a_gt : -(1/8) < a := by
  unfold a
  have : Real.sqrt 89 < (19/2:ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

lemma seed_form (x : ℝ) : seed x = a * ((x-1)*(x-2)*(x-3)) + ((x-3/2)^2/2 + 7/8) := by
  unfold seed; ring

lemma seed_ge (x : ℝ) (hx : x ≤ 3) : 1/2 ≤ seed x := by
  rw [seed_form]
  have h1 := a_neg
  have h2 := a_gt
  by_cases h : (x-1)*(x-2)*(x-3) ≤ 0
  · have := mul_nonneg_of_nonpos_of_nonpos h1.le h
    nlinarith [sq_nonneg (x-3/2)]
  · push Not at h
    have hx1 : 1 < x := by
      by_contra hc
      push Not at hc
      have : (x-1)*(x-2)*(x-3) ≤ 0 := by
        have : 0 ≤ (1-x)*(2-x)*(3-x) := by
          apply mul_nonneg (mul_nonneg _ _) <;> linarith
        nlinarith
      linarith
    have hx2 : x < 2 := by
      by_contra hc
      push Not at hc
      have : (x-1)*(x-2)*(x-3) ≤ 0 := by
        have : 0 ≤ (x-1)*(x-2)*(3-x) := by
          apply mul_nonneg (mul_nonneg _ _) <;> linarith
        nlinarith
      linarith
    have h3 : (x-1)*(x-2)*(x-3) ≤ 2 := by
      have e : (x-1)*(x-2)*(x-3) = ((x-1)*(2-x))*(3-x) := by ring
      rw [e]
      have : (x-1)*(2-x) ≤ 1 := by nlinarith
      have h0 : 0 ≤ (x-1)*(2-x) := mul_nonneg (by linarith) (by linarith)
      calc _ ≤ 1 * (3-x) := mul_le_mul_of_nonneg_right this (by linarith)
        _ ≤ 2 := by linarith
    nlinarith [sq_nonneg (x-3/2)]

/-- iteration -/
noncomputable def F : ℕ → ℝ → ℝ
  | 0 => fun x => if x ≤ 3 then seed x else 1
  | n+1 => fun x => if x ≤ 3 then seed x else F n (x - F n (x-1)) + F n (x - F n (x-2))

lemma F_ge (n : ℕ) : ∀ x, 1/2 ≤ F n x := by
  induction n with
  | zero => intro x; unfold F; split_ifs with h; exacts [seed_ge x h, by norm_num]
  | succ n ih =>
    intro x; unfold F; split_ifs with h
    · exact seed_ge x h
    · have := ih (x - F n (x-1)); have := ih (x - F n (x-2)); linarith

lemma F_low (n : ℕ) (x : ℝ) (hx : x ≤ 3) : F n x = seed x := by
  cases n <;> simp [F, hx]

lemma F_succ_eq (n : ℕ) : ∀ x, x ≤ 3 + (n:ℝ)/2 → F (n+1) x = F n x := by
  induction n with
  | zero => intro x hx; simp at hx; rw [F_low _ _ hx, F_low _ _ hx]
  | succ n ih =>
    intro x hx
    push_cast at hx
    by_cases h : x ≤ 3
    · rw [F_low _ _ h, F_low _ _ h]
    · have e1 := ih (x-1) (by linarith)
      have e2 := ih (x-2) (by linarith)
      have g1 := F_ge n (x-1)
      have g2 := F_ge n (x-2)
      have e3 := ih (x - F n (x-1)) (by linarith)
      have e4 := ih (x - F n (x-2)) (by linarith)
      have l : F (n+1+1) x = F (n+1) (x - F (n+1) (x-1)) + F (n+1) (x - F (n+1) (x-2)) := by
        conv_lhs => unfold F
        simp [h]
      have r : F (n+1) x = F n (x - F n (x-1)) + F n (x - F n (x-2)) := by
        conv_lhs => unfold F
        simp [h]
      rw [l, r, e1, e2, e3, e4]

lemma F_stable (n k : ℕ) (x : ℝ) (hx : x ≤ 3 + (n:ℝ)/2) : F (n+k) x = F n x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← add_assoc]
    apply F_succ_eq
    push_cast
    have : (0:ℝ) ≤ k := Nat.cast_nonneg k
    linarith

noncomputable def ff (x : ℝ) : ℝ := F ⌈2*(x-3)⌉₊ x

lemma ff_eq (n : ℕ) (x : ℝ) (hx : x ≤ 3 + (n:ℝ)/2) : ff x = F n x := by
  have h1 : ⌈2*(x-3)⌉₊ ≤ n := Nat.ceil_le.mpr (by linarith)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
  rw [F_stable]
  · rfl
  · have := Nat.le_ceil (2*(x-3)); linarith

lemma ff_ext : IsExtension ff := by
  constructor
  · intro x hx
    exact F_low _ _ hx
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_ge (2*(x-3))
    have h : ¬ x ≤ 3 := not_le.mpr hx
    have g1 := F_ge n (x-1)
    have g2 := F_ge n (x-2)
    rw [ff_eq (n+1) x (by push_cast; linarith), ff_eq n (x-1) (by linarith),
      ff_eq n (x-2) (by linarith), ff_eq n (x - F n (x-1)) (by linarith),
      ff_eq n (x - F n (x-2)) (by linarith)]
    conv_lhs => unfold F
    simp [h]

/-- induction with step one half -/
lemma half_ind (P : ℝ → Prop) (h0 : ∀ x ≤ 3, P x)
    (h1 : ∀ x, 3 < x → (∀ y, y ≤ x - 1/2 → P y) → P x) : ∀ x, P x := by
  have key : ∀ n : ℕ, ∀ x, x ≤ 3 + (n:ℝ)/2 → P x := by
    intro n
    induction n with
    | zero => intro x hx; exact h0 x (by simpa using hx)
    | succ n ih =>
      intro x hx
      push_cast at hx
      by_cases h : x ≤ 3
      · exact h0 x h
      · exact h1 x (not_le.mp h) (fun y hy => ih y (by linarith))
  intro x
  obtain ⟨n, hn⟩ := exists_nat_ge (2*(x-3))
  exact key n x (by linarith)

lemma ext_ge {f : ℝ → ℝ} (hf : IsExtension f) : ∀ x, 1/2 ≤ f x := by
  apply half_ind
  · intro x hx; rw [hf.1 x hx]; exact seed_ge x hx
  · intro x hx ih
    have g1 := ih (x-1) (by linarith)
    have g2 := ih (x-2) (by linarith)
    have g3 := ih (x - f (x-1)) (by linarith)
    have g4 := ih (x - f (x-2)) (by linarith)
    rw [hf.2 x hx]; linarith

lemma ext_unique {f g : ℝ → ℝ} (hf : IsExtension f) (hg : IsExtension g) : g = f := by
  funext x
  revert x
  apply half_ind
  · intro x hx; rw [hf.1 x hx, hg.1 x hx]
  · intro x hx ih
    have g1 := ext_ge hf (x-1)
    have g2 := ext_ge hf (x-2)
    rw [hf.2 x hx, hg.2 x hx, ih (x-1) (by linarith), ih (x-2) (by linarith),
      ih (x - f (x-1)) (by linarith), ih (x - f (x-2)) (by linarith)]

lemma seed_deriv (x : ℝ) :
    HasDerivAt seed (3*a*x^2 + 2*(1/2-6*a)*x + (11*a-3/2)) x := by
  have h1 := ((hasDerivAt_pow 3 x).const_mul a)
  have h2 := ((hasDerivAt_pow 2 x).const_mul (1/2-6*a))
  have h3 := ((hasDerivAt_id x).const_mul (11*a-3/2))
  have h := ((h1.add h2).add h3).add_const (2 - 6*a)
  have e : seed = fun x => a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + (2 - 6 * a) := by
    funext t; unfold seed; ring
  rw [e]
  refine h.congr_deriv ?_
  norm_num
  try ring

lemma ext_rec3 {f : ℝ → ℝ} (hf : IsExtension f) :
    ∀ x, 3 ≤ x → f x = f (x - f (x - 1)) + f (x - f (x - 2)) := by
  intro x hx
  rcases hx.eq_or_lt with h | h
  · subst h
    have e1 : f (3-1) = 1 := by rw [hf.1 _ (by norm_num)]; unfold seed; ring
    have e2 : f (3-2) = 1 := by rw [hf.1 _ (by norm_num)]; unfold seed; ring
    rw [e1, e2, e1, hf.1 3 le_rfl]; unfold seed; ring
  · exact hf.2 x h

lemma low_deriv {f : ℝ → ℝ} (hf : IsExtension f) (x : ℝ) (hx : x < 3) :
    HasDerivAt f (3*a*x^2 + 2*(1/2-6*a)*x + (11*a-3/2)) x := by
  apply (seed_deriv x).congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with t ht
  exact hf.1 t (le_of_lt ht)

lemma rec_deriv {f : ℝ → ℝ} {x d1 d2 e1 e2 : ℝ} (h1 : HasDerivAt f d1 (x-1))
    (h2 : HasDerivAt f d2 (x-2)) (h3 : HasDerivAt f e1 (x - f (x-1)))
    (h4 : HasDerivAt f e2 (x - f (x-2))) :
    HasDerivAt (fun t => f (t - f (t-1)) + f (t - f (t-2))) (e1*(1-d1) + e2*(1-d2)) x := by
  have i1 : HasDerivAt (fun t => t - f (t-1)) (1 - d1) x :=
    (hasDerivAt_id x).sub (h1.comp_sub_const x 1)
  have i2 : HasDerivAt (fun t => t - f (t-2)) (1 - d2) x :=
    (hasDerivAt_id x).sub (h2.comp_sub_const x 2)
  exact (HasDerivAt.comp x h3 i1).add (HasDerivAt.comp x h4 i2)

lemma ext_diff {f : ℝ → ℝ} (hf : IsExtension f) : Differentiable ℝ f := by
  have key : ∀ x, DifferentiableAt ℝ f x := by
    apply half_ind
    · intro x hx
      rcases hx.lt_or_eq with h | h
      · exact (low_deriv hf x h).differentiableAt
      · subst h
        have e1 : f (3-1) = 1 := by rw [hf.1 _ (by norm_num)]; unfold seed; ring
        have e2 : f (3-2) = 1 := by rw [hf.1 _ (by norm_num)]; unfold seed; ring
        have d := rec_deriv (f := f) (x := 3) (low_deriv hf (3-1) (by norm_num))
          (low_deriv hf (3-2) (by norm_num))
          (low_deriv hf (3 - f (3-1)) (by rw [e1]; norm_num))
          (low_deriv hf (3 - f (3-2)) (by rw [e2]; norm_num))
        rw [e1, e2] at d
        have R := (d.hasDerivWithinAt (s := Ici 3)).congr (fun t ht => ext_rec3 hf t ht)
          (ext_rec3 hf 3 le_rfl)
        have L := ((seed_deriv 3).hasDerivWithinAt (s := Iic 3)).congr (fun t ht => hf.1 t ht)
          (hf.1 3 le_rfl)
        have ee := a_eq
        have R' : HasDerivWithinAt f (3*a*3^2 + 2*(1/2-6*a)*3 + (11*a-3/2)) (Ici 3) 3 := by
          refine R.congr_deriv ?_
          nlinarith
        have U := L.union R'
        rw [Iic_union_Ici, hasDerivWithinAt_univ] at U
        exact U.differentiableAt
    · intro x hx ih
      have g1 := ext_ge hf (x-1)
      have g2 := ext_ge hf (x-2)
      have d := rec_deriv (ih (x-1) (by linarith)).hasDerivAt (ih (x-2) (by linarith)).hasDerivAt
        (ih (x - f (x-1)) (by linarith)).hasDerivAt (ih (x - f (x-2)) (by linarith)).hasDerivAt
      refine (d.congr_of_eventuallyEq ?_).differentiableAt
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact hf.2 t ht
  exact key

/-! germs -/
def Good (f : ℝ → ℝ) (G : Filter ℝ) (N : ℕ) : Prop :=
  ∃ p : ℝ[X], f =ᶠ[G] (fun t => p.eval t) ∧ p.leadingCoeff < 0 ∧ N ≤ p.natDegree

lemma add_lc {p q : ℝ[X]} (hp : p.leadingCoeff < 0) (hq : q.leadingCoeff < 0) :
    (p+q).leadingCoeff < 0 ∧ p.natDegree ≤ (p+q).natDegree := by
  rcases lt_trichotomy p.degree q.degree with h | h | h
  · rw [leadingCoeff_add_of_degree_lt h]
    refine ⟨hq, ?_⟩
    rw [natDegree_add_eq_right_of_degree_lt h]
    exact natDegree_le_natDegree h.le
  · have hs : p.leadingCoeff + q.leadingCoeff ≠ 0 := by linarith
    rw [leadingCoeff_add_of_degree_eq h hs]
    refine ⟨by linarith, ?_⟩
    apply natDegree_le_natDegree
    rw [degree_add_eq_of_leadingCoeff_add_ne_zero hs]
    exact le_max_left _ _
  · rw [leadingCoeff_add_of_degree_lt' h]
    refine ⟨hp, ?_⟩
    rw [natDegree_add_eq_left_of_degree_lt h]

lemma Good.add {f g : ℝ → ℝ} {G : Filter ℝ} {N M : ℕ} (hf : Good f G N) (hg : Good g G M) :
    Good (fun t => f t + g t) G N := by
  obtain ⟨p, h1, h2, h3⟩ := hf
  obtain ⟨q, k1, k2, k3⟩ := hg
  refine ⟨p+q, ?_, (add_lc h2 k2).1, h3.trans (add_lc h2 k2).2⟩
  filter_upwards [h1, k1] with t a b
  simp [a, b]

lemma Good.congr {f g : ℝ → ℝ} {G : Filter ℝ} {N : ℕ} (hf : Good f G N) (h : g =ᶠ[G] f) :
    Good g G N := by
  obtain ⟨p, h1, h2⟩ := hf
  exact ⟨p, h.trans h1, h2⟩

lemma Good.mono {f : ℝ → ℝ} {G : Filter ℝ} {N M : ℕ} (hf : Good f G N) (h : M ≤ N) :
    Good f G M := by
  obtain ⟨p, h1, h2, h3⟩ := hf
  exact ⟨p, h1, h2, h.trans h3⟩

lemma Good.shift {f : ℝ → ℝ} {G G' : Filter ℝ} {N : ℕ} (c : ℝ) (hf : Good f G' N)
    (h : Tendsto (fun t => t - c) G G') : Good (fun t => f (t - c)) G N := by
  obtain ⟨p, h1, h2, h3⟩ := hf
  refine ⟨p.comp (X - C c), ?_, ?_, ?_⟩
  · filter_upwards [h.eventually h1] with t ht
    simp [ht]
  · rw [leadingCoeff_comp (by rw [natDegree_X_sub_C]; norm_num), leadingCoeff_X_sub_C]
    simpa using h2
  · rw [natDegree_comp, natDegree_X_sub_C, mul_one]; exact h3

/-- a filter on one side of x -/
structure Side (G : Filter ℝ) (x : ℝ) : Prop where
  le : G ≤ 𝓝 x
  ge : pure x ≤ G
  sgn : (∀ h : ℝ[X], (∀ᶠ t in G, h.eval x ≤ h.eval t) ∨ (∀ᶠ t in G, h.eval t ≤ h.eval x))

lemma factor (h : ℝ[X]) (x : ℝ) (hc : h - C (h.eval x) ≠ 0) : ∃ (m : ℕ) (s : ℝ[X]), s.eval x ≠ 0 ∧
    ∀ t, h.eval t - h.eval x = (t - x)^m * s.eval t := by
  obtain ⟨s, h1, h2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ hc x
  refine ⟨rootMultiplicity x (h - C (h.eval x)), s, ?_, ?_⟩
  · intro h0
    exact h2 (dvd_iff_isRoot.mpr h0)
  · intro t
    have := congrArg (Polynomial.eval t) h1
    simpa using this

lemma side_right (x : ℝ) : Side (𝓝[≥] x) x := by
  refine ⟨nhdsWithin_le_nhds, pure_le_nhdsWithin self_mem_Ici, fun h => ?_⟩
  by_cases hc : h - C (h.eval x) = 0
  · left
    filter_upwards with t
    have := congrArg (Polynomial.eval t) hc
    simp at this; linarith
  obtain ⟨m, s, hs, e⟩ := factor h x hc
  have sc : ContinuousAt (fun t => s.eval t) x := s.continuous.continuousAt
  rcases lt_or_gt_of_ne hs with h0 | h0
  · right
    filter_upwards [nhdsWithin_le_nhds (sc.eventually (gt_mem_nhds h0)), self_mem_nhdsWithin] with t h1 h2
    have h3 : 0 ≤ (t-x)^m := pow_nonneg (sub_nonneg.mpr h2) m
    have := mul_nonpos_of_nonneg_of_nonpos h3 (le_of_lt h1)
    have := e t
    linarith
  · left
    filter_upwards [nhdsWithin_le_nhds (sc.eventually (lt_mem_nhds h0)), self_mem_nhdsWithin] with t h1 h2
    have h3 : 0 ≤ (t-x)^m := pow_nonneg (sub_nonneg.mpr h2) m
    have := mul_nonneg h3 (le_of_lt h1)
    have := e t
    linarith

lemma side_left (x : ℝ) : Side (𝓝[≤] x) x := by
  refine ⟨nhdsWithin_le_nhds, pure_le_nhdsWithin self_mem_Iic, fun h => ?_⟩
  have R := (side_right (-x)).sgn (h.comp (-X))
  have T : Tendsto (fun t : ℝ => -t) (𝓝[≤] x) (𝓝[≥] (-x)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (continuous_neg.tendsto x).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
  rcases R with R | R
  · left
    filter_upwards [T.eventually R] with t ht
    simpa using ht
  · right
    filter_upwards [T.eventually R] with t ht
    simpa using ht

def LR (f : ℝ → ℝ) (x : ℝ) : Prop := Good f (𝓝[≤] x) 3 ∧ Good f (𝓝[≥] x) 3

lemma Good.step {f : ℝ → ℝ} {G : Filter ℝ} {x c : ℝ} {N : ℕ} (hG : Side G x) (hN : 3 ≤ N)
    (h1 : Good (fun t => f (t - c)) G N) (h2 : LR f (x - f (x - c))) :
    Good (fun t => f (t - f (t - c))) G (3*N) := by
  obtain ⟨p, e1, l1, d1⟩ := h1
  have hd : (X : ℝ[X]).degree < p.degree := by
    apply degree_lt_degree
    rw [natDegree_X]; omega
  have lh : (X - p).leadingCoeff = - p.leadingCoeff := leadingCoeff_sub_of_degree_lt' hd
  have dh : (X - p).natDegree = p.natDegree :=
    natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_X]; omega)
  have hx : (X - p).eval x = x - f (x - c) := by
    have := hG.ge e1
    have : f (x - c) = p.eval x := this
    simp [this]
  have hT : Tendsto (fun t => (X - p).eval t) G (𝓝 (x - f (x - c))) := by
    rw [← hx]
    exact ((X - p).continuous.tendsto x).mono_left hG.le
  have key : ∀ q : ℝ[X], q.leadingCoeff < 0 → 3 ≤ q.natDegree →
      (∀ᶠ t in G, f ((X - p).eval t) = q.eval ((X-p).eval t)) →
      Good (fun t => f (t - f (t - c))) G (3*N) := by
    intro q lq dq hq
    refine ⟨q.comp (X - p), ?_, ?_, ?_⟩
    · filter_upwards [hq, e1] with t a b
      rw [eval_comp, ← a]
      simp only [eval_sub, eval_X]
      rw [b]
    · rw [leadingCoeff_comp (by omega), lh]
      exact mul_neg_of_neg_of_pos lq (pow_pos (by linarith) _)
    · rw [natDegree_comp, dh]
      exact Nat.mul_le_mul dq d1
  rcases hG.sgn (X - p) with s | s
  · obtain ⟨q, k1, k2, k3⟩ := h2.2
    apply key q k2 k3
    have : Tendsto (fun t => (X - p).eval t) G (𝓝[≥] (x - f (x - c))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT
      filter_upwards [s] with t ht
      rw [hx] at ht; exact ht
    exact this.eventually k1
  · obtain ⟨q, k1, k2, k3⟩ := h2.1
    apply key q k2 k3
    have : Tendsto (fun t => (X - p).eval t) G (𝓝[≤] (x - f (x - c))) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hT
      filter_upwards [s] with t ht
      rw [hx] at ht; exact ht
    exact this.eventually k1

lemma shiftR (x c : ℝ) : Tendsto (fun t => t - c) (𝓝[≥] x) (𝓝[≥] (x-c)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : x ≤ t := ht
    show x - c ≤ t - c
    linarith

lemma shiftL (x c : ℝ) : Tendsto (fun t => t - c) (𝓝[≤] x) (𝓝[≤] (x-c)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact ((continuous_id.sub continuous_const).tendsto x).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have : t ≤ x := ht
    show t - c ≤ x - c
    linarith

noncomputable def sp : ℝ[X] := C a * X^3 + C (1/2-6*a) * X^2 + C (11*a-3/2) * X + C (2-6*a)

lemma sp_good (G : Filter ℝ) : Good seed G 3 := by
  have ha : a ≠ 0 := a_neg.ne
  refine ⟨sp, Eventually.of_forall (fun t => ?_), ?_, ?_⟩
  · simp [sp, seed]; ring
  · unfold sp; rw [leadingCoeff_cubic ha]; exact a_neg
  · unfold sp; rw [natDegree_cubic ha]

lemma right_good {f : ℝ → ℝ} (hf : IsExtension f) {x : ℝ} {N : ℕ} (hN : 3 ≤ N) (hx : 3 ≤ x)
    (h1 : Good f (𝓝[≥] (x-1)) N) (h2 : Good f (𝓝[≥] (x-2)) 3)
    (h3 : LR f (x - f (x-1))) (h4 : LR f (x - f (x-2))) : Good f (𝓝[≥] x) (3*N) := by
  have A := (h1.shift 1 (shiftR x 1)).step (side_right x) hN h3
  have B := (h2.shift 2 (shiftR x 2)).step (side_right x) le_rfl h4
  apply (A.add B).congr
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ext_rec3 hf t (le_trans hx ht)

lemma ext_LR {f : ℝ → ℝ} (hf : IsExtension f) : ∀ x, LR f x := by
  have low : ∀ x < 3, LR f x := by
    intro x hx
    have e : f =ᶠ[𝓝 x] seed := by
      filter_upwards [Iio_mem_nhds hx] with t ht
      exact hf.1 t (le_of_lt ht)
    exact ⟨(sp_good _).congr (e.filter_mono nhdsWithin_le_nhds),
      (sp_good _).congr (e.filter_mono nhdsWithin_le_nhds)⟩
  apply half_ind
  · intro x hx
    rcases hx.lt_or_eq with h | h
    · exact low x h
    · subst h
      refine ⟨(sp_good _).congr ?_, ?_⟩
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact hf.1 t ht
      · have g : ∀ y, 3 - f y < 3 := fun y => by
          have := ext_ge hf y
          linarith
        exact (right_good hf le_rfl le_rfl (low _ (by norm_num)).2 (low _ (by norm_num)).2
          (low _ (g _)) (low _ (g _))).mono (by norm_num)
  · intro x hx ih
    have g1 := ext_ge hf (x-1)
    have g2 := ext_ge hf (x-2)
    have i1 := ih (x-1) (by linarith)
    have i2 := ih (x-2) (by linarith)
    have i3 := ih (x - f (x-1)) (by linarith)
    have i4 := ih (x - f (x-2)) (by linarith)
    refine ⟨?_, (right_good hf le_rfl hx.le i1.2 i2.2 i3 i4).mono (by norm_num)⟩
    have A := (i1.1.shift 1 (shiftL x 1)).step (side_left x) le_rfl i3
    have B := (i2.1.shift 2 (shiftL x 2)).step (side_left x) le_rfl i4
    refine ((A.add B).congr ?_).mono (show 3 ≤ 3*3 by norm_num)
    apply nhdsWithin_le_nhds
    filter_upwards [Ioi_mem_nhds hx] with t ht
    exact hf.2 t ht

lemma ext_deg {f : ℝ → ℝ} (hf : IsExtension f) (n : ℕ) :
    ∀ x : ℝ, (n:ℝ) + 2 ≤ x → Good f (𝓝[≥] x) (3^(n+1)) := by
  induction n with
  | zero => intro x _; simpa using (ext_LR hf x).2
  | succ n ih =>
    intro x hx
    push_cast at hx
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have := right_good hf (N := 3^(n+1)) (x := x)
      (by calc 3 = 3^1 := rfl
            _ ≤ 3^(n+1) := Nat.pow_le_pow_right (by norm_num) (by omega)) (by linarith)
      (ih (x-1) (by linarith)) (ext_LR hf _).2 (ext_LR hf _) (ext_LR hf _)
    rw [pow_succ, mul_comm]; exact this

lemma uniqR {p q : ℝ[X]} {x : ℝ} (h : ∀ᶠ t in 𝓝[≥] x, p.eval t = q.eval t) : p = q := by
  obtain ⟨u, hu, hs⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp h
  apply eq_of_infinite_eval_eq
  exact (Ico_infinite hu).mono hs

lemma ext_germs {f : ℝ → ℝ} (hf : IsExtension f) (x : ℝ) : ∃ p q : ℝ[X],
      (f =ᶠ[𝓝[≤] x] (fun t => p.eval t)) ∧
      (f =ᶠ[𝓝[≥] x] (fun t => q.eval t)) ∧
      p.leadingCoeff < 0 ∧ q.leadingCoeff < 0 ∧
      (∀ n : ℕ, (n : ℝ) + 2 ≤ x → 3 ^ (n + 1) ≤ q.natDegree) := by
  obtain ⟨⟨p, p1, p2, p3⟩, ⟨q, q1, q2, q3⟩⟩ := ext_LR hf x
  refine ⟨p, q, p1, q1, p2, q2, fun n hn => ?_⟩
  obtain ⟨r, r1, r2, r3⟩ := ext_deg hf n x hn
  have : q = r := uniqR (q1.symm.trans r1)
  rw [this]; exact r3

/-! smoothness glues polynomials -/
lemma smooth_derivs (x : ℝ) (k : ℕ) : ∀ (g : ℝ → ℝ) (p q : ℝ[X]), ContDiffAt ℝ ∞ g x →
    (g =ᶠ[𝓝[<] x] fun t => p.eval t) → (g =ᶠ[𝓝[>] x] fun t => q.eval t) →
    (derivative^[k] p).eval x = (derivative^[k] q).eval x := by
  induction k with
  | zero =>
    intro g p q hg hp hq
    have c := hg.continuousAt
    have l1 : Tendsto g (𝓝[<] x) (𝓝 (p.eval x)) :=
      (((p.continuous.tendsto x).mono_left nhdsWithin_le_nhds)).congr' hp.symm
    have l2 : Tendsto g (𝓝[>] x) (𝓝 (q.eval x)) :=
      (((q.continuous.tendsto x).mono_left nhdsWithin_le_nhds)).congr' hq.symm
    have m1 := tendsto_nhds_unique l1 (c.tendsto.mono_left nhdsWithin_le_nhds)
    have m2 := tendsto_nhds_unique l2 (c.tendsto.mono_left nhdsWithin_le_nhds)
    simp [m1, m2]
  | succ k ih =>
    intro g p q hg hp hq
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih (deriv g)
    · have h := (hg.fderiv_right (m := ∞) (by exact le_rfl)).clm_apply
        (contDiffAt_const (c := (1:ℝ)))
      exact h
    · have := eventually_eventually_nhdsWithin.mpr hp
      filter_upwards [this, self_mem_nhdsWithin] with t ht h2
      have e : g =ᶠ[𝓝 t] fun t => p.eval t := by
        rw [IsOpen.nhdsWithin_eq isOpen_Iio h2] at ht; exact ht
      rw [e.deriv_eq]; exact p.deriv
    · have := eventually_eventually_nhdsWithin.mpr hq
      filter_upwards [this, self_mem_nhdsWithin] with t ht h2
      have e : g =ᶠ[𝓝 t] fun t => q.eval t := by
        rw [IsOpen.nhdsWithin_eq isOpen_Ioi h2] at ht; exact ht
      rw [e.deriv_eq]; exact q.deriv

lemma smooth_eq {x : ℝ} {g : ℝ → ℝ} {p q : ℝ[X]} (hg : ContDiffAt ℝ ∞ g x)
    (hp : g =ᶠ[𝓝[≤] x] fun t => p.eval t) (hq : g =ᶠ[𝓝[≥] x] fun t => q.eval t) : p = q := by
  have key := fun k => smooth_derivs x k g p q hg
    (hp.filter_mono (nhdsWithin_mono _ Iio_subset_Iic_self))
    (hq.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))
  apply taylor_injective x
  ext k
  rw [taylor_coeff, taylor_coeff]
  have := key k
  rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, LinearMap.smul_apply,
    eval_smul, eval_smul, nsmul_eq_mul, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) this

lemma ext_rough {f : ℝ → ℝ} (hf : IsExtension f) (b : ℝ) :
    ∃ x : ℝ, b < x ∧ ¬ ContDiffAt ℝ ∞ f x := by
  by_contra hc
  push Not at hc
  have loc : ∀ x, b < x → ∃ q : ℝ[X], f =ᶠ[𝓝 x] fun t => q.eval t := by
    intro x hx
    obtain ⟨p, q, h1, h2, -⟩ := ext_germs hf x
    have e := smooth_eq (hc x hx) h1 h2
    subst e
    refine ⟨p, ?_⟩
    have h3 : f =ᶠ[𝓝[≤] x ⊔ 𝓝[≥] x] fun t => p.eval t := Filter.eventually_sup.mpr ⟨h1, h2⟩
    rwa [← nhdsWithin_union, Iic_union_Ici, nhdsWithin_univ] at h3
  choose! Q hQ using loc
  have con : ∀ x ∈ Ioi b, ∀ y ∈ Ioi b, Q x = Q y := by
    intro x hx y hy
    refine isPreconnected_Ioi.induction₂ (fun x y => Q x = Q y) ?_ ?_ ?_ hx hy
    · intro x hx
      apply nhdsWithin_le_nhds
      filter_upwards [(hQ x hx).eventuallyEq_nhds, Ioi_mem_nhds hx] with y h1 h2
      have := h1.symm.trans (hQ y h2)
      exact uniqR (this.filter_mono nhdsWithin_le_nhds)
    · exact fun x y z _ _ _ h1 h2 => h1.trans h2
    · exact fun x y _ _ h => h.symm
  set x0 := b + 1
  obtain ⟨n, hn⟩ := exists_nat_ge b
  set m := max n (Q x0).natDegree
  have hm : b < (m:ℝ) + 2 := by
    have : (n:ℝ) ≤ m := Nat.cast_le.mpr (le_max_left _ _)
    linarith
  obtain ⟨p, q, h1, h2, h3, h4, h5⟩ := ext_germs hf ((m:ℝ)+2)
  have e1 : q = Q ((m:ℝ)+2) :=
    uniqR (h2.symm.trans ((hQ _ hm).filter_mono nhdsWithin_le_nhds))
  have e2 : Q ((m:ℝ)+2) = Q x0 := con _ hm _ (by show b < b+1; linarith)
  have h6 := h5 m le_rfl
  rw [e1, e2] at h6
  have h7 : (Q x0).natDegree ≤ m := le_max_right _ _
  have h8 : m + 1 < 3^(m+1) := Nat.lt_pow_self (by norm_num)
  omega

end Sol134290

theorem OMA.solution : type_of% @OMA.S_mo_134290_c2.main :=
  ⟨Sol134290.ff, Sol134290.ff_ext, fun _ hg => Sol134290.ext_unique Sol134290.ff_ext hg,
    Sol134290.ext_ge Sol134290.ff_ext, Sol134290.ext_diff Sol134290.ff_ext,
    Sol134290.ext_germs Sol134290.ff_ext, Sol134290.ext_rough Sol134290.ff_ext⟩
