import OMAStatements.S_mo_402576_c2

open MeasureTheory Set OMA.S_mo_402576_c2

private lemma wp (x t : Plane) : 0 < weight x t := Real.exp_pos _

private lemma preserve {f : Plane → ℝ} {r : ℝ → Plane}
    (hi : ∀ u, Integrable (fun t => f t * weight (r u) t))
    {u v : ℝ} (h : forward f (r u) (r v)) (hu : 0 < heat f r u) :
    0 < heat f r v := by
  unfold heat at *
  by_cases hn : ∃ q, f q < 0
  · obtain ⟨q, hq⟩ := hn
    have hp : ∃ p, 0 < f p := by
      by_contra! he
      exact hu.not_ge (integral_nonpos fun t => mul_nonpos_of_nonpos_of_nonneg
        (he t) (wp _ _).le)
    let R := fun t => weight (r v) t / weight (r u) t
    let S := R '' {t | 0 < f t}
    have ne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hp
      exact ⟨R p, p, hp, rfl⟩
    have lower (t : Plane) (ht : f t < 0) : R t ∈ lowerBounds S := by
      rintro _ ⟨p, hp, rfl⟩
      dsimp [R, weight]
      rw [← Real.exp_sub, ← Real.exp_sub, Real.exp_le_exp]
      linarith only [h p t hp ht]
    have pos : 0 < sInf S :=
      lt_of_lt_of_le (div_pos (wp (r v) q) (wp (r u) q)) (le_csInf ne (lower q hq))
    refine lt_of_lt_of_le (mul_pos pos hu) ?_
    rw [← integral_const_mul]
    refine integral_mono ((hi u).const_mul _) (hi v) ?_
    intro t
    change sInf S * (f t * weight (r u) t) ≤ f t * weight (r v) t
    rw [mul_left_comm]
    rcases lt_trichotomy (f t) 0 with ht | ht | ht
    · exact mul_le_mul_of_nonpos_left ((div_le_iff₀ (wp _ _)).mp
        (le_csInf ne (lower t ht))) ht.le
    · simp [ht]
    · exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (wp _ _)).mp
        (csInf_le ⟨R q, lower q hq⟩ (show R t ∈ S from ⟨t, ht, rfl⟩))) ht.le
  · push Not at hn
    have nn (t : Plane) := mul_nonneg (hn t) (wp (r v) t).le
    by_contra! hv
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall nn) (hi v)).mp (le_antisymm hv (integral_nonneg nn))
    apply hu.ne'
    refine (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun t => mul_nonneg (hn t) (wp (r u) t).le) (hi u)).mpr ?_
    filter_upwards [hz] with t ht
    change f t * weight (r v) t = 0 at ht
    simp [(mul_eq_zero.mp ht).resolve_right (wp _ _).ne']

/- A nondecreasing integer label whose level sets have constant positivity.
   Adjacent pieces may share the label of their common endpoint. -/
private def labels (g : ℝ → ℝ) (k : ℕ) (a b : ℝ) : Prop :=
  ∃ L : ℝ → ℕ, (∀ t, L t ≤ k) ∧
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      L u ≤ L v ∧ (L u = L v → (0 < g u ↔ 0 < g v))

private lemma glue {g : ℝ → ℝ} {k : ℕ} {a b c : ℝ} (hc : c ∈ Icc a b)
    (ha : labels g 1 a c) (hb : labels g k c b) : labels g (k+1) a b := by
  obtain ⟨A, ma, ea⟩ := ha
  obtain ⟨B, mb, eb⟩ := hb
  refine ⟨fun t => if t ≤ c then A t else B t + 1, ?_, ?_⟩
  · intro t
    specialize ma t
    specialize mb t
    dsimp only
    split <;> omega
  intro u hu v hv huv
  dsimp only
  by_cases hv' : v ≤ c
  · rw [if_pos hv', if_pos (huv.trans hv')]
    exact ea u ⟨hu.1, huv.trans hv'⟩ v ⟨hv.1, hv'⟩ huv
  rw [if_neg hv']
  have cv := le_of_not_ge hv'
  by_cases hu' : u ≤ c
  · rw [if_pos hu']
    obtain ⟨l, e⟩ := ea u ⟨hu.1, hu'⟩ c ⟨hc.1, le_rfl⟩ hu'
    obtain ⟨m, d⟩ := eb c ⟨le_rfl, hc.2⟩ v ⟨cv, hv.2⟩ cv
    have := ma c
    exact ⟨by omega, fun h => (e (by omega)).trans (d (by omega))⟩
  rw [if_neg hu']
  obtain ⟨l, e⟩ := eb u ⟨le_of_not_ge hu', hu.2⟩ v ⟨cv, hv.2⟩ huv
  exact ⟨by omega, fun h => e (by omega)⟩

private lemma rankPath {f : Plane → ℝ} {r : ℝ → Plane}
    (hi : ∀ u, Integrable (fun t => f t * weight (r u) t))
    {k : ℕ} {a b : ℝ} (h : pieces f r k a b) : labels (heat f r) k a b := by
  induction k generalizing a with
  | zero =>
    change a = b at h
    subst a
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    intro u hu v hv _
    rw [le_antisymm hu.2 hu.1, le_antisymm hv.2 hv.1]
    exact ⟨le_rfl, fun _ => Iff.rfl⟩
  | succ k ih =>
    rw [pieces] at h
    obtain ⟨c, hc, hd, ht⟩ := h
    refine glue hc ?_ (ih ht)
    rcases hd with hd | hd
    · refine ⟨fun t => if 0 < heat f r t then 1 else 0, fun t => by dsimp only; split <;> decide, ?_⟩
      intro u hu v hv huv
      have hh := preserve hi (hd u hu v hv huv)
      by_cases h₁ : 0 < heat f r u
      · simp [h₁, hh h₁]
      · by_cases h₂ : 0 < heat f r v <;> simp [h₁, h₂]
    · refine ⟨fun t => if 0 < heat f r t then 0 else 1, fun t => by dsimp only; split <;> decide, ?_⟩
      intro u hu v hv huv
      have hh := preserve hi (hd u hu v hv huv)
      by_cases h₂ : 0 < heat f r v
      · simp [h₂, hh h₂]
      · by_cases h₁ : 0 < heat f r u <;> simp [h₁, h₂]

theorem OMA.solution : type_of% @OMA.S_mo_402576_c2.main := by
  intro f r k _ hi hp n hn
  obtain ⟨u, hu, hs⟩ := hn
  obtain ⟨L, hm, he⟩ := rankPath hi (hp (u 0) (u n) (hu.monotone (Nat.zero_le n)))
  have mem (i : ℕ) (h : i ≤ n) : u i ∈ Icc (u 0) (u n) :=
    ⟨hu.monotone (Nat.zero_le i), hu.monotone h⟩
  have bound (i : ℕ) (h : i ≤ n) : i ≤ L (u i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hi' : i < n := h
      obtain ⟨hl, eq⟩ := he _ (mem i hi'.le) _ (mem _ h) (hu.monotone (Nat.le_succ i))
      apply Nat.succ_le_of_lt
      refine lt_of_le_of_lt (ih hi'.le) (lt_of_le_of_ne hl ?_)
      intro e
      have iff := eq e
      rcases mul_neg_iff.mp (hs i hi') with hh | hh
      · exact hh.2.not_gt (iff.mp hh.1)
      · exact hh.1.not_gt (iff.mpr hh.2)
  exact (bound n le_rfl).trans (hm _)
