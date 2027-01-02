import OMAStatements.S_mo_161366_c2

open Filter Topology OMA.S_mo_161366_c2

namespace CountExtrema

variable {n : ℕ} {a : Fin n → Fin n → ℝ} {b : Bool}
  {x y : Fin n → ℝ}

private def path (x y : Fin n → ℝ) (t : ℝ) (i : Fin n) :=
  x i + t * (y i - x i)

private lemma continuous_path : Continuous (path x y) := by
  unfold path
  fun_prop

private lemma feasible (hx : x ∈ region n b) (hy : y ∈ region n b)
    (hs : b = true → ∀ i, x i = 0 ↔ y i = 0)
    {t : ℝ} (ht : t = 0 ∨ t = 1) :
    ∀ᶠ u in 𝓝 t, path x y u ∈ region n b := by
  have he : ∀ᶠ u in 𝓝 t, ∀ i, b = true → 0 ≤ path x y u i := by
    apply eventually_all.mpr
    intro i
    by_cases hb : b = true
    · by_cases hi : x i = 0
      · exact Eventually.of_forall fun u _ => by simp [path, hi, (hs hb i).mp hi]
      have hp : 0 < path x y t i := by
        have px := lt_of_le_of_ne (hx.2 hb i) (Ne.symm hi)
        have py := lt_of_le_of_ne (hy.2 hb i) (Ne.symm (mt (hs hb i).mpr hi))
        rcases ht with rfl | rfl <;> simp [path] <;> linarith
      have hc : Continuous (fun u => path x y u i) := (continuous_apply i).comp continuous_path
      exact (hc.continuousAt.eventually (lt_mem_nhds hp)).mono fun u hu _ => le_of_lt hu
    · exact Eventually.of_forall fun _ h => (hb h).elim
  filter_upwards [he] with u hu
  exact ⟨by simp [path, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hx.1, hy.1], fun h i => hu i h⟩

private lemma expansion (a : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    ∃ A B : ℝ, ∀ t, quad a (path x y t) = A * t ^ 2 + B * t + quad a x := by
  let d := fun i => y i - x i
  refine ⟨quad a d, ∑ i, ∑ j, (a i j * x i * d j + a i j * d i * x j), ?_⟩
  intro t
  unfold quad
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold path d
  ring

private lemma stationary {t A B : ℝ} (he : IsLocalExtrOn (quad a) (region n b) (path x y t))
    (hf : ∀ᶠ u in 𝓝 t, path x y u ∈ region n b)
    (hq : ∀ u, quad a (path x y u) = A * u ^ 2 + B * u + quad a x) :
    A * (2 * t) + B = 0 := by
  have ht : Tendsto (path x y) (𝓝 t) (𝓝[region n b] (path x y t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨continuous_path.continuousAt, hf⟩
  have hl : IsLocalExtr (fun u => quad a (path x y u)) t := by
    rcases he with h | h
    · exact Or.inl (ht.eventually (show ∀ᶠ z in 𝓝[region n b] (path x y t),
        quad a (path x y t) ≤ quad a z from h))
    · exact Or.inr (ht.eventually (show ∀ᶠ z in 𝓝[region n b] (path x y t),
        quad a z ≤ quad a (path x y t) from h))
  simp_rw [hq] at hl
  apply hl.hasDerivAt_eq_zero
  simpa using ((((hasDerivAt_id' t).pow 2).const_mul A).add
    ((hasDerivAt_id' t).const_mul B)).add_const (quad a x)

private lemma nearby {f : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (h : IsLocalExtrOn f s x) :
    ∀ᶠ z in 𝓝 x, f z = f x → IsLocalExtrOn f s z := by
  have transfer (R : ℝ → ℝ → Prop) (hr : ∀ᶠ w in 𝓝[s] x, R (f x) (f w)) :
      ∀ᶠ z in 𝓝 x, f z = f x → ∀ᶠ w in 𝓝[s] z, R (f z) (f w) := by
    obtain ⟨U, hu, ho, hx⟩ := eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hr)
    filter_upwards [ho.mem_nhds hx] with z hz
    intro he
    rw [he]
    exact eventually_nhdsWithin_iff.mpr (eventually_nhds_iff.mpr ⟨U, hu, ho, hz⟩)
  rcases h with h | h
  · exact (transfer (· ≤ ·) h).mono fun _ hz he => Or.inl (hz he)
  · exact (transfer (· ≥ ·) h).mono fun _ hz he => Or.inr (hz he)


private lemma unique_point (hf : (extrema a b).Finite) (hx : x ∈ extrema a b)
    (hy : y ∈ extrema a b) (hs : b = true → ∀ i, x i = 0 ↔ y i = 0) :
    x = y := by
  have h0 : path x y 0 = x := by ext i; simp [path]
  have h1 : path x y 1 = y := by ext i; simp [path]
  obtain ⟨A, B, hq⟩ := expansion a x y
  have f0 := feasible hx.1 hy.1 hs (Or.inl (rfl : (0 : ℝ) = 0))
  have f1 := feasible hx.1 hy.1 hs (Or.inr (rfl : (1 : ℝ) = 1))
  have d0 := stationary (by rw [h0]; exact hx.2) f0 hq
  have d1 := stationary (by rw [h1]; exact hy.2) f1 hq
  have ha : A = 0 := by linarith
  have hb : B = 0 := by linarith
  have ht : Tendsto (path x y) (𝓝 0) (𝓝 x) := by
    simpa only [h0] using
      (show Tendsto (path x y) (𝓝 0) (𝓝 (path x y 0)) from continuous_path.continuousAt)
  have hout : ∀ᶠ z in 𝓝 x, z ∉ extrema a b \ {x} :=
    (hf.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), path x y t = x := by
    filter_upwards [f0, ht.eventually (nearby hx.2), ht.eventually hout] with t h ht' hn
    by_contra hne
    exact hn ⟨⟨h, ht' (by simp [hq, ha, hb])⟩, hne⟩
  obtain ⟨t, heq, hne⟩ := ((he.filter_mono (nhdsWithin_le_nhds :
    𝓝[≠] (0 : ℝ) ≤ 𝓝 0)).and self_mem_nhdsWithin).exists
  ext i
  have hi := congrFun heq i
  change x i + t * (y i - x i) = x i at hi
  exact (sub_eq_zero.mp ((mul_eq_zero.mp (add_eq_left.mp hi)).resolve_left hne)).symm

end CountExtrema

open CountExtrema

theorem OMA.solution : type_of% @OMA.S_mo_161366_c2.main := by
  intro n a b
  by_cases hf : (extrema a b).Finite
  · right
    cases b with
    | false =>
      have h : (extrema a false).Subsingleton :=
        fun _ hx _ hy => unique_point hf hx hy (by simp)
      have hi : Set.InjOn (fun _ => ()) (extrema a false) :=
        fun _ hx _ hy _ => h hx hy
      simpa using Set.ncard_le_ncard_of_injOn (fun _ => ())
        (fun _ _ => Set.mem_singleton ()) hi
    | true =>
      let S := fun x : Fin n → ℝ => {i | x i ≠ 0}
      have hm : ∀ x ∈ extrema a true, S x ∈ (Set.univ : Set (Set (Fin n))) \ {∅} := by
        intro x hx
        refine ⟨Set.mem_univ _, ?_⟩
        intro h
        change S x = ∅ at h
        have hz : ∀ i, x i = 0 := by
          intro i
          by_contra hi
          have : i ∈ S x := hi
          simp [h] at this
        have := hx.1.1
        simp [hz] at this
      have hi : Set.InjOn S (extrema a true) := by
        intro x hx y hy he
        apply unique_point hf hx hy
        intro _ i
        simpa [S] using not_congr (Set.ext_iff.mp he i)
      have hc := Set.ncard_le_ncard_of_injOn S hm hi
      rw [Set.ncard_sdiff_singleton_of_mem (Set.mem_univ _), Set.ncard_univ] at hc
      simpa [Nat.card_eq_fintype_card, Fintype.card_set] using hc
  · exact Or.inl hf
