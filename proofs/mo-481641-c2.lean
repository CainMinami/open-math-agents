import OMAStatements.S_mo_481641_c2

open OMA.S_mo_481641_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_481641_c2.main := by
  classical
  intro k hk
  let n : ℝ := (k : ℝ) + 1
  have hn : 0 < n := by positivity
  let V : Index k → Index k → Point k :=
    fun i a b => if a = i then 1 / n else if a = b then 1 else 0
  have hm (i : Index k) (w : Point k) (b : Index k) :
      mix (V i) w b = w i / n + (if b = i then 0 else w b) := by
    simp [mix, V, Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', ite_not, div_eq_mul_inv]
  have hs (i : Index k) (x : Point k) :
      (∑ a, (if a = i then n * x i else x a - x i)) = ∑ a, x a := by
    simp [Finset.sum_ite, Finset.filter_eq', Finset.filter_ne', n]
    ring
  have hinv (i : Index k) (w : Point k) (a : Index k) :
      (if a = i then n * mix (V i) w i else mix (V i) w a - mix (V i) w i) =
        w a := by
    split_ifs with h <;> simp [hm, h, mul_div_cancel₀, hn.ne']
  have hface (i : Index k) (s : Set (Index k)) (x : Point k) :
      x ∈ face (V i) s ↔ InDelta x ∧ (∀ a, x i ≤ x a) ∧
        (∀ a, a ∉ s → (if a = i then n * x i else x a - x i) = 0) := by
    constructor
    · rintro ⟨u, ⟨hu, hsu⟩, huz, rfl⟩
      refine ⟨⟨fun a => ?_, ?_⟩, fun a => ?_, by simpa only [hinv] using huz⟩
      rotate_left
      · rw [← hs i (mix (V i) u)]
        simpa only [hinv] using hsu
      all_goals
        simp only [hm]
        split_ifs <;> linarith [div_nonneg (hu i) hn.le, hu a]
    · rintro ⟨⟨hx, hsx⟩, hmin, hz⟩
      refine ⟨_, ⟨fun a => ?_, (hs i x).trans hsx⟩, hz, funext fun a => ?_⟩
      · split_ifs
        exacts [mul_nonneg hn.le (hx i), sub_nonneg.mpr (hmin a)]
      · by_cases h : a = i <;> simp [hm, h, hn.ne']
  have hu (i : Index k) (x : Point k) :
      x ∈ face (V i) Set.univ ↔ InDelta x ∧ ∀ a, x i ≤ x a := by
    simp [hface]
  have hf (i j : Index k) (h : i ≠ j) (x : Point k) :
      x ∈ face (V i) {j}ᶜ ↔ InDelta x ∧ (∀ a, x i ≤ x a) ∧ x j = x i := by
    simp [hface, h.symm, sub_eq_zero]
  refine ⟨V, fun i u w h => funext fun a => by rw [← hinv i u a, ← hinv i w a, h],
    fun x => ?_, fun i j hij => ⟨fun e => ?_, ?_, ?_⟩, fun σ i a b => by simp [V],
    fun i j => ⟨Equiv.swap i j, fun a b => by simp [V, Equiv.swap_apply_eq_iff]⟩,
    fun i a b hab => ?_⟩
  · simp only [hu, exists_and_left]
    exact ⟨fun hx => ⟨hx, Finite.exists_min x⟩, And.left⟩
  · have h0 : (0 : Point k) ≤ Pi.single j 1 := Pi.single_nonneg.2 zero_le_one
    have hx := (hu i _).2 ⟨⟨h0, by simp⟩,
      fun a => by rw [Pi.single_eq_of_ne hij]; exact h0 a⟩
    rw [e, hu] at hx
    exact absurd (hx.2 i) (by simp [hij])
  · ext x
    rw [Set.mem_inter_iff, hu, hu, hf i j hij]
    exact ⟨fun ⟨⟨hx, hi⟩, _, hj⟩ => ⟨hx, hi, le_antisymm (hj i) (hi j)⟩,
      fun ⟨hx, hi, h⟩ => ⟨⟨hx, hi⟩, hx, h ▸ hi⟩⟩
  · ext x
    rw [hf i j hij, hf j i hij.symm]
    constructor <;> rintro ⟨hx, hi, h⟩ <;> exact ⟨hx, h ▸ hi, h.symm⟩
  · have edge (c : Index k) (h : c ≠ i) : sqLen (V i i) (V i c) = 1 - 1 / n := by
      have (j : Index k) :
          (V i i j - V i c j)^2 = (1 / n)^2 + if c = j then 1 - 2 / n else 0 := by
        simp only [V, if_pos, if_neg h]
        split_ifs <;> ring
      simp [sqLen, this, Finset.sum_add_distrib, n]
      field_simp
      ring
    have bound : (if k = 1 then (1 : ℝ)/2 else 2/3) ≤ 1 - 1/n ∧ 1 - 1/n ≤ 2 := by
      have := one_div_pos.2 hn
      refine ⟨?_, by linarith⟩
      split_ifs with h
      · norm_num [n, h]
      · have : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
        have : 1 / n ≤ 1 / 3 := one_div_le_one_div_of_le three_pos (by dsimp [n]; linarith)
        linarith
    by_cases ha : a = i
    · subst a
      rwa [edge b hab.symm]
    by_cases hb : b = i
    · subst b
      rwa [show ∀ x y : Point k, sqLen x y = sqLen y x from
        fun _ _ => Finset.sum_congr rfl fun _ _ => sub_sq_comm _ _, edge a ha]
    have (j : Index k) : (V i a j - V i b j)^2 =
        (if a = j then (1 : ℝ) else 0) + if b = j then 1 else 0 := by
      simp only [V, if_neg ha, if_neg hb]
      split_ifs <;> simp_all
    norm_num [sqLen, this, Finset.sum_add_distrib]
    split_ifs <;> norm_num
