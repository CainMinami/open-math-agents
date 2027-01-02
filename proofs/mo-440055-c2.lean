import OMAStatements.S_mo_440055_c2
open Filter Set

/-- A finite set of reals has a positive lower bound on the absolute values of its nonzero
elements. -/
private lemma exists_pos_le_abs (s : Finset ℝ) : ∃ ε > 0, ∀ v ∈ s, v ≠ 0 → ε ≤ |v| := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    by_cases h0 : a = 0
    · refine ⟨ε, hε, fun v hv hv0 => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact absurd h0 hv0
      · exact h v hv hv0
    · refine ⟨min ε |a|, lt_min hε (abs_pos.2 h0), fun v hv hv0 => ?_⟩
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h v hv hv0)

/-- For irrational `α`, the sequence of fractional parts of `2 ^ n * α` has infinitely many
cluster points. -/
private theorem infinite_clusterPts (α : ℝ) (hα : Irrational α) :
    Set.Infinite {a : ℝ | MapClusterPt a atTop (fun n : ℕ => Int.fract ((2 : ℝ) ^ n * α))} := by
  set x : ℕ → ℝ := fun n => Int.fract ((2 : ℝ) ^ n * α) with hx
  set L := {a : ℝ | MapClusterPt a atTop x} with hL
  intro hfin
  -- the step: `2 * x n - x (n + 1)` is `0` or `1`
  have step : ∀ n, 2 * x n - x (n + 1) = 0 ∨ 2 * x n - x (n + 1) = 1 := by
    intro n
    have h1 := Int.self_sub_floor ((2 : ℝ) ^ n * α)
    have h2 := Int.self_sub_floor ((2 : ℝ) ^ (n + 1) * α)
    have b1 := Int.fract_nonneg ((2 : ℝ) ^ n * α)
    have b2 := Int.fract_lt_one ((2 : ℝ) ^ n * α)
    have b3 := Int.fract_nonneg ((2 : ℝ) ^ (n + 1) * α)
    have b4 := Int.fract_lt_one ((2 : ℝ) ^ (n + 1) * α)
    set k : ℤ := ⌊(2 : ℝ) ^ (n + 1) * α⌋ - 2 * ⌊(2 : ℝ) ^ n * α⌋ with hk
    have hkx : 2 * x n - x (n + 1) = k := by
      simp only [hx, hk]
      push_cast
      rw [pow_succ] at h2 ⊢
      linarith
    have hk1 : (-1 : ℝ) < k := by rw [← hkx]; simp only [hx]; linarith
    have hk2 : (k : ℝ) < 2 := by rw [← hkx]; simp only [hx]; linarith
    have hk1' : -1 < k := by exact_mod_cast hk1
    have hk2' : k < 2 := by exact_mod_cast hk2
    rw [hkx]
    rcases (by omega : k = 0 ∨ k = 1) with h | h
    · left; simp [h]
    · right; simp [h]
  -- a positive gap for the finite set of possible defects
  let S : Finset ℝ := hfin.toFinset
  let V : Finset ℝ := ((S ×ˢ S) ×ˢ ({0, 1} : Finset ℝ)).image
    (fun p => 2 * p.1.1 - p.2 - p.1.2)
  obtain ⟨δ, hδ, hV⟩ := exists_pos_le_abs V
  set ε := δ / 3 with hε
  have hε0 : 0 < ε := by positivity
  -- eventually every term is `ε`-close to a cluster point
  have near : ∀ᶠ n in atTop, ∃ y ∈ L, |x n - y| < ε := by
    by_contra hcon
    rw [not_eventually] at hcon
    have hK : IsCompact (Icc (0 : ℝ) 1 ∩ {z | ∀ y ∈ L, ε ≤ |z - y|}) := by
      refine isCompact_Icc.inter_right ?_
      have : {z : ℝ | ∀ y ∈ L, ε ≤ |z - y|} = ⋂ y ∈ L, {z | ε ≤ |z - y|} := by
        ext z; simp
      rw [this]
      exact isClosed_biInter fun y _ => isClosed_le continuous_const (by fun_prop)
    have hfr : ∃ᶠ n in atTop, x n ∈ Icc (0 : ℝ) 1 ∩ {z | ∀ y ∈ L, ε ≤ |z - y|} := by
      refine hcon.mono fun n hn => ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
      intro y hy
      by_contra hlt
      exact hn ⟨y, hy, lt_of_not_ge hlt⟩
    obtain ⟨z, ⟨-, hz⟩, hzc⟩ := hK.exists_mapClusterPt_of_frequently hfr
    have := hz z hzc
    simp at this
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 near
  choose! c hcL hc using hN
  -- the defects double
  have dbl : ∀ n ≥ N, x (n + 1) - c (n + 1) = 2 * (x n - c n) := by
    intro n hn
    have e1 := hc n hn
    have e2 := hc (n + 1) (by omega)
    have hmem : 2 * c n - (2 * x n - x (n + 1)) - c (n + 1) ∈ V := by
      refine Finset.mem_image.2 ⟨((c n, c (n + 1)), 2 * x n - x (n + 1)), ?_, rfl⟩
      refine Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
      · exact hfin.mem_toFinset.2 (hcL n hn)
      · exact hfin.mem_toFinset.2 (hcL (n + 1) (by omega))
      · rcases step n with h | h <;> simp [h]
    by_contra hne
    have hv0 : 2 * c n - (2 * x n - x (n + 1)) - c (n + 1) ≠ 0 := by
      intro h0; apply hne; linarith
    have := hV _ hmem hv0
    have hsmall : |2 * c n - (2 * x n - x (n + 1)) - c (n + 1)| < δ := by
      have : 2 * c n - (2 * x n - x (n + 1)) - c (n + 1) =
          (x (n + 1) - c (n + 1)) - 2 * (x n - c n) := by ring
      rw [this]
      calc |(x (n + 1) - c (n + 1)) - 2 * (x n - c n)|
          ≤ |x (n + 1) - c (n + 1)| + |2 * (x n - c n)| := abs_sub _ _
        _ = |x (n + 1) - c (n + 1)| + 2 * |x n - c n| := by rw [abs_mul]; norm_num
        _ < ε + 2 * ε := by linarith
        _ = δ := by rw [hε]; ring
    linarith
  have pw : ∀ k, x (N + k) - c (N + k) = 2 ^ k * (x N - c N) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, dbl (N + k) (by omega), ih, pow_succ]; ring
  have h0 : x N - c N = 0 := by
    by_contra hne
    have hpos : 0 < |x N - c N| := abs_pos.2 hne
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ε / |x N - c N|) one_lt_two
    have := hc (N + k) (by omega)
    rw [pw k, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)] at this
    rw [div_lt_iff₀ hpos] at hk
    linarith
  have inL : ∀ k, x (N + k) ∈ L := by
    intro k
    have := pw k
    rw [h0, mul_zero, sub_eq_zero] at this
    rw [this]; exact hcL _ (by omega)
  obtain ⟨a, b, hab, heq⟩ := hfin.exists_lt_map_eq_of_forall_mem inL
  simp only [hx] at heq
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 heq
  have hne : ((2 ^ (N + a) : ℕ) : ℤ) - ((2 ^ (N + b) : ℕ) : ℤ) ≠ 0 := by
    have : 2 ^ (N + a) < 2 ^ (N + b) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have := (hα.intCast_mul hne).ne_int z
  apply this
  rw [← hz]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_440055_c2.main :=
  infinite_clusterPts _ irrational_sqrt_two
