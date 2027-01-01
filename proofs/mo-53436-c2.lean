import OMAStatements.S_mo_53436_c2
open OMA.S_mo_53436_c2 Filter Finset
open scoped Topology

private lemma energy (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ) (n : ℕ)
    (ha : StrictMono a) (hb : StrictMono b) :
    (square σ n).card ^ 2 ≤
      ((square σ n).image (fun i => a i + b (σ i))).card *
        ((square σ n).card + 2 * inversions σ n) := by
  classical
  let s := square σ n
  let f := fun i => a i + b (σ i)
  let m := fun y => (s.filter fun i => f i = y).card
  let e := fun i j => if i < j ∧ σ j < σ i then 1 else (0 : ℕ)
  have maps : ∀ i ∈ s, f i ∈ s.image f := fun i hi => mem_image_of_mem f hi
  have total : ∑ y ∈ s.image f, m y = s.card := by
    simpa [m] using sum_fiberwise_of_maps_to maps (fun _ => (1 : ℕ))
  have pair : ∀ i j, i < j → f i = f j → σ j < σ i := by
    intro i j hij h
    by_contra! h'
    exact (add_lt_add_of_lt_of_le (ha hij) (hb.monotone h')).ne h
  have row (i : ℕ) : m (f i) ≤ 1 + (∑ j ∈ s, e i j) + ∑ j ∈ s, e j i := by
    have diag : (∑ j ∈ s, if j = i then 1 else (0 : ℕ)) ≤ 1 := by
      simp only [sum_ite_eq']
      split <;> simp
    calc
      m (f i) = ∑ j ∈ s, if f j = f i then 1 else (0 : ℕ) := by
        rw [← sum_filter]; simp [m]
      _ ≤ ∑ j ∈ s, ((if j = i then 1 else 0) + e i j + e j i) := by
        apply sum_le_sum
        intro j _
        split_ifs with h hji
        · omega
        · rcases lt_or_gt_of_ne hji with hlt | hgt
          · simp [e, hlt, pair j i hlt h]
          · simp [e, hgt, pair i j hgt h.symm]
        all_goals omega
      _ ≤ _ := by rw [sum_add_distrib, sum_add_distrib]; omega
  have edges : (∑ i ∈ s, ∑ j ∈ s, e i j) = inversions σ n := by
    unfold inversions
    apply sum_congr rfl
    intro i _
    simp [e, s]
  have bound : ∑ y ∈ s.image f, m y ^ 2 ≤ s.card + 2 * inversions σ n := by
    calc
      _ = ∑ y ∈ s.image f, ∑ i ∈ s with f i = y, m (f i) := by
        apply sum_congr rfl
        intro y _
        rw [sum_congr (s₂ := s.filter fun i => f i = y) rfl
          (g := fun _ => m y) (fun i hi => congrArg m (mem_filter.mp hi).2)]
        simp [m, sq]
      _ = ∑ i ∈ s, m (f i) := sum_fiberwise_of_maps_to maps _
      _ ≤ ∑ i ∈ s, (1 + (∑ j ∈ s, e i j) + ∑ j ∈ s, e j i) :=
        sum_le_sum fun i _ => row i
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, edges, sum_comm (f := fun i j => e j i), edges]
        simp [two_mul, add_assoc]
  have cs := sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1 : ℕ)) m
  simp only [one_mul, total, one_pow, sum_const, smul_eq_mul, mul_one] at cs
  exact cs.trans (Nat.mul_le_mul_left _ bound)

private lemma many (a b : ℕ → ℝ) (σ : Equiv.Perm ℕ)
    (ha : StrictMono a) (hb : StrictMono b)
    (hk : ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, inversions σ n ≤ K * n)
    (hd : linearOverlap σ) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ n : ℕ in atTop,
      r * n ≤ (((square σ n).image (fun i => a i + b (σ i))).card : ℝ) := by
  obtain ⟨K, hK⟩ := hk
  obtain ⟨d, dp, hD⟩ := hd
  refine ⟨d^2 / (1 + 2 * K), by positivity, ?_⟩
  filter_upwards [hK, hD, eventually_gt_atTop 0] with n hn hd' np
  let z := ((square σ n).image (fun i => a i + b (σ i))).card
  have hs : (square σ n).card ≤ n :=
    (card_le_card (filter_subset _ (range n))).trans (card_range n).le
  have h : (square σ n).card ^ 2 ≤ z * (n + 2 * (K * n)) :=
    (energy a b σ n ha hb).trans
      (Nat.mul_le_mul_left _ (Nat.add_le_add hs (Nat.mul_le_mul_left _ hn)))
  have h' : ((square σ n).card : ℝ)^2 ≤ (z : ℝ) * (n + 2 * ((K : ℝ) * n)) := by
    exact_mod_cast h
  have aux := (pow_le_pow_left₀ (by positivity) hd' 2).trans h'
  change d^2 / (1 + 2 * (K : ℝ)) * n ≤ (z : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < n by exact_mod_cast np)
  linarith only [aux]

private lemma bounds {A : ℝ → ℕ} {α : ℝ}
    (h : Tendsto (fun L => (A L : ℝ) / L ^ α) atTop (𝓝 1)) :
    ∀ᶠ L : ℝ in atTop, L ^ α / 2 ≤ (A L : ℝ) ∧ (A L : ℝ) ≤ 2 * L ^ α := by
  filter_upwards [h.eventually (gt_mem_nhds (show (1:ℝ) < 2 by norm_num)),
    h.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)),
    eventually_gt_atTop 0] with L hu hl hp
  have p : 0 < L ^ α := by positivity
  change (A L : ℝ) / L ^ α < 2 at hu
  change 1 / 2 < (A L : ℝ) / L ^ α at hl
  exact ⟨by linarith [(lt_div_iff₀ p).mp hl], ((div_lt_iff₀ p).mp hu).le⟩

theorem OMA.solution : type_of% @OMA.S_mo_53436_c2.main := by
  classical
  intro a b σ A B α hp ha hb pa pb ca cb ta tb
  have ba := bounds ta
  have bb := bounds tb
  have necessary : sameOrder a b σ A α → linearOverlap σ := by
    rintro ⟨c, C, cp, _, hc⟩
    refine ⟨c / 2, by positivity, ?_⟩
    let t := fun n : ℕ => ((n : ℝ) / 2) ^ α⁻¹
    have ht : Tendsto t atTop atTop :=
      (tendsto_rpow_atTop (inv_pos.mpr hp)).comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))
    filter_upwards [ht.eventually ba, ht.eventually bb, ht.eventually hc] with n hA hB hC
    have eq : t n ^ α = (n : ℝ) / 2 := Real.rpow_inv_rpow (by positivity) hp.ne'
    have hnA : A (t n) ≤ n := by
      exact_mod_cast (show (A (t n) : ℝ) ≤ n by linarith [hA.2])
    have hnB : B (t n) ≤ n := by
      exact_mod_cast (show (B (t n) : ℝ) ≤ n by linarith [hB.2])
    have hsub : sumCount a b σ A (t n) ≤ (square σ n).card := by
      unfold sumCount
      apply card_image_le.trans
      apply card_le_card
      intro i hi
      obtain ⟨hi, hs⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hi).trans_le hnA),
        ((cb _ _).mp (by linarith [pa i] : b (σ i) < t n)).trans_le hnB⟩
    calc
      c / 2 * n = c * t n ^ α := by rw [eq]; ring
      _ ≤ _ := hC.1.trans (Nat.cast_le.mpr hsub)
  refine ⟨necessary, fun hk => ⟨necessary, ?_⟩⟩
  intro hd
  obtain ⟨r, rp, hr⟩ := many a b σ ha hb hk hd
  refine ⟨r / (4 * 2 ^ α), 2, by positivity, by norm_num, ?_⟩
  have half : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have power : Tendsto (fun L : ℝ => (L / 2) ^ α) atTop atTop :=
    (tendsto_rpow_atTop hp).comp half
  have rank : Tendsto (fun L : ℝ => ⌊(L / 2) ^ α / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (power.atTop_div_const (by norm_num))
  filter_upwards [ba, half.eventually ba, half.eventually bb, rank.eventually hr,
    power.eventually (eventually_ge_atTop 4), eventually_gt_atTop 0] with L hA ha' hb' hm h4 hL
  constructor
  · let n := ⌊(L / 2) ^ α / 2⌋₊
    have hn : (n : ℝ) ≤ (L / 2) ^ α / 2 := Nat.floor_le (by positivity)
    have low : (L / 2) ^ α / 4 ≤ (n : ℝ) := by
      change 4 ≤ (L / 2) ^ α at h4
      dsimp [n]
      linarith [Nat.lt_floor_add_one ((L / 2) ^ α / 2)]
    have sub : ((square σ n).image (fun i => a i + b (σ i))).card ≤ sumCount a b σ A L := by
      unfold sumCount
      apply card_le_card
      apply image_mono
      intro i hi
      obtain ⟨hi, hj⟩ := mem_filter.mp hi
      have ai := (ca (L / 2) i).mpr ((mem_range.mp hi).trans_le
        (Nat.cast_le.mp (hn.trans ha'.1)))
      have bi := (cb (L / 2) (σ i)).mpr (hj.trans_le (Nat.cast_le.mp (hn.trans hb'.1)))
      exact mem_filter.mpr ⟨mem_range.mpr ((ca L i).mp (by linarith)), by linarith⟩
    calc
      r / (4 * 2 ^ α) * L ^ α = r * ((L / 2) ^ α / 4) := by
        rw [Real.div_rpow hL.le (by norm_num)]
        ring
      _ ≤ r * n := mul_le_mul_of_nonneg_left low rp.le
      _ ≤ _ := hm.trans (Nat.cast_le.mpr sub)
  · apply le_trans _ hA.2
    apply Nat.cast_le.mpr
    unfold sumCount
    exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans (card_range _).le)
