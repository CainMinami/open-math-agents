import OMAStatements.S_mo_286594_c2

open Finset OMA.S_mo_286594_c2

private def ball4 (k : ℕ) (x : Cube (64*k)) :=
  univ.filter fun y : Cube (64*k) => hammingDist x y ≤ 4*k

-- 每个相同坐标贡献权重 7，每个不同坐标贡献 1。
private theorem small (k : ℕ) (hk : 0 < k) (x : Cube (64*k)) :
    (ball4 k x).card < 2^(32*k) := by
  let w := fun (i : Fin (64*k)) (b : Bool) => if x i = b then 7 else (1 : ℕ)
  have total : (∑ y : Cube (64*k), ∏ i, w i (y i)) = 8^(64*k) := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) w]
    have h (i : Fin (64*k)) : (∑ b, w i b) = 8 := by
      rw [Fintype.sum_bool]
      unfold w
      cases x i <;> decide
    simp only [h, prod_const, card_univ, Fintype.card_fin]
  have bound : (ball4 k x).card * 7^(60*k) ≤ 8^(64*k) := by
    rw [← total]
    calc
      _ = ∑ _y ∈ ball4 k x, 7^(60*k) := by simp
      _ ≤ ∑ y ∈ ball4 k x, ∏ i, w i (y i) := by
        apply sum_le_sum
        intro y hy
        have hd := (mem_filter.mp hy).2
        unfold hammingDist at hd
        change (univ.filter fun i => ¬ x i = y i).card ≤ 4*k at hd
        have hc := card_filter_add_card_filter_not (s := univ) (fun i => x i = y i)
        simp only [card_univ, Fintype.card_fin] at hc
        unfold w
        rw [← prod_filter (fun i => x i = y i) (fun _ => (7 : ℕ)), prod_const]
        apply Nat.pow_le_pow_right (by decide)
        change 60*k ≤ (univ.filter fun i => x i = y i).card
        omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have strict : (8 : ℕ)^(64*k) < 2^(32*k) * 7^(60*k) := by
    rw [pow_mul, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_lt_pow_left (by norm_num) hk.ne'
  exact lt_of_mul_lt_mul_right (bound.trans_lt strict) (Nat.zero_le _)

private theorem packing (k : ℕ) (hk : 0 < k) :
    ∃ A : Finset (Cube (64*k)), 2^(32*k) ≤ A.card ∧
      ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 4*k < hammingDist x y := by
  classical
  let P := fun A : Finset (Cube (64*k)) =>
    ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 4*k < hammingDist x y
  let S := univ.filter P
  obtain ⟨A, hA, hmax⟩ := exists_max_image S card ⟨∅, by simp [S, P]⟩
  have ha : P A := (mem_filter.mp hA).2
  refine ⟨A, ?_, ha⟩
  have cover : (univ : Finset (Cube (64*k))) ⊆ A.biUnion (ball4 k) := by
    intro z _
    by_contra hz
    have far (x) (hx : x ∈ A) : 4*k < hammingDist x z := by
      by_contra! h
      exact hz (mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, h⟩⟩)
    have hn : z ∉ A := by
      intro h
      simpa using far z h
    have hi : P (insert z A) := by
      intro x hx y hy hne
      rcases mem_insert.mp hx with rfl | hxa <;> rcases mem_insert.mp hy with rfl | hya
      · exact (hne rfl).elim
      · rw [hammingDist_comm]
        exact far _ hya
      · exact far _ hxa
      · exact ha x hxa y hya hne
    have h := hmax _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
    rw [card_insert_of_notMem hn] at h
    omega
  have h : 2^(32*k) * 2^(32*k) ≤ A.card * 2^(32*k) := by
    calc
      _ = (univ : Finset (Cube (64*k))).card := by
        rw [← pow_add, show 32*k+32*k = 64*k by omega]
        simp [Cube]
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _x ∈ A, 2^(32*k) := sum_le_sum fun x _ => (small k hk x).le
      _ = _ := by simp
  exact le_of_mul_le_mul_right h (by positivity)

private theorem counter (k : ℕ) (hk : 0 < k) :
    (∃ A : Finset (Cube (64*k)), code (1/64) (1/2) A) ∧
    ¬ ∃ B : Finset (Cube (64*k)), code (1/64) (1/2) B ∧
      (diameter B : ℝ) < 4 * (1/64) * (↑(64*k : ℕ) : ℝ) := by
  have size : (2 : ℝ) ^ ((1/2 : ℝ) * ↑(64*k : ℕ)) = ↑(2^(32*k) : ℕ) := by
    rw [show (1/2 : ℝ) * ↑(64*k : ℕ) = ↑(32*k : ℕ) by push_cast; ring,
      Real.rpow_natCast]
    push_cast
    rfl
  constructor
  · obtain ⟨A, hA, sep⟩ := packing k hk
    refine ⟨A, ?_, ?_⟩
    · rw [size]
      exact_mod_cast hA
    intro x hx y hy hne
    have hd : k ≤ hammingDist x y := by
      have := sep x hx y hy hne
      omega
    rw [show (1/64 : ℝ) * ↑(64*k : ℕ) = ↑k by push_cast; ring]
    exact_mod_cast hd
  · rintro ⟨B, ⟨hb, _⟩, hd⟩
    rw [size] at hb
    have big : 2^(32*k) ≤ B.card := by exact_mod_cast hb
    obtain ⟨x, hx⟩ := card_pos.mp (lt_of_lt_of_le (by positivity) big)
    rw [show 4 * (1/64 : ℝ) * ↑(64*k : ℕ) = ↑(4*k : ℕ) by push_cast; ring] at hd
    have d : diameter B < 4*k := by exact_mod_cast hd
    apply (small k hk x).not_ge
    refine big.trans (card_le_card ?_)
    intro y hy
    refine mem_filter.mpr ⟨mem_univ _, le_trans ?_ d.le⟩
    exact (le_sup (f := fun z => hammingDist x z) hy).trans
      (le_sup (f := fun z => B.sup fun t => hammingDist z t) hx)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286594_c2.main) := by
  intro h
  obtain ⟨ha, hb⟩ := counter 1 (by decide)
  exact hb (h (64*1) (by norm_num) (1/64) (1/2) (by norm_num) (by norm_num) (by norm_num) ha)
