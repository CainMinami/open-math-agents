import OMAStatements.S_oeis_a387232

namespace UpDownProof

open OMA.S_oeis_a387232

/-- Every odd-length locally valid prefix extends to a valid sequence. -/
theorem ext_valid (pre : ℕ → ℕ) (J : ℕ) (hJ : J % 2 = 1)
    (hpos : ∀ i < J, 0 < pre i) (hinj : ∀ x y, x < y → y < J → pre x ≠ pre y)
    (hpk : ∀ i, 2 * i + 1 < J → pre (2 * i) < pre (2 * i + 1))
    (hvl : ∀ i, 2 * i + 2 < J → pre (2 * i + 2) < pre (2 * i + 1))
    (hcop : ∀ n, n + 1 < J → Nat.Coprime (pre n) (pre (n + 1))) :
    ∃ b, Valid b ∧ ∀ i < J, b i = pre i := by
  let M := (Finset.range J).sup pre
  have hle : ∀ i < J, pre i ≤ M := fun i hi => Finset.le_sup (Finset.mem_range.2 hi)
  let q t := Nat.nth Nat.Prime (M + 2 * t + 1)
  have q_ge : ∀ t, M + 3 ≤ q t := fun t => by
    have : _ ≤ q t := Nat.add_two_le_nth_prime (M + 2 * t + 1)
    omega
  have q_lt : ∀ t s, t < s → q t + 2 ≤ q s := fun t s h => by
    have m := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have h1 : q t < Nat.nth Nat.Prime (M + 2 * t + 2) := m (by omega)
    have h2 : Nat.nth Nat.Prime (M + 2 * t + 2) < q s := m (by omega)
    omega
  let b n := if n < J then pre n else q ((n - J) / 2) - (n - J) % 2
  have b_lt : ∀ n < J, b n = pre n := fun n hn => if_pos hn
  have b_ge : ∀ n, J ≤ n → b n = q ((n - J) / 2) - (n - J) % 2 := fun n hn => if_neg hn.not_gt
  have big : ∀ n, J ≤ n → M + 2 ≤ b n := fun n hn => by
    have := q_ge ((n - J) / 2)
    rw [b_ge n hn]
    omega
  have bpos : ∀ n, 0 < b n := fun n => by
    rcases Nat.lt_or_ge n J with h | h
    · rw [b_lt n h]; exact hpos n h
    · have := big n h; omega
  have ud : ∀ i, b (2 * i) < b (2 * i + 1) ∧ b (2 * i + 2) < b (2 * i + 1) := fun i => by
    rcases Nat.lt_or_ge (2 * i + 1) J with h | h
    · have h2 : 2 * i + 2 < J := by omega
      rw [b_lt _ h, b_lt _ h2, b_lt (2 * i) (by omega)]
      exact ⟨hpk i h, hvl i h2⟩
    have := q_ge ((2 * i + 1 - J) / 2)
    rw [b_ge _ h, b_ge (2 * i + 2) (by omega),
      show (2 * i + 2 - J) / 2 = (2 * i + 1 - J) / 2 by omega]
    refine ⟨?_, by omega⟩
    rcases Nat.lt_or_ge (2 * i) J with h1 | h1
    · have := hle _ h1
      rw [b_lt _ h1]; omega
    · have := q_lt ((2 * i - J) / 2) ((2 * i + 1 - J) / 2) (by omega)
      rw [b_ge _ h1]; omega
  refine ⟨b, ⟨bpos, .of_lt_imp_ne fun x y hxy h => ?_, ud, fun n => ?_⟩, b_lt⟩
  · rcases Nat.lt_or_ge y J with hy | hy
    · rw [b_lt x (by omega), b_lt y hy] at h
      exact hinj x y hxy hy h
    rcases Nat.lt_or_ge x J with hx | hx
    · have := hle x hx
      have := big y hy
      rw [b_lt x hx] at h
      omega
    rw [b_ge x hx, b_ge y hy] at h
    have := q_ge ((x - J) / 2)
    rcases (show (x - J) / 2 ≤ (y - J) / 2 by omega).eq_or_lt with h1 | h1
    · rw [← h1] at h; omega
    · have := q_lt _ _ h1; omega
  · rcases Nat.lt_or_ge (n + 1) J with h | h
    · rw [b_lt _ h, b_lt n (by omega)]
      exact hcop n h
    have peak : ∀ i, J ≤ 2 * i + 1 → (b (2 * i + 1)).Prime := fun i hi => by
      rw [b_ge _ hi, show (2 * i + 1 - J) % 2 = 0 by omega]
      exact Nat.prime_nth_prime _
    obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' n
    · exact (Nat.coprime_of_lt_prime (bpos _).ne' (ud i).1 (peak i h)).symm
    · exact Nat.coprime_of_lt_prime (bpos _).ne' (ud i).2 (peak i (by omega))

/-- The greedy sequence: the least value a valid sequence can take after the earlier terms. -/
noncomputable def greedy (n : ℕ) : ℕ :=
  sInf ((· n) '' {b | Valid b ∧ ∀ i < n, b i = greedy i})

theorem greedy_ex (n : ℕ) : ∃ b, Valid b ∧ ∀ i < n, b i = greedy i := by
  induction n with
  | zero =>
    obtain ⟨c, hc, -⟩ := ext_valid (fun _ => 1) 1 rfl (by simp) (by omega) (by omega) (by omega)
      (by omega)
    exact ⟨c, hc, by simp⟩
  | succ n ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨c, ⟨hc, h1⟩, h2⟩ : greedy n ∈ (· n) '' {b | Valid b ∧ ∀ i < n, b i = greedy i} := by
      rw [greedy]; exact Nat.sInf_mem ⟨_, b, hb, rfl⟩
    exact ⟨c, hc, fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h1 i) (· ▸ h2)⟩

theorem exists_lex : ∃ a, LexEarliest a := by
  refine ⟨greedy, ⟨fun n => ?_, fun i j h => ?_, fun i => ?_, fun n => ?_⟩, fun b hb hne => ?_⟩
  · obtain ⟨c, hc, h⟩ := greedy_ex (n + 1)
    rw [← h n (by omega)]; exact hc.1 n
  · obtain ⟨c, hc, h'⟩ := greedy_ex (i + j + 1)
    rw [← h' i (by omega), ← h' j (by omega)] at h; exact hc.2.1 h
  · obtain ⟨c, hc, h⟩ := greedy_ex (2 * i + 3)
    rw [← h (2 * i) (by omega), ← h (2 * i + 1) (by omega), ← h (2 * i + 2) (by omega)]
    exact hc.2.2.1 i
  · obtain ⟨c, hc, h⟩ := greedy_ex (n + 2)
    rw [← h n (by omega), ← h (n + 1) (by omega)]; exact hc.2.2.2 n
  · classical
    have hex := Function.ne_iff.1 hne
    have hmin : ∀ i < Nat.find hex, b i = greedy i := fun i hi => not_not.1 (Nat.find_min hex hi)
    refine ⟨_, fun i hi => (hmin i hi).symm, lt_of_le_of_ne ?_ (Nat.find_spec hex).symm⟩
    rw [greedy]; exact Nat.sInf_le ⟨b, ⟨hb, hmin⟩, rfl⟩

theorem surj (a : ℕ → ℕ) (hlexa : LexEarliest a) : ∀ m : ℕ, 0 < m → ∃ n, a n = m := by
  intro m hm
  by_contra hmiss
  push Not at hmiss
  obtain ⟨⟨hpos, hinj, hpkvl, hcop⟩, hlex⟩ := hlexa
  obtain ⟨L, hL⟩ := ((Set.finite_Iio m).preimage hinj.injOn).bddAbove
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (m + 2 + (Finset.range (L + 1)).sup a)
  have hub : ∃ j, p ≤ a j := (hinj.nat_tendsto_atTop.eventually_ge_atTop p).exists
  classical
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.find hub := ⟨_, rfl⟩
  have hjp : p ≤ a j := hj ▸ Nat.find_spec hub
  have hjmin : ∀ i < j, a i < p := fun i hi => not_le.1 (Nat.find_min hub (hj ▸ hi))
  have hLj : L < j := by
    by_contra h
    have := Finset.le_sup (f := a) (Finset.mem_range.2 (show j < L + 1 by omega))
    omega
  have hjodd : j % 2 = 1 := by
    by_contra h
    obtain ⟨i, rfl⟩ : ∃ i, j = 2 * i + 2 := ⟨j / 2 - 1, by omega⟩
    have := (hpkvl i).2
    have := hjmin (2 * i + 1) (by omega)
    omega
  -- the competing sequence
  let pre i := if i < j then a i else if i = j then p else m
  have pre_lt : ∀ i < j, pre i = a i := fun i hi => if_pos hi
  have pre_j : pre j = p := by simp [pre]
  have pre_j1 : pre (j + 1) = m := by simp [pre]
  obtain ⟨b, hb, hag⟩ := ext_valid pre (j + 2) (by omega)
    (fun i _ => by
      simp only [pre]
      split_ifs
      exacts [hpos i, hpp.pos, hm])
    (fun x y hxy hy h => by
      rcases lt_trichotomy y j with h1 | h1 | h1
      · rw [pre_lt x (by omega), pre_lt y h1] at h
        exact hxy.ne (hinj h)
      · rw [h1, pre_j, pre_lt x (by omega)] at h
        have := hjmin x (by omega)
        omega
      · obtain rfl : y = j + 1 := by omega
        rw [pre_j1] at h
        rcases (show x ≤ j by omega).eq_or_lt with h2 | h2
        · rw [h2, pre_j] at h
          omega
        · rw [pre_lt x h2] at h
          exact hmiss x h)
    (fun i hi => by
      rw [pre_lt (2 * i) (by omega)]
      rcases (show 2 * i + 1 ≤ j by omega).eq_or_lt with h | h
      · rw [h, pre_j]
        exact hjmin _ (by omega)
      · rw [pre_lt _ h]
        exact (hpkvl i).1)
    (fun i hi => by
      rcases (show 2 * i + 1 ≤ j by omega).eq_or_lt with h | h
      · rw [show 2 * i + 2 = j + 1 by omega, h, pre_j1, pre_j]
        omega
      · rw [pre_lt _ h, pre_lt (2 * i + 2) (by omega)]
        exact (hpkvl i).2)
    (fun n hn => by
      rcases lt_trichotomy (n + 1) j with h | h | h
      · rw [pre_lt _ h, pre_lt n (by omega)]
        exact hcop n
      · rw [h, pre_j, pre_lt n (by omega)]
        exact (Nat.coprime_of_lt_prime (hpos n).ne' (hjmin n (by omega)) hpp).symm
      · obtain rfl : n = j := by omega
        rw [pre_j, pre_j1]
        exact Nat.coprime_of_lt_prime hm.ne' (by omega) hpp)
  have hbj : b j = p := (hag j (by omega)).trans pre_j
  have hbj1 : b (j + 1) = m := (hag (j + 1) (by omega)).trans pre_j1
  obtain ⟨n, hn1, hn2⟩ := hlex b hb fun h => hmiss (j + 1) (h ▸ hbj1)
  rcases lt_trichotomy n j with h | rfl | h
  · rw [hag n (by omega), pre_lt n h] at hn2
    omega
  · omega
  · rcases (show j + 1 ≤ n by omega).eq_or_lt with h2 | h2
    · rw [← h2, hbj1] at hn2
      have : j + 1 ≤ L := hL hn2
      omega
    · exact hmiss (j + 1) ((hn1 (j + 1) h2).trans hbj1)

end UpDownProof

theorem OMA.solution : type_of% @OMA.S_oeis_a387232.main :=
  ⟨UpDownProof.exists_lex, UpDownProof.surj⟩
