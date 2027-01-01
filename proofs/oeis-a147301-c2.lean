import OMAStatements.S_oeis_a147301_c2

open OMA.S_oeis_a147301_c2

private def checkRow (n m : ℕ) : Bool :=
  decide (0 < m ∧ m < n ∧ Nat.gcd (Nat.gcd m n) (n - m) = 1) &&
  (List.range n).all fun k =>
    decide (0 < k → Nat.gcd (Nat.gcd k n) (n - k) = 1 →
      score n k ≤ score n m ∧ (score n k = score n m → m ≤ k))

private theorem existsLeast (n : ℕ) : ∃ m, 2 ≤ n → leastMax n m := by
  classical
  by_cases hn : 2 ≤ n
  · let s := (Finset.range n).filter (eligible n)
    have mem (k : ℕ) : k ∈ s ↔ eligible n k := by
      simp only [s, Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨h.2.1, h⟩⟩
    have hs : s.Nonempty := ⟨1, (mem 1).2 ⟨by decide, hn, by simp⟩⟩
    obtain ⟨x, hx, hmax⟩ := s.exists_max_image (score n) hs
    let t := s.filter fun k => score n k = score n x
    have ht : t.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    obtain ⟨m, hm, hmin⟩ := t.exists_min_image id ht
    obtain ⟨hms, he⟩ := Finset.mem_filter.mp hm
    refine ⟨m, fun _ => ⟨(mem m).1 hms, ?_⟩⟩
    intro k hk
    rw [he]
    exact ⟨hmax k ((mem k).2 hk), fun e =>
      hmin k (Finset.mem_filter.mpr ⟨(mem k).2 hk, e⟩)⟩
  · exact ⟨0, fun h => (hn h).elim⟩

private theorem row_sound {n m : ℕ} (h : checkRow n m = true) : leastMax n m := by
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  exact ⟨h.1, fun k hk => h.2 k hk.2.1 hk.1 hk.2.2⟩

private def checkTable : ℕ → List ℕ → Bool
  | _, [] => true
  | n, m :: ms => checkRow n m && checkTable (n + 1) ms

private theorem table_sound (a : ℕ → ℕ) (ha : ∀ n, 2 ≤ n → leastMax n (a n))
    (ms : List ℕ) (n : ℕ) (hn : 2 ≤ n) (h : checkTable n ms = true) :
    ms = (List.range' n ms.length).map a := by
  induction ms generalizing n with
  | nil => rfl
  | cons m ms ih =>
    rw [checkTable, Bool.and_eq_true] at h
    have hm := row_sound h.1
    have hu := ha n hn
    obtain ⟨u, v⟩ := hu.2 m hm.1
    obtain ⟨w, z⟩ := hm.2 (a n) hu.1
    have e := le_antisymm (v (le_antisymm u w)) (z (le_antisymm w u))
    rw [List.length_cons, List.range'_succ, List.map_cons, e]
    exact congrArg (List.cons m) (ih _ (by omega) h.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147301_c2.main := by
  choose a ha using existsLeast
  refine ⟨a, ha, ?_⟩
  symm
  apply table_sound a ha _ 2 (by decide)
  decide +kernel
