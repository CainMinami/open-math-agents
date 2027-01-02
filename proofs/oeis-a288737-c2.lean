import OMAStatements.S_oeis_a288737_c2

open OMA.S_oeis_a288737_c2

namespace PhaseTwo

private lemma splitScan (u v : List Bool) :
    scan (u ++ true :: v) = scan u ++ scan (true :: v) := by
  induction u using scan.induct <;> simp [scan] at * <;> assumption

private lemma stats (u : List Bool) :
    (scan u).length + 2 * u.count false = u.length + 2 * (scan u).count false ∧
    u.length ≤ (scan u).length := by
  induction u using scan.induct <;> simp [scan, List.count_cons] at * <;> omega

private def tailWord := [true,false,false,false]

private lemma step (u v : List Bool) :
    scan ((u ++ tailWord) ++ v) = (scan u ++ [false,true]) ++ tailWord ++ scan v := by
  simp only [tailWord, List.append_assoc, List.cons_append, List.nil_append]
  rw [splitScan]
  simp [scan]

private lemma shape (i : ℕ) : ∃ u : List Bool, word (i+1) = u ++ tailWord ∧
    u.length = 2 * u.count false ∧ 2*i ≤ u.length := by
  induction i with
  | zero => exact ⟨[], rfl, rfl, le_rfl⟩
  | succ i ih =>
    obtain ⟨u, hu, hb, hl⟩ := ih
    refine ⟨scan u ++ [false,true], ?_, ?_, ?_⟩
    · rw [word, hu]
      simpa [scan] using step u []
    · have := stats u
      simp
      omega
    · have := stats u
      simp
      omega

private lemma extendsFour (i : ℕ) : ∃ v, word (i+1+4) = word (i+1) ++ v := by
  induction i with
  | zero => exact ⟨[true,false,true,true,false,true,true,false,false,false], rfl⟩
  | succ i ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨u,hu,_,_⟩ := shape i
    refine ⟨scan v, ?_⟩
    change scan (word (i+1+4)) = scan (word (i+1)) ++ scan v
    rw [hv, hu, step]
    have h := step u []
    simp only [List.append_nil, scan] at h
    rw [h]

private lemma persists (i k : ℕ) (h : i ≤ k) :
    ∃ v, word (4*k+2) = word (4*i+2) ++ v := by
  induction k, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ k _ ih =>
    obtain ⟨v,hv⟩ := ih
    obtain ⟨w,hw⟩ := extendsFour (4*k+1)
    exact ⟨v ++ w, by rw [show 4*(k+1)+2 = 4*k+1+1+4 by omega, hw, hv, List.append_assoc]⟩

lemma unboundedEquality (N : ℕ) : ∃ n ≥ N, occurrence n (2*n) := by
  obtain ⟨u,hu,hb,hl⟩ := shape (4*N+1)
  refine ⟨u.count false + 1, by omega, N, ?_⟩
  intro k hk
  obtain ⟨v,hv⟩ := persists N k hk
  refine ⟨u ++ [true], false :: false :: v, ?_, ?_, ?_⟩
  · rw [hv, hu]
    simp [tailWord]
  · simp
  · simp
    omega

end PhaseTwo

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288737_c2.main) := by
  intro h
  obtain ⟨n,hn,ho⟩ := PhaseTwo.unboundedEquality 2
  have bad := (h.2 n (2*n) hn ho).1
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  push_cast at bad
  rw [mul_div_cancel_right₀ _ hn', sub_self] at bad
  exact lt_irrefl _ bad
