import OMAStatements.S_oeis_a224929_c2

open OMA.S_oeis_a224929_c2

private theorem digits331 : decimal 331 = [3, 3, 1] := by
  unfold decimal
  norm_num

private theorem absent {xs : List ℕ} (h : Prefix xs) : 331 ∉ xs := by
  induction h with
  | start => simp
  | @extend ys p q _ least ih =>
    intro mem
    rcases List.mem_append.mp mem with old | last
    · exact ih old
    have eq : 331 = q := List.mem_singleton.mp last
    subst q
    have ok : fits p 331 := least.1.2
    have bad := ok.2.2.2 (decimal p) 3 3 [1] (by rw [digits331])
    exact (by norm_num : ¬ Nat.Prime (10 * 3 + 3)) bad

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a224929_c2.main) := by
  intro conjecture
  obtain ⟨xs, hx, mem⟩ := conjecture 331 (by norm_num) (by decide)
    (by rw [digits331]; simp [allowed])
  exact absent hx mem
