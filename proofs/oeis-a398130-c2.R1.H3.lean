import OMAReductions.R_oeis_a398130_c2_R1

/- A common endpoint determines both the depth and every preceding vertex.
Only strict increase along the two finite paths is needed. -/
namespace Path398130

theorem rigid (f x y : ℕ → ℕ) (i j : ℕ)
    (start : x 0 = y 0)
    (hx : ∀ t < i, x t < x (t+1) ∧ f (x (t+1)) = x t)
    (hy : ∀ t < j, y t < y (t+1) ∧ f (y (t+1)) = y t)
    (last : x i = y j) : i = j ∧ ∀ k ≤ i, x k = y k := by
  have grows (z : ℕ → ℕ) (n : ℕ)
      (h : ∀ t < n, z t < z (t+1) ∧ f (z (t+1)) = z t) : z 0 + n ≤ z n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := ih (fun t ht => h t (by omega))
      have := (h n (by omega)).1
      omega
  induction i generalizing j with
  | zero =>
    have := grows y j hy
    have hj : j = 0 := by omega
    subst j
    exact ⟨rfl, fun k hk => by simpa [Nat.eq_zero_of_le_zero hk] using start⟩
  | succ i ih =>
    cases j with
    | zero =>
      have := grows x (i+1) hx
      omega
    | succ j =>
      have prev : x i = y j := by
        rw [← (hx i (by omega)).2, ← (hy j (by omega)).2, last]
      obtain ⟨rfl,agree⟩ := ih j (fun t ht => hx t (by omega))
        (fun t ht => hy t (by omega)) prev
      refine ⟨rfl, ?_⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with rfl|lt
      · exact last
      · exact agree k (by omega)

end Path398130

theorem OMA.solution : OMA.R_oeis_a398130_c2_R1.H3 := by
  intro f x y i j start hx hy last
  exact (Path398130.rigid f x y i j start hx hy last).2
