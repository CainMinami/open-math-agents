import OMAReductions.R_oeis_a398130_c2_R1

-- Credit: @ledester
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/426218

theorem OMA.solution : OMA.R_oeis_a398130_c2_R1.H3 := by
  intro f x y
  let path (z : ℕ → ℕ) (n : ℕ) :=
    ∀ t < n, z t < z (t + 1) ∧ f (z (t + 1)) = z t
  have grow {z n} (h : path z n) (pos : 0 < n) : z 0 < z n :=
    strictMonoOn_Iic_of_lt_succ (fun t ht => (h t ht).1) (Nat.zero_le n) Set.self_mem_Iic pos
  have rigid (i j : ℕ) (start : x 0 = y 0) (hx : path x i) (hy : path y j)
      (last : x i = y j) : i = j ∧ ∀ k ≤ i, x k = y k := by
    induction i generalizing j with
    | zero =>
      have hj : j = 0 := by
        by_contra hn
        have := grow hy (by omega)
        omega
      exact ⟨hj.symm, fun k hk => by rwa [show k = 0 by omega]⟩
    | succ i ih =>
      cases j with
      | zero =>
        have := grow hx (Nat.succ_pos _)
        omega
      | succ j =>
        have prev := congrArg f last
        rw [(hx i (by omega)).2, (hy j (by omega)).2] at prev
        obtain ⟨rfl, agree⟩ := ih j (fun t ht => hx t (by omega))
          (fun t ht => hy t (by omega)) prev
        refine ⟨rfl, fun k hk => ?_⟩
        rcases Nat.eq_or_lt_of_le hk with rfl | lt
        · exact last
        · exact agree k (by omega)
  exact fun i j start hx hy last => (rigid i j start hx hy last).2
