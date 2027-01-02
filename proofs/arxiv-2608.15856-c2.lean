import OMAStatements.S_arxiv_2608_15856_c2
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856_c2.main := by
  intro k A _ _ _ V h1 hVfin hgen
  have hVfg : V.FG := (Submodule.fg_iff_finiteDimensional V).2 hVfin
  have hFG : ∀ n : ℕ, (V ^ n).FG := by
    intro n
    induction n with
    | zero => rw [pow_zero, Submodule.one_eq_span]; exact Submodule.fg_span_singleton 1
    | succ n ih => rw [pow_succ]; exact ih.mul hVfg
  have hfd : ∀ n : ℕ, FiniteDimensional k ↥(V ^ n) :=
    fun n => (Submodule.fg_iff_finiteDimensional _).1 (hFG n)
  have hone : (1 : Submodule k A) ≤ V := by
    rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]; exact h1
  have hmono : ∀ n : ℕ, V ^ n ≤ V ^ (n + 1) := by
    intro n
    calc V ^ n = V ^ n * 1 := (mul_one _).symm
      _ ≤ V ^ n * V := mul_le_mul' le_rfl hone
      _ = V ^ (n + 1) := (pow_succ V n).symm
  have hmono' : Monotone (fun n : ℕ => V ^ n) := monotone_nat_of_le_succ hmono
  have hcore : (∃ C : ℕ, ∀ n : ℕ, Module.finrank k ↥(V ^ n) ≤ C) →
      (∃ N : ℕ, V ^ N = ⊤) ∧ FiniteDimensional k A ∧ IsNoetherianRing A := by
    rintro ⟨C, hC⟩
    have hex : ∃ N : ℕ, Module.finrank k ↥(V ^ (N + 1)) ≤ Module.finrank k ↥(V ^ N) := by
      by_contra hc
      push_neg at hc
      have hgrow : ∀ n : ℕ, n ≤ Module.finrank k ↥(V ^ n) := by
        intro n
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hc n))
      have h2 := hgrow (C + 1)
      have h3 := hC (C + 1)
      omega
    obtain ⟨N, hN⟩ := hex
    have hstab : V ^ N = V ^ (N + 1) := by
      have := hfd (N + 1)
      exact Submodule.eq_of_le_of_finrank_le (hmono N) hN
    have hall : ∀ m : ℕ, V ^ (N + m) = V ^ N := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hr : V ^ (N + (m + 1)) = V ^ (N + m) * V := by
          rw [← pow_succ]
          congr 1
        rw [hr, ih, ← pow_succ, ← hstab]
    have htop : V ^ N = ⊤ := by
      refine le_antisymm le_top ?_
      rw [← hgen]
      refine iSup_le fun n => ?_
      rcases le_total n N with h | h
      · exact hmono' h
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
        exact le_of_eq (hall m)
    have hfdtop : FiniteDimensional k ↥(⊤ : Submodule k A) := by
      rw [← htop]; exact hfd N
    haveI hAfin : FiniteDimensional k A :=
      Module.Finite.equiv (Submodule.topEquiv (R := k) (M := A))
    refine ⟨⟨N, htop⟩, hAfin, ?_⟩
    have hnk : IsNoetherian k A := inferInstance
    exact isNoetherian_of_tower k hnk
  refine ⟨⟨fun h => (hcore h).2.1, ?_⟩, fun h => ⟨(hcore h).1, (hcore h).2.2⟩⟩
  intro hA
  exact ⟨Module.finrank k A, fun n => Submodule.finrank_le _⟩
