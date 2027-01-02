import OMAStatements.S_mse_1731766_c2

-- Source: https://math.stackexchange.com/questions/1731766/a-question-about-lonely-runner-conjecture
-- Credit: PawelB; original Lean proof @bigdegenenergy; shorter proof @faddat

open OMA.S_mse_1731766_c2

theorem OMA.solution : type_of% @OMA.S_mse_1731766_c2.main := by
  refine ⟨fun k hk m hm j => ?_, fun hall => ?_⟩
  · set d := otherGcd m j
    set a := m j
    have hd : 0 < d := by
      letI : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
      obtain ⟨i, hij⟩ := exists_ne j
      exact Nat.pos_of_dvd_of_pos (Finset.gcd_dvd (Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩))
        (hm.2.1 i)
    have hcop : a.Coprime d := by
      have h := Finset.gcd_insert (s := (Finset.univ : Finset (Fin k)).erase j) (f := m) (b := j)
      rw [Finset.insert_erase (Finset.mem_univ j), hm.2.2] at h
      exact h.symm
    have hgap (n : ℕ) : gap m j n = ↑(min (a * n % d) (d - a * n % d)) / d := by
      dsimp [gap, a, d]
      rw [← Nat.cast_mul, abs_sub_round_div_natCast_eq]
    have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
    have hkR : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
    have hiff : (1 : ℝ) / k < ↑(d / 2) / d ↔ d < k * (d / 2) := by
      constructor
      · intro h
        have h1 := (div_lt_div_iff₀ hkR hdR).1 h
        have h2 : (d : ℝ) < (k : ℝ) * ↑(d / 2) := by linarith
        exact_mod_cast h2
      · intro h
        have h2 : (d : ℝ) < (k : ℝ) * ↑(d / 2) := by exact_mod_cast h
        have h1 : (1 : ℝ) * d < ↑(d / 2) * k := by linarith
        exact (div_lt_div_iff₀ hkR hdR).2 h1
    constructor
    · rintro ⟨n, -, hn⟩
      refine hiff.1 (hn.trans_le ?_)
      rw [hgap]
      refine div_le_div_of_nonneg_right ?_ hdR.le
      have hmin : min (a * n % d) (d - a * n % d) ≤ d / 2 := by
        have hr : a * n % d < d := Nat.mod_lt _ hd
        cases le_or_gt (a * n % d) (d / 2) with
        | inl h => exact (min_le_left _ _).trans h
        | inr h => exact (min_le_right _ _).trans (by omega)
      exact_mod_cast hmin
    · intro hlt
      obtain ⟨n, -, hmod⟩ := Nat.exists_mul_mod_eq_of_coprime (d / 2) hcop hd.ne'
      have hn0 : 0 < n := Nat.pos_of_ne_zero fun hz => by
        subst hz
        simp at hmod
        have hhalf : d / 2 < d := Nat.div_lt_self hd (by decide)
        rw [Nat.mod_eq_of_lt hhalf] at hmod
        have hz2 : d / 2 = 0 := hmod.symm
        rw [hz2, mul_zero] at hlt
        exact Nat.not_lt_zero _ hlt
      refine ⟨n, hn0, ?_⟩
      have hhalf : d / 2 < d := Nat.div_lt_self hd (by decide)
      rw [hgap, hmod, Nat.mod_eq_of_lt hhalf, min_eq_left (by omega)]
      exact hiff.2 hlt
  · let m : Fin 2 → ℕ := fun i => i.1 + 1
    have hm : admissible m := by
      refine ⟨fun i j hij => Fin.ext (by simpa [m] using hij), fun i => Nat.succ_pos _, ?_⟩
      exact Nat.eq_one_of_dvd_one ((Finset.gcd_dvd (Finset.mem_univ (0 : Fin 2))).trans (by simp [m]))
    obtain ⟨n, -, hn⟩ := hall 2 le_rfl m hm 0
    exact (not_le_of_gt (by simpa using hn : (1 : ℝ) / 2 < gap m 0 n)) (abs_sub_round _)
