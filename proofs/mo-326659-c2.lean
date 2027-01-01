import OMAStatements.S_mo_326659_c2

open OMA.S_mo_326659_c2

theorem OMA.solution : type_of% @OMA.S_mo_326659_c2.main := by
  intro n hn
  have pos : 0 < period n := Nat.pos_of_ne_zero <|
    Finset.lcm_ne_zero_iff.mpr (by intro i _; exact Nat.succ_ne_zero i)
  have divides (i : ℕ) (hi : i < n) : i + 1 ∣ period n :=
    Finset.dvd_lcm (f := fun j : ℕ => j + 1) (Finset.mem_range.mpr hi)
  have dn : n ∣ period n := by
    simpa [Nat.sub_add_cancel hn] using divides (n-1) (by omega)
  have forward : period n + 1 ∈ starts n := by
    refine ⟨Nat.lt_succ_of_le (Nat.le_of_dvd pos dn), Equiv.refl _, ?_⟩
    intro i
    change i.val + 1 ∣ period n + 1 + i.val
    rw [show period n + 1 + i.val = period n + (i.val + 1) by omega]
    exact dvd_add (divides _ i.isLt) (dvd_refl _)
  let a := sInf (starts n)
  have ha : IsLeast (starts n) a :=
    ⟨Nat.sInf_mem ⟨_, forward⟩, fun _ h => Nat.sInf_le h⟩
  have good : a ∈ {x : ℕ | n < x ∧ sparse n x} := by
    obtain ⟨h, σ, hd⟩ := ha.1
    refine ⟨h, ?_⟩
    intro p q hp hpq hq pp pq
    have unique (i : Fin n) (pr : Nat.Prime (a + i.val)) : (σ i).val = 0 := by
      have bound := (σ i).isLt
      have := pr.eq_one_or_self_of_dvd _ (hd i)
      omega
    let i : Fin n := ⟨p-a, by omega⟩
    let j : Fin n := ⟨q-a, by omega⟩
    have ei : a + i.val = p := by dsimp [i]; omega
    have ej : a + j.val = q := by dsimp [j]; omega
    have eq : i = j := σ.injective (Fin.ext
      ((unique i (ei.symm ▸ pp)).trans (unique j (ej.symm ▸ pq)).symm))
    rw [eq] at ei
    omega
  refine ⟨a, _, ha, ⟨Nat.sInf_mem ⟨_, good⟩, fun _ h => Nat.sInf_le h⟩,
    Nat.sInf_le good, ha.2 forward, ?_⟩
  intro h4
  have dm : n - 1 ∣ period n := by
    convert divides (n-2) (by omega) using 1 <;> omega
  have cop : Nat.Coprime (n-1) n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have d := Nat.dvd_sub (Nat.gcd_dvd_right (n-1) n) (Nat.gcd_dvd_left (n-1) n)
    rw [show n - (n-1) = 1 by omega] at d
    exact Nat.eq_one_of_dvd_one d
  have bound := Nat.le_of_dvd pos (cop.mul_dvd_of_dvd_of_dvd dm dn)
  have big : 2*n < period n := by
    have := Nat.mul_le_mul_right n (show 3 ≤ n-1 by omega)
    omega
  apply ha.2
  refine ⟨by omega, Fin.revPerm, ?_⟩
  intro i
  change i.rev.val + 1 ∣ period n - n + i.val
  rw [show period n - n + i.val = period n - (i.rev.val + 1) by
    rw [Fin.val_rev]; omega]
  exact Nat.dvd_sub (divides _ i.rev.isLt) (dvd_refl _)
