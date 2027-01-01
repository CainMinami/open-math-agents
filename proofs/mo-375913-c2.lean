import OMAStatements.S_mo_375913_c2

open OMA.S_mo_375913_c2

private theorem largeModulus (M L w : ℕ) :
    ∃ n : ℕ, 1 < n ∧ M ≤ n ∧ Squarefree n ∧ w ≤ n.primeFactors.card ∧
      ∀ t : ℕ, 0 < t → t ≤ L → Nat.Coprime t n := by
  induction w with
  | zero =>
    obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (M + L + 1)
    refine ⟨p, h.one_lt, by omega, h.squarefree, Nat.zero_le _, ?_⟩
    intro t ht hL
    exact (h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht (by omega))).symm
  | succ w ih =>
    obtain ⟨n, hn, hM, hs, hw, hc⟩ := ih
    obtain ⟨p, hp, h⟩ := Nat.exists_infinite_primes (n + L + 1)
    have hd : ¬p ∣ n := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have hle : n ≤ p * n := Nat.le_mul_of_pos_left n h.pos
    refine ⟨p * n, hn.trans_le hle, hM.trans hle,
      (Nat.squarefree_mul (h.coprime_iff_not_dvd.mpr hd)).mpr ⟨h.squarefree, hs⟩, ?_, ?_⟩
    · have hnot : p ∉ n.primeFactors := fun hm => hd (Nat.dvd_of_mem_primeFactors hm)
      rw [Nat.primeFactors_mul h.ne_zero (by omega), h.primeFactors,
        Finset.singleton_union, Finset.card_insert_of_notMem hnot]
      omega
    · intro t ht hL
      exact Nat.coprime_mul_iff_right.mpr
        ⟨(h.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht (by omega))).symm, hc t ht hL⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_375913_c2.main) := by
  intro bound
  obtain ⟨B, hb⟩ := bound 3 le_rfl
  let h : Fin 3 → ℤ := ![1, 2, 3]
  obtain ⟨N, W, hn⟩ := hb h (fun d hd => Nat.eq_one_of_dvd_one (hd 0))
  obtain ⟨n, hn1, hsize, hs, hw, hc⟩ := largeModulus (N + (B + 1)^3) (B + 1) W
  let diag : ℕ → ℤ × ℤ := fun i => (↑(i+1), ↑(i+1))
  have hm : Set.MapsTo diag {i | i < B + 1} (matchingPairs 3 n h) := by
    intro i hi
    change i < B + 1 at hi
    have hi' : i + 1 ≤ B + 1 := by omega
    have ht := hc (i+1) (by omega) hi'
    refine ⟨?_, 1, le_rfl, by exact_mod_cast hn1, ?_, ![n, 1, 1], ?_, ?_⟩
    · have hsiz : (i+1)^3 ≤ n := (Nat.pow_le_pow_left hi' 3).trans (by omega)
      simpa only [T, diag, Set.mem_setOf_eq, Int.natAbs_natCast, max_self] using And.intro hsiz (And.intro ht ht)
    · simp [diag]
    · simp [Fin.prod_univ_succ]
    · intro j
      fin_cases j
      · exact Int.ModEq.refl _
      · exact Int.modEq_one
      · exact Int.modEq_one
  have hinj : Function.Injective diag := by
    intro i j hij
    simpa [diag] using congrArg Prod.fst hij
  have hle := (Set.encard_le_encard_of_injOn hm hinj.injOn).trans
    (hn n hn1 hs (by omega) hw)
  rw [Set.Nat.encard_range] at hle
  have : B + 1 ≤ B := by exact_mod_cast hle
  omega
