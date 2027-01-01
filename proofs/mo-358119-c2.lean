import OMAStatements.S_mo_358119_c2

open OMA.S_mo_358119_c2

theorem OMA.solution : type_of% @OMA.S_mo_358119_c2.main := by
  classical
  intro n _hn
  unfold count
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro S hS
  refine and_congr_right fun h0 => and_congr_right fun _ => ?_
  constructor
  · intro ha q _ hq
    obtain ⟨p, hp, hle, hprod⟩ : ∃ p : ℕ, p.Prime ∧ q ≤ p ∧
        ¬ q ∣ ∏ h ∈ S, (p + h) := by
      by_contra! bad
      exact ha ⟨q, hq, bad⟩
    refine ⟨p % q, Finset.mem_range.mpr (Nat.mod_lt p hq.pos), ?_⟩
    intro h hh hd
    apply hprod
    exact dvd_trans ((((Nat.mod_modEq p q).add_right h).dvd_iff (dvd_refl q)).mp hd)
      (Finset.dvd_prod_of_mem (fun i => p + i) hh)
  · rintro test ⟨q, hq, fixed⟩
    obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ h ∈ S, ¬ q ∣ r + h := by
      by_cases small : q < n + 2
      · obtain ⟨r, _, hr⟩ := test q (Finset.mem_range.mpr small) hq
        exact ⟨r, hr⟩
      · refine ⟨1, fun h hh => ?_⟩
        have := Finset.mem_range.mp (Finset.mem_powerset.mp hS hh)
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    have cop : r.Coprime q := by
      apply Nat.Coprime.symm
      apply hq.coprime_iff_not_dvd.mpr
      simpa using hr 0 h0
    obtain ⟨p, hp, pp, eq⟩ := Nat.forall_exists_prime_gt_and_modEq q hq.ne_zero cop
    obtain ⟨h, hh, hd⟩ := (Prime.dvd_finsetProd_iff hq.prime (fun i => p + i)).mp (fixed p pp hp.le)
    exact hr h hh (((eq.add_right h).dvd_iff (dvd_refl q)).mp hd)
