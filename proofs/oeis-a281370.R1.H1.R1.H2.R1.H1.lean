import OMAReductions.R_oeis_a281370_R1_H1_R1_H2_R1

-- The foundational lemmas below are from the parent reduction by @justinehler.
section
open OMA.S_oeis_a281370

lemma next_spec (l : List ℕ) :
    let w := (rad (l.getD 0 1)).gcd (rad (l.getD 1 1))
    next l ∈ {k | 0 < k ∧ rad (l.getD 0 1) / w ∣ k ∧ k ∉ l ∧ w.Coprime k} := by
  intro w
  have hs (n) : Squarefree (rad n) := by
    simp [rad, ← Nat.radical_eq_prod_primeFactors, UniqueFactorizationMonoid.squarefree_radical]
  have hr (n) : 0 < rad n := (hs n).ne_zero.bot_lt
  have hw : 0 < w := Nat.gcd_pos_of_pos_left _ (hr _)
  have hm := Nat.div_pos (Nat.le_of_dvd (hr _) (Nat.gcd_dvd_left _ _ : w ∣ _)) hw
  obtain ⟨p, _, hp⟩ := Nat.exists_infinite_primes (w + l.sum + 1)
  have := Nat.le_mul_of_pos_left p hm
  refine Nat.sInf_mem ⟨_, Nat.mul_pos hm hp.pos, dvd_mul_right _ p, fun h => ?_,
    ((Nat.coprime_div_gcd_of_squarefree (hs _) (hr _).ne').coprime_dvd_right
      (Nat.gcd_dvd_right _ _)).symm.mul_right (Nat.coprime_of_lt_prime hw.ne' (by omega) hp).symm⟩
  have := List.le_sum_of_mem h
  omega

lemma mem_t {k x : ℕ} (h : x ∈ terms k) : ∃ m, 1 ≤ m ∧ m ≤ k+2 ∧ t m = x := by
  induction k with
  | zero =>
    obtain rfl | rfl : x = 2 ∨ x = 1 := by simpa [terms] using h
    exacts [⟨2, by simp, le_rfl, rfl⟩, ⟨1, le_rfl, by simp, rfl⟩]
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl | h
    · have hl (k) : (terms k).length = k+2 := by induction k <;> simp [terms, *]
      exact ⟨k+3, by omega, le_rfl, by simp [t, terms, hl]⟩
    · obtain ⟨m, h1, h2, h3⟩ := ih h
      exact ⟨m, h1, by omega, h3⟩

theorem OMA.solution : OMA.R_oeis_a281370_R1_H1_R1_H2_R1.H1 :=
  by
  intro B
  have hi : Function.Injective fun k => next (terms k) := .of_lt_imp_ne
    fun i j h (e : next (terms i) = next (terms j)) => (next_spec (terms j)).2.2.1
      (e ▸ monotone_nat_of_le_succ (f := fun k x => x ∈ terms k)
        (fun _ _ => List.mem_cons_of_mem _) h _ List.mem_cons_self)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hi.nat_tendsto_atTop.eventually_gt_atTop B)
  refine ⟨N, fun n hn r p hx hp hlt hf y hy ho => mem_t (k := n+1) ?_⟩
  by_contra hmiss
  have ha : (terms n).getD 0 1 ∈ terms n := by cases n <;> exact List.mem_cons_self
  have hd : 2 ∣ rad ((terms n).getD 0 1) := by
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hx ▸ (next_spec (terms n)).2.1)
    cases j with
    | zero =>
      have : next (terms n) ≤ p := Nat.sInf_le ⟨hp.pos, hj ▸ one_dvd p, fun h => hf _ h dvd_rfl,
        (hp.coprime_iff_not_dvd.mpr fun h => hf _ ha
          (h.trans ((Nat.gcd_dvd_left _ _).trans (Nat.prod_primeFactors_dvd _)))).symm⟩
      omega
    | succ j =>
      exact (dvd_pow_self 2 j.succ_ne_zero).trans (hj ▸ Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
  have h2 : rad (2^r) = 2 := by
    simp [rad, Nat.primeFactors_prime_pow (show r ≠ 0 by rintro rfl; exact hp.one_lt.not_gt hlt) Nat.prime_two]
  have h0 : (terms (n+1)).getD 0 1 = 2^r := hx
  have hw : (rad ((terms (n+1)).getD 0 1)).gcd (rad ((terms (n+1)).getD 1 1)) = 2 := by
    rw [h0, h2]
    exact Nat.gcd_eq_left hd
  have : next (terms (n+1)) ≤ y := by
    refine Nat.sInf_le ⟨ho.pos, ?_, hmiss, hw ▸ Nat.coprime_two_left.mpr ho⟩
    rw [hw, h0, h2]
    exact one_dvd _
  exact (hN (n+1) (by omega)).not_ge (this.trans hy)

end
