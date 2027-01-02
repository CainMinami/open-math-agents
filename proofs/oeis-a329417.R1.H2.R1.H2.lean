import OMAReductions.R_oeis_a329417_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a329417_R1_H2_R1.H2 := by
  intro n _ hn hnp hcard hg
  have nsq : Squarefree n := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro x hx hxx
    have hxn : x ∣ n := (Dvd.intro x rfl).trans hxx
    obtain ⟨h1, -⟩ := hg x hx hxn
    have h2 : x ∣ n / x := Nat.dvd_div_of_mul_dvd hxx
    have hpos : 0 < n / x := Nat.div_pos (Nat.le_of_dvd (by omega) hxn) hx.pos
    have h3 : x ∣ n / x - (n / x - 1) := Nat.dvd_sub h2 h1
    rw [show n / x - (n / x - 1) = 1 by omega] at h3
    exact hx.one_lt.ne' (Nat.dvd_one.mp h3)
  have hprod := Nat.prod_primeFactors_of_squarefree nsq
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 by omega) with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    rw [h0, Finset.prod_empty] at hprod
    omega
  · obtain ⟨p, hs⟩ := Finset.card_eq_one.mp h1
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
    rw [hs, Finset.prod_singleton] at hprod
    exact hnp (hprod ▸ hp)
  · obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp h2
    have hx : x.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
    have hy : y.Prime := Nat.prime_of_mem_primeFactors (by rw [hs]; simp)
    rw [hs, Finset.prod_pair hxy] at hprod
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · obtain ⟨hd, -⟩ := hg y hy (hprod ▸ dvd_mul_left y x)
      rw [← hprod, Nat.mul_div_cancel x hy.pos] at hd
      have := Nat.le_of_dvd (by have := hx.two_le; omega) hd
      omega
    · obtain ⟨hd, -⟩ := hg x hx (hprod ▸ dvd_mul_right x y)
      rw [← hprod, Nat.mul_div_cancel_left y hx.pos] at hd
      have := Nat.le_of_dvd (by have := hy.two_le; omega) hd
      omega
