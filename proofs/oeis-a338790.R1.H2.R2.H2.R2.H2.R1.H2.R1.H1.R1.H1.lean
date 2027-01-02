import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! Any five distinct prime factors already have product at least 2310. -/

private lemma fiveFactors (n : ℕ) (hn : 0 < n) (hc : 5 ≤ n.primeFactors.card) :
    2310 ≤ n := by
  obtain ⟨s, hs, he⟩ := Finset.exists_subset_card_eq hc
  let f := s.orderEmbOfFin he
  have hp (i : Fin 5) : (f i).Prime :=
    Nat.prime_of_mem_primeFactors (hs (s.orderEmbOfFin_mem he i))
  have h0 : 2 ≤ f 0 := (hp 0).two_le
  have h1 : 3 ≤ f 1 := Nat.succ_le_of_lt (h0.trans_lt (f.strictMono (by decide : (0:Fin 5) < 1)))
  have step (x a b : ℕ) (hx : x.Prime) (hl : a < x)
      (h : ∀ y : Fin b, a < y.val → ¬ y.val.Prime) : b ≤ x :=
    le_of_not_gt fun he => h ⟨x,he⟩ hl hx
  have h2 := step (f 2) 3 5 (hp 2) (h1.trans_lt (f.strictMono (by decide))) (by decide)
  have h3 := step (f 3) 5 7 (hp 3) (h2.trans_lt (f.strictMono (by decide))) (by decide)
  have h4 := step (f 4) 7 11 (hp 4) (h3.trans_lt (f.strictMono (by decide))) (by decide)
  have hd : (∏ p ∈ s, p) ∣ n :=
    (Finset.prod_dvd_prod_of_subset s n.primeFactors (fun p => p) hs).trans
      (Nat.prod_primeFactors_dvd n)
  rw [← s.map_orderEmbOfFin_univ he, Finset.prod_map] at hd
  change (∏ i : Fin 5, f i) ∣ n at hd
  refine le_trans ?_ (Nat.le_of_dvd hn hd)
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  exact Nat.mul_le_mul h0 (Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3 h4)))

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro n hl hu _ hc
  have := fiveFactors n (by omega) hc
  omega
