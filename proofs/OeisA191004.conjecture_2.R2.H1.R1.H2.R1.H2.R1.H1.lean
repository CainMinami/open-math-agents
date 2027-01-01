import OMAReductions.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1_H2_R1

-- Step OeisA191004.conjecture_2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA191004.conjecture_2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ m : ℕ, 728 < m → m ≤ 1456 → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →     ((Finset.Icc 2 (m / 2)).filter fun q =>       q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty

-- Source: https://oeis.org/A191004
-- Related interval: @koganei, https://github.com/lefttosolve2/open-math-agents/pull/403551

-- 729 + 2i に対する素数 q を下位から7ビットずつ格納し、例外の1105には0を置く。
private def witness (i : ℕ) : ℕ :=
  (0x40c1050e0c1070608182040c10d0e2c2c306089851a0c1111abc38d0a2c1820a1c1820e0c11f0608f91264c88d3e2c68d161c9850e0c10506081071614383040c10206082830408383040c1023e5c6871614983044c28d060838d0a1c1820a0c1020e0c11306081820e3428b0608287060838304341824a146830414f83041c285060811f163498b0e4c2870608383042c1820a1c1820e0c1000608182040c10d1a2c39f0a1c1820a0c1020e1428304089850e0c10506081070a14182044c182060838d0a1c182160c1050e0c1070608683040c10b0e5c2870608383044c182060828d06092852e0c105260c103042c68b161c5850e0c1030408182161c5850e0c10304081821a1c5851a0c1070a14182040c1020e14283040838b0a7c1821a14583044c3910a4c182060828d06081821a0c1054a0c103041c1821a0c105 >>> (7 * i)) % 128

-- smallPrime は素数判定を短い表に分離する。
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem small_checked : ∀ q ∈ smallPrimes, Nat.Prime q := by
  decide +kernel

private theorem large_prime {p : ℕ} (hp : 38 < p ∧ p < 39 * 39 ∧ Nat.gcd p (Nat.factorial 38) = 1) :
    p.Prime := by
  refine (Nat.prime_def_le_sqrt).mpr ⟨by omega, ?_⟩
  intro d hd hs hdp
  have hs' : p.sqrt < 39 := Nat.sqrt_lt.mpr hp.2.1
  have hdf : d ∣ Nat.factorial 38 := Nat.dvd_factorial (by omega) (by omega)
  have hd1 := Nat.dvd_gcd hdp hdf
  rw [hp.2.2] at hd1
  have := Nat.le_of_dvd (by decide : 0 < 1) hd1
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem checked : ∀ i : Fin 364,
    let m := 729 + 2 * i.val
    let q := witness i.val
    let p := m - 2 * q
    m ≠ 1105 → (2 ≤ q ∧ q ≤ m / 2) ∧ q ∈ smallPrimes ∧
      (38 < p ∧ p < 39 * 39 ∧ Nat.gcd p (Nat.factorial 38) = 1) ∧ Nat.gcd q m = 1 := by
  decide +kernel


theorem OMA.solution : OMA.R_OeisA191004_conjecture_2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  intro m hlo hhi hodd hnot
  have hpar := Nat.odd_iff.mp hodd
  have hn : m ≠ 1105 := by
    intro heq
    exact hnot (by rw [heq]; decide)
  let i : Fin 364 := ⟨(m - 729) / 2, by omega⟩
  have hm : 729 + 2 * i.val = m := by dsimp [i]; omega
  have h := checked i
  dsimp only at h
  rw [hm] at h
  obtain ⟨hr, hq, hp, hc⟩ := h hn
  exact ⟨witness i.val, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr hr, small_checked _ hq, large_prime hp, hc⟩⟩
