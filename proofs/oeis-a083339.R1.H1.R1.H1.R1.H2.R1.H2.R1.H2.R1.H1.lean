import OMAReductions.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a083339.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083339.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ n p : ℕ, 1200 < n → n ≤ 2400 → p.Prime → Odd p → p ∣ n → p < n → n % 4 = p % 4 →     ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p + q + r = n

-- 4 * (i + 1) を二つの素数の和にする一方の候補を、下位から1件1バイトで格納する。
private def summand (i : ℕ) : ℕ :=
  (0x70303050303051f0b070305050703070317110d0b05030b070303050703070303110d11050d050503170b0703070305052b2f110d2f0513170b070307030b0503030503110b07030d13050b070305030b0703050b07030d13050b07030b0703050d05050303052505070317110d0b0503110b0703133d0b07030507030b07030b0503030507030d4305110d11051f050d13050b07030b0703050703110d2f05070305070307030b05030b07030b0503031713110b0703050703131f0b0703110507030703030703030d0d05050d05051305070303050d11052b050d1f050d130507030305031d050d11050703051305070303052b0b0703290513170b07030703050703291d1f1d110d110507030d0d050503030503050503110d13050b07030b07030503050703030b07030703050703110513050b07031713290b07030507030703050703030513170b070305030b0503110507030b07030703030b0703054905070305051f0b070305070303070311050d05051f110d0d050503030d0d050503030d13050b070305030b05030b07031705130b070303070303050d050507030513050b07030703110513050703030b0703070305050317050d0b0503030507030703050b070305030507032f050703110d0b05030b070305050d05051f050d0d050503030703050507030b07030b07030703030703050507030513050703030b070305130b070303051f0b07030b0503030503050703050b0703070303050d17050d0b0503030b070307030505070305030b05030505130b070303050303070305050703050703070305050303050305050303050302 >>> (8 * i)) % 256

-- 2400以下の合成数には49以下の約数があるので、49!との最大公約数で検査できる。
private def primeTest (m : ℕ) : Bool :=
  if m ≤ 49 then decide m.Prime
  else decide (m ≤ 2400 ∧ Nat.gcd m (Nat.factorial 49) = 1)

private theorem prime_of_test {m : ℕ} (h : primeTest m = true) : m.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · obtain ⟨hm, hg⟩ := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hs hdvd
    have hs49 : Nat.sqrt m < 49 := Nat.sqrt_lt.mpr (by omega)
    have hd49 : d ≤ 49 := hs.trans hs49.le
    have hgcd := Nat.dvd_gcd hdvd (Nat.dvd_factorial (by omega : 0 < d) hd49)
    rw [hg] at hgcd
    have := Nat.le_of_dvd Nat.one_pos hgcd
    omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
private theorem pairs : ∀ i : Fin 600,
    summand i.val ≤ 4 * (i.val + 1) ∧
    primeTest (summand i.val) = true ∧
    primeTest (4 * (i.val + 1) - summand i.val) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a083339_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p _ hn _ _ _ hp hmod
  let i := (n - p) / 4 - 1
  have hi : i < 600 := by dsimp [i]; omega
  have he : n - p = 4 * (i + 1) := by dsimp [i]; omega
  obtain ⟨hle, hq, hr⟩ := pairs ⟨i, hi⟩
  refine ⟨summand i, 4 * (i + 1) - summand i, prime_of_test hq, prime_of_test hr, ?_⟩
  change summand i ≤ 4 * (i + 1) at hle
  omega
