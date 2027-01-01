import OMAReductions.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a263977.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a263977.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ d q : ℕ, 1200 < d → d ≤ 2400 → 300 < d → Even d → q.Prime →     (∃ p : ℕ, p.Prime ∧ ((d * q) ^ 2 + p ^ 2).Prime) →     ∃ p : ℕ, p.Prime ∧ (d ^ 2 + p ^ 2).Prime

-- Source: https://oeis.org/A263977
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/405035
-- Credit: @qwe75983 with OpenAI Codex (prime_of_test, adapted to the new bounds)

namespace SquarePrime

private theorem prime_of_test {m : ℕ} (lo : 2 ≤ m) (hi : m < 2405 ^ 2)
    (hg : Nat.gcd m (Nat.factorial 2404) = 1) : m.Prime := by
  by_contra bad
  have small : m.minFac ≤ 2404 := by
    by_contra! big
    have := (Nat.pow_le_pow_left (show 2405 ≤ m.minFac by omega) 2).trans
      (Nat.minFac_sq_le_self (by omega) bad)
    omega
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd m) (hp.dvd_factorial.mpr small)
  rw [hg] at hd
  exact hp.ne_one (Nat.dvd_one.mp hd)

-- 1202 + 2j に対応する素数を、下位から1バイトずつ並べる
private def witness (j : ℕ) : ℕ :=
  (0x0b170b1f0507050505072b07473b03110d0b05030307473d17130505052b0b11050503032b3d1d0707030b3d070d050b05030707130b0d2f1105050507030b0b030305051305070305050d0b070513050b251f050d03050529111307051f0d07050b1f2b070d131305070d1f051103051d050d0b051d0b030b0329052503170b1d1703031d05030d170513030b0d1f13071d050b1f250b073d0b071111131d0503050b050d1f350b050507430529431105471d110b0329050313111f1f0703111d471111070505030d052905071d25131d0711051d1f17070d130b251111130b070b051d05250317471d050d05052905170d1d05030d0d0b13050d111f1d2f11030b4f0d07050b1311070d0b3b03070d4f1d1703113b05250303130b070d05053d0711051f1d0703111d05070d030b29051125051f1707030505031f0313050507071d3d0503032929030d0305050303171d13430b070597050d05050b0317050b1f2b07110b1f030d072905030d253d13110b030513031103130b05072b291d170305470b0d1d0d0505030b0d1f0b2b07171f0b170b050b130303171d130703030b4f070705592905030713130503053b13050d03133b0307050b05050b05131d03250d130b051105590b110b051305071125050b0703070b050d07031f0b0d07030b052b030d1d050d0303133b110b0d050505030d0b130703050505050b03131f0507055913070305050505070d0b05030707130b2f0d11053d2b1d111d130d03110b0511030505050513110b3b0d0d111f0b070d031d05031303051d031f25050b050b071d13050b031f290313050b1d05071705130d >>> (8 * j)) % 256

private theorem blocks (b : Fin 10) : ∀ i : Fin 60,
    let j := 60 * b.val + i.val
    let p := witness j
    p.Prime ∧ p ≤ 151 ∧ Nat.gcd ((1202 + 2 * j) ^ 2 + p ^ 2) (Nat.factorial 2404) = 1 := by
  fin_cases b <;> decide +kernel

theorem bounded {d : ℕ} (lo : 1200 < d) (hi : d ≤ 2400) (even : Even d) :
    ∃ p ≤ 151, p.Prime ∧ (d ^ 2 + p ^ 2).Prime := by
  obtain ⟨k, hk⟩ := even
  let b : Fin 10 := ⟨(k - 601) / 60, by omega⟩
  let i : Fin 60 := ⟨(k - 601) % 60, by omega⟩
  let j := 60 * b.val + i.val
  let p := witness j
  have cert : p.Prime ∧ p ≤ 151 ∧ Nat.gcd ((1202 + 2 * j) ^ 2 + p ^ 2) (Nat.factorial 2404) = 1 :=
    blocks b i
  rw [show 1202 + 2 * j = d by dsimp [j, b, i]; omega] at cert
  obtain ⟨hp, bound, hg⟩ := cert
  have h₁ := Nat.pow_le_pow_left (show 1201 ≤ d by omega) 2
  have h₂ := Nat.pow_le_pow_left hi 2
  have h₃ := Nat.pow_le_pow_left bound 2
  exact ⟨p, bound, hp, prime_of_test (by omega) (by omega) hg⟩

end SquarePrime

theorem OMA.solution : OMA.R_oeis_a263977_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro d q lo hi _ even _ _
  obtain ⟨p, _, hp, h⟩ := SquarePrime.bounded lo hi even
  exact ⟨p, hp, h⟩
