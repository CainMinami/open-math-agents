import OMAStatements.S_oeis_a202057_c2

open OMA.S_oeis_a202057_c2

/-!
取 https://oeis.org/A200656/b200656.txt 第 174 项。对应的参数 u 恰为 98，
因此即使指定根式本身为 √98，也不需要更换生成元。
-/

private theorem point174 :
    primaryExtremal 831993142 23998252567652 147960626184 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨m, hm, hx, hy, _⟩
  have h : m ^ 2 ∣ Nat.gcd 831993142 23998252567652 :=
    Nat.dvd_gcd hx ((pow_dvd_pow m (by decide : 2 ≤ 3)).trans hy)
  rw [show Nat.gcd 831993142 23998252567652 = 2 by decide] at h
  have hlow : 2 ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
  have hupp := Nat.le_of_dvd (by decide : 0 < 2) h
  omega

private theorem parameter98 :
    danilovPoint 831993142 23998252567652 147960626184 98 := by
  refine ⟨20382 / 7, 28874, ?_⟩
  norm_num

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a202057_c2.main) := by
  intro conjecture
  have hns : ¬ ∃ n : ℕ, n ^ 2 = 98 := by
    rintro ⟨n, hn⟩
    rcases le_or_gt n 9 with h | h
    · have := Nat.pow_le_pow_left h 2
      omega
    · have : 10 ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left h 2
      omega
  have hext : mordellExtension 98 := by
    refine ⟨_, _, _, point174, 1, one_ne_zero, ?_⟩
    simpa using parameter98
  have hlist := (conjecture 98 (by decide) hns).mp hext
  have h7 := hlist.2 7 (by decide) (by decide)
  norm_num at h7
