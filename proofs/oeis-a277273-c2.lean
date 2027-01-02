import OMAStatements.S_oeis_a277273_c2

open OMA.S_oeis_a277273_c2 ArithmeticFunction

private theorem primeSigma {p : ℕ} (hp : p.Prime) :
    sigma 1 p = 1 + p ∧ sigma 0 p = 2 := by
  constructor
  · simpa [Finset.sum_range_succ] using sigma_one_apply_prime_pow (i := 1) hp
  · simpa using sigma_zero_apply_prime_pow (i := 1) hp

private theorem memberOfGood (p : ℕ) (h : Good p) :
    InSeq ((p + 2) * (3 * p + 2)) := by
  obtain ⟨a,b,c,d⟩ := h
  have hp := a.pos
  have e := (Nat.coprime_primes b c).mpr (by omega)
  have f := (Nat.coprime_primes a d).mpr (by omega)
  have sub : (p + 2) * (3 * p + 2) - 2 * 2 = p * (3 * p + 8) := by
    apply Nat.sub_eq_of_eq_add
    ring
  refine ⟨by positivity, ?_⟩
  rw [← sigma_zero_apply, (isMultiplicative_sigma (k := 0)).map_mul_of_coprime e,
    (primeSigma b).2, (primeSigma c).2, sub,
    isMultiplicative_sigma.map_mul_of_coprime e,
    isMultiplicative_sigma.map_mul_of_coprime f,
    (primeSigma a).1, (primeSigma b).1, (primeSigma c).1, (primeSigma d).1]
  ring

private theorem many (H : Dickson) : {p : ℕ | Good p}.Infinite := by
  have h := H [(1,0),(1,2),(3,2),(3,8)] (by simp) (by
    intro q hq
    have avoid : ∀ m : ℕ, m.Prime → q ≠ m → ¬ q ∣ m := by
      intro m hm ne dvd
      exact ne (((Nat.dvd_prime hm).mp dvd).resolve_left hq.ne_one)
    by_cases small : q ≤ 17
    · refine ⟨197, ?_⟩
      norm_num
      repeat' first | constructor | apply avoid <;> [norm_num; omega]
    · refine ⟨3, ?_⟩
      norm_num
      repeat' first | constructor | apply avoid <;> [norm_num; omega])
  simpa [Good] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a277273_c2.main := by
  refine ⟨memberOfGood, ?_, fun H => ⟨many H, ?_⟩⟩
  · have term (p : ℕ) (h : Good p) :=
      And.intro (memberOfGood p h)
        (show ∃ n : ℕ, Good n ∧ (p + 2) * (3 * p + 2) = (n + 2) * (3 * n + 2)
          from ⟨p,h,rfl⟩)
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact term 3 (by norm_num [Good])
    · exact term 5 (by norm_num [Good])
    · exact term 17 (by norm_num [Good])
    · exact term 197 (by norm_num [Good])
    · exact term 1427 (by norm_num [Good])
    · exact term 1667 (by norm_num [Good])
    · exact term 2087 (by norm_num [Good])
    · exact term 4157 (by norm_num [Good])
  · apply Set.infinite_iff_exists_gt.mpr
    intro n
    obtain ⟨p,hp,lt⟩ := Set.infinite_iff_exists_gt.mp (many H) n
    exact ⟨_, ⟨memberOfGood p hp, p, hp, rfl⟩, by nlinarith⟩
