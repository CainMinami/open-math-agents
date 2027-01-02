import OMAReductions.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

/-!
# Simple prime factors for the small exponents in Erdős 936

For each admissible prime p up to 150, a prime t divides 2^(3*p)+1 exactly
once and misses 2^p+1. This gives a simple factor of the complementary
factor independently of the cube hypothesis.
-/

-- Credit: @Qwert-ly

namespace Erdos936SmallFactors

-- The bit budget k bounds the exponent by 2^k. Each step squares the
-- result of one recursive call and includes the base for an odd exponent.
private noncomputable def powMod (a m k : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 1)
    (fun _ f e => (f (e / 2) ^ 2 * a ^ (e % 2)) % m) k

private theorem powMod_spec (a m k e : ℕ) (he : e < 2 ^ k) :
    (powMod a m k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    rw [pow_zero] at he
    have he0 : e = 0 := by omega
    subst e
    change ((1 : ℕ) : ZMod m) = (a : ZMod m) ^ 0
    rw [Nat.cast_one, pow_zero]
  | succ k ih =>
    rw [pow_succ] at he
    have hh : e / 2 < 2 ^ k := by omega
    change (((powMod a m k (e / 2) ^ 2 * a ^ (e % 2)) % m : ℕ) : ZMod m) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ih _ hh,
      ← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega]

private theorem pow_eq_one_iff (a m k e : ℕ) (he : e < 2 ^ k) :
    (a : ZMod m) ^ e = 1 ↔ powMod a m k e % m = 1 % m := by
  rw [← ZMod.natCast_eq_natCast_iff', powMod_spec a m k e he, Nat.cast_one]

-- The product check keeps repeated factors, so every prime divisor of
-- n-1 is covered by one of the smaller-exponent tests.
private theorem lucas (n a k : ℕ) (qs : List ℕ)
    (hsize : n - 1 < 2 ^ k) (hprod : qs.prod = n - 1)
    (hfull : powMod a n k (n - 1) % n = 1 % n)
    (htests : ∀ q ∈ qs, Nat.Prime q ∧ powMod a n k ((n - 1) / q) % n ≠ 1 % n) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) ((pow_eq_one_iff a n k _ hsize).mpr hfull)
  intro q hq hd
  rw [← hprod] at hd
  have hmem : q ∈ qs := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (htests r hr).1.prime) hd
  have hsmall := lt_of_le_of_lt (Nat.div_le_self (n - 1) q) hsize
  exact fun h => (htests q hmem).2 ((pow_eq_one_iff a n k _ hsmall).mp h)

private theorem emptyTests (P : ℕ → Prop) : (∀ q ∈ ([] : List ℕ), P q) ↔ True :=
  iff_true_intro (List.forall_mem_nil P)

private theorem prime2 : Nat.Prime 2 := by norm_num

private theorem prime3 : Nat.Prime 3 := by norm_num

private theorem prime5 : Nat.Prime 5 := by norm_num

private theorem prime7 : Nat.Prime 7 := by norm_num

private theorem prime11 : Nat.Prime 11 := by norm_num

private theorem prime13 : Nat.Prime 13 := by norm_num

private theorem prime17 : Nat.Prime 17 := by norm_num

private theorem prime19 : Nat.Prime 19 := by norm_num

private theorem prime23 : Nat.Prime 23 := by norm_num

private theorem prime31 : Nat.Prime 31 := by norm_num

private theorem prime37 : Nat.Prime 37 := by norm_num

private theorem prime43 : Nat.Prime 43 := by norm_num

private theorem prime47 : Nat.Prime 47 := by norm_num

private theorem prime59 : Nat.Prime 59 := by norm_num

private theorem prime67 : Nat.Prime 67 := by norm_num

private theorem prime71 : Nat.Prime 71 := by norm_num

private theorem prime79 : Nat.Prime 79 := by norm_num

private theorem prime83 : Nat.Prime 83 := by norm_num

private theorem prime103 : Nat.Prime 103 := by norm_num

private theorem prime107 : Nat.Prime 107 := by norm_num

private theorem prime127 : Nat.Prime 127 := by norm_num

private theorem prime131 : Nat.Prime 131 := by norm_num

private theorem prime139 : Nat.Prime 139 := by norm_num

private theorem prime241 : Nat.Prime 241 := by norm_num

private theorem prime331 : Nat.Prime 331 := by norm_num

private theorem prime431 : Nat.Prime 431 := by norm_num

private theorem prime563 : Nat.Prime 563 := by norm_num

private theorem prime571 : Nat.Prime 571 := by norm_num

private theorem prime619 : Nat.Prime 619 := by
  refine lucas 619 2 10 [2, 3, 103]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime103]
  decide +kernel

private theorem prime647 : Nat.Prime 647 := by
  refine lucas 647 5 10 [2, 17, 19]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime17, prime19]
  decide +kernel

private theorem prime787 : Nat.Prime 787 := by
  refine lucas 787 2 10 [2, 3, 131]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime131]
  decide +kernel

private theorem prime1033 : Nat.Prime 1033 := by
  refine lucas 1033 5 11 [2, 2, 2, 3, 43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime43]
  decide +kernel

private theorem prime1987 : Nat.Prime 1987 := by
  refine lucas 1987 2 11 [2, 3, 331]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime331]
  decide +kernel

private theorem prime2011 : Nat.Prime 2011 := by
  refine lucas 2011 3 11 [2, 3, 5, 67]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime5, prime67]
  decide +kernel

private theorem prime3049 : Nat.Prime 3049 := by
  refine lucas 3049 11 12 [2, 2, 2, 3, 127]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime127]
  decide +kernel

private theorem prime5113 : Nat.Prime 5113 := by
  refine lucas 5113 19 13 [2, 2, 2, 3, 3, 71]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime71]
  decide +kernel

private theorem prime5419 : Nat.Prime 5419 := by
  refine lucas 5419 3 13 [2, 3, 3, 7, 43]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime7, prime43]
  decide +kernel

private theorem prime13099 : Nat.Prime 13099 := by
  refine lucas 13099 3 14 [2, 3, 37, 59]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime37, prime59]
  decide +kernel

private theorem prime129401 : Nat.Prime 129401 := by
  refine lucas 129401 3 17 [2, 2, 2, 5, 5, 647]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime5, prime647]
  decide +kernel

private theorem prime154723 : Nat.Prime 154723 := by
  refine lucas 154723 7 18 [2, 3, 107, 241]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime107, prime241]
  decide +kernel

private theorem prime258803 : Nat.Prime 258803 := by
  refine lucas 258803 2 18 [2, 129401]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime129401]
  decide +kernel

private theorem prime441187 : Nat.Prime 441187 := by
  refine lucas 441187 12 19 [2, 3, 23, 23, 139]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime23, prime139]
  decide +kernel

private theorem prime647011 : Nat.Prime 647011 := by
  refine lucas 647011 7 20 [2, 3, 3, 5, 7, 13, 79]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime5, prime7, prime13, prime79]
  decide +kernel

private theorem prime1681003 : Nat.Prime 1681003 := by
  refine lucas 1681003 11 21 [2, 3, 3, 47, 1987]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime47, prime1987]
  decide +kernel

private theorem prime529510939 : Nat.Prime 529510939 := by
  refine lucas 529510939 3 29 [2, 3, 11, 31, 258803]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime11, prime31, prime258803]
  decide +kernel

private theorem prime9202419446683 : Nat.Prime 9202419446683 := by
  refine lucas 9202419446683 7 44 [2, 3, 7, 11, 23, 43, 83, 431, 563]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  simp only [List.forall_mem_cons, emptyTests, true_and, and_true,
    prime2, prime3, prime7, prime11, prime23, prime43, prime83, prime431, prime563]
  decide +kernel

private theorem dvd_iff_powMod (m k e : ℕ) (he : e < 2 ^ k) :
    m ∣ 2 ^ e + 1 ↔ (powMod 2 m k e + 1) % m = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_add, Nat.cast_add, Nat.cast_pow, powMod_spec 2 m k e he]

private theorem factor (p : ℕ) :
    2 ^ (3 * p) + 1 = (2 ^ p + 1) * (2 ^ (2 * p) - 2 ^ p + 1) := by
  have h : 2 ^ p ≤ (2 : ℕ) ^ (2 * p) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  zify [h]
  rw [mul_comm 3 p, mul_comm 2 p, pow_mul, pow_mul]
  ring

private def HasFactor (p : ℕ) : Prop :=
  ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ (2 * p) - 2 ^ p + 1 ∧
    ¬ t ^ 2 ∣ 2 ^ (2 * p) - 2 ^ p + 1

private theorem witness (p t k : ℕ) (ht : t.Prime)
    (checks : 3 < t ∧ 3 * p < 2 ^ k ∧
      (powMod 2 t k (3 * p) + 1) % t = 0 ∧
      (powMod 2 (t ^ 2) k (3 * p) + 1) % (t ^ 2) ≠ 0 ∧
      (powMod 2 t k p + 1) % t ≠ 0) : HasFactor p := by
  obtain ⟨hgt, hbits, hd, hs, hleft⟩ := checks
  have hdiv := (dvd_iff_powMod t k (3 * p) hbits).mpr hd
  have hsq : ¬ t ^ 2 ∣ 2 ^ (3 * p) + 1 :=
    fun h => hs ((dvd_iff_powMod (t ^ 2) k (3 * p) hbits).mp h)
  have hmiss : ¬ t ∣ 2 ^ p + 1 :=
    fun h => hleft ((dvd_iff_powMod t k p (by omega)).mp h)
  rw [factor p] at hdiv hsq
  exact ⟨t, ht, hgt, (ht.dvd_mul.mp hdiv).resolve_left hmiss,
    fun h => hsq (dvd_mul_of_dvd_right h _)⟩

private theorem case7 : HasFactor 7 :=
  witness 7 5419 5 prime5419 (by decide +kernel)

private theorem case11 : HasFactor 11 :=
  witness 11 67 6 prime67 (by decide +kernel)

private theorem case19 : HasFactor 19 :=
  witness 19 571 6 prime571 (by decide +kernel)

private theorem case23 : HasFactor 23 :=
  witness 23 139 7 prime139 (by decide +kernel)

private theorem case31 : HasFactor 31 :=
  witness 31 529510939 7 prime529510939 (by decide +kernel)

private theorem case43 : HasFactor 43 :=
  witness 43 1033 8 prime1033 (by decide +kernel)

private theorem case47 : HasFactor 47 :=
  witness 47 1681003 8 prime1681003 (by decide +kernel)

private theorem case59 : HasFactor 59 :=
  witness 59 13099 8 prime13099 (by decide +kernel)

private theorem case67 : HasFactor 67 :=
  witness 67 2011 8 prime2011 (by decide +kernel)

private theorem case71 : HasFactor 71 :=
  witness 71 5113 8 prime5113 (by decide +kernel)

private theorem case79 : HasFactor 79 :=
  witness 79 647011 8 prime647011 (by decide +kernel)

private theorem case83 : HasFactor 83 :=
  witness 83 9202419446683 8 prime9202419446683 (by decide +kernel)

private theorem case103 : HasFactor 103 :=
  witness 103 619 9 prime619 (by decide +kernel)

private theorem case107 : HasFactor 107 :=
  witness 107 154723 9 prime154723 (by decide +kernel)

private theorem case127 : HasFactor 127 :=
  witness 127 3049 9 prime3049 (by decide +kernel)

private theorem case131 : HasFactor 131 :=
  witness 131 787 9 prime787 (by decide +kernel)

private theorem case139 : HasFactor 139 :=
  witness 139 441187 9 prime441187 (by decide +kernel)

private theorem candidates (j : ℕ) (hlo : 1 ≤ j) (hhi : j ≤ 36) :
    Nat.Prime (4 * j + 3) →
      4 * j + 3 ∈ [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139] := by
  interval_cases j <;> decide +kernel

end Erdos936SmallFactors

open Erdos936SmallFactors

theorem OMA.solution : OMA.R_Erdos936_erdos_936_variants_two_pow_add_one_R2_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro p hhi hp hlo hmod _
  have h := candidates (p / 4) (by omega) (by omega)
  rw [show 4 * (p / 4) + 3 = p by omega] at h
  have hm := h hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case7
  · exact case11
  · exact case19
  · exact case23
  · exact case31
  · exact case43
  · exact case47
  · exact case59
  · exact case67
  · exact case71
  · exact case79
  · exact case83
  · exact case103
  · exact case107
  · exact case127
  · exact case131
  · exact case139
