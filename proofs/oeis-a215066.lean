import OMAStatements.S_oeis_a215066
import Mathlib

/-!
# Proof of the OEIS A215066 conjectures

Let `θ = X * d/dX`, so that `θ^n X^c = c^n X^c`. Then `w m n` is the value at `1` of
`θ^n ∏_{k=1}^m (X^(2k-1) - 1)`, and that product is divisible by `(X - 1)^m`.
By induction on `n`, `w m n` is divisible by `m!` and vanishes for `n < m`.
Hence modulo `M` one can sum over `m < M`, and all three claims reduce to
identities between powers in `ZMod M`.
-/

namespace OMA.S_oeis_a215066
open Finset Polynomial

noncomputable def θ : Module.End ℤ ℤ[X] := LinearMap.mulLeft ℤ X * derivative

theorem eig (n c : ℕ) : (θ ^ n) (X ^ c) = (c : ℤ) ^ n • X ^ c := by
  have h : θ (X ^ c) = (c : ℤ) • X ^ c := by
    cases c <;> simp [θ] <;> ring
  exact Module.End.HasEigenvector.pow_apply
    ⟨Module.End.mem_eigenspace_iff.2 h, pow_ne_zero c X_ne_zero⟩ n

theorem key (n : ℕ) : ∀ (m : ℕ) (q : ℤ[X]),
    (m.factorial : ℤ) ∣ ((θ ^ n) ((X - 1) ^ m * q)).eval 1 ∧
    (n < m → ((θ ^ n) ((X - 1) ^ m * q)).eval 1 = 0) := by
  induction n with
  | zero => rintro (_ | m) q <;> simp
  | succ n ih =>
    rintro (_ | m) q
    · simp
    have h : θ ((X - 1) ^ (m + 1) * q) =
        (m + 1) • ((X - 1) ^ m * (X * q)) + (X - 1) ^ (m + 1) * (X * derivative q) := by
      simp [θ, derivative_pow]; ring
    obtain ⟨a, b⟩ := ih m (X * q)
    obtain ⟨c, d⟩ := ih (m + 1) (X * derivative q)
    rw [pow_succ θ, Module.End.mul_apply, h, map_add, map_nsmul, eval_add, eval_smul, nsmul_eq_mul]
    refine ⟨?_, fun hn => by rw [b (by omega), d (by omega)]; simp⟩
    rw [Nat.factorial_succ] at c ⊢
    push_cast at c ⊢
    exact dvd_add (mul_dvd_mul_left _ a) c

theorem dvd_w (m n : ℕ) : (m.factorial : ℤ) ∣ w m n ∧ (n < m → w m n = 0) := by
  have e : ((θ ^ n) (∏ k ∈ Icc 1 m, (X ^ (2 * k - 1) - 1))).eval 1 = w m n := by
    simp only [sub_eq_add_neg (X ^ _ : ℤ[X]), prod_add, map_sum, eval_finsetSum]
    refine sum_congr rfl fun t ht => ?_
    rw [prod_pow_eq_pow_sum, prod_const, card_sdiff_of_subset (mem_powerset.1 ht), Nat.card_Icc,
      Nat.add_sub_cancel, mul_comm, show (-1 : ℤ[X]) ^ (m - t.card) = C ((-1) ^ (m - t.card)) by simp,
      ← smul_eq_C_mul, map_smul, eig, eval_smul, eval_smul, eval_pow, eval_X, one_pow, smul_eq_mul,
      smul_eq_mul, mul_one, Nat.cast_sum]
    congr 2
    exact sum_congr rfl fun k hk => by have := (mem_Icc.1 (mem_powerset.1 ht hk)).1; omega
  obtain ⟨q, hq⟩ : (X - 1 : ℤ[X]) ^ m ∣ ∏ k ∈ Icc 1 m, (X ^ (2 * k - 1) - 1) := by
    simpa using prod_dvd_prod_of_dvd (s := Icc 1 m) (fun _ => (X - 1 : ℤ[X])) _
      fun k _ => sub_one_dvd_pow_sub_one X (2 * k - 1)
  rw [← e, hq]
  exact key n m q

theorem red (M N L : ℕ) (hM : 0 < M) (h : ∀ x : ZMod M, x ^ N = x ^ L) : a N ≡ a L [ZMOD M] := by
  have hs (n : ℕ) : (a n : ZMod M) = ∑ m ∈ range M, (w m n : ZMod M) := by
    rw [a, Int.cast_sum, sum_subset (range_mono (by omega : n + 1 ≤ n + 1 + M)),
      sum_subset (range_mono (by omega : M ≤ n + 1 + M))]
    · intro m _ hm
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact (Int.natCast_dvd_natCast.2 (Nat.dvd_factorial hM (by simpa using hm))).trans (dvd_w m n).1
    · intro m _ hm
      rw [(dvd_w m n).2 (by simpa using hm), Int.cast_zero]
  rw [← ZMod.intCast_eq_intCast_iff, hs, hs]
  refine sum_congr rfl fun m _ => ?_
  simp only [w, Int.cast_sum, Int.cast_mul, Int.cast_pow, h]

end OMA.S_oeis_a215066

theorem OMA.solution : type_of% @OMA.S_oeis_a215066.main := by
  refine ⟨fun p n r hp hn hr => ?_, fun p n hp hn => ?_, fun k hk => ⟨k, fun n hn => ?_⟩⟩
  · refine OMA.S_oeis_a215066.red _ _ _ (pow_pos hp.pos r) fun x => ?_
    obtain ⟨c, rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
    have h := dvd_sub_pow_of_dvd_sub (Int.prime_dvd_pow_self_sub hp c) s
    rw [← pow_mul, ← pow_succ', dvd_sub_comm, ← Nat.cast_pow,
      ← ZMod.intCast_eq_intCast_iff_dvd_sub, Int.cast_pow, Int.cast_pow] at h
    rw [mul_comm, pow_mul, h, ← pow_mul, mul_comm, Nat.add_sub_cancel]
  · have := Fact.mk hp
    refine OMA.S_oeis_a215066.red _ _ _ hp.pos fun x => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show m + 1 + (p - 1) = m + p by have := hp.pos; omega, pow_add, ZMod.pow_card, pow_succ]
  · have : NeZero k := ⟨by omega⟩
    refine OMA.S_oeis_a215066.red _ _ _ hk fun x => ?_
    obtain ⟨c, rfl⟩ := ZMod.natCast_zmod_surjective x
    rw [← Nat.cast_pow, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm, Nat.modEq_iff_dvd,
      Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
    intro p e hp he
    rw [← Int.natCast_dvd, ← Nat.modEq_iff_dvd]
    by_cases h : p ∣ c
    · have h1 (j) (hj : n ≤ j) : c ^ j ≡ 0 [MOD p ^ e] :=
        Nat.modEq_zero_iff_dvd.2 ((pow_dvd_pow_of_dvd h e).trans (pow_dvd_pow c
          ((Nat.lt_pow_self hp.one_lt).le.trans ((Nat.le_of_dvd hk he).trans (hn.trans hj)))))
      exact (h1 _ le_rfl).trans (h1 _ (by omega)).symm
    · have h1 := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.2 h).symm.pow_right e)
      obtain ⟨t, ht⟩ := Nat.totient_dvd_of_dvd he
      rw [pow_add c n, ht, pow_mul c (Nat.totient _)]
      simpa using (((h1.pow t).mul_left (c ^ n)).symm)
