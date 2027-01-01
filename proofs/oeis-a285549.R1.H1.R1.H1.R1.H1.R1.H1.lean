import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Step H1: an explicit non-Carmichael weak pseudoprime for every `n ≤ 77`

Let `P` be the product of the primes up to `prime(77) = 389`, `p = 1052·P + 1` and
`q = 2·1052·P + 1`; both are prime (Lucas certificates: `p - 1` and `q - 1` factor into
primes at most `389` and the factors of `1052`). Put `K = p q`.

* `p - 1 ∣ K - 1`, and every prime `b ≤ 389` is a square modulo `q` (since `q ≡ 1` modulo `8` and
  modulo every odd prime up to `389`), so `b ^ K ≡ b (mod K)`; this is checked directly for every
  prime `b ≤ 389` by binary modular exponentiation in the kernel.
* `K` is not a Carmichael number: `401 ^ K ≢ 401 (mod K)`.

Since `nthPrime n ≤ nthPrime 77 = 389` for `n ≤ 77`, the same `K` works for every such `n`.
-/

namespace OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1_R1_H1

open OMA.S_oeis_a285549

def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

theorem mem_factors {q : ℕ} (hq : q.Prime) (fs : List ℕ)
    (hf : ∀ d ∈ fs, Nat.Prime d) (h : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

theorem lucas_cert (N a : ℕ) (fs : List ℕ) (hN : 1 < N)
    (hprod : fs.prod = N - 1) (hf : ∀ d ∈ fs, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : fs.all (fun q => decide (modPower a ((N - 1) / q) N ≠ 1)) = true) :
    N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_factors hq fs hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    have hne := of_decide_eq_true ((List.all_eq_true.mp hrest) q hmem)
    exact hne (by simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt hN] using hcong)

theorem modPower_eq (a n m : ℕ) (hm : 0 < m) : modPower a n m = a ^ n % m := by
  have h := cast_modPower a n m
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (modPower_lt a n m hm)] at h

theorem allPrime {fs : List ℕ}
    (h : fs.all (fun d => @decide d.Prime (Nat.decidablePrime' d)) = true) :
    ∀ d ∈ fs, d.Prime := by
  intro d hd
  exact @of_decide_eq_true _ (Nat.decidablePrime' d) (List.all_eq_true.mp h d hd)

def pp : ℕ := 269523494765832042469262349237025922515507223118989344688399932542049025208377169893391105904403776254033802263913932542237235661534811502404915764290747673631641

def qq : ℕ := 539046989531664084938524698474051845031014446237978689376799865084098050416754339786782211808807552508067604527827865084474471323069623004809831528581495347263281

set_option maxRecDepth 100000 in
theorem pp_prime : pp.Prime :=
  lucas_cert pp 491 [2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem qq_prime : qq.Prime :=
  lucas_cert qq 599 [2, 2, 2, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Fermat congruence for every prime base up to `389`. -/
def wcheck (B K : ℕ) : Bool :=
  (List.range (B + 1)).all fun b =>
    !(@decide b.Prime (Nat.decidablePrime' b)) || modPower b K K == b % K

set_option maxRecDepth 100000 in
theorem wcheck_ok : wcheck 389 (pp * qq) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nthB : Nat.nth Nat.Prime 76 = 389 := by
  have h : Nat.count Nat.Prime 389 = 76 := by decide +kernel
  rw [← h]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem Kpos : 0 < pp * qq := by decide +kernel

set_option maxRecDepth 100000 in
theorem isTerm_K (n : ℕ) (hn : n ≤ 77) : isTerm (pp * qq) n := by
  refine ⟨⟨Nat.not_prime_mul (by decide +kernel) (by decide +kernel), by decide +kernel, ?_⟩, ?_⟩
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨_, hbB⟩, hbp⟩ := hb
    have hle : nthPrime n ≤ 389 := by
      unfold nthPrime
      rw [← nthB]
      exact Nat.nth_monotone Nat.infinite_setOf_prime (by omega)
    have hc := List.all_eq_true.mp wcheck_ok b (List.mem_range.mpr (by omega))
    have hdp : @decide b.Prime (Nat.decidablePrime' b) = true :=
      @decide_eq_true _ (Nat.decidablePrime' b) hbp
    rw [hdp, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    rw [← modPower_eq _ _ _ Kpos]
    exact hc
  · intro h
    have h1 := h 401
    rw [← modPower_eq _ _ _ Kpos] at h1
    exact absurd h1 (by decide +kernel)

end OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H1_R1.H1
  intro n
  intros
  exact ⟨_, OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1_R1_H1.isTerm_K n (by omega)⟩
