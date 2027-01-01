import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Step H2: an explicit non-Carmichael weak pseudoprime for every `n ≤ 152`

Let `P` be the product of the primes up to `prime(152) = 881`, `p = 14328·P + 1` and
`q = 2·14328·P + 1`; both are prime (Lucas certificates: `p - 1` and `q - 1` factor into
primes at most `881` and the factors of `14328`). Put `K = p q`.

* `p - 1 ∣ K - 1`, and every prime `b ≤ 881` is a square modulo `q` (since `q ≡ 1` modulo `8` and
  modulo every odd prime up to `881`), so `b ^ K ≡ b (mod K)`; this is checked directly for every
  prime `b ≤ 881` by binary modular exponentiation in the kernel.
* `K` is not a Carmichael number: `887 ^ K ≢ 887 (mod K)`.

Since `nthPrime n ≤ nthPrime 152 = 881` for `n ≤ 152`, the same `K` works for every such `n`.
-/

namespace OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1_R1_H2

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

def pp : ℕ := 716558505602050206019413468505910680922036992199514022817564611100439692150842031675417823439498347434604033355298427963606305457202263215156853548301329491969949636138475342760718034334315077278150278179511866935805246705949858048091041569306124510153488373876814482823802245545081846511963096527930063958832828190331045387322259339883540007028646917080615331611339558481

def qq : ℕ := 1433117011204100412038826937011821361844073984399028045635129222200879384301684063350835646878996694869208066710596855927212610914404526430313707096602658983939899272276950685521436068668630154556300556359023733871610493411899716096182083138612249020306976747753628965647604491090163693023926193055860127917665656380662090774644518679767080014057293834161230663222679116961

set_option maxRecDepth 100000 in
theorem pp_prime : pp.Prime :=
  lucas_cert pp 919 [2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem qq_prime : qq.Prime :=
  lucas_cert qq 977 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel)

/-- Fermat congruence for every prime base up to `881`. -/
def wcheck (B K : ℕ) : Bool :=
  (List.range (B + 1)).all fun b =>
    !(@decide b.Prime (Nat.decidablePrime' b)) || modPower b K K == b % K

set_option maxRecDepth 100000 in
theorem wcheck_ok : wcheck 881 (pp * qq) = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nthB : Nat.nth Nat.Prime 151 = 881 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 881) (by norm_num)
  have hc : Nat.count Nat.Prime 881 = 151 := by decide +kernel
  rw [hc] at h
  exact h

theorem Kpos : 0 < pp * qq := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem isTerm_K (n : ℕ) (hn : n ≤ 152) : isTerm (pp * qq) n := by
  refine ⟨⟨Nat.not_prime_mul (by decide +kernel) (by decide +kernel), by decide +kernel, ?_⟩, ?_⟩
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨_, hbB⟩, hbp⟩ := hb
    have hle : nthPrime n ≤ 881 := by
      unfold nthPrime
      rw [← nthB]
      exact Nat.nth_monotone Nat.infinite_setOfPred_prime (by omega)
    have hc := List.all_eq_true.mp wcheck_ok b (List.mem_range.mpr (by omega))
    have hdp : @decide b.Prime (Nat.decidablePrime' b) = true :=
      @decide_eq_true _ (Nat.decidablePrime' b) hbp
    rw [hdp, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    rw [← modPower_eq _ _ _ Kpos]
    exact hc
  · intro h
    have h1 := h 887
    rw [← modPower_eq _ _ _ Kpos] at h1
    exact absurd h1 (by decide +kernel)

end OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_oeis_a285549_R1_H1_R1_H1_R1_H1_R1.H2
  intro n
  intros
  exact ⟨_, OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1_R1_H2.isTerm_K n (by omega)⟩
