import OMAReductions.R_oeis_a285549_R1_H1_R1_H1_R1
import Mathlib

/-!
# Step H1: an explicit non-Carmichael weak pseudoprime for every `n ≤ 152`

Let `P` be the product of the primes up to `prime(152) = 881`, `p = 14328·P + 1` and
`q = 2·14328·P + 1`; both are prime (Lucas certificates: `p - 1` and `q - 1` factor into
primes at most `881` and the factors of `14328`). Put `K = p q`.

* `p - 1 ∣ K - 1`, and every prime `b ≤ 881` is a square modulo `q` (since `q ≡ 1` modulo `8` and
  modulo every odd prime up to `881`), so `b ^ K ≡ b (mod K)`; modulo `p` this is Fermat, and modulo `q` it is Euler's criterion:
  `b` is a square modulo `q` by quadratic reciprocity (`q ≡ 1 (mod 8)`, `q ≡ 1 (mod b)`).
* `K` is not a Carmichael number: `887 ^ K ≢ 887 (mod K)`.

Since `nthPrime n ≤ nthPrime 152 = 881` for `n ≤ 152`, the same `K` works for every such `n`.
-/

namespace OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1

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

theorem modPower_eq (a n m : ℕ) (hm : 0 < m) : modPower a n m = a ^ n % m := by
  have h := cast_modPower a n m
  rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (modPower_lt a n m hm)] at h

def allAt (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, i => f i && allAt f n (i+1)

def Seg (f : ℕ → Bool) (lo hi : ℕ) : Prop := ∀ i, lo ≤ i → i < hi → f i = true

theorem cert {f : ℕ → Bool} {n lo : ℕ} (h : allAt f n lo = true) : Seg f lo (lo+n) := by
  induction n generalizing lo with
  | zero => intro i h1 h2; omega
  | succ n ih =>
    simp only [allAt, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases e : i = lo
    · subst e; exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem join {f : ℕ → Bool} {lo mid hi : ℕ} (L : Seg f lo mid) (R : Seg f mid hi) :
    Seg f lo hi := by
  intro i l h
  by_cases m : i < mid
  · exact L i l m
  · exact R i (by omega) h

def isP (b : ℕ) : Bool := @decide b.Prime (Nat.decidablePrime' b)

theorem isP_of {b : ℕ} (h : b.Prime) : isP b = true := @decide_eq_true _ (Nat.decidablePrime' b) h

/-- Lucas condition at a prime divisor `b` of `N - 1`. -/
def fl (N a b : ℕ) : Bool := !isP b || !((N - 1) % b == 0) || !(modPower a ((N - 1) / b) N == 1)

/-- `b` divides `q - 1` at a prime `b`. -/
def fd (q b : ℕ) : Bool := !isP b || (q - 1) % b == 0

theorem euler_one (q b : ℕ) (hq : q.Prime) (hb : b.Prime) (hq8 : q % 8 = 1) (hbq : b < q)
    (hdiv : (q - 1) % b = 0) : (b : ZMod q) ^ ((q - 1) / 2) = 1 := by
  have := Fact.mk hq
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff b q).mp h
    exact absurd (Nat.le_of_dvd hb.pos hd) (by omega)
  have hsq : IsSquare (b : ZMod q) := by
    rcases hb.eq_two_or_odd' with rfl | hodd
    · have h := (ZMod.exists_sq_eq_two_iff (p := q) (by omega)).mpr (Or.inl hq8)
      simpa using h
    · have := Fact.mk hb
      have hb2 : b ≠ 2 := by
        rintro rfl
        exact absurd hodd (by decide)
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) hb2]
      have h1 : ((q : ℕ) : ZMod b) = 1 := by
        rw [show q = (q - 1) + 1 by omega, Nat.cast_add, Nat.cast_one,
          (ZMod.natCast_eq_zero_iff (q - 1) b).mpr (Nat.dvd_of_mod_eq_zero hdiv), zero_add]
      rw [h1]
      exact ⟨1, by simp⟩
  have h := (ZMod.euler_criterion q hb0).mp hsq
  rwa [show q / 2 = (q - 1) / 2 by omega] at h

theorem pseudo (p q b : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hbp : b < p)
    (hb0 : 0 < b) (h1 : p * q = (p - 1) * (q + 2) + 1) (h2 : p * q = (q - 1) / 2 * (2 * p + 1) + 1)
    (he' : (b : ZMod q) ^ ((q - 1) / 2) = 1) : b ^ (p * q) % (p * q) = b % (p * q) := by
  have := Fact.mk hp
  have := Fact.mk hq
  have hA : ((b ^ (p * q) : ℕ) : ZMod p) = (b : ZMod p) := by
    have hb : (b : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff b p).mp h
      exact absurd (Nat.le_of_dvd hb0 hd) (by omega)
    rw [Nat.cast_pow, h1, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hb, one_pow, one_mul]
  have hB : ((b ^ (p * q) : ℕ) : ZMod q) = (b : ZMod q) := by
    rw [Nat.cast_pow, h2, pow_succ, pow_mul, he', one_pow, one_mul]
  have c1 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hA
  have c2 := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hB
  exact (Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hpq)).mp ⟨c1, c2⟩

theorem allPrime {fs : List ℕ} (h : fs.all isP = true) : ∀ d ∈ fs, d.Prime := by
  intro d hd
  exact @of_decide_eq_true _ (Nat.decidablePrime' d) (List.all_eq_true.mp h d hd)

theorem lucas_cert2 (N a M : ℕ) (fs : List ℕ) (hN : 1 < N)
    (hprod : fs.prod = N - 1) (hf : ∀ d ∈ fs, Nat.Prime d) (hM : fs.all (· < M) = true)
    (hfirst : modPower a (N - 1) N = 1) (hseg : Seg (fl N a) 0 M) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_factors hq fs hf (hprod.symm ▸ hd)
    have hqM : q < M := of_decide_eq_true (List.all_eq_true.mp hM q hmem)
    have hc := hseg q (Nat.zero_le _) hqM
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    have h1 : modPower a ((N - 1) / q) N = 1 := by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hN] using hcong
    have hdv : (N - 1) % q = 0 := Nat.mod_eq_zero_of_dvd hd
    simp [fl, isP_of hq, hdv, h1] at hc

def pp : ℕ := 716558505602050206019413468505910680922036992199514022817564611100439692150842031675417823439498347434604033355298427963606305457202263215156853548301329491969949636138475342760718034334315077278150278179511866935805246705949858048091041569306124510153488373876814482823802245545081846511963096527930063958832828190331045387322259339883540007028646917080615331611339558481

def qq : ℕ := 1433117011204100412038826937011821361844073984399028045635129222200879384301684063350835646878996694869208066710596855927212610914404526430313707096602658983939899272276950685521436068668630154556300556359023733871610493411899716096182083138612249020306976747753628965647604491090163693023926193055860127917665656380662090774644518679767080014057293834161230663222679116961

set_option maxRecDepth 100000 in
theorem lp0 : Seg (fl pp 919) 0 100 := cert (n := 100) (lo := 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp1 : Seg (fl pp 919) 100 200 := cert (n := 100) (lo := 100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp2 : Seg (fl pp 919) 200 300 := cert (n := 100) (lo := 200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp3 : Seg (fl pp 919) 300 400 := cert (n := 100) (lo := 300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp4 : Seg (fl pp 919) 400 500 := cert (n := 100) (lo := 400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp5 : Seg (fl pp 919) 500 600 := cert (n := 100) (lo := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp6 : Seg (fl pp 919) 600 700 := cert (n := 100) (lo := 600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp7 : Seg (fl pp 919) 700 800 := cert (n := 100) (lo := 700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lp8 : Seg (fl pp 919) 800 882 := cert (n := 82) (lo := 800) (by decide +kernel)

theorem lp_all : Seg (fl pp 919) 0 882 := (join (join (join (join (join (join (join (join lp0 lp1) lp2) lp3) lp4) lp5) lp6) lp7) lp8)

set_option maxRecDepth 100000 in
theorem lq0 : Seg (fl qq 977) 0 100 := cert (n := 100) (lo := 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq1 : Seg (fl qq 977) 100 200 := cert (n := 100) (lo := 100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq2 : Seg (fl qq 977) 200 300 := cert (n := 100) (lo := 200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq3 : Seg (fl qq 977) 300 400 := cert (n := 100) (lo := 300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq4 : Seg (fl qq 977) 400 500 := cert (n := 100) (lo := 400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq5 : Seg (fl qq 977) 500 600 := cert (n := 100) (lo := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq6 : Seg (fl qq 977) 600 700 := cert (n := 100) (lo := 600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq7 : Seg (fl qq 977) 700 800 := cert (n := 100) (lo := 700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem lq8 : Seg (fl qq 977) 800 882 := cert (n := 82) (lo := 800) (by decide +kernel)

theorem lq_all : Seg (fl qq 977) 0 882 := (join (join (join (join (join (join (join (join lq0 lq1) lq2) lq3) lq4) lq5) lq6) lq7) lq8)

set_option maxRecDepth 100000 in
theorem pp_prime : pp.Prime :=
  lucas_cert2 pp 919 882 [2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel) lp_all

set_option maxRecDepth 100000 in
theorem qq_prime : qq.Prime :=
  lucas_cert2 qq 977 882 [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881]
    (by decide +kernel) (by decide +kernel) (allPrime (by decide +kernel))
    (by decide +kernel) (by decide +kernel) lq_all

set_option maxRecDepth 100000 in
theorem d0 : Seg (fd qq) 0 100 := cert (n := 100) (lo := 0) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d1 : Seg (fd qq) 100 200 := cert (n := 100) (lo := 100) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d2 : Seg (fd qq) 200 300 := cert (n := 100) (lo := 200) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d3 : Seg (fd qq) 300 400 := cert (n := 100) (lo := 300) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d4 : Seg (fd qq) 400 500 := cert (n := 100) (lo := 400) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d5 : Seg (fd qq) 500 600 := cert (n := 100) (lo := 500) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d6 : Seg (fd qq) 600 700 := cert (n := 100) (lo := 600) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d7 : Seg (fd qq) 700 800 := cert (n := 100) (lo := 700) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem d8 : Seg (fd qq) 800 882 := cert (n := 82) (lo := 800) (by decide +kernel)

theorem d_all : Seg (fd qq) 0 882 := (join (join (join (join (join (join (join (join d0 d1) d2) d3) d4) d5) d6) d7) d8)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nthB : Nat.nth Nat.Prime 151 = 881 := by
  have h := Nat.nth_count (p := Nat.Prime) (n := 881) (by norm_num)
  have hc' : @Nat.count Nat.Prime (fun n => Nat.decidablePrime' n) 881 = 151 := by
    decide +kernel
  have hc : Nat.count Nat.Prime 881 = 151 := by convert hc'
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
    have hc := d_all b (Nat.zero_le _) (by omega)
    simp only [fd, isP_of hbp, Bool.not_true, Bool.false_or, beq_iff_eq] at hc
    have hBp : 881 < pp := by decide +kernel
    have hpq : pp < qq := by decide +kernel
    exact pseudo pp qq b pp_prime qq_prime (by decide +kernel) (by omega) hbp.pos
      (by decide +kernel) (by decide +kernel)
      (euler_one qq b qq_prime hbp (by decide +kernel) (by omega) hc)
  · intro h
    have h1 := h 887
    rw [← modPower_eq _ _ _ Kpos] at h1
    exact absurd h1 (by decide +kernel)

end OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a285549_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_oeis_a285549_R1_H1_R1_H1_R1.H1
  intro n
  intros
  exact ⟨_, OMA.P_oeis_a285549_R1_H1_R1_H1_R1_H1.isTerm_K n (by omega)⟩
