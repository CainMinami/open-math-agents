import OMAReductions.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1

/-!
Proof written by Claude Code (Claude Opus) agents.
Credit: @Rickxscz for the statement of A054906, and the authors of the reductions
oeis-a054906.R1 and its interval splits.

For 1204 < n ≤ 2408 both least solutions equal the least prime p with p + 2n prime
(A020483); in particular they are equal.

* The σ-condition is `s (x + 2n) = s x` with `s` the sum of proper divisors, and the
  φ-condition is `c (x + 2n) = c x` with `c x = x - φ x`. Both `s` and `c` take the value 1
  exactly at the primes, and both satisfy `d ≤ f (q * d)` for a prime `q` and `d > 0`.
* A kernel computation finds, for every n in range, a prime p ≤ 73 with p + 2n prime
  (primality of p + 2n < 71² through a gcd with 70!).
* If x ≤ p solves the condition and x + 2n is composite, then f (x + 2n) is at least the
  cofactor of the least prime factor. For even x that cofactor is ≥ n > 1204; for odd x it is
  ≥ √(x + 2n) > 49. A kernel table shows f x < 1205, and f x < 50 for odd x, when x ≤ 73.
  So x + 2n is prime, hence f x = 1 and x is prime: the least solution lies in the prime set.
-/

namespace OMA.A054906Gap2408

open Finset ArithmeticFunction OMA.S_oeis_a054906

/-- Sum of the proper divisors. -/
def sp (x : ℕ) : ℕ := ∑ d ∈ x.properDivisors, d

/-- Count of the non-units below `x`: `x - φ x`. -/
def nc (x : ℕ) : ℕ := x - x.totient

theorem sp_ge {q d : ℕ} (hq : q.Prime) (hd : 0 < d) : d ≤ sp (q * d) := by
  have hmem : d ∈ (q * d).properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨Dvd.intro_left q rfl, ?_⟩
    have := hq.two_le
    nlinarith
  exact Finset.single_le_sum (f := fun i => i) (fun _ _ => Nat.zero_le _) hmem

theorem totient_mul_prime_le {q : ℕ} (hq : q.Prime) :
    ∀ d, Nat.totient (q * d) ≤ (q - 1) * d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    by_cases h : q ∣ d
    · obtain ⟨e, rfl⟩ := h
      rw [Nat.totient_mul_of_prime_of_dvd hq (dvd_mul_right q e)]
      rcases Nat.eq_zero_or_pos e with he | he
      · subst he; simp
      · have hlt : e < q * e := by have := hq.two_le; nlinarith
        have := ih e hlt
        calc q * Nat.totient (q * e) ≤ q * ((q - 1) * e) := Nat.mul_le_mul_left _ this
          _ = (q - 1) * (q * e) := by ring
    · rw [Nat.totient_mul_of_prime_of_not_dvd hq h]
      exact Nat.mul_le_mul_left _ (Nat.totient_le d)

theorem nc_ge {q d : ℕ} (hq : q.Prime) (_hd : 0 < d) : d ≤ nc (q * d) := by
  have h := totient_mul_prime_le hq d
  have hq1 : 1 ≤ q := hq.one_lt.le
  have e : (q - 1) * d + d = q * d := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq1]
  unfold nc
  generalize (q * d).totient = t at h ⊢
  generalize (q - 1) * d = a at h e
  generalize q * d = s at e ⊢
  omega

theorem sp_one {x : ℕ} : sp x = 1 ↔ x.Prime := Nat.sum_properDivisors_eq_one_iff_prime

theorem nc_one {x : ℕ} (hx : 0 < x) : nc x = 1 ↔ x.Prime := by
  rw [← Nat.totient_eq_iff_prime hx]
  unfold nc
  have := Nat.totient_le x
  omega

-- Values of `sp` and `nc` for `x ≤ 73`.
set_option maxRecDepth 20000 in
theorem table : ∀ x, x < 74 →
    (sp x < 1205 ∧ (x % 2 = 1 → sp x < 50)) ∧ (nc x < 1205 ∧ (x % 2 = 1 → nc x < 50)) := by
  decide +kernel

theorem prime_of_gcd {m : ℕ} (h2 : 2 ≤ m) (hlt : m < 5041)
    (hg : Nat.gcd m (Nat.factorial 70) = 1) : m.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun d hd hds hdm => ?_⟩
  have hsq : m.sqrt < 71 := Nat.sqrt_lt.mpr (by omega)
  have hdv : d ∣ Nat.gcd m (Nat.factorial 70) :=
    Nat.dvd_gcd hdm (Nat.dvd_factorial (by omega) (by omega))
  rw [hg] at hdv
  have := Nat.le_of_dvd Nat.one_pos hdv
  omega

def cands : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

theorem cands_ok : ∀ p ∈ cands, p.Prime ∧ p ≤ 73 := by decide +kernel

def hit (n p : ℕ) : Bool := Nat.gcd (p + 2 * n) (Nat.factorial 70) == 1

set_option maxRecDepth 20000 in
theorem hits_lo : ∀ i : Fin 602, cands.any (hit (1205 + i.val)) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
theorem hits_hi : ∀ i : Fin 602, cands.any (hit (1807 + i.val)) = true := by
  decide +kernel

theorem witness {n : ℕ} (lo : 1204 < n) (hi : n ≤ 2408) :
    ∃ p, p.Prime ∧ (p + 2 * n).Prime ∧ p ≤ 73 := by
  have h : cands.any (hit n) = true := by
    by_cases hn : n < 1807
    · have := hits_lo ⟨n - 1205, by omega⟩
      simpa [show 1205 + (n - 1205) = n by omega] using this
    · have := hits_hi ⟨n - 1807, by omega⟩
      simpa [show 1807 + (n - 1807) = n by omega] using this
  rw [List.any_eq_true] at h
  obtain ⟨p, hp, hh⟩ := h
  obtain ⟨hpp, hp73⟩ := cands_ok p hp
  refine ⟨p, hpp, prime_of_gcd (by omega) (by omega) ?_, hp73⟩
  simpa [hit] using hh

/-- The least solution of `f (x + 2n) = f x` is the least prime `p` with `p + 2n` prime. -/
theorem least_eq (f : ℕ → ℕ) (hone : ∀ x, 0 < x → (f x = 1 ↔ x.Prime))
    (hbig : ∀ q d, q.Prime → 0 < d → d ≤ f (q * d))
    (hsmall : ∀ x, x < 74 → f x < 1205 ∧ (x % 2 = 1 → f x < 50))
    {n p : ℕ} (lo : 1204 < n) (hp : p.Prime) (hp2 : (p + 2 * n).Prime) (hp73 : p ≤ 73) :
    sInf {x : ℕ | 0 < x ∧ f (x + 2 * n) = f x} = aPrime n := by
  set A := {x : ℕ | 0 < x ∧ f (x + 2 * n) = f x} with hA
  set B := {x : ℕ | x.Prime ∧ (x + 2 * n).Prime} with hB
  have hBA : B ⊆ A := by
    rintro x ⟨h1, h2⟩
    exact ⟨h1.pos, ((hone _ h2.pos).mpr h2).trans ((hone _ h1.pos).mpr h1).symm⟩
  have hpB : p ∈ B := ⟨hp, hp2⟩
  have key : ∀ x ∈ A, x ≤ p → x ∈ B := by
    rintro x ⟨hx0, hfx⟩ hxp
    have hs := hsmall x (by omega)
    have hm : (x + 2 * n).Prime := by
      by_contra hc
      rcases Nat.mod_two_eq_zero_or_one x with he | ho
      · have h := hbig 2 (x / 2 + n) Nat.prime_two (by omega)
        rw [show 2 * (x / 2 + n) = x + 2 * n by omega, hfx] at h
        omega
      · have hq : (x + 2 * n).minFac.Prime := Nat.minFac_prime (by omega)
        have hqd : (x + 2 * n).minFac * ((x + 2 * n) / (x + 2 * n).minFac) = x + 2 * n :=
          Nat.mul_div_cancel' (Nat.minFac_dvd _)
        have hle := Nat.minFac_le_div (show 0 < x + 2 * n by omega) hc
        set q := (x + 2 * n).minFac
        set d := (x + 2 * n) / q
        have hd0 : 0 < d := lt_of_lt_of_le hq.pos hle
        have h := hbig q d hq hd0
        rw [hqd, hfx] at h
        have hdd : x + 2 * n ≤ d * d := by
          rw [← hqd]; exact Nat.mul_le_mul_right d hle
        have h50 : 50 ≤ d := by
          by_contra hlt
          have : d * d ≤ 49 * 49 := Nat.mul_le_mul (by omega) (by omega)
          omega
        have := hs.2 ho
        omega
    have hf1 : f x = 1 := hfx ▸ (hone _ hm.pos).mpr hm
    exact ⟨(hone x hx0).mp hf1, hm⟩
  have hAne : A.Nonempty := ⟨p, hBA hpB⟩
  have hBne : B.Nonempty := ⟨p, hpB⟩
  have hmin : sInf A ∈ B := key _ (Nat.sInf_mem hAne) (Nat.sInf_le (hBA hpB))
  show sInf A = sInf B
  exact le_antisymm (Nat.sInf_le (hBA (Nat.sInf_mem hBne))) (Nat.sInf_le hmin)

theorem aSigma_eq (n : ℕ) : aSigma n = sInf {x : ℕ | 0 < x ∧ sp (x + 2 * n) = sp x} := by
  have hs : ∀ y, sigma 1 y = sp y + y := fun y => by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]; rfl
  unfold aSigma
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, hs]
  omega

theorem aPhi_eq (n : ℕ) : aPhi n = sInf {x : ℕ | 0 < x ∧ nc (x + 2 * n) = nc x} := by
  unfold aPhi
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, nc]
  have := Nat.totient_le x
  have := Nat.totient_le (x + 2 * n)
  omega

end OMA.A054906Gap2408

open OMA.A054906Gap2408 in
theorem OMA.solution : OMA.R_oeis_a054906_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi
  obtain ⟨p, hp, hp2, hp73⟩ := witness lo hi
  rw [aSigma_eq, aPhi_eq,
    least_eq sp (fun _ _ => sp_one) (fun _ _ hq hd => sp_ge hq hd)
      (fun x hx => (table x hx).1) lo hp hp2 hp73,
    least_eq nc (fun _ hx => nc_one hx) (fun _ _ hq hd => nc_ge hq hd)
      (fun x hx => (table x hx).2) lo hp hp2 hp73]
