import OMAReductions.R_oeis_a246907_R1
import Mathlib

-- Credit: @SultanovIlnur
-- Source: https://oeis.org/A246907
-- The mod 3 and mod 4 obstruction was suggested by @Ho2ru, LTS note 1002720.
-- New here: a divisor-pair proof, the odd 3-adic exponent obstruction modulo 24,
-- and two normalized systems with different growth bounds.

namespace OddResidues
open ArithmeticFunction Finset

-- Credit: @jjbaloo2023
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57f73f380937ce102cd5d5d57b277cae0e962650/reductions/oeis-a246907.R1.H1.R1.lean
lemma sum_mod_two_of_odd (s : Finset ℕ) :
    (∀ d ∈ s, d % 2 = 1) → (∑ d ∈ s, d) % 2 = s.card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro h
    have hhead := h a (by simp)
    have htail := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    omega

lemma prod_mod_two_one (s : Finset ℕ) (f : ℕ → ℕ) :
    (∀ d ∈ s, f d % 2 = 1) → (∏ d ∈ s, f d) % 2 = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    intro h
    have hhead := h a (by simp)
    have htail := ih (fun d hd => h d (Finset.mem_insert_of_mem hd))
    rw [Finset.prod_insert ha, Nat.mul_mod, hhead, htail]

lemma pair_le_sigma {n a b : ℕ} (hn : n ≠ 0) (ha : a ∣ n) (hb : b ∣ n)
    (hab : a ≠ b) : a + b ≤ sigma 1 n := by
  classical
  rw [sigma_one_apply]
  have hsub : ({a, b} : Finset ℕ) ⊆ n.divisors := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact Nat.mem_divisors.mpr ⟨ha, hn⟩
    · have heq : d = b := Finset.mem_singleton.mp hd
      subst d
      exact Nat.mem_divisors.mpr ⟨hb, hn⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => d) hsub
    (fun _ _ _ => Nat.zero_le _)
  simpa only [Finset.sum_pair hab] using h

lemma self_lt_sigma {n : ℕ} (hn : 2 ≤ n) : n < sigma 1 n := by
  have h := pair_le_sigma (n := n) (a := 1) (b := n) (by omega)
    (one_dvd n) (dvd_refl n) (by omega)
  omega

lemma even_three_mul_le_two_sigma {m : ℕ} (hm : 0 < m) (h2 : 2 ∣ m) :
    3 * m ≤ 2 * sigma 1 m := by
  obtain ⟨c, rfl⟩ := h2
  have hc : 0 < c := by omega
  have h := pair_le_sigma (n := 2 * c) (a := c) (b := 2 * c)
    (by omega) (dvd_mul_left c 2) (dvd_refl _) (by omega)
  omega

lemma sigma_mod_two_of_odd {n : ℕ} (ho : Odd n) :
    sigma 1 n % 2 = n.divisors.card % 2 := by
  rw [sigma_one_apply]
  apply sum_mod_two_of_odd
  intro d hd
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hnmod := Nat.odd_iff.mp ho
  by_contra hbad
  have hd2 : 2 ∣ d := by omega
  have hn2 := Nat.mod_eq_zero_of_dvd (hd2.trans hdn)
  omega

lemma sigma_odd_iff_isSquare {n : ℕ} (ho : Odd n) :
    sigma 1 n % 2 = 1 ↔ IsSquare n := by
  have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  have hparity := sigma_mod_two_of_odd ho
  constructor
  · intro hodd
    have hprod : (∏ p ∈ n.primeFactors, (n.factorization p + 1)) % 2 = 1 := by
      rw [← Nat.card_divisors hn0]
      omega
    have heven : ∀ p ∈ n.primeFactors, n.factorization p % 2 = 0 := by
      intro p hp
      by_contra hbad
      have h2 : 2 ∣ n.factorization p + 1 := by omega
      have hd : n.factorization p + 1 ∣ ∏ q ∈ n.primeFactors, (n.factorization q + 1) :=
        Finset.dvd_prod_of_mem (fun q => n.factorization q + 1) hp
      have hm := Nat.mod_eq_zero_of_dvd (h2.trans hd)
      omega
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    calc
      n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
        Nat.prod_primeFactors_pow_factorization hn0
      _ = ∏ p ∈ n.primeFactors, (p ^ (n.factorization p / 2)) ^ 2 := by
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul]
        congr 1
        have := heven p hp
        omega
      _ = (∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)) ^ 2 := by
        rw [Finset.prod_pow]
      _ = _ := by ring
  · rintro ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by intro he; subst a; simp at hn0
    have heven (p : ℕ) : (a * a).factorization p % 2 = 0 := by
      rw [Nat.factorization_mul ha0 ha0, Finsupp.add_apply]
      omega
    have hprod := prod_mod_two_one (a * a).primeFactors
      (fun p => (a * a).factorization p + 1) (fun p _ => by have := heven p; omega)
    rw [← Nat.card_divisors hn0] at hprod
    omega

lemma square_mod_four_ne_three {n : ℕ} (hs : IsSquare n) : n % 4 ≠ 3 := by
  rcases hs with ⟨a, rfl⟩
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  rw [Nat.mul_mod]
  rcases ha with h | h | h | h <;> rw [h] <;> decide

lemma odd_solution_structure {n : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (heq : sigma 1 (n + sigma 1 n) = 3 * n) :
    ¬ n.Prime ∧ ¬ IsSquare n ∧ Odd (n + sigma 1 n) ∧ IsSquare (n + sigma 1 n) ∧
      2 * n < n + sigma 1 n ∧ n + sigma 1 n < 3 * n := by
  let m := n + sigma 1 n
  have hself := self_lt_sigma hn
  have hm : 2 * n < m := by dsimp [m]; omega
  have hmpos : 0 < m := by omega
  have heq' : sigma 1 m = 3 * n := heq
  have hmOdd : Odd m := by
    rcases Nat.even_or_odd m with he | hodd
    · rcases he with ⟨c, hc⟩
      have h2 : 2 ∣ m := ⟨c, by omega⟩
      have hlow := even_three_mul_le_two_sigma hmpos h2
      omega
    · exact hodd
  have hσOdd : sigma 1 m % 2 = 1 := by
    have hmod := Nat.odd_iff.mp ho
    omega
  have hmSquare : IsSquare m := (sigma_odd_iff_isSquare hmOdd).mp hσOdd
  have hnNotSquare : ¬ IsSquare n := by
    intro hs
    have hσmod := (sigma_odd_iff_isSquare ho).mpr hs
    have hnmod := Nat.odd_iff.mp ho
    have hmmod := Nat.odd_iff.mp hmOdd
    dsimp [m] at hmmod
    omega
  have hnNotPrime : ¬ n.Prime := by
    intro hp
    have hσ : sigma 1 n = n + 1 := by
      simpa [Finset.sum_range_succ, Nat.add_comm] using
        (sigma_one_apply_prime_pow (i := 1) hp)
    have hnmod := Nat.odd_iff.mp ho
    have hmmod : m % 4 = 3 := by dsimp [m]; omega
    exact square_mod_four_ne_three hmSquare hmmod
  have hupper : m < 3 * n := by
    have h := self_lt_sigma (show 2 ≤ m by omega)
    omega
  exact ⟨hnNotPrime, hnNotSquare, hmOdd, hmSquare, hm, hupper⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/57f73f380937ce102cd5d5d57b277cae0e962650/proofs/oeis-a246907.R1.H1.R1.H1.R1.H1.lean
namespace OddCycleB1

lemma threeSum (k : ℕ) : 2 * sigma 1 (3^k) + 1 = 3 * 3^k := by
  rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    omega

lemma avoidThree (n m : ℕ) (hn : 2 ≤ n) (h : m = n + sigma 1 n)
    (e : sigma 1 m = 3*n) : ¬3 ∣ m := by
  intro hd
  let k := m.factorization 3
  let b := m / 3^k
  have hp : Nat.Prime 3 := by decide
  have hm : 3^k * b = m := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hb : b ≠ 0 := by intro he; rw [he,mul_zero] at hm; omega
  have hcop : Nat.Coprime 3 b := Nat.coprime_ordCompl hp (by omega)
  have hk : k ≠ 0 := by
    intro hz
    rw [hz,pow_zero,one_mul] at hm
    exact (hp.coprime_iff_not_dvd.mp hcop) (hm.symm ▸ hd)
  have e' : sigma 1 (3^k) * sigma 1 b = 3*n := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left k),hm,e]
  have D := threeSum k
  have nd : ¬3 ∣ sigma 1 (3^k) := by omega
  have dv : 3 ∣ sigma 1 b :=
    (hp.dvd_mul.mp (show 3 ∣ sigma 1 (3^k)*sigma 1 b by rw [e']; simp)).resolve_left nd
  have hb' : 2 ≤ b := by
    by_contra! h'
    have : b = 1 := le_antisymm (Nat.le_of_lt_succ h') (Nat.one_le_iff_ne_zero.mpr hb)
    rw [this,isMultiplicative_sigma.map_one] at dv
    norm_num at dv
  obtain ⟨c,hc⟩ := dv
  have nc : n = sigma 1 (3^k) * c := by
    rw [hc,show sigma 1 (3^k)*(3*c) = 3*(sigma 1 (3^k)*c) by ring] at e'
    omega
  have cpos : 0 < c := Nat.pos_of_ne_zero (by intro z; rw [z,mul_zero] at nc; omega)
  have dgt : 1 < sigma 1 (3^k) := by
    have := Nat.one_lt_pow hk (by decide : 1 < (3:ℕ))
    omega
  have lt : c < n := by simpa only [one_mul,← nc] using Nat.mul_lt_mul_of_pos_right dgt cpos
  have low := pair_le_sigma (n:=n) (by omega) (dvd_refl n) (show c ∣ n from ⟨_,nc.trans (mul_comm _ _)⟩) lt.ne'
  have bound : 2*n+c = 3^k * sigma 1 b := by rw [nc,hc]; nlinarith [congrArg (· * c) D]
  have := Nat.mul_lt_mul_of_pos_left (self_lt_sigma hb') (show 0 < 3^k by positivity)
  omega

end OddCycleB1

lemma divisor_pairs (n k : ℕ)
    (pairs : ∀ a b : ZMod k, a * b = (n : ZMod k) → a + b = 0 ∧ a ≠ b) :
    k ∣ sigma 1 n := by
  rw [sigma_one_apply, ← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
  have step (p : ℕ × ℕ) (hp : p ∈ n.divisorsAntidiagonal) :
      (p.1 : ZMod k) + p.2 = 0 ∧ (p.1 : ZMod k) ≠ p.2 := by
    apply pairs
    rw [← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  have hs : (∑ p ∈ n.divisorsAntidiagonal, (p.1 : ZMod k)) = 0 := by
    refine sum_involution (fun p _ => p.swap) (fun p hp => (step p hp).1) ?_
      (fun _ hp => Nat.swap_mem_divisorsAntidiagonal.mpr hp) (fun _ _ => rfl)
    intro p hp _ heq
    exact (step p hp).2 (congrArg (fun d : ℕ => (d : ZMod k)) (congrArg Prod.fst heq.symm))
  rw [← Nat.map_div_right_divisors, sum_map] at hs
  exact hs

lemma three_dvd {n : ℕ} (h : n % 3 = 2) : 3 ∣ sigma 1 n := by
  apply divisor_pairs
  have eq : (n : ZMod 3) = 2 := by
    have t := (ZMod.natCast_eq_zero_iff (n+1) 3).mpr (by omega)
    push_cast at t
    exact (show ∀ x : ZMod 3, x + 1 = 0 → x = 2 by decide) _ t
  rw [eq]
  decide

lemma four_dvd {n : ℕ} (h : n % 4 = 3) : 4 ∣ sigma 1 n := by
  apply divisor_pairs
  have eq : (n : ZMod 4) = 3 := by
    have t := (ZMod.natCast_eq_zero_iff (n+1) 4).mpr (by omega)
    push_cast at t
    exact (show ∀ x : ZMod 4, x + 1 = 0 → x = 3 by decide) _ t
  rw [eq]
  decide

lemma square_residue {m : ℕ} (h : IsSquare m) (ho : Odd m) (hc : ¬3 ∣ m) :
    m % 24 = 1 := by
  obtain ⟨s, rfl⟩ := h
  have odd := Nat.odd_iff.mp ho
  have h1 : (s % 24 * (s % 24)) % 24 = (s*s) % 24 := (Nat.mul_mod _ _ _).symm
  have aux : ∀ r : Fin 24, (r.val*r.val) % 24 % 2 = 1 →
      (r.val*r.val) % 24 % 3 ≠ 0 → (r.val*r.val) % 24 = 1 := by decide
  have a := aux ⟨s%24, by omega⟩
  dsimp only at a
  rw [h1] at a
  exact a (by omega) (by omega)

lemma pow_three_mod (t : ℕ) :
    (3^t : ℕ) % 8 = 1 ∨ (3^t : ℕ) % 8 = 3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

/-- After stripping off the 3-part, the cofactor is 1 mod 12 in the
even-exponent branch. In the odd-exponent branch it is 19 mod 24,
since then both factors of the divisor sum are divisible by 4. -/
lemma core_class {t u m : ℕ} (hu : u % 3 = 1)
    (hm : m % 24 = 1) (hn : (3^t * u) % 4 = 1)
    (he : m = 3^t * u + sigma 1 (3^t) * sigma 1 u) :
    (3^t % 8 = 1 ∧ u % 12 = 1) ∨ (3^t % 8 = 3 ∧ u % 24 = 19) := by
  rw [Nat.mul_mod] at hn
  rcases pow_three_mod t with h|h
  · have h4 : 3^t % 4 = 1 := by omega
    rw [h4] at hn
    exact Or.inl ⟨h, by omega⟩
  · have h4 : 3^t % 4 = 3 := by omega
    rw [h4] at hn
    have hu4 : u % 4 = 3 := by omega
    have hd : 16 ∣ sigma 1 (3^t) * sigma 1 u :=
      Nat.mul_dvd_mul (four_dvd h4) (four_dvd hu4)
    have h8 : (3^t * u) % 8 = 1 := by omega
    rw [Nat.mul_mod,h] at h8
    exact Or.inr ⟨h, by omega⟩

lemma core_eq {n m t u : ℕ} (hn : n = 3^t * u) (he : m = n + sigma 1 n)
    (hu : Nat.Coprime 3 u) :
    2*m + sigma 1 u = 3^t * (2*u + 3*sigma 1 u) := by
  rw [he,hn,isMultiplicative_sigma.map_mul_of_coprime (hu.pow_left t)]
  have h := congrArg (fun a => a * sigma 1 u) (OddCycleB1.threeSum t)
  nlinarith only [h]

lemma core_growth {n m t u : ℕ} (hn : n = 3^t * u) (ht : 0 < t) (hu : 2 ≤ u)
    (he : m = n + sigma 1 n) (hc : Nat.Coprime 3 u) :
    7*n < 3*m := by
  have ha : 3 ≤ 3^t := by
    have h := Nat.pow_le_pow_right (show (0:ℕ) < 3 by decide) (show 1 ≤ t from ht)
    simpa using h
  have hs := OddCycleB1.threeSum t
  have h1 : 4 * 3^t ≤ 3 * sigma 1 (3^t) := by omega
  have h2 := Nat.mul_le_mul_right u h1
  have h3 := Nat.mul_lt_mul_of_pos_left (self_lt_sigma hu)
    (show 0 < 3 * sigma 1 (3^t) by omega)
  rw [he,hn,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left t)]
  nlinarith only [h2,h3]

lemma base_class {n m : ℕ} (ho : Odd n) (hm : m % 24 = 1) (h : m = n + sigma 1 n) :
    n % 4 = 1 ∧ n % 3 ≠ 2 := by
  have h2 := Nat.odd_iff.mp ho
  constructor
  · by_contra hn
    have hd := four_dvd (show n % 4 = 3 by omega)
    omega
  · intro hn
    have hd := three_dvd hn
    omega

end OddResidues

namespace OMA.R_oeis_a246907_R1_H1_R3
open ArithmeticFunction OddResidues

/-- A candidate prime to 3 is 1 mod 12 and its divisor sum is a multiple
of 12. Its translated argument is a square congruent to 1 mod 24. -/
def H1 : Prop :=
  ∀ a s : ℕ, 0 < a → ¬ (12*a+1).Prime → ¬ IsSquare (12*a+1) →
    s^2 % 24 = 1 → 24*a + 2 < s^2 → s^2 < 36*a + 3 →
    12 ∣ sigma 1 (12*a+1) → 12*a+1 + sigma 1 (12*a+1) = s^2 →
    sigma 1 (s^2) ≠ 36*a + 3

/-- When 3 divides the candidate, remove its entire 3-part. The remaining
cofactor is at least 13. Its allowed classes depend on the exponent. -/
def H2 : Prop :=
  ∀ t u s : ℕ, 0 < t → 13 ≤ u →
    ((3^t % 8 = 1 ∧ u % 12 = 1) ∨ (3^t % 8 = 3 ∧ u % 24 = 19)) →
    sigma 1 u % 3 = 1 → s^2 % 24 = 1 →
    7 * (3^t * u) < 3 * s^2 → s^2 < 3^(t+1) * u →
    2*s^2 + sigma 1 u = 3^t * (2*u + 3*sigma 1 u) →
    sigma 1 (s^2) ≠ 3^(t+1) * u

theorem main : H1 → H2 → OMA.R_oeis_a246907_R1.H1 := by
  intro h₁ h₂ n hn ho he
  obtain ⟨hp, hns, hmo, hms, low, high⟩ := odd_solution_structure hn ho he
  have h3 := OddCycleB1.avoidThree n _ hn rfl he
  have mod24 := square_residue hms hmo h3
  obtain ⟨hn4, hn3⟩ := base_class ho mod24 rfl
  obtain ⟨s, hs⟩ := hms
  rw [← pow_two] at hs
  have sig : sigma 1 (s^2) = 3*n := hs ▸ he
  by_cases d : 3 ∣ n
  · let t := n.factorization 3
    let u := n / 3^t
    have recn : 3^t * u = n := Nat.ordProj_mul_ordCompl_eq_self _ _
    have cp : Nat.Coprime 3 u := Nat.coprime_ordCompl (by decide : Nat.Prime 3) (by omega)
    have nd := (show Nat.Prime 3 by decide).coprime_iff_not_dvd.mp cp
    have ht : 0 < t := by
      by_contra! h
      rw [show t = 0 by omega,pow_zero,one_mul] at recn
      exact nd (recn.symm ▸ d)
    have hσ : sigma 1 n = sigma 1 (3^t) * sigma 1 u := by
      rw [← isMultiplicative_sigma.map_mul_of_coprime (cp.pow_left _),recn]
    have hσu : sigma 1 u % 3 = 1 := by
      have h := OddCycleB1.threeSum t
      have ht3 : 3 ∣ 3^t := dvd_pow_self _ ht.ne'
      have hv : (sigma 1 (3^t) * sigma 1 u) % 3 = 1 := by omega
      rw [Nat.mul_mod, show sigma 1 (3^t) % 3 = 1 by omega, one_mul] at hv
      omega
    have hu3 : u % 3 = 1 := by
      by_contra h
      have hd := three_dvd (show u % 3 = 2 by omega)
      omega
    have hc := core_class (t := t) hu3 mod24 (by rw [recn]; exact hn4) (by rw [recn, hσ])
    have hu : 13 ≤ u := by
      have hne : u ≠ 1 := by
        intro he1
        rw [he1,mul_one] at recn
        have hor : Odd (sigma 1 n) := by
          rw [hσ,he1,isMultiplicative_sigma.map_one,mul_one]
          have hh := OddCycleB1.threeSum t
          have ht8 := pow_three_mod t
          rw [Nat.odd_iff]
          omega
        have := Nat.odd_iff.mp hor
        have := Nat.odd_iff.mp ho
        omega
      by_contra! hlt
      rcases hc with ⟨_,r⟩ | ⟨_,r⟩
      · by_cases h : u < 12
        · rw [Nat.mod_eq_of_lt h] at r
          exact hne r
        · rw [show u = 12 by omega] at r
          contradiction
      · rw [Nat.mod_eq_of_lt (show u < 24 by omega)] at r
        omega
    have hg := core_growth recn.symm ht (by omega) rfl cp
    have hce := core_eq recn.symm rfl cp
    have hr : 3^(t+1)*u = 3*n := by rw [pow_succ',mul_assoc,recn]
    exact h₂ t u s ht hu hc hσu (by omega) (by omega) (by omega) (by rw [← hs];exact hce)
      (by rw [hr,sig])
  · let a := n / 12
    have ha : n = 12*a+1 := by dsimp [a]; omega
    apply h₁ a s (by omega) (ha ▸ hp) (ha ▸ hns) (by omega) (by omega) (by omega)
    · rw [← ha]; omega
    · rw [← ha]; exact hs
    · omega

end OMA.R_oeis_a246907_R1_H1_R3
