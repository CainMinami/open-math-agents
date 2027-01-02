import OMAStatements.S_oeis_a364297

-- Reduction oeis-a364297.R2 of A364297: a(n) = A348717(A163511(n)).
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a364297_R2

-- Write P(j) for the prime at index j, starting with P(0) = 2.
-- In an odd non-Mersenne word count z zeros, and t trailing ones.
-- Number the zeros from the right starting at 0. Their positions are
-- t+j+d(j), where the offsets d are nondecreasing and d(0) = 0.
-- The leading bit is at t+z+D, where D = d(z) is an extra offset.
-- For a match, the number must be the product of P(i+d(j)), 0 ≤ j ≤ z.
--
-- cap_match bounds the largest prime by 32*(i+z+1)^2 and t+D by B.
-- Fix the first z offsets. Let A be the product of their primes, and
-- S the sum of 2^(j+d(j)) over them. The missing offset D would give
-- A*P(i+D) + (1+2^t*S) = 2^(t+z+1+D).
-- Increasing D by one multiplies the left side by strictly less than
-- two. Thus D has to be the number of strict overshoots below B.
-- After that count only the two divisibility tests remain.
--
-- Background on the problem board: @perturbedmuffin on trailing ones,
-- @NOELOO6 and @go6602 on the prime-power case, @DomTheDeveloper on
-- the parity subcase with one zero. The proof below is self-contained.

/-- Two factors. For fixed smallest prime index i, only 0 < t < B
can survive. The count D selects one prime gap. The two runs of ones
have lengths D+1 and t. Test the odd divisor after the dyadic test. -/
def H1 : Prop :=
  ∀ i t : ℕ, 2 ≤ i → 0 < t →
    let B := 2 * Nat.log 2 (32 * (i+2)^2)
    let p := Nat.nth Nat.Prime i
    let D := ((Finset.range B).filter (fun r =>
      2^(t+2+r) < p * Nat.nth Nat.Prime (i+r) + (1+2^t))).card
    let q := Nat.nth Nat.Prime (i+D)
    0 < D → t+D ≤ B → q ≤ 32 * (i+2)^2 →
    min (2^(D+1)+1) (2^t-1) < p →
    t.Coprime (D+1) →
    (∀ g : ℕ, 2*g ∣ D+3 → g ∣ t-1 → 2*g ∣ t-1) →
    (t = 3 → Even D) →
    (p*q+1) % 2^(t+1) = 2^t → ¬ (2^(D+2)-1) ∣ (p*q+1)

/-- Three or more factors. For fixed i and z the prefix f ranges
over finite nondecreasing strings. Only t < B is relevant. The count
D fixes the last offset, leaving a divisibility test on the odd part. -/
def H2 : Prop :=
  ∀ i z t : ℕ, 0 < i → 2 ≤ z → 0 < t →
    let B := (z+1) * Nat.log 2 (32 * (i+z+1)^2)
    ∀ f : Fin z → Fin B, Monotone f → (∀ j, j.val = 0 → (f j).val = 0) →
      let A := ∏ j, Nat.nth Nat.Prime (i+(f j).val)
      let S := ∑ j, 2^(j.val+(f j).val)
      let D := ((Finset.range B).filter (fun r =>
        2^(t+z+1+r) < A * Nat.nth Nat.Prime (i+r) + (1+2^t*S))).card
      let q := Nat.nth Nat.Prime (i+D)
      0 < D → (∀ j, (f j).val ≤ D) → t+D ≤ B → q ≤ 32 * (i+z+1)^2 →
      (A*q+1) % 2^(t+1) = 2^t → ¬ (2^(z+D+1)-S) ∣ (A*q+1)

open OMA.S_oeis_a364297
open Finset

-- The prime indices here start at zero.
private lemma pprime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private lemma pmono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private lemma pcnt (i : ℕ) : Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i :=
  Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i

private lemma fm (f : ℕ → ℕ) {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    ((u*v).factorization.prod fun p e => f p ^ e) =
      (u.factorization.prod fun p e => f p ^ e) *
      (v.factorization.prod fun p e => f p ^ e) := by
  rw [Nat.factorization_mul hu hv]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma smul' {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    shift (u*v) = shift u * shift v :=
  fm (fun p => Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) hu hv

private lemma sp {p : ℕ} (hp : p.Prime) :
    shift p = Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1) := by
  simp [shift, hp.factorization]

private lemma shiftPos (u : ℕ) : 0 < shift u := by
  unfold shift Finsupp.prod
  exact Finset.prod_pos fun _ _ => pow_pos (pprime _).pos _

private lemma back {u : ℕ} (hu : u ≠ 0) :
    ((shift u).factorization.prod fun p e =>
      Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) ^ e) = u := by
  induction u using Nat.recOnMul with
  | zero => contradiction
  | one => simp [shift]
  | prime p hp =>
    rw [sp hp, (pprime _).factorization]
    simp [pcnt, Nat.nth_count hp]
  | mul u v iu iv =>
    obtain ⟨hu, hv⟩ := mul_ne_zero_iff.mp hu
    rw [smul' hu hv, fm (fun p => Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1))
      (shiftPos u).ne' (shiftPos v).ne', iu hu, iv hv]

private lemma cancelS {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) (i : ℕ)
    (h : shift^[i] u = shift^[i] v) : u = v := by
  induction i generalizing u v with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply] at h
    have ee := ih (shiftPos u).ne' (shiftPos v).ne' h
    exact (back hu).symm.trans ((congrArg (fun n : ℕ =>
      n.factorization.prod fun p e => Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1) ^ e)
      ee).trans (back hv))

private lemma sOdd (u : ℕ) : Odd (shift u) := by
  induction u using Nat.recOnMul with
  | zero => simp [shift]
  | one => simp [shift]
  | prime p hp =>
    rw [sp hp]
    exact (pprime _).odd_of_ne_two (ne_of_gt (by
      rw [← Nat.nth_prime_zero_eq_two]
      exact pmono (Nat.succ_pos _)))
  | mul u v iu iv =>
    by_cases h : u * v = 0
    · simp [h, shift]
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
    rw [smul' hu hv]
    exact iu.mul iv

private lemma shift_zeros (f : ℕ → ℕ) (z : ℕ) :
    shift (∏ j ∈ range z, Nat.nth Nat.Prime (f j)) =
      ∏ j ∈ range z, Nat.nth Nat.Prime (f j + 1) := by
  induction z with
  | zero => simp [shift]
  | succ z ih =>
    rw [prod_range_succ, prod_range_succ,
      smul' (prod_ne_zero_iff.mpr fun _ _ => (pprime _).ne_zero) (pprime _).ne_zero,
      ih, sp (pprime _), pcnt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b0560607ebf4a0b15d7f3c9ffe2a32aaaa8fd3c1/proofs/oeis-a364297.R1.H2.lean#L45-L51 (via LTS Wiki)
-- The following product version generalizes the prime-power shift calculation.
private lemma translatePrimes (f : ℕ → ℕ) (z i : ℕ) :
    shift^[i] (∏ j ∈ range z, Nat.nth Nat.Prime (f j)) =
      ∏ j ∈ range z, Nat.nth Nat.Prime (f j + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, shift_zeros (fun j => f j + i)]
    simp [Nat.add_assoc]

private lemma sNonzero {u : ℕ} (hu : u ≠ 0) (i : ℕ) : shift^[i] u ≠ 0 := by
  cases i with
  | zero => exact hu
  | succ i => rw [Function.iterate_succ_apply']; exact (shiftPos _).ne'

private lemma bWitness (n : ℕ) : ∃ i, shift^[i] (b n) = n :=
  Nat.sInf_mem (s := {k : ℕ | ∃ i : ℕ, shift^[i] k = n}) ⟨n, 0, rfl⟩

private lemma shift_ge (n : ℕ) : n ≤ shift n := by
  induction n using Nat.recOnMul with
  | zero => exact Nat.zero_le _
  | one => simp [shift]
  | prime p hp =>
    rw [sp hp]
    exact (Nat.nth_count hp).symm.le.trans (pmono.monotone (Nat.le_succ _))
  | mul u v iu iv =>
    by_cases h : u * v = 0
    · rw [h]; exact Nat.zero_le _
    obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp h
    rw [smul' hu hv]
    exact Nat.mul_le_mul iu iv

private lemma b_even_translate {m : ℕ} (hm : m ≠ 0) (he : 2 ∣ m) (i : ℕ) :
    b (shift^[i] m) = m := by
  have h2 : 2 ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) he
  apply le_antisymm
  · exact Nat.sInf_le (s := {k : ℕ | ∃ j : ℕ, shift^[j] k = shift^[i] m}) ⟨i, rfl⟩
  obtain ⟨j,hj⟩ := bWitness (shift^[i] m)
  generalize b (shift^[i] m) = n at *
  have big : 2 ≤ shift^[i] m := by
    clear hj
    induction i with
    | zero => exact h2
    | succ i ih => rw [Function.iterate_succ_apply']; exact ih.trans (shift_ge _)
  have hn : n ≠ 0 := by
    rintro rfl
    rw [← hj] at big
    suffices shift^[j] 0 ≤ 1 by omega
    clear big hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ih with h|h <;> simp [h, shift]
  rcases le_total j i with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Function.iterate_add_apply] at hj
    rw [cancelS hn (sNonzero hm k) j hj]
    clear hj big h
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (shift_ge _)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Function.iterate_add_apply] at hj
    have heq := cancelS (sNonzero hn k) hm i hj
    cases k with
    | zero => exact le_of_eq heq.symm
    | succ k =>
      rw [Function.iterate_succ_apply'] at heq
      have ho := Nat.odd_iff.mp (sOdd (shift^[k] n))
      rw [heq] at ho
      omega

-- j+f j is the position of zero number j from the right. At the extra
-- index z we instead use f z equal to the total number of ones minus one.
private lemma encode (n : ℕ) (hn : 0 < n) :
    ∃ (z : ℕ) (f : ℕ → ℕ), Monotone f ∧ (Odd n → 0 < z → 0 < f 0) ∧
      n + 1 + (∑ j ∈ range z, 2 ^ (j + f j)) = 2 ^ (z + f z + 1) ∧
      g n = ∏ j ∈ range (z+1), Nat.nth Nat.Prime (f j) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 =>
      exact ⟨0, fun _ => 0, monotone_const, by simp, by simp,
        by simp [g, Nat.nth_prime_zero_eq_two]⟩
    | n+2 =>
      obtain ⟨z,f,hf,_,hs,hg⟩ := ih ((n+2)/2) (by omega) (by omega)
      rw [g]
      split
      · let F : ℕ → ℕ := fun j => match j with
          | 0 => 0
          | k+1 => f k
        refine ⟨z+1, F, ?_, ?_, ?_, ?_⟩
        · intro a b hab
          cases a with
          | zero => exact Nat.zero_le _
          | succ a =>
            cases b with
            | zero => omega
            | succ b => exact hf (Nat.le_of_succ_le_succ hab)
        · intro ho
          rw [Nat.odd_iff] at ho
          omega
        · rw [sum_range_succ']
          have step : (∑ j ∈ range z, 2 ^ (j+1 + F (j+1))) =
              (∑ j ∈ range z, 2 ^ (j + f j)) * 2 := by
            rw [Finset.sum_mul]
            apply sum_congr rfl
            intro j _
            change 2 ^ (j+1 + f j) = 2 ^ (j + f j) * 2
            rw [show j+1+f j = j+f j+1 by omega, pow_succ]
          rw [step, show F 0 = 0 from rfl, show F (z+1) = f z from rfl,
            show z+1+f z+1 = z+f z+1+1 by omega, pow_succ]
          norm_num
          omega
        · rw [hg, prod_range_succ' _ (z+1)]
          change 2 * _ = (∏ j ∈ range (z+1), Nat.nth Nat.Prime (f j)) *
            Nat.nth Nat.Prime 0
          rw [Nat.nth_prime_zero_eq_two, mul_comm]
      · refine ⟨z, fun j => f j + 1, fun _ _ h => Nat.succ_le_succ (hf h),
          fun _ _ => Nat.succ_pos _, ?_, ?_⟩
        · simp only [← Nat.add_assoc, pow_succ, ← Finset.sum_mul]
          rw [pow_succ] at hs
          omega
        · rw [hg, shift_zeros]

private lemma extract_match (n : ℕ) (ho : Odd n) (eq : a n = b n) :
    ∃ (z t i : ℕ) (d : ℕ → ℕ), Monotone d ∧ d 0 = 0 ∧ 0 < i ∧
      (0 < z → 0 < t) ∧
      n = (∏ j ∈ range (z+1), Nat.nth Nat.Prime (i + d j)) ∧
      n + 1 + 2 ^ t * (∑ j ∈ range z, 2 ^ (j + d j)) = 2 ^ (t + z + d z + 1) := by
  have hn := Nat.odd_iff.mp ho
  obtain ⟨z,f,hf,ht,hs,hg⟩ := encode n (by omega)
  let d := fun j => f j - f 0
  have hd : Monotone d := fun _ _ h => Nat.sub_le_sub_right (hf h) _
  have hd0 : d 0 = 0 := Nat.sub_self _
  have df (j : ℕ) : d j + f 0 = f j := Nat.sub_add_cancel (hf (Nat.zero_le j))
  let c := ∏ j ∈ range (z+1), Nat.nth Nat.Prime (d j)
  have hc : c ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => (pprime _).ne_zero
  have he : 2 ∣ c := by
    have h := dvd_prod_of_mem (fun j => Nat.nth Nat.Prime (d j))
      (show 0 ∈ range (z+1) by simp)
    rwa [hd0, Nat.nth_prime_zero_eq_two] at h
  have gv : g n = shift^[f 0] c := by
    unfold c
    rw [hg, translatePrimes]
    simp only [df]
  obtain ⟨i,hi⟩ := bWitness n
  rw [← eq, a, gv, b_even_translate hc he] at hi
  refine ⟨z, f 0, i, d, hd, hd0, ?_, ht ho, ?_, ?_⟩
  · by_contra! hi0
    rw [show i = 0 by omega, Function.iterate_zero_apply] at hi
    rw [hi] at he
    omega
  · unfold c at hi
    rw [translatePrimes] at hi
    simpa only [Nat.add_comm i] using hi.symm
  · rw [mul_sum, show f 0+z+d z+1 = z+f z+1 by have := df z; omega]
    have h (j : ℕ) : 2 ^ f 0 * 2 ^ (j + d j) = 2 ^ (j + f j) := by
      rw [← pow_add, show f 0+(j+d j) = j+f j by have := df j; omega]
    simpa only [h] using hs

private lemma prime_b {p : ℕ} (hp : p.Prime) : b p = 2 := by
  have h := translatePrimes (fun _ => 0) 1 (Nat.count Nat.Prime p)
  simp [Nat.nth_prime_zero_eq_two, Nat.nth_count hp] at h
  exact h ▸ b_even_translate (by decide : 2 ≠ 0) dvd_rfl (Nat.count Nat.Prime p)

private lemma g_all_ones (m : ℕ) : g (2^(m+1)-1) = Nat.nth Nat.Prime m := by
  induction m with
  | zero => simp [g, Nat.nth_prime_zero_eq_two]
  | succ m ih =>
    have h : 2 ≤ 2 ^ (m+1) := by
      rw [pow_succ]
      have : 0 < 2^m := by positivity
      omega
    have h' : ∀ j : ℕ, 0 < j → g (2*j+1) = shift (g j) := by
      rintro (_|j) hj
      · omega
      rw [show 2*(j+1)+1 = 2*j+1+2 by omega, g, if_neg (by omega),
        show (2*j+1+2)/2 = j+1 by omega]
    rw [show 2^(m+1+1)-1 = 2*(2^(m+1)-1)+1 by rw [pow_succ]; omega,
      h' _ (by omega), ih, sp (pprime _), pcnt]

private lemma backward {n : ℕ} (hp : n.Prime) (h : ∃ m : ℕ, n = 2^m-1) : a n = b n := by
  obtain ⟨m,rfl⟩ := h
  cases m with
  | zero => norm_num at hp
  | succ m => rw [a, prime_b hp, g_all_ones, prime_b (pprime _)]

-- A count bound from the least common multiple of 1,...,q-1.
private lemma prime_estimate (m : ℕ) :
    Nat.nth Nat.Prime m ≤ (Nat.log 2 (Nat.nth Nat.Prime m) + 1) * (m+1) := by
  let q := Nat.nth Nat.Prime m
  have hq : 2 ≤ q := (pprime m).two_le
  have hsub : q-1+1 = q := by omega
  have hcard : (q-1).primesLE.card = m := by
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primeCounting, hsub]
    exact Nat.primeCounting'_nth_eq m
  have hprod : (q-1).lcmUpto ≤ q^m := by
    calc
      _ = ∏ p ∈ (q-1).primesLE, p ^ (q-1).lcmUpto.factorization p := by
        rw [← Nat.primeFactors_lcmUpto]
        exact Nat.prod_primeFactors_pow_factorization (Nat.lcmUpto_ne_zero _)
      _ ≤ ∏ _p ∈ (q-1).primesLE, q := by
        apply prod_le_prod' -- each factor is the largest power of p below q
        intro p hp
        rw [Nat.factorization_lcmUpto _ (Nat.mem_primesLE.mp hp).2]
        exact (Nat.pow_log_le_self _ (by omega : q-1 ≠ 0)).trans (by omega)
      _ = _ := by rw [prod_const, hcard]
  have b : 2^(q-1) < 2^((Nat.log 2 q + 1)*(m+1)) := by
    calc
      _ ≤ (q-1+1) * (q-1).lcmUpto := Chebyshev.two_pow_le_mul_lcmUpto _
      _ ≤ q^(m+1) := by rw [hsub, pow_succ']; exact Nat.mul_le_mul_left _ hprod
      _ < _ := by
        rw [pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q) (by omega)
  have h := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp b
  change q ≤ (Nat.log 2 q + 1) * (m+1)
  omega

private lemma dyadic_estimate (l : ℕ) : (l * (l+1))^2 ≤ 32 * 2^l := by
  induction l with
  | zero => norm_num
  | succ l ih =>
    by_cases hl : l < 5
    · interval_cases l <;> norm_num
    have hstep : (l+2)^2 ≤ 2*l^2 := by nlinarith
    calc
      _ = (l+2)^2 * (l+1)^2 := by ring
      _ ≤ 2*l^2 * (l+1)^2 := Nat.mul_le_mul_right _ hstep
      _ = 2*(l*(l+1))^2 := by ring
      _ ≤ 2*(32*2^l) := Nat.mul_le_mul_left 2 ih
      _ = _ := by ring

-- The power of two missing from the complement is its leading bit.
private lemma geom_estimate {z : ℕ} {d : ℕ → ℕ} (hd : Monotone d) :
    (∑ j ∈ range z, 2^(j+d j)) < 2^(z+d z) := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [sum_range_succ]
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show z+d z+1 ≤ z+1+d (z+1) by have h : d z ≤ d (z+1) := hd (Nat.le_succ z); omega)
    rw [Nat.two_pow_succ] at hh
    omega

private lemma log_match {k t z : ℕ} {d : ℕ → ℕ} (hd : Monotone d)
    (heq : k + 1 + 2 ^ t * (∑ j ∈ range z, 2 ^ (j + d j)) = 2 ^ (t + z + d z + 1)) :
    Nat.log 2 k = t + z + d z := by
  have hb := Nat.mul_lt_mul_of_pos_left (geom_estimate (z := z) hd) (Nat.two_pow_pos t)
  rw [← pow_add, ← add_assoc] at hb
  rw [Nat.two_pow_succ] at heq
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [Nat.two_pow_succ]; omega)

-- For fixed i and number of factors the whole search is bounded.
private lemma cap_match {k t z i : ℕ} {d : ℕ → ℕ} (hd : Monotone d)
    (ht : 0 < t)
    (hk : k = ∏ j ∈ range (z+1), Nat.nth Nat.Prime (i + d j))
    (hl : Nat.log 2 k = t + z + d z) :
    Nat.nth Nat.Prime (i+d z) ≤ 32 * (i+z+1)^2 ∧
    t + d z ≤ (z+1) * Nat.log 2 (32 * (i+z+1)^2) := by
  let q := Nat.nth Nat.Prime (i+d z)
  let l := Nat.log 2 q
  have hq : 2 ≤ q := (pprime _).two_le
  have hq0 : 0 < q := by omega
  have hl0 : 1 ≤ l := Nat.le_log_of_pow_le (by decide) (by simpa using hq)
  have upper : k < 2^((z+1)*(l+1)) := by
    calc
      _ ≤ ∏ _j ∈ range (z+1), q := by
        rw [hk]
        refine prod_le_prod' ?_
        intro j hj
        exact pmono.monotone (Nat.add_le_add_left (hd (Nat.le_of_lt_succ (mem_range.mp hj))) i)
      _ = q^(z+1) := by rw [prod_const, card_range]
      _ < _ := by
        rw [mul_comm (z+1), pow_mul]
        exact Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q) (by omega)
  have htd : t + d z ≤ (z+1)*l := by
    have hkp : k ≠ 0 := by
      rw [hk]
      exact prod_ne_zero_iff.mpr fun _ _ => (pprime _).ne_zero
    have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_log_le_self 2 hkp).trans_lt upper)
    rw [hl, Nat.mul_add, mul_one] at h1
    omega
  have hindex : i + d z + 1 ≤ l * (i+z+1) := by
    have hli : i ≤ l*i := Nat.le_mul_of_pos_left _ hl0
    nlinarith
  have hqq : q ≤ (l * (l+1)) * (i+z+1) := by
    calc
      _ ≤ (l+1)*(i+d z+1) := prime_estimate _
      _ ≤ (l+1)*(l*(i+z+1)) := Nat.mul_le_mul_left _ hindex
      _ = _ := by ring
  have bound : q ≤ 32 * (i+z+1)^2 := by
    apply Nat.le_of_mul_le_mul_left _ hq0
    calc
      _ = q^2 := by ring
      _ ≤ ((l*(l+1)) * (i+z+1))^2 := Nat.pow_le_pow_left hqq _
      _ = (l*(l+1))^2 * (i+z+1)^2 := mul_pow _ _ _
      _ ≤ (32*q) * (i+z+1)^2 := Nat.mul_le_mul_right _
        ((dyadic_estimate l).trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hq0.ne')))
      _ = _ := by ring
  exact ⟨bound, htd.trans (Nat.mul_le_mul_left _ (Nat.log_mono_right bound))⟩

-- Removing the last ones leaves just one leading one when d z = 0.
private lemma geometric_eq (z : ℕ) : (∑ j ∈ range z, 2^j) + 1 = 2^z := by
  induction z with
  | zero => simp
  | succ z ih => rw [sum_range_succ, Nat.two_pow_succ]; omega

private lemma one_mod4 {p : ℕ} (ho : Odd p) : p^2 ≡ 1 [MOD 4] := by
  obtain ⟨u, rfl⟩ := ho
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' (Nat.succ_le_of_lt (by positivity))]
  exact ⟨u*(u+1), by rw [Nat.sub_eq_iff_eq_add (Nat.succ_le_of_lt (by positivity))]; ring⟩

private lemma dyadic_divisor {p t e : ℕ} (hp : 3 ≤ p) (ho : Odd p)
    (hd : 2^t ∣ p^e + 1) : 2^t ≤ p+1 := by
  rcases Nat.even_or_odd e with ⟨v,hv⟩ | ⟨v,hv⟩
  · by_cases ht : 2 ≤ t
    · have h4 := Nat.pow_dvd_of_le_of_pow_dvd ht hd
      have he : p^e ≡ 1 [MOD 4] := by
        rw [hv, ← two_mul, pow_mul]
        simpa using (one_mod4 ho).pow v
      have hh := (he.add_right 1).dvd_iff (dvd_refl 4)
      exact False.elim ((by decide : ¬ 4 ∣ 1+1) (hh.mp h4))
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) (show t ≤ 1 by omega)
      omega
  · have h2 : 1 ≡ p^2 [MOD 2*(p+1)] := by
      obtain ⟨u, hu⟩ := ho
      rw [Nat.modEq_iff_dvd' (by nlinarith)]
      exact ⟨u, by rw [Nat.sub_eq_iff_eq_add (by nlinarith), hu]; ring⟩
    have hpow : p ≡ p^e [MOD 2*(p+1)] := by
      rw [hv, pow_succ, pow_mul]
      simpa using (h2.pow v).mul_right p
    have low : p ≤ p^e := by
      rw [hv, pow_succ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨w,hw⟩ := (Nat.modEq_iff_dvd' low).mp hpow
    have hpw : p^e = 2*(p+1)*w+p := by omega
    rw [hpw, show 2*(p+1)*w+p+1 = (p+1)*(2*w+1) by ring] at hd
    have hc := Nat.coprime_two_left.mpr (show Odd (2*w+1) from ⟨w,rfl⟩)
    exact Nat.le_of_dvd (by omega) ((hc.pow_left t).dvd_of_dvd_mul_right hd)

private lemma power_large {p : ℕ} (hp : 3 ≤ p) (z : ℕ) :
    (p+1)*(2^(z+2)+1) < p^(z+2+1)+1 := by
  induction z with
  | zero =>
    norm_num
    nlinarith [Nat.mul_le_mul_left (p^2) hp]
  | succ z ih =>
    rw [show z.succ+2+1 = z+2+1+1 by omega, pow_succ p,
      show z.succ+2 = z+2+1 by omega, pow_succ 2]
    have hh := Nat.mul_le_mul_left (p^(z+2+1)) (show 2 ≤ p by omega)
    have hstep : (p+1)*(2^(z+2)*2+1)+(p+1) = 2*((p+1)*(2^(z+2)+1)) := by ring
    omega

private lemma no_flat {p z t : ℕ} (hp : 3 ≤ p) (ho : Odd p) (hz : 0 < z)
    (he : p^(z+1)+1 = 2^t * (2^z+1)) : False := by
  by_cases h1 : z = 1
  · subst z
    have hh : 3 ∣ p^2+1 := ⟨2^t, by simpa [mul_comm] using he⟩
    have h := Nat.dvd_iff_mod_eq_zero.mp hh
    rw [Nat.add_mod, Nat.pow_mod] at h
    have hlt := Nat.mod_lt p (by decide : 0 < 3)
    interval_cases p % 3 <;> norm_num at h
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (show 2 ≤ z by omega)
  have hle := dyadic_divisor hp ho (show 2^t ∣ p^(z+1)+1 from ⟨_,he⟩)
  have hbad := power_large hp w
  rw [hw, Nat.add_comm 2 w] at he
  exact (not_lt_of_ge (he.le.trans (Nat.mul_le_mul_right _ hle))) hbad

private lemma strict_span {z t i k : ℕ} {d : ℕ → ℕ} (hz : 0 < z)
    (hd : Monotone d) (hi : 0 < i)
    (hk : k = ∏ j ∈ range (z+1), Nat.nth Nat.Prime (i + d j))
    (he : k+1+2^t * (∑ j ∈ range z, 2^(j+d j)) = 2^(t+z+d z+1)) :
    0 < d z := by
  by_contra! hh
  have h (j : ℕ) (hj : j ≤ z) : d j = 0 := Nat.eq_zero_of_le_zero ((hd hj).trans hh)
  have hprod : k = (Nat.nth Nat.Prime i)^(z+1) := calc
    _ = ∏ _j ∈ range (z+1), Nat.nth Nat.Prime i := by
      rw [hk]
      exact prod_congr rfl (fun j hj => by rw [h j (Nat.le_of_lt_succ (mem_range.mp hj)), add_zero])
    _ = _ := by simp
  have hs : (∑ j ∈ range z, 2^(j+d j)) = (∑ j ∈ range z, 2^j) := by
    exact sum_congr rfl (fun j hj => by rw [h j (mem_range.mp hj).le, add_zero])
  have hp : 3 ≤ Nat.nth Nat.Prime i := Nat.nth_prime_one_eq_three.symm.le.trans
    (pmono.monotone hi)
  apply no_flat hp ((pprime i).odd_of_ne_two (by omega)) hz (t := t)
  rw [hprod, hs, h z le_rfl, add_zero, pow_succ 2 (t+z), pow_add 2 t z] at he
  have hg := congrArg (fun n : ℕ => 2^t * n) (geometric_eq z)
  simp only [mul_add, mul_one] at hg ⊢
  omega

-- Bound the central binomial coefficient, keeping the contribution of
-- primes in (n,2n]. This is the counting version of the Bertrand argument.
private lemma count_interval {n b : ℕ} (hn : 4 ≤ n) (hb : 2*n ≤ b^2) :
    n.centralBinom ≤ (2*n)^(b+1) * 4^(2*n/3) *
      (2*n)^((2*n).primeCounting - n.primeCounting) := by
  let R := range (2*n+1)
  let M := (range (2*n/3+1)).filter Nat.Prime
  let S := (2*n).primesLE \ n.primesLE
  have hs : S.card = (2*n).primeCounting - n.primeCounting := by
    unfold S
    rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega : n ≤ 2*n)),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  have sb : R.filter (fun p => p ≤ b) ⊆ range (b+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  have mm : R.filter (fun p => p ∈ M) = M := by
    ext p
    simp [R,M]
    omega
  have ss : R.filter (fun p => p ∈ S) = S := by
    ext p
    simp [R,S,Nat.mem_primesLE]
    omega
  calc
    _ = ∏ p ∈ R, p ^ n.centralBinom.factorization p :=
      (Nat.prod_pow_factorization_centralBinom n).symm
    _ ≤ ∏ p ∈ R, (if p ≤ b then 2*n else 1) * (if p ∈ M then p else 1) *
        (if p ∈ S then 2*n else 1) := by
      refine prod_le_prod' ?_
      intro p hp
      have hp2 : p ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp hp)
      have mb : 1 ≤ (if p ∈ M then p else 1) := by
        split
        · exact (mem_filter.mp (by assumption : p ∈ M)).2.pos
        · exact le_rfl
      have sb' : 1 ≤ (if p ∈ S then 2*n else 1) := by split <;> omega
      by_cases hpb : p ≤ b
      · rw [if_pos hpb]
        exact (Nat.pow_factorization_choose_le (by omega : 0 < 2*n)).trans
          (by simpa only [mul_one] using (Nat.mul_le_mul (Nat.mul_le_mul (le_refl (2*n)) mb) sb'))
      rw [if_neg hpb, one_mul]
      by_cases he : n.centralBinom.factorization p = 0
      · rw [he, pow_zero]
        exact one_le_mul_of_one_le_of_one_le mb sb'
      have hprime := Nat.prime_of_mem_primeFactors (n := n.centralBinom)
        (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact he)
      have hle : n.centralBinom.factorization p ≤ 1 := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.factorization_choose_le_one
          (hb.trans_lt (Nat.pow_lt_pow_left (by omega) (by decide)))
      rw [show n.centralBinom.factorization p = 1 by omega, pow_one]
      by_cases hp' : p ≤ n
      · have hpm : p ∈ M := by
          apply mem_filter.mpr
          refine ⟨mem_range.mpr ?_,hprime⟩
          by_contra! h
          exact he (Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
            (by omega) hp' (by omega))
        rw [if_pos hpm]
        exact Nat.le_mul_of_pos_right _ sb'
      · have hps : p ∈ S := by simp [S,Nat.mem_primesLE,hp2,hprime,hp']
        rw [if_pos hps]
        exact hp2.trans (Nat.le_mul_of_pos_left _ mb)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_mul_distrib, ← prod_filter, ← prod_filter, ← prod_filter,
        mm, ss, prod_const, prod_const, hs]
      have hc := card_le_card sb
      rw [card_range] at hc
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) hc)
        (primorial_le_four_pow _))

private lemma growth_aux (r : ℕ) (hr : 11 ≤ r) :
    3 * (r + (r+1)*(2^((r+2)/2)+1+r)) ≤ 2 * 2^r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases h : r ≤ 12
    · interval_cases r <;> norm_num
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ r by omega)
    rw [add_comm] at hk
    have hk' := ih k (by omega) (by omega)
    rw [hk, show (k+2+2)/2 = (k+2)/2+1 by omega, pow_succ,
      pow_add 2 k 2]
    have kk : 11 ≤ k := by omega
    have pos := Nat.zero_le (2^((k+2)/2))
    nlinarith [Nat.mul_le_mul_right (2^((k+2)/2)) kk]

private lemma large_interval (r : ℕ) (hr : 11 ≤ r) :
    r < (2*2^r).primeCounting - (2^r).primeCounting := by
  let n := 2^r
  let b := 2^((r+2)/2)
  have hn : 4 ≤ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ r)
  have hb : 2*n ≤ b^2 := by
    unfold n b
    rw [← pow_mul, mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  have hb' : (2*n).primeCounting - n.primeCounting ≤ r := h
  have hnum : r + (r+1)*(b+1) + 2*(2*n/3) + (r+1)*r ≤ 2*n := by
    have hg : 3*(r+(r+1)*(b+1+r)) ≤ 2*n := growth_aux r hr
    rw [Nat.mul_add (r+1) (b+1)] at hg
    omega
  apply (Nat.not_le.mpr (Nat.four_pow_lt_mul_centralBinom n hn))
  calc
    _ ≤ n*((2*n)^(b+1)*4^(2*n/3)*(2*n)^r) :=
      Nat.mul_le_mul_left _ ((count_interval hn hb).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb')))
    _ = 2^(r+(r+1)*(b+1)+2*(2*n/3)+(r+1)*r) := by
      rw [pow_add 2, pow_add 2, pow_add 2 r ((r+1)*(b+1)), pow_mul 2 (r+1),
        pow_mul 2 2, pow_mul 2 (r+1), pow_succ' 2 r]
      change n*((2*n)^(b+1)*4^(2*n/3)*(2*n)^r) =
        n*(2*n)^(b+1)*4^(2*n/3)*(2*n)^r
      ring
    _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) hnum
    _ = 4^n := by rw [pow_mul]; rfl

private lemma interval_witness {r : ℕ} (s : Finset ℕ) (hc : r ≤ s.card + 1)
    (h : ∀ p ∈ s, 2^r+1 < p ∧ p ≤ 2*2^r ∧ p.Prime) :
    r ≤ (2*2^r).primeCounting - (2^r+1).primeCounting + 1 := by
  have sub : s ⊆ (2*2^r).primesLE \ (2^r+1).primesLE := by
    intro p hp
    obtain ⟨h1,h2,h3⟩ := h p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h2,h3⟩, fun e =>
      (not_le.mpr h1) (Nat.mem_primesLE.mp e).1⟩
  have hl := card_le_card sub
  have := Nat.two_pow_pos r
  rw [card_sdiff_of_subset (Nat.primesLE_mono (by omega : 2^r+1 ≤ 2*2^r)),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hl
  omega

set_option maxHeartbeats 1400000 in
private lemma small_interval (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 10) :
    r ≤ (2*2^r).primeCounting - (2^r+1).primeCounting + 1 := by
  interval_cases r
  · apply interval_witness {7} (by decide)
    simp only [mem_singleton]
    rintro p rfl
    norm_num
  · apply interval_witness {11, 13} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl) <;> norm_num
  · apply interval_witness {19, 23, 29} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl) <;> norm_num
  · apply interval_witness {37, 41, 43, 47} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl|rfl) <;> norm_num
  · apply interval_witness {67, 71, 73, 79, 83} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply interval_witness {131, 137, 139, 149, 151, 157} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply interval_witness {263, 269, 271, 277, 281, 283, 293} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply interval_witness {521, 523, 541, 547, 557, 563, 569, 571} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num
  · apply interval_witness {1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087} (by decide)
    simp only [mem_insert, mem_singleton]
    rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

-- If the first prime is small there are already enough primes below
-- the next power of two to contain the one D places later.
private lemma jump (i d : ℕ) (hd : 1 ≤ d)
    (hp : Nat.nth Nat.Prime i ≤ 2^(d+1)+1) :
    Nat.nth Nat.Prime (i+d) ≤ 2*2^(d+1) := by
  let r := d+1
  have h1 : i+1 ≤ (2^r+1).primeCounting := by
    have hf := Nat.monotone_primeCounting hp
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, if_pos (pprime _), pcnt] at hf
    exact hf
  by_contra! hq
  have h2 : (2*2^r).primeCounting ≤ i+d := by
    have hf := Nat.monotone_primeCounting' (Nat.succ_le_of_lt hq)
    rw [Nat.primeCounting'_nth_eq] at hf
    exact hf
  have hr : r = d+1 := rfl
  by_cases h : r ≤ 10
  · have hv := small_interval r (by omega) h
    omega
  · have hv := large_interval r (by omega)
    have hc : (2^r+1).primeCounting ≤ (2^r).primeCounting + 1 := by
      unfold Nat.primeCounting Nat.primeCounting'
      rw [Nat.count_succ Nat.Prime (2^r+1)]
      split <;> omega
    omega

private lemma semi_lower {i d t : ℕ} (hd : 1 ≤ d)
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) + 1 + 2^t =
      2^t * (2*2^(d+1))) :
    min (2^(d+1)+1) (2^t-1) < Nat.nth Nat.Prime i := by
  by_contra! h
  obtain ⟨hp,hp'⟩ := le_min_iff.mp h
  have hq := jump i d hd hp
  have h4 : 4 ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d+1)
  by_cases ht : t ≤ d+1
  · have hu := Nat.pow_le_pow_right (by decide : 0 < 2) ht
    have hut := Nat.two_pow_pos t
    have hm := Nat.mul_le_mul (show Nat.nth Nat.Prime i+1 ≤ 2^t by omega)
      (le_refl (2*2^(d+1)))
    rw [add_mul, one_mul] at hm
    have hh := Nat.mul_le_mul_left (Nat.nth Nat.Prime i) hq
    omega
  · have hu := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1+1 ≤ t by omega)
    rw [pow_succ] at hu
    have hh := Nat.mul_le_mul hp hq
    have hg := Nat.mul_le_mul (show 2*2^(d+1) ≤ 2^t by omega)
      (show 2^(d+1)+2 ≤ 2*2^(d+1)-1 by omega)
    rw [Nat.mul_sub, mul_one] at hg
    have hl : 2^t ≤ 2^t * (2*2^(d+1)) := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith [Nat.sub_add_cancel hl]

private lemma no_small_factor {i d t : ℕ} (hd : 1 ≤ d)
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) + 1 + 2^t =
      2^t * (2*2^(d+1))) {m : ℕ} (hm : 1 < m)
    (h1 : m ≤ 2^(d+1)+1) (h2 : m ≤ 2^t-1) :
    ¬ m ∣ Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) := by
  intro hm'
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hlt := (Nat.le_of_dvd (by omega : 0 < m) hpm).trans_lt
    ((le_min h1 h2).trans_lt (semi_lower hd he))
  have hle := pmono.monotone (Nat.le_add_right i d)
  rcases hp.dvd_mul.mp (hpm.trans hm') with h|h
  · exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hp (pprime _)).mp h)
  · exact (hlt.trans_le hle).ne ((Nat.prime_dvd_prime_iff_eq hp (pprime _)).mp h)

private lemma mersenne_period {g r : ℕ} (h : g ∣ r) : 2^r ≡ 1 [MOD 2^g-1] := by
  have ha : 1 ≡ 2^g [MOD 2^g-1] :=
    (Nat.modEq_iff_dvd' (Nat.two_pow_pos g)).mpr dvd_rfl
  obtain ⟨v,rfl⟩ := h
  rw [pow_mul]
  simpa using ha.symm.pow v

-- The two runs of ones must have relatively prime lengths.
private lemma coprime_runs {i d t : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) + 1 + 2^t =
      2^t * (2*2^(d+1))) : t.Coprime (d+1) := by
  apply Nat.coprime_of_dvd
  intro g hg hgt hgd
  have g1 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_dvd (by omega) hgd)
  have g2 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_dvd ht hgt)
  have h4 : 4 ≤ 2^g := Nat.pow_le_pow_right (by decide : 0 < 2) hg.two_le
  apply no_small_factor hd he (m := 2^g-1) (by omega) (by omega) (by omega)
  have h1 := mersenne_period hgt
  have h2 := mersenne_period hgd
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel (c := 1+2^t) (d := 1+1) (h1.add_left 1)
  rw [← add_assoc, he]
  simpa using h1.mul (h2.mul_left 2)

-- A second family of small factors comes from 2^g + 1.
private lemma plus_period {i d t : ℕ} (hd : 1 ≤ d) (ht : 0 < t)
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) + 1 + 2^t =
      2^t * (2*2^(d+1))) :
    ∀ g : ℕ, 2*g ∣ d+3 → g ∣ t-1 → 2*g ∣ t-1 := by
  intro g hgd hgt
  have hg : 1 ≤ g := by
    by_contra! hh
    simp [show g = 0 by omega] at hgd
  obtain ⟨v,hv⟩ := hgt
  rcases Nat.even_or_odd v with h|h
  · obtain ⟨w,hw⟩ := h
    exact ⟨w, by rw [hv, hw]; ring⟩
  have h1 := Nat.le_of_dvd (by omega : 0 < d+3) hgd
  have h2 : g ≤ t-1 := by
    have hv' := Nat.odd_iff.mp h
    rw [hv]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hb := Nat.pow_le_pow_right (by decide : 0 < 2) (show g ≤ d+1 by omega)
  have hc := Nat.pow_le_pow_right (by decide : 0 < 2) (show g+1 ≤ t by omega)
  rw [pow_succ] at hc
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  exfalso
  apply no_small_factor hd he (m := 2^g+1) (by omega) (by omega) (by omega)
  have hplus : 2^(t-1)+1 ≡ 0 [MOD 2^g+1] := by
    rw [Nat.modEq_zero_iff_dvd, hv, pow_mul]
    simpa using h.nat_add_dvd_pow_add_pow (2^g) 1
  have hper : 2^(d+3) ≡ 1 [MOD 2^g+1] := by
    refine (mersenne_period hgd).of_dvd ?_
    rw [mul_comm 2 g, pow_mul]
    exact ⟨2^g-1, by
      have h₀ := Nat.two_pow_pos g
      rw [Nat.mul_sub, mul_one]
      have hs := Nat.sub_add_cancel (show 2^g+1 ≤ (2^g+1)*2^g by nlinarith)
      have hsq := Nat.sub_add_cancel (show 1 ≤ (2^g)^2 by nlinarith)
      nlinarith⟩
  have hx := hper.mul_left (2^(t-1))
  rw [mul_one, ← pow_add, show t-1+(d+3) = t+(d+1+1) by omega,
    pow_add 2 t, pow_succ' 2 (d+1), ← he] at hx
  have ht2 : 2^t = 2^(t-1)+2^(t-1) := by
    rw [← Nat.two_pow_succ, Nat.sub_add_cancel ht]
  have h0 := hplus.add hplus
  rw [add_zero] at h0
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel (c := (2^(t-1)+1)+(2^(t-1)+1)) (d := 0) h0
  rw [add_zero]
  convert (hx.add_right 1).trans hplus using 1
  omega

private lemma prime_increment {i j : ℕ} (hi : 0 < i) (hij : i < j) :
    Nat.nth Nat.Prime i + 2 ≤ Nat.nth Nat.Prime j := by
  have h := pmono hij
  have h1 : 3 ≤ Nat.nth Nat.Prime i := Nat.nth_prime_one_eq_three.symm.le.trans
    (pmono.monotone hi)
  have ho := Nat.odd_iff.mp ((pprime i).odd_of_ne_two (by omega))
  have ho' := Nat.odd_iff.mp ((pprime j).odd_of_ne_two (by omega))
  omega

-- For t = 3 and odd D the product would split as (x-3)*(x+3).
private lemma not_three_run {i d t : ℕ} (hi : 0 < i) (hd : 1 ≤ d) (ht : 0 < t)
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) + 1 + 2^t =
      2^t * (2*2^(d+1))) : t = 3 → Even d := by
  rintro rfl
  rw [Nat.even_iff]
  by_contra h
  by_cases hd' : d = 1
  · subst d
    have h4 := plus_period hd ht he 2 (by decide) (by decide)
    exact (by decide : ¬ 2*2 ∣ 3-1) h4
  let x := 2^(d/2+3)
  have hx : 8 ≤ x := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ d/2+3)
  have hpow : 2^3 * (2*2^(d+1)) = x^2 := by
    unfold x
    rw [← pow_mul, mul_comm 2 (2^(d+1)), ← pow_succ, ← pow_add]
    congr 1
    omega
  rw [hpow] at he
  let p := Nat.nth Nat.Prime i
  let q := Nat.nth Nat.Prime (i+d)
  have hl : p < q := pmono (by omega)
  have hp : p.Prime := pprime _
  have hq : q.Prime := pprime _
  have hv : p*q+1+2^3 = x^2 := he
  have hmul : (x-3)*(x+3) = p*q := by
    have h3 := Nat.sub_add_cancel (show 3 ≤ x by omega)
    nlinarith
  have hlt : x-3 < q := by
    by_contra! hge
    exact (Nat.mul_lt_mul_of_pos_right hl hq.pos).not_ge
      ((Nat.mul_le_mul hge (show q ≤ x+3 by omega)).trans hmul.le)
  have co : Nat.Coprime (x-3) q := Nat.coprime_comm.mp
    (hq.coprime_iff_not_dvd.mpr (fun hq' => hlt.not_ge (Nat.le_of_dvd (by omega) hq')))
  have hfac := co.dvd_of_dvd_mul_right (show x-3 ∣ p*q from ⟨_,hmul.symm⟩)
  have heqp : x-3 = p := ((Nat.dvd_prime hp).mp hfac).resolve_left (by omega)
  rw [heqp] at hmul
  have heqq := Nat.eq_of_mul_eq_mul_left hp.pos hmul
  have hgap : Nat.nth Nat.Prime (i+d) = Nat.nth Nat.Prime i + 6 := by
    change q = p+6
    omega
  have h1 := prime_increment hi (show i < i+1 by omega)
  have h2 := prime_increment (by omega : 0 < i+1) (show i+1 < i+2 by omega)
  have h3 := prime_increment (by omega : 0 < i+2) (show i+2 < i+d by omega)
  have no3 (j : ℕ) (hj : i ≤ j) : ¬ 3 ∣ Nat.nth Nat.Prime j := by
    have hb := pmono.monotone hj
    have hc : 5 ≤ Nat.nth Nat.Prime i := by change 5 ≤ p; omega
    intro h3'
    rcases (Nat.dvd_prime (pprime j)).mp h3' with h4|h4 <;> omega
  have n1 := no3 i le_rfl
  have n2 := no3 (i+1) (by omega)
  have n3 := no3 (i+2) (by omega)
  omega

private lemma semi_index {i d t : ℕ} (hi : 0 < i) (hd : 1 ≤ d) (ht : 0 < t)
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+d) + 1 + 2^t =
      2^t * (2*2^(d+1))) : 2 ≤ i := by
  by_contra! h
  have hh := semi_lower hd he
  rw [show i = 1 by omega, Nat.nth_prime_one_eq_three] at he hh
  have hb : 4 ≤ 2^(d+1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ d+1)
  have ht1 : t = 1 := by
    by_contra h'
    have hb' : 4 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ t)
    omega
  rw [ht1, ← pow_succ', ← pow_add] at he
  have hdv : 3 ∣ 2^(1+(d+1+1)) := ⟨Nat.nth Nat.Prime (1+d)+1, by omega⟩
  exact (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdv)

private lemma valuation_filter {Q S t u : ℕ} (ho : Odd S) (hu : 0 < u)
    (he : Q+1+2^t*S = 2^t*2^u) :
    (Q+1) % 2^(t+1) = 2^t ∧ 2^u-S ∣ Q+1 := by
  have hs : S ≤ 2^u := Nat.le_of_mul_le_mul_left (by omega : 2^t*S ≤ 2^t*2^u)
    (Nat.two_pow_pos t)
  have hq : Q+1 = 2^t * (2^u-S) := by rw [Nat.mul_sub]; omega
  have hu2 := Nat.pow_dvd_pow 2 hu
  have heven : 2 ∣ 2^u := hu2
  have hs' := Nat.odd_iff.mp ho
  rw [hq, pow_succ, Nat.mul_mod_mul_left, show (2^u-S)%2 = 1 by omega, mul_one]
  exact ⟨rfl,dvd_mul_left _ _⟩

private lemma odd_mask {d : ℕ → ℕ} {z : ℕ} (hz : 0 < z) (h0 : d 0 = 0) :
    Odd (∑ j ∈ range z, 2^(j+d j)) := by
  cases z with
  | zero => omega
  | succ z =>
    rw [sum_range_succ', h0, zero_add, pow_zero]
    have hd : 2 ∣ ∑ k ∈ range z, 2^(k+1+d (k+1)) := by
      apply dvd_sum
      intro j _
      exact Nat.pow_dvd_pow 2 (by omega : 1 ≤ j+1+d (j+1))
    rw [Nat.odd_iff]
    omega

-- A strictly positive additive term makes the comparison strict even
-- when using just the weak inequality in Bertrand's postulate.
private lemma next_le_double (j : ℕ) :
    Nat.nth Nat.Prime (j+1) ≤ 2 * Nat.nth Nat.Prime j := by
  obtain ⟨p,hp,hlt,hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ (pprime j).ne_zero
  have bound : j < Nat.count Nat.Prime p := by
    apply pmono.lt_iff_lt.mp
    rwa [Nat.nth_count hp]
  exact (pmono.monotone bound).trans ((Nat.nth_count hp).le.trans hle)

private lemma crossing {A C i u D B : ℕ} (hc : 0 < C) (hD : D ≤ B)
    (he : A * Nat.nth Nat.Prime (i+D) + C = 2^(u+D)) :
    ((range B).filter (fun r => 2^(u+r) < A * Nat.nth Nat.Prime (i+r) + C)).card = D := by
  let f := fun r => A * Nat.nth Nat.Prime (i+r) + C
  have hdbl (j : ℕ) : f (j+1) < 2 * f j := by
    have hh := Nat.mul_le_mul_left A (next_le_double (i+j))
    unfold f
    rw [← Nat.add_assoc]
    rw [mul_left_comm A 2] at hh
    omega
  have lo (j : ℕ) (hj : j < D) : 2^(u+j) < f j := by
    by_contra! h
    have h' (m : ℕ) (hm : j < m) : f m < 2^(u+m) := by
      induction m, hm using Nat.le_induction with
      | base =>
        rw [Nat.add_succ, pow_succ']
        exact (hdbl j).trans_le (Nat.mul_le_mul_left _ h)
      | succ m _ ih =>
        rw [← Nat.add_assoc, pow_succ']
        exact (hdbl m).trans_le (Nat.mul_le_mul_left _ ih.le)
    exact he.not_lt (h' D hj)
  have hi (j : ℕ) (hj : D ≤ j) : f j ≤ 2^(u+j) := by
    induction j, hj using Nat.le_induction with
    | base => exact he.le
    | succ j _ ih =>
      rw [← Nat.add_assoc, pow_succ']
      exact (hdbl j).le.trans (Nat.mul_le_mul_left _ ih)
  suffices h : (range B).filter (fun r => 2^(u+r) < f r) = range D by
    rw [show (range B).filter (fun r => 2^(u+r) < A * Nat.nth Nat.Prime (i+r) + C)
      = range D from h, card_range]
  ext j
  rw [mem_filter, mem_range, mem_range]
  exact ⟨fun h => lt_of_not_ge (fun e => h.2.not_ge (hi j e)),
    fun h => ⟨h.trans_le hD, lo j h⟩⟩

private lemma conclude_two (h1 : H1) {i t D : ℕ} (hi : 0 < i) (ht : 0 < t)
    (hd : 0 < D)
    (hq : Nat.nth Nat.Prime (i+D) ≤ 32 * (i+2)^2)
    (hb : t+D ≤ 2 * Nat.log 2 (32 * (i+2)^2))
    (he : Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+D) + 1 + 2^t =
      2^t * (2*2^(D+1))) : False := by
  have hj := semi_index hi hd ht he
  have hc := crossing (A := Nat.nth Nat.Prime i) (i := i) (C := 1+2^t)
    (u := t+2) (by positivity) ((Nat.le_add_left D t).trans hb) (by
      rw [← add_assoc, he, show t+2+D = t+(D+1+1) by omega, pow_add 2 t,
        pow_succ' 2 (D+1)])
  have hu := valuation_filter (Q := Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i+D))
    (t := t) (S := 1) (u := D+2) (by decide) (by omega) (by
      rw [mul_one, he, pow_succ' 2 (D+1)])
  have hh := h1 i t hj ht
  dsimp only at hh
  rw [hc] at hh
  exact hh hd hb hq (semi_lower hd he) (coprime_runs hd ht he) (plus_period hd ht he)
    (not_three_run hi hd ht he) hu.1 hu.2

private lemma conclude_many (h2 : H2) {i z t : ℕ} {d : ℕ → ℕ}
    (hi : 0 < i) (hz : 2 ≤ z) (ht : 0 < t) (hd : Monotone d) (h0 : d 0 = 0)
    (hD : 0 < d z)
    (hq : Nat.nth Nat.Prime (i+d z) ≤ 32 * (i+z+1)^2)
    (hb : t+d z ≤ (z+1) * Nat.log 2 (32 * (i+z+1)^2))
    (he : (∏ j ∈ range z, Nat.nth Nat.Prime (i+d j)) * Nat.nth Nat.Prime (i+d z)
      + 1 + 2^t * (∑ j ∈ range z, 2^(j+d j)) = 2^(t+z+d z+1)) : False := by
  let B := (z+1) * Nat.log 2 (32 * (i+z+1)^2)
  let f : Fin z → Fin B := fun j => ⟨d j.val, lt_of_le_of_lt (hd j.isLt.le)
    (by unfold B; omega)⟩
  have hm : Monotone f := fun _ _ h => hd h
  have hf (j : Fin z) (hj : j.val = 0) : (f j).val = 0 := by
    change d j.val = 0
    rw [hj,h0]
  have hh := h2 i z t hi hz ht f hm hf
  have ha : (∏ j, Nat.nth Nat.Prime (i+(f j).val)) =
      ∏ j ∈ range z, Nat.nth Nat.Prime (i+d j) :=
    Fin.prod_univ_eq_prod_range (fun j => Nat.nth Nat.Prime (i+d j)) z
  have hs : (∑ j, 2^(j.val + (f j).val)) = ∑ j ∈ range z, 2^(j+d j) :=
    Fin.sum_univ_eq_sum_range (fun j => 2^(j+d j)) z
  let A := ∏ j ∈ range z, Nat.nth Nat.Prime (i+d j)
  let S := ∑ j ∈ range z, 2^(j+d j)
  have hc := crossing (A := A) (i := i) (C := 1+2^t*S) (u := t+z+1)
    (by omega) ((Nat.le_add_left (d z) t).trans hb) (by
      unfold A S
      rw [← add_assoc, he, show t+z+1+d z = t+z+d z+1 by omega])
  have hu := valuation_filter (Q := A * Nat.nth Nat.Prime (i+d z)) (t := t)
    (odd_mask (by omega : 0 < z) h0) (by omega : 0 < z+d z+1) (by
      unfold A
      rw [he, ← pow_add, show t+(z+d z+1) = t+z+d z+1 by omega])
  dsimp only at hh
  rw [ha, hs, hc] at hh
  exact hh hD (fun j => hd j.isLt.le) hb hq hu.1 hu.2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364297.main := by
  intro h1 h2 k ho
  refine ⟨fun heq => ?_, fun h => backward h.1 h.2⟩
  obtain ⟨z,t,i,d,hd,h0,hi,ht,hk,he⟩ := extract_match k ho heq
  by_cases hz : z = 0
  · subst z
    simp only [sum_range_zero, mul_zero, add_zero, h0] at he
    have hp : k = Nat.nth Nat.Prime i := by simpa [h0] using hk
    exact ⟨hp.symm ▸ pprime i, t+1, by omega⟩
  have hz' := Nat.pos_of_ne_zero hz
  have hD := strict_span hz' hd hi hk he
  have ht' := ht hz'
  have ⟨hq,hb⟩ := cap_match hd ht' hk (log_match hd he)
  exfalso
  rw [hk, prod_range_succ] at he
  by_cases htwo : z = 1
  · subst z
    apply conclude_two h1 hi ht' hD hq hb
    simp only [prod_range_one, sum_range_one, h0, Nat.add_zero, pow_zero, mul_one] at he
    rw [he, ← pow_succ', ← pow_add, show t+1+d 1+1 = t+(d 1+1+1) by omega]
  exact conclude_many h2 hi (by omega) ht' hd h0 hD hq hb he

end OMA.R_oeis_a364297_R2
