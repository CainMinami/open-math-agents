import OMAReductions.R_oeis_a366278_R1
import Mathlib

-- Credit: @djinyus
-- Credit: @kumagi
-- Source: https://oeis.org/A366278
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2998431ea5c9d6c877b07ec9960e2a0ea760658a/reductions/oeis-a366278.R1.H1.R1.lean (via LTS Wiki)
/-
Descent by cutting the binary expansion of a fourth power.
The unshift, complement, length, packing and band lemmas are adapted
from @kumagi's Apache-2.0 R1 file, following @perturbedmuffin's gap idea.

For a least admissible x, a smaller odd fourth power a⁴ > 1 cannot be a
suffix of x⁴. A four-bit block straddling the cut would force the masked
sum strictly between two consecutive multiples of the cut modulus.
Thus each signed approximation x ≡ ±a mod 2^j costs a⁴ ≥ 2^(j+2).
The last two bits of precision come from factoring the fourth powers.
The two tests separate a first gap of length three from longer gaps.
-/

namespace OMA.R_oeis_a366278_R1_H1_R3
open OMA.S_oeis_a366278 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a8804e3eb0849159befca41260cc4777c78abee8/reductions/oeis-a366278.R1.lean#L45-L56 (via LTS Wiki)
private theorem dvd_exponent {d n : ℕ} :
    d ∣ powerExponent n ↔ ∀ p : ℕ, d ∣ n.factorization p := by
  rw [powerExponent, Finset.dvd_gcd_iff]
  constructor
  · intro h p
    by_cases hp : p ∈ n.primeFactors
    · exact h p hp
    · have hz : n.factorization p = 0 := by
        simpa [Nat.support_factorization] using (Finsupp.notMem_support_iff.mp
          (show p ∉ n.factorization.support by simpa [Nat.support_factorization] using hp))
      simp [hz]
  · intro h p _; exact h p

private theorem unshift {a n : ℕ} (h : 4 ∣ powerExponent (2^a * shiftPrimes n)) :
    4 ∣ a ∧ 4 ∣ powerExponent n := by
  classical
  let Q (p : ℕ) := sInf {q : ℕ | p < q ∧ q.Prime}
  have spec (p) : p < Q p ∧ (Q p).Prime := by
    apply Nat.sInf_mem (s := {q : ℕ | p < q ∧ q.Prime})
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (p+1)
    exact ⟨q,hq,hprime⟩
  have inj {p r : ℕ} (hp : p.Prime) (hr : r.Prime) (he : Q p = Q r) : p = r := by
    have lt {i j : ℕ} (hj : j.Prime) (hij : i < j) : Q i ≤ j :=
      Nat.sInf_le (show j ∈ {q : ℕ | i < q ∧ q.Prime} from ⟨hij,hj⟩)
    rcases lt_trichotomy p r with hl | hl | hl
    · have := lt hr hl
      have := (spec r).1
      omega
    · exact hl
    · have := lt hp hl
      have := (spec p).1
      omega
  have big (p) (hp : p ∈ n.primeFactors) : 2 < Q p :=
    (Nat.prime_of_mem_primeFactors hp).two_le.trans_lt (spec p).1
  have nz (p) (_ : p ∈ n.primeFactors) : Q p ^ n.factorization p ≠ 0 :=
    pow_ne_zero _ (spec p).2.ne_zero
  have eq (r : ℕ) : 4 ∣ (2^a).factorization r +
      ∑ p ∈ n.primeFactors, (Q p ^ n.factorization p).factorization r := by
    have hh := dvd_exponent.mp h r
    change 4 ∣ (2^a * ∏ p ∈ n.primeFactors, Q p ^ n.factorization p).factorization r at hh
    rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr nz), Finsupp.add_apply,
      Nat.factorization_prod_apply nz] at hh
    exact hh
  constructor
  · specialize eq 2
    rw [sum_eq_zero] at eq
    · simpa [Nat.prime_two.factorization_pow] using eq
    · intro p hp
      rw [(spec p).2.factorization_pow, Finsupp.single_eq_of_ne (big p hp).ne]
  · rw [powerExponent, Finset.dvd_gcd_iff]
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    specialize eq (Q p)
    rw [sum_eq_single p, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_of_ne (big p hp).ne', (spec p).2.factorization_pow,
      Finsupp.single_eq_same, zero_add] at eq
    · exact eq
    · intro r hr ne
      have hpr : Q p ≠ Q r := fun e => ne (inj pp (Nat.prime_of_mem_primeFactors hr) e).symm
      rw [(spec r).2.factorization_pow, Finsupp.single_eq_of_ne hpr]
    · exact fun bad => False.elim (bad hp)

private theorem fourth {m : ℕ} (hm : 0 < m) (h : 4 ∣ powerExponent m) :
    ∃ x : ℕ, m = x^4 := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 4), ?_⟩
  rw [← prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p := by
      simpa [Finsupp.prod, Nat.support_factorization] using
        (Nat.prod_factorization_pow_eq_self hm.ne').symm
    _ = _ := by
      apply prod_congr rfl
      intro p _
      rw [← pow_mul, Nat.div_mul_cancel (dvd_exponent.mp h p)]

-- Append k disjoint four-bit blocks starting at position L.
private theorem blocks {L r : ℕ} {S : Finset ℕ}
    (bound : ∀ i ∈ S, i+4 ≤ L)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j)
    (eq : r + 15 * (∑ i ∈ S, 2^i) = 2^L) (k : ℕ) :
    ∃ T : Finset ℕ, (0 ∈ S ∨ (L = 0 ∧ 0 < k) → 0 ∈ T) ∧
      (∀ i ∈ T, i+4 ≤ L+4*k) ∧
      (∀ i ∈ T, ∀ j ∈ T, i < j → i+4 ≤ j) ∧
      r + 15 * (∑ i ∈ T, 2^i) = 2^(L+4*k) := by
  induction k with
  | zero =>
    simp only [mul_zero, add_zero]
    exact ⟨S, by simp, bound, sep, eq⟩
  | succ k ih =>
    obtain ⟨T, h0, hb, hs, he⟩ := ih
    let b := L+4*k
    have hnot : b ∉ T := fun h => by have := hb _ h; unfold b at *; omega
    refine ⟨insert b T, ?_, ?_, ?_, ?_⟩
    · intro h
      by_cases z : b = 0
      · simp [z]
      · apply mem_insert_of_mem
        apply h0
        unfold b at z
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h.1, by have := h.1; omega⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · unfold b; omega
      · have := hb _ hi; omega
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
      · omega
      · have := hb _ hj; unfold b at *; omega
      · exact hb _ hi
      · exact hs _ hi _ hj hij
    · rw [sum_insert hnot, show L+4*(k+1) = b+4 by unfold b; omega, pow_add 2 b 4]
      change r + 15 * (∑ i ∈ T, 2^i) = 2^b at he
      linarith

-- Carry along the pending number of zeros. The terminal one contributes one
-- extra factor of two, so its block count uses a+1 instead of a.
private theorem encode {f : ℕ → ℕ} (hf : HasPermutationRule f) (n : ℕ) (hn : 0 < n)
    (a : ℕ) (h : 4 ∣ powerExponent (2^a * f n)) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ (∀ i ∈ S, i+4 ≤ (Nat.digits 2 n).length+a) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j) ∧
      Nat.ofDigits 2 (Nat.digits 2 n).reverse + 15 * (∑ i ∈ S, 2^i) =
        2^((Nat.digits 2 n).length+a) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases one : n = 1
    · subst n
      rw [hf.2.1, ← pow_succ] at h
      have hv := dvd_exponent.mp h 2
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hv
      obtain ⟨k,hk⟩ := hv
      obtain ⟨T,h0,hb,hs,he⟩ := blocks (L := 0) (r := 1) (S := ∅)
        (by simp) (by simp) (by simp) k
      have hlen : (Nat.digits 2 1).length+a = 0+4*k := by
        rw [show Nat.digits 2 1 = [1] by decide]
        simp only [List.length_cons, List.length_nil]
        omega
      rw [hlen]
      exact ⟨T,h0 (Or.inr ⟨rfl,by omega⟩),hb,hs,by
        rw [show Nat.ofDigits 2 (Nat.digits 2 1).reverse = 1 by decide]; exact he⟩
    let t := n/2
    have ht : 0 < t := by unfold t; omega
    have hlt : t < n := by unfold t; omega
    rcases show n = 2*t ∨ n = 2*t+1 by unfold t; omega with even | odd
    · have dig : Nat.digits 2 n = 0 :: Nat.digits 2 t := by
        rw [even, Nat.digits_base_mul (by decide : 1 < 2) ht]
      rw [even, (hf.2.2 t ht).1, ← mul_assoc, ← pow_succ] at h
      rw [dig, Nat.ofDigits_reverse_cons, List.length_cons, mul_zero, add_zero,
        show (Nat.digits 2 t).length + 1 + a = (Nat.digits 2 t).length + (a+1) by omega]
      exact ih t hlt ht _ h
    · have dig : Nat.digits 2 n = 1 :: Nat.digits 2 t := by
        rw [odd, add_comm]
        exact Nat.digits_add 2 (by decide) 1 t (by decide) (by simp)
      rw [odd, (hf.2.2 t ht).2] at h
      obtain ⟨⟨k,hk⟩,htf⟩ := unshift h
      obtain ⟨S,hz,hb,hs,he⟩ := ih t hlt ht 0 (by simpa using htf)
      simp only [add_zero] at hb he
      rw [dig, Nat.ofDigits_reverse_cons, List.length_cons, mul_one, hk]
      have eq : Nat.ofDigits 2 (Nat.digits 2 t).reverse + 2^(Nat.digits 2 t).length +
          15 * (∑ i ∈ S, 2^i) = 2^((Nat.digits 2 t).length+1) := by
        rw [pow_succ]; omega
      obtain ⟨T,h0,hb',hs',he'⟩ := blocks (S := S) (by
        intro i hi
        have := hb _ hi
        omega) hs eq k
      exact ⟨T,h0 (Or.inl hz),hb',hs',he'⟩

private theorem complement {f : ℕ → ℕ} (hf : HasPermutationRule f) {m : ℕ}
    (hm : 1 < m) (ho : Odd m)
    (h : 4 ∣ powerExponent (f (reverseOddPart m))) :
    ∃ S : Finset ℕ, 0 ∈ S ∧ (∀ i ∈ S, i+4 ≤ (Nat.digits 2 m).length) ∧
      (∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j) ∧
      m + 15 * (∑ i ∈ S, 2^i) = 2^(Nat.digits 2 m).length := by
  let n := Nat.ofDigits 2 (Nat.digits 2 m).reverse
  have ht := Nat.factorization_eq_zero_of_not_dvd ho.not_two_dvd_nat
  have rev : reverseOddPart m = n := by simp [reverseOddPart, ht, n]
  have dig : Nat.digits 2 n = (Nat.digits 2 m).reverse := by
    apply Nat.digits_ofDigits _ (by decide)
    · intro i hi
      exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hi)
    · intro hi
      rw [List.getLast_reverse]
      simp [Nat.digits_def' (by decide : 1 < 2) (by omega : 0 < m), Nat.odd_iff.mp ho]
  have np : 0 < n := by
    apply Nat.pos_of_ne_zero
    rw [← Nat.digits_ne_nil_iff_ne_zero (b := 2), dig]
    simpa using (Nat.digits_ne_nil_iff_ne_zero (b := 2)).mpr (by omega : m ≠ 0)
  rw [rev] at h
  have res := encode hf n np 0 (by simpa using h)
  simpa only [dig, List.reverse_reverse, List.length_reverse, Nat.ofDigits_digits, add_zero] using res

-- Reduction modulo 5 forces a whole number of hexadecimal places.
private theorem length_mod {x z L : ℕ} (eq : x^4 + 15*z = 2^L) : 4 ∣ L := by
  have small : x^4 % 5 = 0 ∨ x^4 % 5 = 1 := by
    rw [Nat.pow_mod]
    have := Nat.mod_lt x (by decide : 0 < 5)
    interval_cases x % 5 <;> decide
  have pow : 2^L % 5 = 2^(L%4) % 5 := by
    conv => lhs; rw [← Nat.mod_add_div L 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (2^4), show 2^4%5 = (1 : ℕ) by decide]
    simp
  have := Nat.mod_lt L (by decide : 0 < 4)
  have h : L%4 = 0 := by
    interval_cases L%4 <;> norm_num at pow <;> omega
  exact Nat.dvd_of_mod_eq_zero h

private theorem pack (S : Finset ℕ) (L : ℕ)
    (hb : ∀ i ∈ S, i+4 ≤ L) (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j) :
    15 * (∑ i ∈ S, 2^i) < 2^L := by
  induction S using Finset.induction_on_max generalizing L with
  | empty => simp
  | @insert a S ha ih =>
    have sm : ∀ i ∈ S, i+4 ≤ a := fun i hi =>
      hs i (mem_insert_of_mem hi) a (mem_insert_self _ _) (ha i hi)
    have old := ih a sm (fun i hi j hj =>
      hs i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
    have new := Nat.pow_le_pow_right (by decide : 0 < 2) (hb a (mem_insert_self _ _))
    rw [pow_add 2 a 4] at new
    rw [sum_insert (by intro h; exact (ha _ h).false)]
    linarith

private theorem bands (S : Finset ℕ) (k x : ℕ) (h0 : 0 ∈ S)
    (hb : ∀ i ∈ S, i+4 ≤ 4*k)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j)
    (eq : x^4 + 15 * (∑ i ∈ S, 2^i) = 2^(4*k)) (half : 2^(4*k) ≤ 2*x^4) :
    (5 * 2^k < 6*x ∧ 7*x < 6 * 2^k) ∨ 13 * 2^k < 14*x := by
  have pw : 2^(4*k) = (2^k)^4 := by rw [← pow_mul, Nat.mul_comm]
  have pos : 0 < 2^(4*k) := by positivity
  have lower : 5 * 2^k < 6*x := by
    by_contra! bad
    have h := Nat.pow_le_pow_left bad 4
    simp only [mul_pow] at h
    rw [pw] at half pos
    linarith
  have cap (i) (hi : i ∈ S) : i+5 ≤ 4*k := by
    by_contra! bad
    have h := hb i hi
    have hp : 2^(4*k) = 2^i * 16 := by rw [show 4*k = i+4 by omega, pow_add]; norm_num
    have le : 2^i ≤ ∑ j ∈ S, 2^j :=
      single_le_sum (f := fun j => 2^j) (fun _ _ => Nat.zero_le _) hi
    omega
  by_cases top : ∃ i ∈ S, i+5 = 4*k
  · obtain ⟨i,hi,he⟩ := top
    have hp : 2^(4*k) = 2^i * 32 := by rw [← he, pow_add]; norm_num
    have le : 2^i ≤ ∑ j ∈ S, 2^j :=
      single_le_sum (f := fun j => 2^j) (fun _ _ => Nat.zero_le _) hi
    refine Or.inl ⟨lower, ?_⟩
    by_contra! bad
    have h := Nat.pow_le_pow_left bad 4
    simp only [mul_pow] at h
    rw [← pw] at h
    linarith
  · have bound : ∀ i ∈ S, i+4 ≤ 4*k-2 := by
      intro i hi
      have := cap i hi
      have ne : i+5 ≠ 4*k := fun e => top ⟨i,hi,e⟩
      omega
    have z := pack S _ bound hs
    have hp : 2^(4*k) = 2^(4*k-2) * 4 := by
      have := cap _ h0
      rw [show 2^(4*k-2) * 4 = 2^(4*k-2+2) by rw [pow_add]; norm_num,
        Nat.sub_add_cancel (by omega)]
    apply Or.inr
    by_contra! bad
    have h := Nat.pow_le_pow_left bad 4
    simp only [mul_pow] at h
    rw [← pw] at h
    linarith

private theorem lower_mask {x a L j : ℕ} (S : Finset ℕ)
    (eq : x^4 + 15 * (∑ i ∈ S, 2^i) = 2^L)
    (ax : a < x) (dv : 2^j ∣ x^4-a^4) (jl : j ≤ L) :
    2^j ∣ a^4 + 15 * (∑ i ∈ S with i < j, 2^i) := by
  have high : 2^j ∣ ∑ i ∈ S with ¬ i < j, 2^i := by
    apply dvd_sum
    intro i hi
    exact pow_dvd_pow _ (le_of_not_gt (mem_filter.mp hi).2)
  have low : 2^j ∣ x^4 + 15 * (∑ i ∈ S with i < j, 2^i) := by
    rw [← sum_filter_add_sum_filter_not S (fun i => i < j), mul_add, ← add_assoc] at eq
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right high 15)).mpr
      (eq.symm ▸ pow_dvd_pow 2 jl)
  have le := Nat.pow_le_pow_left ax.le 4
  have v := Nat.dvd_sub low dv
  rwa [show x^4 + 15 * (∑ i ∈ S with i < j, 2^i) - (x^4-a^4) =
    a^4 + 15 * (∑ i ∈ S with i < j, 2^i) by omega] at v

private theorem cut {x a L : ℕ} (S : Finset ℕ) (h0 : 0 ∈ S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j)
    (eq : x^4 + 15 * (∑ i ∈ S, 2^i) = 2^L)
    (ha : 1 < a) (oa : Odd a) (ax : a < x)
    {n : ℕ} (lt : a^4 < 2^n) (dv : 2^n ∣ x^4-a^4) :
    ∃ j : ℕ, ∃ T : Finset ℕ, 0 ∈ T ∧ (∀ i ∈ T, i+4 ≤ j) ∧
      (∀ i ∈ T, ∀ k ∈ T, i < k → i+4 ≤ k) ∧
      a^4 + 15 * (∑ i ∈ T, 2^i) = 2^j ∧ 2^j ≤ 2*a^4 := by
  let j := (Nat.digits 2 (a^4)).length
  have al : a^4 < 2^j := Nat.lt_base_pow_length_digits (by decide)
  have ah : 2^j ≤ 2*a^4 := Nat.base_pow_length_digits_le 2 _ (by decide) (by positivity)
  have ap : 1 < a^4 := one_lt_pow₀ ha (by decide)
  have jp : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero] at al
    omega
  have small (i : ℕ) (hi : i < j) : 2^i < a^4 := by
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
    rw [pow_succ] at le
    by_cases hz : i = 0
    · simpa [hz] using ap
    have even : 2 ∣ 2^i := dvd_pow_self 2 hz
    have odd := (oa.pow (n := 4)).not_two_dvd_nat
    omega
  have bound (b : ℕ) (ab : a^4 < 2^b) : j ≤ b :=
    le_of_not_gt fun h => (small b h).not_ge ab.le
  have jl := bound L (by have := Nat.pow_lt_pow_left ax (by decide : 4 ≠ 0); omega)
  let T := S.filter fun i => i < j
  have hz : 0 ∈ T := mem_filter.mpr ⟨h0,jp⟩
  have ts : ∀ i ∈ T, ∀ k ∈ T, i < k → i+4 ≤ k :=
    fun _ hi _ hk => hs _ (mem_filter.mp hi).1 _ (mem_filter.mp hk).1
  have d : 2^j ∣ a^4 + 15 * (∑ i ∈ T, 2^i) :=
    lower_mask S eq ax ((pow_dvd_pow _ (bound n lt)).trans dv) jl
  have hb : ∀ i ∈ T, i+4 ≤ j := by
    intro i hi
    by_contra! cross
    have il := (mem_filter.mp hi).2
    have cap : ∀ k ∈ T, k+4 ≤ i+4 := by
      intro k hk
      have kl := (mem_filter.mp hk).2
      by_cases h : i < k
      · have := ts _ hi _ hk h; omega
      omega
    have z := pack T _ cap ts
    have lo : 2^i ≤ ∑ k ∈ T, 2^k :=
      single_le_sum (f := fun k => 2^k) (fun _ _ => Nat.zero_le _) hi
    have si := small i il
    have ds := Nat.dvd_sub d (pow_dvd_pow 2 cross.le)
    rw [pow_add 2 i 4, show (2:ℕ)^4 = 16 by decide] at z ds
    have := Nat.le_of_dvd (by omega) ds
    omega
  have z := pack T _ hb ts
  refine ⟨j,T,hz,hb,ts,?_,ah⟩
  have le := Nat.le_of_dvd (by omega) d
  by_contra ne
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d (dvd_refl (2^j)))
  omega

private theorem gain {x a j : ℕ} (ox : Odd x) (oa : Odd a) (ax : a < x)
    (near : 2^j ∣ x-a ∨ 2^j ∣ x+a) : 2^(j+2) ∣ x^4-a^4 := by
  have eq : x^4 - a^4 = (x-a)*(x+a)*(x^2+a^2) := by
    apply Nat.sub_eq_of_eq_add
    zify [ax.le]
    ring
  have even : 2 ∣ x^2+a^2 := by
    have h := Nat.odd_iff.mp (ox.pow (n := 2))
    have h' := Nat.odd_iff.mp (oa.pow (n := 2))
    omega
  rw [eq, pow_succ, pow_succ]
  apply Nat.mul_dvd_mul _ even
  rw [Nat.odd_iff] at ox oa
  rcases near with h | h
  · exact Nat.mul_dvd_mul h (by omega)
  · rw [mul_comm (x-a)]
    exact Nat.mul_dvd_mul h (by omega)

private theorem bottom {x L : ℕ} (S : Finset ℕ) (h0 : 0 ∈ S)
    (hb : ∀ i ∈ S, i+4 ≤ L) (hs : ∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j)
    (eq : x^4 + 15 * (∑ i ∈ S, 2^i) = 2^L) (hx : 1 < x) :
    x^4 % 32 = 17 ∨ x^4 % 256 = 1 := by
  have dv (n : ℕ) (hn : n ≤ L) : 2^n ∣ x^4 + 15 * (∑ i ∈ S with i < n, 2^i) := by
    have high : 2^n ∣ ∑ i ∈ S with ¬ i < n, 2^i := by
      apply dvd_sum
      intro i hi
      exact pow_dvd_pow _ (le_of_not_gt (mem_filter.mp hi).2)
    rw [← sum_filter_add_sum_filter_not S (fun i => i < n), mul_add, ← add_assoc] at eq
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right high 15)).mpr
      (eq.symm ▸ pow_dvd_pow 2 hn)
  have first (i) (hi : i ∈ S) : i = 0 ∨ 4 ≤ i := by
    by_cases h : i = 0
    · exact Or.inl h
    exact Or.inr (hs 0 h0 i hi (by omega))
  by_cases h4 : 4 ∈ S
  · right
    have t : S.filter (fun i => i < 8) = {0,4} := by
      ext i
      simp only [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hi,lt⟩
        have := first i hi
        by_cases h : 4 < i
        · have := hs 4 h4 i hi h; omega
        omega
      · rintro (rfl|rfl) <;> simp [h0,h4]
    have w := dv 8 (hb _ h4)
    rw [t] at w
    norm_num at w
    omega
  · left
    have t : S.filter (fun i => i < 5) = {0} := by
      ext i
      simp only [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hi,lt⟩
        have := first i hi
        have ne : i ≠ 4 := fun e => h4 (e ▸ hi)
        omega
      · rintro rfl; simp [h0]
    have size : 5 ≤ L := by
      by_contra! h
      have lo : 2^0 ≤ ∑ i ∈ S, 2^i :=
        single_le_sum (f := fun i => 2^i) (fun _ _ => Nat.zero_le _) h0
      have low : 16 ≤ x^4 := Nat.pow_le_pow_left (show 2 ≤ x by omega) 4
      have up : 2^L ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (show L ≤ 4 by omega)
      omega
    have w := dv 5 size
    rw [t] at w
    norm_num at w
    omega

/-- The second set bit is in position four. -/
def H1 : Prop :=
  ∀ x k : ℕ, 1 < x → Odd x → x^4 % 32 = 17 →
    x < 2^k → ((5 * 2^k < 6*x ∧ 7*x < 6 * 2^k) ∨ 13 * 2^k < 14*x) →
    (∀ a j : ℕ, 1 < a → Odd a → a < x → (2^j ∣ x-a ∨ 2^j ∣ x+a) → 2^(j+2) ≤ a^4) →
    15 ∣ 2^(4*k) - x^4 →
    let z := (2^(4*k) - x^4)/15
    ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+4

/-- The second set bit is in position eight or higher. -/
def H2 : Prop :=
  ∀ x k : ℕ, 1 < x → Odd x → x^4 % 256 = 1 →
    x < 2^k → ((5 * 2^k < 6*x ∧ 7*x < 6 * 2^k) ∨ 13 * 2^k < 14*x) →
    (∀ a j : ℕ, 1 < a → Odd a → a < x → (2^j ∣ x-a ∨ 2^j ∣ x+a) → 2^(j+2) ≤ a^4) →
    15 ∣ 2^(4*k) - x^4 →
    let z := (2^(4*k) - x^4)/15
    ∃ i ∈ z.bitIndices, ∃ j ∈ z.bitIndices, i < j ∧ j < i+4

theorem main : H1 → H2 → OMA.R_oeis_a366278_R1.H1 := by
  classical
  intro short long f hf m hm ho hm4 h
  let P (x : ℕ) := 1 < x ∧ Odd x ∧ ∃ L : ℕ, ∃ S : Finset ℕ, 0 ∈ S ∧
    (∀ i ∈ S, i+4 ≤ L) ∧ (∀ i ∈ S, ∀ j ∈ S, i < j → i+4 ≤ j) ∧
    x^4 + 15 * (∑ i ∈ S, 2^i) = 2^L ∧ 2^L ≤ 2*x^4
  have ex : ∃ x, P x := by
    obtain ⟨S,h0,hb,hs,eq⟩ := complement hf hm ho h
    obtain ⟨x,hx⟩ := fourth (by omega : 0 < m) hm4
    have half := Nat.base_pow_length_digits_le 2 m (by decide) (by omega)
    have ox : Odd x := by
      rw [hx, Nat.odd_iff, Nat.pow_mod] at ho
      rw [Nat.odd_iff]
      have := Nat.mod_lt x (by decide : 0 < 2)
      by_contra! bad
      rw [show x%2 = 0 by omega] at ho
      norm_num at ho
    have big : 1 < x := by
      by_contra! small
      interval_cases x <;> norm_num at hx <;> omega
    subst m
    exact ⟨x,big,ox,_,S,h0,hb,hs,eq,half⟩
  let x := Nat.find ex
  obtain ⟨hx,ox,L,S,h0,hb,hs,eq,half⟩ : P x := Nat.find_spec ex
  have far (a j : ℕ) (ha : 1 < a) (oa : Odd a) (ax : a < x)
      (near : 2^j ∣ x-a ∨ 2^j ∣ x+a) : 2^(j+2) ≤ a^4 := by
    by_contra! lt
    exact ax.not_ge (Nat.find_min' ex
      ⟨ha,oa,cut S h0 hs eq ha oa ax lt (gain ox oa ax near)⟩)
  have tail := bottom S h0 hb hs eq hx
  obtain ⟨k,hk⟩ := length_mod eq
  rw [hk] at hb eq half
  have bd := bands S k x h0 hb hs eq half
  have ux : x < 2^k := by
    have lo : 2^0 ≤ ∑ i ∈ S, 2^i :=
      single_le_sum (f := fun i => 2^i) (fun _ _ => Nat.zero_le _) h0
    have lt : x^4 < 2^(4*k) := by norm_num at lo; omega
    rw [mul_comm 4 k, pow_mul] at lt
    exact (Nat.pow_lt_pow_iff_left (by decide : 4 ≠ 0)).mp lt
  have dif : 2^(4*k) - x^4 = 15 * (∑ i ∈ S, 2^i) := by omega
  have dv : 15 ∣ 2^(4*k) - x^4 := by rw [dif]; exact dvd_mul_right _ _
  have bad := tail.elim (fun l => short x k hx ox l ux bd far dv)
    (fun r => long x k hx ox r ux bd far dv)
  rw [dif, Nat.mul_div_cancel_left _ (by decide : 0 < 15)] at bad
  obtain ⟨i,hi,j,hj,ij,close⟩ := bad
  have hi' : i ∈ S := by simpa using List.mem_toFinset.mpr hi
  have hj' : j ∈ S := by simpa using List.mem_toFinset.mpr hj
  exact close.not_ge (hs _ hi' _ hj' ij)

end OMA.R_oeis_a366278_R1_H1_R3
