import OMAReductions.R_oeis_a007497_R2_H4_R1
import Mathlib

/-! Ratio bounds from exact prime-power decompositions. A dyadic lower
bound for the logarithm suffices outside the single index three.
Numerical data from @mariebks, A007497-upper, iterate-primes.json and
primality.jsonl, at commit af615c1c62af959ed62bdff342f0582e34cafb5c.
The order test is adapted from the A084743 proof. -/

namespace Iter7497
open OMA.S_oeis_a007497 ArithmeticFunction

private def pm (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | t+1, a, d =>
    if d = 0 then 1 else
      (pm n t (a*a%n) (d/2) * (if d%2=1 then a else 1)) % n

private lemma pm_spec (n t a d : ℕ) (hd : d < 2^t) :
    (pm n t a d : ZMod n) = (a : ZMod n)^d := by
  induction t generalizing a d with
  | zero =>
    have : d = 0 := by simpa using hd
    simp [this,pm]
  | succ t ih =>
    rw [pow_succ] at hd
    by_cases hz : d = 0
    · simp [hz,pm]
    rw [pm, if_neg hz, ZMod.natCast_mod, Nat.cast_mul, ih _ _ (by omega),
        ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    split
    · rw [← pow_succ, show 2*(d/2)+1 = d by omega]
    · rw [Nat.cast_one,mul_one,show 2*(d/2) = d by omega]

private lemma by_order (n t a : ℕ) (l : List ℕ)
    (lo : 1 < n) (bd : n < 2^t)
    (f : l.prod = n-1) (p : ∀ q ∈ l, Nat.Prime q)
    (e : pm n t a (n-1) = 1)
    (go : ∀ q ∈ l, pm n t a ((n-1)/q) % n ≠ 1) : Nat.Prime n := by
  apply lucas_primality n (a : ZMod n)
  · rw [← pm_spec n t a _ (by omega),e,Nat.cast_one]
  intro q hq dv eq
  rw [← f] at dv
  obtain ⟨u,hu,d⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp dv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (p _ hu)).mp d
  have le := Nat.div_le_self (n-1) q
  rw [← pm_spec n t a _ (by omega),← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff,Nat.ModEq,Nat.mod_eq_of_lt lo] at eq
  exact go _ hu eq


structure P where
  n : ℕ
  prime : Nat.Prime n

def certify (n t a : ℕ) (l : List P)
    (h : 1 < n ∧ n < 2^t ∧ (l.map P.n).prod = n-1 ∧
      pm n t a (n-1) = 1 ∧ ∀ q ∈ l.map P.n, pm n t a ((n-1)/q) % n ≠ 1) : P :=
  ⟨n, by_order n t a (l.map P.n) h.1 h.2.1 h.2.2.1 (by
    intro q hq
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hq
    exact p.prime) h.2.2.2.1 h.2.2.2.2⟩

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => geom p i + p^(i+1)

lemma geom_eq (p : P) (i : ℕ) : sigma 1 (p.n ^ i) = geom p.n i := by
  rw [sigma_one_apply_prime_pow p.prime]
  induction i with
  | zero => simp [geom]
  | succ i ih => rw [Finset.sum_range_succ,geom,ih]

def eval : List (P × ℕ) → ℕ × ℕ
  | [] => (1,1)
  | (p,e)::xs =>
    let w := eval xs
    if w.1.gcd p.n = 1 then (p.n^e*w.1,geom p.n e*w.2) else (1,1)

lemma eval_eq (l : List (P × ℕ)) : sigma 1 (eval l).1 = (eval l).2 := by
  induction l with
  | nil => simp [eval]
  | cons h xs ih =>
    obtain ⟨p,e⟩ := h
    rw [eval]
    split
    · rename_i h
      have co : (eval xs).1.Coprime p.n := h
      exact (isMultiplicative_sigma.map_mul_of_coprime (co.symm.pow_left e)).trans
        (congrArg₂ (· * ·) (geom_eq p e) ih)
    · simp

lemma ratio {i x y j : ℕ} (_hi : 2 ≤ i) (hx : 0 < x)
    (h : (i = 3 ∧ y < 2*x) ∨ (2^j ≤ i ∧ 1000*y < 1386*j*x)) :
    (y : ℝ) / x < 2 * Real.log i := by
  apply (div_lt_iff₀ (by positivity : 0 < (x:ℝ))).mpr
  rcases h with ⟨rfl,ht⟩|⟨he,ht⟩
  · have le : (y:ℝ) < 2*x := by exact_mod_cast ht
    have hp : (0:ℝ) < x := by exact_mod_cast hx
    rw [Nat.cast_ofNat]
    exact le.trans_le (mul_le_mul_of_nonneg_right (by linarith [Real.log_three_gt_d9]) hp.le)
  · have le : 1000*(y:ℝ) < 1386*j*x := by exact_mod_cast ht
    have h1 := Real.log_le_log (by positivity : (0:ℝ) < 2^j)
      (show (2:ℝ)^j ≤ i by exact_mod_cast he)
    rw [Real.log_pow] at h1
    have h2 : 0.693*(j:ℝ) ≤ Real.log i := by
      apply le_trans _ h1
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
    linarith only [le,mul_le_mul_of_nonneg_right h2 (by positivity : (0:ℝ) ≤ x)]

abbrev Row := List (P × ℕ) × ℕ

def check : List Row → ℕ → ℕ → ℕ → ℕ → Bool
  | [], i, x, j, y => (i == j && x == y)
  | (l,b)::ls, i, x, j, y =>
    let v := eval l
    x == v.1 && (decide (i < 2) || (decide (0 < x) &&
      decide ((i = 3 ∧ v.2 < 2*x) ∨ (2^b ≤ i ∧ 1000*v.2 < 1386*b*x)))) &&
      check ls (i+1) v.2 j y

def Run (i x j y : ℕ) : Prop :=
  a i = x → a j = y ∧ ∀ t : ℕ, i ≤ t → t < j → 2 ≤ t →
    (a (t+1):ℝ) / a t < 2 * Real.log t

lemma sound (l : List Row) (i x j y : ℕ) (hi : 1 ≤ i)
    (h : check l i x j y = true) : Run i x j y := by
  induction l generalizing i x with
  | nil =>
    simp [check] at h
    obtain ⟨rfl,rfl⟩ := h
    exact fun e => ⟨e,fun t h1 h2 => by omega⟩
  | cons r ls ih =>
    obtain ⟨l,b⟩ := r
    simp only [check,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨he,hb⟩,hc⟩ := h
    intro hix
    have hrec : a (i+1) = sigma 1 (a i) := by
      cases i
      · omega
      · rfl
    rw [hix,he,eval_eq] at hrec
    obtain ⟨endval,hd⟩ := ih (i+1) _ (by omega) hc hrec
    refine ⟨endval,?_⟩
    intro t ht ht' hlo
    rcases ht.eq_or_lt with rfl | hi'
    · rcases hb with hlt|⟨h1,h2⟩
      · omega
      rw [hix,hrec]
      exact ratio hlo h1 h2
    · exact hd t hi' ht' hlo

lemma glue {i x j y k z : ℕ} (h : Run i x j y) (g : Run j y k z) : Run i x k z := by
  intro hx
  obtain ⟨hy,p⟩ := h hx
  obtain ⟨hz,q⟩ := g hy
  refine ⟨hz,fun t h1 h2 h3 => ?_⟩
  rcases lt_or_ge t j with h4|h4
  · exact p t h1 h4 h3
  · exact q t h4 h2 h3

def b0 : P := ⟨2,by decide +kernel⟩
def b1 : P := ⟨3,by decide +kernel⟩
def b2 : P := ⟨5,by decide +kernel⟩
def b3 : P := ⟨7,by decide +kernel⟩
def b4 : P := ⟨11,by decide +kernel⟩
def b5 : P := ⟨13,by decide +kernel⟩
def b6 : P := ⟨17,by decide +kernel⟩
def b7 : P := ⟨19,by decide +kernel⟩
def b8 : P := ⟨23,by decide +kernel⟩
def b9 : P := ⟨29,by decide +kernel⟩
def b10 : P := ⟨31,by decide +kernel⟩
def b11 : P := ⟨37,by decide +kernel⟩
def b12 : P := ⟨41,by decide +kernel⟩
def b13 : P := ⟨43,by decide +kernel⟩
def b14 : P := ⟨47,by decide +kernel⟩
def b15 : P := ⟨53,by decide +kernel⟩
def b16 : P := ⟨59,by decide +kernel⟩
def b17 : P := ⟨61,by decide +kernel⟩
def b18 : P := ⟨67,by decide +kernel⟩
def b19 : P := ⟨71,by decide +kernel⟩
def b20 : P := ⟨79,by decide +kernel⟩
def b21 : P := ⟨89,by decide +kernel⟩
def b22 : P := ⟨97,by decide +kernel⟩
def b23 : P := ⟨101,by decide +kernel⟩
def b24 : P := ⟨103,by decide +kernel⟩
def b25 : P := ⟨109,by decide +kernel⟩
def b26 : P := ⟨113,by decide +kernel⟩
def b27 : P := ⟨127,by decide +kernel⟩
def b28 : P := ⟨131,by decide +kernel⟩
def b29 : P := ⟨137,by decide +kernel⟩
def b30 : P := ⟨181,by decide +kernel⟩
def b31 : P := ⟨191,by decide +kernel⟩
def b32 : P := ⟨229,by decide +kernel⟩
def b33 : P := ⟨241,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b34 : P := certify 257 9 3 [b0,b0,b0,b0,b0,b0,b0,b0] (by decide +kernel)
set_option maxRecDepth 8192 in
def b35 : P := certify 281 9 3 [b0,b0,b0,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b36 : P := certify 307 9 5 [b0,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b37 : P := certify 317 9 2 [b0,b0,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b38 : P := certify 373 9 2 [b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b39 : P := certify 487 9 3 [b0,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b40 : P := certify 601 10 7 [b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b41 : P := certify 613 10 2 [b0,b0,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b42 : P := certify 631 10 3 [b0,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b43 : P := certify 709 10 2 [b0,b0,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b44 : P := certify 769 10 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b45 : P := certify 829 10 2 [b0,b0,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b46 : P := certify 853 10 2 [b0,b0,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b47 : P := certify 859 10 2 [b0,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b48 : P := certify 509 9 2 [b0,b0,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b49 : P := certify 1019 10 2 [b0,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b50 : P := certify 1303 11 6 [b0,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b51 : P := certify 1597 11 11 [b0,b0,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b52 : P := certify 1723 11 3 [b0,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b53 : P := certify 1801 11 11 [b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b54 : P := certify 1013 10 3 [b0,b0,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b55 : P := certify 2027 11 2 [b0,b54] (by decide +kernel)
set_option maxRecDepth 8192 in
def b56 : P := certify 2131 12 2 [b0,b1,b2,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b57 : P := certify 2411 12 6 [b0,b2,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b58 : P := certify 2801 12 3 [b0,b0,b0,b0,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b59 : P := certify 2851 12 2 [b0,b1,b2,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b60 : P := certify 3169 12 7 [b0,b0,b0,b0,b0,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b61 : P := certify 1601 11 3 [b0,b0,b0,b0,b0,b0,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b62 : P := certify 3203 12 2 [b0,b61] (by decide +kernel)
set_option maxRecDepth 8192 in
def b63 : P := certify 3499 12 2 [b0,b1,b4,b15] (by decide +kernel)
def b64 : P := ⟨197,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b65 : P := certify 3547 12 2 [b0,b1,b1,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b66 : P := certify 3637 12 2 [b0,b0,b1,b1,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b67 : P := certify 3877 12 2 [b0,b0,b1,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b68 : P := certify 5167 13 6 [b0,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b69 : P := certify 5419 13 3 [b0,b1,b1,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b70 : P := certify 6263 13 5 [b0,b10,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b71 : P := certify 6301 13 10 [b0,b0,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b72 : P := certify 401 9 3 [b0,b0,b0,b0,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b73 : P := certify 7219 13 2 [b0,b1,b1,b72] (by decide +kernel)
def b74 : P := ⟨149,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b75 : P := certify 8941 14 6 [b0,b0,b1,b2,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b76 : P := certify 10301 14 2 [b0,b0,b2,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b77 : P := certify 13267 14 3 [b0,b1,b1,b4,b18] (by decide +kernel)
def b78 : P := ⟨173,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b79 : P := certify 347 9 2 [b0,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b80 : P := certify 17351 15 11 [b0,b2,b2,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b81 : P := certify 19013 15 2 [b0,b0,b3,b3,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b82 : P := certify 21491 15 2 [b0,b2,b3,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b83 : P := certify 26417 15 3 [b0,b0,b0,b0,b5,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b84 : P := certify 30941 15 2 [b0,b0,b2,b3,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b85 : P := certify 43609 16 14 [b0,b0,b0,b1,b8,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b86 : P := certify 57601 16 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
def b87 : P := ⟨193,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b88 : P := certify 82219 17 2 [b0,b1,b19,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b89 : P := certify 101917 17 5 [b0,b0,b1,b1,b7,b74] (by decide +kernel)
def b90 : P := ⟨83,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b91 : P := certify 18427 15 2 [b0,b1,b11,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b92 : P := certify 110563 17 2 [b0,b1,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b93 : P := certify 131071 17 3 [b0,b1,b2,b6,b34] (by decide +kernel)
def b94 : P := ⟨73,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b95 : P := certify 159871 18 6 [b0,b1,b2,b94,b94] (by decide +kernel)
def b96 : P := ⟨163,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b97 : P := certify 240589 18 6 [b0,b0,b1,b1,b12,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b98 : P := certify 308701 19 6 [b0,b0,b1,b1,b2,b2,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b99 : P := certify 363889 19 13 [b0,b0,b0,b0,b1,b1,b3,b7,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b100 : P := certify 707983 20 3 [b0,b1,b4,b6,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b101 : P := certify 1051 11 7 [b0,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b102 : P := certify 775639 20 3 [b0,b1,b1,b12,b101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b103 : P := certify 1103 11 5 [b0,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b104 : P := certify 1270657 21 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b105 : P := certify 25943 15 5 [b0,b3,b6,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b106 : P := certify 1452809 21 3 [b0,b0,b0,b3,b105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b107 : P := certify 1772893 21 17 [b0,b0,b1,b1,b4,b4,b4,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b108 : P := certify 607 10 3 [b0,b1,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b109 : P := certify 75269 17 2 [b0,b0,b10,b108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b110 : P := certify 3161299 22 2 [b0,b1,b3,b109] (by decide +kernel)
set_option maxRecDepth 8192 in
def b111 : P := certify 5283601 23 41 [b0,b0,b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b112 : P := certify 883 10 2 [b0,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b113 : P := certify 5301533 23 2 [b0,b0,b7,b20,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b114 : P := certify 6568801 23 13 [b0,b0,b0,b0,b0,b1,b2,b2,b3,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b115 : P := certify 10781 14 10 [b0,b0,b2,b3,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b116 : P := certify 6597973 23 2 [b0,b0,b1,b1,b6,b115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b117 : P := certify 9753949 24 2 [b0,b0,b1,b1,b13,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b118 : P := certify 11732857 24 5 [b0,b0,b0,b1,b6,b74,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b119 : P := certify 421 9 2 [b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b120 : P := certify 15613207 24 5 [b0,b1,b3,b119,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b121 : P := certify 1584577 21 15 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b3,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b122 : P := certify 15845771 24 2 [b0,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b123 : P := certify 6863 13 5 [b0,b14,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b124 : P := certify 15853531 24 2 [b0,b1,b2,b3,b4,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b125 : P := certify 1061 11 2 [b0,b0,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b126 : P := certify 3099719989 32 2 [b0,b0,b1,b1,b1,b1,b19,b27,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b127 : P := certify 877 10 2 [b0,b0,b1,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b128 : P := certify 40343 16 5 [b0,b8,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b129 : P := certify 14604167 24 5 [b0,b30,b128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b130 : P := certify 19481958779 35 2 [b0,b8,b9,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b131 : P := certify 27967 15 3 [b0,b1,b16,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b132 : P := certify 335268397 29 2 [b0,b0,b1,b1,b1,b1,b11,b131] (by decide +kernel)
set_option maxRecDepth 8192 in
def b133 : P := certify 25480398173 35 2 [b0,b0,b7,b132] (by decide +kernel)
def b134 : P := ⟨223,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b135 : P := certify 463 9 3 [b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b136 : P := certify 1032491 20 2 [b0,b2,b134,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b137 : P := certify 1309198589 31 2 [b0,b0,b37,b136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b138 : P := certify 2618397179 32 2 [b0,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b139 : P := certify 36657560507 36 5 [b0,b3,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b140 : P := certify 293 9 2 [b0,b0,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b141 : P := certify 2424283 22 3 [b0,b1,b3,b64,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b142 : P := certify 9697133 24 2 [b0,b0,b141] (by decide +kernel)
set_option maxRecDepth 8192 in
def b143 : P := certify 4052490063499 42 2 [b0,b1,b1,b1,b19,b25,b142] (by decide +kernel)
set_option maxRecDepth 8192 in
def b144 : P := certify 673 10 5 [b0,b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b145 : P := certify 65537 17 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0] (by decide +kernel)
set_option maxRecDepth 8192 in
def b146 : P := certify 115903 17 3 [b0,b1,b1,b14,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b147 : P := certify 22253377 25 5 [b0,b0,b0,b0,b0,b0,b1,b146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b148 : P := certify 9864985215783886392970452961 93 22 [b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b22,b87,b33,b144,b145,b147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b149 : P := certify 433 9 5 [b0,b0,b0,b0,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b150 : P := certify 523 10 2 [b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b151 : P := certify 593 10 3 [b0,b0,b0,b0,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b152 : P := certify 403241 19 7 [b0,b0,b0,b2,b6,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b153 : P := certify 806483 20 2 [b0,b152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b154 : P := certify 28681761413 35 2 [b0,b0,b6,b150,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b155 : P := certify 6689 13 3 [b0,b0,b0,b0,b0,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b156 : P := certify 8969 14 3 [b0,b0,b0,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b157 : P := certify 3271 12 3 [b0,b1,b2,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b158 : P := certify 1197187 21 2 [b0,b1,b17,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b159 : P := certify 25576703069 35 2 [b0,b0,b3,b3,b25,b158] (by decide +kernel)
set_option maxRecDepth 8192 in
def b160 : P := certify 2992157106676109246551 72 6 [b0,b1,b2,b2,b5,b155,b156,b159] (by decide +kernel)
set_option maxRecDepth 8192 in
def b161 : P := certify 771976533522436185610159 80 6 [b0,b1,b13,b160] (by decide +kernel)
set_option maxRecDepth 8192 in
def b162 : P := certify 9263718402269234227321909 83 2 [b0,b0,b1,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b163 : P := certify 1032670816743843860998850056278950666491537 140 5 [b0,b0,b0,b0,b1,b4,b6,b149,b154,b162] (by decide +kernel)
def b164 : P := ⟨107,by decide +kernel⟩
def b165 : P := ⟨151,by decide +kernel⟩
def b166 : P := ⟨199,by decide +kernel⟩
def b167 : P := ⟨211,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b168 : P := certify 263 9 5 [b0,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b169 : P := certify 271 9 6 [b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b170 : P := certify 277 9 5 [b0,b0,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b171 : P := certify 313 9 10 [b0,b0,b0,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b172 : P := certify 389 9 2 [b0,b0,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b173 : P := certify 431 9 7 [b0,b2,b13] (by decide +kernel)
def b174 : P := ⟨233,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b175 : P := certify 467 9 2 [b0,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b176 : P := certify 491 9 2 [b0,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b177 : P := certify 733 10 6 [b0,b0,b1,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b178 : P := certify 757 10 2 [b0,b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b179 : P := certify 443 9 2 [b0,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b180 : P := certify 887 10 5 [b0,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b181 : P := certify 941 10 2 [b0,b0,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b182 : P := certify 953 10 3 [b0,b0,b0,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b183 : P := certify 1093 11 5 [b0,b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b184 : P := certify 1123 11 2 [b0,b1,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b185 : P := certify 1171 11 2 [b0,b1,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b186 : P := certify 1181 11 7 [b0,b0,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b187 : P := certify 1201 11 11 [b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b188 : P := certify 1249 11 7 [b0,b0,b0,b0,b0,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b189 : P := certify 1447 11 3 [b0,b1,b33] (by decide +kernel)
def b190 : P := ⟨239,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b191 : P := certify 479 9 13 [b0,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b192 : P := certify 3833 12 3 [b0,b0,b0,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b193 : P := certify 4111 13 12 [b0,b1,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b194 : P := certify 4561 13 11 [b0,b0,b0,b0,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b195 : P := certify 4651 13 3 [b0,b1,b2,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b196 : P := certify 5227 13 2 [b0,b1,b5,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b197 : P := certify 5581 13 6 [b0,b0,b1,b1,b2,b10] (by decide +kernel)
def b198 : P := ⟨139,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b199 : P := certify 5839 13 6 [b0,b1,b3,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b200 : P := certify 8831 14 7 [b0,b2,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b201 : P := certify 10303 14 3 [b0,b1,b6,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b202 : P := certify 12601 14 11 [b0,b0,b0,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b203 : P := certify 17293 15 7 [b0,b0,b1,b4,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b204 : P := certify 18457 15 5 [b0,b0,b0,b1,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b205 : P := certify 19391 15 11 [b0,b2,b3,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b206 : P := certify 21751 15 3 [b0,b1,b2,b2,b2,b9] (by decide +kernel)
def b207 : P := ⟨157,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b208 : P := certify 32029 15 2 [b0,b0,b1,b6,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b209 : P := certify 827 10 2 [b0,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b210 : P := certify 36389 16 3 [b0,b0,b4,b209] (by decide +kernel)
set_option maxRecDepth 8192 in
def b211 : P := certify 499 9 7 [b0,b1,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b212 : P := certify 38923 16 2 [b0,b1,b5,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b213 : P := certify 5531 13 10 [b0,b2,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b214 : P := certify 44249 16 3 [b0,b0,b0,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b215 : P := certify 69499 17 3 [b0,b1,b1,b1,b1,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b216 : P := certify 99431 17 13 [b0,b2,b17,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b217 : P := certify 63113 16 3 [b0,b0,b0,b3,b3,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b218 : P := certify 126227 17 2 [b0,b217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b219 : P := certify 154351 18 6 [b0,b1,b1,b2,b2,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b220 : P := certify 158341 18 2 [b0,b0,b1,b2,b3,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b221 : P := certify 2699 12 2 [b0,b7,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b222 : P := certify 5399 13 7 [b0,b221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b223 : P := certify 161971 18 10 [b0,b1,b2,b222] (by decide +kernel)
def b224 : P := ⟨179,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b225 : P := certify 359 9 7 [b0,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b226 : P := certify 172321 18 13 [b0,b0,b0,b0,b0,b1,b2,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b227 : P := certify 292561 19 7 [b0,b0,b0,b0,b1,b2,b8,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b228 : P := certify 13339 14 2 [b0,b1,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b229 : P := certify 293459 19 2 [b0,b4,b228] (by decide +kernel)
set_option maxRecDepth 8192 in
def b230 : P := certify 524287 19 3 [b0,b1,b1,b1,b3,b7,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b231 : P := certify 2641801 22 11 [b0,b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b232 : P := certify 3205453 22 2 [b0,b0,b1,b6,b7,b209] (by decide +kernel)
set_option maxRecDepth 8192 in
def b233 : P := certify 60607 16 3 [b0,b1,b1,b3,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b234 : P := certify 7878911 23 17 [b0,b2,b5,b233] (by decide +kernel)
set_option maxRecDepth 8192 in
def b235 : P := certify 1163 11 5 [b0,b3,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b236 : P := certify 48847 16 3 [b0,b1,b3,b235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b237 : P := certify 10746341 24 3 [b0,b0,b2,b4,b236] (by decide +kernel)
set_option maxRecDepth 8192 in
def b238 : P := certify 653 10 2 [b0,b0,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b239 : P := certify 19622651 25 2 [b0,b2,b2,b40,b238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b240 : P := certify 809 10 3 [b0,b0,b0,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b241 : P := certify 47763361 26 23 [b0,b0,b0,b0,b0,b1,b1,b2,b12,b240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b242 : P := certify 305175781 29 6 [b0,b0,b1,b1,b2,b3,b5,b10,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b243 : P := certify 324699313 29 15 [b0,b0,b0,b0,b1,b3,b9,b14,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b244 : P := certify 331 9 3 [b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b245 : P := certify 917087137 30 5 [b0,b0,b0,b0,b0,b1,b3,b3,b7,b10,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b246 : P := certify 911 10 17 [b0,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b247 : P := certify 3158528101 32 2 [b0,b0,b1,b2,b2,b3,b5,b27,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b248 : P := certify 719 10 11 [b0,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b249 : P := certify 1439 11 7 [b0,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b250 : P := certify 2879 12 7 [b0,b249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b251 : P := certify 489431 19 13 [b0,b2,b6,b250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b252 : P := certify 2936587 22 2 [b0,b1,b251] (by decide +kernel)
set_option maxRecDepth 8192 in
def b253 : P := certify 1350830021 31 2 [b0,b0,b2,b8,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b254 : P := certify 8104980127 33 3 [b0,b1,b253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b255 : P := certify 2549 12 2 [b0,b0,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b256 : P := certify 48779 16 2 [b0,b9,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b257 : P := certify 3849245618819 42 2 [b0,b8,b144,b255,b256] (by decide +kernel)
set_option maxRecDepth 8192 in
def b258 : P := certify 739 10 3 [b0,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b259 : P := certify 2957 12 2 [b0,b0,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b260 : P := certify 62869 16 2 [b0,b0,b1,b5,b5,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b261 : P := certify 94803416684681 47 3 [b0,b0,b0,b2,b4,b7,b17,b259,b260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b262 : P := certify 2273 12 3 [b0,b0,b0,b0,b0,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b263 : P := certify 1499 11 2 [b0,b3,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b264 : P := certify 2999 12 17 [b0,b263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b265 : P := certify 4423 13 3 [b0,b1,b4,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b266 : P := certify 265381 19 14 [b0,b0,b1,b2,b265] (by decide +kernel)
set_option maxRecDepth 8192 in
def b267 : P := certify 1591755239 31 7 [b0,b264,b266] (by decide +kernel)
set_option maxRecDepth 8192 in
def b268 : P := certify 1512348937147247 51 5 [b0,b4,b7,b262,b267] (by decide +kernel)
set_option maxRecDepth 8192 in
def b269 : P := certify 3457 12 7 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b270 : P := certify 2011 11 3 [b0,b1,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b271 : P := certify 422311 19 7 [b0,b1,b2,b3,b270] (by decide +kernel)
set_option maxRecDepth 8192 in
def b272 : P := certify 1289 11 6 [b0,b0,b0,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b273 : P := certify 2797 12 2 [b0,b0,b1,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b274 : P := certify 100693 17 2 [b0,b0,b1,b1,b273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b275 : P := certify 8320527815363 43 2 [b0,b3,b7,b33,b272,b274] (by decide +kernel)
set_option maxRecDepth 8192 in
def b276 : P := certify 24294761819324243556203 75 2 [b0,b269,b271,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b277 : P := certify 379 9 2 [b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b278 : P := certify 15161 14 3 [b0,b0,b0,b2,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b279 : P := certify 37967 16 5 [b0,b12,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b280 : P := certify 987143 20 5 [b0,b5,b279] (by decide +kernel)
set_option maxRecDepth 8192 in
def b281 : P := certify 239457200369 38 3 [b0,b0,b0,b0,b278,b280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b282 : P := certify 1915657602953 41 3 [b0,b0,b0,b281] (by decide +kernel)
set_option maxRecDepth 8192 in
def b283 : P := certify 11714054676297299701 64 2 [b0,b0,b1,b2,b2,b4,b6,b25,b282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b284 : P := certify 5346950541323960232319657 83 5 [b0,b0,b0,b1,b3,b4,b5,b7,b283] (by decide +kernel)
set_option maxRecDepth 8192 in
def b285 : P := certify 647 10 5 [b0,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b286 : P := certify 43997 16 2 [b0,b0,b6,b285] (by decide +kernel)
def b287 : P := ⟨227,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b288 : P := certify 31327 15 6 [b0,b1,b8,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b289 : P := certify 991 10 6 [b0,b1,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b290 : P := certify 1087 11 3 [b0,b1,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b291 : P := certify 191744627 28 2 [b0,b21,b289,b290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b292 : P := certify 684773368023307 50 2 [b0,b1,b7,b288,b291] (by decide +kernel)
set_option maxRecDepth 8192 in
def b293 : P := certify 497145465184920883 59 2 [b0,b1,b4,b4,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b294 : P := certify 7393043252728445862200639 83 7 [b0,b5,b5,b286,b293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b295 : P := certify 4790692027768032918706014073 92 10 [b0,b0,b0,b1,b1,b1,b1,b294] (by decide +kernel)
set_option maxRecDepth 8192 in
def b296 : P := certify 19162768111072131674824056293 94 2 [b0,b0,b295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b297 : P := certify 367 9 6 [b0,b1,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b298 : P := certify 409 9 21 [b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b299 : P := certify 449 9 3 [b0,b0,b0,b0,b0,b0,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b300 : P := certify 547 10 2 [b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b301 : P := certify 419 9 2 [b0,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b302 : P := certify 839 10 11 [b0,b301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b303 : P := certify 1091 11 2 [b0,b2,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b304 : P := certify 1117 11 2 [b0,b0,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b305 : P := certify 1213 11 2 [b0,b0,b1,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b306 : P := certify 1307 11 2 [b0,b238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b307 : P := certify 1381 11 2 [b0,b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b308 : P := certify 1451 11 2 [b0,b2,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b309 : P := certify 1931 11 2 [b0,b2,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b310 : P := certify 2281 12 7 [b0,b0,b0,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b311 : P := certify 2719 12 3 [b0,b1,b1,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b312 : P := certify 2731 12 3 [b0,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b313 : P := certify 2791 12 6 [b0,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b314 : P := certify 7193 13 3 [b0,b0,b0,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b315 : P := certify 641 10 3 [b0,b0,b0,b0,b0,b0,b0,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b316 : P := certify 1283 11 2 [b0,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b317 : P := certify 7699 13 3 [b0,b1,b316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b318 : P := certify 8191 13 17 [b0,b1,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b319 : P := certify 8581 14 6 [b0,b0,b1,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b320 : P := certify 8647 14 3 [b0,b1,b4,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b321 : P := certify 8951 14 13 [b0,b2,b2,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b322 : P := certify 10259 14 2 [b0,b8,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b323 : P := certify 12457 14 10 [b0,b0,b0,b1,b1,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b324 : P := certify 23059 15 3 [b0,b1,b1,b1,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b325 : P := certify 24571 15 7 [b0,b1,b1,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b326 : P := certify 28729 15 22 [b0,b0,b0,b1,b1,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b327 : P := certify 40493 16 2 [b0,b0,b15,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b328 : P := certify 311 9 17 [b0,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b329 : P := certify 1867 11 2 [b0,b1,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b330 : P := certify 44809 16 11 [b0,b0,b0,b1,b329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b331 : P := certify 82567 17 3 [b0,b1,b1,b1,b4,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b332 : P := certify 86161 17 14 [b0,b0,b0,b0,b1,b2,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b333 : P := certify 2039 11 7 [b0,b49] (by decide +kernel)
set_option maxRecDepth 8192 in
def b334 : P := certify 212057 18 3 [b0,b0,b0,b5,b333] (by decide +kernel)
set_option maxRecDepth 8192 in
def b335 : P := certify 224771 18 6 [b0,b2,b3,b5,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b336 : P := certify 228961 18 7 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b337 : P := certify 9901 14 2 [b0,b0,b1,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b338 : P := certify 59407 16 3 [b0,b1,b337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b339 : P := certify 356443 19 3 [b0,b1,b338] (by decide +kernel)
set_option maxRecDepth 8192 in
def b340 : P := certify 3911 12 13 [b0,b2,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b341 : P := certify 7823 13 5 [b0,b340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b342 : P := certify 391151 19 13 [b0,b2,b2,b341] (by decide +kernel)
set_option maxRecDepth 8192 in
def b343 : P := certify 518689 19 7 [b0,b0,b0,b0,b0,b1,b1,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b344 : P := certify 8053 13 2 [b0,b0,b1,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b345 : P := certify 1159633 21 5 [b0,b0,b0,b0,b1,b1,b344] (by decide +kernel)
set_option maxRecDepth 8192 in
def b346 : P := certify 1210483 21 5 [b0,b1,b1,b3,b5,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b347 : P := certify 1320901 21 6 [b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b348 : P := certify 1907 11 2 [b0,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b349 : P := certify 7792003 23 2 [b0,b1,b1,b287,b348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b350 : P := certify 2017 11 5 [b0,b0,b0,b0,b0,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b351 : P := certify 8069 13 2 [b0,b0,b350] (by decide +kernel)
set_option maxRecDepth 8192 in
def b352 : P := certify 22996651 25 2 [b0,b1,b2,b2,b7,b351] (by decide +kernel)
def b353 : P := ⟨167,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b354 : P := certify 577 10 5 [b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b355 : P := certify 36929 16 3 [b0,b0,b0,b0,b0,b0,b354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b356 : P := certify 24668573 25 2 [b0,b0,b353,b355] (by decide +kernel)
set_option maxRecDepth 8192 in
def b357 : P := certify 49337147 26 2 [b0,b356] (by decide +kernel)
set_option maxRecDepth 8192 in
def b358 : P := certify 283 9 3 [b0,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b359 : P := certify 112901153 27 3 [b0,b0,b0,b0,b0,b3,b5,b29,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b360 : P := certify 5987 13 2 [b0,b12,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b361 : P := certify 228511817 28 5 [b0,b0,b0,b5,b297,b360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b362 : P := certify 1579264051 31 2 [b0,b1,b2,b2,b3,b5,b27,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b363 : P := certify 599 10 7 [b0,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b364 : P := certify 25747 15 2 [b0,b1,b3,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b365 : P := certify 2529282293 32 2 [b0,b0,b12,b363,b364] (by decide +kernel)
set_option maxRecDepth 8192 in
def b366 : P := certify 643 10 11 [b0,b1,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b367 : P := certify 7937 13 3 [b0,b0,b0,b0,b0,b0,b0,b0,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b368 : P := certify 2919196853 32 3 [b0,b0,b4,b5,b366,b367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b369 : P := certify 14479 14 3 [b0,b1,b7,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b370 : P := certify 144791 18 11 [b0,b2,b369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b371 : P := certify 5566055623 33 3 [b0,b1,b13,b74,b370] (by decide +kernel)
set_option maxRecDepth 8192 in
def b372 : P := certify 20399 15 7 [b0,b3,b10,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b373 : P := certify 1468729 21 13 [b0,b0,b0,b1,b1,b372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b374 : P := certify 5874917 23 2 [b0,b0,b373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b375 : P := certify 9164870521 34 17 [b0,b0,b0,b1,b2,b5,b374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b376 : P := certify 16148168401 34 22 [b0,b0,b0,b0,b1,b2,b2,b3,b5,b7,b13,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b377 : P := certify 5209 13 17 [b0,b0,b0,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b378 : P := certify 302123 19 2 [b0,b9,b377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b379 : P := certify 20073052121 35 3 [b0,b0,b0,b2,b4,b165,b378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b380 : P := certify 23140471537 35 43 [b0,b0,b0,b0,b1,b1,b3,b5,b6,b25,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b381 : P := certify 727 10 5 [b0,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b382 : P := certify 2909 12 2 [b0,b0,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b383 : P := certify 48787 16 2 [b0,b1,b14,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b384 : P := certify 25829691707 35 5 [b0,b3,b5,b382,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b385 : P := certify 1033 11 5 [b0,b0,b0,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b386 : P := certify 191227 18 2 [b0,b1,b3,b9,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b387 : P := certify 122078169439 37 3 [b0,b1,b24,b385,b386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b388 : P := certify 2539 12 2 [b0,b1,b1,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b389 : P := certify 228511 18 3 [b0,b1,b1,b2,b388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b390 : P := certify 87681719 27 11 [b0,b224,b34,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b391 : P := certify 3807886897042230451 62 2 [b0,b1,b2,b2,b3,b30,b389,b390] (by decide +kernel)
set_option maxRecDepth 8192 in
def b392 : P := certify 349 9 2 [b0,b0,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b393 : P := certify 397 9 5 [b0,b0,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b394 : P := certify 439 9 15 [b0,b1,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b395 : P := certify 569 10 3 [b0,b0,b0,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b396 : P := certify 683 10 5 [b0,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b397 : P := certify 691 10 3 [b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b398 : P := certify 1153 11 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b399 : P := certify 1297 11 10 [b0,b0,b0,b0,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b400 : P := certify 1613 11 3 [b0,b0,b5,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b401 : P := certify 1627 11 3 [b0,b1,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b402 : P := certify 1861 11 2 [b0,b0,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b403 : P := certify 3463 12 3 [b0,b1,b354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b404 : P := certify 4481 13 3 [b0,b0,b0,b0,b0,b0,b0,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b405 : P := certify 5101 13 6 [b0,b0,b1,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b406 : P := certify 6143 13 5 [b0,b11,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b407 : P := certify 6229 13 2 [b0,b0,b1,b1,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b408 : P := certify 7687 13 6 [b0,b1,b1,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b409 : P := certify 8101 13 6 [b0,b0,b1,b1,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b410 : P := certify 773 10 2 [b0,b0,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b411 : P := certify 9277 14 5 [b0,b0,b1,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b412 : P := certify 9661 14 2 [b0,b0,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b413 : P := certify 10321 14 7 [b0,b0,b0,b0,b1,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b414 : P := certify 11833 14 5 [b0,b0,b0,b1,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b415 : P := certify 18041 15 3 [b0,b0,b0,b2,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b416 : P := certify 1873 11 10 [b0,b0,b0,b0,b1,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b417 : P := certify 18731 15 2 [b0,b2,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b418 : P := certify 29989 15 2 [b0,b0,b1,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b419 : P := certify 2161 12 23 [b0,b0,b0,b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b420 : P := certify 12967 14 3 [b0,b1,b419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b421 : P := certify 51869 16 2 [b0,b0,b420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b422 : P := certify 60041 16 3 [b0,b0,b0,b2,b7,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b423 : P := certify 88741 17 2 [b0,b0,b1,b1,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b424 : P := certify 99257 17 3 [b0,b0,b0,b7,b238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b425 : P := certify 5903 13 5 [b0,b5,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b426 : P := certify 177091 18 2 [b0,b1,b2,b425] (by decide +kernel)
set_option maxRecDepth 8192 in
def b427 : P := certify 184831 18 3 [b0,b1,b2,b17,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b428 : P := certify 215573 18 2 [b0,b0,b3,b317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b429 : P := certify 693877 20 13 [b0,b0,b1,b15,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b430 : P := certify 990361 20 43 [b0,b0,b0,b1,b1,b1,b2,b3,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b431 : P := certify 3500201 22 3 [b0,b0,b0,b2,b2,b4,b11,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b432 : P := certify 659 10 2 [b0,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b433 : P := certify 11863 14 3 [b0,b1,b1,b432] (by decide +kernel)
set_option maxRecDepth 8192 in
def b434 : P := certify 10107277 24 2 [b0,b0,b1,b19,b433] (by decide +kernel)
set_option maxRecDepth 8192 in
def b435 : P := certify 3797 12 2 [b0,b0,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b436 : P := certify 5634749 23 2 [b0,b0,b3,b15,b435] (by decide +kernel)
set_option maxRecDepth 8192 in
def b437 : P := certify 11269499 24 2 [b0,b436] (by decide +kernel)
set_option maxRecDepth 8192 in
def b438 : P := certify 21523361 25 6 [b0,b0,b0,b0,b0,b2,b6,b12,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b439 : P := certify 269 9 2 [b0,b0,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b440 : P := certify 10223 14 5 [b0,b7,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b441 : P := certify 36618787 26 3 [b0,b1,b1,b166,b440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b442 : P := certify 15073 14 5 [b0,b0,b0,b0,b0,b1,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b443 : P := certify 60293 16 2 [b0,b0,b442] (by decide +kernel)
set_option maxRecDepth 8192 in
def b444 : P := certify 120587 17 2 [b0,b443] (by decide +kernel)
set_option maxRecDepth 8192 in
def b445 : P := certify 37140797 26 5 [b0,b0,b3,b4,b444] (by decide +kernel)
set_option maxRecDepth 8192 in
def b446 : P := certify 751 10 3 [b0,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b447 : P := certify 104124649 27 7 [b0,b0,b0,b1,b15,b25,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b448 : P := certify 31981 15 6 [b0,b0,b1,b2,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b449 : P := certify 745988807 30 5 [b0,b164,b25,b448] (by decide +kernel)
set_option maxRecDepth 8192 in
def b450 : P := certify 926510094425921 50 7 [b0,b0,b0,b0,b0,b0,b2,b6,b12,b87,b438] (by decide +kernel)
set_option maxRecDepth 8192 in
def b451 : P := certify 7507 13 2 [b0,b1,b1,b1,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b452 : P := certify 30029 15 2 [b0,b0,b451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b453 : P := certify 3963829 22 2 [b0,b0,b1,b4,b452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b454 : P := certify 15855317 24 2 [b0,b0,b453] (by decide +kernel)
set_option maxRecDepth 8192 in
def b455 : P := certify 41390074967850331 56 7 [b0,b1,b2,b6,b18,b33,b37,b454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b456 : P := certify 13049 14 3 [b0,b0,b0,b3,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b457 : P := certify 26099 15 2 [b0,b456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b458 : P := certify 521981 19 2 [b0,b0,b2,b457] (by decide +kernel)
set_option maxRecDepth 8192 in
def b459 : P := certify 88736771 27 2 [b0,b2,b6,b458] (by decide +kernel)
set_option maxRecDepth 8192 in
def b460 : P := certify 5895671065241 43 6 [b0,b0,b0,b2,b4,b165,b459] (by decide +kernel)
set_option maxRecDepth 8192 in
def b461 : P := certify 11791342130483 44 2 [b0,b460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b462 : P := certify 16910977804748891839 64 3 [b0,b1,b1,b1,b1,b1,b5,b287,b461] (by decide +kernel)
set_option maxRecDepth 8192 in
def b463 : P := certify 870035986098720987332873 80 3 [b0,b0,b0,b16,b25,b462] (by decide +kernel)
def b464 : P := ⟨251,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b465 : P := certify 3557 12 2 [b0,b0,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b466 : P := certify 21427369 25 7 [b0,b0,b0,b1,b464,b465] (by decide +kernel)
set_option maxRecDepth 8192 in
def b467 : P := certify 1787 11 2 [b0,b7,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b468 : P := certify 33268033 25 5 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b11,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b469 : P := certify 5112697847507 43 2 [b0,b13,b467,b468] (by decide +kernel)
set_option maxRecDepth 8192 in
def b470 : P := certify 2077756847362348863128179 81 3 [b0,b1,b9,b25,b466,b469] (by decide +kernel)
set_option maxRecDepth 8192 in
def b471 : P := certify 353 9 3 [b0,b0,b0,b0,b0,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b472 : P := certify 571 10 3 [b0,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b473 : P := certify 1321 11 13 [b0,b0,b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b474 : P := certify 1783 11 10 [b0,b1,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b475 : P := certify 2551 12 6 [b0,b1,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b476 : P := certify 2593 12 7 [b0,b0,b0,b0,b0,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b477 : P := certify 2887 12 5 [b0,b1,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b478 : P := certify 3067 12 2 [b0,b1,b3,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b479 : P := certify 3571 12 2 [b0,b1,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b480 : P := certify 4051 12 10 [b0,b1,b1,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b481 : P := certify 4639 13 3 [b0,b1,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b482 : P := certify 4831 13 3 [b0,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b483 : P := certify 6553 13 10 [b0,b0,b0,b1,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b484 : P := certify 6883 13 2 [b0,b1,b10,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b485 : P := certify 7321 13 7 [b0,b0,b0,b1,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b486 : P := certify 7333 13 6 [b0,b0,b1,b5,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b487 : P := certify 8011 13 14 [b0,b1,b1,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b488 : P := certify 5003 13 2 [b0,b12,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b489 : P := certify 10007 14 5 [b0,b488] (by decide +kernel)
set_option maxRecDepth 8192 in
def b490 : P := certify 10141 14 2 [b0,b0,b1,b2,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b491 : P := certify 11489 14 3 [b0,b0,b0,b0,b0,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b492 : P := certify 2333 12 2 [b0,b0,b4,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b493 : P := certify 13999 14 3 [b0,b1,b492] (by decide +kernel)
set_option maxRecDepth 8192 in
def b494 : P := certify 17839 15 6 [b0,b1,b1,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b495 : P := certify 461 9 2 [b0,b0,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b496 : P := certify 2767 12 3 [b0,b1,b495] (by decide +kernel)
set_option maxRecDepth 8192 in
def b497 : P := certify 44273 16 3 [b0,b0,b0,b0,b496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b498 : P := certify 44371 16 2 [b0,b1,b1,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b499 : P := certify 46601 16 3 [b0,b0,b0,b2,b2,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b500 : P := certify 61681 16 29 [b0,b0,b0,b0,b1,b2,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b501 : P := certify 557 10 2 [b0,b0,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b502 : P := certify 66841 17 7 [b0,b0,b0,b1,b2,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b503 : P := certify 104281 17 26 [b0,b0,b0,b1,b2,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b504 : P := certify 139921 18 7 [b0,b0,b0,b0,b1,b2,b4,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b505 : P := certify 2207 12 5 [b0,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b506 : P := certify 150077 18 2 [b0,b0,b6,b505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b507 : P := certify 10597 14 5 [b0,b0,b1,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b508 : P := certify 169553 18 3 [b0,b0,b0,b0,b507] (by decide +kernel)
set_option maxRecDepth 8192 in
def b509 : P := certify 346939 19 3 [b0,b1,b15,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b510 : P := certify 353641 19 11 [b0,b0,b0,b1,b2,b3,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b511 : P := certify 398581 19 2 [b0,b0,b1,b2,b3,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b512 : P := certify 446041 19 11 [b0,b0,b0,b1,b1,b1,b2,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b513 : P := certify 495181 19 10 [b0,b0,b1,b1,b1,b2,b3,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b514 : P := certify 947 10 2 [b0,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b515 : P := certify 41669 16 2 [b0,b0,b4,b514] (by decide +kernel)
set_option maxRecDepth 8192 in
def b516 : P := certify 583367 20 5 [b0,b3,b515] (by decide +kernel)
set_option maxRecDepth 8192 in
def b517 : P := certify 797161 20 17 [b0,b0,b0,b1,b2,b3,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b518 : P := certify 17911 15 3 [b0,b1,b1,b2,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b519 : P := certify 6304673 23 3 [b0,b0,b0,b0,b0,b4,b518] (by decide +kernel)
set_option maxRecDepth 8192 in
def b520 : P := certify 1277 11 2 [b0,b0,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b521 : P := certify 30649 15 7 [b0,b0,b0,b1,b520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b522 : P := certify 29423041 25 11 [b0,b0,b0,b0,b0,b0,b1,b2,b521] (by decide +kernel)
set_option maxRecDepth 8192 in
def b523 : P := certify 1567 11 3 [b0,b1,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b524 : P := certify 9403 14 3 [b0,b1,b523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b525 : P := certify 282091 19 3 [b0,b1,b2,b524] (by decide +kernel)
set_option maxRecDepth 8192 in
def b526 : P := certify 62060021 26 2 [b0,b0,b2,b4,b525] (by decide +kernel)
set_option maxRecDepth 8192 in
def b527 : P := certify 11177 14 3 [b0,b0,b0,b4,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b528 : P := certify 110652301 27 2 [b0,b0,b1,b1,b2,b2,b4,b527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b529 : P := certify 4729 13 17 [b0,b0,b0,b1,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b530 : P := certify 907969 20 7 [b0,b0,b0,b0,b0,b0,b1,b529] (by decide +kernel)
set_option maxRecDepth 8192 in
def b531 : P := certify 118035971 27 7 [b0,b2,b5,b530] (by decide +kernel)
set_option maxRecDepth 8192 in
def b532 : P := certify 411233 19 3 [b0,b0,b0,b0,b0,b19,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b533 : P := certify 394783681 29 7 [b0,b0,b0,b0,b0,b0,b1,b2,b532] (by decide +kernel)
set_option maxRecDepth 8192 in
def b534 : P := certify 4278255361 32 23 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b6,b145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b535 : P := certify 4562284561 33 11 [b0,b0,b0,b0,b1,b2,b6,b7,b32,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b536 : P := certify 7369 13 7 [b0,b0,b0,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b537 : P := certify 162119 18 11 [b0,b4,b536] (by decide +kernel)
set_option maxRecDepth 8192 in
def b538 : P := certify 324239 19 11 [b0,b537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b539 : P := certify 22434744889 35 11 [b0,b0,b0,b1,b1,b10,b10,b538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b540 : P := certify 15581 14 2 [b0,b0,b2,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b541 : P := certify 744451 20 3 [b0,b1,b2,b2,b3,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b542 : P := certify 23198582063 35 5 [b0,b540,b541] (by decide +kernel)
set_option maxRecDepth 8192 in
def b543 : P := certify 5429251 23 2 [b0,b1,b1,b2,b2,b2,b7,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b544 : P := certify 46908728641 36 7 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b2,b543] (by decide +kernel)
set_option maxRecDepth 8192 in
def b545 : P := certify 1847 11 5 [b0,b5,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b546 : P := certify 11887 14 3 [b0,b1,b3,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b547 : P := certify 47072139617 36 3 [b0,b0,b0,b0,b0,b18,b545,b546] (by decide +kernel)
set_option maxRecDepth 8192 in
def b548 : P := certify 503 9 5 [b0,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b549 : P := certify 3821 12 3 [b0,b0,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b550 : P := certify 7643 13 2 [b0,b549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b551 : P := certify 1069 11 6 [b0,b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b552 : P := certify 224491 18 2 [b0,b1,b2,b3,b551] (by decide +kernel)
set_option maxRecDepth 8192 in
def b553 : P := certify 2693893 22 2 [b0,b0,b1,b552] (by decide +kernel)
set_option maxRecDepth 8192 in
def b554 : P := certify 111912126900880183 57 3 [b0,b1,b548,b53,b550,b553] (by decide +kernel)
set_option maxRecDepth 8192 in
def b555 : P := certify 337 9 10 [b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b556 : P := certify 383 9 5 [b0,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b557 : P := certify 617 10 3 [b0,b0,b0,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b558 : P := certify 661 10 2 [b0,b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b559 : P := certify 863 10 5 [b0,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b560 : P := certify 1721 11 3 [b0,b0,b0,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b561 : P := certify 1759 11 6 [b0,b1,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b562 : P := certify 2003 11 5 [b0,b3,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b563 : P := certify 2267 12 2 [b0,b4,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b564 : P := certify 2687 12 5 [b0,b6,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b565 : P := certify 3083 12 2 [b0,b8,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b566 : P := certify 3541 12 7 [b0,b0,b1,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b567 : P := certify 3863 12 5 [b0,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b568 : P := certify 5113 13 19 [b0,b0,b0,b1,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b569 : P := certify 7789 13 2 [b0,b0,b1,b4,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b570 : P := certify 11093 14 2 [b0,b0,b14,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b571 : P := certify 25013 15 2 [b0,b0,b5,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b572 : P := certify 28393 15 15 [b0,b0,b0,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b573 : P := certify 29251 15 2 [b0,b1,b1,b2,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b574 : P := certify 30841 15 7 [b0,b0,b0,b1,b2,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b575 : P := certify 4519 13 3 [b0,b1,b1,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b576 : P := certify 81343 17 6 [b0,b1,b1,b575] (by decide +kernel)
set_option maxRecDepth 8192 in
def b577 : P := certify 52883 16 2 [b0,b29,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b578 : P := certify 105767 17 5 [b0,b577] (by decide +kernel)
set_option maxRecDepth 8192 in
def b579 : P := certify 153719 18 11 [b0,b165,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b580 : P := certify 247591 18 6 [b0,b1,b1,b1,b2,b3,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b581 : P := certify 248749 18 2 [b0,b0,b1,b7,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b582 : P := certify 262321 19 13 [b0,b0,b0,b0,b1,b2,b183] (by decide +kernel)
set_option maxRecDepth 8192 in
def b583 : P := certify 732541 20 10 [b0,b0,b1,b2,b9,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b584 : P := certify 7039 13 3 [b0,b1,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b585 : P := certify 1337411 21 2 [b0,b2,b7,b584] (by decide +kernel)
set_option maxRecDepth 8192 in
def b586 : P := certify 797 10 2 [b0,b0,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b587 : P := certify 87671 17 11 [b0,b2,b4,b586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b588 : P := certify 3331499 22 2 [b0,b7,b587] (by decide +kernel)
set_option maxRecDepth 8192 in
def b589 : P := certify 6922921 23 7 [b0,b0,b0,b1,b2,b10,b402] (by decide +kernel)
set_option maxRecDepth 8192 in
def b590 : P := certify 521 10 3 [b0,b0,b0,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b591 : P := certify 12207031 24 6 [b0,b1,b2,b4,b19,b590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b592 : P := certify 4337 13 3 [b0,b0,b0,b0,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b593 : P := certify 3096619 22 2 [b0,b1,b3,b6,b592] (by decide +kernel)
set_option maxRecDepth 8192 in
def b594 : P := certify 37159429 26 7 [b0,b0,b1,b593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b595 : P := certify 55326151 26 12 [b0,b1,b1,b2,b2,b4,b527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b596 : P := certify 3049 12 11 [b0,b0,b0,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b597 : P := certify 133338869 27 2 [b0,b0,b5,b9,b9,b596] (by decide +kernel)
set_option maxRecDepth 8192 in
def b598 : P := certify 197391841 28 7 [b0,b0,b0,b0,b0,b1,b2,b532] (by decide +kernel)
set_option maxRecDepth 8192 in
def b599 : P := certify 107449 17 7 [b0,b0,b0,b1,b4,b4,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b600 : P := certify 207376571 28 2 [b0,b2,b87,b599] (by decide +kernel)
set_option maxRecDepth 8192 in
def b601 : P := certify 677 10 2 [b0,b0,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b602 : P := certify 1824179209 31 7 [b0,b0,b0,b1,b7,b7,b328,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b603 : P := certify 2139127681 31 14 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b6,b145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b604 : P := certify 2381 12 3 [b0,b0,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b605 : P := certify 2157187 22 2 [b0,b1,b165,b604] (by decide +kernel)
set_option maxRecDepth 8192 in
def b606 : P := certify 280434311 29 19 [b0,b2,b5,b605] (by decide +kernel)
set_option maxRecDepth 8192 in
def b607 : P := certify 2243474489 32 3 [b0,b0,b0,b606] (by decide +kernel)
set_option maxRecDepth 8192 in
def b608 : P := certify 2550183799 32 11 [b0,b1,b90,b90,b24,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b609 : P := certify 23454364321 35 7 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b543] (by decide +kernel)
set_option maxRecDepth 8192 in
def b610 : P := certify 2437 12 2 [b0,b0,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b611 : P := certify 38993 16 3 [b0,b0,b0,b0,b610] (by decide +kernel)
set_option maxRecDepth 8192 in
def b612 : P := certify 5855734783 33 3 [b0,b1,b1,b1,b1,b1,b1,b24,b611] (by decide +kernel)
set_option maxRecDepth 8192 in
def b613 : P := certify 386478495679 39 3 [b0,b1,b4,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b614 : P := certify 14051 14 2 [b0,b2,b2,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b615 : P := certify 251906329 28 7 [b0,b0,b0,b1,b1,b1,b90,b614] (by decide +kernel)
set_option maxRecDepth 8192 in
def b616 : P := certify 415141630193 39 3 [b0,b0,b0,b0,b24,b615] (by decide +kernel)
set_option maxRecDepth 8192 in
def b617 : P := certify 1811 11 6 [b0,b2,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b618 : P := certify 3855937 22 10 [b0,b0,b0,b0,b0,b0,b1,b3,b7,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b619 : P := certify 31479823396757 45 2 [b0,b0,b3,b3,b8,b617,b618] (by decide +kernel)
set_option maxRecDepth 8192 in
def b620 : P := certify 1217 11 3 [b0,b0,b0,b0,b0,b0,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b621 : P := certify 9871 14 3 [b0,b1,b2,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b622 : P := certify 177679 18 6 [b0,b1,b1,b621] (by decide +kernel)
set_option maxRecDepth 8192 in
def b623 : P := certify 21321481 25 7 [b0,b0,b0,b1,b2,b622] (by decide +kernel)
set_option maxRecDepth 8192 in
def b624 : P := certify 19616871237013 45 2 [b0,b0,b1,b1,b1,b3,b620,b623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b625 : P := certify 8142767081771726171 63 6 [b0,b2,b5,b10,b24,b624] (by decide +kernel)
set_option maxRecDepth 8192 in
def b626 : P := certify 4657 13 15 [b0,b0,b0,b0,b1,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b627 : P := certify 71429 17 2 [b0,b0,b3,b475] (by decide +kernel)
set_option maxRecDepth 8192 in
def b628 : P := certify 7451 13 2 [b0,b2,b2,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b629 : P := certify 5409427 23 3 [b0,b1,b4,b4,b628] (by decide +kernel)
set_option maxRecDepth 8192 in
def b630 : P := certify 32456563 25 3 [b0,b1,b629] (by decide +kernel)
set_option maxRecDepth 8192 in
def b631 : P := certify 3976656429941438590393 72 5 [b0,b0,b0,b1,b24,b74,b626,b627,b630] (by decide +kernel)
set_option maxRecDepth 8192 in
def b632 : P := certify 457 9 13 [b0,b0,b0,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b633 : P := certify 811 10 3 [b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b634 : P := certify 1063 11 3 [b0,b1,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b635 : P := certify 1129 11 11 [b0,b0,b0,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b636 : P := certify 1889 11 3 [b0,b0,b0,b0,b0,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b637 : P := certify 2203 12 5 [b0,b1,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b638 : P := certify 2221 12 2 [b0,b0,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b639 : P := certify 2377 12 5 [b0,b0,b0,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b640 : P := certify 2557 12 2 [b0,b0,b1,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b641 : P := certify 2729 12 3 [b0,b0,b0,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b642 : P := certify 3221 12 10 [b0,b0,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b643 : P := certify 4231 13 3 [b0,b1,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b644 : P := certify 4973 13 2 [b0,b0,b4,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b645 : P := certify 5119 13 3 [b0,b1,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b646 : P := certify 6221 13 3 [b0,b0,b2,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b647 : P := certify 7793 13 3 [b0,b0,b0,b0,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b648 : P := certify 8269 14 2 [b0,b0,b1,b5,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b649 : P := certify 9137 14 3 [b0,b0,b0,b0,b472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b650 : P := certify 5279 13 7 [b0,b3,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b651 : P := certify 10559 14 23 [b0,b650] (by decide +kernel)
set_option maxRecDepth 8192 in
def b652 : P := certify 11953 14 5 [b0,b0,b0,b0,b1,b1,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b653 : P := certify 14197 14 11 [b0,b0,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b654 : P := certify 14401 14 11 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b655 : P := certify 15607 14 3 [b0,b1,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b656 : P := certify 19531 15 13 [b0,b1,b1,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b657 : P := certify 23311 15 3 [b0,b1,b1,b2,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b658 : P := certify 2521 12 17 [b0,b0,b0,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b659 : P := certify 30253 15 2 [b0,b0,b1,b658] (by decide +kernel)
set_option maxRecDepth 8192 in
def b660 : P := certify 2579 12 2 [b0,b272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b661 : P := certify 30949 15 10 [b0,b0,b1,b660] (by decide +kernel)
set_option maxRecDepth 8192 in
def b662 : P := certify 48259 16 2 [b0,b1,b1,b3,b556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b663 : P := certify 54001 16 11 [b0,b0,b0,b0,b1,b1,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b664 : P := certify 68041 17 22 [b0,b0,b0,b1,b1,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b665 : P := certify 1949 11 2 [b0,b0,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b666 : P := certify 93553 17 5 [b0,b0,b0,b0,b1,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b667 : P := certify 1329337 21 5 [b0,b0,b0,b1,b1,b11,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b668 : P := certify 857 10 3 [b0,b0,b0,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b669 : P := certify 6857 13 3 [b0,b0,b0,b668] (by decide +kernel)
set_option maxRecDepth 8192 in
def b670 : P := certify 1823963 21 2 [b0,b3,b7,b669] (by decide +kernel)
set_option maxRecDepth 8192 in
def b671 : P := certify 2583253 22 2 [b0,b0,b1,b1,b1,b1,b3,b6,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b672 : P := certify 5229043 23 26 [b0,b1,b3,b5,b17,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b673 : P := certify 75641 17 3 [b0,b0,b0,b2,b10,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b674 : P := certify 10589741 24 2 [b0,b0,b2,b3,b673] (by decide +kernel)
set_option maxRecDepth 8192 in
def b675 : P := certify 18837001 25 19 [b0,b0,b0,b1,b1,b2,b2,b2,b3,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b676 : P := certify 29247661 25 14 [b0,b0,b1,b1,b2,b5,b9,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b677 : P := certify 195019441 28 13 [b0,b0,b0,b0,b1,b2,b3,b4,b17,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b678 : P := certify 234750601 28 13 [b0,b0,b0,b1,b1,b2,b2,b3,b10,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b679 : P := certify 3739 12 7 [b0,b1,b3,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b680 : P := certify 256128979 28 10 [b0,b1,b3,b3,b174,b679] (by decide +kernel)
set_option maxRecDepth 8192 in
def b681 : P := certify 185821 18 10 [b0,b0,b1,b2,b7,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b682 : P := certify 44225399 26 7 [b0,b3,b6,b681] (by decide +kernel)
set_option maxRecDepth 8192 in
def b683 : P := certify 353803193 29 3 [b0,b0,b0,b682] (by decide +kernel)
set_option maxRecDepth 8192 in
def b684 : P := certify 28477 15 2 [b0,b0,b1,b1,b3,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b685 : P := certify 532235131 29 2 [b0,b1,b2,b3,b21,b684] (by decide +kernel)
set_option maxRecDepth 8192 in
def b686 : P := certify 761 10 6 [b0,b0,b0,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b687 : P := certify 1523 11 2 [b0,b686] (by decide +kernel)
set_option maxRecDepth 8192 in
def b688 : P := certify 12923 14 2 [b0,b3,b5,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b689 : P := certify 826632619 30 3 [b0,b1,b3,b687,b688] (by decide +kernel)
set_option maxRecDepth 8192 in
def b690 : P := certify 73961 17 3 [b0,b0,b0,b2,b13,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b691 : P := certify 1331299 21 2 [b0,b1,b1,b690] (by decide +kernel)
set_option maxRecDepth 8192 in
def b692 : P := certify 974510869 30 2 [b0,b0,b1,b17,b691] (by decide +kernel)
set_option maxRecDepth 8192 in
def b693 : P := certify 10177 14 7 [b0,b0,b0,b0,b0,b0,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b694 : P := certify 1207745299 31 2 [b0,b1,b1,b7,b79,b693] (by decide +kernel)
set_option maxRecDepth 8192 in
def b695 : P := certify 1637551 21 3 [b0,b1,b1,b1,b2,b2,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b696 : P := certify 39969344809 36 37 [b0,b0,b0,b1,b1,b1,b26,b695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b697 : P := certify 619 10 2 [b0,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b698 : P := certify 937 10 5 [b0,b0,b0,b1,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b699 : P := certify 1279 11 3 [b0,b1,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b700 : P := certify 1951 11 3 [b0,b1,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b701 : P := certify 2617 12 5 [b0,b0,b0,b1,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b702 : P := certify 3121 12 7 [b0,b0,b0,b0,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b703 : P := certify 3659 12 2 [b0,b10,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b704 : P := certify 5233 13 10 [b0,b0,b0,b0,b1,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b705 : P := certify 5953 13 7 [b0,b0,b0,b0,b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b706 : P := certify 14281 14 19 [b0,b0,b0,b1,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b707 : P := certify 19717 15 2 [b0,b0,b1,b10,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b708 : P := certify 28057 15 5 [b0,b0,b0,b1,b3,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b709 : P := certify 34607 16 10 [b0,b4,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b710 : P := certify 39233 16 3 [b0,b0,b0,b0,b0,b0,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b711 : P := certify 67759 17 6 [b0,b1,b8,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b712 : P := certify 197759 18 7 [b0,b4,b21,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b713 : P := certify 28087 15 3 [b0,b1,b10,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b714 : P := certify 280871 19 17 [b0,b2,b713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b715 : P := certify 664669 20 6 [b0,b0,b1,b1,b11,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b716 : P := certify 47911 16 3 [b0,b1,b2,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b717 : P := certify 862399 20 6 [b0,b1,b1,b716] (by decide +kernel)
set_option maxRecDepth 8192 in
def b718 : P := certify 930481 20 11 [b0,b0,b0,b0,b1,b2,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b719 : P := certify 1307261 21 2 [b0,b0,b2,b96,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b720 : P := certify 266801 19 3 [b0,b0,b0,b0,b2,b2,b8,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b721 : P := certify 12806449 24 7 [b0,b0,b0,b0,b1,b720] (by decide +kernel)
set_option maxRecDepth 8192 in
def b722 : P := certify 14623831 24 12 [b0,b1,b1,b2,b5,b9,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b723 : P := certify 97509721 27 47 [b0,b0,b0,b1,b2,b3,b4,b17,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b724 : P := certify 74887 17 3 [b0,b1,b3,b474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b725 : P := certify 1347967 21 6 [b0,b1,b1,b724] (by decide +kernel)
set_option maxRecDepth 8192 in
def b726 : P := certify 113229229 27 10 [b0,b0,b1,b3,b725] (by decide +kernel)
set_option maxRecDepth 8192 in
def b727 : P := certify 2293 12 2 [b0,b0,b1,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b728 : P := certify 13759 14 6 [b0,b1,b727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b729 : P := certify 235113793 28 5 [b0,b0,b0,b0,b0,b0,b1,b21,b728] (by decide +kernel)
set_option maxRecDepth 8192 in
def b730 : P := certify 407865361 29 11 [b0,b0,b0,b0,b1,b2,b3,b6,b706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b731 : P := certify 21407 15 5 [b0,b3,b4,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b732 : P := certify 299699 19 2 [b0,b3,b731] (by decide +kernel)
set_option maxRecDepth 8192 in
def b733 : P := certify 5394583 23 3 [b0,b1,b1,b732] (by decide +kernel)
set_option maxRecDepth 8192 in
def b734 : P := certify 13971969971 34 2 [b0,b2,b3,b11,b733] (by decide +kernel)
set_option maxRecDepth 8192 in
def b735 : P := certify 5333 13 2 [b0,b0,b10,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b736 : P := certify 3690437 22 2 [b0,b0,b78,b735] (by decide +kernel)
set_option maxRecDepth 8192 in
def b737 : P := certify 164504919713 38 3 [b0,b0,b0,b0,b0,b3,b166,b736] (by decide +kernel)
set_option maxRecDepth 8192 in
def b738 : P := certify 6271 13 11 [b0,b1,b2,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b739 : P := certify 1768423 21 3 [b0,b1,b14,b738] (by decide +kernel)
set_option maxRecDepth 8192 in
def b740 : P := certify 28294769 25 3 [b0,b0,b0,b0,b739] (by decide +kernel)
set_option maxRecDepth 8192 in
def b741 : P := certify 8737481256739 43 2 [b0,b1,b5,b11,b164,b740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b742 : P := certify 983 10 5 [b0,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b743 : P := certify 1940443 21 2 [b0,b1,b3,b14,b742] (by decide +kernel)
set_option maxRecDepth 8192 in
def b744 : P := certify 7761773 23 2 [b0,b0,b743] (by decide +kernel)
set_option maxRecDepth 8192 in
def b745 : P := certify 2251 12 7 [b0,b1,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b746 : P := certify 8353 14 5 [b0,b0,b0,b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b747 : P := certify 75210413 27 2 [b0,b0,b745,b746] (by decide +kernel)
set_option maxRecDepth 8192 in
def b748 : P := certify 101575310611951327 57 3 [b0,b1,b9,b744,b747] (by decide +kernel)
set_option maxRecDepth 8192 in
def b749 : P := certify 4805345109492315767981401 82 11 [b0,b0,b0,b1,b2,b2,b11,b56,b748] (by decide +kernel)
set_option maxRecDepth 8192 in
def b750 : P := certify 63691 16 15 [b0,b1,b2,b4,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b751 : P := certify 66863 17 5 [b0,b23,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b752 : P := certify 1021 10 10 [b0,b0,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b753 : P := certify 3361 12 22 [b0,b0,b0,b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b754 : P := certify 20407993 25 5 [b0,b0,b0,b1,b4,b8,b753] (by decide +kernel)
set_option maxRecDepth 8192 in
def b755 : P := certify 12011 14 2 [b0,b2,b187] (by decide +kernel)
set_option maxRecDepth 8192 in
def b756 : P := certify 86743 17 3 [b0,b1,b1,b17,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b757 : P := certify 4684123 23 3 [b0,b1,b1,b1,b756] (by decide +kernel)
set_option maxRecDepth 8192 in
def b758 : P := certify 112522002707 37 2 [b0,b755,b757] (by decide +kernel)
set_option maxRecDepth 8192 in
def b759 : P := certify 544746695517252923 59 2 [b0,b180,b641,b758] (by decide +kernel)
set_option maxRecDepth 8192 in
def b760 : P := certify 10894933910345058461 64 3 [b0,b0,b2,b759] (by decide +kernel)
set_option maxRecDepth 8192 in
def b761 : P := certify 21789867820690116923 65 2 [b0,b760] (by decide +kernel)
set_option maxRecDepth 8192 in
def b762 : P := certify 950730248890788022133396044477987 110 2 [b0,b1,b392,b752,b754,b761] (by decide +kernel)
set_option maxRecDepth 8192 in
def b763 : P := certify 4884164093883941177660049098586324302977543600799 162 7 [b0,b3,b166,b149,b750,b751,b762] (by decide +kernel)
set_option maxRecDepth 8192 in
def b764 : P := certify 701 10 2 [b0,b0,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b765 : P := certify 1553 11 3 [b0,b0,b0,b0,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b766 : P := certify 1609 11 7 [b0,b0,b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b767 : P := certify 2081 12 3 [b0,b0,b0,b0,b0,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b768 : P := certify 2143 12 3 [b0,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b769 : P := certify 2269 12 2 [b0,b0,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b770 : P := certify 4733 13 5 [b0,b0,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b771 : P := certify 9859 14 2 [b0,b1,b10,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b772 : P := certify 10271 14 7 [b0,b2,b5,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b773 : P := certify 12583 14 5 [b0,b1,b1,b1,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b774 : P := certify 14029 14 6 [b0,b0,b1,b3,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b775 : P := certify 15991 14 12 [b0,b1,b2,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b776 : P := certify 22111 15 6 [b0,b1,b2,b4,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b777 : P := certify 66463 17 10 [b0,b1,b4,b7,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b778 : P := certify 66467 17 2 [b0,b353,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b779 : P := certify 70841 17 3 [b0,b0,b0,b2,b3,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b780 : P := certify 226871 18 13 [b0,b2,b3,b3,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b781 : P := certify 256129 18 7 [b0,b0,b0,b0,b0,b0,b0,b1,b8,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b782 : P := certify 1301 11 2 [b0,b0,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b783 : P := certify 1857829 21 6 [b0,b0,b1,b3,b6,b782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b784 : P := certify 2526913 22 10 [b0,b0,b0,b0,b0,b0,b1,b1,b12,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b785 : P := certify 6961 13 13 [b0,b0,b0,b0,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b786 : P := certify 2867933 22 2 [b0,b0,b24,b785] (by decide +kernel)
set_option maxRecDepth 8192 in
def b787 : P := certify 1879 11 6 [b0,b1,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b788 : P := certify 6726821 23 3 [b0,b0,b2,b224,b787] (by decide +kernel)
set_option maxRecDepth 8192 in
def b789 : P := certify 117556897 27 5 [b0,b0,b0,b0,b0,b1,b21,b728] (by decide +kernel)
set_option maxRecDepth 8192 in
def b790 : P := certify 2677 12 2 [b0,b0,b1,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b791 : P := certify 193707721 28 59 [b0,b0,b0,b1,b1,b1,b2,b18,b790] (by decide +kernel)
set_option maxRecDepth 8192 in
def b792 : P := certify 18149 15 2 [b0,b0,b5,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b793 : P := certify 36299 16 2 [b0,b792] (by decide +kernel)
set_option maxRecDepth 8192 in
def b794 : P := certify 9370586851 34 2 [b0,b1,b2,b2,b560,b793] (by decide +kernel)
set_option maxRecDepth 8192 in
def b795 : P := certify 13564461457 34 10 [b0,b0,b0,b0,b1,b1,b3,b3,b5,b7,b13,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b796 : P := certify 46807 16 3 [b0,b1,b9,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b797 : P := certify 4961543 23 5 [b0,b15,b796] (by decide +kernel)
set_option maxRecDepth 8192 in
def b798 : P := certify 27417486619 35 2 [b0,b1,b1,b36,b797] (by decide +kernel)
set_option maxRecDepth 8192 in
def b799 : P := certify 86950696619 37 2 [b0,b12,b12,b353,b464,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b800 : P := certify 1423 11 3 [b0,b1,b1,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b801 : P := certify 8539 14 2 [b0,b1,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b802 : P := certify 761838257287 40 3 [b0,b1,b1,b9,b18,b475,b801] (by decide +kernel)
set_option maxRecDepth 8192 in
def b803 : P := certify 997 10 7 [b0,b0,b1,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b804 : P := certify 1367 11 5 [b0,b396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b805 : P := certify 82021 17 22 [b0,b0,b1,b2,b804] (by decide +kernel)
set_option maxRecDepth 8192 in
def b806 : P := certify 95393 17 3 [b0,b0,b0,b0,b0,b4,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b807 : P := certify 608459012088799 50 3 [b0,b1,b5,b803,b805,b806] (by decide +kernel)
set_option maxRecDepth 8192 in
def b808 : P := certify 552271 20 3 [b0,b1,b2,b12,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b809 : P := certify 8836337 24 3 [b0,b0,b0,b0,b808] (by decide +kernel)
set_option maxRecDepth 8192 in
def b810 : P := certify 4789 13 2 [b0,b0,b1,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b811 : P := certify 19157 15 2 [b0,b0,b810] (by decide +kernel)
set_option maxRecDepth 8192 in
def b812 : P := certify 11417573 24 2 [b0,b0,b74,b811] (by decide +kernel)
set_option maxRecDepth 8192 in
def b813 : P := certify 2651981995009154887 62 5 [b0,b1,b5,b555,b809,b812] (by decide +kernel)
set_option maxRecDepth 8192 in
def b814 : P := certify 4261 13 2 [b0,b0,b1,b2,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b815 : P := certify 2877879401 32 3 [b0,b0,b0,b2,b2,b4,b36,b814] (by decide +kernel)
set_option maxRecDepth 8192 in
def b816 : P := certify 2083 12 2 [b0,b1,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b817 : P := certify 55582613693 36 2 [b0,b0,b22,b22,b43,b816] (by decide +kernel)
set_option maxRecDepth 8192 in
def b818 : P := certify 333495682159 39 3 [b0,b1,b817] (by decide +kernel)
set_option maxRecDepth 8192 in
def b819 : P := certify 47988017700391465337951 76 7 [b0,b2,b2,b815,b818] (by decide +kernel)
set_option maxRecDepth 8192 in
def b820 : P := certify 1559 11 19 [b0,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b821 : P := certify 4027 12 3 [b0,b1,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b822 : P := certify 15053 14 2 [b0,b0,b15,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b823 : P := certify 7127 13 5 [b0,b3,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b824 : P := certify 1681973 21 2 [b0,b0,b16,b823] (by decide +kernel)
set_option maxRecDepth 8192 in
def b825 : P := certify 4241 13 3 [b0,b0,b0,b0,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b826 : P := certify 5623567 23 3 [b0,b1,b5,b6,b825] (by decide +kernel)
set_option maxRecDepth 8192 in
def b827 : P := certify 1315914679 31 3 [b0,b1,b1,b5,b826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b828 : P := certify 87449423397425857942678833145441 107 29 [b0,b0,b0,b0,b0,b1,b2,b5,b18,b820,b821,b822,b824,b827] (by decide +kernel)
set_option maxRecDepth 8192 in
def b829 : P := certify 907 10 2 [b0,b1,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b830 : P := certify 1999 11 3 [b0,b1,b1,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b831 : P := certify 2053 12 2 [b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b832 : P := certify 2927 12 5 [b0,b3,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b833 : P := certify 5647 13 3 [b0,b1,b181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b834 : P := certify 1429 11 6 [b0,b0,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b835 : P := certify 5717 13 2 [b0,b0,b834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b836 : P := certify 8663 14 5 [b0,b17,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b837 : P := certify 11807 14 5 [b0,b425] (by decide +kernel)
set_option maxRecDepth 8192 in
def b838 : P := certify 14621 14 2 [b0,b0,b2,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b839 : P := certify 19993 15 10 [b0,b0,b0,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b840 : P := certify 24001 15 14 [b0,b0,b0,b0,b0,b0,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b841 : P := certify 35671 16 3 [b0,b1,b2,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b842 : P := certify 41761 16 19 [b0,b0,b0,b0,b0,b1,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b843 : P := certify 11321 14 3 [b0,b0,b0,b2,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b844 : P := certify 67927 17 3 [b0,b1,b843] (by decide +kernel)
set_option maxRecDepth 8192 in
def b845 : P := certify 79903 17 3 [b0,b1,b1,b8,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b846 : P := certify 178481 18 3 [b0,b0,b0,b0,b2,b8,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b847 : P := certify 613279 20 3 [b0,b1,b1,b1,b12,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b848 : P := certify 1693 11 2 [b0,b0,b1,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b849 : P := certify 10159 14 3 [b0,b1,b848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b850 : P := certify 1401943 21 5 [b0,b1,b8,b849] (by decide +kernel)
set_option maxRecDepth 8192 in
def b851 : P := certify 2317127 22 5 [b0,b3,b7,b10,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b852 : P := certify 31489 15 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b853 : P := certify 3778681 22 23 [b0,b0,b0,b1,b2,b852] (by decide +kernel)
set_option maxRecDepth 8192 in
def b854 : P := certify 7450297 23 35 [b0,b0,b0,b1,b3,b17,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b855 : P := certify 48037081 26 17 [b0,b0,b0,b1,b2,b3,b5,b15,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b856 : P := certify 17881 15 7 [b0,b0,b0,b1,b2,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b857 : P := certify 4470251 23 2 [b0,b2,b2,b2,b856] (by decide +kernel)
set_option maxRecDepth 8192 in
def b858 : P := certify 89405021 27 2 [b0,b0,b2,b857] (by decide +kernel)
set_option maxRecDepth 8192 in
def b859 : P := certify 11939 14 2 [b0,b14,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b860 : P := certify 212967883 28 2 [b0,b1,b1,b289,b859] (by decide +kernel)
set_option maxRecDepth 8192 in
def b861 : P := certify 1427 11 2 [b0,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b862 : P := certify 8563 14 2 [b0,b1,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b863 : P := certify 634569679 30 3 [b0,b1,b1,b8,b224,b862] (by decide +kernel)
set_option maxRecDepth 8192 in
def b864 : P := certify 1511 11 11 [b0,b2,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b865 : P := certify 18133 15 5 [b0,b0,b1,b864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b866 : P := certify 72533 17 2 [b0,b0,b865] (by decide +kernel)
set_option maxRecDepth 8192 in
def b867 : P := certify 2175991 22 3 [b0,b1,b2,b866] (by decide +kernel)
set_option maxRecDepth 8192 in
def b868 : P := certify 1370874331 31 2 [b0,b1,b1,b2,b3,b867] (by decide +kernel)
set_option maxRecDepth 8192 in
def b869 : P := certify 654931 20 7 [b0,b1,b1,b2,b7,b556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b870 : P := certify 30126827 25 5 [b0,b8,b869] (by decide +kernel)
set_option maxRecDepth 8192 in
def b871 : P := certify 2232578641663 42 5 [b0,b1,b1,b8,b224,b870] (by decide +kernel)
set_option maxRecDepth 8192 in
def b872 : P := certify 1009 10 11 [b0,b0,b0,b0,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b873 : P := certify 29173 15 2 [b0,b0,b1,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b874 : P := certify 2250937043791 42 3 [b0,b1,b2,b872,b255,b873] (by decide +kernel)
set_option maxRecDepth 8192 in
def b875 : P := certify 108943 17 3 [b0,b1,b18,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b876 : P := certify 10052678938039 44 6 [b0,b1,b4,b8,b21,b396,b875] (by decide +kernel)
set_option maxRecDepth 8192 in
def b877 : P := certify 17573 15 2 [b0,b0,b8,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b878 : P := certify 13624382047 34 5 [b0,b1,b4,b6,b397,b877] (by decide +kernel)
set_option maxRecDepth 8192 in
def b879 : P := certify 22125996444329 45 3 [b0,b0,b0,b3,b9,b878] (by decide +kernel)
set_option maxRecDepth 8192 in
def b880 : P := certify 13859 14 2 [b0,b5,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b881 : P := certify 859259 20 2 [b0,b10,b880] (by decide +kernel)
set_option maxRecDepth 8192 in
def b882 : P := certify 166696247 28 5 [b0,b22,b881] (by decide +kernel)
set_option maxRecDepth 8192 in
def b883 : P := certify 42166482463639 46 14 [b0,b1,b1,b5,b8,b14,b882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b884 : P := certify 2111 12 7 [b0,b2,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b885 : P := certify 137050343 28 5 [b0,b4,b5,b287,b884] (by decide +kernel)
set_option maxRecDepth 8192 in
def b886 : P := certify 2683 12 2 [b0,b1,b1,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b887 : P := certify 10733 14 2 [b0,b0,b886] (by decide +kernel)
set_option maxRecDepth 8192 in
def b888 : P := certify 3670687 22 3 [b0,b1,b1,b7,b887] (by decide +kernel)
set_option maxRecDepth 8192 in
def b889 : P := certify 416762460607 39 3 [b0,b1,b27,b74,b888] (by decide +kernel)
set_option maxRecDepth 8192 in
def b890 : P := certify 5140569435814200438091 73 2 [b0,b1,b1,b2,b885,b889] (by decide +kernel)
set_option maxRecDepth 8192 in
def b891 : P := certify 2089 12 7 [b0,b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b892 : P := certify 1049 11 3 [b0,b0,b0,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b893 : P := certify 2099 12 2 [b0,b892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b894 : P := certify 2393 12 3 [b0,b0,b0,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b895 : P := certify 2671 12 7 [b0,b1,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b896 : P := certify 3779 12 2 [b0,b636] (by decide +kernel)
set_option maxRecDepth 8192 in
def b897 : P := certify 3851 12 2 [b0,b2,b2,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b898 : P := certify 4271 13 7 [b0,b2,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b899 : P := certify 5653 13 5 [b0,b0,b1,b1,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b900 : P := certify 6131 13 2 [b0,b2,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b901 : P := certify 10037 14 2 [b0,b0,b5,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b902 : P := certify 11069 14 2 [b0,b0,b496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b903 : P := certify 16651 15 2 [b0,b1,b1,b2,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b904 : P := certify 20887 15 3 [b0,b1,b16,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b905 : P := certify 21821 15 2 [b0,b0,b2,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b906 : P := certify 25411 15 7 [b0,b1,b2,b3,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b907 : P := certify 26881 15 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b908 : P := certify 1151 11 17 [b0,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b909 : P := certify 36833 16 3 [b0,b0,b0,b0,b0,b908] (by decide +kernel)
set_option maxRecDepth 8192 in
def b910 : P := certify 86371 17 3 [b0,b1,b2,b250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b911 : P := certify 16573 15 2 [b0,b0,b1,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b912 : P := certify 99439 17 3 [b0,b1,b911] (by decide +kernel)
set_option maxRecDepth 8192 in
def b913 : P := certify 136417 18 5 [b0,b0,b0,b0,b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b914 : P := certify 176419 18 2 [b0,b1,b1,b1,b1,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b915 : P := certify 241393 18 5 [b0,b0,b0,b0,b1,b14,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b916 : P := certify 58757 16 2 [b0,b0,b11,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b917 : P := certify 822599 20 7 [b0,b3,b916] (by decide +kernel)
set_option maxRecDepth 8192 in
def b918 : P := certify 830833 20 15 [b0,b0,b0,b0,b1,b7,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b919 : P := certify 37537 16 13 [b0,b0,b0,b0,b0,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b920 : P := certify 9384251 24 2 [b0,b2,b2,b2,b919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b921 : P := certify 17449 15 14 [b0,b0,b0,b1,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b922 : P := certify 73285801 27 33 [b0,b0,b0,b1,b2,b2,b3,b921] (by decide +kernel)
set_option maxRecDepth 8192 in
def b923 : P := certify 2857 12 11 [b0,b0,b0,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b924 : P := certify 121793911 27 15 [b0,b1,b2,b3,b3,b9,b923] (by decide +kernel)
set_option maxRecDepth 8192 in
def b925 : P := certify 6823 13 3 [b0,b1,b1,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b926 : P := certify 2865661 22 6 [b0,b0,b1,b2,b3,b925] (by decide +kernel)
set_option maxRecDepth 8192 in
def b927 : P := certify 171939661 28 2 [b0,b0,b1,b2,b926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b928 : P := certify 6619 13 2 [b0,b1,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b929 : P := certify 25889 15 3 [b0,b0,b0,b0,b0,b240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b930 : P := certify 342718583 29 5 [b0,b928,b929] (by decide +kernel)
set_option maxRecDepth 8192 in
def b931 : P := certify 13627 14 2 [b0,b1,b1,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b932 : P := certify 2413941289 32 34 [b0,b0,b0,b1,b4,b4,b17,b931] (by decide +kernel)
set_option maxRecDepth 8192 in
def b933 : P := certify 23599 15 3 [b0,b1,b1,b1,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b934 : P := certify 94397 17 2 [b0,b0,b933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b935 : P := certify 212015663 28 5 [b0,b184,b934] (by decide +kernel)
set_option maxRecDepth 8192 in
def b936 : P := certify 6360469891 33 14 [b0,b1,b2,b935] (by decide +kernel)
set_option maxRecDepth 8192 in
def b937 : P := certify 101767518257 37 3 [b0,b0,b0,b0,b936] (by decide +kernel)
set_option maxRecDepth 8192 in
def b938 : P := certify 569479 20 3 [b0,b1,b3,b3,b5,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b939 : P := certify 1583 11 5 [b0,b3,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b940 : P := certify 37993 16 10 [b0,b0,b0,b1,b939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b941 : P := certify 1039 11 3 [b0,b1,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b942 : P := certify 302284583 29 5 [b0,b6,b13,b166,b941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b943 : P := certify 1813707499 31 3 [b0,b1,b942] (by decide +kernel)
set_option maxRecDepth 8192 in
def b944 : P := certify 7254829997 33 2 [b0,b0,b943] (by decide +kernel)
set_option maxRecDepth 8192 in
def b945 : P := certify 3482318398561 42 11 [b0,b0,b0,b0,b0,b1,b2,b944] (by decide +kernel)
set_option maxRecDepth 8192 in
def b946 : P := certify 125363462348197 47 2 [b0,b0,b1,b1,b945] (by decide +kernel)
set_option maxRecDepth 8192 in
def b947 : P := certify 501453849392789 49 2 [b0,b0,b946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b948 : P := certify 1993604996338441587851 71 2 [b0,b2,b2,b3,b11,b36,b947] (by decide +kernel)
set_option maxRecDepth 8192 in
def b949 : P := certify 151486069251772822494446087 87 5 [b0,b940,b948] (by decide +kernel)
set_option maxRecDepth 8192 in
def b950 : P := certify 11348055580883272011090856053175361113 124 5 [b0,b0,b0,b1,b1,b1,b1,b3,b9,b938,b949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b951 : P := certify 881 10 3 [b0,b0,b0,b0,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b952 : P := certify 1097 11 3 [b0,b0,b0,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b953 : P := certify 4159 13 3 [b0,b1,b1,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b954 : P := certify 6353 13 3 [b0,b0,b0,b0,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b955 : P := certify 6367 13 3 [b0,b1,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b956 : P := certify 8821 14 2 [b0,b0,b1,b1,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b957 : P := certify 13441 14 11 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b958 : P := certify 22079 15 7 [b0,b3,b7,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b959 : P := certify 31051 15 11 [b0,b1,b1,b1,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b960 : P := certify 48823 16 5 [b0,b1,b20,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b961 : P := certify 66457 17 5 [b0,b0,b0,b1,b1,b5,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b962 : P := certify 68209 17 13 [b0,b0,b0,b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b963 : P := certify 111949 17 2 [b0,b0,b1,b7,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b964 : P := certify 228479 18 11 [b0,b19,b766] (by decide +kernel)
set_option maxRecDepth 8192 in
def b965 : P := certify 362801 19 6 [b0,b0,b0,b0,b2,b2,b829] (by decide +kernel)
set_option maxRecDepth 8192 in
def b966 : P := certify 579281 20 11 [b0,b0,b0,b0,b2,b5,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b967 : P := certify 484727 19 5 [b0,b4,b4,b562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b968 : P := certify 2908363 22 2 [b0,b1,b967] (by decide +kernel)
set_option maxRecDepth 8192 in
def b969 : P := certify 15224239 24 3 [b0,b1,b1,b169,b702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b970 : P := certify 4273 13 5 [b0,b0,b0,b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b971 : P := certify 17093 15 2 [b0,b0,b970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b972 : P := certify 48544121 26 3 [b0,b0,b0,b2,b19,b971] (by decide +kernel)
set_option maxRecDepth 8192 in
def b973 : P := certify 85969831 27 6 [b0,b1,b2,b926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b974 : P := certify 127540261 27 10 [b0,b0,b1,b1,b2,b9,b15,b495] (by decide +kernel)
set_option maxRecDepth 8192 in
def b975 : P := certify 7349 13 2 [b0,b0,b4,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b976 : P := certify 212885833 28 11 [b0,b0,b0,b1,b6,b19,b975] (by decide +kernel)
set_option maxRecDepth 8192 in
def b977 : P := certify 1259 11 2 [b0,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b978 : P := certify 2423036149 32 10 [b0,b0,b1,b5,b5,b5,b94,b977] (by decide +kernel)
set_option maxRecDepth 8192 in
def b979 : P := certify 3371 12 2 [b0,b2,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b980 : P := certify 71316922984999 47 3 [b0,b1,b9,b224,b397,b742,b979] (by decide +kernel)
set_option maxRecDepth 8192 in
def b981 : P := certify 1637 11 2 [b0,b0,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b982 : P := certify 8387 14 2 [b0,b3,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b983 : P := certify 11331659 24 2 [b0,b5,b16,b90,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b984 : P := certify 2849881972114740679 62 3 [b0,b1,b13,b19,b981,b982,b983] (by decide +kernel)
set_option maxRecDepth 8192 in
def b985 : P := certify 4513 13 7 [b0,b0,b0,b0,b0,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b986 : P := certify 587 10 2 [b0,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b987 : P := certify 10567 14 6 [b0,b1,b1,b986] (by decide +kernel)
set_option maxRecDepth 8192 in
def b988 : P := certify 159721 18 17 [b0,b0,b0,b1,b2,b4,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b989 : P := certify 5749957 23 2 [b0,b0,b1,b1,b988] (by decide +kernel)
set_option maxRecDepth 8192 in
def b990 : P := certify 4205268574191396793 62 17 [b0,b0,b0,b1,b1,b1,b19,b985,b987,b989] (by decide +kernel)
set_option maxRecDepth 8192 in
def b991 : P := certify 10193 14 3 [b0,b0,b0,b0,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b992 : P := certify 6151 13 3 [b0,b1,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b993 : P := certify 255487937 28 3 [b0,b0,b0,b0,b0,b0,b4,b16,b992] (by decide +kernel)
set_option maxRecDepth 8192 in
def b994 : P := certify 1532927623 31 5 [b0,b1,b993] (by decide +kernel)
set_option maxRecDepth 8192 in
def b995 : P := certify 72937 17 5 [b0,b0,b0,b1,b1,b54] (by decide +kernel)
set_option maxRecDepth 8192 in
def b996 : P := certify 2042237 21 2 [b0,b0,b3,b995] (by decide +kernel)
set_option maxRecDepth 8192 in
def b997 : P := certify 110280799 27 3 [b0,b1,b1,b1,b996] (by decide +kernel)
set_option maxRecDepth 8192 in
def b998 : P := certify 13655850778573 44 2 [b0,b0,b1,b6,b108,b997] (by decide +kernel)
set_option maxRecDepth 8192 in
def b999 : P := certify 955909554500111 50 7 [b0,b2,b3,b998] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1000 : P := certify 71823136587868810196777569956806083 116 2 [b0,b1,b10,b24,b464,b991,b994,b999] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1001 : P := certify 1109 11 2 [b0,b0,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1002 : P := certify 1493 11 2 [b0,b0,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1003 : P := certify 1877 11 2 [b0,b0,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1004 : P := certify 2239 12 3 [b0,b1,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1005 : P := certify 4049 12 3 [b0,b0,b0,b0,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1006 : P := certify 6737 13 3 [b0,b0,b0,b0,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1007 : P := certify 21149 15 3 [b0,b0,b6,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1008 : P := certify 23971 15 10 [b0,b1,b2,b6,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1009 : P := certify 30703 15 3 [b0,b1,b3,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1010 : P := certify 45319 16 3 [b0,b1,b3,b5,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1011 : P := certify 82073 17 3 [b0,b0,b0,b322] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1012 : P := certify 1623931 21 17 [b0,b1,b2,b3,b4,b7,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1013 : P := certify 25646167 25 3 [b0,b1,b1,b1,b3,b5,b6,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1014 : P := certify 42521761 26 11 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b2,b6,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1015 : P := certify 70849 17 17 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1016 : P := certify 8076787 23 3 [b0,b1,b7,b1015] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1017 : P := certify 48460723 26 2 [b0,b1,b1016] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1018 : P := certify 62020897 26 15 [b0,b0,b0,b0,b0,b1,b3,b6,b17,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1019 : P := certify 259717 18 6 [b0,b0,b1,b8,b181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1020 : P := certify 128653413121 37 17 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b13,b1019] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1021 : P := certify 10628971 24 10 [b0,b1,b2,b4,b10,b941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1022 : P := certify 813498924457 40 10 [b0,b0,b0,b1,b1,b634,b1021] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1023 : P := certify 3671 12 13 [b0,b2,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1024 : P := certify 3516001 22 14 [b0,b0,b0,b0,b0,b1,b2,b2,b2,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1025 : P := certify 77443438027 37 3 [b0,b1,b1023,b1024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1026 : P := certify 15798461357509 44 6 [b0,b0,b1,b6,b1025] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1027 : P := certify 105361 17 17 [b0,b0,b0,b0,b1,b2,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1028 : P := certify 121797317 27 2 [b0,b0,b6,b6,b1027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1029 : P := certify 730783903 30 6 [b0,b1,b1028] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1030 : P := certify 866709708959 40 17 [b0,b151,b1029] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1031 : P := certify 9024181489681109 54 2 [b0,b0,b7,b29,b1030] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1032 : P := certify 2663 12 5 [b0,b4,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1033 : P := certify 91127 17 5 [b0,b3,b8,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1034 : P := certify 2369303 22 5 [b0,b5,b1033] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1035 : P := certify 18584774046020617 55 13 [b0,b0,b0,b1,b3,b21,b64,b1032,b1034] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1036 : P := certify 2113 12 5 [b0,b0,b0,b0,b0,b0,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1037 : P := certify 1913 11 3 [b0,b0,b0,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1038 : P := certify 8707 14 5 [b0,b1,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1039 : P := certify 2931542417 32 3 [b0,b0,b0,b0,b4,b1037,b1038] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1040 : P := certify 618970019642690137449562111 89 3 [b0,b1,b2,b6,b8,b21,b471,b393,b396,b1036,b1039] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1041 : P := certify 5743 13 10 [b0,b1,b1,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1042 : P := certify 27779 15 2 [b0,b6,b7,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1043 : P := certify 120233 17 3 [b0,b0,b0,b3,b7,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1044 : P := certify 25489397 25 2 [b0,b0,b15,b1043] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1045 : P := certify 3145034738243 42 2 [b0,b6,b7,b31,b1044] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1046 : P := certify 50174247852354514167101 76 2 [b0,b0,b2,b2,b1041,b1042,b1045] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1047 : P := certify 19969350645237096638506199 85 7 [b0,b166,b1046] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1048 : P := certify 683431056482594395356236154577 100 5 [b0,b0,b0,b0,b1,b8,b10,b1047] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1049 : P := certify 787 10 2 [b0,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1050 : P := certify 1433 11 3 [b0,b0,b0,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1051 : P := certify 1741 11 2 [b0,b0,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1052 : P := certify 2243 12 2 [b0,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1053 : P := certify 1229 11 2 [b0,b0,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1054 : P := certify 2459 12 2 [b0,b1053] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1055 : P := certify 6361 13 19 [b0,b0,b0,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1056 : P := certify 7621 13 2 [b0,b0,b1,b2,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1057 : P := certify 12611 14 2 [b0,b2,b5,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1058 : P := certify 977 10 3 [b0,b0,b0,b0,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1059 : P := certify 13679 14 7 [b0,b3,b1058] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1060 : P := certify 19801 15 13 [b0,b0,b0,b1,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1061 : P := certify 3581 12 2 [b0,b0,b2,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1062 : P := certify 21487 15 3 [b0,b1,b1061] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1063 : P := certify 40519 16 6 [b0,b1,b1,b745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1064 : P := certify 55897 16 5 [b0,b0,b0,b1,b6,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1065 : P := certify 69431 17 13 [b0,b2,b15,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1066 : P := certify 77477 17 2 [b0,b0,b3,b496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1067 : P := certify 368089 19 11 [b0,b0,b0,b1,b3,b3,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1068 : P := certify 209581 18 2 [b0,b0,b1,b2,b3,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1069 : P := certify 6287431 23 3 [b0,b1,b2,b1068] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1070 : P := certify 10451851 24 2 [b0,b1,b2,b2,b16,b186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1071 : P := certify 6037 13 5 [b0,b0,b1,b548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1072 : P := certify 15358129 24 7 [b0,b0,b0,b0,b1,b15,b1071] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1073 : P := certify 3041 12 3 [b0,b0,b0,b0,b0,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1074 : P := certify 60821 16 2 [b0,b0,b2,b1073] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1075 : P := certify 17516449 25 7 [b0,b0,b0,b0,b0,b1,b1,b1074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1076 : P := certify 20394401 25 3 [b0,b0,b0,b0,b0,b2,b2,b5,b11,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1077 : P := certify 21260881 25 21 [b0,b0,b0,b0,b1,b1,b1,b1,b2,b6,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1078 : P := certify 586477649 30 3 [b0,b0,b0,b0,b15,b30,b549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1079 : P := certify 1531 11 2 [b0,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1080 : P := certify 513367 19 5 [b0,b1,b3,b6,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1081 : P := certify 356828054159 39 11 [b0,b287,b1079,b1080] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1082 : P := certify 67254877 27 2 [b0,b0,b1,b1,b5,b28,b952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1083 : P := certify 28059810762433 45 5 [b0,b0,b0,b0,b0,b0,b1,b12,b15,b1082] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1084 : P := certify 1801439824104653 51 3 [b0,b0,b10,b15,b207,b40,b400,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1085 : P := certify 324151 19 3 [b0,b1,b2,b2,b419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1086 : P := certify 22690571 25 6 [b0,b2,b3,b1085] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1087 : P := certify 144542918285300809 58 11 [b0,b0,b0,b1,b1,b1,b3,b5,b7,b11,b495,b1086] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1088 : P := certify 2141 12 2 [b0,b0,b2,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1089 : P := certify 2717661223 32 3 [b0,b1,b1,b22,b381,b1088] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1090 : P := certify 190236285611 38 6 [b0,b2,b3,b1089] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1091 : P := certify 169313 18 3 [b0,b0,b0,b0,b0,b4,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1092 : P := certify 1172661839 31 13 [b0,b403,b1091] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1093 : P := certify 948399643585963 50 2 [b0,b1,b1,b1,b6,b951,b1092] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1094 : P := certify 360840050941179722996956787 89 2 [b0,b1090,b1093] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1095 : P := certify 1471 11 6 [b0,b1,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1096 : P := certify 1753 11 7 [b0,b0,b0,b1,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1097 : P := certify 3181 12 7 [b0,b0,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1098 : P := certify 7487 13 5 [b0,b7,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1099 : P := certify 11243 14 5 [b0,b3,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1100 : P := certify 13421 14 10 [b0,b0,b2,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1101 : P := certify 16381 14 2 [b0,b0,b1,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1102 : P := certify 20149 15 2 [b0,b0,b1,b8,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1103 : P := certify 36809 16 3 [b0,b0,b0,b13,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1104 : P := certify 50047 16 6 [b0,b1,b7,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1105 : P := certify 1481 11 3 [b0,b0,b0,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1106 : P := certify 355441 19 19 [b0,b0,b0,b0,b1,b2,b1105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1107 : P := certify 724153 20 5 [b0,b0,b0,b1,b4,b5,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1108 : P := certify 1535813 21 2 [b0,b0,b64,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1109 : P := certify 1824841 21 13 [b0,b0,b0,b1,b1,b2,b11,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1110 : P := certify 10630441 24 7 [b0,b0,b0,b1,b1,b1,b1,b2,b6,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1111 : P := certify 212601841 28 34 [b0,b0,b0,b0,b1,b2,b4,b4,b485] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1112 : P := certify 2137 12 10 [b0,b0,b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1113 : P := certify 26759 15 13 [b0,b6,b1049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1114 : P := certify 1486783559 31 7 [b0,b5,b1112,b1113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1115 : P := certify 6156182033 33 3 [b0,b0,b0,b0,b3,b3,b4,b5,b13,b520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1116 : P := certify 8311 14 3 [b0,b1,b2,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1117 : P := certify 36452047 26 3 [b0,b1,b6,b13,b1116] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1118 : P := certify 10425285443 34 5 [b0,b4,b5,b1117] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1119 : P := certify 197441 18 6 [b0,b0,b0,b0,b0,b0,b2,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1120 : P := certify 15768033143 34 5 [b0,b94,b300,b1119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1121 : P := certify 20482337 25 3 [b0,b0,b0,b0,b0,b3,b17,b263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1122 : P := certify 532540763 29 2 [b0,b5,b1121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1123 : P := certify 15976222891 34 2 [b0,b1,b2,b1122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1124 : P := certify 46649 16 15 [b0,b0,b0,b3,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1125 : P := certify 269461 19 2 [b0,b0,b1,b1,b1,b2,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1126 : P := certify 100560689513 37 3 [b0,b0,b0,b1124,b1125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1127 : P := certify 5381 13 3 [b0,b0,b2,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1128 : P := certify 107621 17 2 [b0,b0,b2,b1127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1129 : P := certify 860969 20 3 [b0,b0,b0,b1128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1130 : P := certify 158822951431 38 11 [b0,b1,b2,b4,b5,b13,b1129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1131 : P := certify 12239 14 13 [b0,b9,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1132 : P := certify 17657 15 3 [b0,b0,b0,b505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1133 : P := certify 1275445943747 41 2 [b0,b5,b287,b1131,b1132] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1134 : P := certify 253501 18 2 [b0,b0,b1,b2,b2,b2,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1135 : P := certify 5577023 23 5 [b0,b4,b1134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1136 : P := certify 479623979 29 2 [b0,b13,b1135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1137 : P := certify 15500487753323 44 5 [b0,b4,b5,b26,b1136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1138 : P := certify 8985721 24 19 [b0,b0,b0,b1,b2,b24,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1139 : P := certify 209130255980021 48 3 [b0,b0,b2,b829,b316,b1138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1140 : P := certify 9586981 24 7 [b0,b0,b1,b1,b2,b5,b6,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1141 : P := certify 300239970684109 49 10 [b0,b0,b1,b3,b3,b5,b6,b33,b1140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1142 : P := certify 24379 15 2 [b0,b1,b6,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1143 : P := certify 9613 14 2 [b0,b0,b1,b1,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1144 : P := certify 38453 16 2 [b0,b0,b1143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1145 : P := certify 76907 17 2 [b0,b1144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1146 : P := certify 22149217 25 10 [b0,b0,b0,b0,b0,b1,b1,b1145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1147 : P := certify 9460375336977361 54 14 [b0,b0,b0,b0,b1,b2,b94,b1142,b1146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1148 : P := certify 1549 11 2 [b0,b0,b1,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1149 : P := certify 821 10 2 [b0,b0,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1150 : P := certify 55829 16 2 [b0,b0,b6,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1151 : P := certify 15894170606833 44 11 [b0,b0,b0,b0,b1,b3,b300,b1148,b1150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1152 : P := certify 5782172113400990737 63 5 [b0,b0,b0,b0,b1,b4,b5,b15,b1151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1153 : P := certify 1987 11 2 [b0,b1,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1154 : P := certify 2237 12 2 [b0,b0,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1155 : P := certify 3217 12 5 [b0,b0,b0,b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1156 : P := certify 4603 13 2 [b0,b1,b5,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1157 : P := certify 4951 13 6 [b0,b1,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1158 : P := certify 7541 13 2 [b0,b0,b2,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1159 : P := certify 7727 13 5 [b0,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1160 : P := certify 12101 14 3 [b0,b0,b2,b2,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1161 : P := certify 17099 15 2 [b0,b90,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1162 : P := certify 6373 13 2 [b0,b0,b1,b1,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1163 : P := certify 38239 16 13 [b0,b1,b1162] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1164 : P := certify 43151 16 11 [b0,b2,b2,b559] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1165 : P := certify 3733 12 2 [b0,b0,b1,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1166 : P := certify 44797 16 2 [b0,b0,b1,b1165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1167 : P := certify 1733 11 2 [b0,b0,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1168 : P := certify 103981 17 6 [b0,b0,b1,b2,b1167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1169 : P := certify 11317 14 2 [b0,b0,b1,b8,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1170 : P := certify 113171 17 6 [b0,b2,b1169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1171 : P := certify 169831 18 7 [b0,b1,b1,b1,b2,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1172 : P := certify 460079 19 7 [b0,b495,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1173 : P := certify 790513 20 7 [b0,b0,b0,b0,b1,b13,b556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1174 : P := certify 12541 14 14 [b0,b0,b1,b2,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1175 : P := certify 1856069 21 2 [b0,b0,b11,b1174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1176 : P := certify 2151007 22 3 [b0,b1,b4,b5,b8,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1177 : P := certify 4571251 23 2 [b0,b1,b2,b2,b2,b2,b8,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1178 : P := certify 6991 13 6 [b0,b1,b2,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1179 : P := certify 10318717 24 2 [b0,b0,b1,b1,b12,b1178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1180 : P := certify 3109 12 6 [b0,b0,b1,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1181 : P := certify 88009573 27 17 [b0,b0,b1,b3,b555,b1180] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1182 : P := certify 4124929 22 23 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b12,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1183 : P := certify 288745031 29 7 [b0,b2,b3,b1182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1184 : P := certify 15731 14 2 [b0,b2,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1185 : P := certify 297315901 29 2 [b0,b0,b1,b1,b1,b2,b2,b3,b1184] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1186 : P := certify 657001381 30 10 [b0,b0,b1,b2,b3,b6,b7,b9,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1187 : P := certify 453823 19 5 [b0,b1,b13,b561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1188 : P := certify 1221691517 31 2 [b0,b0,b144,b1187] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1189 : P := certify 7068569257 33 5 [b0,b0,b0,b1,b1,b3,b22,b31,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1190 : P := certify 217823 18 5 [b0,b4,b337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1191 : P := certify 435647 19 5 [b0,b1190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1192 : P := certify 2613883 22 5 [b0,b1,b1191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1193 : P := certify 39940132241 36 3 [b0,b0,b0,b0,b2,b31,b1192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1194 : P := certify 5521 13 11 [b0,b0,b0,b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1195 : P := certify 120077 17 2 [b0,b0,b4,b641] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1196 : P := certify 632449641619 40 10 [b0,b1,b1,b15,b1194,b1195] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1197 : P := certify 83537 17 3 [b0,b0,b0,b0,b8,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1198 : P := certify 7518331 23 2 [b0,b1,b1,b2,b1197] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1199 : P := certify 51560713999 36 3 [b0,b1,b1,b1,b27,b1198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1200 : P := certify 2681157127949 42 2 [b0,b0,b5,b1199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1201 : P := certify 43499 16 2 [b0,b3,b5,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1202 : P := certify 782983 20 6 [b0,b1,b1,b1201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1203 : P := certify 31280679788951 45 13 [b0,b2,b2,b34,b1180,b1202] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1204 : P := certify 7297 13 5 [b0,b0,b0,b0,b0,b0,b0,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1205 : P := certify 332584516519201 49 13 [b0,b0,b0,b0,b0,b1,b1,b2,b2,b4,b8,b28,b31,b1204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1206 : P := certify 50544702849929377 56 5 [b0,b0,b0,b0,b0,b1,b4,b6,b17,b485,b519] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1207 : P := certify 1871 11 14 [b0,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1208 : P := certify 22453 15 5 [b0,b0,b1,b1207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1209 : P := certify 1032839 20 11 [b0,b8,b1208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1210 : P := certify 2973161 22 15 [b0,b0,b0,b2,b190,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1211 : P := certify 594632201 30 3 [b0,b0,b0,b2,b2,b1210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1212 : P := certify 87274497124602996457 67 5 [b0,b0,b0,b1,b10,b31,b1209,b1211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1213 : P := certify 4297 13 5 [b0,b0,b0,b1,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1214 : P := certify 2664097031 32 7 [b0,b2,b3,b6,b590,b1213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1215 : P := certify 10453 14 5 [b0,b0,b1,b5,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1216 : P := certify 17163827 25 2 [b0,b1149,b1215] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1217 : P := certify 374857981681 39 11 [b0,b0,b0,b0,b1,b2,b3,b5,b1216] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1218 : P := certify 3754733257489862401973357979128773 112 5 [b0,b0,b1,b4,b4,b17,b19,b300,b183,b1214,b1217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1219 : P := certify 1489 11 14 [b0,b0,b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1220 : P := certify 3889 12 11 [b0,b0,b0,b0,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1221 : P := certify 4591 13 11 [b0,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1222 : P := certify 4909 13 6 [b0,b0,b1,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1223 : P := certify 8209 14 7 [b0,b0,b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1224 : P := certify 9431 14 7 [b0,b2,b8,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1225 : P := certify 25117 15 5 [b0,b0,b1,b3,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1226 : P := certify 29191 15 7 [b0,b1,b2,b3,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1227 : P := certify 51991 16 7 [b0,b1,b2,b1167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1228 : P := certify 67219 17 11 [b0,b1,b6,b432] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1229 : P := certify 1231 11 3 [b0,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1230 : P := certify 86171 17 7 [b0,b2,b3,b1229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1231 : P := certify 106681 17 23 [b0,b0,b0,b1,b2,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1232 : P := certify 122921 17 3 [b0,b0,b0,b2,b3,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1233 : P := certify 152041 18 11 [b0,b0,b0,b1,b2,b3,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1234 : P := certify 20407 15 5 [b0,b1,b7,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1235 : P := certify 81629 17 2 [b0,b0,b1234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1236 : P := certify 163259 18 2 [b0,b1235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1237 : P := certify 35053 16 2 [b0,b0,b1,b8,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1238 : P := certify 210319 18 3 [b0,b1,b1237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1239 : P := certify 390001 19 7 [b0,b0,b0,b0,b1,b2,b2,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1240 : P := certify 664441 20 23 [b0,b0,b0,b1,b2,b3,b3,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1241 : P := certify 830279 20 7 [b0,b28,b60] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1242 : P := certify 1190701 21 11 [b0,b0,b1,b1,b1,b1,b1,b2,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1243 : P := certify 1564921 21 13 [b0,b0,b0,b1,b1,b1,b1,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1244 : P := certify 4219 13 2 [b0,b1,b7,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1245 : P := certify 3687407 22 5 [b0,b7,b8,b1244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1246 : P := certify 3469 12 2 [b0,b0,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1247 : P := certify 1845509 21 2 [b0,b0,b3,b7,b1246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1248 : P := certify 3691019 22 2 [b0,b1247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1249 : P := certify 9059 14 2 [b0,b3,b285] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1250 : P := certify 108709 17 6 [b0,b0,b1,b1249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1251 : P := certify 3696107 22 2 [b0,b6,b1250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1252 : P := certify 9619 14 2 [b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1253 : P := certify 807997 20 2 [b0,b0,b1,b3,b1252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1254 : P := certify 22623917 25 2 [b0,b0,b3,b1253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1255 : P := certify 16481 15 6 [b0,b0,b0,b0,b0,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1256 : P := certify 34313443 26 2 [b0,b1,b79,b1255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1257 : P := certify 19919 15 7 [b0,b8,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1258 : P := certify 956113 20 5 [b0,b0,b0,b0,b1,b1257] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1259 : P := certify 43981199 26 11 [b0,b8,b1258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1260 : P := certify 261241 18 11 [b0,b0,b0,b1,b2,b3,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1261 : P := certify 397608803 29 2 [b0,b686,b1260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1262 : P := certify 795217607 30 5 [b0,b1261] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1263 : P := certify 4549 13 6 [b0,b0,b1,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1264 : P := certify 279599737 29 5 [b0,b0,b0,b1,b5,b64,b1263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1265 : P := certify 239337374873 38 3 [b0,b0,b0,b164,b1264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1266 : P := certify 51631 16 15 [b0,b1,b2,b560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1267 : P := certify 12557612956332313 54 10 [b0,b0,b0,b1,b1,b1,b1,b1,b4,b15,b18,b62,b1266] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1268 : P := certify 43637248562301498229 66 2 [b0,b0,b1,b10,b31,b1209,b1211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1269 : P := certify 1789 11 6 [b0,b0,b1,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1270 : P := certify 3347 12 2 [b0,b3,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1271 : P := certify 4217 13 3 [b0,b0,b0,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1272 : P := certify 6829 13 2 [b0,b0,b1,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1273 : P := certify 6911 13 7 [b0,b2,b397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1274 : P := certify 13537 14 7 [b0,b0,b0,b0,b0,b1,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1275 : P := certify 27127 15 3 [b0,b1,b1,b4,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1276 : P := certify 51853 16 11 [b0,b0,b1,b9,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1277 : P := certify 86143 17 3 [b0,b1,b3,b3,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1278 : P := certify 2789 12 2 [b0,b0,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1279 : P := certify 133873 18 7 [b0,b0,b0,b0,b1,b1278] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1280 : P := certify 264031 19 12 [b0,b1,b2,b5,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1281 : P := certify 332221 19 6 [b0,b0,b1,b2,b3,b3,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1282 : P := certify 595351 20 7 [b0,b1,b1,b1,b1,b1,b2,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1283 : P := certify 782461 20 6 [b0,b0,b1,b1,b1,b1,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1284 : P := certify 69371 17 2 [b0,b2,b3,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1285 : P := certify 1803647 21 5 [b0,b5,b1284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1286 : P := certify 13171 14 11 [b0,b1,b2,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1287 : P := certify 21020917 25 2 [b0,b0,b1,b3,b7,b1286] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1288 : P := certify 2503 12 3 [b0,b1,b1,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1289 : P := certify 7418893 23 5 [b0,b0,b1,b5,b7,b1288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1290 : P := certify 1379914099 31 2 [b0,b1,b10,b1289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1291 : P := certify 104347 17 11 [b0,b1,b1,b4,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1292 : P := certify 3068427883 32 2 [b0,b1,b5,b5,b9,b1291] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1293 : P := certify 274517 19 2 [b0,b0,b4,b6,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1294 : P := certify 11898664849 34 13 [b0,b0,b0,b0,b1,b1,b3,b13,b1293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1295 : P := certify 905243393 30 3 [b0,b0,b0,b0,b0,b0,b0,b0,b15,b29,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1296 : P := certify 4656572013593 43 3 [b0,b0,b0,b366,b1295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1297 : P := certify 7812551 23 13 [b0,b2,b2,b11,b12,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1298 : P := certify 1218757957 31 5 [b0,b0,b1,b5,b1297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1299 : P := certify 26986333437777017 55 3 [b0,b0,b0,b21,b29,b287,b1298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1300 : P := certify 2417 12 3 [b0,b0,b0,b0,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1301 : P := certify 51339727 26 3 [b0,b1,b1,b8,b439,b495] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1302 : P := certify 1232153449 31 11 [b0,b0,b0,b1,b1301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1303 : P := certify 89343446586991 47 7 [b0,b1,b2,b1300,b1302] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1304 : P := certify 7307 13 2 [b0,b5,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1305 : P := certify 24517 15 5 [b0,b0,b1,b1,b1,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1306 : P := certify 58471012932973 46 2 [b0,b0,b1,b16,b495,b1304,b1305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1307 : P := certify 15427 14 2 [b0,b1,b1,b668] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1308 : P := certify 6451 13 3 [b0,b1,b2,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1309 : P := certify 225299 18 2 [b0,b27,b180] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1310 : P := certify 11627230793 34 3 [b0,b0,b0,b1308,b1309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1311 : P := certify 358746578887223 49 5 [b0,b1307,b1310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1312 : P := certify 629288275613239038714753119371 99 2 [b0,b1,b2,b1306,b1311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1313 : P := certify 79290322727268118878058893040747 106 3 [b0,b1,b1,b3,b1312] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1314 : P := certify 7992177738205979626491506950867720953545660121688631 173 7 [b0,b2,b3,b19,b287,b1303,b1313] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1315 : P := certify 967 10 5 [b0,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1316 : P := certify 1327 11 3 [b0,b1,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1317 : P := certify 1453 11 2 [b0,b0,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1318 : P := certify 2357 12 2 [b0,b0,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1319 : P := certify 3391 12 3 [b0,b1,b2,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1320 : P := certify 1187 11 2 [b0,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1321 : P := certify 9497 14 3 [b0,b0,b0,b1320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1322 : P := certify 14057 14 3 [b0,b0,b0,b3,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1323 : P := certify 15101 14 2 [b0,b0,b2,b2,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1324 : P := certify 23279 15 7 [b0,b24,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1325 : P := certify 36721 16 37 [b0,b0,b0,b0,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1326 : P := certify 48817 16 5 [b0,b0,b0,b0,b1,b1,b1,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1327 : P := certify 65993 17 3 [b0,b0,b0,b94,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1328 : P := certify 74419 17 2 [b0,b1,b20,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1329 : P := certify 222613 18 2 [b0,b0,b1,b5,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1330 : P := certify 260191 18 6 [b0,b1,b1,b2,b3,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1331 : P := certify 391231 19 7 [b0,b1,b1,b1,b1,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1332 : P := certify 1868569 21 11 [b0,b0,b0,b1,b5,b15,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1333 : P := certify 10510459 24 3 [b0,b1,b3,b7,b1286] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1334 : P := certify 584849537 30 3 [b0,b0,b0,b0,b0,b0,b0,b13,b16,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1335 : P := certify 563 10 2 [b0,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1336 : P := certify 636190001 30 3 [b0,b0,b0,b0,b2,b2,b2,b2,b26,b1335] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1337 : P := certify 75821 17 2 [b0,b0,b2,b6,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1338 : P := certify 6823891 23 2 [b0,b1,b1,b2,b1337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1339 : P := certify 2238236249 32 3 [b0,b0,b0,b12,b1338] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1340 : P := certify 230093471521 38 19 [b0,b0,b0,b0,b0,b1,b1,b2,b4,b19,b25,b1003] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1341 : P := certify 43320223 26 3 [b0,b1,b1,b4,b29,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1342 : P := certify 319963167079 39 15 [b0,b1,b1229,b1341] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1343 : P := certify 838631 20 31 [b0,b2,b5,b1308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1344 : P := certify 122440127 27 5 [b0,b94,b1343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1345 : P := certify 1066818132868207 50 5 [b0,b1,b19,b26,b30,b1344] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1346 : P := certify 5861 13 3 [b0,b0,b2,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1347 : P := certify 5569 13 13 [b0,b0,b0,b0,b0,b0,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1348 : P := certify 7027 13 2 [b0,b1,b185] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1349 : P := certify 28109 15 2 [b0,b0,b1348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1350 : P := certify 1252312169 31 3 [b0,b0,b0,b1347,b1349] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1351 : P := certify 92671100507 37 2 [b0,b11,b1350] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1352 : P := certify 491003369344660409 59 3 [b0,b0,b0,b26,b1346,b1351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1353 : P := certify 114161 17 3 [b0,b0,b0,b0,b2,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1354 : P := certify 5741 13 2 [b0,b0,b2,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1355 : P := certify 11483 14 2 [b0,b1354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1356 : P := certify 16880011 25 2 [b0,b1,b2,b3,b3,b1355] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1357 : P := certify 5079304643216687969 63 3 [b0,b0,b0,b0,b0,b3,b3,b12,b12,b1353,b1356] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1358 : P := certify 12757 14 2 [b0,b0,b1,b634] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1359 : P := certify 76543 17 3 [b0,b1,b1358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1360 : P := certify 4782913 23 10 [b0,b0,b0,b0,b0,b0,b1,b9,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1361 : P := certify 2351 12 13 [b0,b2,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1362 : P := certify 4703 13 5 [b0,b1361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1363 : P := certify 376241 19 3 [b0,b0,b0,b0,b2,b1362] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1364 : P := certify 752483 20 2 [b0,b1363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1365 : P := certify 2713 12 5 [b0,b0,b0,b1,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1366 : P := certify 504619 19 11 [b0,b1,b10,b1365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1367 : P := certify 16217 14 3 [b0,b0,b0,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1368 : P := certify 83959464060851 47 2 [b0,b2,b2,b3,b727,b1308,b1367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1369 : P := certify 1447270118344882340357508117327501123533 131 2 [b0,b0,b10,b1359,b1360,b1364,b1366,b1368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1370 : P := certify 3527 12 5 [b0,b12,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1371 : P := certify 6007 13 3 [b0,b1,b3,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1372 : P := certify 6113 13 3 [b0,b0,b0,b0,b0,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1373 : P := certify 6709 13 2 [b0,b0,b1,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1374 : P := certify 7001 13 3 [b0,b0,b0,b2,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1375 : P := certify 15901 14 10 [b0,b0,b1,b2,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1376 : P := certify 16987 15 3 [b0,b1,b7,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1377 : P := certify 63913 16 13 [b0,b0,b0,b1,b1032] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1378 : P := certify 117307 17 5 [b0,b1,b1,b3,b3,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1379 : P := certify 151201 18 17 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1380 : P := certify 385907 19 2 [b0,b207,b1053] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1381 : P := certify 581173 20 2 [b0,b0,b1,b7,b255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1382 : P := certify 1579 11 3 [b0,b1,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1383 : P := certify 596863 20 5 [b0,b1,b1,b1,b3,b1382] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1384 : P := certify 3834091 22 2 [b0,b1,b1,b2,b5,b9,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1385 : P := certify 647489 20 3 [b0,b0,b0,b0,b0,b0,b18,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1386 : P := certify 112663087 27 3 [b0,b1,b9,b1385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1387 : P := certify 8273 14 3 [b0,b0,b0,b0,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1388 : P := certify 16547 15 2 [b0,b1387] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1389 : P := certify 359400841 29 19 [b0,b0,b0,b1,b2,b30,b1388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1390 : P := certify 281651 19 6 [b0,b2,b2,b13,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1391 : P := certify 19707683773 35 5 [b0,b0,b1,b3,b3,b3,b6,b1390] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1392 : P := certify 115046735761 37 21 [b0,b0,b0,b0,b1,b1,b2,b4,b19,b25,b1003] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1393 : P := certify 4363953127297 42 5 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b3,b27,b555,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1394 : P := certify 4432676798593 43 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b3,b3,b13,b555,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1395 : P := certify 148471 18 3 [b0,b1,b2,b3,b3,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1396 : P := certify 4981857697937 43 5 [b0,b0,b0,b0,b3,b3,b27,b555,b1395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1397 : P := certify 55901 16 2 [b0,b0,b2,b2,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1398 : P := certify 9525161900609 44 3 [b0,b0,b0,b0,b0,b0,b134,b859,b1397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1399 : P := certify 1361 11 3 [b0,b0,b0,b0,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1400 : P := certify 734941 20 2 [b0,b0,b1,b1,b1,b2,b1399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1401 : P := certify 30867523 25 2 [b0,b1,b3,b1400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1402 : P := certify 9491 14 2 [b0,b2,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1403 : P := certify 284731 19 10 [b0,b1,b2,b1402] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1404 : P := certify 195894929 28 3 [b0,b0,b0,b0,b13,b1403] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1405 : P := certify 391789859 29 2 [b0,b1404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1406 : P := certify 169310154773889599 58 7 [b0,b3,b1401,b1405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1407 : P := certify 3709 12 2 [b0,b0,b1,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1408 : P := certify 408153197 29 2 [b0,b0,b4,b12,b17,b1407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1409 : P := certify 71018656279 37 3 [b0,b1,b9,b1408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1410 : P := certify 7759 13 3 [b0,b1,b1,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1411 : P := certify 64279 16 29 [b0,b1,b1,b479] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1412 : P := certify 125682671773 37 2 [b0,b0,b1,b1,b3,b1410,b1411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1413 : P := certify 5027306870921 43 3 [b0,b0,b0,b2,b1412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1414 : P := certify 553003755801311 49 11 [b0,b2,b4,b1413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1415 : P := certify 1566544704800698396953093601873 101 5 [b0,b0,b0,b0,b1,b1,b170,b1409,b1414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1416 : P := certify 971 10 6 [b0,b2,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1417 : P := certify 1697 11 3 [b0,b0,b0,b0,b0,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1418 : P := certify 2467 12 2 [b0,b1,b1,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1419 : P := certify 2633 12 3 [b0,b0,b0,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1420 : P := certify 3061 12 6 [b0,b0,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1421 : P := certify 4663 13 3 [b0,b1,b1,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1422 : P := certify 2939 12 2 [b0,b5,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1423 : P := certify 5879 13 11 [b0,b1422] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1424 : P := certify 7951 13 6 [b0,b1,b2,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1425 : P := certify 11447 14 5 [b0,b16,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1426 : P := certify 12343 14 7 [b0,b1,b4,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1427 : P := certify 29327 15 5 [b0,b4,b10,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1428 : P := certify 31817 15 3 [b0,b0,b0,b12,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1429 : P := certify 31957 15 2 [b0,b0,b1,b1032] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1430 : P := certify 2297 12 5 [b0,b0,b0,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1431 : P := certify 32159 15 7 [b0,b3,b1430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1432 : P := certify 38903 16 5 [b0,b15,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1433 : P := certify 99877 17 2 [b0,b0,b1,b3,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1434 : P := certify 102673 17 5 [b0,b0,b0,b0,b1,b1,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1435 : P := certify 441169 19 38 [b0,b0,b0,b0,b1,b3,b5,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1436 : P := certify 486091 19 2 [b0,b1,b1,b2,b4,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1437 : P := certify 1619 11 2 [b0,b240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1438 : P := certify 12953 14 3 [b0,b0,b0,b1437] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1439 : P := certify 958523 20 2 [b0,b11,b1438] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1440 : P := certify 4404047 23 5 [b0,b10,b464,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1441 : P := certify 39449441 26 7 [b0,b0,b0,b0,b0,b2,b20,b702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1442 : P := certify 3593 12 3 [b0,b0,b0,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1443 : P := certify 7187 13 2 [b0,b1442] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1444 : P := certify 41540861 26 2 [b0,b0,b2,b6,b6,b1443] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1445 : P := certify 1642211 21 2 [b0,b2,b22,b848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1446 : P := certify 59119597 26 5 [b0,b0,b1,b1,b1445] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1447 : P := certify 6577 13 5 [b0,b0,b0,b0,b1,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1448 : P := certify 164201383 28 3 [b0,b1,b1,b7,b94,b1447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1449 : P := certify 36871 16 15 [b0,b1,b2,b1053] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1450 : P := certify 466344409 29 7 [b0,b0,b0,b1,b6,b10,b1449] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1451 : P := certify 743 10 5 [b0,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1452 : P := certify 1487 11 5 [b0,b1451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1453 : P := certify 585089891 30 6 [b0,b2,b3,b3,b4,b94,b1452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1454 : P := certify 52379047267 36 2 [b0,b1,b3,b5,b10,b17,b22,b150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1455 : P := certify 9721 14 7 [b0,b0,b0,b1,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1456 : P := certify 105835132229 37 2 [b0,b0,b3,b14,b1387,b1455] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1457 : P := certify 10433 14 3 [b0,b0,b0,b0,b0,b0,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1458 : P := certify 125197 17 2 [b0,b0,b1,b1457] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1459 : P := certify 751183 20 5 [b0,b1,b1458] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1460 : P := certify 6296415907 33 3 [b0,b1,b4,b27,b1459] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1461 : P := certify 100742654513 37 3 [b0,b0,b0,b0,b1460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1462 : P := certify 201485309027 38 2 [b0,b1461] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1463 : P := certify 3359 12 11 [b0,b8,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1464 : P := certify 6719 13 11 [b0,b1463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1465 : P := certify 5370832651 33 7 [b0,b1,b2,b2,b94,b94,b1464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1466 : P := certify 741174905839 40 3 [b0,b1,b8,b1465] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1467 : P := certify 370451 19 7 [b0,b2,b2,b10,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1468 : P := certify 27050332021 35 2 [b0,b0,b1,b2,b620,b1467] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1469 : P := certify 1100876018364883721 60 3 [b0,b0,b0,b2,b6,b22,b557,b1468] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1470 : P := certify 12959 14 7 [b0,b4,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1471 : P := certify 224968241 28 6 [b0,b0,b0,b0,b2,b3,b10,b1470] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1472 : P := certify 3415403 22 2 [b0,b6,b6,b7,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1473 : P := certify 6113571371 33 2 [b0,b2,b224,b1472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1474 : P := certify 13753593975618284111 64 11 [b0,b2,b1471,b1473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1475 : P := certify 13842607235828485645766393 84 3 [b0,b0,b0,b22,b399,b1474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1476 : P := certify 1543 11 5 [b0,b1,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1477 : P := certify 1621 11 2 [b0,b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1478 : P := certify 1993 11 5 [b0,b0,b0,b1,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1479 : P := certify 3299 12 2 [b0,b6,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1480 : P := certify 5303 13 5 [b0,b4,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1481 : P := certify 7589 13 2 [b0,b0,b3,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1482 : P := certify 7949 13 2 [b0,b0,b1153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1483 : P := certify 11411 14 7 [b0,b2,b3,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1484 : P := certify 16921 15 17 [b0,b0,b0,b1,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1485 : P := certify 17011 15 2 [b0,b1,b1,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1486 : P := certify 30103 15 3 [b0,b1,b9,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1487 : P := certify 49939 16 7 [b0,b1,b3,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1488 : P := certify 60761 16 6 [b0,b0,b0,b2,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1489 : P := certify 121523 17 2 [b0,b1488] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1490 : P := certify 590077 20 6 [b0,b0,b1,b1,b11,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1491 : P := certify 3583 12 3 [b0,b1,b1,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1492 : P := certify 1805833 21 5 [b0,b0,b0,b1,b1,b3,b1491] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1493 : P := certify 2212471 22 6 [b0,b1,b1,b2,b5,b10,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1494 : P := certify 6662063 23 5 [b0,b4,b6,b14,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1495 : P := certify 29559799 25 3 [b0,b1,b1,b1445] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1496 : P := certify 1001523179 30 2 [b0,b8,b9,b11,b24,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1497 : P := certify 12791 14 7 [b0,b2,b699] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1498 : P := certify 1009081991 30 11 [b0,b2,b3,b3,b3,b8,b1497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1499 : P := certify 527987 20 2 [b0,b6,b15,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1500 : P := certify 2011630471 31 3 [b0,b1,b2,b27,b1499] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1501 : P := certify 3257 12 3 [b0,b0,b0,b4,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1502 : P := certify 9264686323 34 2 [b0,b1,b27,b1501,b1165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1503 : P := certify 3333697 22 5 [b0,b0,b0,b0,b0,b0,b1,b22,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1504 : P := certify 13094761817 34 3 [b0,b0,b0,b176,b1503] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1505 : P := certify 54361 16 7 [b0,b0,b0,b1,b1,b2,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1506 : P := certify 543611 20 2 [b0,b2,b1505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1507 : P := certify 190726960908677 48 3 [b0,b0,b6,b177,b584,b1506] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1508 : P := certify 14113795107242099 54 2 [b0,b11,b1507] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1509 : P := certify 4447 13 3 [b0,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1510 : P := certify 391337 19 3 [b0,b0,b0,b4,b1509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1511 : P := certify 25654001 25 6 [b0,b0,b0,b0,b2,b2,b2,b23,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1512 : P := certify 625552508473588471 60 3 [b0,b1,b2,b10,b18,b1510,b1511] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1513 : P := certify 4583 13 5 [b0,b9,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1514 : P := certify 209908650307 38 2 [b0,b1,b16,b25,b1320,b1513] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1515 : P := certify 2461243576713869557 62 2 [b0,b0,b1,b1,b3,b3,b6,b6,b8,b1514] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1516 : P := certify 4253 13 2 [b0,b0,b634] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1517 : P := certify 5821 13 6 [b0,b0,b1,b2,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1518 : P := certify 8461 14 6 [b0,b0,b1,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1519 : P := certify 9967 14 3 [b0,b1,b4,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1520 : P := certify 10613 14 2 [b0,b0,b3,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1521 : P := certify 19211 15 6 [b0,b2,b6,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1522 : P := certify 5443 13 2 [b0,b1,b829] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1523 : P := certify 21773 15 2 [b0,b0,b1522] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1524 : P := certify 34511 16 7 [b0,b2,b3,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1525 : P := certify 92251 17 2 [b0,b1,b1,b2,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1526 : P := certify 92737 17 5 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1527 : P := certify 5783 13 7 [b0,b3,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1528 : P := certify 138793 18 5 [b0,b0,b0,b1,b1527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1529 : P := certify 147799 18 3 [b0,b1,b1,b1,b3,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1530 : P := certify 262657 19 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1531 : P := certify 295039 19 3 [b0,b1,b1,b11,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1532 : P := certify 25391 15 7 [b0,b2,b388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1533 : P := certify 507821 19 2 [b0,b0,b2,b1532] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1534 : P := certify 649657 20 5 [b0,b0,b0,b1,b1,b3,b272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1535 : P := certify 956353 20 7 [b0,b0,b0,b0,b0,b0,b1,b6,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1536 : P := certify 1031 11 14 [b0,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1537 : P := certify 2063 12 5 [b0,b1536] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1538 : P := certify 4127 13 5 [b0,b1537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1539 : P := certify 1560007 21 6 [b0,b1,b1,b1,b3,b1538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1540 : P := certify 6551 13 17 [b0,b2,b2,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1541 : P := certify 170327 18 5 [b0,b5,b1540] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1542 : P := certify 2384579 22 2 [b0,b3,b1541] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1543 : P := certify 52747 16 3 [b0,b1,b16,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1544 : P := certify 5063713 23 5 [b0,b0,b0,b0,b0,b1,b1543] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1545 : P := certify 4643 13 5 [b0,b4,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1546 : P := certify 167149 18 2 [b0,b0,b1,b1,b1545] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1547 : P := certify 80900117 27 3 [b0,b0,b4,b4,b1546] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1548 : P := certify 485400703 29 3 [b0,b1,b1547] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1549 : P := certify 26713 15 10 [b0,b0,b0,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1550 : P := certify 267131 19 2 [b0,b2,b1549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1551 : P := certify 1743831169 31 7 [b0,b0,b0,b0,b0,b0,b0,b1,b6,b1550] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1552 : P := certify 5843 13 2 [b0,b8,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1553 : P := certify 312577129 29 11 [b0,b0,b0,b1,b1,b1451,b1552] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1554 : P := certify 9377313871 34 3 [b0,b1,b2,b1553] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1555 : P := certify 1319 11 13 [b0,b432] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1556 : P := certify 63313 16 5 [b0,b0,b0,b0,b1,b1555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1557 : P := certify 22937536978351 45 6 [b0,b1,b2,b2,b8,b78,b108,b1556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1558 : P := certify 3449 12 3 [b0,b0,b0,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1559 : P := certify 47111 16 7 [b0,b2,b3,b144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1560 : P := certify 376889 19 3 [b0,b0,b0,b1559] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1561 : P := certify 1346341 21 2 [b0,b0,b1,b2,b7,b186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1562 : P := certify 751258279 30 7 [b0,b1,b1,b10,b1561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1563 : P := certify 90150993481 37 7 [b0,b0,b0,b1,b2,b1562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1564 : P := certify 207617485544258392970753527 88 5 [b0,b1,b1,b1,b3,b13,b25,b1558,b1560,b1563] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1565 : P := certify 919 10 7 [b0,b1,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1566 : P := certify 3011 12 2 [b0,b2,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1567 : P := certify 3613 12 2 [b0,b0,b1,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1568 : P := certify 8089 13 17 [b0,b0,b0,b1,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1569 : P := certify 23063 15 5 [b0,b5,b180] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1570 : P := certify 23087 15 5 [b0,b3,b6,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1571 : P := certify 68311 17 6 [b0,b1,b1,b1,b2,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1572 : P := certify 37049 16 6 [b0,b0,b0,b4,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1573 : P := certify 74099 17 2 [b0,b1572] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1574 : P := certify 148199 18 7 [b0,b1573] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1575 : P := certify 32441 15 3 [b0,b0,b0,b2,b633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1576 : P := certify 194647 18 3 [b0,b1,b1575] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1577 : P := certify 19751 15 7 [b0,b2,b2,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1578 : P := certify 3792193 22 5 [b0,b0,b0,b0,b0,b0,b1,b1577] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1579 : P := certify 1291 11 2 [b0,b1,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1580 : P := certify 33769 16 11 [b0,b0,b0,b1,b1,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1581 : P := certify 174383117 28 2 [b0,b0,b1579,b1580] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1582 : P := certify 129401 17 3 [b0,b0,b0,b2,b2,b285] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1583 : P := certify 258803 18 2 [b0,b1582] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1584 : P := certify 529510939 29 3 [b0,b1,b4,b10,b1583] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1585 : P := certify 715827883 30 5 [b0,b1,b3,b4,b10,b165,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1586 : P := certify 2147483647 31 7 [b0,b1,b1,b3,b4,b10,b165,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1587 : P := certify 2903110321 32 7 [b0,b0,b0,b0,b1,b2,b4,b7,b10,b329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1588 : P := certify 20261 15 2 [b0,b0,b2,b54] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1589 : P := certify 658812288653553079 60 21 [b0,b1,b1,b4,b10,b90,b165,b244,b520,b1588] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1590 : P := certify 100393 17 5 [b0,b0,b0,b1,b14,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1591 : P := certify 41851 16 15 [b0,b1,b1,b1,b2,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1592 : P := certify 418511 19 7 [b0,b2,b1591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1593 : P := certify 24014161181 35 2 [b0,b0,b2,b7,b165,b1592] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1594 : P := certify 2209302828653 42 2 [b0,b0,b8,b1593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1595 : P := certify 159694947991411652881 68 7 [b0,b0,b0,b0,b1,b1,b2,b1590,b1594] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1596 : P := certify 3943 12 3 [b0,b1,b1,b1,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1597 : P := certify 11777 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1598 : P := certify 14009 14 3 [b0,b0,b0,b6,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1599 : P := certify 14449 14 22 [b0,b0,b0,b0,b1,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1600 : P := certify 19597 15 2 [b0,b0,b1,b8,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1601 : P := certify 7517 13 2 [b0,b0,b787] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1602 : P := certify 195443 18 2 [b0,b5,b1601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1603 : P := certify 2179 12 7 [b0,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1604 : P := certify 3033169 22 7 [b0,b0,b0,b0,b1,b9,b1603] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1605 : P := certify 15923 14 2 [b0,b7,b301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1606 : P := certify 31847 15 5 [b0,b1605] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1607 : P := certify 2767631689 32 29 [b0,b0,b0,b1,b1,b6,b19,b1606] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1608 : P := certify 9463 14 3 [b0,b1,b7,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1609 : P := certify 37853 16 2 [b0,b0,b1608] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1610 : P := certify 75707 17 2 [b0,b1609] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1611 : P := certify 40388473189 36 10 [b0,b0,b1,b1,b3,b9,b94,b1610] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1612 : P := certify 174763 18 17 [b0,b1,b1,b3,b7,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1613 : P := certify 699053 20 2 [b0,b0,b1612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1614 : P := certify 77158673929 37 11 [b0,b0,b0,b1,b1,b1,b3,b94,b1613] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1615 : P := certify 118750098349 37 6 [b0,b0,b1,b1,b3,b94,b23,b1377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1616 : P := certify 29078814248401 45 26 [b0,b0,b0,b0,b1,b2,b2,b3,b6,b187,b508] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1617 : P := certify 3630929 22 6 [b0,b0,b0,b0,b3,b6,b348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1618 : P := certify 350432068432741 49 6 [b0,b0,b1,b2,b3,b8,b22,b24,b1617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1619 : P := certify 22071677 25 2 [b0,b0,b4,b18,b1098] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1620 : P := certify 5091715167131 43 2 [b0,b2,b6,b8,b16,b1619] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1621 : P := certify 560088668384411 49 2 [b0,b2,b4,b1620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1622 : P := certify 685819 20 3 [b0,b1,b1,b3,b1522] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1623 : P := certify 55903 16 11 [b0,b1,b3,b4,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1624 : P := certify 14567874577 34 10 [b0,b0,b0,b0,b1,b17,b21,b1623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1625 : P := certify 87407247463 37 5 [b0,b1,b1624] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1626 : P := certify 2158039837721779093 61 2 [b0,b0,b1,b1,b1622,b1625] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1627 : P := certify 5659 13 2 [b0,b1,b8,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1628 : P := certify 8467 14 2 [b0,b1,b6,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1629 : P := certify 10529 14 3 [b0,b0,b0,b0,b0,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1630 : P := certify 21143 15 10 [b0,b4,b10,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1631 : P := certify 21577 15 5 [b0,b0,b0,b1,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1632 : P := certify 22159 15 6 [b0,b1,b1,b1229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1633 : P := certify 22817 15 3 [b0,b0,b0,b0,b0,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1634 : P := certify 43331 16 2 [b0,b2,b3,b697] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1635 : P := certify 18191 15 29 [b0,b2,b6,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1636 : P := certify 36383 16 5 [b0,b1635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1637 : P := certify 72767 17 5 [b0,b1636] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1638 : P := certify 1908451 21 2 [b0,b1,b1,b2,b2,b825] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1639 : P := certify 1657 11 11 [b0,b0,b0,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1640 : P := certify 7297429 23 2 [b0,b0,b1,b297,b1639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1641 : P := certify 29189717 25 2 [b0,b0,b1640] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1642 : P := certify 9473 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1643 : P := certify 276763169 29 6 [b0,b0,b0,b0,b0,b4,b90,b1642] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1644 : P := certify 3323 12 2 [b0,b4,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1645 : P := certify 46747 16 2 [b0,b1,b1,b3,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1646 : P := certify 310680563 29 2 [b0,b1644,b1645] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1647 : P := certify 30187 15 5 [b0,b1,b1,b1,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1648 : P := certify 619256119 30 3 [b0,b1,b5,b168,b1647] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1649 : P := certify 3937230404603 42 5 [b0,b4,b6,b6,b1648] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1650 : P := certify 289897 19 10 [b0,b0,b0,b1,b14,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1651 : P := certify 50442079 26 6 [b0,b1,b9,b1650] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1652 : P := certify 46674055698701 46 2 [b0,b0,b2,b2,b7,b39,b1651] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1653 : P := certify 6761 13 3 [b0,b0,b0,b2,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1654 : P := certify 13523 14 2 [b0,b1653] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1655 : P := certify 18451 15 3 [b0,b1,b1,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1656 : P := certify 47290174819691 46 6 [b0,b2,b4,b52,b1654,b1655] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1657 : P := certify 2328563701 32 2 [b0,b0,b1,b1,b1,b1,b2,b2,b8,b9,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1658 : P := certify 535006138814359 49 3 [b0,b1,b74,b34,b1657] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1659 : P := certify 1193 11 3 [b0,b0,b0,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1660 : P := certify 281549 19 2 [b0,b0,b16,b1659] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1661 : P := certify 563099 20 2 [b0,b1660] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1662 : P := certify 11923 14 5 [b0,b1,b1153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1663 : P := certify 9545601493 34 5 [b0,b0,b1,b1,b1,b1,b3,b471,b1662] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1664 : P := certify 3999088279399464409 62 17 [b0,b0,b0,b1,b10,b1661,b1663] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1665 : P := certify 1050151 21 7 [b0,b1,b2,b2,b1374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1666 : P := certify 9931 14 10 [b0,b1,b2,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1667 : P := certify 119173 17 2 [b0,b0,b1,b1666] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1668 : P := certify 1155685395246619182673033 80 5 [b0,b0,b0,b1,b1,b7,b7,b14,b18,b34,b394,b1665,b1667] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1669 : P := certify 3433 12 5 [b0,b0,b0,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1670 : P := certify 6247 13 5 [b0,b1,b1,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1671 : P := certify 251257 18 7 [b0,b0,b0,b1,b7,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1672 : P := certify 137737 18 5 [b0,b0,b0,b1,b1,b1037] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1673 : P := certify 171895777 28 5 [b0,b0,b0,b0,b0,b1,b5,b1672] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1674 : P := certify 764248624543 40 3 [b0,b1,b1,b5,b7,b1673] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1675 : P := certify 202251981553113810728084071 88 3 [b0,b1,b2,b4,b10,b74,b397,b1671,b1674] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1676 : P := certify 374550598501810936581776630096313181393 129 5 [b0,b0,b0,b0,b1,b3,b34,b1669,b1670,b1675] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1677 : P := certify 3761 12 3 [b0,b0,b0,b0,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1678 : P := certify 1901 11 2 [b0,b0,b2,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1679 : P := certify 3803 12 2 [b0,b1678] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1680 : P := certify 3917 12 2 [b0,b0,b4,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1681 : P := certify 5107 13 2 [b0,b1,b8,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1682 : P := certify 5281 13 7 [b0,b0,b0,b0,b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1683 : P := certify 10789 14 2 [b0,b0,b1,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1684 : P := certify 11471 14 11 [b0,b2,b10,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1685 : P := certify 66851 17 2 [b0,b2,b2,b3,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1686 : P := certify 9225439 24 3 [b0,b1,b8,b1685] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1687 : P := certify 13264529 24 3 [b0,b0,b0,b0,b10,b14,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1688 : P := certify 14791487 24 5 [b0,b20,b224,b150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1689 : P := certify 88079 17 31 [b0,b14,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1690 : P := certify 111155699 27 2 [b0,b42,b1689] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1691 : P := certify 44896351 26 3 [b0,b1,b2,b2,b9,b413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1692 : P := certify 538756213 30 2 [b0,b0,b1,b1691] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1693 : P := certify 13381 14 10 [b0,b0,b1,b2,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1694 : P := certify 3586109 22 2 [b0,b0,b18,b1693] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1695 : P := certify 968249431 30 6 [b0,b1,b1,b1,b2,b1694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1696 : P := certify 46889 16 3 [b0,b0,b0,b1346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1697 : P := certify 7484047069 33 10 [b0,b0,b1,b14,b358,b1696] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1698 : P := certify 38220251 26 2 [b0,b2,b2,b2,b6,b6,b8,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1699 : P := certify 26677735199 35 11 [b0,b392,b1698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1700 : P := certify 15271 14 11 [b0,b1,b2,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1701 : P := certify 165768537521 38 3 [b0,b0,b0,b0,b2,b14,b477,b1700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1702 : P := certify 2693 12 2 [b0,b0,b144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1703 : P := certify 5387 13 2 [b0,b1702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1704 : P := certify 3967 12 6 [b0,b1,b558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1705 : P := certify 587117 20 2 [b0,b0,b11,b1704] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1706 : P := certify 562978271663 40 5 [b0,b21,b1703,b1705] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1707 : P := certify 7907 13 2 [b0,b16,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1708 : P := certify 225159733 28 2 [b0,b0,b1,b1,b3,b26,b1707] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1709 : P := certify 1030330938209 40 3 [b0,b0,b0,b0,b0,b4,b5,b1708] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1710 : P := certify 165533 18 2 [b0,b0,b9,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1711 : P := certify 13375153470359 44 7 [b0,b11,b13,b18,b277,b1710] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1712 : P := certify 140737471578113 47 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b14,b846] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1713 : P := certify 57571 16 13 [b0,b1,b2,b7,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1714 : P := certify 2417983 22 3 [b0,b1,b3,b1713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1715 : P := certify 908509216842737 50 3 [b0,b0,b0,b0,b6,b829,b687,b1714] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1716 : P := certify 97919 17 23 [b0,b78,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1717 : P := certify 143573 18 2 [b0,b0,b4,b5,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1718 : P := certify 861439 20 3 [b0,b1,b1717] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1719 : P := certify 44794829 26 2 [b0,b0,b5,b1718] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1720 : P := certify 3225227689 32 13 [b0,b0,b0,b1,b1,b1719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1721 : P := certify 54237557468498741 56 2 [b0,b0,b2,b3,b26,b634,b1720] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1722 : P := certify 17583307213560107782419353117 94 3 [b0,b0,b3,b8,b15,b22,b1716,b1721] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1723 : P := certify 6481 13 7 [b0,b0,b0,b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1724 : P := certify 8009 13 3 [b0,b0,b0,b3,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1725 : P := certify 8237 14 2 [b0,b0,b9,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1726 : P := certify 7151 13 7 [b0,b2,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1727 : P := certify 14303 14 5 [b0,b1726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1728 : P := certify 17389 15 2 [b0,b0,b1,b1,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1729 : P := certify 18797 15 3 [b0,b0,b11,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1730 : P := certify 19501 15 2 [b0,b0,b1,b2,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1731 : P := certify 19609 15 13 [b0,b0,b0,b1,b7,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1732 : P := certify 142097 18 3 [b0,b0,b0,b0,b90,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1733 : P := certify 2803 12 2 [b0,b1,b175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1734 : P := certify 213029 18 2 [b0,b0,b7,b1733] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1735 : P := certify 442151 19 13 [b0,b2,b2,b11,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1736 : P := certify 530713 20 5 [b0,b0,b0,b1,b1,b1,b1,b1,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1737 : P := certify 9521 14 3 [b0,b0,b0,b0,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1738 : P := certify 533177 20 3 [b0,b0,b0,b3,b1737] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1739 : P := certify 3705241 22 19 [b0,b0,b0,b1,b2,b3,b4,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1740 : P := certify 3981071 22 17 [b0,b2,b7,b8,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1741 : P := certify 112859 17 2 [b0,b94,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1742 : P := certify 12865927 24 5 [b0,b1,b7,b1741] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1743 : P := certify 28792661 25 2 [b0,b0,b2,b5,b11,b12,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1744 : P := certify 96577891 27 7 [b0,b1,b2,b977,b640] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1745 : P := certify 16033 14 5 [b0,b0,b0,b0,b0,b1,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1746 : P := certify 96199 17 3 [b0,b1,b1745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1747 : P := certify 156996769 28 7 [b0,b0,b0,b0,b0,b1,b6,b1746] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1748 : P := certify 171889 18 37 [b0,b0,b0,b0,b1,b1061] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1749 : P := certify 748404707 30 2 [b0,b3,b328,b1748] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1750 : P := certify 3909571331 32 6 [b0,b2,b3,b3,b11,b134,b1315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1751 : P := certify 134789 18 2 [b0,b0,b10,b290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1752 : P := certify 269579 19 2 [b0,b1751] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1753 : P := certify 4906337801 33 3 [b0,b0,b0,b2,b2,b3,b5,b1752] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1754 : P := certify 1709 11 3 [b0,b0,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1755 : P := certify 587897 20 3 [b0,b0,b0,b13,b1754] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1756 : P := certify 15285323 24 2 [b0,b5,b1755] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1757 : P := certify 168749965921 38 17 [b0,b0,b0,b0,b0,b1,b2,b8,b1756] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1758 : P := certify 282429005041 39 23 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b2,b3,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1759 : P := certify 1127809 21 17 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b4,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1760 : P := certify 9468940004449 44 22 [b0,b0,b0,b0,b0,b1,b7,b1156,b1759] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1761 : P := certify 1005331 20 12 [b0,b1,b2,b8,b10,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1762 : P := certify 213543662629639 48 3 [b0,b1,b4,b7,b26,b263,b1761] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1763 : P := certify 1373 11 2 [b0,b0,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1764 : P := certify 2153 12 3 [b0,b0,b0,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1765 : P := certify 5009 13 3 [b0,b0,b0,b0,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1766 : P := certify 10133 14 2 [b0,b0,b6,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1767 : P := certify 12451 14 3 [b0,b1,b2,b2,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1768 : P := certify 15797 14 2 [b0,b0,b4,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1769 : P := certify 82939 17 2 [b0,b1,b8,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1770 : P := certify 86269 17 6 [b0,b0,b1,b3,b5,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1771 : P := certify 7057 13 5 [b0,b0,b0,b0,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1772 : P := certify 282281 19 3 [b0,b0,b0,b2,b1771] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1773 : P := certify 340063 19 5 [b0,b1,b7,b7,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1774 : P := certify 1250413 21 2 [b0,b0,b1,b20,b1555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1775 : P := certify 6701 13 2 [b0,b0,b2,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1776 : P := certify 1608241 21 7 [b0,b0,b0,b0,b1,b2,b1775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1777 : P := certify 1636909 21 14 [b0,b0,b1,b3,b5,b263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1778 : P := certify 1806113 21 3 [b0,b0,b0,b0,b0,b3,b4,b177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1779 : P := certify 1852621 21 17 [b0,b0,b1,b2,b3,b4,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1780 : P := certify 2242811 22 2 [b0,b2,b6,b20,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1781 : P := certify 51457561 26 34 [b0,b0,b0,b1,b2,b3,b4,b1347] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1782 : P := certify 106123 17 2 [b0,b1,b8,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1783 : P := certify 325797611 29 2 [b0,b2,b36,b1782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1784 : P := certify 16067 14 2 [b0,b9,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1785 : P := certify 1068037759 30 21 [b0,b1,b1,b1,b1229,b1784] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1786 : P := certify 2197855729 32 7 [b0,b0,b0,b0,b1,b1,b1,b15,b16,b401] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1787 : P := certify 18211 15 7 [b0,b1,b2,b108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1788 : P := certify 7151459701 33 10 [b0,b0,b1,b2,b2,b3,b4,b6,b1787] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1789 : P := certify 83151337 27 5 [b0,b0,b0,b1,b13,b64,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1790 : P := certify 76831835389 37 22 [b0,b0,b1,b3,b4,b1789] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1791 : P := certify 2141993519227 41 2 [b0,b1,b1,b4,b6,b19,b23,b423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1792 : P := certify 5623 13 5 [b0,b1,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1793 : P := certify 562301 20 2 [b0,b0,b2,b2,b1792] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1794 : P := certify 1124603 21 2 [b0,b1793] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1795 : P := certify 344913929 29 3 [b0,b0,b0,b207,b328,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1796 : P := certify 170047 18 5 [b0,b1,b1,b1,b14,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1797 : P := certify 17467 15 3 [b0,b1,b12,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1798 : P := certify 72271 17 3 [b0,b1,b1,b2,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1799 : P := certify 433627 19 2 [b0,b1,b1798] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1800 : P := certify 181779907417 38 5 [b0,b0,b0,b1,b1797,b1799] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1801 : P := certify 530070210027973 49 2 [b0,b0,b1,b1,b1,b1,b1,b1,b1800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1802 : P := certify 579760212797759093469793 79 13 [b0,b0,b0,b0,b0,b1,b18,b1796,b1801] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1803 : P := certify 2319040851191036373879173 81 2 [b0,b0,b1802] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1804 : P := certify 6298548479472084368363113913742052319337703 143 3 [b0,b1,b1,b172,b1794,b1795,b1803] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1805 : P := certify 2365454398418399772605086209214363458552839866247069233 181 23 [b0,b0,b0,b0,b1,b5,b5,b6,b11,b21,b209,b1804] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1806 : P := certify 4987 13 2 [b0,b1,b1,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1807 : P := certify 8627 14 2 [b0,b7,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1808 : P := certify 9719 14 17 [b0,b13,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1809 : P := certify 10627 14 5 [b0,b1,b3,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1810 : P := certify 12739 14 2 [b0,b1,b4,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1811 : P := certify 17707 15 3 [b0,b1,b5,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1812 : P := certify 29881 15 7 [b0,b0,b0,b1,b1,b2,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1813 : P := certify 42589 16 2 [b0,b0,b1,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1814 : P := certify 65353 16 5 [b0,b0,b0,b1,b3,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1815 : P := certify 107671 17 6 [b0,b1,b2,b11,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1816 : P := certify 2099863 22 3 [b0,b1,b1,b13,b1365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1817 : P := certify 1667 11 2 [b0,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1818 : P := certify 2450491 22 2 [b0,b1,b2,b3,b3,b1817] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1819 : P := certify 32869 16 6 [b0,b0,b1,b1,b4,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1820 : P := certify 3878543 22 5 [b0,b16,b1819] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1821 : P := certify 2825759 22 31 [b0,b5,b464,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1822 : P := certify 5651519 23 11 [b0,b1821] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1823 : P := certify 13097927 24 5 [b0,b11,b168,b144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1824 : P := certify 31397939 25 2 [b0,b4,b5,b328,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1825 : P := certify 56737873 26 5 [b0,b0,b0,b0,b1,b1,b8,b11,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1826 : P := certify 61643 16 2 [b0,b3,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1827 : P := certify 404378081 29 3 [b0,b0,b0,b0,b0,b2,b12,b1826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1828 : P := certify 3259 12 3 [b0,b1,b1,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1829 : P := certify 567067 20 2 [b0,b1,b9,b1828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1830 : P := certify 731516431 30 3 [b0,b1,b2,b13,b1829] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1831 : P := certify 104917 17 2 [b0,b0,b1,b3,b188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1832 : P := certify 1240538609 31 3 [b0,b0,b0,b0,b258,b1831] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1833 : P := certify 638147 20 5 [b0,b6,b29,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1834 : P := certify 16591823 24 5 [b0,b5,b1833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1835 : P := certify 232285523 28 2 [b0,b3,b1834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1836 : P := certify 17189128703 35 5 [b0,b11,b1835] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1837 : P := certify 2647 12 3 [b0,b1,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1838 : P := certify 10589 14 2 [b0,b0,b1837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1839 : P := certify 3769 12 7 [b0,b0,b0,b1,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1840 : P := certify 37691 16 6 [b0,b2,b1839] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1841 : P := certify 514851898711 39 6 [b0,b1,b2,b13,b1838,b1840] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1842 : P := certify 2311 12 3 [b0,b1,b2,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1843 : P := certify 79087 17 3 [b0,b1,b3,b3,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1844 : P := certify 5117561597 33 2 [b0,b0,b3,b1842,b1843] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1845 : P := certify 60305345859049 46 13 [b0,b0,b0,b1,b176,b1844] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1846 : P := certify 297927289744047764444862191 88 7 [b0,b2,b3,b3,b3,b13,b1370,b1321,b1845] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1847 : P := certify 100501 17 2 [b0,b0,b1,b2,b2,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1848 : P := certify 29363 15 2 [b0,b15,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1849 : P := certify 176179 18 2 [b0,b1,b1848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1850 : P := certify 16937 15 3 [b0,b0,b0,b9,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1851 : P := certify 597842227 30 3 [b0,b1,b1,b11,b15,b1850] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1852 : P := certify 10761160087 34 21 [b0,b1,b1,b1851] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1853 : P := certify 23227 15 3 [b0,b1,b3,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1854 : P := certify 75771973 27 2 [b0,b0,b1,b1,b28,b1784] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1855 : P := certify 49278757272389 46 3 [b0,b0,b3,b1853,b1854] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1856 : P := certify 338022697894372654393569490292054293 119 14 [b0,b0,b1,b1,b1847,b1849,b1852,b1855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1857 : P := certify 2657 12 3 [b0,b0,b0,b0,b0,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1858 : P := certify 2069 12 2 [b0,b0,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1859 : P := certify 4139 13 2 [b0,b1858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1860 : P := certify 2129 12 3 [b0,b0,b0,b0,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1861 : P := certify 4259 13 2 [b0,b1860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1862 : P := certify 10243 14 7 [b0,b1,b1,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1863 : P := certify 4153 13 5 [b0,b0,b0,b1,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1864 : P := certify 24919 15 3 [b0,b1,b1863] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1865 : P := certify 35081 16 3 [b0,b0,b0,b2,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1866 : P := certify 53831 16 7 [b0,b2,b3,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1867 : P := certify 80803 17 2 [b0,b1,b1,b18,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1868 : P := certify 146833 18 10 [b0,b0,b0,b0,b1,b3,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1869 : P := certify 333721 19 13 [b0,b0,b0,b1,b1,b1,b1,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1870 : P := certify 545747 20 2 [b0,b28,b816] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1871 : P := certify 3793 12 5 [b0,b0,b0,b0,b1,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1872 : P := certify 41351287 26 3 [b0,b1,b8,b20,b1871] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1873 : P := certify 4339 13 10 [b0,b1,b1,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1874 : P := certify 46939303 26 3 [b0,b1,b1,b40,b1873] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1875 : P := certify 73037 17 2 [b0,b0,b7,b10,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1876 : P := certify 108386909 27 2 [b0,b0,b3,b15,b1875] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1877 : P := certify 24278667617 35 3 [b0,b0,b0,b0,b0,b3,b1876] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1878 : P := certify 420967 19 3 [b0,b1,b1,b3,b5,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1879 : P := certify 39570899 26 2 [b0,b14,b1878] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1880 : P := certify 1512716326973 41 2 [b0,b0,b7,b548,b1879] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1881 : P := certify 187441 18 13 [b0,b0,b0,b0,b1,b2,b4,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1882 : P := certify 1124647 21 3 [b0,b1,b1881] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1883 : P := certify 2845356911 32 11 [b0,b2,b4,b8,b1882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1884 : P := certify 511910801 29 3 [b0,b0,b0,b0,b2,b2,b6,b90,b829] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1885 : P := certify 743503342658809 50 7 [b0,b0,b0,b1,b94,b45,b1884] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1886 : P := certify 4231064748771686606357999 82 7 [b0,b1883,b1885] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1887 : P := certify 5197 13 7 [b0,b0,b1,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1888 : P := certify 20201 15 6 [b0,b0,b0,b2,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1889 : P := certify 73417 17 10 [b0,b0,b0,b1,b3,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1890 : P := certify 166861 18 2 [b0,b0,b1,b1,b1,b1,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1891 : P := certify 1609669 21 6 [b0,b0,b1,b1,b17,b177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1892 : P := certify 17327 15 5 [b0,b836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1893 : P := certify 5336717 23 3 [b0,b0,b3,b4,b1892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1894 : P := certify 13841 14 6 [b0,b0,b0,b0,b2,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1895 : P := certify 7086593 23 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1896 : P := certify 4103188409 32 3 [b0,b0,b0,b4,b4,b6,b8,b11,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1897 : P := certify 15313 14 5 [b0,b0,b0,b0,b1,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1898 : P := certify 31541 15 3 [b0,b0,b2,b7,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1899 : P := certify 84039795943 37 3 [b0,b1,b9,b1897,b1898] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1900 : P := certify 3001 12 14 [b0,b0,b0,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1901 : P := certify 48017 16 3 [b0,b0,b0,b0,b1900] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1902 : P := certify 1625209 21 7 [b0,b0,b0,b1,b5,b377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1903 : P := certify 156075321107 38 2 [b0,b1901,b1902] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1904 : P := certify 1731499612361059 51 3 [b0,b1,b13,b13,b1903] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1905 : P := certify 6925998449444237 53 2 [b0,b0,b1904] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1906 : P := certify 705177458128614434393 70 5 [b0,b0,b0,b4,b5,b21,b1905] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1907 : P := certify 13463 14 5 [b0,b15,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1908 : P := certify 14216929 24 7 [b0,b0,b0,b0,b0,b1,b4,b1907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1909 : P := certify 5337349 23 2 [b0,b0,b1,b190,b402] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1910 : P := certify 187810636613 38 2 [b0,b0,b7,b135,b1909] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1911 : P := certify 199957736328435366769577 78 3 [b0,b0,b0,b4,b8,b11,b1908,b1910] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1912 : P := certify 61813 16 2 [b0,b0,b1,b1,b6,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1913 : P := certify 370879 19 6 [b0,b1,b1912] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1914 : P := certify 29021 15 2 [b0,b0,b2,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1915 : P := certify 58043 16 2 [b0,b1914] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1916 : P := certify 148125737 28 3 [b0,b0,b0,b4,b9,b1915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1917 : P := certify 17863 15 6 [b0,b1,b5,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1918 : P := certify 71453 17 2 [b0,b0,b1917] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1919 : P := certify 142907 18 2 [b0,b1918] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1920 : P := certify 1042649473 30 5 [b0,b0,b0,b0,b0,b0,b0,b1,b7,b1919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1921 : P := certify 44667711762797798403039426178361 106 21 [b0,b0,b0,b2,b4,b8,b464,b36,b1913,b1916,b1920] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1922 : P := certify 4021 12 2 [b0,b0,b1,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1923 : P := certify 4201 13 11 [b0,b0,b0,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1924 : P := certify 36709 16 2 [b0,b0,b1,b3,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1925 : P := certify 55441 16 38 [b0,b0,b0,b0,b1,b1,b2,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1926 : P := certify 83431 17 12 [b0,b1,b1,b1,b1,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1927 : P := certify 122099 17 2 [b0,b12,b1219] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1928 : P := certify 160967 18 5 [b0,b5,b12,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1929 : P := certify 889453 20 2 [b0,b0,b1,b1,b10,b586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1930 : P := certify 3623 12 5 [b0,b617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1931 : P := certify 1181099 21 2 [b0,b96,b1930] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1932 : P := certify 3701101 22 2 [b0,b0,b1,b2,b2,b5,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1933 : P := certify 157901 18 2 [b0,b0,b2,b2,b1382] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1934 : P := certify 10737269 24 2 [b0,b0,b6,b1933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1935 : P := certify 85280581 27 6 [b0,b0,b1,b1,b1,b2,b3,b3,b4,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1936 : P := certify 524176871 29 7 [b0,b2,b3,b23,b165,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1937 : P := certify 808074961 30 23 [b0,b0,b0,b0,b1,b2,b3,b4,b94,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1938 : P := certify 81509 17 2 [b0,b0,b3,b12,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1939 : P := certify 163019 18 2 [b0,b1938] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1940 : P := certify 854871637 30 2 [b0,b0,b1,b7,b8,b1939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1941 : P := certify 110133112994711 47 7 [b0,b2,b5,b289,b1940] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1942 : P := certify 10009 14 11 [b0,b0,b0,b1,b1,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1943 : P := certify 2402161 22 13 [b0,b0,b0,b0,b1,b2,b1942] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1944 : P := certify 122499756795329 47 3 [b0,b0,b0,b0,b0,b0,b4,b6,b814,b1943] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1945 : P := certify 15613501 24 6 [b0,b0,b1,b2,b2,b2,b3,b1452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1946 : P := certify 3718763 22 2 [b0,b50,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1947 : P := certify 7140024961 33 7 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b1946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1948 : P := certify 33326289388072561128263 75 5 [b0,b3,b28,b96,b1945,b1947] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1949 : P := certify 1459 11 3 [b0,b1,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1950 : P := certify 1699 11 3 [b0,b1,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1951 : P := certify 10429 14 7 [b0,b0,b1,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1952 : P := certify 10847 14 5 [b0,b4,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1953 : P := certify 30269 15 3 [b0,b0,b3,b8,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1954 : P := certify 2861 12 2 [b0,b0,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1955 : P := certify 57221 16 2 [b0,b0,b2,b1954] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1956 : P := certify 14633 14 3 [b0,b0,b0,b10,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1957 : P := certify 292661 19 2 [b0,b0,b2,b1956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1958 : P := certify 603901 20 10 [b0,b0,b1,b1,b2,b2,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1959 : P := certify 5077 13 2 [b0,b0,b1,b1,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1960 : P := certify 1604333 21 2 [b0,b0,b20,b1959] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1961 : P := certify 2796203 22 5 [b0,b8,b21,b396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1962 : P := certify 12689 14 3 [b0,b0,b0,b0,b5,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1963 : P := certify 900309929 30 3 [b0,b0,b0,b3,b3,b30,b1962] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1964 : P := certify 18645320669 35 2 [b0,b0,b5,b8,b9,b301,b316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1965 : P := certify 758501 20 2 [b0,b0,b2,b2,b2,b11,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1966 : P := certify 134315357081 37 6 [b0,b0,b0,b2,b7,b174,b1965] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1967 : P := certify 288509387009989 49 6 [b0,b0,b1,b224,b1966] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1968 : P := certify 5081 13 3 [b0,b0,b0,b2,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1969 : P := certify 3467 12 2 [b0,b1167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1970 : P := certify 381371 19 2 [b0,b2,b4,b1969] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1971 : P := certify 419460012167869 49 2 [b0,b0,b1,b1,b3,b47,b1968,b1970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1972 : P := certify 105293313660391861035901 77 10 [b0,b0,b1,b2,b2,b4,b9,b13,b17,b1971] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1973 : P := certify 291280009243618888211558641 88 17 [b0,b0,b0,b0,b1,b2,b8,b21,b471,b393,b396,b1036,b1039] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1974 : P := certify 3461 12 2 [b0,b0,b2,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1975 : P := certify 7603 13 2 [b0,b1,b3,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1976 : P := certify 28537 15 5 [b0,b0,b0,b1,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1977 : P := certify 74821 17 6 [b0,b0,b1,b2,b9,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1978 : P := certify 7159 13 3 [b0,b1,b1659] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1979 : P := certify 85909 17 2 [b0,b0,b1,b1978] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1980 : P := certify 267389 19 2 [b0,b0,b4,b16,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1981 : P := certify 519499 19 2 [b0,b1,b1,b3,b3,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1982 : P := certify 534403 20 2 [b0,b1,b1,b4,b221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1983 : P := certify 351397 19 2 [b0,b0,b1,b1,b13,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1984 : P := certify 20381027 25 2 [b0,b9,b1983] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1985 : P := certify 32234893 25 2 [b0,b0,b1,b9,b167,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1986 : P := certify 16943 15 5 [b0,b13,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1987 : P := certify 1016581 20 2 [b0,b0,b1,b2,b1986] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1988 : P := certify 97591777 27 7 [b0,b0,b0,b0,b0,b1,b1987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1989 : P := certify 9857 14 5 [b0,b0,b0,b0,b0,b0,b0,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1990 : P := certify 18217 15 7 [b0,b0,b0,b1,b1,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1991 : P := certify 2154779629 32 2 [b0,b0,b1,b1989,b1990] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1992 : P := certify 126199 17 3 [b0,b1,b1,b1,b1,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1993 : P := certify 779755100027 40 2 [b0,b3,b25,b1005,b1992] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1994 : P := certify 3607 12 5 [b0,b1,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1995 : P := certify 15417089899 34 2 [b0,b1,b3,b74,b396,b1994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1996 : P := certify 150224123975857 48 5 [b0,b0,b0,b0,b1,b3,b9,b1995] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1997 : P := certify 729713 20 3 [b0,b0,b0,b0,b16,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1998 : P := certify 193859 18 2 [b0,b3,b17,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1999 : P := certify 2512412641 32 13 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b2,b1998] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2000 : P := certify 135667172247150443 57 2 [b0,b11,b1997,b1999] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2001 : P := certify 2971 12 10 [b0,b1,b1,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2002 : P := certify 2903 12 5 [b0,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2003 : P := certify 5807 13 5 [b0,b2002] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2004 : P := certify 16493 15 2 [b0,b0,b3,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2005 : P := certify 99907 17 2 [b0,b1,b903] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2006 : P := certify 2753 12 3 [b0,b0,b0,b0,b0,b0,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2007 : P := certify 5507 13 2 [b0,b2006] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2008 : P := certify 3216089 22 3 [b0,b0,b0,b94,b2007] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2009 : P := certify 16117447 24 23 [b0,b1,b9,b167,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2010 : P := certify 70687 17 5 [b0,b1,b1,b1,b3,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2011 : P := certify 45663803 26 2 [b0,b6,b7,b2010] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2012 : P := certify 48795889 26 17 [b0,b0,b0,b0,b1,b1987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2013 : P := certify 54409 16 7 [b0,b0,b0,b1,b563] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2014 : P := certify 652909 20 2 [b0,b0,b1,b2013] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2015 : P := certify 109688713 27 5 [b0,b0,b0,b1,b3,b2014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2016 : P := certify 75112061987929 47 11 [b0,b0,b0,b1,b3,b9,b1995] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2017 : P := certify 6379 13 2 [b0,b1,b634] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2018 : P := certify 3045173 22 3 [b0,b0,b5,b207,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2019 : P := certify 11305597687262537 54 3 [b0,b0,b0,b3,b7,b300,b2017,b2018] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2020 : P := certify 2749 12 6 [b0,b0,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2021 : P := certify 20411 15 6 [b0,b2,b5,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2022 : P := certify 24977 15 3 [b0,b0,b0,b0,b3,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2023 : P := certify 34123 16 2 [b0,b1,b4,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2024 : P := certify 58367 16 7 [b0,b3,b4,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2025 : P := certify 156157 18 6 [b0,b0,b1,b3,b4,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2026 : P := certify 7691 13 2 [b0,b2,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2027 : P := certify 430697 19 5 [b0,b0,b0,b3,b2026] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2028 : P := certify 647753 20 5 [b0,b0,b0,b3,b13,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2029 : P := certify 4372759 23 19 [b0,b1,b1,b1,b5,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2030 : P := certify 12705841 24 13 [b0,b0,b0,b0,b1,b1,b2,b3,b658] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2031 : P := certify 12157 14 2 [b0,b0,b1,b54] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2032 : P := certify 1507469 21 2 [b0,b0,b10,b2031] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2033 : P := certify 1006989293 30 2 [b0,b0,b353,b2032] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2034 : P := certify 92643014957 37 2 [b0,b0,b8,b2033] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2035 : P := certify 6163 13 3 [b0,b1,b5,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2036 : P := certify 50023 16 3 [b0,b1,b1,b3,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2037 : P := certify 78079 17 12 [b0,b1,b3,b4,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2038 : P := certify 858001 20 17 [b0,b0,b0,b0,b1,b2,b2,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2039 : P := certify 1237 11 2 [b0,b0,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2040 : P := certify 49481 16 3 [b0,b0,b0,b2,b2039] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2041 : P := certify 308761441 29 17 [b0,b0,b0,b0,b0,b1,b2,b5,b2040] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2042 : P := certify 6563 13 5 [b0,b6,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2043 : P := certify 13127 14 5 [b0,b2042] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2044 : P := certify 1187730961 31 22 [b0,b0,b0,b0,b1,b2,b5,b9,b2043] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2045 : P := certify 78919881726271091143763623681 96 47 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b22,b87,b33,b144,b145,b147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2046 : P := certify 25153 15 10 [b0,b0,b0,b0,b0,b0,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2047 : P := certify 365017 19 5 [b0,b0,b0,b1,b18,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2048 : P := certify 599479 20 6 [b0,b1,b4,b10,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2049 : P := certify 1741541 21 2 [b0,b0,b2,b7,b1513] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2050 : P := certify 18199 15 11 [b0,b1,b1,b1,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2051 : P := certify 1310329 21 7 [b0,b0,b0,b1,b1,b2050] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2052 : P := certify 13528921548413 44 2 [b0,b0,b7,b94,b402,b2051] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2053 : P := certify 581283643249112959 60 6 [b0,b1,b1,b3,b4,b10,b2052] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2054 : P := certify 39459940863135545571881811841 95 23 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b22,b87,b33,b144,b145,b147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2055 : P := certify 218083 18 2 [b0,b1,b7,b1037] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2056 : P := certify 60661 16 2 [b0,b0,b1,b1,b2,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2057 : P := certify 41051 16 2 [b0,b2,b2,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2058 : P := certify 489245819 29 2 [b0,b16,b23,b2057] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2059 : P := certify 21526816037 35 2 [b0,b0,b4,b2058] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2060 : P := certify 23505087377168227 55 2 [b0,b1,b1,b2056,b2059] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2061 : P := certify 10251340779834444700957776169 94 7 [b0,b0,b0,b1,b24,b240,b2055,b2060] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2062 : P := certify 4982397651178256151338302204762057 112 5 [b0,b0,b0,b1,b3,b4,b168,b2061] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2063 : P := certify 3037 12 2 [b0,b0,b1,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2064 : P := certify 12577 14 10 [b0,b0,b0,b0,b0,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2065 : P := certify 26387 15 2 [b0,b20,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2066 : P := certify 182509 18 6 [b0,b0,b1,b18,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2067 : P := certify 221101 18 22 [b0,b0,b1,b2,b2,b4,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2068 : P := certify 278639 19 7 [b0,b27,b952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2069 : P := certify 3892029553 32 5 [b0,b0,b0,b0,b1,b1,b22,b2068] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2070 : P := certify 3307 12 2 [b0,b1,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2071 : P := certify 5774023 23 5 [b0,b1,b1,b22,b2070] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2072 : P := certify 441019876741 39 2 [b0,b0,b1,b2,b7,b18,b2071] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2073 : P := certify 15913 14 5 [b0,b0,b0,b1,b1,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2074 : P := certify 57679 16 3 [b0,b1,b1143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2075 : P := certify 576791 20 13 [b0,b2,b2074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2076 : P := certify 4534166740403 43 2 [b0,b5,b7,b2073,b2075] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2077 : P := certify 157877 18 3 [b0,b0,b9,b1399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2078 : P := certify 5951078157293 43 2 [b0,b0,b939,b705,b2077] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2079 : P := certify 2132771 22 2 [b0,b2,b169,b1049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2080 : P := certify 475384700124973 49 2 [b0,b0,b1,b1,b4,b10,b18,b169,b2079] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2081 : P := certify 2878961 22 3 [b0,b0,b0,b0,b2,b3,b15,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2082 : P := certify 23017 15 5 [b0,b0,b0,b1,b3,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2083 : P := certify 4235129 23 3 [b0,b0,b0,b8,b2082] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2084 : P := certify 22032264439663657187 65 2 [b0,b3,b555,b556,b2081,b2083] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2085 : P := certify 19729970431567772785940905921 94 22 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b22,b87,b33,b144,b145,b147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2086 : P := certify 929 10 3 [b0,b0,b0,b0,b0,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2087 : P := certify 13367 14 5 [b0,b12,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2088 : P := certify 14437 14 5 [b0,b0,b1,b1,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2089 : P := certify 18251 15 2 [b0,b2,b2,b2,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2090 : P := certify 31723 15 3 [b0,b1,b6,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2091 : P := certify 41203 16 3 [b0,b1,b1,b1,b3,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2092 : P := certify 25357 15 2 [b0,b0,b1,b1036] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2093 : P := certify 101429 17 2 [b0,b0,b2092] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2094 : P := certify 246611 18 2 [b0,b2,b3,b5,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2095 : P := certify 563377 20 15 [b0,b0,b0,b0,b1,b4,b4,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2096 : P := certify 894161 20 3 [b0,b0,b0,b0,b2,b527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2097 : P := certify 2188993 22 5 [b0,b0,b0,b0,b0,b0,b1,b5,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2098 : P := certify 2940521 22 3 [b0,b0,b0,b2,b4,b12,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2099 : P := certify 8501 14 7 [b0,b0,b2,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2100 : P := certify 164511353 28 3 [b0,b0,b0,b12,b16,b2099] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2101 : P := certify 2473 12 5 [b0,b0,b0,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2102 : P := certify 39569 16 3 [b0,b0,b0,b0,b2101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2103 : P := certify 1741037 21 2 [b0,b0,b4,b2102] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2104 : P := certify 2343435803 32 2 [b0,b144,b2103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2105 : P := certify 17551 15 3 [b0,b1,b1,b1,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2106 : P := certify 4791528307 33 2 [b0,b1,b1,b9,b150,b2105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2107 : P := certify 376153 19 5 [b0,b0,b0,b1,b3,b1004] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2108 : P := certify 70171342151 37 7 [b0,b2,b2,b3,b5,b12,b2107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2109 : P := certify 9029 14 2 [b0,b0,b11,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2110 : P := certify 113983 17 3 [b0,b1,b4,b4,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2111 : P := certify 683899 20 2 [b0,b1,b2110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2112 : P := certify 1085119406996831 50 13 [b0,b2,b2109,b877,b2111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2113 : P := certify 39064298651885917 56 2 [b0,b0,b1,b1,b2112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2114 : P := certify 31147 15 2 [b0,b1,b9,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2115 : P := certify 747529 20 14 [b0,b0,b0,b1,b2114] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2116 : P := certify 53549 16 2 [b0,b0,b4,b620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2117 : P := certify 40529 16 3 [b0,b0,b0,b0,b6,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2118 : P := certify 118263623 27 5 [b0,b1949,b2117] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2119 : P := certify 281104709627422477 58 17 [b0,b0,b1,b1,b1,b1,b29,b2116,b2118] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2120 : P := certify 9557560127332364219 64 2 [b0,b6,b2119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2121 : P := certify 3655725065508797181674078959681 102 14 [b0,b0,b0,b0,b0,b0,b1,b2,b5,b12,b2115,b2120] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2122 : P := certify 4649 13 3 [b0,b0,b0,b3,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2123 : P := certify 6091 13 7 [b0,b1,b2,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2124 : P := certify 7537 13 7 [b0,b0,b0,b0,b1,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2125 : P := certify 15241 14 11 [b0,b0,b0,b1,b2,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2126 : P := certify 20551 15 3 [b0,b1,b2,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2127 : P := certify 29581 15 10 [b0,b0,b1,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2128 : P := certify 37699 16 3 [b0,b1,b17,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2129 : P := certify 66739 17 2 [b0,b1,b3,b3,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2130 : P := certify 101581 17 2 [b0,b0,b1,b2,b848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2131 : P := certify 149027 18 2 [b0,b439,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2132 : P := certify 671087 20 5 [b0,b5,b15,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2133 : P := certify 5385997 23 5 [b0,b0,b1,b1,b3,b4,b9,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2134 : P := certify 19219 15 2 [b0,b1,b62] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2135 : P := certify 6111643 23 2 [b0,b1,b15,b2134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2136 : P := certify 24446573 25 2 [b0,b0,b2135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2137 : P := certify 19532149325942959 55 3 [b0,b1,b1,b2112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2138 : P := certify 11593 14 5 [b0,b0,b0,b1,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2139 : P := certify 16132271 24 7 [b0,b2,b3,b3,b4,b12,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2140 : P := certify 32119932322757 45 2 [b0,b0,b198,b1061,b2139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2141 : P := certify 2278882217556458034121 71 11 [b0,b0,b0,b1,b1,b2,b6,b2138,b2140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2142 : P := certify 3907 12 2 [b0,b1,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2143 : P := certify 8971 14 2 [b0,b1,b2,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2144 : P := certify 20441 15 3 [b0,b0,b0,b2,b3,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2145 : P := certify 226357 18 2 [b0,b0,b1,b5,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2146 : P := certify 1358143 21 3 [b0,b1,b2145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2147 : P := certify 2692999 22 11 [b0,b1,b1,b3,b4,b9,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2148 : P := certify 244357 18 14 [b0,b0,b1,b3,b382] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2149 : P := certify 71840959 27 3 [b0,b1,b3,b3,b2148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2150 : P := certify 2963 12 2 [b0,b1105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2151 : P := certify 90647 17 5 [b0,b17,b1451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2152 : P := certify 6707879 23 19 [b0,b11,b2151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2153 : P := certify 119252672863 37 6 [b0,b1,b2150,b2152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2154 : P := certify 9781 14 6 [b0,b0,b1,b2,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2155 : P := certify 332207361361 39 13 [b0,b0,b0,b0,b1,b1,b2,b3,b8,b140,b2154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2156 : P := certify 3407 12 5 [b0,b5,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2157 : P := certify 21221 15 2 [b0,b0,b2,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2158 : P := certify 3701 12 2 [b0,b0,b2,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2159 : P := certify 762407 20 5 [b0,b24,b2158] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2160 : P := certify 6099257 23 3 [b0,b0,b0,b2159] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2161 : P := certify 6907 13 2 [b0,b1,b908] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2162 : P := certify 400607 19 5 [b0,b9,b2161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2163 : P := certify 612928711 30 13 [b0,b1,b1,b2,b6,b2162] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2164 : P := certify 92413 17 2 [b0,b0,b1,b1,b6,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2165 : P := certify 248753 18 3 [b0,b0,b0,b0,b3,b638] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2166 : P := certify 497507 19 2 [b0,b2165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2167 : P := certify 6965099 23 2 [b0,b3,b2166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2168 : P := certify 9601 14 13 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2169 : P := certify 26821 15 2 [b0,b0,b1,b1,b2,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2170 : P := certify 83233 17 7 [b0,b0,b0,b0,b0,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2171 : P := certify 18397 15 6 [b0,b0,b1,b1,b3,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2172 : P := certify 331147 19 2 [b0,b1,b1,b2171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2173 : P := certify 2256313 22 5 [b0,b0,b0,b1,b12,b727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2174 : P := certify 39619 16 2 [b0,b1,b1,b10,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2175 : P := certify 10221703 24 3 [b0,b1,b13,b2174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2176 : P := certify 2698529593 32 5 [b0,b0,b0,b1,b4,b2175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2177 : P := certify 357073 19 5 [b0,b0,b0,b0,b1,b13,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2178 : P := certify 59274119 26 7 [b0,b90,b2177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2179 : P := certify 2098303812601 41 11 [b0,b0,b0,b1,b2,b2,b16,b2178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2180 : P := certify 4801 13 7 [b0,b0,b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2181 : P := certify 5059 13 2 [b0,b1,b1,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2182 : P := certify 13411 14 2 [b0,b1,b1,b2,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2183 : P := certify 41617 16 5 [b0,b0,b0,b0,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2184 : P := certify 82787 17 2 [b0,b4,b15,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2185 : P := certify 3456749 22 3 [b0,b0,b10,b17,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2186 : P := certify 1349264797 31 2 [b0,b0,b1,b4,b2175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2187 : P := certify 12973 14 14 [b0,b0,b1,b8,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2188 : P := certify 38767 16 5 [b0,b1,b3,b5,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2189 : P := certify 368140581013 39 6 [b0,b0,b1,b17,b2187,b2188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2190 : P := certify 667055378149 40 6 [b0,b0,b1,b17,b464,b892,b1974] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2191 : P := certify 1049151906301 40 6 [b0,b0,b1,b2,b2,b16,b2178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2192 : P := certify 768614336404564651 60 3 [b0,b1,b2,b2,b3,b4,b5,b10,b12,b17,b165,b244,b473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2193 : P := certify 2305843009213693951 61 37 [b0,b1,b1,b2,b2,b3,b4,b5,b10,b12,b17,b165,b244,b473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2194 : P := certify 2833 12 5 [b0,b0,b0,b0,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2195 : P := certify 6899 13 2 [b0,b1558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2196 : P := certify 20809 15 7 [b0,b0,b0,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2197 : P := certify 37171 16 3 [b0,b1,b1,b2,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2198 : P := certify 96376057 27 5 [b0,b0,b0,b1,b3,b7,b25,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2199 : P := certify 20897 15 3 [b0,b0,b0,b0,b0,b238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2200 : P := certify 1824726041 31 3 [b0,b0,b0,b2,b11,b16,b2199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2201 : P := certify 20753 15 3 [b0,b0,b0,b0,b399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2202 : P := certify 1905872509 31 10 [b0,b0,b1,b1,b475,b2201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2203 : P := certify 68991863 27 5 [b0,b94,b590,b829] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2204 : P := certify 8003056109 33 2 [b0,b0,b9,b2203] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2205 : P := certify 3331 12 3 [b0,b1,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2206 : P := certify 5417 13 3 [b0,b0,b0,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2207 : P := certify 2850956267 32 2 [b0,b20,b2205,b2206] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2208 : P := certify 22807650137 35 3 [b0,b0,b0,b2207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2209 : P := certify 3019 12 2 [b0,b1,b548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2210 : P := certify 4943 13 7 [b0,b3,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2211 : P := certify 9293 14 2 [b0,b0,b8,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2212 : P := certify 38557 16 2 [b0,b0,b1,b1,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2213 : P := certify 1155061 21 2 [b0,b0,b1,b1,b1,b1,b2,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2214 : P := certify 4506937 23 11 [b0,b0,b0,b1,b3,b198,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2215 : P := certify 3810979 22 3 [b0,b1,b1,b87,b952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2216 : P := certify 38109791 26 11 [b0,b2,b2215] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2217 : P := certify 48188029 26 6 [b0,b0,b1,b3,b7,b25,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2218 : P := certify 38729533 26 5 [b0,b0,b1,b495,b1374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2219 : P := certify 810221830361 40 6 [b0,b0,b0,b2,b150,b2218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2220 : P := certify 5625767248687 43 3 [b0,b1,b1,b5,b11,b15,b198,b87,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2221 : P := certify 28571 15 2 [b0,b2,b923] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2222 : P := certify 4285651 23 2 [b0,b1,b2,b2,b2221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2223 : P := certify 22247 15 5 [b0,b3,b3,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2224 : P := certify 1973 11 2 [b0,b0,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2225 : P := certify 168513931 28 2 [b0,b1,b1,b2,b5,b94,b2224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2226 : P := certify 19254501516307153 55 5 [b0,b0,b0,b0,b1,b164,b2223,b2225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2227 : P := certify 123876132205208335762278423601 97 7 [b0,b0,b0,b0,b1,b1,b1,b2,b2,b198,b2222,b2226] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2228 : P := certify 34270993 26 5 [b0,b0,b0,b0,b1,b1,b1,b3,b3,b1437] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2229 : P := certify 557272741 30 6 [b0,b0,b1,b2,b10,b15,b899] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2230 : P := certify 34033153146917030767 65 3 [b0,b1,b1,b1,b1,b4,b2228,b2229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2231 : P := certify 389054686774116311763206347 89 2 [b0,b1,b1,b1,b198,b687,b2230] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2232 : P := certify 51542639524661795300074174250365699 116 3 [b0,b1,b3,b4,b198,b1537,b2231] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2233 : P := certify 1483 11 2 [b0,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2234 : P := certify 18089 15 3 [b0,b0,b0,b3,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2235 : P := certify 56711 16 7 [b0,b2,b15,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2236 : P := certify 355483 19 3 [b0,b1,b1,b1,b9,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2237 : P := certify 577531 20 11 [b0,b1,b1,b1,b1,b2,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2238 : P := certify 709741 20 6 [b0,b0,b1,b1,b2,b1596] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2239 : P := certify 990151 20 12 [b0,b1,b2,b2,b3,b8,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2240 : P := certify 2109127 22 3 [b0,b1,b19,b1157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2241 : P := certify 2432543 22 5 [b0,b3,b190,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2242 : P := certify 4463497 23 10 [b0,b0,b0,b1,b1,b14,b1555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2243 : P := certify 778986167 30 5 [b0,b3,b10,b108,b259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2244 : P := certify 1644512641 31 11 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b13,b1257] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2245 : P := certify 3511 12 7 [b0,b1,b1,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2246 : P := certify 51131 16 6 [b0,b2,b568] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2247 : P := certify 77553046513 37 5 [b0,b0,b0,b0,b1,b1,b1,b2245,b2246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2248 : P := certify 14269760558393 44 3 [b0,b0,b0,b8,b2247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2249 : P := certify 9001 14 7 [b0,b0,b0,b1,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2250 : P := certify 810091 20 3 [b0,b1,b1,b2,b2249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2251 : P := certify 978594469 30 2 [b0,b0,b1,b7,b7,b134,b54] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2252 : P := certify 172827552198815888791 68 6 [b0,b1,b2,b5,b5,b13,b2250,b2251] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2253 : P := certify 4357 13 2 [b0,b0,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2254 : P := certify 13451 14 2 [b0,b2,b2,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2255 : P := certify 23473 15 5 [b0,b0,b0,b0,b1,b1,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2256 : P := certify 938921 20 3 [b0,b0,b0,b2,b2255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2257 : P := certify 345389552394109 49 6 [b0,b0,b1,b13,b15,b2254,b2256] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2258 : P := certify 541750420721207848681 69 7 [b0,b0,b0,b1,b1,b2,b2253,b2257] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2259 : P := certify 2029 11 2 [b0,b0,b1,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2260 : P := certify 8447 14 5 [b0,b12,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2261 : P := certify 25339 15 3 [b0,b1,b12,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2262 : P := certify 32261 15 2 [b0,b0,b2,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2263 : P := certify 6277 13 2 [b0,b0,b1,b150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2264 : P := certify 37663 16 3 [b0,b1,b2263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2265 : P := certify 29453 15 2 [b0,b0,b11,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2266 : P := certify 58907 16 2 [b0,b2265] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2267 : P := certify 10313 14 3 [b0,b0,b0,b272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2268 : P := certify 144383 18 5 [b0,b3,b2267] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2269 : P := certify 171673 18 10 [b0,b0,b0,b1,b8,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2270 : P := certify 41213 16 2 [b0,b0,b201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2271 : P := certify 2472781 22 2 [b0,b0,b1,b2,b2270] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2272 : P := certify 4553771 23 6 [b0,b2,b5,b8,b687] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2273 : P := certify 3379619 22 2 [b0,b4,b74,b1536] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2274 : P := certify 6759239 23 7 [b0,b2273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2275 : P := certify 3933877099 32 2 [b0,b1,b22,b2274] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2276 : P := certify 15648963099823 44 3 [b0,b1,b1,b5,b6,b2275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2277 : P := certify 10911193 24 5 [b0,b0,b0,b1,b9,b17,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2278 : P := certify 163267890664621 48 2 [b0,b0,b1,b2,b3,b8,b1148,b2277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2279 : P := certify 2399 12 11 [b0,b4,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2280 : P := certify 4799 13 7 [b0,b2279] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2281 : P := certify 67187 17 2 [b0,b3,b2280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2282 : P := certify 1468976569 31 13 [b0,b0,b0,b1,b246,b2281] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2283 : P := certify 5875906277 33 2 [b0,b0,b2282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2284 : P := certify 5641 13 14 [b0,b0,b0,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2285 : P := certify 756209897 30 3 [b0,b0,b0,b5,b272,b2284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2286 : P := certify 11783 14 5 [b0,b13,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2287 : P := certify 164963 18 2 [b0,b3,b2286] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2288 : P := certify 314953 19 13 [b0,b0,b0,b1,b4,b1659] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2289 : P := certify 203459639 28 11 [b0,b6,b7,b2288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2290 : P := certify 1006899372850711 50 7 [b0,b1,b2,b2287,b2289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2291 : P := certify 5272122424631112473919174709 93 6 [b0,b0,b1,b354,b2285,b2290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2292 : P := certify 443986517867884505878629378943727 109 7 [b0,b5,b12,b20,b2291] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2293 : P := certify 26828803997912886929710867041891989490486893845712448833 185 3 [b0,b0,b0,b0,b0,b0,b64,b149,b1659,b1382,b2283,b2292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2294 : P := certify 3191 12 11 [b0,b2,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2295 : P := certify 3491 12 2 [b0,b2,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2296 : P := certify 20947 15 3 [b0,b1,b2295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2297 : P := certify 85837 17 2 [b0,b0,b1,b8,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2298 : P := certify 95107 17 5 [b0,b1,b4,b4,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2299 : P := certify 201961 18 13 [b0,b0,b0,b1,b1,b1,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2300 : P := certify 46692137 26 3 [b0,b0,b0,b176,b546] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2301 : P := certify 19333 15 2 [b0,b0,b1,b1,b1,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2302 : P := certify 48912491 26 10 [b0,b2,b4,b8,b2301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2303 : P := certify 19603 15 2 [b0,b1,b1,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2304 : P := certify 45008489 26 6 [b0,b0,b0,b3,b12,b2303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2305 : P := certify 415878438361 39 17 [b0,b0,b0,b1,b2,b3,b4,b2304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2306 : P := certify 2341 12 7 [b0,b0,b1,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2307 : P := certify 51503 16 5 [b0,b4,b2306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2308 : P := certify 3630105520141 42 6 [b0,b0,b1,b2,b4,b439,b393,b2307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2309 : P := certify 81633945332311 47 3 [b0,b1,b2,b3,b8,b1148,b2277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2310 : P := certify 154981 18 2 [b0,b0,b1,b1,b1,b2,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2311 : P := certify 71291261 27 3 [b0,b0,b2,b8,b2310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2312 : P := certify 244632711382580923 58 3 [b0,b1,b27,b471,b1358,b2311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2313 : P := certify 252817 18 5 [b0,b0,b0,b0,b1,b8,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2314 : P := certify 3767 12 5 [b0,b3,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2315 : P := certify 123022687 27 3 [b0,b1,b2314,b1522] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2316 : P := certify 430147 19 2 [b0,b1,b1,b8,b941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2317 : P := certify 262389671 28 11 [b0,b2,b17,b2316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2318 : P := certify 31486760521 35 11 [b0,b0,b0,b1,b2,b2317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2319 : P := certify 15113645050081 44 11 [b0,b0,b0,b0,b0,b1,b2,b2318] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2320 : P := certify 29749139590803427002353 75 3 [b0,b0,b0,b0,b2315,b2319] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2321 : P := certify 60168705791425200035631027209 96 3 [b0,b0,b0,b2313,b2320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2322 : P := certify 5237 13 3 [b0,b0,b3,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2323 : P := certify 5749 13 2 [b0,b0,b1,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2324 : P := certify 9161 14 3 [b0,b0,b0,b2,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2325 : P := certify 40897 16 5 [b0,b0,b0,b0,b0,b0,b1,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2326 : P := certify 100981 17 7 [b0,b0,b1,b1,b1,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2327 : P := certify 541 10 2 [b0,b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2328 : P := certify 31379 15 2 [b0,b9,b2327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2329 : P := certify 251033 18 3 [b0,b0,b0,b2328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2330 : P := certify 2719631 22 19 [b0,b2,b10,b10,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2331 : P := certify 938017 20 5 [b0,b0,b0,b0,b0,b1,b1,b1501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2332 : P := certify 3752069 22 2 [b0,b0,b2331] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2333 : P := certify 3643 12 2 [b0,b1,b108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2334 : P := certify 632133361 30 13 [b0,b0,b0,b0,b1,b1,b2,b33,b2333] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2335 : P := certify 331937 19 3 [b0,b0,b0,b0,b0,b4,b8,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2336 : P := certify 17621871457 35 10 [b0,b0,b0,b0,b0,b1,b3,b20,b2335] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2337 : P := certify 89569723 27 2 [b0,b1,b4,b79,b340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2338 : P := certify 33319936957 35 5 [b0,b0,b1,b10,b2337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2339 : P := certify 207939219181 38 2 [b0,b0,b1,b2,b3,b4,b2304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2340 : P := certify 4813 13 2 [b0,b0,b1,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2341 : P := certify 10331 14 2 [b0,b2,b385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2342 : P := certify 2030126851 31 2 [b0,b1,b1,b2,b2,b523,b250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2343 : P := certify 1620041227099 41 2 [b0,b1,b3,b7,b2342] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2344 : P := certify 586268204145232388537767 79 3 [b0,b1,b305,b2340,b2341,b2343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2345 : P := certify 7213 13 5 [b0,b0,b1,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2346 : P := certify 15749 14 2 [b0,b0,b10,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2347 : P := certify 19441 15 13 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2348 : P := certify 56659 16 2 [b0,b1,b3,b7,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2349 : P := certify 98419 17 2 [b0,b1,b14,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2350 : P := certify 101653 17 5 [b0,b0,b1,b13,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2351 : P := certify 500177 19 3 [b0,b0,b0,b0,b13,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2352 : P := certify 41738101 26 6 [b0,b0,b1,b2,b2,b8,b8,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2353 : P := certify 5867 13 5 [b0,b3,b301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2354 : P := certify 18439 15 3 [b0,b1,b3,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2355 : P := certify 216363227 28 2 [b0,b2353,b2354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2356 : P := certify 1759217765581 41 6 [b0,b0,b1,b1,b1,b2,b4,b10,b12,b13,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2357 : P := certify 2932031007403 42 3 [b0,b1,b3,b3,b13,b27,b555,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2358 : P := certify 15443 14 2 [b0,b3,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2359 : P := certify 68295334057 36 5 [b0,b0,b0,b1,b21,b29,b301,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2360 : P := certify 2109369687684503 51 5 [b0,b2358,b2359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2361 : P := certify 3697 12 5 [b0,b0,b0,b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2362 : P := certify 4877 13 2 [b0,b0,b8,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2363 : P := certify 11909 14 2 [b0,b0,b5,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2364 : P := certify 12479 14 23 [b0,b6,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2365 : P := certify 425899 19 2 [b0,b1,b1,b1,b1,b4,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2366 : P := certify 1572203 21 2 [b0,b287,b403] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2367 : P := certify 8810891 24 6 [b0,b2,b4,b78,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2368 : P := certify 70487129 27 3 [b0,b0,b0,b2367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2369 : P := certify 2991673 22 7 [b0,b0,b0,b1,b1,b11,b184] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2370 : P := certify 8831418697 34 15 [b0,b0,b0,b1,b1,b12,b2369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2371 : P := certify 4861 13 11 [b0,b0,b1,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2372 : P := certify 2213 12 2 [b0,b0,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2373 : P := certify 252283 18 3 [b0,b1,b7,b2372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2374 : P := certify 335653 19 2 [b0,b0,b1,b90,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2375 : P := certify 22613 15 2 [b0,b0,b899] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2376 : P := certify 2127431041 31 29 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b3,b3,b2375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2377 : P := certify 4001 12 3 [b0,b0,b0,b0,b0,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2378 : P := certify 72019 17 2 [b0,b1,b1,b2377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2379 : P := certify 77192844961 37 19 [b0,b0,b0,b0,b0,b1,b2,b3,b4,b9,b2378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2380 : P := certify 579883 20 3 [b0,b1,b27,b686] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2381 : P := certify 2711 12 7 [b0,b2,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2382 : P := certify 2358571 22 3 [b0,b1,b2,b9,b2381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2383 : P := certify 26297 15 3 [b0,b0,b0,b7,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2384 : P := certify 2270377793 32 3 [b0,b0,b0,b0,b0,b0,b7,b19,b2383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2385 : P := certify 4999 13 3 [b0,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2386 : P := certify 7639 13 7 [b0,b1,b7,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2387 : P := certify 444649 19 11 [b0,b0,b0,b1,b22,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2388 : P := certify 14741 14 2 [b0,b0,b2,b4,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2389 : P := certify 294821 19 2 [b0,b0,b2,b2388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2390 : P := certify 589643 20 2 [b0,b2389] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2391 : P := certify 2298041 22 13 [b0,b0,b0,b2,b94,b1049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2392 : P := certify 14425532687 34 5 [b0,b15,b16,b18,b78,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2393 : P := certify 105465631 27 3 [b0,b1,b2,b168,b2087] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2394 : P := certify 9361973132609 44 3 [b0,b0,b0,b0,b0,b0,b7,b94,b2393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2395 : P := certify 3847 12 5 [b0,b1,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2396 : P := certify 449131 19 3 [b0,b1,b2,b4,b1399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2397 : P := certify 5960866633 33 5 [b0,b0,b0,b1,b3,b20,b2396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2398 : P := certify 489769993189671059 59 2 [b0,b16,b30,b2395,b2397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2399 : P := certify 5683 13 2 [b0,b1,b514] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2400 : P := certify 1325514287 31 5 [b0,b198,b302,b2399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2401 : P := certify 671165898617413417 60 5 [b0,b0,b0,b1,b3,b7,b12,b15,b94,b2400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2402 : P := certify 6115909044841454629 63 14 [b0,b0,b1,b1,b1,b3,b4,b7,b11,b1490,b107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2403 : P := certify 119611 17 2 [b0,b1,b1,b1,b2,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2404 : P := certify 105943 17 3 [b0,b1,b1132] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2405 : P := certify 76031689039 37 11 [b0,b1,b2403,b2404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2406 : P := certify 2585077427327 42 5 [b0,b6,b2405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2407 : P := certify 4815314615204347717321 73 14 [b0,b0,b0,b1,b2,b4,b5,b94,b1452,b2406] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2408 : P := certify 3691 12 2 [b0,b1,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2409 : P := certify 7549 13 2 [b0,b0,b1,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2410 : P := certify 8693 14 2 [b0,b0,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2411 : P := certify 8893 14 5 [b0,b0,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2412 : P := certify 7561 13 13 [b0,b0,b0,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2413 : P := certify 75611 17 2 [b0,b2,b2412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2414 : P := certify 10639 14 6 [b0,b1,b1,b1,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2415 : P := certify 127669 17 2 [b0,b0,b1,b2414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2416 : P := certify 290999 19 7 [b0,b90,b1096] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2417 : P := certify 389621 19 10 [b0,b0,b2,b3,b4,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2418 : P := certify 34351 16 3 [b0,b1,b2,b2,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2419 : P := certify 412213 19 5 [b0,b0,b1,b2418] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2420 : P := certify 13170431 24 7 [b0,b2,b3,b5,b12,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2421 : P := certify 42933133 26 6 [b0,b0,b1,b1,b1,b4,b19,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2422 : P := certify 70911041 27 6 [b0,b0,b0,b0,b0,b0,b2,b7,b164,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2423 : P := certify 429349 19 2 [b0,b0,b1,b11,b1315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2424 : P := certify 278218153 29 15 [b0,b0,b0,b1,b1,b1,b1,b2423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2425 : P := certify 32556673 25 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b16,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2426 : P := certify 3616833449658581 52 7 [b0,b0,b2,b10,b16,b2063,b2425] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2427 : P := certify 40627 16 2 [b0,b1,b1,b11,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2428 : P := certify 8117 13 2 [b0,b0,b2259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2429 : P := certify 64937 16 3 [b0,b0,b0,b2428] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2430 : P := certify 38729 16 3 [b0,b0,b0,b14,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2431 : P := certify 929497 20 5 [b0,b0,b0,b1,b2430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2432 : P := certify 933329 20 6 [b0,b0,b0,b0,b4,b1480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2433 : P := certify 139109077 28 2 [b0,b0,b1,b1,b1,b1,b2423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2434 : P := certify 59393 16 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2435 : P := certify 464749 19 2 [b0,b0,b1,b2430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2436 : P := certify 69554539 27 3 [b0,b1,b1,b1,b1,b2423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2437 : P := certify 107367629 27 3 [b0,b0,b9,b26,b318] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2438 : P := certify 536903681 30 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b2,b9,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2439 : P := certify 580231 20 3 [b0,b1,b1,b1,b2,b3,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2440 : P := certify 39371 16 2 [b0,b2,b10,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2441 : P := certify 423991 19 6 [b0,b1,b1,b2,b3,b144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2442 : P := certify 218844570055711 48 12 [b0,b1,b2,b7,b8,b2440,b2441] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2443 : P := certify 82280195167144119832390568177 97 3 [b0,b0,b0,b0,b5,b6,b9,b19,b21,b2439,b2442] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2444 : P := certify 5737 13 5 [b0,b0,b0,b1,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2445 : P := certify 19927 15 6 [b0,b1,b1,b1,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2446 : P := certify 176383 18 3 [b0,b1,b1,b12,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2447 : P := certify 134000609 27 11 [b0,b0,b0,b0,b0,b3,b190,b1288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2448 : P := certify 11561257 24 10 [b0,b0,b0,b1,b1,b3,b3,b9,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2449 : P := certify 1223 11 5 [b0,b5,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2450 : P := certify 44029 16 6 [b0,b0,b1,b1,b2449] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2451 : P := certify 1585647637591 41 3 [b0,b1,b2,b297,b157,b2450] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2452 : P := certify 733283193985296475481 70 3 [b0,b0,b0,b2,b2448,b2451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2453 : P := certify 4327 13 3 [b0,b1,b3,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2454 : P := certify 7013 13 2 [b0,b0,b1096] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2455 : P := certify 546214519 30 3 [b0,b1,b1,b2453,b2454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2456 : P := certify 19273 15 5 [b0,b0,b0,b1,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2457 : P := certify 36643 16 3 [b0,b1,b10,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2458 : P := certify 7559 13 13 [b0,b896] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2459 : P := certify 18617 15 3 [b0,b0,b0,b5,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2460 : P := certify 67213 17 2 [b0,b0,b1,b1,b329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2461 : P := certify 45046959157 36 2 [b0,b0,b1,b1,b2459,b2460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2462 : P := certify 27240797141421041 55 3 [b0,b0,b0,b0,b2,b2458,b2461] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2463 : P := certify 54645039065690608247 66 5 [b0,b6,b16,b2462] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2464 : P := certify 161135893658601063335775999629882191 117 3 [b0,b1,b2,b3,b16,b555,b2456,b2457,b2463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2465 : P := certify 7110008717824458123105014279253754096863768062879 163 7 [b0,b5,b5,b190,b2455,b2464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2466 : P := certify 3923 12 2 [b0,b11,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2467 : P := certify 25819 15 3 [b0,b1,b5,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2468 : P := certify 40013 16 2 [b0,b0,b3,b834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2469 : P := certify 59221 16 2 [b0,b0,b1,b1,b2,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2470 : P := certify 19963489327 35 3 [b0,b1,b4,b19,b35,b278] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2471 : P := certify 4523 13 5 [b0,b3,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2472 : P := certify 6983 13 5 [b0,b2295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2473 : P := certify 13967 14 5 [b0,b2472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2474 : P := certify 42272797713043 46 2 [b0,b1,b5,b8,b38,b2471,b2473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2475 : P := certify 59879 16 14 [b0,b3,b3,b5,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2476 : P := certify 259969771 28 2 [b0,b1,b1,b1,b2,b11,b15,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2477 : P := certify 166003607842448777 58 3 [b0,b0,b0,b10,b13,b2475,b2476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2478 : P := certify 8167 13 3 [b0,b1,b1399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2479 : P := certify 228677 18 2 [b0,b0,b3,b2478] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2480 : P := certify 51563 16 2 [b0,b3,b9,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2481 : P := certify 2787186403 32 2 [b0,b1,b1,b1,b3,b4,b5,b2480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2482 : P := certify 2192537062271178641 61 3 [b0,b0,b0,b0,b2,b13,b2479,b2481] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2483 : P := certify 1714117 21 2 [b0,b0,b1,b90,b560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2484 : P := certify 6856469 23 2 [b0,b0,b2483] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2485 : P := certify 219407009 28 3 [b0,b0,b0,b0,b0,b2484] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2486 : P := certify 17489 15 3 [b0,b0,b0,b0,b183] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2487 : P := certify 16411 15 3 [b0,b1,b2,b300] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2488 : P := certify 24091349 25 2 [b0,b0,b297,b2487] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2489 : P := certify 21682214101 35 2 [b0,b0,b1,b1,b2,b2,b2488] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2490 : P := certify 137378508543937 47 7 [b0,b0,b0,b0,b0,b0,b1,b1,b4,b2489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2491 : P := certify 540100317796280866137299669 89 3 [b0,b0,b3,b19,b94,b1148,b2486,b2490] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2492 : P := certify 14812518162134287756468779748445321035132850131 154 2 [b0,b1,b2,b23,b23,b190,b1754,b2485,b2491] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2493 : P := certify 29611 15 3 [b0,b1,b1,b2,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2494 : P := certify 38737 16 5 [b0,b0,b0,b0,b1,b1,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2495 : P := certify 87211 17 13 [b0,b1,b1,b1,b2,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2496 : P := certify 122651 17 2 [b0,b2,b2,b4,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2497 : P := certify 19139 15 2 [b0,b3,b804] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2498 : P := certify 153113 18 3 [b0,b0,b0,b2497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2499 : P := certify 246241 18 11 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2500 : P := certify 32321 15 6 [b0,b0,b0,b0,b0,b0,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2501 : P := certify 258569 18 3 [b0,b0,b0,b2500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2502 : P := certify 279073 19 10 [b0,b0,b0,b0,b0,b1,b1,b1,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2503 : P := certify 1697041 21 21 [b0,b0,b0,b0,b1,b1,b2,b1318] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2504 : P := certify 2460181 22 2 [b0,b0,b1,b2,b28,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2505 : P := certify 33975937 26 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b9,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2506 : P := certify 181810157 28 2 [b0,b0,b4,b11,b30,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2507 : P := certify 47989157 26 2 [b0,b0,b21,b96,b209] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2508 : P := certify 1247718083 31 2 [b0,b5,b2507] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2509 : P := certify 3163 12 3 [b0,b1,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2510 : P := certify 42953 16 3 [b0,b0,b0,b3,b5,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2511 : P := certify 271720679 29 17 [b0,b2509,b2510] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2512 : P := certify 5434413581 33 3 [b0,b0,b2,b2511] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2513 : P := certify 245772079727 38 5 [b0,b28,b439,b804,b475] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2514 : P := certify 17291 15 6 [b0,b2,b3,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2515 : P := certify 509081623 29 10 [b0,b1,b3,b764,b2514] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2516 : P := certify 138991501037953 47 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b20,b2515] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2517 : P := certify 42899 16 2 [b0,b21,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2518 : P := certify 2197469 22 2 [b0,b0,b3,b5,b1071] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2519 : P := certify 2934467 22 2 [b0,b17,b18,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2520 : P := certify 581024467 30 17 [b0,b1,b1,b4,b2519] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2521 : P := certify 2519545342349331183143 72 5 [b0,b8,b2517,b2518,b2520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2522 : P := certify 13691934797 34 2 [b0,b0,b10,b21,b1315,b316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2523 : P := certify 205151 18 7 [b0,b2,b2,b4,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2524 : P := certify 1230907 21 5 [b0,b1,b2523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2525 : P := certify 4361211820817 42 3 [b0,b0,b0,b0,b32,b1315,b2524] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2526 : P := certify 43629563055453269 56 2 [b0,b0,b12,b17,b2525] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2527 : P := certify 17015529591626774911 64 12 [b0,b1,b2,b5,b2526] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2528 : P := certify 16681047354076413289641815429597201 114 6 [b0,b0,b0,b0,b2,b2,b224,b2522,b2527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2529 : P := certify 3089 12 3 [b0,b0,b0,b0,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2530 : P := certify 4793 13 3 [b0,b0,b0,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2531 : P := certify 20849 15 3 [b0,b0,b0,b0,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2532 : P := certify 21803 15 2 [b0,b4,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2533 : P := certify 24593 15 3 [b0,b0,b0,b0,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2534 : P := certify 123121 17 17 [b0,b0,b0,b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2535 : P := certify 139537 18 5 [b0,b0,b0,b0,b1,b1,b1,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2536 : P := certify 168151 18 3 [b0,b1,b2,b2,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2537 : P := certify 547999 20 3 [b0,b1,b4,b7,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2538 : P := certify 1252729 21 23 [b0,b0,b0,b1,b1,b27,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2539 : P := certify 30301693 25 2 [b0,b0,b1,b16,b27,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2540 : P := certify 1636699 21 3 [b0,b1,b3,b3,b7,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2541 : P := certify 11888981537 34 3 [b0,b0,b0,b0,b0,b287,b2540] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2542 : P := certify 50093 16 2 [b0,b0,b3,b1269] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2543 : P := certify 16733867209 34 7 [b0,b0,b0,b1,b10,b299,b2542] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2544 : P := certify 6547 13 2 [b0,b1,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2545 : P := certify 62533 16 2 [b0,b0,b1,b1,b1,b1,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2546 : P := certify 682066315967 40 5 [b0,b3,b3,b6,b2544,b2545] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2547 : P := certify 2635933 22 5 [b0,b0,b1,b5,b17,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2548 : P := certify 228559 18 3 [b0,b1,b4,b403] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2549 : P := certify 80909887 27 3 [b0,b1,b16,b2548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2550 : P := certify 485459323 29 2 [b0,b1,b2549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2551 : P := certify 1282197526152665719 61 3 [b0,b1,b353,b2547,b2550] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2552 : P := certify 4099 13 2 [b0,b1,b396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2553 : P := certify 21019 15 2 [b0,b1,b10,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2554 : P := certify 53299 16 2 [b0,b1,b1,b1,b1,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2555 : P := certify 61561 16 7 [b0,b0,b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2556 : P := certify 214817 18 3 [b0,b0,b0,b0,b0,b3,b3,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2557 : P := certify 22796593 25 15 [b0,b0,b0,b0,b1,b3,b5,b6,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2558 : P := certify 10357 14 2 [b0,b0,b1,b559] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2559 : P := certify 62143 16 3 [b0,b1,b2558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2560 : P := certify 98434513 27 10 [b0,b0,b0,b0,b1,b1,b4,b2559] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2561 : P := certify 4795973261 33 2 [b0,b0,b2,b5,b5,b21,b164,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2562 : P := certify 1653389 21 2 [b0,b0,b4,b15,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2563 : P := certify 2465764473370511 52 22 [b0,b2,b5,b17,b17,b565,b2562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2564 : P := certify 8123 13 2 [b0,b10,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2565 : P := certify 30781 15 2 [b0,b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2566 : P := certify 33703 16 5 [b0,b1,b12,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2567 : P := certify 35803 16 14 [b0,b1,b1,b1,b1,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2568 : P := certify 367687 19 3 [b0,b1,b1,b1,b4,b697] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2569 : P := certify 262209281 28 3 [b0,b0,b0,b0,b0,b0,b0,b0,b2,b27,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2570 : P := certify 823 10 3 [b0,b1,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2571 : P := certify 161873 18 3 [b0,b0,b0,b0,b18,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2572 : P := certify 266442959 28 31 [b0,b2570,b2571] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2573 : P := certify 119233 17 15 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2574 : P := certify 12638699 24 2 [b0,b15,b2573] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2575 : P := certify 404488922797 39 5 [b0,b0,b1,b1,b3,b27,b2574] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2576 : P := certify 1960789 21 2 [b0,b0,b1,b15,b565] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2577 : P := certify 270547105429567 48 7 [b0,b1,b1,b1,b3,b9,b12,b36,b2576] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2578 : P := certify 3137 12 3 [b0,b0,b0,b0,b0,b0,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2579 : P := certify 13931 14 2 [b0,b2,b3,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2580 : P := certify 15391 14 12 [b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2581 : P := certify 50647 16 3 [b0,b1,b8,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2582 : P := certify 158597 18 2 [b0,b0,b10,b699] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2583 : P := certify 10399 14 6 [b0,b1,b1167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2584 : P := certify 3993217 22 5 [b0,b0,b0,b0,b0,b0,b0,b1,b2583] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2585 : P := certify 8332427 23 2 [b0,b1051,b894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2586 : P := certify 203773061 28 10 [b0,b0,b2,b11,b48,b2327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2587 : P := certify 11411291417 34 3 [b0,b0,b0,b3,b2586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2588 : P := certify 6917 13 2 [b0,b0,b3,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2589 : P := certify 1996609 21 7 [b0,b0,b0,b0,b0,b0,b1,b2583] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2590 : P := certify 91463 17 5 [b0,b3,b14,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2591 : P := certify 6768263 23 5 [b0,b11,b2590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2592 : P := certify 12119 14 7 [b0,b94,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2593 : P := certify 28201 15 11 [b0,b0,b0,b1,b2,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2594 : P := certify 282011 19 2 [b0,b2,b2593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2595 : P := certify 124909 17 18 [b0,b0,b1,b3,b1452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2596 : P := certify 1249091 21 2 [b0,b2,b2595] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2597 : P := certify 1036745531 30 10 [b0,b2,b90,b2596] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2598 : P := certify 9151 14 3 [b0,b1,b2,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2599 : P := certify 4283 13 2 [b0,b1088] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2600 : P := certify 2453987681 32 3 [b0,b0,b0,b0,b0,b2,b1061,b2599] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2601 : P := certify 6193396676178514477 63 2 [b0,b0,b1,b1,b14,b96,b2598,b2600] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2602 : P := certify 950996059627210897943351 80 7 [b0,b2,b2,b11,b90,b2601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2603 : P := certify 747619 20 17 [b0,b1,b15,b1361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2604 : P := certify 36457 16 5 [b0,b0,b0,b1,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2605 : P := certify 1020797 20 2 [b0,b0,b3,b2604] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2606 : P := certify 672127 20 5 [b0,b1,b3,b5,b1229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2607 : P := certify 2015036747 31 2 [b0,b263,b2606] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2608 : P := certify 3930642404161115957412877 82 5 [b0,b0,b1,b1,b19,b2603,b2605,b2607] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2609 : P := certify 84115747449047881488635567801 97 3 [b0,b0,b0,b2,b2,b164,b2608] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2610 : P := certify 162259276829213363391578010288127 107 3 [b0,b1,b164,b1055,b1065,b1076,b1083] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2611 : P := certify 2347 12 3 [b0,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2612 : P := certify 174079 18 6 [b0,b1,b1,b7,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2613 : P := certify 696317 20 2 [b0,b0,b2612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2614 : P := certify 14399243 24 2 [b0,b4,b4,b5,b8,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2615 : P := certify 28798487 25 5 [b0,b2614] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2616 : P := certify 1591582393 31 5 [b0,b0,b0,b1,b1,b1,b13,b392,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2617 : P := certify 146539 18 2 [b0,b1,b1,b3,b235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2618 : P := certify 1054191601349 40 2 [b0,b0,b7,b24,b1565,b2617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2619 : P := certify 510931 19 2 [b0,b1,b1,b2,b3,b633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2620 : P := certify 173716541 28 2 [b0,b0,b2,b6,b2619] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2621 : P := certify 347433083 29 2 [b0,b2620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2622 : P := certify 15686603697451 44 3 [b0,b1,b2,b2,b3,b13,b2621] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2623 : P := certify 8597 14 2 [b0,b0,b3,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2624 : P := certify 429851 19 2 [b0,b2,b2,b2623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2625 : P := certify 21492551 25 11 [b0,b2,b2,b2624] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2626 : P := certify 291817 19 5 [b0,b0,b0,b1,b1,b1,b3,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2627 : P := certify 24887321029 35 2 [b0,b0,b1,b1,b8,b24,b2626] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2628 : P := certify 4279136131753239833 62 3 [b0,b0,b0,b2625,b2627] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2629 : P := certify 155542661 28 2 [b0,b0,b2,b3,b3,b5,b9,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2630 : P := certify 11053036065049294753459639 84 13 [b0,b1,b1,b3,b4,b13,b15,b22,b27,b555,b69,b2629] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2631 : P := certify 71119 17 3 [b0,b1,b1,b1,b1,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2632 : P := certify 135433 18 5 [b0,b0,b0,b1,b1,b1,b1,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2633 : P := certify 399979 19 2 [b0,b1,b1,b1,b1,b1,b2570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2634 : P := certify 949631 20 7 [b0,b2,b4,b21,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2635 : P := certify 1899263 21 5 [b0,b2634] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2636 : P := certify 3618757 22 11 [b0,b0,b1,b1,b1,b1,b1,b1,b6,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2637 : P := certify 1747 11 2 [b0,b1,b1,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2638 : P := certify 27953 15 3 [b0,b0,b0,b0,b2637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2639 : P := certify 3913421 22 3 [b0,b0,b2,b3,b2638] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2640 : P := certify 27409 15 13 [b0,b0,b0,b0,b1,b472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2641 : P := certify 602999 20 11 [b0,b4,b2640] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2642 : P := certify 97685839 27 6 [b0,b1,b1,b1,b1,b2641] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2643 : P := certify 62873 16 3 [b0,b0,b0,b9,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2644 : P := certify 101854261 27 6 [b0,b0,b1,b1,b1,b1,b2,b2643] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2645 : P := certify 5503 13 3 [b0,b1,b3,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2646 : P := certify 66037 17 2 [b0,b0,b1,b2645] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2647 : P := certify 106979941 27 6 [b0,b0,b1,b1,b1,b1,b2,b2646] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2648 : P := certify 519787 19 2 [b0,b1,b1,b18,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2649 : P := certify 168410989 28 7 [b0,b0,b1,b1,b1,b1,b2648] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2650 : P := certify 3229 12 6 [b0,b0,b1,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2651 : P := certify 272010961 29 11 [b0,b0,b0,b0,b1,b1,b1,b1,b2,b5,b2650] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2652 : P := certify 7877 13 2 [b0,b0,b4,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2653 : P := certify 30493 15 6 [b0,b0,b1,b1,b3,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2654 : P := certify 1441160167 31 5 [b0,b1,b2652,b2653] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2655 : P := certify 3539 12 2 [b0,b9,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2656 : P := certify 7079 13 7 [b0,b2655] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2657 : P := certify 14159 14 13 [b0,b2656] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2658 : P := certify 4977454861 33 13 [b0,b0,b1,b1,b1,b1,b2,b3,b10,b2657] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2659 : P := certify 5449 13 7 [b0,b0,b0,b1,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2660 : P := certify 181963907 28 2 [b0,b16,b358,b2659] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2661 : P := certify 44744924731301 46 2 [b0,b0,b2,b2,b1054,b2660] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2662 : P := certify 2837879773 32 5 [b0,b0,b1,b3,b5,b5,b13,b2122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2663 : P := certify 191738508982973 48 2 [b0,b0,b3,b7,b27,b2662] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2664 : P := certify 9181 14 2 [b0,b0,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2665 : P := certify 12653 14 2 [b0,b0,b2509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2666 : P := certify 14561 14 6 [b0,b0,b0,b0,b0,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2667 : P := certify 89669 17 2 [b0,b0,b9,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2668 : P := certify 551443 20 3 [b0,b1,b94,b977] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2669 : P := certify 652237 20 2 [b0,b0,b1,b5,b11,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2670 : P := certify 703229 20 2 [b0,b0,b7,b7,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2671 : P := certify 1504073 21 3 [b0,b0,b0,b32,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2672 : P := certify 20492753 25 3 [b0,b0,b0,b0,b3,b6,b14,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2673 : P := certify 7726063 23 3 [b0,b1,b555,b549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2674 : P := certify 136565889589 37 2 [b0,b0,b1,b1,b176,b2673] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2675 : P := certify 10652139387943 44 6 [b0,b1,b5,b2674] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2676 : P := certify 6473 13 3 [b0,b0,b0,b240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2677 : P := certify 1097821317841 40 14 [b0,b0,b0,b0,b1,b2,b5,b7,b1954,b2676] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2678 : P := certify 59833457464970183 56 5 [b0,b3,b6,b32,b2677] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2679 : P := certify 27644251 25 2 [b0,b1,b2,b2,b2,b9,b10,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2680 : P := certify 136421 18 3 [b0,b0,b2,b7,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2681 : P := certify 19917467 25 2 [b0,b94,b2680] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2682 : P := certify 197773 18 2 [b0,b0,b1,b1255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2683 : P := certify 2220971 22 6 [b0,b2,b12,b2206] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2684 : P := certify 1199324341 31 2 [b0,b0,b1,b1,b1,b2,b2683] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2685 : P := certify 4618440943201902735074770153 92 5 [b0,b0,b0,b1,b3,b4,b8,b8,b2681,b2682,b2684] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2686 : P := certify 467795120187583723534280000348743236593 129 3 [b0,b0,b0,b0,b32,b2679,b2685] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2687 : P := certify 3631 12 15 [b0,b1,b2,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2688 : P := certify 268501 19 6 [b0,b0,b1,b2,b2,b2,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2689 : P := certify 326119 19 3 [b0,b1,b5,b11,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2690 : P := certify 340801 19 11 [b0,b0,b0,b0,b0,b0,b1,b2,b2,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2691 : P := certify 1532917 21 2 [b0,b0,b1,b1,b3,b3,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2692 : P := certify 2787601 22 7 [b0,b0,b0,b0,b1,b2,b2,b8,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2693 : P := certify 12323587 24 3 [b0,b1,b4,b17,b1420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2694 : P := certify 16361 14 3 [b0,b0,b0,b2,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2695 : P := certify 1374422167 31 3 [b0,b1,b1,b5,b225,b2694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2696 : P := certify 6947 13 2 [b0,b8,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2697 : P := certify 3173389601 32 6 [b0,b0,b0,b0,b0,b2,b2,b472,b2696] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2698 : P := certify 5637007 23 5 [b0,b1,b1,b1,b198,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2699 : P := certify 57892061891 36 2 [b0,b2,b5,b20,b2698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2700 : P := certify 32533 15 2 [b0,b0,b1,b2381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2701 : P := certify 206858673059 38 6 [b0,b7,b74,b184,b2700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2702 : P := certify 108393944682917 47 2 [b0,b0,b28,b2701] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2703 : P := certify 38281 16 14 [b0,b0,b0,b1,b2,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2704 : P := certify 77352196403 37 2 [b0,b5,b8,b10,b25,b2703] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2705 : P := certify 307201 19 14 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2706 : P := certify 100761929 27 3 [b0,b0,b0,b12,b2705] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2707 : P := certify 23708475798269 45 2 [b0,b0,b16,b803,b2706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2708 : P := certify 1754427209071907 51 2 [b0,b11,b2707] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2709 : P := certify 2985593557119740459502511463 92 5 [b0,b4,b2704,b2708] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2710 : P := certify 8527 14 5 [b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2711 : P := certify 13229 14 2 [b0,b0,b2070] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2712 : P := certify 27763 15 3 [b0,b1,b3,b558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2713 : P := certify 28591 15 3 [b0,b1,b2,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2714 : P := certify 65551 17 6 [b0,b1,b2,b2,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2715 : P := certify 145861 18 2 [b0,b0,b1,b2,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2716 : P := certify 13597 14 5 [b0,b0,b1,b4,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2717 : P := certify 244747 18 14 [b0,b1,b1,b2716] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2718 : P := certify 3506179 22 2 [b0,b1,b5,b20,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2719 : P := certify 7671890487207493 53 11 [b0,b0,b1,b1,b1,b1,b3,b5,b18,b90,b955,b975] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2720 : P := certify 11090285419154484485983 74 3 [b0,b1,b5,b13,b173,b2719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2721 : P := certify 1777 11 5 [b0,b0,b0,b0,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2722 : P := certify 8741 14 2 [b0,b0,b2,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2723 : P := certify 17539 15 3 [b0,b1,b11,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2724 : P := certify 72931 17 10 [b0,b1,b2,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2725 : P := certify 75431 17 19 [b0,b2,b7,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2726 : P := certify 2087 12 5 [b0,b3,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2727 : P := certify 175309 18 2 [b0,b0,b1,b3,b2726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2728 : P := certify 321679 19 3 [b0,b1,b1,b1,b3,b8,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2729 : P := certify 116131 17 2 [b0,b1,b2,b3,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2730 : P := certify 25781083 25 5 [b0,b1,b11,b2729] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2731 : P := certify 26295457 25 5 [b0,b0,b0,b0,b0,b1,b4,b11,b144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2732 : P := certify 319020217 29 5 [b0,b0,b0,b1,b11,b23,b465] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2733 : P := certify 616318177 30 5 [b0,b0,b0,b0,b0,b1,b11,b353,b941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2734 : P := certify 29161441 25 43 [b0,b0,b0,b0,b0,b1,b1,b2,b3,b4,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2735 : P := certify 194215197061 38 6 [b0,b0,b1,b1,b2,b11,b2734] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2736 : P := certify 44909 16 2 [b0,b0,b24,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2737 : P := certify 850217189 30 2 [b0,b0,b770,b2736] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2738 : P := certify 107775231312019 47 3 [b0,b1,b11,b472,b2737] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2739 : P := certify 18233 15 3 [b0,b0,b0,b13,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2740 : P := certify 38261 16 2 [b0,b0,b2,b1037] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2741 : P := certify 60763 16 3 [b0,b1,b5,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2742 : P := certify 684757 20 5 [b0,b0,b1,b1,b8,b209] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2743 : P := certify 21391 15 6 [b0,b1,b2,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2744 : P := certify 898423 20 3 [b0,b1,b3,b2743] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2745 : P := certify 8221 14 2 [b0,b0,b1,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2746 : P := certify 920753 20 3 [b0,b0,b0,b0,b3,b2745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2747 : P := certify 1598137 21 5 [b0,b0,b0,b1,b6,b1680] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2748 : P := certify 5849 13 3 [b0,b0,b0,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2749 : P := certify 701881 20 7 [b0,b0,b0,b1,b2,b2748] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2750 : P := certify 5388761565601 43 11 [b0,b0,b0,b0,b0,b1,b2,b2,b3,b632,b2749] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2751 : P := certify 18583 15 3 [b0,b1,b7,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2752 : P := certify 112303 17 3 [b0,b1,b1,b6,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2753 : P := certify 342379 19 3 [b0,b1,b1,b8,b209] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2754 : P := certify 2694380782801 42 17 [b0,b0,b0,b0,b1,b2,b2,b3,b632,b2749] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2755 : P := certify 7019 13 2 [b0,b4,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2756 : P := certify 147331 18 10 [b0,b1,b1,b2,b981] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2757 : P := certify 9143971 24 10 [b0,b1,b2,b4,b4,b4,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2758 : P := certify 3313 12 10 [b0,b0,b0,b0,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2759 : P := certify 99391 17 6 [b0,b1,b2,b2758] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2760 : P := certify 58937 16 3 [b0,b0,b0,b15,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2761 : P := certify 284989 19 6 [b0,b0,b1,b4,b6,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2762 : P := certify 1611479891519807 51 7 [b0,b3,b3,b4,b21,b2760,b2761] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2763 : P := certify 714893 20 2 [b0,b0,b171,b472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2764 : P := certify 72919087 27 3 [b0,b1,b6,b2763] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2765 : P := certify 3462881 22 3 [b0,b0,b0,b0,b0,b2,b8,b181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2766 : P := certify 18138570679 35 3 [b0,b1,b1,b1,b22,b2765] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2767 : P := certify 1269699947531 41 2 [b0,b2,b3,b2766] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2768 : P := certify 5042939439565996049162197 83 2 [b0,b0,b1,b1,b6,b21,b2764,b2767] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2769 : P := certify 10615729 24 7 [b0,b0,b0,b0,b1,b25,b2259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2770 : P := certify 6089 13 3 [b0,b0,b0,b686] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2771 : P := certify 3301 12 6 [b0,b0,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2772 : P := certify 4421 13 3 [b0,b0,b2,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2773 : P := certify 116749769 27 3 [b0,b0,b0,b2771,b2772] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2774 : P := certify 58141384963 36 2 [b0,b1,b90,b2773] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2775 : P := certify 4618076409858970740991 72 3 [b0,b1,b2,b3,b4,b833,b2770,b2774] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2776 : P := certify 193959209214076771121623 78 3 [b0,b1,b3,b2775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2777 : P := certify 14713 14 5 [b0,b0,b0,b1,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2778 : P := certify 19213 15 5 [b0,b0,b1,b61] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2779 : P := certify 1061573 21 2 [b0,b0,b12,b2676] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2780 : P := certify 11173 14 5 [b0,b0,b1,b3,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2781 : P := certify 28753 15 10 [b0,b0,b0,b0,b1,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2782 : P := certify 365910679 29 3 [b0,b1,b1,b3,b23,b2781] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2783 : P := certify 114718259662064021 57 2 [b0,b0,b2,b8,b17,b2780,b2782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2784 : P := certify 6101 13 2 [b0,b0,b2,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2785 : P := certify 80173 17 6 [b0,b0,b1,b1,b6,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2786 : P := certify 120473 17 3 [b0,b0,b0,b4,b11,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2787 : P := certify 12529193 24 3 [b0,b0,b0,b5,b2786] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2788 : P := certify 776809967 30 5 [b0,b10,b2787] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2789 : P := certify 2339 12 2 [b0,b3,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2790 : P := certify 26041 15 13 [b0,b0,b0,b1,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2791 : P := certify 40087 16 3 [b0,b1,b1,b6,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2792 : P := certify 15601 14 23 [b0,b0,b0,b0,b1,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2793 : P := certify 93607 17 3 [b0,b1,b2792] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2794 : P := certify 150332843 28 2 [b0,b4,b94,b2793] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2795 : P := certify 432853009 29 11 [b0,b0,b0,b0,b1,b3,b8,b20,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2796 : P := certify 179801 18 3 [b0,b0,b0,b2,b2,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2797 : P := certify 41354231 26 7 [b0,b2,b8,b2796] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2798 : P := certify 496250773 29 6 [b0,b0,b1,b2797] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2799 : P := certify 392038110671 39 7 [b0,b2,b20,b2798] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2800 : P := certify 15061 14 2 [b0,b0,b1,b2,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2801 : P := certify 6569 13 3 [b0,b0,b0,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2802 : P := certify 52553 16 3 [b0,b0,b0,b2801] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2803 : P := certify 1160839 21 3 [b0,b1,b1,b1,b3,b11,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2804 : P := certify 145171177264407947 58 2 [b0,b20,b2800,b2802,b2803] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2805 : P := certify 2969 12 3 [b0,b0,b0,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2806 : P := certify 5011 13 2 [b0,b1,b2,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2807 : P := certify 68743 17 3 [b0,b1,b1,b1,b7,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2808 : P := certify 659251 20 2 [b0,b1,b1,b2,b2,b2,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2809 : P := certify 1169873 21 5 [b0,b0,b0,b0,b4,b6,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2810 : P := certify 6377177 23 3 [b0,b0,b0,b5,b6,b1994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2811 : P := certify 2581647056203 42 2 [b0,b1,b25,b697,b2810] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2812 : P := certify 170388705709399 48 3 [b0,b1,b4,b2811] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2813 : P := certify 11467 14 5 [b0,b1,b1,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2814 : P := certify 14983 14 3 [b0,b1,b4,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2815 : P := certify 21997 15 7 [b0,b0,b1,b1,b5,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2816 : P := certify 26449 15 7 [b0,b0,b0,b0,b1,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2817 : P := certify 256057 18 11 [b0,b0,b0,b1,b14,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2818 : P := certify 5112661 23 10 [b0,b0,b1,b2,b3,b3,b11,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2819 : P := certify 1028263 20 3 [b0,b1,b6,b6,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2820 : P := certify 96656723 27 2 [b0,b14,b2819] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2821 : P := certify 21341 15 2 [b0,b0,b2,b4,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2822 : P := certify 1534179947851 41 10 [b0,b1,b1,b1,b2,b2,b4,b14,b24,b2821] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2823 : P := certify 12149 14 2 [b0,b0,b2063] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2824 : P := certify 141311 18 7 [b0,b2,b5,b290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2825 : P := certify 2556331 22 2 [b0,b1,b2,b3,b3,b11,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2826 : P := certify 99277 17 2 [b0,b0,b1,b1387] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2827 : P := certify 31570087 25 5 [b0,b1,b15,b2826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2828 : P := certify 18913 15 7 [b0,b0,b0,b0,b0,b1,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2829 : P := certify 184417 18 10 [b0,b0,b0,b0,b0,b1,b6,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2830 : P := certify 319541 19 2 [b0,b0,b2,b5,b1053] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2831 : P := certify 639083 20 2 [b0,b2830] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2832 : P := certify 7370903 23 7 [b0,b3,b4,b8,b767] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2833 : P := certify 4291501886467 42 2 [b0,b1,b8,b1244,b2832] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2834 : P := certify 1587855697992791 51 13 [b0,b2,b11,b2833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2835 : P := certify 7393 13 5 [b0,b0,b0,b0,b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2836 : P := certify 29573 15 2 [b0,b0,b2835] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2837 : P := certify 887191 20 3 [b0,b1,b2,b2836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2838 : P := certify 5323147 23 2 [b0,b1,b2837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2839 : P := certify 21292589 25 2 [b0,b0,b2838] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2840 : P := certify 57391363 26 5 [b0,b1,b1,b1,b3,b7,b17,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2841 : P := certify 7248808599285760001152755641 93 6 [b0,b0,b0,b2,b6,b11,b37,b43,b892,b2839,b2840] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2842 : P := certify 3947 12 2 [b0,b2224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2843 : P := certify 165313 18 5 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2844 : P := certify 3887047 22 17 [b0,b1,b1,b8,b12,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2845 : P := certify 22053551361011 45 2 [b0,b2,b5,b12,b172,b48,b2199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2846 : P := certify 16619 15 2 [b0,b3,b1320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2847 : P := certify 252997352221 38 2 [b0,b0,b1,b2,b392,b381,b2846] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2848 : P := certify 13194317913029593 54 10 [b0,b0,b0,b1,b12,b15,b2847] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2849 : P := certify 8641 14 17 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2850 : P := certify 155539 18 2 [b0,b1,b1,b2849] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2851 : P := certify 24721057583 35 5 [b0,b5,b1372,b2850] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2852 : P := certify 177722253954175633 58 5 [b0,b0,b0,b0,b1,b5,b12,b35,b2851] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2853 : P := certify 21750059 25 2 [b0,b4,b9,b94,b175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2854 : P := certify 391501063 29 3 [b0,b1,b1,b2853] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2855 : P := certify 1399 11 13 [b0,b1,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2856 : P := certify 2179643 22 2 [b0,b7,b12,b2855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2857 : P := certify 76470595013 37 3 [b0,b0,b3,b3,b224,b2856] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2858 : P := certify 59876638471663997639 66 13 [b0,b2854,b2857] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2859 : P := certify 1437039323319935943337 71 5 [b0,b0,b0,b1,b2858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2860 : P := certify 5501 13 2 [b0,b0,b2,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2861 : P := certify 10333 14 5 [b0,b0,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2862 : P := certify 41333 16 2 [b0,b0,b2861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2863 : P := certify 44171 16 2 [b0,b2,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2864 : P := certify 82657 17 10 [b0,b0,b0,b0,b0,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2865 : P := certify 570461 20 7 [b0,b0,b2,b4,b476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2866 : P := certify 2382953 22 5 [b0,b0,b0,b4,b5,b816] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2867 : P := certify 2829011 22 2 [b0,b2,b23,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2868 : P := certify 148665541 28 7 [b0,b0,b1,b2,b17,b165,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2869 : P := certify 11003 14 2 [b0,b2860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2870 : P := certify 20899 15 2 [b0,b1,b1,b1,b1,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2871 : P := certify 83597 17 2 [b0,b0,b2870] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2872 : P := certify 5518906747 33 2 [b0,b1,b2869,b2871] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2873 : P := certify 56625998353 36 5 [b0,b0,b0,b0,b1,b3,b4,b90,b64,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2874 : P := certify 41399 16 7 [b0,b3,b259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2875 : P := certify 82799 17 13 [b0,b2874] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2876 : P := certify 155907370639 38 3 [b0,b1,b1,b94,b1050,b2875] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2877 : P := certify 139201 18 21 [b0,b0,b0,b0,b0,b0,b1,b2,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2878 : P := certify 383165786209 39 7 [b0,b0,b0,b0,b0,b1,b15,b2327,b2877] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2879 : P := certify 3533 12 2 [b0,b0,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2880 : P := certify 14951 14 19 [b0,b2,b2,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2881 : P := certify 54133 16 5 [b0,b0,b1,b5,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2882 : P := certify 56737 16 10 [b0,b0,b0,b0,b0,b1,b1,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2883 : P := certify 235751 18 17 [b0,b2,b2,b2,b8,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2884 : P := certify 2563199 22 7 [b0,b4,b168,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2885 : P := certify 4036961 22 3 [b0,b0,b0,b0,b0,b2,b8,b952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2886 : P := certify 117851 17 2 [b0,b2,b2,b1318] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2887 : P := certify 8013869 23 2 [b0,b0,b6,b2886] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2888 : P := certify 275658839 29 7 [b0,b3,b5,b297,b1538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2889 : P := certify 1884103651 31 15 [b0,b1,b1,b2,b2,b4,b5,b7,b8,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2890 : P := certify 3853 12 2 [b0,b0,b1,b1,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2891 : P := certify 6043 13 5 [b0,b1,b7,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2892 : P := certify 616387 20 2 [b0,b1,b6,b2891] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2893 : P := certify 345767385170491 49 7 [b0,b1,b2,b8,b167,b2890,b2892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2894 : P := certify 2473813 22 2 [b0,b0,b1,b1,b4,b1670] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2895 : P := certify 1098372973 31 5 [b0,b0,b1,b11,b2894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2896 : P := certify 2646507710984041 52 13 [b0,b0,b0,b1,b1,b1,b2,b8,b22,b2895] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2897 : P := certify 8713 14 5 [b0,b0,b0,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2898 : P := certify 11617 14 10 [b0,b0,b0,b0,b0,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2899 : P := certify 27067 15 2 [b0,b1,b5,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2900 : P := certify 54217 16 5 [b0,b0,b0,b1,b1,b1,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2901 : P := certify 59467 16 2 [b0,b1,b4,b6,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2902 : P := certify 672827 20 2 [b0,b3,b4,b6,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2903 : P := certify 9170881 24 19 [b0,b0,b0,b0,b0,b0,b1,b2,b12,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2904 : P := certify 14015431 24 6 [b0,b1,b1,b1,b1,b2,b4,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2905 : P := certify 151871210317 38 2 [b0,b0,b1,b1,b3,b13,b2904] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2906 : P := certify 104003 17 2 [b0,b74,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2907 : P := certify 136243931 28 2 [b0,b2,b28,b2906] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2908 : P := certify 2663568851051 42 2 [b0,b2,b2,b6,b8,b2907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2909 : P := certify 642013 20 5 [b0,b0,b1,b3,b550] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2910 : P := certify 47543 16 5 [b0,b4,b419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2911 : P := certify 1141033 21 5 [b0,b0,b0,b1,b2910] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2912 : P := certify 86441846292623 47 5 [b0,b16,b2909,b2911] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2913 : P := certify 59561 16 3 [b0,b0,b0,b2,b1219] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2914 : P := certify 1548587 21 2 [b0,b5,b2913] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2915 : P := certify 2309 12 2 [b0,b0,b354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2916 : P := certify 2747711 22 7 [b0,b2,b3,b6,b2915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2917 : P := certify 862970652262943171 60 2 [b0,b2,b6,b1659,b2914,b2916] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2918 : P := certify 5881 13 31 [b0,b0,b0,b1,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2919 : P := certify 235241 18 3 [b0,b0,b0,b2,b2918] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2920 : P := certify 127973 17 2 [b0,b0,b5,b8,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2921 : P := certify 16124599 24 3 [b0,b1,b1,b3,b2920] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2922 : P := certify 386990377 29 5 [b0,b0,b0,b1,b2921] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2923 : P := certify 301852494061 39 2 [b0,b0,b1,b2,b5,b2922] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2924 : P := certify 178230287214063289511 68 11 [b0,b2,b464,b2919,b2923] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2925 : P := certify 582689 20 3 [b0,b0,b0,b0,b0,b28,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2926 : P := certify 64095791 26 7 [b0,b2,b4,b2925] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2927 : P := certify 7181151156516637 53 2 [b0,b0,b1,b1,b1,b5,b166,b72,b2926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2928 : P := certify 61676882198695257501367 76 5 [b0,b1,b1,b464,b1678,b2927] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2929 : P := certify 40429 16 14 [b0,b0,b1,b1,b184] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2930 : P := certify 2678551 22 3 [b0,b1,b2,b2,b3,b475] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2931 : P := certify 219647 18 15 [b0,b3,b9,b2327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2932 : P := certify 51397399 26 3 [b0,b1,b1,b5,b2931] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2933 : P := certify 200371782507468343957 68 2 [b0,b0,b1,b1,b2929,b2930,b2932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2934 : P := certify 12070396178249893039969681 84 13 [b0,b0,b0,b0,b1,b2,b464,b2933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2935 : P := certify 7433 13 3 [b0,b0,b0,b2086] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2936 : P := certify 14867 14 2 [b0,b2935] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2937 : P := certify 27109 15 7 [b0,b0,b1,b1,b1,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2938 : P := certify 5324441 23 3 [b0,b0,b0,b2,b4,b1160] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2939 : P := certify 8879971 24 3 [b0,b1,b2,b4,b19,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2940 : P := certify 11852623 24 33 [b0,b1,b1,b1,b24,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2941 : P := certify 816547 20 3 [b0,b1,b8,b17,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2942 : P := certify 218834597 28 2 [b0,b0,b18,b2941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2943 : P := certify 35573 16 2 [b0,b0,b2411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2944 : P := certify 10458463 24 3 [b0,b1,b3,b3,b2943] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2945 : P := certify 11148721559 34 19 [b0,b5,b12,b2944] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2946 : P := certify 153733 18 2 [b0,b0,b1,b8,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2947 : P := certify 4611991 23 3 [b0,b1,b2,b2946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2948 : P := certify 38316421229 36 2 [b0,b0,b10,b18,b2947] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2949 : P := certify 202621 18 10 [b0,b0,b1,b2,b4,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2950 : P := certify 520330729 29 11 [b0,b0,b0,b1,b164,b2949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2951 : P := certify 407939291537 39 3 [b0,b0,b0,b0,b3,b3,b2950] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2952 : P := certify 3630047 22 7 [b0,b3,b9,b75] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2953 : P := certify 29040377 25 3 [b0,b0,b0,b2952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2954 : P := certify 4008849802589 42 2 [b0,b0,b1524,b2953] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2955 : P := certify 646433 20 3 [b0,b0,b0,b0,b0,b1888] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2956 : P := certify 173021 18 2 [b0,b0,b2,b12,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2957 : P := certify 346043 19 2 [b0,b2956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2958 : P := certify 49212595216181 46 2 [b0,b0,b2,b4,b2955,b2957] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2959 : P := certify 2707 12 2 [b0,b1,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2960 : P := certify 21467 15 2 [b0,b887] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2961 : P := certify 24169 15 11 [b0,b0,b0,b1,b7,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2962 : P := certify 18401 15 3 [b0,b0,b0,b0,b0,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2963 : P := certify 2024111 21 11 [b0,b2,b4,b2962] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2964 : P := certify 54331 16 2 [b0,b1,b2,b617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2965 : P := certify 30968671 25 3 [b0,b1,b2,b7,b2964] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2966 : P := certify 1377169 21 11 [b0,b0,b0,b0,b1,b5,b505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2967 : P := certify 57841099 26 7 [b0,b1,b3,b2966] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2968 : P := certify 81208902997 37 5 [b0,b0,b1,b1,b1,b5,b2967] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2969 : P := certify 252401 18 3 [b0,b0,b0,b0,b2,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2970 : P := certify 14177 14 3 [b0,b0,b0,b0,b0,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2971 : P := certify 1000527599 30 7 [b0,b3,b19,b19,b2970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2972 : P := certify 140073863861 38 2 [b0,b0,b2,b3,b2971] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2973 : P := certify 3747607031112307667 62 2 [b0,b15,b2969,b2972] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2974 : P := certify 6011 13 2 [b0,b2,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2975 : P := certify 42169 16 11 [b0,b0,b0,b1,b3,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2976 : P := certify 268069 19 6 [b0,b0,b1,b21,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2977 : P := certify 13471643 24 2 [b0,b13,b556,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2978 : P := certify 188603003 28 2 [b0,b3,b2977] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2979 : P := certify 174281 18 3 [b0,b0,b0,b2,b2253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2980 : P := certify 1455623821 31 10 [b0,b0,b1,b1,b2,b3,b7,b12,b2233] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2981 : P := certify 2423 12 5 [b0,b3,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2982 : P := certify 5479 13 3 [b0,b1,b4,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2983 : P := certify 131497 18 5 [b0,b0,b0,b1,b2982] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2984 : P := certify 16397149913 34 3 [b0,b0,b0,b4,b5,b25,b2983] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2985 : P := certify 10207850734459315133257 74 5 [b0,b0,b0,b1,b10,b26,b235,b955,b2984] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2986 : P := certify 61247104406755890799543 76 3 [b0,b1,b2985] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2987 : P := certify 1187213871820556187258341513 90 3 [b0,b0,b0,b2981,b2986] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2988 : P := certify 35616416154616685617750245391 95 33 [b0,b1,b2,b2987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2989 : P := certify 252359902034571016856214298851708529738525821631 158 3 [b0,b1,b2,b3,b3,b7,b2979,b2980,b2988] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2990 : P := certify 14221 14 2 [b0,b0,b1,b1,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2991 : P := certify 2350291 22 17 [b0,b1,b2,b207,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2992 : P := certify 15716917 24 2 [b0,b0,b1,b1,b1,b1,b224,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2993 : P := certify 852133201 30 17 [b0,b0,b0,b0,b1,b2,b2,b207,b2471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2994 : P := certify 5688127 23 3 [b0,b1,b1,b13,b975] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2995 : P := certify 193396319 28 7 [b0,b6,b2994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2996 : P := certify 60726444167 36 5 [b0,b207,b2995] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2997 : P := certify 5431 13 3 [b0,b1,b2,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2998 : P := certify 242483 18 2 [b0,b10,b340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2999 : P := certify 1654058017289 41 3 [b0,b0,b0,b207,b2997,b2998] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3000 : P := certify 158138191 28 6 [b0,b1,b1,b1,b2,b3,b3,b652] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3001 : P := certify 2134387368610417 51 11 [b0,b0,b0,b0,b1,b1,b1,b207,b166,b3000] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3002 : P := certify 44272187 26 7 [b0,b3,b3,b169,b1817] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3003 : P := certify 17751783757817897 54 5 [b0,b0,b0,b6,b21,b207,b167,b3002] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3004 : P := certify 128831 17 17 [b0,b2,b5,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3005 : P := certify 5078518021 33 2 [b0,b0,b1,b1,b1,b2,b94,b3004] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3006 : P := certify 96833299198971305921 67 3 [b0,b0,b0,b0,b0,b0,b2,b8,b9,b207,b395,b3005] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3007 : P := certify 190207 18 5 [b0,b1,b1,b987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3008 : P := certify 1595071 21 6 [b0,b1,b1,b2,b11,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3009 : P := certify 47852131 26 10 [b0,b1,b2,b3008] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3010 : P := certify 26951 15 7 [b0,b2,b2,b3,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3011 : P := certify 2287 12 19 [b0,b1,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3012 : P := certify 672379 20 3 [b0,b1,b3,b3,b3011] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3013 : P := certify 72616933 27 2 [b0,b0,b1,b1,b1,b3012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3014 : P := certify 188995801 28 19 [b0,b0,b0,b1,b2,b2,b3,b6,b1837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3015 : P := certify 51458930314799373328804327 86 5 [b0,b1,b1,b16,b28,b3010,b3013,b3014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3016 : P := certify 205835721259197493315217309 88 2 [b0,b0,b3015] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3017 : P := certify 411671442518394986630434619 89 2 [b0,b3016] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3018 : P := certify 277274697228758324898273568634972630417303 138 5 [b0,b11,b3007,b3009,b3017] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3019 : P := certify 41969 16 3 [b0,b0,b0,b0,b13,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3020 : P := certify 83939 17 2 [b0,b3019] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3021 : P := certify 117763 17 2 [b0,b1,b7,b385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3022 : P := certify 6359203 23 2 [b0,b1,b1,b1,b3021] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3023 : P := certify 14972003 24 2 [b0,b6,b439,b981] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3024 : P := certify 14081 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3025 : P := certify 1436263 21 3 [b0,b1,b6,b3024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3026 : P := certify 17235157 25 2 [b0,b0,b1,b3025] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3027 : P := certify 2383 12 5 [b0,b1,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3028 : P := certify 94180927 27 3 [b0,b1,b3,b181,b3027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3029 : P := certify 13003 14 5 [b0,b1,b4,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3030 : P := certify 267647 19 5 [b0,b96,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3031 : P := certify 6960427883 33 2 [b0,b3029,b3030] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3032 : P := certify 47690295073 36 10 [b0,b0,b0,b0,b0,b1,b3,b3,b198,b995] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3033 : P := certify 33529 16 7 [b0,b0,b0,b1,b4,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3034 : P := certify 62498057 26 3 [b0,b0,b0,b174,b3033] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3035 : P := certify 1124965027 31 2 [b0,b1,b1,b3034] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3036 : P := certify 450479 19 7 [b0,b3,b8,b2855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3037 : P := certify 900959 20 11 [b0,b3036] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3038 : P := certify 82318821913 37 5 [b0,b0,b0,b1,b1,b1,b1,b1,b14,b3037] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3039 : P := certify 83383 17 3 [b0,b1,b5,b551] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3040 : P := certify 333533 19 2 [b0,b0,b3039] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3041 : P := certify 4669463 23 7 [b0,b3,b3040] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3042 : P := certify 71302700011 37 3 [b0,b1,b2,b48,b3041] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3043 : P := certify 1283448600199 41 3 [b0,b1,b1,b3042] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3044 : P := certify 478984758894344812220621836365002471 119 14 [b0,b2,b5,b10,b3035,b3038,b3043] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3045 : P := certify 57478171067321377466474620363800296521 126 11 [b0,b0,b0,b1,b2,b3044] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3046 : P := certify 3319 12 6 [b0,b1,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3047 : P := certify 6599 13 13 [b0,b1479] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3048 : P := certify 13241 14 3 [b0,b0,b0,b2,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3049 : P := certify 14341 14 2 [b0,b0,b1,b2,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3050 : P := certify 135607 18 3 [b0,b1,b22,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3051 : P := certify 622577 20 3 [b0,b0,b0,b0,b353,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3052 : P := certify 45341 16 2 [b0,b0,b2,b563] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3053 : P := certify 95707 17 2 [b0,b1,b1,b5,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3054 : P := certify 26036706523 35 5 [b0,b1,b3052,b3053] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3055 : P := certify 31253 15 2 [b0,b0,b5,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3056 : P := certify 893350303396801 50 7 [b0,b0,b0,b0,b0,b0,b1,b2,b2,b103,b222,b3055] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3057 : P := certify 76274248904018869381 67 2 [b0,b0,b1,b2,b800,b3056] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3058 : P := certify 1147621 21 6 [b0,b0,b1,b2,b10,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3059 : P := certify 445789 19 10 [b0,b0,b1,b1,b3,b9,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3060 : P := certify 4133 13 2 [b0,b0,b385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3061 : P := certify 340721180537 39 3 [b0,b0,b0,b4,b12,b94,b171,b3060] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3062 : P := certify 772843 20 2 [b0,b1,b3,b2962] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3063 : P := certify 1362421 21 10 [b0,b0,b1,b1,b1,b1,b2,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3064 : P := certify 1886207025941644529 61 3 [b0,b0,b0,b0,b24,b290,b3062,b3063] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3065 : P := certify 22502449819483819230971 75 2 [b0,b2,b1659,b3064] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3066 : P := certify 1729586057112292441473210838016372059864829552367799 171 3 [b0,b1,b1,b4,b6,b28,b3058,b3059,b3061,b3065] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3067 : P := certify 116868129879077600270344856324766260085066532853492178431 187 11 [b0,b2,b9,b174,b3066] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3068 : P := certify 2689 12 19 [b0,b0,b0,b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3069 : P := certify 9433 14 5 [b0,b0,b0,b1,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3070 : P := certify 49597 16 5 [b0,b0,b1,b3060] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3071 : P := certify 274177 19 5 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3072 : P := certify 6700417 23 5 [b0,b0,b0,b0,b0,b0,b0,b1,b921] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3073 : P := certify 61933 16 5 [b0,b0,b1,b5,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3074 : P := certify 9537683 24 2 [b0,b3,b4,b3073] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3075 : P := certify 73351 17 3 [b0,b1,b1,b2,b2,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3076 : P := certify 733511 20 7 [b0,b2,b3075] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3077 : P := certify 382892743 29 3 [b0,b1,b1,b9,b3076] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3078 : P := certify 55171 16 10 [b0,b1,b1,b2,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3079 : P := certify 33601456183 35 5 [b0,b1,b3,b6,b46,b3078] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3080 : P := certify 16657 15 5 [b0,b0,b0,b0,b1,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3081 : P := certify 166571 18 2 [b0,b2,b3080] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3082 : P := certify 2998279 22 3 [b0,b1,b1,b3081] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3083 : P := certify 67280421310721 46 3 [b0,b0,b0,b0,b0,b0,b0,b0,b2,b14,b38,b3082] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3084 : P := certify 6905231 23 11 [b0,b2,b6,b165,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3085 : P := certify 1953631144736723 51 5 [b0,b4,b9,b393,b304,b3084] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3086 : P := certify 52673 16 3 [b0,b0,b0,b0,b0,b0,b2570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3087 : P := certify 1896229 21 2 [b0,b0,b1,b1,b3086] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3088 : P := certify 18533742247 35 6 [b0,b1,b1,b1,b30,b3087] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3089 : P := certify 116503103764643 47 2 [b0,b3,b299,b3088] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3090 : P := certify 59649589127497217 56 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b3089] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3091 : P := certify 12497 14 3 [b0,b0,b0,b0,b4,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3092 : P := certify 6939437 23 2 [b0,b0,b3,b198,b474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3093 : P := certify 55515497 26 3 [b0,b0,b0,b3092] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3094 : P := certify 733803839347 40 2 [b0,b1,b637,b3093] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3095 : P := certify 5704689200685129054721 73 21 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b2,b3091,b3094] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3096 : P := certify 15919 14 6 [b0,b1,b3,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3097 : P := certify 24631 15 3 [b0,b1,b2,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3098 : P := certify 20394469 25 11 [b0,b0,b1,b1,b8,b3097] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3099 : P := certify 107963657 27 3 [b0,b0,b0,b8,b17,b1252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3100 : P := certify 647781943 30 3 [b0,b1,b3099] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3101 : P := certify 5604609370837 43 6 [b0,b0,b1,b3,b24,b3100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3102 : P := certify 10815642767013732721285462409 94 3 [b0,b0,b0,b1451,b3096,b3098,b3101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3103 : P := certify 24799 15 6 [b0,b1,b3060] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3104 : P := certify 97789 17 2 [b0,b0,b1,b9,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3105 : P := certify 137089 18 11 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3106 : P := certify 22397 15 2 [b0,b0,b4,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3107 : P := certify 671911 20 3 [b0,b1,b2,b3106] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3108 : P := certify 1238411 21 6 [b0,b2,b16,b893] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3109 : P := certify 46589 16 2 [b0,b0,b7,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3110 : P := certify 93179 17 2 [b0,b3109] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3111 : P := certify 1863581 21 2 [b0,b0,b2,b3110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3112 : P := certify 3350209 22 13 [b0,b0,b0,b0,b0,b0,b1,b921] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3113 : P := certify 209267 18 2 [b0,b7,b2007] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3114 : P := certify 28878847 25 3 [b0,b1,b8,b3113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3115 : P := certify 68855443 27 2 [b0,b1,b638,b68] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3116 : P := certify 242297857 28 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b17,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3117 : P := certify 3740221981231 42 13 [b0,b1,b2,b3,b8,b14,b2855,b1597] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3118 : P := certify 15643 14 5 [b0,b1,b1,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3119 : P := certify 57457 16 5 [b0,b0,b0,b0,b1,b1,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3120 : P := certify 13562889751591 44 6 [b0,b1,b2,b548,b3118,b3119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3121 : P := certify 933019 20 3 [b0,b1,b8,b1653] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3122 : P := certify 39929 16 3 [b0,b0,b0,b3,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3123 : P := certify 1677019 21 2 [b0,b1,b3,b3122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3124 : P := certify 324942424281449593 59 5 [b0,b0,b0,b1,b6,b48,b3121,b3123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3125 : P := certify 407477800048937789623 69 3 [b0,b1,b4,b7,b3124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3126 : P := certify 1607 11 5 [b0,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3127 : P := certify 740693 20 2 [b0,b0,b8,b90,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3128 : P := certify 85213 17 6 [b0,b0,b1,b1,b1,b1,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3129 : P := certify 511279 19 13 [b0,b1,b3128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3130 : P := certify 21473719 25 3 [b0,b1,b3,b3129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3131 : P := certify 3686727807494957756423 72 5 [b0,b12,b3126,b561,b3127,b3130] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3132 : P := certify 13709 14 2 [b0,b0,b8,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3133 : P := certify 71699 17 2 [b0,b4,b1828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3134 : P := certify 335021 19 2 [b0,b0,b2,b3,b894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3135 : P := certify 4933 13 2 [b0,b0,b1,b1,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3136 : P := certify 1440437 21 2 [b0,b0,b94,b3135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3137 : P := certify 1229561 21 3 [b0,b0,b0,b2,b16,b590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3138 : P := certify 2459123 22 2 [b0,b3137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3139 : P := certify 2714377 22 5 [b0,b0,b0,b1,b3,b164,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3140 : P := certify 344173 19 2 [b0,b0,b1,b8,b9,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3141 : P := certify 5506769 23 3 [b0,b0,b0,b0,b3140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3142 : P := certify 11013539 24 2 [b0,b3141] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3143 : P := certify 93617891 27 2 [b0,b2,b14,b198,b1050] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3144 : P := certify 36109 16 2 [b0,b0,b1,b1,b6,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3145 : P := certify 54167 16 5 [b0,b3,b15,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3146 : P := certify 105619474963 37 2 [b0,b1,b1,b1,b3144,b3145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3147 : P := certify 12040620145783 44 3 [b0,b1,b7,b3146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3148 : P := certify 35977 16 10 [b0,b0,b0,b1,b263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3149 : P := certify 143909 18 2 [b0,b0,b3148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3150 : P := certify 130069 17 2 [b0,b0,b1,b1,b1567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3151 : P := certify 143977 18 5 [b0,b0,b0,b1,b3,b668] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3152 : P := certify 4319311 23 3 [b0,b1,b2,b3151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3153 : P := certify 161698588048024463 58 5 [b0,b3149,b3150,b3152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3154 : P := certify 153613658645623239851 68 2 [b0,b2,b2,b7,b3153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3155 : P := certify 11503 14 3 [b0,b1,b1,b1,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3156 : P := certify 55837 16 5 [b0,b0,b1,b1,b1,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3157 : P := certify 240073 18 5 [b0,b0,b0,b1,b3,b834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3158 : P := certify 351121 19 29 [b0,b0,b0,b0,b1,b2,b3,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3159 : P := certify 730399 20 6 [b0,b1,b7,b13,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3160 : P := certify 35569 16 11 [b0,b0,b0,b0,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3161 : P := certify 41544593 26 3 [b0,b0,b0,b0,b94,b3160] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3162 : P := certify 498535117 29 2 [b0,b0,b1,b3161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3163 : P := certify 4058036683 32 2 [b0,b1,b3,b7,b14,b34,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3164 : P := certify 38791 16 6 [b0,b1,b1,b2,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3165 : P := certify 387911 19 17 [b0,b2,b3164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3166 : P := certify 775823 20 5 [b0,b3165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3167 : P := certify 246848258849 38 3 [b0,b0,b0,b0,b0,b17,b96,b3166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3168 : P := certify 9071791 24 7 [b0,b1,b2,b3,b5,b1644] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3169 : P := certify 16753783618801 44 7 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b2,b2,b7,b3168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3170 : P := certify 702773 20 2 [b0,b0,b3,b7,b473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3171 : P := certify 192971705688577 48 10 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b505,b3170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3172 : P := certify 382021 19 6 [b0,b0,b1,b2,b955] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3173 : P := certify 39443 16 2 [b0,b5,b11,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3174 : P := certify 236659 18 10 [b0,b1,b3173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3175 : P := certify 952315817 30 3 [b0,b0,b0,b548,b3174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3176 : P := certify 3712990163251158343 62 5 [b0,b1,b1,b1,b1,b1,b1,b3,b3172,b3175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3177 : P := certify 27919 15 3 [b0,b1,b1,b1,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3178 : P := certify 71483 17 2 [b0,b24,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3179 : P := certify 428899 19 3 [b0,b1,b3178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3180 : P := certify 435973 19 6 [b0,b0,b1,b14,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3181 : P := certify 829097 20 3 [b0,b0,b0,b11,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3182 : P := certify 14929 14 7 [b0,b0,b0,b0,b1,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3183 : P := certify 1074889 21 11 [b0,b0,b0,b1,b1,b3182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3184 : P := certify 8040889 23 11 [b0,b0,b0,b1,b1,b9,b897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3185 : P := certify 10103633 24 3 [b0,b0,b0,b0,b3,b4,b16,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3186 : P := certify 260329 18 7 [b0,b0,b0,b1,b1952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3187 : P := certify 93718441 27 14 [b0,b0,b0,b1,b1,b2,b3186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3188 : P := certify 24421 15 7 [b0,b0,b1,b2,b4,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3189 : P := certify 1082128357507 40 5 [b0,b1,b3,b3,b8,b483,b3188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3190 : P := certify 4289 13 3 [b0,b0,b0,b0,b0,b0,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3191 : P := certify 46061 16 2 [b0,b0,b2,b3,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3192 : P := certify 561313 20 5 [b0,b0,b0,b0,b0,b1,b1,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3193 : P := certify 46859221 26 2 [b0,b0,b1,b1,b2,b3186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3194 : P := certify 3079 12 6 [b0,b1,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3195 : P := certify 20857 15 10 [b0,b0,b0,b1,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3196 : P := certify 21589 15 2 [b0,b0,b1,b3,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3197 : P := certify 23429611 25 3 [b0,b1,b1,b2,b3186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3198 : P := certify 44953 16 5 [b0,b0,b0,b1,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3199 : P := certify 415365721 29 17 [b0,b0,b0,b1,b2,b3,b4,b3198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3200 : P := certify 23563 15 2 [b0,b1,b1,b3,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3201 : P := certify 2252127523412251 52 7 [b0,b1,b1,b1,b2,b2,b2,b4,b244,b1220,b3200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3202 : P := certify 29527 15 3 [b0,b1,b3,b7,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3203 : P := certify 69233797 27 5 [b0,b0,b1,b1,b7,b27,b586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3204 : P := certify 6781965931002463 53 5 [b0,b1,b12,b176,b633,b3203] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3205 : P := certify 2048568835297380486760231 81 6 [b0,b1,b2,b4,b10,b3202,b3204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3206 : P := certify 1076077 21 2 [b0,b0,b1,b1,b19,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3207 : P := certify 269012251 29 2 [b0,b1,b1,b2,b2,b2,b5,b6,b2327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3208 : P := certify 5466328940321 43 3 [b0,b0,b0,b0,b0,b2,b27,b3207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3209 : P := certify 36334769 26 3 [b0,b0,b0,b0,b908,b2224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3210 : P := certify 76499749 27 6 [b0,b0,b1,b1,b1,b5,b8,b8,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3211 : P := certify 95229120272284329061 67 2 [b0,b0,b1,b2,b472,b3209,b3210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3212 : P := certify 117371 17 7 [b0,b2,b4,b4,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3213 : P := certify 49201 16 7 [b0,b0,b0,b0,b1,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3214 : P := certify 10332211 24 2 [b0,b1,b2,b3,b3213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3215 : P := certify 88460513 27 5 [b0,b0,b0,b0,b0,b3,b501,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3216 : P := certify 68899 17 2 [b0,b1,b1355] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3217 : P := certify 9923 14 2 [b0,b4,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3218 : P := certify 471179 19 2 [b0,b8,b1862] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3219 : P := certify 18702036869 35 2 [b0,b0,b3217,b3218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3220 : P := certify 10308413105897849 54 3 [b0,b0,b0,b3216,b3219] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3221 : P := certify 34061 16 2 [b0,b0,b2,b5,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3222 : P := certify 1280789 21 2 [b0,b0,b22,b2771] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3223 : P := certify 192118351 28 3 [b0,b1,b2,b2,b3222] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3224 : P := certify 521024967913 39 11 [b0,b0,b0,b1,b26,b3223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3225 : P := certify 2175164223297481396248733 81 5 [b0,b0,b1,b1,b297,b411,b3221,b3224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3226 : P := certify 11054184582797800455736061107 94 3 [b0,b1,b3,b4,b4,b3225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3227 : P := certify 37991 16 7 [b0,b2,b9,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3228 : P := certify 75983 17 5 [b0,b3227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3229 : P := certify 190699 18 2 [b0,b1,b11,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3230 : P := certify 154826229713 38 5 [b0,b0,b0,b0,b3,b4,b432,b3229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3231 : P := certify 309652459427 39 2 [b0,b3230] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3232 : P := certify 273399736511044418098908817 88 10 [b0,b0,b0,b0,b1,b1,b14,b20,b24,b167,b3228,b3231] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3233 : P := certify 1786393878363164227858270210279 101 3 [b0,b1,b1,b1,b4,b4,b3232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3234 : P := certify 55633 16 5 [b0,b0,b0,b0,b1,b7,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3235 : P := certify 70621 17 6 [b0,b0,b1,b2,b4,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3236 : P := certify 4914473 23 3 [b0,b0,b0,b33,b255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3237 : P := certify 18649457 25 3 [b0,b0,b0,b0,b3,b94,b310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3238 : P := certify 5039 13 11 [b0,b4,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3239 : P := certify 1205662351567 41 3 [b0,b1,b6,b8,b20,b1579,b3238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3240 : P := certify 210365628463 38 3 [b0,b1,b1,b4,b11,b1417,b1484] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3241 : P := certify 1262193770779 41 2 [b0,b1,b3240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3242 : P := certify 4507 13 2 [b0,b1,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3243 : P := certify 16747 15 2 [b0,b1,b313] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3244 : P := certify 164845544137 38 5 [b0,b0,b0,b1,b3,b5,b3242,b3243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3245 : P := certify 9561041559947 44 2 [b0,b9,b3244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3246 : P := certify 38977 16 5 [b0,b0,b0,b0,b0,b0,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3247 : P := certify 110532535681 37 11 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b3,b167,b3246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3248 : P := certify 33909171296217181 55 2 [b0,b0,b1,b2,b568,b3247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3249 : P := certify 235099 18 2 [b0,b1,b1,b11,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3250 : P := certify 2898300473 32 3 [b0,b0,b0,b8,b18,b3249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3251 : P := certify 67035835028187281 56 3 [b0,b0,b0,b0,b2,b28,b505,b3250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3252 : P := certify 231809917527471617699 68 2 [b0,b3,b5,b7,b3251] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3253 : P := certify 463619835054943235399 69 11 [b0,b3252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3254 : P := certify 8345157030988978237183 73 3 [b0,b1,b1,b3253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3255 : P := certify 37201708625305146303973352041 95 19 [b0,b0,b0,b1,b1,b2,b3,b9,b17,b3254] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3256 : P := certify 3673 12 5 [b0,b0,b0,b1,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3257 : P := certify 25169 15 3 [b0,b0,b0,b0,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3258 : P := certify 27817 15 5 [b0,b0,b0,b1,b7,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3259 : P := certify 35311 16 11 [b0,b1,b2,b4,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3260 : P := certify 56489 16 3 [b0,b0,b0,b8,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3261 : P := certify 62497 16 10 [b0,b0,b0,b0,b0,b1,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3262 : P := certify 77489 17 3 [b0,b0,b0,b0,b9,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3263 : P := certify 6197 13 2 [b0,b0,b1148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3264 : P := certify 161123 18 2 [b0,b5,b3263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3265 : P := certify 322247 19 5 [b0,b3264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3266 : P := certify 17881789 25 2 [b0,b0,b1,b94,b29,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3267 : P := certify 223002433 28 5 [b0,b0,b0,b0,b0,b0,b1,b1,b31,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3268 : P := certify 3929 12 3 [b0,b0,b0,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3269 : P := certify 172877 18 2 [b0,b0,b4,b3268] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3270 : P := certify 41657479183 36 5 [b0,b1,b1,b4,b620,b3269] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3271 : P := certify 826069 20 2 [b0,b0,b1,b8,b12,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3272 : P := certify 796753463329 40 7 [b0,b0,b0,b0,b0,b1,b1,b6,b64,b3271] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3273 : P := certify 21277 15 6 [b0,b0,b1,b1,b1,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3274 : P := certify 15532211 24 2 [b0,b2,b94,b3273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3275 : P := certify 1146277171801 41 7 [b0,b0,b0,b1,b1,b2,b2,b12,b3274] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3276 : P := certify 4007 12 5 [b0,b562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3277 : P := certify 32057 15 3 [b0,b0,b0,b3276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3278 : P := certify 8847733 24 5 [b0,b0,b1,b8,b3277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3279 : P := certify 97609007 27 5 [b0,b4,b4,b74,b2959] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3280 : P := certify 6268703933840364033151 73 15 [b0,b1,b2,b2,b3,b10,b134,b3278,b3279] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3281 : P := certify 940019 20 2 [b0,b21,b1682] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3282 : P := certify 64666743987343 46 3 [b0,b1,b3,b171,b704,b3281] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3283 : P := certify 378428804431424484082633 79 13 [b0,b0,b0,b1,b1,b3,b10,b11,b15,b31,b3282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3284 : P := certify 4177 13 5 [b0,b0,b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3285 : P := certify 6781 13 2 [b0,b0,b1,b2,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3286 : P := certify 18433 15 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3287 : P := certify 24061 15 10 [b0,b0,b1,b2,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3288 : P := certify 24841 15 14 [b0,b0,b0,b1,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3289 : P := certify 31249 15 23 [b0,b0,b0,b0,b1,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3290 : P := certify 518587 19 2 [b0,b1,b7,b1263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3291 : P := certify 2074349 21 2 [b0,b0,b3290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3292 : P := certify 151937 18 3 [b0,b0,b0,b0,b0,b0,b0,b1320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3293 : P := certify 153152497 28 5 [b0,b0,b0,b0,b1,b1,b3,b3292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3294 : P := certify 299731 19 2 [b0,b1,b2,b22,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3295 : P := certify 3596773 22 2 [b0,b0,b1,b3294] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3296 : P := certify 302128933 29 2 [b0,b0,b1,b3,b3295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3297 : P := certify 6764393 23 3 [b0,b0,b0,b8,b22,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3298 : P := certify 3085469636663 42 5 [b0,b3,b10,b101,b3297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3299 : P := certify 51871 16 7 [b0,b1,b2,b3,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3300 : P := certify 9857737155463 44 5 [b0,b1,b3,b9,b11,b1271,b3299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3301 : P := certify 8719 14 3 [b0,b1,b1317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3302 : P := certify 680083 20 3 [b0,b1,b5,b3301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3303 : P := certify 681443167 30 3 [b0,b1,b353,b3302] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3304 : P := certify 179900996089 38 7 [b0,b0,b0,b1,b4,b3303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3305 : P := certify 3145389015620077 52 2 [b0,b0,b1,b10,b14,b3304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3306 : P := certify 123341 17 3 [b0,b0,b2,b3,b951] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3307 : P := certify 3550740709 32 7 [b0,b0,b1,b2279,b3306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3308 : P := certify 16313904647 34 5 [b0,b5,b8,b394,b2559] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3309 : P := certify 19810844310673733755267 75 5 [b0,b1,b1,b7,b3307,b3308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3310 : P := certify 328017025014102923449988663752960080886511412965881 168 23 [b0,b0,b0,b1,b1,b2,b3,b3,b5,b9,b13,b164,b26,b27,b555,b834,b69,b1599,b3309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3311 : P := certify 4919 13 13 [b0,b1054] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3312 : P := certify 9839 14 7 [b0,b3311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3313 : P := certify 12421 14 7 [b0,b0,b1,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3314 : P := certify 13829 14 2 [b0,b0,b269] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3315 : P := certify 2843 12 2 [b0,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3316 : P := certify 153523 18 3 [b0,b1,b1,b1,b3315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3317 : P := certify 45013 16 2 [b0,b0,b1,b4,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3318 : P := certify 180053 18 2 [b0,b0,b3317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3319 : P := certify 46181 16 2 [b0,b0,b2,b2915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3320 : P := certify 92363 17 2 [b0,b3319] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3321 : P := certify 554179 20 2 [b0,b1,b3320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3322 : P := certify 721207 20 3 [b0,b1,b1,b24,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3323 : P := certify 1572694507810039 51 3 [b0,b1,b10,b14,b3304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3324 : P := certify 4524167363 33 2 [b0,b4,b5,b18,b224,b1555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3325 : P := certify 1411181 21 2 [b0,b0,b2,b11,b348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3326 : P := certify 49603 16 3 [b0,b1,b3,b186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3327 : P := certify 5153 13 5 [b0,b0,b0,b0,b0,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3328 : P := certify 68867124217 37 5 [b0,b0,b0,b1,b4,b8,b10,b19,b3327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3329 : P := certify 752016224236259541004837 80 2 [b0,b0,b1,b5,b3325,b3326,b3328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3330 : P := certify 20413483548817050099668662683208987 114 3 [b0,b1,b3324,b3329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3331 : P := certify 17841384621666101787110411185124654639 124 17 [b0,b7,b8,b3330] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3332 : P := certify 2741 12 2 [b0,b0,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3333 : P := certify 5483 13 2 [b0,b3332] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3334 : P := certify 6211 13 2 [b0,b1,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3335 : P := certify 13633 14 5 [b0,b0,b0,b0,b0,b0,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3336 : P := certify 32377 15 5 [b0,b0,b0,b1,b7,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3337 : P := certify 131101 18 17 [b0,b0,b1,b2,b2,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3338 : P := certify 160969 18 11 [b0,b0,b0,b1,b7,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3339 : P := certify 525313 20 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3340 : P := certify 1212847 21 5 [b0,b1,b7,b2414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3341 : P := certify 10037641 24 14 [b0,b0,b0,b1,b2,b174,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3342 : P := certify 742193 20 3 [b0,b0,b0,b0,b4,b1271] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3343 : P := certify 1484387 21 2 [b0,b3342] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3344 : P := certify 83125673 27 5 [b0,b0,b0,b3,b3343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3345 : P := certify 7331 13 2 [b0,b2,b177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3346 : P := certify 43987 16 2 [b0,b1,b3345] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3347 : P := certify 175949 18 2 [b0,b0,b3346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3348 : P := certify 160465489 28 17 [b0,b0,b0,b0,b1,b7,b3347] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3349 : P := certify 275415303169 39 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b7,b1612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3350 : P := certify 1670411 21 2 [b0,b2,b3,b3,b3,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3351 : P := certify 3584641 22 23 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3352 : P := certify 11975647514903 44 5 [b0,b3350,b3351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3353 : P := certify 2846276096162025817 62 5 [b0,b0,b0,b1,b1,b2771,b3352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3354 : P := certify 177635683940025046467781066894531 108 3 [b0,b1,b2,b14,b2143,b2155,b2474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3355 : P := certify 16097 14 3 [b0,b0,b0,b0,b0,b548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3356 : P := certify 16189 14 2 [b0,b0,b1,b7,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3357 : P := certify 43691 16 6 [b0,b2,b6,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3358 : P := certify 24239 15 13 [b0,b2592] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3359 : P := certify 48479 16 7 [b0,b3358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3360 : P := certify 75407 17 5 [b0,b11,b49] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3361 : P := certify 91397 17 2 [b0,b0,b94,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3362 : P := certify 2129549 22 2 [b0,b0,b207,b1319] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3363 : P := certify 384841 19 11 [b0,b0,b0,b1,b1,b2,b551] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3364 : P := certify 4618093 23 2 [b0,b0,b1,b3363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3365 : P := certify 5018821 23 6 [b0,b0,b1,b2,b174,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3366 : P := certify 6450007 23 3 [b0,b1,b7,b9,b700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3367 : P := certify 64500071 26 11 [b0,b2,b3366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3368 : P := certify 12413 14 2 [b0,b0,b9,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3369 : P := certify 1439909 21 2 [b0,b0,b9,b3368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3370 : P := certify 2879819 22 2 [b0,b3369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3371 : P := certify 3594014113 32 10 [b0,b0,b0,b0,b0,b1,b5,b3370] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3372 : P := certify 4091 12 2 [b0,b2,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3373 : P := certify 5940133 23 5 [b0,b0,b1,b4,b4,b3372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3374 : P := certify 14707769309 34 2 [b0,b0,b697,b3373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3375 : P := certify 29415538619 35 2 [b0,b3374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3376 : P := certify 1702089761104738732146701 81 2 [b0,b0,b2,b2,b3,b8,b3371,b3375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3377 : P := certify 3404179522209477464293403 82 2 [b0,b3376] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3378 : P := certify 1571 11 2 [b0,b2,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3379 : P := certify 15233 14 3 [b0,b0,b0,b0,b0,b0,b0,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3380 : P := certify 2509411 22 2 [b0,b1,b2,b174,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3381 : P := certify 9049 14 7 [b0,b0,b0,b1,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3382 : P := certify 110162527 27 3 [b0,b1,b2259,b3381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3383 : P := certify 209761569285971 48 2 [b0,b2,b5,b22,b165,b3382] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3384 : P := certify 131310742373017847 57 5 [b0,b171,b3383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3385 : P := certify 1050485938984142777 60 3 [b0,b0,b0,b3384] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3386 : P := certify 6302915633904856663 63 5 [b0,b1,b3385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3387 : P := certify 100846650142477706609 67 3 [b0,b0,b0,b0,b3386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3388 : P := certify 7129 13 7 [b0,b0,b0,b1,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3389 : P := certify 627353 20 3 [b0,b0,b0,b4,b3388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3390 : P := certify 4519139 23 2 [b0,b5,b94,b604] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3391 : P := certify 7841 13 12 [b0,b0,b0,b0,b0,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3392 : P := certify 15683 14 2 [b0,b3391] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3393 : P := certify 7527841 23 11 [b0,b0,b0,b0,b0,b1,b2,b3392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3394 : P := certify 58789 16 2 [b0,b0,b1,b1,b8,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3395 : P := certify 4073 12 3 [b0,b0,b0,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3396 : P := certify 8147 13 2 [b0,b3395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3397 : P := certify 537703 20 11 [b0,b1,b4,b3396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3398 : P := certify 973001 20 3 [b0,b0,b0,b2,b2,b2,b3,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3399 : P := certify 8389 14 6 [b0,b0,b1,b1,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3400 : P := certify 3881 12 13 [b0,b0,b0,b2,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3401 : P := certify 49297 16 5 [b0,b0,b0,b0,b1,b5,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3402 : P := certify 60889 16 21 [b0,b0,b0,b1,b13,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3403 : P := certify 202029703 28 3 [b0,b1,b3,b20,b3402] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3404 : P := certify 656276671 30 3 [b0,b1,b1,b2,b3,b6,b9,b1036] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3405 : P := certify 8583937 24 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3406 : P := certify 1113491139767 41 5 [b0,b20,b1149,b3405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3407 : P := certify 8219 14 2 [b0,b3,b986] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3408 : P := certify 20921 15 3 [b0,b0,b0,b2,b150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3409 : P := certify 41843 16 2 [b0,b3408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3410 : P := certify 34390761701 36 2 [b0,b0,b2,b2,b3407,b3409] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3411 : P := certify 23728823512345609279 65 6 [b0,b1,b7,b8,b20,b2205,b3410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3412 : P := certify 4468609 23 7 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3413 : P := certify 352037017021 39 10 [b0,b0,b1,b2,b5,b23,b3412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3414 : P := certify 183763322884963 48 2 [b0,b1,b1,b9,b3413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3415 : P := certify 4410319749239113 52 7 [b0,b0,b0,b1,b3414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3416 : P := certify 31357373417090093431 65 3 [b0,b1,b1,b2,b20,b3415] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3417 : P := certify 10254323 24 2 [b0,b5,b590,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3418 : P := certify 25253713 25 5 [b0,b0,b0,b0,b1,b1,b4,b164,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3419 : P := certify 15287 14 5 [b0,b550] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3420 : P := certify 736435939 30 2 [b0,b1,b3,b10,b11,b3419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3421 : P := certify 19403 15 2 [b0,b21,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3422 : P := certify 1552241 21 3 [b0,b0,b0,b0,b2,b3421] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3423 : P := certify 1248759257609 41 3 [b0,b0,b0,b287,b179,b3422] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3424 : P := certify 187027 18 3 [b0,b1,b3,b17,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3425 : P := certify 77659 17 2 [b0,b1,b3,b13,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3426 : P := certify 4970177 23 3 [b0,b0,b0,b0,b0,b0,b3425] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3427 : P := certify 1825650524981957 51 2 [b0,b0,b176,b3424,b3426] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3428 : P := certify 7121 13 3 [b0,b0,b0,b0,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3429 : P := certify 142421 18 2 [b0,b0,b2,b3428] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3430 : P := certify 854527 20 3 [b0,b1,b3429] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3431 : P := certify 1793161 21 14 [b0,b0,b0,b1,b1,b2,b6,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3432 : P := certify 12626857 24 10 [b0,b0,b0,b1,b1,b4,b164,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3433 : P := certify 36821797 26 2 [b0,b0,b1,b4,b6,b17,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3434 : P := certify 32909 16 2 [b0,b0,b7,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3435 : P := certify 22378121 25 3 [b0,b0,b0,b2,b6,b3434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3436 : P := certify 7384779931 33 3 [b0,b1,b2,b4,b3435] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3437 : P := certify 41625308587 36 3 [b0,b1,b90,b196,b775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3438 : P := certify 1669 11 2 [b0,b0,b1,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3439 : P := certify 203659 18 2 [b0,b1,b3,b5,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3440 : P := certify 1416223 21 3 [b0,b1,b1,b7,b12,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3441 : P := certify 1450271 21 7 [b0,b2,b6,b7,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3442 : P := certify 10035031 24 6 [b0,b1,b2,b353,b562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3443 : P := certify 13469 14 2 [b0,b0,b3,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3444 : P := certify 15107 14 2 [b0,b3,b5,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3445 : P := certify 44257 16 5 [b0,b0,b0,b0,b0,b1,b495] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3446 : P := certify 22129 15 19 [b0,b0,b0,b0,b1,b495] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3447 : P := certify 76913 17 3 [b0,b0,b0,b0,b4,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3448 : P := certify 147073 18 5 [b0,b0,b0,b0,b0,b0,b0,b1,b556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3449 : P := certify 148961 18 3 [b0,b0,b0,b0,b0,b2,b3,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3450 : P := certify 3186217 22 10 [b0,b0,b0,b1,b1,b1,b1,b1,b4,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3451 : P := certify 152587500001 38 7 [b0,b0,b0,b0,b0,b1,b2,b2,b2,b2,b2,b2,b2,b2,b5,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3452 : P := certify 929020693 30 11 [b0,b0,b1,b6,b8,b172,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3453 : P := certify 399478897991 39 17 [b0,b2,b13,b3452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3454 : P := certify 311593540432981 49 6 [b0,b0,b1,b2,b5,b3453] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3455 : P := certify 12812432238302009985937 74 7 [b0,b0,b0,b0,b1,b1,b1,b4,b6,b48,b3454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3456 : P := certify 6079 13 17 [b0,b1,b54] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3457 : P := certify 86113 17 5 [b0,b0,b0,b0,b0,b1,b1,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3458 : P := certify 121369 17 7 [b0,b0,b0,b1,b5,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3459 : P := certify 325901 19 3 [b0,b0,b2,b2,b1828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3460 : P := certify 90703 17 3 [b0,b1,b1,b3238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3461 : P := certify 2176873 22 5 [b0,b0,b0,b1,b3460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3462 : P := certify 22366891 25 3 [b0,b1,b1,b2,b3,b5,b312] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3463 : P := certify 108643 17 5 [b0,b1,b7,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3464 : P := certify 7830118297 33 5 [b0,b0,b0,b1,b1,b3,b4,b5,b3463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3465 : P := certify 17359 15 3 [b0,b1,b4,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3466 : P := certify 212442253 28 2 [b0,b0,b1,b4,b941,b1148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3467 : P := certify 420407497960279 49 3 [b0,b1,b7,b3465,b3466] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3468 : P := certify 36650387593 36 5 [b0,b0,b0,b1,b1,b3,b5,b7,b11,b94,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3469 : P := certify 5302306226370307681801 73 11 [b0,b0,b0,b1,b1,b1,b2,b2,b3,b5,b11,b94,b25,b3468] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3470 : P := certify 10039 14 3 [b0,b1,b3,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3471 : P := certify 14293 14 6 [b0,b0,b1,b1,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3472 : P := certify 29921 15 3 [b0,b0,b0,b0,b0,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3473 : P := certify 97213 17 5 [b0,b0,b1,b409] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3474 : P := certify 100801 17 11 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3475 : P := certify 115201 17 23 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3476 : P := certify 617401 20 13 [b0,b0,b0,b1,b1,b2,b2,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3477 : P := certify 2349323 22 2 [b0,b556,b478] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3478 : P := certify 10567201 24 11 [b0,b0,b0,b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3479 : P := certify 1348206751 31 3 [b0,b1,b1,b2,b2,b2,b4,b7,b14,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3480 : P := certify 1933 11 5 [b0,b0,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3481 : P := certify 292231 19 11 [b0,b1,b1,b2,b6,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3482 : P := certify 388667231 29 14 [b0,b2,b3,b7,b3481] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3483 : P := certify 13861369826299351 54 3 [b0,b1,b1,b2,b2,b12,b3480,b3482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3484 : P := certify 9771241 24 37 [b0,b0,b0,b1,b2,b164,b686] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3485 : P := certify 106967521 27 7 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b4,b745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3486 : P := certify 241013919380468530991 68 7 [b0,b2,b3484,b324,b3485] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3487 : P := certify 28019 15 2 [b0,b1598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3488 : P := certify 2241521 22 3 [b0,b0,b0,b0,b2,b3487] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3489 : P := certify 15774318495889 44 11 [b0,b0,b0,b0,b1,b169,b2327,b3488] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3490 : P := certify 36123189355585811 56 2 [b0,b2,b32,b3489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3491 : P := certify 5297 13 3 [b0,b0,b0,b0,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3492 : P := certify 1217537 21 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3493 : P := certify 17923 15 2 [b0,b1,b9,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3494 : P := certify 18287 15 5 [b0,b12,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3495 : P := certify 196687 18 3 [b0,b1,b1,b3,b3,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3496 : P := certify 1466449 21 7 [b0,b0,b0,b0,b1,b29,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3497 : P := certify 2916841 22 13 [b0,b0,b0,b1,b2,b25,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3498 : P := certify 13841169553 34 11 [b0,b0,b0,b0,b1,b1,b3,b3,b3,b3,b3,b3,b7,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3499 : P := certify 23161037562937 45 11 [b0,b0,b0,b1,b1,b3,b5,b5,b17,b207,b572] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3500 : P := certify 411743 19 10 [b0,b9,b10,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3501 : P := certify 1609403 21 2 [b0,b8,b16,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3502 : P := certify 3402277943 32 5 [b0,b3,b165,b3501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3503 : P := certify 1469495262398780123809 71 17 [b0,b0,b0,b0,b0,b1,b3,b3,b134,b3500,b3502] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3504 : P := certify 217003 18 3 [b0,b1,b16,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3505 : P := certify 1764234391 31 3 [b0,b1,b2,b169,b3504] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3506 : P := certify 34741861125639557 55 13 [b0,b0,b3,b3,b3,b10,b135,b3505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3507 : P := certify 36131535570665139281 65 3 [b0,b0,b0,b0,b2,b5,b3506] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3508 : P := certify 596242599987116128415063 79 5 [b0,b11,b134,b3507] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3509 : P := certify 24137 15 3 [b0,b0,b0,b3,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3510 : P := certify 12227 14 2 [b0,b1372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3511 : P := certify 73363 17 5 [b0,b1,b3510] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3512 : P := certify 83641 17 7 [b0,b0,b0,b1,b2,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3513 : P := certify 278147 19 2 [b0,b4,b14,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3514 : P := certify 286721 19 11 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3515 : P := certify 52999 16 3 [b0,b1,b4,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3516 : P := certify 2391314881 32 13 [b0,b0,b0,b0,b0,b0,b1,b2,b14,b3515] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3517 : P := certify 72296287361 37 3 [b0,b0,b0,b0,b0,b0,b0,b2,b4,b14,b165,b189] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3518 : P := certify 396541 19 2 [b0,b0,b1,b1,b2,b637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3519 : P := certify 14275477 24 5 [b0,b0,b1,b1,b3518] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3520 : P := certify 942181483 30 5 [b0,b1,b4,b3519] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3521 : P := certify 37687259321 36 3 [b0,b0,b0,b2,b3520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3522 : P := certify 75374518643 37 2 [b0,b3521] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3523 : P := certify 408982138156919 49 13 [b0,b1365,b3522] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3524 : P := certify 817964276313839 50 7 [b0,b3523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3525 : P := certify 338637210393929347 59 2 [b0,b1,b1,b8,b3524] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3526 : P := certify 25583 15 5 [b0,b1497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3527 : P := certify 1586147 21 2 [b0,b10,b3526] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3528 : P := certify 22206059 25 2 [b0,b3,b3527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3529 : P := certify 1756397 21 2 [b0,b0,b472,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3530 : P := certify 98358233 27 3 [b0,b0,b0,b3,b3529] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3531 : P := certify 11409555029 34 2 [b0,b0,b9,b3530] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3532 : P := certify 146949526239878012381 67 3 [b0,b0,b2,b9,b3528,b3531] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3533 : P := certify 586367 20 5 [b0,b4,b4,b2981] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3534 : P := certify 22184593 25 5 [b0,b0,b0,b0,b1,b6,b10,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3535 : P := certify 65101 16 2 [b0,b0,b1,b2,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3536 : P := certify 41131 16 10 [b0,b1,b1,b2,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3537 : P := certify 740359 20 3 [b0,b1,b1,b3536] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3538 : P := certify 2961437 22 2 [b0,b0,b3537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3539 : P := certify 478923200546706907 59 2 [b0,b1,b8,b14,b556,b3535,b3538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3540 : P := certify 73202300395158005845473537146974751 116 11 [b0,b2,b2,b2,b14,b3533,b3534,b3539] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3541 : P := certify 18341 15 3 [b0,b0,b2,b3,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3542 : P := certify 20231 15 29 [b0,b2,b3,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3543 : P := certify 43651 16 2 [b0,b1,b1,b2,b2,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3544 : P := certify 15790321 24 19 [b0,b0,b0,b0,b1,b1,b2,b3,b5,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3545 : P := certify 183076097 28 3 [b0,b0,b0,b0,b0,b0,b0,b0,b3,b7,b7,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3546 : P := certify 34141 16 2 [b0,b0,b1,b2,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3547 : P := certify 174665357 28 2 [b0,b0,b699,b3546] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3548 : P := certify 34583740687 36 3 [b0,b1,b1,b4,b3547] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3549 : P := certify 660071 20 11 [b0,b2,b74,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3550 : P := certify 242906129 28 3 [b0,b0,b0,b0,b8,b3549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3551 : P := certify 54410972897 36 3 [b0,b0,b0,b0,b0,b3,b3550] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3552 : P := certify 60737 16 3 [b0,b0,b0,b0,b0,b0,b5,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3553 : P := certify 137751517 28 2 [b0,b0,b1,b1,b1,b1,b3,b3552] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3554 : P := certify 190648099529 38 3 [b0,b0,b0,b78,b3553] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3555 : P := certify 5693 13 2 [b0,b0,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3556 : P := certify 74713 17 10 [b0,b0,b0,b1,b4,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3557 : P := certify 358429848460993 49 15 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b4,b7,b3555,b3556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3558 : P := certify 121453 17 6 [b0,b0,b1,b9,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3559 : P := certify 1457437 21 2 [b0,b0,b1,b3558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3560 : P := certify 11611351 24 3 [b0,b1,b1,b1,b1,b2,b2,b14,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3561 : P := certify 2067927945435679 51 3 [b0,b1,b787,b1768,b3560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3562 : P := certify 18083248206071638168339 74 2 [b0,b1,b3559,b3561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3563 : P := certify 5801 13 3 [b0,b0,b0,b2,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3564 : P := certify 7883 13 2 [b0,b3,b1335] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3565 : P := certify 15767 14 5 [b0,b3564] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3566 : P := certify 575711 20 11 [b0,b2,b1713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3567 : P := certify 2953 12 13 [b0,b0,b0,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3568 : P := certify 308783399 29 11 [b0,b3,b3,b4,b22,b3567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3569 : P := certify 22041683 25 2 [b0,b5,b8,b9,b10,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3570 : P := certify 4011586307 32 5 [b0,b3,b5,b3569] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3571 : P := certify 20610217 25 5 [b0,b0,b0,b1,b1,b4,b15,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3572 : P := certify 4534247741 33 3 [b0,b0,b2,b4,b3571] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3573 : P := certify 9068495483 34 2 [b0,b3572] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3574 : P := certify 70327 17 11 [b0,b1,b1,b2142] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3575 : P := certify 310597788961 39 31 [b0,b0,b0,b0,b0,b1,b1,b2,b478,b3574] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3576 : P := certify 23041 15 11 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3577 : P := certify 757763641 30 11 [b0,b0,b0,b1,b1,b1,b2,b12,b25,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3578 : P := certify 209515584627373 48 5 [b0,b0,b1,b3576,b3577] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3579 : P := certify 1397468949464577911 61 11 [b0,b2,b8,b9,b3578] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3580 : P := certify 4904821 23 2 [b0,b0,b1,b1,b1,b2,b10,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3581 : P := certify 78477137 27 3 [b0,b0,b0,b0,b3580] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3582 : P := certify 3996503920492271 52 13 [b0,b2,b4,b6,b26,b33,b3581] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3583 : P := certify 3745603812007166116831643 82 2 [b0,b3,b5,b46,b1071,b3582] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3584 : P := certify 15227 14 2 [b0,b8,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3585 : P := certify 81299 17 2 [b0,b3,b2003] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3586 : P := certify 514639 19 3 [b0,b1,b1,b2713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3587 : P := certify 23071 15 3 [b0,b1,b2,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3588 : P := certify 4844911 23 11 [b0,b1,b2,b3,b3587] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3589 : P := certify 13619 14 2 [b0,b4,b697] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3590 : P := certify 1389139 21 2 [b0,b1,b6,b3589] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3591 : P := certify 8651557693 34 2 [b0,b0,b1,b1,b78,b3590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3592 : P := certify 294152961563 39 2 [b0,b6,b3591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3593 : P := certify 2102497 22 5 [b0,b0,b0,b0,b0,b1,b4,b4,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3594 : P := certify 41385550949 36 2 [b0,b0,b3,b7,b11,b3593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3595 : P := certify 91462067597291 47 6 [b0,b2,b5,b6,b3594] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3596 : P := certify 453286007012174197 59 6 [b0,b0,b1,b3,b16,b3595] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3597 : P := certify 7258922116292957590759 73 11 [b0,b1,b6,b207,b3596] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3598 : P := certify 17203 15 2 [b0,b1,b14,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3599 : P := certify 51437 16 2 [b0,b0,b3,b4,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3600 : P := certify 274201 19 19 [b0,b0,b0,b1,b2,b2,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3601 : P := certify 2172539 22 2 [b0,b26,b1143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3602 : P := certify 213637 18 2 [b0,b0,b1,b7,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3603 : P := certify 153391367 28 5 [b0,b225,b3602] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3604 : P := certify 1226831 21 7 [b0,b2,b4,b7,b986] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3605 : P := certify 7360987 23 3 [b0,b1,b3604] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3606 : P := certify 22115783 25 5 [b0,b5,b315,b1316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3607 : P := certify 132694699 27 3 [b0,b1,b3606] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3608 : P := certify 156845134219 38 2 [b0,b1,b64,b3607] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3609 : P := certify 682901 20 2 [b0,b0,b2,b2,b1272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3610 : P := certify 14557 14 2 [b0,b0,b1,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3611 : P := certify 3755707 22 5 [b0,b1,b13,b3610] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3612 : P := certify 61554625584169 46 23 [b0,b0,b0,b1,b3609,b3611] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3613 : P := certify 1354201762851719 51 11 [b0,b4,b3612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3614 : P := certify 56285039669323321560176619734844253 116 2 [b0,b0,b1,b1,b3605,b3608,b3613] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3615 : P := certify 526256453012063980796131127321354599535039 139 7 [b0,b4,b26,b1677,b3614] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3616 : P := certify 8573 14 2 [b0,b0,b768] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3617 : P := certify 36209 16 3 [b0,b0,b0,b0,b10,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3618 : P := certify 226783 18 3 [b0,b1,b1,b13,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3619 : P := certify 8779 14 11 [b0,b1,b3,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3620 : P := certify 35117 16 2 [b0,b0,b3619] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3621 : P := certify 491639 19 7 [b0,b3,b3620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3622 : P := certify 16741 15 6 [b0,b0,b1,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3623 : P := certify 267857 19 3 [b0,b0,b0,b0,b3622] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3624 : P := certify 1607143 21 3 [b0,b1,b3623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3625 : P := certify 3247921 22 7 [b0,b0,b0,b0,b1,b1,b2,b5,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3626 : P := certify 11933 14 2 [b0,b0,b7,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3627 : P := certify 6038099 23 2 [b0,b4,b8,b3626] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3628 : P := certify 13417 14 5 [b0,b0,b0,b1,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3629 : P := certify 43685753 26 3 [b0,b0,b0,b4,b11,b3628] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3630 : P := certify 2666986681 32 11 [b0,b0,b0,b1,b2,b7,b287,b3327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3631 : P := certify 88129 17 11 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3632 : P := certify 2643871 22 3 [b0,b1,b2,b3631] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3633 : P := certify 3664405207 32 3 [b0,b1,b1,b3,b4,b3632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3634 : P := certify 137873 18 3 [b0,b0,b0,b0,b3,b1229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3635 : P := certify 61215613 26 2 [b0,b0,b1,b11,b3634] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3636 : P := certify 2170654950452437 51 5 [b0,b0,b1,b1,b3,b11,b1679,b3635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3637 : P := certify 2609 12 3 [b0,b0,b0,b0,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3638 : P := certify 70607 17 5 [b0,b13,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3639 : P := certify 77269 17 2 [b0,b0,b1,b14,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3640 : P := certify 24107929 25 11 [b0,b0,b0,b1,b5,b3639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3641 : P := certify 45982529 26 3 [b0,b0,b0,b0,b0,b0,b173,b1817] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3642 : P := certify 1085327475226219 50 2 [b0,b1,b1,b3,b11,b1679,b3635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3643 : P := certify 13729 14 23 [b0,b0,b0,b0,b0,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3644 : P := certify 7741 13 7 [b0,b0,b1,b1,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3645 : P := certify 46447 16 3 [b0,b1,b3644] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3646 : P := certify 1409 11 3 [b0,b0,b0,b0,b0,b0,b0,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3647 : P := certify 87359 17 19 [b0,b10,b3646] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3648 : P := certify 621188129 30 3 [b0,b0,b0,b0,b0,b4,b7,b140,b37] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3649 : P := certify 278557 19 2 [b0,b0,b1,b198,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3650 : P := certify 7432339208719 43 3 [b0,b1,b23,b2450,b3649] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3651 : P := certify 79241 17 3 [b0,b0,b0,b2,b3,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3652 : P := certify 195241 18 11 [b0,b0,b0,b1,b2,b401] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3653 : P := certify 295985357 29 2 [b0,b0,b277,b3652] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3654 : P := certify 341117531003194129 59 13 [b0,b0,b0,b0,b1,b1,b23,b3651,b3653] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3655 : P := certify 845100400152152934331135470251 100 6 [b0,b2,b2,b2,b4,b10,b12,b23,b464,b40,b53,b480,b409,b2688] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3656 : P := certify 5347 13 3 [b0,b1,b1,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3657 : P := certify 50503 16 5 [b0,b1,b7,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3658 : P := certify 505031 19 13 [b0,b2,b3657] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3659 : P := certify 858293 20 2 [b0,b0,b32,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3660 : P := certify 8879293 24 2 [b0,b0,b1,b1,b207,b3378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3661 : P := certify 106551517 27 2 [b0,b0,b1,b3660] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3662 : P := certify 79259 17 2 [b0,b8,b52] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3663 : P := certify 8718491 24 2 [b0,b2,b4,b3662] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3664 : P := certify 7742020009 33 14 [b0,b0,b0,b1,b11,b3663] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3665 : P := certify 92904240109 37 2 [b0,b0,b1,b3664] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3666 : P := certify 81197 17 2 [b0,b0,b15,b556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3667 : P := certify 71925114571 37 2 [b0,b1,b2,b3202,b3666] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3668 : P := certify 242099935645987 48 3 [b0,b1,b1,b4,b6,b3667] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3669 : P := certify 56713727820156410577229101238628035243 126 3 [b0,b1,b1,b3,b3,b7,b13,b94,b27,b555,b69,b1534,b1526,b1614] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3670 : P := certify 170141183460469231731687303715884105727 127 43 [b0,b1,b1,b1,b3,b3,b7,b13,b94,b27,b555,b69,b1534,b1526,b1614] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3671 : P := certify 4673 13 3 [b0,b0,b0,b0,b0,b0,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3672 : P := certify 45691 16 7 [b0,b1,b2,b687] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3673 : P := certify 1005203 20 2 [b0,b4,b3672] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3674 : P := certify 229668251 28 7 [b0,b2,b2,b2,b3,b11,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3675 : P := certify 92761 17 26 [b0,b0,b0,b1,b2,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3676 : P := certify 405269 19 2 [b0,b0,b19,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3677 : P := certify 8646426273071 43 11 [b0,b2,b8,b3675,b3676] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3678 : P := certify 419527 19 5 [b0,b1,b1,b1,b6,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3679 : P := certify 1864388056649 41 3 [b0,b0,b0,b5,b5,b7,b78,b3678] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3680 : P := certify 41113485425223749 56 2 [b0,b0,b11,b74,b3679] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3681 : P := certify 5519485418336288303251 73 3 [b0,b1,b2,b2,b2,b224,b3680] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3682 : P := certify 1739911 21 6 [b0,b1,b2,b16,b742] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3683 : P := certify 2806537 22 5 [b0,b0,b0,b1,b555,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3684 : P := certify 29789 15 2 [b0,b0,b4,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3685 : P := certify 5004553 23 15 [b0,b0,b0,b1,b3,b3684] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3686 : P := certify 25733411527 35 3 [b0,b1,b668,b3685] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3687 : P := certify 95763203297 37 3 [b0,b0,b0,b0,b0,b9,b9,b555,b651] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3688 : P := certify 269504783 29 5 [b0,b19,b632,b1863] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3689 : P := certify 726584894969 40 3 [b0,b0,b0,b555,b3688] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3690 : P := certify 20233 15 5 [b0,b0,b0,b1,b1,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3691 : P := certify 2427961 22 11 [b0,b0,b0,b1,b2,b3690] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3692 : P := certify 6959 13 7 [b0,b3,b3,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3693 : P := certify 1183031 21 11 [b0,b2,b6,b3692] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3694 : P := certify 3389 12 3 [b0,b0,b3,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3695 : P := certify 120099383 27 5 [b0,b5,b9,b14,b3694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3696 : P := certify 1379871354584072075813 71 2 [b0,b0,b3691,b3693,b3695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3697 : P := certify 217933 18 5 [b0,b0,b1,b4,b5,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3698 : P := certify 52249 16 13 [b0,b0,b0,b1,b3,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3699 : P := certify 101578534877 37 2 [b0,b0,b3,b3,b3,b5,b25,b3698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3700 : P := certify 636993913286923151 60 11 [b0,b2,b2,b3,b7,b8,b12,b3699] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3701 : P := certify 1663 11 3 [b0,b1,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3702 : P := certify 16631 15 19 [b0,b2,b3701] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3703 : P := certify 14061144619 34 2 [b0,b1,b1,b1,b1,b6,b36,b3702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3704 : P := certify 7723 13 3 [b0,b1,b1,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3705 : P := certify 30893 15 2 [b0,b0,b3704] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3706 : P := certify 2389 12 2 [b0,b0,b1,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3707 : P := certify 769259 20 2 [b0,b3,b8,b3706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3708 : P := certify 1538519 21 11 [b0,b3707] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3709 : P := certify 2861645341 32 2 [b0,b0,b1,b2,b10,b3708] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3710 : P := certify 2918881575392712130939 72 2 [b0,b1,b4,b16,b17,b198,b3705,b3709] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3711 : P := certify 246256895743988861950613659603447 108 3 [b0,b1,b3703,b3710] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3712 : P := certify 78778047326466742993612420842416198311394008068822475527239136925369 226 17 [b0,b0,b0,b1,b18,b174,b555,b2089,b3697,b3700,b3711] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3713 : P := certify 13687 14 3 [b0,b1,b310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3714 : P := certify 42727 16 3 [b0,b1,b3428] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3715 : P := certify 55529 16 3 [b0,b0,b0,b4,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3716 : P := certify 110359 17 3 [b0,b1,b1,b900] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3717 : P := certify 200467 18 3 [b0,b1,b1,b3,b11,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3718 : P := certify 217489 18 7 [b0,b0,b0,b0,b1,b8,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3719 : P := certify 78649 17 11 [b0,b0,b0,b1,b9,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3720 : P := certify 314597 19 2 [b0,b0,b3719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3721 : P := certify 19469 15 2 [b0,b0,b10,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3722 : P := certify 389381 19 2 [b0,b0,b2,b3721] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3723 : P := certify 612067 20 2 [b0,b1,b3,b5,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3724 : P := certify 12277 14 2 [b0,b0,b1,b1,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3725 : P := certify 3290237 22 2 [b0,b0,b18,b3724] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3726 : P := certify 77617 17 10 [b0,b0,b0,b0,b1,b1,b3,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3727 : P := certify 1401763021 31 2 [b0,b0,b1,b2,b3,b13,b3726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3728 : P := certify 3490824468826511 52 11 [b0,b2,b28,b1678,b3727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3729 : P := certify 276553 19 5 [b0,b0,b0,b1,b1,b8,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3730 : P := certify 19358711 25 11 [b0,b2,b3,b3729] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3731 : P := certify 20873 15 3 [b0,b0,b0,b3637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3732 : P := certify 542155303 30 3 [b0,b1,b1,b1,b5,b11,b3731] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3733 : P := certify 33207533647457986013 65 2 [b0,b0,b3,b26,b3730,b3732] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3734 : P := certify 52267 16 2 [b0,b1,b10,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3735 : P := certify 96731 17 2 [b0,b2,b6,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3736 : P := certify 10687 14 5 [b0,b1,b5,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3737 : P := certify 5236631 23 7 [b0,b2,b3,b3,b3736] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3738 : P := certify 5718721859703220393 63 5 [b0,b0,b0,b1,b1,b1,b3734,b3735,b3737] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3739 : P := certify 8189209703095011602777 73 3 [b0,b0,b0,b224,b3738] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3740 : P := certify 21713 15 3 [b0,b0,b0,b0,b8,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3741 : P := certify 26113 15 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3742 : P := certify 29303 15 7 [b0,b3,b3,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3743 : P := certify 52433 16 3 [b0,b0,b0,b0,b9,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3744 : P := certify 9319 14 3 [b0,b1,b765] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3745 : P := certify 6467387 23 2 [b0,b79,b3744] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3746 : P := certify 51739097 26 3 [b0,b0,b0,b3745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3747 : P := certify 310434583 29 3 [b0,b1,b3746] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3748 : P := certify 9313037491 34 3 [b0,b1,b2,b3747] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3749 : P := certify 1823 11 5 [b0,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3750 : P := certify 776599 20 6 [b0,b1,b19,b3749] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3751 : P := certify 877601 20 3 [b0,b0,b0,b0,b0,b2,b2,b952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3752 : P := certify 1363088117999 41 11 [b0,b3750,b3751] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3753 : P := certify 66456469 26 2 [b0,b0,b1,b1,b5,b6,b746] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3754 : P := certify 3582905094645517 52 6 [b0,b0,b1,b1,b7,b8,b8,b74,b3753] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3755 : P := certify 319411 19 2 [b0,b1,b1,b1,b2,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3756 : P := certify 318181 19 2 [b0,b0,b1,b2,b1480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3757 : P := certify 1909087 21 3 [b0,b1,b3756] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3758 : P := certify 100830334177 37 7 [b0,b0,b0,b0,b0,b1,b1,b4,b5,b6,b20,b3749] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3759 : P := certify 59659 16 3 [b0,b1,b17,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3760 : P := certify 16866901 25 6 [b0,b0,b1,b1,b1,b2,b2,b1670] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3761 : P := certify 207169 18 19 [b0,b0,b0,b0,b0,b0,b1,b5,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3762 : P := certify 4981237066807 43 5 [b0,b1,b3,b4,b4,b5,b17,b169,b194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3763 : P := certify 26273701844015319144827917 85 2 [b0,b0,b1,b10,b21,b44,b3761,b3762] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3764 : P := certify 704839 20 6 [b0,b1,b20,b1452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3765 : P := certify 7327657 23 19 [b0,b0,b0,b1,b1,b3,b3,b10,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3766 : P := certify 15152453 24 11 [b0,b0,b3,b12,b18,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3767 : P := certify 42875177 26 3 [b0,b0,b0,b12,b18,b700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3768 : P := certify 83761 17 11 [b0,b0,b0,b0,b1,b2,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3769 : P := certify 2559066073 32 15 [b0,b0,b0,b1,b7,b18,b3768] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3770 : P := certify 128011456717 37 2 [b0,b0,b1,b4,b5,b57,b84] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3771 : P := certify 1058389 21 2 [b0,b0,b1,b21,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3772 : P := certify 2385608807 32 5 [b0,b3,b3,b8,b3771] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3773 : P := certify 6713103182899 43 19 [b0,b1,b3,b18,b3772] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3774 : P := certify 2371 12 2 [b0,b1,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3775 : P := certify 10607 14 5 [b0,b1480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3776 : P := certify 9739278030221 44 3 [b0,b0,b2,b6,b6,b18,b3774,b3775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3777 : P := certify 11159 14 7 [b0,b3,b586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3778 : P := certify 156227 18 2 [b0,b3,b3777] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3779 : P := certify 1249817 21 3 [b0,b0,b0,b3778] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3780 : P := certify 6373399 23 3 [b0,b1,b7,b11,b864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3781 : P := certify 35353499188961 46 3 [b0,b0,b0,b0,b0,b2,b11,b698,b3780] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3782 : P := certify 5373731876722073 53 3 [b0,b0,b0,b7,b3781] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3783 : P := certify 80594177435629813327693 77 2 [b0,b0,b1,b3779,b3782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3784 : P := certify 15121 14 11 [b0,b0,b0,b0,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3785 : P := certify 25171 15 3 [b0,b1,b2,b302] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3786 : P := certify 11743 14 3 [b0,b1,b7,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3787 : P := certify 281833 19 5 [b0,b0,b0,b1,b3786] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3788 : P := certify 348031 19 3 [b0,b1,b1,b1,b2,b272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3789 : P := certify 62683 16 3 [b0,b1,b10,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3790 : P := certify 7145863 23 3 [b0,b1,b7,b3789] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3791 : P := certify 61261 16 2 [b0,b0,b1,b2,b752] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3792 : P := certify 115293203 27 2 [b0,b181,b3791] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3793 : P := certify 1279533037 31 2 [b0,b0,b1,b7,b18,b3768] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3794 : P := certify 64005728359 36 3 [b0,b1,b4,b5,b57,b84] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3795 : P := certify 11329 14 7 [b0,b0,b0,b0,b0,b0,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3796 : P := certify 45317 16 2 [b0,b0,b3795] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3797 : P := certify 102103 17 5 [b0,b1,b3,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3798 : P := certify 49971617830801 46 11 [b0,b0,b0,b0,b1,b1,b1,b2,b2,b3796,b3797] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3799 : P := certify 458377 19 10 [b0,b0,b0,b1,b19,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3800 : P := certify 4441 13 21 [b0,b0,b0,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3801 : P := certify 346399 19 3 [b0,b1,b5,b3800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3802 : P := certify 385838642647891 49 3 [b0,b1,b1,b1,b1,b1,b2,b3799,b3801] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3803 : P := certify 28031 15 19 [b0,b2,b1733] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3804 : P := certify 14969 14 3 [b0,b0,b0,b1207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3805 : P := certify 212410111 28 3 [b0,b1,b2,b4,b13,b3804] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3806 : P := certify 2119648144432997 51 2 [b0,b0,b21,b3803,b3805] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3807 : P := certify 12717888866597983 54 5 [b0,b1,b3806] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3808 : P := certify 42019904815239735833 66 3 [b0,b0,b0,b3,b16,b3807] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3809 : P := certify 10711 14 3 [b0,b1,b1,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3810 : P := certify 22651 15 3 [b0,b1,b2,b2,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3811 : P := certify 81203 17 2 [b0,b4,b2408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3812 : P := certify 530333 20 2 [b0,b0,b4,b6,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3813 : P := certify 13723 14 2 [b0,b1,b3011] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3814 : P := certify 2470141 22 6 [b0,b0,b1,b1,b2,b3813] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3815 : P := certify 1131643 21 2 [b0,b1,b1,b260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3816 : P := certify 228591887 28 5 [b0,b23,b3815] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3817 : P := certify 24985808915401 45 7 [b0,b0,b0,b1,b1,b1,b2,b2,b3796,b3797] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3818 : P := certify 20937881 25 3 [b0,b0,b0,b2,b6,b12,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3819 : P := certify 2680048769 32 3 [b0,b0,b0,b0,b0,b0,b0,b3818] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3820 : P := certify 6442794359895697 53 7 [b0,b0,b0,b0,b1,b4,b9,b207,b3819] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3821 : P := certify 39841 16 31 [b0,b0,b0,b0,b0,b1,b2,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3822 : P := certify 180567223 28 3 [b0,b1,b4,b7,b328,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3823 : P := certify 1245169 21 22 [b0,b0,b0,b0,b1,b1,b320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3824 : P := certify 224130421 28 2 [b0,b0,b1,b1,b2,b3823] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3825 : P := certify 157649 18 3 [b0,b0,b0,b0,b16,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3826 : P := certify 174877 18 5 [b0,b0,b1,b5,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3827 : P := certify 179951 18 7 [b0,b2,b2,b16,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3828 : P := certify 778307 20 2 [b0,b23,b2890] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3829 : P := certify 5521693 23 5 [b0,b0,b1,b4,b16,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3830 : P := certify 81919 17 3 [b0,b1,b1,b1,b11,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3831 : P := certify 5898169 23 19 [b0,b0,b0,b1,b1,b3830] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3832 : P := certify 67271 17 14 [b0,b2,b3,b10,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3833 : P := certify 22199431 25 7 [b0,b1,b2,b4,b3832] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3834 : P := certify 4637 13 2 [b0,b0,b7,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3835 : P := certify 29491321 25 17 [b0,b0,b0,b1,b2,b15,b3834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3836 : P := certify 104399276341 37 6 [b0,b0,b1,b2,b16,b3835] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3837 : P := certify 8060489 23 3 [b0,b0,b0,b8,b19,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3838 : P := certify 3203431780337 42 3 [b0,b0,b0,b0,b16,b119,b3837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3839 : P := certify 4969 13 11 [b0,b0,b0,b1,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3840 : P := certify 64633 16 5 [b0,b0,b0,b1,b1702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3841 : P := certify 136193 18 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3842 : P := certify 145193 18 3 [b0,b0,b0,b792] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3843 : P := certify 2760847 22 5 [b0,b1,b4,b16,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3844 : P := certify 2774929 22 14 [b0,b0,b0,b0,b1,b5,b1509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3845 : P := certify 22699 15 12 [b0,b1,b1,b5,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3846 : P := certify 21569 15 3 [b0,b0,b0,b0,b0,b0,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3847 : P := certify 172553 18 3 [b0,b0,b0,b3846] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3848 : P := certify 277493 19 2 [b0,b0,b78,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3849 : P := certify 32668561 25 19 [b0,b0,b0,b0,b1,b1,b2,b6,b6,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3850 : P := certify 204104071 28 13 [b0,b1,b1,b1,b2,b8,b8,b834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3851 : P := certify 3961333 22 2 [b0,b0,b1,b1,b1,b13,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3852 : P := certify 402546032623057 49 13 [b0,b0,b0,b0,b1,b3,b353,b617,b3851] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3853 : P := certify 380808546861411923 59 2 [b0,b4,b13,b3852] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3854 : P := certify 82064241848634269407 67 5 [b0,b1,b3,b3,b5,b13,b300,b183,b769,b1067] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3855 : P := certify 5179 13 2 [b0,b1,b559] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3856 : P := certify 6173 13 2 [b0,b0,b1476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3857 : P := certify 6607 13 3 [b0,b1,b1,b297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3858 : P := certify 28759 15 3 [b0,b1,b2530] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3859 : P := certify 9689 14 3 [b0,b0,b0,b3,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3860 : P := certify 19379 15 2 [b0,b3859] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3861 : P := certify 1621324657 31 5 [b0,b0,b0,b0,b1,b1,b3,b90,b3860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3862 : P := certify 52727 16 5 [b0,b12,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3863 : P := certify 4347817 23 5 [b0,b0,b0,b1,b4,b13,b556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3864 : P := certify 156521413 28 2 [b0,b0,b1,b1,b3863] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3865 : P := certify 495174272595061 49 2 [b0,b0,b1,b2,b3862,b3864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3866 : P := certify 525040261 29 10 [b0,b0,b1,b2,b12,b15,b821] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3867 : P := certify 31734045571784327 55 5 [b0,b7,b182,b3438,b3866] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3868 : P := certify 8963 14 2 [b0,b404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3869 : P := certify 19628971 25 2 [b0,b1,b2,b94,b3868] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3870 : P := certify 2812085643403 42 3 [b0,b1,b1,b1,b3,b277,b3869] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3871 : P := certify 11248342573613 44 2 [b0,b0,b3870] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3872 : P := certify 57912614113275649087721 76 6 [b0,b0,b0,b2,b90,b556,b1005,b3871] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3873 : P := certify 102794431 27 12 [b0,b1,b2,b180,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3874 : P := certify 41940127849 36 31 [b0,b0,b0,b1,b6,b3873] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3875 : P := certify 51151 16 3 [b0,b1,b2,b2,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3876 : P := certify 613813 20 2 [b0,b0,b1,b3875] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3877 : P := certify 8415376231 33 13 [b0,b1,b2,b632,b3876] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3878 : P := certify 50857 16 19 [b0,b0,b0,b1,b5,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3879 : P := certify 203429 18 2 [b0,b0,b3878] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3880 : P := certify 406859 19 2 [b0,b3879] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3881 : P := certify 42923 16 2 [b0,b4,b700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3882 : P := certify 1287691 21 14 [b0,b1,b2,b3881] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3883 : P := certify 23444913097462751 55 11 [b0,b2,b2,b2,b224,b3880,b3882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3884 : P := certify 394595528836497242346542963 89 2 [b0,b3877,b3883] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3885 : P := certify 8241594690167137359552274418432855740327 133 3 [b0,b1,b90,b3874,b3884] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3886 : P := certify 3373 12 5 [b0,b0,b1,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3887 : P := certify 6793 13 10 [b0,b0,b0,b1,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3888 : P := certify 49993 16 5 [b0,b0,b0,b1,b816] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3889 : P := certify 38149 16 6 [b0,b0,b1,b4,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3890 : P := certify 152597 18 2 [b0,b0,b3889] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3891 : P := certify 5171 13 2 [b0,b2,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3892 : P := certify 10343 14 5 [b0,b3891] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3893 : P := certify 9205271 24 11 [b0,b2,b21,b3892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3894 : P := certify 18410543 25 5 [b0,b3893] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3895 : P := certify 810662329 30 17 [b0,b0,b0,b1,b1,b3,b90,b3860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3896 : P := certify 41621 16 3 [b0,b0,b2,b767] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3897 : P := certify 2888330917 32 2 [b0,b0,b1,b1527,b3896] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3898 : P := certify 227147 18 2 [b0,b29,b45] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3899 : P := certify 1362883 21 2 [b0,b1,b3898] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3900 : P := certify 95401811 27 10 [b0,b2,b3,b3899] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3901 : P := certify 5724108661 33 11 [b0,b0,b1,b2,b3900] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3902 : P := certify 153701 18 3 [b0,b0,b2,b2,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3903 : P := certify 731765235167 40 10 [b0,b3,b21,b549,b3902] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3904 : P := certify 188379101 28 3 [b0,b0,b2,b2,b3,b5,b27,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3905 : P := certify 1705961138657 41 3 [b0,b0,b0,b0,b0,b358,b3904] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3906 : P := certify 30707300495827 45 2 [b0,b1,b1,b3905] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3907 : P := certify 109211 17 6 [b0,b2,b18,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3908 : P := certify 272809079 29 7 [b0,b188,b3907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3909 : P := certify 28372144217 35 3 [b0,b0,b0,b5,b3908] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3910 : P := certify 72916410637691 47 2 [b0,b2,b34,b3909] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3911 : P := certify 2897 12 3 [b0,b0,b0,b0,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3912 : P := certify 34513 16 11 [b0,b0,b0,b0,b1,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3913 : P := certify 414157 19 2 [b0,b0,b1,b3912] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3914 : P := certify 133541 18 2 [b0,b0,b2,b4,b108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3915 : P := certify 801247 20 17 [b0,b1,b3914] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3916 : P := certify 60894773 26 2 [b0,b0,b7,b3915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3917 : P := certify 81066233 27 3 [b0,b0,b0,b5,b166,b1680] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3918 : P := certify 1123380949 31 6 [b0,b0,b1,b20,b632,b476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3919 : P := certify 268993 19 5 [b0,b0,b0,b0,b0,b0,b1,b1,b175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3920 : P := certify 1999693963 31 2 [b0,b1,b1,b3,b16,b3919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3921 : P := certify 46751 16 11 [b0,b2,b2,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3922 : P := certify 207079 18 6 [b0,b1,b3912] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3923 : P := certify 976853 20 2 [b0,b0,b24,b3774] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3924 : P := certify 1395943 21 3 [b0,b1,b64,b186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3925 : P := certify 552301 20 6 [b0,b0,b1,b2,b2,b3,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3926 : P := certify 818341 20 2 [b0,b0,b1,b2,b8,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3927 : P := certify 83181652304609 47 3 [b0,b0,b0,b0,b0,b4,b5,b22,b32,b3926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3928 : P := certify 16183 14 3 [b0,b1,b1,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3929 : P := certify 34039 16 3 [b0,b1,b1,b10,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3930 : P := certify 67699 17 2 [b0,b1,b1,b1677] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3931 : P := certify 276151 19 6 [b0,b1,b2,b2,b3,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3932 : P := certify 22067 15 2 [b0,b4,b6,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3933 : P := certify 176537 18 3 [b0,b0,b0,b3932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3934 : P := certify 1412297 21 3 [b0,b0,b0,b3933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3935 : P := certify 1437967 21 5 [b0,b1,b1,b1,b10,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3936 : P := certify 6539497 23 5 [b0,b0,b0,b1,b7,b3049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3937 : P := certify 261579881 28 3 [b0,b0,b0,b2,b3936] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3938 : P := certify 87890840017 37 10 [b0,b0,b0,b0,b1,b3,b3937] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3939 : P := certify 833732508401263 50 5 [b0,b1,b1,b6,b10,b3938] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3940 : P := certify 59197 16 2 [b0,b0,b1,b3135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3941 : P := certify 1523849 21 3 [b0,b0,b0,b18,b3315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3942 : P := certify 402296137 29 14 [b0,b0,b0,b1,b4,b3941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3943 : P := certify 1667030709539231 51 7 [b0,b2,b3,b3940,b3942] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3944 : P := certify 2034439836951867299888617 81 5 [b0,b0,b0,b1,b1,b10,b315,b46,b3943] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3945 : P := certify 2531 12 2 [b0,b2,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3946 : P := certify 34519 16 3 [b0,b1,b4,b150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3947 : P := certify 84408113 27 3 [b0,b0,b0,b0,b752,b68] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3948 : P := certify 3145339 22 7 [b0,b1,b1,b1,b3,b15,b207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3949 : P := certify 12581357 24 2 [b0,b0,b3948] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3950 : P := certify 1408331939867 41 2 [b0,b22,b354,b3949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3951 : P := certify 3218819 22 2 [b0,b37,b1959] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3952 : P := certify 83437 17 2 [b0,b0,b1,b6,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3953 : P := certify 935996267 30 2 [b0,b19,b20,b3952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3954 : P := certify 12051210272594693 54 2 [b0,b0,b3951,b3953] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3955 : P := certify 29401 15 13 [b0,b0,b0,b1,b2,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3956 : P := certify 352813 19 2 [b0,b0,b1,b3955] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3957 : P := certify 1106219 21 2 [b0,b7,b13,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3958 : P := certify 13274629 24 2 [b0,b0,b1,b3957] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3959 : P := certify 10337 14 3 [b0,b0,b0,b0,b0,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3960 : P := certify 63965357 26 2 [b0,b0,b3,b5,b6,b3959] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3961 : P := certify 120691 17 3 [b0,b1,b1,b1,b1,b2,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3962 : P := certify 972409 20 19 [b0,b0,b0,b1,b10,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3963 : P := certify 7326129407 33 5 [b0,b2314,b3962] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3964 : P := certify 153059 18 2 [b0,b24,b1451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3965 : P := certify 2867101189 32 2 [b0,b0,b1,b3,b134,b3964] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3966 : P := certify 760498135401509315602139 80 2 [b0,b13,b119,b3963,b3965] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3967 : P := certify 78958087694609321439660131899631 106 11 [b0,b2,b7,b20,b2588,b3966] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3968 : P := certify 27737 15 3 [b0,b0,b0,b1969] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3969 : P := certify 381467 19 2 [b0,b9,b1447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3970 : P := certify 45776041 26 7 [b0,b0,b0,b1,b2,b3969] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3971 : P := certify 1281729149 31 3 [b0,b0,b3,b3970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3972 : P := certify 36026467 26 2 [b0,b1,b3,b3,b358,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3973 : P := certify 97002127032709 47 2 [b0,b0,b1,b16,b1679,b3972] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3974 : P := certify 61121 16 3 [b0,b0,b0,b0,b0,b0,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3975 : P := certify 11368507 24 2 [b0,b1,b10,b3974] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3976 : P := certify 4463 13 5 [b0,b8,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3977 : P := certify 47691619 26 3 [b0,b1,b5,b29,b3976] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3978 : P := certify 480393499 29 2 [b0,b1,b5,b3011,b1702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3979 : P := certify 5527 13 5 [b0,b1,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3980 : P := certify 22109 15 2 [b0,b0,b3979] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3981 : P := certify 15242475217 34 11 [b0,b0,b0,b0,b1,b15,b169,b3980] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3982 : P := certify 727183 20 3 [b0,b1,b1,b19,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3983 : P := certify 436097 19 3 [b0,b0,b0,b0,b0,b0,b0,b2156] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3984 : P := certify 214499 18 2 [b0,b8,b1421] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3985 : P := certify 804259 20 2 [b0,b1,b1,b3,b5,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3986 : P := certify 106451721241 37 7 [b0,b0,b0,b1,b2,b103,b3985] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3987 : P := certify 70431197 27 2 [b0,b0,b4,b4,b4,b2711] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3988 : P := certify 326562679 29 3 [b0,b1,b1,b1,b1,b5,b9,b3656] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3989 : P := certify 146953205551 38 3 [b0,b1,b1,b2,b2,b3988] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3990 : P := certify 75913 17 5 [b0,b0,b0,b1,b2509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3991 : P := certify 18023719939 35 2 [b0,b1,b3,b899,b3990] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3992 : P := certify 38174238830803 46 3 [b0,b1,b471,b3991] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3993 : P := certify 790213628135575388966168143142483 110 2 [b0,b3987,b3989,b3992] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3994 : P := certify 450122470065779747569067591270642666322821996987747 169 2 [b0,b3,b5,b3955,b3986,b3993] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3995 : P := certify 248927757868131890277330541567820045256364273970773286542188386932989391 238 7 [b0,b1,b2,b169,b3982,b3983,b3984,b3994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3996 : P := certify 27077 15 2 [b0,b0,b3,b1315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3997 : P := certify 2384581 22 6 [b0,b0,b1,b2,b4,b1567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3998 : P := certify 2842127 22 5 [b0,b3,b21,b310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3999 : P := certify 3597067 22 3 [b0,b1,b1,b4,b11,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4000 : P := certify 63761 16 3 [b0,b0,b0,b0,b2,b586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4001 : P := certify 32263067 25 2 [b0,b4,b8,b4000] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4002 : P := certify 7621237609 33 7 [b0,b0,b0,b1,b15,b169,b3980] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4003 : P := certify 28909 15 2 [b0,b0,b1,b1,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4004 : P := certify 16998493 25 13 [b0,b0,b1,b3,b3,b4003] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4005 : P := certify 169984931 28 2 [b0,b2,b4004] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4006 : P := certify 6119457517 33 2 [b0,b0,b1,b1,b4005] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4007 : P := certify 252001 18 11 [b0,b0,b0,b0,b0,b1,b1,b2,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4008 : P := certify 10080041 24 3 [b0,b0,b0,b2,b4007] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4009 : P := certify 61447929937 36 5 [b0,b0,b0,b0,b1,b27,b4008] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4010 : P := certify 7879 13 3 [b0,b1,b5,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4011 : P := certify 31517 15 2 [b0,b0,b4010] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4012 : P := certify 2560404001 32 41 [b0,b0,b0,b0,b0,b1,b2,b2,b2,b3,b4,b6,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4013 : P := certify 112490576541926699 57 2 [b0,b6,b12,b4011,b4012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4014 : P := certify 224981153083853399 58 7 [b0,b4013] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4015 : P := certify 159253314176481179418268201 88 17 [b0,b0,b0,b1,b1,b2,b2,b94,b1703,b4014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4016 : P := certify 73896491608074657474782308389882879776698065378587 166 2 [b0,b557,b4006,b4009,b4015] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4017 : P := certify 3343 12 5 [b0,b1,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4018 : P := certify 25127 15 5 [b0,b6,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4019 : P := certify 38461 16 13 [b0,b0,b1,b2,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4020 : P := certify 99611 17 2 [b0,b2,b3,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4021 : P := certify 9584807 24 5 [b0,b3,b4,b25,b472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4022 : P := certify 4274823923 32 2 [b0,b134,b4021] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4023 : P := certify 1386013 21 2 [b0,b0,b1,b7,b3456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4024 : P := certify 3355251092521 42 14 [b0,b0,b0,b1,b2,b11,b38,b40,b979] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4025 : P := certify 33552510925211 45 2 [b0,b2,b4024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4026 : P := certify 59153363165380250601097 76 5 [b0,b0,b0,b1,b15,b4023,b4025] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4027 : P := certify 6367268011121530174702081081 93 7 [b0,b0,b0,b1,b1,b2,b5,b8,b4026] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4028 : P := certify 61953517748212488599851248918131 106 2 [b0,b2,b3,b198,b4027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4029 : P := certify 495628141985699908798809991345049 109 3 [b0,b0,b0,b4028] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4030 : P := certify 1997 11 2 [b0,b0,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4031 : P := certify 19231 15 6 [b0,b1,b2,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4032 : P := certify 4363 13 2 [b0,b1,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4033 : P := certify 69809 17 3 [b0,b0,b0,b0,b4032] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4034 : P := certify 380267 19 2 [b0,b7,b489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4035 : P := certify 387631 19 6 [b0,b1,b1,b2,b16,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4036 : P := certify 755551 20 11 [b0,b1,b1,b2,b2,b8,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4037 : P := certify 33589 16 2 [b0,b0,b1,b1,b1,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4038 : P := certify 806137 20 5 [b0,b0,b0,b1,b4037] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4039 : P := certify 927001 20 14 [b0,b0,b0,b1,b1,b2,b2,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4040 : P := certify 3425879 22 7 [b0,b12,b12,b49] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4041 : P := certify 6851759 23 13 [b0,b4040] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4042 : P := certify 9377947 24 2 [b0,b1,b1,b11,b3024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4043 : P := certify 262582517 28 2 [b0,b0,b3,b4042] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4044 : P := certify 3931 12 2 [b0,b1,b2,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4045 : P := certify 28549 15 2 [b0,b0,b1,b1,b5,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4046 : P := certify 463501 19 2 [b0,b0,b1,b1,b2,b2,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4047 : P := certify 3978523 22 2 [b0,b1,b1,b90,b1032] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4048 : P := certify 4759 13 3 [b0,b1,b5,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4049 : P := certify 17827 15 2 [b0,b1,b2001] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4050 : P := certify 4457 13 3 [b0,b0,b0,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4051 : P := certify 6733 13 2 [b0,b0,b1,b1,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4052 : P := certify 25849 15 7 [b0,b0,b0,b1,b1,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4053 : P := certify 568679 20 11 [b0,b4,b4052] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4054 : P := certify 11808888988847 44 5 [b0,b10,b13,b569,b4053] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4055 : P := certify 20597276734348736647 65 5 [b0,b1,b1,b3,b25,b27,b4054] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4056 : P := certify 259316573843 38 2 [b0,b64,b34,b410,b2758] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4057 : P := certify 33157029794959983067039 75 3 [b0,b1,b1,b5,b25,b3378,b2294,b4056] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4058 : P := certify 2447 12 5 [b0,b2449] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4059 : P := certify 27943 15 5 [b0,b1,b626] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4060 : P := certify 111773 17 2 [b0,b0,b4059] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4061 : P := certify 5009665861 33 11 [b0,b0,b1,b1,b1,b2,b90,b4060] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4062 : P := certify 88116165754061081804047 77 3 [b0,b1,b1,b4,b25,b169,b1053,b4058,b4061] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4063 : P := certify 23593 15 5 [b0,b0,b0,b1,b742] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4064 : P := certify 7529 13 3 [b0,b0,b0,b181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4065 : P := certify 3312761 22 6 [b0,b0,b0,b2,b4,b4064] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4066 : P := certify 5995337 23 3 [b0,b0,b0,b7,b3173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4067 : P := certify 19753 15 5 [b0,b0,b0,b1,b2570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4068 : P := certify 474073 19 10 [b0,b0,b0,b1,b4067] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4069 : P := certify 18757 15 2 [b0,b0,b1,b1,b590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4070 : P := certify 112543 17 3 [b0,b1,b4069] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4071 : P := certify 213414390557 38 2 [b0,b0,b4068,b4070] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4072 : P := certify 1266428851 31 2 [b0,b1,b2,b2,b7,b173,b1536] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4073 : P := certify 7598573107 33 2 [b0,b1,b4072] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4074 : P := certify 230513277217463731 58 3 [b0,b1,b1,b1,b2,b3,b3,b727,b4073] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4075 : P := certify 32233 15 5 [b0,b0,b0,b1,b6,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4076 : P := certify 108461 17 2 [b0,b0,b2,b4,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4077 : P := certify 267511 19 3 [b0,b1,b2,b11,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4078 : P := certify 5413 13 5 [b0,b0,b1,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4079 : P := certify 552127 20 3 [b0,b1,b6,b4078] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4080 : P := certify 119211929 27 3 [b0,b0,b0,b4,b7,b11,b12,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4081 : P := certify 18077 15 2 [b0,b0,b575] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4082 : P := certify 1324577 21 3 [b0,b0,b0,b0,b0,b4,b15,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4083 : P := certify 8901019 24 3 [b0,b1,b1,b3,b12,b52] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4084 : P := certify 103511 17 7 [b0,b2,b4,b181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4085 : P := certify 511831 19 3 [b0,b1,b1,b2,b4,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4086 : P := certify 12761663 24 5 [b0,b6,b6,b958] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4087 : P := certify 45869891 26 2 [b0,b2,b4,b4,b353,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4088 : P := certify 65628751 26 13 [b0,b1,b2,b2,b2,b2,b4,b11,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4089 : P := certify 190295821 28 14 [b0,b0,b1,b1,b2,b4,b5,b2835] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4090 : P := certify 473257 19 5 [b0,b0,b0,b1,b1,b1,b3,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4091 : P := certify 1893029 21 2 [b0,b0,b4090] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4092 : P := certify 3786059 22 2 [b0,b4091] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4093 : P := certify 348317429 29 2 [b0,b0,b8,b4092] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4094 : P := certify 31348568611 35 17 [b0,b1,b1,b2,b4093] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4095 : P := certify 77807147292503 47 5 [b0,b6,b94,b4094] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4096 : P := certify 217548783829838389 58 7 [b0,b0,b1,b174,b4095] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4097 : P := certify 179058312604392742511009 78 3 [b0,b0,b0,b0,b0,b6,b6,b21,b4096] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4098 : P := certify 29287 15 5 [b0,b1,b1,b401] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4099 : P := certify 14526353 24 3 [b0,b0,b0,b0,b10,b4098] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4100 : P := certify 29052707 25 2 [b0,b4099] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4101 : P := certify 44983 16 3 [b0,b1,b1,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4102 : P := certify 32117863 25 3 [b0,b1,b3,b6,b4101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4103 : P := certify 175673 18 5 [b0,b0,b0,b3,b2578] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4104 : P := certify 188519 18 7 [b0,b4,b4,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4105 : P := certify 2621 12 2 [b0,b0,b2,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4106 : P := certify 4243 13 2 [b0,b1,b3,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4107 : P := certify 1493537 21 3 [b0,b0,b0,b0,b0,b4,b4106] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4108 : P := certify 8961223 24 3 [b0,b1,b4107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4109 : P := certify 2783017936080671 52 7 [b0,b2,b6,b6,b12,b4105,b4108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4110 : P := certify 2974602545345365208147258362099 102 2 [b0,b1,b1,b4,b96,b4103,b4104,b4109] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4111 : P := certify 83269018463382699095374693365201033272890528771 156 2 [b0,b1,b2,b4100,b4102,b4110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4112 : P := certify 3320934994356628805321733520790947608989420068445023 172 3 [b0,b1,b6,b6,b8,b4111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4113 : P := certify 6521 13 6 [b0,b0,b0,b2,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4114 : P := certify 14591 14 11 [b0,b2,b1949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4115 : P := certify 3822491 22 2 [b0,b2,b3,b3,b9,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4116 : P := certify 252727 18 5 [b0,b1,b94,b354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4117 : P := certify 1516363 21 2 [b0,b1,b4116] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4118 : P := certify 346766149 29 2 [b0,b0,b1,b1,b353,b2074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4119 : P := certify 5258233579960871 53 11 [b0,b2,b4117,b4118] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4120 : P := certify 663178935571824972263 70 5 [b0,b7,b3046,b4119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4121 : P := certify 80216641 27 13 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b8,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4122 : P := certify 70297 17 5 [b0,b0,b0,b1,b9,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4123 : P := certify 7821525409 33 14 [b0,b0,b0,b0,b0,b1,b7,b17,b4122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4124 : P := certify 18503 15 5 [b0,b4,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4125 : P := certify 3559 12 3 [b0,b1,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4126 : P := certify 192187 18 2 [b0,b1,b1,b1,b4125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4127 : P := certify 242237176475321 48 3 [b0,b0,b0,b2,b5,b28,b4124,b4126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4128 : P := certify 117431253937353163739 67 6 [b0,b3,b10,b304,b4127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4129 : P := certify 1409175047248237964869 71 2 [b0,b0,b1,b4128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4130 : P := certify 373060965528607607820406611923507593134445229 149 2 [b0,b0,b11,b59,b4121,b4123,b4129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4131 : P := certify 3727 12 3 [b0,b1,b1,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4132 : P := certify 14543 14 5 [b0,b4,b558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4133 : P := certify 4313591 23 17 [b0,b2,b22,b1509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4134 : P := certify 4931 13 6 [b0,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4135 : P := certify 867857 20 3 [b0,b0,b0,b0,b4,b4134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4136 : P := certify 709907027 30 2 [b0,b298,b4135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4137 : P := certify 111767762330881 47 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b12,b4136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4138 : P := certify 71443 17 11 [b0,b1,b1,b1,b1,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4139 : P := certify 3543613 22 5 [b0,b0,b1,b14,b17,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4140 : P := certify 62129 16 3 [b0,b0,b0,b0,b4,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4141 : P := certify 20369 15 3 [b0,b0,b0,b0,b7,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4142 : P := certify 25683401 25 3 [b0,b0,b0,b2,b2,b35,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4143 : P := certify 33739726204330687 55 3 [b0,b1,b1,b1491,b4141,b4142] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4144 : P := certify 6079024803111697632606701 83 2 [b0,b0,b2,b2,b9,b4140,b4143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4145 : P := certify 12312035854466067000865880208732710873 124 3 [b0,b0,b0,b4138,b4139,b4144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4146 : P := certify 585852469 30 2 [b0,b0,b1,b13,b21,b1358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4147 : P := certify 23027 15 2 [b0,b9,b393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4148 : P := certify 5848859 23 2 [b0,b27,b4147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4149 : P := certify 70186309 27 2 [b0,b0,b1,b4148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4150 : P := certify 7018630901 33 2 [b0,b0,b2,b2,b4149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4151 : P := certify 4253290326007 42 3 [b0,b1,b23,b4150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4152 : P := certify 14163456785603311 54 3 [b0,b1,b1,b2,b11,b4151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4153 : P := certify 106261 17 2 [b0,b0,b1,b2,b3,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4154 : P := certify 11438521048291333 54 2 [b0,b0,b1,b9,b13,b31,b2264,b4153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4155 : P := certify 68631126289747999 56 3 [b0,b1,b4154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4156 : P := certify 59621 16 3 [b0,b0,b2,b4,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4157 : P := certify 119243 17 2 [b0,b4156] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4158 : P := certify 23271571 25 10 [b0,b1,b1,b1,b2,b3,b3,b561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4159 : P := certify 11801 14 3 [b0,b0,b0,b2,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4160 : P := certify 153649 18 7 [b0,b0,b0,b0,b1,b1,b4,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4161 : P := certify 246247 18 3 [b0,b1,b3,b4,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4162 : P := certify 220553 18 3 [b0,b0,b0,b7,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4163 : P := certify 33057806959 35 3 [b0,b1,b1,b4,b178,b4162] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4164 : P := certify 154823 18 5 [b0,b166,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4165 : P := certify 12553493 24 2 [b0,b0,b3,b8,b23,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4166 : P := certify 23535794707 35 5 [b0,b1,b8,b18,b558,b897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4167 : P := certify 29917 15 2 [b0,b0,b1,b1,b1,b170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4168 : P := certify 70601370627701 47 2 [b0,b0,b2,b2,b4,b8,b11,b658,b4167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4169 : P := certify 6529 13 7 [b0,b0,b0,b0,b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4170 : P := certify 11119 14 3 [b0,b1,b6,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4171 : P := certify 13669 14 6 [b0,b0,b1,b6,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4172 : P := certify 15739 14 2 [b0,b1,b13,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4173 : P := certify 26317 15 6 [b0,b0,b1,b1,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4174 : P := certify 29059 15 2 [b0,b1,b9,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4175 : P := certify 2092249 21 21 [b0,b0,b0,b1,b1,b4174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4176 : P := certify 23671 15 3 [b0,b1,b1,b2,b168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4177 : P := certify 662789 20 10 [b0,b0,b3,b4176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4178 : P := certify 1325579 21 2 [b0,b4177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4179 : P := certify 15906949 24 2 [b0,b0,b1,b4178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4180 : P := certify 38039 16 7 [b0,b3,b4,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4181 : P := certify 74480363 27 2 [b0,b4,b21,b4180] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4182 : P := certify 76511 17 7 [b0,b2,b3,b183] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4183 : P := certify 1326700741 31 13 [b0,b0,b1,b2,b6,b6,b4182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4184 : P := certify 8369 14 3 [b0,b0,b0,b0,b150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4185 : P := certify 13159 14 3 [b0,b1,b1,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4186 : P := certify 98519 17 7 [b0,b3,b10,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4187 : P := certify 1531987 21 3 [b0,b1,b328,b1149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4188 : P := certify 29851 15 2 [b0,b1,b2,b2,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4189 : P := certify 3044803 22 5 [b0,b1,b6,b4188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4190 : P := certify 67733 17 2 [b0,b0,b3,b12,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4191 : P := certify 8127961 23 17 [b0,b0,b0,b1,b2,b4190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4192 : P := certify 48767767 26 5 [b0,b1,b4191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4193 : P := certify 99995282631947 47 2 [b0,b5,b6,b481,b4192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4194 : P := certify 7416361 23 11 [b0,b0,b0,b1,b1,b1,b1,b1,b2,b3,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4195 : P := certify 47392381 26 6 [b0,b0,b1,b1,b2,b3,b9,b399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4196 : P := certify 1184767 21 3 [b0,b1,b4,b9,b697] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4197 : P := certify 5449928201 33 6 [b0,b0,b0,b2,b2,b8,b4196] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4198 : P := certify 12253 14 2 [b0,b0,b1,b752] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4199 : P := certify 201701 18 2 [b0,b0,b2,b2,b350] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4200 : P := certify 33885769 26 13 [b0,b0,b0,b1,b3,b4199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4201 : P := certify 184349833435309 48 7 [b0,b0,b1,b11,b4198,b4200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4202 : P := certify 84179842077657862011867889681 97 29 [b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b33,b34,b928,b4201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4203 : P := certify 5712713 23 3 [b0,b0,b0,b495,b1148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4204 : P := certify 23696191 25 3 [b0,b1,b1,b2,b3,b9,b399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4205 : P := certify 6688723 23 5 [b0,b1,b7,b8,b475] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4206 : P := certify 80264677 27 2 [b0,b0,b1,b4205] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4207 : P := certify 321058709 29 2 [b0,b0,b4206] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4208 : P := certify 29324808311 35 13 [b0,b2,b3,b15,b15,b140,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4209 : P := certify 16061 14 12 [b0,b0,b2,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4210 : P := certify 15833633 24 3 [b0,b0,b0,b0,b0,b11,b13,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4211 : P := certify 105281847559783 47 3 [b0,b1,b1,b8,b4209,b4210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4212 : P := certify 197748738449921 48 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b2,b3,b15,b26,b287,b2428] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4213 : P := certify 236377 18 10 [b0,b0,b0,b1,b1,b3,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4214 : P := certify 109912203092239643840221 77 10 [b0,b0,b1,b1,b2,b3,b3,b3,b7,b27,b166,b150,b418,b4213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4215 : P := certify 143498837 28 3 [b0,b0,b5,b6,b169,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4216 : P := certify 1315884335291 41 2 [b0,b2,b3,b28,b4215] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4217 : P := certify 34673 16 3 [b0,b0,b0,b0,b4,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4218 : P := certify 5647873292133601 53 31 [b0,b0,b0,b0,b0,b1,b2,b2,b4,b52,b1061,b4217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4219 : P := certify 8697724869885745541 63 2 [b0,b0,b2,b3,b4,b4218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4220 : P := certify 36614110124735294634435619027766763481 125 13 [b0,b0,b0,b1,b2,b15,b548,b4216,b4219] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4221 : P := certify 2819 12 2 [b0,b3646] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4222 : P := certify 5639 13 7 [b0,b4221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4223 : P := certify 8681 14 15 [b0,b0,b0,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4224 : P := certify 49477 16 11 [b0,b0,b1,b3,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4225 : P := certify 290657 19 3 [b0,b0,b0,b0,b0,b10,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4226 : P := certify 57413 16 2 [b0,b0,b10,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4227 : P := certify 344479 19 6 [b0,b1,b4226] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4228 : P := certify 384773 19 3 [b0,b0,b9,b10,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4229 : P := certify 7703 13 5 [b0,b897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4230 : P := certify 46219 16 3 [b0,b1,b4229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4231 : P := certify 1109257 21 10 [b0,b0,b0,b1,b4230] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4232 : P := certify 3262949 22 2 [b0,b0,b5,b28,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4233 : P := certify 10937 14 3 [b0,b0,b0,b804] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4234 : P := certify 3770202641 32 11 [b0,b0,b0,b0,b2,b10,b198,b4233] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4235 : P := certify 17837 15 2 [b0,b0,b3,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4236 : P := certify 5662783739 33 2 [b0,b30,b127,b4235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4237 : P := certify 34381 16 6 [b0,b0,b1,b1,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4238 : P := certify 15884023 24 3 [b0,b1,b3,b4,b4237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4239 : P := certify 63536093 26 2 [b0,b0,b4238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4240 : P := certify 6988970231 33 11 [b0,b2,b4,b4239] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4241 : P := certify 19559 15 13 [b0,b3,b4,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4242 : P := certify 39119 16 11 [b0,b4241] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4243 : P := certify 1486523 21 2 [b0,b7,b4242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4244 : P := certify 29525319827 35 2 [b0,b1666,b4243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4245 : P := certify 14251 14 3 [b0,b1,b2,b2,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4246 : P := certify 10403231 24 11 [b0,b2,b94,b4245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4247 : P := certify 1236964972363 41 2 [b0,b1,b3,b7,b74,b4246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4248 : P := certify 268547 19 2 [b0,b7,b11,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4249 : P := certify 14627 14 2 [b0,b19,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4250 : P := certify 259161187 28 3 [b0,b1,b3567,b4249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4251 : P := certify 16842464147039939 54 2 [b0,b4,b4,b4248,b4250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4252 : P := certify 390347 19 2 [b0,b4,b4,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4253 : P := certify 12823 14 3 [b0,b1,b1112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4254 : P := certify 138103711 28 3 [b0,b1,b2,b225,b4253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4255 : P := certify 1141629180401976895873 70 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b10,b151,b4252,b4254] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4256 : P := certify 8677 14 2 [b0,b0,b1,b1,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4257 : P := certify 10891 14 2 [b0,b1,b1,b2,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4258 : P := certify 13103 14 5 [b0,b1540] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4259 : P := certify 23761 15 7 [b0,b0,b0,b0,b1,b1,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4260 : P := certify 5791 13 6 [b0,b1,b2,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4261 : P := certify 335879 19 11 [b0,b9,b4260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4262 : P := certify 3744967 22 3 [b0,b1,b16,b19,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4263 : P := certify 4194919 23 6 [b0,b1,b1,b3,b5,b5,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4264 : P := certify 108749551 27 6 [b0,b1,b2,b2,b3,b5,b10,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4265 : P := certify 19836600649 35 11 [b0,b0,b0,b1,b9,b12,b172,b467] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4266 : P := certify 9311 14 7 [b0,b2,b3,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4267 : P := certify 74489 17 3 [b0,b0,b0,b4266] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4268 : P := certify 4618319 23 17 [b0,b10,b4267] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4269 : P := certify 60463032349 36 6 [b0,b0,b1,b303,b4268] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4270 : P := certify 241852129397 38 2 [b0,b0,b4269] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4271 : P := certify 3431881716143431 52 12 [b0,b1,b2,b4,b13,b4270] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4272 : P := certify 176926093 28 2 [b0,b0,b1,b3,b119,b488] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4273 : P := certify 4093204977277417 52 19 [b0,b0,b0,b1,b1,b1,b3,b4,b5,b164,b4272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4274 : P := certify 4889 13 3 [b0,b0,b0,b5,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4275 : P := certify 168643 18 2 [b0,b1,b1,b1,b1,b1,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4276 : P := certify 68611 17 2 [b0,b1,b2,b3011] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4277 : P := certify 86977595801949844993 67 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b3,b4,b5,b4274,b4275,b4276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4278 : P := certify 289381 19 17 [b0,b0,b1,b2,b3,b5,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4279 : P := certify 468121 19 14 [b0,b0,b0,b1,b2,b14,b90] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4280 : P := certify 6796847 23 5 [b0,b3,b9,b3622] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4281 : P := certify 94693 17 5 [b0,b0,b1,b5,b108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4282 : P := certify 249231977 28 3 [b0,b0,b0,b3,b14,b4281] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4283 : P := certify 32381 15 2 [b0,b0,b2,b1437] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4284 : P := certify 396732013 29 23 [b0,b0,b1,b752,b4283] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4285 : P := certify 420778751 29 7 [b0,b2,b2,b2,b2,b3,b7,b3945] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4286 : P := certify 2216897 22 3 [b0,b0,b0,b0,b0,b0,b4,b14,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4287 : P := certify 17735177 25 3 [b0,b0,b0,b4286] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4288 : P := certify 30327152671 35 3 [b0,b1,b1,b2,b7,b4287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4289 : P := certify 2129861 22 2 [b0,b0,b2,b25,b1058] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4290 : P := certify 929007030703 40 5 [b0,b1,b198,b150,b4289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4291 : P := certify 77081 17 3 [b0,b0,b0,b2,b12,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4292 : P := certify 48715193 26 3 [b0,b0,b0,b20,b4291] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4293 : P := certify 97430387 27 2 [b0,b4292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4294 : P := certify 17874383938247 45 5 [b0,b4,b10,b439,b4293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4295 : P := certify 428985214517929 49 14 [b0,b0,b0,b1,b4294] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4296 : P := certify 2185103 22 5 [b0,b287,b2340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4297 : P := certify 2827469 22 2 [b0,b0,b3,b2326] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4298 : P := certify 5654939 23 2 [b0,b4297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4299 : P := certify 1491477035689218775711 71 6 [b0,b1,b2,b7,b297,b354,b4296,b4298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4300 : P := certify 531623 20 5 [b0,b3,b5,b8,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4301 : P := certify 362233 19 5 [b0,b0,b0,b1,b1,b1,b1,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4302 : P := certify 87743 17 5 [b0,b7,b2915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4303 : P := certify 444967741667 39 2 [b0,b3,b4301,b4302] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4304 : P := certify 25349242986637720573561 75 7 [b0,b0,b0,b1,b2,b7,b14,b4300,b4303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4305 : P := certify 53569 16 19 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4306 : P := certify 118189 17 13 [b0,b0,b1,b1,b3,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4307 : P := certify 141601 18 7 [b0,b0,b0,b0,b0,b1,b2,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4308 : P := certify 172589 18 2 [b0,b0,b5,b3046] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4309 : P := certify 488051 19 2 [b0,b2,b2,b13,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4310 : P := certify 547889 20 3 [b0,b0,b0,b0,b4,b4,b358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4311 : P := certify 49843 16 2 [b0,b1,b1,b1,b5,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4312 : P := certify 104670301 27 11 [b0,b0,b1,b2,b2,b3,b4311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4313 : P := certify 698229487 30 5 [b0,b1,b1,b26,b358,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4314 : P := certify 123401 17 3 [b0,b0,b0,b2,b2,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4315 : P := certify 246803 18 2 [b0,b4314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4316 : P := certify 947723521 30 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b4315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4317 : P := certify 5827 13 2 [b0,b1,b1416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4318 : P := certify 4211907103 32 3 [b0,b1,b1,b5,b2529,b4317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4319 : P := certify 16553 15 3 [b0,b0,b0,b1858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4320 : P := certify 33107 16 2 [b0,b4319] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4321 : P := certify 18672349 25 2 [b0,b0,b1,b14,b4320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4322 : P := certify 17701386853 35 5 [b0,b0,b1,b20,b4321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4323 : P := certify 177013868531 38 2 [b0,b2,b4322] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4324 : P := certify 269089806001 38 37 [b0,b0,b0,b0,b1,b2,b2,b2,b12,b164,b440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4325 : P := certify 20051 15 2 [b0,b2,b2,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4326 : P := certify 211661 18 2 [b0,b0,b2,b7,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4327 : P := certify 423323 19 2 [b0,b4326] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4328 : P := certify 270055782032969 48 3 [b0,b0,b0,b12,b22,b4325,b4327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4329 : P := certify 184711 18 3 [b0,b1,b2,b14,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4330 : P := certify 842887 20 3 [b0,b1,b1,b1,b1,b4,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4331 : P := certify 4710883168879506001 63 19 [b0,b0,b0,b0,b1,b1,b2,b2,b2,b12,b12,b4329,b4330] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4332 : P := certify 37813 16 2 [b0,b0,b1,b8,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4333 : P := certify 43649 16 3 [b0,b0,b0,b0,b0,b0,b0,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4334 : P := certify 58537 16 7 [b0,b0,b0,b1,b1,b1,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4335 : P := certify 234149 18 2 [b0,b0,b4334] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4336 : P := certify 262621 19 6 [b0,b0,b1,b1,b2,b1949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4337 : P := certify 4010707 22 2 [b0,b1,b1,b3,b198,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4338 : P := certify 6491257 23 7 [b0,b0,b0,b1,b224,b864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4339 : P := certify 656833 20 10 [b0,b0,b0,b0,b0,b0,b1,b4,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4340 : P := certify 74878963 27 3 [b0,b1,b7,b4339] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4341 : P := certify 236458529 28 3 [b0,b0,b0,b0,b0,b829,b3396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4342 : P := certify 227376585863531112677002031251 98 2 [b0,b1,b1,b2,b2,b2,b2,b2,b2,b2,b3,b3,b9,b10,b13,b27,b277,b299,b1975,b1981] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4343 : P := certify 14071 14 7 [b0,b1,b2,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4344 : P := certify 38971 16 2 [b0,b1,b1,b2,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4345 : P := certify 131311 18 3 [b0,b1,b1,b2,b1949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4346 : P := certify 16529 15 3 [b0,b0,b0,b0,b385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4347 : P := certify 5960555749 33 2 [b0,b0,b1,b1,b1,b1,b1,b3,b15,b4346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4348 : P := certify 37811 16 6 [b0,b2,b7,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4349 : P := certify 17154094481 34 3 [b0,b0,b0,b0,b2,b15,b164,b4348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4350 : P := certify 112660001 27 3 [b0,b0,b0,b0,b0,b2,b2,b2,b2,b13,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4351 : P := certify 27145365052629449 55 3 [b0,b0,b0,b14,b15,b164,b26,b4350] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4352 : P := certify 1112969771 31 2 [b0,b2,b4,b6,b8,b26,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4353 : P := certify 2225939543 32 5 [b0,b4352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4354 : P := certify 1700493158237593 51 5 [b0,b0,b0,b1,b198,b32,b4353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4355 : P := certify 5195907859789712539291 73 10 [b0,b1,b2,b224,b395,b4354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4356 : P := certify 1080748834836260208172529 80 3 [b0,b0,b0,b0,b5,b4355] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4357 : P := certify 4871 13 11 [b0,b2,b39] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4358 : P := certify 9743 14 5 [b0,b4357] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4359 : P := certify 15193 14 5 [b0,b0,b0,b1,b1,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4360 : P := certify 18049 15 13 [b0,b0,b0,b0,b0,b0,b0,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4361 : P := certify 19087 15 19 [b0,b1,b1097] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4362 : P := certify 190871 18 7 [b0,b2,b4361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4363 : P := certify 292969 19 11 [b0,b0,b0,b1,b1,b5,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4364 : P := certify 23842223 25 5 [b0,b635,b651] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4365 : P := certify 359501 19 2 [b0,b0,b2,b2,b2,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4366 : P := certify 890843479 30 3 [b0,b1,b3,b16,b4365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4367 : P := certify 2917 12 5 [b0,b0,b1,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4368 : P := certify 4842221 23 2 [b0,b0,b2,b90,b4367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4369 : P := certify 1113710831 31 17 [b0,b2,b8,b4368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4370 : P := certify 16451736395533 44 2 [b0,b0,b1,b1229,b4369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4371 : P := certify 353819 19 2 [b0,b7,b4266] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4372 : P := certify 36767 16 5 [b0,b10,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4373 : P := certify 504590309 29 2 [b0,b0,b14,b94,b4372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4374 : P := certify 1009180619 30 2 [b0,b4373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4375 : P := certify 20183612381 35 2 [b0,b0,b2,b4374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4376 : P := certify 60272956433838849161 66 3 [b0,b0,b0,b2,b167,b4371,b4375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4377 : P := certify 9547 14 2 [b0,b1,b11,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4378 : P := certify 38189 16 2 [b0,b0,b4377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4379 : P := certify 47889007 26 3 [b0,b1,b4,b7,b4378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4380 : P := certify 15516038269 34 2 [b0,b0,b1,b1,b1,b1,b4379] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4381 : P := certify 4157 13 2 [b0,b0,b941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4382 : P := certify 3635377 22 13 [b0,b0,b0,b0,b1,b15,b834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4383 : P := certify 1390328121389 41 3 [b0,b0,b8,b4381,b4382] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4384 : P := certify 15401 14 6 [b0,b0,b0,b2,b2,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4385 : P := certify 30803 15 2 [b0,b4384] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4386 : P := certify 10669663641337 44 5 [b0,b0,b0,b1,b3,b28,b4172,b4385] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4387 : P := certify 3593875704495823757388199894268773153439 132 7 [b0,b11,b167,b4380,b4383,b4386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4388 : P := certify 8543 14 5 [b0,b898] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4389 : P := certify 15733 14 6 [b0,b0,b1,b1,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4390 : P := certify 1831 11 3 [b0,b1,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4391 : P := certify 29297 15 3 [b0,b0,b0,b0,b4390] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4392 : P := certify 36343 16 13 [b0,b1,b1,b1,b144] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4393 : P := certify 208141 18 2 [b0,b0,b1,b2,b1246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4394 : P := certify 1654351 21 3 [b0,b1,b2,b2,b12,b439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4395 : P := certify 129702779 27 2 [b0,b7,b238,b196] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4396 : P := certify 6866365508525729 53 3 [b0,b0,b0,b0,b0,b4394,b4395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4397 : P := certify 131447 18 5 [b0,b3,b12,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4398 : P := certify 3058681 22 7 [b0,b0,b0,b1,b2,b19,b225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4399 : P := certify 85643069 27 2 [b0,b0,b3,b4398] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4400 : P := certify 56675157341441 46 6 [b0,b0,b0,b0,b0,b0,b0,b0,b2,b4,b14,b4399] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4401 : P := certify 98381786849639578047163 77 2 [b0,b1,b10,b19,b4397,b4400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4402 : P := certify 7867 13 3 [b0,b1,b1,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4403 : P := certify 9461 14 3 [b0,b0,b2,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4404 : P := certify 23561 15 3 [b0,b0,b0,b2,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4405 : P := certify 47123 16 2 [b0,b4404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4406 : P := certify 548749 20 2 [b0,b0,b1,b1,b1,b1968] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4407 : P := certify 24534827 25 2 [b0,b10,b36,b272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4408 : P := certify 34056839 26 11 [b0,b4030,b2710] (by decide +kernel)
set_option maxRecDepth 8192 in
def b4409 : P := certify 59327013539 36 2 [b0,b5,b18,b4408] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass801 : Run 801 17300257309866382959765983532022701631795205819686601865736901008897590255993762952969693561138288325032346466815939399808664543882325557801659628627630595534049447906276642257035489237353274080804934402235079042986633561228504536906470092668210578734448023831585169668972713652170066798794967164174021281493244424290463748786377546128535311733331961276112223743442025817477801940958198965613762531434128636134315317749764006232957468343877714698651222519288267474850757277704999238684989887588042284600486018616721490283275844945558279110327678300149645160594887410431398608172069668740370324339804371834625801780445790774976037483375869363598717171080662022358934812350218240000000000000000000000000 811 84239516290982997401430842852840360434957327853219621609750002282905990797500532898846741625329971249261027219836077806414115210768066786473137465675060778692878549496533618780616636537658141621893897384783065074990234214194003914840436812413558236484658177231476580390753379272460863210869866287498849371848975513023255395170631318712489170342098740076762615682359768005850917856899435587208172193879087577412957677511583575983051091195897955936529554346391769449213548127971737879911129027540258079785447951719193249334328748204903648696805792360595442940550038630315383279610531136217948714458596840204456100966187436537948900352532579468761867319943090634519213848236087183199436800000000000000000000000000 :=
  sound [
    ([(b0,208),(b1,59),(b2,25),(b3,21),(b4,12),(b5,14),(b6,5),(b7,7),(b8,9),(b9,2),(b10,6),(b11,2),(b12,2),(b13,6),(b14,2),(b15,4),(b16,1),(b17,2),(b18,2),(b19,1),(b20,2),(b21,1),(b22,3),(b23,2),(b24,1),(b25,1),(b26,1),(b27,1),(b28,2),(b29,2),(b30,4),(b31,1),(b32,1),(b33,1),(b34,1),(b35,1),(b36,2),(b37,1),(b38,1),(b39,1),(b40,1),(b41,1),(b42,1),(b43,1),(b44,1),(b45,1),(b46,1),(b47,1),(b49,1),(b50,1),(b51,1),(b52,1),(b53,1),(b55,1),(b56,1),(b57,1),(b58,1),(b59,1),(b60,1),(b62,1),(b63,1),(b65,1),(b66,1),(b67,1),(b68,1),(b69,1),(b70,1),(b71,1),(b73,1),(b75,1),(b76,1),(b77,1),(b80,1),(b81,1),(b82,1),(b83,1),(b84,1),(b85,1),(b86,1),(b88,1),(b89,1),(b92,1),(b93,1),(b95,1),(b97,1),(b98,1),(b99,1),(b100,1),(b102,1),(b104,1),(b106,1),(b107,1),(b110,1),(b111,1),(b113,1),(b114,1),(b116,1),(b117,1),(b118,1),(b120,1),(b122,1),(b124,1),(b126,1),(b130,1),(b133,1),(b139,1),(b143,1),(b148,1),(b163,1)],9),
    ([(b0,181),(b1,49),(b2,35),(b3,25),(b4,11),(b5,9),(b6,12),(b7,5),(b8,8),(b9,1),(b10,5),(b11,3),(b12,2),(b13,5),(b14,2),(b15,2),(b16,1),(b17,5),(b18,3),(b19,1),(b94,2),(b20,2),(b90,2),(b21,3),(b22,1),(b23,2),(b24,1),(b164,2),(b28,3),(b29,1),(b165,1),(b96,1),(b30,1),(b31,1),(b166,1),(b167,2),(b33,1),(b168,1),(b169,2),(b170,1),(b36,2),(b171,1),(b37,1),(b79,1),(b38,1),(b172,1),(b173,1),(b175,1),(b176,1),(b150,1),(b41,1),(b177,1),(b178,1),(b180,1),(b181,1),(b182,1),(b183,1),(b184,1),(b185,1),(b186,1),(b187,1),(b188,1),(b189,1),(b52,1),(b60,1),(b192,1),(b193,1),(b194,1),(b195,1),(b196,1),(b197,1),(b199,1),(b200,1),(b201,1),(b202,1),(b203,1),(b204,1),(b205,1),(b206,1),(b84,1),(b208,1),(b210,1),(b212,1),(b214,1),(b215,1),(b216,1),(b218,1),(b219,1),(b220,1),(b223,1),(b226,1),(b227,1),(b229,1),(b230,1),(b231,1),(b232,1),(b234,1),(b237,1),(b239,1),(b241,1),(b242,1),(b243,1),(b245,1),(b247,1),(b254,1),(b257,1),(b261,1),(b268,1),(b276,1),(b284,1),(b296,1)],9),
    ([(b0,217),(b1,63),(b2,25),(b3,23),(b4,12),(b5,10),(b6,4),(b7,8),(b8,3),(b9,1),(b10,3),(b11,6),(b12,3),(b13,4),(b15,3),(b16,1),(b17,3),(b18,3),(b19,1),(b94,2),(b20,2),(b90,1),(b22,1),(b23,3),(b27,3),(b28,1),(b29,1),(b198,3),(b165,1),(b207,3),(b30,1),(b31,1),(b87,1),(b64,1),(b174,1),(b34,1),(b168,1),(b35,1),(b140,1),(b36,1),(b171,1),(b37,1),(b244,1),(b297,2),(b277,1),(b298,1),(b173,1),(b299,1),(b150,1),(b300,1),(b40,2),(b42,1),(b177,1),(b45,1),(b302,1),(b127,1),(b246,1),(b303,1),(b304,1),(b235,1),(b305,1),(b306,1),(b307,1),(b308,1),(b52,1),(b53,1),(b309,1),(b310,1),(b57,1),(b311,1),(b312,1),(b313,1),(b259,1),(b62,1),(b63,1),(b65,1),(b68,1),(b71,1),(b314,1),(b317,1),(b318,1),(b319,1),(b320,1),(b321,1),(b322,1),(b201,1),(b323,1),(b324,1),(b325,1),(b326,1),(b84,1),(b327,1),(b85,1),(b330,1),(b331,1),(b332,1),(b334,1),(b335,1),(b336,1),(b339,1),(b342,1),(b343,1),(b345,1),(b346,1),(b347,1),(b116,1),(b349,1),(b352,1),(b357,1),(b359,1),(b361,1),(b362,1),(b365,1),(b368,1),(b371,1),(b375,1),(b376,1),(b379,1),(b380,1),(b384,1),(b387,1),(b391,1)],9),
    ([(b0,239),(b1,77),(b2,31),(b3,31),(b4,15),(b5,10),(b6,12),(b7,10),(b8,7),(b9,7),(b10,1),(b11,1),(b12,3),(b13,4),(b14,2),(b15,3),(b16,1),(b17,1),(b18,3),(b19,1),(b94,2),(b20,2),(b90,2),(b21,2),(b22,2),(b24,2),(b25,2),(b27,3),(b28,1),(b29,2),(b207,1),(b96,1),(b30,1),(b31,2),(b87,2),(b134,1),(b190,1),(b35,2),(b244,1),(b392,1),(b297,1),(b38,1),(b393,1),(b298,1),(b301,1),(b173,1),(b394,1),(b299,1),(b191,1),(b150,1),(b395,1),(b108,1),(b41,1),(b366,1),(b396,1),(b397,1),(b43,1),(b177,1),(b47,1),(b180,1),(b125,1),(b183,1),(b398,1),(b187,1),(b399,1),(b400,1),(b401,1),(b53,1),(b402,1),(b55,1),(b403,1),(b404,1),(b405,1),(b196,1),(b406,1),(b407,1),(b70,1),(b408,1),(b409,1),(b411,1),(b412,1),(b413,1),(b414,1),(b415,1),(b417,1),(b418,1),(b208,1),(b212,1),(b421,1),(b422,1),(b423,1),(b424,1),(b92,1),(b426,1),(b427,1),(b428,1),(b429,1),(b430,1),(b431,1),(b434,1),(b437,1),(b438,1),(b441,1),(b445,1),(b447,1),(b242,1),(b449,1),(b247,1),(b450,1),(b455,1),(b463,1),(b470,1)],9),
    ([(b0,205),(b1,56),(b2,32),(b3,22),(b4,7),(b5,11),(b6,8),(b7,12),(b8,4),(b9,4),(b10,8),(b11,5),(b12,3),(b13,2),(b15,2),(b16,2),(b17,7),(b18,1),(b19,2),(b94,1),(b20,2),(b90,3),(b21,1),(b22,4),(b25,1),(b28,2),(b165,1),(b207,1),(b78,1),(b166,1),(b167,1),(b134,1),(b174,2),(b33,1),(b34,1),(b168,1),(b439,1),(b169,1),(b35,1),(b36,1),(b171,2),(b244,1),(b79,1),(b471,1),(b297,2),(b393,1),(b301,1),(b119,1),(b149,1),(b299,1),(b300,1),(b472,1),(b354,1),(b40,1),(b144,1),(b396,1),(b381,1),(b47,1),(b187,1),(b306,1),(b473,1),(b400,1),(b474,1),(b53,1),(b475,1),(b476,1),(b477,1),(b264,1),(b478,1),(b60,1),(b62,1),(b63,1),(b479,1),(b480,1),(b481,1),(b482,1),(b483,1),(b484,1),(b485,1),(b486,1),(b487,1),(b489,1),(b490,1),(b491,1),(b493,1),(b494,1),(b415,1),(b85,1),(b497,1),(b498,1),(b499,1),(b500,1),(b502,1),(b503,1),(b504,1),(b506,1),(b508,1),(b334,1),(b509,1),(b510,1),(b511,1),(b512,1),(b513,1),(b516,1),(b517,1),(b431,1),(b519,1),(b522,1),(b526,1),(b528,1),(b531,1),(b533,1),(b362,1),(b368,1),(b534,1),(b535,1),(b539,1),(b542,1),(b544,1),(b547,1),(b554,1)],9),
    ([(b0,179),(b1,59),(b2,27),(b3,26),(b4,14),(b5,6),(b6,9),(b7,11),(b8,2),(b9,7),(b10,7),(b11,1),(b13,6),(b14,6),(b15,3),(b16,2),(b17,3),(b18,1),(b94,1),(b20,2),(b90,3),(b21,2),(b22,1),(b25,3),(b26,2),(b27,1),(b29,1),(b198,1),(b165,2),(b207,2),(b30,2),(b87,1),(b166,2),(b167,1),(b134,3),(b32,1),(b439,1),(b358,1),(b140,1),(b36,1),(b37,2),(b244,1),(b555,1),(b297,1),(b556,1),(b298,1),(b495,1),(b150,1),(b395,1),(b363,1),(b40,1),(b557,1),(b42,1),(b558,1),(b144,1),(b559,1),(b54,1),(b185,1),(b399,1),(b51,1),(b401,1),(b560,1),(b561,1),(b402,1),(b562,1),(b563,1),(b564,1),(b565,1),(b403,1),(b566,1),(b66,1),(b567,1),(b568,1),(b485,1),(b569,1),(b570,1),(b203,1),(b571,1),(b572,1),(b573,1),(b574,1),(b576,1),(b578,1),(b579,1),(b580,1),(b581,1),(b582,1),(b227,1),(b99,1),(b511,1),(b516,1),(b429,1),(b583,1),(b104,1),(b585,1),(b588,1),(b589,1),(b591,1),(b594,1),(b595,1),(b597,1),(b598,1),(b600,1),(b602,1),(b603,1),(b607,1),(b608,1),(b609,1),(b613,1),(b616,1),(b619,1),(b625,1),(b631,1)],9),
    ([(b0,198),(b1,59),(b2,36),(b3,36),(b4,14),(b5,15),(b6,4),(b7,10),(b8,8),(b9,1),(b10,5),(b11,6),(b12,6),(b13,6),(b14,2),(b15,2),(b16,2),(b17,3),(b19,4),(b94,2),(b20,3),(b90,1),(b22,1),(b23,2),(b24,2),(b164,1),(b25,3),(b26,2),(b27,1),(b28,1),(b198,1),(b165,1),(b353,2),(b30,2),(b87,1),(b166,1),(b134,1),(b34,1),(b169,1),(b35,1),(b140,1),(b244,2),(b555,1),(b225,1),(b277,1),(b556,1),(b298,1),(b119,1),(b149,1),(b394,1),(b299,1),(b632,1),(b150,1),(b354,1),(b557,1),(b42,1),(b44,1),(b633,1),(b112,1),(b289,1),(b634,1),(b183,1),(b635,1),(b186,1),(b187,1),(b473,1),(b402,1),(b416,1),(b636,1),(b637,1),(b638,1),(b639,1),(b640,1),(b641,1),(b642,1),(b566,1),(b643,1),(b194,1),(b644,1),(b645,1),(b199,1),(b646,1),(b317,1),(b647,1),(b487,1),(b648,1),(b320,1),(b649,1),(b651,1),(b652,1),(b77,1),(b653,1),(b654,1),(b655,1),(b656,1),(b657,1),(b659,1),(b661,1),(b210,1),(b662,1),(b663,1),(b664,1),(b423,1),(b666,1),(b220,1),(b509,1),(b510,1),(b667,1),(b670,1),(b671,1),(b672,1),(b674,1),(b675,1),(b676,1),(b241,1),(b677,1),(b678,1),(b680,1),(b683,1),(b685,1),(b689,1),(b692,1),(b694,1),(b696,1)],9),
    ([(b0,200),(b1,40),(b2,38),(b3,27),(b4,14),(b5,10),(b6,9),(b7,13),(b8,4),(b9,4),(b10,8),(b11,1),(b12,3),(b13,4),(b14,3),(b17,3),(b18,2),(b19,1),(b94,2),(b20,3),(b90,1),(b22,1),(b23,1),(b24,1),(b164,1),(b26,2),(b27,1),(b28,1),(b198,3),(b74,1),(b165,1),(b353,1),(b224,1),(b64,1),(b167,2),(b134,1),(b32,2),(b34,1),(b169,1),(b244,1),(b471,1),(b277,1),(b298,1),(b149,1),(b632,1),(b300,1),(b40,1),(b697,1),(b558,1),(b209,1),(b45,1),(b698,1),(b289,1),(b185,1),(b186,1),(b305,1),(b699,1),(b687,1),(b400,1),(b53,1),(b402,1),(b309,1),(b700,1),(b562,1),(b419,1),(b638,1),(b310,1),(b701,1),(b477,1),(b702,1),(b642,1),(b566,1),(b479,1),(b703,1),(b194,1),(b704,1),(b199,1),(b705,1),(b75,1),(b201,1),(b706,1),(b707,1),(b708,1),(b709,1),(b710,1),(b498,1),(b711,1),(b423,1),(b503,1),(b220,1),(b712,1),(b714,1),(b339,1),(b715,1),(b717,1),(b718,1),(b719,1),(b349,1),(b721,1),(b722,1),(b445,1),(b241,1),(b526,1),(b723,1),(b726,1),(b677,1),(b729,1),(b730,1),(b734,1),(b737,1),(b741,1),(b749,1),(b763,1)],9),
    ([(b0,206),(b1,49),(b2,28),(b3,27),(b4,12),(b5,6),(b6,7),(b7,9),(b8,8),(b9,5),(b10,7),(b11,2),(b12,2),(b13,2),(b14,4),(b15,1),(b16,1),(b17,2),(b18,2),(b19,1),(b94,1),(b20,1),(b90,4),(b22,1),(b23,2),(b24,2),(b164,1),(b25,1),(b26,2),(b27,1),(b29,1),(b207,1),(b96,1),(b353,1),(b224,1),(b30,1),(b87,1),(b64,2),(b134,1),(b32,2),(b168,1),(b439,1),(b140,1),(b37,1),(b244,2),(b79,1),(b301,1),(b548,1),(b108,1),(b144,1),(b396,1),(b764,1),(b46,2),(b47,1),(b246,1),(b289,1),(b50,1),(b765,1),(b766,1),(b53,1),(b402,1),(b309,1),(b767,1),(b768,1),(b563,1),(b769,1),(b310,1),(b701,1),(b702,1),(b642,1),(b66,1),(b770,1),(b409,1),(b412,1),(b771,1),(b772,1),(b570,1),(b773,1),(b774,1),(b775,1),(b494,1),(b415,1),(b776,1),(b498,1),(b777,1),(b778,1),(b779,1),(b576,1),(b423,1),(b426,1),(b780,1),(b781,1),(b227,1),(b339,1),(b583,1),(b783,1),(b784,1),(b786,1),(b431,1),(b788,1),(b723,1),(b789,1),(b791,1),(b677,1),(b242,1),(b794,1),(b795,1),(b798,1),(b799,1),(b802,1),(b807,1),(b813,1),(b819,1),(b828,1)],9),
    ([(b0,202),(b1,65),(b2,24),(b3,25),(b4,11),(b5,10),(b6,9),(b7,7),(b8,5),(b9,5),(b10,9),(b11,4),(b12,2),(b13,4),(b14,2),(b15,2),(b16,1),(b17,2),(b18,4),(b94,1),(b20,3),(b22,4),(b164,2),(b26,1),(b29,1),(b198,1),(b165,2),(b207,1),(b96,2),(b224,1),(b30,1),(b31,1),(b87,1),(b134,2),(b287,1),(b168,1),(b169,1),(b555,1),(b79,1),(b298,1),(b495,1),(b42,1),(b397,1),(b829,1),(b246,2),(b289,1),(b183,1),(b635,2),(b52,1),(b830,1),(b831,1),(b745,2),(b832,1),(b63,1),(b479,1),(b703,1),(b480,1),(b770,1),(b482,1),(b704,1),(b833,1),(b835,1),(b317,1),(b647,1),(b409,1),(b836,1),(b321,1),(b201,1),(b570,1),(b837,1),(b838,1),(b839,1),(b840,1),(b841,1),(b842,1),(b85,1),(b497,1),(b498,1),(b844,1),(b845,1),(b331,1),(b846,1),(b97,1),(b342,1),(b516,1),(b847,1),(b850,1),(b851,1),(b786,1),(b110,1),(b853,1),(b672,1),(b854,1),(b349,1),(b352,1),(b855,1),(b858,1),(b723,1),(b860,1),(b863,1),(b868,1),(b247,1),(b795,1),(b871,1),(b874,1),(b876,1),(b879,1),(b883,1),(b890,1)],9)]
    801 17300257309866382959765983532022701631795205819686601865736901008897590255993762952969693561138288325032346466815939399808664543882325557801659628627630595534049447906276642257035489237353274080804934402235079042986633561228504536906470092668210578734448023831585169668972713652170066798794967164174021281493244424290463748786377546128535311733331961276112223743442025817477801940958198965613762531434128636134315317749764006232957468343877714698651222519288267474850757277704999238684989887588042284600486018616721490283275844945558279110327678300149645160594887410431398608172069668740370324339804371834625801780445790774976037483375869363598717171080662022358934812350218240000000000000000000000000 811 84239516290982997401430842852840360434957327853219621609750002282905990797500532898846741625329971249261027219836077806414115210768066786473137465675060778692878549496533618780616636537658141621893897384783065074990234214194003914840436812413558236484658177231476580390753379272460863210869866287498849371848975513023255395170631318712489170342098740076762615682359768005850917856899435587208172193879087577412957677511583575983051091195897955936529554346391769449213548127971737879911129027540258079785447951719193249334328748204903648696805792360595442940550038630315383279610531136217948714458596840204456100966187436537948900352532579468761867319943090634519213848236087183199436800000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass811 : Run 811 84239516290982997401430842852840360434957327853219621609750002282905990797500532898846741625329971249261027219836077806414115210768066786473137465675060778692878549496533618780616636537658141621893897384783065074990234214194003914840436812413558236484658177231476580390753379272460863210869866287498849371848975513023255395170631318712489170342098740076762615682359768005850917856899435587208172193879087577412957677511583575983051091195897955936529554346391769449213548127971737879911129027540258079785447951719193249334328748204903648696805792360595442940550038630315383279610531136217948714458596840204456100966187436537948900352532579468761867319943090634519213848236087183199436800000000000000000000000000 821 435505228428557311698109023255766215781473208433905560191289335348039215968221855076257058291627556840638350796131987484597692886012876774945420286773218118145217686767966256705259250395382358656596094553428048507470163996799025371201304680360452842362895273394873395975202755481908975995779926288386937427650199384677660931295539954140025772604672039022619810629770198914779818018028356280672319590281591759148787956955711404999320302988133314474090203553067586943600844237660985252813709571334521424000981972486615793517427952307379377719204214343490902648183964571380880354085462151593560359958896660778774478223861589883303960387876058961575713430598684020044763343876924107663924527104000000000000000000000000000000 :=
  sound [
    ([(b0,212),(b1,49),(b2,26),(b3,28),(b4,12),(b5,13),(b6,5),(b7,11),(b8,5),(b9,3),(b10,4),(b11,3),(b12,4),(b13,2),(b14,2),(b15,1),(b17,4),(b18,4),(b19,2),(b20,7),(b21,1),(b22,2),(b23,3),(b25,1),(b27,3),(b28,1),(b74,1),(b165,2),(b207,2),(b78,1),(b30,1),(b64,1),(b134,2),(b287,2),(b174,1),(b464,1),(b168,2),(b169,2),(b35,1),(b171,1),(b471,1),(b38,1),(b72,1),(b298,1),(b301,1),(b119,1),(b173,1),(b149,1),(b299,1),(b176,1),(b300,1),(b558,1),(b258,1),(b686,1),(b44,2),(b46,1),(b47,1),(b829,1),(b182,1),(b54,1),(b49,1),(b290,1),(b303,1),(b183,1),(b103,1),(b304,1),(b305,1),(b52,1),(b891,2),(b893,1),(b894,1),(b610,1),(b701,1),(b895,1),(b832,1),(b702,1),(b896,1),(b192,2),(b897,1),(b480,1),(b898,1),(b899,1),(b900,1),(b901,1),(b413,1),(b902,1),(b570,1),(b903,1),(b80,1),(b415,1),(b904,1),(b905,1),(b906,1),(b907,1),(b909,1),(b910,1),(b423,1),(b912,1),(b913,1),(b914,1),(b426,1),(b915,1),(b582,1),(b917,1),(b918,1),(b719,1),(b851,1),(b786,1),(b431,1),(b920,1),(b922,1),(b924,1),(b927,1),(b361,1),(b930,1),(b362,1),(b932,1),(b376,1),(b937,1),(b950,1)],9),
    ([(b0,177),(b1,79),(b2,28),(b3,28),(b4,13),(b5,16),(b6,6),(b7,4),(b8,4),(b9,3),(b10,6),(b11,2),(b12,4),(b13,5),(b14,1),(b15,2),(b16,2),(b17,4),(b18,2),(b94,2),(b20,3),(b90,1),(b21,1),(b22,1),(b23,1),(b24,1),(b164,1),(b25,2),(b26,1),(b27,3),(b28,2),(b29,3),(b165,2),(b207,1),(b96,1),(b353,1),(b30,2),(b167,1),(b134,1),(b287,1),(b190,1),(b33,1),(b34,1),(b169,1),(b140,1),(b36,1),(b244,1),(b38,1),(b393,1),(b119,1),(b173,1),(b149,1),(b632,1),(b590,1),(b300,1),(b395,1),(b108,1),(b42,1),(b396,1),(b43,2),(b686,1),(b44,1),(b45,1),(b127,1),(b951,1),(b829,1),(b54,1),(b183,2),(b952,1),(b400,1),(b55,1),(b702,1),(b60,1),(b157,1),(b66,1),(b953,1),(b643,1),(b405,1),(b568,1),(b70,1),(b954,1),(b955,1),(b648,1),(b956,1),(b321,1),(b957,1),(b903,1),(b80,1),(b82,1),(b958,1),(b325,1),(b907,1),(b959,1),(b497,1),(b498,1),(b960,1),(b961,1),(b962,1),(b92,1),(b963,1),(b964,1),(b965,1),(b342,1),(b966,1),(b516,1),(b429,1),(b968,1),(b672,1),(b969,1),(b352,1),(b972,1),(b973,1),(b974,1),(b976,1),(b978,1),(b247,1),(b980,1),(b984,1),(b990,1),(b1000,1)],9),
    ([(b0,211),(b1,62),(b2,29),(b3,26),(b4,14),(b5,11),(b6,7),(b7,7),(b8,7),(b9,4),(b10,3),(b11,1),(b12,2),(b13,3),(b14,5),(b15,1),(b16,2),(b17,3),(b18,3),(b20,3),(b90,2),(b23,1),(b24,1),(b164,1),(b25,1),(b26,1),(b27,2),(b28,3),(b29,1),(b198,3),(b165,1),(b207,1),(b224,1),(b30,1),(b87,1),(b166,3),(b167,2),(b134,3),(b287,1),(b32,1),(b174,1),(b190,1),(b33,1),(b439,1),(b35,1),(b358,1),(b171,1),(b37,1),(b471,1),(b225,2),(b38,1),(b72,1),(b298,2),(b119,1),(b394,1),(b179,1),(b39,1),(b472,1),(b42,1),(b248,1),(b209,1),(b246,1),(b183,1),(b1001,1),(b186,1),(b1002,1),(b400,1),(b53,1),(b1003,1),(b1004,1),(b475,1),(b640,1),(b702,1),(b566,1),(b1005,1),(b406,1),(b1006,1),(b570,1),(b957,1),(b654,1),(b203,1),(b1007,1),(b82,1),(b1008,1),(b1009,1),(b841,1),(b1010,1),(b1011,1),(b227,1),(b509,1),(b511,1),(b966,1),(b719,1),(b1012,1),(b1013,1),(b1014,1),(b1017,1),(b1018,1),(b974,1),(b245,1),(b362,1),(b1020,1),(b1022,1),(b1026,1),(b879,1),(b980,1),(b1031,1),(b1035,1),(b1040,1),(b1048,1)],9),
    ([(b0,285),(b1,72),(b2,36),(b3,15),(b4,19),(b5,13),(b6,7),(b7,13),(b8,5),(b9,3),(b10,4),(b11,9),(b13,2),(b14,3),(b15,3),(b16,1),(b17,5),(b18,3),(b19,2),(b94,1),(b20,2),(b90,2),(b22,1),(b23,1),(b24,2),(b164,1),(b25,1),(b28,1),(b207,2),(b30,3),(b64,1),(b166,1),(b167,1),(b134,1),(b32,1),(b439,1),(b35,1),(b171,1),(b297,1),(b277,2),(b299,1),(b495,1),(b211,1),(b590,1),(b300,1),(b395,1),(b557,1),(b396,1),(b178,1),(b1049,1),(b633,1),(b514,1),(b634,1),(b183,1),(b184,1),(b699,1),(b1050,1),(b308,1),(b981,1),(b52,1),(b1051,1),(b402,1),(b884,1),(b1052,1),(b639,1),(b1054,1),(b702,1),(b642,1),(b566,1),(b192,1),(b644,1),(b69,1),(b1055,1),(b1056,1),(b317,1),(b319,1),(b320,1),(b412,1),(b902,1),(b1057,1),(b1059,1),(b493,1),(b1060,1),(b1062,1),(b572,1),(b326,1),(b1009,1),(b1063,1),(b842,1),(b1064,1),(b1065,1),(b1066,1),(b1011,1),(b504,1),(b1067,1),(b429,1),(b583,1),(b917,1),(b671,1),(b1069,1),(b1070,1),(b1072,1),(b1075,1),(b1076,1),(b1077,1),(b677,1),(b1078,1),(b1081,1),(b1083,1),(b1084,1),(b1087,1),(b1094,1)],9),
    ([(b0,190),(b1,70),(b2,44),(b3,24),(b4,16),(b5,9),(b6,7),(b7,10),(b8,5),(b9,6),(b10,1),(b11,3),(b12,5),(b13,2),(b14,3),(b15,1),(b17,2),(b18,1),(b19,1),(b94,1),(b20,3),(b21,1),(b22,1),(b23,1),(b24,2),(b29,1),(b74,1),(b207,2),(b224,2),(b64,2),(b134,1),(b190,1),(b168,1),(b169,1),(b170,1),(b35,2),(b392,2),(b471,1),(b297,1),(b277,1),(b119,1),(b173,1),(b299,1),(b632,1),(b150,1),(b300,1),(b41,1),(b42,1),(b558,1),(b396,1),(b764,1),(b1049,1),(b45,1),(b54,1),(b101,1),(b187,1),(b1095,1),(b401,1),(b1096,1),(b562,1),(b312,1),(b1097,1),(b642,1),(b479,1),(b703,1),(b898,1),(b482,1),(b568,1),(b1098,1),(b647,1),(b318,1),(b648,1),(b337,1),(b1099,1),(b1100,1),(b1059,1),(b653,1),(b1101,1),(b80,1),(b1102,1),(b958,1),(b1103,1),(b842,1),(b1104,1),(b779,1),(b508,1),(b780,1),(b509,1),(b1106,1),(b1107,1),(b1108,1),(b1109,1),(b672,1),(b1110,1),(b723,1),(b1111,1),(b1114,1),(b1115,1),(b1118,1),(b734,1),(b1120,1),(b1123,1),(b1126,1),(b1130,1),(b1133,1),(b741,1),(b1137,1),(b1139,1),(b1141,1),(b1147,1),(b1152,1)],9),
    ([(b0,209),(b1,80),(b2,23),(b3,15),(b4,6),(b5,10),(b6,7),(b7,10),(b8,7),(b9,4),(b10,4),(b11,3),(b13,1),(b14,2),(b15,2),(b16,1),(b17,1),(b19,3),(b94,1),(b20,2),(b90,2),(b21,1),(b22,1),(b25,1),(b26,1),(b27,1),(b28,1),(b29,3),(b198,2),(b74,1),(b165,1),(b207,2),(b353,1),(b224,1),(b30,2),(b64,1),(b167,1),(b32,2),(b190,1),(b33,1),(b168,1),(b169,1),(b36,1),(b244,1),(b555,1),(b297,1),(b556,1),(b298,1),(b149,1),(b300,1),(b40,1),(b42,1),(b396,1),(b381,1),(b209,1),(b45,1),(b127,1),(b698,1),(b185,1),(b50,1),(b52,1),(b1051,1),(b1153,1),(b831,1),(b767,1),(b768,1),(b1154,1),(b57,1),(b475,1),(b640,1),(b58,1),(b59,1),(b702,1),(b1155,1),(b479,1),(b1156,1),(b1157,1),(b1158,1),(b1159,1),(b318,1),(b648,1),(b772,1),(b837,1),(b1160,1),(b1161,1),(b84,1),(b1163,1),(b842,1),(b1164,1),(b1166,1),(b1168,1),(b503,1),(b1170,1),(b1171,1),(b1172,1),(b1173,1),(b719,1),(b1175,1),(b783,1),(b1176,1),(b786,1),(b1177,1),(b1179,1),(b526,1),(b1181,1),(b1183,1),(b1185,1),(b1186,1),(b1188,1),(b1189,1),(b1193,1),(b1196,1),(b1200,1),(b1203,1),(b1205,1),(b1206,1),(b1212,1),(b1218,1)],9),
    ([(b0,226),(b1,72),(b2,26),(b3,20),(b4,13),(b5,12),(b6,3),(b7,10),(b8,9),(b9,4),(b10,9),(b11,2),(b12,3),(b13,4),(b14,2),(b15,4),(b17,1),(b18,4),(b19,6),(b20,3),(b90,2),(b21,1),(b22,1),(b24,1),(b164,1),(b25,2),(b27,1),(b29,2),(b198,1),(b74,1),(b165,1),(b207,1),(b96,1),(b30,1),(b31,1),(b167,1),(b134,1),(b190,1),(b35,1),(b140,2),(b171,1),(b244,1),(b555,1),(b79,1),(b225,1),(b297,1),(b38,1),(b298,1),(b301,2),(b173,1),(b149,1),(b394,1),(b495,1),(b175,1),(b191,1),(b211,1),(b548,1),(b40,2),(b697,1),(b144,1),(b396,1),(b248,1),(b178,1),(b209,1),(b46,1),(b47,1),(b829,1),(b1058,1),(b101,1),(b908,1),(b187,1),(b699,1),(b1219,1),(b766,1),(b52,1),(b53,1),(b1003,1),(b350,1),(b56,1),(b563,1),(b658,1),(b1220,1),(b1221,1),(b1222,1),(b69,1),(b1223,1),(b648,1),(b1224,1),(b80,1),(b415,1),(b1225,1),(b1226,1),(b842,1),(b1010,1),(b1227,1),(b1228,1),(b88,1),(b1230,1),(b503,1),(b1231,1),(b1232,1),(b504,1),(b1233,1),(b1236,1),(b508,1),(b1238,1),(b1239,1),(b1240,1),(b583,1),(b1241,1),(b1242,1),(b1243,1),(b1245,1),(b1248,1),(b1251,1),(b1254,1),(b1256,1),(b1259,1),(b526,1),(b1262,1),(b126,1),(b1265,1),(b143,1),(b1267,1),(b1268,1)],9),
    ([(b0,225),(b1,69),(b2,40),(b3,20),(b4,11),(b5,12),(b6,4),(b7,9),(b8,4),(b9,7),(b10,6),(b11,3),(b12,8),(b13,5),(b14,3),(b15,3),(b17,2),(b18,2),(b19,1),(b94,1),(b20,1),(b90,2),(b21,1),(b22,3),(b24,1),(b25,3),(b28,2),(b198,1),(b74,1),(b207,2),(b96,1),(b353,1),(b167,1),(b287,2),(b174,1),(b190,1),(b33,1),(b168,1),(b169,3),(b171,1),(b555,1),(b297,2),(b277,1),(b172,1),(b173,1),(b176,1),(b472,1),(b40,1),(b366,1),(b558,1),(b144,1),(b686,1),(b1149,1),(b209,1),(b45,1),(b112,2),(b829,1),(b872,1),(b782,1),(b189,1),(b401,1),(b1269,1),(b563,1),(b702,1),(b1270,1),(b753,1),(b193,1),(b953,1),(b1271,1),(b770,1),(b197,1),(b1272,1),(b1273,1),(b647,1),(b411,1),(b1099,1),(b202,1),(b1274,1),(b80,1),(b1102,1),(b905,1),(b907,1),(b1275,1),(b959,1),(b1010,1),(b1276,1),(b1277,1),(b503,1),(b1279,1),(b1280,1),(b227,1),(b1281,1),(b1282,1),(b583,1),(b1283,1),(b1012,1),(b1285,1),(b431,1),(b1287,1),(b526,1),(b1290,1),(b1292,1),(b254,1),(b1294,1),(b1120,1),(b1296,1),(b1147,1),(b1299,1),(b1314,1)],9),
    ([(b0,195),(b1,62),(b2,28),(b3,17),(b4,14),(b5,15),(b6,2),(b7,8),(b8,4),(b9,1),(b10,4),(b11,5),(b12,4),(b13,2),(b14,2),(b15,2),(b17,3),(b19,1),(b94,1),(b90,1),(b22,1),(b23,3),(b24,1),(b25,1),(b27,1),(b29,2),(b198,1),(b165,1),(b207,1),(b224,1),(b30,2),(b134,2),(b287,2),(b33,1),(b34,1),(b168,1),(b169,1),(b35,1),(b244,1),(b555,1),(b297,1),(b119,1),(b149,1),(b632,1),(b39,1),(b300,1),(b42,1),(b144,2),(b396,1),(b43,1),(b246,1),(b698,1),(b181,1),(b1315,1),(b551,1),(b183,1),(b1001,1),(b304,1),(b1316,1),(b1317,1),(b52,1),(b1052,1),(b745,1),(b563,1),(b1318,1),(b313,1),(b1155,1),(b1319,2),(b403,1),(b65,1),(b66,1),(b481,1),(b770,1),(b71,1),(b317,1),(b647,1),(b648,1),(b1321,1),(b957,1),(b1322,1),(b1323,1),(b203,1),(b1324,1),(b1325,1),(b1326,1),(b1327,1),(b1328,1),(b423,1),(b1170,1),(b1329,1),(b1330,1),(b1280,1),(b227,1),(b510,1),(b1331,1),(b516,1),(b102,1),(b1285,1),(b1175,1),(b1332,1),(b117,1),(b1333,1),(b1334,1),(b1336,1),(b1186,1),(b245,1),(b1339,1),(b1214,1),(b1294,1),(b1340,1),(b1342,1),(b1217,1),(b1345,1),(b1352,1),(b1357,1),(b1369,1)],9),
    ([(b0,193),(b1,61),(b2,33),(b3,22),(b4,15),(b5,7),(b6,7),(b7,10),(b8,2),(b9,2),(b10,3),(b11,6),(b12,2),(b13,6),(b14,3),(b16,1),(b17,6),(b18,2),(b19,3),(b94,2),(b20,4),(b90,2),(b21,1),(b22,1),(b164,2),(b25,1),(b26,1),(b27,2),(b28,1),(b29,2),(b198,1),(b74,1),(b165,1),(b207,1),(b78,1),(b31,1),(b64,1),(b167,1),(b134,2),(b32,1),(b190,1),(b168,1),(b36,1),(b37,1),(b392,1),(b38,1),(b298,1),(b173,1),(b149,2),(b548,1),(b150,2),(b300,1),(b1335,1),(b42,1),(b285,1),(b43,1),(b381,1),(b178,1),(b209,1),(b302,1),(b180,1),(b634,1),(b551,1),(b183,1),(b185,1),(b308,1),(b939,1),(b766,1),(b402,1),(b59,1),(b642,1),(b1370,1),(b405,1),(b1371,1),(b1372,1),(b1373,1),(b1374,1),(b317,1),(b320,1),(b1224,1),(b706,1),(b1375,1),(b903,1),(b1376,1),(b80,1),(b205,1),(b326,1),(b418,1),(b841,1),(b498,1),(b1377,1),(b1378,1),(b1379,1),(b1329,1),(b227,1),(b1067,1),(b1380,1),(b966,1),(b1381,1),(b1383,1),(b1248,1),(b1384,1),(b1386,1),(b677,1),(b1389,1),(b730,1),(b1391,1),(b1392,1),(b1393,1),(b1394,1),(b1396,1),(b1398,1),(b879,1),(b1087,1),(b1406,1),(b1415,1)],9)]
    811 84239516290982997401430842852840360434957327853219621609750002282905990797500532898846741625329971249261027219836077806414115210768066786473137465675060778692878549496533618780616636537658141621893897384783065074990234214194003914840436812413558236484658177231476580390753379272460863210869866287498849371848975513023255395170631318712489170342098740076762615682359768005850917856899435587208172193879087577412957677511583575983051091195897955936529554346391769449213548127971737879911129027540258079785447951719193249334328748204903648696805792360595442940550038630315383279610531136217948714458596840204456100966187436537948900352532579468761867319943090634519213848236087183199436800000000000000000000000000 821 435505228428557311698109023255766215781473208433905560191289335348039215968221855076257058291627556840638350796131987484597692886012876774945420286773218118145217686767966256705259250395382358656596094553428048507470163996799025371201304680360452842362895273394873395975202755481908975995779926288386937427650199384677660931295539954140025772604672039022619810629770198914779818018028356280672319590281591759148787956955711404999320302988133314474090203553067586943600844237660985252813709571334521424000981972486615793517427952307379377719204214343490902648183964571380880354085462151593560359958896660778774478223861589883303960387876058961575713430598684020044763343876924107663924527104000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass821 : Run 821 435505228428557311698109023255766215781473208433905560191289335348039215968221855076257058291627556840638350796131987484597692886012876774945420286773218118145217686767966256705259250395382358656596094553428048507470163996799025371201304680360452842362895273394873395975202755481908975995779926288386937427650199384677660931295539954140025772604672039022619810629770198914779818018028356280672319590281591759148787956955711404999320302988133314474090203553067586943600844237660985252813709571334521424000981972486615793517427952307379377719204214343490902648183964571380880354085462151593560359958896660778774478223861589883303960387876058961575713430598684020044763343876924107663924527104000000000000000000000000000000 831 1868308245240303639007040796768830371083615723857008430826515619628245134403447178276731403745314645798005515137819213753924777026805340319582450400529401306692130799261270155170553834449097374596943914991573287674551669992590405278805719824326850567867775824568950238690516376052470581595641029108661559074480183706837210976988670166101005684753928749701277154369358048361289712941691488611696279754692430758445625759329653310410392412042508977662022555358708252466054851330164060614423624214898802537097594101336433466203712674973708651859197290949060338276716844810655598294536940162744296380933298366353589285890101295746552059097873396617948119752513701340700982595857414924761864414077701324800000000000000000000000000000000 :=
  sound [
    ([(b0,200),(b1,68),(b2,30),(b3,27),(b4,17),(b5,9),(b6,6),(b7,10),(b8,8),(b9,2),(b10,3),(b11,6),(b12,2),(b13,1),(b14,3),(b15,2),(b17,2),(b18,2),(b19,2),(b94,3),(b20,3),(b23,1),(b164,1),(b27,1),(b28,2),(b29,2),(b198,1),(b78,2),(b224,2),(b30,2),(b87,1),(b287,1),(b33,1),(b169,1),(b140,1),(b297,1),(b277,1),(b172,1),(b298,1),(b300,1),(b396,1),(b446,1),(b45,1),(b46,1),(b1416,1),(b49,1),(b765,1),(b848,1),(b1417,1),(b52,1),(b53,1),(b1418,1),(b658,1),(b475,1),(b1419,1),(b264,1),(b1420,1),(b565,1),(b1421,1),(b69,1),(b199,1),(b1423,1),(b407,1),(b484,1),(b1348,1),(b485,1),(b317,1),(b1424,1),(b902,1),(b570,1),(b1425,1),(b1426,1),(b773,1),(b706,1),(b1375,1),(b903,1),(b83,1),(b1427,1),(b1428,1),(b1429,1),(b1431,1),(b1103,1),(b1432,1),(b842,1),(b1433,1),(b1434,1),(b503,1),(b220,1),(b1435,1),(b1436,1),(b917,1),(b1439,1),(b1440,1),(b519,1),(b445,1),(b1441,1),(b1444,1),(b1446,1),(b526,1),(b723,1),(b1448,1),(b1450,1),(b1453,1),(b539,1),(b1454,1),(b1126,1),(b1456,1),(b1462,1),(b1466,1),(b619,1),(b1469,1),(b1475,1)],9),
    ([(b0,188),(b1,67),(b2,30),(b3,26),(b4,15),(b5,12),(b6,7),(b7,8),(b8,3),(b9,4),(b10,1),(b11,8),(b12,4),(b13,2),(b14,5),(b15,3),(b17,1),(b18,2),(b19,2),(b94,2),(b20,3),(b90,1),(b21,1),(b22,3),(b25,1),(b26,1),(b29,1),(b198,1),(b207,2),(b30,1),(b87,1),(b464,1),(b34,1),(b169,1),(b170,1),(b35,1),(b358,2),(b79,1),(b225,1),(b277,1),(b298,2),(b173,1),(b394,2),(b632,2),(b150,1),(b354,1),(b557,1),(b144,1),(b45,1),(b246,1),(b185,1),(b305,1),(b1079,1),(b1476,1),(b766,1),(b1477,1),(b560,1),(b52,1),(b402,1),(b309,1),(b1478,1),(b563,1),(b57,1),(b702,1),(b1479,1),(b1156,1),(b770,1),(b568,1),(b1480,1),(b1481,1),(b1482,1),(b1424,1),(b1483,1),(b1160,1),(b1484,1),(b1485,1),(b1161,1),(b203,1),(b494,1),(b776,1),(b1486,1),(b84,1),(b1487,1),(b503,1),(b1489,1),(b1490,1),(b107,1),(b1492,1),(b1493,1),(b786,1),(b1494,1),(b349,1),(b1013,1),(b1495,1),(b445,1),(b526,1),(b791,1),(b689,1),(b1496,1),(b1498,1),(b1500,1),(b607,1),(b1502,1),(b1504,1),(b795,1),(b802,1),(b1508,1),(b1512,1),(b1515,1),(b828,1)],9),
    ([(b0,185),(b1,75),(b2,30),(b3,23),(b4,6),(b5,7),(b6,6),(b7,9),(b8,5),(b9,4),(b10,6),(b11,2),(b12,3),(b13,2),(b14,3),(b15,5),(b17,2),(b18,3),(b19,2),(b94,3),(b90,1),(b22,1),(b24,3),(b25,2),(b27,3),(b28,1),(b198,1),(b78,1),(b31,1),(b87,1),(b134,2),(b287,1),(b32,1),(b174,1),(b168,1),(b35,1),(b140,1),(b36,1),(b37,1),(b555,2),(b79,2),(b297,1),(b556,1),(b173,2),(b39,1),(b150,1),(b108,1),(b42,1),(b144,1),(b397,1),(b178,1),(b586,1),(b633,2),(b829,1),(b181,1),(b803,1),(b752,1),(b634,1),(b908,1),(b185,1),(b53,1),(b402,1),(b1207,1),(b350,1),(b745,1),(b563,1),(b639,1),(b640,1),(b832,1),(b702,1),(b1516,1),(b194,1),(b568,1),(b1517,1),(b485,1),(b648,1),(b1518,1),(b320,1),(b1519,1),(b1520,1),(b493,1),(b494,1),(b1521,1),(b1523,1),(b418,1),(b1524,1),(b842,1),(b1064,1),(b844,1),(b1525,1),(b1526,1),(b1528,1),(b1529,1),(b426,1),(b712,1),(b1530,1),(b1280,1),(b1531,1),(b1533,1),(b966,1),(b1534,1),(b583,1),(b1535,1),(b850,1),(b1539,1),(b1285,1),(b670,1),(b851,1),(b1542,1),(b671,1),(b853,1),(b1544,1),(b519,1),(b854,1),(b1548,1),(b1551,1),(b1554,1),(b1557,1),(b1512,1),(b890,1),(b1564,1)],9),
    ([(b0,251),(b1,54),(b2,25),(b3,33),(b4,9),(b5,10),(b6,5),(b7,10),(b8,5),(b9,7),(b10,2),(b11,2),(b12,3),(b13,3),(b14,4),(b15,2),(b17,4),(b18,4),(b19,1),(b94,3),(b20,3),(b21,2),(b22,3),(b24,1),(b164,1),(b25,1),(b26,1),(b28,3),(b74,1),(b165,1),(b207,2),(b96,1),(b78,1),(b30,1),(b31,1),(b87,1),(b134,3),(b287,1),(b358,1),(b140,1),(b171,1),(b555,1),(b471,1),(b277,1),(b393,1),(b298,2),(b301,1),(b299,1),(b495,1),(b39,2),(b211,1),(b590,1),(b150,1),(b1335,1),(b472,1),(b42,1),(b43,1),(b248,1),(b258,1),(b209,1),(b112,1),(b246,1),(b1565,1),(b803,1),(b872,1),(b125,1),(b290,1),(b187,1),(b305,1),(b699,1),(b1316,1),(b1095,1),(b51,1),(b61,1),(b400,1),(b1269,1),(b402,1),(b745,1),(b310,1),(b894,1),(b640,1),(b59,1),(b264,1),(b1566,1),(b1567,1),(b703,1),(b643,1),(b568,1),(b899,1),(b647,1),(b1568,1),(b75,1),(b859,1),(b706,1),(b903,1),(b904,1),(b1569,1),(b1570,1),(b497,1),(b1010,1),(b1571,1),(b910,1),(b912,1),(b89,1),(b1574,1),(b1576,1),(b99,1),(b583,1),(b1578,1),(b113,1),(b1013,1),(b1581,1),(b1584,1),(b1585,1),(b245,1),(b1586,1),(b1587,1),(b133,1),(b937,1),(b1557,1),(b1512,1),(b1589,1),(b1595,1)],9),
    ([(b0,256),(b1,67),(b2,40),(b3,30),(b4,15),(b5,16),(b6,4),(b7,9),(b8,10),(b9,6),(b10,4),(b11,7),(b12,2),(b13,1),(b14,5),(b16,3),(b17,1),(b18,1),(b19,2),(b94,1),(b20,2),(b90,1),(b21,1),(b22,1),(b23,1),(b24,1),(b25,1),(b26,2),(b27,1),(b28,3),(b198,1),(b165,1),(b207,2),(b96,1),(b224,1),(b30,1),(b87,2),(b166,2),(b32,1),(b464,1),(b34,1),(b168,1),(b439,1),(b36,1),(b244,1),(b555,1),(b38,1),(b172,1),(b298,1),(b301,2),(b119,1),(b149,1),(b39,1),(b211,1),(b1335,1),(b40,1),(b108,1),(b686,1),(b240,1),(b302,1),(b47,1),(b181,1),(b125,1),(b699,1),(b473,1),(b834,1),(b308,1),(b640,1),(b702,1),(b642,1),(b897,1),(b1596,1),(b644,1),(b196,1),(b69,1),(b647,1),(b487,1),(b648,1),(b801,1),(b319,1),(b1169,1),(b1597,1),(b1100,1),(b493,1),(b1598,1),(b1599,1),(b838,1),(b415,1),(b1600,1),(b82,1),(b1570,1),(b907,1),(b326,1),(b210,1),(b212,1),(b1064,1),(b1526,1),(b503,1),(b218,1),(b1574,1),(b1602,1),(b510,1),(b1534,1),(b1604,1),(b234,1),(b526,1),(b242,1),(b978,1),(b1607,1),(b1611,1),(b1614,1),(b1615,1),(b1557,1),(b1616,1),(b1618,1),(b1621,1),(b1626,1)],9),
    ([(b0,187),(b1,59),(b2,43),(b3,20),(b4,12),(b5,16),(b6,8),(b7,5),(b8,3),(b9,2),(b10,3),(b11,4),(b12,3),(b13,4),(b14,2),(b16,1),(b17,5),(b18,1),(b19,1),(b90,1),(b21,3),(b22,1),(b24,3),(b164,1),(b25,1),(b27,2),(b29,1),(b165,3),(b207,2),(b224,1),(b166,1),(b167,1),(b134,1),(b190,1),(b168,1),(b169,1),(b36,1),(b328,2),(b301,1),(b149,1),(b179,1),(b175,1),(b39,1),(b590,1),(b41,1),(b558,1),(b144,1),(b764,1),(b209,1),(b45,1),(b246,1),(b289,1),(b752,1),(b185,1),(b305,1),(b699,1),(b306,1),(b1095,1),(b52,1),(b1051,1),(b474,1),(b1207,1),(b562,1),(b1154,1),(b745,1),(b563,1),(b610,1),(b63,1),(b568,1),(b1627,1),(b485,1),(b648,1),(b1628,1),(b862,1),(b319,1),(b322,1),(b1629,1),(b77,1),(b957,1),(b1274,1),(b80,1),(b1630,1),(b1631,1),(b1632,1),(b1633,1),(b1570,1),(b1524,1),(b1634,1),(b85,1),(b1637,1),(b423,1),(b1574,1),(b1535,1),(b1638,1),(b519,1),(b1641,1),(b1017,1),(b1181,1),(b1643,1),(b1646,1),(b1551,1),(b1339,1),(b1649,1),(b1026,1),(b1652,1),(b1656,1),(b1658,1),(b1664,1),(b1357,1),(b1668,1),(b1676,1)],9),
    ([(b0,212),(b1,71),(b2,37),(b3,27),(b4,8),(b5,18),(b6,3),(b7,7),(b8,7),(b9,7),(b10,5),(b11,5),(b12,1),(b13,2),(b14,3),(b15,4),(b17,4),(b18,3),(b94,4),(b20,1),(b90,1),(b21,3),(b22,1),(b24,1),(b164,2),(b25,1),(b27,1),(b207,1),(b353,1),(b166,1),(b134,1),(b174,1),(b33,1),(b169,1),(b170,1),(b35,1),(b358,3),(b140,1),(b36,2),(b244,1),(b555,1),(b38,1),(b277,1),(b173,1),(b179,1),(b150,2),(b1335,1),(b108,1),(b41,1),(b248,1),(b209,1),(b127,1),(b951,1),(b1315,1),(b125,1),(b183,1),(b186,1),(b1219,1),(b1088,1),(b1361,1),(b640,1),(b1677,1),(b1679,1),(b1680,1),(b898,1),(b985,1),(b194,1),(b770,1),(b1681,1),(b1682,1),(b69,1),(b648,1),(b1683,1),(b1684,1),(b1062,1),(b1063,1),(b498,1),(b1571,1),(b1066,1),(b1383,1),(b1241,1),(b104,1),(b431,1),(b1686,1),(b591,1),(b1687,1),(b1688,1),(b241,1),(b1690,1),(b1581,1),(b1692,1),(b1695,1),(b247,1),(b1697,1),(b1294,1),(b1699,1),(b1701,1),(b1706,1),(b1709,1),(b1711,1),(b1026,1),(b1712,1),(b1715,1),(b1406,1),(b1722,1)],9),
    ([(b0,220),(b1,76),(b2,38),(b3,27),(b4,10),(b5,11),(b6,10),(b7,9),(b8,3),(b9,2),(b10,2),(b11,5),(b12,2),(b13,2),(b14,2),(b15,1),(b16,1),(b17,1),(b18,2),(b19,1),(b94,2),(b20,3),(b90,2),(b21,1),(b26,1),(b27,1),(b28,2),(b198,3),(b74,1),(b353,1),(b30,1),(b31,1),(b64,1),(b287,1),(b174,1),(b190,1),(b168,1),(b169,1),(b36,1),(b37,1),(b244,1),(b392,1),(b119,1),(b394,1),(b299,1),(b211,1),(b300,1),(b42,1),(b238,1),(b177,1),(b178,1),(b686,1),(b209,1),(b246,1),(b54,1),(b551,1),(b187,1),(b520,1),(b699,1),(b787,1),(b310,1),(b192,1),(b1596,1),(b1421,1),(b770,1),(b197,1),(b1423,1),(b738,1),(b1723,1),(b1348,1),(b1724,1),(b1725,1),(b801,1),(b649,1),(b570,1),(b1426,1),(b1727,1),(b1728,1),(b1729,1),(b1730,1),(b1731,1),(b1062,1),(b82,1),(b961,1),(b1066,1),(b504,1),(b1732,1),(b1734,1),(b1329,1),(b964,1),(b510,1),(b339,1),(b1735,1),(b1436,1),(b1736,1),(b1738,1),(b516,1),(b107,1),(b1739,1),(b1740,1),(b1742,1),(b122,1),(b1743,1),(b972,1),(b1744,1),(b1747,1),(b976,1),(b1749,1),(b362,1),(b1750,1),(b1753,1),(b795,1),(b1757,1),(b1758,1),(b1760,1),(b1762,1),(b984,1),(b990,1)],9),
    ([(b0,214),(b1,73),(b2,36),(b3,25),(b4,9),(b5,7),(b6,8),(b7,7),(b8,4),(b9,2),(b10,4),(b11,4),(b13,4),(b14,4),(b15,4),(b16,1),(b17,3),(b18,2),(b19,3),(b20,4),(b90,1),(b21,2),(b23,2),(b164,1),(b25,2),(b26,2),(b27,1),(b29,1),(b74,1),(b165,3),(b207,1),(b96,1),(b166,2),(b167,1),(b134,1),(b174,1),(b33,1),(b464,1),(b168,2),(b358,1),(b244,1),(b79,1),(b392,1),(b297,2),(b277,1),(b179,1),(b135,1),(b395,1),(b363,1),(b40,1),(b42,1),(b248,1),(b178,1),(b246,2),(b183,1),(b185,2),(b1316,1),(b1763,1),(b687,1),(b1476,1),(b820,1),(b401,1),(b52,1),(b53,1),(b1764,1),(b745,1),(b313,1),(b832,1),(b702,1),(b897,1),(b770,1),(b1765,1),(b1006,1),(b409,1),(b318,1),(b412,1),(b1766,1),(b1767,1),(b1768,1),(b1375,1),(b203,1),(b1007,1),(b572,1),(b215,1),(b1769,1),(b1770,1),(b1489,1),(b93,1),(b1772,1),(b1773,1),(b429,1),(b1774,1),(b1776,1),(b1777,1),(b1778,1),(b1779,1),(b1780,1),(b851,1),(b1781,1),(b242,1),(b1783,1),(b1785,1),(b1786,1),(b1788,1),(b795,1),(b1790,1),(b1022,1),(b1791,1),(b807,1),(b1031,1),(b1805,1)],9),
    ([(b0,205),(b1,49),(b2,30),(b3,16),(b4,16),(b5,12),(b6,4),(b7,7),(b8,2),(b9,3),(b10,5),(b11,3),(b12,3),(b13,1),(b14,2),(b15,3),(b17,1),(b18,2),(b19,1),(b20,2),(b90,2),(b24,1),(b164,1),(b25,1),(b26,1),(b27,1),(b28,3),(b198,1),(b74,1),(b353,1),(b30,1),(b87,1),(b167,1),(b134,1),(b32,1),(b168,1),(b35,1),(b358,1),(b36,1),(b392,1),(b225,1),(b277,1),(b173,2),(b300,1),(b1335,2),(b472,1),(b285,1),(b1451,1),(b127,1),(b289,1),(b184,1),(b635,1),(b908,1),(b306,1),(b560,1),(b1096,1),(b402,1),(b884,1),(b658,1),(b1419,1),(b832,1),(b642,1),(b403,1),(b63,1),(b192,1),(b480,1),(b898,1),(b482,1),(b1806,1),(b68,1),(b197,1),(b1424,1),(b487,1),(b1807,1),(b320,1),(b1808,1),(b201,1),(b1809,1),(b1810,1),(b77,1),(b1100,1),(b653,1),(b706,1),(b838,1),(b80,1),(b1811,1),(b91,1),(b1812,1),(b1813,1),(b85,1),(b1814,1),(b1815,1),(b97,1),(b227,1),(b509,1),(b918,1),(b104,1),(b1816,1),(b851,1),(b1818,1),(b110,1),(b431,1),(b1820,1),(b1822,1),(b1823,1),(b1075,1),(b1824,1),(b1441,1),(b1825,1),(b361,1),(b1827,1),(b1830,1),(b1832,1),(b734,1),(b376,1),(b1836,1),(b1081,1),(b1841,1),(b741,1),(b1846,1),(b1856,1)],9)]
    821 435505228428557311698109023255766215781473208433905560191289335348039215968221855076257058291627556840638350796131987484597692886012876774945420286773218118145217686767966256705259250395382358656596094553428048507470163996799025371201304680360452842362895273394873395975202755481908975995779926288386937427650199384677660931295539954140025772604672039022619810629770198914779818018028356280672319590281591759148787956955711404999320302988133314474090203553067586943600844237660985252813709571334521424000981972486615793517427952307379377719204214343490902648183964571380880354085462151593560359958896660778774478223861589883303960387876058961575713430598684020044763343876924107663924527104000000000000000000000000000000 831 1868308245240303639007040796768830371083615723857008430826515619628245134403447178276731403745314645798005515137819213753924777026805340319582450400529401306692130799261270155170553834449097374596943914991573287674551669992590405278805719824326850567867775824568950238690516376052470581595641029108661559074480183706837210976988670166101005684753928749701277154369358048361289712941691488611696279754692430758445625759329653310410392412042508977662022555358708252466054851330164060614423624214898802537097594101336433466203712674973708651859197290949060338276716844810655598294536940162744296380933298366353589285890101295746552059097873396617948119752513701340700982595857414924761864414077701324800000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass831 : Run 831 1868308245240303639007040796768830371083615723857008430826515619628245134403447178276731403745314645798005515137819213753924777026805340319582450400529401306692130799261270155170553834449097374596943914991573287674551669992590405278805719824326850567867775824568950238690516376052470581595641029108661559074480183706837210976988670166101005684753928749701277154369358048361289712941691488611696279754692430758445625759329653310410392412042508977662022555358708252466054851330164060614423624214898802537097594101336433466203712674973708651859197290949060338276716844810655598294536940162744296380933298366353589285890101295746552059097873396617948119752513701340700982595857414924761864414077701324800000000000000000000000000000000 841 10071940975560907527754829836263423661499760818632064677029746508969990618680325730644774757180328907473128737814149858144678168701118537403592636779251304366867805742700796540649332555610067272489564223743262443533116810879576954219503884517269619959148819698685049340501287434762722142396155356182608301756726775093897751749249868747784823611510596307850575292324575324249457822607514807350275458584218665835532864410778131348993288205336461014682229915886856832895125174326013175971673220712794887055562924377761675310548326119097436716884644128170296889375953778892978513682374525289783676643429236035121421576432703811628054417662936977783121349105183334718299927165207597121023817016357683200000000000000000000000000000000000000000000 :=
  sound [
    ([(b0,252),(b1,70),(b2,32),(b3,30),(b4,14),(b5,8),(b6,5),(b7,10),(b8,6),(b9,7),(b10,8),(b11,3),(b12,2),(b13,3),(b14,2),(b15,2),(b16,1),(b17,5),(b18,3),(b19,3),(b20,1),(b90,2),(b21,2),(b22,2),(b23,1),(b24,1),(b164,1),(b25,1),(b26,2),(b27,1),(b28,1),(b29,3),(b165,2),(b224,1),(b30,1),(b87,1),(b167,1),(b134,1),(b32,1),(b174,1),(b33,1),(b169,1),(b35,2),(b171,2),(b244,2),(b297,1),(b393,1),(b119,1),(b149,1),(b394,2),(b176,1),(b43,1),(b248,1),(b586,1),(b127,1),(b54,1),(b187,1),(b188,1),(b50,1),(b402,1),(b1478,1),(b562,1),(b55,1),(b767,1),(b1154,1),(b610,1),(b1857,1),(b313,1),(b157,1),(b1479,1),(b192,1),(b1859,1),(b1861,1),(b70,1),(b317,1),(b319,1),(b321,1),(b1862,1),(b772,1),(b1598,1),(b1864,1),(b1865,1),(b1104,1),(b1866,1),(b1867,1),(b423,1),(b92,1),(b1868,1),(b1280,1),(b1869,1),(b342,1),(b1870,1),(b516,1),(b1285,1),(b783,1),(b352,1),(b1872,1),(b1874,1),(b1114,1),(b608,1),(b1607,1),(b1877,1),(b616,1),(b1880,1),(b1206,1),(b1512,1),(b625,1),(b631,1),(b1886,1)],9),
    ([(b0,193),(b1,64),(b2,34),(b3,19),(b4,9),(b5,12),(b6,4),(b7,6),(b8,9),(b9,4),(b10,7),(b11,3),(b12,2),(b13,1),(b14,1),(b15,3),(b17,3),(b18,1),(b19,4),(b94,2),(b21,3),(b22,2),(b164,1),(b25,2),(b27,1),(b28,1),(b29,1),(b207,1),(b96,1),(b353,1),(b30,2),(b64,1),(b166,2),(b167,2),(b134,3),(b35,1),(b36,1),(b328,1),(b244,1),(b79,1),(b392,1),(b297,1),(b38,2),(b298,2),(b119,1),(b394,1),(b179,1),(b299,1),(b495,1),(b175,1),(b39,1),(b150,1),(b472,1),(b40,1),(b41,1),(b381,1),(b289,1),(b803,1),(b183,1),(b635,1),(b52,1),(b1003,1),(b665,1),(b1052,1),(b658,1),(b641,1),(b60,1),(b642,1),(b66,1),(b1221,1),(b1887,1),(b704,1),(b646,1),(b1158,1),(b487,1),(b651,1),(b655,1),(b1888,1),(b1630,1),(b498,1),(b1889,1),(b576,1),(b503,1),(b1890,1),(b846,1),(b510,1),(b1891,1),(b1893,1),(b1895,1),(b591,1),(b526,1),(b677,1),(b1643,1),(b683,1),(b685,1),(b692,1),(b1896,1),(b696,1),(b1899,1),(b1265,1),(b613,1),(b1557,1),(b1664,1),(b1906,1),(b1911,1),(b1921,1),(b1218,1)],9),
    ([(b0,183),(b1,60),(b2,27),(b3,13),(b4,15),(b5,15),(b6,6),(b7,1),(b8,4),(b9,1),(b10,5),(b11,4),(b12,4),(b13,2),(b14,3),(b15,1),(b16,1),(b17,2),(b19,2),(b94,1),(b20,2),(b90,1),(b21,1),(b22,1),(b164,1),(b25,1),(b26,3),(b28,2),(b29,1),(b198,1),(b165,2),(b353,2),(b224,1),(b31,1),(b64,1),(b167,4),(b174,1),(b35,2),(b36,1),(b171,1),(b37,1),(b298,1),(b301,2),(b173,1),(b211,1),(b300,1),(b472,1),(b42,1),(b144,1),(b764,1),(b46,1),(b951,1),(b181,1),(b1416,1),(b635,1),(b185,1),(b765,1),(b52,1),(b53,1),(b402,1),(b700,1),(b562,1),(b55,1),(b1860,1),(b56,1),(b638,1),(b563,1),(b1418,1),(b701,1),(b58,1),(b60,1),(b642,1),(b1680,1),(b1922,1),(b1923,1),(b644,1),(b649,1),(b570,1),(b1425,1),(b77,1),(b1100,1),(b656,1),(b1570,1),(b1428,1),(b1924,1),(b710,1),(b1925,1),(b1064,1),(b779,1),(b88,1),(b1926,1),(b423,1),(b1927,1),(b1574,1),(b1928,1),(b1280,1),(b227,1),(b583,1),(b517,1),(b717,1),(b1929,1),(b718,1),(b1931,1),(b1285,1),(b1932,1),(b1686,1),(b1934,1),(b1935,1),(b723,1),(b729,1),(b1936,1),(b1937,1),(b694,1),(b1292,1),(b126,1),(b1699,1),(b143,1),(b1941,1),(b1944,1),(b1469,1),(b1948,1),(b1475,1)],9),
    ([(b0,205),(b1,86),(b2,41),(b3,24),(b4,11),(b5,14),(b6,8),(b7,9),(b8,3),(b9,2),(b10,2),(b11,5),(b12,4),(b13,5),(b14,2),(b15,4),(b17,4),(b19,1),(b94,1),(b20,1),(b90,1),(b22,1),(b23,1),(b164,1),(b25,1),(b26,2),(b27,1),(b29,2),(b207,2),(b353,1),(b224,1),(b31,1),(b134,1),(b34,1),(b169,1),(b170,1),(b140,1),(b36,1),(b37,1),(b244,1),(b555,1),(b79,1),(b471,1),(b173,1),(b299,1),(b632,1),(b175,1),(b548,1),(b300,1),(b395,1),(b557,1),(b42,1),(b238,1),(b381,1),(b45,2),(b246,1),(b1416,1),(b54,1),(b183,1),(b520,1),(b1399,1),(b189,1),(b1949,1),(b1095,1),(b687,1),(b1639,1),(b1950,1),(b270,1),(b1154,1),(b745,1),(b1023,1),(b193,1),(b898,1),(b770,1),(b568,1),(b1480,1),(b735,1),(b485,1),(b317,1),(b647,1),(b1725,1),(b1951,1),(b1952,1),(b837,1),(b202,1),(b1274,1),(b706,1),(b203,1),(b656,1),(b708,1),(b1953,1),(b498,1),(b1955,1),(b777,1),(b846,1),(b714,1),(b227,1),(b1957,1),(b511,1),(b966,1),(b1958,1),(b102,1),(b1960,1),(b1961,1),(b786,1),(b1739,1),(b519,1),(b1013,1),(b789,1),(b678,1),(b730,1),(b1963,1),(b1498,1),(b1500,1),(b254,1),(b1964,1),(b1967,1),(b1508,1),(b1972,1),(b1973,1)],9),
    ([(b0,211),(b1,83),(b2,24),(b3,21),(b4,9),(b5,16),(b6,9),(b7,10),(b8,2),(b9,5),(b10,6),(b11,6),(b12,1),(b13,5),(b14,2),(b15,2),(b16,2),(b17,3),(b18,5),(b19,2),(b94,2),(b20,3),(b90,2),(b21,1),(b23,2),(b24,1),(b25,1),(b26,1),(b27,3),(b28,3),(b29,1),(b198,2),(b74,1),(b165,2),(b78,1),(b30,1),(b87,1),(b64,1),(b167,1),(b287,1),(b32,3),(b174,1),(b34,2),(b168,1),(b358,1),(b36,1),(b244,1),(b38,1),(b277,1),(b149,1),(b299,1),(b548,1),(b150,1),(b300,1),(b1335,1),(b557,1),(b42,1),(b45,1),(b46,1),(b829,1),(b246,1),(b1315,1),(b289,1),(b872,1),(b290,1),(b304,1),(b235,1),(b1763,1),(b745,1),(b475,1),(b640,1),(b58,1),(b1974,1),(b65,1),(b195,1),(b69,1),(b197,1),(b1517,1),(b705,1),(b71,1),(b1975,1),(b317,1),(b648,1),(b320,1),(b1520,1),(b570,1),(b773,1),(b493,1),(b774,1),(b205,1),(b656,1),(b707,1),(b82,1),(b1853,1),(b840,1),(b1225,1),(b1976,1),(b84,1),(b1977,1),(b1979,1),(b223,1),(b1980,1),(b1981,1),(b1982,1),(b966,1),(b104,1),(b1779,1),(b1984,1),(b1985,1),(b1988,1),(b1991,1),(b608,1),(b1554,1),(b616,1),(b1993,1),(b1203,1),(b1996,1),(b2000,1),(b625,1),(b631,1)],9),
    ([(b0,195),(b1,55),(b2,32),(b3,15),(b4,21),(b5,12),(b6,4),(b7,10),(b8,8),(b9,4),(b10,5),(b11,1),(b12,1),(b13,6),(b14,2),(b15,1),(b17,5),(b18,3),(b19,7),(b94,1),(b20,2),(b90,2),(b22,2),(b23,4),(b24,2),(b164,1),(b28,2),(b29,2),(b198,1),(b74,1),(b224,1),(b31,1),(b166,1),(b287,1),(b32,2),(b190,1),(b464,1),(b34,1),(b169,2),(b297,1),(b72,1),(b298,1),(b179,1),(b175,1),(b211,1),(b300,1),(b1335,1),(b354,1),(b42,1),(b558,1),(b446,1),(b209,1),(b180,1),(b941,1),(b290,1),(b303,1),(b183,2),(b184,1),(b235,1),(b187,1),(b699,1),(b800,1),(b400,1),(b53,1),(b402,1),(b1678,1),(b350,1),(b769,1),(b641,1),(b313,1),(b923,1),(b2001,1),(b1566,1),(b702,1),(b642,1),(b566,1),(b265,1),(b568,1),(b2003,1),(b646,1),(b1055,1),(b319,1),(b771,1),(b201,1),(b651,1),(b1100,1),(b655,1),(b2004,1),(b1812,1),(b327,1),(b1065,1),(b423,1),(b2005,1),(b503,1),(b1576,1),(b229,1),(b1067,1),(b2008,1),(b920,1),(b237,1),(b1072,1),(b2009,1),(b1076,1),(b445,1),(b2011,1),(b2012,1),(b526,1),(b2015,1),(b683,1),(b685,1),(b1078,1),(b1262,1),(b245,1),(b692,1),(b696,1),(b1026,1),(b1083,1),(b2016,1),(b1084,1),(b2019,1)],9),
    ([(b0,207),(b1,72),(b2,34),(b3,21),(b4,12),(b5,8),(b6,10),(b7,7),(b8,7),(b9,4),(b10,3),(b11,5),(b12,2),(b13,5),(b14,3),(b15,2),(b16,1),(b17,2),(b18,3),(b19,1),(b94,3),(b20,5),(b90,1),(b21,2),(b22,3),(b25,1),(b26,2),(b27,1),(b29,1),(b353,1),(b224,1),(b30,1),(b64,1),(b166,2),(b134,2),(b287,1),(b464,1),(b168,1),(b439,1),(b170,1),(b35,1),(b37,1),(b244,2),(b79,1),(b392,1),(b297,1),(b393,1),(b299,1),(b176,1),(b590,1),(b150,1),(b300,1),(b1335,1),(b40,1),(b41,1),(b144,1),(b1451,1),(b446,1),(b302,1),(b181,1),(b872,1),(b183,1),(b187,1),(b307,1),(b834,1),(b308,1),(b1096,1),(b700,1),(b1088,1),(b1154,1),(b563,1),(b658,1),(b640,1),(b564,1),(b2020,1),(b60,1),(b1097,1),(b479,1),(b199,1),(b314,1),(b1768,1),(b2004,1),(b203,1),(b494,1),(b2021,1),(b1062,1),(b325,1),(b2022,1),(b326,1),(b2023,1),(b1103,1),(b710,1),(b498,1),(b1276,1),(b2024,1),(b1066,1),(b423,1),(b503,1),(b2025,1),(b220,1),(b508,1),(b1280,1),(b1106,1),(b511,1),(b2027,1),(b2028,1),(b583,1),(b717,1),(b718,1),(b1108,1),(b1285,1),(b1778,1),(b2029,1),(b349,1),(b591,1),(b2030,1),(b526,1),(b729,1),(b1391,1),(b2034,1),(b613,1),(b1133,1),(b1393,1),(b1394,1),(b1396,1),(b1141,1)],9),
    ([(b0,230),(b1,79),(b2,32),(b3,26),(b4,17),(b5,13),(b6,10),(b7,8),(b8,9),(b9,3),(b10,2),(b11,6),(b12,4),(b13,5),(b14,7),(b15,3),(b17,3),(b18,1),(b19,1),(b94,2),(b20,1),(b22,3),(b23,1),(b25,2),(b27,1),(b28,1),(b29,1),(b198,2),(b207,2),(b353,1),(b78,1),(b30,2),(b166,1),(b167,1),(b134,2),(b190,1),(b34,1),(b36,1),(b37,1),(b555,1),(b392,1),(b297,1),(b38,1),(b298,2),(b299,2),(b548,1),(b300,1),(b40,1),(b557,1),(b42,2),(b144,1),(b397,1),(b45,1),(b127,1),(b181,1),(b289,1),(b183,1),(b184,1),(b699,1),(b400,1),(b52,1),(b309,1),(b563,1),(b1430,1),(b1318,1),(b1418,1),(b1419,2),(b312,1),(b2020,1),(b702,1),(b192,1),(b1923,1),(b704,1),(b406,1),(b2035,1),(b1159,1),(b647,1),(b487,1),(b318,1),(b320,1),(b649,1),(b570,1),(b1099,1),(b77,1),(b903,1),(b1811,1),(b656,1),(b1102,1),(b498,1),(b2036,1),(b777,1),(b2037,1),(b1433,1),(b1168,1),(b504,1),(b426,1),(b229,1),(b1435,1),(b583,1),(b2038,1),(b1891,1),(b237,1),(b1935,1),(b789,1),(b1183,1),(b2041,1),(b2044,1),(b694,1),(b1188,1),(b247,1),(b1120,1),(b1462,1),(b1791,1),(b1147,1),(b2045,1)],9),
    ([(b0,217),(b1,66),(b2,26),(b3,18),(b4,10),(b5,8),(b6,5),(b7,7),(b8,8),(b9,2),(b10,9),(b11,3),(b12,2),(b13,6),(b14,2),(b15,2),(b17,2),(b18,4),(b19,2),(b94,1),(b20,2),(b90,2),(b21,1),(b22,2),(b24,1),(b164,1),(b25,1),(b27,2),(b28,1),(b29,2),(b198,2),(b207,2),(b78,1),(b30,1),(b31,1),(b87,1),(b166,1),(b167,1),(b134,1),(b174,1),(b34,1),(b439,1),(b35,3),(b36,1),(b244,1),(b555,3),(b556,1),(b119,1),(b173,1),(b149,2),(b394,1),(b135,1),(b191,1),(b211,1),(b150,1),(b300,2),(b395,1),(b472,1),(b557,1),(b42,1),(b396,1),(b633,1),(b698,1),(b181,1),(b634,1),(b186,1),(b687,1),(b401,1),(b53,1),(b402,1),(b562,1),(b816,1),(b639,1),(b701,1),(b1155,1),(b1491,1),(b1680,1),(b1806,1),(b314,1),(b1481,1),(b647,1),(b648,1),(b570,1),(b654,1),(b903,1),(b958,1),(b840,1),(b1225,1),(b2046,1),(b418,1),(b497,1),(b1487,1),(b1227,1),(b1064,1),(b1170,1),(b1928,1),(b714,1),(b227,1),(b2047,1),(b966,1),(b1490,1),(b2048,1),(b2049,1),(b107,1),(b1175,1),(b1493,1),(b671,1),(b672,1),(b1822,1),(b591,1),(b1254,1),(b445,1),(b1014,1),(b1186,1),(b362,1),(b1020,1),(b613,1),(b1791,1),(b2053,1),(b2054,1),(b2062,1)],9),
    ([(b0,204),(b1,61),(b2,25),(b3,19),(b4,14),(b5,13),(b6,3),(b7,15),(b8,3),(b9,8),(b10,1),(b11,5),(b12,4),(b13,5),(b14,3),(b15,2),(b17,2),(b18,4),(b94,1),(b20,2),(b90,2),(b21,1),(b22,3),(b24,1),(b25,2),(b27,1),(b28,2),(b29,1),(b198,1),(b207,2),(b96,1),(b353,2),(b30,2),(b64,1),(b167,1),(b287,1),(b169,1),(b170,1),(b36,1),(b79,2),(b471,2),(b297,1),(b277,1),(b298,1),(b301,1),(b149,1),(b211,1),(b548,1),(b590,1),(b395,1),(b41,1),(b697,1),(b238,1),(b558,1),(b178,1),(b686,1),(b1049,1),(b586,1),(b209,1),(b45,1),(b303,1),(b185,1),(b1095,1),(b766,1),(b848,1),(b52,1),(b1088,1),(b264,1),(b2063,1),(b60,1),(b703,1),(b192,1),(b953,1),(b1806,1),(b568,1),(b69,1),(b199,1),(b317,1),(b648,1),(b649,1),(b1224,1),(b2064,1),(b1768,1),(b80,1),(b494,1),(b905,1),(b2065,1),(b907,1),(b1275,1),(b959,1),(b220,1),(b2066,1),(b2067,1),(b1531,1),(b429,1),(b719,1),(b1891,1),(b1778,1),(b1248,1),(b1822,1),(b1069,1),(b349,1),(b1077,1),(b447,1),(b449,1),(b694,1),(b2069,1),(b2072,1),(b2076,1),(b2078,1),(b2080,1),(b2084,1),(b463,1),(b470,1),(b2085,1)],9)]
    831 1868308245240303639007040796768830371083615723857008430826515619628245134403447178276731403745314645798005515137819213753924777026805340319582450400529401306692130799261270155170553834449097374596943914991573287674551669992590405278805719824326850567867775824568950238690516376052470581595641029108661559074480183706837210976988670166101005684753928749701277154369358048361289712941691488611696279754692430758445625759329653310410392412042508977662022555358708252466054851330164060614423624214898802537097594101336433466203712674973708651859197290949060338276716844810655598294536940162744296380933298366353589285890101295746552059097873396617948119752513701340700982595857414924761864414077701324800000000000000000000000000000000 841 10071940975560907527754829836263423661499760818632064677029746508969990618680325730644774757180328907473128737814149858144678168701118537403592636779251304366867805742700796540649332555610067272489564223743262443533116810879576954219503884517269619959148819698685049340501287434762722142396155356182608301756726775093897751749249868747784823611510596307850575292324575324249457822607514807350275458584218665835532864410778131348993288205336461014682229915886856832895125174326013175971673220712794887055562924377761675310548326119097436716884644128170296889375953778892978513682374525289783676643429236035121421576432703811628054417662936977783121349105183334718299927165207597121023817016357683200000000000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass841 : Run 841 10071940975560907527754829836263423661499760818632064677029746508969990618680325730644774757180328907473128737814149858144678168701118537403592636779251304366867805742700796540649332555610067272489564223743262443533116810879576954219503884517269619959148819698685049340501287434762722142396155356182608301756726775093897751749249868747784823611510596307850575292324575324249457822607514807350275458584218665835532864410778131348993288205336461014682229915886856832895125174326013175971673220712794887055562924377761675310548326119097436716884644128170296889375953778892978513682374525289783676643429236035121421576432703811628054417662936977783121349105183334718299927165207597121023817016357683200000000000000000000000000000000000000000000 851 40553529525885383848823998044314519797997795243992301041939876886229160520473138725859766284065726416249634544118854187237587900347278480624169598732022961245596544513811777721815844252783690916538041601282908609376359940659791492042426877565724869050322353580037311174490030716827101749204427227064503182839296369075772137716547159947540986513150180040647856657116929604897049690880293869650472917534633152032232046898506259889953783261675918986630922909956962902237625345898906135447267221358004910846295717893007505141845660668729863453225438638350629370766385226965456529509841494752341195996990849703685278198150448480557359305636813062148506408373479124444766979017884451957111119912737215177979270068247157800960000000000000000000000000000000 :=
  sound [
    ([(b0,202),(b1,57),(b2,44),(b3,31),(b4,9),(b5,8),(b6,8),(b7,9),(b8,7),(b9,9),(b10,5),(b11,1),(b12,4),(b13,4),(b14,1),(b15,2),(b17,1),(b18,3),(b19,1),(b94,1),(b20,1),(b90,2),(b22,2),(b23,1),(b25,1),(b27,2),(b28,1),(b198,3),(b30,1),(b31,1),(b64,1),(b134,1),(b287,1),(b174,1),(b33,1),(b169,2),(b35,1),(b140,1),(b36,1),(b37,1),(b244,2),(b297,1),(b277,1),(b298,1),(b173,1),(b495,1),(b472,1),(b42,1),(b558,1),(b396,2),(b177,1),(b686,1),(b209,1),(b2086,1),(b181,1),(b289,1),(b1001,1),(b1316,1),(b687,1),(b309,1),(b640,1),(b1419,1),(b58,1),(b478,1),(b642,1),(b1319,1),(b66,1),(b192,1),(b1922,1),(b196,1),(b1447,1),(b484,1),(b648,1),(b2087,1),(b957,1),(b2088,1),(b442,1),(b203,1),(b1811,1),(b2089,1),(b958,1),(b907,1),(b708,1),(b2090,1),(b212,1),(b2091,1),(b499,1),(b502,1),(b2093,1),(b1434,1),(b1928,1),(b426,1),(b2094,1),(b714,1),(b509,1),(b2095,1),(b966,1),(b2096,1),(b2097,1),(b2098,1),(b1440,1),(b672,1),(b1110,1),(b528,1),(b531,1),(b2100,1),(b677,1),(b242,1),(b2104,1),(b2106,1),(b539,1),(b2108,1),(b2113,1),(b554,1),(b148,1),(b2121,1)],9),
    ([(b0,202),(b1,67),(b2,22),(b3,22),(b4,19),(b5,10),(b6,4),(b7,12),(b8,6),(b10,6),(b11,4),(b12,1),(b14,3),(b15,3),(b16,2),(b17,1),(b18,1),(b19,2),(b20,1),(b90,3),(b22,1),(b23,1),(b24,1),(b164,2),(b26,1),(b27,3),(b28,1),(b198,1),(b165,1),(b207,1),(b224,1),(b30,1),(b174,2),(b34,1),(b168,1),(b439,1),(b36,1),(b244,2),(b471,2),(b225,1),(b297,2),(b72,1),(b298,1),(b394,2),(b299,1),(b175,1),(b548,1),(b150,1),(b501,1),(b209,1),(b45,1),(b559,1),(b246,1),(b103,1),(b185,1),(b187,1),(b699,1),(b306,1),(b560,1),(b1051,1),(b561,1),(b270,1),(b891,1),(b745,1),(b1278,1),(b60,1),(b642,1),(b63,1),(b2122,1),(b704,1),(b69,1),(b2123,1),(b73,1),(b2124,1),(b320,1),(b412,1),(b76,1),(b1100,1),(b957,1),(b774,1),(b2125,1),(b204,1),(b2126,1),(b325,1),(b1976,1),(b2127,1),(b2128,1),(b1163,1),(b85,1),(b497,1),(b2129,1),(b2130,1),(b578,1),(b913,1),(b504,1),(b2131,1),(b508,1),(b1171,1),(b966,1),(b2132,1),(b583,1),(b104,1),(b719,1),(b1891,1),(b588,1),(b431,1),(b2133,1),(b1984,1),(b2136,1),(b594,1),(b595,1),(b723,1),(b924,1),(b1185,1),(b607,1),(b547,1),(b2137,1),(b2141,1),(b276,1),(b950,1)],9),
    ([(b0,200),(b1,63),(b2,40),(b3,24),(b4,14),(b5,14),(b6,6),(b7,9),(b8,9),(b9,3),(b10,7),(b12,5),(b13,2),(b14,6),(b15,2),(b17,2),(b18,4),(b19,2),(b20,2),(b90,1),(b21,1),(b23,1),(b24,1),(b25,1),(b26,1),(b27,2),(b28,2),(b29,1),(b207,1),(b224,1),(b87,1),(b174,1),(b190,1),(b169,1),(b35,1),(b140,1),(b36,1),(b37,2),(b225,1),(b297,2),(b301,1),(b548,1),(b1335,1),(b363,1),(b40,2),(b396,1),(b446,1),(b302,1),(b47,1),(b752,1),(b103,1),(b635,1),(b187,1),(b687,1),(b400,1),(b401,1),(b1207,1),(b891,1),(b1036,1),(b638,1),(b1154,1),(b701,1),(b895,1),(b565,1),(b642,1),(b403,1),(b566,1),(b1839,1),(b2142,1),(b898,1),(b1421,1),(b482,1),(b568,1),(b645,1),(b704,1),(b406,1),(b1447,1),(b1056,1),(b569,1),(b647,1),(b2143,1),(b1100,1),(b415,1),(b2144,1),(b573,1),(b1524,1),(b330,1),(b662,1),(b962,1),(b423,1),(b2005,1),(b913,1),(b579,1),(b1928,1),(b516,1),(b1535,1),(b345,1),(b2146,1),(b670,1),(b2147,1),(b786,1),(b1893,1),(b969,1),(b2149,1),(b924,1),(b597,1),(b1111,1),(b245,1),(b1551,1),(b371,1),(b2153,1),(b2155,1),(b619,1),(b1000,1),(b950,1)],9),
    ([(b0,220),(b1,61),(b2,31),(b3,23),(b4,12),(b5,11),(b6,6),(b7,9),(b8,5),(b9,2),(b10,3),(b11,3),(b12,3),(b13,5),(b14,6),(b15,1),(b17,2),(b19,1),(b94,2),(b20,2),(b21,1),(b22,3),(b23,1),(b24,2),(b25,1),(b26,2),(b27,2),(b74,1),(b165,3),(b353,1),(b224,1),(b87,1),(b167,1),(b134,1),(b287,1),(b34,1),(b439,1),(b169,1),(b555,1),(b471,1),(b225,1),(b38,1),(b298,2),(b119,1),(b149,2),(b300,1),(b354,1),(b40,1),(b42,1),(b248,1),(b686,1),(b829,1),(b246,1),(b1058,1),(b635,1),(b308,1),(b766,1),(b52,1),(b416,1),(b1154,1),(b1052,1),(b745,1),(b475,1),(b640,1),(b701,1),(b1702,1),(b58,1),(b642,1),(b2156,1),(b403,1),(b1005,1),(b404,1),(b195,1),(b568,1),(b69,1),(b75,1),(b411,1),(b414,1),(b654,1),(b203,1),(b2157,1),(b776,1),(b2022,1),(b907,1),(b326,1),(b84,1),(b498,1),(b962,1),(b1571,1),(b223,1),(b227,1),(b1929,1),(b2160,1),(b969,1),(b438,1),(b1013,1),(b441,1),(b1581,1),(b791,1),(b677,1),(b680,1),(b2163,1),(b689,1),(b1339,1),(b802,1),(b1203,1),(b450,1),(b1357,1),(b1048,1),(b828,1),(b1000,1)],9),
    ([(b0,185),(b1,74),(b2,30),(b3,14),(b4,13),(b5,17),(b6,11),(b7,9),(b8,2),(b9,3),(b10,1),(b11,2),(b12,1),(b13,6),(b14,2),(b15,1),(b16,1),(b17,4),(b18,1),(b19,1),(b94,1),(b20,2),(b90,1),(b22,3),(b26,1),(b27,1),(b28,1),(b29,2),(b198,1),(b74,1),(b165,1),(b207,1),(b96,1),(b224,1),(b30,2),(b31,1),(b87,1),(b167,1),(b287,1),(b32,1),(b168,1),(b169,2),(b171,1),(b225,1),(b38,1),(b277,1),(b298,1),(b173,1),(b149,1),(b299,1),(b175,1),(b1335,1),(b42,1),(b396,1),(b397,1),(b127,1),(b246,1),(b698,1),(b181,1),(b514,1),(b289,1),(b183,1),(b235,1),(b187,1),(b699,1),(b1316,1),(b848,1),(b53,1),(b745,2),(b640,1),(b476,1),(b479,1),(b1596,1),(b1005,1),(b481,1),(b69,1),(b484,2),(b317,1),(b318,1),(b801,1),(b320,1),(b1952,1),(b570,1),(b491,1),(b957,1),(b493,1),(b572,1),(b327,1),(b1064,1),(b844,1),(b2164,1),(b1434,1),(b93,1),(b506,1),(b712,1),(b1383,1),(b850,1),(b853,1),(b1440,1),(b2167,1),(b854,1),(b721,1),(b1013,1),(b522,1),(b723,1),(b680,1),(b1262,1),(b247,1),(b539,2),(b1406,1),(b890,1),(b1094,1),(b1048,1),(b1805,1)],9),
    ([(b0,243),(b1,69),(b2,37),(b3,27),(b4,13),(b5,5),(b6,6),(b7,12),(b8,4),(b9,3),(b10,4),(b11,3),(b12,3),(b13,4),(b14,4),(b15,2),(b17,3),(b18,2),(b19,2),(b94,1),(b20,5),(b90,1),(b22,2),(b24,1),(b25,1),(b26,1),(b28,1),(b198,1),(b74,1),(b165,1),(b207,3),(b78,1),(b32,1),(b169,2),(b36,1),(b225,1),(b556,1),(b393,1),(b119,1),(b394,2),(b300,1),(b40,2),(b246,1),(b698,1),(b181,1),(b514,1),(b290,1),(b908,1),(b305,1),(b699,1),(b399,1),(b1095,1),(b402,1),(b745,1),(b58,1),(b194,1),(b1421,1),(b899,1),(b199,1),(b1423,1),(b321,1),(b2168,1),(b1426,1),(b493,1),(b653,1),(b904,1),(b82,1),(b325,1),(b571,1),(b2169,1),(b1010,1),(b1276,1),(b2170,1),(b910,1),(b912,1),(b220,1),(b95,1),(b915,1),(b781,1),(b2172,1),(b342,1),(b1436,1),(b585,1),(b1891,1),(b1012,1),(b2173,1),(b1818,1),(b786,1),(b721,1),(b1584,1),(b1585,1),(b1832,1),(b362,1),(b1586,1),(b2176,1),(b1587,1),(b1123,1),(b937,1),(b2179,1),(b1139,1),(b1512,1),(b1589,1),(b1094,1),(b1856,1)],9),
    ([(b0,225),(b1,41),(b2,30),(b3,23),(b4,17),(b5,4),(b6,3),(b7,5),(b8,3),(b9,6),(b10,7),(b11,2),(b12,1),(b13,2),(b14,2),(b15,1),(b16,3),(b17,3),(b18,2),(b19,1),(b94,1),(b20,2),(b90,1),(b24,1),(b26,2),(b29,3),(b165,1),(b207,2),(b30,1),(b31,1),(b87,1),(b166,2),(b167,1),(b134,1),(b32,1),(b34,1),(b169,1),(b35,1),(b38,2),(b277,1),(b298,1),(b119,1),(b175,1),(b39,1),(b300,1),(b1335,1),(b395,1),(b363,1),(b108,1),(b177,1),(b686,1),(b951,1),(b829,1),(b246,1),(b125,1),(b183,1),(b188,1),(b1476,1),(b1754,1),(b402,1),(b636,1),(b309,1),(b1052,1),(b310,1),(b1318,1),(b60,1),(b703,1),(b770,1),(b2180,1),(b2181,1),(b568,1),(b406,1),(b2035,1),(b738,1),(b411,1),(b2182,1),(b838,1),(b80,1),(b1600,1),(b1731,1),(b325,1),(b573,1),(b2183,1),(b1166,1),(b1010,1),(b2184,1),(b1489,1),(b1928,1),(b1602,1),(b1734,1),(b781,1),(b227,1),(b429,1),(b1012,1),(b1604,1),(b2185,1),(b431,1),(b1740,1),(b1013,1),(b1872,1),(b1874,1),(b597,1),(b2186,1),(b978,1),(b1214,1),(b795,1),(b1123,1),(b2189,1),(b1217,1),(b2190,1),(b2191,1),(b1200,1),(b1557,1),(b1139,1),(b1618,1),(b2192,1),(b2193,1),(b1886,1)],9),
    ([(b0,277),(b1,75),(b2,40),(b3,39),(b4,5),(b5,11),(b6,2),(b7,13),(b8,7),(b9,1),(b10,2),(b11,5),(b12,5),(b13,4),(b14,3),(b15,3),(b16,1),(b17,4),(b18,2),(b19,2),(b94,3),(b21,1),(b22,1),(b24,2),(b26,1),(b27,2),(b28,1),(b29,1),(b207,1),(b96,1),(b30,2),(b31,1),(b87,2),(b167,1),(b287,2),(b32,1),(b190,2),(b33,1),(b168,2),(b169,1),(b37,1),(b471,1),(b297,1),(b298,2),(b301,2),(b191,1),(b300,2),(b42,1),(b764,1),(b289,1),(b183,1),(b635,2),(b187,1),(b52,1),(b1051,1),(b402,2),(b416,1),(b1003,1),(b1052,1),(b769,1),(b610,1),(b640,1),(b2194,1),(b59,1),(b832,1),(b1319,1),(b703,1),(b481,1),(b1887,1),(b406,1),(b1373,1),(b2195,1),(b317,1),(b648,1),(b862,1),(b77,1),(b493,1),(b2196,1),(b1570,1),(b1324,1),(b84,1),(b2197,1),(b1634,1),(b1166,1),(b1326,1),(b1327,1),(b1769,1),(b1574,1),(b1238,1),(b509,1),(b1067,1),(b1381,1),(b516,1),(b1490,1),(b107,1),(b1332,1),(b851,1),(b1641,1),(b1017,1),(b1181,1),(b2198,1),(b1336,1),(b2200,1),(b2202,1),(b2204,1),(b2208,1),(b1200,1),(b1345,1),(b1352,1),(b1512,1),(b1906,1)],9),
    ([(b0,193),(b1,69),(b2,42),(b3,22),(b4,14),(b5,13),(b6,6),(b7,9),(b8,9),(b9,3),(b10,5),(b11,3),(b12,3),(b13,1),(b14,1),(b15,6),(b16,1),(b17,4),(b18,3),(b19,1),(b94,1),(b20,6),(b90,1),(b22,1),(b164,1),(b25,3),(b26,1),(b28,2),(b198,1),(b207,2),(b96,1),(b31,2),(b64,1),(b166,1),(b134,1),(b287,1),(b190,1),(b35,3),(b36,1),(b171,1),(b37,1),(b244,1),(b173,1),(b39,1),(b300,2),(b40,1),(b41,1),(b285,1),(b764,1),(b43,1),(b178,1),(b44,1),(b209,1),(b698,1),(b181,1),(b185,1),(b187,1),(b2039,1),(b699,1),(b51,1),(b52,2),(b474,1),(b55,1),(b767,1),(b1088,1),(b58,1),(b59,1),(b2209,1),(b479,1),(b1922,1),(b2210,1),(b568,1),(b69,1),(b1371,1),(b982,1),(b2211,1),(b1274,1),(b1376,1),(b82,1),(b83,1),(b572,1),(b1580,1),(b1103,1),(b2212,1),(b1063,1),(b1064,1),(b1377,1),(b779,1),(b89,1),(b1927,1),(b504,1),(b1238,1),(b780,1),(b1531,1),(b99,1),(b1241,1),(b2213,1),(b431,1),(b2214,1),(b113,1),(b1934,1),(b2216,1),(b2217,1),(b1389,1),(b1339,1),(b133,1),(b2219,1),(b2220,1),(b1398,1),(b1557,1),(b1357,1),(b2227,1),(b2232,1)],9),
    ([(b0,196),(b1,68),(b2,37),(b3,24),(b4,14),(b5,8),(b6,8),(b7,7),(b8,3),(b9,4),(b10,4),(b11,4),(b12,2),(b13,3),(b14,6),(b15,3),(b17,2),(b18,1),(b19,3),(b94,1),(b90,1),(b24,1),(b28,2),(b29,3),(b165,2),(b207,2),(b96,1),(b166,1),(b167,1),(b134,1),(b174,1),(b190,1),(b169,1),(b35,1),(b140,1),(b36,2),(b244,1),(b555,1),(b79,1),(b471,1),(b277,1),(b172,1),(b298,1),(b301,1),(b119,1),(b299,1),(b632,1),(b495,1),(b175,1),(b300,1),(b40,1),(b41,1),(b697,1),(b446,1),(b246,1),(b1315,1),(b1416,1),(b54,1),(b183,1),(b272,1),(b1095,1),(b2233,1),(b1148,1),(b765,1),(b401,1),(b1417,1),(b329,1),(b270,1),(b350,1),(b745,2),(b640,1),(b2063,1),(b565,1),(b642,1),(b65,1),(b488,1),(b407,1),(b648,1),(b1425,1),(b837,1),(b653,1),(b203,1),(b2234,1),(b82,1),(b958,1),(b1570,1),(b1428,1),(b1429,1),(b210,1),(b2235,1),(b218,1),(b1574,1),(b227,1),(b2236,1),(b2237,1),(b516,1),(b1383,1),(b2238,1),(b2239,1),(b2240,1),(b2241,1),(b2242,1),(b672,1),(b234,1),(b1013,1),(b677,1),(b2243,1),(b2244,1),(b1214,1),(b1456,1),(b1217,1),(b2248,1),(b619,1),(b1406,1),(b1469,1),(b2252,1),(b2258,1),(b1475,1)],9)]
    841 10071940975560907527754829836263423661499760818632064677029746508969990618680325730644774757180328907473128737814149858144678168701118537403592636779251304366867805742700796540649332555610067272489564223743262443533116810879576954219503884517269619959148819698685049340501287434762722142396155356182608301756726775093897751749249868747784823611510596307850575292324575324249457822607514807350275458584218665835532864410778131348993288205336461014682229915886856832895125174326013175971673220712794887055562924377761675310548326119097436716884644128170296889375953778892978513682374525289783676643429236035121421576432703811628054417662936977783121349105183334718299927165207597121023817016357683200000000000000000000000000000000000000000000 851 40553529525885383848823998044314519797997795243992301041939876886229160520473138725859766284065726416249634544118854187237587900347278480624169598732022961245596544513811777721815844252783690916538041601282908609376359940659791492042426877565724869050322353580037311174490030716827101749204427227064503182839296369075772137716547159947540986513150180040647856657116929604897049690880293869650472917534633152032232046898506259889953783261675918986630922909956962902237625345898906135447267221358004910846295717893007505141845660668729863453225438638350629370766385226965456529509841494752341195996990849703685278198150448480557359305636813062148506408373479124444766979017884451957111119912737215177979270068247157800960000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass851 : Run 851 40553529525885383848823998044314519797997795243992301041939876886229160520473138725859766284065726416249634544118854187237587900347278480624169598732022961245596544513811777721815844252783690916538041601282908609376359940659791492042426877565724869050322353580037311174490030716827101749204427227064503182839296369075772137716547159947540986513150180040647856657116929604897049690880293869650472917534633152032232046898506259889953783261675918986630922909956962902237625345898906135447267221358004910846295717893007505141845660668729863453225438638350629370766385226965456529509841494752341195996990849703685278198150448480557359305636813062148506408373479124444766979017884451957111119912737215177979270068247157800960000000000000000000000000000000 861 194589171068196589229198203285265141455493562265559498034385939193431950947074136424961449342503241106579041564866867006575960022148342028799990306255347285820492352841267176177473195734878273889694013722983503201879773445293938240631236045439499050439011688662139438778161178398873096321750440186694100514035560793390981314920866162808756087148033853259336135805454175397658657645321303324212086609171187793364673051890739632592497732279453160597626459378895437003454377616702319533174456077503620472476755268787704953991923348701711961121154694464881064465796744423757501592000523473437757858427991883761334731100292202199463391562870290262031404560210664749242238268218500878362517683828170161389546434267099890188288000000000000000000000000000000000000000 :=
  sound [
    ([(b0,219),(b1,75),(b2,31),(b3,17),(b4,11),(b5,14),(b6,4),(b7,8),(b8,4),(b9,4),(b10,4),(b11,5),(b12,5),(b13,4),(b14,3),(b15,4),(b16,1),(b17,2),(b18,2),(b20,1),(b90,1),(b21,1),(b22,1),(b25,1),(b29,1),(b198,2),(b207,1),(b224,1),(b30,2),(b31,2),(b166,1),(b167,1),(b134,1),(b32,3),(b190,1),(b34,1),(b170,1),(b35,1),(b358,1),(b36,2),(b328,1),(b171,1),(b277,1),(b632,1),(b175,1),(b176,1),(b548,1),(b150,1),(b300,1),(b354,1),(b40,1),(b177,1),(b686,1),(b209,1),(b45,1),(b180,1),(b872,1),(b183,1),(b185,1),(b305,1),(b699,1),(b52,1),(b1003,1),(b2259,1),(b658,1),(b475,1),(b58,1),(b59,1),(b642,1),(b192,1),(b898,1),(b1421,1),(b1480,1),(b1423,1),(b738,1),(b1373,1),(b1098,1),(b317,1),(b1482,1),(b648,1),(b2260,1),(b320,1),(b322,1),(b1426,1),(b493,1),(b203,1),(b80,1),(b1731,1),(b2261,1),(b2262,1),(b2264,1),(b2266,1),(b2268,1),(b2269,1),(b1734,1),(b915,1),(b1436,1),(b1381,1),(b583,1),(b104,1),(b719,1),(b1891,1),(b2271,1),(b1740,1),(b2272,1),(b723,1),(b677,1),(b680,1),(b689,1),(b1496,1),(b1498,1),(b1500,1),(b2276,1),(b1203,1),(b2278,1),(b1508,1),(b1515,1),(b2293,1)],9),
    ([(b0,230),(b1,72),(b2,39),(b3,23),(b4,15),(b5,17),(b6,6),(b7,8),(b8,9),(b9,5),(b10,6),(b11,4),(b12,2),(b13,6),(b14,4),(b15,5),(b17,4),(b18,1),(b19,2),(b20,2),(b90,1),(b21,2),(b22,2),(b23,1),(b24,1),(b164,1),(b27,2),(b28,2),(b29,2),(b198,2),(b74,1),(b207,1),(b78,1),(b224,1),(b30,1),(b32,1),(b174,1),(b33,1),(b168,1),(b358,1),(b140,1),(b171,2),(b297,1),(b393,1),(b173,1),(b175,1),(b211,1),(b150,1),(b300,2),(b108,1),(b396,2),(b177,1),(b209,1),(b951,2),(b634,1),(b304,1),(b187,1),(b1476,1),(b51,1),(b52,1),(b350,1),(b1036,1),(b476,1),(b701,1),(b59,1),(b2001,1),(b2294,1),(b195,1),(b1222,1),(b197,1),(b1517,1),(b646,1),(b647,1),(b320,1),(b1520,1),(b491,1),(b80,1),(b2296,1),(b1523,1),(b83,1),(b418,1),(b84,1),(b1769,1),(b2297,1),(b423,1),(b2298,1),(b89,1),(b1378,1),(b1489,1),(b1928,1),(b223,1),(b712,1),(b2299,1),(b227,1),(b99,1),(b583,1),(b1542,1),(b786,1),(b431,1),(b113,1),(b721,1),(b522,1),(b2300,1),(b2302,1),(b723,1),(b1548,1),(b1262,1),(b1554,1),(b133,1),(b2305,1),(b2308,1),(b2309,1),(b2312,1),(b2321,1)],9),
    ([(b0,171),(b1,68),(b2,21),(b3,21),(b4,12),(b5,13),(b6,9),(b7,10),(b8,6),(b9,3),(b10,6),(b11,2),(b12,5),(b13,3),(b14,3),(b16,1),(b17,4),(b18,1),(b19,4),(b94,2),(b20,1),(b21,1),(b24,2),(b27,2),(b28,3),(b165,1),(b207,1),(b96,1),(b353,1),(b30,3),(b31,2),(b87,2),(b166,1),(b167,1),(b33,2),(b34,1),(b169,3),(b328,1),(b171,1),(b555,1),(b471,1),(b297,1),(b556,1),(b172,1),(b298,2),(b173,1),(b149,1),(b135,1),(b176,1),(b211,1),(b590,2),(b150,1),(b40,1),(b41,1),(b43,1),(b1451,1),(b829,1),(b1565,1),(b698,1),(b872,1),(b235,1),(b187,1),(b399,1),(b52,1),(b313,1),(b264,1),(b1566,1),(b60,1),(b1567,1),(b898,1),(b568,1),(b2322,1),(b69,1),(b2323,1),(b199,1),(b485,1),(b317,1),(b647,1),(b487,1),(b2324,1),(b1099,1),(b838,1),(b203,1),(b1102,1),(b82,1),(b1427,1),(b418,1),(b210,1),(b327,1),(b2325,1),(b498,1),(b1276,1),(b2129,1),(b2326,1),(b218,1),(b220,1),(b1576,1),(b2329,1),(b781,1),(b227,1),(b516,1),(b2048,1),(b585,1),(b1891,1),(b2330,1),(b786,1),(b2332,1),(b1578,1),(b519,1),(b234,1),(b1013,1),(b2334,1),(b245,1),(b1120,1),(b2336,1),(b2338,1),(b2339,1),(b1147,1),(b2053,1),(b2344,1),(b2062,1)],9),
    ([(b0,211),(b1,59),(b2,40),(b3,22),(b4,11),(b5,15),(b6,7),(b7,3),(b8,6),(b9,5),(b10,7),(b11,1),(b12,3),(b13,3),(b14,6),(b15,2),(b16,3),(b17,1),(b18,4),(b19,3),(b94,1),(b20,2),(b21,1),(b22,2),(b23,2),(b25,1),(b28,2),(b198,2),(b207,2),(b78,1),(b166,1),(b167,1),(b134,1),(b287,1),(b32,1),(b464,1),(b169,1),(b170,1),(b358,2),(b140,1),(b36,1),(b37,1),(b392,1),(b471,1),(b393,1),(b119,1),(b173,2),(b149,1),(b48,1),(b150,1),(b300,1),(b40,1),(b697,1),(b302,1),(b127,1),(b829,1),(b698,1),(b101,1),(b183,1),(b184,1),(b305,1),(b308,1),(b52,1),(b474,1),(b53,1),(b636,1),(b309,1),(b562,1),(b350,1),(b1088,1),(b638,1),(b1318,1),(b610,1),(b640,1),(b264,1),(b1155,1),(b479,1),(b703,1),(b1682,1),(b69,1),(b2345,1),(b317,1),(b319,1),(b320,1),(b1808,1),(b322,1),(b570,1),(b1597,1),(b493,1),(b2346,1),(b1101,1),(b2347,1),(b82,1),(b958,1),(b326,1),(b1325,1),(b1064,1),(b2348,1),(b423,1),(b2349,1),(b2350,1),(b503,1),(b1170,1),(b1928,1),(b229,1),(b2351,1),(b1175,1),(b1816,1),(b672,1),(b1893,1),(b237,1),(b591,1),(b2352,1),(b526,1),(b2355,1),(b1186,1),(b245,1),(b1496,1),(b247,1),(b2069,1),(b2356,1),(b2357,1),(b2078,1),(b2360,1),(b1515,1),(b2084,1)],9),
    ([(b0,200),(b1,73),(b2,43),(b3,34),(b4,10),(b5,12),(b6,6),(b7,9),(b8,7),(b9,5),(b10,4),(b11,5),(b12,1),(b13,6),(b14,5),(b15,6),(b16,1),(b17,5),(b18,4),(b94,3),(b90,2),(b21,1),(b23,1),(b164,1),(b25,1),(b27,1),(b28,2),(b29,2),(b198,2),(b165,1),(b353,2),(b30,1),(b166,2),(b167,1),(b134,1),(b287,1),(b168,1),(b169,3),(b35,1),(b244,1),(b471,1),(b297,1),(b393,1),(b298,2),(b173,1),(b394,1),(b211,1),(b548,1),(b300,1),(b108,1),(b41,1),(b144,1),(b686,1),(b872,1),(b304,1),(b635,1),(b186,1),(b699,1),(b308,1),(b1095,1),(b766,1),(b1051,1),(b1678,1),(b563,1),(b658,1),(b2194,1),(b565,1),(b60,1),(b1994,1),(b2361,1),(b1923,1),(b194,1),(b2362,1),(b1055,1),(b314,1),(b318,1),(b648,1),(b649,1),(b1224,1),(b1455,1),(b201,1),(b2363,1),(b2364,1),(b706,1),(b203,1),(b1523,1),(b907,1),(b326,1),(b842,1),(b498,1),(b1065,1),(b2365,1),(b1929,1),(b719,1),(b2366,1),(b2097,1),(b1542,1),(b1248,1),(b1893,1),(b1072,1),(b1076,1),(b241,1),(b2368,1),(b680,1),(b730,1),(b1548,1),(b1078,1),(b362,1),(b1339,1),(b2106,1),(b2370,1),(b1083,1),(b619,1),(b1084,1),(b2113,1),(b1357,1)],9),
    ([(b0,207),(b1,59),(b2,36),(b3,18),(b4,16),(b5,13),(b6,3),(b7,8),(b8,6),(b9,3),(b10,2),(b11,6),(b12,3),(b13,4),(b14,1),(b15,3),(b16,1),(b17,1),(b18,5),(b94,1),(b90,1),(b21,1),(b22,2),(b23,1),(b24,1),(b25,2),(b26,1),(b27,1),(b28,1),(b29,1),(b165,1),(b207,1),(b31,2),(b87,1),(b64,1),(b166,1),(b287,1),(b34,1),(b168,1),(b169,3),(b170,1),(b36,1),(b37,2),(b555,1),(b297,1),(b393,1),(b211,1),(b150,1),(b395,1),(b354,1),(b396,1),(b686,2),(b209,1),(b46,1),(b246,1),(b687,1),(b766,1),(b1096,1),(b745,1),(b310,1),(b58,1),(b1097,1),(b566,1),(b1567,1),(b1861,1),(b770,1),(b2371,1),(b1682,1),(b199,1),(b320,1),(b1952,1),(b570,1),(b773,1),(b77,1),(b957,1),(b1768,1),(b203,1),(b80,1),(b91,1),(b776,1),(b907,1),(b708,1),(b2127,1),(b1325,1),(b1064,1),(b1815,1),(b504,1),(b220,1),(b2373,1),(b1280,1),(b2374,1),(b1106,1),(b339,1),(b1383,1),(b429,1),(b1929,1),(b1108,1),(b1285,1),(b1778,1),(b1578,1),(b591,1),(b721,1),(b1823,1),(b2136,1),(b1013,1),(b1825,1),(b791,1),(b2243,1),(b689,1),(b2376,1),(b1836,1),(b2379,1),(b802,1),(b1709,1),(b1133,1),(b1141,1),(b2137,1),(b1406,1),(b828,1)],9),
    ([(b0,218),(b1,58),(b2,25),(b3,22),(b4,18),(b5,11),(b6,12),(b7,11),(b8,8),(b9,8),(b10,6),(b11,3),(b12,3),(b13,7),(b14,2),(b15,1),(b16,1),(b17,4),(b19,2),(b94,3),(b20,1),(b22,1),(b164,1),(b26,1),(b27,2),(b28,1),(b29,1),(b198,3),(b74,1),(b207,1),(b96,1),(b353,1),(b166,1),(b134,1),(b32,1),(b190,1),(b33,1),(b34,1),(b168,1),(b169,2),(b35,1),(b171,1),(b244,1),(b301,1),(b119,1),(b175,1),(b150,1),(b1335,1),(b472,1),(b397,1),(b127,1),(b551,1),(b186,1),(b1095,1),(b400,1),(b401,1),(b309,1),(b1036,1),(b745,1),(b1419,1),(b895,1),(b312,1),(b60,1),(b265,1),(b194,1),(b1421,2),(b1423,1),(b1159,1),(b409,1),(b318,1),(b320,1),(b649,1),(b1952,1),(b1597,1),(b1426,1),(b957,1),(b493,1),(b774,1),(b654,1),(b1811,1),(b2144,1),(b958,1),(b418,1),(b1865,1),(b1325,1),(b1866,1),(b2266,1),(b844,1),(b1168,1),(b712,1),(b781,1),(b509,1),(b1436,1),(b1870,1),(b2380,1),(b2038,1),(b2146,1),(b850,1),(b2382,1),(b431,1),(b853,1),(b672,1),(b1893,1),(b854,1),(b445,1),(b241,1),(b1183,1),(b2041,1),(b1188,1),(b2384,1),(b1753,1),(b734,1),(b2076,1),(b741,1),(b1206,1),(b890,1),(b2045,1)],9),
    ([(b0,219),(b1,56),(b2,30),(b3,26),(b4,10),(b5,9),(b6,4),(b7,8),(b8,11),(b9,4),(b10,1),(b11,5),(b12,2),(b13,2),(b14,6),(b17,4),(b18,3),(b94,2),(b20,3),(b90,2),(b21,1),(b23,2),(b24,1),(b164,1),(b26,2),(b27,1),(b28,2),(b29,1),(b74,1),(b165,2),(b207,2),(b353,1),(b78,1),(b30,1),(b87,1),(b64,1),(b167,1),(b174,1),(b439,1),(b37,1),(b555,1),(b79,1),(b277,1),(b394,3),(b191,1),(b590,1),(b1335,1),(b396,1),(b44,1),(b289,1),(b290,1),(b305,1),(b50,1),(b687,1),(b1476,1),(b665,1),(b767,1),(b1052,1),(b310,1),(b264,1),(b565,1),(b2156,1),(b1491,1),(b703,1),(b1680,1),(b1596,1),(b480,1),(b1221,1),(b1222,1),(b2385,1),(b568,1),(b196,1),(b69,1),(b899,1),(b2386,1),(b412,1),(b1766,1),(b772,1),(b2088,1),(b494,1),(b904,1),(b2157,1),(b82,1),(b325,1),(b1225,1),(b572,1),(b2090,1),(b212,1),(b2091,1),(b1227,1),(b910,1),(b912,1),(b1489,1),(b334,1),(b339,1),(b2387,1),(b516,1),(b2390,1),(b1929,1),(b719,1),(b783,1),(b2391,1),(b349,1),(b1254,1),(b242,1),(b245,1),(b368,1),(b2392,1),(b937,1),(b1265,1),(b2394,1),(b619,1),(b2398,1),(b2401,1),(b2402,1),(b2407,1),(b2054,1)],9),
    ([(b0,206),(b1,77),(b2,35),(b3,19),(b4,18),(b5,14),(b6,6),(b7,7),(b8,2),(b9,5),(b10,6),(b11,4),(b12,4),(b13,2),(b14,1),(b15,3),(b17,1),(b18,2),(b19,1),(b94,1),(b20,1),(b90,1),(b21,1),(b22,2),(b24,1),(b164,1),(b25,2),(b26,1),(b27,3),(b28,2),(b198,1),(b165,1),(b96,2),(b78,1),(b31,1),(b87,1),(b166,1),(b134,2),(b32,1),(b174,1),(b34,2),(b168,1),(b169,1),(b79,1),(b297,1),(b38,1),(b393,1),(b299,1),(b495,1),(b176,1),(b150,1),(b501,1),(b1335,1),(b354,1),(b108,1),(b42,1),(b238,1),(b558,1),(b396,2),(b633,1),(b47,1),(b951,1),(b289,1),(b54,1),(b634,1),(b183,1),(b306,1),(b308,1),(b1219,1),(b51,1),(b52,1),(b53,1),(b402,1),(b1036,1),(b639,1),(b57,1),(b640,1),(b923,1),(b2001,1),(b702,1),(b2294,1),(b63,1),(b2408,1),(b482,1),(b406,1),(b73,1),(b2409,1),(b409,1),(b648,1),(b2410,1),(b2411,1),(b76,1),(b201,1),(b1952,1),(b653,1),(b1768,1),(b203,1),(b82,1),(b1275,1),(b326,1),(b418,1),(b84,1),(b85,1),(b2413,1),(b423,1),(b2415,1),(b426,1),(b2299,1),(b581,1),(b2416,1),(b99,1),(b2417,1),(b2419,1),(b583,1),(b1778,1),(b671,1),(b2420,1),(b2421,1),(b2302,1),(b2422,1),(b680,1),(b2424,1),(b689,1),(b602,1),(b978,1),(b1292,1),(b2305,1),(b2308,1),(b2426,1),(b1512,1),(b2085,1)],9),
    ([(b0,231),(b1,70),(b2,42),(b3,28),(b4,10),(b5,11),(b6,12),(b7,11),(b8,6),(b9,4),(b10,6),(b11,2),(b12,4),(b13,3),(b14,4),(b15,1),(b17,2),(b18,3),(b19,1),(b94,1),(b20,3),(b21,1),(b22,2),(b23,1),(b24,1),(b25,2),(b26,1),(b28,1),(b74,1),(b165,3),(b207,1),(b30,1),(b31,3),(b166,3),(b134,1),(b32,1),(b169,1),(b35,2),(b171,2),(b244,1),(b471,1),(b556,1),(b173,1),(b632,1),(b39,1),(b300,1),(b472,1),(b40,1),(b42,1),(b43,1),(b1451,1),(b446,1),(b209,1),(b45,1),(b290,1),(b699,1),(b834,1),(b249,1),(b820,1),(b400,1),(b1419,1),(b58,1),(b477,1),(b264,1),(b60,1),(b1319,1),(b703,1),(b192,1),(b1922,1),(b480,1),(b898,1),(b1509,1),(b195,1),(b68,1),(b2323,1),(b71,1),(b483,1),(b486,1),(b647,1),(b320,1),(b490,1),(b903,1),(b203,1),(b1811,1),(b84,1),(b210,1),(b2427,1),(b497,1),(b498,1),(b2429,1),(b2129,1),(b664,1),(b845,1),(b2326,1),(b223,1),(b846,1),(b712,1),(b511,1),(b966,1),(b102,1),(b517,1),(b2431,1),(b2432,1),(b116,1),(b721,1),(b1013,1),(b1017,1),(b2433,1),(b863,1),(b245,1),(b2336,1),(b2339,1),(b871,1),(b876,1),(b1557,1),(b883,1),(b2402,1),(b148,1)],9)]
    851 40553529525885383848823998044314519797997795243992301041939876886229160520473138725859766284065726416249634544118854187237587900347278480624169598732022961245596544513811777721815844252783690916538041601282908609376359940659791492042426877565724869050322353580037311174490030716827101749204427227064503182839296369075772137716547159947540986513150180040647856657116929604897049690880293869650472917534633152032232046898506259889953783261675918986630922909956962902237625345898906135447267221358004910846295717893007505141845660668729863453225438638350629370766385226965456529509841494752341195996990849703685278198150448480557359305636813062148506408373479124444766979017884451957111119912737215177979270068247157800960000000000000000000000000000000 861 194589171068196589229198203285265141455493562265559498034385939193431950947074136424961449342503241106579041564866867006575960022148342028799990306255347285820492352841267176177473195734878273889694013722983503201879773445293938240631236045439499050439011688662139438778161178398873096321750440186694100514035560793390981314920866162808756087148033853259336135805454175397658657645321303324212086609171187793364673051890739632592497732279453160597626459378895437003454377616702319533174456077503620472476755268787704953991923348701711961121154694464881064465796744423757501592000523473437757858427991883761334731100292202199463391562870290262031404560210664749242238268218500878362517683828170161389546434267099890188288000000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass861 : Run 861 194589171068196589229198203285265141455493562265559498034385939193431950947074136424961449342503241106579041564866867006575960022148342028799990306255347285820492352841267176177473195734878273889694013722983503201879773445293938240631236045439499050439011688662139438778161178398873096321750440186694100514035560793390981314920866162808756087148033853259336135805454175397658657645321303324212086609171187793364673051890739632592497732279453160597626459378895437003454377616702319533174456077503620472476755268787704953991923348701711961121154694464881064465796744423757501592000523473437757858427991883761334731100292202199463391562870290262031404560210664749242238268218500878362517683828170161389546434267099890188288000000000000000000000000000000000000000 871 804827153992795836610607718299292633087643971754556468546621797106474140316325850995001602941629140525781198633728285723883591197143356721160715306106953033845104504425744475960191494590655125931590448088497501121617091570675367293752347559884590865284408345700426886565272896259408056971423359748898537269162142284924799273443453192239891665645535382679714065990430666244286528330346441378258821193167809774170057486145186375160188458028239743204401257449151001814273116901442212084390684988859669455724517581362827481166628145092075035406624988780055742650824032241156341442608044298392650750861932124645094250171669419846486345735126945133814496796674198729031583496305449497516797047022252440249002220741935161282270203831155501784104960000000000000000000000000000 :=
  sound [
    ([(b0,238),(b1,53),(b2,39),(b3,12),(b4,10),(b5,11),(b6,11),(b7,9),(b8,7),(b9,3),(b10,3),(b11,3),(b13,1),(b14,5),(b15,3),(b16,3),(b17,3),(b18,2),(b19,3),(b20,3),(b90,2),(b21,1),(b22,1),(b24,2),(b25,1),(b26,1),(b27,1),(b28,1),(b29,3),(b198,1),(b165,1),(b207,2),(b30,4),(b31,1),(b87,1),(b64,1),(b287,1),(b32,2),(b174,2),(b439,1),(b140,1),(b37,1),(b301,1),(b119,1),(b149,1),(b394,1),(b299,1),(b495,1),(b175,1),(b472,1),(b986,1),(b557,1),(b381,1),(b44,1),(b46,1),(b127,2),(b54,1),(b103,1),(b235,1),(b305,1),(b308,2),(b270,1),(b350,1),(b891,1),(b893,1),(b701,1),(b702,1),(b60,1),(b896,1),(b900,1),(b2345,1),(b320,1),(b570,1),(b493,1),(b838,1),(b1768,1),(b204,1),(b205,1),(b1060,1),(b1570,1),(b572,1),(b326,1),(b208,1),(b909,1),(b327,1),(b1063,1),(b2434,1),(b1574,1),(b334,1),(b781,1),(b511,1),(b2435,1),(b966,1),(b583,1),(b1778,1),(b1604,1),(b1893,1),(b2352,1),(b2436,1),(b2422,1),(b922,1),(b2437,1),(b974,1),(b927,1),(b2424,1),(b2438,1),(b245,1),(b2244,1),(b368,1),(b980,1),(b2252,1),(b276,1),(b2443,1),(b1218,1)],9),
    ([(b0,190),(b1,74),(b2,45),(b3,42),(b4,21),(b5,15),(b6,8),(b7,11),(b8,5),(b9,1),(b10,5),(b11,6),(b12,1),(b13,3),(b14,2),(b15,2),(b17,4),(b18,2),(b19,1),(b94,3),(b22,3),(b23,2),(b24,2),(b25,1),(b27,1),(b28,1),(b29,1),(b165,1),(b207,1),(b30,1),(b31,1),(b167,1),(b134,1),(b33,1),(b35,1),(b36,1),(b328,1),(b171,2),(b37,1),(b555,1),(b297,1),(b393,1),(b298,1),(b119,2),(b149,1),(b191,1),(b548,1),(b590,2),(b150,1),(b395,1),(b108,1),(b557,1),(b178,1),(b410,1),(b302,1),(b46,1),(b127,1),(b246,1),(b289,1),(b872,1),(b54,1),(b834,1),(b249,1),(b308,1),(b1051,1),(b402,1),(b1003,1),(b1037,1),(b56,1),(b745,1),(b610,1),(b658,1),(b1419,1),(b702,1),(b62,1),(b479,1),(b1994,1),(b703,1),(b69,1),(b2444,1),(b569,1),(b647,1),(b1223,1),(b648,1),(b2260,1),(b2099,1),(b2324,1),(b337,1),(b653,1),(b1768,1),(b1811,1),(b2347,1),(b2445,1),(b572,1),(b326,1),(b1009,1),(b1634,1),(b330,1),(b1011,1),(b88,1),(b2170,1),(b504,1),(b2446,1),(b965,1),(b2365,1),(b1929,1),(b345,1),(b1778,1),(b239,1),(b973,1),(b2447,1),(b2433,1),(b2334,1),(b126,1),(b371,1),(b376,1),(b143,1),(b2278,1),(b2452,1),(b2465,1)],9),
    ([(b0,215),(b1,55),(b2,32),(b3,27),(b4,15),(b5,22),(b6,4),(b7,14),(b8,6),(b9,1),(b10,6),(b11,3),(b12,6),(b13,2),(b14,5),(b15,5),(b17,4),(b18,1),(b19,1),(b20,3),(b21,2),(b22,1),(b23,2),(b24,2),(b25,1),(b27,1),(b28,2),(b198,1),(b165,1),(b207,1),(b78,1),(b30,3),(b166,2),(b134,1),(b32,1),(b174,1),(b190,1),(b169,1),(b358,1),(b36,1),(b171,2),(b244,1),(b277,1),(b556,1),(b298,1),(b149,1),(b394,2),(b48,1),(b1335,1),(b40,1),(b43,1),(b44,1),(b1149,1),(b209,1),(b181,1),(b189,1),(b401,1),(b1419,1),(b259,1),(b479,1),(b2466,1),(b193,1),(b1861,1),(b404,1),(b194,1),(b1157,1),(b321,1),(b2143,1),(b2168,1),(b1455,1),(b201,1),(b1952,1),(b414,1),(b202,1),(b1059,1),(b653,1),(b706,1),(b2346,1),(b1768,1),(b1811,1),(b82,1),(b2467,1),(b2468,1),(b2183,1),(b2024,1),(b2469,1),(b92,1),(b342,1),(b104,1),(b1778,1),(b441,1),(b445,1),(b2436,1),(b730,1),(b1189,1),(b254,1),(b2470,1),(b1193,1),(b2155,1),(b2179,1),(b2474,1),(b2309,1),(b1205,1),(b2477,1),(b2482,1),(b1212,1),(b2492,1)],9),
    ([(b0,198),(b1,61),(b2,24),(b3,16),(b4,5),(b5,4),(b6,7),(b7,10),(b8,5),(b9,6),(b10,7),(b11,4),(b12,2),(b13,3),(b14,2),(b17,4),(b18,1),(b19,3),(b94,1),(b20,1),(b90,2),(b22,1),(b23,2),(b24,2),(b25,2),(b26,2),(b27,1),(b28,2),(b29,2),(b165,1),(b207,1),(b30,3),(b87,1),(b166,2),(b167,2),(b32,1),(b174,1),(b33,1),(b34,1),(b169,1),(b35,1),(b79,1),(b38,1),(b298,2),(b149,1),(b394,1),(b300,1),(b697,1),(b42,1),(b410,1),(b46,1),(b246,2),(b1565,1),(b1058,1),(b183,1),(b187,1),(b1579,1),(b307,1),(b1219,1),(b53,1),(b1052,1),(b310,1),(b1419,1),(b702,1),(b65,1),(b479,1),(b770,1),(b2180,1),(b2371,1),(b71,1),(b485,1),(b487,1),(b201,1),(b773,1),(b2043,1),(b77,1),(b1101,1),(b2004,1),(b203,1),(b1811,1),(b494,1),(b2196,1),(b82,1),(b2493,1),(b2494,1),(b2495,1),(b423,1),(b2496,1),(b506,1),(b2498,1),(b2499,1),(b2501,1),(b1530,1),(b2502,1),(b2027,1),(b2028,1),(b2503,1),(b2504,1),(b2330,1),(b1245,1),(b1251,1),(b2332,1),(b1893,1),(b519,1),(b591,1),(b2505,1),(b1256,1),(b726,1),(b2506,1),(b2163,1),(b245,1),(b2508,1),(b2512,1),(b795,1),(b2513,1),(b613,1),(b2191,1),(b2516,1),(b1268,1),(b2521,1),(b2528,1)],9),
    ([(b0,188),(b1,51),(b2,17),(b3,22),(b4,17),(b5,15),(b6,13),(b7,8),(b8,7),(b9,4),(b10,5),(b11,8),(b12,1),(b13,3),(b14,4),(b15,1),(b16,1),(b17,2),(b19,2),(b94,1),(b20,4),(b90,1),(b22,1),(b23,2),(b164,1),(b28,1),(b29,2),(b74,1),(b165,1),(b96,2),(b353,1),(b166,1),(b134,2),(b174,2),(b464,1),(b168,1),(b358,1),(b37,1),(b297,1),(b72,1),(b298,1),(b394,1),(b150,1),(b300,2),(b472,1),(b40,1),(b144,1),(b396,1),(b397,1),(b112,1),(b180,1),(b289,1),(b101,1),(b635,1),(b308,1),(b864,1),(b765,1),(b52,1),(b562,1),(b767,1),(b1430,1),(b658,1),(b2020,1),(b496,1),(b2194,1),(b832,1),(b2529,1),(b702,1),(b1270,1),(b2156,1),(b479,1),(b1863,1),(b898,1),(b2530,1),(b484,1),(b318,1),(b320,1),(b649,1),(b201,1),(b859,1),(b77,1),(b1598,1),(b1101,1),(b203,1),(b2531,1),(b82,1),(b2532,1),(b2533,1),(b571,1),(b326,1),(b84,1),(b842,1),(b498,1),(b1064,1),(b2348,1),(b1434,1),(b503,1),(b2534,1),(b1279,1),(b2535,1),(b2536,1),(b2537,1),(b918,1),(b1929,1),(b2538,1),(b851,1),(b1440,1),(b2167,1),(b920,1),(b2539,1),(b526,1),(b1181,1),(b694,1),(b1607,1),(b2541,1),(b2543,1),(b539,1),(b2208,1),(b737,1),(b2546,1),(b1296,1),(b2551,1),(b763,1)],9),
    ([(b0,225),(b1,81),(b2,37),(b3,26),(b4,13),(b5,11),(b6,6),(b7,13),(b8,6),(b9,1),(b10,7),(b11,6),(b12,2),(b13,2),(b14,6),(b15,4),(b17,1),(b18,5),(b19,3),(b94,3),(b20,2),(b21,1),(b22,2),(b24,1),(b164,1),(b25,3),(b26,2),(b27,4),(b28,2),(b29,1),(b198,1),(b207,1),(b96,1),(b353,1),(b78,2),(b31,1),(b166,2),(b134,1),(b168,1),(b169,1),(b244,1),(b555,2),(b79,1),(b225,1),(b277,1),(b556,1),(b173,1),(b394,1),(b175,1),(b590,1),(b150,1),(b41,1),(b144,1),(b248,1),(b45,1),(b180,1),(b2039,1),(b1316,1),(b1095,1),(b687,1),(b560,1),(b563,1),(b2194,1),(b565,1),(b157,1),(b2552,1),(b568,1),(b68,1),(b536,1),(b569,1),(b318,1),(b320,1),(b1519,1),(b201,1),(b1952,1),(b570,1),(b706,1),(b838,1),(b775,1),(b903,1),(b2553,1),(b418,1),(b1580,1),(b2554,1),(b2555,1),(b1525,1),(b1526,1),(b504,1),(b2556,1),(b1530,1),(b714,1),(b511,1),(b1490,1),(b1534,1),(b583,1),(b517,1),(b1241,1),(b1539,1),(b107,1),(b2557,1),(b1013,1),(b1441,1),(b2560,1),(b1643,1),(b730,1),(b1334,1),(b607,1),(b2561,1),(b798,1),(b619,1),(b2563,1),(b813,1),(b819,1),(b1564,1)],9),
    ([(b0,226),(b1,65),(b2,25),(b3,13),(b4,9),(b5,9),(b6,8),(b7,6),(b8,6),(b9,4),(b10,3),(b11,6),(b12,7),(b13,7),(b14,3),(b17,1),(b18,1),(b19,1),(b94,1),(b20,1),(b90,6),(b21,2),(b25,3),(b26,1),(b27,2),(b28,2),(b207,1),(b96,1),(b30,1),(b31,1),(b87,1),(b64,1),(b287,1),(b32,1),(b34,1),(b36,2),(b555,1),(b298,2),(b632,1),(b39,1),(b590,1),(b354,1),(b557,1),(b697,1),(b42,1),(b764,1),(b178,1),(b686,1),(b633,1),(b46,1),(b112,1),(b289,1),(b803,1),(b101,1),(b634,1),(b635,2),(b185,1),(b401,1),(b52,1),(b1269,1),(b1478,1),(b830,1),(b639,1),(b610,1),(b658,1),(b640,1),(b264,1),(b60,1),(b1479,1),(b1319,1),(b265,1),(b197,1),(b738,1),(b1374,1),(b647,1),(b2564,1),(b836,1),(b859,1),(b773,1),(b77,1),(b493,1),(b203,1),(b1731,1),(b839,1),(b1569,1),(b1324,1),(b572,1),(b1486,1),(b2565,1),(b2566,1),(b2567,1),(b1010,1),(b1326,1),(b1327,1),(b779,1),(b331,1),(b1734,1),(b780,1),(b1531,1),(b2568,1),(b511,1),(b1012,1),(b670,1),(b1332,1),(b784,1),(b671,1),(b1740,1),(b1893,1),(b1686,1),(b1013,1),(b445,1),(b858,1),(b680,1),(b2569,1),(b2572,1),(b1336,1),(b689,1),(b868,1),(b799,1),(b2575,1),(b874,1),(b2577,1),(b1345,1),(b1352,1),(b1595,1)],9),
    ([(b0,243),(b1,54),(b2,34),(b3,19),(b4,14),(b5,13),(b6,12),(b7,11),(b8,4),(b9,8),(b10,6),(b11,6),(b12,3),(b13,2),(b15,4),(b16,1),(b17,2),(b18,1),(b19,2),(b20,5),(b22,3),(b24,2),(b164,1),(b26,1),(b27,1),(b29,2),(b198,1),(b224,1),(b30,1),(b87,1),(b166,1),(b32,2),(b168,3),(b169,1),(b140,1),(b36,1),(b37,2),(b79,1),(b471,1),(b277,1),(b556,1),(b172,1),(b173,1),(b149,1),(b632,1),(b495,1),(b211,1),(b590,1),(b557,1),(b285,1),(b558,1),(b601,1),(b764,1),(b177,1),(b258,1),(b44,2),(b246,1),(b803,1),(b49,1),(b699,1),(b891,1),(b1052,1),(b57,1),(b895,1),(b1365,1),(b313,1),(b2578,1),(b642,1),(b703,1),(b897,1),(b770,1),(b196,1),(b69,1),(b835,1),(b1371,1),(b487,1),(b1725,1),(b320,1),(b75,1),(b321,1),(b2267,1),(b413,1),(b837,1),(b1100,1),(b2579,1),(b493,1),(b653,1),(b2580,1),(b1376,1),(b203,1),(b494,1),(b906,1),(b84,1),(b212,1),(b2581,1),(b1064,1),(b1377,1),(b779,1),(b1769,1),(b2582,1),(b914,1),(b712,1),(b847,1),(b583,1),(b1929,1),(b104,1),(b2584,1),(b1893,1),(b2585,1),(b721,1),(b445,1),(b242,1),(b930,1),(b1389,1),(b932,1),(b2587,1),(b1398,1),(b1299,1),(b1626,1),(b1314,1)],9),
    ([(b0,213),(b1,82),(b2,37),(b3,21),(b4,13),(b5,13),(b6,6),(b7,6),(b8,6),(b9,6),(b10,5),(b11,4),(b12,2),(b13,2),(b14,2),(b16,2),(b17,1),(b18,2),(b19,2),(b94,1),(b90,1),(b21,1),(b22,3),(b24,2),(b164,1),(b26,1),(b27,1),(b28,1),(b29,1),(b96,1),(b353,1),(b224,1),(b30,2),(b31,3),(b167,1),(b134,1),(b32,2),(b168,3),(b169,1),(b35,2),(b140,1),(b244,1),(b79,1),(b392,1),(b297,1),(b38,1),(b393,1),(b39,1),(b211,1),(b150,1),(b42,2),(b177,1),(b446,1),(b44,1),(b181,1),(b182,1),(b187,1),(b306,1),(b473,1),(b1763,1),(b1095,1),(b1417,1),(b1754,1),(b52,1),(b562,1),(b1154,1),(b58,1),(b642,1),(b63,1),(b479,1),(b192,1),(b897,1),(b1922,1),(b1923,1),(b568,1),(b197,1),(b2035,1),(b407,1),(b954,1),(b955,1),(b2588,1),(b647,1),(b320,1),(b956,1),(b1952,1),(b837,1),(b1322,1),(b654,1),(b2088,1),(b494,1),(b656,1),(b958,1),(b1633,1),(b1429,1),(b2091,1),(b85,1),(b334,1),(b781,1),(b227,1),(b1929,1),(b2589,1),(b968,1),(b2185,1),(b672,1),(b2591,1),(b445,1),(b1935,1),(b677,1),(b245,1),(b368,1),(b1456,1),(b1340,1),(b1342,1),(b2189,1),(b2190,1),(b1656,1),(b1621,1),(b2192,1),(b2193,1),(b1369,1)],9),
    ([(b0,257),(b1,71),(b2,27),(b3,29),(b4,12),(b6,5),(b7,9),(b8,8),(b9,6),(b10,2),(b11,3),(b12,4),(b13,1),(b14,3),(b15,2),(b17,2),(b18,1),(b19,3),(b94,1),(b20,1),(b90,1),(b21,2),(b22,1),(b164,1),(b25,2),(b26,1),(b27,1),(b28,1),(b29,1),(b198,1),(b207,1),(b353,2),(b224,1),(b30,1),(b31,2),(b166,2),(b134,1),(b32,1),(b34,1),(b358,1),(b36,1),(b244,1),(b79,1),(b471,1),(b297,1),(b38,1),(b277,2),(b72,1),(b301,1),(b173,1),(b149,2),(b175,1),(b39,1),(b300,1),(b395,1),(b40,1),(b42,1),(b366,1),(b558,1),(b764,1),(b381,1),(b686,1),(b181,1),(b184,1),(b398,1),(b185,1),(b308,1),(b1002,1),(b52,1),(b270,1),(b640,1),(b476,1),(b313,1),(b2194,1),(b566,1),(b479,1),(b703,1),(b1679,1),(b898,1),(b568,1),(b738,1),(b2588,1),(b73,1),(b317,1),(b1482,1),(b76,1),(b1952,1),(b2592,1),(b494,1),(b1731,1),(b958,1),(b326,1),(b2197,1),(b1010,1),(b779,1),(b1734,1),(b2594,1),(b229,1),(b1380,1),(b719,1),(b1012,1),(b1740,1),(b672,1),(b1893,1),(b237,1),(b1013,1),(b1181,1),(b723,1),(b1386,1),(b2597,1),(b2200,1),(b2202,1),(b2204,1),(b1392,1),(b1706,1),(b1652,1),(b2602,1),(b2609,1),(b1415,1),(b2610,1)],9)]
    861 194589171068196589229198203285265141455493562265559498034385939193431950947074136424961449342503241106579041564866867006575960022148342028799990306255347285820492352841267176177473195734878273889694013722983503201879773445293938240631236045439499050439011688662139438778161178398873096321750440186694100514035560793390981314920866162808756087148033853259336135805454175397658657645321303324212086609171187793364673051890739632592497732279453160597626459378895437003454377616702319533174456077503620472476755268787704953991923348701711961121154694464881064465796744423757501592000523473437757858427991883761334731100292202199463391562870290262031404560210664749242238268218500878362517683828170161389546434267099890188288000000000000000000000000000000000000000 871 804827153992795836610607718299292633087643971754556468546621797106474140316325850995001602941629140525781198633728285723883591197143356721160715306106953033845104504425744475960191494590655125931590448088497501121617091570675367293752347559884590865284408345700426886565272896259408056971423359748898537269162142284924799273443453192239891665645535382679714065990430666244286528330346441378258821193167809774170057486145186375160188458028239743204401257449151001814273116901442212084390684988859669455724517581362827481166628145092075035406624988780055742650824032241156341442608044298392650750861932124645094250171669419846486345735126945133814496796674198729031583496305449497516797047022252440249002220741935161282270203831155501784104960000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass871 : Run 871 804827153992795836610607718299292633087643971754556468546621797106474140316325850995001602941629140525781198633728285723883591197143356721160715306106953033845104504425744475960191494590655125931590448088497501121617091570675367293752347559884590865284408345700426886565272896259408056971423359748898537269162142284924799273443453192239891665645535382679714065990430666244286528330346441378258821193167809774170057486145186375160188458028239743204401257449151001814273116901442212084390684988859669455724517581362827481166628145092075035406624988780055742650824032241156341442608044298392650750861932124645094250171669419846486345735126945133814496796674198729031583496305449497516797047022252440249002220741935161282270203831155501784104960000000000000000000000000000 881 4260445103278900222186389943633381888478381143822484132203608617082940198637932137310700247031393663398969954088785613304813059988395485577951538433901891183498182820989056290572368957381702847593400847458785912328876699276448565761102243674191520382324248901195364372586622796570072504681603697991622232676474306232206780301768970960449502586750259641513118558319244133298180501643218033241102450636829557401058998830468132024155267141006016260289457710943102526007780031606039191239254882964757101426531892026982909574707863711069533375660054245329730174239468967394400172473475716910480294948655965437992499313707496668492386760523399767481364630968092218838970565002544749096657156105456427707738869726914619080899890828573415398507101610076436588134400000000000000000000000 :=
  sound [
    ([(b0,323),(b1,79),(b2,28),(b3,25),(b4,13),(b5,15),(b6,8),(b7,9),(b8,7),(b9,3),(b10,2),(b11,4),(b12,1),(b13,3),(b14,2),(b15,3),(b16,1),(b17,3),(b18,2),(b19,2),(b94,2),(b20,4),(b90,3),(b21,1),(b22,1),(b23,2),(b24,1),(b25,1),(b26,1),(b27,1),(b29,2),(b198,1),(b165,1),(b207,1),(b30,2),(b31,1),(b134,1),(b32,1),(b168,1),(b35,1),(b140,1),(b36,1),(b37,1),(b244,3),(b392,1),(b298,1),(b173,2),(b299,1),(b548,1),(b472,1),(b354,1),(b396,1),(b178,1),(b1049,1),(b246,1),(b385,1),(b183,1),(b398,1),(b699,1),(b399,1),(b1219,1),(b848,1),(b505,1),(b1004,1),(b1052,1),(b745,1),(b2611,1),(b658,1),(b640,1),(b58,1),(b2210,1),(b1723,1),(b314,1),(b487,1),(b982,1),(b2211,1),(b1808,1),(b837,1),(b77,1),(b493,1),(b656,1),(b708,1),(b1431,1),(b2212,1),(b1432,1),(b1769,1),(b95,1),(b1736,1),(b966,1),(b2613,1),(b1241,1),(b1929,1),(b719,1),(b1816,1),(b786,1),(b114,1),(b349,1),(b2615,1),(b2216,1),(b1446,1),(b1181,1),(b1690,1),(b1448,1),(b678,1),(b1453,1),(b2616,1),(b247,1),(b1750,1),(b1758,1),(b1466,1),(b2618,1),(b2357,1),(b2622,1),(b2628,1),(b2630,1)],9),
    ([(b0,228),(b1,69),(b2,38),(b3,24),(b4,21),(b5,8),(b6,7),(b7,8),(b8,4),(b9,3),(b10,4),(b11,5),(b12,5),(b13,1),(b14,2),(b15,5),(b16,3),(b17,3),(b18,3),(b94,2),(b20,2),(b90,2),(b22,1),(b24,1),(b164,1),(b25,2),(b28,1),(b198,1),(b74,1),(b165,2),(b96,1),(b87,1),(b64,1),(b174,1),(b34,1),(b35,2),(b358,1),(b36,1),(b244,2),(b277,1),(b393,1),(b301,1),(b119,1),(b179,1),(b135,1),(b175,1),(b300,1),(b1335,1),(b354,1),(b986,1),(b363,1),(b396,1),(b829,1),(b246,1),(b186,1),(b305,1),(b188,1),(b699,1),(b2233,1),(b1148,1),(b1477,1),(b53,1),(b402,1),(b636,1),(b562,1),(b745,1),(b476,1),(b566,1),(b898,1),(b568,1),(b705,1),(b201,1),(b1952,1),(b774,1),(b706,1),(b654,1),(b1484,1),(b1730,1),(b707,1),(b206,1),(b841,1),(b1010,1),(b2235,1),(b2631,1),(b1770,1),(b2495,1),(b2632,1),(b504,1),(b426,1),(b2499,1),(b1530,1),(b2502,1),(b2633,1),(b1241,1),(b104,1),(b1012,1),(b1777,1),(b1492,1),(b2635,1),(b2636,1),(b2639,1),(b1495,1),(b1441,1),(b1014,1),(b2642,1),(b2644,1),(b2647,1),(b2649,1),(b361,1),(b2651,1),(b1783,1),(b730,1),(b2654,1),(b362,1),(b2658,1),(b2370,1),(b1502,1),(b376,1),(b1020,1),(b879,1),(b2661,1),(b2663,1)],9),
    ([(b0,199),(b1,65),(b2,32),(b3,32),(b4,14),(b5,8),(b6,6),(b7,9),(b8,8),(b9,2),(b10,4),(b11,4),(b12,2),(b13,5),(b14,2),(b15,2),(b17,5),(b18,1),(b19,2),(b20,1),(b21,2),(b22,2),(b24,2),(b25,1),(b26,1),(b27,2),(b29,1),(b198,1),(b353,1),(b30,1),(b87,1),(b64,1),(b166,3),(b167,1),(b287,1),(b32,1),(b36,1),(b297,1),(b277,1),(b298,1),(b119,1),(b299,1),(b495,1),(b150,1),(b300,2),(b1335,1),(b395,1),(b472,1),(b108,1),(b285,1),(b43,1),(b381,1),(b686,1),(b1049,1),(b633,1),(b46,1),(b1565,1),(b183,2),(b187,1),(b520,1),(b399,1),(b1452,1),(b401,1),(b52,1),(b1051,1),(b53,1),(b617,1),(b402,1),(b1478,1),(b55,1),(b1052,1),(b2101,1),(b475,1),(b640,1),(b311,1),(b58,1),(b923,1),(b1180,1),(b1479,1),(b2655,1),(b194,1),(b1806,1),(b377,1),(b704,1),(b70,1),(b1518,1),(b1807,1),(b2664,1),(b771,1),(b902,1),(b859,1),(b773,1),(b2665,1),(b2666,1),(b1768,1),(b80,1),(b1521,1),(b2532,1),(b418,1),(b842,1),(b497,1),(b2024,1),(b2667,1),(b2590,1),(b92,1),(b2534,1),(b2535,1),(b1529,1),(b2373,1),(b227,1),(b1533,1),(b2668,1),(b2669,1),(b429,1),(b2670,1),(b917,1),(b2671,1),(b1891,1),(b1778,1),(b1820,1),(b1069,1),(b2672,1),(b1077,1),(b242,1),(b1214,1),(b1217,1),(b2675,1),(b1203,1),(b807,1),(b2678,1),(b2686,1)],9),
    ([(b0,209),(b1,69),(b2,39),(b3,20),(b4,20),(b5,12),(b6,7),(b7,15),(b8,8),(b9,6),(b10,4),(b11,4),(b12,6),(b13,1),(b14,2),(b15,2),(b16,3),(b17,4),(b18,4),(b19,2),(b20,2),(b21,1),(b22,2),(b23,1),(b24,1),(b164,1),(b26,1),(b27,1),(b28,2),(b198,1),(b74,1),(b165,2),(b207,2),(b96,1),(b31,1),(b64,1),(b166,2),(b167,2),(b190,1),(b33,1),(b464,1),(b328,1),(b72,1),(b298,1),(b173,1),(b632,1),(b175,1),(b590,1),(b150,1),(b40,2),(b41,1),(b42,1),(b558,2),(b248,1),(b258,1),(b240,1),(b246,1),(b803,1),(b551,1),(b184,1),(b2039,1),(b699,1),(b834,1),(b1148,1),(b61,1),(b52,1),(b1096,1),(b53,1),(b56,1),(b745,1),(b310,1),(b701,1),(b1419,1),(b886,1),(b59,1),(b264,1),(b60,1),(b642,1),(b63,1),(b479,1),(b2687,1),(b897,1),(b480,1),(b643,1),(b898,1),(b1221,1),(b568,1),(b69,1),(b1373,1),(b317,1),(b487,1),(b409,1),(b1519,1),(b80,1),(b1811,1),(b1060,1),(b906,1),(b85,1),(b2555,1),(b500,1),(b1867,1),(b1928,1),(b914,1),(b97,1),(b2688,1),(b229,1),(b2689,1),(b2690,1),(b509,1),(b511,1),(b1381,1),(b2691,1),(b1891,1),(b2692,1),(b110,1),(b349,1),(b1110,1),(b591,1),(b2693,1),(b1013,1),(b677,1),(b1262,1),(b2695,1),(b932,1),(b2697,1),(b2699,1),(b613,1),(b2702,1),(b2709,1)],9),
    ([(b0,221),(b1,66),(b2,41),(b3,26),(b4,19),(b5,9),(b6,5),(b7,10),(b8,4),(b9,3),(b10,5),(b11,3),(b12,6),(b13,4),(b14,2),(b15,2),(b16,1),(b17,4),(b18,3),(b19,5),(b94,1),(b20,2),(b90,2),(b21,4),(b23,1),(b164,2),(b27,1),(b28,2),(b198,1),(b165,1),(b207,1),(b96,1),(b353,1),(b224,1),(b30,1),(b167,1),(b287,1),(b32,2),(b174,1),(b33,2),(b168,1),(b169,1),(b170,1),(b35,2),(b140,1),(b36,1),(b171,2),(b37,1),(b244,1),(b555,1),(b471,1),(b298,1),(b173,1),(b394,1),(b299,1),(b176,1),(b211,1),(b590,1),(b300,1),(b1335,1),(b557,1),(b697,1),(b686,1),(b127,1),(b112,1),(b54,1),(b183,2),(b620,1),(b52,1),(b1051,1),(b562,1),(b419,1),(b2372,1),(b640,1),(b496,1),(b60,1),(b2070,1),(b679,1),(b192,1),(b480,1),(b898,1),(b770,1),(b568,1),(b69,1),(b954,1),(b648,1),(b2710,1),(b956,1),(b649,1),(b2324,1),(b411,1),(b337,1),(b2711,1),(b77,1),(b493,1),(b442,1),(b203,1),(b80,1),(b1888,1),(b82,1),(b83,1),(b907,1),(b2712,1),(b2713,1),(b1226,1),(b2565,1),(b574,1),(b1163,1),(b842,1),(b1010,1),(b1276,1),(b2714,1),(b1230,1),(b1231,1),(b1232,1),(b2715,1),(b1233,1),(b1928,1),(b426,1),(b2717,1),(b1280,1),(b2095,1),(b1240,1),(b1243,1),(b1285,1),(b968,1),(b2718,1),(b349,1),(b1181,1),(b723,1),(b726,1),(b2334,1),(b694,1),(b1214,1),(b1294,1),(b1217,1),(b2720,1)],9),
    ([(b0,225),(b1,77),(b2,32),(b3,28),(b4,12),(b5,12),(b6,8),(b7,8),(b8,2),(b9,3),(b10,3),(b11,6),(b12,9),(b13,5),(b14,3),(b15,3),(b16,1),(b17,4),(b18,1),(b19,1),(b20,1),(b90,1),(b21,2),(b22,1),(b23,1),(b24,2),(b164,1),(b25,2),(b27,3),(b28,2),(b29,2),(b198,1),(b207,1),(b353,2),(b78,1),(b30,3),(b31,1),(b166,1),(b134,2),(b190,2),(b33,2),(b168,1),(b169,1),(b36,1),(b37,2),(b244,1),(b471,2),(b297,1),(b277,1),(b72,1),(b298,1),(b119,1),(b173,1),(b394,1),(b299,2),(b39,1),(b48,1),(b354,1),(b42,1),(b397,1),(b764,1),(b381,1),(b633,1),(b209,2),(b54,1),(b634,1),(b551,1),(b699,1),(b782,1),(b1002,1),(b687,1),(b765,1),(b1639,1),(b2721,1),(b467,1),(b637,1),(b1318,1),(b639,1),(b57,1),(b640,1),(b1278,1),(b59,1),(b642,1),(b2205,1),(b481,1),(b1157,1),(b568,1),(b1373,1),(b1272,1),(b1273,1),(b2124,1),(b1975,1),(b320,1),(b2722,1),(b1100,1),(b957,1),(b2580,1),(b2346,1),(b203,1),(b2723,1),(b2347,1),(b656,1),(b82,1),(b84,1),(b497,1),(b2724,1),(b2725,1),(b503,1),(b2727,1),(b426,1),(b2067,1),(b1329,1),(b714,1),(b227,1),(b2728,1),(b1281,1),(b511,1),(b1981,1),(b1381,1),(b1283,1),(b1241,1),(b671,1),(b786,1),(b431,1),(b2730,1),(b2731,1),(b526,1),(b726,1),(b1111,1),(b2732,1),(b2733,1),(b2735,1),(b2072,1),(b2738,1),(b2080,1)],9),
    ([(b0,226),(b1,71),(b2,33),(b3,30),(b4,11),(b5,12),(b6,12),(b7,9),(b8,5),(b9,6),(b10,6),(b11,5),(b12,2),(b14,7),(b15,1),(b16,1),(b17,3),(b18,2),(b19,1),(b94,2),(b20,4),(b90,3),(b22,1),(b164,1),(b25,1),(b27,3),(b28,2),(b198,1),(b74,2),(b207,2),(b78,1),(b224,2),(b31,1),(b166,2),(b167,1),(b287,1),(b34,1),(b35,1),(b36,1),(b171,1),(b37,1),(b555,1),(b471,1),(b38,1),(b277,1),(b119,1),(b299,1),(b150,1),(b472,1),(b557,1),(b697,1),(b42,1),(b144,1),(b396,1),(b45,1),(b127,1),(b829,1),(b2086,1),(b941,1),(b183,1),(b699,1),(b263,1),(b765,1),(b400,1),(b1678,1),(b816,1),(b1154,1),(b563,1),(b640,1),(b477,1),(b2209,1),(b1319,1),(b479,1),(b703,1),(b1839,1),(b1922,1),(b193,1),(b483,1),(b1447,1),(b486,1),(b317,1),(b487,1),(b320,1),(b1455,1),(b490,1),(b654,1),(b1323,1),(b1375,1),(b1101,1),(b903,1),(b203,1),(b2739,1),(b2347,1),(b82,1),(b1324,1),(b83,1),(b708,1),(b418,1),(b2740,1),(b497,1),(b1326,1),(b2741,1),(b1327,1),(b2093,1),(b2094,1),(b1280,1),(b1331,1),(b511,1),(b966,1),(b516,1),(b2742,1),(b517,1),(b2096,1),(b2744,1),(b2746,1),(b104,1),(b2747,1),(b1285,1),(b1332,1),(b591,1),(b445,1),(b974,1),(b1336,1),(b2104,1),(b247,1),(b613,1),(b2750,1),(b980,1),(b1345,1),(b1352,1)],9),
    ([(b0,228),(b1,73),(b2,35),(b3,27),(b4,14),(b5,12),(b6,7),(b7,14),(b8,6),(b9,3),(b10,7),(b11,6),(b12,1),(b13,3),(b14,4),(b15,5),(b16,2),(b17,4),(b18,3),(b94,1),(b20,3),(b90,1),(b22,3),(b24,2),(b25,1),(b26,1),(b28,2),(b165,2),(b207,2),(b353,1),(b30,1),(b87,1),(b166,1),(b167,1),(b134,2),(b287,1),(b34,1),(b439,1),(b328,1),(b37,2),(b555,1),(b79,1),(b38,1),(b277,1),(b298,1),(b394,1),(b495,1),(b590,1),(b300,1),(b557,1),(b285,1),(b178,1),(b302,1),(b246,2),(b54,1),(b304,1),(b187,1),(b699,1),(b307,1),(b400,1),(b52,1),(b53,1),(b402,1),(b562,1),(b270,1),(b745,1),(b264,1),(b1420,1),(b1156,1),(b2371,1),(b1371,1),(b1372,1),(b1723,1),(b1424,1),(b318,1),(b648,1),(b320,1),(b649,1),(b1455,1),(b77,1),(b774,1),(b1376,1),(b203,1),(b494,1),(b2751,1),(b2126,1),(b1630,1),(b2046,1),(b1009,1),(b1377,1),(b1011,1),(b2752,1),(b2131,1),(b334,1),(b1280,1),(b2753,1),(b511,1),(b1736,1),(b2132,1),(b1285,1),(b1441,1),(b1444,1),(b1181,1),(b1389,1),(b1450,1),(b245,1),(b694,1),(b362,1),(b368,1),(b1758,1),(b2754,1),(b1398,1),(b1299,1),(b1664,1),(b1314,1)],9),
    ([(b0,209),(b1,59),(b2,32),(b3,24),(b4,13),(b5,10),(b6,9),(b7,9),(b8,3),(b9,5),(b10,6),(b11,6),(b12,2),(b13,4),(b14,1),(b15,5),(b17,2),(b19,2),(b94,1),(b21,1),(b22,1),(b23,2),(b24,1),(b164,1),(b26,1),(b27,2),(b28,1),(b29,2),(b165,1),(b353,1),(b167,1),(b134,2),(b439,1),(b297,1),(b277,1),(b298,2),(b119,1),(b173,1),(b179,1),(b299,1),(b135,1),(b548,1),(b1335,1),(b395,1),(b363,1),(b40,2),(b557,1),(b397,1),(b446,1),(b209,1),(b45,1),(b951,1),(b246,2),(b1565,1),(b181,1),(b49,1),(b183,1),(b635,2),(b908,1),(b308,1),(b687,1),(b1079,1),(b1417,1),(b1478,1),(b702,1),(b642,1),(b1479,1),(b566,1),(b479,1),(b1680,1),(b770,1),(b2371,1),(b68,1),(b407,1),(b2755,1),(b648,1),(b320,1),(b2064,1),(b1059,1),(b1322,1),(b654,1),(b838,1),(b903,1),(b1485,1),(b203,1),(b91,1),(b82,1),(b326,1),(b1429,1),(b842,1),(b1770,1),(b1815,1),(b2756,1),(b1280,1),(b714,1),(b429,1),(b1241,1),(b918,1),(b2671,1),(b1777,1),(b1285,1),(b2504,1),(b1893,1),(b116,1),(b1494,1),(b2757,1),(b1823,1),(b2672,1),(b445,1),(b1825,1),(b677,1),(b795,1),(b1836,1),(b1699,1),(b1456,1),(b1340,1),(b1342,1),(b2678,1),(b2686,1),(b1369,1)],9),
    ([(b0,208),(b1,88),(b2,31),(b3,18),(b4,17),(b5,10),(b6,7),(b7,14),(b8,10),(b9,4),(b10,4),(b11,5),(b13,3),(b14,5),(b15,2),(b16,1),(b17,2),(b18,2),(b19,5),(b94,2),(b20,1),(b90,2),(b21,1),(b22,1),(b23,1),(b24,2),(b27,3),(b165,2),(b207,2),(b78,1),(b224,1),(b30,1),(b166,2),(b167,2),(b134,2),(b168,1),(b169,3),(b35,1),(b358,1),(b171,1),(b244,2),(b555,1),(b79,1),(b277,2),(b556,1),(b298,1),(b301,1),(b300,1),(b285,1),(b238,1),(b44,1),(b209,1),(b47,1),(b246,1),(b1565,1),(b803,1),(b185,1),(b186,1),(b52,1),(b1096,1),(b745,1),(b610,1),(b475,1),(b886,1),(b58,1),(b832,1),(b157,1),(b1516,1),(b194,1),(b568,1),(b69,2),(b1482,1),(b1807,1),(b320,1),(b411,1),(b201,1),(b903,1),(b494,1),(b415,1),(b2531,1),(b1226,1),(b208,1),(b1865,1),(b909,1),(b1010,1),(b1866,1),(b1064,1),(b1230,1),(b423,1),(b2759,1),(b1231,1),(b1232,1),(b1528,1),(b1233,1),(b509,1),(b1380,1),(b1870,1),(b1240,1),(b918,1),(b1929,1),(b1243,1),(b1012,1),(b851,1),(b431,1),(b1739,1),(b591,1),(b445,1),(b241,1),(b723,1),(b1386,1),(b245,1),(b2695,1),(b1392,1),(b613,1),(b1203,1),(b2702,1),(b2709,1),(b1415,1)],9)]
    871 804827153992795836610607718299292633087643971754556468546621797106474140316325850995001602941629140525781198633728285723883591197143356721160715306106953033845104504425744475960191494590655125931590448088497501121617091570675367293752347559884590865284408345700426886565272896259408056971423359748898537269162142284924799273443453192239891665645535382679714065990430666244286528330346441378258821193167809774170057486145186375160188458028239743204401257449151001814273116901442212084390684988859669455724517581362827481166628145092075035406624988780055742650824032241156341442608044298392650750861932124645094250171669419846486345735126945133814496796674198729031583496305449497516797047022252440249002220741935161282270203831155501784104960000000000000000000000000000 881 4260445103278900222186389943633381888478381143822484132203608617082940198637932137310700247031393663398969954088785613304813059988395485577951538433901891183498182820989056290572368957381702847593400847458785912328876699276448565761102243674191520382324248901195364372586622796570072504681603697991622232676474306232206780301768970960449502586750259641513118558319244133298180501643218033241102450636829557401058998830468132024155267141006016260289457710943102526007780031606039191239254882964757101426531892026982909574707863711069533375660054245329730174239468967394400172473475716910480294948655965437992499313707496668492386760523399767481364630968092218838970565002544749096657156105456427707738869726914619080899890828573415398507101610076436588134400000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass881 : Run 881 4260445103278900222186389943633381888478381143822484132203608617082940198637932137310700247031393663398969954088785613304813059988395485577951538433901891183498182820989056290572368957381702847593400847458785912328876699276448565761102243674191520382324248901195364372586622796570072504681603697991622232676474306232206780301768970960449502586750259641513118558319244133298180501643218033241102450636829557401058998830468132024155267141006016260289457710943102526007780031606039191239254882964757101426531892026982909574707863711069533375660054245329730174239468967394400172473475716910480294948655965437992499313707496668492386760523399767481364630968092218838970565002544749096657156105456427707738869726914619080899890828573415398507101610076436588134400000000000000000000000 891 22054356844686784196842612961028788442562009443801058537777727398318244999864585456177349452148592126022094717819382852657810660992502336223970041953910661640496868242570795784406861940825579282523651769178066640763904014075991250160128112778284497238027324279886626128181133642639564831858518537513145488731224295391204295423572794167727233476191479720859900154040140385419553822728025741599340950360959428964699228071151594158907873232433281306164300538695877389646289041121929354169036592667436934424054640451449504985024195914680197102420861429334484163221947326066648016402820368775912961812382715559641714366053797248222964718015398519149376199883931450418933795370801186423344749939306504046145179903379783252652672116153557475318153260362761559527787593728000000000000000000000000 :=
  sound [
    ([(b0,204),(b1,69),(b2,23),(b3,19),(b4,14),(b5,6),(b6,4),(b7,6),(b8,8),(b9,5),(b10,6),(b11,4),(b12,4),(b13,3),(b14,2),(b15,2),(b17,4),(b18,3),(b19,1),(b94,1),(b90,1),(b21,3),(b22,2),(b24,2),(b25,1),(b27,2),(b28,1),(b29,1),(b198,2),(b74,1),(b165,1),(b207,2),(b353,2),(b224,1),(b30,3),(b64,1),(b167,1),(b134,1),(b140,1),(b171,2),(b79,1),(b297,1),(b298,2),(b301,2),(b173,1),(b175,1),(b211,1),(b1335,1),(b43,1),(b248,1),(b1049,1),(b47,1),(b127,2),(b246,1),(b872,1),(b183,1),(b620,1),(b782,1),(b308,1),(b1095,1),(b765,1),(b400,1),(b1639,1),(b53,1),(b665,1),(b1052,2),(b310,1),(b894,1),(b640,1),(b476,1),(b62,1),(b157,1),(b2070,1),(b479,1),(b679,1),(b481,1),(b568,1),(b704,1),(b1272,1),(b1273,1),(b648,1),(b649,1),(b1952,1),(b491,1),(b77,1),(b903,1),(b80,1),(b494,1),(b415,1),(b2713,1),(b326,1),(b1431,1),(b1325,1),(b1432,1),(b842,1),(b498,1),(b1281,1),(b339,1),(b230,1),(b516,1),(b1490,1),(b583,1),(b1283,1),(b107,1),(b1779,1),(b2504,1),(b786,1),(b2718,1),(b522,1),(b1446,1),(b1448,1),(b1453,1),(b1262,1),(b694,1),(b1466,1),(b1649,1),(b2076,1),(b261,1),(b268,1),(b2762,1),(b2720,1),(b2768,1),(b284,1)],9),
    ([(b0,231),(b1,71),(b2,36),(b3,19),(b4,14),(b5,10),(b6,7),(b7,7),(b8,4),(b9,4),(b10,7),(b11,5),(b12,2),(b13,4),(b14,3),(b15,2),(b16,1),(b17,4),(b18,2),(b19,3),(b20,1),(b21,1),(b22,1),(b23,2),(b164,1),(b25,2),(b26,1),(b28,1),(b207,1),(b96,1),(b30,3),(b31,1),(b87,1),(b64,1),(b134,2),(b174,1),(b33,1),(b439,1),(b169,1),(b35,1),(b171,1),(b556,1),(b298,2),(b299,1),(b175,1),(b211,1),(b300,2),(b354,1),(b40,1),(b396,1),(b764,1),(b178,2),(b209,2),(b45,1),(b829,1),(b289,2),(b303,1),(b183,1),(b185,1),(b305,1),(b699,1),(b399,1),(b687,1),(b1477,1),(b848,1),(b467,1),(b640,1),(b701,1),(b58,1),(b60,1),(b642,1),(b479,1),(b1922,1),(b898,1),(b69,1),(b647,1),(b409,1),(b648,1),(b570,1),(b323,1),(b2087,1),(b1274,1),(b1323,1),(b1101,1),(b1484,1),(b2531,1),(b82,1),(b324,1),(b708,1),(b1812,1),(b2090,1),(b1276,1),(b1064,1),(b779,1),(b2725,1),(b331,1),(b423,1),(b2727,1),(b714,1),(b1531,1),(b1239,1),(b1331,1),(b966,1),(b585,1),(b1492,1),(b2098,1),(b672,1),(b349,1),(b2769,1),(b1495,1),(b2100,1),(b677,1),(b1692,1),(b245,1),(b365,1),(b1214,1),(b1502,1),(b379,1),(b2108,1),(b387,1),(b2735,1),(b1217,1),(b2776,1),(b2121,1)],9),
    ([(b0,209),(b1,72),(b2,33),(b3,24),(b4,16),(b5,12),(b6,8),(b7,7),(b8,1),(b9,1),(b10,2),(b11,2),(b12,3),(b13,4),(b14,5),(b16,3),(b18,4),(b94,1),(b20,1),(b90,2),(b21,1),(b22,1),(b24,1),(b164,1),(b25,1),(b27,1),(b28,2),(b198,1),(b74,2),(b207,1),(b96,1),(b224,1),(b30,1),(b31,2),(b166,1),(b134,1),(b287,1),(b174,1),(b190,1),(b34,1),(b439,1),(b169,1),(b170,1),(b35,1),(b140,1),(b37,1),(b244,1),(b38,1),(b298,2),(b301,1),(b149,1),(b299,1),(b495,1),(b175,1),(b548,1),(b300,1),(b501,1),(b472,1),(b108,1),(b41,1),(b178,1),(b633,1),(b209,1),(b302,1),(b47,1),(b1315,1),(b103,1),(b635,1),(b398,1),(b699,1),(b399,1),(b308,1),(b1095,1),(b52,1),(b1269,1),(b636,1),(b270,1),(b891,1),(b1318,1),(b658,1),(b58,1),(b59,1),(b642,1),(b192,1),(b1922,1),(b480,1),(b194,1),(b2122,1),(b1372,1),(b407,1),(b1723,1),(b1373,1),(b408,1),(b318,1),(b1518,1),(b201,1),(b413,1),(b837,1),(b774,1),(b2777,1),(b2125,1),(b1101,1),(b903,1),(b415,1),(b1521,1),(b2778,1),(b82,1),(b326,1),(b2128,1),(b842,1),(b498,1),(b1064,1),(b2434,1),(b2741,1),(b424,1),(b2130,1),(b1529,1),(b426,1),(b227,1),(b1533,1),(b1736,1),(b1381,1),(b2742,1),(b583,1),(b2779,1),(b719,1),(b2747,1),(b1604,1),(b431,1),(b434,1),(b122,1),(b723,1),(b2437,1),(b677,1),(b2438,1),(b734,1),(b1758,1),(b741,1),(b2783,1),(b2141,1),(b2443,1)],9),
    ([(b0,238),(b1,78),(b2,35),(b3,31),(b4,15),(b5,14),(b6,5),(b7,13),(b8,8),(b9,7),(b10,10),(b11,2),(b12,2),(b13,4),(b14,2),(b15,2),(b16,1),(b17,3),(b18,1),(b19,3),(b20,1),(b90,1),(b21,1),(b22,2),(b24,2),(b164,1),(b26,3),(b27,1),(b28,1),(b29,1),(b198,1),(b165,1),(b207,1),(b224,2),(b30,2),(b166,1),(b167,1),(b174,1),(b35,1),(b36,3),(b244,2),(b555,2),(b297,1),(b277,1),(b393,1),(b298,1),(b119,1),(b173,1),(b179,1),(b135,1),(b175,1),(b548,1),(b590,1),(b395,1),(b354,1),(b363,1),(b396,1),(b258,2),(b686,1),(b54,1),(b49,1),(b101,1),(b50,1),(b307,1),(b834,1),(b1095,1),(b61,1),(b1051,1),(b270,1),(b767,1),(b310,1),(b475,1),(b58,1),(b1420,1),(b192,1),(b2142,1),(b643,1),(b69,2),(b2784,1),(b1056,1),(b317,1),(b647,1),(b318,1),(b2099,1),(b772,1),(b570,1),(b1099,1),(b493,1),(b203,1),(b2751,1),(b1102,1),(b83,1),(b907,1),(b1226,1),(b1634,1),(b497,1),(b1064,1),(b215,1),(b2785,1),(b1230,1),(b1770,1),(b1231,1),(b1232,1),(b1233,1),(b1280,1),(b2753,1),(b516,1),(b1240,1),(b104,1),(b1243,1),(b1777,1),(b1285,1),(b783,1),(b786,1),(b431,1),(b1444,1),(b2149,1),(b723,1),(b1450,1),(b2788,1),(b1120,1),(b2153,1),(b1203,1),(b1147,1),(b1206,1),(b2452,1)],9),
    ([(b0,238),(b1,81),(b2,37),(b3,19),(b4,11),(b5,14),(b6,11),(b7,9),(b8,13),(b9,4),(b10,6),(b11,8),(b12,3),(b13,5),(b14,3),(b15,2),(b17,4),(b18,2),(b19,1),(b20,3),(b21,2),(b23,1),(b24,1),(b164,1),(b25,2),(b26,1),(b27,1),(b198,2),(b74,1),(b207,2),(b96,2),(b353,1),(b64,1),(b166,1),(b167,1),(b134,2),(b287,1),(b168,1),(b36,1),(b171,1),(b79,1),(b471,1),(b393,1),(b298,1),(b119,1),(b149,1),(b495,1),(b175,1),(b191,1),(b548,1),(b40,1),(b557,1),(b285,1),(b397,1),(b764,1),(b45,1),(b112,1),(b829,1),(b698,1),(b1058,1),(b872,1),(b187,2),(b520,1),(b782,1),(b1095,1),(b1079,1),(b52,1),(b402,1),(b1037,1),(b2789,1),(b658,1),(b60,1),(b1155,1),(b479,1),(b2466,1),(b1221,1),(b1156,1),(b195,1),(b68,1),(b704,1),(b2444,1),(b1272,1),(b1273,1),(b485,1),(b1807,1),(b320,1),(b957,1),(b1485,1),(b2790,1),(b84,1),(b2468,1),(b2791,1),(b779,1),(b1170,1),(b223,1),(b508,1),(b2446,1),(b780,1),(b1281,1),(b510,1),(b516,1),(b1283,1),(b1175,1),(b786,1),(b431,1),(b2160,1),(b519,1),(b116,1),(b1494,1),(b349,1),(b2447,1),(b2794,1),(b2795,1),(b1186,1),(b1262,1),(b2470,1),(b547,1),(b1265,1),(b2799,1),(b2804,1),(b2465,1)],9),
    ([(b0,221),(b1,93),(b2,24),(b3,24),(b4,13),(b5,16),(b6,5),(b7,9),(b8,4),(b9,7),(b10,4),(b11,2),(b12,3),(b13,1),(b14,4),(b15,2),(b16,1),(b17,2),(b18,3),(b19,5),(b94,1),(b20,1),(b90,2),(b21,1),(b22,1),(b23,2),(b24,2),(b25,2),(b27,1),(b28,1),(b29,1),(b198,1),(b165,3),(b207,1),(b96,1),(b78,2),(b31,3),(b166,1),(b167,1),(b134,1),(b287,1),(b35,1),(b358,1),(b36,1),(b37,2),(b297,1),(b556,1),(b298,1),(b173,1),(b299,1),(b191,1),(b211,1),(b548,1),(b150,1),(b472,1),(b42,1),(b144,1),(b396,1),(b248,1),(b686,1),(b829,1),(b246,1),(b182,1),(b304,1),(b908,1),(b235,1),(b185,1),(b766,1),(b2637,1),(b1037,1),(b745,1),(b701,1),(b58,1),(b2805,1),(b702,1),(b1922,1),(b1516,1),(b195,1),(b2806,1),(b2444,1),(b738,1),(b487,1),(b648,1),(b1224,1),(b837,1),(b1323,1),(b903,1),(b1731,1),(b82,1),(b2467,1),(b84,1),(b208,1),(b2566,1),(b327,1),(b1276,1),(b2807,1),(b2170,1),(b1525,1),(b2164,1),(b1528,1),(b579,1),(b223,1),(b2446,1),(b426,1),(b1734,1),(b1331,1),(b516,1),(b2808,1),(b583,1),(b2809,1),(b784,1),(b1248,1),(b1740,1),(b1893,1),(b2447,1),(b245,1),(b2508,1),(b1292,1),(b799,1),(b2812,1),(b2577,1),(b2492,1),(b2465,1)],9),
    ([(b0,252),(b1,79),(b2,33),(b3,23),(b4,16),(b5,8),(b6,7),(b7,7),(b8,7),(b9,5),(b10,1),(b11,3),(b12,4),(b13,3),(b14,2),(b15,6),(b17,1),(b18,1),(b19,2),(b20,2),(b90,1),(b22,2),(b23,1),(b24,2),(b25,1),(b27,1),(b28,2),(b198,1),(b165,2),(b78,1),(b224,1),(b30,1),(b31,1),(b166,1),(b134,3),(b287,2),(b464,1),(b168,1),(b169,1),(b140,1),(b36,1),(b555,1),(b297,1),(b556,1),(b393,1),(b72,1),(b298,1),(b119,1),(b179,1),(b299,1),(b175,1),(b1335,1),(b472,1),(b42,1),(b558,1),(b43,1),(b209,1),(b302,1),(b127,1),(b246,1),(b235,1),(b2449,1),(b1579,1),(b308,1),(b1639,1),(b2721,1),(b562,1),(b270,1),(b745,1),(b1318,1),(b894,1),(b475,1),(b1365,1),(b58,1),(b62,1),(b2205,1),(b479,1),(b568,1),(b835,1),(b1372,1),(b647,1),(b201,1),(b2813,1),(b654,1),(b838,1),(b2814,1),(b1484,1),(b80,1),(b2723,1),(b2815,1),(b1569,1),(b2467,1),(b2816,1),(b326,1),(b1486,1),(b327,1),(b2183,1),(b497,1),(b1010,1),(b1769,1),(b2496,1),(b2817,1),(b2501,1),(b227,1),(b2728,1),(b510,1),(b847,1),(b102,1),(b1929,1),(b2538,1),(b1012,1),(b2818,1),(b2585,1),(b920,1),(b2730,1),(b2731,1),(b2820,1),(b2732,1),(b2733,1),(b2822,1),(b1026,1),(b1203,1),(b2738,1),(b2528,1),(b2492,1)],9),
    ([(b0,238),(b1,67),(b2,37),(b3,24),(b4,16),(b5,14),(b6,15),(b7,10),(b8,8),(b9,5),(b10,4),(b11,3),(b12,3),(b13,2),(b14,5),(b15,2),(b16,1),(b17,4),(b18,2),(b19,2),(b94,3),(b20,2),(b21,2),(b22,1),(b24,2),(b26,1),(b27,1),(b28,1),(b29,1),(b74,1),(b165,1),(b207,1),(b353,1),(b224,1),(b30,3),(b87,2),(b166,1),(b167,1),(b33,1),(b169,1),(b244,1),(b277,2),(b393,1),(b298,2),(b149,1),(b394,1),(b175,1),(b548,1),(b590,1),(b1335,1),(b285,1),(b43,1),(b45,1),(b127,1),(b182,1),(b49,1),(b183,1),(b185,1),(b186,1),(b187,1),(b1579,1),(b263,1),(b52,1),(b416,1),(b1052,1),(b610,1),(b640,1),(b1420,1),(b60,1),(b2156,1),(b479,1),(b192,2),(b1922,1),(b644,1),(b568,1),(b536,1),(b317,1),(b1518,1),(b1952,1),(b2823,1),(b654,1),(b203,1),(b205,1),(b2196,1),(b1062,1),(b2740,1),(b842,1),(b1066,1),(b2496,1),(b504,1),(b2824,1),(b846,1),(b2501,1),(b966,1),(b2744,1),(b2746,1),(b1891,1),(b2825,1),(b2827,1),(b1444,1),(b1014,1),(b1450,1),(b2243,1),(b1262,1),(b1896,1),(b1020,1),(b2546,1),(b2750,1),(b1206,1),(b2551,1),(b1911,1),(b1921,1),(b2528,1)],9),
    ([(b0,184),(b1,72),(b2,32),(b3,20),(b4,12),(b5,9),(b6,11),(b7,9),(b8,5),(b9,5),(b10,2),(b11,4),(b12,1),(b13,3),(b14,3),(b15,3),(b16,2),(b17,3),(b18,3),(b19,4),(b20,3),(b90,2),(b23,1),(b24,2),(b26,1),(b28,2),(b29,1),(b165,1),(b207,1),(b31,1),(b64,2),(b166,1),(b169,1),(b140,1),(b36,1),(b37,1),(b392,1),(b277,1),(b298,1),(b173,1),(b394,1),(b299,1),(b191,1),(b300,1),(b40,1),(b42,1),(b248,1),(b686,1),(b1049,2),(b45,1),(b246,1),(b698,1),(b752,1),(b699,1),(b1079,1),(b401,1),(b474,1),(b1207,1),(b1037,1),(b270,1),(b767,1),(b1860,1),(b1418,1),(b475,1),(b640,1),(b58,1),(b2156,1),(b479,1),(b643,1),(b1221,1),(b195,1),(b568,1),(b2444,1),(b738,1),(b487,1),(b320,1),(b1101,1),(b1485,1),(b80,1),(b2828,1),(b1731,1),(b82,1),(b84,1),(b1524,1),(b842,1),(b960,1),(b1276,1),(b1925,1),(b1064,1),(b2266,1),(b503,1),(b2752,1),(b1928,1),(b223,1),(b2446,1),(b2829,1),(b1734,1),(b2556,1),(b2831,1),(b1535,1),(b1740,1),(b1069,1),(b1494,1),(b349,1),(b1077,1),(b526,1),(b2447,1),(b1936,1),(b1551,1),(b1265,1),(b2546,1),(b2754,1),(b1203,1),(b1944,1),(b2563,1),(b1206,1),(b2551,1),(b1948,1),(b2465,1)],9),
    ([(b0,245),(b1,72),(b2,32),(b3,18),(b4,13),(b5,10),(b6,5),(b7,14),(b8,7),(b9,5),(b10,3),(b11,5),(b12,5),(b13,1),(b14,3),(b15,3),(b18,2),(b19,2),(b94,2),(b20,3),(b90,2),(b25,1),(b27,2),(b29,1),(b74,1),(b165,3),(b207,1),(b78,2),(b31,1),(b87,1),(b166,2),(b167,1),(b134,2),(b33,1),(b168,1),(b169,2),(b35,1),(b36,1),(b244,1),(b79,1),(b471,1),(b225,1),(b297,1),(b556,1),(b299,1),(b175,1),(b548,1),(b557,1),(b558,1),(b144,1),(b248,2),(b246,1),(b1416,1),(b183,1),(b235,1),(b699,1),(b1949,1),(b1095,1),(b402,1),(b562,1),(b831,1),(b638,1),(b745,1),(b563,1),(b1318,1),(b57,1),(b640,1),(b1733,1),(b702,1),(b566,1),(b479,1),(b1516,1),(b898,1),(b1221,1),(b770,1),(b1222,1),(b2755,1),(b318,1),(b1099,1),(b203,1),(b1102,1),(b2467,1),(b84,1),(b2567,1),(b327,1),(b1571,1),(b1769,1),(b2170,1),(b1528,1),(b2756,1),(b426,1),(b2556,1),(b1960,1),(b2757,1),(b1110,1),(b591,1),(b1581,1),(b2733,1),(b1262,1),(b1292,1),(b247,1),(b1294,1),(b1120,1),(b1964,1),(b1265,1),(b613,1),(b2575,1),(b1967,1),(b2834,1),(b2563,1),(b1147,1),(b2841,1),(b2492,1)],9)]
    881 4260445103278900222186389943633381888478381143822484132203608617082940198637932137310700247031393663398969954088785613304813059988395485577951538433901891183498182820989056290572368957381702847593400847458785912328876699276448565761102243674191520382324248901195364372586622796570072504681603697991622232676474306232206780301768970960449502586750259641513118558319244133298180501643218033241102450636829557401058998830468132024155267141006016260289457710943102526007780031606039191239254882964757101426531892026982909574707863711069533375660054245329730174239468967394400172473475716910480294948655965437992499313707496668492386760523399767481364630968092218838970565002544749096657156105456427707738869726914619080899890828573415398507101610076436588134400000000000000000000000 891 22054356844686784196842612961028788442562009443801058537777727398318244999864585456177349452148592126022094717819382852657810660992502336223970041953910661640496868242570795784406861940825579282523651769178066640763904014075991250160128112778284497238027324279886626128181133642639564831858518537513145488731224295391204295423572794167727233476191479720859900154040140385419553822728025741599340950360959428964699228071151594158907873232433281306164300538695877389646289041121929354169036592667436934424054640451449504985024195914680197102420861429334484163221947326066648016402820368775912961812382715559641714366053797248222964718015398519149376199883931450418933795370801186423344749939306504046145179903379783252652672116153557475318153260362761559527787593728000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass891 : Run 891 22054356844686784196842612961028788442562009443801058537777727398318244999864585456177349452148592126022094717819382852657810660992502336223970041953910661640496868242570795784406861940825579282523651769178066640763904014075991250160128112778284497238027324279886626128181133642639564831858518537513145488731224295391204295423572794167727233476191479720859900154040140385419553822728025741599340950360959428964699228071151594158907873232433281306164300538695877389646289041121929354169036592667436934424054640451449504985024195914680197102420861429334484163221947326066648016402820368775912961812382715559641714366053797248222964718015398519149376199883931450418933795370801186423344749939306504046145179903379783252652672116153557475318153260362761559527787593728000000000000000000000000 901 134287339438585997706273901745091683861261077249550076141615649597443588354997056200359337684336083919792011031011095465142758295920779070906400129061018581166737299047541875010134230730817561915637727505692538848944042260701550113747959766581830091997802110438695877734310533634624188548099996989282590089019085210061354655670079933777427024752084731170413936751930942040174685237728497027034893005819599440524626536249418466800165744534482541563298119998641159529975929806663966524709072094431173922177405412163289438725648655360210870740486069723751324464061030571118740727565462337887568990297355405422919970423983435577777551349807673167587857926641415107186365354589849533016046615731838253168707514733847204955219609448206935955411508690203752815414529228800000000000000000000000000000000000 :=
  sound [
    ([(b0,215),(b1,87),(b2,24),(b3,20),(b4,9),(b5,12),(b6,2),(b7,6),(b8,7),(b9,3),(b10,5),(b11,2),(b12,1),(b13,3),(b14,2),(b15,2),(b16,1),(b18,3),(b19,2),(b94,1),(b20,2),(b90,2),(b21,1),(b22,2),(b23,1),(b24,1),(b27,2),(b28,1),(b198,1),(b165,1),(b353,2),(b31,1),(b166,1),(b167,1),(b134,1),(b168,1),(b169,1),(b35,1),(b36,1),(b244,1),(b555,1),(b297,1),(b393,1),(b301,2),(b39,1),(b176,1),(b300,2),(b1335,1),(b764,1),(b43,1),(b258,1),(b47,1),(b127,1),(b246,1),(b698,1),(b634,1),(b551,1),(b235,1),(b699,1),(b1579,1),(b52,1),(b53,1),(b894,1),(b702,1),(b1155,1),(b1596,1),(b2842,1),(b568,1),(b69,1),(b801,1),(b320,1),(b321,1),(b649,1),(b1099,1),(b77,1),(b2087,1),(b903,1),(b415,1),(b1102,1),(b325,1),(b1486,1),(b2567,1),(b909,1),(b1163,1),(b2183,1),(b497,1),(b1010,1),(b2581,1),(b1276,1),(b2759,1),(b1170,1),(b2496,1),(b504,1),(b2843,1),(b1329,1),(b2501,1),(b1980,1),(b1982,1),(b102,1),(b2744,1),(b1012,1),(b1175,1),(b2504,1),(b2844,1),(b2584,1),(b591,1),(b2100,1),(b1186,1),(b694,1),(b362,1),(b1292,1),(b2370,1),(b1120,1),(b613,1),(b2575,1),(b1993,1),(b2076,1),(b2845,1),(b1147,1),(b2848,1),(b2852,1),(b2859,1),(b2528,1)],9),
    ([(b0,229),(b1,57),(b2,31),(b3,22),(b4,11),(b5,11),(b6,11),(b7,9),(b8,7),(b9,3),(b10,4),(b11,6),(b12,3),(b13,6),(b14,5),(b15,5),(b16,1),(b17,3),(b18,3),(b19,3),(b94,1),(b90,1),(b21,2),(b22,2),(b23,2),(b24,1),(b164,2),(b25,1),(b207,1),(b96,1),(b353,1),(b30,2),(b166,1),(b134,2),(b190,2),(b33,1),(b464,1),(b34,1),(b169,1),(b36,1),(b244,1),(b297,1),(b38,1),(b72,1),(b298,1),(b119,1),(b173,1),(b149,1),(b394,1),(b299,1),(b39,1),(b548,1),(b501,1),(b395,1),(b41,1),(b558,1),(b764,1),(b381,1),(b686,1),(b127,1),(b698,1),(b289,1),(b800,1),(b687,1),(b765,1),(b766,1),(b401,1),(b1052,1),(b1318,1),(b640,1),(b2001,1),(b60,1),(b1155,1),(b642,1),(b2156,1),(b897,1),(b770,1),(b568,1),(b69,1),(b2860,1),(b406,1),(b321,1),(b649,1),(b1224,1),(b1100,1),(b1274,1),(b2125,1),(b1375,1),(b205,1),(b2196,1),(b2531,1),(b708,1),(b2090,1),(b2494,1),(b2862,1),(b2863,1),(b2581,1),(b779,1),(b2864,1),(b2495,1),(b2752,1),(b1170,1),(b504,1),(b2499,1),(b2373,1),(b1530,1),(b1280,1),(b2502,1),(b714,1),(b2865,1),(b429,1),(b102,1),(b1285,1),(b1175,1),(b2589,1),(b2866,1),(b2867,1),(b1248,1),(b2584,1),(b920,1),(b2505,1),(b2011,1),(b2868,1),(b1186,1),(b694,1),(b2872,1),(b1294,1),(b2873,1),(b2876,1),(b2878,1),(b2546,1),(b2516,1),(b2551,1)],9),
    ([(b0,250),(b1,84),(b2,34),(b3,26),(b4,15),(b5,9),(b6,6),(b7,4),(b8,3),(b9,4),(b10,7),(b11,8),(b12,3),(b13,3),(b14,3),(b15,2),(b16,2),(b17,5),(b18,2),(b19,2),(b20,3),(b90,4),(b21,2),(b23,1),(b24,2),(b164,1),(b25,1),(b27,3),(b28,3),(b198,4),(b165,1),(b207,1),(b224,1),(b167,1),(b134,1),(b287,1),(b33,1),(b168,1),(b169,2),(b36,2),(b171,1),(b37,1),(b244,1),(b38,1),(b298,2),(b119,1),(b394,1),(b299,1),(b39,1),(b548,1),(b590,1),(b150,1),(b1335,1),(b397,1),(b248,1),(b1451,1),(b446,1),(b246,1),(b1565,1),(b1315,1),(b289,1),(b551,2),(b304,2),(b699,1),(b687,1),(b766,1),(b401,1),(b402,1),(b767,1),(b1154,1),(b745,1),(b658,1),(b640,1),(b476,2),(b496,1),(b2209,1),(b478,1),(b565,1),(b60,1),(b2879,1),(b1863,1),(b199,1),(b2123,1),(b2755,1),(b1056,1),(b1424,1),(b487,1),(b1224,1),(b201,1),(b491,1),(b837,1),(b859,1),(b774,1),(b2880,1),(b903,1),(b80,1),(b205,1),(b2532,1),(b572,1),(b1976,1),(b2881,1),(b2882,1),(b2170,1),(b2534,1),(b2535,1),(b504,1),(b220,1),(b846,1),(b2556,1),(b1329,1),(b2883,1),(b714,1),(b509,1),(b2537,1),(b2589,1),(b2884,1),(b1961,1),(b1248,1),(b2885,1),(b2133,1),(b2887,1),(b1984,1),(b522,1),(b445,1),(b2888,1),(b2889,1),(b2543,1),(b619,1),(b2893,1),(b2563,1),(b2896,1)],9),
    ([(b0,256),(b1,77),(b2,33),(b3,19),(b4,21),(b5,7),(b6,6),(b7,10),(b8,6),(b9,3),(b10,6),(b11,5),(b12,3),(b13,4),(b14,4),(b15,3),(b16,1),(b17,3),(b18,3),(b19,2),(b94,2),(b20,2),(b90,4),(b21,2),(b22,2),(b23,1),(b24,1),(b25,1),(b27,3),(b28,2),(b29,1),(b198,1),(b165,3),(b207,1),(b78,2),(b30,1),(b31,1),(b87,1),(b64,1),(b166,1),(b167,4),(b287,1),(b33,1),(b34,1),(b169,2),(b37,1),(b79,2),(b38,1),(b556,1),(b298,2),(b179,1),(b39,1),(b548,1),(b150,1),(b1335,1),(b354,1),(b42,1),(b177,1),(b446,1),(b633,1),(b246,1),(b634,1),(b635,1),(b699,1),(b687,1),(b400,1),(b401,1),(b1207,1),(b309,1),(b562,1),(b639,1),(b57,1),(b660,1),(b476,1),(b702,1),(b566,1),(b479,1),(b1923,1),(b568,1),(b69,1),(b485,1),(b487,1),(b319,1),(b2897,1),(b1519,1),(b2898,1),(b653,1),(b1375,1),(b494,1),(b656,1),(b325,1),(b2899,1),(b84,1),(b1524,1),(b2567,1),(b2183,1),(b2900,1),(b1064,1),(b2901,1),(b2555,1),(b1525,1),(b2005,1),(b2902,1),(b583,1),(b585,1),(b671,1),(b2147,1),(b519,1),(b2903,1),(b1013,1),(b855,1),(b1935,1),(b2560,1),(b689,1),(b2905,1),(b2575,1),(b2908,1),(b2912,1),(b2917,1),(b2924,1),(b2928,1),(b2934,1)],9),
    ([(b0,213),(b1,52),(b2,23),(b3,19),(b4,11),(b5,10),(b6,6),(b7,11),(b8,5),(b9,5),(b10,5),(b11,3),(b12,1),(b13,4),(b14,6),(b15,1),(b16,1),(b17,2),(b18,3),(b94,1),(b20,5),(b90,1),(b21,2),(b22,1),(b23,1),(b26,1),(b27,1),(b28,1),(b29,1),(b207,2),(b353,1),(b31,3),(b166,1),(b134,2),(b287,1),(b32,2),(b34,1),(b439,1),(b169,1),(b35,2),(b358,1),(b36,1),(b171,1),(b79,1),(b471,1),(b297,1),(b298,1),(b119,1),(b299,1),(b135,1),(b150,1),(b300,1),(b395,1),(b41,1),(b248,1),(b127,1),(b399,1),(b1316,2),(b1399,1),(b1095,1),(b263,1),(b400,1),(b53,1),(b402,1),(b636,1),(b562,1),(b894,1),(b640,1),(b1702,1),(b58,1),(b477,1),(b1420,1),(b60,1),(b703,1),(b1922,1),(b2599,1),(b2253,1),(b568,1),(b406,1),(b483,1),(b486,1),(b647,1),(b1424,1),(b487,1),(b2564,1),(b321,1),(b901,1),(b490,1),(b493,1),(b706,1),(b838,1),(b2936,1),(b1768,1),(b203,1),(b1257,1),(b2196,1),(b1569,1),(b325,1),(b2022,1),(b2937,1),(b1486,1),(b2565,1),(b2581,1),(b1064,1),(b2024,1),(b503,1),(b712,1),(b1957,1),(b511,1),(b517,1),(b1778,1),(b431,1),(b2584,1),(b2938,1),(b1893,1),(b2939,1),(b2940,1),(b1013,1),(b1444,1),(b855,1),(b526,1),(b2942,1),(b1450,1),(b245,1),(b2945,1),(b2948,1),(b2951,1),(b2954,1),(b2958,1),(b1658,1),(b1668,1),(b1676,1)],9),
    ([(b0,244),(b1,86),(b2,35),(b3,28),(b4,8),(b5,9),(b6,12),(b7,14),(b8,6),(b9,5),(b10,4),(b11,5),(b12,2),(b13,4),(b14,2),(b15,2),(b16,4),(b17,2),(b18,1),(b19,4),(b20,3),(b90,1),(b22,3),(b23,1),(b24,2),(b164,1),(b25,2),(b26,2),(b27,1),(b28,2),(b29,2),(b207,1),(b353,1),(b30,3),(b31,2),(b87,2),(b64,1),(b167,1),(b287,1),(b32,2),(b190,2),(b439,1),(b169,1),(b35,1),(b36,1),(b171,1),(b37,1),(b244,1),(b38,1),(b301,1),(b149,1),(b394,1),(b299,2),(b495,1),(b175,1),(b39,1),(b40,1),(b557,1),(b42,1),(b366,1),(b144,1),(b601,1),(b381,1),(b44,1),(b586,1),(b47,1),(b182,1),(b303,1),(b304,1),(b699,1),(b308,1),(b1095,1),(b1079,1),(b1950,1),(b562,1),(b270,1),(b767,1),(b1603,1),(b563,1),(b894,1),(b610,1),(b640,1),(b1419,1),(b2959,1),(b2381,1),(b58,1),(b1922,1),(b406,1),(b2035,1),(b487,1),(b648,1),(b320,1),(b901,1),(b493,1),(b2580,1),(b903,1),(b1485,1),(b1811,1),(b415,1),(b2960,1),(b2961,1),(b326,1),(b1239,1),(b511,1),(b516,1),(b1929,1),(b2589,1),(b2963,1),(b431,1),(b1494,1),(b1688,1),(b1013,1),(b2965,1),(b680,1),(b1695,1),(b2968,1),(b1711,1),(b1715,1),(b2973,1),(b1722,1),(b2609,1),(b2610,1)],9),
    ([(b0,313),(b1,73),(b2,23),(b3,32),(b4,14),(b5,16),(b6,9),(b7,9),(b8,7),(b9,2),(b10,8),(b11,4),(b12,3),(b13,4),(b14,2),(b15,4),(b16,2),(b17,2),(b18,3),(b19,2),(b94,2),(b20,2),(b90,1),(b22,4),(b24,1),(b25,3),(b26,2),(b27,2),(b165,2),(b207,1),(b353,1),(b30,3),(b64,1),(b167,2),(b134,1),(b287,1),(b32,1),(b174,1),(b190,1),(b169,1),(b36,1),(b555,1),(b79,1),(b556,1),(b298,1),(b394,1),(b175,1),(b548,1),(b2327,1),(b472,1),(b40,1),(b557,1),(b601,1),(b209,1),(b45,1),(b246,1),(b181,1),(b289,1),(b699,1),(b1095,1),(b52,1),(b474,1),(b1269,2),(b787,1),(b562,1),(b270,1),(b816,1),(b505,1),(b638,1),(b1004,1),(b57,1),(b1300,1),(b476,1),(b2209,1),(b702,1),(b479,1),(b1516,1),(b68,1),(b2974,1),(b1952,1),(b493,1),(b1101,1),(b203,1),(b80,1),(b1728,1),(b1729,1),(b1976,1),(b84,1),(b2975,1),(b1977,1),(b1232,1),(b1528,1),(b1732,1),(b334,1),(b2976,1),(b1738,1),(b516,1),(b107,1),(b2504,1),(b431,1),(b1893,1),(b116,1),(b721,1),(b1984,1),(b1985,1),(b1744,1),(b974,1),(b1747,1),(b2978,1),(b368,1),(b1394,1),(b980,1),(b1996,1),(b1762,1),(b2628,1),(b2989,1)],9),
    ([(b0,205),(b1,73),(b2,29),(b3,25),(b4,18),(b5,15),(b6,6),(b7,9),(b8,5),(b9,4),(b10,6),(b11,4),(b12,2),(b13,2),(b14,3),(b15,1),(b16,1),(b17,2),(b18,3),(b19,2),(b94,1),(b20,1),(b90,1),(b22,1),(b23,2),(b24,3),(b25,2),(b26,2),(b27,1),(b28,1),(b165,2),(b207,1),(b353,2),(b224,1),(b31,1),(b134,3),(b33,2),(b169,1),(b171,1),(b244,1),(b79,1),(b173,1),(b179,1),(b299,1),(b632,1),(b548,1),(b590,1),(b40,1),(b43,1),(b446,1),(b178,1),(b246,1),(b289,1),(b183,1),(b184,1),(b185,1),(b399,1),(b2855,1),(b820,1),(b53,1),(b1764,1),(b745,1),(b894,1),(b610,1),(b642,1),(b566,1),(b2687,1),(b66,1),(b1271,1),(b898,1),(b568,1),(b69,1),(b197,1),(b1272,1),(b318,1),(b320,1),(b2990,1),(b442,1),(b1101,1),(b91,1),(b2531,1),(b1009,1),(b208,1),(b576,1),(b1011,1),(b423,1),(b2005,1),(b1815,1),(b504,1),(b781,1),(b582,1),(b229,1),(b1773,1),(b1239,1),(b516,1),(b1929,1),(b2691,1),(b1780,1),(b2991,1),(b431,1),(b2693,1),(b1823,1),(b2992,1),(b2009,1),(b1825,1),(b677,1),(b2993,1),(b1786,1),(b1836,1),(b2996,1),(b1462,1),(b2999,1),(b1026,1),(b2661,1),(b2016,1),(b3001,1),(b3003,1),(b3006,1),(b3018,1)],9),
    ([(b0,232),(b1,59),(b2,27),(b3,21),(b4,9),(b5,12),(b6,9),(b7,4),(b8,3),(b9,4),(b10,5),(b11,3),(b12,3),(b13,4),(b14,3),(b15,3),(b16,1),(b17,2),(b18,3),(b19,2),(b94,2),(b20,2),(b90,1),(b21,1),(b22,1),(b23,1),(b164,1),(b25,2),(b198,1),(b165,1),(b207,1),(b224,1),(b30,1),(b134,1),(b287,1),(b32,1),(b169,2),(b170,1),(b35,1),(b140,1),(b328,1),(b171,1),(b225,1),(b277,1),(b299,1),(b632,1),(b590,1),(b300,2),(b1335,1),(b395,1),(b472,1),(b42,1),(b396,1),(b246,1),(b181,1),(b289,1),(b125,1),(b183,1),(b520,1),(b306,1),(b2233,1),(b401,1),(b52,1),(b1051,1),(b1269,1),(b2224,1),(b1088,1),(b745,1),(b640,1),(b496,1),(b313,1),(b1180,1),(b62,1),(b703,1),(b643,1),(b898,1),(b626,1),(b644,1),(b568,1),(b2124,1),(b1481,1),(b1056,1),(b318,1),(b201,1),(b1809,1),(b1952,1),(b1059,1),(b706,1),(b2666,1),(b91,1),(b2347,1),(b1062,1),(b2022,1),(b708,1),(b1865,1),(b498,1),(b1866,1),(b1955,1),(b2714,1),(b1066,1),(b3020,1),(b1815,1),(b2025,1),(b1870,1),(b516,1),(b583,1),(b1493,1),(b2029,1),(b3022,1),(b1823,1),(b3023,1),(b3026,1),(b1013,1),(b1824,1),(b1825,1),(b3028,1),(b723,1),(b361,1),(b730,1),(b245,1),(b608,1),(b3031,1),(b376,1),(b1836,1),(b3032,1),(b616,1),(b2402,1),(b625,1),(b631,1),(b3045,1)],9),
    ([(b0,255),(b1,84),(b2,29),(b3,23),(b4,10),(b5,8),(b6,12),(b7,11),(b8,9),(b9,6),(b10,4),(b11,4),(b13,3),(b14,5),(b15,4),(b16,2),(b17,2),(b18,1),(b19,3),(b94,2),(b20,3),(b21,3),(b22,2),(b23,1),(b24,2),(b25,2),(b26,1),(b28,1),(b29,2),(b198,1),(b165,1),(b207,2),(b96,1),(b78,1),(b224,1),(b30,1),(b87,1),(b134,2),(b32,2),(b174,1),(b33,1),(b169,2),(b35,1),(b328,1),(b171,1),(b244,1),(b79,1),(b392,2),(b173,1),(b299,2),(b191,1),(b300,1),(b1335,1),(b472,1),(b108,1),(b41,1),(b43,1),(b586,1),(b240,1),(b45,1),(b46,1),(b246,1),(b803,1),(b184,1),(b186,1),(b620,1),(b699,1),(b2855,2),(b308,1),(b53,1),(b665,1),(b55,1),(b1052,1),(b640,1),(b1857,1),(b641,1),(b642,1),(b3046,1),(b703,1),(b1839,1),(b194,1),(b568,1),(b646,1),(b70,1),(b3047,1),(b647,1),(b1455,1),(b651,1),(b570,1),(b773,1),(b3048,1),(b1100,1),(b493,1),(b774,1),(b653,1),(b3049,1),(b655,1),(b656,1),(b325,1),(b1864,1),(b326,1),(b1865,1),(b1866,1),(b2037,1),(b423,1),(b92,1),(b3050,1),(b1280,1),(b229,1),(b1870,1),(b3051,1),(b583,1),(b1285,1),(b786,1),(b431,1),(b237,1),(b241,1),(b2422,1),(b678,1),(b2424,1),(b683,1),(b685,1),(b692,1),(b3054,1),(b696,1),(b3057,1),(b3067,1)],9)]
    891 22054356844686784196842612961028788442562009443801058537777727398318244999864585456177349452148592126022094717819382852657810660992502336223970041953910661640496868242570795784406861940825579282523651769178066640763904014075991250160128112778284497238027324279886626128181133642639564831858518537513145488731224295391204295423572794167727233476191479720859900154040140385419553822728025741599340950360959428964699228071151594158907873232433281306164300538695877389646289041121929354169036592667436934424054640451449504985024195914680197102420861429334484163221947326066648016402820368775912961812382715559641714366053797248222964718015398519149376199883931450418933795370801186423344749939306504046145179903379783252652672116153557475318153260362761559527787593728000000000000000000000000 901 134287339438585997706273901745091683861261077249550076141615649597443588354997056200359337684336083919792011031011095465142758295920779070906400129061018581166737299047541875010134230730817561915637727505692538848944042260701550113747959766581830091997802110438695877734310533634624188548099996989282590089019085210061354655670079933777427024752084731170413936751930942040174685237728497027034893005819599440524626536249418466800165744534482541563298119998641159529975929806663966524709072094431173922177405412163289438725648655360210870740486069723751324464061030571118740727565462337887568990297355405422919970423983435577777551349807673167587857926641415107186365354589849533016046615731838253168707514733847204955219609448206935955411508690203752815414529228800000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass901 : Run 901 134287339438585997706273901745091683861261077249550076141615649597443588354997056200359337684336083919792011031011095465142758295920779070906400129061018581166737299047541875010134230730817561915637727505692538848944042260701550113747959766581830091997802110438695877734310533634624188548099996989282590089019085210061354655670079933777427024752084731170413936751930942040174685237728497027034893005819599440524626536249418466800165744534482541563298119998641159529975929806663966524709072094431173922177405412163289438725648655360210870740486069723751324464061030571118740727565462337887568990297355405422919970423983435577777551349807673167587857926641415107186365354589849533016046615731838253168707514733847204955219609448206935955411508690203752815414529228800000000000000000000000000000000000 911 633231578095884507802137084860756931171299728853054502969675193913257755200404566632260113557257168381554989145867769209380779005176892489095793163333786401411492950269969751303179089305421404765427361070330880682989366002953265052727443756068118655309921700122948971010931932000321202213737606737466611547320056459407623310089103297909482962245338365238612726383374622747111220418656337581171801416328278009153699649152690729402507133262084845978906546547260613297996807141438046752563216709168151861725816643412776279872464588910987099563109568580718876117229581402798671944328364017180603173399815320240577953108969267956384701898621620150990764041058419762464906125864554206841178702389085232892300566677778417767546223933896900514485279232764984484719022379102109696000000000000000000000000000000000000 :=
  sound [
    ([(b0,221),(b1,88),(b2,35),(b3,19),(b4,22),(b5,17),(b6,12),(b7,8),(b8,2),(b9,5),(b10,4),(b11,4),(b12,3),(b13,4),(b14,3),(b15,1),(b17,9),(b18,3),(b19,3),(b94,4),(b90,4),(b21,2),(b22,4),(b23,1),(b24,1),(b26,1),(b27,1),(b28,2),(b29,1),(b207,1),(b353,1),(b224,1),(b30,5),(b31,1),(b87,1),(b64,1),(b167,2),(b134,1),(b32,1),(b174,1),(b34,2),(b35,1),(b36,1),(b298,1),(b149,1),(b179,1),(b211,1),(b590,1),(b472,1),(b315,1),(b44,1),(b829,1),(b187,1),(b699,1),(b249,1),(b1051,1),(b53,1),(b1207,1),(b665,1),(b700,1),(b816,1),(b768,1),(b505,1),(b1154,1),(b1052,1),(b310,1),(b658,1),(b640,1),(b3068,1),(b702,1),(b60,1),(b566,1),(b479,1),(b1994,1),(b898,1),(b2371,1),(b197,1),(b705,1),(b406,1),(b314,1),(b1056,1),(b647,1),(b648,1),(b3069,1),(b1768,1),(b903,1),(b80,1),(b707,1),(b325,1),(b1524,1),(b710,1),(b498,1),(b3070,1),(b145,1),(b334,1),(b3071,1),(b227,1),(b339,1),(b516,1),(b717,1),(b718,1),(b1891,1),(b1778,1),(b3072,1),(b3074,1),(b1181,1),(b2433,1),(b729,1),(b3077,1),(b368,1),(b3079,1),(b2908,1),(b3083,1),(b3085,1),(b3090,1),(b2917,1),(b3095,1),(b3102,1)],9),
    ([(b0,209),(b1,75),(b2,26),(b3,22),(b4,18),(b5,20),(b6,9),(b7,5),(b8,5),(b9,3),(b10,6),(b11,4),(b12,3),(b14,2),(b15,3),(b17,5),(b18,3),(b94,1),(b20,3),(b21,2),(b22,2),(b24,1),(b164,1),(b25,3),(b27,2),(b28,1),(b198,1),(b207,1),(b96,1),(b224,1),(b30,1),(b31,1),(b134,3),(b287,1),(b32,1),(b33,1),(b439,1),(b169,2),(b35,1),(b36,1),(b37,1),(b244,1),(b38,1),(b149,1),(b299,1),(b548,1),(b590,1),(b150,1),(b40,2),(b248,1),(b177,1),(b209,1),(b45,2),(b698,1),(b101,1),(b290,1),(b699,1),(b2721,1),(b636,1),(b665,1),(b658,1),(b1419,1),(b313,1),(b58,1),(b2205,1),(b1922,1),(b898,1),(b1362,1),(b68,1),(b406,1),(b317,1),(b487,1),(b409,1),(b771,1),(b570,1),(b203,1),(b80,1),(b2723,1),(b1811,1),(b2962,1),(b82,1),(b3103,1),(b418,1),(b777,1),(b3104,1),(b3105,1),(b1928,1),(b334,1),(b582,1),(b2728,1),(b3107,1),(b1241,1),(b3108,1),(b1891,1),(b3111,1),(b3112,1),(b431,1),(b2938,1),(b116,1),(b2939,1),(b2940,1),(b2730,1),(b2731,1),(b1743,1),(b3114,1),(b855,1),(b3115,1),(b2436,1),(b789,1),(b3116,1),(b2732,1),(b2733,1),(b368,1),(b3117,1),(b3120,1),(b2738,1),(b2762,1),(b3125,1),(b3131,1),(b2768,1)],9),
    ([(b0,242),(b1,74),(b2,34),(b3,37),(b4,17),(b5,10),(b6,10),(b7,5),(b8,3),(b9,4),(b10,9),(b11,3),(b12,2),(b13,4),(b14,4),(b15,1),(b16,3),(b17,2),(b18,2),(b19,2),(b94,1),(b20,4),(b90,1),(b21,1),(b22,3),(b23,1),(b24,1),(b25,1),(b27,5),(b28,1),(b165,1),(b224,1),(b31,1),(b64,1),(b166,1),(b167,2),(b287,1),(b174,1),(b190,2),(b33,1),(b168,1),(b169,1),(b35,2),(b244,1),(b555,2),(b392,1),(b471,1),(b297,1),(b277,1),(b298,1),(b119,1),(b394,1),(b299,1),(b632,1),(b175,2),(b150,1),(b300,1),(b315,1),(b410,1),(b45,1),(b127,1),(b290,1),(b303,1),(b263,1),(b51,1),(b848,1),(b467,1),(b562,1),(b270,1),(b894,1),(b59,1),(b264,1),(b478,1),(b565,1),(b702,1),(b60,1),(b1922,1),(b480,1),(b953,1),(b643,1),(b898,1),(b644,1),(b69,2),(b487,1),(b320,1),(b411,1),(b901,1),(b3132,1),(b840,1),(b325,1),(b1226,1),(b959,1),(b208,1),(b279,1),(b2740,1),(b498,1),(b3133,1),(b1230,1),(b423,1),(b89,1),(b1231,1),(b1232,1),(b1233,1),(b1928,1),(b1772,1),(b3134,1),(b99,1),(b516,1),(b1240,1),(b2744,1),(b2746,1),(b3136,1),(b1243,1),(b3138,1),(b3139,1),(b672,1),(b113,1),(b2769,1),(b3142,1),(b3143,1),(b245,1),(b133,1),(b2750,1),(b3147,1),(b619,1),(b2402,1),(b3154,1),(b2776,1)],9),
    ([(b0,213),(b1,70),(b2,35),(b3,23),(b4,21),(b5,10),(b6,6),(b7,11),(b8,6),(b10,7),(b11,3),(b12,4),(b13,3),(b14,3),(b15,1),(b16,3),(b17,1),(b19,2),(b94,1),(b90,3),(b21,2),(b22,1),(b164,1),(b25,2),(b26,1),(b27,1),(b28,2),(b29,2),(b74,2),(b353,2),(b167,2),(b134,2),(b32,1),(b190,2),(b34,1),(b171,1),(b37,1),(b471,1),(b172,1),(b301,2),(b394,1),(b632,1),(b39,1),(b548,1),(b1335,1),(b354,1),(b40,1),(b42,1),(b381,1),(b2570,1),(b45,1),(b47,1),(b112,1),(b246,1),(b181,1),(b872,1),(b54,1),(b303,1),(b1001,1),(b185,1),(b1229,1),(b782,1),(b308,1),(b52,1),(b1051,1),(b562,1),(b270,1),(b476,1),(b2209,2),(b62,1),(b1923,1),(b194,1),(b481,1),(b568,1),(b69,1),(b406,1),(b1272,1),(b1273,1),(b321,1),(b2168,1),(b412,1),(b570,1),(b3155,1),(b838,1),(b80,1),(b415,1),(b2778,1),(b656,1),(b905,1),(b326,1),(b210,1),(b498,1),(b3156,1),(b2631,1),(b2752,1),(b218,1),(b3157,1),(b1530,1),(b1281,1),(b3158,1),(b342,1),(b1490,1),(b3159,1),(b583,1),(b1283,1),(b2779,1),(b719,1),(b107,1),(b431,1),(b234,1),(b1441,1),(b2422,1),(b1935,1),(b2642,1),(b2424,1),(b3162,1),(b689,1),(b3163,1),(b3167,1),(b2179,1),(b1791,1),(b2754,1),(b2076,1),(b3169,1),(b3171,1),(b2783,1),(b3176,1)],9),
    ([(b0,230),(b1,61),(b2,29),(b3,21),(b4,11),(b5,22),(b6,7),(b7,10),(b8,4),(b9,6),(b10,7),(b11,7),(b13,7),(b14,2),(b15,2),(b16,1),(b17,1),(b18,2),(b94,2),(b20,1),(b90,2),(b21,2),(b22,1),(b23,2),(b24,2),(b27,2),(b28,1),(b29,2),(b207,3),(b353,1),(b224,1),(b30,2),(b31,2),(b87,1),(b166,1),(b32,1),(b33,1),(b34,1),(b169,2),(b35,1),(b140,1),(b36,2),(b297,1),(b38,1),(b298,2),(b301,3),(b173,1),(b548,1),(b300,1),(b395,1),(b472,1),(b40,1),(b366,1),(b396,2),(b248,1),(b258,1),(b178,1),(b44,1),(b45,1),(b47,1),(b289,1),(b635,1),(b185,1),(b187,1),(b305,1),(b399,1),(b249,1),(b1079,1),(b1051,1),(b1478,1),(b310,1),(b610,1),(b640,1),(b2209,1),(b1479,1),(b66,1),(b2180,1),(b482,1),(b1806,1),(b568,1),(b68,1),(b2784,1),(b2755,1),(b647,1),(b487,1),(b2664,1),(b322,1),(b570,1),(b859,1),(b1274,1),(b1323,1),(b1768,1),(b903,1),(b203,1),(b415,1),(b3177,1),(b708,1),(b2090,1),(b2024,1),(b2785,1),(b2756,1),(b712,1),(b1531,1),(b1331,1),(b3179,1),(b3180,1),(b966,1),(b516,1),(b3181,1),(b3183,1),(b1778,1),(b1893,1),(b1822,1),(b116,1),(b3184,1),(b2757,1),(b3185,1),(b1013,1),(b3187,1),(b2433,1),(b2788,1),(b2191,1),(b3189,1),(b2609,1),(b2610,1),(b1218,1)],9),
    ([(b0,329),(b1,65),(b2,35),(b3,30),(b4,16),(b5,9),(b6,8),(b7,8),(b8,9),(b9,5),(b10,6),(b11,7),(b12,1),(b13,8),(b14,2),(b15,1),(b16,1),(b17,3),(b18,2),(b19,1),(b94,1),(b20,2),(b90,1),(b21,2),(b22,2),(b24,3),(b164,1),(b25,1),(b26,2),(b27,1),(b28,1),(b29,2),(b198,1),(b74,1),(b165,2),(b96,1),(b353,1),(b30,2),(b87,1),(b166,1),(b134,1),(b32,1),(b140,1),(b555,1),(b392,1),(b297,1),(b277,1),(b556,1),(b298,2),(b149,1),(b495,1),(b135,1),(b590,2),(b40,1),(b108,1),(b396,1),(b177,1),(b302,1),(b46,1),(b1315,1),(b803,1),(b304,1),(b184,1),(b635,1),(b699,1),(b307,1),(b1079,1),(b1051,1),(b53,1),(b562,1),(b56,1),(b1088,1),(b505,1),(b1154,1),(b1004,1),(b3011,1),(b2789,1),(b640,1),(b1419,1),(b479,1),(b3190,1),(b1221,1),(b69,1),(b1792,1),(b1372,1),(b484,1),(b1056,1),(b487,1),(b320,1),(b201,1),(b1629,1),(b493,1),(b774,1),(b1811,1),(b325,1),(b208,1),(b909,1),(b2791,1),(b842,1),(b3191,1),(b1064,1),(b2129,1),(b88,1),(b2759,1),(b1434,1),(b503,1),(b227,1),(b229,1),(b3192,1),(b2048,1),(b1929,1),(b1440,1),(b237,1),(b3193,1),(b526,1),(b2436,1),(b1181,1),(b126,1),(b539,1),(b2208,1),(b143,1),(b2053,1),(b2628,1),(b2521,1),(b2062,1)],9),
    ([(b0,231),(b1,67),(b2,38),(b3,33),(b4,14),(b5,18),(b6,4),(b7,15),(b8,10),(b9,2),(b10,8),(b11,6),(b12,5),(b13,3),(b14,4),(b15,2),(b17,3),(b18,5),(b19,1),(b94,2),(b20,1),(b90,1),(b21,2),(b22,1),(b24,1),(b25,1),(b26,1),(b27,1),(b29,1),(b198,1),(b165,1),(b207,1),(b353,1),(b30,1),(b166,1),(b167,1),(b174,1),(b169,2),(b35,1),(b358,1),(b36,1),(b328,1),(b244,1),(b225,1),(b297,1),(b38,1),(b556,1),(b298,1),(b394,2),(b211,1),(b150,1),(b40,1),(b697,1),(b42,1),(b558,1),(b144,1),(b396,1),(b397,1),(b410,1),(b45,1),(b46,1),(b127,1),(b951,1),(b289,1),(b49,1),(b125,1),(b183,1),(b2039,1),(b699,1),(b189,1),(b1095,1),(b765,1),(b560,1),(b402,1),(b562,1),(b1088,1),(b563,1),(b57,1),(b2001,1),(b3194,1),(b2529,1),(b60,1),(b2294,1),(b62,1),(b897,1),(b193,1),(b2806,1),(b68,1),(b406,1),(b314,1),(b317,1),(b487,1),(b1629,1),(b1952,1),(b202,1),(b3195,1),(b1630,1),(b3196,1),(b906,1),(b418,1),(b84,1),(b1580,1),(b1064,1),(b2536,1),(b914,1),(b2299,1),(b227,1),(b2048,1),(b1241,1),(b104,1),(b116,1),(b3197,1),(b2302,1),(b3199,1),(b245,1),(b607,1),(b932,1),(b2069,1),(b254,1),(b2541,1),(b2078,1),(b2661,1),(b3201,1),(b1206,1),(b1664,1),(b2084,1),(b3205,1)],9),
    ([(b0,241),(b1,70),(b2,35),(b3,30),(b4,12),(b5,6),(b6,9),(b7,9),(b8,7),(b10,8),(b11,3),(b12,3),(b13,4),(b14,3),(b15,1),(b16,2),(b17,2),(b18,3),(b19,2),(b20,3),(b90,3),(b21,2),(b23,2),(b24,4),(b164,1),(b25,1),(b26,2),(b27,2),(b28,2),(b353,1),(b78,1),(b224,1),(b30,2),(b31,1),(b87,1),(b174,1),(b34,1),(b36,2),(b37,1),(b244,2),(b555,1),(b298,1),(b394,1),(b300,2),(b697,1),(b43,1),(b177,1),(b1451,1),(b951,1),(b752,1),(b103,1),(b187,1),(b520,1),(b308,1),(b1095,1),(b52,1),(b53,1),(b402,1),(b1207,1),(b562,1),(b891,1),(b1088,1),(b3068,1),(b264,1),(b1180,1),(b642,1),(b65,1),(b66,1),(b192,1),(b1680,1),(b265,1),(b1221,1),(b2323,1),(b71,1),(b954,1),(b317,1),(b487,1),(b956,1),(b1951,1),(b1598,1),(b2666,1),(b838,1),(b442,1),(b2553,1),(b325,1),(b326,1),(b208,1),(b1524,1),(b2554,1),(b2434,1),(b576,1),(b423,1),(b2326,1),(b2095,1),(b1535,1),(b3206,1),(b670,1),(b2097,1),(b968,1),(b1604,1),(b1742,1),(b445,1),(b2437,1),(b677,1),(b242,1),(b2438,1),(b1551,1),(b1607,1),(b2106,1),(b1699,1),(b1265,1),(b1649,1),(b3208,1),(b1760,1),(b1616,1),(b807,1),(b2113,1),(b3211,1),(b2443,1)],9),
    ([(b0,182),(b1,72),(b2,42),(b3,23),(b4,10),(b5,13),(b6,8),(b7,5),(b8,7),(b9,4),(b10,5),(b11,2),(b12,4),(b13,2),(b15,4),(b16,1),(b19,5),(b94,1),(b20,2),(b21,1),(b22,2),(b23,2),(b164,1),(b27,1),(b29,2),(b198,1),(b74,3),(b165,2),(b207,1),(b96,1),(b353,1),(b224,1),(b439,1),(b328,2),(b244,1),(b555,1),(b79,1),(b471,1),(b297,1),(b72,1),(b119,1),(b173,1),(b299,1),(b175,1),(b39,1),(b590,1),(b395,1),(b40,2),(b41,1),(b238,1),(b396,1),(b248,1),(b381,1),(b177,1),(b240,1),(b45,1),(b180,1),(b246,1),(b289,1),(b101,1),(b183,1),(b834,1),(b1002,1),(b562,1),(b745,1),(b610,1),(b1278,1),(b702,1),(b62,1),(b1669,1),(b63,1),(b566,1),(b66,1),(b568,1),(b68,1),(b704,1),(b69,2),(b406,1),(b2345,1),(b2124,1),(b487,1),(b2099,1),(b75,1),(b201,1),(b203,1),(b494,1),(b1630,1),(b1632,1),(b2127,1),(b1634,1),(b85,1),(b498,1),(b1571,1),(b1637,1),(b576,1),(b423,1),(b3212,1),(b504,1),(b97,1),(b1774,1),(b1776,1),(b110,1),(b431,1),(b1739,1),(b672,1),(b116,1),(b3214,1),(b2136,1),(b3215,1),(b723,1),(b1581,1),(b1643,1),(b1692,1),(b1292,1),(b247,1),(b3220,1),(b2137,1),(b1664,1),(b2452,1),(b3226,1),(b3233,1),(b1218,1)],9),
    ([(b0,216),(b1,79),(b2,35),(b3,27),(b4,6),(b5,10),(b6,7),(b7,9),(b8,6),(b9,3),(b10,4),(b11,4),(b12,2),(b13,7),(b15,2),(b16,1),(b17,1),(b18,2),(b94,2),(b20,1),(b90,3),(b21,3),(b23,2),(b24,2),(b164,1),(b25,2),(b27,2),(b28,1),(b29,1),(b207,1),(b353,1),(b30,1),(b87,1),(b167,2),(b134,2),(b32,1),(b168,2),(b170,1),(b36,2),(b171,2),(b244,1),(b297,2),(b277,1),(b298,1),(b176,1),(b300,1),(b1335,1),(b42,1),(b238,1),(b46,1),(b951,1),(b872,1),(b183,1),(b187,1),(b401,1),(b1639,1),(b562,1),(b1036,1),(b56,1),(b640,1),(b701,1),(b895,1),(b60,1),(b1994,1),(b1839,1),(b1680,1),(b2466,1),(b1596,1),(b1421,1),(b1681,1),(b568,1),(b68,1),(b197,1),(b801,1),(b320,1),(b411,1),(b2154,1),(b201,1),(b570,1),(b1099,1),(b1768,1),(b1102,1),(b2144,1),(b958,1),(b208,1),(b2468,1),(b498,1),(b3234,1),(b3235,1),(b88,1),(b504,1),(b966,1),(b516,1),(b583,1),(b102,1),(b104,1),(b719,1),(b2146,1),(b1778,1),(b1779,1),(b786,1),(b3236,1),(b672,1),(b1686,1),(b122,1),(b3237,1),(b362,1),(b2244,1),(b126,1),(b1120,1),(b2470,1),(b1699,1),(b3239,1),(b3241,1),(b143,1),(b3245,1),(b1147,1),(b3248,1),(b2193,1),(b2252,1),(b3255,1)],9)]
    901 134287339438585997706273901745091683861261077249550076141615649597443588354997056200359337684336083919792011031011095465142758295920779070906400129061018581166737299047541875010134230730817561915637727505692538848944042260701550113747959766581830091997802110438695877734310533634624188548099996989282590089019085210061354655670079933777427024752084731170413936751930942040174685237728497027034893005819599440524626536249418466800165744534482541563298119998641159529975929806663966524709072094431173922177405412163289438725648655360210870740486069723751324464061030571118740727565462337887568990297355405422919970423983435577777551349807673167587857926641415107186365354589849533016046615731838253168707514733847204955219609448206935955411508690203752815414529228800000000000000000000000000000000000 911 633231578095884507802137084860756931171299728853054502969675193913257755200404566632260113557257168381554989145867769209380779005176892489095793163333786401411492950269969751303179089305421404765427361070330880682989366002953265052727443756068118655309921700122948971010931932000321202213737606737466611547320056459407623310089103297909482962245338365238612726383374622747111220418656337581171801416328278009153699649152690729402507133262084845978906546547260613297996807141438046752563216709168151861725816643412776279872464588910987099563109568580718876117229581402798671944328364017180603173399815320240577953108969267956384701898621620150990764041058419762464906125864554206841178702389085232892300566677778417767546223933896900514485279232764984484719022379102109696000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass911 : Run 911 633231578095884507802137084860756931171299728853054502969675193913257755200404566632260113557257168381554989145867769209380779005176892489095793163333786401411492950269969751303179089305421404765427361070330880682989366002953265052727443756068118655309921700122948971010931932000321202213737606737466611547320056459407623310089103297909482962245338365238612726383374622747111220418656337581171801416328278009153699649152690729402507133262084845978906546547260613297996807141438046752563216709168151861725816643412776279872464588910987099563109568580718876117229581402798671944328364017180603173399815320240577953108969267956384701898621620150990764041058419762464906125864554206841178702389085232892300566677778417767546223933896900514485279232764984484719022379102109696000000000000000000000000000000000000 921 3755923791130561275405881758355788217016227929296743502227627629232339273088948903302807205100675282332054436981332690755494550583904385972390223434699152273338701265001826863923962856579875965377972908510897344079298294076072598124133158785930962859458874993549160012353697283323743382183150303516262559132997609816104249815783117243254430431228789571408446680516126415547321882409070065948873012830868809513649563744475612674134934197129234791278863870300632900364387279618129952432942442431049455521475143285003593047097454521766275829632887801002057205389456184882500664784579384733583751043330676342657693722451326679383440420677673667016866038308726916022973121235526676633312489757885742367537027236002487549268107871614219122078332445334144475694403094374852827407929826963619840000000000000000000000000000000 :=
  sound [
    ([(b0,260),(b1,57),(b2,36),(b3,20),(b4,14),(b5,10),(b6,9),(b7,5),(b8,10),(b9,6),(b10,7),(b11,4),(b12,6),(b13,5),(b14,3),(b15,3),(b17,3),(b18,2),(b94,1),(b20,2),(b90,1),(b22,1),(b23,1),(b164,1),(b25,4),(b26,1),(b27,1),(b28,1),(b29,1),(b198,1),(b165,2),(b353,2),(b30,2),(b87,2),(b134,2),(b174,1),(b358,1),(b328,1),(b171,1),(b37,1),(b298,1),(b301,1),(b119,2),(b590,1),(b150,1),(b300,1),(b395,1),(b472,1),(b40,2),(b238,1),(b396,1),(b177,1),(b45,2),(b47,1),(b829,1),(b246,2),(b698,1),(b186,1),(b187,1),(b520,1),(b699,1),(b189,1),(b401,1),(b52,1),(b53,1),(b1036,1),(b745,1),(b640,1),(b1419,1),(b313,1),(b62,1),(b1155,1),(b2156,1),(b403,1),(b479,1),(b3256,1),(b193,1),(b898,1),(b481,1),(b770,1),(b68,1),(b377,1),(b69,1),(b647,1),(b1725,1),(b2260,1),(b201,1),(b570,1),(b202,1),(b654,1),(b903,1),(b80,1),(b1811,1),(b415,1),(b205,1),(b2157,1),(b3257,1),(b3258,1),(b1812,1),(b3259,1),(b842,1),(b1010,1),(b3260,1),(b3261,1),(b215,1),(b3262,1),(b1170,1),(b3265,1),(b429,1),(b719,1),(b1175,1),(b1739,1),(b1893,1),(b116,1),(b3266,1),(b1014,1),(b3267,1),(b1186,1),(b2508,1),(b1586,1),(b254,1),(b795,1),(b3270,1),(b1020,1),(b3272,1),(b3275,1),(b2278,1),(b3280,1),(b3283,1)],9),
    ([(b0,252),(b1,72),(b2,23),(b3,26),(b4,12),(b5,8),(b6,7),(b7,11),(b8,5),(b9,6),(b10,4),(b11,3),(b12,4),(b13,6),(b14,1),(b15,2),(b16,1),(b18,2),(b19,4),(b94,1),(b20,1),(b90,1),(b21,3),(b22,1),(b23,4),(b24,2),(b25,1),(b27,1),(b28,2),(b29,1),(b198,3),(b74,1),(b165,1),(b207,3),(b353,1),(b30,2),(b31,1),(b64,1),(b167,1),(b134,1),(b287,1),(b174,2),(b33,1),(b34,1),(b168,2),(b439,1),(b169,2),(b35,1),(b140,1),(b171,1),(b392,1),(b225,1),(b297,1),(b277,1),(b298,1),(b301,1),(b173,1),(b149,2),(b394,1),(b135,1),(b548,1),(b590,1),(b150,1),(b1335,1),(b40,1),(b42,1),(b396,1),(b1049,1),(b302,1),(b47,1),(b290,1),(b183,1),(b103,1),(b635,1),(b699,1),(b1763,1),(b766,1),(b474,1),(b402,1),(b1153,1),(b891,1),(b505,1),(b832,1),(b642,1),(b65,1),(b3284,1),(b898,1),(b770,1),(b2123,1),(b71,1),(b3285,1),(b411,1),(b1224,1),(b903,1),(b415,1),(b3286,1),(b3287,1),(b3288,1),(b708,1),(b1976,1),(b3289,1),(b208,1),(b2469,1),(b423,1),(b509,1),(b918,1),(b1929,1),(b2538,1),(b1779,1),(b3291,1),(b851,1),(b1248,1),(b2133,1),(b1069,1),(b1984,1),(b1077,1),(b1181,1),(b726,1),(b3293,1),(b677,1),(b3296,1),(b1294,1),(b734,1),(b3298,1),(b1649,1),(b741,1),(b3300,1),(b2309,1),(b3305,1),(b3310,1)],9),
    ([(b0,227),(b1,70),(b2,46),(b3,31),(b4,11),(b5,7),(b6,5),(b7,10),(b8,13),(b9,7),(b10,6),(b11,3),(b12,3),(b13,4),(b14,3),(b15,3),(b17,2),(b18,1),(b19,1),(b20,4),(b90,1),(b21,2),(b22,1),(b25,2),(b26,2),(b27,2),(b28,3),(b29,2),(b198,1),(b207,1),(b224,1),(b30,2),(b64,1),(b167,1),(b134,1),(b287,2),(b32,1),(b174,1),(b168,1),(b169,1),(b35,1),(b171,1),(b37,1),(b298,1),(b495,1),(b176,1),(b300,1),(b40,1),(b558,1),(b43,1),(b446,1),(b44,1),(b633,1),(b302,1),(b180,1),(b634,1),(b551,1),(b183,1),(b50,1),(b306,1),(b307,1),(b687,1),(b765,1),(b939,1),(b848,1),(b767,1),(b891,1),(b638,1),(b639,1),(b62,1),(b157,1),(b1319,1),(b479,1),(b567,1),(b481,1),(b199,1),(b536,1),(b569,1),(b412,1),(b3312,1),(b772,1),(b1952,1),(b1099,1),(b3313,1),(b3314,1),(b774,1),(b203,1),(b80,1),(b1102,1),(b325,1),(b2493,1),(b1812,1),(b842,1),(b498,1),(b2005,1),(b3316,1),(b220,1),(b846,1),(b3318,1),(b1329,1),(b1239,1),(b3321,1),(b966,1),(b3322,1),(b1241,1),(b1891,1),(b783,1),(b671,1),(b2147,1),(b2330,1),(b2332,1),(b1110,1),(b1181,1),(b723,1),(b1692,1),(b247,1),(b1896,1),(b1120,1),(b3323,1),(b1147,1),(b1911,1),(b1921,1),(b3331,1)],9),
    ([(b0,220),(b1,63),(b2,37),(b3,27),(b4,17),(b5,10),(b6,10),(b7,7),(b8,3),(b9,6),(b10,2),(b11,5),(b12,6),(b13,1),(b14,3),(b15,4),(b16,1),(b17,2),(b18,3),(b19,3),(b94,3),(b20,2),(b21,1),(b22,1),(b23,1),(b164,2),(b25,2),(b26,1),(b27,1),(b28,1),(b29,2),(b198,2),(b165,1),(b207,2),(b96,1),(b64,1),(b134,1),(b32,2),(b33,1),(b35,1),(b36,1),(b244,1),(b79,1),(b471,2),(b298,1),(b119,1),(b632,1),(b495,2),(b300,1),(b472,2),(b40,1),(b144,2),(b397,1),(b43,1),(b1049,1),(b698,1),(b289,1),(b101,1),(b304,1),(b187,1),(b834,1),(b1269,1),(b309,1),(b1860,1),(b1418,1),(b1702,1),(b2805,1),(b1155,1),(b703,1),(b482,1),(b1480,1),(b69,1),(b3333,1),(b406,1),(b3334,1),(b487,1),(b319,1),(b320,1),(b570,1),(b3335,1),(b706,1),(b1375,1),(b80,1),(b2022,1),(b3336,1),(b1163,1),(b1925,1),(b2348,1),(b503,1),(b1170,1),(b3337,1),(b1928,1),(b3338,1),(b508,1),(b1612,1),(b510,1),(b230,1),(b3339,1),(b1241,1),(b3340,1),(b1175,1),(b786,1),(b431,1),(b1893,1),(b3341,1),(b122,1),(b1441,1),(b526,1),(b3344,1),(b3348,1),(b1936,1),(b1186,1),(b245,1),(b362,1),(b547,1),(b3349,1),(b1944,1),(b3353,1),(b1948,1),(b3354,1),(b1218,1)],9),
    ([(b0,221),(b1,63),(b2,26),(b3,23),(b4,12),(b5,9),(b6,11),(b7,8),(b8,6),(b9,2),(b10,3),(b11,5),(b12,5),(b13,7),(b14,3),(b15,1),(b17,2),(b18,2),(b19,2),(b94,2),(b90,2),(b21,1),(b22,2),(b24,1),(b25,1),(b26,1),(b27,1),(b28,1),(b29,1),(b165,3),(b78,2),(b224,1),(b30,3),(b31,1),(b87,2),(b64,1),(b167,1),(b32,1),(b190,1),(b33,1),(b168,1),(b169,2),(b37,1),(b244,2),(b471,1),(b297,1),(b38,1),(b556,1),(b72,1),(b301,1),(b299,2),(b632,1),(b211,1),(b548,1),(b395,1),(b472,2),(b40,1),(b41,1),(b557,1),(b144,1),(b686,1),(b46,1),(b47,1),(b829,1),(b246,1),(b1416,1),(b184,1),(b185,1),(b1316,1),(b308,1),(b1949,1),(b765,1),(b766,1),(b1478,1),(b562,1),(b56,1),(b563,1),(b658,1),(b2194,1),(b1479,1),(b192,1),(b770,1),(b197,1),(b738,1),(b1447,1),(b1424,1),(b318,1),(b648,1),(b1224,1),(b3355,1),(b3356,1),(b415,1),(b1731,1),(b326,1),(b3357,1),(b3359,1),(b2714,1),(b215,1),(b3360,1),(b88,1),(b3361,1),(b93,1),(b1379,1),(b579,1),(b1734,1),(b1530,1),(b516,1),(b1490,1),(b429,1),(b1929,1),(b1960,1),(b107,1),(b3362,1),(b1248,1),(b1740,1),(b3364,1),(b3365,1),(b438,1),(b3367,1),(b1181,1),(b726,1),(b126,1),(b795,1),(b1964,1),(b1791,1),(b143,1),(b1967,1),(b450,1),(b3377,1),(b1805,1)],9),
    ([(b0,255),(b1,88),(b2,43),(b3,25),(b4,15),(b5,19),(b6,7),(b7,10),(b8,7),(b9,3),(b10,5),(b11,5),(b12,3),(b13,4),(b15,4),(b16,1),(b17,3),(b18,3),(b19,2),(b94,2),(b90,1),(b22,5),(b23,1),(b24,2),(b25,3),(b27,2),(b28,1),(b198,1),(b165,1),(b353,1),(b78,1),(b30,1),(b87,3),(b134,2),(b287,2),(b32,1),(b33,1),(b168,2),(b169,3),(b35,1),(b140,1),(b36,2),(b37,1),(b244,1),(b555,1),(b297,1),(b298,1),(b590,1),(b150,1),(b300,1),(b178,1),(b209,1),(b45,1),(b127,1),(b803,1),(b101,1),(b183,1),(b908,1),(b235,1),(b185,1),(b187,1),(b189,1),(b765,1),(b3378,1),(b1437,1),(b52,1),(b2721,1),(b474,1),(b53,1),(b816,1),(b57,1),(b886,1),(b313,1),(b832,1),(b60,1),(b2205,1),(b193,1),(b953,1),(b1244,1),(b1806,1),(b568,1),(b704,1),(b484,1),(b1952,1),(b859,1),(b202,1),(b653,1),(b3379,1),(b1101,1),(b2723,1),(b325,1),(b418,1),(b1486,1),(b84,1),(b959,1),(b1769,1),(b2170,1),(b1980,1),(b1531,1),(b2728,1),(b509,1),(b1982,1),(b1241,1),(b851,1),(b1818,1),(b3380,1),(b1893,1),(b1822,1),(b438,1),(b2730,1),(b2731,1),(b2732,1),(b2733,1),(b1832,1),(b247,1),(b254,1),(b539,1),(b1993,1),(b2738,1),(b450,1),(b3387,1),(b1856,1)],9),
    ([(b0,229),(b1,59),(b2,34),(b3,29),(b4,15),(b5,10),(b6,9),(b7,4),(b8,5),(b9,9),(b10,4),(b11,3),(b12,1),(b13,4),(b14,1),(b15,5),(b17,5),(b18,5),(b19,1),(b94,1),(b90,4),(b21,1),(b22,2),(b23,2),(b25,1),(b26,1),(b27,1),(b28,4),(b29,1),(b198,1),(b74,1),(b224,2),(b30,1),(b31,1),(b166,1),(b167,1),(b134,1),(b32,1),(b190,1),(b34,2),(b168,1),(b169,1),(b140,1),(b37,1),(b244,1),(b392,1),(b277,2),(b119,2),(b173,1),(b394,1),(b299,1),(b632,1),(b495,1),(b211,1),(b590,1),(b300,1),(b40,2),(b315,2),(b397,1),(b43,1),(b177,1),(b127,1),(b1001,1),(b800,1),(b263,1),(b560,1),(b53,1),(b402,1),(b57,1),(b388,1),(b640,1),(b701,1),(b2001,1),(b264,1),(b60,1),(b65,1),(b479,1),(b1922,1),(b568,1),(b1682,1),(b69,1),(b197,1),(b406,1),(b71,1),(b484,1),(b485,1),(b318,1),(b903,1),(b84,1),(b1325,1),(b2740,1),(b2183,1),(b842,1),(b145,1),(b503,1),(b504,1),(b3071,1),(b3389,1),(b1929,1),(b2744,1),(b2746,1),(b431,1),(b3390,1),(b519,1),(b3072,1),(b3393,1),(b591,1),(b1872,1),(b2011,1),(b1874,1),(b526,1),(b361,1),(b362,1),(b607,1),(b376,1),(b539,1),(b1709,1),(b2750,1),(b3083,1),(b2762,1),(b3090,1),(b3095,1),(b1886,1),(b2768,1)],9),
    ([(b0,216),(b1,76),(b2,42),(b3,28),(b4,15),(b5,8),(b6,7),(b7,7),(b8,6),(b9,1),(b10,6),(b11,2),(b12,4),(b13,3),(b14,4),(b15,3),(b16,1),(b17,6),(b18,1),(b19,3),(b94,2),(b20,2),(b90,1),(b21,1),(b22,1),(b23,1),(b24,1),(b25,3),(b27,1),(b29,3),(b198,1),(b165,1),(b207,2),(b353,1),(b78,1),(b30,1),(b31,2),(b167,1),(b32,1),(b169,2),(b358,1),(b37,1),(b244,1),(b297,1),(b556,1),(b72,1),(b298,1),(b301,1),(b394,1),(b175,1),(b150,2),(b1335,1),(b395,1),(b42,1),(b144,1),(b397,2),(b43,1),(b177,1),(b1451,1),(b446,1),(b1049,1),(b47,1),(b180,1),(b246,2),(b1565,1),(b290,1),(b635,1),(b186,1),(b699,1),(b401,1),(b848,1),(b560,1),(b270,1),(b55,1),(b563,1),(b640,1),(b313,1),(b58,1),(b60,1),(b1923,1),(b265,1),(b194,1),(b1156,1),(b1887,1),(b70,1),(b485,1),(b649,1),(b411,1),(b201,1),(b1952,1),(b2880,1),(b80,1),(b415,1),(b2962,1),(b656,1),(b2196,1),(b3394,1),(b2469,1),(b423,1),(b92,1),(b2752,1),(b3105,1),(b95,1),(b846,1),(b3397,1),(b516,1),(b429,1),(b583,1),(b3398,1),(b670,1),(b3111,1),(b1961,1),(b3112,1),(b431,1),(b2885,1),(b519,1),(b114,1),(b2769,1),(b241,1),(b855,1),(b1935,1),(b2889,1),(b607,1),(b1753,1),(b2754,1),(b3120,1),(b2893,1),(b2896,1),(b3125,1),(b1906,1),(b2776,1)],9),
    ([(b0,236),(b1,66),(b2,29),(b3,19),(b4,9),(b5,9),(b6,7),(b7,4),(b8,7),(b9,4),(b10,5),(b11,3),(b12,3),(b13,4),(b14,6),(b15,2),(b16,2),(b17,2),(b18,3),(b19,2),(b20,3),(b90,2),(b21,1),(b22,1),(b23,1),(b25,1),(b26,3),(b27,1),(b28,1),(b29,1),(b165,2),(b30,1),(b31,1),(b64,3),(b167,1),(b134,1),(b33,1),(b34,2),(b169,1),(b35,1),(b358,1),(b37,1),(b555,1),(b392,1),(b297,1),(b632,1),(b175,1),(b39,1),(b548,1),(b150,1),(b300,1),(b395,1),(b42,1),(b181,1),(b183,1),(b908,1),(b188,1),(b699,1),(b687,1),(b53,1),(b1003,1),(b55,1),(b767,1),(b310,1),(b894,1),(b658,1),(b478,1),(b192,1),(b897,1),(b481,1),(b377,1),(b69,1),(b1423,1),(b2755,1),(b1348,1),(b485,1),(b647,1),(b648,1),(b3399,1),(b2897,1),(b75,1),(b901,1),(b1766,1),(b3132,1),(b838,1),(b2778,1),(b206,1),(b325,1),(b2493,1),(b279,1),(b842,1),(b498,2),(b3261,1),(b2460,1),(b3133,1),(b1927,1),(b2756,1),(b3134,1),(b509,1),(b339,1),(b966,1),(b516,1),(b2902,1),(b918,1),(b2779,1),(b3136,1),(b1891,1),(b670,1),(b1893,1),(b519,1),(b2757,1),(b1934,1),(b1781,1),(b974,1),(b245,1),(b2244,1),(b1586,1),(b1788,1),(b1454,1),(b1790,1),(b2905,1),(b3147,1),(b980,1),(b2912,1),(b2783,1),(b2252,1),(b3280,1),(b3283,1)],9),
    ([(b0,260),(b1,68),(b2,41),(b3,25),(b4,16),(b5,13),(b6,7),(b7,11),(b8,4),(b9,6),(b10,2),(b11,2),(b13,1),(b14,3),(b15,5),(b16,1),(b17,4),(b18,2),(b19,3),(b20,2),(b90,1),(b22,2),(b164,1),(b25,1),(b26,2),(b27,2),(b28,2),(b29,2),(b165,1),(b207,3),(b96,1),(b30,1),(b31,1),(b134,1),(b287,1),(b32,1),(b190,2),(b464,1),(b168,1),(b169,1),(b35,1),(b358,1),(b36,1),(b328,1),(b171,3),(b244,1),(b79,2),(b297,1),(b298,1),(b149,1),(b299,1),(b632,1),(b590,2),(b150,2),(b300,1),(b1335,1),(b144,1),(b258,1),(b1451,1),(b209,1),(b302,1),(b246,1),(b290,1),(b183,1),(b635,1),(b520,1),(b800,1),(b308,1),(b1051,1),(b1096,1),(b745,1),(b57,1),(b610,1),(b564,1),(b311,1),(b58,1),(b2209,1),(b702,1),(b642,1),(b157,1),(b566,1),(b3400,1),(b1922,1),(b2253,1),(b2180,1),(b568,1),(b2784,1),(b406,1),(b1056,1),(b409,1),(b2260,1),(b75,1),(b1100,1),(b326,1),(b1009,1),(b84,1),(b3289,1),(b909,1),(b842,1),(b1813,1),(b3401,1),(b3156,1),(b2785,1),(b1011,1),(b2759,1),(b504,1),(b1928,1),(b2067,1),(b3157,1),(b583,1),(b1929,1),(b3291,1),(b431,1),(b3403,1),(b2942,1),(b680,1),(b1827,1),(b3162,1),(b3404,1),(b2788,1),(b1504,1),(b2948,1),(b2072,1),(b3406,1),(b3298,1),(b2278,1),(b2080,1),(b3305,1),(b3411,1),(b3416,1)],9)]
    911 633231578095884507802137084860756931171299728853054502969675193913257755200404566632260113557257168381554989145867769209380779005176892489095793163333786401411492950269969751303179089305421404765427361070330880682989366002953265052727443756068118655309921700122948971010931932000321202213737606737466611547320056459407623310089103297909482962245338365238612726383374622747111220418656337581171801416328278009153699649152690729402507133262084845978906546547260613297996807141438046752563216709168151861725816643412776279872464588910987099563109568580718876117229581402798671944328364017180603173399815320240577953108969267956384701898621620150990764041058419762464906125864554206841178702389085232892300566677778417767546223933896900514485279232764984484719022379102109696000000000000000000000000000000000000 921 3755923791130561275405881758355788217016227929296743502227627629232339273088948903302807205100675282332054436981332690755494550583904385972390223434699152273338701265001826863923962856579875965377972908510897344079298294076072598124133158785930962859458874993549160012353697283323743382183150303516262559132997609816104249815783117243254430431228789571408446680516126415547321882409070065948873012830868809513649563744475612674134934197129234791278863870300632900364387279618129952432942442431049455521475143285003593047097454521766275829632887801002057205389456184882500664784579384733583751043330676342657693722451326679383440420677673667016866038308726916022973121235526676633312489757885742367537027236002487549268107871614219122078332445334144475694403094374852827407929826963619840000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass921 : Run 921 3755923791130561275405881758355788217016227929296743502227627629232339273088948903302807205100675282332054436981332690755494550583904385972390223434699152273338701265001826863923962856579875965377972908510897344079298294076072598124133158785930962859458874993549160012353697283323743382183150303516262559132997609816104249815783117243254430431228789571408446680516126415547321882409070065948873012830868809513649563744475612674134934197129234791278863870300632900364387279618129952432942442431049455521475143285003593047097454521766275829632887801002057205389456184882500664784579384733583751043330676342657693722451326679383440420677673667016866038308726916022973121235526676633312489757885742367537027236002487549268107871614219122078332445334144475694403094374852827407929826963619840000000000000000000000000000000 931 18833395999635874173373955557879356291683389026800338353316180975157165764595738112279484015691400671616982910001818526196712021022704416068167497597452976170640286077544086095026010588275955449558023962901900851148303205187317651625676699064845098642050371636718306656005186723573831334051294069946025606138272553780709193333277195169124881776870558640545945156534669845432428642211968300520486692369636762804163097879933572992294824679285872541224284703698784746629081857227790230804786348981754585685862434429273969294028402117392941770414119950203682986258366885469436446507975537102305310255362262181715988274924335898228661412838158590813005741922663427567088444312363969033495904634758311447016773676327126304915523940581302111623574368993402600905927511982207378763881927824981297725440000000000000000000000000000000000 :=
  sound [
    ([(b0,241),(b1,76),(b2,31),(b3,36),(b4,9),(b5,12),(b6,12),(b7,8),(b8,8),(b9,4),(b10,7),(b11,4),(b12,3),(b13,3),(b14,4),(b15,2),(b18,3),(b19,2),(b94,2),(b20,1),(b90,1),(b21,1),(b22,1),(b23,2),(b24,1),(b26,3),(b27,2),(b28,1),(b29,1),(b165,1),(b207,4),(b224,1),(b30,1),(b31,1),(b134,1),(b32,1),(b174,1),(b168,1),(b170,1),(b358,1),(b36,1),(b244,1),(b555,1),(b471,1),(b277,1),(b298,2),(b173,1),(b299,1),(b175,1),(b211,1),(b300,1),(b1335,1),(b42,1),(b285,1),(b44,1),(b127,2),(b1565,1),(b2086,1),(b289,1),(b103,1),(b1316,1),(b765,1),(b939,1),(b401,1),(b1950,1),(b270,1),(b891,1),(b1603,1),(b1154,1),(b2789,1),(b658,1),(b640,1),(b2209,1),(b60,1),(b480,1),(b3284,1),(b1861,1),(b69,1),(b1348,1),(b1975,1),(b647,1),(b1952,1),(b1059,1),(b3314,1),(b203,1),(b656,1),(b2960,1),(b82,1),(b958,1),(b3177,1),(b2791,1),(b842,1),(b2093,1),(b1868,1),(b3316,1),(b2094,1),(b227,1),(b1981,1),(b516,1),(b2096,1),(b2963,1),(b1544,1),(b672,1),(b3184,1),(b3417,1),(b721,1),(b3418,1),(b1181,1),(b361,1),(b3420,1),(b1496,1),(b2104,1),(b376,1),(b3423,1),(b3300,1),(b2309,1),(b3323,1),(b3427,1),(b1206,1),(b1515,1),(b3310,1)],9),
    ([(b0,221),(b1,69),(b2,42),(b3,18),(b4,13),(b5,14),(b6,3),(b7,9),(b8,10),(b9,2),(b10,5),(b11,5),(b12,1),(b14,1),(b15,3),(b16,1),(b19,2),(b20,2),(b90,2),(b21,1),(b22,2),(b24,1),(b25,2),(b26,1),(b27,1),(b29,1),(b198,1),(b165,1),(b207,1),(b166,1),(b134,2),(b464,1),(b34,1),(b169,1),(b35,1),(b171,2),(b37,1),(b392,1),(b38,1),(b298,2),(b149,1),(b299,1),(b495,1),(b548,1),(b150,1),(b40,1),(b396,1),(b43,1),(b381,1),(b1049,1),(b289,1),(b54,1),(b941,1),(b183,1),(b635,1),(b520,1),(b699,1),(b306,1),(b1269,1),(b53,1),(b1678,1),(b55,1),(b891,1),(b476,1),(b477,1),(b642,1),(b897,1),(b898,1),(b1221,1),(b2806,1),(b568,1),(b69,1),(b3333,1),(b1792,1),(b70,1),(b317,1),(b1568,1),(b320,1),(b3312,1),(b201,1),(b491,1),(b1100,1),(b838,1),(b2126,1),(b1523,1),(b418,1),(b2091,1),(b2975,1),(b1064,1),(b1889,1),(b92,1),(b3212,1),(b2131,1),(b334,1),(b781,1),(b1280,1),(b3321,1),(b2132,1),(b3322,1),(b583,1),(b1241,1),(b3430,1),(b719,1),(b3431,1),(b1285,1),(b1542,1),(b2330,1),(b2332,1),(b349,1),(b3432,1),(b522,1),(b3433,1),(b1781,1),(b3344,1),(b1548,1),(b368,1),(b1788,1),(b3436,1),(b3437,1),(b1790,1),(b1265,1),(b749,1),(b3226,1),(b3233,1),(b3331,1)],9),
    ([(b0,242),(b1,76),(b2,35),(b3,29),(b4,20),(b5,11),(b6,9),(b7,14),(b8,3),(b9,3),(b10,5),(b11,3),(b12,3),(b13,5),(b14,3),(b15,2),(b17,4),(b18,3),(b19,3),(b94,1),(b20,1),(b21,1),(b164,2),(b25,1),(b26,2),(b27,1),(b28,2),(b165,1),(b207,1),(b224,3),(b30,2),(b31,1),(b64,1),(b167,1),(b134,2),(b32,2),(b169,1),(b35,1),(b37,1),(b244,1),(b392,1),(b297,3),(b556,1),(b301,1),(b632,1),(b300,2),(b472,1),(b396,1),(b1451,1),(b240,1),(b246,1),(b101,1),(b183,1),(b635,2),(b399,1),(b1095,1),(b3438,1),(b1096,1),(b2721,1),(b1154,1),(b745,1),(b769,1),(b610,1),(b640,1),(b264,1),(b60,1),(b2205,1),(b1567,1),(b703,1),(b1271,1),(b195,1),(b568,1),(b1480,1),(b647,1),(b2154,1),(b76,1),(b3335,1),(b903,1),(b80,1),(b2723,1),(b84,1),(b1924,1),(b1813,1),(b1010,1),(b1064,1),(b2348,1),(b3235,1),(b223,1),(b426,1),(b3439,1),(b2728,1),(b585,1),(b3440,1),(b3441,1),(b1012,1),(b1578,1),(b3364,1),(b788,1),(b3442,1),(b3341,1),(b3237,1),(b2730,1),(b2731,1),(b2732,1),(b1827,1),(b2733,1),(b2244,1),(b1214,1),(b1292,1),(b794,1),(b1217,1),(b3241,1),(b1649,1),(b2076,1),(b3245,1),(b2738,1),(b3248,1),(b3353,1),(b2252,1)],9),
    ([(b0,221),(b1,68),(b2,32),(b3,27),(b4,11),(b5,11),(b6,13),(b7,10),(b8,9),(b9,3),(b10,4),(b11,5),(b12,1),(b13,3),(b14,1),(b15,4),(b16,2),(b17,2),(b18,1),(b19,1),(b94,2),(b20,3),(b90,2),(b22,1),(b23,3),(b24,1),(b164,1),(b27,4),(b28,1),(b29,1),(b198,3),(b165,1),(b207,2),(b96,1),(b353,1),(b224,1),(b30,3),(b31,3),(b87,1),(b167,1),(b287,1),(b32,1),(b190,1),(b33,1),(b168,1),(b358,1),(b328,1),(b171,1),(b37,1),(b244,1),(b38,1),(b277,1),(b556,1),(b72,1),(b298,1),(b119,2),(b149,2),(b299,1),(b39,1),(b150,1),(b300,1),(b1335,1),(b363,1),(b40,1),(b41,1),(b42,1),(b44,1),(b45,1),(b127,2),(b246,1),(b289,2),(b101,1),(b183,1),(b184,1),(b235,1),(b699,1),(b1095,1),(b263,1),(b52,1),(b636,1),(b1036,1),(b1052,1),(b658,1),(b640,1),(b476,1),(b58,1),(b2194,1),(b59,1),(b1023,1),(b897,1),(b1922,1),(b1861,1),(b68,1),(b1373,1),(b2260,1),(b2710,1),(b1597,1),(b3443,1),(b3444,1),(b903,1),(b203,1),(b82,1),(b2712,1),(b572,1),(b2090,1),(b3259,1),(b2740,1),(b327,1),(b3445,1),(b497,1),(b1010,1),(b2631,1),(b423,1),(b3361,1),(b1868,1),(b95,1),(b1530,1),(b1381,1),(b102,1),(b2744,1),(b2746,1),(b3362,1),(b2504,1),(b3365,1),(b114,1),(b116,1),(b1781,1),(b2642,1),(b860,1),(b3267,1),(b1692,1),(b1788,1),(b1790,1),(b3272,1),(b3275,1),(b2750,1),(b3169,1),(b2278,1),(b3171,1),(b3176,1)],9),
    ([(b0,260),(b1,71),(b2,36),(b3,21),(b4,18),(b5,13),(b6,12),(b7,11),(b8,6),(b9,3),(b10,4),(b11,5),(b12,4),(b13,3),(b14,3),(b15,2),(b16,2),(b17,4),(b18,2),(b19,2),(b20,3),(b90,2),(b22,4),(b24,3),(b164,1),(b25,1),(b26,2),(b27,1),(b28,3),(b29,1),(b165,3),(b207,3),(b30,1),(b166,2),(b167,1),(b134,1),(b168,2),(b169,2),(b170,2),(b35,1),(b36,1),(b297,1),(b393,1),(b119,1),(b173,1),(b299,2),(b175,1),(b300,1),(b42,1),(b1451,1),(b246,2),(b289,1),(b304,1),(b635,1),(b188,1),(b977,1),(b699,1),(b399,1),(b848,1),(b1096,1),(b2721,1),(b53,1),(b270,1),(b505,1),(b702,1),(b2205,1),(b566,1),(b770,1),(b405,1),(b197,1),(b3285,1),(b648,1),(b320,1),(b2664,1),(b412,1),(b859,1),(b653,2),(b3379,1),(b1101,1),(b80,1),(b2723,1),(b3286,1),(b205,1),(b2531,1),(b206,1),(b3446,1),(b3288,1),(b83,1),(b572,1),(b208,1),(b1813,1),(b498,1),(b2469,1),(b1889,1),(b503,1),(b2752,1),(b227,1),(b2728,1),(b3179,1),(b3181,1),(b3380,1),(b3185,1),(b591,1),(b122,1),(b2557,1),(b1013,1),(b2730,1),(b2731,1),(b526,1),(b3187,1),(b2569,1),(b3296,1),(b2732,1),(b1827,1),(b2733,1),(b1496,1),(b795,1),(b613,1),(b3189,1),(b2754,1),(b2309,1),(b2738,1),(b1515,1)],9),
    ([(b0,209),(b1,46),(b2,35),(b3,32),(b4,12),(b5,15),(b6,6),(b7,7),(b8,7),(b9,3),(b10,6),(b11,4),(b12,1),(b13,3),(b14,3),(b15,3),(b16,1),(b18,1),(b94,2),(b20,2),(b22,3),(b23,1),(b25,2),(b26,1),(b27,2),(b28,1),(b29,1),(b198,1),(b74,1),(b353,2),(b224,1),(b30,1),(b87,2),(b166,2),(b167,1),(b134,1),(b32,1),(b174,1),(b33,1),(b168,1),(b297,1),(b277,1),(b298,1),(b119,1),(b548,1),(b144,1),(b43,1),(b178,1),(b44,1),(b209,1),(b302,1),(b127,3),(b289,1),(b125,1),(b103,1),(b184,1),(b263,1),(b1079,1),(b816,1),(b891,1),(b2372,1),(b1154,1),(b563,1),(b388,1),(b475,1),(b311,1),(b313,1),(b832,1),(b702,1),(b2578,1),(b62,1),(b1319,1),(b566,1),(b1922,1),(b3284,1),(b1861,1),(b3190,1),(b1221,1),(b482,1),(b568,1),(b1723,1),(b2755,1),(b317,1),(b318,1),(b319,1),(b649,1),(b570,1),(b3313,1),(b77,1),(b2579,1),(b493,1),(b653,1),(b80,1),(b82,1),(b1523,1),(b958,1),(b325,1),(b2493,1),(b1924,1),(b2740,1),(b3191,1),(b215,1),(b1868,1),(b2756,1),(b3318,1),(b334,1),(b582,1),(b229,1),(b2568,1),(b1736,1),(b3192,1),(b966,1),(b3389,1),(b918,1),(b2744,1),(b2746,1),(b851,1),(b1542,1),(b2330,1),(b2332,1),(b672,1),(b1893,1),(b2757,1),(b237,1),(b3193,1),(b1548,1),(b694,1),(b368,1),(b734,1),(b1758,1),(b2750,1),(b741,1),(b3300,1),(b2402,1),(b3310,1)],9),
    ([(b0,256),(b1,98),(b2,47),(b3,33),(b4,19),(b5,8),(b6,11),(b7,7),(b8,9),(b9,2),(b10,8),(b11,2),(b12,5),(b13,6),(b15,3),(b16,3),(b17,1),(b18,3),(b19,3),(b94,2),(b90,1),(b21,1),(b164,1),(b26,1),(b27,4),(b28,2),(b198,1),(b165,2),(b30,1),(b31,1),(b166,1),(b167,2),(b134,1),(b32,1),(b33,1),(b35,4),(b244,1),(b555,2),(b392,1),(b38,1),(b277,1),(b556,2),(b119,1),(b394,1),(b179,1),(b135,1),(b590,1),(b150,1),(b472,1),(b363,1),(b40,1),(b41,1),(b144,1),(b45,1),(b46,1),(b246,1),(b181,1),(b101,1),(b183,1),(b184,1),(b2449,1),(b50,1),(b306,1),(b834,1),(b687,1),(b474,1),(b53,1),(b270,1),(b767,1),(b891,1),(b640,1),(b157,1),(b1567,1),(b2687,1),(b1023,1),(b192,1),(b643,1),(b898,1),(b68,1),(b69,2),(b406,1),(b3334,1),(b314,1),(b3312,1),(b772,1),(b77,1),(b706,1),(b3196,1),(b2815,1),(b708,1),(b1226,1),(b909,1),(b2348,1),(b1889,1),(b3447,1),(b1230,1),(b1770,1),(b2759,1),(b1231,1),(b2752,1),(b1232,1),(b504,1),(b1233,1),(b714,1),(b229,1),(b3321,1),(b1240,1),(b3322,1),(b1929,1),(b719,1),(b2691,1),(b1243,1),(b1777,1),(b783,1),(b1578,1),(b2818,1),(b116,1),(b2693,1),(b3197,1),(b1013,1),(b2422,1),(b2820,1),(b2424,1),(b730,1),(b245,1),(b247,1),(b2754,1),(b3331,1)],9),
    ([(b0,233),(b1,69),(b2,30),(b3,15),(b4,15),(b5,10),(b6,11),(b7,7),(b8,6),(b9,4),(b10,8),(b11,3),(b12,5),(b13,5),(b14,2),(b15,1),(b17,4),(b18,3),(b19,1),(b94,1),(b90,3),(b21,2),(b24,1),(b164,2),(b25,2),(b27,2),(b28,2),(b198,1),(b207,1),(b96,1),(b353,1),(b30,1),(b31,1),(b87,1),(b167,2),(b134,1),(b287,1),(b32,2),(b168,1),(b169,1),(b170,1),(b35,2),(b36,2),(b171,2),(b244,1),(b555,1),(b79,1),(b298,1),(b299,1),(b495,1),(b548,1),(b300,2),(b40,1),(b285,2),(b396,1),(b177,1),(b178,1),(b46,1),(b127,1),(b112,1),(b872,1),(b183,1),(b699,1),(b782,1),(b249,1),(b308,1),(b765,2),(b401,1),(b52,1),(b1051,1),(b53,1),(b658,1),(b496,1),(b2194,1),(b642,1),(b66,1),(b192,1),(b897,1),(b970,1),(b1480,1),(b199,1),(b1272,1),(b1273,1),(b2755,1),(b1807,1),(b1952,1),(b491,1),(b1597,1),(b773,1),(b1100,1),(b3335,1),(b493,1),(b1598,1),(b774,1),(b203,1),(b80,1),(b326,1),(b208,1),(b1924,1),(b2714,1),(b576,1),(b2170,1),(b2824,1),(b3448,1),(b2756,1),(b3449,1),(b220,1),(b227,1),(b1281,1),(b1239,1),(b1283,1),(b1891,1),(b2825,1),(b3450,1),(b2757,1),(b3341,1),(b2433,1),(b1111,1),(b2569,1),(b362,1),(b932,1),(b1607,1),(b3451,1),(b1616,1),(b1658,1),(b3353,1),(b3455,1),(b1668,1),(b1676,1)],9),
    ([(b0,224),(b1,66),(b2,31),(b3,19),(b4,13),(b5,19),(b6,13),(b7,5),(b8,4),(b9,4),(b10,3),(b11,6),(b12,4),(b13,3),(b15,3),(b17,6),(b18,1),(b19,3),(b94,3),(b20,2),(b90,2),(b22,3),(b23,1),(b164,2),(b25,3),(b26,1),(b27,2),(b28,1),(b29,1),(b198,2),(b74,1),(b165,2),(b96,1),(b78,1),(b224,1),(b30,4),(b167,1),(b33,2),(b36,1),(b244,1),(b555,1),(b297,1),(b277,1),(b556,2),(b393,1),(b72,1),(b301,1),(b173,1),(b394,1),(b299,1),(b175,1),(b39,1),(b300,3),(b395,1),(b472,1),(b41,1),(b42,2),(b396,1),(b248,1),(b381,1),(b177,1),(b47,1),(b698,1),(b183,1),(b184,1),(b187,1),(b52,1),(b1269,1),(b402,1),(b309,1),(b1153,1),(b1112,1),(b1154,1),(b312,1),(b2578,1),(b62,1),(b66,1),(b1023,1),(b192,1),(b69,1),(b3456,1),(b992,1),(b483,1),(b485,1),(b317,1),(b487,1),(b318,1),(b320,1),(b2579,1),(b1323,1),(b203,1),(b415,1),(b82,1),(b1632,1),(b909,1),(b2183,1),(b1637,1),(b576,1),(b2170,1),(b3457,1),(b3361,1),(b2759,1),(b3458,1),(b1928,1),(b508,1),(b3459,1),(b1331,1),(b2831,1),(b429,1),(b583,1),(b3362,1),(b3461,1),(b968,1),(b3365,1),(b1893,1),(b519,1),(b1688,1),(b3462,1),(b2436,1),(b1643,1),(b1695,1),(b1214,1),(b3464,1),(b1217,1),(b1711,1),(b3467,1),(b1715,1),(b1512,1),(b3469,1),(b1722,1)],9),
    ([(b0,245),(b1,84),(b2,39),(b3,29),(b4,14),(b5,11),(b6,7),(b7,9),(b8,5),(b9,3),(b10,4),(b11,3),(b12,5),(b13,4),(b14,3),(b15,2),(b17,1),(b18,2),(b19,3),(b94,1),(b20,1),(b90,1),(b21,1),(b22,2),(b24,1),(b164,1),(b26,1),(b27,2),(b29,1),(b165,1),(b224,1),(b31,2),(b166,2),(b287,1),(b32,2),(b190,1),(b169,1),(b170,1),(b35,3),(b358,1),(b36,2),(b171,2),(b471,1),(b297,3),(b38,1),(b277,1),(b298,1),(b119,1),(b173,1),(b149,1),(b632,1),(b39,2),(b211,1),(b150,2),(b300,1),(b501,1),(b40,3),(b42,1),(b315,1),(b396,1),(b44,1),(b410,1),(b302,1),(b127,1),(b181,1),(b551,1),(b183,1),(b1002,1),(b765,1),(b53,1),(b416,1),(b787,1),(b562,1),(b57,1),(b658,1),(b476,1),(b58,1),(b1733,1),(b59,1),(b1922,1),(b69,1),(b1372,1),(b992,1),(b1373,1),(b647,1),(b320,1),(b3470,1),(b491,1),(b653,1),(b3471,1),(b3379,1),(b1728,1),(b1729,1),(b2347,1),(b2196,1),(b657,1),(b3472,1),(b84,1),(b2183,1),(b1010,1),(b3473,1),(b3474,1),(b3475,1),(b1732,1),(b3448,1),(b2067,1),(b227,1),(b509,1),(b1738,1),(b966,1),(b1381,1),(b3476,1),(b583,1),(b1929,1),(b1012,1),(b3477,1),(b3380,1),(b1686,1),(b3478,1),(b239,1),(b2557,1),(b1013,1),(b522,1),(b445,1),(b1744,1),(b1747,1),(b3479,1),(b1454,1),(b2072,1),(b1557,1),(b1762,1),(b2080,1),(b3483,1),(b3486,1)],9)]
    921 3755923791130561275405881758355788217016227929296743502227627629232339273088948903302807205100675282332054436981332690755494550583904385972390223434699152273338701265001826863923962856579875965377972908510897344079298294076072598124133158785930962859458874993549160012353697283323743382183150303516262559132997609816104249815783117243254430431228789571408446680516126415547321882409070065948873012830868809513649563744475612674134934197129234791278863870300632900364387279618129952432942442431049455521475143285003593047097454521766275829632887801002057205389456184882500664784579384733583751043330676342657693722451326679383440420677673667016866038308726916022973121235526676633312489757885742367537027236002487549268107871614219122078332445334144475694403094374852827407929826963619840000000000000000000000000000000 931 18833395999635874173373955557879356291683389026800338353316180975157165764595738112279484015691400671616982910001818526196712021022704416068167497597452976170640286077544086095026010588275955449558023962901900851148303205187317651625676699064845098642050371636718306656005186723573831334051294069946025606138272553780709193333277195169124881776870558640545945156534669845432428642211968300520486692369636762804163097879933572992294824679285872541224284703698784746629081857227790230804786348981754585685862434429273969294028402117392941770414119950203682986258366885469436446507975537102305310255362262181715988274924335898228661412838158590813005741922663427567088444312363969033495904634758311447016773676327126304915523940581302111623574368993402600905927511982207378763881927824981297725440000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass931 : Run 931 18833395999635874173373955557879356291683389026800338353316180975157165764595738112279484015691400671616982910001818526196712021022704416068167497597452976170640286077544086095026010588275955449558023962901900851148303205187317651625676699064845098642050371636718306656005186723573831334051294069946025606138272553780709193333277195169124881776870558640545945156534669845432428642211968300520486692369636762804163097879933572992294824679285872541224284703698784746629081857227790230804786348981754585685862434429273969294028402117392941770414119950203682986258366885469436446507975537102305310255362262181715988274924335898228661412838158590813005741922663427567088444312363969033495904634758311447016773676327126304915523940581302111623574368993402600905927511982207378763881927824981297725440000000000000000000000000000000000 941 111246712873482426419851346543605483330777845754737635394466187573833133890533822319399581360934176245410896273643338430972068903885103354917487876452060944322260035313460877398003242449932754444845607506840284997922342190183736142245531868162740134609336619631323128635730955633171350665471499731689116285097556861295316907706950351291561120133053036504598247834678938307528349191708688754305461573200033365635744838053020284916124148321641343576609329117174605663271113319805031699812923705723968167005832312846274365878163041114574095355806751552065425879863889279610073553577130534526727266213608206277635971714851200792300101871397206574948134785317997541008364740607187518721328133467382950885922391747206227679204002436780051770167577684314017209188777951046695958985115221116551638785458176000000000000000000000000000000000000000 :=
  sound [
    ([(b0,217),(b1,80),(b2,34),(b3,23),(b4,15),(b5,13),(b6,6),(b7,11),(b8,4),(b9,2),(b10,10),(b11,3),(b12,3),(b13,4),(b14,6),(b15,1),(b16,1),(b17,2),(b18,2),(b19,3),(b20,3),(b90,3),(b22,2),(b24,1),(b164,2),(b28,1),(b29,2),(b198,2),(b165,2),(b207,2),(b353,1),(b30,4),(b31,2),(b167,1),(b32,3),(b33,2),(b464,1),(b169,1),(b171,2),(b79,2),(b556,1),(b298,1),(b301,1),(b119,1),(b149,1),(b394,1),(b175,1),(b39,1),(b590,1),(b300,2),(b354,1),(b764,1),(b177,1),(b258,1),(b44,1),(b246,1),(b2086,1),(b698,1),(b49,1),(b752,1),(b399,1),(b820,1),(b52,1),(b1207,1),(b270,1),(b767,1),(b1764,1),(b1052,1),(b745,1),(b1300,1),(b658,1),(b388,1),(b58,1),(b259,1),(b2063,1),(b60,1),(b642,1),(b679,1),(b67,1),(b1806,1),(b69,1),(b1348,1),(b317,1),(b647,1),(b1725,1),(b2324,1),(b1455,1),(b1952,1),(b1169,1),(b77,1),(b2087,1),(b3443,1),(b493,1),(b80,1),(b494,1),(b2196,1),(b1570,1),(b83,1),(b572,1),(b1524,1),(b842,1),(b86,1),(b2093,1),(b1574,1),(b95,1),(b2843,1),(b2094,1),(b98,1),(b1773,1),(b2568,1),(b3389,1),(b2096,1),(b585,1),(b106,1),(b1780,1),(b431,1),(b2844,1),(b111,1),(b114,1),(b120,1),(b124,1),(b2100,1),(b677,1),(b2334,1),(b1786,1),(b2104,1),(b2370,1),(b1504,1),(b2908,1),(b2848,1),(b3490,1),(b2852,1),(b2917,1)],9),
    ([(b0,222),(b1,81),(b2,34),(b3,35),(b4,13),(b5,27),(b6,10),(b7,6),(b8,6),(b9,7),(b10,7),(b11,4),(b12,2),(b13,3),(b14,1),(b15,2),(b16,3),(b17,4),(b18,2),(b19,1),(b94,3),(b20,1),(b90,1),(b22,3),(b164,1),(b25,1),(b26,1),(b27,3),(b29,2),(b165,1),(b207,1),(b96,1),(b224,1),(b30,4),(b87,1),(b167,2),(b134,2),(b33,1),(b464,1),(b34,1),(b169,1),(b170,1),(b36,1),(b37,1),(b79,2),(b225,1),(b297,1),(b556,1),(b393,1),(b298,1),(b173,2),(b149,2),(b299,1),(b175,1),(b211,1),(b548,1),(b48,1),(b501,1),(b1335,1),(b41,2),(b557,1),(b42,1),(b248,1),(b381,1),(b178,1),(b686,1),(b44,1),(b183,1),(b187,1),(b188,1),(b306,1),(b1316,1),(b1763,1),(b636,1),(b350,1),(b767,1),(b658,1),(b702,1),(b60,1),(b2156,1),(b1220,1),(b1923,1),(b2371,1),(b3491,1),(b1627,1),(b485,1),(b1223,1),(b648,1),(b200,1),(b1809,1),(b653,1),(b2125,1),(b2346,1),(b2347,1),(b656,1),(b2126,1),(b206,1),(b958,1),(b2862,1),(b2863,1),(b2864,1),(b2131,1),(b219,1),(b226,1),(b2373,1),(b227,1),(b516,1),(b2132,1),(b1242,1),(b3492,1),(b231,1),(b2867,1),(b431,1),(b1544,1),(b672,1),(b2938,1),(b519,1),(b2939,1),(b2940,1),(b239,1),(b1013,1),(b1824,1),(b1935,1),(b723,1),(b447,1),(b2794,1),(b680,1),(b449,1),(b2878,1),(b1267,1),(b463,1),(b470,1)],9),
    ([(b0,234),(b1,73),(b2,45),(b3,28),(b4,14),(b5,10),(b6,6),(b7,5),(b8,4),(b9,3),(b10,5),(b11,8),(b12,5),(b13,3),(b14,3),(b15,1),(b16,2),(b18,2),(b19,3),(b94,1),(b20,5),(b90,6),(b22,4),(b23,1),(b24,1),(b25,2),(b27,1),(b28,1),(b29,1),(b198,2),(b30,1),(b31,2),(b64,1),(b166,1),(b167,1),(b134,2),(b32,3),(b174,1),(b190,1),(b34,1),(b358,2),(b171,1),(b37,1),(b79,1),(b297,1),(b277,1),(b172,1),(b393,1),(b298,3),(b119,1),(b150,1),(b300,2),(b395,1),(b40,1),(b42,1),(b764,1),(b1149,1),(b209,1),(b127,1),(b112,1),(b181,1),(b872,1),(b634,1),(b551,1),(b303,1),(b304,1),(b635,2),(b1316,1),(b400,1),(b848,1),(b52,1),(b1051,1),(b2637,1),(b1857,1),(b311,1),(b259,1),(b478,1),(b642,1),(b1923,1),(b1271,1),(b898,1),(b1056,1),(b317,1),(b1568,1),(b1455,1),(b493,1),(b903,1),(b3493,1),(b3494,1),(b656,1),(b82,1),(b958,1),(b1864,1),(b2566,1),(b1010,1),(b499,1),(b502,1),(b779,1),(b332,1),(b1378,1),(b3495,1),(b2883,1),(b510,1),(b516,1),(b1282,1),(b719,1),(b347,1),(b3496,1),(b1012,1),(b784,1),(b786,1),(b3497,1),(b672,1),(b1893,1),(b721,1),(b239,1),(b1935,1),(b528,1),(b531,1),(b2888,1),(b1290,1),(b3498,1),(b799,1),(b1791,1),(b3499,1),(b2577,1),(b554,1),(b3503,1),(b3508,1)],9),
    ([(b0,223),(b1,72),(b2,36),(b3,24),(b4,16),(b5,16),(b6,9),(b7,14),(b8,8),(b9,4),(b10,6),(b11,4),(b12,1),(b13,4),(b14,3),(b15,2),(b16,3),(b18,3),(b94,2),(b20,3),(b90,1),(b21,2),(b23,1),(b24,2),(b164,1),(b25,1),(b26,1),(b27,3),(b28,1),(b29,2),(b198,2),(b165,1),(b207,2),(b96,1),(b224,1),(b30,2),(b31,2),(b166,2),(b167,3),(b134,1),(b34,1),(b439,1),(b244,1),(b297,1),(b556,1),(b301,1),(b119,1),(b173,1),(b394,1),(b179,1),(b211,1),(b300,2),(b395,1),(b472,1),(b41,1),(b366,1),(b285,1),(b396,1),(b44,1),(b240,1),(b47,1),(b559,1),(b829,1),(b185,1),(b782,1),(b1317,1),(b52,1),(b561,1),(b350,1),(b1052,1),(b1361,1),(b658,1),(b1365,1),(b259,1),(b642,1),(b566,1),(b404,1),(b985,1),(b2371,1),(b1806,1),(b835,1),(b2035,1),(b485,1),(b2143,1),(b1321,1),(b837,1),(b903,1),(b415,1),(b91,1),(b3509,1),(b1427,1),(b422,1),(b3511,1),(b1328,1),(b3512,1),(b1525,1),(b578,1),(b1815,1),(b781,1),(b582,1),(b3513,1),(b3514,1),(b227,1),(b847,1),(b1929,1),(b719,1),(b588,1),(b1822,1),(b2585,1),(b1823,1),(b1687,1),(b1013,1),(b594,1),(b595,1),(b1825,1),(b974,1),(b677,1),(b3516,1),(b2587,1),(b1836,1),(b3517,1),(b2155,1),(b2474,1),(b980,1),(b3525,1),(b3532,1),(b3540,1)],9),
    ([(b0,228),(b1,90),(b2,32),(b3,20),(b4,18),(b5,13),(b6,11),(b7,7),(b8,6),(b9,7),(b10,9),(b11,4),(b12,6),(b13,7),(b14,1),(b15,1),(b16,1),(b17,4),(b18,2),(b19,1),(b94,2),(b20,3),(b90,2),(b22,2),(b23,1),(b24,1),(b25,1),(b26,3),(b27,2),(b198,1),(b74,2),(b165,1),(b96,1),(b224,1),(b30,2),(b87,1),(b64,1),(b167,3),(b287,1),(b32,1),(b174,1),(b34,1),(b169,2),(b35,1),(b140,1),(b36,1),(b171,1),(b298,1),(b173,1),(b179,1),(b299,2),(b211,1),(b150,1),(b472,1),(b41,1),(b396,1),(b381,1),(b246,1),(b698,1),(b182,1),(b872,1),(b939,1),(b400,1),(b52,1),(b1051,1),(b474,1),(b53,1),(b638,1),(b1052,1),(b2101,1),(b475,1),(b3068,1),(b58,1),(b702,1),(b1155,1),(b479,1),(b703,1),(b192,1),(b643,1),(b898,1),(b645,1),(b3327,1),(b317,1),(b487,1),(b648,1),(b489,1),(b1952,1),(b1099,1),(b77,1),(b493,1),(b3541,1),(b1102,1),(b3542,1),(b1569,1),(b1009,1),(b1865,1),(b3543,1),(b662,1),(b1866,1),(b145,1),(b1011,1),(b423,1),(b1735,1),(b1870,1),(b583,1),(b2504,1),(b431,1),(b2591,1),(b349,1),(b3544,1),(b723,1),(b3545,1),(b2163,1),(b245,1),(b734,1),(b1120,1),(b3548,1),(b3551,1),(b3554,1),(b2513,1),(b741,1),(b1026,1),(b1203,1),(b3557,1),(b1147,1),(b1206,1),(b3562,1)],9),
    ([(b0,227),(b1,80),(b2,35),(b3,21),(b4,17),(b5,8),(b6,7),(b7,10),(b8,5),(b9,6),(b10,7),(b11,2),(b12,4),(b13,2),(b14,3),(b15,4),(b16,1),(b17,1),(b18,2),(b19,1),(b94,2),(b20,1),(b21,3),(b22,2),(b23,4),(b24,1),(b164,1),(b26,3),(b27,1),(b28,2),(b198,2),(b74,1),(b207,1),(b30,1),(b87,1),(b64,1),(b166,1),(b134,2),(b439,2),(b35,1),(b36,2),(b244,1),(b297,1),(b119,1),(b173,1),(b175,1),(b590,1),(b354,1),(b285,1),(b209,1),(b47,1),(b698,1),(b49,1),(b183,1),(b635,1),(b2039,1),(b520,1),(b50,1),(b1399,1),(b308,1),(b864,1),(b820,1),(b766,1),(b53,1),(b665,1),(b562,1),(b767,1),(b816,1),(b1052,1),(b702,1),(b60,1),(b1155,1),(b192,1),(b898,1),(b1221,1),(b770,1),(b2530,1),(b69,1),(b3563,1),(b647,1),(b772,1),(b1059,1),(b3565,1),(b80,1),(b2531,1),(b1062,1),(b82,1),(b905,1),(b958,1),(b325,1),(b326,1),(b498,1),(b1066,1),(b2170,1),(b1170,1),(b426,1),(b2594,1),(b510,1),(b3566,1),(b516,1),(b517,1),(b2671,1),(b1175,1),(b783,1),(b786,1),(b672,1),(b1893,1),(b2167,1),(b591,1),(b2672,1),(b726,1),(b3568,1),(b1186,1),(b1262,1),(b3570,1),(b3573,1),(b1294,1),(b1265,1),(b3575,1),(b613,1),(b2678,1),(b3579,1),(b2402,1),(b3583,1),(b2686,1)],9),
    ([(b0,225),(b1,112),(b2,38),(b3,14),(b4,6),(b5,20),(b6,11),(b7,7),(b8,11),(b9,2),(b10,7),(b11,5),(b12,2),(b13,3),(b14,2),(b15,1),(b17,1),(b18,3),(b19,5),(b94,1),(b20,3),(b90,1),(b21,2),(b22,1),(b23,1),(b164,1),(b25,3),(b26,1),(b28,1),(b198,1),(b165,2),(b207,1),(b96,1),(b353,2),(b64,1),(b166,1),(b167,1),(b134,2),(b287,1),(b32,1),(b174,1),(b33,1),(b168,1),(b169,1),(b37,2),(b244,1),(b79,1),(b392,1),(b298,1),(b149,2),(b632,1),(b495,1),(b176,1),(b211,1),(b548,1),(b590,1),(b300,1),(b472,1),(b40,1),(b697,1),(b42,1),(b177,1),(b178,1),(b45,1),(b829,1),(b1315,1),(b551,1),(b184,1),(b635,1),(b185,1),(b520,1),(b307,1),(b765,1),(b766,1),(b1096,1),(b53,1),(b830,2),(b886,1),(b60,1),(b66,1),(b1220,1),(b68,1),(b197,1),(b406,1),(b1223,1),(b649,1),(b1224,1),(b570,1),(b3584,1),(b903,1),(b203,1),(b3336,1),(b2183,1),(b842,1),(b497,1),(b1276,1),(b3585,1),(b503,1),(b3337,1),(b3338,1),(b1612,1),(b1329,1),(b229,1),(b511,1),(b3586,1),(b230,1),(b3339,1),(b966,1),(b1490,1),(b1929,1),(b1242,1),(b3340,1),(b719,1),(b1891,1),(b107,1),(b1248,1),(b3588,1),(b116,1),(b237,1),(b526,1),(b2422,1),(b1181,1),(b3348,1),(b2424,1),(b694,1),(b2695,1),(b1292,1),(b3349,1),(b3592,1),(b2702,1),(b1267,1),(b3597,1),(b2709,1)],9),
    ([(b0,229),(b1,69),(b2,38),(b3,27),(b4,16),(b5,10),(b6,9),(b7,7),(b8,5),(b9,4),(b10,5),(b11,7),(b12,4),(b13,10),(b14,3),(b15,4),(b17,5),(b18,4),(b19,1),(b94,1),(b20,5),(b90,4),(b24,1),(b164,2),(b25,1),(b26,1),(b28,2),(b29,1),(b207,3),(b30,2),(b31,2),(b287,4),(b32,1),(b169,2),(b35,1),(b140,1),(b36,1),(b37,1),(b244,1),(b555,1),(b297,1),(b277,1),(b172,1),(b298,1),(b299,1),(b632,1),(b300,1),(b557,1),(b144,1),(b396,1),(b397,1),(b178,1),(b1149,1),(b127,1),(b1565,1),(b183,1),(b635,1),(b185,1),(b620,1),(b249,1),(b687,1),(b939,1),(b1639,1),(b848,1),(b52,1),(b563,1),(b1318,1),(b313,1),(b58,1),(b702,2),(b2070,1),(b1319,1),(b679,1),(b192,2),(b1271,1),(b568,1),(b314,1),(b2409,1),(b487,1),(b320,1),(b1952,1),(b654,1),(b1375,1),(b3355,1),(b3356,1),(b903,1),(b3598,1),(b2196,1),(b1324,1),(b708,1),(b2713,1),(b208,1),(b3357,1),(b1010,1),(b3359,1),(b1326,1),(b3599,1),(b2714,1),(b1327,1),(b2170,1),(b95,1),(b1928,1),(b1530,1),(b3600,1),(b714,1),(b1531,1),(b1282,1),(b102,1),(b1241,1),(b1332,1),(b3601,1),(b3139,1),(b2718,1),(b672,1),(b3367,1),(b2433,1),(b3603,1),(b242,1),(b1336,1),(b1290,1),(b807,1),(b1345,1),(b1352,1),(b2720,1),(b3615,1)],9),
    ([(b0,236),(b1,61),(b2,40),(b3,21),(b4,19),(b5,13),(b6,9),(b7,11),(b8,8),(b9,3),(b10,4),(b11,3),(b12,2),(b13,2),(b14,4),(b15,2),(b17,2),(b19,3),(b20,5),(b90,2),(b21,1),(b22,2),(b23,2),(b24,2),(b25,1),(b26,3),(b27,2),(b28,2),(b29,3),(b198,1),(b165,1),(b78,1),(b30,2),(b32,1),(b33,1),(b140,1),(b328,1),(b37,1),(b244,2),(b555,1),(b392,1),(b471,1),(b277,2),(b301,1),(b173,1),(b394,1),(b495,1),(b175,1),(b150,1),(b300,2),(b354,1),(b285,1),(b397,1),(b686,1),(b209,1),(b45,1),(b47,1),(b246,1),(b183,1),(b185,1),(b188,1),(b1317,1),(b1437,1),(b467,1),(b309,1),(b562,1),(b767,1),(b640,1),(b886,1),(b62,1),(b63,1),(b192,1),(b1244,1),(b770,1),(b197,1),(b1371,1),(b2035,1),(b1424,1),(b3616,1),(b1321,1),(b1629,1),(b859,1),(b774,1),(b2880,1),(b1376,1),(b203,1),(b415,1),(b205,1),(b325,1),(b907,1),(b3617,1),(b2183,1),(b85,1),(b960,1),(b1377,1),(b1328,1),(b2725,1),(b423,1),(b2727,1),(b846,1),(b3618,1),(b97,1),(b3621,1),(b966,1),(b583,1),(b719,1),(b3624,1),(b1961,1),(b110,1),(b3625,1),(b2885,1),(b3627,1),(b3629,1),(b855,1),(b2436,1),(b242,1),(b1389,1),(b2889,1),(b1214,1),(b3630,1),(b3633,1),(b795,1),(b2735,1),(b1217,1),(b1398,1),(b2893,1),(b807,1),(b3636,1),(b2896,1),(b1206,1)],9),
    ([(b0,201),(b1,80),(b2,44),(b3,29),(b4,13),(b5,8),(b6,6),(b7,8),(b8,9),(b9,4),(b10,3),(b12,1),(b13,4),(b14,2),(b15,1),(b16,1),(b17,6),(b18,2),(b19,4),(b20,2),(b90,2),(b21,3),(b22,2),(b23,3),(b27,2),(b28,2),(b29,2),(b198,2),(b74,1),(b165,1),(b96,1),(b353,1),(b78,1),(b30,1),(b31,1),(b64,1),(b166,1),(b167,1),(b190,1),(b33,1),(b168,1),(b169,1),(b140,1),(b171,1),(b79,1),(b225,1),(b297,1),(b38,2),(b298,2),(b119,1),(b299,1),(b39,1),(b176,1),(b300,1),(b41,1),(b42,1),(b396,2),(b381,1),(b446,1),(b44,1),(b410,1),(b1049,1),(b551,1),(b184,1),(b520,1),(b699,1),(b800,1),(b834,1),(b939,1),(b1417,1),(b52,1),(b1003,1),(b894,1),(b658,1),(b3637,1),(b564,1),(b313,1),(b59,1),(b832,1),(b60,1),(b642,1),(b63,1),(b479,1),(b1221,1),(b704,1),(b69,2),(b406,1),(b2035,1),(b407,1),(b1373,2),(b484,1),(b647,1),(b320,1),(b2897,1),(b901,1),(b201,1),(b1100,1),(b957,1),(b838,1),(b203,1),(b80,1),(b2196,1),(b958,1),(b1429,1),(b85,1),(b498,1),(b3401,1),(b2741,1),(b3638,1),(b423,1),(b1434,1),(b97,1),(b229,1),(b1381,1),(b2902,1),(b2747,1),(b851,1),(b110,1),(b1440,1),(b672,1),(b349,1),(b237,1),(b3640,1),(b3641,1),(b3403,1),(b1111,1),(b1339,1),(b539,1),(b1456,1),(b2905,1),(b1265,1),(b3406,1),(b2912,1),(b3642,1),(b1357,1),(b3411,1),(b3416,1)],9)]
    931 18833395999635874173373955557879356291683389026800338353316180975157165764595738112279484015691400671616982910001818526196712021022704416068167497597452976170640286077544086095026010588275955449558023962901900851148303205187317651625676699064845098642050371636718306656005186723573831334051294069946025606138272553780709193333277195169124881776870558640545945156534669845432428642211968300520486692369636762804163097879933572992294824679285872541224284703698784746629081857227790230804786348981754585685862434429273969294028402117392941770414119950203682986258366885469436446507975537102305310255362262181715988274924335898228661412838158590813005741922663427567088444312363969033495904634758311447016773676327126304915523940581302111623574368993402600905927511982207378763881927824981297725440000000000000000000000000000000000 941 111246712873482426419851346543605483330777845754737635394466187573833133890533822319399581360934176245410896273643338430972068903885103354917487876452060944322260035313460877398003242449932754444845607506840284997922342190183736142245531868162740134609336619631323128635730955633171350665471499731689116285097556861295316907706950351291561120133053036504598247834678938307528349191708688754305461573200033365635744838053020284916124148321641343576609329117174605663271113319805031699812923705723968167005832312846274365878163041114574095355806751552065425879863889279610073553577130534526727266213608206277635971714851200792300101871397206574948134785317997541008364740607187518721328133467382950885922391747206227679204002436780051770167577684314017209188777951046695958985115221116551638785458176000000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass941 : Run 941 111246712873482426419851346543605483330777845754737635394466187573833133890533822319399581360934176245410896273643338430972068903885103354917487876452060944322260035313460877398003242449932754444845607506840284997922342190183736142245531868162740134609336619631323128635730955633171350665471499731689116285097556861295316907706950351291561120133053036504598247834678938307528349191708688754305461573200033365635744838053020284916124148321641343576609329117174605663271113319805031699812923705723968167005832312846274365878163041114574095355806751552065425879863889279610073553577130534526727266213608206277635971714851200792300101871397206574948134785317997541008364740607187518721328133467382950885922391747206227679204002436780051770167577684314017209188777951046695958985115221116551638785458176000000000000000000000000000000000000000 951 689694008150895434292903263476266364583263074856848172629210008173822846925166222295756885393340896512423728490132427434985085603951825039534650732720374169994471621449903128167837523362508014460207294250106237110440923354867370838580735045188743403431792661372116493145968142810809126414100169832202251446824272422234037010368679097396650592680488719556616534011718040158468070093310983083696847954007046577950819082495355870500524318366378005888961543400261374064051889943850207136832938965484063837293200150680891572914975596647069193314829344617445521656426283511836964125712748366048510316566221459278184267828526121574335555418160764330924930702098128253898848253403398505797937638130343730087127163849154622870892872800912643529090864504515907487845771700720223535214554910387400422856070173653430424095948800000000000000000000000000000000 :=
  sound [
    ([(b0,253),(b1,82),(b2,39),(b3,29),(b4,19),(b5,12),(b6,4),(b7,10),(b8,6),(b9,6),(b10,6),(b11,3),(b12,4),(b13,5),(b14,5),(b15,1),(b17,4),(b18,3),(b19,2),(b94,4),(b20,1),(b90,1),(b21,3),(b22,1),(b23,1),(b164,1),(b25,1),(b26,1),(b27,1),(b28,2),(b29,1),(b74,1),(b207,3),(b224,1),(b30,1),(b31,1),(b64,1),(b167,3),(b287,1),(b174,1),(b190,2),(b33,1),(b35,1),(b358,1),(b36,1),(b171,3),(b37,1),(b555,1),(b79,1),(b392,1),(b225,1),(b297,1),(b277,1),(b173,1),(b149,2),(b394,1),(b176,1),(b211,2),(b150,1),(b178,1),(b45,1),(b872,1),(b183,1),(b185,2),(b307,1),(b1095,1),(b560,1),(b1051,1),(b767,1),(b638,1),(b1154,1),(b610,1),(b701,1),(b58,1),(b60,1),(b1220,1),(b2253,1),(b405,1),(b69,1),(b314,1),(b1482,1),(b1223,1),(b320,1),(b570,1),(b3643,1),(b203,1),(b2751,1),(b83,1),(b418,1),(b498,1),(b1010,1),(b3645,1),(b1064,1),(b2129,1),(b3647,1),(b95,1),(b1171,1),(b426,1),(b227,1),(b1383,1),(b583,1),(b1242,1),(b719,1),(b1891,1),(b1012,1),(b431,1),(b114,1),(b3418,1),(b1013,1),(b2942,1),(b1185,1),(b3648,1),(b3420,1),(b607,1),(b1292,1),(b2948,1),(b1454,1),(b3423,1),(b3650,1),(b3427,1),(b1267,1),(b1406,1),(b3654,1),(b3655,1)],9),
    ([(b0,211),(b1,60),(b2,42),(b3,14),(b4,14),(b5,11),(b6,6),(b7,9),(b8,8),(b9,4),(b10,1),(b11,3),(b12,5),(b13,4),(b14,4),(b15,6),(b17,2),(b18,2),(b19,4),(b20,1),(b90,2),(b22,1),(b23,4),(b24,2),(b25,3),(b26,1),(b28,2),(b29,1),(b198,1),(b165,1),(b207,1),(b353,1),(b30,1),(b31,1),(b64,1),(b32,1),(b174,1),(b33,1),(b169,1),(b171,1),(b37,1),(b79,1),(b225,1),(b38,2),(b277,1),(b172,1),(b299,1),(b175,1),(b590,1),(b300,1),(b40,1),(b42,2),(b396,2),(b397,1),(b1149,1),(b188,1),(b1763,1),(b1095,1),(b848,1),(b1950,1),(b1603,1),(b1052,1),(b475,1),(b58,1),(b2002,1),(b264,1),(b2209,1),(b642,1),(b1271,1),(b1421,1),(b568,1),(b3656,1),(b1423,1),(b317,1),(b647,1),(b320,1),(b2324,1),(b570,1),(b2592,1),(b1426,1),(b1100,1),(b493,1),(b203,1),(b3195,1),(b2960,1),(b82,1),(b206,1),(b2091,1),(b497,1),(b1814,1),(b423,1),(b503,1),(b95,1),(b1928,1),(b1280,1),(b1436,1),(b3658,1),(b966,1),(b516,1),(b1282,1),(b102,1),(b3659,1),(b1285,1),(b670,1),(b2963,1),(b1893,1),(b114,1),(b3432,1),(b1743,1),(b3433,1),(b526,1),(b1181,1),(b3661,1),(b1111,1),(b2334,1),(b245,1),(b2597,1),(b1290,1),(b3436,1),(b1504,1),(b3437,1),(b3665,1),(b3668,1),(b2602,1),(b3669,1),(b3670,1)],9),
    ([(b0,336),(b1,68),(b2,39),(b3,24),(b4,21),(b5,8),(b6,7),(b7,11),(b8,6),(b9,5),(b10,5),(b11,2),(b12,2),(b13,3),(b14,4),(b15,4),(b17,4),(b18,2),(b94,2),(b20,2),(b22,1),(b23,1),(b164,1),(b25,3),(b28,1),(b29,3),(b74,2),(b165,3),(b207,3),(b78,1),(b224,1),(b31,1),(b166,1),(b167,1),(b134,2),(b32,1),(b464,1),(b36,1),(b555,1),(b471,1),(b297,1),(b173,1),(b149,2),(b632,1),(b175,1),(b176,1),(b48,1),(b300,1),(b144,1),(b586,1),(b246,1),(b235,1),(b305,1),(b188,1),(b307,1),(b308,1),(b1317,1),(b1476,1),(b52,1),(b1269,1),(b1037,1),(b638,1),(b1154,1),(b745,1),(b563,1),(b2611,1),(b640,1),(b311,1),(b58,1),(b642,1),(b479,1),(b480,1),(b3671,1),(b1055,1),(b320,1),(b75,1),(b1321,1),(b76,1),(b1951,1),(b838,1),(b2346,1),(b203,1),(b205,1),(b206,1),(b572,1),(b326,1),(b2975,1),(b498,1),(b2129,1),(b1065,1),(b1328,1),(b1489,1),(b95,1),(b3439,1),(b1772,1),(b1958,1),(b2613,1),(b583,1),(b1241,1),(b1929,1),(b3673,1),(b3440,1),(b3441,1),(b431,1),(b1544,1),(b349,1),(b3442,1),(b1072,1),(b1076,1),(b1013,1),(b2615,1),(b677,1),(b3674,1),(b1078,1),(b2243,1),(b2244,1),(b2618,1),(b3677,1),(b1083,1),(b1084,1),(b2252,1),(b3681,1),(b1972,1)],9),
    ([(b0,214),(b1,74),(b2,36),(b3,24),(b4,19),(b5,17),(b6,10),(b7,8),(b8,7),(b9,6),(b10,3),(b11,3),(b12,5),(b13,1),(b14,6),(b15,1),(b16,2),(b17,3),(b18,3),(b19,2),(b20,1),(b90,1),(b21,1),(b22,1),(b23,3),(b24,1),(b27,2),(b28,2),(b29,1),(b74,1),(b224,2),(b30,1),(b87,1),(b166,1),(b167,1),(b32,2),(b33,1),(b168,2),(b169,1),(b170,2),(b35,1),(b328,1),(b171,3),(b244,1),(b555,1),(b38,1),(b393,1),(b173,1),(b632,1),(b175,1),(b590,1),(b150,1),(b1335,1),(b986,1),(b363,1),(b108,1),(b397,1),(b381,1),(b44,1),(b127,1),(b54,1),(b188,1),(b699,1),(b939,1),(b848,1),(b52,1),(b1096,1),(b53,1),(b1003,1),(b610,1),(b475,1),(b311,1),(b58,1),(b1097,1),(b1271,1),(b197,1),(b647,1),(b1568,1),(b2260,1),(b320,1),(b2324,1),(b1952,1),(b570,1),(b493,1),(b653,1),(b838,1),(b3444,1),(b1768,1),(b903,1),(b2050,1),(b82,1),(b1853,1),(b1225,1),(b842,1),(b3445,1),(b2024,1),(b2266,1),(b1979,1),(b426,1),(b1106,1),(b2633,1),(b516,1),(b1108,1),(b1891,1),(b3682,1),(b1778,1),(b3683,1),(b1893,1),(b723,1),(b2644,1),(b2334,1),(b1496,1),(b1991,1),(b3686,1),(b3687,1),(b3689,1),(b1133,1),(b1203,1),(b2278,1),(b1141,1),(b1515,1),(b3696,1),(b3712,1)],9),
    ([(b0,217),(b1,68),(b2,34),(b3,25),(b4,19),(b5,16),(b6,9),(b7,8),(b8,5),(b9,3),(b10,3),(b11,3),(b13,4),(b14,4),(b15,5),(b17,4),(b18,1),(b19,2),(b90,1),(b22,3),(b23,1),(b25,2),(b26,1),(b27,1),(b28,1),(b29,1),(b74,2),(b207,3),(b353,1),(b78,1),(b30,2),(b87,1),(b166,2),(b134,1),(b32,2),(b190,1),(b169,1),(b35,1),(b171,1),(b173,2),(b149,1),(b394,1),(b299,1),(b495,1),(b175,1),(b48,1),(b150,1),(b300,1),(b40,1),(b558,1),(b446,1),(b240,1),(b127,1),(b698,1),(b235,1),(b977,1),(b560,1),(b52,1),(b617,1),(b402,1),(b610,1),(b475,1),(b1419,1),(b313,1),(b58,1),(b923,1),(b642,1),(b566,1),(b194,1),(b1156,1),(b1222,1),(b405,1),(b568,1),(b69,1),(b2003,1),(b1159,1),(b321,1),(b2168,1),(b1808,1),(b1100,1),(b3713,1),(b2346,1),(b203,1),(b1811,1),(b1523,1),(b3446,1),(b418,1),(b3714,1),(b497,1),(b3715,1),(b1168,1),(b3716,1),(b504,1),(b1928,1),(b3717,1),(b3718,1),(b3720,1),(b3722,1),(b342,1),(b3723,1),(b1929,1),(b1891,1),(b1816,1),(b1542,1),(b786,1),(b2008,1),(b3725,1),(b1181,1),(b1111,1),(b680,1),(b1183,1),(b1548,1),(b1830,1),(b1262,1),(b1188,1),(b734,1),(b1841,1),(b2179,1),(b1791,1),(b741,1),(b1203,1),(b2309,1),(b3728,1),(b3733,1),(b3739,1),(b1846,1)],9),
    ([(b0,221),(b1,84),(b2,30),(b3,26),(b4,13),(b5,10),(b6,8),(b7,8),(b8,6),(b9,7),(b10,5),(b11,1),(b12,2),(b13,2),(b14,4),(b15,3),(b16,3),(b17,2),(b18,2),(b19,3),(b94,2),(b20,4),(b21,1),(b22,3),(b23,1),(b24,2),(b25,1),(b26,1),(b27,2),(b28,2),(b29,4),(b198,1),(b74,2),(b165,1),(b207,2),(b224,1),(b30,1),(b31,1),(b167,2),(b174,1),(b190,1),(b169,1),(b170,1),(b35,1),(b244,2),(b555,1),(b392,1),(b471,1),(b38,1),(b393,1),(b298,1),(b119,1),(b173,1),(b394,2),(b179,1),(b175,1),(b191,1),(b176,1),(b150,1),(b472,1),(b557,1),(b42,1),(b829,1),(b1565,1),(b181,1),(b908,1),(b188,1),(b50,1),(b834,1),(b401,1),(b767,1),(b1603,1),(b2372,1),(b1154,1),(b310,1),(b475,1),(b640,1),(b264,1),(b642,1),(b1567,1),(b1859,1),(b1923,1),(b2180,1),(b1806,1),(b568,1),(b320,1),(b2249,1),(b772,1),(b1952,1),(b77,1),(b1100,1),(b838,1),(b656,1),(b82,1),(b3740,1),(b1225,1),(b3741,1),(b3742,1),(b418,1),(b1276,1),(b1227,1),(b3743,1),(b423,1),(b1928,1),(b1869,1),(b1241,1),(b783,1),(b2330,1),(b431,1),(b2332,1),(b1578,1),(b1822,1),(b721,1),(b1254,1),(b1935,1),(b447,1),(b1111,1),(b361,1),(b449,1),(b1262,1),(b1496,1),(b3748,1),(b376,1),(b1877,1),(b2191,1),(b3752,1),(b1880,1),(b1026,1),(b3754,1),(b1515,1),(b463,1),(b470,1)],9),
    ([(b0,209),(b1,92),(b2,39),(b3,26),(b4,18),(b5,15),(b6,7),(b7,10),(b8,7),(b9,7),(b10,8),(b11,7),(b12,3),(b13,2),(b14,3),(b15,1),(b16,1),(b18,3),(b19,1),(b94,2),(b20,1),(b90,1),(b22,3),(b23,2),(b24,3),(b164,2),(b25,3),(b26,1),(b27,1),(b28,1),(b29,1),(b198,3),(b74,1),(b207,1),(b96,3),(b224,1),(b31,1),(b166,2),(b167,1),(b134,1),(b287,1),(b174,1),(b34,1),(b169,1),(b35,1),(b36,1),(b244,1),(b555,1),(b79,1),(b471,1),(b38,1),(b301,1),(b119,1),(b495,1),(b150,1),(b300,1),(b395,1),(b472,1),(b42,1),(b366,1),(b558,1),(b43,1),(b633,1),(b47,1),(b181,1),(b1416,1),(b101,1),(b634,1),(b1320,1),(b699,1),(b52,1),(b1051,1),(b2721,1),(b53,1),(b402,1),(b1207,1),(b55,1),(b1154,1),(b1318,1),(b639,1),(b610,1),(b658,1),(b640,1),(b264,1),(b478,1),(b2205,1),(b479,1),(b704,1),(b69,1),(b70,1),(b648,1),(b1597,1),(b838,1),(b203,1),(b2723,1),(b415,1),(b1062,1),(b1523,1),(b1275,1),(b418,1),(b1524,1),(b498,1),(b1010,1),(b499,1),(b1276,1),(b2348,1),(b502,1),(b1066,1),(b92,1),(b1890,1),(b781,1),(b3755,1),(b2728,1),(b510,1),(b516,1),(b104,1),(b1012,1),(b3757,1),(b1542,1),(b671,1),(b1893,1),(b1895,1),(b2730,1),(b2731,1),(b1441,1),(b528,1),(b531,1),(b2732,1),(b1548,1),(b2733,1),(b2208,1),(b1899,1),(b3758,1),(b2908,1),(b2738,1),(b554,1),(b1512,1),(b2917,1)],9),
    ([(b0,267),(b1,81),(b2,35),(b3,32),(b4,13),(b5,21),(b6,8),(b7,10),(b8,5),(b9,7),(b10,3),(b11,2),(b12,3),(b13,3),(b14,3),(b15,4),(b16,2),(b17,2),(b18,1),(b19,3),(b20,3),(b90,1),(b21,1),(b22,2),(b24,1),(b25,2),(b26,1),(b27,3),(b28,3),(b29,2),(b165,3),(b207,1),(b224,1),(b30,1),(b31,1),(b167,3),(b134,1),(b33,1),(b168,1),(b169,1),(b35,1),(b36,1),(b171,1),(b244,3),(b555,1),(b392,1),(b471,1),(b38,1),(b277,1),(b119,1),(b173,1),(b299,1),(b632,1),(b39,1),(b590,1),(b42,1),(b396,1),(b248,1),(b633,1),(b209,1),(b559,1),(b127,1),(b181,1),(b125,1),(b634,1),(b304,1),(b185,1),(b187,1),(b2039,1),(b699,1),(b263,1),(b1950,1),(b561,1),(b53,1),(b1478,1),(b1052,1),(b1318,1),(b639,1),(b610,1),(b701,1),(b1857,1),(b2194,1),(b264,1),(b1479,1),(b1319,1),(b1567,1),(b66,1),(b703,2),(b1922,1),(b69,1),(b320,1),(b2324,1),(b412,1),(b201,1),(b1629,1),(b570,1),(b77,1),(b706,1),(b1226,1),(b1580,1),(b2740,1),(b842,1),(b3759,1),(b576,1),(b1926,1),(b1230,1),(b1434,1),(b503,1),(b578,1),(b1231,1),(b1232,1),(b504,1),(b1233,1),(b510,1),(b1240,1),(b1929,1),(b2744,1),(b2746,1),(b1931,1),(b1243,1),(b671,1),(b588,1),(b1578,1),(b1440,1),(b2938,1),(b2939,1),(b2940,1),(b3760,1),(b594,1),(b595,1),(b526,1),(b730,1),(b2334,1),(b1937,1),(b2750,1),(b1557,1),(b2402,1),(b3763,1)],9),
    ([(b0,269),(b1,76),(b2,38),(b3,23),(b4,17),(b5,18),(b6,11),(b7,13),(b8,8),(b9,6),(b10,5),(b11,5),(b12,5),(b13,6),(b14,5),(b15,4),(b16,4),(b17,2),(b18,1),(b19,1),(b94,1),(b20,4),(b90,2),(b21,1),(b22,2),(b164,2),(b25,2),(b26,2),(b27,1),(b28,2),(b198,1),(b165,1),(b207,4),(b96,1),(b353,1),(b31,1),(b87,2),(b64,2),(b167,1),(b32,1),(b190,1),(b439,1),(b169,1),(b140,1),(b36,3),(b471,1),(b225,1),(b301,2),(b119,1),(b394,2),(b179,1),(b48,1),(b472,1),(b40,2),(b697,1),(b144,1),(b45,1),(b46,1),(b47,1),(b127,1),(b246,1),(b803,1),(b303,1),(b184,1),(b185,1),(b782,1),(b400,1),(b401,1),(b636,1),(b270,1),(b638,1),(b563,1),(b658,1),(b702,1),(b60,1),(b566,1),(b2687,1),(b703,1),(b482,1),(b645,1),(b68,1),(b197,1),(b1272,1),(b1273,1),(b319,1),(b649,1),(b1951,1),(b1952,1),(b1597,1),(b773,1),(b2346,1),(b415,1),(b1570,1),(b2566,1),(b1010,1),(b662,1),(b1955,1),(b503,1),(b2752,1),(b1574,1),(b229,1),(b1281,1),(b510,1),(b3764,1),(b1283,1),(b104,1),(b2691,1),(b1012,1),(b784,1),(b116,1),(b3765,1),(b2693,1),(b3766,1),(b3767,1),(b526,1),(b2422,1),(b791,1),(b2424,1),(b3769,1),(b799,1),(b3770,1),(b802,1),(b2754,1),(b3773,1),(b3776,1),(b2577,1),(b3783,1)],9),
    ([(b0,222),(b1,75),(b2,35),(b3,30),(b4,16),(b5,19),(b6,9),(b7,15),(b8,6),(b9,2),(b10,9),(b11,6),(b12,2),(b13,4),(b14,2),(b15,1),(b16,1),(b17,3),(b18,4),(b94,3),(b20,2),(b90,1),(b22,3),(b23,1),(b24,3),(b25,1),(b26,1),(b27,2),(b28,1),(b29,1),(b198,1),(b74,1),(b165,5),(b30,3),(b31,1),(b87,1),(b64,1),(b167,1),(b134,1),(b287,1),(b168,1),(b439,1),(b169,1),(b170,2),(b35,1),(b140,1),(b36,1),(b37,1),(b244,2),(b555,1),(b297,1),(b556,1),(b298,1),(b394,1),(b211,1),(b548,1),(b590,1),(b300,1),(b472,1),(b41,1),(b42,1),(b144,1),(b396,1),(b764,1),(b633,1),(b289,1),(b54,1),(b183,1),(b185,1),(b187,2),(b249,1),(b687,1),(b52,1),(b474,1),(b831,1),(b1052,1),(b563,1),(b1365,1),(b496,1),(b313,1),(b60,1),(b897,1),(b645,1),(b197,1),(b835,1),(b199,1),(b2755,1),(b411,1),(b1274,1),(b1323,1),(b3784,1),(b203,1),(b657,1),(b3785,1),(b208,1),(b2714,1),(b844,1),(b779,1),(b2170,1),(b2495,1),(b2756,1),(b220,1),(b780,1),(b1530,1),(b3787,1),(b3788,1),(b1331,1),(b1490,1),(b847,1),(b850,1),(b107,1),(b3431,1),(b3790,1),(b854,1),(b349,1),(b2585,1),(b2757,1),(b1742,1),(b675,1),(b1441,1),(b1781,1),(b1181,1),(b3792,1),(b2433,1),(b242,1),(b3793,1),(b1788,1),(b3794,1),(b1790,1),(b1760,1),(b3798,1),(b3802,1),(b807,1),(b3808,1)],9)]
    941 111246712873482426419851346543605483330777845754737635394466187573833133890533822319399581360934176245410896273643338430972068903885103354917487876452060944322260035313460877398003242449932754444845607506840284997922342190183736142245531868162740134609336619631323128635730955633171350665471499731689116285097556861295316907706950351291561120133053036504598247834678938307528349191708688754305461573200033365635744838053020284916124148321641343576609329117174605663271113319805031699812923705723968167005832312846274365878163041114574095355806751552065425879863889279610073553577130534526727266213608206277635971714851200792300101871397206574948134785317997541008364740607187518721328133467382950885922391747206227679204002436780051770167577684314017209188777951046695958985115221116551638785458176000000000000000000000000000000000000000 951 689694008150895434292903263476266364583263074856848172629210008173822846925166222295756885393340896512423728490132427434985085603951825039534650732720374169994471621449903128167837523362508014460207294250106237110440923354867370838580735045188743403431792661372116493145968142810809126414100169832202251446824272422234037010368679097396650592680488719556616534011718040158468070093310983083696847954007046577950819082495355870500524318366378005888961543400261374064051889943850207136832938965484063837293200150680891572914975596647069193314829344617445521656426283511836964125712748366048510316566221459278184267828526121574335555418160764330924930702098128253898848253403398505797937638130343730087127163849154622870892872800912643529090864504515907487845771700720223535214554910387400422856070173653430424095948800000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass951 : Run 951 689694008150895434292903263476266364583263074856848172629210008173822846925166222295756885393340896512423728490132427434985085603951825039534650732720374169994471621449903128167837523362508014460207294250106237110440923354867370838580735045188743403431792661372116493145968142810809126414100169832202251446824272422234037010368679097396650592680488719556616534011718040158468070093310983083696847954007046577950819082495355870500524318366378005888961543400261374064051889943850207136832938965484063837293200150680891572914975596647069193314829344617445521656426283511836964125712748366048510316566221459278184267828526121574335555418160764330924930702098128253898848253403398505797937638130343730087127163849154622870892872800912643529090864504515907487845771700720223535214554910387400422856070173653430424095948800000000000000000000000000000000 961 3361800005433131109927959038224720591506120945010007814649101069943857835950037464544842373467550672378226464868742759732717076080145780397913857469441963175375350539555844902412936403025476251363399655384316840831153966513349353740162389839122039768554643743807744289894181928774691685418140902744449967541927045510093553449867468729909227412721746408358095022228552752037038812063963743840195932758730038497695433057417933870457481147751933368301498275268526541255064118310888892415563756661821737485796226949341129519428731817186497956937904315458196393623457215735254593926654609097527401104560277930815417128211224519855719044276826160311327210266043639657866499041234759708816859480324012263325170666553062174470070784858733503206897225581005940489063171430593722702023244983238878873282135448311376370935383510220800000000000000000000000000000000000 :=
  sound [
    ([(b0,260),(b1,67),(b2,32),(b3,28),(b4,14),(b5,16),(b6,7),(b7,8),(b8,8),(b9,4),(b10,7),(b11,5),(b12,5),(b13,1),(b14,2),(b15,3),(b16,2),(b17,1),(b18,1),(b19,2),(b94,1),(b20,2),(b22,1),(b23,1),(b164,1),(b26,1),(b27,1),(b29,2),(b198,1),(b74,1),(b165,1),(b78,1),(b30,1),(b87,1),(b134,1),(b33,1),(b140,1),(b36,1),(b328,1),(b37,1),(b555,1),(b392,2),(b297,1),(b119,1),(b173,1),(b176,1),(b300,1),(b40,2),(b315,1),(b1451,1),(b178,1),(b686,1),(b45,1),(b302,1),(b181,1),(b182,1),(b1315,1),(b125,1),(b290,2),(b183,1),(b635,1),(b185,1),(b305,1),(b51,1),(b3126,1),(b52,2),(b1096,1),(b402,1),(b309,1),(b1478,1),(b57,1),(b311,1),(b313,1),(b59,1),(b62,1),(b1479,1),(b63,1),(b192,2),(b481,1),(b68,1),(b704,1),(b69,1),(b899,1),(b1372,1),(b2412,1),(b320,1),(b3809,1),(b837,1),(b859,1),(b442,1),(b1101,1),(b80,1),(b3494,1),(b1630,1),(b2532,1),(b905,1),(b3810,1),(b907,1),(b84,1),(b909,1),(b2183,1),(b1813,1),(b85,1),(b711,1),(b2807,1),(b3811,1),(b423,1),(b2759,1),(b89,1),(b426,1),(b3495,1),(b97,1),(b1531,1),(b99,1),(b3812,1),(b2095,1),(b1241,1),(b1774,1),(b3496,1),(b1776,1),(b3814,1),(b3497,1),(b110,1),(b431,1),(b113,1),(b1893,1),(b116,1),(b445,1),(b2436,1),(b3816,1),(b1827,1),(b133,1),(b3817,1),(b3820,1),(b1206,1),(b1664,1),(b3503,1),(b3508,1)],9),
    ([(b0,235),(b1,77),(b2,33),(b3,36),(b4,15),(b5,8),(b6,7),(b7,12),(b8,7),(b9,3),(b10,6),(b11,6),(b12,2),(b13,5),(b14,2),(b15,2),(b16,3),(b17,3),(b18,4),(b94,2),(b20,2),(b90,1),(b21,3),(b22,1),(b23,3),(b24,5),(b164,1),(b26,1),(b27,3),(b28,1),(b29,1),(b198,1),(b207,1),(b31,1),(b166,4),(b167,3),(b174,1),(b33,1),(b34,1),(b169,1),(b35,2),(b358,1),(b140,1),(b36,1),(b171,1),(b79,1),(b392,1),(b277,1),(b172,1),(b298,2),(b179,1),(b495,1),(b176,1),(b150,1),(b300,2),(b986,1),(b108,1),(b285,1),(b558,1),(b410,1),(b240,1),(b127,2),(b951,1),(b803,1),(b49,1),(b752,1),(b103,1),(b635,1),(b782,1),(b765,1),(b766,1),(b52,1),(b1207,1),(b891,1),(b768,1),(b701,1),(b1278,1),(b642,1),(b566,1),(b66,1),(b1680,1),(b3284,1),(b1861,1),(b1221,1),(b568,1),(b68,1),(b1304,1),(b2124,1),(b318,1),(b411,1),(b957,1),(b494,1),(b2196,1),(b418,1),(b208,1),(b1524,1),(b210,1),(b3821,1),(b842,1),(b497,1),(b498,1),(b960,1),(b3511,1),(b218,1),(b1868,1),(b516,1),(b583,1),(b1929,1),(b1535,1),(b2239,1),(b349,1),(b234,1),(b591,1),(b974,1),(b3822,1),(b677,1),(b3824,1),(b1551,1),(b1699,1),(b1265,1),(b613,1),(b3300,1),(b1026,1),(b980,1),(b3525,1),(b3532,1),(b3310,1)],9),
    ([(b0,238),(b1,77),(b2,33),(b3,30),(b4,16),(b5,10),(b6,9),(b7,8),(b8,5),(b9,4),(b10,5),(b11,5),(b12,3),(b13,3),(b14,3),(b15,2),(b17,5),(b18,3),(b19,4),(b94,2),(b20,3),(b164,1),(b25,3),(b26,2),(b28,1),(b198,1),(b207,5),(b96,1),(b353,1),(b224,1),(b64,1),(b134,3),(b174,1),(b35,1),(b171,1),(b244,1),(b225,1),(b298,2),(b119,1),(b173,1),(b211,1),(b363,1),(b41,1),(b42,1),(b238,1),(b248,1),(b381,1),(b686,1),(b289,1),(b186,1),(b305,1),(b306,1),(b400,1),(b52,1),(b1051,1),(b53,1),(b617,1),(b402,1),(b2259,1),(b767,1),(b891,1),(b640,1),(b2194,1),(b477,2),(b264,1),(b1420,1),(b62,1),(b566,1),(b479,1),(b1839,1),(b481,1),(b405,1),(b483,1),(b485,1),(b486,1),(b647,1),(b649,1),(b3312,1),(b490,1),(b322,1),(b1952,1),(b570,1),(b3541,1),(b3542,1),(b1062,1),(b907,1),(b573,1),(b1009,1),(b2197,1),(b842,1),(b3543,1),(b1064,1),(b1571,1),(b1889,1),(b1066,1),(b1011,1),(b504,1),(b3825,1),(b3826,1),(b426,1),(b3827,1),(b511,1),(b3321,1),(b3322,1),(b3828,1),(b517,1),(b1891,1),(b1739,1),(b3829,1),(b3831,1),(b519,1),(b3833,1),(b445,1),(b1444,1),(b723,1),(b597,1),(b1581,1),(b1450,1),(b245,1),(b694,1),(b2200,1),(b1292,1),(b3548,1),(b3836,1),(b3554,1),(b3838,1),(b749,1),(b3331,1)],9),
    ([(b0,219),(b1,85),(b2,37),(b3,25),(b4,15),(b5,14),(b6,9),(b7,12),(b8,4),(b9,6),(b10,3),(b11,4),(b12,2),(b13,7),(b14,3),(b15,1),(b18,2),(b19,2),(b20,8),(b90,1),(b21,1),(b22,1),(b23,2),(b24,1),(b164,1),(b25,3),(b26,3),(b27,3),(b165,1),(b207,4),(b96,1),(b30,1),(b87,1),(b64,1),(b167,2),(b32,1),(b439,1),(b35,1),(b358,1),(b36,1),(b328,1),(b171,1),(b244,1),(b79,2),(b392,1),(b298,2),(b301,1),(b173,1),(b149,1),(b299,1),(b632,2),(b495,1),(b191,1),(b150,3),(b108,1),(b557,1),(b1149,1),(b302,1),(b47,1),(b289,1),(b49,1),(b101,1),(b635,1),(b699,1),(b308,1),(b1095,1),(b687,1),(b1079,1),(b820,1),(b401,1),(b53,1),(b416,1),(b1037,1),(b638,1),(b769,1),(b475,1),(b477,1),(b1420,1),(b702,1),(b63,1),(b1596,1),(b3839,1),(b644,1),(b1480,1),(b2444,1),(b483,1),(b486,1),(b1482,1),(b648,1),(b982,1),(b801,1),(b2211,1),(b490,1),(b957,1),(b3335,1),(b1059,1),(b3565,1),(b1485,1),(b80,1),(b494,1),(b415,1),(b1630,1),(b326,1),(b418,1),(b1924,1),(b497,1),(b1064,1),(b3840,1),(b423,1),(b3841,1),(b3842,1),(b1928,1),(b2446,1),(b714,1),(b511,2),(b583,1),(b102,1),(b517,1),(b1779,1),(b3843,1),(b3844,1),(b786,1),(b1494,1),(b788,1),(b3341,1),(b1444,1),(b2447,1),(b3568,1),(b1450,1),(b794,1),(b1206,1),(b3353,1),(b1664,1),(b2465,1)],9),
    ([(b0,248),(b1,75),(b2,46),(b3,23),(b4,20),(b5,14),(b6,13),(b7,10),(b8,4),(b9,4),(b10,9),(b11,6),(b12,3),(b13,3),(b14,5),(b15,4),(b17,3),(b19,3),(b94,1),(b90,2),(b21,2),(b22,2),(b23,2),(b24,1),(b26,2),(b27,1),(b28,1),(b29,1),(b165,1),(b207,3),(b78,1),(b31,1),(b87,3),(b134,2),(b287,1),(b174,1),(b33,1),(b168,1),(b471,1),(b556,2),(b393,2),(b72,1),(b173,1),(b632,1),(b495,1),(b590,1),(b363,1),(b396,1),(b686,1),(b209,1),(b45,1),(b951,2),(b829,1),(b698,1),(b184,1),(b520,1),(b1316,1),(b1095,1),(b1079,1),(b1148,1),(b766,1),(b400,1),(b1477,1),(b52,1),(b1678,1),(b1036,1),(b2001,1),(b264,1),(b2294,1),(b269,1),(b1023,1),(b1680,1),(b1516,1),(b898,1),(b1221,1),(b195,1),(b568,1),(b738,1),(b485,1),(b647,1),(b1519,1),(b201,1),(b1485,1),(b205,1),(b1731,1),(b3845,1),(b2467,1),(b573,1),(b1812,1),(b84,1),(b498,1),(b1064,1),(b423,1),(b3361,1),(b1528,1),(b223,1),(b3847,1),(b2299,1),(b1734,1),(b3848,1),(b227,1),(b511,1),(b3586,1),(b3431,1),(b3362,1),(b1740,1),(b3365,1),(b519,1),(b1494,1),(b3849,1),(b2302,1),(b1181,1),(b597,1),(b3850,1),(b860,1),(b361,1),(b376,1),(b1699,1),(b1265,1),(b2305,1),(b2308,1),(b3853,1),(b3854,1),(b2492,1)],9),
    ([(b0,228),(b1,73),(b2,31),(b3,22),(b4,8),(b5,6),(b6,3),(b7,14),(b8,5),(b9,6),(b10,3),(b11,4),(b12,2),(b13,3),(b14,1),(b15,2),(b16,1),(b17,2),(b18,3),(b19,3),(b94,1),(b20,4),(b90,2),(b21,2),(b22,1),(b23,1),(b24,4),(b26,1),(b27,1),(b28,1),(b74,1),(b165,1),(b353,1),(b30,1),(b31,1),(b87,1),(b134,1),(b287,2),(b32,1),(b168,1),(b439,1),(b35,1),(b358,1),(b37,1),(b392,1),(b297,2),(b556,1),(b298,1),(b173,1),(b149,1),(b299,1),(b150,1),(b557,1),(b238,1),(b43,3),(b1451,1),(b633,1),(b1565,1),(b289,1),(b235,1),(b187,1),(b1579,1),(b1095,1),(b51,1),(b1950,1),(b52,1),(b402,1),(b416,1),(b55,1),(b894,1),(b658,1),(b640,1),(b59,1),(b60,1),(b3060,1),(b1516,1),(b195,1),(b3855,1),(b197,1),(b2323,1),(b3856,1),(b70,1),(b3857,1),(b317,1),(b487,1),(b2710,1),(b201,1),(b570,1),(b653,1),(b3379,1),(b903,1),(b80,1),(b839,1),(b905,1),(b2712,1),(b3858,1),(b84,1),(b327,1),(b2325,1),(b498,1),(b1010,1),(b1769,1),(b2326,1),(b89,1),(b503,1),(b92,1),(b2496,1),(b1528,1),(b3448,1),(b223,1),(b2501,1),(b227,1),(b99,1),(b583,1),(b1241,1),(b3380,1),(b1739,1),(b113,1),(b2557,1),(b1013,1),(b445,1),(b526,1),(b3861,1),(b1292,1),(b2336,1),(b133,1),(b2339,1),(b3865,1),(b3867,1),(b3872,1),(b3354,1),(b2528,1),(b3885,1)],9),
    ([(b0,236),(b1,71),(b2,31),(b3,26),(b4,14),(b5,18),(b6,12),(b7,8),(b8,11),(b9,5),(b10,7),(b11,6),(b12,3),(b13,3),(b14,6),(b15,3),(b16,2),(b19,2),(b94,1),(b20,1),(b22,4),(b24,2),(b25,2),(b27,1),(b28,3),(b165,2),(b78,1),(b30,1),(b31,1),(b167,2),(b32,2),(b33,1),(b439,1),(b140,1),(b171,1),(b37,1),(b79,1),(b297,1),(b38,1),(b172,1),(b393,1),(b298,1),(b173,1),(b299,1),(b39,1),(b40,1),(b42,1),(b144,1),(b43,2),(b248,1),(b44,1),(b127,1),(b246,1),(b698,1),(b235,1),(b699,1),(b52,1),(b562,1),(b350,1),(b563,1),(b894,1),(b658,1),(b388,1),(b476,1),(b313,1),(b565,1),(b3886,1),(b2156,1),(b403,1),(b66,1),(b898,1),(b3887,1),(b2345,1),(b317,1),(b647,1),(b487,1),(b570,1),(b491,1),(b493,1),(b494,1),(b91,1),(b210,1),(b327,1),(b3888,1),(b3360,1),(b1815,1),(b218,1),(b3890,1),(b2568,1),(b3389,1),(b102,1),(b2671,1),(b107,1),(b1779,1),(b2504,1),(b672,1),(b234,1),(b3214,1),(b1823,1),(b3894,1),(b2672,1),(b522,1),(b1441,1),(b2352,1),(b1825,1),(b1181,1),(b3895,1),(b3897,1),(b3901,1),(b1836,1),(b2546,1),(b3903,1),(b3906,1),(b619,1),(b3910,1),(b2678,1),(b2551,1),(b3377,1),(b2686,1)],9),
    ([(b0,235),(b1,79),(b2,28),(b3,23),(b4,16),(b5,13),(b6,6),(b7,9),(b8,3),(b9,7),(b10,4),(b11,7),(b12,3),(b13,8),(b14,1),(b15,3),(b16,2),(b17,1),(b18,4),(b19,3),(b94,1),(b20,3),(b21,1),(b22,4),(b164,1),(b25,1),(b27,3),(b207,2),(b353,1),(b30,1),(b166,1),(b134,1),(b33,1),(b34,1),(b169,2),(b35,1),(b171,2),(b37,1),(b555,1),(b392,2),(b556,2),(b393,1),(b298,1),(b173,1),(b149,2),(b394,1),(b150,1),(b472,1),(b354,1),(b40,1),(b248,1),(b178,2),(b633,1),(b127,1),(b872,1),(b634,1),(b183,1),(b184,1),(b635,1),(b185,1),(b305,1),(b399,1),(b800,1),(b3378,1),(b1096,1),(b1478,1),(b562,1),(b1052,1),(b639,1),(b476,1),(b886,1),(b564,1),(b3911,1),(b642,1),(b1479,1),(b566,1),(b479,2),(b1994,1),(b568,1),(b1723,1),(b2409,1),(b319,1),(b322,1),(b491,1),(b205,1),(b2531,1),(b1008,1),(b1812,1),(b418,1),(b1865,1),(b3401,1),(b1866,1),(b334,1),(b2556,1),(b582,1),(b3913,1),(b2365,1),(b1736,1),(b1870,1),(b1241,1),(b719,1),(b585,1),(b671,1),(b1742,1),(b522,1),(b445,1),(b3916,1),(b3917,1),(b677,1),(b3403,1),(b680,1),(b689,1),(b3918,1),(b2695,1),(b3920,1),(b368,1),(b1758,1),(b3406,1),(b1760,1),(b2702,1),(b2563,1),(b3411,1),(b3416,1),(b3387,1),(b2709,1)],9),
    ([(b0,220),(b1,77),(b2,43),(b3,23),(b4,22),(b5,10),(b6,11),(b7,8),(b8,3),(b9,6),(b10,3),(b11,3),(b12,4),(b13,3),(b14,1),(b15,3),(b16,4),(b17,2),(b18,1),(b94,4),(b21,3),(b23,2),(b26,2),(b27,2),(b28,2),(b29,1),(b198,2),(b165,3),(b207,3),(b353,1),(b224,1),(b30,5),(b87,2),(b166,2),(b134,1),(b35,2),(b140,1),(b79,1),(b471,1),(b556,1),(b298,1),(b119,1),(b394,1),(b179,1),(b495,1),(b135,1),(b211,1),(b300,1),(b363,1),(b108,1),(b41,1),(b42,1),(b396,1),(b397,1),(b686,1),(b127,1),(b246,1),(b803,1),(b186,2),(b187,1),(b620,1),(b188,1),(b399,1),(b400,1),(b848,1),(b636,1),(b665,1),(b768,1),(b1052,1),(b745,1),(b658,1),(b640,1),(b2194,1),(b264,1),(b3194,1),(b702,1),(b2070,1),(b566,2),(b703,1),(b679,1),(b643,1),(b1861,1),(b3333,1),(b648,1),(b1629,1),(b654,1),(b2777,1),(b80,1),(b494,1),(b3273,1),(b958,1),(b325,1),(b907,1),(b2713,1),(b841,1),(b2567,1),(b2197,1),(b3921,1),(b1770,1),(b3448,1),(b3825,1),(b3826,1),(b3827,1),(b712,1),(b3922,1),(b582,1),(b510,1),(b3923,1),(b1774,1),(b585,1),(b1776,1),(b1777,1),(b2718,1),(b3390,1),(b672,1),(b3829,1),(b3393,1),(b721,1),(b3418,1),(b1013,1),(b1014,1),(b723,1),(b3420,1),(b2200,1),(b3836,1),(b1020,1),(b2575,1),(b3423,1),(b3838,1),(b879,1),(b3427,1),(b1206,1),(b2720,1)],9),
    ([(b0,238),(b1,76),(b2,51),(b3,20),(b4,14),(b5,17),(b6,8),(b7,9),(b8,9),(b9,5),(b10,3),(b11,5),(b12,3),(b13,1),(b15,1),(b16,3),(b17,2),(b18,2),(b19,1),(b94,1),(b20,5),(b21,1),(b22,2),(b24,2),(b25,3),(b27,3),(b29,2),(b198,1),(b165,3),(b207,2),(b96,1),(b353,1),(b78,1),(b30,3),(b87,1),(b167,2),(b134,2),(b32,1),(b174,1),(b33,1),(b439,1),(b35,1),(b36,2),(b171,2),(b277,1),(b298,1),(b301,1),(b394,1),(b632,2),(b39,2),(b211,2),(b150,1),(b1335,1),(b354,1),(b40,1),(b285,1),(b397,1),(b381,1),(b1049,1),(b209,2),(b45,1),(b47,1),(b127,1),(b289,1),(b101,3),(b185,1),(b187,1),(b699,1),(b1316,1),(b474,1),(b467,1),(b636,1),(b477,1),(b643,1),(b1221,1),(b3839,1),(b68,1),(b1682,1),(b69,1),(b406,1),(b483,1),(b486,1),(b1482,1),(b318,1),(b982,1),(b1807,1),(b321,1),(b2211,1),(b490,1),(b201,1),(b2414,1),(b902,1),(b77,1),(b957,1),(b493,1),(b203,1),(b415,1),(b418,1),(b2091,1),(b2581,1),(b2725,1),(b2170,1),(b93,1),(b3841,1),(b3842,1),(b2727,1),(b781,1),(b511,1),(b3397,1),(b966,1),(b517,1),(b917,1),(b719,1),(b3924,1),(b3843,1),(b786,1),(b2584,1),(b1069,1),(b591,1),(b3432,1),(b1077,1),(b1743,1),(b3114,1),(b3433,1),(b1181,1),(b3436,1),(b3437,1),(b2735,1),(b1265,1),(b1709,1),(b3117,1),(b1805,1)],9)]
    951 689694008150895434292903263476266364583263074856848172629210008173822846925166222295756885393340896512423728490132427434985085603951825039534650732720374169994471621449903128167837523362508014460207294250106237110440923354867370838580735045188743403431792661372116493145968142810809126414100169832202251446824272422234037010368679097396650592680488719556616534011718040158468070093310983083696847954007046577950819082495355870500524318366378005888961543400261374064051889943850207136832938965484063837293200150680891572914975596647069193314829344617445521656426283511836964125712748366048510316566221459278184267828526121574335555418160764330924930702098128253898848253403398505797937638130343730087127163849154622870892872800912643529090864504515907487845771700720223535214554910387400422856070173653430424095948800000000000000000000000000000000 961 3361800005433131109927959038224720591506120945010007814649101069943857835950037464544842373467550672378226464868742759732717076080145780397913857469441963175375350539555844902412936403025476251363399655384316840831153966513349353740162389839122039768554643743807744289894181928774691685418140902744449967541927045510093553449867468729909227412721746408358095022228552752037038812063963743840195932758730038497695433057417933870457481147751933368301498275268526541255064118310888892415563756661821737485796226949341129519428731817186497956937904315458196393623457215735254593926654609097527401104560277930815417128211224519855719044276826160311327210266043639657866499041234759708816859480324012263325170666553062174470070784858733503206897225581005940489063171430593722702023244983238878873282135448311376370935383510220800000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass961 : Run 961 3361800005433131109927959038224720591506120945010007814649101069943857835950037464544842373467550672378226464868742759732717076080145780397913857469441963175375350539555844902412936403025476251363399655384316840831153966513349353740162389839122039768554643743807744289894181928774691685418140902744449967541927045510093553449867468729909227412721746408358095022228552752037038812063963743840195932758730038497695433057417933870457481147751933368301498275268526541255064118310888892415563756661821737485796226949341129519428731817186497956937904315458196393623457215735254593926654609097527401104560277930815417128211224519855719044276826160311327210266043639657866499041234759708816859480324012263325170666553062174470070784858733503206897225581005940489063171430593722702023244983238878873282135448311376370935383510220800000000000000000000000000000000000 971 19599159164781472440123662959919427383394045335050582585858631279872161684382115842474624427780947625796734971417919776807630219499656748096173226879014638005036148877225982294240811425044619433342759021111845149703976438661045127009583979764640139441171259006205490085965835812258736089341694521702591676716565311249134258912397310212962658785051290315521113649665291584561465550144101086635200603105356165918006251158215544786520338698149261656404901331617600016140297566636231618599808531712423513749132234019435467376812228066162270452144155185764971896910906576426093547613401813867892648840942231885592449784140793071688255875436191879502419983945509765178697849906616251594637027508822418697432483747024602846879015530617084737603129399754790280902104696717732562928152856599570458454060249259974044600374045763583344640000000000000000000000000000000000000000 :=
  sound [
    ([(b0,278),(b1,70),(b2,35),(b3,28),(b4,12),(b5,15),(b6,7),(b7,15),(b8,5),(b9,8),(b10,9),(b11,4),(b12,6),(b13,5),(b14,4),(b15,3),(b16,1),(b17,2),(b18,4),(b19,1),(b94,1),(b90,2),(b22,3),(b164,1),(b25,2),(b26,1),(b28,2),(b198,1),(b74,1),(b165,1),(b207,1),(b353,1),(b78,1),(b30,2),(b87,1),(b64,1),(b167,1),(b134,1),(b287,1),(b174,1),(b190,1),(b168,1),(b169,3),(b140,1),(b36,1),(b38,2),(b394,1),(b299,1),(b632,2),(b495,1),(b191,1),(b39,1),(b300,1),(b40,1),(b557,1),(b558,1),(b396,1),(b248,1),(b177,1),(b127,1),(b829,1),(b246,1),(b698,1),(b183,1),(b908,1),(b1148,1),(b400,1),(b1051,1),(b1037,1),(b745,1),(b264,1),(b60,1),(b642,1),(b269,1),(b479,1),(b703,1),(b897,1),(b770,1),(b196,1),(b2444,1),(b2035,1),(b648,1),(b320,1),(b649,1),(b1519,1),(b76,1),(b1169,1),(b1101,1),(b903,1),(b3845,1),(b212,1),(b2183,1),(b2741,1),(b2460,1),(b3847,1),(b2446,1),(b3439,1),(b1772,1),(b227,1),(b511,1),(b3925,1),(b2742,1),(b1241,1),(b104,1),(b3440,1),(b3441,1),(b2747,1),(b1891,1),(b2589,1),(b1818,1),(b3442,1),(b1110,1),(b1781,1),(b3143,1),(b2447,1),(b677,1),(b242,1),(b1832,1),(b1292,1),(b1753,1),(b1788,1),(b1294,1),(b1790,1),(b3927,1),(b1856,1),(b2465,1)],9),
    ([(b0,221),(b1,69),(b2,37),(b3,25),(b4,16),(b5,13),(b6,9),(b7,13),(b8,7),(b9,4),(b10,4),(b11,5),(b12,2),(b13,4),(b14,4),(b15,2),(b16,1),(b17,3),(b18,4),(b94,2),(b20,3),(b90,2),(b21,1),(b22,2),(b23,2),(b24,1),(b164,1),(b26,1),(b27,1),(b29,1),(b198,3),(b74,1),(b165,1),(b78,1),(b224,1),(b30,2),(b287,2),(b168,2),(b439,1),(b35,1),(b37,1),(b244,1),(b297,2),(b394,1),(b300,1),(b1335,2),(b472,1),(b363,1),(b40,1),(b557,1),(b42,1),(b1451,1),(b686,1),(b209,1),(b45,1),(b181,1),(b551,1),(b183,1),(b635,1),(b187,1),(b306,1),(b307,1),(b687,1),(b1096,1),(b476,1),(b63,1),(b192,1),(b898,1),(b2180,1),(b68,1),(b1627,1),(b317,1),(b318,1),(b1519,1),(b1766,1),(b706,1),(b2088,1),(b838,1),(b442,1),(b3444,1),(b3928,1),(b203,1),(b80,1),(b2751,1),(b2196,1),(b905,1),(b2467,1),(b907,1),(b3858,1),(b3929,1),(b1325,1),(b1163,1),(b2091,1),(b842,1),(b1813,1),(b85,1),(b3445,1),(b3930,1),(b1928,1),(b1329,1),(b3931,1),(b2753,1),(b2095,1),(b102,1),(b3934,1),(b3935,1),(b116,1),(b1872,1),(b1874,1),(b723,1),(b726,1),(b974,1),(b1827,1),(b730,1),(b1586,1),(b247,1),(b980,1),(b3939,1),(b1589,1),(b3944,1),(b1886,1),(b1218,1),(b2492,1)],9),
    ([(b0,244),(b1,56),(b2,43),(b3,25),(b4,10),(b5,4),(b6,6),(b7,9),(b8,5),(b9,2),(b10,7),(b11,5),(b12,1),(b13,3),(b14,2),(b15,4),(b17,3),(b18,2),(b19,3),(b94,2),(b20,2),(b90,2),(b21,3),(b23,3),(b24,2),(b164,1),(b25,2),(b26,1),(b27,2),(b29,1),(b198,1),(b207,3),(b31,1),(b87,1),(b64,1),(b134,1),(b190,1),(b33,1),(b358,1),(b37,1),(b79,1),(b471,1),(b297,1),(b298,1),(b300,2),(b1335,1),(b40,1),(b601,1),(b397,1),(b764,1),(b43,1),(b248,1),(b686,2),(b46,2),(b127,1),(b183,1),(b635,1),(b977,1),(b1579,1),(b399,1),(b765,1),(b52,1),(b2721,1),(b53,1),(b402,1),(b767,1),(b56,1),(b610,1),(b3945,1),(b1278,1),(b702,1),(b60,1),(b2205,1),(b403,1),(b66,1),(b1861,1),(b1887,1),(b738,1),(b73,1),(b2124,1),(b320,1),(b412,1),(b1862,1),(b76,1),(b201,1),(b773,1),(b957,1),(b838,1),(b1375,1),(b80,1),(b2723,1),(b205,1),(b1731,1),(b958,1),(b3446,1),(b907,1),(b1009,1),(b208,1),(b3946,1),(b779,1),(b1011,1),(b88,1),(b423,1),(b2496,1),(b504,1),(b1868,1),(b1734,1),(b780,1),(b2501,1),(b2728,1),(b583,1),(b786,1),(b431,1),(b1740,1),(b672,1),(b2730,1),(b2731,1),(b3947,1),(b361,1),(b2732,1),(b2733,1),(b362,1),(b1214,1),(b126,1),(b376,1),(b1217,1),(b3950,1),(b143,1),(b2738,1),(b1618,1),(b3954,1),(b1206,1),(b1906,1),(b2528,1)],9),
    ([(b0,223),(b1,75),(b2,33),(b3,30),(b4,12),(b5,13),(b6,13),(b7,8),(b8,11),(b9,2),(b10,6),(b11,5),(b12,3),(b13,5),(b14,5),(b15,5),(b16,3),(b17,1),(b18,3),(b19,4),(b20,2),(b21,2),(b22,1),(b23,3),(b24,1),(b164,1),(b26,3),(b27,2),(b28,1),(b29,1),(b165,1),(b96,1),(b78,1),(b224,1),(b31,1),(b64,1),(b167,1),(b134,1),(b32,1),(b174,1),(b190,1),(b33,1),(b168,1),(b37,1),(b79,1),(b297,1),(b277,1),(b298,1),(b119,1),(b173,1),(b149,1),(b394,1),(b300,1),(b395,1),(b472,1),(b41,1),(b764,1),(b43,1),(b559,1),(b127,1),(b829,1),(b246,1),(b181,1),(b635,1),(b189,1),(b1095,1),(b1105,1),(b263,1),(b51,1),(b401,1),(b53,1),(b402,1),(b55,2),(b2372,1),(b745,1),(b610,1),(b658,1),(b59,1),(b62,1),(b2156,1),(b479,1),(b1839,1),(b1922,1),(b193,1),(b1221,1),(b482,1),(b405,1),(b1682,1),(b69,1),(b197,1),(b833,1),(b70,1),(b1373,1),(b647,1),(b1424,1),(b862,1),(b837,1),(b202,1),(b957,1),(b1059,1),(b1768,1),(b84,1),(b2740,1),(b498,1),(b1889,1),(b1769,1),(b92,1),(b1927,1),(b1232,1),(b581,1),(b3956,1),(b99,1),(b2380,1),(b1381,1),(b516,1),(b429,1),(b2744,1),(b2746,1),(b719,1),(b1778,1),(b1934,1),(b591,1),(b3958,1),(b1013,1),(b1641,1),(b3960,1),(b361,1),(b602,1),(b254,1),(b376,1),(b1265,1),(b2546,1),(b1709,1),(b1394,1),(b2750,1),(b2551,1),(b2989,1)],9),
    ([(b0,257),(b1,94),(b2,36),(b3,24),(b4,18),(b5,15),(b6,8),(b7,11),(b8,7),(b9,14),(b10,4),(b11,4),(b12,5),(b13,4),(b14,3),(b15,6),(b16,1),(b17,2),(b18,2),(b19,3),(b20,2),(b21,1),(b22,1),(b23,2),(b24,2),(b25,1),(b26,2),(b27,2),(b28,1),(b29,1),(b198,2),(b165,1),(b207,1),(b353,1),(b30,1),(b31,1),(b166,2),(b167,3),(b134,1),(b287,1),(b32,1),(b34,2),(b169,1),(b35,1),(b358,1),(b36,1),(b328,1),(b471,1),(b556,1),(b298,2),(b149,2),(b394,1),(b299,2),(b150,1),(b1335,1),(b42,1),(b396,1),(b43,1),(b248,1),(b177,1),(b246,1),(b1565,1),(b183,1),(b520,1),(b51,1),(b1051,1),(b617,1),(b700,1),(b270,1),(b55,1),(b1088,1),(b638,1),(b745,1),(b475,1),(b1419,1),(b3068,1),(b313,1),(b59,1),(b1420,1),(b65,1),(b2385,1),(b405,1),(b3327,1),(b69,1),(b70,1),(b71,1),(b1272,1),(b2409,1),(b487,1),(b649,1),(b570,1),(b493,1),(b2990,1),(b1811,1),(b1630,1),(b958,1),(b83,1),(b418,1),(b210,1),(b1924,1),(b145,1),(b664,1),(b89,1),(b92,1),(b2752,1),(b2556,1),(b509,1),(b99,1),(b672,1),(b113,1),(b3544,1),(b2557,1),(b1013,1),(b1444,1),(b3545,1),(b1450,1),(b245,1),(b1292,1),(b247,1),(b1753,1),(b133,1),(b3551,1),(b1462,1),(b2754,1),(b3557,1),(b2563,1),(b1664,1),(b3018,1)],9),
    ([(b0,212),(b1,66),(b2,33),(b3,23),(b4,15),(b5,14),(b6,7),(b7,7),(b8,7),(b9,3),(b10,3),(b11,3),(b12,1),(b13,5),(b14,4),(b15,3),(b16,1),(b17,2),(b18,3),(b19,3),(b20,2),(b90,1),(b21,1),(b22,2),(b23,2),(b26,1),(b27,2),(b28,3),(b29,1),(b74,1),(b165,2),(b30,2),(b31,1),(b64,1),(b167,1),(b32,1),(b174,1),(b439,1),(b169,1),(b36,1),(b244,1),(b392,1),(b297,1),(b172,1),(b173,1),(b394,1),(b211,1),(b548,1),(b300,3),(b1335,1),(b354,1),(b396,1),(b44,1),(b47,1),(b951,1),(b180,1),(b289,1),(b385,1),(b290,1),(b305,1),(b1399,1),(b308,1),(b687,1),(b1079,1),(b51,1),(b848,1),(b52,1),(b562,1),(b816,1),(b658,1),(b475,2),(b701,1),(b58,1),(b264,1),(b479,1),(b1023,1),(b1680,1),(b898,1),(b69,1),(b3563,1),(b2755,1),(b1481,1),(b1808,1),(b1766,1),(b201,1),(b77,1),(b493,1),(b706,1),(b1485,1),(b80,1),(b776,1),(b326,1),(b2567,1),(b210,1),(b1064,1),(b3961,1),(b218,1),(b504,1),(b2756,1),(b99,1),(b2568,1),(b3566,1),(b583,1),(b102,1),(b104,1),(b719,1),(b1816,1),(b1493,1),(b431,1),(b1494,1),(b234,1),(b2757,1),(b730,1),(b2243,1),(b362,1),(b2616,1),(b3573,1),(b734,1),(b1699,1),(b3575,1),(b2575,1),(b2357,1),(b741,1),(b2622,1),(b1203,1),(b2402,1),(b2630,1),(b3967,1),(b3045,1)],9),
    ([(b0,270),(b1,93),(b2,44),(b3,16),(b4,18),(b5,13),(b6,11),(b7,10),(b8,12),(b9,4),(b10,4),(b11,3),(b12,1),(b13,4),(b14,6),(b15,3),(b16,1),(b17,3),(b18,1),(b94,1),(b20,2),(b90,2),(b21,1),(b22,2),(b23,1),(b164,1),(b26,1),(b27,1),(b29,2),(b198,2),(b74,1),(b207,2),(b353,1),(b30,2),(b87,2),(b64,1),(b167,1),(b287,1),(b33,1),(b169,1),(b35,1),(b358,1),(b244,1),(b79,1),(b556,1),(b298,2),(b301,1),(b119,1),(b173,1),(b299,1),(b175,1),(b590,1),(b1335,1),(b395,1),(b108,1),(b42,1),(b238,1),(b396,1),(b397,1),(b586,1),(b46,1),(b1315,1),(b183,1),(b187,2),(b305,1),(b620,1),(b50,1),(b1095,1),(b401,1),(b830,2),(b767,1),(b1036,1),(b658,1),(b1420,1),(b60,1),(b566,1),(b192,1),(b1516,1),(b195,1),(b69,1),(b485,1),(b647,1),(b319,1),(b321,1),(b322,1),(b772,1),(b201,1),(b773,1),(b838,1),(b205,1),(b3968,1),(b3472,1),(b84,1),(b210,1),(b909,1),(b842,1),(b2581,1),(b2266,1),(b961,1),(b3585,1),(b2759,1),(b1528,1),(b504,1),(b223,1),(b2067,1),(b964,1),(b516,1),(b429,1),(b783,1),(b2635,1),(b1739,1),(b2639,1),(b2584,1),(b519,1),(b1444,1),(b972,1),(b2422,1),(b976,1),(b2424,1),(b1450,1),(b1262,1),(b3971,1),(b2654,1),(b2370,1),(b3054,1),(b2072,1),(b3973,1),(b2663,1),(b2080,1),(b984,1),(b990,1),(b3057,1)],9),
    ([(b0,218),(b1,90),(b2,25),(b3,30),(b4,13),(b5,9),(b6,7),(b7,11),(b8,6),(b9,6),(b10,3),(b11,4),(b12,1),(b13,4),(b14,4),(b15,1),(b17,2),(b18,1),(b19,4),(b94,1),(b20,3),(b90,1),(b22,1),(b23,2),(b164,1),(b25,2),(b26,1),(b29,1),(b198,1),(b165,1),(b207,1),(b96,1),(b78,1),(b30,1),(b31,2),(b87,1),(b166,1),(b167,1),(b134,1),(b174,1),(b169,2),(b35,1),(b358,2),(b36,1),(b37,1),(b79,1),(b297,2),(b38,1),(b149,1),(b495,1),(b39,1),(b211,1),(b150,1),(b300,1),(b108,1),(b41,1),(b43,1),(b248,1),(b686,1),(b45,1),(b127,1),(b2086,1),(b235,1),(b185,1),(b305,1),(b2449,1),(b249,1),(b1079,1),(b765,1),(b401,1),(b1051,1),(b474,1),(b402,1),(b894,1),(b610,1),(b2101,1),(b702,1),(b60,1),(b2772,1),(b1222,1),(b1806,1),(b1006,1),(b648,1),(b1598,1),(b1484,1),(b1485,1),(b80,1),(b1007,1),(b2815,1),(b958,1),(b327,1),(b1276,1),(b1064,1),(b2807,1),(b2170,1),(b2667,1),(b2093,1),(b503,1),(b1171,1),(b2094,1),(b2373,1),(b2817,1),(b509,1),(b2669,1),(b583,1),(b2096,1),(b1779,1),(b2589,1),(b431,1),(b2818,1),(b672,1),(b1494,1),(b3074,1),(b3975,1),(b3977,1),(b526,1),(b2820,1),(b2433,1),(b680,1),(b1185,1),(b3077,1),(b3978,1),(b2104,1),(b1607,1),(b3981,1),(b3079,1),(b1022,1),(b2822,1),(b2675,1),(b1031,1),(b2402,1),(b3995,1)],9),
    ([(b0,207),(b1,64),(b2,34),(b3,28),(b4,14),(b5,16),(b6,5),(b7,8),(b8,7),(b9,5),(b10,6),(b11,4),(b12,2),(b13,2),(b14,4),(b15,4),(b16,1),(b17,3),(b18,3),(b19,2),(b94,1),(b20,1),(b90,2),(b22,4),(b24,1),(b25,1),(b26,1),(b27,2),(b28,1),(b29,1),(b30,1),(b167,1),(b134,2),(b33,1),(b35,1),(b140,1),(b36,1),(b328,1),(b37,1),(b555,1),(b225,1),(b297,1),(b556,1),(b393,1),(b394,2),(b175,1),(b176,1),(b472,1),(b40,1),(b108,1),(b285,1),(b558,1),(b144,1),(b44,1),(b209,1),(b551,1),(b183,1),(b184,1),(b2039,1),(b1095,1),(b636,1),(b665,1),(b884,1),(b638,1),(b563,1),(b1318,1),(b57,1),(b476,1),(b59,1),(b702,1),(b403,1),(b1596,1),(b1516,1),(b898,1),(b1362,1),(b196,1),(b647,1),(b1518,1),(b201,1),(b2823,1),(b838,1),(b2126,1),(b1630,1),(b325,1),(b3996,1),(b1812,1),(b84,1),(b212,1),(b2183,1),(b842,1),(b1010,1),(b1528,1),(b2824,1),(b2131,1),(b2689,1),(b516,1),(b2132,1),(b517,1),(b719,1),(b1012,1),(b2391,1),(b3997,1),(b2825,1),(b3998,1),(b431,1),(b3999,1),(b1893,1),(b721,1),(b1075,1),(b2827,1),(b4001,1),(b3115,1),(b2436,1),(b2422,1),(b1181,1),(b1643,1),(b2424,1),(b242,1),(b3570,1),(b4002,1),(b2699,1),(b1081,1),(b2394,1),(b2401,1),(b1664,1),(b2407,1),(b3583,1),(b4016,1)],9),
    ([(b0,223),(b1,89),(b2,28),(b3,21),(b4,22),(b5,10),(b6,5),(b7,6),(b8,9),(b9,3),(b10,10),(b11,3),(b12,3),(b13,5),(b14,2),(b15,5),(b16,2),(b18,4),(b19,1),(b21,2),(b23,1),(b24,2),(b164,2),(b25,1),(b27,1),(b28,3),(b207,2),(b30,1),(b31,2),(b166,1),(b167,1),(b134,3),(b174,1),(b34,1),(b168,2),(b439,1),(b169,1),(b35,1),(b36,1),(b244,1),(b555,1),(b297,2),(b298,1),(b149,2),(b179,1),(b299,2),(b150,1),(b300,1),(b697,1),(b42,2),(b396,1),(b43,1),(b258,1),(b410,1),(b951,1),(b112,1),(b183,1),(b635,1),(b399,1),(b306,1),(b249,1),(b400,1),(b52,1),(b402,1),(b1052,1),(b894,1),(b610,1),(b312,1),(b923,1),(b642,1),(b4017,1),(b63,1),(b2408,1),(b1680,1),(b1923,1),(b643,1),(b898,1),(b985,1),(b568,1),(b69,1),(b197,1),(b406,1),(b318,1),(b2711,1),(b838,1),(b903,1),(b656,1),(b2196,1),(b4018,1),(b418,1),(b4019,1),(b85,1),(b1104,1),(b2413,1),(b4020,1),(b2415,1),(b504,1),(b781,1),(b582,1),(b2416,1),(b2417,1),(b511,1),(b2419,1),(b516,1),(b2831,1),(b517,1),(b1241,1),(b2038,1),(b1929,1),(b3138,1),(b1932,1),(b3588,1),(b1686,1),(b1935,1),(b974,1),(b2433,1),(b677,1),(b2041,1),(b245,1),(b1114,1),(b4022,1),(b1699,1),(b1026,1),(b980,1),(b1941,1),(b2426,1),(b3597,1),(b2045,1),(b4029,1)],9)]
    961 3361800005433131109927959038224720591506120945010007814649101069943857835950037464544842373467550672378226464868742759732717076080145780397913857469441963175375350539555844902412936403025476251363399655384316840831153966513349353740162389839122039768554643743807744289894181928774691685418140902744449967541927045510093553449867468729909227412721746408358095022228552752037038812063963743840195932758730038497695433057417933870457481147751933368301498275268526541255064118310888892415563756661821737485796226949341129519428731817186497956937904315458196393623457215735254593926654609097527401104560277930815417128211224519855719044276826160311327210266043639657866499041234759708816859480324012263325170666553062174470070784858733503206897225581005940489063171430593722702023244983238878873282135448311376370935383510220800000000000000000000000000000000000 971 19599159164781472440123662959919427383394045335050582585858631279872161684382115842474624427780947625796734971417919776807630219499656748096173226879014638005036148877225982294240811425044619433342759021111845149703976438661045127009583979764640139441171259006205490085965835812258736089341694521702591676716565311249134258912397310212962658785051290315521113649665291584561465550144101086635200603105356165918006251158215544786520338698149261656404901331617600016140297566636231618599808531712423513749132234019435467376812228066162270452144155185764971896910906576426093547613401813867892648840942231885592449784140793071688255875436191879502419983945509765178697849906616251594637027508822418697432483747024602846879015530617084737603129399754790280902104696717732562928152856599570458454060249259974044600374045763583344640000000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass971 : Run 971 19599159164781472440123662959919427383394045335050582585858631279872161684382115842474624427780947625796734971417919776807630219499656748096173226879014638005036148877225982294240811425044619433342759021111845149703976438661045127009583979764640139441171259006205490085965835812258736089341694521702591676716565311249134258912397310212962658785051290315521113649665291584561465550144101086635200603105356165918006251158215544786520338698149261656404901331617600016140297566636231618599808531712423513749132234019435467376812228066162270452144155185764971896910906576426093547613401813867892648840942231885592449784140793071688255875436191879502419983945509765178697849906616251594637027508822418697432483747024602846879015530617084737603129399754790280902104696717732562928152856599570458454060249259974044600374045763583344640000000000000000000000000000000000000000 981 125638457335651959728697599173051845073318701491119253767066632235559615370487735119978389917076296222384242950336878411547474750817746414881835062500047417143166934135158391093469947982236133903517430678776904619731028567615644987714863132370533426734426274202924332788664094820715477707981859566093642996561562981161772793834713074201650916520959628754400836844200428818307183675111499338564434836642386296484377870534691413811013977762892155876128841096351830108320129969137302527057152646104766579680576035652730524088475746185432562805585583302082462777532723313122223531117861295503111752253997546069504119191956618164215625709678820571265547988985497423709812934464546847810230982481407837527873138082322752595931250593719647049652877745001101353576653558620944958988105038308314984347420185654556922714579700281725227036149332024754176000000000000000000000000000000000 :=
  sound [
    ([(b0,230),(b1,79),(b2,40),(b3,26),(b4,15),(b5,15),(b6,10),(b7,10),(b8,8),(b9,3),(b10,7),(b11,8),(b12,4),(b13,4),(b14,1),(b15,3),(b16,2),(b17,4),(b18,2),(b19,2),(b94,1),(b20,1),(b90,2),(b21,2),(b22,2),(b25,3),(b26,2),(b27,2),(b28,1),(b29,3),(b198,1),(b224,1),(b30,2),(b31,2),(b167,1),(b134,1),(b34,2),(b439,1),(b169,2),(b36,2),(b171,1),(b555,1),(b79,1),(b392,1),(b393,1),(b298,1),(b301,1),(b119,1),(b173,1),(b149,1),(b299,1),(b632,1),(b300,2),(b395,1),(b557,2),(b42,1),(b238,1),(b396,1),(b764,1),(b446,1),(b178,1),(b686,1),(b2570,1),(b45,1),(b47,1),(b1565,1),(b184,1),(b834,1),(b308,1),(b1477,1),(b401,1),(b848,1),(b1950,1),(b4030,1),(b767,1),(b816,1),(b610,1),(b640,1),(b3068,1),(b496,1),(b313,1),(b1733,1),(b264,1),(b403,1),(b566,1),(b479,1),(b1491,1),(b703,1),(b192,1),(b1680,1),(b643,1),(b194,1),(b644,1),(b3327,1),(b735,1),(b71,1),(b1158,1),(b487,1),(b1725,1),(b648,1),(b319,1),(b1952,1),(b3598,1),(b415,1),(b4031,1),(b1062,1),(b907,1),(b326,1),(b1009,1),(b841,1),(b2427,1),(b3599,1),(b2429,1),(b145,1),(b4033,1),(b779,1),(b1066,1),(b1011,1),(b227,1),(b229,1),(b4034,1),(b4035,1),(b511,1),(b4036,1),(b4038,1),(b4039,1),(b2431,1),(b1739,1),(b4041,1),(b237,1),(b3544,1),(b3114,1),(b2436,1),(b723,1),(b2794,1),(b3603,1),(b3545,1),(b4043,1),(b1963,1),(b3551,1),(b3117,1),(b879,1),(b3557,1),(b2054,1)],9),
    ([(b0,245),(b1,85),(b2,39),(b3,25),(b4,16),(b5,15),(b6,9),(b7,9),(b8,10),(b9,2),(b10,4),(b11,6),(b12,2),(b13,2),(b14,2),(b15,3),(b16,1),(b17,4),(b18,2),(b19,2),(b94,2),(b20,5),(b90,2),(b21,1),(b22,2),(b23,2),(b24,1),(b164,1),(b25,2),(b26,1),(b27,4),(b28,1),(b29,2),(b198,1),(b207,1),(b96,1),(b78,1),(b224,1),(b87,1),(b166,1),(b167,1),(b287,1),(b32,1),(b190,1),(b439,1),(b35,2),(b244,1),(b555,1),(b79,1),(b392,2),(b297,1),(b277,1),(b298,2),(b301,1),(b119,1),(b149,1),(b632,1),(b135,1),(b548,1),(b590,1),(b354,1),(b40,1),(b41,2),(b557,1),(b238,1),(b764,1),(b177,1),(b410,1),(b633,2),(b209,1),(b45,1),(b47,1),(b289,1),(b634,1),(b290,1),(b635,1),(b186,1),(b699,1),(b1399,1),(b1763,1),(b308,1),(b2637,1),(b1003,1),(b562,1),(b310,1),(b639,1),(b60,1),(b3886,1),(b1974,2),(b566,1),(b2314,1),(b4044,1),(b568,1),(b69,1),(b3563,1),(b314,1),(b485,1),(b317,1),(b487,1),(b3616,1),(b902,1),(b837,1),(b957,1),(b1059,1),(b706,1),(b654,1),(b82,1),(b325,1),(b4045,1),(b1525,1),(b503,1),(b4046,1),(b2435,1),(b3621,1),(b3566,1),(b966,1),(b2048,1),(b917,1),(b1779,1),(b671,1),(b786,1),(b431,1),(b4047,1),(b519,1),(b349,1),(b1014,1),(b526,1),(b3143,1),(b730,1),(b1339,1),(b3573,1),(b1020,1),(b3575,1),(b1791,1),(b2053,1),(b1357,1),(b2085,1),(b2062,1)],9),
    ([(b0,213),(b1,85),(b2,43),(b3,21),(b4,16),(b5,13),(b6,6),(b7,14),(b8,9),(b9,6),(b10,7),(b11,3),(b12,5),(b13,4),(b14,3),(b15,2),(b17,1),(b18,2),(b19,3),(b94,2),(b20,2),(b90,3),(b22,2),(b23,2),(b24,1),(b25,4),(b26,1),(b28,2),(b74,1),(b165,1),(b207,2),(b96,1),(b353,1),(b87,1),(b64,2),(b166,1),(b167,1),(b287,1),(b32,2),(b33,3),(b169,1),(b35,1),(b358,1),(b171,2),(b37,1),(b471,1),(b297,2),(b277,1),(b173,1),(b632,1),(b590,1),(b150,1),(b1335,1),(b472,2),(b697,2),(b42,1),(b144,1),(b381,1),(b258,1),(b1049,1),(b46,1),(b829,1),(b246,1),(b1315,1),(b742,1),(b834,1),(b1219,1),(b52,1),(b53,1),(b830,2),(b562,1),(b1088,1),(b768,1),(b745,1),(b563,1),(b640,1),(b60,1),(b703,1),(b4048,1),(b1806,1),(b568,1),(b406,1),(b2035,1),(b2324,1),(b201,1),(b773,1),(b2087,1),(b706,1),(b80,1),(b4049,1),(b3493,1),(b82,1),(b1569,1),(b1812,1),(b1064,1),(b3585,1),(b423,1),(b2843,1),(b426,1),(b516,1),(b1383,1),(b2844,1),(b1822,1),(b1069,1),(b1077,1),(b445,1),(b2100,1),(b361,1),(b2569,1),(b730,1),(b2334,1),(b2069,1),(b2370,1),(b376,1),(b1649,1),(b2078,1),(b2848,1),(b1206,1),(b1406,1),(b2852,1),(b3853,1),(b2084,1),(b3854,1),(b148,1)],9),
    ([(b0,230),(b1,70),(b2,19),(b3,24),(b4,11),(b5,9),(b6,5),(b7,10),(b8,8),(b9,8),(b10,7),(b11,3),(b12,4),(b13,2),(b14,4),(b15,4),(b16,1),(b17,4),(b18,4),(b19,1),(b20,1),(b21,1),(b22,2),(b24,2),(b25,1),(b26,1),(b27,2),(b28,1),(b29,1),(b74,1),(b165,2),(b353,1),(b30,3),(b31,1),(b87,1),(b64,1),(b166,1),(b167,2),(b134,3),(b287,1),(b32,1),(b33,1),(b34,2),(b169,1),(b37,1),(b555,1),(b79,1),(b298,2),(b173,2),(b48,1),(b300,1),(b501,1),(b1335,1),(b366,1),(b558,1),(b43,1),(b381,1),(b686,1),(b46,1),(b246,1),(b184,1),(b635,1),(b699,1),(b1095,1),(b52,1),(b53,1),(b55,1),(b831,1),(b658,1),(b640,1),(b702,1),(b2578,1),(b60,1),(b403,1),(b4050,1),(b404,1),(b1221,1),(b1421,1),(b3855,1),(b1682,1),(b1423,1),(b70,1),(b4051,1),(b648,1),(b201,1),(b1426,1),(b773,1),(b2579,1),(b2125,1),(b2346,1),(b203,1),(b494,1),(b204,1),(b958,1),(b3287,1),(b2862,1),(b2863,1),(b497,1),(b498,1),(b2864,1),(b92,1),(b2373,1),(b227,1),(b229,1),(b1436,1),(b2097,1),(b2504,1),(b2867,1),(b431,1),(b672,1),(b1110,1),(b237,1),(b591,1),(b1013,1),(b1181,1),(b1692,1),(b2106,1),(b1265,1),(b2878,1),(b1709,1),(b3865,1),(b3867,1),(b2113,1),(b1206,1),(b3853,1),(b3854,1),(b276,1),(b2609,1),(b2610,1)],9),
    ([(b0,326),(b1,70),(b2,29),(b3,26),(b4,13),(b5,18),(b6,5),(b7,8),(b8,8),(b9,2),(b10,3),(b11,7),(b12,2),(b13,1),(b14,2),(b15,5),(b16,2),(b17,3),(b18,3),(b19,2),(b94,1),(b20,2),(b90,4),(b21,1),(b22,2),(b26,1),(b27,2),(b28,3),(b29,2),(b198,3),(b207,1),(b353,1),(b167,1),(b134,2),(b287,1),(b32,1),(b439,1),(b35,1),(b36,1),(b37,1),(b244,1),(b555,1),(b393,1),(b298,2),(b173,1),(b149,1),(b135,1),(b590,1),(b150,1),(b42,1),(b1451,1),(b686,1),(b209,1),(b302,1),(b551,1),(b290,1),(b183,1),(b304,2),(b635,1),(b699,1),(b1476,1),(b505,1),(b1004,1),(b57,1),(b475,1),(b58,1),(b60,1),(b479,1),(b1221,1),(b644,1),(b3855,1),(b69,1),(b197,1),(b314,1),(b1056,1),(b317,1),(b320,1),(b649,1),(b2324,1),(b570,1),(b493,1),(b2088,1),(b838,1),(b1101,1),(b2531,1),(b82,1),(b907,1),(b2127,1),(b84,1),(b1163,1),(b2091,1),(b330,1),(b3888,1),(b1064,1),(b503,1),(b1489,1),(b3890,1),(b2883,1),(b966,1),(b516,1),(b2048,1),(b1241,1),(b345,1),(b719,1),(b349,1),(b122,1),(b3894,1),(b2136,1),(b526,1),(b2888,1),(b3897,1),(b1292,1),(b1753,1),(b371,1),(b1265,1),(b1203,1),(b3865,1),(b2137,1),(b3867,1),(b2053,1),(b2628,1),(b1218,1),(b2062,1)],9),
    ([(b0,216),(b1,86),(b2,28),(b3,26),(b4,15),(b5,8),(b6,4),(b7,14),(b8,7),(b9,6),(b10,4),(b11,8),(b12,2),(b13,5),(b14,6),(b15,2),(b17,2),(b18,3),(b19,1),(b94,1),(b20,3),(b90,1),(b21,1),(b23,1),(b24,1),(b164,1),(b25,4),(b26,1),(b27,2),(b28,2),(b29,2),(b198,1),(b74,1),(b30,1),(b31,2),(b87,1),(b166,2),(b167,1),(b134,1),(b190,1),(b439,1),(b169,1),(b36,1),(b37,2),(b298,1),(b299,1),(b175,1),(b48,1),(b590,1),(b150,1),(b300,1),(b697,1),(b144,1),(b396,1),(b633,1),(b45,1),(b46,1),(b127,1),(b1565,1),(b634,1),(b1095,1),(b687,1),(b52,1),(b1051,1),(b402,1),(b1036,1),(b56,1),(b1088,1),(b1052,1),(b563,1),(b639,1),(b610,1),(b895,1),(b313,1),(b60,1),(b566,1),(b479,1),(b404,1),(b1421,1),(b568,1),(b69,1),(b73,1),(b1056,1),(b318,1),(b319,1),(b412,1),(b1766,1),(b76,1),(b1629,1),(b414,1),(b957,1),(b903,1),(b2144,1),(b418,1),(b1010,1),(b3888,1),(b1064,1),(b2901,1),(b215,1),(b88,1),(b3890,1),(b426,1),(b3913,1),(b102,1),(b2146,1),(b1012,1),(b671,1),(b349,1),(b1742,1),(b3894,1),(b441,1),(b855,1),(b449,1),(b1262,1),(b3897,1),(b1292,1),(b126,1),(b2069,1),(b143,1),(b2078,1),(b1760,1),(b2661,1),(b4055,1),(b2084,1),(b4057,1),(b4062,1),(b463,1),(b1218,1)],9),
    ([(b0,221),(b1,72),(b2,35),(b3,24),(b4,10),(b5,12),(b6,10),(b7,10),(b8,9),(b9,6),(b10,5),(b11,4),(b12,3),(b13,3),(b14,3),(b15,4),(b16,3),(b17,5),(b18,3),(b19,1),(b94,3),(b90,4),(b22,3),(b23,1),(b24,2),(b25,1),(b27,5),(b28,1),(b29,1),(b198,2),(b165,3),(b353,1),(b30,2),(b31,2),(b167,1),(b174,1),(b169,1),(b37,2),(b555,1),(b392,1),(b471,1),(b298,1),(b173,1),(b394,1),(b299,1),(b1335,1),(b41,1),(b42,1),(b686,1),(b633,1),(b46,1),(b127,1),(b246,1),(b634,1),(b520,1),(b189,1),(b1095,1),(b52,1),(b56,1),(b1052,2),(b639,1),(b894,1),(b640,1),(b264,1),(b1180,1),(b702,1),(b2156,1),(b479,1),(b703,1),(b193,1),(b482,1),(b377,1),(b69,1),(b485,1),(b901,1),(b202,1),(b77,1),(b654,1),(b2666,1),(b2936,1),(b203,1),(b80,1),(b205,1),(b2157,1),(b4063,1),(b3287,1),(b1976,1),(b841,1),(b497,1),(b499,1),(b1276,1),(b3261,1),(b1977,1),(b88,1),(b423,1),(b1525,1),(b504,1),(b506,1),(b426,1),(b3922,1),(b3913,1),(b102,1),(b1774,1),(b1776,1),(b1891,1),(b2097,1),(b2504,1),(b671,1),(b4065,1),(b4066,1),(b519,1),(b1984,1),(b1985,1),(b1181,1),(b680,1),(b1586,1),(b126,1),(b2106,1),(b254,1),(b4071,1),(b143,1),(b879,1),(b1996,1),(b2113,1),(b554,1),(b4074,1),(b3280,1),(b3283,1)],9),
    ([(b0,252),(b1,67),(b2,31),(b3,27),(b4,10),(b5,14),(b6,7),(b7,11),(b8,3),(b9,5),(b10,7),(b11,5),(b12,7),(b13,1),(b14,6),(b15,4),(b16,3),(b17,3),(b19,2),(b20,3),(b22,1),(b23,3),(b24,1),(b164,1),(b25,1),(b26,1),(b27,1),(b28,2),(b198,1),(b165,1),(b207,2),(b353,1),(b224,1),(b30,1),(b167,2),(b134,2),(b287,1),(b190,1),(b33,1),(b464,1),(b34,1),(b169,1),(b358,1),(b36,1),(b328,1),(b171,1),(b244,1),(b471,1),(b277,1),(b173,1),(b394,1),(b299,1),(b211,1),(b590,1),(b150,2),(b40,1),(b446,1),(b178,1),(b240,1),(b45,1),(b559,1),(b127,1),(b181,1),(b1229,1),(b699,1),(b189,1),(b401,1),(b1051,1),(b2721,1),(b1318,1),(b475,1),(b58,1),(b2205,1),(b65,1),(b479,1),(b703,1),(b193,1),(b898,1),(b4050,1),(b68,2),(b69,1),(b197,1),(b71,1),(b320,1),(b902,1),(b1099,1),(b202,1),(b654,1),(b1768,1),(b2723,1),(b205,1),(b1102,1),(b2531,1),(b1569,1),(b571,1),(b2127,1),(b3289,1),(b4075,1),(b497,1),(b498,1),(b2005,1),(b503,1),(b4076,1),(b1928,1),(b3922,1),(b1280,1),(b4077,1),(b227,1),(b2728,1),(b4079,1),(b917,1),(b1241,1),(b1285,1),(b1778,1),(b3291,1),(b588,1),(b116,1),(b721,1),(b2009,1),(b2136,1),(b2730,1),(b2731,1),(b594,1),(b855,1),(b526,1),(b1181,1),(b4080,1),(b2732,1),(b2733,1),(b254,1),(b1120,1),(b1791,1),(b3298,1),(b1203,1),(b2016,1),(b2738,1),(b3305,1),(b1147,1),(b2137,1)],9),
    ([(b0,288),(b1,80),(b2,54),(b3,30),(b4,17),(b5,12),(b6,7),(b7,10),(b8,7),(b9,6),(b10,7),(b11,5),(b12,1),(b13,4),(b14,6),(b15,2),(b16,1),(b17,3),(b18,3),(b19,2),(b90,2),(b21,2),(b23,3),(b24,2),(b25,1),(b26,1),(b27,2),(b28,2),(b29,3),(b198,1),(b74,1),(b207,3),(b353,1),(b224,1),(b30,2),(b134,1),(b287,1),(b34,1),(b169,2),(b35,1),(b36,1),(b171,1),(b471,1),(b277,4),(b298,1),(b394,1),(b632,1),(b175,1),(b144,1),(b1451,1),(b44,1),(b127,1),(b180,1),(b246,1),(b698,1),(b181,1),(b752,1),(b635,1),(b263,1),(b939,1),(b1051,1),(b402,1),(b1207,1),(b1036,1),(b1088,1),(b638,1),(b563,1),(b894,1),(b476,1),(b1419,1),(b895,1),(b313,1),(b702,1),(b1155,1),(b65,1),(b1922,1),(b195,1),(b1421,1),(b770,1),(b1806,1),(b405,1),(b568,1),(b197,1),(b71,1),(b1348,1),(b317,1),(b648,1),(b1807,1),(b901,1),(b2267,1),(b570,1),(b491,1),(b3314,1),(b1768,1),(b903,1),(b203,1),(b1811,1),(b4081,1),(b2144,1),(b2022,1),(b84,1),(b208,1),(b1524,1),(b2740,1),(b842,1),(b662,1),(b1170,1),(b3316,1),(b2025,1),(b223,1),(b846,1),(b781,1),(b1241,1),(b2744,1),(b2746,1),(b1535,1),(b4082,1),(b2146,1),(b1778,1),(b1175,1),(b2029,1),(b1822,1),(b4083,1),(b522,1),(b680,1),(b1186,1),(b1262,1),(b1551,1),(b1896,1),(b795,1),(b2750,1),(b3323,1),(b1911,1),(b1921,1)],9),
    ([(b0,207),(b1,81),(b2,36),(b3,30),(b4,13),(b5,6),(b6,8),(b7,11),(b8,6),(b9,5),(b10,3),(b11,4),(b12,3),(b13,6),(b14,1),(b15,3),(b16,3),(b18,3),(b19,3),(b94,1),(b20,2),(b21,1),(b22,1),(b23,1),(b25,1),(b26,1),(b27,1),(b28,1),(b29,1),(b198,1),(b165,2),(b207,3),(b353,1),(b30,2),(b31,2),(b64,1),(b134,1),(b32,1),(b174,1),(b190,1),(b464,1),(b34,1),(b168,1),(b328,1),(b555,1),(b392,1),(b297,1),(b556,1),(b298,2),(b149,1),(b394,2),(b299,1),(b495,1),(b175,1),(b548,1),(b40,1),(b248,2),(b178,1),(b1049,1),(b209,1),(b47,1),(b180,1),(b246,1),(b182,1),(b635,1),(b235,1),(b399,1),(b766,1),(b402,1),(b1003,1),(b270,1),(b1860,1),(b1418,1),(b475,1),(b640,1),(b1419,1),(b313,1),(b832,1),(b62,1),(b2156,1),(b479,1),(b703,1),(b1220,1),(b405,1),(b568,1),(b69,1),(b3333,1),(b487,1),(b1223,1),(b320,1),(b1224,1),(b203,1),(b1811,1),(b1630,1),(b2157,1),(b325,1),(b327,1),(b842,1),(b1276,1),(b1925,1),(b1571,1),(b2037,1),(b4084,1),(b503,1),(b2752,1),(b93,1),(b504,1),(b1280,1),(b4085,1),(b1490,1),(b1242,1),(b585,1),(b107,1),(b1285,1),(b851,1),(b431,1),(b1248,1),(b591,1),(b4086,1),(b721,1),(b4087,1),(b526,1),(b4088,1),(b3344,1),(b1181,1),(b1581,1),(b4089,1),(b680,1),(b1936,1),(b2754,1),(b1944,1),(b1267,1),(b1664,1),(b1948,1),(b4097,1),(b4112,1)],9)]
    971 19599159164781472440123662959919427383394045335050582585858631279872161684382115842474624427780947625796734971417919776807630219499656748096173226879014638005036148877225982294240811425044619433342759021111845149703976438661045127009583979764640139441171259006205490085965835812258736089341694521702591676716565311249134258912397310212962658785051290315521113649665291584561465550144101086635200603105356165918006251158215544786520338698149261656404901331617600016140297566636231618599808531712423513749132234019435467376812228066162270452144155185764971896910906576426093547613401813867892648840942231885592449784140793071688255875436191879502419983945509765178697849906616251594637027508822418697432483747024602846879015530617084737603129399754790280902104696717732562928152856599570458454060249259974044600374045763583344640000000000000000000000000000000000000000 981 125638457335651959728697599173051845073318701491119253767066632235559615370487735119978389917076296222384242950336878411547474750817746414881835062500047417143166934135158391093469947982236133903517430678776904619731028567615644987714863132370533426734426274202924332788664094820715477707981859566093642996561562981161772793834713074201650916520959628754400836844200428818307183675111499338564434836642386296484377870534691413811013977762892155876128841096351830108320129969137302527057152646104766579680576035652730524088475746185432562805585583302082462777532723313122223531117861295503111752253997546069504119191956618164215625709678820571265547988985497423709812934464546847810230982481407837527873138082322752595931250593719647049652877745001101353576653558620944958988105038308314984347420185654556922714579700281725227036149332024754176000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass981 : Run 981 125638457335651959728697599173051845073318701491119253767066632235559615370487735119978389917076296222384242950336878411547474750817746414881835062500047417143166934135158391093469947982236133903517430678776904619731028567615644987714863132370533426734426274202924332788664094820715477707981859566093642996561562981161772793834713074201650916520959628754400836844200428818307183675111499338564434836642386296484377870534691413811013977762892155876128841096351830108320129969137302527057152646104766579680576035652730524088475746185432562805585583302082462777532723313122223531117861295503111752253997546069504119191956618164215625709678820571265547988985497423709812934464546847810230982481407837527873138082322752595931250593719647049652877745001101353576653558620944958988105038308314984347420185654556922714579700281725227036149332024754176000000000000000000000000000000000 991 868565825776539906073901146259382372459808730401823334687446798288133027502572991275736652142417923145365650763052341585036866958822009174233303193464634943552314464997954987377221119885941432611096099682928523407596816511172865973341233130326793294648557917118122489281075256904588466137635385940907790928701131544272885593524397431281948630117597416334891601153151969370953564801767134582864988141561586186836822899683242202551758936441282072799677076697943980807152681552223292195007845538498286847157952366279480639221975274462817990486291613225255756226527010283792839184968254623489867376996005954670311134900618761439518430593243154095578586456477367745413532868496978554376386412308753090302697763465865480512206687514788568667714381500508250563405294801504727362813228672148137271243121395744106796112440236046622481919591739716871026292817920000000000000000000000000000000000 :=
  sound [
    ([(b0,278),(b1,92),(b2,33),(b3,27),(b4,11),(b5,13),(b6,5),(b7,9),(b8,8),(b9,5),(b10,4),(b11,4),(b12,1),(b13,7),(b14,3),(b15,3),(b16,2),(b17,4),(b18,3),(b19,2),(b94,2),(b20,2),(b90,3),(b21,2),(b22,1),(b25,1),(b26,1),(b27,1),(b28,3),(b29,1),(b198,1),(b74,2),(b207,2),(b353,1),(b30,1),(b64,1),(b134,1),(b287,2),(b174,1),(b34,1),(b169,4),(b35,1),(b36,1),(b328,1),(b171,1),(b392,2),(b277,1),(b172,1),(b393,1),(b394,1),(b299,1),(b632,1),(b175,1),(b39,1),(b548,1),(b557,1),(b144,1),(b178,1),(b44,1),(b1149,1),(b951,1),(b1416,1),(b634,1),(b183,1),(b185,1),(b699,1),(b1949,1),(b400,1),(b401,1),(b1051,1),(b329,1),(b636,1),(b562,1),(b563,1),(b1318,1),(b658,1),(b475,1),(b640,1),(b312,1),(b1680,1),(b1596,1),(b1271,1),(b898,1),(b199,1),(b406,1),(b4113,1),(b2755,1),(b318,1),(b801,1),(b320,1),(b649,1),(b4114,1),(b1630,1),(b2566,1),(b1010,1),(b1064,1),(b778,1),(b2756,1),(b220,1),(b781,1),(b1531,1),(b516,1),(b1282,1),(b1241,1),(b2038,1),(b104,1),(b1960,1),(b1012,1),(b784,1),(b4115,1),(b3364,1),(b672,1),(b1893,1),(b2757,1),(b721,1),(b2041,1),(b1290,1),(b734,1),(b1964,1),(b1699,1),(b799,1),(b741,1),(b2577,1),(b1967,1),(b1664,1),(b4120,1),(b2045,1),(b4130,1)],9),
    ([(b0,255),(b1,81),(b2,44),(b3,27),(b4,17),(b5,18),(b6,9),(b7,10),(b8,5),(b9,6),(b10,1),(b11,6),(b12,2),(b13,3),(b14,2),(b15,1),(b16,1),(b17,3),(b18,3),(b94,4),(b20,1),(b21,2),(b22,1),(b24,3),(b25,1),(b26,2),(b28,2),(b29,1),(b198,1),(b165,1),(b207,1),(b353,1),(b30,1),(b31,1),(b87,1),(b166,1),(b134,1),(b32,1),(b464,1),(b439,1),(b169,2),(b35,1),(b140,1),(b36,1),(b555,2),(b277,1),(b556,1),(b298,1),(b299,1),(b495,1),(b175,1),(b590,1),(b300,1),(b238,1),(b396,2),(b43,1),(b951,1),(b246,2),(b101,1),(b290,1),(b304,2),(b235,1),(b187,1),(b699,1),(b50,1),(b1317,1),(b1095,1),(b687,1),(b53,1),(b309,1),(b767,1),(b768,1),(b1052,1),(b745,1),(b1365,1),(b1420,1),(b566,1),(b1491,1),(b703,1),(b4131,1),(b1680,2),(b898,1),(b770,1),(b568,1),(b222,1),(b835,1),(b487,1),(b648,1),(b319,1),(b1321,1),(b772,1),(b4132,1),(b3928,1),(b80,1),(b82,1),(b958,1),(b3929,1),(b909,1),(b1328,1),(b2759,1),(b1434,1),(b781,1),(b1980,1),(b1982,1),(b847,1),(b1929,1),(b719,1),(b3935,1),(b783,1),(b1739,1),(b4133,1),(b1440,1),(b672,1),(b349,1),(b2585,1),(b1444,1),(b1450,1),(b1586,1),(b795,1),(b1699,1),(b1993,1),(b4137,1),(b3939,1),(b1589,1),(b3944,1),(b3763,1),(b2054,1),(b4145,1)],9),
    ([(b0,288),(b1,72),(b2,36),(b3,29),(b4,13),(b5,10),(b6,7),(b7,5),(b8,8),(b9,3),(b10,4),(b11,7),(b12,2),(b13,2),(b14,2),(b15,1),(b16,1),(b17,5),(b18,1),(b19,4),(b20,2),(b90,1),(b21,1),(b22,2),(b23,2),(b164,1),(b25,1),(b26,1),(b27,2),(b29,1),(b96,2),(b30,2),(b166,1),(b174,1),(b190,1),(b33,1),(b34,1),(b168,2),(b358,1),(b244,1),(b79,2),(b225,1),(b394,1),(b299,1),(b495,1),(b1335,1),(b40,1),(b41,1),(b315,1),(b396,1),(b381,1),(b209,1),(b45,1),(b127,1),(b112,1),(b246,1),(b182,1),(b289,1),(b125,1),(b185,1),(b800,1),(b1079,1),(b765,1),(b939,1),(b52,2),(b1051,1),(b402,1),(b562,1),(b884,1),(b640,1),(b832,1),(b2001,1),(b703,1),(b192,1),(b770,1),(b487,1),(b1952,1),(b931,1),(b1485,1),(b203,1),(b325,1),(b2566,1),(b2901,1),(b145,1),(b2129,1),(b423,1),(b503,1),(b1171,1),(b426,1),(b3071,1),(b1490,1),(b918,1),(b719,1),(b107,1),(b1779,1),(b851,1),(b784,1),(b1739,1),(b1494,1),(b3072,1),(b1742,1),(b1743,1),(b445,1),(b2011,1),(b526,1),(b3947,1),(b1181,1),(b1185,1),(b4146,1),(b795,1),(b799,1),(b3950,1),(b1760,1),(b3083,1),(b2577,1),(b1618,1),(b3954,1),(b4152,1),(b3090,1),(b4155,1),(b3095,1),(b3783,1),(b2085,1)],9),
    ([(b0,197),(b1,79),(b2,26),(b3,23),(b4,17),(b5,10),(b6,8),(b7,8),(b8,6),(b9,3),(b10,4),(b11,2),(b13,5),(b14,3),(b15,3),(b16,3),(b17,3),(b18,3),(b19,4),(b20,2),(b90,2),(b21,3),(b22,1),(b164,1),(b25,3),(b26,1),(b27,2),(b28,1),(b29,2),(b198,2),(b74,1),(b165,1),(b353,1),(b31,1),(b167,1),(b168,1),(b140,1),(b36,1),(b328,2),(b244,1),(b79,1),(b225,1),(b556,2),(b301,1),(b119,2),(b394,1),(b150,1),(b1335,1),(b40,1),(b42,1),(b144,1),(b396,1),(b764,1),(b177,1),(b1451,1),(b446,1),(b178,1),(b47,2),(b125,1),(b185,1),(b699,1),(b1316,1),(b1105,1),(b939,1),(b52,1),(b562,1),(b638,1),(b563,1),(b1365,1),(b58,1),(b832,1),(b60,1),(b157,1),(b2156,1),(b1516,1),(b69,1),(b2645,1),(b835,1),(b406,1),(b862,1),(b320,1),(b201,1),(b1629,1),(b1099,1),(b2936,1),(b80,1),(b494,1),(b415,1),(b2962,1),(b1102,1),(b1812,1),(b842,1),(b497,1),(b498,1),(b1010,1),(b4157,1),(b93,1),(b3105,1),(b1528,1),(b95,1),(b1772,1),(b1531,1),(b3956,1),(b847,1),(b1241,1),(b2239,1),(b1774,1),(b1776,1),(b1012,1),(b1779,1),(b3111,1),(b851,1),(b3112,1),(b114,1),(b349,1),(b2585,1),(b4086,1),(b3958,1),(b4158,1),(b1641,1),(b3960,1),(b734,1),(b1120,1),(b741,1),(b3120,1),(b1147,1),(b3808,1),(b3125,1),(b4097,1),(b148,1),(b4112,1)],9),
    ([(b0,288),(b1,91),(b2,34),(b3,22),(b4,21),(b5,11),(b6,6),(b7,13),(b8,5),(b9,8),(b10,8),(b11,4),(b12,1),(b13,4),(b14,5),(b15,1),(b16,4),(b17,3),(b18,4),(b19,1),(b94,3),(b20,2),(b90,2),(b21,1),(b22,1),(b23,1),(b24,2),(b25,1),(b26,1),(b27,1),(b28,2),(b198,1),(b74,1),(b165,1),(b207,2),(b353,1),(b30,2),(b87,2),(b166,2),(b167,2),(b134,2),(b174,1),(b33,1),(b169,2),(b35,2),(b358,1),(b140,1),(b36,1),(b37,1),(b555,1),(b297,2),(b277,1),(b298,2),(b301,1),(b119,1),(b173,1),(b149,1),(b299,1),(b632,1),(b495,1),(b175,1),(b211,1),(b150,2),(b42,1),(b396,1),(b43,1),(b177,1),(b45,1),(b47,1),(b698,1),(b182,1),(b290,1),(b186,1),(b187,1),(b188,1),(b50,1),(b52,1),(b1051,1),(b617,1),(b402,1),(b329,1),(b2259,1),(b767,1),(b1088,1),(b638,1),(b1052,1),(b894,1),(b478,1),(b1155,1),(b192,1),(b953,1),(b1681,1),(b68,1),(b3656,1),(b69,1),(b772,1),(b570,1),(b4159,1),(b3132,1),(b654,1),(b80,1),(b415,1),(b204,1),(b3195,1),(b206,1),(b1812,1),(b418,1),(b959,1),(b279,1),(b498,1),(b2469,1),(b778,1),(b3133,1),(b1170,1),(b3448,1),(b4160,1),(b426,1),(b4161,1),(b3134,1),(b1490,1),(b2048,1),(b104,1),(b3136,1),(b107,1),(b1175,1),(b783,1),(b1893,1),(b1014,1),(b1186,1),(b4163,1),(b1020,1),(b3147,1),(b3668,1),(b3820,1),(b4120,1),(b276,1),(b4130,1)],9),
    ([(b0,203),(b1,79),(b2,37),(b3,32),(b4,11),(b5,16),(b6,8),(b7,9),(b8,3),(b9,2),(b10,5),(b11,3),(b12,4),(b13,4),(b14,2),(b15,2),(b16,1),(b17,2),(b18,4),(b19,4),(b20,3),(b90,1),(b21,2),(b22,1),(b23,1),(b24,1),(b164,1),(b25,1),(b26,1),(b198,1),(b165,3),(b207,2),(b96,1),(b30,1),(b31,2),(b64,2),(b166,1),(b167,2),(b134,1),(b32,1),(b190,1),(b33,1),(b169,2),(b35,2),(b244,1),(b79,1),(b297,2),(b277,1),(b173,1),(b394,1),(b632,1),(b495,1),(b175,1),(b39,1),(b548,1),(b40,1),(b42,1),(b764,1),(b381,1),(b178,1),(b686,1),(b1049,1),(b302,1),(b1001,1),(b185,1),(b187,1),(b520,1),(b766,1),(b474,1),(b402,1),(b1088,1),(b311,1),(b264,1),(b2209,1),(b565,1),(b403,1),(b479,1),(b66,1),(b4131,1),(b1923,1),(b898,1),(b1348,1),(b1304,1),(b648,1),(b1224,1),(b1951,1),(b570,1),(b77,1),(b2088,1),(b4132,1),(b1768,1),(b903,1),(b203,1),(b656,1),(b325,1),(b907,1),(b572,1),(b2493,1),(b2565,1),(b2091,1),(b497,1),(b330,1),(b3156,1),(b1064,1),(b2024,1),(b779,1),(b576,1),(b93,1),(b4164,1),(b780,1),(b3157,1),(b1531,1),(b1929,1),(b345,1),(b1778,1),(b431,1),(b1248,1),(b1069,1),(b4165,1),(b4086,1),(b1077,1),(b1013,1),(b1935,1),(b3824,1),(b3162,1),(b1496,1),(b371,1),(b4166,1),(b3677,1),(b619,1),(b4168,1),(b4137,1),(b4097,1),(b4145,1),(b4112,1)],9),
    ([(b0,267),(b1,70),(b2,34),(b3,29),(b4,12),(b5,14),(b6,7),(b7,16),(b8,5),(b9,3),(b10,5),(b11,4),(b12,5),(b13,3),(b14,3),(b15,1),(b17,4),(b18,1),(b19,1),(b20,2),(b90,1),(b21,1),(b22,1),(b23,1),(b24,2),(b164,2),(b25,1),(b27,1),(b28,1),(b29,4),(b74,2),(b165,2),(b207,1),(b30,1),(b31,2),(b87,1),(b64,1),(b167,1),(b134,1),(b287,1),(b32,2),(b174,1),(b464,1),(b34,2),(b169,1),(b140,1),(b36,3),(b244,1),(b277,1),(b298,2),(b149,1),(b179,1),(b495,1),(b300,1),(b395,1),(b354,1),(b40,1),(b558,1),(b144,1),(b381,1),(b686,2),(b209,1),(b127,1),(b246,1),(b182,1),(b304,1),(b184,1),(b186,1),(b1095,1),(b329,1),(b831,1),(b884,1),(b768,1),(b638,1),(b745,1),(b1419,1),(b923,1),(b1420,1),(b702,1),(b403,1),(b2687,1),(b404,1),(b406,1),(b738,1),(b1308,1),(b4169,1),(b73,1),(b487,1),(b648,1),(b320,1),(b76,1),(b1952,1),(b4170,1),(b837,1),(b414,1),(b957,1),(b931,1),(b4171,1),(b493,1),(b653,1),(b654,1),(b2580,1),(b4172,1),(b1811,1),(b1731,1),(b325,1),(b4173,1),(b907,1),(b3177,1),(b3357,1),(b778,1),(b93,1),(b1734,1),(b229,1),(b966,1),(b516,1),(b104,1),(b2691,1),(b4175,1),(b1542,1),(b431,1),(b1740,1),(b3831,1),(b3184,1),(b1110,1),(b2693,1),(b4179,1),(b441,1),(b1014,1),(b4181,1),(b4146,1),(b689,1),(b4183,1),(b3686,1),(b1020,1),(b1026,1),(b4152,1),(b4155,1),(b4120,1),(b4130,1)],9),
    ([(b0,279),(b1,71),(b2,42),(b3,29),(b4,21),(b5,17),(b6,9),(b7,12),(b8,5),(b9,4),(b10,5),(b11,5),(b12,2),(b13,4),(b14,3),(b15,3),(b17,4),(b18,3),(b19,1),(b94,2),(b20,3),(b90,3),(b22,3),(b23,3),(b24,1),(b25,1),(b26,1),(b27,1),(b28,2),(b29,1),(b198,2),(b30,1),(b31,2),(b64,1),(b167,1),(b134,2),(b287,1),(b32,1),(b174,1),(b168,1),(b439,1),(b169,1),(b170,1),(b35,1),(b328,2),(b244,3),(b555,1),(b392,1),(b277,1),(b119,1),(b149,2),(b394,2),(b175,1),(b300,1),(b1335,1),(b42,1),(b238,1),(b446,1),(b1049,2),(b209,1),(b302,1),(b47,1),(b125,1),(b290,1),(b183,2),(b187,1),(b804,1),(b834,1),(b1079,1),(b939,1),(b400,1),(b52,1),(b562,1),(b496,1),(b58,1),(b2156,1),(b479,1),(b1567,1),(b4131,1),(b192,1),(b1923,1),(b898,1),(b195,1),(b2645,1),(b1792,1),(b406,1),(b4184,1),(b4185,1),(b957,1),(b4132,1),(b656,1),(b1062,1),(b82,1),(b84,1),(b1163,1),(b842,1),(b1064,1),(b2714,1),(b1066,1),(b1769,1),(b4186,1),(b4157,1),(b506,1),(b95,1),(b223,1),(b712,1),(b3755,1),(b3722,1),(b2380,1),(b516,1),(b4187,1),(b4189,1),(b1069,1),(b114,1),(b3765,1),(b3766,1),(b1077,1),(b4158,1),(b3767,1),(b1935,1),(b791,1),(b3769,1),(b247,1),(b802,1),(b3773,1),(b3776,1),(b4193,1),(b4137,1),(b1218,1),(b4145,1)],9),
    ([(b0,264),(b1,87),(b2,27),(b3,18),(b4,12),(b5,21),(b6,9),(b7,18),(b8,4),(b9,6),(b10,7),(b11,7),(b12,3),(b13,5),(b14,7),(b15,2),(b16,1),(b17,1),(b18,2),(b19,4),(b94,2),(b20,3),(b90,1),(b21,2),(b23,2),(b24,1),(b25,2),(b26,1),(b27,2),(b28,1),(b29,2),(b198,3),(b165,2),(b207,2),(b353,1),(b78,1),(b31,3),(b166,2),(b167,1),(b134,1),(b174,1),(b190,1),(b33,1),(b34,1),(b439,1),(b169,1),(b170,1),(b35,2),(b244,1),(b392,1),(b556,1),(b173,1),(b299,2),(b175,1),(b211,1),(b590,1),(b150,1),(b300,1),(b395,1),(b363,1),(b40,1),(b558,1),(b178,1),(b1149,1),(b46,2),(b698,1),(b181,1),(b54,1),(b235,1),(b188,1),(b1095,1),(b848,1),(b1950,1),(b52,1),(b53,1),(b636,1),(b884,1),(b56,1),(b58,1),(b1422,1),(b702,1),(b2385,1),(b405,1),(b1681,1),(b645,1),(b1723,1),(b4159,1),(b931,1),(b1768,1),(b903,1),(b203,1),(b82,1),(b206,1),(b571,1),(b3785,1),(b573,1),(b327,1),(b2024,1),(b500,1),(b844,1),(b88,1),(b1230,1),(b423,1),(b1232,1),(b95,1),(b3787,1),(b511,1),(b1736,1),(b583,1),(b850,1),(b1891,1),(b1778,1),(b431,1),(b114,1),(b3790,1),(b4194,1),(b854,1),(b1110,1),(b3544,1),(b4195,1),(b3792,1),(b597,1),(b4146,1),(b3793,1),(b362,1),(b2244,1),(b126,1),(b4197,1),(b1758,1),(b143,1),(b4152,1),(b4155,1),(b2252,1),(b4202,1)],9),
    ([(b0,247),(b1,67),(b2,41),(b3,29),(b4,14),(b5,11),(b6,10),(b7,6),(b8,7),(b9,8),(b10,5),(b11,4),(b12,3),(b13,4),(b14,1),(b15,3),(b18,2),(b19,2),(b94,2),(b20,1),(b90,1),(b21,2),(b22,3),(b23,1),(b24,1),(b25,1),(b26,1),(b28,1),(b29,3),(b198,3),(b74,1),(b165,1),(b207,1),(b353,1),(b30,1),(b166,1),(b167,1),(b134,1),(b35,1),(b328,3),(b171,1),(b244,1),(b277,2),(b393,1),(b298,2),(b301,2),(b173,1),(b179,1),(b299,1),(b135,1),(b175,1),(b176,1),(b150,1),(b395,1),(b472,1),(b363,1),(b557,1),(b42,1),(b366,1),(b558,1),(b381,1),(b47,2),(b125,1),(b290,1),(b183,2),(b635,1),(b305,1),(b188,1),(b520,1),(b1399,1),(b189,1),(b939,1),(b53,1),(b416,1),(b816,1),(b638,1),(b475,1),(b1419,1),(b311,1),(b702,1),(b2156,1),(b897,1),(b193,1),(b69,1),(b2860,1),(b2645,1),(b833,1),(b899,1),(b3563,1),(b1055,1),(b1272,1),(b647,1),(b487,1),(b648,1),(b2260,1),(b320,1),(b412,1),(b201,1),(b1629,1),(b3809,1),(b202,1),(b77,1),(b1811,1),(b415,1),(b656,1),(b206,1),(b2046,1),(b574,1),(b1163,1),(b498,1),(b145,1),(b1065,1),(b3811,1),(b1770,1),(b423,1),(b4157,1),(b1928,1),(b227,1),(b2865,1),(b516,1),(b429,1),(b1777,1),(b2866,1),(b3814,1),(b4203,1),(b1076,1),(b4158,1),(b4204,1),(b1181,1),(b678,1),(b4207,1),(b247,1),(b254,1),(b4208,1),(b2873,1),(b3770,1),(b2076,1),(b4211,1),(b2278,1),(b4212,1),(b4214,1),(b4220,1)],9)]
    981 125638457335651959728697599173051845073318701491119253767066632235559615370487735119978389917076296222384242950336878411547474750817746414881835062500047417143166934135158391093469947982236133903517430678776904619731028567615644987714863132370533426734426274202924332788664094820715477707981859566093642996561562981161772793834713074201650916520959628754400836844200428818307183675111499338564434836642386296484377870534691413811013977762892155876128841096351830108320129969137302527057152646104766579680576035652730524088475746185432562805585583302082462777532723313122223531117861295503111752253997546069504119191956618164215625709678820571265547988985497423709812934464546847810230982481407837527873138082322752595931250593719647049652877745001101353576653558620944958988105038308314984347420185654556922714579700281725227036149332024754176000000000000000000000000000000000 991 868565825776539906073901146259382372459808730401823334687446798288133027502572991275736652142417923145365650763052341585036866958822009174233303193464634943552314464997954987377221119885941432611096099682928523407596816511172865973341233130326793294648557917118122489281075256904588466137635385940907790928701131544272885593524397431281948630117597416334891601153151969370953564801767134582864988141561586186836822899683242202551758936441282072799677076697943980807152681552223292195007845538498286847157952366279480639221975274462817990486291613225255756226527010283792839184968254623489867376996005954670311134900618761439518430593243154095578586456477367745413532868496978554376386412308753090302697763465865480512206687514788568667714381500508250563405294801504727362813228672148137271243121395744106796112440236046622481919591739716871026292817920000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass991 : Run 991 868565825776539906073901146259382372459808730401823334687446798288133027502572991275736652142417923145365650763052341585036866958822009174233303193464634943552314464997954987377221119885941432611096099682928523407596816511172865973341233130326793294648557917118122489281075256904588466137635385940907790928701131544272885593524397431281948630117597416334891601153151969370953564801767134582864988141561586186836822899683242202551758936441282072799677076697943980807152681552223292195007845538498286847157952366279480639221975274462817990486291613225255756226527010283792839184968254623489867376996005954670311134900618761439518430593243154095578586456477367745413532868496978554376386412308753090302697763465865480512206687514788568667714381500508250563405294801504727362813228672148137271243121395744106796112440236046622481919591739716871026292817920000000000000000000000000000000000 1000 598929866158841291234429102104773596680022901886040339958748879253134990957007723506471033753814082576958239997859060030896842518655880693031539562722775300979257221557825105922641872210882946923790110591331254061247076345193539475988707705240864448082648234094127179054047316106186784320381272413114714178908812369896902243533301138332868827219222093945299779442418530267715731092930529590862849393153324305244288060501388656775132064189339941865124764841471198012377077960600065491885824219044197136684031232119542854868419463059534766673917642289895012578990174300793333055743424327631350387094890786518453567991416730679256150657751154027827390349087203092330292590170504761145062517779581859277622650134555228912966088480621676719547375234432656935889788543319872457612708277023766801027751649833361887353338270602876119669171664381050470632574156800000000000000000000000000000000000000000 :=
  sound [
    ([(b0,272),(b1,78),(b2,34),(b3,30),(b4,14),(b5,11),(b6,10),(b7,12),(b8,5),(b9,7),(b10,7),(b11,1),(b12,3),(b13,3),(b14,2),(b15,4),(b16,1),(b17,2),(b18,2),(b19,2),(b20,2),(b90,1),(b22,1),(b23,5),(b24,3),(b164,2),(b25,1),(b26,1),(b27,3),(b28,2),(b29,1),(b207,2),(b30,1),(b31,1),(b166,1),(b134,2),(b287,1),(b174,1),(b190,1),(b34,3),(b168,1),(b439,1),(b169,1),(b170,1),(b35,1),(b36,1),(b244,3),(b471,3),(b277,1),(b149,1),(b394,1),(b299,1),(b191,1),(b590,1),(b150,1),(b108,1),(b285,1),(b396,1),(b764,1),(b1049,1),(b209,1),(b698,1),(b181,1),(b1315,1),(b289,1),(b752,1),(b263,1),(b1096,1),(b53,1),(b1207,1),(b1003,1),(b562,1),(b637,1),(b311,1),(b58,1),(b478,1),(b1097,1),(b642,1),(b2879,1),(b65,2),(b898,1),(b482,1),(b568,1),(b197,1),(b4222,1),(b705,1),(b71,1),(b1975,1),(b317,1),(b487,1),(b1807,1),(b4223,1),(b412,1),(b570,1),(b4159,1),(b2064,1),(b1274,1),(b2088,1),(b877,1),(b656,1),(b707,1),(b572,1),(b2090,1),(b1524,1),(b3821,1),(b2091,1),(b498,1),(b4224,1),(b1064,1),(b2882,1),(b779,1),(b504,1),(b95,1),(b4161,1),(b4225,1),(b4227,1),(b509,1),(b4228,1),(b511,1),(b1981,1),(b1241,1),(b1535,1),(b4231,1),(b4232,1),(b431,1),(b114,1),(b2887,1),(b677,1),(b1585,1),(b362,1),(b1551,1),(b1586,1),(b4234,1),(b4236,1),(b4240,1),(b4244,1),(b3794,1),(b4247,1),(b1791,1),(b2309,1),(b4251,1),(b4255,1)],9),
    ([(b0,284),(b1,83),(b2,41),(b3,27),(b4,17),(b5,15),(b6,11),(b7,17),(b8,4),(b9,6),(b10,4),(b11,6),(b12,1),(b13,6),(b14,2),(b15,2),(b16,3),(b17,2),(b18,2),(b19,1),(b94,3),(b20,2),(b90,2),(b21,2),(b22,1),(b23,1),(b24,1),(b27,2),(b28,2),(b29,1),(b198,1),(b74,1),(b165,2),(b207,2),(b353,1),(b78,1),(b224,1),(b87,1),(b64,2),(b167,1),(b32,1),(b464,1),(b34,1),(b35,1),(b328,1),(b171,1),(b244,1),(b555,1),(b298,1),(b119,1),(b179,1),(b175,1),(b395,1),(b363,1),(b557,1),(b42,1),(b248,2),(b177,1),(b127,1),(b246,1),(b1315,1),(b941,1),(b125,1),(b635,1),(b188,1),(b473,1),(b189,1),(b1095,1),(b400,1),(b401,1),(b617,1),(b636,1),(b1678,1),(b562,1),(b1537,1),(b1764,1),(b1300,1),(b640,1),(b660,1),(b313,1),(b642,1),(b1923,1),(b482,1),(b3135,1),(b1806,1),(b568,1),(b197,1),(b73,1),(b318,1),(b648,1),(b4256,1),(b771,1),(b76,1),(b201,1),(b4257,1),(b570,1),(b837,1),(b4258,1),(b653,1),(b903,1),(b203,1),(b656,1),(b1630,1),(b206,1),(b4259,1),(b572,1),(b1226,1),(b573,1),(b2565,1),(b1571,1),(b3458,1),(b4261,1),(b510,1),(b516,1),(b429,1),(b2330,1),(b1604,1),(b4262,1),(b2332,1),(b4263,1),(b1822,1),(b1935,1),(b723,1),(b4264,1),(b359,1),(b597,1),(b1581,1),(b677,1),(b3816,1),(b2795,1),(b4265,1),(b380,1),(b2799,1),(b1791,1),(b4271,1),(b4273,1),(b2804,1),(b1664,1),(b4277,1)],9),
    ([(b0,249),(b1,79),(b2,40),(b3,35),(b4,5),(b5,14),(b6,7),(b7,11),(b8,5),(b9,9),(b10,7),(b11,6),(b12,4),(b13,10),(b14,1),(b15,3),(b16,2),(b17,2),(b19,3),(b94,1),(b20,1),(b90,1),(b21,2),(b22,2),(b23,1),(b24,2),(b25,3),(b26,3),(b27,2),(b29,1),(b165,4),(b207,1),(b353,1),(b224,1),(b30,2),(b31,2),(b166,2),(b167,1),(b134,1),(b32,2),(b34,1),(b439,1),(b36,1),(b328,1),(b37,1),(b392,1),(b225,1),(b297,3),(b277,1),(b172,1),(b298,1),(b394,1),(b299,1),(b39,1),(b150,1),(b300,2),(b395,1),(b986,1),(b558,1),(b209,1),(b951,1),(b246,1),(b182,1),(b101,1),(b125,1),(b634,1),(b183,2),(b185,1),(b699,1),(b1051,1),(b416,1),(b831,1),(b637,1),(b769,1),(b1418,1),(b640,1),(b311,1),(b313,1),(b923,1),(b1680,1),(b1596,1),(b1873,1),(b770,1),(b1806,1),(b69,1),(b199,1),(b1975,1),(b487,1),(b648,1),(b801,1),(b320,1),(b653,1),(b706,1),(b2580,1),(b2004,1),(b203,1),(b80,1),(b656,1),(b418,1),(b3336,1),(b1634,1),(b2348,1),(b2170,1),(b220,1),(b427,1),(b4213,1),(b4278,1),(b227,1),(b509,1),(b1067,1),(b4279,1),(b1981,1),(b230,1),(b1490,1),(b2808,1),(b430,1),(b2809,1),(b3340,1),(b107,1),(b786,1),(b1822,1),(b4280,1),(b445,1),(b1181,1),(b723,1),(b2015,1),(b4282,1),(b4284,1),(b730,1),(b4285,1),(b795,1),(b1699,1),(b4288,1),(b4290,1),(b2812,1),(b4295,1),(b4299,1),(b4304,1)],9),
    ([(b0,285),(b1,78),(b2,48),(b3,24),(b4,9),(b5,16),(b6,8),(b7,15),(b8,7),(b9,6),(b10,6),(b11,6),(b12,3),(b13,3),(b14,1),(b15,6),(b16,1),(b17,4),(b18,2),(b19,1),(b94,1),(b20,4),(b90,1),(b22,3),(b24,1),(b27,2),(b28,2),(b198,1),(b207,1),(b96,1),(b30,3),(b87,2),(b166,1),(b287,1),(b32,1),(b33,1),(b464,1),(b34,2),(b168,2),(b169,2),(b35,1),(b140,1),(b244,1),(b79,1),(b392,1),(b72,1),(b298,1),(b394,1),(b632,1),(b1335,1),(b40,1),(b41,1),(b557,1),(b42,1),(b238,1),(b178,1),(b44,1),(b209,1),(b46,1),(b47,1),(b829,1),(b698,1),(b941,1),(b634,1),(b635,1),(b185,1),(b186,1),(b520,1),(b699,1),(b834,1),(b53,1),(b1678,1),(b309,1),(b562,1),(b658,1),(b564,1),(b2020,1),(b2194,1),(b832,1),(b264,1),(b60,1),(b566,1),(b479,1),(b480,1),(b195,1),(b69,1),(b317,1),(b487,1),(b320,1),(b2813,1),(b773,1),(b77,1),(b3443,1),(b654,1),(b2814,1),(b3356,1),(b494,1),(b2021,1),(b2816,1),(b84,1),(b1103,1),(b2183,1),(b842,1),(b4305,1),(b1378,1),(b4306,1),(b4307,1),(b223,1),(b4308,1),(b1531,1),(b511,1),(b4309,1),(b513,1),(b4310,1),(b966,1),(b583,1),(b1241,1),(b851,1),(b786,1),(b1739,1),(b3627,1),(b445,1),(b1014,1),(b4312,1),(b3674,1),(b4313,1),(b4316,1),(b1339,1),(b3633,1),(b4318,1),(b3498,1),(b1020,1),(b4323,1),(b4324,1),(b4328,1),(b4331,1),(b1357,1),(b3681,1)],9),
    ([(b0,228),(b1,64),(b2,52),(b3,28),(b4,19),(b5,9),(b6,5),(b7,8),(b8,8),(b9,5),(b10,3),(b11,4),(b12,2),(b13,3),(b14,6),(b15,3),(b16,1),(b17,4),(b18,4),(b19,2),(b94,1),(b20,2),(b90,1),(b21,1),(b22,1),(b23,1),(b24,2),(b164,1),(b25,4),(b26,1),(b28,3),(b207,1),(b353,1),(b30,1),(b31,1),(b64,2),(b134,2),(b287,1),(b32,1),(b169,1),(b140,1),(b36,2),(b37,2),(b79,1),(b277,2),(b298,1),(b179,1),(b299,1),(b495,1),(b39,1),(b150,1),(b395,1),(b557,1),(b396,1),(b764,1),(b1049,1),(b829,1),(b181,1),(b54,2),(b290,1),(b235,1),(b1437,1),(b3438,1),(b474,1),(b1269,1),(b416,1),(b562,2),(b639,1),(b475,1),(b3637,1),(b312,1),(b58,1),(b642,1),(b192,1),(b575,1),(b69,1),(b1373,1),(b647,1),(b318,1),(b1100,1),(b442,1),(b1101,1),(b203,1),(b494,1),(b656,1),(b2196,1),(b82,1),(b3509,1),(b325,1),(b1427,1),(b4332,1),(b327,1),(b4333,1),(b2056,1),(b504,1),(b4335,1),(b580,1),(b4336,1),(b3514,1),(b2095,1),(b1383,1),(b1107,1),(b104,1),(b3682,1),(b1779,1),(b4337,1),(b1069,1),(b4338,1),(b1077,1),(b3640,1),(b445,1),(b1441,1),(b4340,1),(b1181,1),(b4341,1),(b2795,1),(b2243,1),(b245,1),(b1115,1),(b1118,1),(b1130,1),(b2799,1),(b1137,1),(b1026,1),(b1203,1),(b2804,1),(b1406,1),(b1152,1),(b3696,1),(b4342,1)],9),
    ([(b0,210),(b1,91),(b2,32),(b3,22),(b4,15),(b5,10),(b6,6),(b7,8),(b8,3),(b9,6),(b10,2),(b11,6),(b12,4),(b13,4),(b14,1),(b15,2),(b16,1),(b17,5),(b18,1),(b19,2),(b94,3),(b20,2),(b22,2),(b23,1),(b24,2),(b26,1),(b27,2),(b28,4),(b74,4),(b207,2),(b353,1),(b224,2),(b31,1),(b64,1),(b166,1),(b134,3),(b287,1),(b32,1),(b190,1),(b34,1),(b169,2),(b35,1),(b36,1),(b79,1),(b392,1),(b471,1),(b393,2),(b149,1),(b175,1),(b150,1),(b108,1),(b697,1),(b558,1),(b396,1),(b177,1),(b686,1),(b410,1),(b1049,1),(b698,2),(b182,1),(b187,1),(b308,1),(b401,1),(b52,1),(b1153,1),(b1478,1),(b831,1),(b767,1),(b1154,1),(b57,1),(b1278,1),(b59,1),(b642,1),(b1479,1),(b479,1),(b898,1),(b1421,1),(b568,1),(b3656,1),(b1423,1),(b406,1),(b2124,1),(b318,1),(b319,1),(b320,1),(b1426,1),(b1100,1),(b4343,1),(b654,1),(b903,1),(b494,1),(b1062,1),(b82,1),(b3287,1),(b907,1),(b326,1),(b1812,1),(b418,1),(b84,1),(b661,1),(b4344,1),(b1164,1),(b2266,1),(b1066,1),(b4345,1),(b3718,1),(b3720,1),(b1172,1),(b1436,1),(b3723,1),(b2808,1),(b1173,1),(b517,1),(b1241,1),(b2809,1),(b2671,1),(b1176,1),(b3725,1),(b1932,1),(b1177,1),(b349,1),(b1179,1),(b1110,1),(b2672,1),(b974,1),(b1111,1),(b680,1),(b1262,1),(b4347,1),(b4349,1),(b1196,1),(b980,1),(b1941,1),(b2812,1),(b4351,1),(b2678,1),(b4356,1),(b2686,1)],9),
    ([(b0,244),(b1,84),(b2,40),(b3,21),(b4,13),(b5,8),(b6,7),(b7,10),(b8,6),(b9,4),(b10,9),(b11,5),(b12,1),(b13,3),(b14,5),(b15,6),(b16,1),(b17,3),(b18,4),(b19,5),(b94,1),(b20,2),(b21,1),(b22,1),(b24,1),(b27,2),(b28,1),(b198,1),(b74,1),(b165,1),(b224,1),(b30,1),(b31,2),(b64,1),(b166,2),(b134,2),(b287,1),(b190,1),(b464,1),(b358,1),(b140,1),(b244,2),(b555,1),(b79,2),(b392,1),(b297,1),(b38,1),(b277,1),(b393,1),(b298,1),(b301,1),(b173,1),(b150,2),(b40,1),(b41,1),(b697,1),(b42,1),(b397,1),(b248,1),(b1149,1),(b47,1),(b803,1),(b101,1),(b1476,1),(b1950,2),(b1754,1),(b1096,1),(b561,1),(b1154,1),(b640,1),(b886,1),(b1954,1),(b264,1),(b565,1),(b60,1),(b479,1),(b1839,1),(b1156,1),(b1222,2),(b644,1),(b568,1),(b735,1),(b69,1),(b485,1),(b648,1),(b2249,1),(b4358,1),(b2813,1),(b957,1),(b2814,1),(b4359,1),(b415,1),(b4360,1),(b325,1),(b3741,1),(b2816,1),(b418,1),(b1009,1),(b1163,1),(b1276,1),(b3743,1),(b1228,1),(b1011,1),(b1489,1),(b1236,1),(b426,1),(b4362,1),(b4363,1),(b511,1),(b966,1),(b3398,1),(b431,1),(b519,1),(b591,1),(b4165,1),(b721,1),(b4364,1),(b1013,1),(b445,1),(b1259,1),(b1181,1),(b4366,1),(b1963,1),(b1496,1),(b2695,1),(b4166,1),(b613,1),(b4370,1),(b619,1),(b4168,1),(b2702,1),(b4376,1),(b2709,1),(b4387,1)],9),
    ([(b0,223),(b1,81),(b2,46),(b3,29),(b4,17),(b5,13),(b6,2),(b7,14),(b8,5),(b9,6),(b10,8),(b11,3),(b12,3),(b13,5),(b14,5),(b15,2),(b17,4),(b18,2),(b19,3),(b20,3),(b22,1),(b23,1),(b24,1),(b164,2),(b25,1),(b27,2),(b28,1),(b29,1),(b207,1),(b353,2),(b78,1),(b87,2),(b166,1),(b32,1),(b190,1),(b33,1),(b34,2),(b168,1),(b169,1),(b358,1),(b36,1),(b171,1),(b37,1),(b79,1),(b38,1),(b211,1),(b150,1),(b354,1),(b557,1),(b42,1),(b366,2),(b686,1),(b586,1),(b209,1),(b45,1),(b127,1),(b829,1),(b1416,1),(b184,1),(b908,1),(b1320,1),(b620,1),(b699,1),(b1316,1),(b1095,1),(b1639,1),(b402,1),(b1207,1),(b416,1),(b1318,1),(b3706,1),(b640,1),(b264,1),(b2070,1),(b753,1),(b1974,1),(b679,1),(b568,1),(b704,1),(b69,1),(b406,1),(b2676,1),(b1348,1),(b4388,1),(b649,1),(b77,1),(b1654,1),(b1059,1),(b493,1),(b4389,1),(b4172,1),(b903,1),(b80,1),(b494,1),(b905,1),(b907,1),(b2713,1),(b4391,1),(b1524,1),(b4392,1),(b842,1),(b497,1),(b1010,1),(b503,1),(b1232,1),(b4393,1),(b781,1),(b229,1),(b516,1),(b583,1),(b1241,1),(b1891,1),(b1012,1),(b4175,1),(b1542,1),(b2718,1),(b1893,1),(b237,1),(b4179,1),(b526,1),(b4181,1),(b2243,1),(b689,1),(b694,1),(b1339,1),(b2908,1),(b1394,1),(b4396,1),(b2917,1),(b1357,1),(b2720,1),(b4401,1),(b2989,1)],9),
    ([(b0,256),(b1,85),(b2,47),(b3,27),(b4,18),(b5,9),(b6,9),(b7,11),(b8,7),(b9,8),(b10,4),(b11,3),(b12,3),(b13,3),(b14,3),(b15,1),(b16,1),(b17,3),(b18,2),(b19,1),(b94,1),(b20,3),(b90,6),(b21,1),(b22,1),(b24,3),(b164,1),(b25,2),(b26,1),(b27,4),(b28,3),(b29,1),(b198,1),(b165,1),(b207,3),(b30,2),(b31,1),(b167,1),(b134,2),(b287,1),(b190,1),(b33,1),(b464,1),(b34,2),(b169,1),(b35,1),(b36,2),(b244,1),(b298,1),(b394,1),(b299,1),(b354,2),(b42,1),(b144,1),(b248,1),(b1049,1),(b209,1),(b45,1),(b246,1),(b698,1),(b290,1),(b699,1),(b800,1),(b687,1),(b474,1),(b467,1),(b1052,1),(b563,1),(b658,1),(b640,1),(b701,1),(b3068,1),(b58,1),(b702,1),(b1567,1),(b66,2),(b703,1),(b192,1),(b3327,1),(b69,1),(b1272,1),(b1273,1),(b314,1),(b647,1),(b4402,1),(b4184,1),(b4403,1),(b957,1),(b2990,1),(b82,1),(b958,1),(b708,1),(b2566,1),(b4405,1),(b2266,1),(b145,1),(b2725,1),(b576,1),(b4186,1),(b95,1),(b1928,1),(b2727,1),(b712,1),(b714,1),(b4406,1),(b1490,1),(b1383,1),(b1929,1),(b107,1),(b2504,1),(b784,1),(b672,1),(b2938,1),(b114,1),(b2939,1),(b2940,1),(b3544,1),(b4407,1),(b1181,1),(b3545,1),(b3551,1),(b4409,1),(b799,1),(b2735,1),(b1462,1),(b2577,1),(b3557,1),(b1406,1),(b3354,1),(b3018,1)],9)]
    991 868565825776539906073901146259382372459808730401823334687446798288133027502572991275736652142417923145365650763052341585036866958822009174233303193464634943552314464997954987377221119885941432611096099682928523407596816511172865973341233130326793294648557917118122489281075256904588466137635385940907790928701131544272885593524397431281948630117597416334891601153151969370953564801767134582864988141561586186836822899683242202551758936441282072799677076697943980807152681552223292195007845538498286847157952366279480639221975274462817990486291613225255756226527010283792839184968254623489867376996005954670311134900618761439518430593243154095578586456477367745413532868496978554376386412308753090302697763465865480512206687514788568667714381500508250563405294801504727362813228672148137271243121395744106796112440236046622481919591739716871026292817920000000000000000000000000000000000 1000 598929866158841291234429102104773596680022901886040339958748879253134990957007723506471033753814082576958239997859060030896842518655880693031539562722775300979257221557825105922641872210882946923790110591331254061247076345193539475988707705240864448082648234094127179054047316106186784320381272413114714178908812369896902243533301138332868827219222093945299779442418530267715731092930529590862849393153324305244288060501388656775132064189339941865124764841471198012377077960600065491885824219044197136684031232119542854868419463059534766673917642289895012578990174300793333055743424327631350387094890786518453567991416730679256150657751154027827390349087203092330292590170504761145062517779581859277622650134555228912966088480621676719547375234432656935889788543319872457612708277023766801027751649833361887353338270602876119669171664381050470632574156800000000000000000000000000000000000000000 (by decide) (by decide +kernel)

lemma trajectory : Run 801 17300257309866382959765983532022701631795205819686601865736901008897590255993762952969693561138288325032346466815939399808664543882325557801659628627630595534049447906276642257035489237353274080804934402235079042986633561228504536906470092668210578734448023831585169668972713652170066798794967164174021281493244424290463748786377546128535311733331961276112223743442025817477801940958198965613762531434128636134315317749764006232957468343877714698651222519288267474850757277704999238684989887588042284600486018616721490283275844945558279110327678300149645160594887410431398608172069668740370324339804371834625801780445790774976037483375869363598717171080662022358934812350218240000000000000000000000000 1000 598929866158841291234429102104773596680022901886040339958748879253134990957007723506471033753814082576958239997859060030896842518655880693031539562722775300979257221557825105922641872210882946923790110591331254061247076345193539475988707705240864448082648234094127179054047316106186784320381272413114714178908812369896902243533301138332868827219222093945299779442418530267715731092930529590862849393153324305244288060501388656775132064189339941865124764841471198012377077960600065491885824219044197136684031232119542854868419463059534766673917642289895012578990174300793333055743424327631350387094890786518453567991416730679256150657751154027827390349087203092330292590170504761145062517779581859277622650134555228912966088480621676719547375234432656935889788543319872457612708277023766801027751649833361887353338270602876119669171664381050470632574156800000000000000000000000000000000000000000 :=
  (glue (glue (glue (glue pass801 pass811) (glue pass821 (glue pass831 pass841))) (glue (glue pass851 pass861) (glue pass871 (glue pass881 pass891)))) (glue (glue (glue pass901 pass911) (glue pass921 (glue pass931 pass941))) (glue (glue pass951 pass961) (glue pass971 (glue pass981 pass991)))))

end Iter7497

theorem OMA.solution : OMA.R_oeis_a007497_R2_H4_R1.H4 :=
  Iter7497.trajectory
