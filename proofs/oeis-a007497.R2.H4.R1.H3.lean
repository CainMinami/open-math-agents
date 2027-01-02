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
def b12 : P := ⟨43,by decide +kernel⟩
def b13 : P := ⟨47,by decide +kernel⟩
def b14 : P := ⟨53,by decide +kernel⟩
def b15 : P := ⟨61,by decide +kernel⟩
def b16 : P := ⟨71,by decide +kernel⟩
def b17 : P := ⟨79,by decide +kernel⟩
def b18 : P := ⟨83,by decide +kernel⟩
def b19 : P := ⟨89,by decide +kernel⟩
def b20 : P := ⟨97,by decide +kernel⟩
def b21 : P := ⟨107,by decide +kernel⟩
def b22 : P := ⟨109,by decide +kernel⟩
def b23 : P := ⟨113,by decide +kernel⟩
def b24 : P := ⟨127,by decide +kernel⟩
def b25 : P := ⟨131,by decide +kernel⟩
def b26 : P := ⟨137,by decide +kernel⟩
def b27 : P := ⟨139,by decide +kernel⟩
def b28 : P := ⟨157,by decide +kernel⟩
def b29 : P := ⟨211,by decide +kernel⟩
def b30 : P := ⟨223,by decide +kernel⟩
def b31 : P := ⟨229,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b32 : P := certify 263 9 5 [b0,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b33 : P := certify 307 9 5 [b0,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b34 : P := certify 331 9 3 [b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b35 : P := certify 373 9 2 [b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b36 : P := certify 379 9 2 [b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b37 : P := certify 419 9 2 [b0,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b38 : P := certify 523 10 2 [b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b39 : P := certify 547 10 2 [b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b40 : P := certify 569 10 3 [b0,b0,b0,b16] (by decide +kernel)
def b41 : P := ⟨181,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b42 : P := certify 1087 11 3 [b0,b1,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b43 : P := certify 1123 11 2 [b0,b1,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b44 : P := certify 1597 11 11 [b0,b0,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b45 : P := certify 1861 11 2 [b0,b0,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b46 : P := certify 1973 11 2 [b0,b0,b6,b9] (by decide +kernel)
def b47 : P := ⟨59,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b48 : P := certify 2243 12 2 [b0,b7,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b49 : P := certify 2437 12 2 [b0,b0,b1,b3,b9] (by decide +kernel)
def b50 : P := ⟨73,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b51 : P := certify 3067 12 2 [b0,b1,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b52 : P := certify 3221 12 10 [b0,b0,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b53 : P := certify 641 10 3 [b0,b0,b0,b0,b0,b0,b0,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b54 : P := certify 1283 11 2 [b0,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b55 : P := certify 7699 13 3 [b0,b1,b54] (by decide +kernel)
def b56 : P := ⟨41,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b57 : P := certify 11317 14 2 [b0,b0,b1,b8,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b58 : P := certify 14197 14 11 [b0,b0,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b59 : P := certify 19531 15 13 [b0,b1,b1,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b60 : P := certify 23087 15 5 [b0,b3,b6,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b61 : P := certify 29327 15 5 [b0,b4,b10,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b62 : P := certify 30211 15 2 [b0,b1,b2,b7,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b63 : P := certify 311 9 17 [b0,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b64 : P := certify 49139 16 2 [b0,b17,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b65 : P := certify 601 10 7 [b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b66 : P := certify 82939 17 2 [b0,b1,b8,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b67 : P := certify 421 9 2 [b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b68 : P := certify 37049 16 6 [b0,b0,b0,b4,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b69 : P := certify 74099 17 2 [b0,b68] (by decide +kernel)
set_option maxRecDepth 8192 in
def b70 : P := certify 148199 18 7 [b0,b69] (by decide +kernel)
def b71 : P := ⟨101,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b72 : P := certify 197759 18 7 [b0,b4,b19,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b73 : P := certify 1091 11 2 [b0,b2,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b74 : P := certify 248749 18 2 [b0,b0,b1,b7,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b75 : P := certify 13339 14 2 [b0,b1,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b76 : P := certify 293459 19 2 [b0,b4,b75] (by decide +kernel)
set_option maxRecDepth 8192 in
def b77 : P := certify 363889 19 13 [b0,b0,b0,b0,b1,b1,b3,b7,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b78 : P := certify 519499 19 2 [b0,b1,b1,b3,b3,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b79 : P := certify 523741 19 2 [b0,b0,b1,b2,b3,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b80 : P := certify 577531 20 11 [b0,b1,b1,b1,b1,b2,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b81 : P := certify 1103 11 5 [b0,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b82 : P := certify 1270657 21 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b81] (by decide +kernel)
set_option maxRecDepth 8192 in
def b83 : P := certify 1163 11 5 [b0,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b84 : P := certify 48847 16 3 [b0,b1,b3,b83] (by decide +kernel)
set_option maxRecDepth 8192 in
def b85 : P := certify 10746341 24 3 [b0,b0,b2,b4,b84] (by decide +kernel)
def b86 : P := ⟨179,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b87 : P := certify 271 9 6 [b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b88 : P := certify 15716917 24 2 [b0,b0,b1,b1,b1,b1,b86,b87] (by decide +kernel)
def b89 : P := ⟨173,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b90 : P := certify 195019441 28 13 [b0,b0,b0,b0,b1,b2,b3,b4,b15,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b91 : P := certify 677 10 2 [b0,b0,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b92 : P := certify 1824179209 31 7 [b0,b0,b0,b1,b7,b7,b63,b91] (by decide +kernel)
def b93 : P := ⟨67,by decide +kernel⟩
def b94 : P := ⟨167,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b95 : P := certify 16033 14 5 [b0,b0,b0,b0,b0,b1,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b96 : P := certify 96199 17 3 [b0,b1,b95] (by decide +kernel)
set_option maxRecDepth 8192 in
def b97 : P := certify 8456276897 33 5 [b0,b0,b0,b0,b0,b56,b93,b96] (by decide +kernel)
set_option maxRecDepth 8192 in
def b98 : P := certify 1069 11 6 [b0,b0,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b99 : P := certify 4691 13 2 [b0,b2,b3,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b100 : P := certify 37529 16 3 [b0,b0,b0,b99] (by decide +kernel)
set_option maxRecDepth 8192 in
def b101 : P := certify 22142111 25 19 [b0,b2,b47,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b102 : P := certify 47339833319 36 7 [b0,b98,b101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b103 : P := certify 4057 12 5 [b0,b0,b0,b1,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b104 : P := certify 10099 14 2 [b0,b1,b1,b1,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b105 : P := certify 3331 12 3 [b0,b1,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b106 : P := certify 219847 18 3 [b0,b1,b4,b105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b107 : P := certify 7474799 23 13 [b0,b6,b106] (by decide +kernel)
set_option maxRecDepth 8192 in
def b108 : P := certify 59798393 26 3 [b0,b0,b0,b107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b109 : P := certify 1661126041959455923 61 2 [b0,b1,b23,b103,b104,b108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b110 : P := certify 877 10 2 [b0,b0,b1,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b111 : P := certify 12329 14 3 [b0,b0,b0,b8,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b112 : P := certify 64875199 26 3 [b0,b1,b110,b111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b113 : P := certify 5077 13 2 [b0,b0,b1,b1,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b114 : P := certify 1238789 21 2 [b0,b0,b15,b113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b115 : P := certify 1777 11 5 [b0,b0,b0,b0,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b116 : P := certify 7109 13 2 [b0,b0,b115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b117 : P := certify 227489 18 3 [b0,b0,b0,b0,b0,b116] (by decide +kernel)
set_option maxRecDepth 8192 in
def b118 : P := certify 114282372716711 47 11 [b0,b2,b4,b8,b9,b56,b94,b117] (by decide +kernel)
set_option maxRecDepth 8192 in
def b119 : P := certify 4114641232003272535381657 82 10 [b0,b0,b0,b1,b3,b89,b114,b118] (by decide +kernel)
set_option maxRecDepth 8192 in
def b120 : P := certify 10350794431055162386718619237468234569 123 3 [b0,b0,b0,b11,b25,b112,b119] (by decide +kernel)
def b121 : P := ⟨103,by decide +kernel⟩
def b122 : P := ⟨199,by decide +kernel⟩
def b123 : P := ⟨233,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b124 : P := certify 257 9 3 [b0,b0,b0,b0,b0,b0,b0,b0] (by decide +kernel)
set_option maxRecDepth 8192 in
def b125 : P := certify 281 9 3 [b0,b0,b0,b2,b3] (by decide +kernel)
def b126 : P := ⟨191,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b127 : P := certify 383 9 5 [b0,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b128 : P := certify 389 9 2 [b0,b0,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b129 : P := certify 409 9 21 [b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b130 : P := certify 643 10 11 [b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b131 : P := certify 853 10 2 [b0,b0,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b132 : P := certify 1021 10 10 [b0,b0,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b133 : P := certify 1039 11 3 [b0,b1,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b134 : P := certify 1201 11 11 [b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b135 : P := certify 1871 11 14 [b0,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b136 : P := certify 2711 12 7 [b0,b2,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b137 : P := certify 3083 12 2 [b0,b8,b93] (by decide +kernel)
def b138 : P := ⟨239,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b139 : P := certify 479 9 13 [b0,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b140 : P := certify 3833 12 3 [b0,b0,b0,b139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b141 : P := certify 5233 13 10 [b0,b0,b0,b0,b1,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b142 : P := certify 5659 13 2 [b0,b1,b8,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b143 : P := certify 1117 11 2 [b0,b0,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b144 : P := certify 6703 13 5 [b0,b1,b143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b145 : P := certify 7193 13 3 [b0,b0,b0,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b146 : P := certify 7321 13 7 [b0,b0,b0,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b147 : P := certify 22901 15 2 [b0,b0,b2,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b148 : P := certify 34511 16 7 [b0,b2,b3,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b149 : P := certify 827 10 2 [b0,b3,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b150 : P := certify 36389 16 3 [b0,b0,b4,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b151 : P := certify 68041 17 22 [b0,b0,b0,b1,b1,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b152 : P := certify 1289 11 6 [b0,b0,b0,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b153 : P := certify 10313 14 3 [b0,b0,b0,b152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b154 : P := certify 144383 18 5 [b0,b3,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b155 : P := certify 292561 19 7 [b0,b0,b0,b0,b1,b2,b8,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b156 : P := certify 321679 19 3 [b0,b1,b1,b1,b3,b8,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b157 : P := certify 733 10 6 [b0,b0,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b158 : P := certify 1609669 21 6 [b0,b0,b1,b1,b15,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b159 : P := certify 6221 13 3 [b0,b0,b2,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b160 : P := certify 3371783 22 5 [b0,b87,b159] (by decide +kernel)
set_option maxRecDepth 8192 in
def b161 : P := certify 673 10 5 [b0,b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b162 : P := certify 26295457 25 5 [b0,b0,b0,b0,b0,b1,b4,b11,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b163 : P := certify 97509721 27 47 [b0,b0,b0,b1,b2,b3,b4,b15,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b164 : P := certify 3557 12 2 [b0,b0,b3,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b165 : P := certify 319020217 29 5 [b0,b0,b0,b1,b11,b71,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b166 : P := certify 1229 11 2 [b0,b0,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b167 : P := certify 36871 16 15 [b0,b1,b2,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b168 : P := certify 466344409 29 7 [b0,b0,b0,b1,b6,b10,b167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b169 : P := certify 616318177 30 5 [b0,b0,b0,b0,b0,b1,b11,b94,b133] (by decide +kernel)
set_option maxRecDepth 8192 in
def b170 : P := certify 917087137 30 5 [b0,b0,b0,b0,b0,b1,b3,b3,b7,b10,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b171 : P := certify 5431 13 3 [b0,b1,b2,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b172 : P := certify 6967 13 5 [b0,b1,b1,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b173 : P := certify 195077 18 2 [b0,b0,b3,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b174 : P := certify 46616380229 36 2 [b0,b0,b4,b171,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b175 : P := certify 1811 11 6 [b0,b2,b41] (by decide +kernel)
def b176 : P := ⟨151,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b177 : P := certify 3855937 22 10 [b0,b0,b0,b0,b0,b0,b1,b3,b7,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b178 : P := certify 31479823396757 45 2 [b0,b0,b3,b3,b8,b175,b177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b179 : P := certify 347 9 2 [b0,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b180 : P := certify 6247 13 5 [b0,b1,b1,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b181 : P := certify 89113 17 7 [b0,b0,b0,b1,b13,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b182 : P := certify 356453 19 2 [b0,b0,b181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b183 : P := certify 4277437 23 5 [b0,b0,b1,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b184 : P := certify 1052249503 30 3 [b0,b1,b56,b183] (by decide +kernel)
set_option maxRecDepth 8192 in
def b185 : P := certify 9041 14 3 [b0,b0,b0,b0,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b186 : P := certify 1402711151 31 7 [b0,b2,b2,b9,b21,b185] (by decide +kernel)
set_option maxRecDepth 8192 in
def b187 : P := certify 2805422303 32 5 [b0,b186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b188 : P := certify 336650676361 39 17 [b0,b0,b0,b1,b2,b187] (by decide +kernel)
set_option maxRecDepth 8192 in
def b189 : P := certify 21465522331181621122125609701 95 2 [b0,b0,b2,b2,b20,b180,b184,b188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b190 : P := certify 283 9 3 [b0,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b191 : P := certify 367 9 6 [b0,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b192 : P := certify 577 10 5 [b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b193 : P := certify 359 9 7 [b0,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b194 : P := certify 719 10 11 [b0,b193] (by decide +kernel)
set_option maxRecDepth 8192 in
def b195 : P := certify 859 10 2 [b0,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b196 : P := certify 1213 11 2 [b0,b0,b1,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b197 : P := certify 1223 11 5 [b0,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b198 : P := certify 1451 11 2 [b0,b2,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b199 : P := certify 1499 11 2 [b0,b3,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b200 : P := certify 2617 12 5 [b0,b0,b0,b1,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b201 : P := certify 3571 12 2 [b0,b1,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b202 : P := certify 4021 12 2 [b0,b0,b1,b2,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b203 : P := certify 14621 14 2 [b0,b0,b2,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b204 : P := certify 18041 15 3 [b0,b0,b0,b2,b4,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b205 : P := certify 21997 15 7 [b0,b0,b1,b1,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b206 : P := certify 28729 15 22 [b0,b0,b0,b1,b1,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b207 : P := certify 35671 16 3 [b0,b1,b2,b9,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b208 : P := certify 1913 11 3 [b0,b0,b0,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b209 : P := certify 38261 16 2 [b0,b0,b2,b208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b210 : P := certify 160967 18 5 [b0,b5,b56,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b211 : P := certify 21391 15 6 [b0,b1,b2,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b212 : P := certify 898423 20 3 [b0,b1,b3,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b213 : P := certify 6961 13 13 [b0,b0,b0,b0,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b214 : P := certify 2867933 22 2 [b0,b0,b121,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b215 : P := certify 5112661 23 10 [b0,b0,b1,b2,b3,b3,b11,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b216 : P := certify 6662063 23 5 [b0,b4,b6,b13,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b217 : P := certify 25646167 25 3 [b0,b1,b1,b1,b3,b5,b6,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b218 : P := certify 593 10 3 [b0,b0,b0,b0,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b219 : P := certify 1028263 20 3 [b0,b1,b6,b6,b218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b220 : P := certify 96656723 27 2 [b0,b13,b219] (by decide +kernel)
set_option maxRecDepth 8192 in
def b221 : P := certify 24071 15 11 [b0,b2,b9,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b222 : P := certify 221982763 28 5 [b0,b1,b9,b14,b221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b223 : P := certify 761 10 6 [b0,b0,b0,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b224 : P := certify 1523 11 2 [b0,b223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b225 : P := certify 12923 14 2 [b0,b3,b5,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b226 : P := certify 826632619 30 3 [b0,b1,b3,b224,b225] (by decide +kernel)
def b227 : P := ⟨193,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b228 : P := certify 457 9 13 [b0,b0,b0,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b229 : P := certify 5625767248687 43 3 [b0,b1,b1,b5,b11,b14,b27,b227,b228] (by decide +kernel)
set_option maxRecDepth 8192 in
def b230 : P := certify 691 10 3 [b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b231 : P := certify 17573 15 2 [b0,b0,b8,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b232 : P := certify 13624382047 34 5 [b0,b1,b4,b6,b230,b231] (by decide +kernel)
set_option maxRecDepth 8192 in
def b233 : P := certify 22125996444329 45 3 [b0,b0,b0,b3,b9,b232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b234 : P := certify 2857 12 11 [b0,b0,b0,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b235 : P := certify 28571 15 2 [b0,b2,b234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b236 : P := certify 4285651 23 2 [b0,b1,b2,b2,b235] (by decide +kernel)
def b237 : P := ⟨227,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b238 : P := certify 22247 15 5 [b0,b3,b3,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b239 : P := certify 168513931 28 2 [b0,b1,b1,b2,b5,b50,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b240 : P := certify 19254501516307153 55 5 [b0,b0,b0,b0,b1,b21,b238,b239] (by decide +kernel)
set_option maxRecDepth 8192 in
def b241 : P := certify 123876132205208335762278423601 97 7 [b0,b0,b0,b0,b1,b1,b1,b2,b2,b27,b236,b240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b242 : P := certify 353 9 3 [b0,b0,b0,b0,b0,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b243 : P := certify 607 10 3 [b0,b1,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b244 : P := certify 647 10 5 [b0,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b245 : P := certify 701 10 2 [b0,b0,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b246 : P := certify 907 10 2 [b0,b1,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b247 : P := certify 911 10 17 [b0,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b248 : P := certify 1181 11 7 [b0,b0,b2,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b249 : P := certify 1801 11 11 [b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b250 : P := certify 2011 11 3 [b0,b1,b2,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b251 : P := certify 2833 12 5 [b0,b0,b0,b0,b1,b47] (by decide +kernel)
def b252 : P := ⟨197,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b253 : P := certify 3547 12 2 [b0,b1,b1,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b254 : P := certify 2393 12 3 [b0,b0,b0,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b255 : P := certify 4787 13 2 [b0,b254] (by decide +kernel)
set_option maxRecDepth 8192 in
def b256 : P := certify 8011 13 14 [b0,b1,b1,b2,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b257 : P := certify 8971 14 2 [b0,b1,b2,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b258 : P := certify 461 9 2 [b0,b0,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b259 : P := certify 2767 12 3 [b0,b1,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b260 : P := certify 11069 14 2 [b0,b0,b259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b261 : P := certify 11593 14 5 [b0,b0,b0,b1,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b262 : P := certify 11833 14 5 [b0,b0,b0,b1,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b263 : P := certify 13537 14 7 [b0,b0,b0,b0,b0,b1,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b264 : P := certify 2333 12 2 [b0,b0,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b265 : P := certify 13999 14 3 [b0,b1,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b266 : P := certify 15797 14 2 [b0,b0,b4,b193] (by decide +kernel)
set_option maxRecDepth 8192 in
def b267 : P := certify 37171 16 3 [b0,b1,b1,b2,b3,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b268 : P := certify 70841 17 3 [b0,b0,b0,b2,b3,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b269 : P := certify 112303 17 3 [b0,b1,b1,b6,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b270 : P := certify 5783 13 7 [b0,b3,b3,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b271 : P := certify 138793 18 5 [b0,b0,b0,b1,b270] (by decide +kernel)
set_option maxRecDepth 8192 in
def b272 : P := certify 141311 18 7 [b0,b2,b5,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b273 : P := certify 179951 18 7 [b0,b2,b2,b47,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b274 : P := certify 264031 19 12 [b0,b1,b2,b5,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b275 : P := certify 397 9 5 [b0,b0,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b276 : P := certify 58757 16 2 [b0,b0,b11,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b277 : P := certify 822599 20 7 [b0,b3,b276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b278 : P := certify 991 10 6 [b0,b1,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b279 : P := certify 69371 17 2 [b0,b2,b3,b278] (by decide +kernel)
set_option maxRecDepth 8192 in
def b280 : P := certify 1803647 21 5 [b0,b5,b279] (by decide +kernel)
set_option maxRecDepth 8192 in
def b281 : P := certify 1806113 21 3 [b0,b0,b0,b0,b0,b3,b4,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b282 : P := certify 4951 13 6 [b0,b1,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b283 : P := certify 2109127 22 3 [b0,b1,b16,b282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b284 : P := certify 727 10 5 [b0,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b285 : P := certify 2432543 22 5 [b0,b3,b138,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b286 : P := certify 2556331 22 2 [b0,b1,b2,b3,b3,b11,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b287 : P := certify 42521761 26 11 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b2,b6,b227] (by decide +kernel)
def b288 : P := ⟨163,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b289 : P := certify 653 10 2 [b0,b0,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b290 : P := certify 20897 15 3 [b0,b0,b0,b0,b0,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b291 : P := certify 1824726041 31 3 [b0,b0,b0,b2,b11,b47,b290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b292 : P := certify 293 9 2 [b0,b0,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b293 : P := certify 9781 14 6 [b0,b0,b1,b2,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b294 : P := certify 332207361361 39 13 [b0,b0,b0,b0,b1,b1,b2,b3,b8,b292,b293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b295 : P := certify 617 10 3 [b0,b0,b0,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b296 : P := certify 8060489 23 3 [b0,b0,b0,b8,b16,b295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b297 : P := certify 3203431780337 42 3 [b0,b0,b0,b0,b47,b67,b296] (by decide +kernel)
set_option maxRecDepth 8192 in
def b298 : P := certify 4357 13 2 [b0,b0,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b299 : P := certify 269 9 2 [b0,b0,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b300 : P := certify 13451 14 2 [b0,b2,b2,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b301 : P := certify 23473 15 5 [b0,b0,b0,b0,b1,b1,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b302 : P := certify 938921 20 3 [b0,b0,b0,b2,b301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b303 : P := certify 345389552394109 49 6 [b0,b0,b1,b12,b14,b300,b302] (by decide +kernel)
set_option maxRecDepth 8192 in
def b304 : P := certify 541750420721207848681 69 7 [b0,b0,b0,b1,b1,b2,b298,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b305 : P := certify 313 9 10 [b0,b0,b0,b1,b5] (by decide +kernel)
def b306 : P := ⟨251,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b307 : P := certify 503 9 5 [b0,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b308 : P := certify 631 10 3 [b0,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b309 : P := certify 443 9 2 [b0,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b310 : P := certify 887 10 5 [b0,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b311 : P := certify 967 10 5 [b0,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b312 : P := certify 1723 11 3 [b0,b1,b3,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b313 : P := certify 1783 11 10 [b0,b1,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b314 : P := certify 2003 11 5 [b0,b3,b4,b5] (by decide +kernel)
def b315 : P := ⟨241,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b316 : P := certify 2411 12 6 [b0,b2,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b317 : P := certify 2633 12 3 [b0,b0,b0,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b318 : P := certify 3169 12 7 [b0,b0,b0,b0,b0,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b319 : P := certify 5113 13 19 [b0,b0,b0,b1,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b320 : P := certify 7019 13 2 [b0,b4,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b321 : P := certify 599 10 7 [b0,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b322 : P := certify 8387 14 2 [b0,b3,b321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b323 : P := certify 9293 14 2 [b0,b0,b8,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b324 : P := certify 5903 13 5 [b0,b5,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b325 : P := certify 11807 14 5 [b0,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b326 : P := certify 17707 15 3 [b0,b1,b5,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b327 : P := certify 20231 15 29 [b0,b2,b3,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b328 : P := certify 25339 15 3 [b0,b1,b56,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b329 : P := certify 29989 15 2 [b0,b0,b1,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b330 : P := certify 30941 15 2 [b0,b0,b2,b3,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b331 : P := certify 6277 13 2 [b0,b0,b1,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b332 : P := certify 37663 16 3 [b0,b1,b331] (by decide +kernel)
set_option maxRecDepth 8192 in
def b333 : P := certify 41761 16 19 [b0,b0,b0,b0,b0,b1,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b334 : P := certify 131071 17 3 [b0,b1,b2,b6,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b335 : P := certify 136193 18 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b336 : P := certify 349 9 2 [b0,b0,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b337 : P := certify 18149 15 2 [b0,b0,b5,b336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b338 : P := certify 145193 18 3 [b0,b0,b0,b337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b339 : P := certify 390001 19 7 [b0,b0,b0,b0,b1,b2,b2,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b340 : P := certify 319541 19 2 [b0,b0,b2,b5,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b341 : P := certify 639083 20 2 [b0,b340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b342 : P := certify 10303 14 3 [b0,b1,b6,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b343 : P := certify 41213 16 2 [b0,b0,b342] (by decide +kernel)
set_option maxRecDepth 8192 in
def b344 : P := certify 2472781 22 2 [b0,b0,b1,b2,b343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b345 : P := certify 21260881 25 21 [b0,b0,b0,b0,b1,b1,b1,b1,b2,b6,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b346 : P := certify 1151 11 17 [b0,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b347 : P := certify 6907 13 2 [b0,b1,b346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b348 : P := certify 400607 19 5 [b0,b9,b347] (by decide +kernel)
set_option maxRecDepth 8192 in
def b349 : P := certify 612928711 30 13 [b0,b1,b1,b2,b6,b348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b350 : P := certify 1001523179 30 2 [b0,b8,b9,b11,b121,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b351 : P := certify 661 10 2 [b0,b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b352 : P := certify 3851 12 2 [b0,b2,b2,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b353 : P := certify 23535794707 35 5 [b0,b1,b8,b93,b351,b352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b354 : P := certify 19457 15 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b355 : P := certify 62983048367 36 5 [b0,b3,b3,b6,b9,b93,b354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b356 : P := certify 1579 11 3 [b0,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b357 : P := certify 6709 13 2 [b0,b0,b1,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b358 : P := certify 131105292137 37 3 [b0,b0,b0,b3,b5,b6,b356,b357] (by decide +kernel)
def b359 : P := ⟨149,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b360 : P := certify 1031 11 14 [b0,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b361 : P := certify 3379619 22 2 [b0,b4,b359,b360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b362 : P := certify 6759239 23 7 [b0,b361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b363 : P := certify 3933877099 32 2 [b0,b1,b20,b362] (by decide +kernel)
set_option maxRecDepth 8192 in
def b364 : P := certify 15648963099823 44 3 [b0,b1,b1,b5,b6,b363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b365 : P := certify 317 9 2 [b0,b0,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b366 : P := certify 431 9 7 [b0,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b367 : P := certify 433 9 5 [b0,b0,b0,b0,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b368 : P := certify 439 9 15 [b0,b1,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b369 : P := certify 757 10 2 [b0,b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b370 : P := certify 829 10 2 [b0,b0,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b371 : P := certify 1217 11 3 [b0,b0,b0,b0,b0,b0,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b372 : P := certify 1549 11 2 [b0,b0,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b373 : P := certify 1789 11 6 [b0,b0,b1,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b374 : P := certify 2557 12 2 [b0,b0,b1,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b375 : P := certify 467 9 2 [b0,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b376 : P := certify 2803 12 2 [b0,b1,b375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b377 : P := certify 2999 12 17 [b0,b199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b378 : P := certify 3457 12 7 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b379 : P := certify 4733 13 5 [b0,b0,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b380 : P := certify 5167 13 6 [b0,b1,b1,b3,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b381 : P := certify 5419 13 3 [b0,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b382 : P := certify 8209 14 7 [b0,b0,b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b383 : P := certify 773 10 2 [b0,b0,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b384 : P := certify 9277 14 5 [b0,b0,b1,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b385 : P := certify 19441 15 13 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b386 : P := certify 19927 15 6 [b0,b1,b1,b1,b1,b1,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b387 : P := certify 3491 12 2 [b0,b2,b336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b388 : P := certify 20947 15 3 [b0,b1,b387] (by decide +kernel)
set_option maxRecDepth 8192 in
def b389 : P := certify 22699 15 12 [b0,b1,b1,b5,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b390 : P := certify 95107 17 5 [b0,b1,b4,b4,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b391 : P := certify 148961 18 3 [b0,b0,b0,b0,b0,b2,b3,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b392 : P := certify 174763 18 17 [b0,b1,b1,b3,b7,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b393 : P := certify 524287 19 3 [b0,b1,b1,b1,b3,b7,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b394 : P := certify 525313 20 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b395 : P := certify 1772893 21 17 [b0,b0,b1,b1,b4,b4,b4,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b396 : P := certify 6551 13 17 [b0,b2,b2,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b397 : P := certify 170327 18 5 [b0,b5,b396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b398 : P := certify 2384579 22 2 [b0,b3,b397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b399 : P := certify 2696641 22 7 [b0,b0,b0,b0,b0,b0,b1,b2,b14,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b400 : P := certify 1890701 21 2 [b0,b0,b2,b2,b3,b11,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b401 : P := certify 3781403 22 2 [b0,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b402 : P := certify 2221 12 2 [b0,b0,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b403 : P := certify 248753 18 3 [b0,b0,b0,b0,b3,b402] (by decide +kernel)
set_option maxRecDepth 8192 in
def b404 : P := certify 497507 19 2 [b0,b403] (by decide +kernel)
set_option maxRecDepth 8192 in
def b405 : P := certify 6965099 23 2 [b0,b3,b404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b406 : P := certify 10630441 24 7 [b0,b0,b0,b1,b1,b1,b1,b2,b6,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b407 : P := certify 491 9 2 [b0,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b408 : P := certify 11887 14 3 [b0,b1,b3,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b409 : P := certify 46692137 26 3 [b0,b0,b0,b407,b408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b410 : P := certify 38039 16 7 [b0,b3,b4,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b411 : P := certify 74480363 27 2 [b0,b4,b19,b410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b412 : P := certify 2309 12 2 [b0,b0,b192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b413 : P := certify 85607 17 5 [b0,b8,b45] (by decide +kernel)
set_option maxRecDepth 8192 in
def b414 : P := certify 684857 20 3 [b0,b0,b0,b413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b415 : P := certify 24517014940753 45 15 [b0,b0,b0,b0,b1,b6,b7,b412,b414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b416 : P := certify 571 10 3 [b0,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b417 : P := certify 821 10 2 [b0,b0,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b418 : P := certify 1061 11 2 [b0,b0,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b419 : P := certify 1171 11 2 [b0,b1,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b420 : P := certify 1279 11 3 [b0,b1,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b421 : P := certify 1321 11 13 [b0,b0,b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b422 : P := certify 2251 12 7 [b0,b1,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b423 : P := certify 3121 12 7 [b0,b0,b0,b0,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b424 : P := certify 3613 12 2 [b0,b0,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b425 : P := certify 4271 13 7 [b0,b2,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b426 : P := certify 4639 13 3 [b0,b1,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b427 : P := certify 5237 13 3 [b0,b0,b3,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b428 : P := certify 6101 13 2 [b0,b0,b2,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b429 : P := certify 7789 13 2 [b0,b0,b1,b4,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b430 : P := certify 8269 14 2 [b0,b0,b1,b5,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b431 : P := certify 9721 14 7 [b0,b0,b0,b1,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b432 : P := certify 11489 14 3 [b0,b0,b0,b0,b0,b193] (by decide +kernel)
set_option maxRecDepth 8192 in
def b433 : P := certify 28393 15 15 [b0,b0,b0,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b434 : P := certify 6373 13 2 [b0,b0,b1,b1,b1,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b435 : P := certify 38239 16 13 [b0,b1,b434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b436 : P := certify 39551 16 7 [b0,b2,b2,b3,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b437 : P := certify 43691 16 6 [b0,b2,b6,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b438 : P := certify 88741 17 2 [b0,b0,b1,b1,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b439 : P := certify 98519 17 7 [b0,b3,b10,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b440 : P := certify 122921 17 3 [b0,b0,b0,b2,b3,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b441 : P := certify 541 10 2 [b0,b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b442 : P := certify 31379 15 2 [b0,b9,b441] (by decide +kernel)
set_option maxRecDepth 8192 in
def b443 : P := certify 251033 18 3 [b0,b0,b0,b442] (by decide +kernel)
set_option maxRecDepth 8192 in
def b444 : P := certify 262657 19 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b445 : P := certify 60816001 26 29 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b2,b2,b3,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b446 : P := certify 277 9 5 [b0,b0,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b447 : P := certify 2339 12 2 [b0,b3,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b448 : P := certify 18713 15 3 [b0,b0,b0,b447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b449 : P := certify 2732099 22 2 [b0,b50,b448] (by decide +kernel)
set_option maxRecDepth 8192 in
def b450 : P := certify 19676576999 35 7 [b0,b5,b446,b449] (by decide +kernel)
set_option maxRecDepth 8192 in
def b451 : P := certify 15913 14 5 [b0,b0,b0,b1,b1,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b452 : P := certify 9613 14 2 [b0,b0,b1,b1,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b453 : P := certify 57679 16 3 [b0,b1,b452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b454 : P := certify 576791 20 13 [b0,b2,b453] (by decide +kernel)
set_option maxRecDepth 8192 in
def b455 : P := certify 4534166740403 43 2 [b0,b5,b7,b451,b454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b456 : P := certify 7487 13 5 [b0,b7,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b457 : P := certify 22071677 25 2 [b0,b0,b4,b93,b456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b458 : P := certify 5091715167131 43 2 [b0,b2,b6,b8,b47,b457] (by decide +kernel)
set_option maxRecDepth 8192 in
def b459 : P := certify 560088668384411 49 2 [b0,b2,b4,b458] (by decide +kernel)
set_option maxRecDepth 8192 in
def b460 : P := certify 261389 18 2 [b0,b0,b71,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b461 : P := certify 6203 13 2 [b0,b3,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b462 : P := certify 15319 14 3 [b0,b1,b1,b8,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b463 : P := certify 1330332599 31 7 [b0,b3,b461,b462] (by decide +kernel)
set_option maxRecDepth 8192 in
def b464 : P := certify 535347624791488552837151 79 7 [b0,b2,b2,b3,b20,b26,b34,b460,b463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b465 : P := certify 563 10 2 [b0,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b466 : P := certify 1093 11 5 [b0,b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b467 : P := certify 1129 11 11 [b0,b0,b0,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b468 : P := certify 4861 13 11 [b0,b0,b1,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b469 : P := certify 5281 13 7 [b0,b0,b0,b0,b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b470 : P := certify 6829 13 2 [b0,b0,b1,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b471 : P := certify 3911 12 13 [b0,b2,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b472 : P := certify 7823 13 5 [b0,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b473 : P := certify 11939 14 2 [b0,b13,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b474 : P := certify 14281 14 19 [b0,b0,b0,b1,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b475 : P := certify 16493 15 2 [b0,b0,b3,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b476 : P := certify 31723 15 3 [b0,b1,b6,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b477 : P := certify 44371 16 2 [b0,b1,b1,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b478 : P := certify 29021 15 2 [b0,b0,b2,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b479 : P := certify 58043 16 2 [b0,b478] (by decide +kernel)
set_option maxRecDepth 8192 in
def b480 : P := certify 769 10 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b481 : P := certify 7691 13 2 [b0,b2,b480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b482 : P := certify 430697 19 5 [b0,b0,b0,b3,b481] (by decide +kernel)
set_option maxRecDepth 8192 in
def b483 : P := certify 647753 20 5 [b0,b0,b0,b3,b12,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b484 : P := certify 732541 20 10 [b0,b0,b1,b2,b9,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b485 : P := certify 521 10 3 [b0,b0,b0,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b486 : P := certify 12207031 24 6 [b0,b1,b2,b4,b16,b485] (by decide +kernel)
set_option maxRecDepth 8192 in
def b487 : P := certify 274517 19 2 [b0,b0,b4,b6,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b488 : P := certify 11898664849 34 13 [b0,b0,b0,b0,b1,b1,b3,b12,b487] (by decide +kernel)
set_option maxRecDepth 8192 in
def b489 : P := certify 487 9 3 [b0,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b490 : P := certify 289897 19 10 [b0,b0,b0,b1,b13,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b491 : P := certify 50442079 26 6 [b0,b1,b9,b490] (by decide +kernel)
set_option maxRecDepth 8192 in
def b492 : P := certify 46674055698701 46 2 [b0,b0,b2,b2,b7,b489,b491] (by decide +kernel)
set_option maxRecDepth 8192 in
def b493 : P := certify 10139 14 2 [b0,b11,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b494 : P := certify 790843 20 2 [b0,b1,b5,b493] (by decide +kernel)
set_option maxRecDepth 8192 in
def b495 : P := certify 2088221 21 2 [b0,b0,b2,b32,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b496 : P := certify 6563 13 5 [b0,b6,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b497 : P := certify 562790377 30 5 [b0,b0,b0,b1,b1,b1,b275,b496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b498 : P := certify 5576537758244672425387 73 2 [b0,b1,b494,b495,b497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b499 : P := certify 499 9 7 [b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b500 : P := certify 683 10 5 [b0,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b501 : P := certify 1489 11 14 [b0,b0,b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b502 : P := certify 2297 12 5 [b0,b0,b0,b3,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b503 : P := certify 2749 12 6 [b0,b0,b1,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b504 : P := certify 6361 13 19 [b0,b0,b0,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b505 : P := certify 6679 13 7 [b0,b1,b1,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b506 : P := certify 7793 13 3 [b0,b0,b0,b0,b489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b507 : P := certify 9137 14 3 [b0,b0,b0,b0,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b508 : P := certify 11093 14 2 [b0,b0,b13,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b509 : P := certify 45319 16 3 [b0,b1,b3,b5,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b510 : P := certify 55897 16 5 [b0,b0,b0,b1,b6,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b511 : P := certify 69431 17 13 [b0,b2,b14,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b512 : P := certify 1427 11 2 [b0,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b513 : P := certify 222613 18 2 [b0,b0,b1,b5,b512] (by decide +kernel)
set_option maxRecDepth 8192 in
def b514 : P := certify 13960201 24 7 [b0,b0,b0,b1,b2,b2,b14,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b515 : P := certify 20394401 25 3 [b0,b0,b0,b0,b0,b2,b2,b5,b11,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b516 : P := certify 937 10 5 [b0,b0,b0,b1,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b517 : P := certify 88079 17 31 [b0,b13,b516] (by decide +kernel)
set_option maxRecDepth 8192 in
def b518 : P := certify 111155699 27 2 [b0,b308,b517] (by decide +kernel)
set_option maxRecDepth 8192 in
def b519 : P := certify 10627 14 5 [b0,b1,b3,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b520 : P := certify 540701761 30 7 [b0,b0,b0,b0,b0,b0,b1,b2,b14,b519] (by decide +kernel)
set_option maxRecDepth 8192 in
def b521 : P := certify 14425532687 34 5 [b0,b14,b47,b93,b89,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b522 : P := certify 823 10 3 [b0,b1,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b523 : P := certify 329201 19 3 [b0,b0,b0,b0,b2,b2,b522] (by decide +kernel)
set_option maxRecDepth 8192 in
def b524 : P := certify 229890275929 38 7 [b0,b0,b0,b1,b1,b1,b14,b15,b523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b525 : P := certify 3847 12 5 [b0,b1,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b526 : P := certify 1361 11 3 [b0,b0,b0,b0,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b527 : P := certify 449131 19 3 [b0,b1,b2,b4,b526] (by decide +kernel)
set_option maxRecDepth 8192 in
def b528 : P := certify 5960866633 33 5 [b0,b0,b0,b1,b3,b17,b527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b529 : P := certify 489769993189671059 59 2 [b0,b47,b41,b525,b528] (by decide +kernel)
set_option maxRecDepth 8192 in
def b530 : P := certify 56501 16 3 [b0,b0,b2,b2,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b531 : P := certify 1808033 21 3 [b0,b0,b0,b0,b0,b530] (by decide +kernel)
set_option maxRecDepth 8192 in
def b532 : P := certify 90401651 27 2 [b0,b2,b2,b531] (by decide +kernel)
set_option maxRecDepth 8192 in
def b533 : P := certify 213167093059 38 2 [b0,b1,b1,b25,b532] (by decide +kernel)
set_option maxRecDepth 8192 in
def b534 : P := certify 4811607624527749 53 2 [b0,b0,b1,b1,b1,b4,b7,b533] (by decide +kernel)
set_option maxRecDepth 8192 in
def b535 : P := certify 15320158676496352817 64 3 [b0,b0,b0,b0,b122,b534] (by decide +kernel)
set_option maxRecDepth 8192 in
def b536 : P := certify 1471 11 6 [b0,b1,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b537 : P := certify 1753 11 7 [b0,b0,b0,b1,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b538 : P := certify 1877 11 2 [b0,b0,b3,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b539 : P := certify 2801 12 3 [b0,b0,b0,b0,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b540 : P := certify 3181 12 7 [b0,b0,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b541 : P := certify 4051 12 10 [b0,b1,b1,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b542 : P := certify 6553 13 10 [b0,b0,b0,b1,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b543 : P := certify 7333 13 6 [b0,b0,b1,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b544 : P := certify 8693 14 2 [b0,b0,b56,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b545 : P := certify 15901 14 10 [b0,b0,b1,b2,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b546 : P := certify 19501 15 2 [b0,b0,b1,b2,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b547 : P := certify 100801 17 11 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b548 : P := certify 159871 18 6 [b0,b1,b2,b50,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b549 : P := certify 797161 20 17 [b0,b0,b0,b1,b2,b3,b5,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b550 : P := certify 6980101 23 2 [b0,b0,b1,b2,b2,b14,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b551 : P := certify 10567201 24 11 [b0,b0,b0,b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b552 : P := certify 13170431 24 7 [b0,b2,b3,b5,b56,b242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b553 : P := certify 141991 18 3 [b0,b1,b2,b379] (by decide +kernel)
set_option maxRecDepth 8192 in
def b554 : P := certify 15902993 24 3 [b0,b0,b0,b0,b3,b553] (by decide +kernel)
set_option maxRecDepth 8192 in
def b555 : P := certify 509 9 2 [b0,b0,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b556 : P := certify 42933133 26 6 [b0,b0,b1,b1,b1,b4,b16,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b557 : P := certify 2081 12 3 [b0,b0,b0,b0,b0,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b558 : P := certify 6983 13 5 [b0,b387] (by decide +kernel)
set_option maxRecDepth 8192 in
def b559 : P := certify 3284146799 32 13 [b0,b23,b557,b558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b560 : P := certify 33791 16 7 [b0,b2,b10,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b561 : P := certify 1133836730401 41 13 [b0,b0,b0,b0,b0,b1,b2,b2,b4,b10,b56,b560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b562 : P := certify 7841 13 12 [b0,b0,b0,b0,b0,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b563 : P := certify 15683 14 2 [b0,b562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b564 : P := certify 71263553 27 3 [b0,b0,b0,b0,b0,b0,b16,b563] (by decide +kernel)
set_option maxRecDepth 8192 in
def b565 : P := certify 17666519842913 45 3 [b0,b0,b0,b0,b0,b15,b24,b564] (by decide +kernel)
set_option maxRecDepth 8192 in
def b566 : P := certify 941 10 2 [b0,b0,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b567 : P := certify 1013 10 3 [b0,b0,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b568 : P := certify 1249 11 7 [b0,b0,b0,b0,b0,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b569 : P := certify 1559 11 19 [b0,b7,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b570 : P := certify 2113 12 5 [b0,b0,b0,b0,b0,b0,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b571 : P := certify 3061 12 6 [b0,b0,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b572 : P := certify 3877 12 2 [b0,b0,b1,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b573 : P := certify 6481 13 7 [b0,b0,b0,b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b574 : P := certify 7951 13 6 [b0,b1,b2,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b575 : P := certify 13421 14 10 [b0,b0,b2,b4,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b576 : P := certify 20857 15 10 [b0,b0,b0,b1,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b577 : P := certify 919 10 7 [b0,b1,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b578 : P := certify 25733 15 2 [b0,b0,b3,b577] (by decide +kernel)
set_option maxRecDepth 8192 in
def b579 : P := certify 33023 16 5 [b0,b4,b7,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b580 : P := certify 66047 17 5 [b0,b579] (by decide +kernel)
set_option maxRecDepth 8192 in
def b581 : P := certify 312709 19 7 [b0,b0,b1,b4,b8,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b582 : P := certify 398581 19 2 [b0,b0,b1,b2,b3,b5,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b583 : P := certify 599479 20 6 [b0,b1,b4,b10,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b584 : P := certify 5303 13 5 [b0,b4,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b585 : P := certify 933329 20 6 [b0,b0,b0,b0,b4,b584] (by decide +kernel)
set_option maxRecDepth 8192 in
def b586 : P := certify 3490051 22 3 [b0,b1,b2,b2,b14,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b587 : P := certify 4327489 23 7 [b0,b0,b0,b0,b0,b0,b1,b1,b4,b500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b588 : P := certify 5229043 23 26 [b0,b1,b3,b5,b15,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b589 : P := certify 5283601 23 41 [b0,b0,b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b590 : P := certify 449 9 3 [b0,b0,b0,b0,b0,b0,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b591 : P := certify 3593 12 3 [b0,b0,b0,b590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b592 : P := certify 7187 13 2 [b0,b591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b593 : P := certify 41540861 26 2 [b0,b0,b2,b6,b6,b592] (by decide +kernel)
set_option maxRecDepth 8192 in
def b594 : P := certify 3359 12 11 [b0,b8,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b595 : P := certify 1592167 21 3 [b0,b1,b17,b594] (by decide +kernel)
set_option maxRecDepth 8192 in
def b596 : P := certify 44580677 26 2 [b0,b0,b3,b595] (by decide +kernel)
set_option maxRecDepth 8192 in
def b597 : P := certify 566918365201 40 7 [b0,b0,b0,b0,b1,b2,b2,b4,b10,b56,b560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b598 : P := certify 463 9 3 [b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b599 : P := certify 587 10 2 [b0,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b600 : P := certify 1531 11 2 [b0,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b601 : P := certify 2141 12 2 [b0,b0,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b602 : P := certify 2237 12 2 [b0,b0,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b603 : P := certify 4289 13 3 [b0,b0,b0,b0,b0,b0,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b604 : P := certify 5227 13 2 [b0,b1,b5,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b605 : P := certify 10429 14 7 [b0,b0,b1,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b606 : P := certify 13267 14 3 [b0,b1,b1,b4,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b607 : P := certify 17011 15 2 [b0,b1,b1,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b608 : P := certify 31271 15 7 [b0,b2,b14,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b609 : P := certify 38923 16 2 [b0,b1,b5,b499] (by decide +kernel)
set_option maxRecDepth 8192 in
def b610 : P := certify 108187 17 5 [b0,b1,b5,b7,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b611 : P := certify 432749 19 2 [b0,b0,b610] (by decide +kernel)
set_option maxRecDepth 8192 in
def b612 : P := certify 401 9 3 [b0,b0,b0,b0,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b613 : P := certify 1307261 21 2 [b0,b0,b2,b288,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b614 : P := certify 2349023 22 5 [b0,b5,b94,b441] (by decide +kernel)
set_option maxRecDepth 8192 in
def b615 : P := certify 2641801 22 11 [b0,b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b616 : P := certify 6449 13 3 [b0,b0,b0,b0,b5,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b617 : P := certify 12899 14 2 [b0,b616] (by decide +kernel)
set_option maxRecDepth 8192 in
def b618 : P := certify 25799 15 7 [b0,b617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b619 : P := certify 7430113 23 5 [b0,b0,b0,b0,b0,b1,b1,b618] (by decide +kernel)
set_option maxRecDepth 8192 in
def b620 : P := certify 11969 14 3 [b0,b0,b0,b0,b0,b0,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b621 : P := certify 22286279 25 7 [b0,b3,b3,b7,b620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b622 : P := certify 305175781 29 6 [b0,b0,b1,b1,b2,b3,b5,b10,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b623 : P := certify 7541 13 2 [b0,b0,b2,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b624 : P := certify 17661023 25 5 [b0,b419,b623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b625 : P := certify 211932277 28 5 [b0,b0,b1,b624] (by decide +kernel)
set_option maxRecDepth 8192 in
def b626 : P := certify 11491 14 3 [b0,b1,b2,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b627 : P := certify 432589 19 2 [b0,b0,b1,b5,b13,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b628 : P := certify 1730357 21 2 [b0,b0,b627] (by decide +kernel)
set_option maxRecDepth 8192 in
def b629 : P := certify 3469 12 2 [b0,b0,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b630 : P := certify 71593 17 5 [b0,b0,b0,b1,b7,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b631 : P := certify 147449 18 3 [b0,b0,b0,b3,b317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b632 : P := certify 25707142489064167 55 5 [b0,b1,b1,b1,b5,b629,b630,b631] (by decide +kernel)
set_option maxRecDepth 8192 in
def b633 : P := certify 172768293618482115228229856003 98 2 [b0,b5,b5,b626,b628,b632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b634 : P := certify 79638304766856507377778616296087448490695649 146 3 [b0,b0,b0,b0,b0,b4,b11,b94,b625,b633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b635 : P := certify 811 10 3 [b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b636 : P := certify 1303 11 6 [b0,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b637 : P := certify 1307 11 2 [b0,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b638 : P := certify 1381 11 2 [b0,b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b639 : P := certify 1583 11 5 [b0,b3,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b640 : P := certify 3167 12 5 [b0,b639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b641 : P := certify 3499 12 2 [b0,b1,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b642 : P := certify 1063 11 3 [b0,b1,b1,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b643 : P := certify 4253 13 2 [b0,b0,b642] (by decide +kernel)
set_option maxRecDepth 8192 in
def b644 : P := certify 19249 15 7 [b0,b0,b0,b0,b1,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b645 : P := certify 1019 10 2 [b0,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b646 : P := certify 2039 11 7 [b0,b645] (by decide +kernel)
set_option maxRecDepth 8192 in
def b647 : P := certify 24469 15 14 [b0,b0,b1,b646] (by decide +kernel)
set_option maxRecDepth 8192 in
def b648 : P := certify 43609 16 14 [b0,b0,b0,b1,b8,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b649 : P := certify 883 10 2 [b0,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b650 : P := certify 10597 14 5 [b0,b0,b1,b649] (by decide +kernel)
set_option maxRecDepth 8192 in
def b651 : P := certify 169553 18 3 [b0,b0,b0,b0,b650] (by decide +kernel)
set_option maxRecDepth 8192 in
def b652 : P := certify 1320901 21 6 [b0,b0,b1,b2,b2,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b653 : P := certify 39449441 26 7 [b0,b0,b0,b0,b0,b2,b17,b423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b654 : P := certify 161765407 28 3 [b0,b1,b1,b4,b11,b16,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b655 : P := certify 3961333 22 2 [b0,b0,b1,b1,b1,b12,b131] (by decide +kernel)
set_option maxRecDepth 8192 in
def b656 : P := certify 402546032623057 49 13 [b0,b0,b0,b0,b1,b3,b94,b175,b655] (by decide +kernel)
set_option maxRecDepth 8192 in
def b657 : P := certify 380808546861411923 59 2 [b0,b4,b12,b656] (by decide +kernel)
set_option maxRecDepth 8192 in
def b658 : P := certify 4447 13 3 [b0,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b659 : P := certify 391337 19 3 [b0,b0,b0,b4,b658] (by decide +kernel)
set_option maxRecDepth 8192 in
def b660 : P := certify 25654001 25 6 [b0,b0,b0,b0,b2,b2,b2,b71,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b661 : P := certify 625552508473588471 60 3 [b0,b1,b2,b10,b93,b659,b660] (by decide +kernel)
set_option maxRecDepth 8192 in
def b662 : P := certify 881 10 3 [b0,b0,b0,b0,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b663 : P := certify 2543 12 5 [b0,b10,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b664 : P := certify 8179 13 2 [b0,b1,b9,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b665 : P := certify 619 10 2 [b0,b1,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b666 : P := certify 570719 20 7 [b0,b258,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b667 : P := certify 28007464207 35 5 [b0,b1,b664,b666] (by decide +kernel)
set_option maxRecDepth 8192 in
def b668 : P := certify 230501430423611 48 2 [b0,b2,b522,b667] (by decide +kernel)
set_option maxRecDepth 8192 in
def b669 : P := certify 1051580256795633534763 70 5 [b0,b1,b5,b8,b663,b668] (by decide +kernel)
set_option maxRecDepth 8192 in
def b670 : P := certify 83379798561325782971358271 87 3 [b0,b1,b1,b2,b662,b669] (by decide +kernel)
set_option maxRecDepth 8192 in
def b671 : P := certify 709 10 2 [b0,b0,b1,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b672 : P := certify 1993 11 5 [b0,b0,b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b673 : P := certify 2447 12 5 [b0,b197] (by decide +kernel)
set_option maxRecDepth 8192 in
def b674 : P := certify 3299 12 2 [b0,b6,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b675 : P := certify 5851 13 2 [b0,b1,b1,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b676 : P := certify 8951 14 13 [b0,b2,b2,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b677 : P := certify 60041 16 3 [b0,b0,b0,b2,b7,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b678 : P := certify 391151 19 13 [b0,b2,b2,b472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b679 : P := certify 3253 12 2 [b0,b0,b1,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b680 : P := certify 722167 20 3 [b0,b1,b11,b679] (by decide +kernel)
set_option maxRecDepth 8192 in
def b681 : P := certify 1044161 20 3 [b0,b0,b0,b0,b0,b0,b2,b5,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b682 : P := certify 2017 11 5 [b0,b0,b0,b0,b0,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b683 : P := certify 8069 13 2 [b0,b0,b682] (by decide +kernel)
set_option maxRecDepth 8192 in
def b684 : P := certify 22996651 25 2 [b0,b1,b2,b2,b7,b683] (by decide +kernel)
set_option maxRecDepth 8192 in
def b685 : P := certify 8263 14 3 [b0,b1,b1,b1,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b686 : P := certify 47842771 26 3 [b0,b1,b2,b227,b685] (by decide +kernel)
set_option maxRecDepth 8192 in
def b687 : P := certify 1721 11 3 [b0,b0,b0,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b688 : P := certify 1135861 21 2 [b0,b0,b1,b2,b4,b687] (by decide +kernel)
set_option maxRecDepth 8192 in
def b689 : P := certify 318041081 29 3 [b0,b0,b0,b2,b3,b688] (by decide +kernel)
set_option maxRecDepth 8192 in
def b690 : P := certify 636082163 30 2 [b0,b689] (by decide +kernel)
set_option maxRecDepth 8192 in
def b691 : P := certify 38993 16 3 [b0,b0,b0,b0,b49] (by decide +kernel)
set_option maxRecDepth 8192 in
def b692 : P := certify 5855734783 33 3 [b0,b1,b1,b1,b1,b1,b1,b121,b691] (by decide +kernel)
set_option maxRecDepth 8192 in
def b693 : P := certify 386478495679 39 3 [b0,b1,b4,b692] (by decide +kernel)
set_option maxRecDepth 8192 in
def b694 : P := certify 659 10 2 [b0,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b695 : P := certify 1319 11 13 [b0,b694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b696 : P := certify 63313 16 5 [b0,b0,b0,b0,b1,b695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b697 : P := certify 22937536978351 45 6 [b0,b1,b2,b2,b8,b89,b243,b696] (by decide +kernel)
set_option maxRecDepth 8192 in
def b698 : P := certify 953 10 3 [b0,b0,b0,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b699 : P := certify 1669 11 2 [b0,b0,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b700 : P := certify 4027 12 3 [b0,b1,b4,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b701 : P := certify 525040261 29 10 [b0,b0,b1,b2,b56,b14,b700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b702 : P := certify 31734045571784327 55 5 [b0,b7,b698,b699,b701] (by decide +kernel)
set_option maxRecDepth 8192 in
def b703 : P := certify 997 10 7 [b0,b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b704 : P := certify 8287 14 3 [b0,b1,b638] (by decide +kernel)
set_option maxRecDepth 8192 in
def b705 : P := certify 9161 14 3 [b0,b0,b0,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b706 : P := certify 5003 13 2 [b0,b56,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b707 : P := certify 10007 14 5 [b0,b706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b708 : P := certify 41969 16 3 [b0,b0,b0,b0,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b709 : P := certify 90271 17 3 [b0,b1,b1,b2,b6,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b710 : P := certify 15217 14 10 [b0,b0,b0,b0,b1,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b711 : P := certify 91303 17 3 [b0,b1,b710] (by decide +kernel)
set_option maxRecDepth 8192 in
def b712 : P := certify 38149 16 6 [b0,b0,b1,b4,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b713 : P := certify 152597 18 2 [b0,b0,b712] (by decide +kernel)
set_option maxRecDepth 8192 in
def b714 : P := certify 830833 20 15 [b0,b0,b0,b0,b1,b7,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b715 : P := certify 10177 14 7 [b0,b0,b0,b0,b0,b0,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b716 : P := certify 1207745299 31 2 [b0,b1,b1,b7,b179,b715] (by decide +kernel)
set_option maxRecDepth 8192 in
def b717 : P := certify 41621 16 3 [b0,b0,b2,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b718 : P := certify 2888330917 32 2 [b0,b0,b1,b270,b717] (by decide +kernel)
set_option maxRecDepth 8192 in
def b719 : P := certify 1399 11 13 [b0,b1,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b720 : P := certify 3271 12 3 [b0,b1,b2,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b721 : P := certify 59221 16 2 [b0,b0,b1,b1,b2,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b722 : P := certify 28087 15 3 [b0,b1,b10,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b723 : P := certify 280871 19 17 [b0,b2,b722] (by decide +kernel)
set_option maxRecDepth 8192 in
def b724 : P := certify 34513 16 11 [b0,b0,b0,b0,b1,b194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b725 : P := certify 414157 19 2 [b0,b0,b1,b724] (by decide +kernel)
set_option maxRecDepth 8192 in
def b726 : P := certify 337 9 10 [b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b727 : P := certify 1429 11 6 [b0,b0,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b728 : P := certify 3361 12 22 [b0,b0,b0,b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b729 : P := certify 14449 14 22 [b0,b0,b0,b0,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b730 : P := certify 29611 15 3 [b0,b1,b1,b2,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b731 : P := certify 207079 18 6 [b0,b1,b724] (by decide +kernel)
set_option maxRecDepth 8192 in
def b732 : P := certify 15790321 24 19 [b0,b0,b0,b0,b1,b1,b2,b3,b5,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b733 : P := certify 5987 13 2 [b0,b56,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b734 : P := certify 228511817 28 5 [b0,b0,b0,b5,b191,b733] (by decide +kernel)
set_option maxRecDepth 8192 in
def b735 : P := certify 16148168401 34 22 [b0,b0,b0,b0,b1,b2,b2,b3,b5,b7,b12,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b736 : P := certify 983 10 5 [b0,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b737 : P := certify 790333 20 2 [b0,b0,b1,b93,b736] (by decide +kernel)
set_option maxRecDepth 8192 in
def b738 : P := certify 88959882481 37 26 [b0,b0,b0,b0,b1,b2,b3,b93,b737] (by decide +kernel)
set_option maxRecDepth 8192 in
def b739 : P := certify 1009 10 11 [b0,b0,b0,b0,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b740 : P := certify 2027 11 2 [b0,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b741 : P := certify 2269 12 2 [b0,b0,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b742 : P := certify 5801 13 3 [b0,b0,b0,b2,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b743 : P := certify 6263 13 5 [b0,b10,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b744 : P := certify 8191 13 17 [b0,b1,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b745 : P := certify 17351 15 11 [b0,b2,b2,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b746 : P := certify 18427 15 2 [b0,b1,b11,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b747 : P := certify 110563 17 2 [b0,b1,b746] (by decide +kernel)
set_option maxRecDepth 8192 in
def b748 : P := certify 368089 19 11 [b0,b0,b0,b1,b3,b3,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b749 : P := certify 724153 20 5 [b0,b0,b0,b1,b4,b5,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b750 : P := certify 8081 13 3 [b0,b0,b0,b0,b2,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b751 : P := certify 2341049539 32 3 [b0,b1,b14,b247,b750] (by decide +kernel)
set_option maxRecDepth 8192 in
def b752 : P := certify 5381 13 3 [b0,b0,b2,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b753 : P := certify 107621 17 2 [b0,b0,b2,b752] (by decide +kernel)
set_option maxRecDepth 8192 in
def b754 : P := certify 860969 20 3 [b0,b0,b0,b753] (by decide +kernel)
set_option maxRecDepth 8192 in
def b755 : P := certify 158822951431 38 11 [b0,b1,b2,b4,b5,b12,b754] (by decide +kernel)
set_option maxRecDepth 8192 in
def b756 : P := certify 55829 16 2 [b0,b0,b6,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b757 : P := certify 15894170606833 44 11 [b0,b0,b0,b0,b1,b3,b39,b372,b756] (by decide +kernel)
set_option maxRecDepth 8192 in
def b758 : P := certify 5782172113400990737 63 5 [b0,b0,b0,b0,b1,b4,b5,b14,b757] (by decide +kernel)
set_option maxRecDepth 8192 in
def b759 : P := certify 2851 12 2 [b0,b1,b2,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b760 : P := certify 5581 13 6 [b0,b0,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b761 : P := certify 5839 13 6 [b0,b1,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b762 : P := certify 8681 14 15 [b0,b0,b0,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b763 : P := certify 9661 14 2 [b0,b0,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b764 : P := certify 21821 15 2 [b0,b0,b2,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b765 : P := certify 36809 16 3 [b0,b0,b0,b12,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b766 : P := certify 863 10 5 [b0,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b767 : P := certify 43151 16 11 [b0,b2,b2,b766] (by decide +kernel)
set_option maxRecDepth 8192 in
def b768 : P := certify 49477 16 11 [b0,b0,b1,b3,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b769 : P := certify 158341 18 2 [b0,b0,b1,b2,b3,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b770 : P := certify 384773 19 3 [b0,b0,b9,b10,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b771 : P := certify 460079 19 7 [b0,b258,b499] (by decide +kernel)
set_option maxRecDepth 8192 in
def b772 : P := certify 524899 20 3 [b0,b1,b1,b4,b4,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b773 : P := certify 4571251 23 2 [b0,b1,b2,b2,b2,b2,b8,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b774 : P := certify 8663 14 5 [b0,b15,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b775 : P := certify 17327 15 5 [b0,b774] (by decide +kernel)
set_option maxRecDepth 8192 in
def b776 : P := certify 5336717 23 3 [b0,b0,b3,b4,b775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b777 : P := certify 715827883 30 5 [b0,b1,b3,b4,b10,b176,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b778 : P := certify 2147483647 31 7 [b0,b1,b1,b3,b4,b10,b176,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b779 : P := certify 4795973261 33 2 [b0,b0,b2,b5,b5,b19,b21,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b780 : P := certify 5521 13 11 [b0,b0,b0,b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b781 : P := certify 2729 12 3 [b0,b0,b0,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b782 : P := certify 120077 17 2 [b0,b0,b4,b781] (by decide +kernel)
set_option maxRecDepth 8192 in
def b783 : P := certify 632449641619 40 10 [b0,b1,b1,b14,b780,b782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b784 : P := certify 1447 11 3 [b0,b1,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b785 : P := certify 1931 11 2 [b0,b2,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b786 : P := certify 2791 12 6 [b0,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b787 : P := certify 3637 12 2 [b0,b0,b1,b1,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b788 : P := certify 4159 13 3 [b0,b1,b1,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b789 : P := certify 4831 13 3 [b0,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b790 : P := certify 4933 13 2 [b0,b0,b1,b1,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b791 : P := certify 5501 13 2 [b0,b0,b2,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b792 : P := certify 11471 14 11 [b0,b2,b10,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b793 : P := certify 31051 15 11 [b0,b1,b1,b1,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b794 : P := certify 73471 17 3 [b0,b1,b2,b10,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b795 : P := certify 20407 15 5 [b0,b1,b7,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b796 : P := certify 81629 17 2 [b0,b0,b795] (by decide +kernel)
set_option maxRecDepth 8192 in
def b797 : P := certify 163259 18 2 [b0,b796] (by decide +kernel)
set_option maxRecDepth 8192 in
def b798 : P := certify 2593 12 7 [b0,b0,b0,b0,b0,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b799 : P := certify 570461 20 7 [b0,b0,b2,b4,b798] (by decide +kernel)
set_option maxRecDepth 8192 in
def b800 : P := certify 797 10 2 [b0,b0,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b801 : P := certify 889453 20 2 [b0,b0,b1,b1,b10,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b802 : P := certify 2179 12 7 [b0,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b803 : P := certify 3033169 22 7 [b0,b0,b0,b0,b1,b9,b802] (by decide +kernel)
set_option maxRecDepth 8192 in
def b804 : P := certify 19919 15 7 [b0,b8,b367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b805 : P := certify 956113 20 5 [b0,b0,b0,b0,b1,b804] (by decide +kernel)
set_option maxRecDepth 8192 in
def b806 : P := certify 43981199 26 11 [b0,b8,b805] (by decide +kernel)
set_option maxRecDepth 8192 in
def b807 : P := certify 161873 18 3 [b0,b0,b0,b0,b93,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b808 : P := certify 266442959 28 31 [b0,b522,b807] (by decide +kernel)
set_option maxRecDepth 8192 in
def b809 : P := certify 1409 11 3 [b0,b0,b0,b0,b0,b0,b0,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b810 : P := certify 2819 12 2 [b0,b809] (by decide +kernel)
set_option maxRecDepth 8192 in
def b811 : P := certify 5639 13 7 [b0,b810] (by decide +kernel)
set_option maxRecDepth 8192 in
def b812 : P := certify 4649919401 33 3 [b0,b0,b0,b2,b2,b3,b7,b10,b811] (by decide +kernel)
set_option maxRecDepth 8192 in
def b813 : P := certify 75979 17 2 [b0,b1,b1,b1,b1,b3,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b814 : P := certify 18158209813151 45 11 [b0,b2,b2,b4,b10,b21,b25,b813] (by decide +kernel)
set_option maxRecDepth 8192 in
def b815 : P := certify 1109 11 2 [b0,b0,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b816 : P := certify 1741 11 2 [b0,b0,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b817 : P := certify 2467 12 2 [b0,b1,b1,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b818 : P := certify 4019 12 2 [b0,b3,b3,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b819 : P := certify 7621 13 2 [b0,b0,b1,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b820 : P := certify 8233 14 10 [b0,b0,b0,b1,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b821 : P := certify 10847 14 5 [b0,b4,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b822 : P := certify 16381 14 2 [b0,b0,b1,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b823 : P := certify 24571 15 7 [b0,b1,b1,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b824 : P := certify 30103 15 3 [b0,b1,b9,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b825 : P := certify 43331 16 2 [b0,b2,b3,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b826 : P := certify 51157 16 5 [b0,b0,b1,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b827 : P := certify 65537 17 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0] (by decide +kernel)
set_option maxRecDepth 8192 in
def b828 : P := certify 4519 13 3 [b0,b1,b1,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b829 : P := certify 81343 17 6 [b0,b1,b1,b828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b830 : P := certify 131713 18 5 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b831 : P := certify 158597 18 2 [b0,b0,b10,b420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b832 : P := certify 3500201 22 3 [b0,b0,b0,b2,b2,b4,b11,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b833 : P := certify 17449 15 14 [b0,b0,b0,b1,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b834 : P := certify 6700417 23 5 [b0,b0,b0,b0,b0,b0,b0,b1,b833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b835 : P := certify 115903 17 3 [b0,b1,b1,b13,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b836 : P := certify 22253377 25 5 [b0,b0,b0,b0,b0,b0,b1,b835] (by decide +kernel)
set_option maxRecDepth 8192 in
def b837 : P := certify 14891 14 2 [b0,b2,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b838 : P := certify 178693 18 2 [b0,b0,b1,b837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b839 : P := certify 3931247 22 5 [b0,b4,b838] (by decide +kernel)
set_option maxRecDepth 8192 in
def b840 : P := certify 259462303 28 3 [b0,b1,b4,b839] (by decide +kernel)
set_option maxRecDepth 8192 in
def b841 : P := certify 1481 11 3 [b0,b0,b0,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b842 : P := certify 21803 15 2 [b0,b4,b278] (by decide +kernel)
set_option maxRecDepth 8192 in
def b843 : P := certify 43607 16 5 [b0,b842] (by decide +kernel)
set_option maxRecDepth 8192 in
def b844 : P := certify 261643 18 2 [b0,b1,b843] (by decide +kernel)
set_option maxRecDepth 8192 in
def b845 : P := certify 774986567 30 5 [b0,b841,b844] (by decide +kernel)
set_option maxRecDepth 8192 in
def b846 : P := certify 18446744069414584321 64 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b6,b124,b827] (by decide +kernel)
set_option maxRecDepth 8192 in
def b847 : P := certify 971 10 6 [b0,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b848 : P := certify 1637 11 2 [b0,b0,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b849 : P := certify 2521 12 17 [b0,b0,b0,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b850 : P := certify 6143 13 5 [b0,b11,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b851 : P := certify 25579 15 2 [b0,b1,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b852 : P := certify 184081 18 22 [b0,b0,b0,b0,b1,b2,b5,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b853 : P := certify 7703 13 5 [b0,b352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b854 : P := certify 246497 18 3 [b0,b0,b0,b0,b0,b853] (by decide +kernel)
set_option maxRecDepth 8192 in
def b855 : P := certify 8737 14 5 [b0,b0,b0,b0,b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b856 : P := certify 34949 16 2 [b0,b0,b855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b857 : P := certify 279593 19 3 [b0,b0,b0,b856] (by decide +kernel)
set_option maxRecDepth 8192 in
def b858 : P := certify 557 10 2 [b0,b0,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b859 : P := certify 579281 20 11 [b0,b0,b0,b0,b2,b5,b858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b860 : P := certify 947 10 2 [b0,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b861 : P := certify 41669 16 2 [b0,b0,b4,b860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b862 : P := certify 583367 20 5 [b0,b3,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b863 : P := certify 3350209 22 13 [b0,b0,b0,b0,b0,b0,b1,b833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b864 : P := certify 5153 13 5 [b0,b0,b0,b0,b0,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b865 : P := certify 27989941729 35 22 [b0,b0,b0,b0,b0,b1,b3,b47,b26,b864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b866 : P := certify 16693 15 2 [b0,b0,b1,b5,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b867 : P := certify 10699921 24 26 [b0,b0,b0,b0,b1,b1,b2,b3,b4,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b868 : P := certify 7361031152998637 53 2 [b0,b0,b342,b866,b867] (by decide +kernel)
set_option maxRecDepth 8192 in
def b869 : P := certify 826541 20 2 [b0,b0,b2,b4,b5,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b870 : P := certify 74929 17 17 [b0,b0,b0,b0,b1,b3,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b871 : P := certify 9213624084535989031 63 3 [b0,b1,b1,b1,b1,b2,b4,b47,b190,b869,b870] (by decide +kernel)
set_option maxRecDepth 8192 in
def b872 : P := certify 2731 12 3 [b0,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b873 : P := certify 4603 13 2 [b0,b1,b5,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b874 : P := certify 5869 13 2 [b0,b0,b1,b1,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b875 : P := certify 92041 17 7 [b0,b0,b0,b1,b2,b5,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b876 : P := certify 117307 17 5 [b0,b1,b1,b3,b3,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b877 : P := certify 139921 18 7 [b0,b0,b0,b0,b1,b2,b4,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b878 : P := certify 335021 19 2 [b0,b0,b2,b3,b254] (by decide +kernel)
set_option maxRecDepth 8192 in
def b879 : P := certify 1051 11 7 [b0,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b880 : P := certify 409891 19 14 [b0,b1,b2,b5,b879] (by decide +kernel)
set_option maxRecDepth 8192 in
def b881 : P := certify 2131 12 2 [b0,b1,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b882 : P := certify 379319 19 13 [b0,b19,b881] (by decide +kernel)
set_option maxRecDepth 8192 in
def b883 : P := certify 5310467 23 2 [b0,b3,b882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b884 : P := certify 7623851 23 6 [b0,b2,b2,b5,b11,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b885 : P := certify 32309 15 2 [b0,b0,b56,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b886 : P := certify 3166283 22 2 [b0,b3,b3,b885] (by decide +kernel)
set_option maxRecDepth 8192 in
def b887 : P := certify 2798994173 32 3 [b0,b0,b5,b6,b886] (by decide +kernel)
set_option maxRecDepth 8192 in
def b888 : P := certify 1567 11 3 [b0,b1,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b889 : P := certify 6269 13 2 [b0,b0,b888] (by decide +kernel)
set_option maxRecDepth 8192 in
def b890 : P := certify 12539 14 2 [b0,b889] (by decide +kernel)
set_option maxRecDepth 8192 in
def b891 : P := certify 7538747737 33 5 [b0,b0,b0,b1,b5,b56,b13,b890] (by decide +kernel)
set_option maxRecDepth 8192 in
def b892 : P := certify 2035461888991 41 11 [b0,b1,b1,b1,b2,b891] (by decide +kernel)
set_option maxRecDepth 8192 in
def b893 : P := certify 8620289 24 3 [b0,b0,b0,b0,b0,b0,b0,b0,b176,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b894 : P := certify 2534364967 32 3 [b0,b1,b3,b3,b893] (by decide +kernel)
set_option maxRecDepth 8192 in
def b895 : P := certify 145295143558111 48 7 [b0,b1,b1,b2,b3,b3,b5,b894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b896 : P := certify 17911 15 3 [b0,b1,b1,b2,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b897 : P := certify 6304673 23 3 [b0,b0,b0,b0,b0,b4,b896] (by decide +kernel)
set_option maxRecDepth 8192 in
def b898 : P := certify 50544702849929377 56 5 [b0,b0,b0,b0,b0,b1,b4,b6,b15,b146,b897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b899 : P := certify 1627 11 3 [b0,b1,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b900 : P := certify 2383 12 5 [b0,b1,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b901 : P := certify 3011 12 2 [b0,b2,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b902 : P := certify 4591 13 11 [b0,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b903 : P := certify 14639 14 11 [b0,b5,b465] (by decide +kernel)
set_option maxRecDepth 8192 in
def b904 : P := certify 16651 15 2 [b0,b1,b1,b2,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b905 : P := certify 17293 15 7 [b0,b0,b1,b4,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b906 : P := certify 46021 16 2 [b0,b0,b1,b2,b5,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b907 : P := certify 49171 16 2 [b0,b1,b2,b4,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b908 : P := certify 55837 16 5 [b0,b0,b1,b1,b1,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b909 : P := certify 39367 16 3 [b0,b1,b1,b1,b1,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b910 : P := certify 5905051 23 2 [b0,b1,b2,b2,b909] (by decide +kernel)
set_option maxRecDepth 8192 in
def b911 : P := certify 22366891 25 3 [b0,b1,b1,b2,b3,b5,b872] (by decide +kernel)
set_option maxRecDepth 8192 in
def b912 : P := certify 38287 16 7 [b0,b1,b1,b1,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b913 : P := certify 9086883433 34 5 [b0,b0,b0,b1,b4,b9,b10,b912] (by decide +kernel)
set_option maxRecDepth 8192 in
def b914 : P := certify 1823659 21 2 [b0,b1,b6,b7,b566] (by decide +kernel)
set_option maxRecDepth 8192 in
def b915 : P := certify 1659529691 31 2 [b0,b2,b3,b5,b914] (by decide +kernel)
set_option maxRecDepth 8192 in
def b916 : P := certify 3319059383 32 5 [b0,b915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b917 : P := certify 19914356299 35 2 [b0,b1,b916] (by decide +kernel)
set_option maxRecDepth 8192 in
def b918 : P := certify 238972275589 38 2 [b0,b0,b1,b917] (by decide +kernel)
set_option maxRecDepth 8192 in
def b919 : P := certify 4549 13 6 [b0,b0,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b920 : P := certify 279599737 29 5 [b0,b0,b0,b1,b5,b252,b919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b921 : P := certify 239337374873 38 3 [b0,b0,b0,b21,b920] (by decide +kernel)
set_option maxRecDepth 8192 in
def b922 : P := certify 4517 13 2 [b0,b0,b467] (by decide +kernel)
set_option maxRecDepth 8192 in
def b923 : P := certify 6740339310641 43 3 [b0,b0,b0,b0,b2,b5,b5,b7,b11,b28,b922] (by decide +kernel)
set_option maxRecDepth 8192 in
def b924 : P := certify 2161 12 23 [b0,b0,b0,b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b925 : P := certify 324151 19 3 [b0,b1,b2,b2,b924] (by decide +kernel)
set_option maxRecDepth 8192 in
def b926 : P := certify 22690571 25 6 [b0,b2,b3,b925] (by decide +kernel)
set_option maxRecDepth 8192 in
def b927 : P := certify 144542918285300809 58 11 [b0,b0,b0,b1,b1,b1,b3,b5,b7,b11,b258,b926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b928 : P := certify 1033 11 5 [b0,b0,b0,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b929 : P := certify 64609 16 35 [b0,b0,b0,b0,b0,b1,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b930 : P := certify 258437 18 2 [b0,b0,b929] (by decide +kernel)
set_option maxRecDepth 8192 in
def b931 : P := certify 4423 13 3 [b0,b1,b4,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b932 : P := certify 2653801 22 7 [b0,b0,b0,b1,b2,b2,b931] (by decide +kernel)
set_option maxRecDepth 8192 in
def b933 : P := certify 26538011 25 6 [b0,b2,b932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b934 : P := certify 23249989386455731 55 3 [b0,b1,b2,b23,b930,b933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b935 : P := certify 3340762283952395329506327023033 102 3 [b0,b0,b0,b4,b4,b5,b5,b13,b17,b31,b928,b934] (by decide +kernel)
set_option maxRecDepth 8192 in
def b936 : P := certify 2029 11 2 [b0,b0,b1,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b937 : P := certify 2083 12 2 [b0,b1,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b938 : P := certify 2347 12 3 [b0,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b939 : P := certify 3389 12 3 [b0,b0,b3,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b940 : P := certify 6779 13 2 [b0,b939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b941 : P := certify 8647 14 3 [b0,b1,b4,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b942 : P := certify 10039 14 3 [b0,b1,b3,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b943 : P := certify 23011 15 7 [b0,b1,b2,b5,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b944 : P := certify 27919 15 3 [b0,b1,b1,b1,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b945 : P := certify 29363 15 2 [b0,b14,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b946 : P := certify 1231 11 3 [b0,b1,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b947 : P := certify 86171 17 7 [b0,b2,b3,b946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b948 : P := certify 292141 19 7 [b0,b0,b1,b1,b1,b2,b441] (by decide +kernel)
set_option maxRecDepth 8192 in
def b949 : P := certify 977 10 3 [b0,b0,b0,b0,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b950 : P := certify 670223 20 5 [b0,b3,b3,b3,b949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b951 : P := certify 82811 17 2 [b0,b2,b3,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b952 : P := certify 5465527 23 6 [b0,b1,b4,b951] (by decide +kernel)
set_option maxRecDepth 8192 in
def b953 : P := certify 7416361 23 11 [b0,b0,b0,b1,b1,b1,b1,b1,b2,b3,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b954 : P := certify 37537 16 13 [b0,b0,b0,b0,b0,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b955 : P := certify 9384251 24 2 [b0,b2,b2,b2,b954] (by decide +kernel)
set_option maxRecDepth 8192 in
def b956 : P := certify 1297 11 10 [b0,b0,b0,b0,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b957 : P := certify 47392381 26 6 [b0,b0,b1,b1,b2,b3,b9,b956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b958 : P := certify 104347 17 11 [b0,b1,b1,b4,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b959 : P := certify 3068427883 32 2 [b0,b1,b5,b5,b9,b958] (by decide +kernel)
set_option maxRecDepth 8192 in
def b960 : P := certify 5367751 23 3 [b0,b1,b2,b2,b2,b6,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b961 : P := certify 225445543 28 3 [b0,b1,b3,b960] (by decide +kernel)
set_option maxRecDepth 8192 in
def b962 : P := certify 23897227559 35 7 [b0,b14,b961] (by decide +kernel)
set_option maxRecDepth 8192 in
def b963 : P := certify 46649 16 15 [b0,b0,b0,b3,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b964 : P := certify 269461 19 2 [b0,b0,b1,b1,b1,b2,b499] (by decide +kernel)
set_option maxRecDepth 8192 in
def b965 : P := certify 100560689513 37 3 [b0,b0,b0,b963,b964] (by decide +kernel)
set_option maxRecDepth 8192 in
def b966 : P := certify 72871 17 6 [b0,b1,b2,b3,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b967 : P := certify 2381 12 3 [b0,b0,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b968 : P := certify 3642931 22 2 [b0,b1,b1,b2,b6,b967] (by decide +kernel)
set_option maxRecDepth 8192 in
def b969 : P := certify 297438030289 39 19 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b1,b3,b968] (by decide +kernel)
set_option maxRecDepth 8192 in
def b970 : P := certify 13091462449934590277 64 2 [b0,b0,b176,b966,b969] (by decide +kernel)
set_option maxRecDepth 8192 in
def b971 : P := certify 238238433663909673860847 78 3 [b0,b1,b1,b1,b726,b970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b972 : P := certify 952953734655638695443389 80 2 [b0,b0,b971] (by decide +kernel)
set_option maxRecDepth 8192 in
def b973 : P := certify 1905907469311277390886779 81 2 [b0,b972] (by decide +kernel)
set_option maxRecDepth 8192 in
def b974 : P := certify 12101 14 3 [b0,b0,b2,b2,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b975 : P := certify 13963 14 3 [b0,b1,b5,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b976 : P := certify 17099 15 2 [b0,b18,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b977 : P := certify 640333 20 6 [b0,b0,b1,b1,b1,b3,b3,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b978 : P := certify 775639 20 3 [b0,b1,b1,b56,b879] (by decide +kernel)
set_option maxRecDepth 8192 in
def b979 : P := certify 21827051 25 2 [b0,b2,b2,b3,b3,b47,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b980 : P := certify 23696191 25 3 [b0,b1,b1,b2,b3,b9,b956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b981 : P := certify 1232417 21 3 [b0,b0,b0,b0,b0,b7,b740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b982 : P := certify 31121 15 3 [b0,b0,b0,b0,b2,b128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b983 : P := certify 373453 19 2 [b0,b0,b1,b982] (by decide +kernel)
set_option maxRecDepth 8192 in
def b984 : P := certify 1455309949498963 51 2 [b0,b1,b6,b10,b981,b983] (by decide +kernel)
set_option maxRecDepth 8192 in
def b985 : P := certify 344263 19 6 [b0,b1,b41,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b986 : P := certify 7175817973 33 2 [b0,b0,b1,b1,b1,b227,b985] (by decide +kernel)
set_option maxRecDepth 8192 in
def b987 : P := certify 37888318897441 46 14 [b0,b0,b0,b0,b0,b1,b2,b4,b986] (by decide +kernel)
set_option maxRecDepth 8192 in
def b988 : P := certify 86656268566282183151 67 11 [b0,b2,b2,b359,b33,b987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b989 : P := certify 7673 13 3 [b0,b0,b0,b3,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b990 : P := certify 3581 12 2 [b0,b0,b2,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b991 : P := certify 21487 15 3 [b0,b1,b990] (by decide +kernel)
set_option maxRecDepth 8192 in
def b992 : P := certify 174775259 28 2 [b0,b3,b3,b18,b991] (by decide +kernel)
set_option maxRecDepth 8192 in
def b993 : P := certify 3145954663 32 3 [b0,b1,b1,b992] (by decide +kernel)
set_option maxRecDepth 8192 in
def b994 : P := certify 572381836983566689 59 11 [b0,b0,b0,b0,b0,b1,b5,b7,b989,b993] (by decide +kernel)
set_option maxRecDepth 8192 in
def b995 : P := certify 8235109336690846723986161 83 15 [b0,b0,b0,b0,b2,b6,b16,b359,b994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b996 : P := certify 3413 12 2 [b0,b0,b131] (by decide +kernel)
set_option maxRecDepth 8192 in
def b997 : P := certify 3673 12 5 [b0,b0,b0,b1,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b998 : P := certify 6163 13 3 [b0,b1,b5,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b999 : P := certify 12853 14 5 [b0,b0,b1,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1000 : P := certify 19391 15 11 [b0,b2,b3,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1001 : P := certify 26317 15 6 [b0,b0,b1,b1,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1002 : P := certify 2591 12 7 [b0,b2,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1003 : P := certify 46639 16 6 [b0,b1,b1,b1002] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1004 : P := certify 57251 16 2 [b0,b2,b2,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1005 : P := certify 353641 19 11 [b0,b0,b0,b1,b2,b3,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1006 : P := certify 354689 19 3 [b0,b0,b0,b0,b0,b0,b0,b6,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1007 : P := certify 1433 11 3 [b0,b0,b0,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1008 : P := certify 2355853 22 6 [b0,b0,b1,b26,b1007] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1009 : P := certify 23558531 25 2 [b0,b2,b1008] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1010 : P := certify 141351187 28 2 [b0,b1,b1009] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1011 : P := certify 2261618993 32 3 [b0,b0,b0,b0,b1010] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1012 : P := certify 739 10 3 [b0,b1,b1,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1013 : P := certify 20693 15 2 [b0,b0,b3,b1012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1014 : P := certify 1903757 21 2 [b0,b0,b8,b1013] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1015 : P := certify 99810171997 37 2 [b0,b0,b1,b6,b124,b1014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1016 : P := certify 85297 17 15 [b0,b0,b0,b0,b1,b115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1017 : P := certify 39918997 26 2 [b0,b0,b1,b1,b5,b1016] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1018 : P := certify 958055929 30 7 [b0,b0,b0,b1,b1017] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1019 : P := certify 256758988973 38 2 [b0,b0,b93,b1018] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1020 : P := certify 1205951 21 13 [b0,b2,b2,b19,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1021 : P := certify 2879347902817 42 15 [b0,b0,b0,b0,b0,b1,b3,b4,b6,b7,b1020] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1022 : P := certify 1187 11 2 [b0,b218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1023 : P := certify 7229 13 2 [b0,b0,b5,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1024 : P := certify 101207 17 5 [b0,b3,b1023] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1025 : P := certify 97640293 27 2 [b0,b0,b1,b121,b252,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1026 : P := certify 46919171622574949 56 2 [b0,b0,b1022,b1024,b1025] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1027 : P := certify 1733 11 2 [b0,b0,b367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1028 : P := certify 2909 12 2 [b0,b0,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1029 : P := certify 6427 13 3 [b0,b1,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1030 : P := certify 13159 14 3 [b0,b1,b1,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1031 : P := certify 19433 15 3 [b0,b0,b0,b3,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1032 : P := certify 28057 15 5 [b0,b0,b0,b1,b3,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1033 : P := certify 41641 16 13 [b0,b0,b0,b1,b2,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1034 : P := certify 61681 16 29 [b0,b0,b0,b0,b1,b2,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1035 : P := certify 414721 19 13 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1036 : P := certify 7589 13 2 [b0,b0,b3,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1037 : P := certify 455341 19 10 [b0,b0,b1,b2,b1036] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1038 : P := certify 492103 19 23 [b0,b1,b1,b1,b5,b245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1039 : P := certify 3161749 22 7 [b0,b0,b1,b89,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1040 : P := certify 1889 11 3 [b0,b0,b0,b0,b0,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1041 : P := certify 3779 12 2 [b0,b1040] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1042 : P := certify 7559 13 13 [b0,b1041] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1043 : P := certify 5533189 23 2 [b0,b0,b1,b15,b1042] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1044 : P := certify 188468249 28 3 [b0,b0,b0,b1009] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1045 : P := certify 376936499 29 2 [b0,b1044] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1046 : P := certify 4278255361 32 23 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b6,b827] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1047 : P := certify 49905085999 36 6 [b0,b1,b6,b124,b1014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1048 : P := certify 2141993519227 41 2 [b0,b1,b1,b4,b6,b16,b71,b438] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1049 : P := certify 17029 15 10 [b0,b0,b1,b1,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1050 : P := certify 6096383 23 5 [b0,b86,b1049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1051 : P := certify 44479210368001 46 13 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b2,b2,b7,b1050] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1052 : P := certify 1373 11 2 [b0,b0,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1053 : P := certify 1607 11 5 [b0,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1054 : P := certify 2693 12 2 [b0,b0,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1055 : P := certify 3191 12 11 [b0,b2,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1056 : P := certify 4987 13 2 [b0,b1,b1,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1057 : P := certify 6323 13 2 [b0,b9,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1058 : P := certify 12647 14 5 [b0,b1057] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1059 : P := certify 14029 14 6 [b0,b0,b1,b3,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1060 : P := certify 17041 15 7 [b0,b0,b0,b0,b1,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1061 : P := certify 30841 15 7 [b0,b0,b0,b1,b2,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1062 : P := certify 201961 18 13 [b0,b0,b0,b1,b1,b1,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1063 : P := certify 227671 18 6 [b0,b1,b2,b1036] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1064 : P := certify 1933 11 5 [b0,b0,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1065 : P := certify 251291 18 2 [b0,b2,b5,b1064] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1066 : P := certify 30133 15 5 [b0,b0,b1,b1,b1,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1067 : P := certify 301331 19 2 [b0,b2,b1066] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1068 : P := certify 2825759 22 31 [b0,b5,b306,b367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1069 : P := certify 5651519 23 11 [b0,b1068] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1070 : P := certify 2139127681 31 14 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b6,b827] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1071 : P := certify 29527 15 3 [b0,b1,b3,b7,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1072 : P := certify 69233797 27 5 [b0,b0,b1,b1,b7,b24,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1073 : P := certify 6781965931002463 53 5 [b0,b1,b56,b407,b635,b1072] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1074 : P := certify 2048568835297380486760231 81 6 [b0,b1,b2,b4,b10,b1071,b1073] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1075 : P := certify 1613 11 3 [b0,b0,b5,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1076 : P := certify 2203 12 5 [b0,b1,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1077 : P := certify 2689 12 19 [b0,b0,b0,b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1078 : P := certify 8521 14 13 [b0,b0,b0,b1,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1079 : P := certify 21841 15 11 [b0,b0,b0,b0,b1,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1080 : P := certify 25111 15 3 [b0,b1,b1,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1081 : P := certify 100981 17 7 [b0,b0,b1,b1,b1,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1082 : P := certify 121369 17 7 [b0,b0,b0,b1,b5,b128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1083 : P := certify 75641 17 3 [b0,b0,b0,b2,b10,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1084 : P := certify 10589741 24 2 [b0,b0,b2,b3,b1083] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1085 : P := certify 36334769 26 3 [b0,b0,b0,b0,b346,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1086 : P := certify 76499749 27 6 [b0,b0,b1,b1,b1,b5,b8,b8,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1087 : P := certify 95229120272284329061 67 2 [b0,b0,b1,b2,b416,b1085,b1086] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1088 : P := certify 4261 13 2 [b0,b0,b1,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1089 : P := certify 7213 13 5 [b0,b0,b1,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1090 : P := certify 34607 16 10 [b0,b4,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1091 : P := certify 150287 18 5 [b0,b288,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1092 : P := certify 704161 20 19 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1093 : P := certify 3247921 22 7 [b0,b0,b0,b0,b1,b1,b2,b5,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1094 : P := certify 3109 12 6 [b0,b0,b1,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1095 : P := certify 88009573 27 17 [b0,b0,b1,b3,b726,b1094] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1096 : P := certify 6037 13 5 [b0,b0,b1,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1097 : P := certify 110211473 27 3 [b0,b0,b0,b0,b3,b288,b1096] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1098 : P := certify 10061 14 3 [b0,b0,b2,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1099 : P := certify 27669118297 35 11 [b0,b0,b0,b1,b7,b11,b288,b1098] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1100 : P := certify 5741 13 2 [b0,b0,b2,b3,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1101 : P := certify 11483 14 2 [b0,b1100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1102 : P := certify 68899 17 2 [b0,b1,b1101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1103 : P := certify 9923 14 2 [b0,b4,b4,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1104 : P := certify 10243 14 7 [b0,b1,b1,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1105 : P := certify 471179 19 2 [b0,b8,b1104] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1106 : P := certify 18702036869 35 2 [b0,b0,b1103,b1105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1107 : P := certify 10308413105897849 54 3 [b0,b0,b0,b1102,b1106] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1108 : P := certify 51341 16 2 [b0,b0,b2,b6,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1109 : P := certify 22392890561 35 3 [b0,b0,b0,b0,b0,b0,b2,b9,b13,b1108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1110 : P := certify 36230454570129675721 65 7 [b0,b0,b0,b1,b2,b288,b41,b228,b1109] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1111 : P := certify 3371 12 2 [b0,b2,b726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1112 : P := certify 3463 12 3 [b0,b1,b192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1113 : P := certify 3607 12 5 [b0,b1,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1114 : P := certify 5449 13 7 [b0,b0,b0,b1,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1115 : P := certify 6271 13 11 [b0,b1,b2,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1116 : P := certify 8293 14 2 [b0,b0,b1,b230] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1117 : P := certify 70607 17 5 [b0,b12,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1118 : P := certify 178481 18 3 [b0,b0,b0,b0,b2,b8,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1119 : P := certify 352081 19 13 [b0,b0,b0,b0,b1,b1,b1,b2,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1120 : P := certify 830279 20 7 [b0,b25,b318] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1121 : P := certify 1155061 21 2 [b0,b0,b1,b1,b1,b1,b2,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1122 : P := certify 2796203 22 5 [b0,b8,b19,b500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1123 : P := certify 3981071 22 17 [b0,b2,b7,b8,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1124 : P := certify 7466033 23 3 [b0,b0,b0,b0,b3,b3,b19,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1125 : P := certify 1709 11 3 [b0,b0,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1126 : P := certify 587897 20 3 [b0,b0,b0,b12,b1125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1127 : P := certify 15285323 24 2 [b0,b5,b1126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1128 : P := certify 168749965921 38 17 [b0,b0,b0,b0,b0,b1,b2,b8,b1127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1129 : P := certify 1291 11 2 [b0,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1130 : P := certify 5039 13 11 [b0,b4,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1131 : P := certify 1205662351567 41 3 [b0,b1,b6,b8,b17,b1129,b1130] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1132 : P := certify 108943 17 3 [b0,b1,b93,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1133 : P := certify 10052678938039 44 6 [b0,b1,b4,b8,b19,b500,b1132] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1134 : P := certify 20399 15 7 [b0,b3,b10,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1135 : P := certify 90599 17 11 [b0,b20,b375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1136 : P := certify 22177548013 35 2 [b0,b0,b1,b1134,b1135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1137 : P := certify 1596783456937 41 5 [b0,b0,b0,b1,b1,b1136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1138 : P := certify 6387133827749 43 2 [b0,b0,b1137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1139 : P := certify 114968408899483 47 2 [b0,b1,b1,b1138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1140 : P := certify 613 10 2 [b0,b0,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1141 : P := certify 7681 13 17 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1142 : P := certify 25169 15 3 [b0,b0,b0,b0,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1143 : P := certify 36833 16 3 [b0,b0,b0,b0,b0,b346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1144 : P := certify 56489 16 3 [b0,b0,b0,b8,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1145 : P := certify 176041 18 14 [b0,b0,b0,b1,b1,b1,b2,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1146 : P := certify 15073 14 5 [b0,b0,b0,b0,b0,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1147 : P := certify 60293 16 2 [b0,b0,b1146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1148 : P := certify 120587 17 2 [b0,b1147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1149 : P := certify 37140797 26 5 [b0,b0,b3,b4,b1148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1150 : P := certify 64499 16 2 [b0,b3,b6,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1151 : P := certify 534567713 29 3 [b0,b0,b0,b0,b0,b3,b11,b1150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1152 : P := certify 16067 14 2 [b0,b9,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1153 : P := certify 1068037759 30 21 [b0,b1,b1,b1,b946,b1152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1154 : P := certify 839 10 11 [b0,b37] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1155 : P := certify 2089 12 7 [b0,b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1156 : P := certify 4177 13 5 [b0,b0,b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1157 : P := certify 12739 14 2 [b0,b1,b4,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1158 : P := certify 17839 15 6 [b0,b1,b1,b278] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1159 : P := certify 21491 15 2 [b0,b2,b3,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1160 : P := certify 170353 18 5 [b0,b0,b0,b0,b1,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1161 : P := certify 13097927 24 5 [b0,b11,b32,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1162 : P := certify 638147 20 5 [b0,b6,b26,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1163 : P := certify 16591823 24 5 [b0,b5,b1162] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1164 : P := certify 232285523 28 2 [b0,b3,b1163] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1165 : P := certify 17189128703 35 5 [b0,b11,b1164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1166 : P := certify 4217 13 3 [b0,b0,b0,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1167 : P := certify 51871 16 7 [b0,b1,b2,b3,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1168 : P := certify 9857737155463 44 5 [b0,b1,b3,b9,b11,b1166,b1167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1169 : P := certify 96076791871613611 57 13 [b0,b1,b2,b9,b12,b47,b23,b24,b803] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1170 : P := certify 4483 13 2 [b0,b1,b1,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1171 : P := certify 8581 14 6 [b0,b0,b1,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1172 : P := certify 2459 12 2 [b0,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1173 : P := certify 4919 13 13 [b0,b1172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1174 : P := certify 9839 14 7 [b0,b1173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1175 : P := certify 35081 16 3 [b0,b0,b0,b2,b110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1176 : P := certify 545747 20 2 [b0,b25,b937] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1177 : P := certify 4523 13 5 [b0,b3,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1178 : P := certify 852133201 30 17 [b0,b0,b0,b0,b1,b2,b2,b28,b1177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1179 : P := certify 7349 13 2 [b0,b0,b4,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1180 : P := certify 5688127 23 3 [b0,b1,b1,b12,b1179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1181 : P := certify 193396319 28 7 [b0,b6,b1180] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1182 : P := certify 60726444167 36 5 [b0,b28,b1181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1183 : P := certify 152587500001 38 7 [b0,b0,b0,b0,b0,b1,b2,b2,b2,b2,b2,b2,b2,b2,b5,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1184 : P := certify 242483 18 2 [b0,b10,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1185 : P := certify 1654058017289 41 3 [b0,b0,b0,b28,b171,b1184] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1186 : P := certify 11953 14 5 [b0,b0,b0,b0,b1,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1187 : P := certify 158138191 28 6 [b0,b1,b1,b1,b2,b3,b3,b1186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1188 : P := certify 2134387368610417 51 11 [b0,b0,b0,b0,b1,b1,b1,b28,b122,b1187] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1189 : P := certify 2719 12 3 [b0,b1,b1,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1190 : P := certify 35537 16 3 [b0,b0,b0,b0,b402] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1191 : P := certify 1202402781733 41 2 [b0,b0,b1,b6,b15,b1189,b1190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1192 : P := certify 4809611126933 43 2 [b0,b0,b1191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1193 : P := certify 24019197967903403 55 6 [b0,b4,b237,b1192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1194 : P := certify 1949 11 2 [b0,b0,b489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1195 : P := certify 3259 12 3 [b0,b1,b1,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1196 : P := certify 325901 19 3 [b0,b0,b2,b2,b1195] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1197 : P := certify 117763 17 2 [b0,b1,b7,b928] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1198 : P := certify 6359203 23 2 [b0,b1,b1,b1,b1197] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1199 : P := certify 14972003 24 2 [b0,b6,b299,b848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1200 : P := certify 14081 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1201 : P := certify 1436263 21 3 [b0,b1,b6,b1200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1202 : P := certify 17235157 25 2 [b0,b0,b1,b1201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1203 : P := certify 13003 14 5 [b0,b1,b4,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1204 : P := certify 267647 19 5 [b0,b288,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1205 : P := certify 6960427883 33 2 [b0,b1203,b1204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1206 : P := certify 46567 16 3 [b0,b1,b1,b5,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1207 : P := certify 285942832951231 49 6 [b0,b1,b1,b1,b2,b3,b5,b6,b15,b315,b1206] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1208 : P := certify 1693 11 2 [b0,b0,b1,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1209 : P := certify 1873 11 10 [b0,b0,b0,b0,b1,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1210 : P := certify 3319 12 6 [b0,b1,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1211 : P := certify 3659 12 2 [b0,b10,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1212 : P := certify 3923 12 2 [b0,b11,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1213 : P := certify 14341 14 2 [b0,b0,b1,b2,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1214 : P := certify 23311 15 3 [b0,b1,b1,b2,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1215 : P := certify 101917 17 5 [b0,b0,b1,b1,b7,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1216 : P := certify 348031 19 3 [b0,b1,b1,b1,b2,b152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1217 : P := certify 2579 12 2 [b0,b152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1218 : P := certify 825281 20 3 [b0,b0,b0,b0,b0,b0,b2,b1217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1219 : P := certify 1138887781 31 6 [b0,b0,b1,b2,b8,b1218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1220 : P := certify 11329 14 7 [b0,b0,b0,b0,b0,b0,b1,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1221 : P := certify 45317 16 2 [b0,b0,b1220] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1222 : P := certify 102103 17 5 [b0,b1,b3,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1223 : P := certify 49971617830801 46 11 [b0,b0,b0,b0,b1,b1,b1,b2,b2,b1221,b1222] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1224 : P := certify 24061 15 10 [b0,b0,b1,b2,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1225 : P := certify 4003 12 2 [b0,b1,b8,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1226 : P := certify 504379 19 3 [b0,b1,b1,b3,b1225] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1227 : P := certify 3701101 22 2 [b0,b0,b1,b2,b2,b5,b5,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1228 : P := certify 24985808915401 45 7 [b0,b0,b0,b1,b1,b1,b2,b2,b1221,b1222] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1229 : P := certify 81509 17 2 [b0,b0,b3,b56,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1230 : P := certify 163019 18 2 [b0,b1229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1231 : P := certify 854871637 30 2 [b0,b0,b1,b7,b8,b1230] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1232 : P := certify 110133112994711 47 7 [b0,b2,b5,b278,b1231] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1233 : P := certify 1609 11 7 [b0,b0,b0,b1,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1234 : P := certify 1699 11 3 [b0,b1,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1235 : P := certify 5333 13 2 [b0,b0,b10,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1236 : P := certify 25219 15 2 [b0,b1,b1,b1,b375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1237 : P := certify 116131 17 2 [b0,b1,b2,b3,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1238 : P := certify 25781083 25 5 [b0,b1,b11,b1237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1239 : P := certify 180567223 28 3 [b0,b1,b4,b7,b63,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1240 : P := certify 2503 12 3 [b0,b1,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1241 : P := certify 184481113 28 15 [b0,b0,b0,b1,b11,b18,b1240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1242 : P := certify 231769777 28 5 [b0,b0,b0,b0,b1,b3,b11,b121,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1243 : P := certify 12689 14 3 [b0,b0,b0,b0,b5,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1244 : P := certify 900309929 30 3 [b0,b0,b0,b3,b3,b41,b1243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1245 : P := certify 3461 12 2 [b0,b0,b2,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1246 : P := certify 4201 13 11 [b0,b0,b0,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1247 : P := certify 4651 13 3 [b0,b1,b2,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1248 : P := certify 6763 13 2 [b0,b1,b3,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1249 : P := certify 83233 17 7 [b0,b0,b0,b0,b0,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1250 : P := certify 2699 12 2 [b0,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1251 : P := certify 5399 13 7 [b0,b1250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1252 : P := certify 161971 18 10 [b0,b1,b2,b1251] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1253 : P := certify 11621 14 2 [b0,b0,b2,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1254 : P := certify 418357 19 2 [b0,b0,b1,b1,b1253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1255 : P := certify 3853 12 2 [b0,b0,b1,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1256 : P := certify 778307 20 2 [b0,b71,b1255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1257 : P := certify 8221 14 2 [b0,b0,b1,b2,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1258 : P := certify 920753 20 3 [b0,b0,b0,b0,b3,b1257] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1259 : P := certify 85280581 27 6 [b0,b0,b1,b1,b1,b2,b3,b3,b4,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1260 : P := certify 13627 14 2 [b0,b1,b1,b369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1261 : P := certify 2413941289 32 34 [b0,b0,b0,b1,b4,b4,b15,b1260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1262 : P := certify 40493 16 2 [b0,b0,b14,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1263 : P := certify 41617 16 5 [b0,b0,b0,b0,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1264 : P := certify 209179 18 10 [b0,b1,b1,b1253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1265 : P := certify 484727 19 5 [b0,b4,b4,b314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1266 : P := certify 2908363 22 2 [b0,b1,b1265] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1267 : P := certify 1493 11 2 [b0,b0,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1268 : P := certify 10459 14 2 [b0,b1,b1,b3,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1269 : P := certify 20809 15 7 [b0,b0,b0,b1,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1270 : P := certify 24169 15 11 [b0,b0,b0,b1,b7,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1271 : P := certify 252401 18 3 [b0,b0,b0,b0,b2,b2,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1272 : P := certify 14177 14 3 [b0,b0,b0,b0,b0,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1273 : P := certify 1000527599 30 7 [b0,b3,b16,b16,b1272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1274 : P := certify 140073863861 38 2 [b0,b0,b2,b3,b1273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1275 : P := certify 3747607031112307667 62 2 [b0,b14,b1271,b1274] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1276 : P := certify 2417 12 3 [b0,b0,b0,b0,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1277 : P := certify 4561 13 11 [b0,b0,b0,b0,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1278 : P := certify 38737 16 5 [b0,b0,b0,b0,b1,b1,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1279 : P := certify 268069 19 6 [b0,b0,b1,b19,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1280 : P := certify 809 10 3 [b0,b0,b0,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1281 : P := certify 47763361 26 23 [b0,b0,b0,b0,b0,b1,b1,b2,b56,b1280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1282 : P := certify 13471643 24 2 [b0,b12,b127,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1283 : P := certify 188603003 28 2 [b0,b3,b1282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1284 : P := certify 28751 15 14 [b0,b2,b2,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1285 : P := certify 487824887233 39 5 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b73,b1284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1286 : P := certify 2281 12 7 [b0,b0,b0,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1287 : P := certify 10529 14 3 [b0,b0,b0,b0,b0,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1288 : P := certify 19181 15 2 [b0,b0,b2,b3,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1289 : P := certify 66739 17 2 [b0,b1,b3,b3,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1290 : P := certify 9901 14 2 [b0,b0,b1,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1291 : P := certify 59407 16 3 [b0,b1,b1290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1292 : P := certify 356443 19 3 [b0,b1,b1291] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1293 : P := certify 748021 20 2 [b0,b0,b1,b2,b3,b5,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1294 : P := certify 1327 11 3 [b0,b1,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1295 : P := certify 8101 13 6 [b0,b0,b1,b1,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1296 : P := certify 14009 14 3 [b0,b0,b0,b6,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1297 : P := certify 15923 14 2 [b0,b7,b37] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1298 : P := certify 31847 15 5 [b0,b1297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1299 : P := certify 2767631689 32 29 [b0,b0,b0,b1,b1,b6,b16,b1298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1300 : P := certify 7907 13 2 [b0,b47,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1301 : P := certify 225159733 28 2 [b0,b0,b1,b1,b3,b23,b1300] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1302 : P := certify 1030330938209 40 3 [b0,b0,b0,b0,b0,b4,b5,b1301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1303 : P := certify 26881 15 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1304 : P := certify 9473 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1305 : P := certify 276763169 29 6 [b0,b0,b0,b0,b0,b4,b18,b1304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1306 : P := certify 134789 18 2 [b0,b0,b10,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1307 : P := certify 269579 19 2 [b0,b1306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1308 : P := certify 4906337801 33 3 [b0,b0,b0,b2,b2,b3,b5,b1307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1309 : P := certify 2687 12 5 [b0,b6,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1310 : P := certify 3037 12 2 [b0,b0,b1,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1311 : P := certify 10133 14 2 [b0,b0,b6,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1312 : P := certify 13441 14 11 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1313 : P := certify 66851 17 2 [b0,b2,b2,b3,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1314 : P := certify 9225439 24 3 [b0,b1,b8,b1313] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1315 : P := certify 60889 16 21 [b0,b0,b0,b1,b12,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1316 : P := certify 202029703 28 3 [b0,b1,b3,b17,b1315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1317 : P := certify 11177 14 3 [b0,b0,b0,b4,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1318 : P := certify 8583937 24 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1319 : P := certify 1113491139767 41 5 [b0,b17,b417,b1318] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1320 : P := certify 201487636602438195784363 78 3 [b0,b1,b3,b17,b872,b744,b1082,b911] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1321 : P := certify 5101 13 6 [b0,b0,b1,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1322 : P := certify 8237 14 2 [b0,b0,b9,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1323 : P := certify 78233 17 3 [b0,b0,b0,b3,b4,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1324 : P := certify 25253713 25 5 [b0,b0,b0,b0,b1,b1,b4,b21,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1325 : P := certify 3739 12 7 [b0,b1,b3,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1326 : P := certify 256128979 28 10 [b0,b1,b3,b3,b123,b1325] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1327 : P := certify 3821 12 3 [b0,b0,b2,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1328 : P := certify 7643 13 2 [b0,b1327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1329 : P := certify 15287 14 5 [b0,b1328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1330 : P := certify 736435939 30 2 [b0,b1,b3,b10,b11,b1329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1331 : P := certify 1277 11 2 [b0,b0,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1332 : P := certify 35532364099 36 10 [b0,b1,b3,b4,b31,b32,b1331] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1333 : P := certify 2551 12 6 [b0,b1,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1334 : P := certify 2526913 22 10 [b0,b0,b0,b0,b0,b0,b1,b1,b56,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1335 : P := certify 3144457 22 5 [b0,b0,b0,b1,b1,b3,b6,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1336 : P := certify 12626857 24 10 [b0,b0,b0,b1,b1,b4,b21,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1337 : P := certify 266801 19 3 [b0,b0,b0,b0,b2,b2,b8,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1338 : P := certify 12806449 24 7 [b0,b0,b0,b0,b1,b1337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1339 : P := certify 36821797 26 2 [b0,b0,b1,b4,b6,b15,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1340 : P := certify 86950696619 37 2 [b0,b56,b56,b94,b306,b295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1341 : P := certify 5717 13 2 [b0,b0,b727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1342 : P := certify 11311 14 3 [b0,b1,b2,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1343 : P := certify 203659 18 2 [b0,b1,b3,b5,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1344 : P := certify 256129 18 7 [b0,b0,b0,b0,b0,b0,b0,b1,b8,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1345 : P := certify 613279 20 3 [b0,b1,b1,b1,b56,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1346 : P := certify 1416223 21 3 [b0,b1,b1,b7,b56,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1347 : P := certify 3541 12 7 [b0,b0,b1,b2,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1348 : P := certify 22079 15 7 [b0,b3,b7,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1349 : P := certify 44257 16 5 [b0,b0,b0,b0,b0,b1,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1350 : P := certify 603901 20 10 [b0,b0,b1,b1,b2,b2,b4,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1351 : P := certify 5081 13 3 [b0,b0,b0,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1352 : P := certify 3467 12 2 [b0,b1027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1353 : P := certify 381371 19 2 [b0,b2,b4,b1352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1354 : P := certify 419460012167869 49 2 [b0,b0,b1,b1,b3,b195,b1351,b1353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1355 : P := certify 105293313660391861035901 77 10 [b0,b0,b1,b2,b2,b4,b9,b12,b15,b1354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1356 : P := certify 22129 15 19 [b0,b0,b0,b0,b1,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1357 : P := certify 23227 15 3 [b0,b1,b3,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1358 : P := certify 25117 15 5 [b0,b0,b1,b3,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1359 : P := certify 30431 15 11 [b0,b2,b6,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1360 : P := certify 1193 11 3 [b0,b0,b0,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1361 : P := certify 7159 13 3 [b0,b1,b1360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1362 : P := certify 85909 17 2 [b0,b0,b1,b1361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1363 : P := certify 9857 14 5 [b0,b0,b0,b0,b0,b0,b0,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1364 : P := certify 18217 15 7 [b0,b0,b0,b1,b1,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1365 : P := certify 2154779629 32 2 [b0,b0,b1,b1363,b1364] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1366 : P := certify 2213 12 2 [b0,b0,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1367 : P := certify 2903 12 5 [b0,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1368 : P := certify 5807 13 5 [b0,b1367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1369 : P := certify 3301 12 6 [b0,b0,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1370 : P := certify 3188767 22 7 [b0,b1,b3,b8,b1369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1371 : P := certify 2753 12 3 [b0,b0,b0,b0,b0,b0,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1372 : P := certify 5507 13 2 [b0,b1371] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1373 : P := certify 3216089 22 3 [b0,b0,b0,b50,b1372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1374 : P := certify 11047 14 3 [b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1375 : P := certify 1060513 21 5 [b0,b0,b0,b0,b0,b1,b1374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1376 : P := certify 45076044553 36 5 [b0,b0,b0,b1,b3,b4,b8,b1375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1377 : P := certify 285101 19 2 [b0,b0,b2,b2,b759] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1378 : P := certify 1708375369777 41 7 [b0,b0,b0,b0,b1,b10,b700,b1377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1379 : P := certify 14808607715315782481 64 3 [b0,b0,b0,b0,b2,b3,b8,b161,b1378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1380 : P := certify 7027 13 2 [b0,b1,b419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1381 : P := certify 9059 14 2 [b0,b3,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1382 : P := certify 14401 14 11 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1383 : P := certify 234750601 28 13 [b0,b0,b0,b1,b1,b2,b2,b3,b10,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1384 : P := certify 22538022277 35 2 [b0,b0,b1,b3,b4,b8,b1375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1385 : P := certify 12497 14 3 [b0,b0,b0,b0,b4,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1386 : P := certify 79621 17 2 [b0,b0,b1,b2,b1294] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1387 : P := certify 238805672881 38 7 [b0,b0,b0,b0,b1,b2,b1385,b1386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1388 : P := certify 43499 16 2 [b0,b3,b5,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1389 : P := certify 782983 20 6 [b0,b1,b1,b1388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1390 : P := certify 31280679788951 45 13 [b0,b2,b2,b124,b1094,b1389] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1391 : P := certify 18199 15 11 [b0,b1,b1,b1,b726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1392 : P := certify 1310329 21 7 [b0,b0,b0,b1,b1,b1391] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1393 : P := certify 13528921548413 44 2 [b0,b0,b7,b50,b45,b1392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1394 : P := certify 581283643249112959 60 6 [b0,b1,b1,b3,b4,b10,b1393] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1395 : P := certify 2053 12 2 [b0,b0,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1396 : P := certify 5953 13 7 [b0,b0,b0,b0,b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1397 : P := certify 6091 13 7 [b0,b1,b2,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1398 : P := certify 19717 15 2 [b0,b0,b1,b10,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1399 : P := certify 28537 15 5 [b0,b0,b0,b1,b9,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1400 : P := certify 32063 15 5 [b0,b6,b8,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1401 : P := certify 532001 20 6 [b0,b0,b0,b0,b0,b2,b2,b2,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1402 : P := certify 5385997 23 5 [b0,b0,b1,b1,b3,b4,b9,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1403 : P := certify 351397 19 2 [b0,b0,b1,b1,b12,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1404 : P := certify 20381027 25 2 [b0,b9,b1403] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1405 : P := certify 3761 12 3 [b0,b0,b0,b0,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1406 : P := certify 5551237 23 5 [b0,b0,b1,b1,b56,b1405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1407 : P := certify 388586591 29 19 [b0,b2,b3,b1406] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1408 : P := certify 261241 18 11 [b0,b0,b0,b1,b2,b3,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1409 : P := certify 397608803 29 2 [b0,b223,b1408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1410 : P := certify 795217607 30 5 [b0,b1409] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1411 : P := certify 1097 11 3 [b0,b0,b0,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1412 : P := certify 278639 19 7 [b0,b24,b1411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1413 : P := certify 3892029553 32 5 [b0,b0,b0,b0,b1,b1,b20,b1412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1414 : P := certify 649657 20 5 [b0,b0,b0,b1,b1,b3,b152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1415 : P := certify 92737 17 5 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1416 : P := certify 699053 20 2 [b0,b0,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1417 : P := certify 77158673929 37 11 [b0,b0,b0,b1,b1,b1,b3,b50,b1416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1418 : P := certify 170141183460469231731687303715884105727 127 43 [b0,b1,b1,b1,b3,b3,b7,b12,b50,b24,b726,b381,b1414,b1415,b1417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1419 : P := certify 751 10 3 [b0,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1420 : P := certify 9859 14 2 [b0,b1,b10,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1421 : P := certify 51853 16 11 [b0,b0,b1,b9,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1422 : P := certify 88667 17 2 [b0,b12,b360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1423 : P := certify 99907 17 2 [b0,b1,b904] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1424 : P := certify 2188993 22 5 [b0,b0,b0,b0,b0,b0,b1,b5,b110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1425 : P := certify 2692999 22 11 [b0,b1,b1,b3,b4,b9,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1426 : P := certify 2357 12 2 [b0,b0,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1427 : P := certify 2789 12 2 [b0,b0,b6,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1428 : P := certify 23971 15 10 [b0,b1,b2,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1429 : P := certify 24977 15 3 [b0,b0,b0,b0,b3,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1430 : P := certify 29581 15 10 [b0,b0,b1,b2,b6,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1431 : P := certify 9341359 24 3 [b0,b1,b5,b8,b56,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1432 : P := certify 14718679249 34 17 [b0,b0,b0,b0,b1,b3,b5,b8,b138,b1140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1433 : P := certify 12479 14 23 [b0,b6,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1434 : P := certify 6546961 23 13 [b0,b0,b0,b0,b1,b1,b1,b2,b3,b367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1435 : P := certify 78563533 27 2 [b0,b0,b1,b1434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1436 : P := certify 600539646253 40 6 [b0,b0,b1,b3,b3,b5,b1435] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1437 : P := certify 13444476836590589479 64 7 [b0,b1,b5,b8,b1433,b1436] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1438 : P := certify 143261 18 7 [b0,b0,b2,b5,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1439 : P := certify 708005603749 40 7 [b0,b0,b1,b299,b600,b1438] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1440 : P := certify 86022680855503501 57 2 [b0,b0,b1,b1,b1,b1,b1,b2,b2,b2,b1439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1441 : P := certify 51441563151591093599 66 17 [b0,b5,b8,b1440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1442 : P := certify 123517 17 2 [b0,b0,b1,b1,b13,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1443 : P := certify 20011 15 12 [b0,b1,b2,b8,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1444 : P := certify 2953 12 13 [b0,b0,b0,b1,b1,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1445 : P := certify 11813 14 2 [b0,b0,b1444] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1446 : P := certify 23627 15 2 [b0,b1445] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1447 : P := certify 51062388877 36 2 [b0,b0,b1,b1,b1,b1443,b1446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1448 : P := certify 260242449712509916159 68 6 [b0,b1,b5,b8,b8,b1442,b1447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1449 : P := certify 36457 16 5 [b0,b0,b0,b1,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1450 : P := certify 50021 16 2 [b0,b0,b2,b56,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1451 : P := certify 2099021 22 3 [b0,b0,b2,b3,b4,b9,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1452 : P := certify 1929252359 31 11 [b0,b4,b26,b193,b313] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1453 : P := certify 3158528101 32 2 [b0,b0,b1,b2,b2,b3,b5,b24,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1454 : P := certify 786337 20 7 [b0,b0,b0,b0,b0,b1,b744] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1455 : P := certify 957173431273 40 7 [b0,b0,b0,b1,b93,b369,b1454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1456 : P := certify 2399 12 11 [b0,b4,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1457 : P := certify 6582857 23 3 [b0,b0,b0,b3,b3,b3,b1456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1458 : P := certify 250411880281 38 7 [b0,b0,b0,b1,b2,b365,b1457] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1459 : P := certify 1502471281687 41 3 [b0,b1,b1458] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1460 : P := certify 15024712816871 44 7 [b0,b2,b1459] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1461 : P := certify 14327 14 5 [b0,b5,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1462 : P := certify 18121 15 23 [b0,b0,b0,b1,b2,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1463 : P := certify 18229 15 2 [b0,b0,b1,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1464 : P := certify 55871 16 7 [b0,b2,b11,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1465 : P := certify 64279 16 29 [b0,b1,b1,b201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1466 : P := certify 165799 18 7 [b0,b1,b1,b15,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1467 : P := certify 4099 13 2 [b0,b1,b500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1468 : P := certify 295129 19 11 [b0,b0,b0,b1,b1,b1467] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1469 : P := certify 29153 15 3 [b0,b0,b0,b0,b0,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1470 : P := certify 349837 19 2 [b0,b0,b1,b1469] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1471 : P := certify 2296729 22 22 [b0,b0,b0,b1,b1,b1,b3,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1472 : P := certify 2332951 22 21 [b0,b1,b2,b2,b121,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1473 : P := certify 3340453 22 2 [b0,b0,b1,b9,b9,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1474 : P := certify 33404531 25 2 [b0,b2,b1473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1475 : P := certify 1579264051 31 2 [b0,b1,b2,b2,b3,b5,b24,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1476 : P := certify 2351 12 13 [b0,b2,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1477 : P := certify 4703 13 5 [b0,b1476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1478 : P := certify 196271 18 11 [b0,b2,b7,b928] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1479 : P := certify 77537251093 37 22 [b0,b0,b1,b3,b1477,b1478] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1480 : P := certify 13009975360894471 54 3 [b0,b1,b2,b3,b6,b13,b1479] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1481 : P := certify 7289088383388253664437433 83 3 [b0,b0,b0,b3,b47,b176,b43,b1480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1482 : P := certify 787 10 2 [b0,b1,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1483 : P := certify 1823 11 5 [b0,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1484 : P := certify 2683 12 2 [b0,b1,b1,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1485 : P := certify 4513 13 7 [b0,b0,b0,b0,b0,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1486 : P := certify 31321 15 7 [b0,b0,b0,b1,b1,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1487 : P := certify 291619 19 2 [b0,b1,b1,b6,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1488 : P := certify 397673 19 3 [b0,b0,b0,b4,b828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1489 : P := certify 693877 20 13 [b0,b0,b1,b14,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1490 : P := certify 13264529 24 3 [b0,b0,b0,b0,b10,b13,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1491 : P := certify 4375578271 33 3 [b0,b1,b2,b3,b13,b227,b502] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1492 : P := certify 15107 14 2 [b0,b3,b5,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1493 : P := certify 10889 14 3 [b0,b0,b0,b526] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1494 : P := certify 40115077 26 2 [b0,b0,b1,b33,b1493] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1495 : P := certify 37948862843 36 2 [b0,b4,b12,b1494] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1496 : P := certify 646675035253258729 60 19 [b0,b0,b0,b1,b13,b1492,b1495] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1497 : P := certify 6569 13 3 [b0,b0,b0,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1498 : P := certify 62192927161 36 33 [b0,b0,b0,b1,b1,b2,b3,b5,b6,b6,b1497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1499 : P := certify 4309668216560569151 62 7 [b0,b2,b2,b89,b256,b1498] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1500 : P := certify 15661 14 2 [b0,b0,b1,b1,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1501 : P := certify 19801 15 13 [b0,b0,b0,b1,b1,b2,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1502 : P := certify 22093 15 6 [b0,b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1503 : P := certify 346939 19 3 [b0,b1,b14,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1504 : P := certify 442151 19 13 [b0,b2,b2,b11,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1505 : P := certify 73043 17 2 [b0,b47,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1506 : P := certify 438259 19 3 [b0,b1,b1505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1507 : P := certify 10518217 24 5 [b0,b0,b0,b1,b1506] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1508 : P := certify 2441 12 6 [b0,b0,b0,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1509 : P := certify 61667 16 2 [b0,b4,b376] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1510 : P := certify 8263379 23 2 [b0,b93,b1509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1511 : P := certify 16526759 24 7 [b0,b1510] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1512 : P := certify 33053519 25 7 [b0,b1511] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1513 : P := certify 1652675951 31 11 [b0,b2,b2,b1512] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1514 : P := certify 209777463812333 48 2 [b0,b0,b5,b1508,b1513] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1515 : P := certify 8929 14 11 [b0,b0,b0,b0,b0,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1516 : P := certify 136381547 28 2 [b0,b3,b73,b1515] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1517 : P := certify 572278792259521 50 19 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b10,b13,b1516] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1518 : P := certify 66571 17 7 [b0,b1,b2,b3,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1519 : P := certify 5857 13 7 [b0,b0,b0,b0,b0,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1520 : P := certify 6852691 23 2 [b0,b1,b1,b2,b5,b1519] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1521 : P := certify 73061 17 2 [b0,b0,b2,b5,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1522 : P := certify 13297103 24 5 [b0,b3,b5,b1521] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1523 : P := certify 41755771 26 2 [b0,b1,b1,b1,b2,b3,b1502] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1524 : P := certify 52457 16 3 [b0,b0,b0,b17,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1525 : P := certify 54001 16 11 [b0,b0,b0,b0,b1,b1,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1526 : P := certify 104281 17 26 [b0,b0,b0,b1,b2,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1527 : P := certify 18837001 25 19 [b0,b0,b0,b1,b1,b2,b2,b2,b3,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1528 : P := certify 29247661 25 14 [b0,b0,b1,b1,b2,b5,b9,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1529 : P := certify 9403 14 3 [b0,b1,b888] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1530 : P := certify 282091 19 3 [b0,b1,b2,b1529] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1531 : P := certify 62060021 26 2 [b0,b0,b2,b4,b1530] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1532 : P := certify 2267 12 2 [b0,b4,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1533 : P := certify 67759 17 6 [b0,b1,b8,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1534 : P := certify 14623831 24 12 [b0,b1,b1,b2,b5,b9,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1535 : P := certify 1621 11 2 [b0,b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1536 : P := certify 2143 12 3 [b0,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1537 : P := certify 927001 20 14 [b0,b0,b0,b1,b1,b2,b2,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1538 : P := certify 14713 14 5 [b0,b0,b0,b1,b1140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1539 : P := certify 65353 16 5 [b0,b0,b0,b1,b3,b128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1540 : P := certify 463501 19 2 [b0,b0,b1,b1,b2,b2,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1541 : P := certify 2971 12 10 [b0,b1,b1,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1542 : P := certify 17827 15 2 [b0,b1,b1541] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1543 : P := certify 1623931 21 17 [b0,b1,b2,b3,b4,b7,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1544 : P := certify 4457 13 3 [b0,b0,b0,b858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1545 : P := certify 743 10 5 [b0,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1546 : P := certify 32377 15 5 [b0,b0,b0,b1,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1547 : P := certify 262321 19 13 [b0,b0,b0,b0,b1,b2,b466] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1548 : P := certify 10639 14 6 [b0,b1,b1,b1,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1549 : P := certify 1212847 21 5 [b0,b1,b7,b1548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1550 : P := certify 93507247 27 6 [b0,b1,b1,b3,b7,b27,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1551 : P := certify 156841 18 14 [b0,b0,b0,b1,b2,b637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1552 : P := certify 7901 13 2 [b0,b0,b2,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1553 : P := certify 15803 14 2 [b0,b1552] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1554 : P := certify 31607 15 5 [b0,b1553] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1555 : P := certify 30595577 25 3 [b0,b0,b0,b4,b4,b1554] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1556 : P := certify 244764617 28 3 [b0,b0,b0,b1555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1557 : P := certify 307113018359177 49 3 [b0,b0,b0,b1551,b1556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1558 : P := certify 3042645634792541312037847 82 5 [b0,b1,b1,b3,b7,b8,b8,b472,b1557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1559 : P := certify 4231 13 3 [b0,b1,b1,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1560 : P := certify 16189 14 2 [b0,b0,b1,b7,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1561 : P := certify 58687 16 6 [b0,b1,b293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1562 : P := certify 352123 19 3 [b0,b1,b1561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1563 : P := certify 5844203 23 2 [b0,b3,b5,b288,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1564 : P := certify 9521 14 3 [b0,b0,b0,b0,b2,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1565 : P := certify 415896323 29 2 [b0,b1564,b1079] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1566 : P := certify 1063031001589 40 6 [b0,b0,b1,b1,b16,b1565] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1567 : P := certify 1080107531598525697 60 10 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b3,b3,b1566] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1568 : P := certify 1553 11 3 [b0,b0,b0,b0,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1569 : P := certify 1619 11 2 [b0,b1280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1570 : P := certify 4637 13 2 [b0,b0,b7,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1571 : P := certify 6217 13 5 [b0,b0,b0,b1,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1572 : P := certify 11447 14 5 [b0,b47,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1573 : P := certify 31817 15 3 [b0,b0,b0,b56,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1574 : P := certify 18733504781 35 2 [b0,b0,b2,b11,b16,b359,b254] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1575 : P := certify 370451 19 7 [b0,b2,b2,b10,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1576 : P := certify 27050332021 35 2 [b0,b0,b1,b2,b371,b1575] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1577 : P := certify 1100876018364883721 60 3 [b0,b0,b0,b2,b6,b20,b295,b1576] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1578 : P := certify 12959 14 7 [b0,b4,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1579 : P := certify 224968241 28 6 [b0,b0,b0,b0,b2,b3,b10,b1578] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1580 : P := certify 3415403 22 2 [b0,b6,b6,b7,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1581 : P := certify 6113571371 33 2 [b0,b2,b86,b1580] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1582 : P := certify 13753593975618284111 64 11 [b0,b2,b1579,b1581] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1583 : P := certify 13842607235828485645766393 84 3 [b0,b0,b0,b20,b956,b1582] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1584 : P := certify 1582489 21 7 [b0,b0,b0,b1,b1,b10,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1585 : P := certify 12791 14 7 [b0,b2,b420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1586 : P := certify 1009081991 30 11 [b0,b2,b3,b3,b3,b8,b1585] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1587 : P := certify 527987 20 2 [b0,b6,b14,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1588 : P := certify 2011630471 31 3 [b0,b1,b2,b24,b1587] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1589 : P := certify 7039 13 3 [b0,b1,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1590 : P := certify 54361 16 7 [b0,b0,b0,b1,b1,b2,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1591 : P := certify 543611 20 2 [b0,b2,b1590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1592 : P := certify 190726960908677 48 3 [b0,b0,b6,b157,b1589,b1591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1593 : P := certify 14113795107242099 54 2 [b0,b11,b1592] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1594 : P := certify 5821 13 6 [b0,b0,b1,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1595 : P := certify 10613 14 2 [b0,b0,b3,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1596 : P := certify 25411 15 7 [b0,b1,b2,b3,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1597 : P := certify 176419 18 2 [b0,b1,b1,b1,b1,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1598 : P := certify 5843 13 2 [b0,b8,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1599 : P := certify 312577129 29 11 [b0,b0,b0,b1,b1,b1545,b1598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1600 : P := certify 9377313871 34 3 [b0,b1,b2,b1599] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1601 : P := certify 6353 13 3 [b0,b0,b0,b0,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1602 : P := certify 8821 14 2 [b0,b0,b1,b1,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1603 : P := certify 32441 15 3 [b0,b0,b0,b2,b635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1604 : P := certify 194647 18 3 [b0,b1,b1603] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1605 : P := certify 127540261 27 10 [b0,b0,b1,b1,b2,b9,b14,b258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1606 : P := certify 71316922984999 47 3 [b0,b1,b9,b86,b230,b736,b1111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1607 : P := certify 6883 13 2 [b0,b1,b10,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1608 : P := certify 30703 15 3 [b0,b1,b3,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1609 : P := certify 10259 14 2 [b0,b8,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1610 : P := certify 82073 17 3 [b0,b0,b0,b1609] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1611 : P := certify 102673 17 5 [b0,b0,b0,b0,b1,b1,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1612 : P := certify 4404047 23 5 [b0,b10,b306,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1613 : P := certify 30649 15 7 [b0,b0,b0,b1,b1331] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1614 : P := certify 29423041 25 11 [b0,b0,b0,b0,b0,b0,b1,b2,b1613] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1615 : P := certify 7369 13 7 [b0,b0,b0,b1,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1616 : P := certify 162119 18 11 [b0,b4,b1615] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1617 : P := certify 324239 19 11 [b0,b1616] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1618 : P := certify 22434744889 35 11 [b0,b0,b0,b1,b1,b10,b10,b1617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1619 : P := certify 13679 14 7 [b0,b3,b949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1620 : P := certify 1337411 21 2 [b0,b2,b7,b1589] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1621 : P := certify 2157187 22 2 [b0,b1,b176,b967] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1622 : P := certify 280434311 29 19 [b0,b2,b5,b1621] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1623 : P := certify 2243474489 32 3 [b0,b0,b0,b1622] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1624 : P := certify 257219 18 2 [b0,b5,b5,b223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1625 : P := certify 58481 16 6 [b0,b0,b0,b0,b2,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1626 : P := certify 350887 19 5 [b0,b1,b1625] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1627 : P := certify 235147459 28 2 [b0,b1,b3,b5,b7,b7,b1360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1628 : P := certify 40429991358605171 56 2 [b0,b2,b3,b3,b1626,b1627] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1629 : P := certify 80859982717210343 57 5 [b0,b1628] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1630 : P := certify 1940639585213048233 61 5 [b0,b0,b0,b1,b1629] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1631 : P := certify 19406395852130482331 65 2 [b0,b2,b1630] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1632 : P := certify 2679895157783862814690027494144991 112 11 [b0,b1,b2,b9,b12,b23,b24,b1624,b1631] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1633 : P := certify 2707 12 2 [b0,b1,b4,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1634 : P := certify 660509 20 2 [b0,b0,b15,b1633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1635 : P := certify 991621 20 14 [b0,b0,b1,b1,b2,b3,b1482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1636 : P := certify 857 10 3 [b0,b0,b0,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1637 : P := certify 6857 13 3 [b0,b0,b0,b1636] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1638 : P := certify 1823963 21 2 [b0,b3,b7,b1637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1639 : P := certify 4507 13 2 [b0,b1,b1419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1640 : P := certify 7211201 23 3 [b0,b0,b0,b0,b0,b0,b2,b2,b1639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1641 : P := certify 2063 12 5 [b0,b360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1642 : P := certify 59951 16 11 [b0,b2,b2,b4,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1643 : P := certify 1484146957 31 2 [b0,b0,b1,b1641,b1642] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1644 : P := certify 8941 14 6 [b0,b0,b1,b2,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1645 : P := certify 21557 15 2 [b0,b0,b6,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1646 : P := certify 71119 17 3 [b0,b1,b1,b1,b1,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1647 : P := certify 87211 17 13 [b0,b1,b1,b1,b2,b6,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1648 : P := certify 135433 18 5 [b0,b0,b0,b1,b1,b1,b1,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1649 : P := certify 27409 15 13 [b0,b0,b0,b0,b1,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1650 : P := certify 602999 20 11 [b0,b4,b1649] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1651 : P := certify 97685839 27 6 [b0,b1,b1,b1,b1,b1650] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1652 : P := certify 3229 12 6 [b0,b0,b1,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1653 : P := certify 272010961 29 11 [b0,b0,b0,b0,b1,b1,b1,b1,b2,b5,b1652] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1654 : P := certify 1487 11 5 [b0,b1545] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1655 : P := certify 2887 12 5 [b0,b1,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1656 : P := certify 5209 13 17 [b0,b0,b0,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1657 : P := certify 9181 14 2 [b0,b0,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1658 : P := certify 10141 14 2 [b0,b0,b1,b2,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1659 : P := certify 91463 17 5 [b0,b3,b13,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1660 : P := certify 1367 11 5 [b0,b500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1661 : P := certify 82021 17 22 [b0,b0,b1,b2,b1660] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1662 : P := certify 95393 17 3 [b0,b0,b0,b0,b0,b4,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1663 : P := certify 608459012088799 50 3 [b0,b1,b5,b703,b1661,b1662] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1664 : P := certify 10513 14 7 [b0,b0,b0,b0,b1,b1,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1665 : P := certify 252313 18 5 [b0,b0,b0,b1,b1664] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1666 : P := certify 23761 15 7 [b0,b0,b0,b0,b1,b1,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1667 : P := certify 2281057 22 5 [b0,b0,b0,b0,b0,b1,b1666] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1668 : P := certify 77555939 27 2 [b0,b6,b1667] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1669 : P := certify 2087 12 5 [b0,b3,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1670 : P := certify 85880051 27 2 [b0,b2,b2,b522,b1669] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1671 : P := certify 231017337191 38 7 [b0,b2,b299,b1670] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1672 : P := certify 163537220852725398851434325720959 108 3 [b0,b1,b1,b1,b1,b3,b7,b8,b50,b1665,b1668,b1671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1673 : P := certify 240589 18 6 [b0,b0,b1,b1,b56,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1674 : P := certify 75269 17 2 [b0,b0,b10,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1675 : P := certify 3161299 22 2 [b0,b1,b3,b1674] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1676 : P := certify 6956471 23 11 [b0,b2,b7,b7,b56,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1677 : P := certify 13189469017 34 5 [b0,b0,b0,b1,b17,b1676] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1678 : P := certify 48541 16 2 [b0,b0,b1,b2,b1280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1679 : P := certify 68473 17 10 [b0,b0,b0,b1,b1,b1,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1680 : P := certify 620311069270591 50 15 [b0,b1,b2,b159,b1678,b1679] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1681 : P := certify 9686777657729549057 64 3 [b0,b0,b0,b0,b0,b0,b0,b0,b15,b1680] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1682 : P := certify 255526907582383435705366133939 98 2 [b0,b1677,b1681] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1683 : P := certify 2273 12 3 [b0,b0,b0,b0,b0,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1684 : P := certify 4547 13 2 [b0,b1683] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1685 : P := certify 67057 17 5 [b0,b0,b0,b0,b1,b4,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1686 : P := certify 1207027 21 2 [b0,b1,b1,b1685] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1687 : P := certify 2703251 22 10 [b0,b2,b2,b2,b4,b736] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1688 : P := certify 197807 18 5 [b0,b3,b16,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1689 : P := certify 3560527 22 5 [b0,b1,b1,b1688] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1690 : P := certify 192499963465541 48 11 [b0,b0,b2,b1687,b1689] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1691 : P := certify 2549 12 2 [b0,b0,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1692 : P := certify 4327 13 3 [b0,b1,b3,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1693 : P := certify 36821 16 2 [b0,b0,b2,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1694 : P := certify 226871 18 13 [b0,b2,b3,b3,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1695 : P := certify 3643 12 2 [b0,b1,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1696 : P := certify 632133361 30 13 [b0,b0,b0,b0,b1,b1,b2,b315,b1695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1697 : P := certify 15749 14 2 [b0,b0,b10,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1698 : P := certify 3889 12 11 [b0,b0,b0,b0,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1699 : P := certify 1190701 21 11 [b0,b0,b1,b1,b1,b1,b1,b2,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1700 : P := certify 1601 11 3 [b0,b0,b0,b0,b0,b0,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1701 : P := certify 3203 12 2 [b0,b1700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1702 : P := certify 51631 16 15 [b0,b1,b2,b687] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1703 : P := certify 12557612956332313 54 10 [b0,b0,b0,b1,b1,b1,b1,b1,b4,b14,b93,b1701,b1702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1704 : P := certify 11119 14 3 [b0,b1,b6,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1705 : P := certify 595351 20 7 [b0,b1,b1,b1,b1,b1,b2,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1706 : P := certify 7418893 23 5 [b0,b0,b1,b5,b7,b1240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1707 : P := certify 1379914099 31 2 [b0,b1,b10,b1706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1708 : P := certify 1543 11 5 [b0,b1,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1709 : P := certify 4204230617 32 3 [b0,b0,b0,b67,b1280,b1708] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1710 : P := certify 75676151107 37 3 [b0,b1,b1,b1709] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1711 : P := certify 800502326409847 50 3 [b0,b1,b56,b12,b1710] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1712 : P := certify 75582488424179347083438319 86 6 [b0,b1,b1,b6,b93,b131,b1251,b1711] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1713 : P := certify 1453 11 2 [b0,b0,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1714 : P := certify 9497 14 3 [b0,b0,b0,b1022] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1715 : P := certify 74419 17 2 [b0,b1,b17,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1716 : P := certify 1901 11 2 [b0,b0,b2,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1717 : P := certify 3803 12 2 [b0,b1716] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1718 : P := certify 7607 13 5 [b0,b1717] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1719 : P := certify 2206031 22 7 [b0,b2,b9,b1718] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1720 : P := certify 388261457 29 3 [b0,b0,b0,b0,b4,b1719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1721 : P := certify 4889 13 3 [b0,b0,b0,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1722 : P := certify 4339 13 10 [b0,b1,b1,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1723 : P := certify 2256281 22 3 [b0,b0,b0,b2,b5,b1722] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1724 : P := certify 2433363106918547 52 2 [b0,b4,b11,b87,b1721,b1723] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1725 : P := certify 7001 13 3 [b0,b0,b0,b2,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1726 : P := certify 707983 20 3 [b0,b1,b4,b6,b308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1727 : P := certify 74887 17 3 [b0,b1,b3,b313] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1728 : P := certify 1347967 21 6 [b0,b1,b1,b1727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1729 : P := certify 113229229 27 10 [b0,b0,b1,b3,b1728] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1730 : P := certify 27641801923 35 2 [b0,b1,b3,b485,b161,b538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1731 : P := certify 110567207693 37 2 [b0,b0,b1730] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1732 : P := certify 221134415387 38 2 [b0,b1731] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1733 : P := certify 403241 19 7 [b0,b0,b0,b2,b6,b218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1734 : P := certify 806483 20 2 [b0,b1733] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1735 : P := certify 28681761413 35 2 [b0,b0,b6,b38,b1734] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1736 : P := certify 6689 13 3 [b0,b0,b0,b0,b0,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1737 : P := certify 8969 14 3 [b0,b0,b0,b7,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1738 : P := certify 1197187 21 2 [b0,b1,b15,b720] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1739 : P := certify 25576703069 35 2 [b0,b0,b3,b3,b22,b1738] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1740 : P := certify 2992157106676109246551 72 6 [b0,b1,b2,b2,b5,b1736,b1737,b1739] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1741 : P := certify 771976533522436185610159 80 6 [b0,b1,b12,b1740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1742 : P := certify 9263718402269234227321909 83 2 [b0,b0,b1,b1741] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1743 : P := certify 1032670816743843860998850056278950666491537 140 5 [b0,b0,b0,b0,b1,b4,b6,b367,b1735,b1742] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1744 : P := certify 9967 14 3 [b0,b1,b4,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1745 : P := certify 5531 13 10 [b0,b2,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1746 : P := certify 44249 16 3 [b0,b0,b0,b1745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1747 : P := certify 5066777 23 3 [b0,b0,b0,b4,b5,b12,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1748 : P := certify 48779 16 2 [b0,b9,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1749 : P := certify 3849245618819 42 2 [b0,b8,b161,b1691,b1748] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1750 : P := certify 43997 16 2 [b0,b0,b6,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1751 : P := certify 31327 15 6 [b0,b1,b8,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1752 : P := certify 191744627 28 2 [b0,b19,b278,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1753 : P := certify 684773368023307 50 2 [b0,b1,b7,b1751,b1752] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1754 : P := certify 497145465184920883 59 2 [b0,b1,b4,b4,b1753] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1755 : P := certify 7393043252728445862200639 83 7 [b0,b5,b5,b1750,b1754] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1756 : P := certify 4790692027768032918706014073 92 10 [b0,b0,b0,b1,b1,b1,b1,b1755] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1757 : P := certify 19162768111072131674824056293 94 2 [b0,b0,b1756] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1758 : P := certify 9719 14 17 [b0,b12,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1759 : P := certify 101653 17 5 [b0,b0,b1,b12,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1760 : P := certify 500177 19 3 [b0,b0,b0,b0,b12,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1761 : P := certify 42223 16 5 [b0,b1,b10,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1762 : P := certify 422231 19 37 [b0,b2,b1761] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1763 : P := certify 844463 20 5 [b0,b1762] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1764 : P := certify 2713 12 5 [b0,b0,b0,b1,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1765 : P := certify 2099863 22 3 [b0,b1,b1,b12,b1764] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1766 : P := certify 36929 16 3 [b0,b0,b0,b0,b0,b0,b192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1767 : P := certify 24668573 25 2 [b0,b0,b94,b1766] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1768 : P := certify 49337147 26 2 [b0,b1767] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1769 : P := certify 1468729 21 13 [b0,b0,b0,b1,b1,b1134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1770 : P := certify 5874917 23 2 [b0,b0,b1769] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1771 : P := certify 9164870521 34 17 [b0,b0,b0,b1,b2,b5,b1770] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1772 : P := certify 1759217765581 41 6 [b0,b0,b1,b1,b1,b2,b4,b10,b56,b12,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1773 : P := certify 2932031007403 42 3 [b0,b1,b3,b3,b12,b24,b726,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1774 : P := certify 2539 12 2 [b0,b1,b1,b1,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1775 : P := certify 228511 18 3 [b0,b1,b1,b2,b1774] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1776 : P := certify 87681719 27 11 [b0,b86,b124,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1777 : P := certify 3807886897042230451 62 2 [b0,b1,b2,b2,b3,b41,b1775,b1776] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1778 : P := certify 11909 14 2 [b0,b0,b5,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1779 : P := certify 215573 18 2 [b0,b0,b3,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1780 : P := certify 8810891 24 6 [b0,b2,b4,b89,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1781 : P := certify 70487129 27 3 [b0,b0,b0,b1780] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1782 : P := certify 2991673 22 7 [b0,b0,b0,b1,b1,b11,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1783 : P := certify 8831418697 34 15 [b0,b0,b0,b1,b1,b56,b1782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1784 : P := certify 13564461457 34 10 [b0,b0,b0,b0,b1,b1,b3,b3,b5,b7,b12,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1785 : P := certify 7507 13 2 [b0,b1,b1,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1786 : P := certify 30029 15 2 [b0,b0,b1785] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1787 : P := certify 3963829 22 2 [b0,b0,b1,b4,b1786] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1788 : P := certify 15855317 24 2 [b0,b0,b1787] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1789 : P := certify 41390074967850331 56 7 [b0,b1,b2,b6,b93,b315,b365,b1788] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1790 : P := certify 2927 12 5 [b0,b3,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1791 : P := certify 252283 18 3 [b0,b1,b7,b1366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1792 : P := certify 335653 19 2 [b0,b0,b1,b18,b726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1793 : P := certify 446041 19 11 [b0,b0,b0,b1,b1,b1,b2,b3,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1794 : P := certify 2317127 22 5 [b0,b3,b7,b10,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1795 : P := certify 15581 14 2 [b0,b0,b2,b7,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1796 : P := certify 744451 20 3 [b0,b1,b2,b2,b3,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1797 : P := certify 23198582063 35 5 [b0,b1795,b1796] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1798 : P := certify 3863 12 5 [b0,b785] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1799 : P := certify 145861 18 2 [b0,b0,b1,b2,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1800 : P := certify 72931 17 10 [b0,b1,b2,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1801 : P := certify 221101 18 22 [b0,b0,b1,b2,b2,b4,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1802 : P := certify 3307 12 2 [b0,b1,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1803 : P := certify 5774023 23 5 [b0,b1,b1,b20,b1802] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1804 : P := certify 441019876741 39 2 [b0,b0,b1,b2,b7,b93,b1803] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1805 : P := certify 4432676798593 43 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b3,b3,b12,b726,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1806 : P := certify 2132771 22 2 [b0,b2,b87,b1482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1807 : P := certify 475384700124973 49 2 [b0,b0,b1,b1,b4,b10,b93,b87,b1806] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1808 : P := certify 70687 17 5 [b0,b1,b1,b1,b3,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1809 : P := certify 17191 15 3 [b0,b1,b1,b2,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1810 : P := certify 3393713 22 3 [b0,b0,b0,b0,b3,b28,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1811 : P := certify 6417545220131 43 2 [b0,b2,b4,b1809,b1810] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1812 : P := certify 2741672362528725535068727 82 3 [b0,b1,b3,b3,b15,b726,b1808,b1811] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1813 : P := certify 929 10 3 [b0,b0,b0,b0,b0,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1814 : P := certify 15277 14 6 [b0,b0,b1,b7,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1815 : P := certify 18233 15 3 [b0,b0,b0,b12,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1816 : P := certify 25357 15 2 [b0,b0,b1,b570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1817 : P := certify 101429 17 2 [b0,b0,b1816] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1818 : P := certify 246611 18 2 [b0,b2,b3,b5,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1819 : P := certify 894161 20 3 [b0,b0,b0,b0,b2,b1317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1820 : P := certify 2473 12 5 [b0,b0,b0,b1,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1821 : P := certify 39569 16 3 [b0,b0,b0,b0,b1820] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1822 : P := certify 1741037 21 2 [b0,b0,b4,b1821] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1823 : P := certify 2343435803 32 2 [b0,b161,b1822] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1824 : P := certify 10433 14 3 [b0,b0,b0,b0,b0,b0,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1825 : P := certify 125197 17 2 [b0,b0,b1,b1824] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1826 : P := certify 751183 20 5 [b0,b1,b1825] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1827 : P := certify 6296415907 33 3 [b0,b1,b4,b24,b1826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1828 : P := certify 100742654513 37 3 [b0,b0,b0,b0,b1827] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1829 : P := certify 201485309027 38 2 [b0,b1828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1830 : P := certify 7757809 23 13 [b0,b0,b0,b0,b1,b8,b1380] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1831 : P := certify 10566135859 34 3 [b0,b1,b237,b1830] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1832 : P := certify 969950139584483 50 2 [b0,b3,b17,b18,b1831] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1833 : P := certify 380220454717117337 59 3 [b0,b0,b0,b3,b3,b1832] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1834 : P := certify 7639 13 7 [b0,b1,b7,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1835 : P := certify 20551 15 3 [b0,b1,b2,b2,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1836 : P := certify 149027 18 2 [b0,b299,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1837 : P := certify 671087 20 5 [b0,b5,b14,b489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1838 : P := certify 2212471 22 6 [b0,b1,b1,b2,b5,b10,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1839 : P := certify 407865361 29 11 [b0,b0,b0,b0,b1,b2,b3,b6,b474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1840 : P := certify 5011 13 2 [b0,b1,b2,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1841 : P := certify 39883 16 3 [b0,b1,b6,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1842 : P := certify 12206750513 34 5 [b0,b0,b0,b0,b4,b11,b13,b1841] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1843 : P := certify 856352375489003 50 2 [b0,b3,b1840,b1842] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1844 : P := certify 63370075786186223 56 5 [b0,b11,b1843] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1845 : P := certify 12583 14 5 [b0,b1,b1,b1,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1846 : P := certify 99347 17 2 [b0,b5,b1327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1847 : P := certify 4903 13 3 [b0,b1,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1848 : P := certify 20533 15 2 [b0,b0,b1,b9,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1849 : P := certify 1208079589 31 7 [b0,b0,b1,b1847,b1848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1850 : P := certify 21143 15 10 [b0,b4,b10,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1851 : P := certify 329177 19 3 [b0,b0,b0,b8,b373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1852 : P := certify 281549 19 2 [b0,b0,b47,b1360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1853 : P := certify 563099 20 2 [b0,b1852] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1854 : P := certify 1987 11 2 [b0,b1,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1855 : P := certify 11923 14 5 [b0,b1,b1854] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1856 : P := certify 9545601493 34 5 [b0,b0,b1,b1,b1,b1,b3,b242,b1855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1857 : P := certify 3999088279399464409 62 17 [b0,b0,b0,b1,b10,b1853,b1856] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1858 : P := certify 3917 12 2 [b0,b0,b4,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1859 : P := certify 38220251 26 2 [b0,b2,b2,b2,b6,b6,b8,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1860 : P := certify 26677735199 35 11 [b0,b336,b1859] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1861 : P := certify 4219 13 2 [b0,b1,b7,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1862 : P := certify 7370903 23 7 [b0,b3,b4,b8,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1863 : P := certify 4291501886467 42 2 [b0,b1,b8,b1861,b1862] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1864 : P := certify 1587855697992791 51 13 [b0,b2,b11,b1863] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1865 : P := certify 1049 11 3 [b0,b0,b0,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1866 : P := certify 7393 13 5 [b0,b0,b0,b0,b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1867 : P := certify 29573 15 2 [b0,b0,b1866] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1868 : P := certify 887191 20 3 [b0,b1,b2,b1867] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1869 : P := certify 5323147 23 2 [b0,b1,b1868] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1870 : P := certify 21292589 25 2 [b0,b0,b1869] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1871 : P := certify 57391363 26 5 [b0,b1,b1,b1,b3,b7,b15,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1872 : P := certify 7248808599285760001152755641 93 6 [b0,b0,b0,b2,b6,b11,b365,b671,b1865,b1870,b1871] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1873 : P := certify 3947 12 2 [b0,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1874 : P := certify 7459 13 2 [b0,b1,b4,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1875 : P := certify 218461 18 6 [b0,b0,b1,b2,b4,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1876 : P := certify 3705241 22 19 [b0,b0,b0,b1,b2,b3,b4,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1877 : P := certify 22053551361011 45 2 [b0,b2,b5,b56,b128,b555,b290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1878 : P := certify 21750059 25 2 [b0,b4,b9,b50,b375] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1879 : P := certify 391501063 29 3 [b0,b1,b1,b1878] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1880 : P := certify 2179643 22 2 [b0,b7,b56,b719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1881 : P := certify 76470595013 37 3 [b0,b0,b3,b3,b86,b1880] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1882 : P := certify 59876638471663997639 66 13 [b0,b1879,b1881] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1883 : P := certify 1437039323319935943337 71 5 [b0,b0,b0,b1,b1882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1884 : P := certify 5749 13 2 [b0,b0,b1,b139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1885 : P := certify 19609 15 13 [b0,b0,b0,b1,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1886 : P := certify 213029 18 2 [b0,b0,b7,b376] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1887 : P := certify 1852621 21 17 [b0,b0,b1,b2,b3,b4,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1888 : P := certify 148665541 28 7 [b0,b0,b1,b2,b15,b176,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1889 : P := certify 11003 14 2 [b0,b791] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1890 : P := certify 20899 15 2 [b0,b1,b1,b1,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1891 : P := certify 83597 17 2 [b0,b0,b1890] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1892 : P := certify 5518906747 33 2 [b0,b1,b1889,b1891] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1893 : P := certify 2957 12 2 [b0,b0,b1012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1894 : P := certify 41399 16 7 [b0,b3,b1893] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1895 : P := certify 82799 17 13 [b0,b1894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1896 : P := certify 155907370639 38 3 [b0,b1,b1,b50,b1007,b1895] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1897 : P := certify 2377 12 5 [b0,b0,b0,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1898 : P := certify 29881 15 7 [b0,b0,b0,b1,b1,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1899 : P := certify 54133 16 5 [b0,b0,b1,b5,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1900 : P := certify 2563199 22 7 [b0,b4,b32,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1901 : P := certify 2583253 22 2 [b0,b0,b1,b1,b1,b1,b3,b6,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1902 : P := certify 27067 15 2 [b0,b1,b5,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1903 : P := certify 62020897 26 15 [b0,b0,b0,b0,b0,b1,b3,b6,b15,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1904 : P := certify 2663 12 5 [b0,b4,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1905 : P := certify 91127 17 5 [b0,b3,b8,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1906 : P := certify 2369303 22 5 [b0,b5,b1905] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1907 : P := certify 18584774046020617 55 13 [b0,b0,b0,b1,b3,b19,b252,b1904,b1906] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1908 : P := certify 8707 14 5 [b0,b1,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1909 : P := certify 2931542417 32 3 [b0,b0,b0,b0,b4,b208,b1908] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1910 : P := certify 618970019642690137449562111 89 3 [b0,b1,b2,b6,b8,b19,b242,b275,b500,b570,b1909] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1911 : P := certify 6577 13 5 [b0,b0,b0,b0,b1,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1912 : P := certify 12611 14 2 [b0,b2,b5,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1913 : P := certify 10451851 24 2 [b0,b1,b2,b2,b47,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1914 : P := certify 157649 18 3 [b0,b0,b0,b0,b47,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1915 : P := certify 174877 18 5 [b0,b0,b1,b5,b7,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1916 : P := certify 5521693 23 5 [b0,b0,b1,b4,b47,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1917 : P := certify 29491321 25 17 [b0,b0,b0,b1,b2,b14,b1570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1918 : P := certify 104399276341 37 6 [b0,b0,b1,b2,b47,b1917] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1919 : P := certify 4969 13 11 [b0,b0,b0,b1,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1920 : P := certify 7949 13 2 [b0,b0,b1854] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1921 : P := certify 2760847 22 5 [b0,b1,b4,b47,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1922 : P := certify 52999 16 3 [b0,b1,b4,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1923 : P := certify 2391314881 32 13 [b0,b0,b0,b0,b0,b0,b1,b2,b13,b1922] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1924 : P := certify 72296287361 37 3 [b0,b0,b0,b0,b0,b0,b0,b2,b4,b13,b176,b784] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1925 : P := certify 2423 12 5 [b0,b3,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1926 : P := certify 586367 20 5 [b0,b4,b4,b1925] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1927 : P := certify 22184593 25 5 [b0,b0,b0,b0,b1,b6,b10,b110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1928 : P := certify 65101 16 2 [b0,b0,b1,b2,b2,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1929 : P := certify 41131 16 10 [b0,b1,b1,b2,b228] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1930 : P := certify 740359 20 3 [b0,b1,b1,b1929] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1931 : P := certify 2961437 22 2 [b0,b0,b1930] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1932 : P := certify 478923200546706907 59 2 [b0,b1,b8,b13,b127,b1928,b1931] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1933 : P := certify 73202300395158005845473537146974751 116 11 [b0,b2,b2,b2,b13,b1926,b1927,b1932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1934 : P := certify 21569 15 3 [b0,b0,b0,b0,b0,b0,b726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1935 : P := certify 172553 18 3 [b0,b0,b0,b1934] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1936 : P := certify 368551 19 7 [b0,b1,b1,b1,b1,b2,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1937 : P := certify 121453 17 6 [b0,b0,b1,b9,b336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1938 : P := certify 1457437 21 2 [b0,b0,b1,b1937] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1939 : P := certify 1879 11 6 [b0,b1,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1940 : P := certify 11611351 24 3 [b0,b1,b1,b1,b1,b2,b2,b13,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1941 : P := certify 2067927945435679 51 3 [b0,b1,b1939,b266,b1940] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1942 : P := certify 18083248206071638168339 74 2 [b0,b1,b1938,b1941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1943 : P := certify 1237 11 2 [b0,b0,b1,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1944 : P := certify 4793 13 3 [b0,b0,b0,b321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1945 : P := certify 28759 15 3 [b0,b1,b1944] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1946 : P := certify 23041 15 11 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1947 : P := certify 757763641 30 11 [b0,b0,b0,b1,b1,b1,b2,b56,b22,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1948 : P := certify 209515584627373 48 5 [b0,b0,b1,b1946,b1947] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1949 : P := certify 1397468949464577911 61 11 [b0,b2,b8,b9,b1948] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1950 : P := certify 15227 14 2 [b0,b8,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1951 : P := certify 2298041 22 13 [b0,b0,b0,b2,b50,b1482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1952 : P := certify 13619 14 2 [b0,b4,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1953 : P := certify 1389139 21 2 [b0,b1,b6,b1952] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1954 : P := certify 8651557693 34 2 [b0,b0,b1,b1,b89,b1953] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1955 : P := certify 294152961563 39 2 [b0,b6,b1954] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1956 : P := certify 13367 14 5 [b0,b56,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1957 : P := certify 105465631 27 3 [b0,b1,b2,b32,b1956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1958 : P := certify 9361973132609 44 3 [b0,b0,b0,b0,b0,b0,b7,b50,b1957] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1959 : P := certify 12377 14 6 [b0,b0,b0,b3,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1960 : P := certify 2647 12 3 [b0,b1,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1961 : P := certify 408485041 29 14 [b0,b0,b0,b0,b1,b2,b130,b1960] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1962 : P := certify 1795918038741070627 61 3 [b0,b1,b50,b635,b1959,b1961] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1963 : P := certify 3691 12 2 [b0,b1,b1,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1964 : P := certify 127669 17 2 [b0,b0,b1,b1548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1965 : P := certify 212057 18 3 [b0,b0,b0,b5,b646] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1966 : P := certify 228479 18 11 [b0,b16,b1233] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1967 : P := certify 274201 19 19 [b0,b0,b0,b1,b2,b2,b228] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1968 : P := certify 389621 19 10 [b0,b0,b2,b3,b4,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1969 : P := certify 4273 13 5 [b0,b0,b0,b0,b1,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1970 : P := certify 17093 15 2 [b0,b0,b1969] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1971 : P := certify 48544121 26 3 [b0,b0,b0,b2,b16,b1970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1972 : P := certify 56409643 26 3 [b0,b1,b1,b1,b16,b1538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1973 : P := certify 212885833 28 11 [b0,b0,b0,b1,b6,b16,b1179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1974 : P := certify 7937 13 3 [b0,b0,b0,b0,b0,b0,b0,b0,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1975 : P := certify 2919196853 32 3 [b0,b0,b4,b5,b130,b1974] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1976 : P := certify 38381927 26 5 [b0,b4,b4,b122,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1977 : P := certify 307055417 29 3 [b0,b0,b0,b1976] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1978 : P := certify 13952598148481 44 3 [b0,b0,b0,b0,b0,b0,b0,b2,b16,b1977] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1979 : P := certify 20846431 25 3 [b0,b1,b1,b1,b2,b4,b320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1980 : P := certify 194247044059 38 10 [b0,b1,b1568,b1979] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1981 : P := certify 448979509685267657 59 3 [b0,b0,b0,b47,b47,b18,b1980] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1982 : P := certify 1459 11 3 [b0,b1,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1983 : P := certify 17509 15 2 [b0,b0,b1,b1982] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1984 : P := certify 21149 15 3 [b0,b0,b6,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1985 : P := certify 8117 13 2 [b0,b0,b936] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1986 : P := certify 64937 16 3 [b0,b0,b0,b1985] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1987 : P := certify 6947 13 2 [b0,b8,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1988 : P := certify 14102411 24 2 [b0,b2,b3,b9,b1987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1989 : P := certify 131759 18 11 [b0,b4,b14,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1990 : P := certify 263519 19 7 [b0,b1989] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1991 : P := certify 18973369 25 11 [b0,b0,b0,b1,b1,b1990] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1992 : P := certify 41893 16 2 [b0,b0,b1,b387] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1993 : P := certify 1675721 21 3 [b0,b0,b0,b2,b1992] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1994 : P := certify 2620619 22 2 [b0,b3,b3,b4,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1995 : P := certify 5241239 23 11 [b0,b1994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1996 : P := certify 1247165304681299 51 2 [b0,b16,b1993,b1995] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1997 : P := certify 24943306093625981 55 2 [b0,b0,b2,b1996] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1998 : P := certify 145949 18 2 [b0,b0,b4,b10,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1999 : P := certify 229153 18 15 [b0,b0,b0,b0,b0,b1,b3,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2000 : P := certify 119782433 27 3 [b0,b0,b0,b0,b0,b3,b4,b89,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2001 : P := certify 1667 11 2 [b0,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2002 : P := certify 130027 17 2 [b0,b1,b5,b2001] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2003 : P := certify 3860241577 32 5 [b0,b0,b0,b1,b1943,b2002] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2004 : P := certify 15440966309 34 2 [b0,b0,b2003] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2005 : P := certify 43872038849 36 3 [b0,b0,b0,b0,b0,b0,b4,b56,b33,b282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2006 : P := certify 114577 17 15 [b0,b0,b0,b0,b1,b3,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2007 : P := certify 189799 18 3 [b0,b1,b3,b828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2008 : P := certify 43399 16 13 [b0,b1,b1,b316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2009 : P := certify 1071379 21 2 [b0,b1,b1,b3,b4,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2010 : P := certify 553873 20 7 [b0,b0,b0,b0,b1,b4,b1865] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2011 : P := certify 23262667 25 2 [b0,b1,b3,b2010] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2012 : P := certify 11467 14 5 [b0,b1,b1,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2013 : P := certify 329227890301 39 2 [b0,b0,b1,b1,b2,b2,b7,b8,b50,b2012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2014 : P := certify 1159540629640123 51 2 [b0,b1,b599,b2013] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2015 : P := certify 1489459109360039866456940197095433721664951999121 161 19 [b0,b0,b0,b0,b1,b2,b3,b56,b288,b86,b130,b577,b2008,b2009,b2011,b2014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2016 : P := certify 53129 16 3 [b0,b0,b0,b9,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2017 : P := certify 621078011 30 6 [b0,b2,b3,b94,b2016] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2018 : P := certify 1242156023 31 5 [b0,b2017] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2019 : P := certify 40721689 26 19 [b0,b0,b0,b1,b1,b3,b12,b1939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2020 : P := certify 524738055586441 49 13 [b0,b0,b0,b1,b2,b50,b536,b2019] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2021 : P := certify 3148428333518647 52 3 [b0,b1,b2020] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2022 : P := certify 9461 14 3 [b0,b0,b2,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2023 : P := certify 851491 20 2 [b0,b1,b1,b2,b2022] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2024 : P := certify 8514911 24 13 [b0,b2,b2023] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2025 : P := certify 7933 13 2 [b0,b0,b1,b351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2026 : P := certify 47599 16 3 [b0,b1,b2025] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2027 : P := certify 23894699 25 2 [b0,b306,b2026] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2028 : P := certify 8171987059 33 2 [b0,b1,b1,b7,b2027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2029 : P := certify 139167485001073499 57 2 [b0,b2024,b2028] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2030 : P := certify 4175024550032204971 62 7 [b0,b1,b2,b2029] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2031 : P := certify 55633 16 5 [b0,b0,b0,b0,b1,b7,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2032 : P := certify 122347 17 11 [b0,b1,b1,b3,b847] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2033 : P := certify 1980469 21 2 [b0,b0,b1,b1,b3,b9,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2034 : P := certify 17971 15 3 [b0,b1,b2,b321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2035 : P := certify 2875361 22 3 [b0,b0,b0,b0,b0,b2,b2034] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2036 : P := certify 17252167 25 3 [b0,b1,b2035] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2037 : P := certify 7481 13 6 [b0,b0,b0,b2,b4,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2038 : P := certify 50047891 26 3 [b0,b1,b2,b30,b2037] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2039 : P := certify 393553541689831 49 3 [b0,b1,b1,b2,b50,b536,b2019] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2040 : P := certify 2305843009213693951 61 37 [b0,b1,b1,b2,b2,b3,b4,b5,b10,b56,b15,b176,b34,b421] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2041 : P := certify 2207 12 5 [b0,b81] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2042 : P := certify 235099 18 2 [b0,b1,b1,b11,b242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2043 : P := certify 2898300473 32 3 [b0,b0,b0,b8,b93,b2042] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2044 : P := certify 67035835028187281 56 3 [b0,b0,b0,b0,b2,b25,b2041,b2043] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2045 : P := certify 231809917527471617699 68 2 [b0,b3,b5,b7,b2044] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2046 : P := certify 463619835054943235399 69 11 [b0,b2045] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2047 : P := certify 8345157030988978237183 73 3 [b0,b1,b1,b2046] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2048 : P := certify 37201708625305146303973352041 95 19 [b0,b0,b0,b1,b1,b2,b3,b9,b15,b2047] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2049 : P := certify 8623 14 3 [b0,b1,b1,b139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2050 : P := certify 27817 15 5 [b0,b0,b0,b1,b7,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2051 : P := certify 77489 17 3 [b0,b0,b0,b0,b9,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2052 : P := certify 16111 14 7 [b0,b1,b1,b2,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2053 : P := certify 96667 17 2 [b0,b1,b2052] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2054 : P := certify 99023 17 5 [b0,b3,b4,b130] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2055 : P := certify 198047 18 5 [b0,b2054] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2056 : P := certify 6197 13 2 [b0,b0,b372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2057 : P := certify 161123 18 2 [b0,b5,b2056] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2058 : P := certify 322247 19 5 [b0,b2057] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2059 : P := certify 4001 12 3 [b0,b0,b0,b0,b0,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2060 : P := certify 1032259 20 2 [b0,b1,b12,b2059] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2061 : P := certify 2156521 22 7 [b0,b0,b0,b1,b2,b2034] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2062 : P := certify 17881789 25 2 [b0,b0,b1,b50,b26,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2063 : P := certify 3929 12 3 [b0,b0,b0,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2064 : P := certify 172877 18 2 [b0,b0,b4,b2063] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2065 : P := certify 41657479183 36 5 [b0,b1,b1,b4,b371,b2064] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2066 : P := certify 8231 14 11 [b0,b2,b522] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2067 : P := certify 51613 16 2 [b0,b0,b1,b4,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2068 : P := certify 135607 18 3 [b0,b1,b20,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2069 : P := certify 622577 20 3 [b0,b0,b0,b0,b94,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2070 : P := certify 151937 18 3 [b0,b0,b0,b0,b0,b0,b0,b1022] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2071 : P := certify 153152497 28 5 [b0,b0,b0,b0,b1,b1,b3,b2070] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2072 : P := certify 1147621 21 6 [b0,b0,b1,b2,b10,b295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2073 : P := certify 445789 19 10 [b0,b0,b1,b1,b3,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2074 : P := certify 4133 13 2 [b0,b0,b928] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2075 : P := certify 340721180537 39 3 [b0,b0,b0,b4,b56,b50,b305,b2074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2076 : P := certify 18401 15 3 [b0,b0,b0,b0,b0,b2,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2077 : P := certify 772843 20 2 [b0,b1,b3,b2076] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2078 : P := certify 1362421 21 10 [b0,b0,b1,b1,b1,b1,b2,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2079 : P := certify 1886207025941644529 61 3 [b0,b0,b0,b0,b121,b42,b2077,b2078] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2080 : P := certify 22502449819483819230971 75 2 [b0,b2,b1360,b2079] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2081 : P := certify 1729586057112292441473210838016372059864829552367799 171 3 [b0,b1,b1,b4,b6,b25,b2072,b2073,b2075,b2080] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2082 : P := certify 116868129879077600270344856324766260085066532853492178431 187 11 [b0,b2,b9,b123,b2081] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2083 : P := certify 9433 14 5 [b0,b0,b0,b1,b1,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2084 : P := certify 49597 16 5 [b0,b0,b1,b2074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2085 : P := certify 6905231 23 11 [b0,b2,b6,b176,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2086 : P := certify 1953631144736723 51 5 [b0,b4,b9,b275,b143,b2085] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2087 : P := certify 15919 14 6 [b0,b1,b3,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2088 : P := certify 24631 15 3 [b0,b1,b2,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2089 : P := certify 20394469 25 11 [b0,b0,b1,b1,b8,b2088] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2090 : P := certify 9619 14 2 [b0,b1,b3,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2091 : P := certify 107963657 27 3 [b0,b0,b0,b8,b15,b2090] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2092 : P := certify 647781943 30 3 [b0,b1,b2091] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2093 : P := certify 5604609370837 43 6 [b0,b0,b1,b3,b121,b2092] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2094 : P := certify 10815642767013732721285462409 94 3 [b0,b0,b0,b1545,b2087,b2089,b2093] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2095 : P := certify 24799 15 6 [b0,b1,b2074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2096 : P := certify 36721 16 37 [b0,b0,b0,b0,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2097 : P := certify 97789 17 2 [b0,b0,b1,b9,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2098 : P := certify 22397 15 2 [b0,b0,b4,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2099 : P := certify 671911 20 3 [b0,b1,b2,b2098] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2100 : P := certify 242297857 28 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b15,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2101 : P := certify 1759 11 6 [b0,b1,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2102 : P := certify 740693 20 2 [b0,b0,b8,b18,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2103 : P := certify 85213 17 6 [b0,b0,b1,b1,b1,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2104 : P := certify 511279 19 13 [b0,b1,b2103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2105 : P := certify 21473719 25 3 [b0,b1,b3,b2104] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2106 : P := certify 3686727807494957756423 72 5 [b0,b56,b1053,b2101,b2102,b2105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2107 : P := certify 1657 11 11 [b0,b0,b0,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2108 : P := certify 1787 11 2 [b0,b7,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2109 : P := certify 30269 15 3 [b0,b0,b3,b8,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2110 : P := certify 344173 19 2 [b0,b0,b1,b8,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2111 : P := certify 5506769 23 3 [b0,b0,b0,b0,b2110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2112 : P := certify 11013539 24 2 [b0,b2111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2113 : P := certify 35977 16 10 [b0,b0,b0,b1,b199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2114 : P := certify 143909 18 2 [b0,b0,b2113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2115 : P := certify 130069 17 2 [b0,b0,b1,b1,b424] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2116 : P := certify 143977 18 5 [b0,b0,b0,b1,b3,b1636] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2117 : P := certify 4319311 23 3 [b0,b1,b2,b2116] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2118 : P := certify 161698588048024463 58 5 [b0,b2114,b2115,b2117] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2119 : P := certify 153613658645623239851 68 2 [b0,b2,b2,b7,b2118] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2120 : P := certify 291280009243618888211558641 88 17 [b0,b0,b0,b0,b1,b2,b8,b19,b242,b275,b500,b570,b1909] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2121 : P := certify 730399 20 6 [b0,b1,b7,b12,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2122 : P := certify 16943 15 5 [b0,b12,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2123 : P := certify 1016581 20 2 [b0,b0,b1,b2,b2122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2124 : P := certify 97591777 27 7 [b0,b0,b0,b0,b0,b1,b2123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2125 : P := certify 38791 16 6 [b0,b1,b1,b2,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2126 : P := certify 387911 19 17 [b0,b2,b2125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2127 : P := certify 775823 20 5 [b0,b2126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2128 : P := certify 246848258849 38 3 [b0,b0,b0,b0,b0,b15,b288,b2127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2129 : P := certify 729713 20 3 [b0,b0,b0,b0,b47,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2130 : P := certify 193859 18 2 [b0,b3,b15,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2131 : P := certify 2512412641 32 13 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b2,b2130] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2132 : P := certify 135667172247150443 57 2 [b0,b11,b2129,b2131] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2133 : P := certify 1747 11 2 [b0,b1,b1,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2134 : P := certify 27953 15 3 [b0,b0,b0,b0,b2133] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2135 : P := certify 2598660833 32 3 [b0,b0,b0,b0,b0,b13,b671,b49] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2136 : P := certify 9520972806333758431 64 15 [b0,b1,b2,b6,b124,b2134,b2135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2137 : P := certify 6367 13 3 [b0,b1,b418] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2138 : P := certify 114281 17 6 [b0,b0,b0,b2,b234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2139 : P := certify 10285291 24 2 [b0,b1,b1,b2,b2138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2140 : P := certify 204710635813423 48 3 [b0,b1,b485,b2137,b2139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2141 : P := certify 26831423036065352611 65 3 [b0,b1,b2,b6,b124,b2140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2142 : P := certify 339307 19 3 [b0,b1,b4,b14,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2143 : P := certify 14929 14 7 [b0,b0,b0,b0,b1,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2144 : P := certify 1074889 21 11 [b0,b0,b0,b1,b1,b2143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2145 : P := certify 107603 17 2 [b0,b4,b93,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2146 : P := certify 1506443 21 5 [b0,b3,b2145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2147 : P := certify 48795889 26 17 [b0,b0,b0,b0,b1,b2123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2148 : P := certify 26185717 25 2 [b0,b0,b1,b1,b56,b23,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2149 : P := certify 161461131023 38 5 [b0,b137,b2148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2150 : P := certify 6379 13 2 [b0,b1,b642] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2151 : P := certify 3045173 22 3 [b0,b0,b5,b28,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2152 : P := certify 11305597687262537 54 3 [b0,b0,b0,b3,b7,b39,b2150,b2151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2153 : P := certify 2287 12 19 [b0,b1,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2154 : P := certify 2671 12 7 [b0,b1,b2,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2155 : P := certify 34123 16 2 [b0,b1,b4,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2156 : P := certify 84827 17 2 [b0,b3,b50,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2157 : P := certify 154877 18 2 [b0,b0,b10,b568] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2158 : P := certify 12157 14 2 [b0,b0,b1,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2159 : P := certify 1507469 21 2 [b0,b0,b10,b2158] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2160 : P := certify 1006989293 30 2 [b0,b0,b94,b2159] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2161 : P := certify 92643014957 37 2 [b0,b0,b8,b2160] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2162 : P := certify 7069 13 2 [b0,b0,b1,b7,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2163 : P := certify 2531 12 2 [b0,b2,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2164 : P := certify 420778751 29 7 [b0,b2,b2,b2,b2,b3,b7,b2163] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2165 : P := certify 13127 14 5 [b0,b496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2166 : P := certify 1187730961 31 22 [b0,b0,b0,b0,b1,b2,b5,b9,b2165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2167 : P := certify 2216897 22 3 [b0,b0,b0,b0,b0,b0,b4,b13,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2168 : P := certify 17735177 25 3 [b0,b0,b0,b2167] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2169 : P := certify 30327152671 35 3 [b0,b1,b1,b2,b7,b2168] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2170 : P := certify 1153 11 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2171 : P := certify 59957 16 2 [b0,b0,b5,b2170] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2172 : P := certify 414991 19 6 [b0,b1,b1,b1,b2,b9,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2173 : P := certify 2489947 22 3 [b0,b1,b2172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2174 : P := certify 88114244437 37 2 [b0,b0,b1,b1,b736,b2173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2175 : P := certify 3011347479614249131 62 11 [b0,b1,b2,b7,b2171,b2174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2176 : P := certify 62497 16 10 [b0,b0,b0,b0,b0,b1,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2177 : P := certify 547889 20 3 [b0,b0,b0,b0,b4,b4,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2178 : P := certify 778397 20 2 [b0,b0,b6,b1572] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2179 : P := certify 4583 13 5 [b0,b9,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2180 : P := certify 1741541 21 2 [b0,b0,b2,b7,b2179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2181 : P := certify 123401 17 3 [b0,b0,b0,b2,b2,b295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2182 : P := certify 246803 18 2 [b0,b2181] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2183 : P := certify 947723521 30 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b2182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2184 : P := certify 138166159777 38 5 [b0,b0,b0,b0,b0,b1,b10,b56,b288,b1987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2185 : P := certify 4007 12 5 [b0,b314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2186 : P := certify 32057 15 3 [b0,b0,b0,b2185] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2187 : P := certify 8847733 24 5 [b0,b0,b1,b8,b2186] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2188 : P := certify 97609007 27 5 [b0,b4,b4,b359,b1633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2189 : P := certify 6268703933840364033151 73 15 [b0,b1,b2,b2,b3,b10,b30,b2187,b2188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2190 : P := certify 940019 20 2 [b0,b19,b469] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2191 : P := certify 64666743987343 46 3 [b0,b1,b3,b305,b141,b2190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2192 : P := certify 378428804431424484082633 79 13 [b0,b0,b0,b1,b1,b3,b10,b11,b14,b126,b2191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2193 : P := certify 2609 12 3 [b0,b0,b0,b0,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2194 : P := certify 3769 12 7 [b0,b0,b0,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2195 : P := certify 26387 15 2 [b0,b17,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2196 : P := certify 31249 15 23 [b0,b0,b0,b0,b1,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2197 : P := certify 129733 17 2 [b0,b0,b1,b7,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2198 : P := certify 518587 19 2 [b0,b1,b7,b919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2199 : P := certify 2074349 21 2 [b0,b0,b2198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2200 : P := certify 1511 11 11 [b0,b2,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2201 : P := certify 6491257 23 7 [b0,b0,b0,b1,b86,b2200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2202 : P := certify 69083079889 37 7 [b0,b0,b0,b0,b1,b10,b56,b288,b1987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2203 : P := certify 6764393 23 3 [b0,b0,b0,b8,b20,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2204 : P := certify 3085469636663 42 5 [b0,b3,b10,b879,b2203] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2205 : P := certify 8719 14 3 [b0,b1,b1713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2206 : P := certify 680083 20 3 [b0,b1,b5,b2205] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2207 : P := certify 681443167 30 3 [b0,b1,b94,b2206] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2208 : P := certify 179900996089 38 7 [b0,b0,b0,b1,b4,b2207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2209 : P := certify 3145389015620077 52 2 [b0,b0,b1,b10,b13,b2208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2210 : P := certify 5347 13 3 [b0,b1,b1,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2211 : P := certify 5897 13 3 [b0,b0,b0,b4,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2212 : P := certify 13829 14 2 [b0,b0,b378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2213 : P := certify 2843 12 2 [b0,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2214 : P := certify 153523 18 3 [b0,b1,b1,b1,b2213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2215 : P := certify 3529 12 17 [b0,b0,b0,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2216 : P := certify 6218099 23 2 [b0,b662,b2215] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2217 : P := certify 1572694507810039 51 3 [b0,b1,b10,b13,b2208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2218 : P := certify 2741 12 2 [b0,b0,b2,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2219 : P := certify 5483 13 2 [b0,b2218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2220 : P := certify 530713 20 5 [b0,b0,b0,b1,b1,b1,b1,b1,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2221 : P := certify 742193 20 3 [b0,b0,b0,b0,b4,b1166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2222 : P := certify 1484387 21 2 [b0,b2221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2223 : P := certify 83125673 27 5 [b0,b0,b0,b3,b2222] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2224 : P := certify 282429005041 39 23 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b1,b2,b3,b5,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2225 : P := certify 86269 17 6 [b0,b0,b1,b3,b5,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2226 : P := certify 4127 13 5 [b0,b1641] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2227 : P := certify 1560007 21 6 [b0,b1,b1,b1,b3,b2226] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2228 : P := certify 1636909 21 14 [b0,b0,b1,b3,b5,b199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2229 : P := certify 384841 19 11 [b0,b0,b0,b1,b1,b2,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2230 : P := certify 4618093 23 2 [b0,b0,b1,b2229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2231 : P := certify 3449 12 3 [b0,b0,b0,b366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2232 : P := certify 47111 16 7 [b0,b2,b3,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2233 : P := certify 376889 19 3 [b0,b0,b0,b2232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2234 : P := certify 1346341 21 2 [b0,b0,b1,b2,b7,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2235 : P := certify 751258279 30 7 [b0,b1,b1,b10,b2234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2236 : P := certify 90150993481 37 7 [b0,b0,b0,b1,b2,b2235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2237 : P := certify 207617485544258392970753527 88 5 [b0,b1,b1,b1,b3,b12,b22,b2231,b2233,b2236] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2238 : P := certify 8627 14 2 [b0,b7,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2239 : P := certify 100393 17 5 [b0,b0,b0,b1,b13,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2240 : P := certify 41851 16 15 [b0,b1,b1,b1,b2,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2241 : P := certify 418511 19 7 [b0,b2,b2240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2242 : P := certify 24014161181 35 2 [b0,b0,b2,b7,b176,b2241] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2243 : P := certify 2209302828653 42 2 [b0,b0,b8,b2242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2244 : P := certify 159694947991411652881 68 7 [b0,b0,b0,b0,b1,b1,b2,b2239,b2243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2245 : P := certify 14437 14 5 [b0,b0,b1,b1,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2246 : P := certify 41203 16 3 [b0,b1,b1,b1,b3,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2247 : P := certify 5443 13 2 [b0,b1,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2248 : P := certify 685819 20 3 [b0,b1,b1,b3,b2247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2249 : P := certify 55903 16 11 [b0,b1,b3,b4,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2250 : P := certify 14567874577 34 10 [b0,b0,b0,b0,b1,b15,b19,b2249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2251 : P := certify 87407247463 37 5 [b0,b1,b2250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2252 : P := certify 2158039837721779093 61 2 [b0,b0,b1,b1,b2248,b2251] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2253 : P := certify 7219 13 2 [b0,b1,b1,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2254 : P := certify 10301 14 2 [b0,b0,b2,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2255 : P := certify 22817 15 3 [b0,b0,b0,b0,b0,b8,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2256 : P := certify 6761 13 3 [b0,b0,b0,b2,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2257 : P := certify 13523 14 2 [b0,b2256] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2258 : P := certify 18451 15 3 [b0,b1,b1,b2,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2259 : P := certify 47290174819691 46 6 [b0,b2,b4,b312,b2257,b2258] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2260 : P := certify 43441 16 11 [b0,b0,b0,b0,b1,b2,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2261 : P := certify 1164193 21 5 [b0,b0,b0,b0,b0,b1,b93,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2262 : P := certify 7648337 23 3 [b0,b0,b0,b0,b7,b27,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2263 : P := certify 5387 13 2 [b0,b1054] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2264 : P := certify 3967 12 6 [b0,b1,b351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2265 : P := certify 587117 20 2 [b0,b0,b11,b2264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2266 : P := certify 562978271663 40 5 [b0,b19,b2263,b2265] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2267 : P := certify 7043 13 2 [b0,b3,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2268 : P := certify 14087 14 5 [b0,b2267] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2269 : P := certify 253567 18 5 [b0,b1,b1,b2268] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2270 : P := certify 2293751 22 11 [b0,b2,b2,b2,b2,b2,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2271 : P := certify 135173 18 2 [b0,b0,b13,b194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2272 : P := certify 811039 20 3 [b0,b1,b2271] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2273 : P := certify 7883 13 2 [b0,b3,b465] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2274 : P := certify 15767 14 5 [b0,b2273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2275 : P := certify 94603 17 5 [b0,b1,b2274] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2276 : P := certify 32910082955041 45 7 [b0,b0,b0,b0,b0,b1,b2,b15,b22,b22,b2275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2277 : P := certify 4377829335516737914555053958986007 112 5 [b0,b1,b13,b2269,b2270,b2272,b2276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2278 : P := certify 7923871097285295625344647665764672671 123 11 [b0,b2,b41,b2277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2279 : P := certify 1274723 21 2 [b0,b295,b928] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2280 : P := certify 3909571331 32 6 [b0,b2,b3,b3,b11,b30,b311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2281 : P := certify 57781 16 6 [b0,b0,b1,b1,b1,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2282 : P := certify 551731 20 2 [b0,b1,b2,b14,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2283 : P := certify 701350516043 40 2 [b0,b4,b2281,b2282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2284 : P := certify 16301 14 2 [b0,b0,b2,b2,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2285 : P := certify 32603 15 2 [b0,b2284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2286 : P := certify 978091 20 7 [b0,b1,b2,b2285] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2287 : P := certify 13533890803 34 2 [b0,b1,b242,b1234,b1405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2288 : P := certify 81203344819 37 2 [b0,b1,b2287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2289 : P := certify 5684234137331 43 6 [b0,b2,b3,b2288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2290 : P := certify 5604175837629144841969 73 11 [b0,b0,b0,b0,b1,b1,b3,b2286,b2289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2291 : P := certify 22111 15 6 [b0,b1,b2,b4,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2292 : P := certify 11732857 24 5 [b0,b0,b0,b1,b6,b359,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2293 : P := certify 2677 12 2 [b0,b0,b1,b30] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2294 : P := certify 193707721 28 59 [b0,b0,b0,b1,b1,b1,b2,b93,b2293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2295 : P := certify 106123 17 2 [b0,b1,b8,b480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2296 : P := certify 325797611 29 2 [b0,b2,b33,b2295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2297 : P := certify 40343 16 5 [b0,b8,b110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2298 : P := certify 14604167 24 5 [b0,b41,b2297] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2299 : P := certify 19481958779 35 2 [b0,b8,b9,b2298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2300 : P := certify 1032491 20 2 [b0,b2,b30,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2301 : P := certify 1309198589 31 2 [b0,b0,b365,b2300] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2302 : P := certify 2618397179 32 2 [b0,b2301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2303 : P := certify 36657560507 36 5 [b0,b3,b2302] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2304 : P := certify 1423 11 3 [b0,b1,b1,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2305 : P := certify 8539 14 2 [b0,b1,b2304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2306 : P := certify 761838257287 40 3 [b0,b1,b1,b9,b93,b1333,b2305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2307 : P := certify 15053 14 2 [b0,b0,b14,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2308 : P := certify 7127 13 5 [b0,b3,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2309 : P := certify 1681973 21 2 [b0,b0,b47,b2308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2310 : P := certify 4241 13 3 [b0,b0,b0,b0,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2311 : P := certify 5623567 23 3 [b0,b1,b5,b6,b2310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2312 : P := certify 1315914679 31 3 [b0,b1,b1,b5,b2311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2313 : P := certify 87449423397425857942678833145441 107 29 [b0,b0,b0,b0,b0,b1,b2,b5,b93,b569,b700,b2307,b2309,b2312] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2314 : P := certify 11321 14 3 [b0,b0,b0,b2,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2315 : P := certify 67927 17 3 [b0,b1,b2314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2316 : P := certify 99431 17 13 [b0,b2,b15,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2317 : P := certify 10159 14 3 [b0,b1,b1208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2318 : P := certify 1401943 21 5 [b0,b1,b8,b2317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2319 : P := certify 1504073 21 3 [b0,b0,b0,b31,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2320 : P := certify 3205453 22 2 [b0,b0,b1,b6,b7,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2321 : P := certify 31489 15 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2322 : P := certify 3778681 22 23 [b0,b0,b0,b1,b2,b2321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2323 : P := certify 32869 16 6 [b0,b0,b1,b1,b4,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2324 : P := certify 3878543 22 5 [b0,b47,b2323] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2325 : P := certify 7450297 23 35 [b0,b0,b0,b1,b3,b15,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2326 : P := certify 20492753 25 3 [b0,b0,b0,b0,b3,b6,b13,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2327 : P := certify 324699313 29 15 [b0,b0,b0,b0,b1,b3,b9,b13,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2328 : P := certify 2861 12 2 [b0,b0,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2329 : P := certify 6473 13 3 [b0,b0,b0,b1280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2330 : P := certify 1097821317841 40 14 [b0,b0,b0,b0,b1,b2,b5,b7,b2328,b2329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2331 : P := certify 59833457464970183 56 5 [b0,b3,b6,b31,b2330] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2332 : P := certify 2111 12 7 [b0,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2333 : P := certify 137050343 28 5 [b0,b4,b5,b237,b2332] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2334 : P := certify 10733 14 2 [b0,b0,b1484] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2335 : P := certify 3670687 22 3 [b0,b1,b1,b7,b2334] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2336 : P := certify 416762460607 39 3 [b0,b1,b24,b359,b2335] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2337 : P := certify 5140569435814200438091 73 2 [b0,b1,b1,b2,b2333,b2336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2338 : P := certify 27644251 25 2 [b0,b1,b2,b2,b2,b9,b10,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2339 : P := certify 136421 18 3 [b0,b0,b2,b7,b193] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2340 : P := certify 19917467 25 2 [b0,b50,b2339] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2341 : P := certify 16481 15 6 [b0,b0,b0,b0,b0,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2342 : P := certify 197773 18 2 [b0,b0,b1,b2341] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2343 : P := certify 5417 13 3 [b0,b0,b0,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2344 : P := certify 2220971 22 6 [b0,b2,b56,b2343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2345 : P := certify 1199324341 31 2 [b0,b0,b1,b1,b1,b2,b2344] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2346 : P := certify 4618440943201902735074770153 92 5 [b0,b0,b0,b1,b3,b4,b8,b8,b2340,b2342,b2345] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2347 : P := certify 467795120187583723534280000348743236593 129 3 [b0,b0,b0,b0,b31,b2338,b2346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2348 : P := certify 5653 13 5 [b0,b0,b1,b1,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2349 : P := certify 20887 15 3 [b0,b1,b47,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2350 : P := certify 80803 17 2 [b0,b1,b1,b93,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2351 : P := certify 1439 11 7 [b0,b194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2352 : P := certify 2879 12 7 [b0,b2351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2353 : P := certify 86371 17 3 [b0,b1,b2,b2352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2354 : P := certify 16573 15 2 [b0,b0,b1,b638] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2355 : P := certify 99439 17 3 [b0,b1,b2354] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2356 : P := certify 228961 18 7 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2357 : P := certify 518689 19 7 [b0,b0,b0,b0,b0,b1,b1,b249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2358 : P := certify 16361 14 3 [b0,b0,b0,b2,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2359 : P := certify 1374422167 31 3 [b0,b1,b1,b5,b193,b2358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2360 : P := certify 23599 15 3 [b0,b1,b1,b1,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2361 : P := certify 94397 17 2 [b0,b0,b2360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2362 : P := certify 212015663 28 5 [b0,b43,b2361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2363 : P := certify 6360469891 33 14 [b0,b1,b2,b2362] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2364 : P := certify 101767518257 37 3 [b0,b0,b0,b0,b2363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2365 : P := certify 32533 15 2 [b0,b0,b1,b136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2366 : P := certify 206858673059 38 6 [b0,b7,b359,b43,b2365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2367 : P := certify 108393944682917 47 2 [b0,b0,b25,b2366] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2368 : P := certify 38281 16 14 [b0,b0,b0,b1,b2,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2369 : P := certify 77352196403 37 2 [b0,b5,b8,b10,b22,b2368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2370 : P := certify 307201 19 14 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2371 : P := certify 100761929 27 3 [b0,b0,b0,b56,b2370] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2372 : P := certify 23708475798269 45 2 [b0,b0,b47,b703,b2371] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2373 : P := certify 1754427209071907 51 2 [b0,b11,b2372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2374 : P := certify 2985593557119740459502511463 92 5 [b0,b4,b2369,b2373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2375 : P := certify 20201 15 6 [b0,b0,b0,b2,b2,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2376 : P := certify 28591 15 3 [b0,b1,b2,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2377 : P := certify 12967 14 3 [b0,b1,b924] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2378 : P := certify 51869 16 2 [b0,b0,b2377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2379 : P := certify 3506179 22 2 [b0,b1,b5,b17,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2380 : P := certify 1259 11 2 [b0,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2381 : P := certify 2423036149 32 10 [b0,b0,b1,b5,b5,b5,b50,b2380] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2382 : P := certify 7671890487207493 53 11 [b0,b0,b1,b1,b1,b1,b3,b5,b93,b18,b2137,b1179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2383 : P := certify 11090285419154484485983 74 3 [b0,b1,b5,b12,b366,b2382] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2384 : P := certify 75431 17 19 [b0,b2,b7,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2385 : P := certify 175309 18 2 [b0,b0,b1,b3,b1669] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2386 : P := certify 70849 17 17 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2387 : P := certify 8076787 23 3 [b0,b1,b7,b2386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2388 : P := certify 48460723 26 2 [b0,b1,b2387] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2389 : P := certify 29161441 25 43 [b0,b0,b0,b0,b0,b1,b1,b2,b3,b4,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2390 : P := certify 194215197061 38 6 [b0,b0,b1,b1,b2,b11,b2389] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2391 : P := certify 40519 16 6 [b0,b1,b1,b422] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2392 : P := certify 60763 16 3 [b0,b1,b5,b7,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2393 : P := certify 684757 20 5 [b0,b0,b1,b1,b8,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2394 : P := certify 1598137 21 5 [b0,b0,b0,b1,b6,b1858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2395 : P := certify 4313591 23 17 [b0,b2,b20,b658] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2396 : P := certify 49201 16 7 [b0,b0,b0,b0,b1,b2,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2397 : P := certify 10332211 24 2 [b0,b1,b2,b3,b2396] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2398 : P := certify 28792661 25 2 [b0,b0,b2,b5,b11,b56,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2399 : P := certify 18583 15 3 [b0,b1,b7,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2400 : P := certify 7057 13 5 [b0,b0,b0,b0,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2401 : P := certify 282281 19 3 [b0,b0,b0,b2,b2400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2402 : P := certify 342379 19 3 [b0,b1,b1,b8,b149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2403 : P := certify 14071 14 7 [b0,b1,b2,b3,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2404 : P := certify 730753 20 5 [b0,b0,b0,b0,b0,b0,b0,b1,b4,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2405 : P := certify 1505447 21 5 [b0,b7,b89,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2406 : P := certify 1907 11 2 [b0,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2407 : P := certify 7792003 23 2 [b0,b1,b1,b237,b2406] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2408 : P := certify 21523361 25 6 [b0,b0,b0,b0,b0,b2,b6,b56,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2409 : P := certify 926510094425921 50 7 [b0,b0,b0,b0,b0,b0,b2,b6,b56,b227,b2408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2410 : P := certify 37987 16 5 [b0,b1,b5,b489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2411 : P := certify 1676281 21 7 [b0,b0,b0,b1,b2,b15,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2412 : P := certify 70084436712553223 56 5 [b0,b89,b540,b2410,b2411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2413 : P := certify 179299534877 38 2 [b0,b0,b3,b4,b14,b50,b36,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2414 : P := certify 155285743288572277679887 78 7 [b0,b1,b3,b11,b11,b18,b89,b1865,b2413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2415 : P := certify 177091 18 2 [b0,b1,b2,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2416 : P := certify 365377 19 7 [b0,b0,b0,b0,b0,b0,b1,b4,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2417 : P := certify 92221 17 6 [b0,b0,b1,b2,b9,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2418 : P := certify 30248489 25 3 [b0,b0,b0,b56,b2417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2419 : P := certify 9817 14 5 [b0,b0,b0,b1,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2420 : P := certify 1511819 21 2 [b0,b3,b4,b2419] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2421 : P := certify 45354571 26 2 [b0,b1,b2,b2420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2422 : P := certify 48037081 26 17 [b0,b0,b0,b1,b2,b3,b5,b14,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2423 : P := certify 1571 11 2 [b0,b2,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2424 : P := certify 108347 17 2 [b0,b3,b16,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2425 : P := certify 9303850068421 44 10 [b0,b0,b1,b2,b247,b2423,b2424] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2426 : P := certify 10037 14 2 [b0,b0,b5,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2427 : P := certify 44273 16 3 [b0,b0,b0,b0,b259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2428 : P := certify 666979 20 2 [b0,b1,b5,b6,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2429 : P := certify 159491 18 2 [b0,b2,b56,b128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2430 : P := certify 51120055321 36 7 [b0,b0,b0,b1,b2,b2154,b2429] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2431 : P := certify 33349 16 2 [b0,b0,b1,b3,b275] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2432 : P := certify 1431373 21 6 [b0,b0,b1,b71,b248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2433 : P := certify 3671 12 13 [b0,b2,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2434 : P := certify 3516001 22 14 [b0,b0,b0,b0,b0,b1,b2,b2,b2,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2435 : P := certify 77443438027 37 3 [b0,b1,b2433,b2434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2436 : P := certify 15798461357509 44 6 [b0,b0,b1,b6,b2435] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2437 : P := certify 77477 17 2 [b0,b0,b3,b259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2438 : P := certify 102241 17 11 [b0,b0,b0,b0,b0,b1,b1,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2439 : P := certify 153649 18 7 [b0,b0,b0,b0,b1,b1,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2440 : P := certify 220553 18 3 [b0,b0,b0,b7,b198] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2441 : P := certify 33057806959 35 3 [b0,b1,b1,b4,b369,b2440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2442 : P := certify 81197 17 2 [b0,b0,b14,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2443 : P := certify 71925114571 37 2 [b0,b1,b2,b1071,b2442] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2444 : P := certify 242099935645987 48 3 [b0,b1,b1,b4,b6,b2443] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2445 : P := certify 154823 18 5 [b0,b122,b128] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2446 : P := certify 973001 20 3 [b0,b0,b0,b2,b2,b2,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2447 : P := certify 92761 17 26 [b0,b0,b0,b1,b2,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2448 : P := certify 405269 19 2 [b0,b0,b16,b512] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2449 : P := certify 8646426273071 43 11 [b0,b2,b8,b2447,b2448] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2450 : P := certify 6451 13 3 [b0,b1,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2451 : P := certify 29789 15 2 [b0,b0,b4,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2452 : P := certify 5004553 23 15 [b0,b0,b0,b1,b3,b2451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2453 : P := certify 25733411527 35 3 [b0,b1,b1636,b2452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2454 : P := certify 3690437 22 2 [b0,b0,b89,b1235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2455 : P := certify 164504919713 38 3 [b0,b0,b0,b0,b0,b3,b122,b2454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2456 : P := certify 63691 16 15 [b0,b1,b2,b4,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2457 : P := certify 66863 17 5 [b0,b71,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2458 : P := certify 20407993 25 5 [b0,b0,b0,b1,b4,b8,b728] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2459 : P := certify 12011 14 2 [b0,b2,b134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2460 : P := certify 86743 17 3 [b0,b1,b1,b15,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2461 : P := certify 4684123 23 3 [b0,b1,b1,b1,b2460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2462 : P := certify 112522002707 37 2 [b0,b2459,b2461] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2463 : P := certify 544746695517252923 59 2 [b0,b310,b781,b2462] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2464 : P := certify 10894933910345058461 64 3 [b0,b0,b2,b2463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2465 : P := certify 21789867820690116923 65 2 [b0,b2464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2466 : P := certify 950730248890788022133396044477987 110 2 [b0,b1,b336,b132,b2458,b2465] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2467 : P := certify 4884164093883941177660049098586324302977543600799 162 7 [b0,b3,b122,b367,b2456,b2457,b2466] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2468 : P := certify 9601 14 13 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2469 : P := certify 15991 14 12 [b0,b1,b2,b5,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2470 : P := certify 19469 15 2 [b0,b0,b10,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2471 : P := certify 389381 19 2 [b0,b0,b2,b2470] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2472 : P := certify 46807 16 3 [b0,b1,b9,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2473 : P := certify 4961543 23 5 [b0,b14,b2472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2474 : P := certify 27417486619 35 2 [b0,b1,b1,b33,b2473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2475 : P := certify 357073 19 5 [b0,b0,b0,b0,b1,b12,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2476 : P := certify 59274119 26 7 [b0,b18,b2475] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2477 : P := certify 2098303812601 41 11 [b0,b0,b0,b1,b2,b2,b47,b2476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2478 : P := certify 552271 20 3 [b0,b1,b2,b56,b590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2479 : P := certify 8836337 24 3 [b0,b0,b0,b0,b2478] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2480 : P := certify 4789 13 2 [b0,b0,b1,b1,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2481 : P := certify 19157 15 2 [b0,b0,b2480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2482 : P := certify 11417573 24 2 [b0,b0,b359,b2481] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2483 : P := certify 2651981995009154887 62 5 [b0,b1,b5,b726,b2479,b2482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2484 : P := certify 2877879401 32 3 [b0,b0,b0,b2,b2,b4,b33,b1088] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2485 : P := certify 55582613693 36 2 [b0,b0,b20,b20,b671,b937] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2486 : P := certify 333495682159 39 3 [b0,b1,b2485] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2487 : P := certify 47988017700391465337951 76 7 [b0,b2,b2,b2484,b2486] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2488 : P := certify 1999 11 3 [b0,b1,b1,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2489 : P := certify 4801 13 7 [b0,b0,b0,b0,b0,b0,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2490 : P := certify 19993 15 10 [b0,b0,b0,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2491 : P := certify 26839 15 3 [b0,b1,b1,b1,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2492 : P := certify 82567 17 3 [b0,b1,b1,b1,b4,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2493 : P := certify 17881 15 7 [b0,b0,b0,b1,b2,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2494 : P := certify 4470251 23 2 [b0,b2,b2,b2,b2493] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2495 : P := certify 89405021 27 2 [b0,b0,b2,b2494] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2496 : P := certify 18133 15 5 [b0,b0,b1,b2200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2497 : P := certify 72533 17 2 [b0,b0,b2496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2498 : P := certify 2175991 22 3 [b0,b1,b2,b2497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2499 : P := certify 1370874331 31 2 [b0,b1,b1,b2,b3,b2498] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2500 : P := certify 1049151906301 40 6 [b0,b0,b1,b2,b2,b47,b2476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2501 : P := certify 29173 15 2 [b0,b0,b1,b4,b5,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2502 : P := certify 2250937043791 42 3 [b0,b1,b2,b739,b1691,b2501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2503 : P := certify 10321 14 7 [b0,b0,b0,b0,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2504 : P := certify 6619 13 2 [b0,b1,b81] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2505 : P := certify 25889 15 3 [b0,b0,b0,b0,b0,b1280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2506 : P := certify 342718583 29 5 [b0,b2504,b2505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2507 : P := certify 2850956267 32 2 [b0,b17,b105,b2343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2508 : P := certify 22807650137 35 3 [b0,b0,b0,b2507] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2509 : P := certify 6917 13 2 [b0,b0,b3,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2510 : P := certify 33769 16 11 [b0,b0,b0,b1,b1,b3,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2511 : P := certify 86143 17 3 [b0,b1,b3,b3,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2512 : P := certify 590077 20 6 [b0,b0,b1,b1,b11,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2513 : P := certify 3881 12 13 [b0,b0,b0,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2514 : P := certify 295039 19 3 [b0,b1,b1,b11,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2515 : P := certify 1847 11 5 [b0,b5,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2516 : P := certify 78903841 27 17 [b0,b0,b0,b0,b0,b1,b2,b19,b2515] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2517 : P := certify 2716159 22 3 [b0,b1,b6,b10,b195] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2518 : P := certify 130375633 27 5 [b0,b0,b0,b0,b1,b2517] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2519 : P := certify 28753302853087 45 7 [b0,b1,b3,b47,b19,b2518] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2520 : P := certify 283330547 29 2 [b0,b7,b121,b126,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2521 : P := certify 14523001 24 7 [b0,b0,b0,b1,b2,b2,b2,b13,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2522 : P := certify 145230011 28 2 [b0,b2,b2521] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2523 : P := certify 2293 12 2 [b0,b0,b1,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2524 : P := certify 119237 17 2 [b0,b0,b5,b2523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2525 : P := certify 1759461173 31 2 [b0,b0,b3,b6,b10,b2524] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2526 : P := certify 3066318786106354837 62 2 [b0,b0,b1,b2522,b2525] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2527 : P := certify 24124332437713924084267316537353 105 5 [b0,b0,b0,b1,b5,b19,b2520,b2526] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2528 : P := certify 17923 15 2 [b0,b1,b9,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2529 : P := certify 261271 18 12 [b0,b1,b1,b2,b1367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2530 : P := certify 90199 17 3 [b0,b1,b1,b1840] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2531 : P := certify 10643483 24 2 [b0,b47,b2530] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2532 : P := certify 5803177 23 5 [b0,b0,b0,b1,b8,b1664] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2533 : P := certify 4805030557 33 2 [b0,b0,b1,b1,b8,b2532] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2534 : P := certify 4376833 23 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b56,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2535 : P := certify 35569 16 11 [b0,b0,b0,b0,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2536 : P := certify 66300617 26 3 [b0,b0,b0,b123,b2535] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2537 : P := certify 3690557544689 42 3 [b0,b0,b0,b0,b3,b3,b16,b2536] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2538 : P := certify 7381115089379 43 2 [b0,b2537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2539 : P := certify 147622301787581 48 2 [b0,b0,b2,b2538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2540 : P := certify 1292236323999687021947 71 2 [b0,b2534,b2539] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2541 : P := certify 2969 12 3 [b0,b0,b0,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2542 : P := certify 4481 13 3 [b0,b0,b0,b0,b0,b0,b0,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2543 : P := certify 2939 12 2 [b0,b5,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2544 : P := certify 2151349 22 2 [b0,b0,b1,b15,b2543] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2545 : P := certify 4049 12 3 [b0,b0,b0,b0,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2546 : P := certify 72883 17 3 [b0,b1,b1,b2545] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2547 : P := certify 35858437 26 2 [b0,b0,b1,b56,b2546] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2548 : P := certify 5527 13 5 [b0,b1,b1,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2549 : P := certify 22109 15 2 [b0,b0,b2548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2550 : P := certify 15242475217 34 11 [b0,b0,b0,b0,b1,b14,b87,b2549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2551 : P := certify 12119 14 7 [b0,b50,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2552 : P := certify 24239 15 13 [b0,b2551] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2553 : P := certify 131701 18 6 [b0,b0,b1,b2,b2,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2554 : P := certify 50055272451521 46 3 [b0,b0,b0,b0,b0,b0,b2,b3,b3,b2552,b2553] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2555 : P := certify 727183 20 3 [b0,b1,b1,b16,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2556 : P := certify 3407 12 5 [b0,b5,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2557 : P := certify 436097 19 3 [b0,b0,b0,b0,b0,b0,b0,b2556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2558 : P := certify 4663 13 3 [b0,b1,b1,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2559 : P := certify 214499 18 2 [b0,b8,b2558] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2560 : P := certify 29401 15 13 [b0,b0,b0,b1,b2,b2,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2561 : P := certify 804259 20 2 [b0,b1,b1,b3,b5,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2562 : P := certify 106451721241 37 7 [b0,b0,b0,b1,b2,b81,b2561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2563 : P := certify 13229 14 2 [b0,b0,b1802] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2564 : P := certify 70431197 27 2 [b0,b0,b4,b4,b4,b2563] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2565 : P := certify 326562679 29 3 [b0,b1,b1,b1,b1,b5,b9,b2210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2566 : P := certify 146953205551 38 3 [b0,b1,b1,b2,b2,b2565] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2567 : P := certify 3163 12 3 [b0,b1,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2568 : P := certify 75913 17 5 [b0,b0,b0,b1,b2567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2569 : P := certify 18023719939 35 2 [b0,b1,b3,b2348,b2568] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2570 : P := certify 38174238830803 46 3 [b0,b1,b242,b2569] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2571 : P := certify 790213628135575388966168143142483 110 2 [b0,b2564,b2566,b2570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2572 : P := certify 450122470065779747569067591270642666322821996987747 169 2 [b0,b3,b5,b2560,b2562,b2571] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2573 : P := certify 248927757868131890277330541567820045256364273970773286542188386932989391 238 7 [b0,b1,b2,b87,b2555,b2557,b2559,b2572] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2574 : P := certify 27077 15 2 [b0,b0,b3,b311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2575 : P := certify 58211 16 2 [b0,b2,b1594] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2576 : P := certify 116423 17 5 [b0,b2575] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2577 : P := certify 232847 18 5 [b0,b2576] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2578 : P := certify 309797 19 2 [b0,b0,b56,b1040] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2579 : P := certify 3597067 22 3 [b0,b1,b1,b4,b11,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2580 : P := certify 63761 16 3 [b0,b0,b0,b0,b2,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2581 : P := certify 32263067 25 2 [b0,b4,b8,b2580] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2582 : P := certify 7621237609 33 7 [b0,b0,b0,b1,b14,b87,b2549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2583 : P := certify 3323 12 2 [b0,b4,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2584 : P := certify 9071791 24 7 [b0,b1,b2,b3,b5,b2583] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2585 : P := certify 16753783618801 44 7 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b2,b2,b7,b2584] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2586 : P := certify 702773 20 2 [b0,b0,b3,b7,b421] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2587 : P := certify 192971705688577 48 10 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b2041,b2586] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2588 : P := certify 382021 19 6 [b0,b0,b1,b2,b2137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2589 : P := certify 39443 16 2 [b0,b5,b11,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2590 : P := certify 236659 18 10 [b0,b1,b2589] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2591 : P := certify 952315817 30 3 [b0,b0,b0,b307,b2590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2592 : P := certify 3712990163251158343 62 5 [b0,b1,b1,b1,b1,b1,b1,b3,b2588,b2591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2593 : P := certify 28909 15 2 [b0,b0,b1,b1,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2594 : P := certify 16998493 25 13 [b0,b0,b1,b3,b3,b2593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2595 : P := certify 169984931 28 2 [b0,b2,b2594] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2596 : P := certify 6119457517 33 2 [b0,b0,b1,b1,b2595] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2597 : P := certify 252001 18 11 [b0,b0,b0,b0,b0,b1,b1,b2,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2598 : P := certify 10080041 24 3 [b0,b0,b0,b2,b2597] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2599 : P := certify 61447929937 36 5 [b0,b0,b0,b0,b1,b24,b2598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2600 : P := certify 7879 13 3 [b0,b1,b5,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2601 : P := certify 31517 15 2 [b0,b0,b2600] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2602 : P := certify 2560404001 32 41 [b0,b0,b0,b0,b0,b1,b2,b2,b2,b3,b4,b6,b288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2603 : P := certify 112490576541926699 57 2 [b0,b6,b56,b2601,b2602] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2604 : P := certify 224981153083853399 58 7 [b0,b2603] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2605 : P := certify 159253314176481179418268201 88 17 [b0,b0,b0,b1,b1,b2,b2,b50,b2263,b2604] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2606 : P := certify 73896491608074657474782308389882879776698065378587 166 2 [b0,b295,b2596,b2599,b2605] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2607 : P := certify 3343 12 5 [b0,b1,b858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2608 : P := certify 5737 13 5 [b0,b0,b0,b1,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2609 : P := certify 25127 15 5 [b0,b6,b1012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2610 : P := certify 99611 17 2 [b0,b2,b3,b2304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2611 : P := certify 71483 17 2 [b0,b121,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2612 : P := certify 428899 19 3 [b0,b1,b2611] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2613 : P := certify 829097 20 3 [b0,b0,b0,b11,b539] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2614 : P := certify 10103633 24 3 [b0,b0,b0,b0,b3,b4,b47,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2615 : P := certify 260329 18 7 [b0,b0,b0,b1,b821] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2616 : P := certify 93718441 27 14 [b0,b0,b0,b1,b1,b2,b2615] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2617 : P := certify 9584807 24 5 [b0,b3,b4,b22,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2618 : P := certify 4274823923 32 2 [b0,b30,b2617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2619 : P := certify 24421 15 7 [b0,b0,b1,b2,b4,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2620 : P := certify 1082128357507 40 5 [b0,b1,b3,b3,b8,b542,b2619] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2621 : P := certify 6079 13 17 [b0,b1,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2622 : P := certify 1386013 21 2 [b0,b0,b1,b7,b2621] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2623 : P := certify 3355251092521 42 14 [b0,b0,b0,b1,b2,b11,b35,b65,b1111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2624 : P := certify 33552510925211 45 2 [b0,b2,b2623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2625 : P := certify 59153363165380250601097 76 5 [b0,b0,b0,b1,b14,b2622,b2624] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2626 : P := certify 6367268011121530174702081081 93 7 [b0,b0,b0,b1,b1,b2,b5,b8,b2625] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2627 : P := certify 61953517748212488599851248918131 106 2 [b0,b2,b3,b27,b2626] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2628 : P := certify 495628141985699908798809991345049 109 3 [b0,b0,b0,b2627] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2629 : P := certify 1997 11 2 [b0,b0,b499] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2630 : P := certify 46061 16 2 [b0,b0,b2,b3,b3,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2631 : P := certify 4363 13 2 [b0,b1,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2632 : P := certify 69809 17 3 [b0,b0,b0,b0,b2631] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2633 : P := certify 380267 19 2 [b0,b7,b707] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2634 : P := certify 561313 20 5 [b0,b0,b0,b0,b0,b1,b1,b1194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2635 : P := certify 33589 16 2 [b0,b0,b1,b1,b1,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2636 : P := certify 806137 20 5 [b0,b0,b0,b1,b2635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2637 : P := certify 3425879 22 7 [b0,b56,b56,b645] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2638 : P := certify 6851759 23 13 [b0,b2637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2639 : P := certify 46859221 26 2 [b0,b0,b1,b1,b2,b2615] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2640 : P := certify 9377947 24 2 [b0,b1,b1,b11,b1200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2641 : P := certify 262582517 28 2 [b0,b0,b3,b2640] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2642 : P := certify 3767 12 5 [b0,b3,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2643 : P := certify 21589 15 2 [b0,b0,b1,b3,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2644 : P := certify 28549 15 2 [b0,b0,b1,b1,b5,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2645 : P := certify 956353 20 7 [b0,b0,b0,b0,b0,b0,b1,b6,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2646 : P := certify 3978523 22 2 [b0,b1,b1,b18,b1904] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2647 : P := certify 23429611 25 3 [b0,b1,b1,b2,b2615] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2648 : P := certify 26713 15 10 [b0,b0,b0,b1,b1,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2649 : P := certify 267131 19 2 [b0,b2,b2648] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2650 : P := certify 1743831169 31 7 [b0,b0,b0,b0,b0,b0,b0,b1,b6,b2649] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2651 : P := certify 4759 13 3 [b0,b1,b5,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2652 : P := certify 68311 17 6 [b0,b1,b1,b1,b2,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2653 : P := certify 347821 19 2 [b0,b0,b1,b2,b4,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2654 : P := certify 174383117 28 2 [b0,b0,b1129,b2510] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2655 : P := certify 4297 13 5 [b0,b0,b0,b1,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2656 : P := certify 2664097031 32 7 [b0,b2,b3,b6,b485,b2655] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2657 : P := certify 10453 14 5 [b0,b0,b1,b5,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2658 : P := certify 17163827 25 2 [b0,b417,b2657] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2659 : P := certify 374857981681 39 11 [b0,b0,b0,b0,b1,b2,b3,b5,b2658] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2660 : P := certify 3754733257489862401973357979128773 112 5 [b0,b0,b1,b4,b4,b15,b16,b39,b466,b2656,b2659] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2661 : P := certify 3943 12 3 [b0,b1,b1,b1,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2662 : P := certify 82219 17 2 [b0,b1,b16,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2663 : P := certify 107671 17 6 [b0,b1,b2,b11,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2664 : P := certify 56737873 26 5 [b0,b0,b0,b0,b1,b1,b8,b11,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2665 : P := certify 3099719989 32 2 [b0,b0,b1,b1,b1,b1,b16,b24,b418] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2666 : P := certify 52379047267 36 2 [b0,b1,b3,b5,b10,b15,b20,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2667 : P := certify 2424283 22 3 [b0,b1,b3,b252,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2668 : P := certify 9697133 24 2 [b0,b0,b2667] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2669 : P := certify 4052490063499 42 2 [b0,b1,b1,b1,b16,b22,b2668] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2670 : P := certify 4111 13 12 [b0,b1,b2,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2671 : P := certify 12601 14 11 [b0,b0,b0,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2672 : P := certify 53831 16 7 [b0,b2,b3,b480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2673 : P := certify 489431 19 13 [b0,b2,b6,b2352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2674 : P := certify 2936587 22 2 [b0,b1,b2673] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2675 : P := certify 1350830021 31 2 [b0,b0,b2,b8,b2674] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2676 : P := certify 8104980127 33 3 [b0,b1,b2675] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2677 : P := certify 3333697 22 5 [b0,b0,b0,b0,b0,b0,b1,b20,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2678 : P := certify 13094761817 34 3 [b0,b0,b0,b407,b2677] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2679 : P := certify 6301 13 10 [b0,b0,b1,b1,b2,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2680 : P := certify 68743 17 3 [b0,b1,b1,b1,b7,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2681 : P := certify 52747 16 3 [b0,b1,b47,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2682 : P := certify 5063713 23 5 [b0,b0,b0,b0,b0,b1,b2681] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2683 : P := certify 229668251 28 7 [b0,b2,b2,b2,b3,b11,b253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2684 : P := certify 10223 14 5 [b0,b7,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2685 : P := certify 269089806001 38 37 [b0,b0,b0,b0,b1,b2,b2,b2,b56,b21,b2684] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2686 : P := certify 184711 18 3 [b0,b1,b2,b13,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2687 : P := certify 842887 20 3 [b0,b1,b1,b1,b1,b4,b4,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2688 : P := certify 4710883168879506001 63 19 [b0,b0,b0,b0,b1,b1,b2,b2,b2,b56,b56,b2686,b2687] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2689 : P := certify 419527 19 5 [b0,b1,b1,b1,b6,b228] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2690 : P := certify 1864388056649 41 3 [b0,b0,b0,b5,b5,b7,b89,b2689] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2691 : P := certify 41113485425223749 56 2 [b0,b0,b11,b359,b2690] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2692 : P := certify 5519485418336288303251 73 3 [b0,b1,b2,b2,b2,b86,b2691] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2693 : P := certify 8089 13 17 [b0,b0,b0,b1,b726] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2694 : P := certify 37813 16 2 [b0,b0,b1,b8,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2695 : P := certify 58537 16 7 [b0,b0,b0,b1,b1,b1,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2696 : P := certify 234149 18 2 [b0,b0,b2695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2697 : P := certify 262621 19 6 [b0,b0,b1,b1,b2,b1982] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2698 : P := certify 1739911 21 6 [b0,b1,b2,b47,b736] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2699 : P := certify 4073 12 3 [b0,b0,b0,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2700 : P := certify 8147 13 2 [b0,b2699] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2701 : P := certify 236458529 28 3 [b0,b0,b0,b0,b0,b246,b2700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2702 : P := certify 20233 15 5 [b0,b0,b0,b1,b1,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2703 : P := certify 2427961 22 11 [b0,b0,b0,b1,b2,b2702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2704 : P := certify 6959 13 7 [b0,b3,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2705 : P := certify 1183031 21 11 [b0,b2,b6,b2704] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2706 : P := certify 120099383 27 5 [b0,b5,b9,b13,b939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2707 : P := certify 1379871354584072075813 71 2 [b0,b0,b2703,b2705,b2706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2708 : P := certify 131311 18 3 [b0,b1,b1,b2,b1982] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2709 : P := certify 217489 18 7 [b0,b0,b0,b0,b1,b8,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2710 : P := certify 78649 17 11 [b0,b0,b0,b1,b9,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2711 : P := certify 314597 19 2 [b0,b0,b2710] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2712 : P := certify 612067 20 2 [b0,b1,b3,b5,b7,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2713 : P := certify 12277 14 2 [b0,b0,b1,b1,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2714 : P := certify 3290237 22 2 [b0,b0,b93,b2713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2715 : P := certify 9001 14 7 [b0,b0,b0,b1,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2716 : P := certify 26113 15 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2717 : P := certify 52433 16 3 [b0,b0,b0,b0,b9,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2718 : P := certify 29191 15 7 [b0,b1,b2,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2719 : P := certify 106681 17 23 [b0,b0,b0,b1,b2,b3,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2720 : P := certify 152041 18 11 [b0,b0,b0,b1,b2,b3,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2721 : P := certify 664441 20 23 [b0,b0,b0,b1,b2,b3,b3,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2722 : P := certify 1564921 21 13 [b0,b0,b0,b1,b1,b1,b1,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2723 : P := certify 1301 11 2 [b0,b0,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2724 : P := certify 6529 13 7 [b0,b0,b0,b0,b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2725 : P := certify 6911 13 7 [b0,b2,b230] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2726 : P := certify 13669 14 6 [b0,b0,b1,b6,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2727 : P := certify 332221 19 6 [b0,b0,b1,b2,b3,b3,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2728 : P := certify 782461 20 6 [b0,b0,b1,b1,b1,b1,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2729 : P := certify 778986167 30 5 [b0,b3,b10,b243,b1893] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2730 : P := certify 76511 17 7 [b0,b2,b3,b466] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2731 : P := certify 1326700741 31 13 [b0,b0,b1,b2,b6,b6,b2730] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2732 : P := certify 15101 14 2 [b0,b0,b2,b2,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2733 : P := certify 48907 16 2 [b0,b1,b1,b4,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2734 : P := certify 29453 15 2 [b0,b0,b11,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2735 : P := certify 58907 16 2 [b0,b2734] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2736 : P := certify 391231 19 7 [b0,b1,b1,b1,b1,b1,b2,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2737 : P := certify 1531987 21 3 [b0,b1,b63,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2738 : P := certify 747619 20 17 [b0,b1,b14,b1476] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2739 : P := certify 1020797 20 2 [b0,b0,b3,b1449] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2740 : P := certify 672127 20 5 [b0,b1,b3,b5,b946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2741 : P := certify 2015036747 31 2 [b0,b199,b2740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2742 : P := certify 3930642404161115957412877 82 5 [b0,b0,b1,b1,b16,b2738,b2739,b2741] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2743 : P := certify 84115747449047881488635567801 97 3 [b0,b0,b0,b2,b2,b21,b2742] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2744 : P := certify 67254877 27 2 [b0,b0,b1,b1,b5,b25,b1411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2745 : P := certify 28059810762433 45 5 [b0,b0,b0,b0,b0,b0,b1,b56,b14,b2744] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2746 : P := certify 162259276829213363391578010288127 107 3 [b0,b1,b21,b504,b511,b515,b2745] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2747 : P := certify 2239 12 3 [b0,b1,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2748 : P := certify 4909 13 6 [b0,b0,b1,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2749 : P := certify 6113 13 3 [b0,b0,b0,b0,b0,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2750 : P := certify 12227 14 2 [b0,b2749] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2751 : P := certify 8597 14 2 [b0,b0,b3,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2752 : P := certify 429851 19 2 [b0,b2,b2,b2751] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2753 : P := certify 21492551 25 11 [b0,b2,b2,b2752] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2754 : P := certify 291817 19 5 [b0,b0,b0,b1,b1,b1,b3,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2755 : P := certify 24887321029 35 2 [b0,b0,b1,b1,b8,b121,b2754] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2756 : P := certify 4279136131753239833 62 3 [b0,b0,b0,b2753,b2755] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2757 : P := certify 15121 14 11 [b0,b0,b0,b0,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2758 : P := certify 181963907 28 2 [b0,b47,b190,b1114] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2759 : P := certify 44744924731301 46 2 [b0,b0,b2,b2,b1172,b2758] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2760 : P := certify 458377 19 10 [b0,b0,b0,b1,b16,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2761 : P := certify 4441 13 21 [b0,b0,b0,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2762 : P := certify 346399 19 3 [b0,b1,b5,b2761] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2763 : P := certify 385838642647891 49 3 [b0,b1,b1,b1,b1,b1,b2,b2760,b2762] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2764 : P := certify 7561 13 13 [b0,b0,b0,b1,b1,b1,b2,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2765 : P := certify 14561 14 6 [b0,b0,b0,b0,b0,b2,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2766 : P := certify 148483 18 2 [b0,b1,b1,b50,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2767 : P := certify 530333 20 2 [b0,b0,b4,b6,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2768 : P := certify 281651 19 6 [b0,b2,b2,b12,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2769 : P := certify 19707683773 35 5 [b0,b0,b1,b3,b3,b3,b6,b2768] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2770 : P := certify 4363953127297 42 5 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b3,b24,b726,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2771 : P := certify 148471 18 3 [b0,b1,b2,b3,b3,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2772 : P := certify 4981857697937 43 5 [b0,b0,b0,b0,b3,b3,b24,b726,b2771] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2773 : P := certify 10169 14 3 [b0,b0,b0,b10,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2774 : P := certify 99877 17 2 [b0,b0,b1,b3,b9,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2775 : P := certify 181549 18 6 [b0,b0,b1,b1,b1,b56,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2776 : P := certify 441169 19 38 [b0,b0,b0,b0,b1,b3,b5,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2777 : P := certify 3517 12 2 [b0,b0,b1,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2778 : P := certify 12112549 24 6 [b0,b0,b1,b3,b56,b2777] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2779 : P := certify 43249589 26 3 [b0,b0,b10,b56,b13,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2780 : P := certify 8501 14 7 [b0,b0,b2,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2781 : P := certify 164511353 28 3 [b0,b0,b0,b56,b47,b2780] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2782 : P := certify 262209281 28 3 [b0,b0,b0,b0,b0,b0,b0,b0,b2,b24,b1075] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2783 : P := certify 3137 12 3 [b0,b0,b0,b0,b0,b0,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2784 : P := certify 3631 12 15 [b0,b1,b2,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2785 : P := certify 9067 14 3 [b0,b1,b2200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2786 : P := certify 13931 14 2 [b0,b2,b3,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2787 : P := certify 15241 14 11 [b0,b0,b0,b1,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2788 : P := certify 49939 16 7 [b0,b1,b3,b9,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2789 : P := certify 1793161 21 14 [b0,b0,b0,b1,b1,b2,b6,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2790 : P := certify 10781 14 10 [b0,b0,b2,b3,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2791 : P := certify 6597973 23 2 [b0,b0,b1,b1,b6,b2790] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2792 : P := certify 32029 15 2 [b0,b0,b1,b6,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2793 : P := certify 26821 15 2 [b0,b0,b1,b1,b2,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2794 : P := certify 18397 15 6 [b0,b0,b1,b1,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2795 : P := certify 331147 19 2 [b0,b1,b1,b2794] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2796 : P := certify 365017 19 5 [b0,b0,b0,b1,b93,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2797 : P := certify 2256313 22 5 [b0,b0,b0,b1,b56,b2523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2798 : P := certify 39619 16 2 [b0,b1,b1,b10,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2799 : P := certify 10221703 24 3 [b0,b1,b12,b2798] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2800 : P := certify 2698529593 32 5 [b0,b0,b0,b1,b4,b2799] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2801 : P := certify 5059 13 2 [b0,b1,b1,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2802 : P := certify 13411 14 2 [b0,b1,b1,b2,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2803 : P := certify 29251 15 2 [b0,b1,b1,b2,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2804 : P := certify 82787 17 2 [b0,b4,b14,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2805 : P := certify 182509 18 6 [b0,b0,b1,b93,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2806 : P := certify 3049 12 11 [b0,b0,b0,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2807 : P := certify 133338869 27 2 [b0,b0,b5,b9,b9,b2806] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2808 : P := certify 1349264797 31 2 [b0,b0,b1,b4,b2799] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2809 : P := certify 4973 13 2 [b0,b0,b4,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2810 : P := certify 6899 13 2 [b0,b2231] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2811 : P := certify 10657 14 7 [b0,b0,b0,b0,b0,b1,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2812 : P := certify 18251 15 2 [b0,b2,b2,b2,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2813 : P := certify 20113 15 10 [b0,b0,b0,b0,b1,b37] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2814 : P := certify 147073 18 5 [b0,b0,b0,b0,b0,b0,b0,b1,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2815 : P := certify 96376057 27 5 [b0,b0,b0,b1,b3,b7,b22,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2816 : P := certify 136417 18 5 [b0,b0,b0,b0,b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2817 : P := certify 48188029 26 6 [b0,b0,b1,b3,b7,b22,b446] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2818 : P := certify 121793911 27 15 [b0,b1,b2,b3,b3,b9,b234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2819 : P := certify 569479 20 3 [b0,b1,b3,b3,b5,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2820 : P := certify 37993 16 10 [b0,b0,b0,b1,b639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2821 : P := certify 302284583 29 5 [b0,b6,b12,b122,b133] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2822 : P := certify 1813707499 31 3 [b0,b1,b2821] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2823 : P := certify 7254829997 33 2 [b0,b0,b2822] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2824 : P := certify 3482318398561 42 11 [b0,b0,b0,b0,b0,b1,b2,b2823] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2825 : P := certify 125363462348197 47 2 [b0,b0,b1,b1,b2824] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2826 : P := certify 501453849392789 49 2 [b0,b0,b2825] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2827 : P := certify 1993604996338441587851 71 2 [b0,b2,b2,b3,b11,b33,b2826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2828 : P := certify 151486069251772822494446087 87 5 [b0,b2820,b2827] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2829 : P := certify 11348055580883272011090856053175361113 124 5 [b0,b0,b0,b1,b1,b1,b1,b3,b9,b2819,b2828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2830 : P := certify 68209 17 13 [b0,b0,b0,b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2831 : P := certify 15224239 24 3 [b0,b1,b1,b87,b423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2832 : P := certify 10193 14 3 [b0,b0,b0,b0,b3,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2833 : P := certify 6151 13 3 [b0,b1,b2,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2834 : P := certify 255487937 28 3 [b0,b0,b0,b0,b0,b0,b4,b47,b2833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2835 : P := certify 1532927623 31 5 [b0,b1,b2834] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2836 : P := certify 72937 17 5 [b0,b0,b0,b1,b1,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2837 : P := certify 2042237 21 2 [b0,b0,b3,b2836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2838 : P := certify 110280799 27 3 [b0,b1,b1,b1,b2837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2839 : P := certify 13655850778573 44 2 [b0,b0,b1,b6,b243,b2838] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2840 : P := certify 955909554500111 50 7 [b0,b2,b3,b2839] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2841 : P := certify 71823136587868810196777569956806083 116 2 [b0,b1,b10,b121,b306,b2832,b2835,b2840] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2842 : P := certify 5743 13 10 [b0,b1,b1,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2843 : P := certify 27779 15 2 [b0,b6,b7,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2844 : P := certify 120233 17 3 [b0,b0,b0,b3,b7,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2845 : P := certify 25489397 25 2 [b0,b0,b14,b2844] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2846 : P := certify 3145034738243 42 2 [b0,b6,b7,b126,b2845] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2847 : P := certify 50174247852354514167101 76 2 [b0,b0,b2,b2,b2842,b2843,b2846] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2848 : P := certify 19969350645237096638506199 85 7 [b0,b122,b2847] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2849 : P := certify 683431056482594395356236154577 100 5 [b0,b0,b0,b0,b1,b8,b10,b2848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2850 : P := certify 4778021 23 2 [b0,b0,b2,b5,b6,b8,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2851 : P := certify 2717661223 32 3 [b0,b1,b1,b20,b284,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2852 : P := certify 190236285611 38 6 [b0,b2,b3,b2851] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2853 : P := certify 169313 18 3 [b0,b0,b0,b0,b0,b4,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2854 : P := certify 1172661839 31 13 [b0,b1112,b2853] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2855 : P := certify 948399643585963 50 2 [b0,b1,b1,b1,b6,b662,b2854] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2856 : P := certify 360840050941179722996956787 89 2 [b0,b2852,b2855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2857 : P := certify 796337 20 3 [b0,b0,b0,b0,b16,b245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2858 : P := certify 129401 17 3 [b0,b0,b0,b2,b2,b244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2859 : P := certify 258803 18 2 [b0,b2858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2860 : P := certify 529510939 29 3 [b0,b1,b4,b10,b2859] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2861 : P := certify 1867 11 2 [b0,b1,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2862 : P := certify 2903110321 32 7 [b0,b0,b0,b0,b1,b2,b4,b7,b10,b2861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2863 : P := certify 20482337 25 3 [b0,b0,b0,b0,b0,b3,b15,b199] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2864 : P := certify 532540763 29 2 [b0,b5,b2863] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2865 : P := certify 15976222891 34 2 [b0,b1,b2,b2864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2866 : P := certify 8985721 24 19 [b0,b0,b0,b1,b2,b121,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2867 : P := certify 209130255980021 48 3 [b0,b0,b2,b246,b54,b2866] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2868 : P := certify 20261 15 2 [b0,b0,b2,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2869 : P := certify 658812288653553079 60 21 [b0,b1,b1,b4,b10,b18,b176,b34,b1331,b2868] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2870 : P := certify 14747 14 2 [b0,b50,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2871 : P := certify 19597 15 2 [b0,b0,b1,b8,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2872 : P := certify 3733 12 2 [b0,b0,b1,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2873 : P := certify 44797 16 2 [b0,b0,b1,b2872] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2874 : P := certify 7517 13 2 [b0,b0,b1939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2875 : P := certify 195443 18 2 [b0,b5,b2874] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2876 : P := certify 83537 17 3 [b0,b0,b0,b0,b8,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2877 : P := certify 7518331 23 2 [b0,b1,b1,b2,b2876] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2878 : P := certify 51560713999 36 3 [b0,b1,b1,b1,b24,b2877] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2879 : P := certify 2681157127949 42 2 [b0,b0,b5,b2878] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2880 : P := certify 3630929 22 6 [b0,b0,b0,b0,b3,b6,b2406] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2881 : P := certify 350432068432741 49 6 [b0,b0,b1,b2,b3,b8,b20,b121,b2880] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2882 : P := certify 8563 14 2 [b0,b1,b512] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2883 : P := certify 35053 16 2 [b0,b0,b1,b8,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2884 : P := certify 210319 18 3 [b0,b1,b2883] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2885 : P := certify 268501 19 6 [b0,b0,b1,b2,b2,b2,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2886 : P := certify 340801 19 11 [b0,b0,b0,b0,b0,b0,b1,b2,b2,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2887 : P := certify 2787601 22 7 [b0,b0,b0,b0,b1,b2,b2,b8,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2888 : P := certify 7297429 23 2 [b0,b0,b1,b191,b2107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2889 : P := certify 29189717 25 2 [b0,b0,b2888] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2890 : P := certify 3173389601 32 6 [b0,b0,b0,b0,b0,b2,b2,b416,b1987] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2891 : P := certify 23029 15 2 [b0,b0,b1,b7,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2892 : P := certify 13597 14 5 [b0,b0,b1,b4,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2893 : P := certify 244747 18 14 [b0,b1,b1,b2892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2894 : P := certify 3019 12 2 [b0,b1,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2895 : P := certify 8741 14 2 [b0,b0,b2,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2896 : P := certify 9439 14 22 [b0,b1,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2897 : P := certify 209908650307 38 2 [b0,b1,b47,b22,b1022,b2179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2898 : P := certify 2461243576713869557 62 2 [b0,b0,b1,b1,b3,b3,b6,b6,b8,b2897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2899 : P := certify 3079 12 6 [b0,b1,b1,b1,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2900 : P := certify 21773 15 2 [b0,b0,b2247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2901 : P := certify 4643 13 5 [b0,b4,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2902 : P := certify 167149 18 2 [b0,b0,b1,b1,b2901] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2903 : P := certify 80900117 27 3 [b0,b0,b4,b4,b2902] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2904 : P := certify 485400703 29 3 [b0,b1,b2903] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2905 : P := certify 19751 15 7 [b0,b2,b2,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2906 : P := certify 3792193 22 5 [b0,b0,b0,b0,b0,b0,b1,b2905] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2907 : P := certify 11777 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2908 : P := certify 92251 17 2 [b0,b1,b1,b2,b2,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2909 : P := certify 4799 13 7 [b0,b1456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2910 : P := certify 67187 17 2 [b0,b3,b2909] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2911 : P := certify 1468976569 31 13 [b0,b0,b0,b1,b247,b2910] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2912 : P := certify 5875906277 33 2 [b0,b0,b2911] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2913 : P := certify 5641 13 14 [b0,b0,b0,b1,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2914 : P := certify 756209897 30 3 [b0,b0,b0,b5,b152,b2913] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2915 : P := certify 11783 14 5 [b0,b12,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2916 : P := certify 164963 18 2 [b0,b3,b2915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2917 : P := certify 314953 19 13 [b0,b0,b0,b1,b4,b1360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2918 : P := certify 203459639 28 11 [b0,b6,b7,b2917] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2919 : P := certify 1006899372850711 50 7 [b0,b1,b2,b2916,b2918] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2920 : P := certify 5272122424631112473919174709 93 6 [b0,b0,b1,b192,b2914,b2919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2921 : P := certify 443986517867884505878629378943727 109 7 [b0,b5,b56,b17,b2920] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2922 : P := certify 26828803997912886929710867041891989490486893845712448833 185 3 [b0,b0,b0,b0,b0,b0,b252,b367,b1360,b356,b2912,b2921] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2923 : P := certify 23063 15 5 [b0,b5,b310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2924 : P := certify 12757 14 2 [b0,b0,b1,b642] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2925 : P := certify 154981 18 2 [b0,b0,b1,b1,b1,b2,b3,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2926 : P := certify 71291261 27 3 [b0,b0,b2,b8,b2925] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2927 : P := certify 244632711382580923 58 3 [b0,b1,b24,b242,b2924,b2926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2928 : P := certify 252817 18 5 [b0,b0,b0,b0,b1,b8,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2929 : P := certify 123022687 27 3 [b0,b1,b2642,b2247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2930 : P := certify 430147 19 2 [b0,b1,b1,b8,b133] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2931 : P := certify 262389671 28 11 [b0,b2,b15,b2930] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2932 : P := certify 31486760521 35 11 [b0,b0,b0,b1,b2,b2931] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2933 : P := certify 15113645050081 44 11 [b0,b0,b0,b0,b0,b1,b2,b2932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2934 : P := certify 29749139590803427002353 75 3 [b0,b0,b0,b0,b2929,b2933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2935 : P := certify 60168705791425200035631027209 96 3 [b0,b0,b0,b2928,b2934] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2936 : P := certify 89569723 27 2 [b0,b1,b4,b179,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2937 : P := certify 33319936957 35 5 [b0,b0,b1,b10,b2936] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2938 : P := certify 4813 13 2 [b0,b0,b1,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2939 : P := certify 10331 14 2 [b0,b2,b928] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2940 : P := certify 2030126851 31 2 [b0,b1,b1,b2,b2,b888,b2352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2941 : P := certify 1620041227099 41 2 [b0,b1,b3,b7,b2940] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2942 : P := certify 586268204145232388537767 79 3 [b0,b1,b196,b2938,b2939,b2941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2943 : P := certify 98419 17 2 [b0,b1,b13,b336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2944 : P := certify 352771 19 3 [b0,b1,b2,b4,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2945 : P := certify 5867 13 5 [b0,b3,b37] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2946 : P := certify 18439 15 3 [b0,b1,b3,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2947 : P := certify 216363227 28 2 [b0,b2945,b2946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2948 : P := certify 15443 14 2 [b0,b3,b81] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2949 : P := certify 68295334057 36 5 [b0,b0,b0,b1,b19,b26,b37,b858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2950 : P := certify 2109369687684503 51 5 [b0,b2948,b2949] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2951 : P := certify 3697 12 5 [b0,b0,b0,b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2952 : P := certify 4877 13 2 [b0,b0,b8,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2953 : P := certify 1572203 21 2 [b0,b237,b1112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2954 : P := certify 12253 14 2 [b0,b0,b1,b132] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2955 : P := certify 201701 18 2 [b0,b0,b2,b2,b682] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2956 : P := certify 33885769 26 13 [b0,b0,b0,b1,b3,b2955] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2957 : P := certify 184349833435309 48 7 [b0,b0,b1,b11,b2954,b2956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2958 : P := certify 84179842077657862011867889681 97 29 [b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b315,b124,b2504,b2957] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2959 : P := certify 6688723 23 5 [b0,b1,b7,b8,b1333] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2960 : P := certify 80264677 27 2 [b0,b0,b1,b2959] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2961 : P := certify 321058709 29 2 [b0,b0,b2960] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2962 : P := certify 16061 14 12 [b0,b0,b2,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2963 : P := certify 15833633 24 3 [b0,b0,b0,b0,b0,b11,b12,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2964 : P := certify 105281847559783 47 3 [b0,b1,b1,b8,b2962,b2963] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2965 : P := certify 331579 19 2 [b0,b1,b1,b5,b5,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2966 : P := certify 34381 16 6 [b0,b0,b1,b1,b2,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2967 : P := certify 15884023 24 3 [b0,b1,b3,b4,b2966] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2968 : P := certify 63536093 26 2 [b0,b0,b2967] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2969 : P := certify 6988970231 33 11 [b0,b2,b4,b2968] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2970 : P := certify 5791 13 6 [b0,b1,b2,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2971 : P := certify 335879 19 11 [b0,b9,b2970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2972 : P := certify 6115909044841454629 63 14 [b0,b0,b1,b1,b1,b3,b4,b7,b11,b2512,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2973 : P := certify 70911041 27 6 [b0,b0,b0,b0,b0,b0,b2,b7,b21,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2974 : P := certify 429349 19 2 [b0,b0,b1,b11,b311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2975 : P := certify 278218153 29 15 [b0,b0,b0,b1,b1,b1,b1,b2974] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2976 : P := certify 5683 13 2 [b0,b1,b860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2977 : P := certify 1325514287 31 5 [b0,b27,b1154,b2976] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2978 : P := certify 671165898617413417 60 5 [b0,b0,b0,b1,b3,b7,b56,b14,b50,b2977] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2979 : P := certify 119611 17 2 [b0,b1,b1,b1,b2,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2980 : P := certify 17657 15 3 [b0,b0,b0,b2041] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2981 : P := certify 105943 17 3 [b0,b1,b2980] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2982 : P := certify 76031689039 37 11 [b0,b1,b2979,b2981] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2983 : P := certify 2585077427327 42 5 [b0,b6,b2982] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2984 : P := certify 4815314615204347717321 73 14 [b0,b0,b0,b1,b2,b4,b5,b50,b1654,b2983] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2985 : P := certify 5107 13 2 [b0,b1,b8,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2986 : P := certify 75611 17 2 [b0,b2,b2764] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2987 : P := certify 290999 19 7 [b0,b18,b537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2988 : P := certify 34351 16 3 [b0,b1,b2,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2989 : P := certify 412213 19 5 [b0,b0,b1,b2988] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2990 : P := certify 139109077 28 2 [b0,b0,b1,b1,b1,b1,b2974] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2991 : P := certify 32556673 25 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b47,b139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2992 : P := certify 3616833449658581 52 7 [b0,b0,b2,b10,b47,b1310,b2991] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2993 : P := certify 40627 16 2 [b0,b1,b1,b11,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2994 : P := certify 38729 16 3 [b0,b0,b0,b13,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2995 : P := certify 929497 20 5 [b0,b0,b0,b1,b2994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2996 : P := certify 69554539 27 3 [b0,b1,b1,b1,b1,b2974] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2997 : P := certify 432853009 29 11 [b0,b0,b0,b0,b1,b3,b8,b17,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2998 : P := certify 179801 18 3 [b0,b0,b0,b2,b2,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b2999 : P := certify 41354231 26 7 [b0,b2,b8,b2998] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3000 : P := certify 496250773 29 6 [b0,b0,b1,b2999] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3001 : P := certify 392038110671 39 7 [b0,b2,b17,b3000] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3002 : P := certify 15061 14 2 [b0,b0,b1,b2,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3003 : P := certify 52553 16 3 [b0,b0,b0,b1497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3004 : P := certify 1160839 21 3 [b0,b1,b1,b1,b3,b11,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3005 : P := certify 145171177264407947 58 2 [b0,b17,b3002,b3003,b3004] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3006 : P := certify 464749 19 2 [b0,b0,b1,b2994] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3007 : P := certify 659251 20 2 [b0,b1,b1,b2,b2,b2,b292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3008 : P := certify 1169873 21 5 [b0,b0,b0,b0,b4,b6,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3009 : P := certify 6377177 23 3 [b0,b0,b0,b5,b6,b1113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3010 : P := certify 2581647056203 42 2 [b0,b1,b22,b665,b3009] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3011 : P := certify 170388705709399 48 3 [b0,b1,b4,b3010] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3012 : P := certify 14983 14 3 [b0,b1,b4,b237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3013 : P := certify 26449 15 7 [b0,b0,b0,b0,b1,b7,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3014 : P := certify 7068569257 33 5 [b0,b0,b0,b1,b1,b3,b20,b126,b369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3015 : P := certify 217823 18 5 [b0,b4,b1290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3016 : P := certify 435647 19 5 [b0,b3015] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3017 : P := certify 2613883 22 5 [b0,b1,b3016] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3018 : P := certify 39940132241 36 3 [b0,b0,b0,b0,b2,b126,b3017] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3019 : P := certify 7297 13 5 [b0,b0,b0,b0,b0,b0,b0,b1,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3020 : P := certify 332584516519201 49 13 [b0,b0,b0,b0,b0,b1,b1,b2,b2,b4,b8,b25,b126,b3019] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3021 : P := certify 22453 15 5 [b0,b0,b1,b135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3022 : P := certify 1032839 20 11 [b0,b8,b3021] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3023 : P := certify 2973161 22 15 [b0,b0,b0,b2,b138,b63] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3024 : P := certify 594632201 30 3 [b0,b0,b0,b2,b2,b3023] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3025 : P := certify 87274497124602996457 67 5 [b0,b0,b0,b1,b10,b126,b3022,b3024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3026 : P := certify 58367 16 7 [b0,b3,b4,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3027 : P := certify 3687407 22 5 [b0,b7,b8,b1861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3028 : P := certify 108709 17 6 [b0,b0,b1,b1381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3029 : P := certify 3696107 22 2 [b0,b6,b3028] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3030 : P := certify 34313443 26 2 [b0,b1,b179,b2341] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3031 : P := certify 567067 20 2 [b0,b1,b9,b1195] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3032 : P := certify 731516431 30 3 [b0,b1,b2,b12,b3031] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3033 : P := certify 10589 14 2 [b0,b0,b1960] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3034 : P := certify 37691 16 6 [b0,b2,b2194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3035 : P := certify 514851898711 39 6 [b0,b1,b2,b12,b3033,b3034] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3036 : P := certify 43637248562301498229 66 2 [b0,b0,b1,b10,b126,b3022,b3024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3037 : P := certify 3527 12 5 [b0,b56,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3038 : P := certify 2311 12 3 [b0,b1,b2,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3039 : P := certify 79087 17 3 [b0,b1,b3,b3,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3040 : P := certify 5117561597 33 2 [b0,b0,b3,b3038,b3039] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3041 : P := certify 60305345859049 46 13 [b0,b0,b0,b1,b407,b3040] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3042 : P := certify 297927289744047764444862191 88 7 [b0,b2,b3,b3,b3,b12,b3037,b1714,b3041] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3043 : P := certify 3347 12 2 [b0,b3,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3044 : P := certify 2069 12 2 [b0,b0,b4,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3045 : P := certify 4139 13 2 [b0,b3044] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3046 : P := certify 133873 18 7 [b0,b0,b0,b0,b1,b1427] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3047 : P := certify 333721 19 13 [b0,b0,b0,b1,b1,b1,b1,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3048 : P := certify 73037 17 2 [b0,b0,b7,b10,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3049 : P := certify 108386909 27 2 [b0,b0,b3,b14,b3048] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3050 : P := certify 24278667617 35 3 [b0,b0,b0,b0,b0,b3,b3049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3051 : P := certify 420967 19 3 [b0,b1,b1,b3,b5,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3052 : P := certify 39570899 26 2 [b0,b13,b3051] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3053 : P := certify 1512716326973 41 2 [b0,b0,b7,b307,b3052] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3054 : P := certify 905243393 30 3 [b0,b0,b0,b0,b0,b0,b0,b0,b14,b26,b489] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3055 : P := certify 4656572013593 43 3 [b0,b0,b0,b130,b3054] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3056 : P := certify 166861 18 2 [b0,b0,b1,b1,b1,b1,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3057 : P := certify 13841 14 6 [b0,b0,b0,b0,b2,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3058 : P := certify 7086593 23 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b3057] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3059 : P := certify 584849537 30 3 [b0,b0,b0,b0,b0,b0,b0,b12,b47,b249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3060 : P := certify 15313 14 5 [b0,b0,b0,b0,b1,b4,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3061 : P := certify 31541 15 3 [b0,b0,b2,b7,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3062 : P := certify 84039795943 37 3 [b0,b1,b9,b3060,b3061] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3063 : P := certify 83431 17 12 [b0,b1,b1,b1,b1,b2,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3064 : P := certify 581173 20 2 [b0,b0,b1,b7,b1691] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3065 : P := certify 3623 12 5 [b0,b175] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3066 : P := certify 1181099 21 2 [b0,b288,b3065] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3067 : P := certify 808074961 30 23 [b0,b0,b0,b0,b1,b2,b3,b4,b50,b321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3068 : P := certify 26417 15 3 [b0,b0,b0,b0,b5,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3069 : P := certify 57221 16 2 [b0,b0,b2,b2328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3070 : P := certify 858001 20 17 [b0,b0,b0,b0,b1,b2,b2,b2,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3071 : P := certify 6568801 23 13 [b0,b0,b0,b0,b0,b1,b2,b2,b3,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3072 : P := certify 49481 16 3 [b0,b0,b0,b2,b1943] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3073 : P := certify 308761441 29 17 [b0,b0,b0,b0,b0,b1,b2,b5,b3072] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3074 : P := certify 78919881726271091143763623681 96 47 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b20,b227,b315,b161,b827,b836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3075 : P := certify 3583 12 3 [b0,b1,b1,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3076 : P := certify 21751 15 3 [b0,b1,b2,b2,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3077 : P := certify 39459940863135545571881811841 95 23 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b20,b227,b315,b161,b827,b836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3078 : P := certify 19729970431567772785940905921 94 22 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b20,b227,b315,b161,b827,b836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3079 : P := certify 13821503 24 5 [b0,b15,b227,b599] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3080 : P := certify 1394711 21 26 [b0,b2,b29,b351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3081 : P := certify 101089 17 31 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3082 : P := certify 1817825866271 41 7 [b0,b2,b6,b27,b223,b3081] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3083 : P := certify 61654440233248340616559 76 7 [b0,b1,b1,b3,b227,b3080,b3082] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3084 : P := certify 9864985215783886392970452961 93 22 [b0,b0,b0,b0,b0,b1,b1,b2,b3,b5,b6,b20,b227,b315,b161,b827,b836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3085 : P := certify 1357028363 31 2 [b0,b122,b124,b606] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3086 : P := certify 7649 13 3 [b0,b0,b0,b0,b0,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3087 : P := certify 15299 14 2 [b0,b3086] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3088 : P := certify 22795511 25 7 [b0,b2,b359,b3087] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3089 : P := certify 45591023 26 5 [b0,b3088] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3090 : P := certify 461066392337209 49 11 [b0,b0,b0,b1,b3,b6,b1347,b3089] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3091 : P := certify 14732265321145317331353282383 94 5 [b0,b15,b227,b3085,b3090] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3092 : P := certify 18457 15 5 [b0,b0,b0,b1,b480] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3093 : P := certify 35993 16 3 [b0,b0,b0,b4,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3094 : P := certify 71987 17 2 [b0,b3093] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3095 : P := certify 94693 17 5 [b0,b0,b1,b5,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3096 : P := certify 11719 14 6 [b0,b1,b1,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3097 : P := certify 46176191 26 19 [b0,b2,b71,b25,b336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3098 : P := certify 1082277564659 40 2 [b0,b3096,b3097] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3099 : P := certify 8658220517273 43 3 [b0,b0,b0,b3098] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3100 : P := certify 16397457508842643781 64 2 [b0,b0,b2,b3095,b3099] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3101 : P := certify 422311 19 7 [b0,b1,b2,b3,b250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3102 : P := certify 2797 12 2 [b0,b0,b1,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3103 : P := certify 100693 17 2 [b0,b0,b1,b1,b3102] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3104 : P := certify 8320527815363 43 2 [b0,b3,b7,b315,b152,b3103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3105 : P := certify 24294761819324243556203 75 2 [b0,b378,b3101,b3104] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3106 : P := certify 1219717 21 2 [b0,b0,b1,b1,b6,b672] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3107 : P := certify 17579 15 2 [b0,b4,b6,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3108 : P := certify 35159 16 11 [b0,b3107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3109 : P := certify 8860069 24 2 [b0,b0,b1,b1,b3,b3108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3110 : P := certify 179629038907 38 3 [b0,b1,b10,b22,b3109] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3111 : P := certify 474377425333118152091489 79 3 [b0,b0,b0,b0,b0,b4,b2833,b3106,b3110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3112 : P := certify 15377 14 3 [b0,b0,b0,b0,b10,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3113 : P := certify 44809 16 11 [b0,b0,b0,b1,b2861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3114 : P := certify 23879 15 7 [b0,b473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3115 : P := certify 191033 18 3 [b0,b0,b0,b3114] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3116 : P := certify 8053 13 2 [b0,b0,b1,b4,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3117 : P := certify 1159633 21 5 [b0,b0,b0,b0,b1,b1,b3116] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3118 : P := certify 14479 14 3 [b0,b1,b7,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3119 : P := certify 144791 18 11 [b0,b2,b3118] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3120 : P := certify 5566055623 33 3 [b0,b1,b12,b359,b3119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3121 : P := certify 104561 17 6 [b0,b0,b0,b0,b2,b637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3122 : P := certify 516977 19 3 [b0,b0,b0,b0,b17,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3123 : P := certify 540556320971 39 2 [b0,b2,b3121,b3122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3124 : P := certify 546613 20 5 [b0,b0,b1,b4,b56,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3125 : P := certify 1589550604001 41 6 [b0,b0,b0,b0,b0,b2,b2,b2,b284,b3124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3126 : P := certify 5479 13 3 [b0,b1,b4,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3127 : P := certify 1831 11 3 [b0,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3128 : P := certify 18311 15 13 [b0,b2,b3127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3129 : P := certify 36618787 26 3 [b0,b1,b1,b122,b2684] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3130 : P := certify 353471 19 17 [b0,b2,b5,b1189] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3131 : P := certify 5194609817 33 3 [b0,b0,b0,b4,b94,b3130] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3132 : P := certify 150077 18 2 [b0,b0,b6,b2041] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3133 : P := certify 267791 19 23 [b0,b2,b15,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3134 : P := certify 25013 15 2 [b0,b0,b5,b5,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3135 : P := certify 21407 15 5 [b0,b3,b4,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3136 : P := certify 299699 19 2 [b0,b3,b3135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3137 : P := certify 5394583 23 3 [b0,b1,b1,b3136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3138 : P := certify 13971969971 34 2 [b0,b2,b3,b11,b3137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3139 : P := certify 1768423 21 3 [b0,b1,b13,b1115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3140 : P := certify 28294769 25 3 [b0,b0,b0,b0,b3139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3141 : P := certify 8737481256739 43 2 [b0,b1,b5,b11,b21,b3140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3142 : P := certify 10271 14 7 [b0,b2,b5,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3143 : P := certify 1857829 21 6 [b0,b0,b1,b3,b6,b2723] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3144 : P := certify 212601841 28 34 [b0,b0,b0,b0,b1,b2,b4,b4,b146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3145 : P := certify 44029 16 6 [b0,b0,b1,b1,b197] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3146 : P := certify 278557 19 2 [b0,b0,b1,b27,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3147 : P := certify 7432339208719 43 3 [b0,b1,b71,b3145,b3146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3148 : P := certify 79241 17 3 [b0,b0,b0,b2,b3,b190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3149 : P := certify 195241 18 11 [b0,b0,b0,b1,b2,b899] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3150 : P := certify 295985357 29 2 [b0,b0,b36,b3149] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3151 : P := certify 341117531003194129 59 13 [b0,b0,b0,b0,b1,b1,b71,b3148,b3150] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3152 : P := certify 845100400152152934331135470251 100 6 [b0,b2,b2,b2,b4,b10,b56,b71,b306,b65,b249,b541,b1295,b2885] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3153 : P := certify 858293 20 2 [b0,b0,b31,b516] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3154 : P := certify 15358129 24 7 [b0,b0,b0,b0,b1,b14,b1096] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3155 : P := certify 8879293 24 2 [b0,b0,b1,b1,b28,b2423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3156 : P := certify 106551517 27 2 [b0,b0,b1,b3155] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3157 : P := certify 586477649 30 3 [b0,b0,b0,b0,b14,b41,b1327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3158 : P := certify 79259 17 2 [b0,b8,b312] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3159 : P := certify 8718491 24 2 [b0,b2,b4,b3158] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3160 : P := certify 7742020009 33 14 [b0,b0,b0,b1,b11,b3159] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3161 : P := certify 92904240109 37 2 [b0,b0,b1,b3160] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3162 : P := certify 1801439824104653 51 3 [b0,b0,b10,b14,b28,b65,b1075,b249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3163 : P := certify 4673 13 3 [b0,b0,b0,b0,b0,b0,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3164 : P := certify 10753 14 11 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3165 : P := certify 355441 19 19 [b0,b0,b0,b0,b1,b2,b841] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3166 : P := certify 45691 16 7 [b0,b1,b2,b224] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3167 : P := certify 1005203 20 2 [b0,b4,b3166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3168 : P := certify 1535813 21 2 [b0,b0,b252,b1194] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3169 : P := certify 12239 14 13 [b0,b9,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3170 : P := certify 1275445943747 41 2 [b0,b5,b237,b3169,b2980] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3171 : P := certify 9586981 24 7 [b0,b0,b1,b1,b2,b5,b6,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3172 : P := certify 300239970684109 49 10 [b0,b0,b1,b3,b3,b5,b6,b315,b3171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3173 : P := certify 7727 13 5 [b0,b1798] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3174 : P := certify 23893 15 5 [b0,b0,b1,b4,b41] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3175 : P := certify 103981 17 6 [b0,b0,b1,b2,b1027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3176 : P := certify 4124929 22 23 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b56,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3177 : P := certify 288745031 29 7 [b0,b2,b3,b3176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3178 : P := certify 453823 19 5 [b0,b1,b12,b2101] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3179 : P := certify 1221691517 31 2 [b0,b0,b161,b3178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3180 : P := certify 51991 16 7 [b0,b1,b2,b1027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3181 : P := certify 154543 18 3 [b0,b1,b12,b321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3182 : P := certify 807997 20 2 [b0,b0,b1,b3,b2090] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3183 : P := certify 22623917 25 2 [b0,b0,b3,b3182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3184 : P := certify 27127 15 3 [b0,b1,b1,b4,b26] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3185 : P := certify 19622651 25 2 [b0,b2,b2,b65,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3186 : P := certify 3391 12 3 [b0,b1,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3187 : P := certify 22613 15 2 [b0,b0,b2348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3188 : P := certify 2127431041 31 29 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b3,b3,b3187] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3189 : P := certify 72019 17 2 [b0,b1,b1,b2059] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3190 : P := certify 77192844961 37 19 [b0,b0,b0,b0,b0,b1,b2,b3,b4,b9,b3189] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3191 : P := certify 2358571 22 3 [b0,b1,b2,b9,b136] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3192 : P := certify 26297 15 3 [b0,b0,b0,b7,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3193 : P := certify 2270377793 32 3 [b0,b0,b0,b0,b0,b0,b7,b16,b3192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3194 : P := certify 111949 17 2 [b0,b0,b1,b7,b407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3195 : P := certify 444649 19 11 [b0,b0,b0,b1,b20,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3196 : P := certify 14741 14 2 [b0,b0,b2,b4,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3197 : P := certify 294821 19 2 [b0,b0,b2,b3196] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3198 : P := certify 589643 20 2 [b0,b3197] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3199 : P := certify 7549 13 2 [b0,b0,b1,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3200 : P := certify 8893 14 5 [b0,b0,b1,b1,b5,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3201 : P := certify 11243 14 5 [b0,b3,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3202 : P := certify 20149 15 2 [b0,b0,b1,b8,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3203 : P := certify 197441 18 6 [b0,b0,b0,b0,b0,b0,b2,b295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3204 : P := certify 15768033143 34 5 [b0,b50,b39,b3203] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3205 : P := certify 62869 16 2 [b0,b0,b1,b5,b5,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3206 : P := certify 94803416684681 47 3 [b0,b0,b0,b2,b4,b7,b15,b1893,b3205] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3207 : P := certify 265381 19 14 [b0,b0,b1,b2,b931] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3208 : P := certify 1591755239 31 7 [b0,b377,b3207] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3209 : P := certify 1512348937147247 51 5 [b0,b4,b7,b1683,b3208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3210 : P := certify 24379 15 2 [b0,b1,b6,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3211 : P := certify 38453 16 2 [b0,b0,b452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3212 : P := certify 76907 17 2 [b0,b3211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3213 : P := certify 22149217 25 10 [b0,b0,b0,b0,b0,b1,b1,b3212] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3214 : P := certify 9460375336977361 54 14 [b0,b0,b0,b0,b1,b2,b50,b3210,b3213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3215 : P := certify 15161 14 3 [b0,b0,b0,b2,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3216 : P := certify 37967 16 5 [b0,b56,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3217 : P := certify 987143 20 5 [b0,b5,b3216] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3218 : P := certify 239457200369 38 3 [b0,b0,b0,b0,b3215,b3217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3219 : P := certify 1915657602953 41 3 [b0,b0,b0,b3218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3220 : P := certify 11714054676297299701 64 2 [b0,b0,b1,b2,b2,b4,b6,b22,b3219] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3221 : P := certify 5346950541323960232319657 83 5 [b0,b0,b0,b1,b3,b4,b5,b7,b3220] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3222 : P := certify 3217 12 5 [b0,b0,b0,b0,b1,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3223 : P := certify 12457 14 10 [b0,b0,b0,b1,b1,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3224 : P := certify 23059 15 3 [b0,b1,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3225 : P := certify 113171 17 6 [b0,b2,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3226 : P := certify 169831 18 7 [b0,b1,b1,b1,b2,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3227 : P := certify 12541 14 14 [b0,b0,b1,b2,b4,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3228 : P := certify 1856069 21 2 [b0,b0,b11,b3227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3229 : P := certify 15731 14 2 [b0,b2,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3230 : P := certify 297315901 29 2 [b0,b0,b1,b1,b1,b2,b2,b3,b3229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3231 : P := certify 657001381 30 10 [b0,b0,b1,b2,b3,b6,b7,b9,b94] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3232 : P := certify 25747 15 2 [b0,b1,b3,b1140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3233 : P := certify 2529282293 32 2 [b0,b0,b56,b321,b3232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3234 : P := certify 302123 19 2 [b0,b9,b1656] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3235 : P := certify 20073052121 35 3 [b0,b0,b0,b2,b4,b176,b3234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3236 : P := certify 191227 18 2 [b0,b1,b3,b9,b28] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3237 : P := certify 122078169439 37 3 [b0,b1,b121,b928,b3236] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3238 : P := certify 6229 13 2 [b0,b0,b1,b1,b89] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3239 : P := certify 7687 13 6 [b0,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3240 : P := certify 9431 14 7 [b0,b2,b8,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3241 : P := certify 99257 17 3 [b0,b0,b0,b7,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3242 : P := certify 1845509 21 2 [b0,b0,b3,b7,b629] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3243 : P := certify 3691019 22 2 [b0,b3242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3244 : P := certify 11863 14 3 [b0,b1,b1,b694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3245 : P := certify 10107277 24 2 [b0,b0,b1,b16,b3244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3246 : P := certify 112859 17 2 [b0,b50,b383] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3247 : P := certify 12865927 24 5 [b0,b1,b7,b3246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3248 : P := certify 1127809 21 17 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b4,b19] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3249 : P := certify 9468940004449 44 22 [b0,b0,b0,b0,b0,b1,b7,b873,b3248] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3250 : P := certify 15761 14 3 [b0,b0,b0,b0,b2,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3251 : P := certify 1250413 21 2 [b0,b0,b1,b17,b695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3252 : P := certify 6701 13 2 [b0,b0,b2,b2,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3253 : P := certify 1608241 21 7 [b0,b0,b0,b0,b1,b2,b3252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3254 : P := certify 65328667 26 2 [b0,b1,b5,b193,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3255 : P := certify 19013 15 2 [b0,b0,b3,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3256 : P := certify 49843 16 2 [b0,b1,b1,b1,b5,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3257 : P := certify 104670301 27 11 [b0,b0,b1,b2,b2,b3,b3256] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3258 : P := certify 43649 16 3 [b0,b0,b0,b0,b0,b0,b0,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3259 : P := certify 6566760001 33 11 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b2,b2,b2,b6,b9,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3260 : P := certify 3931 12 2 [b0,b1,b2,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3261 : P := certify 18749 15 2 [b0,b0,b12,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3262 : P := certify 164911 18 3 [b0,b1,b2,b8,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3263 : P := certify 1649111 21 7 [b0,b2,b3262] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3264 : P := certify 68713 17 5 [b0,b0,b0,b1,b3,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3265 : P := certify 79903 17 3 [b0,b1,b1,b8,b227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3266 : P := certify 634569679 30 3 [b0,b1,b1,b8,b86,b2882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3267 : P := certify 47072139617 36 3 [b0,b0,b0,b0,b0,b93,b2515,b408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3268 : P := certify 654931 20 7 [b0,b1,b1,b2,b7,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3269 : P := certify 30126827 25 5 [b0,b8,b3268] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3270 : P := certify 2232578641663 42 5 [b0,b1,b1,b8,b86,b3269] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3271 : P := certify 13859 14 2 [b0,b5,b5,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3272 : P := certify 859259 20 2 [b0,b10,b3271] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3273 : P := certify 166696247 28 5 [b0,b20,b3272] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3274 : P := certify 42166482463639 46 14 [b0,b1,b1,b5,b8,b13,b3273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3275 : P := certify 2099 12 2 [b0,b1865] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3276 : P := certify 6131 13 2 [b0,b2,b1140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3277 : P := certify 153719 18 11 [b0,b176,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3278 : P := certify 73285801 27 33 [b0,b0,b0,b1,b2,b2,b3,b833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3279 : P := certify 6823 13 3 [b0,b1,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3280 : P := certify 2865661 22 6 [b0,b0,b1,b2,b3,b3279] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3281 : P := certify 171939661 28 2 [b0,b0,b1,b2,b3280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3282 : P := certify 117371 17 7 [b0,b2,b4,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3283 : P := certify 362801 19 6 [b0,b0,b0,b0,b2,b2,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3284 : P := certify 85969831 27 6 [b0,b1,b2,b3280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3285 : P := certify 34061 16 2 [b0,b0,b2,b5,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3286 : P := certify 1280789 21 2 [b0,b0,b20,b1369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3287 : P := certify 192118351 28 3 [b0,b1,b2,b2,b3286] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3288 : P := certify 521024967913 39 11 [b0,b0,b0,b1,b23,b3287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3289 : P := certify 2175164223297481396248733 81 5 [b0,b0,b1,b1,b191,b384,b3285,b3288] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3290 : P := certify 11054184582797800455736061107 94 3 [b0,b1,b3,b4,b4,b3289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3291 : P := certify 37991 16 7 [b0,b2,b9,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3292 : P := certify 75983 17 5 [b0,b3291] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3293 : P := certify 190699 18 2 [b0,b1,b11,b195] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3294 : P := certify 154826229713 38 5 [b0,b0,b0,b0,b3,b4,b694,b3293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3295 : P := certify 309652459427 39 2 [b0,b3294] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3296 : P := certify 273399736511044418098908817 88 10 [b0,b0,b0,b0,b1,b1,b13,b17,b121,b29,b3292,b3295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3297 : P := certify 1786393878363164227858270210279 101 3 [b0,b1,b1,b1,b4,b4,b3296] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3298 : P := certify 70621 17 6 [b0,b0,b1,b2,b4,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3299 : P := certify 29851 15 2 [b0,b1,b2,b2,b122] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3300 : P := certify 3044803 22 5 [b0,b1,b6,b3299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3301 : P := certify 18649457 25 3 [b0,b0,b0,b0,b3,b50,b1286] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3302 : P := certify 1697 11 3 [b0,b0,b0,b0,b0,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3303 : P := certify 16921 15 17 [b0,b0,b0,b1,b1,b2,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3304 : P := certify 210365628463 38 3 [b0,b1,b1,b4,b11,b3302,b3303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3305 : P := certify 1262193770779 41 2 [b0,b1,b3304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3306 : P := certify 30187 15 5 [b0,b1,b1,b1,b5,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3307 : P := certify 619256119 30 3 [b0,b1,b5,b32,b3306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3308 : P := certify 3937230404603 42 5 [b0,b4,b6,b6,b3307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3309 : P := certify 16747 15 2 [b0,b1,b786] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3310 : P := certify 164845544137 38 5 [b0,b0,b0,b1,b3,b5,b1639,b3309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3311 : P := certify 9561041559947 44 2 [b0,b9,b3310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3312 : P := certify 67733 17 2 [b0,b0,b3,b56,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3313 : P := certify 8127961 23 17 [b0,b0,b0,b1,b2,b3312] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3314 : P := certify 48767767 26 5 [b0,b1,b3313] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3315 : P := certify 99995282631947 47 2 [b0,b5,b6,b426,b3314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3316 : P := certify 38977 16 5 [b0,b0,b0,b0,b0,b0,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3317 : P := certify 110532535681 37 11 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b3,b29,b3316] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3318 : P := certify 33909171296217181 55 2 [b0,b0,b1,b2,b319,b3317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3319 : P := certify 35311 16 11 [b0,b1,b2,b4,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3320 : P := certify 223002433 28 5 [b0,b0,b0,b0,b0,b0,b1,b1,b126,b740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3321 : P := certify 44896351 26 3 [b0,b1,b2,b2,b9,b2503] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3322 : P := certify 538756213 30 2 [b0,b0,b1,b3321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3323 : P := certify 1184767 21 3 [b0,b1,b4,b9,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3324 : P := certify 5449928201 33 6 [b0,b0,b0,b2,b2,b8,b3323] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3325 : P := certify 826069 20 2 [b0,b0,b1,b8,b56,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3326 : P := certify 796753463329 40 7 [b0,b0,b0,b0,b0,b1,b1,b6,b252,b3325] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3327 : P := certify 21277 15 6 [b0,b0,b1,b1,b1,b252] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3328 : P := certify 15532211 24 2 [b0,b2,b50,b3327] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3329 : P := certify 1146277171801 41 7 [b0,b0,b0,b1,b1,b2,b2,b56,b3328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3330 : P := certify 6781 13 2 [b0,b0,b1,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3331 : P := certify 18433 15 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3332 : P := certify 24841 15 14 [b0,b0,b0,b1,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3333 : P := certify 5712713 23 3 [b0,b0,b0,b258,b372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3334 : P := certify 1584577 21 15 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b3,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3335 : P := certify 15845771 24 2 [b0,b2,b3334] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3336 : P := certify 15601 14 23 [b0,b0,b0,b0,b1,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3337 : P := certify 93607 17 3 [b0,b1,b3336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3338 : P := certify 150332843 28 2 [b0,b4,b50,b3337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3339 : P := certify 299731 19 2 [b0,b1,b2,b20,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3340 : P := certify 3596773 22 2 [b0,b0,b1,b3339] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3341 : P := certify 302128933 29 2 [b0,b0,b1,b3,b3340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3342 : P := certify 12421 14 7 [b0,b0,b1,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3343 : P := certify 69499 17 3 [b0,b1,b1,b1,b1,b1,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3344 : P := certify 45013 16 2 [b0,b0,b1,b4,b4,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3345 : P := certify 180053 18 2 [b0,b0,b3344] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3346 : P := certify 6211 13 2 [b0,b1,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3347 : P := certify 135721 18 7 [b0,b0,b0,b1,b1,b2,b5,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3348 : P := certify 66947 17 2 [b0,b4,b6,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3349 : P := certify 1205047 21 3 [b0,b1,b1,b3348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3350 : P := certify 18944890940537 45 3 [b0,b0,b0,b4,b4,b22,b359,b3349] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3351 : P := certify 128311 17 7 [b0,b1,b2,b3,b5,b13] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3352 : P := certify 8468527 24 5 [b0,b1,b4,b3351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3353 : P := certify 246247 18 3 [b0,b1,b3,b4,b5,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3354 : P := certify 30781 15 2 [b0,b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3355 : P := certify 175897 18 10 [b0,b0,b0,b1,b1,b3,b336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3356 : P := certify 522061 19 6 [b0,b0,b1,b2,b3,b4,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3357 : P := certify 209267 18 2 [b0,b7,b1372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3358 : P := certify 28878847 25 3 [b0,b1,b8,b3357] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3359 : P := certify 3740221981231 42 13 [b0,b1,b2,b3,b8,b13,b719,b2907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3360 : P := certify 15391 14 12 [b0,b1,b1,b1,b1,b2,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3361 : P := certify 261031 18 11 [b0,b1,b2,b3,b4,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3362 : P := certify 93617891 27 2 [b0,b2,b13,b27,b1007] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3363 : P := certify 2657 12 3 [b0,b0,b0,b0,b0,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3364 : P := certify 3894703 22 3 [b0,b1,b3,b13,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3365 : P := certify 5569 13 13 [b0,b0,b0,b0,b0,b0,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3366 : P := certify 51457561 26 34 [b0,b0,b0,b1,b2,b3,b4,b3365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3367 : P := certify 18211 15 7 [b0,b1,b2,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3368 : P := certify 7151459701 33 10 [b0,b0,b1,b2,b2,b3,b4,b6,b3367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3369 : P := certify 83151337 27 5 [b0,b0,b0,b1,b12,b252,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3370 : P := certify 76831835389 37 22 [b0,b0,b1,b3,b4,b3369] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3371 : P := certify 42589 16 2 [b0,b0,b1,b1,b3,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3372 : P := certify 61643 16 2 [b0,b3,b3,b6,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3373 : P := certify 404378081 29 3 [b0,b0,b0,b0,b0,b2,b56,b3372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3374 : P := certify 2129 12 3 [b0,b0,b0,b0,b3,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3375 : P := certify 4259 13 2 [b0,b3374] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3376 : P := certify 131101 18 17 [b0,b0,b1,b2,b2,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3377 : P := certify 146833 18 10 [b0,b0,b0,b0,b1,b3,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3378 : P := certify 160969 18 11 [b0,b0,b0,b1,b7,b242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3379 : P := certify 7331 13 2 [b0,b2,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3380 : P := certify 43987 16 2 [b0,b1,b3379] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3381 : P := certify 175949 18 2 [b0,b0,b3380] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3382 : P := certify 160465489 28 17 [b0,b0,b0,b0,b1,b7,b3381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3383 : P := certify 275415303169 39 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b7,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3384 : P := certify 14951 14 19 [b0,b2,b2,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3385 : P := certify 16097 14 3 [b0,b0,b0,b0,b0,b307] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3386 : P := certify 48479 16 7 [b0,b2552] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3387 : P := certify 65551 17 6 [b0,b1,b2,b2,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3388 : P := certify 73417 17 10 [b0,b0,b0,b1,b3,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3389 : P := certify 4036961 22 3 [b0,b0,b0,b0,b0,b2,b8,b1411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3390 : P := certify 1951 11 3 [b0,b1,b2,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3391 : P := certify 6450007 23 3 [b0,b1,b7,b9,b3390] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3392 : P := certify 64500071 26 11 [b0,b2,b3391] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3393 : P := certify 1884103651 31 15 [b0,b1,b1,b2,b2,b4,b5,b7,b8,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3394 : P := certify 6043 13 5 [b0,b1,b7,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3395 : P := certify 616387 20 2 [b0,b1,b6,b3394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3396 : P := certify 345767385170491 49 7 [b0,b1,b2,b8,b29,b1255,b3395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3397 : P := certify 2473813 22 2 [b0,b0,b1,b1,b4,b180] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3398 : P := certify 1098372973 31 5 [b0,b0,b1,b11,b3397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3399 : P := certify 2646507710984041 52 13 [b0,b0,b0,b1,b1,b1,b2,b8,b20,b3398] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3400 : P := certify 8389 14 6 [b0,b0,b1,b1,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3401 : P := certify 8713 14 5 [b0,b0,b0,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3402 : P := certify 36709 16 2 [b0,b0,b1,b3,b7,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3403 : P := certify 672827 20 2 [b0,b3,b4,b6,b124] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3404 : P := certify 14015431 24 6 [b0,b1,b1,b1,b1,b2,b4,b4,b4,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3405 : P := certify 151871210317 38 2 [b0,b0,b1,b1,b3,b12,b3404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3406 : P := certify 642013 20 5 [b0,b0,b1,b3,b1328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3407 : P := certify 47543 16 5 [b0,b4,b924] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3408 : P := certify 1141033 21 5 [b0,b0,b0,b1,b3407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3409 : P := certify 86441846292623 47 5 [b0,b47,b3406,b3408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3410 : P := certify 816547 20 3 [b0,b1,b8,b15,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3411 : P := certify 218834597 28 2 [b0,b0,b93,b3410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3412 : P := certify 153733 18 2 [b0,b0,b1,b8,b858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3413 : P := certify 4611991 23 3 [b0,b1,b2,b3412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3414 : P := certify 38316421229 36 2 [b0,b0,b10,b93,b3413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3415 : P := certify 12041 14 3 [b0,b0,b0,b2,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3416 : P := certify 21467 15 2 [b0,b2334] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3417 : P := certify 2024111 21 11 [b0,b2,b4,b2076] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3418 : P := certify 19333 15 2 [b0,b0,b1,b1,b1,b86] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3419 : P := certify 48912491 26 10 [b0,b2,b4,b8,b3418] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3420 : P := certify 19603 15 2 [b0,b1,b1,b1,b1,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3421 : P := certify 45008489 26 6 [b0,b0,b0,b3,b56,b3420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3422 : P := certify 415878438361 39 17 [b0,b0,b0,b1,b2,b3,b4,b3421] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3423 : P := certify 2341 12 7 [b0,b0,b1,b1,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3424 : P := certify 51503 16 5 [b0,b4,b3423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3425 : P := certify 3630105520141 42 6 [b0,b0,b1,b2,b4,b299,b275,b3424] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3426 : P := certify 8527 14 5 [b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3427 : P := certify 27763 15 3 [b0,b1,b3,b351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3428 : P := certify 42169 16 11 [b0,b0,b0,b1,b3,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3429 : P := certify 331937 19 3 [b0,b0,b0,b0,b0,b4,b8,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3430 : P := certify 17621871457 35 10 [b0,b0,b0,b0,b0,b1,b3,b17,b3429] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3431 : P := certify 207939219181 38 2 [b0,b0,b1,b2,b3,b4,b3421] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3432 : P := certify 41738101 26 6 [b0,b0,b1,b2,b2,b8,b8,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3433 : P := certify 86573 17 2 [b0,b0,b8,b566] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3434 : P := certify 3539 12 2 [b0,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3435 : P := certify 49547 16 2 [b0,b3,b3434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3436 : P := certify 35178371 26 2 [b0,b2,b16,b3435] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3437 : P := certify 559969309579 40 2 [b0,b1,b3,b36,b3436] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3438 : P := certify 6971617904258551 53 6 [b0,b1,b2,b2,b18,b3437] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3439 : P := certify 298155615151735514647163 78 2 [b0,b5,b7,b3433,b3438] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3440 : P := certify 134304196845099262572814573351 97 29 [b0,b1,b1,b2,b2,b3,b4,b5,b3439] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3441 : P := certify 425899 19 2 [b0,b1,b1,b1,b1,b4,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3442 : P := certify 77563 17 2 [b0,b1,b1,b10,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3443 : P := certify 40022509 26 2 [b0,b0,b1,b12,b3442] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3444 : P := certify 34261 16 2 [b0,b0,b1,b2,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3445 : P := certify 235989769 28 13 [b0,b0,b0,b1,b3,b56,b3444] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3446 : P := certify 388178491 29 10 [b0,b1,b2,b3,b3,b179,b223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3447 : P := certify 29078814248401 45 26 [b0,b0,b0,b0,b1,b2,b2,b3,b6,b134,b651] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3448 : P := certify 5651 13 2 [b0,b2,b2,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3449 : P := certify 22159 15 6 [b0,b1,b1,b946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3450 : P := certify 18191 15 29 [b0,b2,b6,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3451 : P := certify 36383 16 5 [b0,b3450] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3452 : P := certify 72767 17 5 [b0,b3451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3453 : P := certify 144779 18 2 [b0,b126,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3454 : P := certify 363841 19 17 [b0,b0,b0,b0,b0,b0,b1,b2,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3455 : P := certify 86113 17 5 [b0,b0,b0,b0,b0,b1,b1,b5,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3456 : P := certify 108643 17 5 [b0,b1,b7,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3457 : P := certify 7830118297 33 5 [b0,b0,b0,b1,b1,b3,b4,b5,b3456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3458 : P := certify 36650387593 36 5 [b0,b0,b0,b1,b1,b3,b5,b7,b11,b50,b22] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3459 : P := certify 5302306226370307681801 73 11 [b0,b0,b0,b1,b1,b1,b2,b2,b3,b5,b11,b50,b22,b3458] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3460 : P := certify 74821 17 6 [b0,b0,b1,b2,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3461 : P := certify 97213 17 5 [b0,b0,b1,b1295] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3462 : P := certify 32234893 25 2 [b0,b0,b1,b9,b29,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3463 : P := certify 15417089899 34 2 [b0,b1,b3,b359,b500,b1113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3464 : P := certify 150224123975857 48 5 [b0,b0,b0,b0,b1,b3,b9,b3463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3465 : P := certify 9771241 24 37 [b0,b0,b0,b1,b2,b21,b223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3466 : P := certify 106967521 27 7 [b0,b0,b0,b0,b0,b1,b1,b1,b2,b4,b422] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3467 : P := certify 241013919380468530991 68 7 [b0,b2,b3465,b3224,b3466] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3468 : P := certify 16117447 24 23 [b0,b1,b9,b29,b368] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3469 : P := certify 75112061987929 47 11 [b0,b0,b0,b1,b3,b9,b3463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3470 : P := certify 28019 15 2 [b0,b1296] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3471 : P := certify 2241521 22 3 [b0,b0,b0,b0,b2,b3470] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3472 : P := certify 15774318495889 44 11 [b0,b0,b0,b0,b1,b87,b441,b3471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3473 : P := certify 36123189355585811 56 2 [b0,b2,b31,b3472] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3474 : P := certify 5297 13 3 [b0,b0,b0,b0,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3475 : P := certify 156157 18 6 [b0,b0,b1,b3,b4,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3476 : P := certify 1217537 21 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b9,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3477 : P := certify 4372759 23 19 [b0,b1,b1,b1,b5,b3238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3478 : P := certify 78079 17 12 [b0,b1,b3,b4,b5,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3479 : P := certify 115201 17 23 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3480 : P := certify 617401 20 13 [b0,b0,b0,b1,b1,b2,b2,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3481 : P := certify 1348206751 31 3 [b0,b1,b1,b2,b2,b2,b4,b7,b13,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3482 : P := certify 292231 19 11 [b0,b1,b1,b2,b6,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3483 : P := certify 388667231 29 14 [b0,b2,b3,b7,b3482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b3484 : P := certify 13861369826299351 54 3 [b0,b1,b1,b2,b2,b56,b1064,b3483] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass521 : Run 521 169411865133839586338687707303949306250812481081574196549119301568921845618885755575476825284696333969764887600563188334124143854043728630597180842603057940985520684468321335465235881735340062303503344385890326201694950154151925269014929187698068925651828043734798873130175815926339270544102827925952122924020294032386273013519873616990710879669506496994904855030431540316834913249035854873188975271583439102906350960640000000000000000 531 339118274452181462088931538996812956959134869307639296128236781434827798736453469593168690023065156985511838941257815474893292115463479250350760558649121614208323111508340562843573641018624893639293803140658215616712523522033465239097925157431396969031814637334183232813093379515569686375231536499095945000997319779925959978597020616873485098070199599593377222260528650054501944977060199423708909621692462217192475197440000000000000000000000000 :=
  sound [
    ([(b0,110),(b1,33),(b2,16),(b3,22),(b4,7),(b5,8),(b6,5),(b7,7),(b8,4),(b9,2),(b10,6),(b11,3),(b12,1),(b13,1),(b14,1),(b15,3),(b16,1),(b17,2),(b18,1),(b19,3),(b20,1),(b21,1),(b22,1),(b23,1),(b24,1),(b25,1),(b26,1),(b27,1),(b28,1),(b29,1),(b30,1),(b31,1),(b32,1),(b33,1),(b34,2),(b35,1),(b36,1),(b37,1),(b38,1),(b39,1),(b40,1),(b42,1),(b43,1),(b44,1),(b45,1),(b46,1),(b48,1),(b49,1),(b51,1),(b52,1),(b55,1),(b57,1),(b58,1),(b59,1),(b60,1),(b61,1),(b62,1),(b64,1),(b66,1),(b70,1),(b72,1),(b74,1),(b76,1),(b77,1),(b78,1),(b79,1),(b80,1),(b82,1),(b85,1),(b88,1),(b90,1),(b92,1),(b97,1),(b102,1),(b109,1),(b120,1)],9),
    ([(b0,138),(b1,46),(b2,28),(b3,22),(b4,11),(b5,10),(b6,6),(b7,7),(b8,5),(b9,1),(b10,2),(b11,1),(b12,1),(b13,4),(b14,2),(b47,1),(b15,2),(b93,2),(b50,1),(b17,1),(b18,2),(b121,2),(b22,1),(b25,1),(b26,2),(b86,1),(b41,1),(b122,1),(b30,1),(b31,1),(b123,1),(b124,1),(b125,1),(b33,3),(b127,1),(b128,1),(b129,1),(b40,1),(b130,1),(b131,1),(b132,1),(b133,1),(b134,1),(b45,1),(b135,1),(b46,1),(b136,1),(b137,1),(b140,1),(b141,1),(b142,1),(b144,1),(b145,1),(b146,1),(b147,1),(b148,1),(b150,1),(b151,1),(b154,1),(b155,1),(b156,1),(b158,1),(b160,1),(b162,1),(b163,1),(b165,1),(b168,1),(b169,1),(b170,1),(b174,1),(b178,1),(b189,1)],9),
    ([(b0,117),(b1,39),(b2,22),(b3,23),(b4,10),(b5,12),(b6,2),(b7,6),(b8,3),(b9,1),(b10,2),(b11,3),(b56,1),(b12,1),(b13,4),(b47,1),(b15,2),(b16,1),(b50,2),(b17,1),(b19,2),(b20,1),(b71,1),(b21,1),(b22,1),(b23,1),(b86,1),(b41,1),(b124,1),(b190,1),(b34,1),(b179,1),(b191,1),(b36,1),(b129,1),(b37,2),(b38,1),(b192,1),(b65,1),(b194,1),(b195,1),(b143,1),(b196,1),(b197,1),(b198,1),(b199,1),(b200,2),(b137,1),(b201,1),(b140,1),(b202,1),(b55,1),(b203,1),(b204,1),(b205,1),(b206,1),(b62,1),(b207,1),(b209,1),(b210,1),(b212,1),(b214,1),(b215,1),(b216,1),(b217,1),(b220,1),(b222,1),(b226,1),(b229,1),(b233,1),(b178,1),(b109,1),(b241,1)],9),
    ([(b0,118),(b1,45),(b2,23),(b3,11),(b4,10),(b5,9),(b6,7),(b7,8),(b8,1),(b9,1),(b10,3),(b56,2),(b12,5),(b13,3),(b14,2),(b15,1),(b16,2),(b50,1),(b18,2),(b20,2),(b25,1),(b26,1),(b41,1),(b227,2),(b31,1),(b124,1),(b33,1),(b34,1),(b242,1),(b128,1),(b129,1),(b192,1),(b243,1),(b244,1),(b245,1),(b246,1),(b247,1),(b248,1),(b134,1),(b249,1),(b250,1),(b49,1),(b251,1),(b253,1),(b255,1),(b256,1),(b257,1),(b260,1),(b261,1),(b262,1),(b263,1),(b265,1),(b203,1),(b266,1),(b147,1),(b267,1),(b268,1),(b269,1),(b271,1),(b272,1),(b273,1),(b72,1),(b274,1),(b277,1),(b280,1),(b281,1),(b283,1),(b285,1),(b286,1),(b287,1),(b226,1),(b291,1),(b174,1),(b294,1),(b297,1),(b304,1)],9),
    ([(b0,151),(b1,53),(b2,17),(b3,13),(b4,8),(b5,9),(b6,7),(b7,6),(b8,5),(b9,2),(b10,3),(b11,3),(b56,2),(b12,2),(b13,1),(b14,2),(b47,1),(b15,2),(b17,1),(b18,1),(b20,1),(b121,1),(b22,1),(b24,2),(b27,1),(b288,1),(b41,1),(b252,1),(b30,1),(b237,1),(b138,1),(b87,1),(b305,1),(b179,1),(b191,1),(b129,1),(b228,1),(b307,1),(b38,1),(b65,2),(b308,1),(b310,1),(b311,1),(b312,1),(b313,1),(b314,1),(b48,1),(b254,1),(b316,1),(b49,1),(b317,1),(b318,1),(b319,1),(b320,1),(b322,1),(b323,1),(b325,1),(b266,1),(b326,1),(b327,1),(b328,1),(b329,1),(b330,1),(b332,1),(b333,1),(b334,1),(b335,1),(b338,1),(b72,1),(b339,1),(b341,1),(b281,1),(b344,1),(b345,1),(b222,1),(b349,1),(b350,1),(b353,1),(b355,1),(b358,1),(b364,1)],9),
    ([(b0,174),(b1,54),(b2,15),(b3,18),(b4,8),(b5,11),(b6,4),(b7,9),(b8,2),(b9,3),(b10,1),(b11,4),(b56,3),(b14,1),(b93,2),(b50,1),(b17,3),(b20,1),(b121,1),(b21,1),(b22,2),(b23,1),(b25,1),(b26,1),(b28,2),(b94,1),(b41,1),(b126,1),(b30,1),(b31,2),(b123,2),(b125,1),(b365,1),(b179,1),(b129,1),(b366,1),(b367,1),(b368,1),(b228,1),(b308,1),(b245,1),(b369,1),(b370,1),(b247,1),(b371,1),(b372,1),(b312,1),(b373,1),(b316,1),(b374,1),(b317,1),(b376,1),(b377,1),(b378,1),(b379,1),(b255,1),(b380,1),(b381,1),(b382,1),(b384,1),(b261,1),(b326,1),(b385,1),(b386,1),(b388,1),(b389,1),(b330,1),(b333,1),(b268,1),(b390,1),(b391,1),(b392,1),(b393,1),(b394,1),(b395,1),(b398,1),(b399,1),(b401,1),(b405,1),(b406,1),(b409,1),(b411,1),(b415,1)],9),
    ([(b0,151),(b1,55),(b2,21),(b3,20),(b4,11),(b5,7),(b6,5),(b7,8),(b8,2),(b9,4),(b10,7),(b11,2),(b56,2),(b13,2),(b14,2),(b47,1),(b15,2),(b93,1),(b16,2),(b17,2),(b18,1),(b19,1),(b20,1),(b22,1),(b24,1),(b27,1),(b176,1),(b28,2),(b86,1),(b41,1),(b126,1),(b237,1),(b31,1),(b123,1),(b32,1),(b87,1),(b305,1),(b36,1),(b37,1),(b67,1),(b366,1),(b368,1),(b416,1),(b65,1),(b245,1),(b369,1),(b417,1),(b247,1),(b418,1),(b419,1),(b420,1),(b421,1),(b249,1),(b422,1),(b423,1),(b424,1),(b352,1),(b425,1),(b426,1),(b427,1),(b428,1),(b429,1),(b430,1),(b431,1),(b432,1),(b325,1),(b433,1),(b435,1),(b436,1),(b437,1),(b438,1),(b439,1),(b440,1),(b443,1),(b444,1),(b395,1),(b445,1),(b450,1),(b455,1),(b459,1),(b464,1)],9),
    ([(b0,158),(b1,58),(b2,22),(b3,18),(b4,6),(b5,11),(b6,6),(b7,7),(b8,3),(b9,3),(b11,3),(b56,3),(b12,3),(b14,1),(b47,1),(b15,2),(b93,2),(b17,1),(b19,1),(b20,2),(b71,1),(b121,1),(b21,1),(b23,2),(b24,1),(b26,1),(b27,2),(b28,1),(b29,1),(b30,1),(b31,1),(b138,1),(b292,1),(b33,1),(b34,1),(b36,1),(b127,1),(b129,2),(b228,1),(b38,1),(b39,1),(b465,1),(b351,1),(b369,1),(b417,1),(b149,1),(b278,1),(b466,1),(b143,1),(b467,1),(b419,1),(b371,1),(b312,1),(b379,1),(b468,1),(b319,1),(b469,1),(b470,1),(b472,1),(b430,1),(b473,1),(b58,1),(b474,1),(b475,1),(b329,1),(b476,1),(b477,1),(b479,1),(b391,1),(b392,1),(b482,1),(b393,1),(b394,1),(b483,1),(b484,1),(b486,1),(b488,1),(b415,1),(b492,1),(b498,1)],9),
    ([(b0,149),(b1,38),(b2,20),(b3,14),(b4,5),(b5,7),(b6,4),(b7,3),(b8,4),(b9,3),(b10,3),(b11,3),(b12,2),(b13,4),(b14,2),(b15,2),(b17,1),(b18,1),(b19,1),(b20,1),(b121,1),(b23,1),(b25,1),(b26,3),(b27,1),(b28,1),(b288,1),(b94,1),(b41,1),(b227,1),(b122,1),(b31,2),(b32,1),(b292,1),(b34,1),(b36,1),(b37,1),(b67,1),(b366,1),(b499,1),(b39,1),(b500,1),(b230,1),(b149,1),(b278,1),(b98,1),(b501,1),(b502,1),(b374,1),(b503,1),(b377,1),(b423,1),(b318,1),(b140,1),(b504,1),(b505,1),(b506,1),(b257,1),(b507,1),(b508,1),(b433,1),(b437,1),(b509,1),(b510,1),(b511,1),(b513,1),(b444,1),(b514,1),(b515,1),(b217,1),(b518,1),(b520,1),(b521,1),(b450,1),(b524,1),(b294,1),(b455,1),(b529,1),(b535,1)],9),
    ([(b0,131),(b1,47),(b2,33),(b3,19),(b4,9),(b5,6),(b6,3),(b7,8),(b8,2),(b10,5),(b11,2),(b56,1),(b12,2),(b14,1),(b16,1),(b17,1),(b18,2),(b20,3),(b71,2),(b121,1),(b21,1),(b23,1),(b26,2),(b359,1),(b176,1),(b94,1),(b89,1),(b41,2),(b29,1),(b30,1),(b31,1),(b306,1),(b32,1),(b87,1),(b446,1),(b305,1),(b365,1),(b34,2),(b36,1),(b127,1),(b129,1),(b67,1),(b367,1),(b65,1),(b308,1),(b195,1),(b278,1),(b420,1),(b536,1),(b224,1),(b537,1),(b249,1),(b538,1),(b48,1),(b539,1),(b540,1),(b541,1),(b542,1),(b543,1),(b544,1),(b473,1),(b265,1),(b58,1),(b474,1),(b203,1),(b545,1),(b546,1),(b59,1),(b476,1),(b479,1),(b438,1),(b547,1),(b548,1),(b155,1),(b78,1),(b549,1),(b550,1),(b551,1),(b552,1),(b554,1),(b556,1),(b349,1),(b559,1),(b561,1),(b565,1)],9)]
    521 169411865133839586338687707303949306250812481081574196549119301568921845618885755575476825284696333969764887600563188334124143854043728630597180842603057940985520684468321335465235881735340062303503344385890326201694950154151925269014929187698068925651828043734798873130175815926339270544102827925952122924020294032386273013519873616990710879669506496994904855030431540316834913249035854873188975271583439102906350960640000000000000000 531 339118274452181462088931538996812956959134869307639296128236781434827798736453469593168690023065156985511838941257815474893292115463479250350760558649121614208323111508340562843573641018624893639293803140658215616712523522033465239097925157431396969031814637334183232813093379515569686375231536499095945000997319779925959978597020616873485098070199599593377222260528650054501944977060199423708909621692462217192475197440000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass531 : Run 531 339118274452181462088931538996812956959134869307639296128236781434827798736453469593168690023065156985511838941257815474893292115463479250350760558649121614208323111508340562843573641018624893639293803140658215616712523522033465239097925157431396969031814637334183232813093379515569686375231536499095945000997319779925959978597020616873485098070199599593377222260528650054501944977060199423708909621692462217192475197440000000000000000000000000 541 687598310372701766330254463310405683873182438226453926482940880765119073036188700504739377644224995173756603747890538253574946864942423331143425994436694998654054315633331987824107691920536652228314738786746057557812054624034869506001395283380895633837210158170242278691545851938784461696226556389990468695151876472363925859244812531819504820232815744514281334142475142594382645192408574561534473471584168953725342316884414955520000000000000000000000000 :=
  sound [
    ([(b0,166),(b1,46),(b2,25),(b3,22),(b4,7),(b5,4),(b6,4),(b7,8),(b8,5),(b9,3),(b10,3),(b11,3),(b56,2),(b12,3),(b14,3),(b93,2),(b50,2),(b17,3),(b19,1),(b20,1),(b121,2),(b23,1),(b24,2),(b27,2),(b28,1),(b126,1),(b227,3),(b122,2),(b29,1),(b31,1),(b138,1),(b124,1),(b125,1),(b305,1),(b34,1),(b179,1),(b191,1),(b275,1),(b129,1),(b375,1),(b38,1),(b192,1),(b308,1),(b500,1),(b230,1),(b480,1),(b110,1),(b566,1),(b567,1),(b133,1),(b568,1),(b569,1),(b570,1),(b49,1),(b539,1),(b571,1),(b52,1),(b572,1),(b202,1),(b141,1),(b573,1),(b55,1),(b574,1),(b342,1),(b575,1),(b576,1),(b578,1),(b329,1),(b477,1),(b580,1),(b581,1),(b582,1),(b583,1),(b585,1),(b586,1),(b587,1),(b588,1),(b589,1),(b405,1),(b593,1),(b596,1),(b168,1),(b597,1)],9),
    ([(b0,138),(b1,42),(b2,30),(b3,15),(b4,4),(b5,9),(b6,3),(b7,4),(b8,5),(b9,1),(b10,1),(b11,3),(b56,1),(b12,3),(b13,2),(b14,3),(b15,1),(b16,2),(b17,4),(b18,1),(b20,1),(b121,1),(b22,1),(b24,1),(b25,1),(b26,1),(b359,1),(b176,1),(b28,2),(b89,1),(b86,1),(b252,1),(b122,1),(b446,1),(b125,1),(b67,1),(b368,1),(b598,1),(b375,1),(b499,1),(b38,1),(b599,1),(b295,1),(b197,1),(b600,1),(b312,1),(b249,1),(b250,1),(b601,1),(b602,1),(b200,1),(b377,1),(b137,1),(b423,1),(b201,1),(b603,1),(b604,1),(b381,1),(b146,1),(b605,1),(b508,1),(b606,1),(b607,1),(b205,1),(b329,1),(b330,1),(b608,1),(b609,1),(b438,1),(b611,1),(b613,1),(b614,1),(b615,1),(b215,1),(b216,1),(b619,1),(b621,1),(b220,1),(b622,1),(b178,1),(b634,1)],9),
    ([(b0,138),(b1,49),(b2,32),(b3,13),(b4,10),(b5,5),(b6,6),(b7,4),(b8,1),(b9,4),(b10,2),(b11,3),(b12,2),(b13,2),(b14,1),(b15,1),(b17,1),(b121,1),(b21,1),(b25,1),(b26,1),(b27,1),(b359,1),(b176,1),(b126,1),(b227,1),(b29,1),(b30,1),(b31,1),(b124,1),(b32,1),(b87,1),(b125,1),(b35,1),(b127,1),(b366,2),(b307,1),(b38,1),(b192,2),(b244,1),(b500,1),(b635,1),(b247,1),(b134,1),(b636,1),(b637,1),(b638,1),(b45,1),(b316,1),(b377,1),(b640,1),(b52,1),(b641,1),(b643,1),(b319,1),(b430,1),(b644,1),(b647,1),(b330,1),(b648,1),(b477,1),(b271,1),(b272,1),(b651,1),(b652,1),(b286,1),(b653,1),(b654,1),(b226,1),(b229,1),(b657,1),(b661,1),(b670,1),(b241,1)],9),
    ([(b0,149),(b1,45),(b2,19),(b3,15),(b4,10),(b5,1),(b6,2),(b7,7),(b8,3),(b9,3),(b10,2),(b11,1),(b56,1),(b12,1),(b13,3),(b14,1),(b15,3),(b93,2),(b19,1),(b20,1),(b22,1),(b23,1),(b25,1),(b26,1),(b176,2),(b28,1),(b288,1),(b86,1),(b126,1),(b122,1),(b34,1),(b191,1),(b275,1),(b489,1),(b65,1),(b308,1),(b230,1),(b671,1),(b149,1),(b247,2),(b672,1),(b254,1),(b673,1),(b374,1),(b674,1),(b253,1),(b379,1),(b675,1),(b676,1),(b508,1),(b266,1),(b677,1),(b72,1),(b678,1),(b341,1),(b680,1),(b484,1),(b681,1),(b281,1),(b283,1),(b285,1),(b486,1),(b684,1),(b217,1),(b686,1),(b690,1),(b693,1),(b229,1),(b697,1),(b702,1),(b304,1),(b241,1)],9),
    ([(b0,151),(b1,45),(b2,16),(b3,15),(b4,7),(b5,2),(b6,5),(b7,5),(b8,3),(b9,2),(b10,3),(b56,2),(b12,3),(b13,4),(b14,1),(b15,1),(b16,2),(b17,2),(b18,1),(b121,1),(b24,1),(b25,1),(b176,1),(b94,1),(b89,1),(b41,1),(b122,1),(b30,1),(b31,1),(b306,1),(b32,1),(b125,1),(b33,1),(b34,2),(b35,1),(b37,1),(b67,2),(b485,1),(b65,1),(b310,1),(b703,1),(b466,1),(b134,1),(b420,1),(b249,1),(b45,1),(b317,1),(b376,1),(b253,1),(b140,1),(b541,1),(b506,1),(b704,1),(b507,1),(b705,1),(b707,1),(b265,1),(b266,1),(b326,1),(b60,1),(b328,1),(b332,1),(b708,1),(b709,1),(b711,1),(b547,1),(b70,1),(b713,1),(b651,1),(b714,1),(b281,1),(b283,1),(b285,1),(b344,1),(b551,1),(b350,1),(b716,1),(b718,1),(b353,1),(b561,1),(b364,1),(b304,1)],9),
    ([(b0,167),(b1,46),(b2,22),(b3,25),(b4,9),(b5,10),(b6,5),(b7,4),(b8,1),(b9,3),(b10,3),(b11,5),(b12,3),(b13,2),(b14,2),(b15,2),(b93,1),(b16,1),(b17,1),(b71,1),(b21,1),(b23,1),(b24,2),(b27,1),(b41,1),(b31,1),(b123,1),(b33,1),(b365,1),(b191,1),(b129,1),(b367,1),(b368,1),(b228,1),(b499,1),(b555,1),(b39,1),(b65,1),(b245,1),(b110,1),(b310,1),(b567,1),(b134,1),(b371,1),(b719,1),(b224,1),(b312,1),(b317,1),(b720,1),(b572,1),(b319,1),(b141,1),(b146,1),(b203,1),(b326,1),(b388,1),(b328,1),(b332,1),(b721,1),(b390,1),(b391,1),(b651,1),(b392,1),(b723,1),(b725,1),(b393,1),(b394,1),(b398,1),(b344,1),(b589,1),(b409,1),(b411,1),(b168,1),(b350,1),(b353,1),(b597,1),(b364,1),(b415,1)],9),
    ([(b0,142),(b1,41),(b2,20),(b3,21),(b4,7),(b5,11),(b6,4),(b7,3),(b8,4),(b9,2),(b10,4),(b11,5),(b56,1),(b12,3),(b13,1),(b14,2),(b47,1),(b15,2),(b93,1),(b17,2),(b18,1),(b19,1),(b20,1),(b21,1),(b23,1),(b24,2),(b26,1),(b176,1),(b41,1),(b31,1),(b123,1),(b315,1),(b446,1),(b33,1),(b726,1),(b191,1),(b129,2),(b37,1),(b67,1),(b366,1),(b368,2),(b38,1),(b65,1),(b195,1),(b247,1),(b197,1),(b727,1),(b49,1),(b374,1),(b200,1),(b52,1),(b728,1),(b424,1),(b427,1),(b381,2),(b257,1),(b575,1),(b729,1),(b204,1),(b388,1),(b205,1),(b730,1),(b437,1),(b390,1),(b439,1),(b731,1),(b443,1),(b444,1),(b398,1),(b615,1),(b215,1),(b216,1),(b732,1),(b621,1),(b409,1),(b411,1),(b220,1),(b734,1),(b735,1),(b450,1),(b738,1),(b294,1)],9),
    ([(b0,123),(b1,51),(b2,20),(b3,18),(b4,11),(b5,10),(b6,7),(b7,6),(b8,6),(b10,9),(b11,1),(b56,2),(b12,6),(b14,1),(b47,1),(b15,2),(b93,3),(b19,1),(b20,3),(b121,1),(b23,1),(b25,1),(b27,3),(b28,1),(b94,1),(b86,1),(b41,1),(b29,1),(b31,1),(b87,1),(b305,1),(b34,1),(b36,1),(b129,1),(b39,1),(b244,1),(b161,1),(b671,1),(b635,1),(b417,1),(b739,1),(b466,1),(b43,1),(b420,1),(b526,1),(b740,1),(b602,1),(b48,1),(b741,1),(b424,1),(b427,1),(b381,1),(b742,1),(b743,1),(b146,1),(b744,1),(b473,1),(b745,1),(b59,1),(b433,1),(b510,1),(b479,1),(b438,1),(b439,1),(b747,1),(b271,1),(b272,1),(b443,1),(b155,1),(b76,1),(b748,1),(b78,1),(b749,1),(b652,1),(b286,1),(b85,1),(b349,1),(b751,1),(b755,1),(b758,1)],9),
    ([(b0,154),(b1,43),(b2,26),(b3,11),(b4,5),(b5,7),(b6,3),(b7,7),(b8,3),(b9,5),(b10,1),(b11,1),(b56,2),(b12,1),(b14,2),(b15,1),(b93,1),(b16,1),(b50,1),(b17,1),(b18,2),(b20,2),(b71,1),(b24,1),(b25,1),(b26,2),(b27,2),(b28,1),(b122,1),(b29,1),(b30,1),(b237,2),(b315,1),(b124,1),(b87,1),(b125,1),(b726,1),(b35,1),(b36,1),(b37,2),(b590,1),(b38,1),(b39,1),(b230,1),(b245,1),(b417,1),(b195,1),(b566,1),(b311,1),(b133,1),(b143,1),(b536,1),(b312,1),(b254,1),(b759,1),(b760,1),(b761,1),(b145,1),(b55,1),(b762,1),(b763,1),(b58,1),(b745,1),(b204,1),(b59,1),(b764,1),(b765,1),(b333,1),(b767,1),(b477,1),(b768,1),(b677,1),(b268,1),(b769,1),(b770,1),(b582,1),(b771,1),(b78,1),(b772,1),(b341,1),(b549,1),(b773,1),(b776,1),(b405,1),(b777,1),(b778,1),(b779,1),(b783,1),(b455,1)],9),
    ([(b0,191),(b1,48),(b2,29),(b3,10),(b4,10),(b5,11),(b6,8),(b7,11),(b8,3),(b9,3),(b10,8),(b11,3),(b56,1),(b12,4),(b13,1),(b14,2),(b47,1),(b93,2),(b16,2),(b50,3),(b17,1),(b20,1),(b71,1),(b22,3),(b25,1),(b26,2),(b28,2),(b89,2),(b41,3),(b31,1),(b315,1),(b124,1),(b87,2),(b63,1),(b191,1),(b129,2),(b366,1),(b499,1),(b295,1),(b351,1),(b671,1),(b194,1),(b370,1),(b278,1),(b133,1),(b784,1),(b312,1),(b785,1),(b786,1),(b376,1),(b318,1),(b787,1),(b140,1),(b352,1),(b788,1),(b789,1),(b790,1),(b791,1),(b707,1),(b508,1),(b792,1),(b325,1),(b263,1),(b474,1),(b793,1),(b476,1),(b794,1),(b797,1),(b582,1),(b799,1),(b801,1),(b803,1),(b806,1),(b808,1),(b778,1),(b812,1),(b814,1)],9)]
    531 339118274452181462088931538996812956959134869307639296128236781434827798736453469593168690023065156985511838941257815474893292115463479250350760558649121614208323111508340562843573641018624893639293803140658215616712523522033465239097925157431396969031814637334183232813093379515569686375231536499095945000997319779925959978597020616873485098070199599593377222260528650054501944977060199423708909621692462217192475197440000000000000000000000000 541 687598310372701766330254463310405683873182438226453926482940880765119073036188700504739377644224995173756603747890538253574946864942423331143425994436694998654054315633331987824107691920536652228314738786746057557812054624034869506001395283380895633837210158170242278691545851938784461696226556389990468695151876472363925859244812531819504820232815744514281334142475142594382645192408574561534473471584168953725342316884414955520000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass541 : Run 541 687598310372701766330254463310405683873182438226453926482940880765119073036188700504739377644224995173756603747890538253574946864942423331143425994436694998654054315633331987824107691920536652228314738786746057557812054624034869506001395283380895633837210158170242278691545851938784461696226556389990468695151876472363925859244812531819504820232815744514281334142475142594382645192408574561534473471584168953725342316884414955520000000000000000000000000 551 1611975859579332453973723189166044032773802658025900925755217582553610793517421594014582254701294966115444506873277349670394401964556004031382505106749142401051231363996188498887145496644296115655153129092670902182017373477399771205772417084012480119396214002526655720924638410014578436097281676501869400083125726955886637100918578653837011740515842301299070039144722012436125420124437738650655591916443405698175076770447550489053953147365490688000000000000000000 :=
  sound [
    ([(b0,176),(b1,54),(b2,25),(b3,22),(b4,6),(b5,9),(b6,5),(b7,4),(b8,3),(b10,4),(b11,3),(b56,4),(b12,3),(b14,1),(b15,2),(b16,3),(b50,1),(b18,1),(b20,1),(b121,2),(b21,2),(b24,1),(b25,1),(b26,1),(b27,1),(b176,1),(b28,1),(b41,3),(b227,2),(b138,1),(b315,1),(b124,1),(b33,1),(b365,1),(b34,2),(b336,1),(b129,1),(b67,1),(b366,1),(b228,1),(b407,1),(b485,1),(b295,1),(b53,1),(b130,1),(b161,1),(b245,1),(b480,1),(b246,1),(b311,1),(b466,1),(b815,1),(b43,1),(b816,1),(b817,1),(b51,1),(b787,1),(b818,1),(b319,1),(b819,1),(b820,1),(b430,1),(b821,1),(b266,1),(b822,1),(b823,1),(b433,1),(b824,1),(b825,1),(b826,1),(b510,1),(b827,1),(b829,1),(b830,1),(b831,1),(b76,1),(b82,1),(b281,1),(b832,1),(b834,1),(b836,1),(b840,1),(b845,1),(b846,1)],9),
    ([(b0,129),(b1,46),(b2,16),(b3,17),(b4,16),(b5,7),(b6,2),(b7,3),(b8,7),(b9,2),(b10,1),(b11,4),(b56,3),(b12,2),(b13,1),(b14,3),(b47,1),(b93,3),(b16,1),(b50,1),(b17,1),(b19,1),(b20,1),(b121,2),(b21,2),(b23,1),(b24,1),(b25,1),(b26,1),(b176,1),(b28,1),(b86,2),(b29,1),(b237,1),(b31,1),(b125,1),(b33,1),(b34,1),(b726,1),(b39,1),(b295,1),(b149,1),(b247,1),(b847,1),(b134,1),(b421,1),(b536,1),(b848,1),(b313,1),(b316,1),(b849,1),(b374,1),(b317,1),(b137,1),(b201,1),(b352,1),(b604,1),(b141,1),(b733,1),(b850,1),(b744,1),(b58,1),(b822,1),(b745,1),(b326,1),(b851,1),(b330,1),(b609,1),(b509,1),(b273,1),(b852,1),(b854,1),(b857,1),(b859,1),(b862,1),(b863,1),(b622,1),(b865,1),(b297,1),(b178,1),(b459,1),(b868,1),(b871,1)],9),
    ([(b0,168),(b1,62),(b2,13),(b3,11),(b4,7),(b5,6),(b6,2),(b7,7),(b8,5),(b9,3),(b10,2),(b11,3),(b56,1),(b12,1),(b13,3),(b14,2),(b93,3),(b17,1),(b18,1),(b20,1),(b121,2),(b21,1),(b22,2),(b24,1),(b25,2),(b26,1),(b288,1),(b86,1),(b41,1),(b126,1),(b30,2),(b31,1),(b123,1),(b315,1),(b124,1),(b32,1),(b125,1),(b33,2),(b365,1),(b129,1),(b368,1),(b590,1),(b499,1),(b192,1),(b218,1),(b65,1),(b308,1),(b351,1),(b642,1),(b197,1),(b420,2),(b637,1),(b200,1),(b872,1),(b641,1),(b201,1),(b425,1),(b873,1),(b874,1),(b744,2),(b474,1),(b205,1),(b648,1),(b875,1),(b876,1),(b335,1),(b877,1),(b338,1),(b878,1),(b880,1),(b215,1),(b883,1),(b884,1),(b220,1),(b168,1),(b226,1),(b887,1),(b892,1),(b492,1),(b895,1),(b898,1)],9),
    ([(b0,139),(b1,49),(b2,24),(b3,18),(b4,8),(b5,7),(b6,8),(b7,7),(b8,3),(b9,1),(b11,1),(b56,2),(b12,5),(b13,3),(b14,1),(b15,1),(b17,3),(b19,2),(b22,1),(b26,1),(b41,2),(b227,1),(b29,1),(b31,1),(b33,1),(b34,2),(b129,1),(b67,1),(b590,2),(b416,1),(b599,1),(b244,1),(b500,1),(b157,1),(b369,1),(b466,1),(b346,1),(b501,1),(b899,1),(b900,1),(b901,1),(b378,1),(b201,1),(b140,1),(b103,1),(b902,1),(b146,1),(b744,1),(b903,1),(b904,1),(b905,1),(b59,1),(b389,1),(b61,1),(b906,1),(b907,1),(b908,1),(b272,1),(b72,1),(b748,1),(b286,1),(b588,1),(b910,1),(b216,1),(b911,1),(b518,1),(b913,1),(b918,1),(b921,1),(b923,1),(b927,1),(b935,1)],9),
    ([(b0,148),(b1,33),(b2,21),(b3,10),(b4,10),(b5,6),(b6,4),(b7,9),(b8,4),(b9,1),(b10,2),(b11,2),(b56,3),(b12,1),(b13,2),(b14,2),(b15,2),(b16,3),(b50,1),(b17,1),(b20,2),(b71,1),(b121,1),(b23,1),(b24,1),(b27,2),(b359,2),(b176,1),(b86,1),(b41,2),(b29,1),(b237,1),(b306,2),(b124,1),(b125,1),(b33,1),(b191,1),(b36,1),(b612,1),(b37,1),(b38,1),(b39,1),(b858,1),(b308,1),(b244,1),(b312,1),(b936,1),(b937,1),(b938,1),(b423,1),(b140,1),(b141,1),(b940,1),(b256,1),(b941,1),(b676,1),(b942,1),(b474,1),(b546,1),(b943,1),(b944,1),(b945,1),(b765,1),(b947,1),(b440,1),(b271,1),(b948,1),(b678,1),(b341,1),(b950,1),(b82,1),(b613,1),(b395,1),(b952,1),(b953,1),(b955,1),(b684,1),(b957,1),(b959,1),(b962,1),(b965,1),(b455,1),(b973,1)],9),
    ([(b0,135),(b1,50),(b2,14),(b3,12),(b4,5),(b5,3),(b6,2),(b7,6),(b8,6),(b9,7),(b10,2),(b11,3),(b12,6),(b13,2),(b14,1),(b15,1),(b93,3),(b16,1),(b50,1),(b17,5),(b20,1),(b71,1),(b121,2),(b23,1),(b24,1),(b25,1),(b26,1),(b27,1),(b176,1),(b94,1),(b227,1),(b122,1),(b30,2),(b306,1),(b87,1),(b125,1),(b33,1),(b63,1),(b34,1),(b336,1),(b35,1),(b129,2),(b366,1),(b499,1),(b485,2),(b38,1),(b599,1),(b130,1),(b500,1),(b369,1),(b247,1),(b278,1),(b132,1),(b43,1),(b419,1),(b134,1),(b536,1),(b135,1),(b314,1),(b422,1),(b254,1),(b673,1),(b849,2),(b200,1),(b376,1),(b318,1),(b469,1),(b470,1),(b974,1),(b975,1),(b266,1),(b976,1),(b476,1),(b148,1),(b438,1),(b155,1),(b76,1),(b977,1),(b978,1),(b281,1),(b588,1),(b486,1),(b979,1),(b980,1),(b984,1),(b988,1),(b995,1)],9),
    ([(b0,159),(b1,50),(b2,20),(b3,19),(b4,6),(b5,6),(b6,10),(b7,11),(b8,3),(b9,1),(b10,5),(b11,3),(b12,1),(b13,1),(b15,1),(b93,1),(b16,1),(b50,3),(b18,1),(b20,1),(b121,1),(b22,1),(b24,1),(b25,1),(b26,2),(b27,1),(b94,2),(b41,1),(b126,1),(b125,1),(b190,1),(b292,1),(b33,1),(b365,1),(b34,1),(b36,1),(b67,1),(b590,1),(b465,1),(b192,1),(b65,1),(b500,1),(b245,2),(b194,1),(b698,1),(b199,1),(b816,1),(b135,1),(b682,1),(b849,1),(b317,1),(b234,1),(b996,1),(b387,1),(b201,1),(b997,1),(b761,1),(b998,1),(b55,1),(b507,1),(b999,1),(b904,1),(b326,1),(b1000,1),(b1001,1),(b148,1),(b437,1),(b477,1),(b1003,1),(b510,1),(b1004,1),(b268,1),(b334,1),(b769,1),(b1005,1),(b1006,1),(b613,1),(b776,1),(b1011,1),(b735,1),(b1015,1),(b1019,1),(b1021,1),(b1026,1)],9),
    ([(b0,164),(b1,43),(b2,26),(b3,17),(b4,11),(b5,10),(b6,4),(b7,7),(b8,2),(b9,1),(b10,3),(b11,2),(b56,3),(b12,2),(b13,3),(b14,4),(b93,2),(b16,1),(b50,2),(b18,1),(b20,2),(b71,1),(b121,1),(b24,1),(b26,1),(b176,1),(b94,1),(b41,2),(b126,1),(b29,1),(b123,1),(b124,1),(b125,1),(b34,2),(b191,1),(b36,1),(b368,1),(b465,1),(b40,1),(b218,1),(b500,1),(b671,1),(b194,1),(b480,1),(b739,1),(b419,1),(b727,1),(b536,1),(b224,1),(b1027,1),(b135,1),(b785,1),(b539,1),(b1028,1),(b202,1),(b1029,1),(b508,1),(b325,1),(b999,1),(b1030,1),(b1031,1),(b59,1),(b1032,1),(b148,1),(b1033,1),(b509,1),(b1034,1),(b827,1),(b747,1),(b1035,1),(b1037,1),(b1038,1),(b78,1),(b801,1),(b1039,1),(b588,1),(b1043,1),(b1045,1),(b1046,1),(b1047,1),(b1015,1),(b1048,1),(b1051,1)],9),
    ([(b0,155),(b1,49),(b2,28),(b3,15),(b4,9),(b5,8),(b6,5),(b7,9),(b8,7),(b9,2),(b10,4),(b11,3),(b56,3),(b12,4),(b13,4),(b14,1),(b15,2),(b93,2),(b16,2),(b17,3),(b19,1),(b20,1),(b71,1),(b121,1),(b22,1),(b24,1),(b25,2),(b26,1),(b27,1),(b176,1),(b41,1),(b29,1),(b124,1),(b87,1),(b292,1),(b34,1),(b37,1),(b309,1),(b590,1),(b375,1),(b441,1),(b321,1),(b308,1),(b351,1),(b194,1),(b370,1),(b195,1),(b662,1),(b133,1),(b642,1),(b143,1),(b1052,1),(b1053,1),(b249,1),(b250,1),(b1054,1),(b318,1),(b1055,1),(b140,1),(b352,1),(b788,1),(b1056,1),(b141,1),(b791,1),(b760,1),(b1029,1),(b821,1),(b1058,1),(b1059,1),(b1060,1),(b204,1),(b1061,1),(b793,1),(b438,1),(b876,1),(b1062,1),(b1063,1),(b1065,1),(b1067,1),(b799,1),(b583,1),(b613,1),(b1069,1),(b1070,1),(b1047,1),(b1074,1)],9),
    ([(b0,162),(b1,50),(b2,30),(b3,22),(b4,8),(b5,11),(b6,5),(b7,4),(b8,2),(b9,6),(b10,5),(b11,1),(b12,5),(b14,4),(b47,1),(b15,3),(b93,2),(b16,1),(b17,2),(b18,2),(b20,2),(b71,1),(b21,1),(b23,1),(b25,1),(b26,1),(b359,1),(b176,2),(b28,1),(b126,1),(b31,1),(b87,1),(b33,1),(b305,1),(b365,1),(b34,1),(b590,1),(b489,1),(b307,1),(b441,1),(b321,1),(b500,1),(b247,1),(b815,1),(b134,1),(b568,1),(b1053,1),(b1075,1),(b601,1),(b1076,1),(b422,1),(b200,1),(b1077,1),(b872,1),(b786,1),(b51,1),(b423,2),(b52,1),(b319,1),(b744,1),(b1078,1),(b676,1),(b575,1),(b203,1),(b905,1),(b745,1),(b1079,1),(b1080,1),(b61,1),(b207,1),(b477,1),(b1081,1),(b1082,1),(b877,1),(b651,1),(b678,1),(b158,1),(b832,1),(b1084,1),(b911,1),(b684,1),(b233,1),(b1087,1)],9)]
    541 687598310372701766330254463310405683873182438226453926482940880765119073036188700504739377644224995173756603747890538253574946864942423331143425994436694998654054315633331987824107691920536652228314738786746057557812054624034869506001395283380895633837210158170242278691545851938784461696226556389990468695151876472363925859244812531819504820232815744514281334142475142594382645192408574561534473471584168953725342316884414955520000000000000000000000000 551 1611975859579332453973723189166044032773802658025900925755217582553610793517421594014582254701294966115444506873277349670394401964556004031382505106749142401051231363996188498887145496644296115655153129092670902182017373477399771205772417084012480119396214002526655720924638410014578436097281676501869400083125726955886637100918578653837011740515842301299070039144722012436125420124437738650655591916443405698175076770447550489053953147365490688000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass551 : Run 551 1611975859579332453973723189166044032773802658025900925755217582553610793517421594014582254701294966115444506873277349670394401964556004031382505106749142401051231363996188498887145496644296115655153129092670902182017373477399771205772417084012480119396214002526655720924638410014578436097281676501869400083125726955886637100918578653837011740515842301299070039144722012436125420124437738650655591916443405698175076770447550489053953147365490688000000000000000000 561 4533498002890957463826388834944120515169281987307694543530498066252967467567218389997282861360443575562544702044703814338218842590568117330544340155099889960655849914587285918871949582056939821361880093594360541984951762956802901331726896231217400713161292431650209770569068570557409504279609175135714757291530446300793057405323867330127870166113589763950957597356430869077751619548355366320044277505719277776095620572994006388184439222312113681574211354624000000000000000 :=
  sound [
    ([(b0,137),(b1,55),(b2,18),(b3,22),(b4,6),(b5,6),(b6,6),(b7,8),(b8,2),(b9,3),(b10,3),(b11,1),(b12,3),(b13,2),(b14,2),(b47,1),(b15,2),(b93,2),(b50,1),(b17,2),(b18,1),(b24,1),(b25,1),(b27,1),(b359,1),(b176,1),(b28,2),(b288,1),(b86,1),(b30,1),(b31,1),(b315,1),(b299,2),(b87,1),(b125,1),(b33,1),(b34,1),(b336,1),(b191,2),(b35,1),(b858,1),(b465,1),(b65,1),(b308,1),(b500,1),(b247,1),(b466,1),(b899,1),(b45,2),(b135,1),(b602,1),(b49,1),(b374,1),(b137,1),(b318,1),(b1088,1),(b760,1),(b1089,1),(b941,1),(b942,1),(b260,1),(b508,1),(b999,1),(b433,1),(b148,1),(b1090,1),(b1091,1),(b210,1),(b862,1),(b1092,1),(b277,1),(b395,1),(b1093,1),(b1095,1),(b1097,1),(b1099,1),(b1015,1),(b178,1),(b1107,1),(b661,1),(b1110,1)],9),
    ([(b0,131),(b1,43),(b2,19),(b3,15),(b4,8),(b5,5),(b6,3),(b7,7),(b8,4),(b9,1),(b10,3),(b11,6),(b56,3),(b12,5),(b13,5),(b14,2),(b15,1),(b17,2),(b18,1),(b20,1),(b71,1),(b121,1),(b22,2),(b24,1),(b27,1),(b176,1),(b126,1),(b30,1),(b306,1),(b124,1),(b365,1),(b242,1),(b35,1),(b129,1),(b67,1),(b228,1),(b489,1),(b38,1),(b39,2),(b192,1),(b194,1),(b369,1),(b466,1),(b419,1),(b420,1),(b881,1),(b786,1),(b137,1),(b1111,1),(b1112,1),(b1113,1),(b1114,1),(b1115,1),(b1029,1),(b430,1),(b1116,1),(b58,1),(b475,1),(b329,1),(b509,1),(b1117,1),(b1118,1),(b1119,1),(b482,1),(b483,1),(b1120,1),(b1121,1),(b1122,1),(b1123,1),(b588,1),(b1124,1),(b217,1),(b226,1),(b1047,1),(b1128,1),(b1131,1),(b1133,1),(b697,1),(b178,1),(b1139,1)],9),
    ([(b0,173),(b1,36),(b2,22),(b3,19),(b4,10),(b5,7),(b6,7),(b7,4),(b8,3),(b9,4),(b10,2),(b11,3),(b56,4),(b12,3),(b13,1),(b14,2),(b47,1),(b15,4),(b93,2),(b16,2),(b17,1),(b19,1),(b121,2),(b22,1),(b25,1),(b27,1),(b176,1),(b28,1),(b288,1),(b41,1),(b252,1),(b29,1),(b31,3),(b124,1),(b125,1),(b292,1),(b336,1),(b36,1),(b275,1),(b129,1),(b37,1),(b67,1),(b367,1),(b485,1),(b441,1),(b39,1),(b416,1),(b192,1),(b321,1),(b1140,1),(b308,1),(b351,1),(b500,1),(b149,1),(b131,1),(b134,1),(b536,1),(b1053,1),(b570,1),(b502,1),(b503,1),(b377,1),(b423,1),(b140,1),(b352,1),(b381,1),(b791,1),(b1141,1),(b705,1),(b265,1),(b1134,1),(b576,1),(b60,1),(b1142,1),(b1143,1),(b1144,1),(b66,1),(b70,1),(b651,1),(b1145,1),(b72,1),(b155,1),(b581,1),(b799,1),(b80,1),(b583,1),(b613,1),(b395,1),(b587,1),(b1149,1),(b1151,1),(b226,1),(b1153,1)],9),
    ([(b0,156),(b1,49),(b2,47),(b3,21),(b4,11),(b5,6),(b6,4),(b7,7),(b8,5),(b9,4),(b10,3),(b11,2),(b56,2),(b12,2),(b13,1),(b14,2),(b47,1),(b15,1),(b93,1),(b16,1),(b17,2),(b19,1),(b121,1),(b21,1),(b25,3),(b26,2),(b176,2),(b94,1),(b126,1),(b122,1),(b29,1),(b30,1),(b123,1),(b299,1),(b87,2),(b125,1),(b33,1),(b34,2),(b179,1),(b191,1),(b127,1),(b129,1),(b555,1),(b38,1),(b65,1),(b500,1),(b369,1),(b1154,1),(b110,1),(b247,1),(b81,1),(b419,1),(b682,1),(b1155,1),(b601,1),(b539,1),(b51,1),(b201,1),(b202,1),(b1156,1),(b319,1),(b55,1),(b257,1),(b605,1),(b1157,1),(b474,1),(b266,1),(b1158,1),(b1159,1),(b608,1),(b333,1),(b154,1),(b1160,1),(b72,1),(b611,1),(b859,1),(b484,1),(b281,1),(b803,1),(b1161,1),(b1165,1),(b294,1),(b1168,1),(b1169,1)],9),
    ([(b0,176),(b1,53),(b2,20),(b3,22),(b4,9),(b5,9),(b6,6),(b7,7),(b8,3),(b9,2),(b10,3),(b11,4),(b56,1),(b12,2),(b13,4),(b14,1),(b47,1),(b15,2),(b93,2),(b50,1),(b17,1),(b121,1),(b25,2),(b359,1),(b176,1),(b28,1),(b41,1),(b227,1),(b122,1),(b30,1),(b87,1),(b125,1),(b292,1),(b305,1),(b36,1),(b129,1),(b368,1),(b375,1),(b192,1),(b65,1),(b308,1),(b739,1),(b466,1),(b143,1),(b43,1),(b636,1),(b637,1),(b312,1),(b250,1),(b1155,1),(b48,1),(b374,1),(b317,1),(b140,1),(b1170,1),(b141,1),(b506,1),(b1171,1),(b676,1),(b1174,1),(b432,1),(b326,1),(b823,1),(b1175,1),(b825,1),(b438,1),(b76,1),(b339,1),(b678,1),(b1176,1),(b484,1),(b588,1),(b85,1),(b684,1),(b349,1),(b1178,1),(b1182,1),(b1183,1),(b1185,1),(b1188,1),(b1193,1)],9),
    ([(b0,134),(b1,37),(b2,18),(b3,17),(b4,7),(b5,10),(b6,6),(b7,6),(b8,1),(b9,3),(b10,3),(b11,3),(b56,3),(b12,2),(b13,3),(b14,2),(b47,1),(b93,3),(b16,1),(b50,2),(b17,2),(b18,1),(b19,1),(b20,2),(b71,1),(b22,3),(b24,1),(b28,2),(b288,1),(b41,1),(b30,1),(b123,1),(b125,2),(b63,1),(b35,1),(b36,1),(b127,1),(b366,1),(b367,2),(b368,1),(b228,1),(b307,1),(b39,1),(b1140,1),(b308,2),(b369,1),(b420,1),(b373,1),(b1194,1),(b316,1),(b200,1),(b137,1),(b52,1),(b140,1),(b425,1),(b850,1),(b145,1),(b506,1),(b382,1),(b575,1),(b203,1),(b905,1),(b385,1),(b59,1),(b386,1),(b330,1),(b477,1),(b273,1),(b852,1),(b1196,1),(b78,1),(b613,1),(b1198,1),(b405,1),(b1199,1),(b1202,1),(b217,1),(b1205,1),(b865,1),(b297,1),(b178,1),(b1207,1),(b871,1)],9),
    ([(b0,167),(b1,64),(b2,20),(b3,10),(b4,7),(b5,7),(b6,5),(b7,4),(b8,2),(b9,6),(b10,1),(b11,3),(b56,1),(b12,2),(b13,1),(b14,2),(b15,1),(b93,1),(b16,2),(b50,1),(b19,1),(b22,4),(b26,2),(b176,1),(b288,1),(b86,3),(b126,2),(b31,2),(b124,2),(b87,1),(b33,2),(b36,1),(b129,1),(b37,1),(b67,1),(b367,2),(b590,1),(b228,1),(b139,1),(b192,1),(b243,1),(b308,2),(b500,1),(b245,1),(b284,1),(b417,1),(b195,1),(b703,1),(b133,1),(b642,1),(b44,1),(b1208,1),(b249,1),(b1209,1),(b602,1),(b49,1),(b759,1),(b318,1),(b1210,1),(b1211,1),(b1212,1),(b1115,1),(b146,1),(b430,1),(b941,1),(b431,1),(b508,1),(b265,1),(b58,1),(b1213,1),(b204,1),(b1214,1),(b268,1),(b875,1),(b1215,1),(b876,1),(b335,1),(b338,1),(b444,1),(b1216,1),(b77,1),(b1123,1),(b217,1),(b226,1),(b1219,1),(b887,1),(b892,1),(b1223,1)],9),
    ([(b0,147),(b1,38),(b2,22),(b3,20),(b4,6),(b5,7),(b6,8),(b7,7),(b8,3),(b9,1),(b10,8),(b11,4),(b56,2),(b12,5),(b13,3),(b14,2),(b15,3),(b16,1),(b50,1),(b17,2),(b18,1),(b20,2),(b71,1),(b22,1),(b23,1),(b24,1),(b25,2),(b26,2),(b176,1),(b41,1),(b126,1),(b29,1),(b31,3),(b315,1),(b33,2),(b365,1),(b726,1),(b35,1),(b36,1),(b128,1),(b129,1),(b367,2),(b499,1),(b38,1),(b308,1),(b157,1),(b149,1),(b247,1),(b516,1),(b42,1),(b43,1),(b467,1),(b727,1),(b1208,1),(b1189,1),(b728,1),(b378,1),(b468,1),(b319,1),(b381,1),(b146,1),(b325,1),(b473,1),(b265,1),(b474,1),(b729,1),(b59,1),(b389,1),(b1224,1),(b61,1),(b150,1),(b906,1),(b66,1),(b72,1),(b76,1),(b1226,1),(b78,1),(b549,1),(b1227,1),(b910,1),(b732,1),(b1095,1),(b913,1),(b738,1),(b1228,1),(b1232,1)],9),
    ([(b0,148),(b1,32),(b2,34),(b3,12),(b4,11),(b5,14),(b6,11),(b7,9),(b8,2),(b9,2),(b10,1),(b11,5),(b56,5),(b12,4),(b13,1),(b14,5),(b93,2),(b50,2),(b17,1),(b121,1),(b23,1),(b25,1),(b27,1),(b359,1),(b41,1),(b227,1),(b122,1),(b30,1),(b237,2),(b124,1),(b87,1),(b125,1),(b33,1),(b305,1),(b34,1),(b179,1),(b191,1),(b129,1),(b38,1),(b218,1),(b308,1),(b157,1),(b133,1),(b196,1),(b526,1),(b1233,1),(b1208,1),(b1234,1),(b312,1),(b115,1),(b45,1),(b682,1),(b938,1),(b374,1),(b318,1),(b787,1),(b140,1),(b425,1),(b379,1),(b1235,1),(b742,1),(b542,1),(b940,1),(b543,1),(b257,1),(b474,1),(b905,1),(b943,1),(b1236,1),(b509,1),(b829,1),(b582,1),(b950,1),(b549,1),(b1120,1),(b82,1),(b1238,1),(b1239,1),(b1241,1),(b1242,1),(b169,1),(b1244,1),(b751,1),(b488,1),(b294,1)],9),
    ([(b0,139),(b1,38),(b2,23),(b3,22),(b4,10),(b5,9),(b6,5),(b7,6),(b8,7),(b9,5),(b10,3),(b11,3),(b56,2),(b12,2),(b13,1),(b15,2),(b93,2),(b16,2),(b50,1),(b17,2),(b18,1),(b19,1),(b20,2),(b121,1),(b21,1),(b23,2),(b24,2),(b25,1),(b176,1),(b28,1),(b227,2),(b29,1),(b30,1),(b237,1),(b32,1),(b87,1),(b446,1),(b33,1),(b365,1),(b191,1),(b129,1),(b366,1),(b38,1),(b39,1),(b599,1),(b218,1),(b243,1),(b295,1),(b308,1),(b671,1),(b247,1),(b577,1),(b311,1),(b739,1),(b98,1),(b143,1),(b134,1),(b420,1),(b312,1),(b249,1),(b48,1),(b422,1),(b1245,1),(b352,1),(b1246,1),(b1247,1),(b1248,1),(b941,1),(b975,1),(b59,1),(b330,1),(b1249,1),(b1252,1),(b513,1),(b582,1),(b1254,1),(b772,1),(b1256,1),(b212,1),(b1258,1),(b832,1),(b1259,1),(b349,1),(b1261,1),(b735,1),(b988,1),(b995,1)],9)]
    551 1611975859579332453973723189166044032773802658025900925755217582553610793517421594014582254701294966115444506873277349670394401964556004031382505106749142401051231363996188498887145496644296115655153129092670902182017373477399771205772417084012480119396214002526655720924638410014578436097281676501869400083125726955886637100918578653837011740515842301299070039144722012436125420124437738650655591916443405698175076770447550489053953147365490688000000000000000000 561 4533498002890957463826388834944120515169281987307694543530498066252967467567218389997282861360443575562544702044703814338218842590568117330544340155099889960655849914587285918871949582056939821361880093594360541984951762956802901331726896231217400713161292431650209770569068570557409504279609175135714757291530446300793057405323867330127870166113589763950957597356430869077751619548355366320044277505719277776095620572994006388184439222312113681574211354624000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass561 : Run 561 4533498002890957463826388834944120515169281987307694543530498066252967467567218389997282861360443575562544702044703814338218842590568117330544340155099889960655849914587285918871949582056939821361880093594360541984951762956802901331726896231217400713161292431650209770569068570557409504279609175135714757291530446300793057405323867330127870166113589763950957597356430869077751619548355366320044277505719277776095620572994006388184439222312113681574211354624000000000000000 571 13186516079237036294566144468207708801182922894085039325965827866826611636545646089081557743489889710104230047147845091453198006836997291380503940922014204022238849451976447755053591079718875277551652662176614024177994564624356074293407194168699401862474248470678075319822319278238573072232252175224505491268134281748196959763007214752672233304972794910155625634897695399027888434243643522172584631392149704096190466842397974965745554074234899475350731714723840000000000000000000000 :=
  sound [
    ([(b0,155),(b1,52),(b2,15),(b3,14),(b4,11),(b5,10),(b6,6),(b7,8),(b8,3),(b9,2),(b10,3),(b11,2),(b56,2),(b12,3),(b13,2),(b14,4),(b47,1),(b93,1),(b16,2),(b50,1),(b17,3),(b18,1),(b19,1),(b20,1),(b71,1),(b121,2),(b21,2),(b23,1),(b24,1),(b25,1),(b26,3),(b27,1),(b41,1),(b126,3),(b124,1),(b87,1),(b125,1),(b33,1),(b305,2),(b366,1),(b39,1),(b465,1),(b40,1),(b192,1),(b65,2),(b295,1),(b308,1),(b245,1),(b671,1),(b417,1),(b278,1),(b83,1),(b312,1),(b313,1),(b316,1),(b234,1),(b137,1),(b318,1),(b996,1),(b387,1),(b319,1),(b381,1),(b542,1),(b543,1),(b266,1),(b545,1),(b330,1),(b1262,1),(b1263,1),(b1004,1),(b268,1),(b947,1),(b747,1),(b269,1),(b440,1),(b877,1),(b1264,1),(b339,1),(b862,1),(b549,1),(b281,1),(b1266,1),(b405,1),(b953,1),(b957,1),(b1011,1),(b178,1),(b1026,1)],9),
    ([(b0,143),(b1,59),(b2,18),(b3,10),(b4,5),(b5,11),(b6,9),(b7,5),(b8,2),(b9,2),(b10,2),(b11,6),(b12,3),(b13,2),(b14,2),(b15,2),(b93,3),(b16,2),(b50,1),(b17,3),(b20,2),(b121,1),(b21,1),(b22,3),(b23,1),(b24,2),(b25,2),(b26,2),(b28,1),(b94,1),(b41,2),(b126,1),(b227,1),(b29,1),(b30,2),(b124,1),(b87,1),(b305,2),(b365,1),(b191,1),(b275,1),(b37,1),(b366,1),(b489,1),(b38,1),(b40,1),(b192,1),(b130,1),(b195,1),(b143,1),(b568,1),(b727,1),(b1267,1),(b1075,1),(b899,1),(b312,1),(b373,1),(b538,1),(b374,1),(b317,1),(b872,1),(b539,1),(b1028,1),(b423,2),(b201,1),(b319,1),(b760,1),(b470,1),(b320,1),(b574,1),(b744,1),(b384,1),(b1268,1),(b432,1),(b325,1),(b326,1),(b204,1),(b1031,1),(b1269,1),(b1079,1),(b1270,1),(b329,1),(b1082,1),(b548,1),(b582,1),(b1043,1),(b911,1),(b980,1),(b217,1),(b1045,1),(b226,1),(b1275,1)],9),
    ([(b0,156),(b1,48),(b2,33),(b3,14),(b4,8),(b5,11),(b6,7),(b7,9),(b8,2),(b9,1),(b10,3),(b11,7),(b56,2),(b12,3),(b13,1),(b14,3),(b15,4),(b93,2),(b16,4),(b50,3),(b17,4),(b18,1),(b20,5),(b71,1),(b22,1),(b24,1),(b25,1),(b27,1),(b28,1),(b288,1),(b86,1),(b41,2),(b126,1),(b122,1),(b31,2),(b123,1),(b315,1),(b124,1),(b299,1),(b87,1),(b305,1),(b34,1),(b127,1),(b129,1),(b366,1),(b367,1),(b368,1),(b590,1),(b228,1),(b375,1),(b38,1),(b858,1),(b192,1),(b295,1),(b161,1),(b500,2),(b43,1),(b248,1),(b568,1),(b420,1),(b1052,1),(b199,1),(b557,1),(b1276,1),(b374,1),(b786,1),(b377,1),(b423,1),(b318,1),(b1277,1),(b426,1),(b319,1),(b381,1),(b1115,1),(b942,1),(b265,1),(b904,1),(b905,1),(b433,1),(b1278,1),(b438,1),(b72,1),(b1065,1),(b1279,1),(b76,1),(b1093,1),(b1123,1),(b1149,1),(b1281,1),(b1283,1),(b1285,1)],9),
    ([(b0,173),(b1,49),(b2,43),(b3,16),(b4,9),(b5,5),(b6,6),(b7,3),(b8,2),(b9,2),(b10,5),(b11,3),(b56,3),(b12,2),(b15,1),(b93,3),(b50,1),(b17,3),(b18,1),(b19,1),(b20,1),(b121,2),(b25,2),(b26,1),(b27,2),(b176,1),(b28,2),(b41,2),(b252,1),(b29,1),(b30,1),(b31,2),(b306,1),(b87,1),(b125,2),(b365,1),(b726,1),(b179,2),(b336,1),(b129,1),(b489,1),(b407,1),(b247,1),(b466,1),(b420,1),(b312,1),(b402,1),(b422,1),(b1286,1),(b49,1),(b374,1),(b259,1),(b539,1),(b571,1),(b318,1),(b818,1),(b820,1),(b941,1),(b1287,1),(b58,1),(b1158,1),(b1288,1),(b1159,1),(b433,1),(b333,1),(b477,1),(b826,1),(b1289,1),(b1117,1),(b66,1),(b830,1),(b548,1),(b1292,1),(b1293,1),(b395,1),(b88,1),(b653,1),(b593,1),(b168,1),(b1178,1),(b1182,1),(b1185,1),(b1188,1)],9),
    ([(b0,138),(b1,39),(b2,18),(b3,18),(b4,11),(b5,10),(b6,3),(b7,5),(b8,6),(b9,4),(b10,2),(b11,2),(b56,2),(b13,2),(b14,3),(b47,1),(b15,3),(b93,4),(b16,1),(b17,2),(b19,1),(b20,1),(b71,1),(b22,1),(b26,1),(b27,2),(b176,1),(b28,2),(b288,1),(b89,1),(b86,1),(b41,2),(b122,1),(b30,1),(b31,1),(b123,1),(b125,1),(b63,1),(b365,1),(b34,1),(b366,1),(b590,1),(b228,1),(b375,1),(b499,1),(b39,1),(b465,1),(b40,1),(b308,1),(b284,1),(b369,1),(b81,1),(b419,1),(b568,1),(b420,1),(b1294,1),(b536,1),(b600,1),(b46,1),(b672,1),(b1155,1),(b423,1),(b52,1),(b674,1),(b201,1),(b1156,1),(b469,1),(b733,1),(b1295,1),(b430,1),(b676,1),(b508,1),(b575,1),(b1296,1),(b58,1),(b607,1),(b905,1),(b851,1),(b678,1),(b803,1),(b1198,1),(b216,1),(b486,1),(b1199,1),(b1202,1),(b684,1),(b217,1),(b1299,1),(b1205,1),(b1302,1),(b1168,1),(b1169,1)],9),
    ([(b0,157),(b1,55),(b2,32),(b3,16),(b4,6),(b5,6),(b6,1),(b7,6),(b8,5),(b9,6),(b10,3),(b11,2),(b56,2),(b12,3),(b13,4),(b14,2),(b15,3),(b93,1),(b17,2),(b18,2),(b24,2),(b26,1),(b27,2),(b94,1),(b86,1),(b126,1),(b30,2),(b31,3),(b125,3),(b292,1),(b34,1),(b35,1),(b36,1),(b127,1),(b37,2),(b375,1),(b139,1),(b499,2),(b243,1),(b223,1),(b149,1),(b195,1),(b703,2),(b143,1),(b248,1),(b420,1),(b637,1),(b312,1),(b45,1),(b1155,1),(b602,1),(b1210,1),(b1211,1),(b541,1),(b643,1),(b1115,1),(b430,1),(b941,1),(b507,1),(b1174,1),(b265,1),(b58,1),(b1213,1),(b204,1),(b1303,1),(b825,1),(b271,1),(b484,1),(b1123,1),(b776,1),(b287,1),(b1305,1),(b1308,1),(b455,1),(b229,1),(b1193,1),(b241,1)],9),
    ([(b0,137),(b1,41),(b2,18),(b3,17),(b4,4),(b5,10),(b6,4),(b7,5),(b8,5),(b9,2),(b10,6),(b11,2),(b56,2),(b12,4),(b13,6),(b15,1),(b93,1),(b16,1),(b17,1),(b18,2),(b20,1),(b71,3),(b22,3),(b24,1),(b28,1),(b252,1),(b122,1),(b31,1),(b191,1),(b35,1),(b129,1),(b366,1),(b499,1),(b39,1),(b245,1),(b671,1),(b522,1),(b149,1),(b278,1),(b567,1),(b466,1),(b224,1),(b312,1),(b45,1),(b682,1),(b254,1),(b1309,1),(b1310,1),(b253,1),(b381,1),(b506,1),(b1311,1),(b1312,1),(b263,1),(b1296,1),(b203,1),(b475,1),(b904,1),(b476,1),(b509,1),(b268,1),(b66,1),(b482,1),(b483,1),(b801,1),(b283,1),(b285,1),(b588,1),(b1314,1),(b486,1),(b345,1),(b1095,1),(b1316,1),(b1299,1),(b693,1),(b1319,1),(b1207,1),(b304,1),(b1320,1)],9),
    ([(b0,147),(b1,40),(b2,19),(b3,22),(b4,7),(b5,10),(b6,3),(b7,4),(b8,6),(b9,1),(b10,3),(b11,1),(b56,2),(b12,4),(b13,3),(b14,1),(b93,2),(b16,1),(b17,2),(b121,3),(b24,2),(b26,1),(b27,1),(b94,1),(b41,1),(b126,1),(b87,1),(b191,1),(b37,1),(b366,1),(b367,1),(b228,1),(b375,1),(b39,2),(b465,1),(b295,1),(b500,1),(b195,1),(b310,1),(b311,1),(b739,1),(b642,1),(b466,1),(b312,1),(b741,1),(b502,1),(b49,1),(b503,1),(b423,1),(b52,1),(b1212,1),(b1321,1),(b1115,1),(b1322,1),(b507,1),(b821,1),(b325,1),(b204,1),(b328,1),(b332,1),(b1323,1),(b438,1),(b876,1),(b1118,1),(b748,1),(b1120,1),(b613,1),(b344,1),(b1122,1),(b832,1),(b1123,1),(b406,1),(b1324,1),(b1326,1),(b1305,1),(b1330,1),(b170,1),(b1219,1),(b716,1),(b1332,1),(b1128,1),(b1133,1),(b364,1)],9),
    ([(b0,155),(b1,49),(b2,24),(b3,14),(b4,8),(b5,8),(b6,4),(b7,4),(b8,4),(b9,3),(b10,3),(b11,3),(b56,2),(b12,4),(b13,2),(b14,1),(b47,1),(b15,1),(b16,1),(b17,1),(b18,1),(b20,1),(b71,1),(b121,1),(b21,1),(b22,1),(b23,2),(b27,1),(b359,1),(b176,2),(b288,1),(b86,1),(b41,1),(b252,1),(b30,2),(b237,1),(b31,1),(b127,1),(b37,1),(b67,1),(b366,1),(b485,1),(b39,1),(b218,1),(b1140,1),(b500,1),(b131,1),(b195,1),(b247,1),(b418,1),(b467,1),(b1052,1),(b198,1),(b224,1),(b312,1),(b115,1),(b1333,1),(b137,1),(b381,2),(b146,1),(b705,1),(b204,1),(b388,1),(b206,1),(b61,1),(b765,1),(b1143,1),(b435,1),(b477,1),(b66,1),(b390,1),(b723,1),(b1226,1),(b862,1),(b1334,1),(b1335,1),(b832,1),(b776,1),(b1314,1),(b1336,1),(b1338,1),(b1238,1),(b1339,1),(b409,1),(b1241,1),(b1242,1),(b169,1),(b1153,1),(b1340,1),(b178,1)],9),
    ([(b0,147),(b1,60),(b2,24),(b3,18),(b4,11),(b5,13),(b6,4),(b7,6),(b8,2),(b9,3),(b10,7),(b11,2),(b56,1),(b12,1),(b13,2),(b14,1),(b47,2),(b15,4),(b16,1),(b17,1),(b18,1),(b20,1),(b71,1),(b22,1),(b23,1),(b24,2),(b25,1),(b26,2),(b27,2),(b176,2),(b28,1),(b29,1),(b30,1),(b31,1),(b138,1),(b306,1),(b124,1),(b446,1),(b33,1),(b305,2),(b612,1),(b129,1),(b67,1),(b366,1),(b555,1),(b38,1),(b192,1),(b218,1),(b110,1),(b247,1),(b278,1),(b739,1),(b466,1),(b568,1),(b1075,1),(b312,1),(b872,1),(b539,1),(b423,1),(b427,1),(b1341,1),(b1248,1),(b744,1),(b1322,1),(b676,1),(b508,1),(b1342,1),(b1157,1),(b904,1),(b1079,1),(b1236,1),(b438,1),(b1082,1),(b548,1),(b1343,1),(b443,1),(b1344,1),(b155,1),(b678,1),(b1254,1),(b862,1),(b1345,1),(b801,1),(b212,1),(b1258,1),(b1346,1),(b158,1),(b395,1),(b832,1),(b955,1),(b911,1),(b684,1),(b226,1)],9)]
    561 4533498002890957463826388834944120515169281987307694543530498066252967467567218389997282861360443575562544702044703814338218842590568117330544340155099889960655849914587285918871949582056939821361880093594360541984951762956802901331726896231217400713161292431650209770569068570557409504279609175135714757291530446300793057405323867330127870166113589763950957597356430869077751619548355366320044277505719277776095620572994006388184439222312113681574211354624000000000000000 571 13186516079237036294566144468207708801182922894085039325965827866826611636545646089081557743489889710104230047147845091453198006836997291380503940922014204022238849451976447755053591079718875277551652662176614024177994564624356074293407194168699401862474248470678075319822319278238573072232252175224505491268134281748196959763007214752672233304972794910155625634897695399027888434243643522172584631392149704096190466842397974965745554074234899475350731714723840000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass571 : Run 571 13186516079237036294566144468207708801182922894085039325965827866826611636545646089081557743489889710104230047147845091453198006836997291380503940922014204022238849451976447755053591079718875277551652662176614024177994564624356074293407194168699401862474248470678075319822319278238573072232252175224505491268134281748196959763007214752672233304972794910155625634897695399027888434243643522172584631392149704096190466842397974965745554074234899475350731714723840000000000000000000000 581 29755575837560971385683274307615725695803796446649467178482485762137167100577152358845854478442272138516648184529850117281227856644188590226067959565289739959226448318942137449434970870493889393212601230580616987150493888620024933867363431155836684054442292255033897736088819552588483943443657998504943889494347208923360385476581519527771493797996463116264354183320896519254217689630634115366559023667429325240310016480164324356205264973572230918898918581733383208960000000000000000000000000 :=
  sound [
    ([(b0,164),(b1,49),(b2,22),(b3,21),(b4,7),(b5,5),(b6,7),(b7,7),(b8,2),(b9,3),(b10,1),(b11,4),(b56,2),(b12,4),(b14,2),(b47,1),(b15,2),(b93,3),(b16,1),(b50,1),(b17,3),(b19,1),(b20,2),(b71,3),(b22,1),(b24,1),(b25,2),(b27,2),(b359,1),(b288,1),(b41,3),(b29,1),(b30,4),(b31,1),(b306,1),(b299,1),(b125,1),(b35,1),(b612,1),(b129,1),(b37,1),(b67,1),(b366,1),(b368,1),(b375,1),(b499,1),(b485,1),(b39,1),(b858,1),(b218,1),(b321,1),(b500,1),(b245,1),(b369,1),(b698,1),(b466,1),(b143,1),(b467,1),(b419,1),(b568,1),(b1052,1),(b115,1),(b1347,1),(b1211,1),(b140,1),(b381,1),(b55,1),(b942,1),(b821,1),(b1159,1),(b1348,1),(b1349,1),(b477,1),(b268,1),(b438,1),(b269,1),(b210,1),(b72,1),(b1264,1),(b862,1),(b1350,1),(b588,1),(b955,1),(b1238,1),(b1241,1),(b1242,1),(b169,1),(b455,1),(b1355,1)],9),
    ([(b0,160),(b1,59),(b2,33),(b3,15),(b4,10),(b5,9),(b6,5),(b7,3),(b8,6),(b9,2),(b10,2),(b11,1),(b56,4),(b12,1),(b13,1),(b14,2),(b15,4),(b93,2),(b16,1),(b17,2),(b19,1),(b20,1),(b71,1),(b121,1),(b22,1),(b23,2),(b24,1),(b26,1),(b176,2),(b28,1),(b41,2),(b122,1),(b29,1),(b30,1),(b31,1),(b306,1),(b87,1),(b446,1),(b292,1),(b242,1),(b36,1),(b129,1),(b67,1),(b590,1),(b499,1),(b485,1),(b39,1),(b218,1),(b662,1),(b278,1),(b43,1),(b312,1),(b423,1),(b318,1),(b1055,1),(b140,1),(b425,1),(b1321,1),(b1248,1),(b320,1),(b146,1),(b676,1),(b257,1),(b1268,1),(b508,1),(b325,1),(b822,1),(b905,1),(b1356,1),(b1357,1),(b1358,1),(b1359,1),(b476,1),(b333,1),(b477,1),(b1362,1),(b1062,1),(b76,1),(b678,1),(b1254,1),(b583,1),(b212,1),(b1258,1),(b613,1),(b832,1),(b85,1),(b684,1),(b1365,1),(b294,1),(b1074,1)],9),
    ([(b0,153),(b1,51),(b2,27),(b3,24),(b4,10),(b5,6),(b6,5),(b7,6),(b8,2),(b9,5),(b10,3),(b56,2),(b12,3),(b13,1),(b14,1),(b47,2),(b15,1),(b93,3),(b16,2),(b50,2),(b17,2),(b18,1),(b19,2),(b121,1),(b24,2),(b25,1),(b26,1),(b27,2),(b28,1),(b41,1),(b29,1),(b30,2),(b87,2),(b125,2),(b33,1),(b365,2),(b34,1),(b35,1),(b129,2),(b366,1),(b38,2),(b351,1),(b500,1),(b278,1),(b466,1),(b248,1),(b134,1),(b152,1),(b601,1),(b1366,1),(b48,1),(b316,1),(b1333,1),(b1077,1),(b571,1),(b1277,1),(b1368,1),(b145,1),(b744,1),(b941,1),(b508,1),(b266,1),(b1159,1),(b330,1),(b1081,1),(b269,1),(b651,1),(b1118,1),(b1264,1),(b859,1),(b862,1),(b281,1),(b1370,1),(b1373,1),(b776,1),(b593,1),(b1281,1),(b168,1),(b349,1),(b1376,1),(b1379,1),(b1087,1)],9),
    ([(b0,126),(b1,57),(b2,10),(b3,12),(b4,14),(b5,8),(b6,5),(b7,1),(b8,4),(b9,2),(b10,3),(b11,3),(b56,1),(b12,5),(b13,1),(b14,2),(b47,1),(b93,4),(b17,3),(b18,1),(b19,1),(b22,3),(b24,1),(b25,1),(b359,1),(b176,1),(b126,1),(b252,2),(b122,1),(b30,1),(b299,1),(b87,1),(b33,1),(b34,1),(b191,1),(b590,2),(b499,1),(b39,1),(b65,1),(b295,1),(b500,1),(b245,1),(b284,1),(b739,1),(b600,1),(b312,1),(b249,1),(b1286,1),(b1333,1),(b317,1),(b539,1),(b1347,1),(b319,1),(b381,1),(b320,1),(b1380,1),(b1089,1),(b256,1),(b1381,1),(b1104,1),(b1268,1),(b1382,1),(b266,1),(b904,1),(b607,1),(b326,1),(b59,1),(b823,1),(b510,1),(b268,1),(b1323,1),(b1292,1),(b582,1),(b549,1),(b801,1),(b281,1),(b588,1),(b216,1),(b405,1),(b1383,1),(b779,1),(b1384,1),(b1332,1),(b1387,1),(b1390,1),(b1107,1),(b1394,1)],9),
    ([(b0,159),(b1,42),(b2,27),(b3,13),(b4,8),(b5,11),(b6,5),(b7,11),(b8,3),(b9,3),(b11,1),(b56,1),(b12,1),(b14,1),(b47,2),(b15,1),(b93,1),(b16,1),(b18,1),(b20,1),(b71,1),(b121,1),(b22,1),(b23,1),(b26,2),(b27,1),(b359,1),(b176,1),(b288,1),(b41,1),(b252,1),(b123,1),(b306,1),(b124,1),(b87,1),(b33,1),(b36,1),(b127,1),(b129,1),(b366,1),(b368,1),(b228,1),(b375,1),(b38,2),(b295,1),(b665,1),(b308,1),(b223,1),(b536,1),(b314,1),(b1395,1),(b937,1),(b374,1),(b317,1),(b423,1),(b52,1),(b1113,1),(b643,1),(b1396,1),(b1397,1),(b850,1),(b1295,1),(b821,1),(b325,1),(b326,1),(b1398,1),(b1303,1),(b1399,1),(b1400,1),(b271,1),(b155,1),(b582,1),(b1401,1),(b613,1),(b158,1),(b1335,1),(b1402,1),(b486,1),(b1404,1),(b90,1),(b808,1),(b1407,1),(b1410,1),(b1413,1),(b735,1),(b1131,1),(b1418,1)],9),
    ([(b0,298),(b1,55),(b2,16),(b3,18),(b4,8),(b5,11),(b6,7),(b7,9),(b8,1),(b9,4),(b10,3),(b11,1),(b56,5),(b12,1),(b14,2),(b15,2),(b16,1),(b50,2),(b17,2),(b71,1),(b121,2),(b23,2),(b24,3),(b27,1),(b28,1),(b94,3),(b86,1),(b41,1),(b30,1),(b31,2),(b123,1),(b124,1),(b33,1),(b67,1),(b366,1),(b368,1),(b590,1),(b485,1),(b295,1),(b500,1),(b671,2),(b1419,1),(b480,1),(b247,1),(b420,1),(b224,1),(b254,1),(b1347,1),(b541,1),(b379,1),(b1380,1),(b55,1),(b507,1),(b1420,1),(b1342,1),(b1312,1),(b59,1),(b1142,1),(b433,1),(b1421,1),(b1144,1),(b1034,1),(b827,1),(b1422,1),(b1423,1),(b747,1),(b831,1),(b210,1),(b1035,1),(b395,1),(b1424,1),(b1425,1),(b163,1),(b1383,1),(b1046,1),(b1051,1),(b657,1)],9),
    ([(b0,134),(b1,51),(b2,22),(b3,20),(b4,12),(b5,6),(b6,4),(b7,7),(b8,1),(b9,4),(b11,2),(b56,1),(b12,2),(b13,3),(b15,2),(b16,1),(b17,1),(b19,1),(b20,2),(b71,1),(b121,1),(b24,1),(b25,1),(b176,1),(b28,1),(b41,1),(b29,2),(b306,1),(b124,1),(b32,1),(b299,1),(b34,1),(b242,1),(b129,2),(b37,1),(b39,2),(b321,1),(b369,1),(b417,1),(b1154,1),(b247,1),(b278,1),(b567,1),(b466,1),(b419,1),(b224,1),(b1075,1),(b312,1),(b249,1),(b422,1),(b1426,1),(b1054,2),(b1427,1),(b201,1),(b1396,1),(b744,1),(b58,1),(b475,1),(b1060,1),(b1398,1),(b1428,1),(b1429,1),(b433,1),(b1430,1),(b1061,1),(b333,1),(b1118,1),(b1067,1),(b482,1),(b483,1),(b484,1),(b395,1),(b214,1),(b1431,1),(b168,1),(b1070,1),(b1432,1),(b455,1),(b702,1),(b1437,1),(b1441,1),(b1448,1)],9),
    ([(b0,150),(b1,48),(b2,20),(b3,16),(b4,3),(b5,9),(b6,7),(b7,5),(b8,2),(b9,1),(b10,6),(b11,1),(b12,1),(b13,3),(b14,2),(b47,1),(b93,1),(b50,1),(b17,1),(b18,2),(b20,1),(b71,2),(b21,1),(b24,1),(b25,1),(b26,1),(b176,2),(b28,1),(b288,1),(b41,2),(b252,1),(b122,2),(b31,2),(b299,1),(b87,1),(b292,1),(b36,1),(b366,1),(b228,1),(b258,1),(b39,1),(b465,1),(b1140,1),(b308,2),(b369,1),(b246,1),(b278,1),(b466,1),(b419,1),(b570,1),(b1076,1),(b502,1),(b900,1),(b503,1),(b423,1),(b318,1),(b140,1),(b379,1),(b506,1),(b1078,1),(b257,1),(b1420,1),(b58,1),(b1214,1),(b1080,1),(b476,1),(b1449,1),(b1450,1),(b510,1),(b438,1),(b713,1),(b444,1),(b1216,1),(b582,1),(b484,1),(b549,1),(b1451,1),(b588,1),(b216,1),(b1084,1),(b1452,1),(b718,1),(b1453,1),(b779,1),(b488,1),(b294,1),(b1455,1),(b1460,1),(b1223,1)],9),
    ([(b0,140),(b1,48),(b2,16),(b3,17),(b4,10),(b5,1),(b6,6),(b7,6),(b8,1),(b9,4),(b10,4),(b11,1),(b56,1),(b12,1),(b13,3),(b15,1),(b16,1),(b50,1),(b17,3),(b20,1),(b121,1),(b24,1),(b26,1),(b27,1),(b359,1),(b176,1),(b41,1),(b30,1),(b237,1),(b31,2),(b32,1),(b87,1),(b292,1),(b33,2),(b365,2),(b191,1),(b36,2),(b127,1),(b275,1),(b129,1),(b367,2),(b407,1),(b39,1),(b295,1),(b110,1),(b98,1),(b466,2),(b536,1),(b48,1),(b316,1),(b1189,1),(b818,1),(b1088,1),(b506,1),(b820,1),(b342,1),(b473,1),(b606,1),(b1296,1),(b1461,1),(b1462,1),(b1463,1),(b59,1),(b330,1),(b1090,1),(b333,1),(b477,1),(b826,1),(b1464,1),(b1465,1),(b830,1),(b271,1),(b1466,1),(b513,1),(b1468,1),(b1470,1),(b582,1),(b725,1),(b78,1),(b613,1),(b1471,1),(b1472,1),(b1474,1),(b808,1),(b349,1),(b170,1),(b1475,1),(b1299,1),(b1228,1),(b1481,1)],9),
    ([(b0,168),(b1,43),(b2,23),(b3,17),(b4,9),(b5,4),(b6,6),(b7,7),(b8,5),(b9,2),(b10,2),(b11,3),(b56,3),(b12,3),(b15,1),(b93,2),(b20,2),(b121,2),(b21,2),(b26,1),(b28,1),(b86,1),(b41,1),(b126,1),(b122,3),(b29,1),(b315,1),(b124,1),(b129,1),(b367,1),(b368,1),(b375,1),(b407,1),(b40,1),(b295,1),(b500,1),(b245,1),(b157,1),(b1482,1),(b370,2),(b698,1),(b133,1),(b642,1),(b466,1),(b198,1),(b1053,1),(b1233,1),(b1208,1),(b1483,1),(b881,1),(b1476,1),(b254,1),(b1484,1),(b423,1),(b818,1),(b1485,1),(b733,1),(b820,1),(b508,1),(b1382,1),(b266,1),(b545,1),(b745,1),(b851,1),(b206,1),(b1486,1),(b826,1),(b268,1),(b876,1),(b830,1),(b831,1),(b731,1),(b1487,1),(b1488,1),(b582,1),(b1489,1),(b484,1),(b281,1),(b405,1),(b1490,1),(b217,1),(b1239,1),(b1305,1),(b168,1),(b1491,1),(b1496,1),(b1499,1)],9)]
    571 13186516079237036294566144468207708801182922894085039325965827866826611636545646089081557743489889710104230047147845091453198006836997291380503940922014204022238849451976447755053591079718875277551652662176614024177994564624356074293407194168699401862474248470678075319822319278238573072232252175224505491268134281748196959763007214752672233304972794910155625634897695399027888434243643522172584631392149704096190466842397974965745554074234899475350731714723840000000000000000000000 581 29755575837560971385683274307615725695803796446649467178482485762137167100577152358845854478442272138516648184529850117281227856644188590226067959565289739959226448318942137449434970870493889393212601230580616987150493888620024933867363431155836684054442292255033897736088819552588483943443657998504943889494347208923360385476581519527771493797996463116264354183320896519254217689630634115366559023667429325240310016480164324356205264973572230918898918581733383208960000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass581 : Run 581 29755575837560971385683274307615725695803796446649467178482485762137167100577152358845854478442272138516648184529850117281227856644188590226067959565289739959226448318942137449434970870493889393212601230580616987150493888620024933867363431155836684054442292255033897736088819552588483943443657998504943889494347208923360385476581519527771493797996463116264354183320896519254217689630634115366559023667429325240310016480164324356205264973572230918898918581733383208960000000000000000000000000 591 83683960757041459314675580122432912093631510517200726262825688634132008553241515425278652135386688836306473033412088538710091062740140735000896866390598903585884710882441919525353227433071019994389260604071651947513044785718621398907303944194016298756683312594279450720269342290471471598523589450146708915246122428670014160066325840110260958030714519662298850650769461237245730372713852141285525327136724130272327891091689806115558450396669002949723977060633764342834516218347520000000000000000000000 :=
  sound [
    ([(b0,149),(b1,55),(b2,25),(b3,17),(b4,11),(b5,13),(b6,4),(b7,9),(b8,4),(b9,3),(b10,5),(b11,3),(b56,3),(b12,4),(b13,1),(b14,2),(b15,2),(b93,4),(b16,1),(b17,2),(b19,1),(b121,1),(b21,1),(b22,1),(b23,1),(b24,1),(b26,1),(b94,1),(b86,1),(b41,1),(b252,1),(b29,1),(b30,1),(b31,1),(b315,1),(b305,1),(b34,1),(b191,1),(b36,1),(b499,1),(b39,1),(b65,1),(b295,1),(b351,1),(b642,1),(b42,1),(b420,1),(b937,1),(b317,1),(b318,1),(b52,1),(b201,1),(b140,1),(b352,1),(b103,1),(b791,1),(b733,1),(b506,1),(b574,1),(b744,1),(b325,1),(b575,1),(b265,1),(b1500,1),(b326,1),(b1501,1),(b1502,1),(b851,1),(b61,1),(b330,1),(b876,1),(b1503,1),(b339,1),(b1504,1),(b799,1),(b1256,1),(b216,1),(b1314,1),(b1507,1),(b217,1),(b923,1),(b1514,1),(b1517,1),(b935,1)],9),
    ([(b0,179),(b1,57),(b2,21),(b3,20),(b4,8),(b5,5),(b6,1),(b7,10),(b8,4),(b9,4),(b10,2),(b11,2),(b56,3),(b12,3),(b13,2),(b14,1),(b15,1),(b16,2),(b17,2),(b18,2),(b19,1),(b20,1),(b121,1),(b21,1),(b22,1),(b25,1),(b26,2),(b176,3),(b28,1),(b86,1),(b126,2),(b31,1),(b123,1),(b306,1),(b365,1),(b34,3),(b129,1),(b67,1),(b367,1),(b368,1),(b499,1),(b485,1),(b39,1),(b65,1),(b223,1),(b417,1),(b247,1),(b642,1),(b466,1),(b143,1),(b420,1),(b639,1),(b373,1),(b249,1),(b936,1),(b602,1),(b422,1),(b51,1),(b541,1),(b604,1),(b1322,1),(b1290,1),(b1374,1),(b265,1),(b475,1),(b1348,1),(b1303,1),(b61,1),(b945,1),(b609,1),(b1518,1),(b438,1),(b547,1),(b876,1),(b271,1),(b948,1),(b155,1),(b482,1),(b483,1),(b832,1),(b588,1),(b952,1),(b1520,1),(b551,1),(b1522,1),(b1523,1),(b622,1),(b561,1),(b973,1)],9),
    ([(b0,139),(b1,47),(b2,21),(b3,18),(b4,8),(b5,10),(b6,2),(b7,9),(b8,4),(b9,7),(b10,4),(b11,5),(b56,2),(b12,5),(b13,2),(b14,2),(b47,2),(b15,3),(b93,2),(b50,2),(b17,2),(b18,1),(b19,1),(b21,1),(b22,1),(b24,1),(b26,2),(b176,1),(b28,1),(b86,1),(b41,1),(b122,1),(b29,1),(b32,1),(b87,1),(b34,2),(b191,1),(b35,1),(b38,1),(b39,1),(b465,1),(b308,1),(b766,1),(b110,1),(b567,1),(b419,1),(b637,1),(b421,1),(b1052,1),(b638,1),(b1040,1),(b502,1),(b254,1),(b673,1),(b849,1),(b503,1),(b423,1),(b641,1),(b572,1),(b379,1),(b282,1),(b319,1),(b469,1),(b1397,1),(b55,1),(b1312,1),(b1214,1),(b1399,1),(b61,1),(b648,1),(b477,1),(b1524,1),(b1525,1),(b1526,1),(b155,1),(b862,1),(b484,1),(b613,1),(b395,1),(b589,1),(b1402,1),(b486,1),(b1527,1),(b1404,1),(b979,1),(b1528,1),(b1531,1),(b488,1),(b597,1),(b984,1)],9),
    ([(b0,138),(b1,44),(b2,24),(b3,22),(b4,11),(b5,11),(b6,5),(b7,7),(b8,5),(b9,2),(b10,6),(b11,2),(b56,2),(b12,3),(b13,6),(b14,1),(b15,1),(b93,3),(b16,1),(b50,2),(b17,3),(b19,1),(b20,2),(b22,4),(b23,1),(b24,1),(b25,1),(b26,1),(b27,3),(b176,1),(b94,1),(b227,1),(b30,2),(b31,1),(b32,1),(b446,1),(b125,1),(b292,1),(b33,1),(b127,1),(b129,1),(b37,2),(b67,1),(b368,1),(b192,1),(b665,1),(b308,1),(b351,1),(b161,1),(b500,1),(b230,1),(b1419,1),(b369,1),(b480,1),(b195,1),(b247,1),(b98,1),(b419,1),(b568,1),(b224,1),(b312,1),(b249,1),(b45,1),(b422,1),(b1532,1),(b374,1),(b1347,1),(b141,1),(b469,1),(b573,1),(b55,1),(b506,1),(b507,1),(b508,1),(b745,1),(b204,1),(b1003,1),(b1533,1),(b947,1),(b1423,1),(b440,1),(b513,1),(b155,1),(b1005,1),(b395,1),(b615,1),(b1425,1),(b953,1),(b486,1),(b1534,1),(b621,1),(b957,1),(b1019,1),(b455,1)],9),
    ([(b0,159),(b1,48),(b2,27),(b3,20),(b4,14),(b5,7),(b6,7),(b7,8),(b8,3),(b10,4),(b11,2),(b56,1),(b12,5),(b13,3),(b14,2),(b15,2),(b93,2),(b16,1),(b50,1),(b17,3),(b20,2),(b71,2),(b21,1),(b24,1),(b27,2),(b176,1),(b28,1),(b94,2),(b89,1),(b41,2),(b126,1),(b29,1),(b31,1),(b315,1),(b306,1),(b292,1),(b33,1),(b34,1),(b726,1),(b36,1),(b612,1),(b366,1),(b367,1),(b590,1),(b598,1),(b465,1),(b218,1),(b130,1),(b369,2),(b635,1),(b131,1),(b278,1),(b143,1),(b419,2),(b420,1),(b224,1),(b1535,1),(b312,1),(b1027,1),(b249,1),(b1536,1),(b200,1),(b1054,1),(b137,1),(b423,1),(b318,1),(b140,1),(b1277,1),(b470,1),(b55,1),(b507,1),(b763,1),(b263,1),(b545,1),(b904,1),(b1224,1),(b1429,1),(b433,1),(b476,1),(b1033,1),(b1537,1),(b652,1),(b955,1),(b980,1),(b1326,1),(b170,1),(b229,1),(b178,1),(b241,1)],9),
    ([(b0,150),(b1,50),(b2,19),(b3,21),(b4,13),(b5,10),(b6,7),(b7,6),(b8,4),(b9,6),(b10,4),(b11,1),(b56,1),(b12,1),(b13,4),(b14,4),(b15,1),(b93,3),(b16,1),(b17,3),(b18,1),(b20,1),(b121,1),(b24,2),(b27,2),(b41,2),(b30,1),(b237,1),(b124,2),(b365,1),(b129,1),(b366,1),(b309,1),(b590,2),(b407,1),(b499,1),(b485,1),(b38,1),(b192,1),(b308,1),(b500,1),(b635,1),(b311,1),(b466,1),(b198,1),(b199,1),(b224,1),(b1286,1),(b423,1),(b318,1),(b52,1),(b253,1),(b818,1),(b379,1),(b789,1),(b574,1),(b820,1),(b342,1),(b58,1),(b474,1),(b1538,1),(b745,1),(b59,1),(b1032,1),(b206,1),(b329,1),(b333,1),(b826,1),(b677,1),(b1034,1),(b1539,1),(b827,1),(b830,1),(b1035,1),(b1540,1),(b283,1),(b285,1),(b1338,1),(b90,1),(b1383,1),(b226,1),(b1046,1),(b488,1),(b1051,1),(b304,1)],9),
    ([(b0,134),(b1,36),(b2,20),(b3,16),(b4,13),(b5,7),(b6,4),(b7,6),(b8,4),(b9,3),(b10,3),(b11,2),(b56,4),(b12,1),(b14,1),(b15,2),(b93,1),(b16,3),(b17,2),(b20,1),(b24,1),(b25,2),(b27,1),(b176,1),(b28,1),(b288,1),(b86,2),(b227,1),(b30,1),(b31,1),(b315,1),(b124,1),(b32,1),(b365,1),(b34,1),(b37,1),(b590,1),(b499,1),(b485,1),(b39,1),(b245,1),(b800,1),(b195,1),(b310,1),(b879,1),(b98,1),(b42,1),(b43,1),(b135,1),(b937,1),(b1054,1),(b377,1),(b423,1),(b381,1),(b760,1),(b1396,1),(b733,1),(b705,1),(b707,1),(b999,1),(b1059,1),(b203,1),(b1060,1),(b745,1),(b1542,1),(b204,1),(b1462,1),(b1398,1),(b328,1),(b851,1),(b1061,1),(b148,1),(b332,1),(b333,1),(b509,1),(b1464,1),(b268,1),(b1466,1),(b72,1),(b513,1),(b1344,1),(b155,1),(b76,1),(b1067,1),(b1543,1),(b1472,1),(b344,1),(b85,1),(b1095,1),(b163,1),(b1070,1),(b1015,1),(b364,1),(b1481,1)],9),
    ([(b0,170),(b1,48),(b2,26),(b3,18),(b4,6),(b5,7),(b6,5),(b7,4),(b8,2),(b9,1),(b10,3),(b11,2),(b56,2),(b12,4),(b14,2),(b15,1),(b93,2),(b50,2),(b17,1),(b18,2),(b20,4),(b71,1),(b121,2),(b21,2),(b26,1),(b27,1),(b176,1),(b28,1),(b41,2),(b30,1),(b31,1),(b315,1),(b32,1),(b87,2),(b125,1),(b36,1),(b67,1),(b590,1),(b499,1),(b555,1),(b485,1),(b308,1),(b245,1),(b194,1),(b370,1),(b420,1),(b1076,1),(b48,1),(b49,1),(b849,1),(b786,1),(b1211,1),(b1544,1),(b873,1),(b1029,1),(b145,1),(b55,1),(b1078,1),(b1420,1),(b325,1),(b1296,1),(b474,1),(b545,1),(b905,1),(b59,1),(b388,1),(b1214,1),(b1080,1),(b1486,1),(b509,1),(b268,1),(b438,1),(b390,1),(b444,1),(b1487,1),(b155,1),(b1216,1),(b78,1),(b859,1),(b1120,1),(b1543,1),(b214,1),(b1084,1),(b1161,1),(b409,1),(b1299,1),(b1165,1),(b1047,1),(b1223,1),(b1499,1)],9),
    ([(b0,156),(b1,41),(b2,30),(b3,14),(b4,13),(b5,6),(b6,8),(b7,7),(b8,3),(b9,4),(b10,8),(b11,3),(b56,1),(b12,2),(b13,2),(b14,1),(b47,1),(b15,1),(b93,2),(b50,2),(b17,4),(b18,1),(b20,1),(b121,1),(b21,1),(b22,2),(b24,1),(b25,1),(b27,1),(b176,1),(b41,1),(b227,1),(b29,1),(b124,1),(b87,1),(b33,1),(b336,1),(b191,1),(b129,1),(b37,1),(b375,1),(b407,1),(b441,1),(b321,1),(b1545,1),(b370,1),(b246,1),(b247,1),(b133,1),(b466,1),(b346,1),(b1053,1),(b312,1),(b249,1),(b937,1),(b48,1),(b1189,1),(b201,1),(b818,1),(b788,1),(b1088,1),(b427,1),(b55,1),(b574,1),(b820,1),(b941,1),(b325,1),(b473,1),(b474,1),(b1500,1),(b823,1),(b793,1),(b1546,1),(b1090,1),(b1175,1),(b477,1),(b509,1),(b826,1),(b830,1),(b443,1),(b1547,1),(b393,1),(b1176,1),(b1549,1),(b832,1),(b1550,1),(b1305,1),(b455,1),(b1228,1),(b1514,1),(b1558,1)],9),
    ([(b0,193),(b1,47),(b2,21),(b3,24),(b4,7),(b5,7),(b6,7),(b7,6),(b8,3),(b10,5),(b11,2),(b56,4),(b12,5),(b13,2),(b14,3),(b15,1),(b93,2),(b16,1),(b50,1),(b18,1),(b19,1),(b20,2),(b71,1),(b121,2),(b26,1),(b27,1),(b176,1),(b86,1),(b41,1),(b126,1),(b227,1),(b122,1),(b237,1),(b87,1),(b33,1),(b34,1),(b366,1),(b485,1),(b39,2),(b416,1),(b308,1),(b278,1),(b466,1),(b815,1),(b639,1),(b1233,1),(b249,1),(b45,1),(b1194,1),(b881,1),(b741,1),(b539,1),(b787,1),(b140,1),(b1559,1),(b733,1),(b850,1),(b508,1),(b1560,1),(b851,1),(b476,1),(b509,1),(b829,1),(b548,1),(b1562,1),(b748,1),(b862,1),(b484,1),(b82,1),(b1543,1),(b588,1),(b1563,1),(b1314,1),(b1522,1),(b653,1),(b1239,1),(b1178,1),(b1182,1),(b1185,1),(b1188,1),(b661,1),(b1567,1)],9)]
    581 29755575837560971385683274307615725695803796446649467178482485762137167100577152358845854478442272138516648184529850117281227856644188590226067959565289739959226448318942137449434970870493889393212601230580616987150493888620024933867363431155836684054442292255033897736088819552588483943443657998504943889494347208923360385476581519527771493797996463116264354183320896519254217689630634115366559023667429325240310016480164324356205264973572230918898918581733383208960000000000000000000000000 591 83683960757041459314675580122432912093631510517200726262825688634132008553241515425278652135386688836306473033412088538710091062740140735000896866390598903585884710882441919525353227433071019994389260604071651947513044785718621398907303944194016298756683312594279450720269342290471471598523589450146708915246122428670014160066325840110260958030714519662298850650769461237245730372713852141285525327136724130272327891091689806115558450396669002949723977060633764342834516218347520000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass591 : Run 591 83683960757041459314675580122432912093631510517200726262825688634132008553241515425278652135386688836306473033412088538710091062740140735000896866390598903585884710882441919525353227433071019994389260604071651947513044785718621398907303944194016298756683312594279450720269342290471471598523589450146708915246122428670014160066325840110260958030714519662298850650769461237245730372713852141285525327136724130272327891091689806115558450396669002949723977060633764342834516218347520000000000000000000000 601 247377117176837384642492653369411327186246914866169699921997902704567962150401119544025549177989595948784142858975071942040099133273057385658141437326830259230393469322465663686056606212074692157331808377953095941264922117668678587541667915384660049248017411029591187671025854178475461424815869197783315256497999514552493409462621692425557893257380549216360146057444596977001763098592985915972461822021174570569271550142875083937449600091447326181834442650119828546913053897695395184430284800000000000000000000 :=
  sound [
    ([(b0,173),(b1,52),(b2,22),(b3,18),(b4,6),(b5,8),(b6,7),(b7,4),(b8,7),(b9,4),(b10,4),(b11,3),(b56,3),(b12,2),(b13,2),(b14,3),(b15,2),(b93,3),(b16,1),(b50,1),(b17,1),(b18,1),(b20,2),(b121,2),(b21,2),(b22,1),(b27,1),(b288,1),(b41,1),(b227,1),(b30,1),(b237,1),(b125,1),(b63,1),(b34,1),(b228,1),(b375,1),(b489,1),(b499,1),(b39,1),(b192,1),(b1140,1),(b308,1),(b245,1),(b480,1),(b766,1),(b847,1),(b132,1),(b134,1),(b568,1),(b420,1),(b1568,1),(b1569,1),(b1209,1),(b672,1),(b48,1),(b1333,1),(b539,1),(b318,1),(b674,1),(b201,1),(b1570,1),(b469,1),(b1571,1),(b573,1),(b146,1),(b506,1),(b1322,1),(b1572,1),(b474,1),(b1573,1),(b765,1),(b333,1),(b268,1),(b859,1),(b1256,1),(b613,1),(b1198,1),(b486,1),(b1199,1),(b1202,1),(b1205,1),(b1574,1),(b697,1),(b1390,1),(b1577,1),(b1583,1)],9),
    ([(b0,137),(b1,65),(b2,23),(b3,13),(b4,9),(b5,7),(b6,4),(b7,5),(b9,6),(b11,4),(b56,1),(b12,1),(b13,2),(b14,3),(b47,1),(b15,3),(b93,1),(b50,1),(b17,2),(b18,1),(b20,2),(b21,1),(b24,1),(b25,1),(b26,2),(b27,1),(b359,1),(b176,1),(b28,1),(b94,1),(b227,1),(b31,1),(b123,1),(b125,1),(b33,1),(b365,1),(b129,1),(b37,2),(b367,1),(b590,1),(b228,1),(b598,1),(b375,1),(b139,1),(b38,1),(b65,1),(b243,1),(b308,1),(b500,1),(b383,1),(b417,1),(b370,1),(b247,1),(b516,1),(b703,2),(b81,1),(b1052,1),(b46,1),(b1155,1),(b1094,1),(b318,1),(b1210,1),(b201,1),(b1211,1),(b1156,1),(b584,1),(b257,1),(b507,1),(b325,1),(b58,1),(b1213,1),(b745,1),(b60,1),(b1270,1),(b333,1),(b509,1),(b877,1),(b70,1),(b484,1),(b1584,1),(b158,1),(b803,1),(b1410,1),(b1586,1),(b1588,1),(b294,1),(b455,1),(b1168,1),(b1593,1),(b1169,1),(b1275,1)],9),
    ([(b0,164),(b1,56),(b2,28),(b3,24),(b4,7),(b5,10),(b6,4),(b7,9),(b8,3),(b9,5),(b10,7),(b11,5),(b56,3),(b12,5),(b13,6),(b14,1),(b15,2),(b93,2),(b16,3),(b50,1),(b17,2),(b18,2),(b20,1),(b71,2),(b121,1),(b23,1),(b24,1),(b25,1),(b26,1),(b27,1),(b28,1),(b89,1),(b31,3),(b123,1),(b315,1),(b87,1),(b125,2),(b63,1),(b305,1),(b365,1),(b65,1),(b351,1),(b522,1),(b247,1),(b278,1),(b637,1),(b224,1),(b899,1),(b45,1),(b1155,1),(b48,1),(b1276,1),(b318,1),(b52,1),(b352,1),(b425,1),(b379,1),(b1594,1),(b506,1),(b1174,1),(b1595,1),(b575,1),(b263,1),(b474,1),(b1596,1),(b476,1),(b825,1),(b1421,1),(b438,1),(b210,1),(b1597,1),(b1118,1),(b1279,1),(b339,1),(b1122,1),(b1095,1),(b1283,1),(b349,1),(b1261,1),(b1600,1),(b1128,1),(b1133,1),(b1193,1)],9),
    ([(b0,140),(b1,46),(b2,13),(b3,16),(b4,12),(b5,10),(b6,2),(b7,8),(b8,5),(b9,4),(b10,5),(b11,4),(b56,2),(b12,5),(b14,3),(b47,1),(b15,2),(b93,2),(b16,1),(b17,2),(b18,1),(b19,2),(b20,1),(b121,2),(b21,1),(b22,3),(b24,1),(b27,1),(b176,3),(b28,2),(b86,1),(b227,1),(b252,1),(b31,1),(b32,1),(b87,1),(b365,1),(b34,1),(b242,1),(b191,1),(b129,1),(b37,1),(b67,1),(b367,1),(b308,1),(b284,1),(b131,1),(b195,1),(b662,1),(b247,1),(b311,1),(b467,1),(b44,1),(b373,1),(b682,1),(b602,1),(b422,1),(b1426,1),(b49,1),(b849,1),(b1333,1),(b539,1),(b901,1),(b1055,1),(b381,1),(b1601,1),(b146,1),(b1602,1),(b342,1),(b204,1),(b207,1),(b1143,1),(b477,1),(b438,1),(b1604,1),(b1062,1),(b74,1),(b77,1),(b583,1),(b1120,1),(b1266,1),(b405,1),(b88,1),(b1326,1),(b1153,1),(b92,1),(b233,1),(b1390,1),(b1207,1),(b1074,1)],9),
    ([(b0,158),(b1,52),(b2,25),(b3,28),(b4,11),(b5,9),(b6,3),(b7,4),(b8,5),(b9,3),(b10,3),(b11,1),(b56,2),(b12,2),(b13,1),(b14,2),(b47,1),(b15,1),(b16,1),(b17,2),(b18,1),(b20,4),(b22,1),(b23,1),(b24,1),(b25,2),(b27,1),(b359,1),(b86,1),(b122,1),(b29,1),(b306,1),(b87,1),(b125,1),(b33,1),(b34,1),(b242,1),(b35,1),(b127,1),(b612,1),(b37,1),(b590,1),(b228,1),(b375,1),(b489,1),(b38,2),(b465,1),(b40,1),(b308,1),(b1154,1),(b195,1),(b110,2),(b739,1),(b466,1),(b197,1),(b1267,1),(b312,1),(b46,1),(b601,1),(b1476,1),(b1077,1),(b201,1),(b1212,1),(b425,1),(b1485,1),(b256,1),(b430,1),(b260,1),(b508,1),(b1157,1),(b1296,1),(b204,1),(b59,1),(b205,1),(b329,1),(b150,1),(b477,1),(b151,1),(b1081,1),(b484,1),(b277,1),(b215,1),(b1338,1),(b1490,1),(b220,1),(b1410,1),(b1219,1),(b1299,1),(b1453,1),(b1491,1),(b1496,1),(b1087,1)],9),
    ([(b0,155),(b1,61),(b2,31),(b3,21),(b4,5),(b5,9),(b6,5),(b7,7),(b9,1),(b10,4),(b11,4),(b56,1),(b12,4),(b13,5),(b14,1),(b47,2),(b15,3),(b93,1),(b16,1),(b17,2),(b18,2),(b19,1),(b20,1),(b71,1),(b21,1),(b22,1),(b23,1),(b359,1),(b176,1),(b31,1),(b124,1),(b299,1),(b129,1),(b67,1),(b366,1),(b228,1),(b375,1),(b39,1),(b308,1),(b244,1),(b149,1),(b247,1),(b278,1),(b143,1),(b467,1),(b196,1),(b312,1),(b314,1),(b316,1),(b200,1),(b377,1),(b604,1),(b504,1),(b505,1),(b1380,1),(b1089,1),(b506,1),(b508,1),(b905,1),(b1270,1),(b330,1),(b609,1),(b1421,1),(b511,1),(b272,1),(b1344,1),(b1547,1),(b1504,1),(b1226,1),(b286,1),(b1507,1),(b514,1),(b515,1),(b1605,1),(b1305,1),(b622,1),(b520,1),(b1475,1),(b524,1),(b1606,1),(b1517,1),(b1107,1),(b1275,1)],9),
    ([(b0,144),(b1,64),(b2,27),(b3,16),(b4,8),(b5,6),(b6,6),(b7,6),(b8,5),(b9,1),(b10,4),(b11,4),(b56,2),(b12,5),(b14,1),(b15,2),(b93,2),(b16,1),(b17,3),(b19,1),(b121,1),(b23,1),(b26,1),(b28,1),(b94,2),(b41,1),(b126,1),(b29,1),(b31,1),(b306,1),(b32,2),(b446,1),(b33,1),(b305,2),(b191,1),(b366,1),(b367,1),(b40,1),(b243,1),(b500,1),(b43,1),(b568,1),(b637,1),(b1075,1),(b537,1),(b45,1),(b1426,1),(b316,1),(b1276,1),(b798,1),(b872,1),(b423,1),(b540,1),(b641,1),(b1347,1),(b1113,1),(b1211,1),(b140,1),(b1559,1),(b425,1),(b1607,1),(b744,1),(b941,1),(b432,1),(b745,1),(b1079,1),(b1236,1),(b1608,1),(b330,1),(b648,1),(b1518,1),(b1610,1),(b1611,1),(b1082,1),(b1279,1),(b76,1),(b341,1),(b1489,1),(b832,1),(b1612,1),(b1520,1),(b550,1),(b1314,1),(b85,1),(b554,1),(b911,1),(b1614,1),(b1523,1),(b1283,1),(b559,1),(b1618,1),(b1131,1)],9),
    ([(b0,162),(b1,56),(b2,24),(b3,19),(b4,15),(b5,11),(b6,1),(b7,10),(b8,7),(b9,1),(b10,4),(b11,1),(b56,2),(b12,1),(b13,1),(b14,3),(b15,1),(b93,3),(b16,1),(b50,1),(b17,2),(b18,1),(b19,3),(b20,2),(b71,1),(b121,1),(b22,2),(b25,2),(b27,2),(b288,1),(b41,2),(b126,1),(b122,1),(b30,1),(b31,1),(b123,1),(b138,1),(b315,1),(b299,1),(b125,1),(b179,1),(b193,1),(b127,1),(b368,1),(b590,1),(b858,1),(b308,1),(b500,1),(b245,1),(b110,1),(b81,1),(b419,1),(b956,1),(b687,1),(b312,1),(b1155,1),(b49,1),(b376,1),(b423,1),(b425,1),(b145,1),(b1322,1),(b942,1),(b1619,1),(b1296,1),(b745,1),(b59,1),(b1142,1),(b578,1),(b1032,1),(b1524,1),(b1144,1),(b268,1),(b1503,1),(b862,1),(b549,1),(b1620,1),(b395,1),(b586,1),(b1227,1),(b588,1),(b88,1),(b217,1),(b1383,1),(b1623,1),(b1299,1),(b1232,1),(b1632,1)],9),
    ([(b0,161),(b1,62),(b2,28),(b3,11),(b4,11),(b5,6),(b6,5),(b7,6),(b8,3),(b9,1),(b10,2),(b11,1),(b56,3),(b12,2),(b13,1),(b14,2),(b47,2),(b15,2),(b16,1),(b17,2),(b18,1),(b19,1),(b71,1),(b121,1),(b22,2),(b27,1),(b28,1),(b126,1),(b252,1),(b30,2),(b31,2),(b123,1),(b315,1),(b306,2),(b124,1),(b299,1),(b125,2),(b292,1),(b179,1),(b612,1),(b366,1),(b368,1),(b590,1),(b375,1),(b499,1),(b40,1),(b416,1),(b245,1),(b369,1),(b1154,1),(b577,1),(b419,1),(b568,1),(b1052,1),(b44,1),(b1234,1),(b312,1),(b1040,1),(b46,1),(b539,1),(b318,1),(b202,1),(b603,1),(b1235,1),(b1396,1),(b146,1),(b325,1),(b265,1),(b1059,1),(b905,1),(b745,1),(b1398,1),(b433,1),(b1526,1),(b877,1),(b1091,1),(b74,1),(b77,1),(b582,1),(b1634,1),(b1092,1),(b1635,1),(b613,1),(b1638,1),(b897,1),(b1640,1),(b955,1),(b1531,1),(b1097,1),(b1305,1),(b1244,1),(b1643,1),(b92,1),(b1099,1),(b1110,1)],9),
    ([(b0,132),(b1,77),(b2,38),(b3,20),(b4,7),(b5,13),(b6,6),(b7,8),(b8,5),(b9,5),(b10,1),(b11,1),(b56,2),(b12,5),(b13,4),(b14,1),(b47,1),(b15,3),(b93,1),(b50,1),(b17,3),(b20,2),(b71,1),(b22,3),(b24,1),(b288,1),(b86,1),(b41,2),(b122,1),(b31,2),(b315,2),(b190,1),(b292,1),(b33,1),(b365,1),(b34,1),(b36,1),(b127,1),(b129,1),(b366,1),(b375,1),(b485,1),(b38,1),(b416,1),(b295,1),(b308,1),(b161,1),(b500,1),(b245,1),(b284,1),(b1545,1),(b369,1),(b466,1),(b143,1),(b536,1),(b899,1),(b250,1),(b1532,1),(b447,1),(b798,1),(b1111,1),(b1245,1),(b1347,1),(b1056,1),(b1114,1),(b1116,1),(b941,1),(b1644,1),(b1420,1),(b58,1),(b904,1),(b1645,1),(b207,1),(b150,1),(b151,1),(b268,1),(b1646,1),(b1647,1),(b1648,1),(b444,1),(b1119,1),(b748,1),(b588,1),(b1124,1),(b1314,1),(b1651,1),(b1653,1),(b233,1),(b1139,1),(b927,1)],9)]
    591 83683960757041459314675580122432912093631510517200726262825688634132008553241515425278652135386688836306473033412088538710091062740140735000896866390598903585884710882441919525353227433071019994389260604071651947513044785718621398907303944194016298756683312594279450720269342290471471598523589450146708915246122428670014160066325840110260958030714519662298850650769461237245730372713852141285525327136724130272327891091689806115558450396669002949723977060633764342834516218347520000000000000000000000 601 247377117176837384642492653369411327186246914866169699921997902704567962150401119544025549177989595948784142858975071942040099133273057385658141437326830259230393469322465663686056606212074692157331808377953095941264922117668678587541667915384660049248017411029591187671025854178475461424815869197783315256497999514552493409462621692425557893257380549216360146057444596977001763098592985915972461822021174570569271550142875083937449600091447326181834442650119828546913053897695395184430284800000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass601 : Run 601 247377117176837384642492653369411327186246914866169699921997902704567962150401119544025549177989595948784142858975071942040099133273057385658141437326830259230393469322465663686056606212074692157331808377953095941264922117668678587541667915384660049248017411029591187671025854178475461424815869197783315256497999514552493409462621692425557893257380549216360146057444596977001763098592985915972461822021174570569271550142875083937449600091447326181834442650119828546913053897695395184430284800000000000000000000 611 692173096088373801731362104366923283248844184015996342324194807307152617527520651432945543379188091642006373824083064675806910444377463816520149052915372660007964811247510348928571587311576170377399307030538225575771627742473180238936807155130960650200448843903999593724693956715254352807059101976245900263124853908971979643197604534263096911335947320485176599562732485762214168835912056457550972750135414596007546794095911570340062404893086993335726222507499378200838248046264043892658667520000000000000000000000000000 :=
  sound [
    ([(b0,161),(b1,54),(b2,20),(b3,17),(b4,10),(b5,17),(b6,4),(b7,5),(b8,4),(b9,6),(b10,5),(b11,2),(b56,2),(b12,2),(b13,1),(b14,1),(b15,2),(b93,1),(b16,1),(b50,1),(b17,5),(b18,1),(b20,1),(b121,1),(b22,1),(b24,3),(b25,1),(b27,2),(b28,1),(b86,1),(b41,2),(b31,1),(b32,1),(b87,1),(b125,1),(b305,1),(b726,1),(b36,1),(b228,1),(b307,1),(b38,1),(b39,1),(b192,1),(b308,1),(b196,1),(b956,1),(b1654,1),(b312,1),(b45,1),(b200,1),(b1655,1),(b423,1),(b318,1),(b591,1),(b379,1),(b1656,1),(b542,1),(b146,1),(b543,1),(b1141,1),(b1322,1),(b1657,1),(b1658,1),(b260,1),(b325,1),(b473,1),(b203,1),(b385,1),(b1134,1),(b842,1),(b1348,1),(b329,1),(b765,1),(b1659,1),(b1145,1),(b582,1),(b393,1),(b549,1),(b277,1),(b613,1),(b588,1),(b217,1),(b622,1),(b1151,1),(b488,1),(b965,1),(b1663,1),(b1672,1)],9),
    ([(b0,170),(b1,58),(b2,23),(b3,20),(b4,10),(b5,5),(b6,7),(b7,10),(b8,6),(b9,2),(b10,2),(b11,3),(b56,2),(b12,3),(b13,1),(b47,1),(b15,1),(b93,1),(b50,1),(b17,4),(b19,1),(b20,1),(b121,1),(b23,1),(b24,1),(b25,1),(b26,1),(b27,1),(b28,2),(b288,1),(b94,1),(b227,1),(b122,1),(b30,1),(b31,2),(b32,1),(b87,1),(b365,1),(b34,1),(b36,1),(b129,1),(b366,1),(b228,1),(b258,1),(b499,1),(b485,1),(b38,2),(b321,1),(b243,1),(b295,1),(b308,1),(b500,1),(b516,1),(b642,1),(b98,1),(b421,1),(b1052,1),(b1075,1),(b312,1),(b49,1),(b798,1),(b377,1),(b641,1),(b352,1),(b902,1),(b998,1),(b431,1),(b974,1),(b265,1),(b266,1),(b976,1),(b59,1),(b648,1),(b1646,1),(b1647,1),(b438,1),(b876,1),(b1648,1),(b1160,1),(b513,1),(b1673,1),(b444,1),(b155,1),(b582,1),(b78,1),(b613,1),(b158,1),(b281,1),(b1675,1),(b1095,1),(b1651,1),(b1653,1),(b459,1),(b1682,1)],9),
    ([(b0,160),(b1,43),(b2,39),(b3,21),(b4,6),(b5,5),(b6,4),(b7,13),(b8,3),(b9,6),(b10,2),(b11,2),(b56,3),(b14,3),(b15,1),(b93,3),(b50,1),(b17,1),(b18,1),(b19,1),(b20,2),(b71,1),(b121,1),(b21,2),(b24,1),(b26,1),(b27,1),(b28,1),(b41,1),(b31,2),(b124,1),(b299,1),(b305,2),(b34,1),(b366,1),(b407,1),(b65,1),(b295,1),(b351,1),(b500,1),(b133,1),(b956,1),(b1654,1),(b312,1),(b682,1),(b317,1),(b1170,1),(b1684,1),(b379,1),(b468,1),(b1656,1),(b1380,1),(b55,1),(b430,1),(b1657,1),(b473,1),(b266,1),(b545,1),(b326,1),(b842,1),(b61,1),(b1546,1),(b333,1),(b477,1),(b1659,1),(b1526,1),(b210,1),(b339,1),(b393,1),(b1120,1),(b1686,1),(b1549,1),(b281,1),(b776,1),(b653,1),(b1531,1),(b1550,1),(b488,1),(b521,1),(b492,1),(b1690,1),(b529,1),(b1558,1)],9),
    ([(b0,161),(b1,49),(b2,19),(b3,16),(b4,5),(b5,8),(b6,6),(b7,5),(b8,5),(b9,2),(b10,2),(b11,3),(b56,2),(b12,3),(b13,4),(b14,1),(b47,2),(b15,1),(b93,2),(b16,1),(b17,3),(b18,2),(b20,1),(b121,2),(b22,2),(b24,2),(b28,2),(b41,3),(b252,1),(b122,1),(b123,1),(b315,1),(b306,1),(b32,1),(b125,1),(b305,1),(b34,2),(b242,1),(b35,1),(b36,1),(b366,1),(b368,1),(b590,1),(b485,2),(b351,1),(b161,1),(b245,1),(b1280,1),(b149,1),(b195,1),(b739,1),(b98,1),(b43,1),(b152,1),(b501,1),(b373,1),(b672,1),(b1532,1),(b1691,1),(b317,1),(b318,1),(b674,1),(b352,1),(b1692,1),(b902,1),(b791,1),(b574,1),(b544,1),(b705,1),(b508,1),(b1560,1),(b326,1),(b1693,1),(b509,1),(b268,1),(b438,1),(b1118,1),(b513,1),(b1694,1),(b76,1),(b1562,1),(b799,1),(b801,1),(b1370,1),(b1563,1),(b85,1),(b552,1),(b556,1),(b1095,1),(b518,1),(b1696,1),(b1376,1),(b1567,1),(b1379,1)],9),
    ([(b0,138),(b1,80),(b2,28),(b3,21),(b4,15),(b5,7),(b6,3),(b7,9),(b8,4),(b10,6),(b11,2),(b56,3),(b12,4),(b13,3),(b14,2),(b47,1),(b15,3),(b93,2),(b16,2),(b50,2),(b17,1),(b18,1),(b71,1),(b121,1),(b21,2),(b24,1),(b25,1),(b26,2),(b359,1),(b176,2),(b28,1),(b288,1),(b86,1),(b252,1),(b123,1),(b125,1),(b190,1),(b365,1),(b34,2),(b726,1),(b191,1),(b368,1),(b555,1),(b485,1),(b441,1),(b416,1),(b703,1),(b739,1),(b132,1),(b569,1),(b1569,1),(b312,1),(b1209,1),(b798,1),(b51,1),(b423,1),(b1347,1),(b201,1),(b1570,1),(b141,1),(b381,1),(b1571,1),(b145,1),(b430,1),(b676,1),(b1381,1),(b705,1),(b1104,1),(b821,1),(b325,1),(b1296,1),(b203,1),(b1697,1),(b545,1),(b822,1),(b546,1),(b477,1),(b1646,1),(b1647,1),(b1648,1),(b444,1),(b678,1),(b1120,1),(b585,1),(b158,1),(b684,1),(b217,1),(b1651,1),(b1653,1),(b1299,1),(b1574,1),(b1384,1),(b1387,1)],9),
    ([(b0,152),(b1,48),(b2,28),(b3,21),(b4,9),(b5,12),(b6,6),(b7,2),(b8,3),(b9,7),(b10,2),(b11,2),(b56,2),(b13,2),(b14,2),(b47,2),(b15,1),(b93,1),(b16,1),(b50,2),(b17,1),(b71,1),(b22,2),(b23,1),(b24,3),(b176,2),(b252,1),(b122,1),(b30,2),(b31,1),(b87,2),(b125,1),(b35,1),(b129,1),(b366,1),(b367,1),(b375,1),(b499,1),(b555,1),(b599,1),(b369,1),(b383,1),(b149,1),(b247,1),(b516,1),(b466,1),(b43,1),(b956,1),(b1654,1),(b249,1),(b45,1),(b46,1),(b422,1),(b49,1),(b200,1),(b1094,1),(b1698,1),(b319,1),(b1656,1),(b141,1),(b146,1),(b574,1),(b744,1),(b382,1),(b1657,1),(b508,1),(b473,1),(b265,1),(b474,1),(b842,1),(b1400,1),(b207,1),(b1659,1),(b210,1),(b155,1),(b76,1),(b1401,1),(b1699,1),(b1584,1),(b832,1),(b897,1),(b85,1),(b1305,1),(b1407,1),(b170,1),(b229,1),(b233,1),(b1703,1),(b241,1)],9),
    ([(b0,149),(b1,53),(b2,25),(b3,20),(b4,5),(b5,4),(b6,6),(b7,5),(b8,5),(b10,3),(b11,4),(b56,1),(b12,3),(b13,6),(b14,4),(b47,2),(b15,2),(b93,3),(b16,1),(b50,3),(b17,2),(b18,2),(b71,1),(b121,2),(b24,1),(b94,1),(b227,1),(b122,1),(b125,1),(b190,1),(b63,1),(b34,1),(b242,1),(b36,1),(b128,1),(b129,1),(b67,1),(b407,1),(b485,1),(b38,1),(b39,1),(b465,1),(b416,1),(b417,1),(b577,1),(b466,2),(b43,1),(b198,1),(b1075,1),(b312,1),(b249,1),(b1536,1),(b374,1),(b200,1),(b52,1),(b1347,1),(b253,1),(b818,1),(b1166,1),(b902,1),(b145,1),(b55,1),(b820,1),(b260,1),(b1704,1),(b575,1),(b904,1),(b823,1),(b206,1),(b207,1),(b826,1),(b1422,1),(b334,1),(b830,1),(b274,1),(b76,1),(b1005,1),(b862,1),(b1705,1),(b277,1),(b280,1),(b283,1),(b285,1),(b1314,1),(b85,1),(b217,1),(b1707,1),(b233,1),(b304,1),(b1712,1)],9),
    ([(b0,186),(b1,54),(b2,25),(b3,22),(b4,13),(b5,12),(b6,5),(b7,6),(b8,4),(b9,2),(b10,1),(b11,7),(b56,6),(b12,2),(b13,2),(b14,1),(b47,1),(b15,1),(b93,3),(b16,1),(b50,1),(b17,1),(b18,2),(b20,2),(b22,3),(b24,1),(b25,2),(b26,2),(b27,1),(b176,2),(b86,2),(b41,1),(b29,1),(b30,2),(b31,1),(b306,1),(b299,1),(b125,1),(b34,1),(b191,1),(b366,1),(b367,1),(b590,1),(b228,1),(b65,1),(b369,1),(b417,1),(b310,1),(b419,1),(b420,1),(b1713,1),(b249,1),(b602,1),(b1347,1),(b201,1),(b541,1),(b425,1),(b379,1),(b604,1),(b760,1),(b733,1),(b850,1),(b145,1),(b382,1),(b1322,1),(b1714,1),(b260,1),(b265,1),(b385,1),(b386,1),(b328,1),(b851,1),(b330,1),(b332,1),(b609,1),(b1715,1),(b547,1),(b582,1),(b277,1),(b344,1),(b551,1),(b217,1),(b1326,1),(b622,1),(b1720,1),(b488,1),(b561,1),(b364,1),(b1724,1)],9),
    ([(b0,153),(b1,50),(b2,24),(b3,13),(b4,7),(b5,7),(b6,3),(b7,4),(b8,5),(b10,2),(b11,5),(b56,1),(b12,3),(b13,4),(b14,4),(b15,3),(b93,1),(b50,1),(b17,1),(b18,1),(b19,3),(b21,1),(b22,1),(b25,1),(b26,2),(b41,1),(b126,1),(b31,2),(b32,2),(b292,1),(b33,1),(b191,1),(b35,1),(b36,1),(b590,1),(b228,2),(b499,1),(b295,1),(b308,1),(b245,1),(b284,1),(b417,1),(b567,1),(b98,1),(b466,1),(b420,1),(b637,1),(b421,1),(b1052,1),(b639,1),(b786,1),(b137,1),(b318,1),(b641,1),(b352,1),(b572,1),(b873,1),(b604,1),(b1725,1),(b431,1),(b1287,1),(b265,1),(b904,1),(b905,1),(b388,1),(b609,1),(b648,1),(b509,1),(b268,1),(b390,1),(b334,1),(b513,1),(b274,1),(b155,1),(b1726,1),(b1543,1),(b280,1),(b589,1),(b1338,1),(b409,1),(b1729,1),(b622,1),(b1732,1),(b597,1),(b178,1),(b459,1),(b1743,1)],9),
    ([(b0,171),(b1,47),(b2,28),(b3,23),(b4,12),(b5,11),(b6,4),(b7,3),(b8,5),(b9,2),(b10,5),(b11,5),(b12,2),(b47,1),(b15,2),(b93,1),(b16,1),(b50,1),(b17,3),(b19,2),(b20,1),(b71,1),(b121,2),(b21,2),(b22,2),(b23,1),(b24,1),(b25,1),(b26,1),(b176,1),(b41,3),(b30,1),(b31,1),(b123,1),(b306,1),(b124,1),(b32,1),(b446,1),(b365,2),(b34,1),(b336,1),(b128,1),(b612,1),(b39,1),(b192,1),(b295,1),(b351,1),(b500,1),(b247,2),(b346,1),(b637,1),(b1568,1),(b45,1),(b135,1),(b48,1),(b641,1),(b787,1),(b379,1),(b468,1),(b427,1),(b760,1),(b146,1),(b55,1),(b941,1),(b1744,1),(b325,1),(b999,1),(b474,1),(b203,1),(b545,1),(b148,1),(b648,1),(b1746,1),(b1323,1),(b443,1),(b1344,1),(b615,1),(b1747,1),(b955,1),(b621,1),(b226,1),(b1332,1),(b1015,1),(b1749,1),(b492,1),(b1394,1),(b1757,1)],9)]
    601 247377117176837384642492653369411327186246914866169699921997902704567962150401119544025549177989595948784142858975071942040099133273057385658141437326830259230393469322465663686056606212074692157331808377953095941264922117668678587541667915384660049248017411029591187671025854178475461424815869197783315256497999514552493409462621692425557893257380549216360146057444596977001763098592985915972461822021174570569271550142875083937449600091447326181834442650119828546913053897695395184430284800000000000000000000 611 692173096088373801731362104366923283248844184015996342324194807307152617527520651432945543379188091642006373824083064675806910444377463816520149052915372660007964811247510348928571587311576170377399307030538225575771627742473180238936807155130960650200448843903999593724693956715254352807059101976245900263124853908971979643197604534263096911335947320485176599562732485762214168835912056457550972750135414596007546794095911570340062404893086993335726222507499378200838248046264043892658667520000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass611 : Run 611 692173096088373801731362104366923283248844184015996342324194807307152617527520651432945543379188091642006373824083064675806910444377463816520149052915372660007964811247510348928571587311576170377399307030538225575771627742473180238936807155130960650200448843903999593724693956715254352807059101976245900263124853908971979643197604534263096911335947320485176599562732485762214168835912056457550972750135414596007546794095911570340062404893086993335726222507499378200838248046264043892658667520000000000000000000000000000 621 2031184456687052675647722899637090125572044190569328272001048816006222956454699777083293062975930694009311571230810077332641415615301949803676193387162834635159673458261162583968545052481815910270485456255276799351319290601764589386485412679123650062063831721582975366281986379597493394030029621711628012901921920996642208105090992258645913217572683348412575045876226818371780622259673947764950864339582416291029955021295147446138794106669737308585212088705776577367593312696623619135860899840000000000000000000000000000000000000 :=
  sound [
    ([(b0,156),(b1,54),(b2,28),(b3,27),(b4,6),(b5,14),(b6,11),(b7,9),(b8,3),(b9,1),(b10,1),(b11,3),(b56,2),(b12,4),(b13,2),(b47,3),(b15,1),(b93,3),(b50,2),(b17,2),(b18,1),(b19,2),(b20,3),(b121,1),(b21,1),(b22,1),(b23,1),(b24,1),(b26,1),(b27,2),(b28,1),(b89,1),(b41,2),(b227,3),(b31,1),(b32,1),(b34,2),(b129,1),(b366,1),(b485,1),(b38,1),(b416,1),(b192,1),(b665,1),(b308,1),(b194,1),(b480,1),(b635,1),(b466,1),(b134,1),(b501,1),(b49,1),(b786,1),(b423,1),(b201,1),(b1211,1),(b1029,1),(b573,1),(b574,1),(b256,1),(b1758,1),(b1382,1),(b822,1),(b433,1),(b207,1),(b438,1),(b1759,1),(b72,1),(b1760,1),(b714,1),(b1763,1),(b652,1),(b1765,1),(b1335,1),(b1768,1),(b518,1),(b1453,1),(b1413,1),(b1771,1),(b1047,1),(b1772,1),(b1773,1),(b233,1),(b1777,1)],9),
    ([(b0,144),(b1,43),(b2,30),(b3,20),(b4,10),(b5,6),(b6,3),(b7,7),(b8,5),(b9,6),(b10,2),(b11,1),(b56,1),(b12,2),(b13,1),(b14,3),(b47,1),(b15,4),(b16,1),(b50,1),(b17,3),(b18,1),(b20,1),(b121,1),(b23,1),(b24,2),(b25,1),(b26,2),(b27,2),(b359,2),(b176,1),(b30,1),(b315,1),(b33,1),(b34,1),(b336,1),(b36,1),(b590,1),(b598,1),(b499,1),(b441,1),(b39,1),(b321,1),(b65,1),(b157,1),(b247,2),(b566,1),(b421,1),(b1053,1),(b899,1),(b312,1),(b816,1),(b249,1),(b314,1),(b422,1),(b720,1),(b352,1),(b1247,1),(b379,1),(b141,1),(b256,1),(b744,1),(b260,1),(b1342,1),(b1778,1),(b1433,1),(b58,1),(b546,1),(b330,1),(b207,1),(b477,1),(b509,1),(b677,1),(b1249,1),(b1252,1),(b1779,1),(b277,1),(b1424,1),(b832,1),(b1781,1),(b1178,1),(b1475,1),(b1783,1),(b1784,1),(b1182,1),(b1185,1),(b233,1),(b459,1),(b1188,1),(b1789,1)],9),
    ([(b0,159),(b1,53),(b2,26),(b3,20),(b4,6),(b5,9),(b6,3),(b7,6),(b8,2),(b9,4),(b10,4),(b11,4),(b56,1),(b12,1),(b14,1),(b15,1),(b93,4),(b50,1),(b17,1),(b18,1),(b71,1),(b121,2),(b21,1),(b25,1),(b26,1),(b28,1),(b94,1),(b41,1),(b126,1),(b122,1),(b31,1),(b123,1),(b32,1),(b87,1),(b125,1),(b63,1),(b34,1),(b191,1),(b275,1),(b129,1),(b366,1),(b228,2),(b499,1),(b465,1),(b40,1),(b308,1),(b351,2),(b223,1),(b81,1),(b83,1),(b45,1),(b314,1),(b1155,1),(b200,1),(b1790,1),(b423,1),(b140,1),(b352,1),(b379,1),(b381,1),(b791,1),(b707,1),(b260,1),(b508,1),(b266,1),(b1159,1),(b1430,1),(b1262,1),(b1263,1),(b1791,1),(b1792,1),(b1793,1),(b799,1),(b862,1),(b1489,1),(b277,1),(b714,1),(b281,1),(b1794,1),(b588,1),(b1198,1),(b1199,1),(b1202,1),(b1095,1),(b1205,1),(b488,1),(b1797,1),(b492,1),(b661,1),(b1632,1)],9),
    ([(b0,146),(b1,66),(b2,20),(b3,16),(b4,12),(b5,5),(b6,6),(b7,7),(b8,4),(b9,3),(b10,4),(b11,2),(b56,4),(b12,3),(b13,3),(b14,2),(b47,1),(b15,2),(b93,1),(b16,1),(b50,1),(b17,3),(b18,2),(b20,1),(b21,1),(b22,3),(b24,2),(b25,2),(b27,1),(b94,1),(b122,2),(b30,2),(b124,1),(b32,1),(b87,2),(b292,1),(b275,1),(b367,1),(b228,1),(b139,1),(b489,1),(b243,1),(b245,1),(b369,1),(b223,1),(b370,1),(b577,1),(b703,1),(b98,2),(b501,1),(b570,1),(b316,1),(b317,1),(b1309,1),(b51,1),(b720,1),(b1210,1),(b201,1),(b1211,1),(b1798,1),(b788,1),(b425,1),(b379,1),(b382,1),(b1744,1),(b58,1),(b1213,1),(b745,1),(b326,1),(b385,1),(b386,1),(b1269,1),(b1303,1),(b330,1),(b793,1),(b509,1),(b1034,1),(b827,1),(b268,1),(b1799,1),(b513,1),(b1503,1),(b1035,1),(b1634,1),(b484,1),(b1120,1),(b1635,1),(b613,1),(b1640,1),(b518,1),(b1643,1),(b1046,1),(b488,1),(b697,1),(b1051,1)],9),
    ([(b0,155),(b1,49),(b2,28),(b3,21),(b4,10),(b5,7),(b6,4),(b7,6),(b8,3),(b9,1),(b10,3),(b11,3),(b56,1),(b12,1),(b13,3),(b14,1),(b47,1),(b15,5),(b93,2),(b16,2),(b18,3),(b19,2),(b20,1),(b71,1),(b121,1),(b24,2),(b27,1),(b359,1),(b176,1),(b28,1),(b86,1),(b41,1),(b126,1),(b122,1),(b29,1),(b31,2),(b123,1),(b315,2),(b32,1),(b34,1),(b726,1),(b191,1),(b36,2),(b129,2),(b37,1),(b67,1),(b368,1),(b228,1),(b499,1),(b500,1),(b1545,1),(b417,1),(b98,1),(b466,1),(b815,1),(b557,1),(b447,1),(b1054,1),(b423,1),(b140,1),(b1056,1),(b381,1),(b506,1),(b431,1),(b325,1),(b606,1),(b1312,1),(b1296,1),(b545,1),(b904,1),(b1060,1),(b905,1),(b745,1),(b546,1),(b59,1),(b1645,1),(b60,1),(b823,1),(b1061,1),(b1800,1),(b70,1),(b1801,1),(b513,1),(b155,1),(b1067,1),(b78,1),(b859,1),(b217,1),(b1070,1),(b1299,1),(b1453,1),(b1804,1),(b1805,1),(b1807,1),(b1812,1)],9),
    ([(b0,156),(b1,51),(b2,30),(b3,18),(b4,8),(b5,15),(b6,4),(b7,6),(b8,3),(b9,1),(b10,4),(b11,3),(b56,1),(b12,1),(b13,1),(b14,4),(b47,2),(b15,2),(b93,1),(b16,1),(b17,2),(b18,1),(b20,2),(b71,1),(b21,2),(b25,1),(b26,2),(b176,1),(b28,1),(b41,2),(b122,1),(b29,1),(b30,1),(b31,2),(b315,1),(b124,1),(b87,1),(b305,1),(b179,1),(b367,1),(b590,1),(b375,1),(b38,1),(b39,1),(b245,1),(b1482,1),(b1813,1),(b133,1),(b43,1),(b568,1),(b1075,1),(b1076,1),(b872,1),(b423,1),(b591,1),(b468,1),(b319,1),(b381,1),(b850,1),(b55,1),(b574,1),(b256,1),(b744,1),(b1078,1),(b941,1),(b676,1),(b265,1),(b474,1),(b1814,1),(b266,1),(b545,1),(b1815,1),(b385,1),(b1079,1),(b1080,1),(b207,1),(b510,1),(b268,1),(b438,1),(b1817,1),(b1082,1),(b1818,1),(b76,1),(b678,1),(b1819,1),(b281,1),(b1084,1),(b85,1),(b911,1),(b684,1),(b1305,1),(b1475,1),(b1823,1),(b1829,1),(b233,1),(b1833,1)],9),
    ([(b0,170),(b1,53),(b2,27),(b3,20),(b4,8),(b5,7),(b6,7),(b7,5),(b8,2),(b9,4),(b10,2),(b11,2),(b12,3),(b13,1),(b14,4),(b93,2),(b16,1),(b50,3),(b17,2),(b18,1),(b20,3),(b24,2),(b25,2),(b26,2),(b27,1),(b28,1),(b288,1),(b41,1),(b227,1),(b252,1),(b30,2),(b31,1),(b299,1),(b87,1),(b125,2),(b35,1),(b37,1),(b858,1),(b40,1),(b321,1),(b500,1),(b245,1),(b567,1),(b536,1),(b45,1),(b314,1),(b374,1),(b317,1),(b318,1),(b1347,1),(b1088,1),(b760,1),(b145,1),(b1036,1),(b1834,1),(b574,1),(b431,1),(b942,1),(b260,1),(b325,1),(b474,1),(b745,1),(b326,1),(b1835,1),(b1090,1),(b477,1),(b268,1),(b438,1),(b1836,1),(b582,1),(b1837,1),(b1489,1),(b549,1),(b277,1),(b395,1),(b1838,1),(b1314,1),(b1839,1),(b1178,1),(b779,1),(b1182,1),(b1185,1),(b455,1),(b1188,1),(b1844,1),(b661,1)],9),
    ([(b0,143),(b1,54),(b2,23),(b3,30),(b4,10),(b5,9),(b6,6),(b7,9),(b8,4),(b9,4),(b10,3),(b11,5),(b56,5),(b12,1),(b93,2),(b16,1),(b50,2),(b17,2),(b20,1),(b71,1),(b121,1),(b22,3),(b24,1),(b25,1),(b94,1),(b126,1),(b227,1),(b123,1),(b315,1),(b306,1),(b63,1),(b365,1),(b34,1),(b179,1),(b191,1),(b367,1),(b368,1),(b590,1),(b228,2),(b489,1),(b295,1),(b284,1),(b369,2),(b800,1),(b131,1),(b566,1),(b278,1),(b467,1),(b419,1),(b420,1),(b881,1),(b786,1),(b379,1),(b468,1),(b381,1),(b760,1),(b382,1),(b1322,1),(b508,1),(b325,1),(b1845,1),(b474,1),(b904,1),(b905,1),(b385,1),(b59,1),(b386,1),(b476,1),(b1546,1),(b333,1),(b477,1),(b1846,1),(b1503,1),(b582,1),(b393,1),(b484,1),(b1549,1),(b395,1),(b1198,1),(b1199,1),(b1202,1),(b1550,1),(b1383,1),(b808,1),(b1849,1),(b1205,1),(b488,1),(b697,1),(b1558,1)],9),
    ([(b0,184),(b1,43),(b2,16),(b3,24),(b4,16),(b5,13),(b6,6),(b7,7),(b8,3),(b9,2),(b10,5),(b11,3),(b56,2),(b12,4),(b13,2),(b14,3),(b15,2),(b93,1),(b50,1),(b18,2),(b20,2),(b121,2),(b22,1),(b23,1),(b176,1),(b28,2),(b41,1),(b227,1),(b315,1),(b124,2),(b32,1),(b87,1),(b292,1),(b63,1),(b305,1),(b336,1),(b191,1),(b37,1),(b367,1),(b228,1),(b139,1),(b489,1),(b39,1),(b192,1),(b65,1),(b243,1),(b295,1),(b161,1),(b369,1),(b417,1),(b247,1),(b703,1),(b98,1),(b419,1),(b421,1),(b1052,1),(b312,1),(b249,1),(b422,1),(b316,1),(b786,1),(b1210,1),(b1211,1),(b352,1),(b1396,1),(b506,1),(b941,1),(b431,1),(b1744,1),(b508,1),(b58,1),(b1213,1),(b1538,1),(b266,1),(b1560,1),(b1398,1),(b1850,1),(b60,1),(b330,1),(b1278,1),(b70,1),(b831,1),(b513,1),(b155,1),(b1851,1),(b1562,1),(b339,1),(b484,1),(b281,1),(b1563,1),(b217,1),(b1285,1),(b459,1),(b1567,1),(b1857,1)],9),
    ([(b0,149),(b1,45),(b2,17),(b3,15),(b4,5),(b5,7),(b6,8),(b7,9),(b8,3),(b9,1),(b10,3),(b11,3),(b12,4),(b13,3),(b14,3),(b15,4),(b93,3),(b16,1),(b18,2),(b19,3),(b20,2),(b71,1),(b121,1),(b21,2),(b22,1),(b26,3),(b28,1),(b41,1),(b126,1),(b30,1),(b31,5),(b125,1),(b292,1),(b34,1),(b726,1),(b336,1),(b191,1),(b36,1),(b129,1),(b366,1),(b367,1),(b499,1),(b465,1),(b351,3),(b662,1),(b132,1),(b879,1),(b42,1),(b1569,1),(b312,1),(b373,1),(b1209,1),(b1333,1),(b317,1),(b259,1),(b539,1),(b318,1),(b201,1),(b140,1),(b352,1),(b1858,1),(b1570,1),(b468,1),(b791,1),(b1571,1),(b55,1),(b506,1),(b430,1),(b1420,1),(b265,1),(b545,1),(b326,1),(b1288,1),(b1348,1),(b799,1),(b1293,1),(b832,1),(b588,1),(b217,1),(b168,1),(b169,1),(b1574,1),(b1860,1),(b1390,1),(b492,1),(b1864,1),(b898,1),(b1872,1)],9)]
    611 692173096088373801731362104366923283248844184015996342324194807307152617527520651432945543379188091642006373824083064675806910444377463816520149052915372660007964811247510348928571587311576170377399307030538225575771627742473180238936807155130960650200448843903999593724693956715254352807059101976245900263124853908971979643197604534263096911335947320485176599562732485762214168835912056457550972750135414596007546794095911570340062404893086993335726222507499378200838248046264043892658667520000000000000000000000000000 621 2031184456687052675647722899637090125572044190569328272001048816006222956454699777083293062975930694009311571230810077332641415615301949803676193387162834635159673458261162583968545052481815910270485456255276799351319290601764589386485412679123650062063831721582975366281986379597493394030029621711628012901921920996642208105090992258645913217572683348412575045876226818371780622259673947764950864339582416291029955021295147446138794106669737308585212088705776577367593312696623619135860899840000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass621 : Run 621 2031184456687052675647722899637090125572044190569328272001048816006222956454699777083293062975930694009311571230810077332641415615301949803676193387162834635159673458261162583968545052481815910270485456255276799351319290601764589386485412679123650062063831721582975366281986379597493394030029621711628012901921920996642208105090992258645913217572683348412575045876226818371780622259673947764950864339582416291029955021295147446138794106669737308585212088705776577367593312696623619135860899840000000000000000000000000000000000000 631 6463371649172515416786948254222402285819940527566321856920498366505932445765139799969705438407641321057273768405391732603272841834873757014336840027048130476568031119214757033575379559375200418075051784908755172660139917707780952321054620111793163729034131415562231364396062195846276664611752595871377776414207770023614197643148406100093944552143866778370727342634561640992884150680115695396735234178685069818769967218336608042919922597642729642284200439558760980371467656673319340423310797300820726513664000000000000000000000000000000000 :=
  sound [
    ([(b0,170),(b1,59),(b2,37),(b3,22),(b4,10),(b5,8),(b6,9),(b7,8),(b8,6),(b9,2),(b10,4),(b11,2),(b56,1),(b13,5),(b14,1),(b16,2),(b50,1),(b17,1),(b18,1),(b20,1),(b21,1),(b24,1),(b25,2),(b26,1),(b27,1),(b359,1),(b176,2),(b89,1),(b86,1),(b41,1),(b31,1),(b123,2),(b306,1),(b32,1),(b125,2),(b33,1),(b365,1),(b34,2),(b191,1),(b366,1),(b367,1),(b368,1),(b590,1),(b375,1),(b65,1),(b289,1),(b383,1),(b149,1),(b370,1),(b247,1),(b516,1),(b134,1),(b501,1),(b249,1),(b538,1),(b46,1),(b422,1),(b51,1),(b1094,1),(b318,1),(b1873,1),(b541,1),(b902,1),(b380,1),(b1874,1),(b574,1),(b265,1),(b474,1),(b1159,1),(b547,1),(b651,1),(b1875,1),(b862,1),(b212,1),(b82,1),(b613,1),(b1584,1),(b832,1),(b1876,1),(b216,1),(b551,1),(b518,1),(b1410,1),(b350,1),(b353,1),(b921,1),(b561,1),(b1877,1),(b1883,1)],9),
    ([(b0,140),(b1,62),(b2,24),(b3,26),(b4,9),(b5,8),(b6,2),(b7,4),(b8,6),(b9,3),(b10,3),(b11,5),(b56,1),(b12,2),(b13,4),(b14,2),(b47,1),(b15,3),(b93,3),(b16,3),(b50,2),(b17,1),(b18,1),(b71,1),(b121,1),(b22,3),(b24,1),(b359,1),(b126,1),(b227,1),(b122,1),(b30,1),(b87,1),(b63,1),(b305,1),(b365,1),(b191,1),(b35,1),(b38,1),(b465,1),(b65,1),(b500,1),(b284,1),(b223,1),(b567,1),(b466,1),(b248,1),(b134,1),(b137,1),(b572,1),(b1277,1),(b319,1),(b141,1),(b1884,1),(b1115,1),(b429,1),(b266,1),(b905,1),(b745,1),(b546,1),(b1885,1),(b329,1),(b1546,1),(b1421,1),(b438,1),(b269,1),(b271,1),(b1886,1),(b393,1),(b862,1),(b1549,1),(b158,1),(b281,1),(b1887,1),(b398,1),(b1123,1),(b589,1),(b776,1),(b1281,1),(b411,1),(b1550,1),(b1888,1),(b959,1),(b1892,1),(b1896,1),(b597,1),(b178,1),(b1558,1)],9),
    ([(b0,177),(b1,43),(b2,20),(b3,19),(b4,7),(b5,9),(b6,6),(b7,4),(b8,4),(b9,3),(b10,4),(b11,4),(b56,1),(b12,3),(b13,1),(b14,3),(b15,1),(b93,2),(b16,1),(b17,1),(b20,1),(b71,1),(b22,3),(b24,1),(b25,1),(b27,1),(b176,1),(b28,1),(b252,1),(b122,1),(b30,1),(b315,2),(b306,1),(b124,1),(b32,1),(b446,1),(b33,1),(b612,1),(b129,1),(b67,1),(b590,1),(b228,1),(b39,1),(b192,1),(b65,1),(b308,1),(b369,1),(b635,1),(b247,1),(b278,1),(b642,1),(b466,1),(b249,1),(b45,1),(b1286,1),(b1476,1),(b1426,1),(b1897,1),(b254,1),(b849,1),(b374,1),(b200,1),(b317,1),(b377,1),(b52,1),(b424,1),(b1485,1),(b320,1),(b941,1),(b575,1),(b203,1),(b1560,1),(b326,1),(b1898,1),(b477,1),(b1899,1),(b66,1),(b439,1),(b210,1),(b1562,1),(b1292,1),(b748,1),(b978,1),(b801,1),(b158,1),(b1900,1),(b1901,1),(b615,1),(b776,1),(b1563,1),(b955,1),(b1490,1),(b621,1),(b226,1),(b1491,1),(b927,1),(b1496,1),(b1567,1)],9),
    ([(b0,177),(b1,49),(b2,34),(b3,20),(b4,15),(b5,6),(b6,5),(b7,9),(b8,2),(b9,3),(b10,4),(b11,2),(b56,4),(b12,2),(b13,2),(b14,2),(b15,2),(b93,3),(b50,1),(b17,3),(b19,1),(b20,1),(b23,1),(b25,1),(b26,1),(b27,2),(b176,1),(b288,1),(b86,3),(b126,1),(b29,1),(b30,1),(b31,2),(b123,1),(b125,2),(b242,2),(b36,2),(b67,1),(b368,1),(b228,1),(b485,1),(b39,1),(b351,1),(b635,1),(b417,1),(b247,1),(b132,1),(b420,1),(b1569,1),(b1209,1),(b602,1),(b316,1),(b49,1),(b539,1),(b1211,1),(b352,1),(b202,1),(b425,1),(b1570,1),(b791,1),(b1571,1),(b146,1),(b1295,1),(b821,1),(b508,1),(b745,1),(b1000,1),(b385,1),(b59,1),(b1902,1),(b330,1),(b765,1),(b210,1),(b72,1),(b155,1),(b1504,1),(b78,1),(b799,1),(b801,1),(b652,1),(b1507,1),(b217,1),(b1903,1),(b1574,1),(b965,1),(b1517,1),(b1907,1),(b1910,1)],9),
    ([(b0,235),(b1,64),(b2,18),(b3,11),(b4,8),(b5,4),(b6,2),(b7,8),(b8,3),(b9,3),(b10,1),(b11,3),(b56,2),(b12,2),(b14,2),(b15,5),(b93,3),(b16,1),(b50,1),(b17,2),(b19,2),(b20,2),(b71,2),(b121,1),(b21,1),(b22,1),(b23,1),(b25,1),(b26,2),(b176,2),(b86,1),(b41,1),(b126,1),(b29,2),(b31,2),(b315,1),(b124,1),(b33,1),(b34,1),(b242,1),(b35,1),(b36,1),(b129,2),(b67,1),(b367,1),(b590,1),(b375,1),(b499,1),(b38,1),(b308,2),(b284,1),(b383,1),(b1482,1),(b247,1),(b516,1),(b133,1),(b1007,1),(b848,1),(b46,1),(b250,1),(b422,1),(b1172,1),(b51,1),(b1094,1),(b423,1),(b541,1),(b1246,1),(b379,1),(b1911,1),(b146,1),(b55,1),(b676,1),(b431,1),(b821,1),(b974,1),(b1912,1),(b265,1),(b976,1),(b745,1),(b59,1),(b677,1),(b1518,1),(b678,1),(b859,1),(b1584,1),(b588,1),(b897,1),(b1520,1),(b1913,1),(b684,1),(b1523,1),(b1903,1),(b1259,1),(b488,1),(b1907,1),(b1910,1)],9),
    ([(b0,234),(b1,53),(b2,28),(b3,21),(b4,14),(b5,12),(b6,3),(b7,9),(b8,1),(b9,2),(b10,3),(b11,4),(b56,1),(b12,4),(b13,3),(b14,1),(b47,2),(b93,2),(b50,1),(b17,1),(b18,1),(b19,1),(b20,2),(b23,1),(b24,2),(b25,3),(b26,2),(b41,2),(b126,2),(b252,1),(b122,1),(b29,1),(b30,2),(b138,1),(b315,1),(b124,1),(b32,1),(b125,1),(b190,1),(b33,2),(b63,1),(b336,1),(b35,1),(b36,1),(b129,1),(b67,1),(b367,1),(b590,1),(b307,1),(b38,3),(b39,1),(b465,1),(b40,1),(b308,1),(b567,1),(b879,1),(b98,1),(b466,1),(b419,1),(b248,1),(b1007,1),(b848,1),(b312,1),(b682,1),(b1172,1),(b251,1),(b318,1),(b1347,1),(b468,1),(b1115,1),(b456,1),(b256,1),(b707,1),(b342,1),(b1912,1),(b329,1),(b330,1),(b267,1),(b1524,1),(b510,1),(b1914,1),(b1915,1),(b273,1),(b513,1),(b549,1),(b613,1),(b395,1),(b1227,1),(b1123,1),(b1916,1),(b1913,1),(b291,1),(b1918,1),(b297,1),(b1232,1)],9),
    ([(b0,155),(b1,62),(b2,24),(b3,18),(b4,12),(b5,13),(b6,5),(b7,6),(b8,4),(b9,2),(b10,4),(b11,4),(b56,3),(b12,2),(b13,2),(b14,2),(b47,1),(b93,1),(b16,1),(b50,1),(b17,3),(b21,1),(b22,2),(b24,1),(b25,1),(b26,1),(b27,2),(b176,1),(b288,1),(b41,1),(b126,1),(b252,1),(b29,1),(b138,1),(b32,1),(b292,1),(b365,1),(b179,1),(b336,1),(b366,1),(b367,1),(b228,1),(b39,1),(b500,1),(b157,1),(b369,2),(b247,1),(b739,1),(b879,2),(b43,1),(b419,1),(b568,1),(b536,1),(b1233,1),(b1234,1),(b314,1),(b422,1),(b1476,1),(b377,1),(b318,1),(b52,1),(b1347,1),(b425,1),(b1485,1),(b1919,1),(b1235,1),(b381,1),(b456,1),(b1920,1),(b382,1),(b322,1),(b1171,1),(b323,1),(b545,1),(b904,1),(b385,1),(b386,1),(b207,1),(b66,1),(b335,1),(b338,1),(b274,1),(b76,1),(b582,1),(b280,1),(b1921,1),(b832,1),(b85,1),(b1490,1),(b90,1),(b1244,1),(b1923,1),(b1924,1),(b233,1),(b1933,1)],9),
    ([(b0,167),(b1,66),(b2,29),(b3,24),(b4,10),(b5,13),(b6,4),(b7,5),(b8,6),(b9,6),(b10,2),(b11,4),(b56,4),(b12,1),(b13,1),(b14,5),(b15,3),(b93,2),(b16,2),(b50,2),(b17,2),(b18,1),(b19,1),(b71,2),(b24,1),(b26,1),(b28,1),(b94,1),(b86,1),(b41,2),(b29,1),(b30,1),(b31,1),(b123,2),(b306,1),(b87,1),(b125,1),(b292,1),(b33,1),(b305,1),(b365,1),(b191,1),(b612,1),(b129,1),(b37,1),(b499,1),(b465,1),(b416,2),(b1140,1),(b295,1),(b308,1),(b245,1),(b369,1),(b417,1),(b466,2),(b568,1),(b372,1),(b1075,1),(b1820,1),(b872,1),(b423,2),(b378,1),(b1245,1),(b425,1),(b145,1),(b574,1),(b744,1),(b431,1),(b260,1),(b1538,1),(b745,1),(b1079,1),(b1348,1),(b389,1),(b268,1),(b1082,1),(b1935,1),(b155,1),(b748,1),(b1936,1),(b1504,1),(b862,1),(b277,1),(b588,1),(b955,1),(b911,1),(b163,1),(b1453,1),(b455,1),(b927,1),(b1942,1)],9),
    ([(b0,145),(b1,58),(b2,27),(b3,28),(b4,6),(b5,3),(b6,4),(b7,3),(b8,6),(b9,3),(b10,4),(b56,3),(b12,2),(b13,2),(b14,3),(b15,1),(b93,2),(b16,2),(b50,1),(b17,4),(b19,2),(b71,1),(b121,2),(b22,2),(b23,1),(b24,2),(b26,1),(b27,1),(b176,1),(b28,1),(b288,1),(b86,1),(b41,1),(b30,1),(b237,1),(b31,1),(b315,2),(b299,1),(b33,1),(b34,1),(b726,1),(b36,1),(b129,1),(b228,1),(b485,2),(b858,1),(b192,1),(b244,1),(b500,1),(b577,1),(b278,1),(b879,1),(b1943,1),(b727,1),(b816,1),(b249,1),(b45,1),(b314,1),(b1333,1),(b539,1),(b728,1),(b425,1),(b468,1),(b319,1),(b381,1),(b819,1),(b55,1),(b429,1),(b942,1),(b342,1),(b325,1),(b729,1),(b266,1),(b1348,1),(b1945,1),(b476,1),(b765,1),(b438,1),(b1801,1),(b582,1),(b859,1),(b613,1),(b281,1),(b214,1),(b1093,1),(b588,1),(b776,1),(b732,1),(b1095,1),(b1475,1),(b738,1),(b965,1),(b1804,1),(b1390,1),(b1807,1),(b1949,1)],9),
    ([(b0,141),(b1,51),(b2,23),(b3,15),(b4,10),(b5,8),(b6,12),(b7,9),(b8,6),(b9,6),(b10,7),(b11,3),(b56,6),(b12,1),(b14,2),(b47,1),(b15,1),(b93,2),(b17,1),(b18,1),(b19,1),(b121,2),(b25,1),(b359,1),(b94,1),(b41,1),(b31,1),(b306,1),(b32,1),(b87,1),(b125,1),(b190,1),(b129,1),(b67,1),(b368,1),(b590,1),(b375,1),(b40,1),(b416,1),(b295,1),(b665,1),(b308,1),(b500,1),(b194,1),(b246,1),(b1813,1),(b526,1),(b537,1),(b374,1),(b317,1),(b201,1),(b319,1),(b381,1),(b742,1),(b256,1),(b974,1),(b1950,1),(b976,1),(b745,1),(b326,1),(b385,1),(b59,1),(b477,1),(b509,1),(b1117,1),(b438,1),(b1817,1),(b1818,1),(b1489,1),(b1120,1),(b801,1),(b1819,1),(b613,1),(b1951,1),(b776,1),(b653,1),(b1605,1),(b1383,1),(b1410,1),(b751,1),(b1823,1),(b521,1),(b1955,1),(b1958,1),(b1606,1),(b529,1),(b1962,1)],9)]
    621 2031184456687052675647722899637090125572044190569328272001048816006222956454699777083293062975930694009311571230810077332641415615301949803676193387162834635159673458261162583968545052481815910270485456255276799351319290601764589386485412679123650062063831721582975366281986379597493394030029621711628012901921920996642208105090992258645913217572683348412575045876226818371780622259673947764950864339582416291029955021295147446138794106669737308585212088705776577367593312696623619135860899840000000000000000000000000000000000000 631 6463371649172515416786948254222402285819940527566321856920498366505932445765139799969705438407641321057273768405391732603272841834873757014336840027048130476568031119214757033575379559375200418075051784908755172660139917707780952321054620111793163729034131415562231364396062195846276664611752595871377776414207770023614197643148406100093944552143866778370727342634561640992884150680115695396735234178685069818769967218336608042919922597642729642284200439558760980371467656673319340423310797300820726513664000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass631 : Run 631 6463371649172515416786948254222402285819940527566321856920498366505932445765139799969705438407641321057273768405391732603272841834873757014336840027048130476568031119214757033575379559375200418075051784908755172660139917707780952321054620111793163729034131415562231364396062195846276664611752595871377776414207770023614197643148406100093944552143866778370727342634561640992884150680115695396735234178685069818769967218336608042919922597642729642284200439558760980371467656673319340423310797300820726513664000000000000000000000000000000000 641 17630272983752401636618534072163422971297315876198435000557724254242963350034654854282644876837574397865905466804385197651332749944889358690880720689806111864430499175747352826791612920765569724154376077794952395641698363138130076804675046646717268201960035301585186446969089850599256723744108891253476293055121416040414896280070874626852446932931372206861053290411130713336069046834668675955296525888891684134582715540193039421112209419554483979000131795049410590349433304127540852487584533096810004703572592542351360000000000000000000000000000000 :=
  sound [
    ([(b0,152),(b1,64),(b2,33),(b3,15),(b4,11),(b5,5),(b6,3),(b7,7),(b8,2),(b9,2),(b10,7),(b11,3),(b56,2),(b12,2),(b13,3),(b14,1),(b15,2),(b93,1),(b16,2),(b17,1),(b18,1),(b20,1),(b121,2),(b26,1),(b176,1),(b29,1),(b30,1),(b237,2),(b123,1),(b315,1),(b124,1),(b87,1),(b305,1),(b129,2),(b368,1),(b65,1),(b500,1),(b195,1),(b110,1),(b247,1),(b311,1),(b467,1),(b134,1),(b420,1),(b536,1),(b672,1),(b314,1),(b682,1),(b422,1),(b374,1),(b674,1),(b201,1),(b1963,1),(b1396,1),(b544,1),(b431,1),(b821,1),(b508,1),(b266,1),(b1398,1),(b1835,1),(b1608,1),(b477,1),(b1421,1),(b1610,1),(b1964,1),(b1836,1),(b651,1),(b1965,1),(b1966,1),(b1967,1),(b1503,1),(b1968,1),(b339,1),(b582,1),(b772,1),(b1837,1),(b549,1),(b801,1),(b158,1),(b281,1),(b776,1),(b552,1),(b556,1),(b1971,1),(b1972,1),(b1095,1),(b1729,1),(b1973,1),(b1975,1),(b779,1),(b1978,1),(b1981,1)],9),
    ([(b0,175),(b1,52),(b2,20),(b3,19),(b4,16),(b5,8),(b6,11),(b7,9),(b8,6),(b9,2),(b10,1),(b11,2),(b56,2),(b12,5),(b13,1),(b14,2),(b15,2),(b93,1),(b16,2),(b50,3),(b17,1),(b18,1),(b20,1),(b71,1),(b121,1),(b22,1),(b23,3),(b24,1),(b25,1),(b26,1),(b28,2),(b94,1),(b41,2),(b31,1),(b190,1),(b365,1),(b191,2),(b129,2),(b368,1),(b465,1),(b65,1),(b295,1),(b308,1),(b671,1),(b194,1),(b1419,1),(b577,1),(b703,1),(b739,1),(b143,1),(b467,2),(b134,1),(b420,1),(b1568,1),(b569,1),(b312,1),(b373,1),(b785,1),(b1536,1),(b1426,1),(b317,1),(b571,1),(b201,1),(b140,1),(b468,1),(b319,1),(b1420,1),(b821,1),(b508,1),(b1704,1),(b1619,1),(b1983,1),(b326,1),(b1984,1),(b510,1),(b1986,1),(b334,1),(b210,1),(b651,1),(b582,1),(b549,1),(b1120,1),(b801,1),(b585,1),(b1227,1),(b1988,1),(b1991,1),(b593,1),(b808,1),(b168,1),(b1232,1),(b1997,1),(b1712,1)],9),
    ([(b0,178),(b1,52),(b2,32),(b3,14),(b4,10),(b5,11),(b6,8),(b7,7),(b8,5),(b9,3),(b10,1),(b11,4),(b56,2),(b12,4),(b13,4),(b14,2),(b15,1),(b93,3),(b16,3),(b17,4),(b19,1),(b20,1),(b71,1),(b121,2),(b21,1),(b23,1),(b25,2),(b26,1),(b27,3),(b176,2),(b86,1),(b126,1),(b123,1),(b124,1),(b125,1),(b33,1),(b179,1),(b242,2),(b191,1),(b36,1),(b275,1),(b129,1),(b366,1),(b368,1),(b499,1),(b599,1),(b65,1),(b295,1),(b308,1),(b500,1),(b480,1),(b247,1),(b1331,1),(b536,1),(b600,1),(b1234,1),(b312,1),(b313,1),(b570,1),(b422,1),(b374,1),(b539,1),(b1112,1),(b202,1),(b319,1),(b1235,1),(b430,1),(b257,1),(b821,1),(b607,1),(b59,1),(b1270,1),(b510,1),(b1249,1),(b1998,1),(b831,1),(b1999,1),(b582,1),(b78,1),(b158,1),(b776,1),(b216,1),(b2000,1),(b1720,1),(b1244,1),(b1909,1),(b2004,1),(b2005,1),(b1724,1),(b898,1),(b1275,1)],9),
    ([(b0,145),(b1,56),(b2,28),(b3,18),(b4,7),(b5,5),(b6,6),(b7,10),(b8,7),(b9,3),(b10,4),(b56,2),(b12,3),(b13,1),(b15,1),(b93,1),(b16,2),(b17,3),(b19,1),(b121,1),(b21,2),(b23,1),(b24,1),(b25,1),(b27,1),(b176,1),(b28,1),(b41,1),(b122,2),(b30,1),(b124,1),(b33,1),(b193,1),(b191,1),(b127,1),(b129,1),(b67,1),(b366,1),(b367,1),(b590,1),(b375,1),(b465,1),(b295,1),(b149,1),(b133,1),(b466,1),(b420,1),(b1007,1),(b536,1),(b312,1),(b175,1),(b250,1),(b48,1),(b1276,1),(b849,1),(b374,1),(b539,1),(b1245,1),(b201,1),(b1963,1),(b140,1),(b643,1),(b425,1),(b1722,1),(b902,1),(b1911,1),(b1725,1),(b430,1),(b763,1),(b203,1),(b266,1),(b905,1),(b1270,1),(b433,1),(b1263,1),(b2006,1),(b271,1),(b548,1),(b210,1),(b2007,1),(b1279,1),(b801,1),(b82,1),(b281,1),(b832,1),(b486,1),(b653,1),(b1283,1),(b1732,1),(b921,1),(b693,1),(b1275,1),(b2015,1)],9),
    ([(b0,182),(b1,50),(b2,21),(b3,9),(b4,7),(b5,12),(b6,4),(b7,4),(b8,6),(b9,2),(b10,4),(b11,1),(b56,3),(b12,1),(b13,2),(b14,1),(b47,2),(b15,2),(b16,3),(b50,1),(b17,1),(b19,1),(b20,1),(b121,1),(b24,1),(b176,1),(b28,1),(b94,1),(b29,1),(b31,1),(b138,1),(b242,1),(b128,1),(b37,1),(b67,1),(b366,1),(b368,1),(b375,1),(b307,1),(b39,1),(b192,1),(b671,1),(b149,1),(b847,1),(b134,1),(b568,1),(b420,1),(b44,1),(b312,1),(b537,1),(b672,1),(b254,1),(b1276,1),(b49,2),(b317,1),(b1484,1),(b423,1),(b674,1),(b787,1),(b789,1),(b319,1),(b146,1),(b941,1),(b507,1),(b821,1),(b606,1),(b58,1),(b745,1),(b326,1),(b1269,1),(b207,1),(b1526,1),(b877,1),(b74,1),(b1279,1),(b77,1),(b862,1),(b1951,1),(b1747,1),(b88,1),(b217,1),(b1531,1),(b1283,1),(b716,1),(b2018,1),(b92,1),(b959,1),(b455,1),(b1958,1),(b233,1),(b2021,1),(b1962,1),(b2030,1)],9),
    ([(b0,162),(b1,56),(b2,28),(b3,17),(b4,7),(b5,8),(b6,6),(b7,4),(b8,6),(b9,3),(b10,4),(b11,3),(b12,3),(b13,3),(b14,2),(b47,1),(b15,3),(b93,2),(b16,1),(b17,1),(b20,1),(b71,1),(b21,2),(b22,2),(b23,1),(b26,1),(b176,2),(b126,1),(b122,1),(b29,1),(b30,2),(b31,2),(b123,1),(b315,1),(b87,1),(b191,1),(b127,1),(b366,1),(b368,1),(b38,1),(b40,1),(b65,1),(b161,1),(b110,1),(b247,1),(b278,1),(b703,1),(b224,1),(b899,1),(b135,1),(b46,1),(b557,1),(b1532,1),(b49,1),(b849,1),(b374,1),(b539,1),(b1347,1),(b1963,1),(b469,1),(b146,1),(b260,1),(b999,1),(b265,1),(b745,1),(b476,1),(b148,1),(b150,1),(b2031,1),(b151,1),(b438,1),(b2032,1),(b1964,1),(b274,1),(b723,1),(b1968,1),(b978,1),(b277,1),(b1763,1),(b280,1),(b2033,1),(b776,1),(b486,1),(b88,1),(b2036,1),(b2038,1),(b1015,1),(b2039,1),(b1981,1),(b2040,1),(b2048,1)],9),
    ([(b0,232),(b1,54),(b2,22),(b3,17),(b4,9),(b5,8),(b6,5),(b7,6),(b8,4),(b9,2),(b10,3),(b11,4),(b56,1),(b12,2),(b13,2),(b14,2),(b47,1),(b15,3),(b16,1),(b50,2),(b18,1),(b20,2),(b121,1),(b24,2),(b25,1),(b26,1),(b27,1),(b176,1),(b94,1),(b41,1),(b30,1),(b31,1),(b315,2),(b726,1),(b179,1),(b129,1),(b37,1),(b67,1),(b368,1),(b228,1),(b375,1),(b499,1),(b38,1),(b40,1),(b416,1),(b194,1),(b1419,1),(b247,1),(b642,1),(b466,1),(b196,1),(b420,1),(b198,1),(b44,1),(b45,1),(b46,1),(b200,1),(b1029,1),(b146,1),(b2049,1),(b507,1),(b904,1),(b745,1),(b1000,1),(b2050,1),(b207,1),(b477,1),(b1986,1),(b2051,1),(b2053,1),(b876,1),(b1091,1),(b2055,1),(b74,1),(b2058,1),(b77,1),(b1092,1),(b801,1),(b2060,1),(b158,1),(b2061,1),(b776,1),(b2062,1),(b217,1),(b1097,1),(b92,1),(b1099,1),(b2065,1),(b1047,1),(b233,1),(b1997,1),(b1110,1)],9),
    ([(b0,164),(b1,50),(b2,27),(b3,24),(b4,13),(b5,13),(b6,5),(b7,7),(b8,4),(b9,2),(b10,2),(b11,3),(b56,4),(b12,1),(b13,3),(b15,2),(b93,1),(b17,1),(b71,2),(b22,1),(b25,2),(b26,1),(b176,1),(b41,1),(b122,1),(b29,1),(b31,2),(b315,1),(b292,1),(b33,1),(b193,1),(b127,1),(b129,1),(b598,1),(b38,1),(b441,1),(b39,1),(b321,1),(b243,1),(b308,1),(b245,1),(b642,1),(b421,1),(b719,1),(b224,1),(b1053,1),(b313,1),(b249,1),(b45,1),(b1854,1),(b1641,1),(b318,1),(b52,1),(b1111,1),(b352,1),(b425,1),(b381,1),(b1114,1),(b2066,1),(b1116,1),(b257,1),(b821,1),(b260,1),(b508,1),(b575,1),(b265,1),(b385,1),(b61,1),(b150,1),(b2067,1),(b151,1),(b268,1),(b876,1),(b2068,1),(b210,1),(b155,1),(b1119,1),(b2069,1),(b277,1),(b801,1),(b158,1),(b1124,1),(b2071,1),(b2004,1),(b294,1),(b1139,1),(b459,1),(b2082,1)],9),
    ([(b0,168),(b1,48),(b2,27),(b3,19),(b4,9),(b5,11),(b6,4),(b7,7),(b8,3),(b9,4),(b10,1),(b56,3),(b12,5),(b13,1),(b14,2),(b15,1),(b93,3),(b16,1),(b17,1),(b19,2),(b20,2),(b21,1),(b22,1),(b23,1),(b24,1),(b25,2),(b26,2),(b176,1),(b86,1),(b41,2),(b252,1),(b30,1),(b87,3),(b125,1),(b33,1),(b365,1),(b34,1),(b242,1),(b590,1),(b228,1),(b258,1),(b351,1),(b662,1),(b196,1),(b175,1),(b135,1),(b602,1),(b48,1),(b1333,1),(b200,1),(b1077,1),(b539,1),(b1055,1),(b1963,1),(b140,1),(b1798,1),(b1141,1),(b55,1),(b2083,1),(b431,1),(b342,1),(b821,1),(b325,1),(b999,1),(b905,1),(b59,1),(b1134,1),(b1348,1),(b61,1),(b148,1),(b509,1),(b2084,1),(b210,1),(b1145,1),(b1062,1),(b155,1),(b859,1),(b583,1),(b1543,1),(b588,1),(b1383,1),(b1151,1),(b349,1),(b1015,1),(b1390,1),(b492,1),(b2086,1),(b1074,1),(b2094,1)],9),
    ([(b0,183),(b1,52),(b2,22),(b3,15),(b4,14),(b5,5),(b6,7),(b7,6),(b8,5),(b9,4),(b10,1),(b11,1),(b56,1),(b12,1),(b13,3),(b14,3),(b47,1),(b15,1),(b93,1),(b16,2),(b50,1),(b17,1),(b18,1),(b19,2),(b121,1),(b23,1),(b25,1),(b27,2),(b359,1),(b176,1),(b28,1),(b94,1),(b41,2),(b126,1),(b31,1),(b124,1),(b299,1),(b125,1),(b34,1),(b242,1),(b35,1),(b129,1),(b590,2),(b375,1),(b407,1),(b38,1),(b243,1),(b308,1),(b194,1),(b466,1),(b501,1),(b601,1),(b48,1),(b1077,1),(b539,1),(b318,1),(b52,1),(b140,1),(b818,1),(b202,1),(b103,1),(b468,1),(b1396,1),(b1029,1),(b55,1),(b256,1),(b744,1),(b820,1),(b941,1),(b575,1),(b905,1),(b59,1),(b1398,1),(b2095,1),(b433,1),(b2096,1),(b826,1),(b438,1),(b2097,1),(b1081,1),(b830,1),(b1160,1),(b2099,1),(b484,1),(b613,1),(b405,1),(b518,1),(b1383,1),(b2100,1),(b1410,1),(b1047,1),(b923,1),(b1087,1),(b2106,1),(b935,1)],9)]
    631 6463371649172515416786948254222402285819940527566321856920498366505932445765139799969705438407641321057273768405391732603272841834873757014336840027048130476568031119214757033575379559375200418075051784908755172660139917707780952321054620111793163729034131415562231364396062195846276664611752595871377776414207770023614197643148406100093944552143866778370727342634561640992884150680115695396735234178685069818769967218336608042919922597642729642284200439558760980371467656673319340423310797300820726513664000000000000000000000000000000000 641 17630272983752401636618534072163422971297315876198435000557724254242963350034654854282644876837574397865905466804385197651332749944889358690880720689806111864430499175747352826791612920765569724154376077794952395641698363138130076804675046646717268201960035301585186446969089850599256723744108891253476293055121416040414896280070874626852446932931372206861053290411130713336069046834668675955296525888891684134582715540193039421112209419554483979000131795049410590349433304127540852487584533096810004703572592542351360000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass641 : Run 641 17630272983752401636618534072163422971297315876198435000557724254242963350034654854282644876837574397865905466804385197651332749944889358690880720689806111864430499175747352826791612920765569724154376077794952395641698363138130076804675046646717268201960035301585186446969089850599256723744108891253476293055121416040414896280070874626852446932931372206861053290411130713336069046834668675955296525888891684134582715540193039421112209419554483979000131795049410590349433304127540852487584533096810004703572592542351360000000000000000000000000000000 651 52516959215169032171095538477103629798788145833116099765454653252886472057893293441661608183743857151873493276397082725616108224405943632591763055329029885302936117968521731388630304038309887937561815787079002469196756169293069268720029465965714506849980585453245939750057441513546753485332217277902192513739392886254194391909953850923862574731955180670712924897862137848085253878178038808204336771485307512025908466911493798315726182608408608562028427822395642584953973702171892346464899973885556825242882640979331251594854400000000000000000000000000000000 :=
  sound [
    ([(b0,169),(b1,52),(b2,31),(b3,13),(b4,11),(b5,8),(b6,8),(b7,8),(b8,3),(b9,2),(b10,3),(b11,1),(b56,2),(b12,2),(b13,5),(b47,1),(b15,2),(b93,1),(b16,3),(b17,4),(b18,1),(b20,1),(b21,1),(b22,1),(b24,1),(b25,1),(b27,1),(b359,2),(b28,1),(b86,2),(b31,1),(b124,1),(b299,1),(b446,1),(b125,1),(b365,1),(b375,1),(b499,1),(b441,1),(b39,1),(b321,1),(b500,1),(b245,1),(b567,1),(b134,1),(b1053,1),(b2107,1),(b2108,1),(b314,1),(b250,1),(b936,1),(b937,1),(b602,1),(b52,1),(b1170,1),(b319,1),(b1396,1),(b733,1),(b1089,1),(b506,1),(b256,1),(b941,1),(b257,1),(b1420,1),(b58,1),(b546,1),(b1398,1),(b1270,1),(b851,1),(b945,1),(b2109,1),(b333,1),(b477,1),(b1421,1),(b268,1),(b651,1),(b1118,1),(b948,1),(b484,1),(b1122,1),(b952,1),(b2112,1),(b90,1),(b294,1),(b1107,1),(b1275,1),(b2119,1),(b973,1),(b2120,1)],9),
    ([(b0,140),(b1,58),(b2,20),(b3,13),(b4,6),(b5,10),(b6,3),(b7,8),(b8,2),(b9,4),(b10,3),(b11,3),(b12,4),(b13,3),(b14,2),(b47,1),(b15,3),(b93,2),(b16,2),(b17,2),(b20,1),(b121,2),(b21,1),(b23,1),(b24,1),(b26,1),(b27,1),(b359,1),(b176,1),(b28,1),(b94,1),(b86,1),(b252,1),(b122,1),(b31,2),(b87,3),(b33,1),(b305,1),(b191,1),(b35,1),(b367,1),(b499,1),(b307,1),(b485,1),(b38,1),(b65,1),(b308,1),(b370,1),(b247,1),(b739,1),(b143,1),(b420,1),(b312,1),(b314,1),(b48,1),(b1426,1),(b1276,1),(b673,1),(b849,2),(b374,1),(b798,1),(b1113,1),(b873,1),(b379,1),(b381,1),(b506,1),(b763,1),(b1420,1),(b508,1),(b432,1),(b325,1),(b1270,1),(b329,1),(b437,1),(b334,1),(b1279,1),(b2121,1),(b82,1),(b158,1),(b979,1),(b1614,1),(b653,1),(b163,1),(b2124,1),(b1283,1),(b349,1),(b2128,1),(b1131,1),(b984,1),(b2132,1),(b1275,1),(b2136,1),(b2141,1)],9),
    ([(b0,182),(b1,51),(b2,27),(b3,15),(b4,10),(b5,7),(b6,7),(b7,4),(b8,6),(b9,5),(b10,5),(b11,1),(b56,2),(b12,6),(b14,1),(b16,1),(b17,3),(b18,2),(b20,1),(b71,1),(b22,1),(b23,1),(b24,1),(b25,2),(b26,1),(b28,1),(b94,1),(b41,1),(b32,1),(b87,1),(b34,1),(b36,1),(b127,1),(b129,1),(b37,1),(b366,1),(b367,1),(b38,1),(b192,1),(b195,1),(b247,1),(b346,1),(b134,1),(b420,1),(b956,1),(b600,1),(b45,1),(b672,1),(b1476,1),(b1276,1),(b49,1),(b759,1),(b377,1),(b674,1),(b201,1),(b997,1),(b1485,1),(b873,1),(b379,1),(b789,1),(b319,1),(b998,1),(b204,1),(b59,1),(b1142,1),(b329,1),(b2096,1),(b509,1),(b1003,1),(b1144,1),(b210,1),(b1279,1),(b2142,1),(b78,1),(b484,1),(b2144,1),(b1620,1),(b2146,1),(b214,1),(b832,1),(b405,1),(b1490,1),(b88,1),(b2147,1),(b1283,1),(b1491,1),(b521,1),(b2149,1),(b1019,1),(b2152,1),(b529,1),(b1496,1)],9),
    ([(b0,189),(b1,47),(b2,34),(b3,19),(b4,10),(b5,6),(b6,7),(b7,10),(b8,4),(b9,3),(b10,5),(b11,2),(b56,1),(b12,4),(b13,4),(b14,3),(b47,2),(b15,2),(b93,2),(b16,1),(b17,1),(b18,2),(b20,1),(b121,1),(b22,1),(b23,1),(b25,1),(b176,2),(b94,1),(b124,1),(b32,1),(b299,1),(b87,1),(b34,1),(b242,1),(b191,2),(b127,1),(b590,1),(b40,1),(b599,1),(b218,1),(b65,1),(b1154,1),(b195,1),(b246,1),(b247,1),(b703,1),(b133,1),(b346,1),(b134,1),(b312,1),(b1027,1),(b1040,1),(b46,1),(b2153,1),(b49,1),(b374,1),(b2154,1),(b377,1),(b423,1),(b761,1),(b506,1),(b544,1),(b474,1),(b266,1),(b905,1),(b59,1),(b2155,1),(b1033,1),(b333,1),(b2031,1),(b2156,1),(b2157,1),(b769,1),(b651,1),(b582,1),(b1504,1),(b862,1),(b549,1),(b281,1),(b776,1),(b1507,1),(b552,1),(b88,1),(b556,1),(b1383,1),(b779,1),(b2161,1),(b1517,1),(b2040,1),(b2048,1)],9),
    ([(b0,216),(b1,62),(b2,21),(b3,22),(b4,11),(b5,7),(b6,6),(b7,9),(b8,4),(b9,1),(b10,3),(b11,1),(b56,2),(b12,3),(b13,2),(b14,1),(b47,1),(b93,1),(b16,1),(b50,2),(b17,1),(b18,2),(b19,1),(b20,2),(b22,1),(b28,1),(b94,1),(b126,2),(b227,2),(b29,1),(b30,2),(b237,1),(b124,1),(b125,2),(b63,1),(b34,1),(b191,2),(b67,1),(b366,1),(b367,1),(b309,1),(b590,1),(b499,1),(b40,1),(b192,1),(b65,1),(b295,1),(b308,1),(b480,1),(b466,1),(b420,1),(b569,1),(b785,1),(b46,1),(b1286,1),(b317,1),(b539,1),(b1112,1),(b1347,1),(b202,1),(b1246,1),(b1396,1),(b573,1),(b2162,1),(b941,1),(b203,1),(b266,1),(b326,1),(b59,1),(b1398,1),(b2050,1),(b333,1),(b1518,1),(b2051,1),(b1526,1),(b392,1),(b155,1),(b2058,1),(b582,1),(b393,1),(b801,1),(b585,1),(b281,1),(b832,1),(b588,1),(b1520,1),(b2062,1),(b1523,1),(b1531,1),(b1259,1),(b808,1),(b2164,1),(b2166,1),(b2169,1),(b2065,1),(b2175,1)],9),
    ([(b0,173),(b1,47),(b2,24),(b3,20),(b4,9),(b5,9),(b6,9),(b7,11),(b8,5),(b9,1),(b10,3),(b11,5),(b56,2),(b12,2),(b13,4),(b14,2),(b15,2),(b93,1),(b17,2),(b18,1),(b19,1),(b71,1),(b121,1),(b22,2),(b24,1),(b26,1),(b176,1),(b28,1),(b288,1),(b126,1),(b122,1),(b29,1),(b31,1),(b123,1),(b124,1),(b292,1),(b193,1),(b191,1),(b367,1),(b368,1),(b598,2),(b375,1),(b39,2),(b40,1),(b599,1),(b295,1),(b161,1),(b284,1),(b369,1),(b247,1),(b466,1),(b143,1),(b419,1),(b312,1),(b313,1),(b249,1),(b1854,1),(b250,1),(b422,1),(b1532,1),(b49,1),(b317,1),(b137,1),(b318,1),(b1112,1),(b1656,1),(b469,1),(b55,1),(b1420,1),(b821,1),(b474,1),(b904,1),(b326,1),(b437,1),(b1524,1),(b2176,1),(b831,1),(b155,1),(b748,1),(b2177,1),(b862,1),(b2178,1),(b613,1),(b2180,1),(b486,1),(b217,1),(b2071,1),(b2183,1),(b778,1),(b2184,1),(b178,1),(b927,1),(b2189,1),(b2192,1)],9),
    ([(b0,193),(b1,54),(b2,19),(b3,24),(b4,12),(b5,12),(b6,6),(b7,10),(b8,5),(b9,4),(b10,3),(b11,2),(b56,2),(b12,5),(b14,3),(b47,1),(b93,1),(b16,3),(b50,3),(b17,2),(b19,1),(b20,2),(b71,2),(b121,1),(b22,1),(b23,1),(b24,1),(b27,1),(b28,1),(b288,1),(b94,1),(b86,1),(b41,2),(b227,2),(b30,2),(b31,1),(b123,2),(b306,1),(b124,1),(b292,1),(b305,1),(b365,1),(b34,1),(b726,1),(b36,1),(b612,1),(b129,1),(b366,1),(b367,1),(b368,1),(b258,1),(b307,1),(b485,1),(b39,1),(b465,1),(b416,1),(b192,2),(b1140,1),(b308,1),(b500,1),(b480,2),(b81,1),(b568,1),(b312,1),(b1155,1),(b316,1),(b2193,1),(b52,1),(b2194,1),(b1798,1),(b1156,1),(b379,1),(b573,1),(b55,1),(b507,1),(b575,1),(b265,1),(b203,1),(b2195,1),(b330,1),(b2196,1),(b765,1),(b438,1),(b2197,1),(b2199,1),(b803,1),(b2201,1),(b955,1),(b226,1),(b488,1),(b2202,1),(b965,1),(b2204,1),(b1168,1),(b2209,1),(b1169,1)],9),
    ([(b0,141),(b1,71),(b2,37),(b3,19),(b4,15),(b5,11),(b6,1),(b7,7),(b8,6),(b9,3),(b10,3),(b11,2),(b56,4),(b12,2),(b13,1),(b14,2),(b93,3),(b16,1),(b17,5),(b18,1),(b71,1),(b26,1),(b27,2),(b28,1),(b86,1),(b126,1),(b32,1),(b125,2),(b33,1),(b129,1),(b366,1),(b598,1),(b485,2),(b243,1),(b308,1),(b157,1),(b847,1),(b98,1),(b466,1),(b637,1),(b421,1),(b224,1),(b1568,1),(b639,1),(b312,1),(b313,1),(b1155,1),(b602,1),(b49,1),(b849,1),(b1333,1),(b539,1),(b318,1),(b352,1),(b2210,1),(b675,1),(b2211,1),(b2137,1),(b429,1),(b705,1),(b1174,1),(b342,1),(b1572,1),(b974,1),(b2212,1),(b904,1),(b976,1),(b1573,1),(b825,1),(b477,1),(b1526,1),(b2214,1),(b72,1),(b513,1),(b274,1),(b484,1),(b280,1),(b2216,1),(b217,1),(b1531,1),(b1453,1),(b1390,1),(b459,1),(b2217,1),(b1193,1),(b1577,1),(b1583,1)],9),
    ([(b0,188),(b1,64),(b2,24),(b3,18),(b4,9),(b5,5),(b6,5),(b7,6),(b8,6),(b9,3),(b10,2),(b11,4),(b56,4),(b12,1),(b13,3),(b14,2),(b15,3),(b93,1),(b50,1),(b17,2),(b20,1),(b121,1),(b21,2),(b22,3),(b24,1),(b359,1),(b28,2),(b41,2),(b126,3),(b122,1),(b30,2),(b31,1),(b125,1),(b190,1),(b365,1),(b191,1),(b35,1),(b129,1),(b67,1),(b366,1),(b590,1),(b228,1),(b258,1),(b375,1),(b499,1),(b555,1),(b39,1),(b65,1),(b308,1),(b351,1),(b161,1),(b284,1),(b369,1),(b223,1),(b1482,1),(b370,1),(b736,1),(b682,1),(b1532,1),(b539,1),(b140,1),(b202,1),(b584,1),(b2219,1),(b998,1),(b1115,1),(b573,1),(b146,1),(b506,1),(b508,1),(b265,1),(b545,1),(b1885,1),(b433,1),(b1886,1),(b1966,1),(b2220,1),(b859,1),(b1123,1),(b776,1),(b897,1),(b1971,1),(b1972,1),(b2223,1),(b1973,1),(b1410,1),(b1586,1),(b1475,1),(b1588,1),(b2224,1),(b1978,1),(b492,1),(b1207,1),(b1593,1)],9),
    ([(b0,159),(b1,59),(b2,26),(b3,22),(b4,10),(b5,8),(b6,7),(b7,1),(b8,4),(b9,4),(b10,2),(b11,3),(b56,3),(b12,5),(b13,3),(b14,2),(b15,1),(b93,2),(b16,4),(b50,1),(b17,3),(b18,1),(b71,1),(b23,1),(b24,3),(b25,2),(b26,1),(b27,1),(b28,1),(b89,1),(b252,1),(b29,1),(b31,1),(b123,1),(b306,1),(b32,1),(b190,2),(b33,1),(b34,2),(b726,2),(b36,1),(b612,1),(b129,1),(b37,1),(b67,1),(b367,1),(b309,1),(b228,2),(b598,1),(b375,1),(b38,1),(b40,1),(b321,1),(b245,1),(b194,1),(b739,1),(b501,1),(b45,1),(b250,1),(b52,1),(b1212,1),(b425,1),(b1594,1),(b574,1),(b430,1),(b1595,1),(b575,1),(b58,1),(b904,1),(b1983,1),(b1984,1),(b1421,1),(b268,1),(b66,1),(b2225,1),(b1415,1),(b444,1),(b859,1),(b1414,1),(b1489,1),(b549,1),(b801,1),(b2227,1),(b2228,1),(b1227,1),(b2230,1),(b776,1),(b955,1),(b1988,1),(b1991,1),(b518,1),(b1219,1),(b1600,1),(b455,1),(b1232,1),(b2237,1)],9)]
    641 17630272983752401636618534072163422971297315876198435000557724254242963350034654854282644876837574397865905466804385197651332749944889358690880720689806111864430499175747352826791612920765569724154376077794952395641698363138130076804675046646717268201960035301585186446969089850599256723744108891253476293055121416040414896280070874626852446932931372206861053290411130713336069046834668675955296525888891684134582715540193039421112209419554483979000131795049410590349433304127540852487584533096810004703572592542351360000000000000000000000000000000 651 52516959215169032171095538477103629798788145833116099765454653252886472057893293441661608183743857151873493276397082725616108224405943632591763055329029885302936117968521731388630304038309887937561815787079002469196756169293069268720029465965714506849980585453245939750057441513546753485332217277902192513739392886254194391909953850923862574731955180670712924897862137848085253878178038808204336771485307512025908466911493798315726182608408608562028427822395642584953973702171892346464899973885556825242882640979331251594854400000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass651 : Run 651 52516959215169032171095538477103629798788145833116099765454653252886472057893293441661608183743857151873493276397082725616108224405943632591763055329029885302936117968521731388630304038309887937561815787079002469196756169293069268720029465965714506849980585453245939750057441513546753485332217277902192513739392886254194391909953850923862574731955180670712924897862137848085253878178038808204336771485307512025908466911493798315726182608408608562028427822395642584953973702171892346464899973885556825242882640979331251594854400000000000000000000000000000000 661 153549853618074890797670142534450237273561823504283876005561017916356576210194206458379255435483381471751217378883833369703969124026594759655926527526096622766130513796531913681403701705815235043321291953602443605852352215463859803561143267704248471938270936263435316307843517026634766251683051638813265722511566774610385570202086547748940365836770793920931067895317944430727305398736863609252768867678299404372673839869922421446105790653380497887830537200380781541514030280207393882935030110015541266224275352550752563414815909737398272000000000000000000000000000000 :=
  sound [
    ([(b0,146),(b1,56),(b2,32),(b3,17),(b4,13),(b5,11),(b6,5),(b7,8),(b8,5),(b9,8),(b10,7),(b11,2),(b56,4),(b12,1),(b13,2),(b14,1),(b15,3),(b93,2),(b16,2),(b50,2),(b17,2),(b19,2),(b71,2),(b121,1),(b22,3),(b25,3),(b26,1),(b27,1),(b359,1),(b288,1),(b86,1),(b41,1),(b29,2),(b31,1),(b124,1),(b87,2),(b34,1),(b179,1),(b191,1),(b129,1),(b489,1),(b307,1),(b485,2),(b308,1),(b244,1),(b149,1),(b370,1),(b649,1),(b278,1),(b703,1),(b879,1),(b467,1),(b248,1),(b1075,1),(b1234,1),(b373,1),(b402,1),(b602,1),(b1426,1),(b901,1),(b137,1),(b423,1),(b788,1),(b1277,1),(b141,1),(b1235,1),(b2238,1),(b257,1),(b1744,1),(b821,1),(b325,1),(b473,1),(b266,1),(b905,1),(b546,1),(b793,1),(b476,1),(b333,1),(b1034,1),(b827,1),(b1998,1),(b1604,1),(b155,1),(b1503,1),(b582,1),(b1035,1),(b1226,1),(b484,1),(b801,1),(b158,1),(b281,1),(b1281,1),(b1244,1),(b1046,1),(b178,1),(b1051,1),(b2244,1)],9),
    ([(b0,150),(b1,55),(b2,22),(b3,24),(b4,9),(b5,13),(b6,5),(b7,5),(b8,5),(b9,3),(b10,7),(b11,5),(b56,4),(b12,4),(b13,1),(b15,4),(b93,3),(b16,1),(b17,2),(b18,3),(b19,1),(b71,1),(b121,1),(b23,2),(b24,3),(b25,1),(b27,1),(b28,2),(b86,1),(b252,1),(b122,3),(b30,1),(b31,1),(b306,1),(b124,1),(b32,1),(b299,1),(b190,1),(b33,1),(b34,1),(b726,1),(b35,1),(b129,1),(b228,1),(b499,1),(b38,1),(b192,1),(b295,1),(b194,1),(b1154,1),(b642,1),(b815,1),(b467,1),(b44,1),(b249,1),(b45,1),(b48,1),(b1286,1),(b200,1),(b317,1),(b1054,1),(b1245,1),(b319,1),(b55,1),(b506,1),(b256,1),(b1171,1),(b941,1),(b342,1),(b821,1),(b2245,1),(b1060,1),(b326,1),(b823,1),(b1236,1),(b433,1),(b329,1),(b1061,1),(b2246,1),(b509,1),(b876,1),(b210,1),(b74,1),(b1067,1),(b1292,1),(b77,1),(b859,1),(b1543,1),(b486,1),(b226,1),(b92,1),(b1070,1),(b693,1),(b1805,1),(b2252,1),(b1812,1)],9),
    ([(b0,180),(b1,45),(b2,37),(b3,26),(b4,13),(b5,10),(b6,9),(b7,6),(b8,3),(b9,2),(b10,1),(b11,2),(b56,2),(b12,3),(b13,2),(b14,2),(b47,1),(b93,2),(b16,1),(b17,1),(b18,1),(b20,1),(b71,1),(b121,2),(b23,2),(b24,1),(b25,3),(b288,1),(b94,1),(b41,1),(b122,1),(b31,1),(b123,1),(b33,1),(b242,1),(b127,1),(b129,1),(b67,1),(b367,1),(b368,1),(b590,2),(b39,1),(b192,1),(b1140,1),(b278,1),(b466,1),(b467,1),(b1075,1),(b314,1),(b1076,1),(b48,1),(b1333,1),(b374,1),(b539,1),(b377,1),(b52,1),(b850,1),(b2253,1),(b1295,1),(b430,1),(b1078,1),(b257,1),(b507,1),(b2254,1),(b575,1),(b58,1),(b1814,1),(b475,1),(b1462,1),(b1501,1),(b1159,1),(b1348,1),(b2255,1),(b1080,1),(b61,1),(b150,1),(b1464,1),(b151,1),(b1466,1),(b72,1),(b482,1),(b859,1),(b483,1),(b1472,1),(b832,1),(b588,1),(b1084,1),(b716,1),(b1829,1),(b294,1),(b1390,1),(b2259,1),(b1833,1),(b1481,1)],9),
    ([(b0,177),(b1,57),(b2,23),(b3,12),(b4,9),(b5,7),(b6,7),(b7,4),(b8,4),(b9,2),(b10,4),(b11,3),(b56,3),(b12,3),(b13,3),(b14,1),(b47,1),(b15,1),(b93,3),(b16,1),(b50,1),(b20,2),(b71,2),(b121,1),(b22,1),(b23,1),(b25,1),(b26,1),(b359,1),(b94,1),(b86,1),(b126,1),(b122,1),(b29,1),(b31,1),(b299,1),(b87,1),(b33,1),(b129,1),(b37,1),(b375,1),(b39,1),(b245,1),(b223,1),(b635,1),(b149,1),(b370,1),(b195,1),(b278,1),(b642,1),(b196,1),(b420,1),(b224,1),(b312,1),(b937,1),(b602,1),(b48,1),(b502,1),(b1897,1),(b200,1),(b503,1),(b423,1),(b201,1),(b1717,1),(b541,1),(b1088,1),(b1115,1),(b1036,1),(b1834,1),(b1171,1),(b1290,1),(b204,1),(b1885,1),(b1486,1),(b1090,1),(b2260,1),(b509,1),(b268,1),(b438,1),(b1886,1),(b723,1),(b1487,1),(b862,1),(b2261,1),(b613,1),(b1543,1),(b1838,1),(b1901,1),(b1123,1),(b2262,1),(b349,1),(b1410,1),(b350,1),(b353,1),(b2266,1),(b1844,1),(b1499,1),(b2278,1)],9),
    ([(b0,200),(b1,64),(b2,33),(b3,18),(b4,13),(b5,6),(b6,7),(b7,4),(b8,4),(b9,7),(b10,4),(b11,3),(b56,2),(b12,1),(b13,2),(b14,2),(b47,1),(b93,1),(b16,1),(b17,1),(b18,2),(b20,2),(b121,2),(b21,2),(b22,1),(b24,2),(b26,2),(b176,1),(b86,1),(b41,1),(b126,1),(b30,2),(b32,1),(b305,1),(b365,1),(b179,1),(b242,2),(b35,1),(b127,1),(b366,1),(b590,1),(b485,1),(b38,1),(b65,1),(b243,1),(b1140,1),(b500,1),(b800,1),(b247,1),(b567,1),(b937,1),(b881,1),(b48,1),(b318,1),(b52,1),(b1211,1),(b282,1),(b1397,1),(b342,1),(b325,1),(b575,1),(b474,1),(b1500,1),(b745,1),(b1399,1),(b333,1),(b477,1),(b1421,1),(b66,1),(b1846,1),(b155,1),(b339,1),(b2279,1),(b398,1),(b1402,1),(b405,1),(b1404,1),(b1903,1),(b411,1),(b1849,1),(b2280,1),(b735,1),(b2283,1),(b1514,1),(b1907,1),(b2290,1),(b1910,1)],9),
    ([(b0,228),(b1,55),(b2,18),(b3,10),(b4,13),(b5,6),(b6,5),(b7,11),(b8,1),(b9,5),(b11,4),(b56,3),(b12,2),(b14,1),(b15,2),(b16,1),(b50,1),(b121,1),(b22,2),(b24,1),(b25,2),(b26,1),(b176,2),(b28,2),(b86,1),(b126,1),(b227,1),(b315,1),(b33,1),(b365,1),(b191,2),(b36,1),(b129,2),(b37,1),(b67,1),(b489,1),(b485,1),(b665,1),(b671,1),(b1419,1),(b247,1),(b636,1),(b1007,1),(b224,1),(b639,1),(b1233,1),(b848,1),(b312,1),(b373,1),(b602,1),(b1426,1),(b1172,1),(b571,1),(b318,1),(b201,1),(b424,1),(b381,1),(b1911,1),(b55,1),(b508,1),(b1912,1),(b904,1),(b745,1),(b2291,1),(b333,1),(b509,1),(b439,1),(b1423,1),(b747,1),(b155,1),(b1851,1),(b1005,1),(b549,1),(b1543,1),(b1425,1),(b1227,1),(b588,1),(b1913,1),(b2292,1),(b1522,1),(b593,1),(b2294,1),(b2296,1),(b168,1),(b2299,1),(b2303,1),(b2306,1),(b455,1),(b1232,1),(b2313,1)],9),
    ([(b0,155),(b1,55),(b2,22),(b3,16),(b4,9),(b5,11),(b6,1),(b7,5),(b8,4),(b9,4),(b10,1),(b11,2),(b56,3),(b12,3),(b13,2),(b14,1),(b47,1),(b15,1),(b93,1),(b16,1),(b18,1),(b20,2),(b71,1),(b121,1),(b21,1),(b24,2),(b25,2),(b27,1),(b176,1),(b28,1),(b288,1),(b86,1),(b41,3),(b126,1),(b29,2),(b138,1),(b315,1),(b87,2),(b33,1),(b365,1),(b179,1),(b336,1),(b35,1),(b366,1),(b39,1),(b416,1),(b308,1),(b351,1),(b230,1),(b480,1),(b417,1),(b766,1),(b698,1),(b278,1),(b879,1),(b466,2),(b43,1),(b419,1),(b600,1),(b1234,1),(b48,1),(b422,1),(b1054,1),(b1112,1),(b425,1),(b1235,1),(b1115,1),(b456,1),(b55,1),(b430,1),(b475,1),(b607,1),(b905,1),(b1429,1),(b476,1),(b509,1),(b510,1),(b2315,1),(b2316,1),(b76,1),(b582,1),(b482,1),(b483,1),(b613,1),(b2318,1),(b2319,1),(b1543,1),(b2320,1),(b2322,1),(b2324,1),(b1123,1),(b588,1),(b216,1),(b2325,1),(b2326,1),(b2327,1),(b1244,1),(b2331,1),(b2337,1),(b2347,1)],9),
    ([(b0,189),(b1,62),(b2,22),(b3,21),(b4,13),(b5,9),(b6,7),(b7,6),(b8,5),(b9,6),(b10,4),(b11,3),(b56,2),(b13,1),(b14,3),(b15,2),(b93,3),(b50,1),(b17,3),(b19,1),(b121,2),(b24,2),(b26,2),(b359,1),(b28,2),(b89,1),(b41,2),(b32,1),(b125,1),(b292,1),(b305,2),(b34,1),(b127,1),(b367,1),(b590,1),(b39,1),(b465,1),(b295,1),(b500,1),(b149,1),(b42,1),(b466,1),(b196,1),(b568,1),(b638,1),(b536,1),(b1075,1),(b537,1),(b48,1),(b502,1),(b1484,1),(b872,1),(b503,1),(b423,2),(b318,1),(b52,1),(b1245,1),(b643,1),(b381,1),(b2348,1),(b744,1),(b941,1),(b257,1),(b575,1),(b1296,1),(b822,1),(b475,1),(b905,1),(b2349,1),(b1079,1),(b823,1),(b433,1),(b2350,1),(b66,1),(b2353,1),(b2355,1),(b1082,1),(b271,1),(b2356,1),(b155,1),(b582,1),(b482,1),(b2357,1),(b483,1),(b484,1),(b613,1),(b911,1),(b2359,1),(b1299,1),(b2364,1),(b294,1),(b2367,1),(b2374,1)],9),
    ([(b0,152),(b1,50),(b2,26),(b3,11),(b4,12),(b5,6),(b6,4),(b7,4),(b8,5),(b9,5),(b10,2),(b11,2),(b12,1),(b13,5),(b14,1),(b15,1),(b93,1),(b50,1),(b17,2),(b18,1),(b20,1),(b121,1),(b23,1),(b26,2),(b27,1),(b176,1),(b28,1),(b288,1),(b86,1),(b41,2),(b126,1),(b31,1),(b138,1),(b124,1),(b299,1),(b87,2),(b125,1),(b365,1),(b35,1),(b127,1),(b590,1),(b375,1),(b139,1),(b39,1),(b858,1),(b192,1),(b243,1),(b295,1),(b500,2),(b230,1),(b245,1),(b671,1),(b369,1),(b110,1),(b466,1),(b43,1),(b371,1),(b312,1),(b602,1),(b48,1),(b1286,1),(b502,1),(b254,1),(b316,1),(b503,1),(b423,2),(b1802,1),(b201,1),(b1325,1),(b381,1),(b850,1),(b55,1),(b506,1),(b744,1),(b430,1),(b941,1),(b257,1),(b942,1),(b58,1),(b745,1),(b2375,1),(b2376,1),(b330,1),(b333,1),(b509,1),(b2378,1),(b268,1),(b392,1),(b76,1),(b748,1),(b393,1),(b1543,1),(b1093,1),(b2379,1),(b85,1),(b1095,1),(b1305,1),(b2164,1),(b349,1),(b2381,1),(b2169,1),(b294,1),(b927,1),(b2175,1),(b2383,1)],9),
    ([(b0,216),(b1,65),(b2,30),(b3,20),(b4,9),(b5,10),(b6,6),(b7,9),(b8,3),(b9,1),(b10,4),(b11,4),(b56,2),(b12,3),(b13,3),(b14,2),(b15,1),(b93,4),(b16,1),(b50,4),(b17,3),(b18,1),(b121,4),(b22,1),(b26,1),(b27,1),(b176,1),(b28,1),(b288,1),(b89,1),(b86,1),(b41,2),(b126,1),(b31,1),(b315,1),(b306,1),(b87,4),(b125,1),(b34,1),(b35,1),(b36,1),(b127,1),(b366,1),(b367,1),(b368,1),(b39,1),(b192,1),(b149,2),(b370,1),(b247,1),(b577,1),(b466,1),(b2108,1),(b135,1),(b1536,1),(b48,2),(b788,1),(b145,1),(b1704,1),(b325,1),(b999,1),(b823,1),(b793,1),(b148,1),(b765,1),(b437,1),(b1289,1),(b1117,1),(b2384,1),(b438,1),(b334,1),(b2385,1),(b2177,1),(b2178,1),(b1120,1),(b1093,1),(b588,1),(b405,1),(b1314,1),(b2388,1),(b349,1),(b2183,1),(b1453,1),(b1015,1),(b965,1),(b2184,1),(b2390,1),(b1712,1)],9)]
    651 52516959215169032171095538477103629798788145833116099765454653252886472057893293441661608183743857151873493276397082725616108224405943632591763055329029885302936117968521731388630304038309887937561815787079002469196756169293069268720029465965714506849980585453245939750057441513546753485332217277902192513739392886254194391909953850923862574731955180670712924897862137848085253878178038808204336771485307512025908466911493798315726182608408608562028427822395642584953973702171892346464899973885556825242882640979331251594854400000000000000000000000000000000 661 153549853618074890797670142534450237273561823504283876005561017916356576210194206458379255435483381471751217378883833369703969124026594759655926527526096622766130513796531913681403701705815235043321291953602443605852352215463859803561143267704248471938270936263435316307843517026634766251683051638813265722511566774610385570202086547748940365836770793920931067895317944430727305398736863609252768867678299404372673839869922421446105790653380497887830537200380781541514030280207393882935030110015541266224275352550752563414815909737398272000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass661 : Run 661 153549853618074890797670142534450237273561823504283876005561017916356576210194206458379255435483381471751217378883833369703969124026594759655926527526096622766130513796531913681403701705815235043321291953602443605852352215463859803561143267704248471938270936263435316307843517026634766251683051638813265722511566774610385570202086547748940365836770793920931067895317944430727305398736863609252768867678299404372673839869922421446105790653380497887830537200380781541514030280207393882935030110015541266224275352550752563414815909737398272000000000000000000000000000000 671 435091144120252659701687543762771147263929470934640949932557661244875260823276057539032756507276487304691208936143954377241228102578376746020356600056362544910192646543319183794439834391542991589617023251288806267631093448083394515544618638845928547832460044038292435572851554260619021760866427253825483418880480399521427352565138134035902630770138597483355305812111168007235670057702906258510005950670661330109621214247951153560768206763825990061502076737957276320336111215839713776093034563641943787159546740747990375480807230662169606118965248000000000000000000000000000000 :=
  sound [
    ([(b0,183),(b1,44),(b2,30),(b3,10),(b4,14),(b5,5),(b6,5),(b7,4),(b8,7),(b9,2),(b10,2),(b11,2),(b56,3),(b13,3),(b14,1),(b15,1),(b93,2),(b16,2),(b50,1),(b17,2),(b18,2),(b22,3),(b24,1),(b26,1),(b27,2),(b359,1),(b176,1),(b306,1),(b34,1),(b35,1),(b129,2),(b37,1),(b590,1),(b39,1),(b351,1),(b194,1),(b369,1),(b223,1),(b195,1),(b247,1),(b815,1),(b536,1),(b312,1),(b45,1),(b422,1),(b2193,1),(b423,1),(b52,1),(b352,1),(b425,1),(b379,1),(b1656,1),(b850,1),(b1029,1),(b1322,1),(b974,1),(b575,1),(b976,1),(b745,1),(b204,1),(b1596,1),(b1303,1),(b2391,1),(b477,1),(b2392,1),(b2176,1),(b1117,1),(b2197,1),(b1597,1),(b2393,1),(b613,1),(b2394,1),(b2395,1),(b2201,1),(b405,1),(b2397,1),(b217,1),(b2398,1),(b1720,1),(b1475,1),(b778,1),(b1261,1),(b488,1),(b1047,1),(b2202,1),(b1724,1),(b661,1),(b2189,1),(b2192,1)],9),
    ([(b0,186),(b1,58),(b2,28),(b3,17),(b4,10),(b5,7),(b6,5),(b7,7),(b8,2),(b9,5),(b10,3),(b11,2),(b12,5),(b13,1),(b14,1),(b15,1),(b93,2),(b16,1),(b17,1),(b18,2),(b19,1),(b20,1),(b71,1),(b21,1),(b22,1),(b24,2),(b25,1),(b26,1),(b176,1),(b28,2),(b86,1),(b41,2),(b30,1),(b31,1),(b315,1),(b32,1),(b446,1),(b33,1),(b305,1),(b34,3),(b191,1),(b36,1),(b366,1),(b228,1),(b489,1),(b499,1),(b485,1),(b441,1),(b465,1),(b40,1),(b321,1),(b243,1),(b500,1),(b369,1),(b247,1),(b567,2),(b98,1),(b43,1),(b1052,1),(b638,1),(b536,1),(b1053,1),(b1535,1),(b2107,1),(b45,1),(b682,1),(b602,1),(b52,1),(b1277,1),(b319,1),(b2210,1),(b2211,1),(b1601,1),(b1725,1),(b1602,1),(b508,1),(b1312,1),(b265,1),(b2399,1),(b2109,1),(b2196,1),(b510,1),(b877,1),(b1118,1),(b513,1),(b2401,1),(b76,1),(b2402,1),(b1489,1),(b1537,1),(b2199,1),(b1122,1),(b1266,1),(b2216,1),(b90,1),(b1732,1),(b2204,1),(b697,1),(b2209,1),(b661,1),(b2120,1)],9),
    ([(b0,172),(b1,63),(b2,32),(b3,19),(b4,11),(b5,6),(b6,4),(b7,11),(b8,8),(b9,2),(b10,2),(b11,2),(b12,5),(b13,4),(b14,1),(b47,1),(b15,1),(b93,4),(b50,2),(b17,2),(b18,1),(b19,1),(b71,1),(b21,1),(b27,3),(b176,1),(b28,1),(b86,1),(b41,1),(b126,1),(b252,1),(b31,2),(b87,2),(b125,1),(b33,1),(b242,1),(b191,1),(b35,1),(b36,1),(b128,1),(b612,1),(b37,1),(b489,2),(b308,1),(b230,1),(b635,1),(b370,1),(b736,1),(b739,2),(b642,1),(b536,1),(b1267,1),(b639,1),(b899,1),(b1040,1),(b1286,1),(b374,1),(b787,1),(b140,1),(b381,2),(b430,1),(b2212,1),(b2403,1),(b474,1),(b266,1),(b545,1),(b60,1),(b207,1),(b876,1),(b334,1),(b70,1),(b2214,1),(b1503,1),(b1540,1),(b1726,1),(b281,1),(b1747,1),(b163,1),(b2124,1),(b521,1),(b233,1),(b697,1),(b2217,1),(b2132,1),(b529,1),(b1743,1)],9),
    ([(b0,160),(b1,59),(b2,22),(b3,24),(b4,9),(b5,11),(b6,6),(b7,7),(b8,2),(b9,1),(b10,4),(b11,5),(b56,2),(b12,1),(b13,1),(b47,1),(b15,1),(b93,3),(b16,1),(b17,3),(b18,4),(b20,1),(b21,1),(b24,1),(b27,1),(b288,1),(b89,1),(b41,2),(b126,1),(b227,2),(b122,1),(b125,1),(b305,1),(b34,1),(b37,1),(b258,1),(b65,1),(b308,1),(b223,1),(b480,1),(b1482,1),(b149,1),(b195,1),(b739,1),(b143,1),(b420,1),(b2101,1),(b249,1),(b317,1),(b539,1),(b202,1),(b2219,1),(b574,1),(b544,1),(b1657,1),(b763,1),(b260,1),(b57,1),(b203,1),(b326,1),(b1542,1),(b60,1),(b823,1),(b1303,1),(b61,1),(b1746,1),(b438,1),(b70,1),(b2404,1),(b277,1),(b1763,1),(b2405,1),(b214,1),(b588,1),(b2407,1),(b486,1),(b552,1),(b2408,1),(b556,1),(b2147,1),(b2223,1),(b693,1),(b1749,1),(b2409,1),(b2152,1),(b2412,1),(b2414,1),(b1757,1)],9),
    ([(b0,176),(b1,52),(b2,30),(b3,17),(b4,11),(b5,7),(b6,6),(b7,3),(b8,4),(b9,2),(b10,6),(b11,1),(b56,2),(b12,7),(b13,3),(b14,1),(b47,1),(b15,3),(b93,1),(b16,1),(b50,2),(b17,3),(b18,1),(b71,1),(b121,1),(b24,2),(b27,1),(b28,2),(b94,1),(b41,1),(b252,1),(b123,1),(b315,1),(b87,2),(b368,1),(b590,1),(b228,2),(b375,1),(b665,1),(b246,1),(b248,1),(b152,1),(b569,1),(b312,1),(b313,1),(b250,1),(b49,1),(b1333,1),(b539,1),(b423,1),(b52,1),(b140,1),(b1544,1),(b1277,1),(b902,1),(b789,1),(b142,1),(b850,1),(b1607,1),(b257,1),(b507,1),(b575,1),(b1312,1),(b745,1),(b433,1),(b2155,1),(b477,1),(b2415,1),(b1118,1),(b2416,1),(b585,1),(b613,1),(b1370,1),(b2230,1),(b217,1),(b2418,1),(b2421,1),(b1281,1),(b2422,1),(b1768,1),(b716,1),(b1771,1),(b1618,1),(b1376,1),(b2161,1),(b294,1),(b2425,1),(b1390,1),(b1777,1),(b1379,1)],9),
    ([(b0,157),(b1,50),(b2,20),(b3,12),(b4,10),(b5,16),(b6,6),(b7,6),(b8,3),(b9,3),(b10,2),(b11,3),(b56,1),(b12,3),(b13,2),(b14,2),(b15,1),(b93,3),(b16,1),(b71,1),(b21,1),(b359,2),(b176,2),(b86,1),(b41,1),(b227,1),(b252,2),(b30,2),(b237,1),(b31,1),(b315,1),(b87,1),(b190,1),(b366,1),(b590,1),(b375,1),(b307,1),(b485,1),(b599,1),(b500,1),(b157,1),(b1545,1),(b739,1),(b879,1),(b642,1),(b143,1),(b224,1),(b899,1),(b687,1),(b312,1),(b249,1),(b45,2),(b602,1),(b48,1),(b1286,1),(b254,1),(b423,1),(b381,1),(b430,1),(b1381,1),(b1744,1),(b2426,1),(b1104,1),(b508,1),(b265,1),(b58,1),(b474,1),(b1270,1),(b823,1),(b2427,1),(b876,1),(b273,1),(b852,1),(b1779,1),(b723,1),(b155,1),(b1292,1),(b2428,1),(b217,1),(b349,1),(b1410,1),(b170,1),(b2166,1),(b1623,1),(b1384,1),(b865,1),(b2430,1),(b1387,1),(b297,1),(b1789,1),(b661,1),(b1275,1),(b871,1)],9),
    ([(b0,142),(b1,56),(b2,21),(b3,19),(b4,9),(b5,5),(b6,5),(b7,8),(b8,2),(b9,4),(b10,7),(b11,4),(b56,2),(b12,3),(b13,2),(b14,2),(b15,2),(b16,3),(b18,1),(b19,1),(b20,1),(b71,1),(b121,2),(b22,1),(b24,1),(b26,1),(b176,1),(b28,1),(b288,2),(b86,1),(b227,1),(b252,1),(b30,1),(b31,2),(b138,1),(b32,1),(b87,1),(b34,1),(b191,1),(b35,1),(b36,1),(b129,1),(b67,1),(b366,1),(b309,1),(b590,1),(b489,1),(b245,1),(b149,1),(b466,1),(b198,1),(b135,1),(b1395,1),(b1276,1),(b1333,1),(b1309,1),(b850,1),(b55,1),(b1295,1),(b999,1),(b265,1),(b266,1),(b904,1),(b59,1),(b206,1),(b61,1),(b1400,1),(b2431,1),(b148,1),(b1421,1),(b268,1),(b875,1),(b335,1),(b338,1),(b1279,1),(b1793,1),(b78,1),(b1401,1),(b1121,1),(b2432,1),(b2180,1),(b281,1),(b1638,1),(b405,1),(b217,1),(b1283,1),(b1316,1),(b1407,1),(b887,1),(b735,1),(b1797,1),(b1015,1),(b1319,1),(b892,1),(b2436,1),(b697,1),(b1320,1)],9),
    ([(b0,197),(b1,64),(b2,29),(b3,17),(b4,14),(b5,12),(b6,6),(b7,4),(b8,7),(b9,2),(b10,1),(b11,4),(b56,2),(b12,1),(b13,1),(b15,5),(b93,2),(b16,1),(b50,2),(b17,4),(b18,2),(b19,1),(b20,3),(b71,1),(b121,1),(b22,1),(b24,1),(b28,1),(b94,1),(b41,2),(b126,1),(b29,1),(b31,2),(b124,1),(b125,1),(b292,1),(b33,1),(b129,2),(b37,1),(b38,1),(b39,1),(b295,1),(b500,1),(b671,1),(b194,1),(b133,1),(b467,1),(b44,1),(b312,1),(b1426,1),(b49,1),(b849,1),(b317,1),(b1309,1),(b539,1),(b52,1),(b378,1),(b201,1),(b1798,1),(b202,1),(b541,1),(b425,1),(b469,1),(b1029,1),(b744,1),(b1644,1),(b325,1),(b575,1),(b265,1),(b326,1),(b991,1),(b389,1),(b60,1),(b2195,1),(b329,1),(b906,1),(b2437,1),(b1323,1),(b1422,1),(b2438,1),(b747,1),(b70,1),(b74,1),(b77,1),(b80,1),(b749,1),(b484,1),(b910,1),(b486,1),(b88,1),(b1324,1),(b1330,1),(b92,1),(b913,1),(b1332,1),(b1047,1),(b755,1),(b758,1)],9),
    ([(b0,184),(b1,52),(b2,30),(b3,21),(b4,8),(b5,9),(b6,6),(b7,10),(b8,3),(b10,3),(b11,4),(b56,2),(b12,2),(b13,4),(b14,4),(b47,1),(b15,1),(b93,3),(b16,2),(b50,1),(b17,3),(b19,2),(b20,3),(b121,1),(b22,1),(b23,2),(b24,1),(b25,4),(b26,1),(b27,2),(b176,1),(b94,1),(b86,1),(b41,2),(b122,2),(b29,1),(b237,1),(b123,1),(b32,1),(b336,1),(b191,1),(b127,1),(b366,1),(b368,1),(b375,1),(b485,1),(b38,1),(b441,1),(b40,1),(b321,1),(b500,1),(b157,1),(b417,1),(b247,1),(b566,1),(b567,1),(b642,1),(b1053,1),(b312,1),(b816,1),(b249,1),(b46,1),(b250,1),(b602,1),(b938,1),(b759,1),(b377,1),(b52,1),(b425,1),(b2210,1),(b940,1),(b819,1),(b506,1),(b507,1),(b576,1),(b943,1),(b150,1),(b767,1),(b510,1),(b151,1),(b876,1),(b877,1),(b154,1),(b2439,1),(b274,1),(b771,1),(b583,1),(b950,1),(b549,1),(b280,1),(b1335,1),(b1227,1),(b773,1),(b1336,1),(b217,1),(b1339,1),(b653,1),(b90,1),(b2441,1),(b783,1),(b1232,1),(b2444,1)],9),
    ([(b0,198),(b1,53),(b2,25),(b3,14),(b4,9),(b5,11),(b6,3),(b7,8),(b8,4),(b9,2),(b10,6),(b11,4),(b56,1),(b12,1),(b13,2),(b14,3),(b15,2),(b93,2),(b16,1),(b17,1),(b19,1),(b121,1),(b21,1),(b23,1),(b25,2),(b26,1),(b27,2),(b28,2),(b86,1),(b126,1),(b30,2),(b31,1),(b87,1),(b179,1),(b191,1),(b35,1),(b366,1),(b367,1),(b368,1),(b590,1),(b499,1),(b307,1),(b38,1),(b599,1),(b308,1),(b194,1),(b566,1),(b278,1),(b43,1),(b196,1),(b536,1),(b224,1),(b899,1),(b1234,1),(b312,1),(b45,1),(b672,1),(b601,1),(b316,1),(b200,1),(b423,1),(b674,1),(b425,1),(b319,1),(b1235,1),(b760,1),(b256,1),(b605,1),(b1342,1),(b606,1),(b975,1),(b265,1),(b203,1),(b1270,1),(b61,1),(b330,1),(b1526,1),(b2445,1),(b797,1),(b1343,1),(b76,1),(b582,1),(b2446,1),(b1346,1),(b395,1),(b85,1),(b217,1),(b806,1),(b1531,1),(b163,1),(b169,1),(b1244,1),(b2449,1),(b1864,1),(b661,1),(b1275,1),(b1872,1)],9)]
    661 153549853618074890797670142534450237273561823504283876005561017916356576210194206458379255435483381471751217378883833369703969124026594759655926527526096622766130513796531913681403701705815235043321291953602443605852352215463859803561143267704248471938270936263435316307843517026634766251683051638813265722511566774610385570202086547748940365836770793920931067895317944430727305398736863609252768867678299404372673839869922421446105790653380497887830537200380781541514030280207393882935030110015541266224275352550752563414815909737398272000000000000000000000000000000 671 435091144120252659701687543762771147263929470934640949932557661244875260823276057539032756507276487304691208936143954377241228102578376746020356600056362544910192646543319183794439834391542991589617023251288806267631093448083394515544618638845928547832460044038292435572851554260619021760866427253825483418880480399521427352565138134035902630770138597483355305812111168007235670057702906258510005950670661330109621214247951153560768206763825990061502076737957276320336111215839713776093034563641943787159546740747990375480807230662169606118965248000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass671 : Run 671 435091144120252659701687543762771147263929470934640949932557661244875260823276057539032756507276487304691208936143954377241228102578376746020356600056362544910192646543319183794439834391542991589617023251288806267631093448083394515544618638845928547832460044038292435572851554260619021760866427253825483418880480399521427352565138134035902630770138597483355305812111168007235670057702906258510005950670661330109621214247951153560768206763825990061502076737957276320336111215839713776093034563641943787159546740747990375480807230662169606118965248000000000000000000000000000000 681 1250985266238871030727823491368971833214949949721942733115101589926412263255501514995911390488841409782554762427842436713742930317926603451924452748585573698323112106812460230542362932163391725554677811126799746615899652230742281011911858379879831292330891352762383720378779824173391974863461968399302211957861439049239571332371675837860648933810899358475895850771486608832826378968270713126750943060286423023375270356325521340728476012424958051438783896665747854608643780034900541835314597807220359855039900390859615938413932426670480822238748082621669373977506611200000000000000000000 :=
  sound [
    ([(b0,178),(b1,74),(b2,30),(b3,23),(b4,7),(b5,7),(b6,9),(b7,6),(b8,6),(b9,4),(b10,5),(b11,3),(b56,1),(b13,2),(b15,2),(b93,3),(b16,2),(b50,1),(b17,1),(b18,1),(b19,1),(b20,1),(b71,1),(b21,1),(b22,2),(b24,3),(b25,1),(b359,1),(b28,2),(b126,1),(b30,1),(b31,1),(b124,1),(b125,2),(b366,1),(b367,1),(b489,1),(b499,1),(b38,1),(b321,1),(b243,1),(b295,1),(b308,1),(b130,1),(b161,1),(b369,2),(b246,1),(b703,1),(b419,1),(b314,1),(b1532,1),(b1276,1),(b49,1),(b374,1),(b786,1),(b539,1),(b52,1),(b1245,1),(b387,1),(b1873,1),(b425,1),(b604,1),(b2450,1),(b145,1),(b382,1),(b430,1),(b575,1),(b265,1),(b904,1),(b905,1),(b385,1),(b386,1),(b433,1),(b329,1),(b609,1),(b1349,1),(b548,1),(b1279,1),(b155,1),(b212,1),(b214,1),(b1283,1),(b622,1),(b170,1),(b2453,1),(b2455,1),(b1877,1),(b697,1),(b1883,1),(b2467,1)],9),
    ([(b0,170),(b1,49),(b2,25),(b3,14),(b4,8),(b5,5),(b6,4),(b7,5),(b8,4),(b9,1),(b10,4),(b11,4),(b12,2),(b13,2),(b14,2),(b15,3),(b16,1),(b50,1),(b17,1),(b19,1),(b20,2),(b71,1),(b121,1),(b22,2),(b25,1),(b26,1),(b94,1),(b86,1),(b41,2),(b227,1),(b237,1),(b32,1),(b292,1),(b34,1),(b726,1),(b336,1),(b193,1),(b129,1),(b37,1),(b590,1),(b375,1),(b499,1),(b416,1),(b192,1),(b65,1),(b245,1),(b284,1),(b1419,1),(b417,1),(b149,1),(b246,1),(b134,1),(b568,1),(b420,1),(b637,1),(b1007,1),(b198,1),(b1075,2),(b45,1),(b602,1),(b49,1),(b377,1),(b641,1),(b1277,1),(b319,1),(b146,1),(b55,1),(b430,1),(b941,1),(b676,1),(b2468,1),(b431,1),(b58,1),(b474,1),(b1538,1),(b2469,1),(b1356,1),(b60,1),(b206,1),(b648,1),(b268,1),(b438,1),(b269,1),(b70,1),(b2471,1),(b678,1),(b484,1),(b776,1),(b88,1),(b1888,1),(b1892,1),(b2474,1),(b1896,1),(b2477,1),(b661,1),(b2483,1),(b2487,1),(b2015,1)],9),
    ([(b0,158),(b1,49),(b2,37),(b3,27),(b4,10),(b5,11),(b6,6),(b7,5),(b8,4),(b9,2),(b10,3),(b11,5),(b56,2),(b12,1),(b13,3),(b14,2),(b15,3),(b50,2),(b17,1),(b18,1),(b19,1),(b20,2),(b22,2),(b24,2),(b26,1),(b27,2),(b176,1),(b28,1),(b227,1),(b237,1),(b31,1),(b138,1),(b315,1),(b125,1),(b35,2),(b129,1),(b489,1),(b38,1),(b40,1),(b416,1),(b65,1),(b308,1),(b149,1),(b278,1),(b879,1),(b467,1),(b45,1),(b46,1),(b2488,1),(b1366,1),(b1286,1),(b374,1),(b1484,1),(b539,1),(b318,1),(b425,1),(b2489,1),(b468,1),(b604,1),(b320,1),(b506,1),(b774,1),(b676,1),(b325,1),(b745,1),(b2490,1),(b2491,1),(b1546,1),(b609,1),(b477,1),(b1899,1),(b2492,1),(b438,1),(b548,1),(b155,1),(b678,1),(b393,1),(b801,1),(b1549,1),(b395,1),(b1900,1),(b684,1),(b2495,1),(b1550,1),(b622,1),(b2018,1),(b2499,1),(b2500,1),(b2502,1),(b697,1),(b2021,1),(b2030,1),(b1558,1)],9),
    ([(b0,198),(b1,44),(b2,20),(b3,25),(b4,9),(b5,10),(b6,5),(b7,8),(b8,4),(b9,3),(b10,3),(b11,3),(b56,4),(b12,2),(b13,2),(b15,5),(b93,2),(b50,1),(b17,2),(b19,2),(b20,1),(b23,2),(b24,2),(b25,1),(b176,1),(b28,1),(b288,1),(b126,1),(b30,1),(b315,1),(b32,3),(b87,2),(b125,1),(b365,1),(b35,1),(b129,1),(b37,1),(b367,1),(b375,1),(b499,1),(b416,1),(b1012,1),(b369,1),(b223,1),(b480,1),(b247,1),(b645,1),(b419,1),(b568,1),(b420,1),(b637,1),(b312,1),(b249,1),(b45,1),(b1155,1),(b2154,1),(b318,1),(b641,1),(b379,1),(b381,1),(b1115,1),(b504,1),(b505,1),(b55,1),(b676,1),(b2503,1),(b821,1),(b508,1),(b266,1),(b1560,1),(b1885,1),(b60,1),(b1902,1),(b433,1),(b648,1),(b477,1),(b511,1),(b2032,1),(b70,1),(b1886,1),(b155,1),(b1562,1),(b678,1),(b281,1),(b1123,1),(b1563,1),(b514,1),(b2036,1),(b515,1),(b684,1),(b217,1),(b2038,1),(b2506,1),(b520,1),(b1784,1),(b2508,1),(b524,1),(b2039,1),(b1567,1)],9),
    ([(b0,177),(b1,47),(b2,34),(b3,24),(b4,12),(b5,12),(b6,6),(b7,7),(b8,2),(b9,3),(b10,4),(b11,6),(b56,2),(b12,3),(b13,2),(b14,5),(b15,1),(b93,1),(b50,1),(b17,1),(b19,1),(b20,1),(b71,1),(b22,1),(b23,1),(b24,3),(b26,1),(b288,1),(b94,2),(b41,1),(b30,1),(b31,1),(b32,3),(b87,1),(b446,1),(b125,1),(b292,2),(b33,1),(b365,1),(b35,1),(b36,2),(b275,1),(b37,2),(b67,1),(b366,1),(b38,2),(b308,1),(b369,1),(b195,1),(b278,1),(b132,1),(b1943,1),(b198,1),(b1569,1),(b1535,1),(b537,1),(b1209,1),(b317,1),(b1790,1),(b540,1),(b52,1),(b1277,1),(b1570,1),(b381,1),(b1571,1),(b2509,1),(b55,1),(b256,1),(b2049,1),(b508,1),(b575,1),(b265,1),(b58,1),(b326,1),(b204,1),(b59,1),(b823,1),(b329,1),(b2510,1),(b66,1),(b2053,1),(b155,1),(b78,1),(b859,1),(b1537,1),(b2060,1),(b2061,1),(b1794,1),(b550,1),(b554,1),(b734,1),(b559,1),(b735,1),(b1574,1),(b2455,1),(b2467,1)],9),
    ([(b0,153),(b1,43),(b2,31),(b3,13),(b4,17),(b5,8),(b6,6),(b7,4),(b8,2),(b9,1),(b10,4),(b11,4),(b56,2),(b12,4),(b13,1),(b14,2),(b15,3),(b93,2),(b16,2),(b50,2),(b17,2),(b20,2),(b121,2),(b25,3),(b27,1),(b86,2),(b41,1),(b227,1),(b122,1),(b29,2),(b31,1),(b123,1),(b138,1),(b124,1),(b87,1),(b33,1),(b179,1),(b36,1),(b129,1),(b67,1),(b368,1),(b192,1),(b665,1),(b308,1),(b671,1),(b480,1),(b383,1),(b1482,1),(b635,1),(b110,1),(b577,1),(b516,1),(b133,1),(b466,1),(b2170,1),(b1075,1),(b312,1),(b46,1),(b314,1),(b740,1),(b602,1),(b1286,1),(b1333,1),(b539,1),(b377,1),(b1094,1),(b140,1),(b1246,1),(b850,1),(b743,1),(b573,1),(b2509,1),(b1380,1),(b55,1),(b2066,1),(b263,1),(b2469,1),(b745,1),(b59,1),(b578,1),(b1032,1),(b2067,1),(b2511,1),(b747,1),(b274,1),(b1540,1),(b1584,1),(b280,1),(b586,1),(b217,1),(b1149,1),(b1903,1),(b1259,1),(b1453,1),(b2474,1),(b1390,1),(b1907,1),(b2483,1),(b2487,1),(b1910,1)],9),
    ([(b0,266),(b1,47),(b2,24),(b3,25),(b4,11),(b5,9),(b6,5),(b7,3),(b8,4),(b9,5),(b10,4),(b11,4),(b56,2),(b12,5),(b13,2),(b15,2),(b93,2),(b16,2),(b17,2),(b19,1),(b20,1),(b121,1),(b23,1),(b24,1),(b25,2),(b26,1),(b359,1),(b176,1),(b288,1),(b94,1),(b126,1),(b252,3),(b29,2),(b30,1),(b31,1),(b315,1),(b306,1),(b124,1),(b299,1),(b63,1),(b305,1),(b179,1),(b35,1),(b36,1),(b129,1),(b366,1),(b368,1),(b598,1),(b375,1),(b39,2),(b40,1),(b192,1),(b295,1),(b351,1),(b161,1),(b500,1),(b247,2),(b311,1),(b467,1),(b2170,1),(b1007,1),(b848,1),(b312,1),(b249,1),(b45,1),(b2488,1),(b1172,1),(b798,1),(b318,1),(b201,1),(b352,1),(b425,1),(b603,1),(b873,1),(b379,1),(b319,1),(b791,1),(b1171,1),(b774,1),(b432,1),(b1912,1),(b265,1),(b1059,1),(b745,1),(b1542,1),(b1158,1),(b2490,1),(b1323,1),(b2492,1),(b799,1),(b2512,1),(b158,1),(b395,1),(b832,1),(b1913,1),(b217,1),(b1614,1),(b2495,1),(b1410,1),(b2499,1),(b1475,1),(b1332,1),(b2502,1),(b1394,1)],9),
    ([(b0,182),(b1,62),(b2,31),(b3,21),(b4,14),(b5,15),(b6,6),(b7,10),(b8,3),(b9,3),(b10,3),(b11,3),(b56,5),(b12,2),(b13,1),(b14,2),(b47,1),(b15,3),(b93,1),(b16,2),(b50,1),(b19,1),(b20,2),(b71,1),(b121,1),(b21,1),(b23,2),(b25,1),(b27,1),(b28,1),(b288,1),(b41,1),(b227,1),(b30,1),(b31,1),(b138,1),(b315,1),(b306,1),(b32,2),(b87,2),(b33,1),(b365,1),(b34,1),(b726,1),(b336,1),(b127,1),(b612,1),(b366,1),(b40,1),(b192,2),(b1140,2),(b665,1),(b308,1),(b1012,1),(b369,1),(b480,2),(b645,1),(b879,1),(b143,1),(b346,1),(b419,1),(b956,1),(b312,1),(b1155,1),(b316,1),(b374,1),(b2154,1),(b51,1),(b2513,1),(b425,1),(b1544,1),(b319,1),(b573,1),(b456,1),(b2503,1),(b265,1),(b905,1),(b745,1),(b330,1),(b1421,1),(b210,1),(b155,1),(b2514,1),(b862,1),(b1489,1),(b714,1),(b1620,1),(b1335,1),(b955,1),(b2516,1),(b734,1),(b2506,1),(b1413,1),(b735,1),(b2519,1),(b1910,1),(b2527,1)],9),
    ([(b0,270),(b1,53),(b2,21),(b3,17),(b4,8),(b5,14),(b6,6),(b7,8),(b8,3),(b10,3),(b11,3),(b56,1),(b12,1),(b14,2),(b47,3),(b93,2),(b17,3),(b18,1),(b19,1),(b20,1),(b121,1),(b22,2),(b24,2),(b26,1),(b27,1),(b176,1),(b288,1),(b94,1),(b126,1),(b30,1),(b315,1),(b32,1),(b292,2),(b305,1),(b242,1),(b191,1),(b36,1),(b275,1),(b129,1),(b67,1),(b366,1),(b258,1),(b598,1),(b485,1),(b39,1),(b308,1),(b244,1),(b671,1),(b1545,1),(b369,1),(b110,1),(b278,1),(b466,1),(b43,1),(b420,1),(b312,1),(b45,1),(b1040,1),(b740,1),(b1426,1),(b374,1),(b798,1),(b318,1),(b52,1),(b720,1),(b319,1),(b675,1),(b743,1),(b2137,1),(b55,1),(b941,1),(b1342,1),(b432,1),(b474,1),(b2528,1),(b823,1),(b2031,1),(b1526,1),(b747,1),(b2529,1),(b76,1),(b1503,1),(b748,1),(b1424,1),(b2531,1),(b85,1),(b217,1),(b1614,1),(b1531,1),(b90,1),(b1839,1),(b2533,1),(b927,1),(b2040,1),(b2540,1),(b2048,1)],9),
    ([(b0,242),(b1,50),(b2,19),(b3,20),(b4,11),(b5,5),(b7,10),(b8,5),(b9,3),(b10,3),(b11,5),(b56,2),(b12,1),(b13,2),(b14,1),(b47,1),(b15,1),(b93,3),(b16,1),(b50,2),(b17,1),(b18,2),(b71,1),(b22,2),(b24,1),(b25,2),(b26,2),(b28,1),(b86,2),(b227,1),(b122,2),(b29,2),(b31,1),(b125,1),(b365,1),(b36,1),(b127,1),(b129,2),(b366,1),(b367,1),(b368,1),(b38,1),(b39,1),(b416,1),(b599,1),(b161,1),(b369,1),(b131,1),(b642,1),(b420,1),(b956,1),(b2200,1),(b816,1),(b1532,1),(b374,1),(b2541,1),(b423,1),(b2542,1),(b1247,1),(b469,1),(b381,1),(b850,1),(b145,1),(b382,1),(b1845,1),(b265,1),(b385,1),(b386,1),(b2050,1),(b1430,1),(b329,1),(b330,1),(b765,1),(b2051,1),(b2511,1),(b876,1),(b1252,1),(b2058,1),(b1620,1),(b395,1),(b2544,1),(b486,1),(b2062,1),(b217,1),(b2547,1),(b163,1),(b2550,1),(b2065,1),(b965,1),(b2554,1),(b2573,1)],9)]
    671 435091144120252659701687543762771147263929470934640949932557661244875260823276057539032756507276487304691208936143954377241228102578376746020356600056362544910192646543319183794439834391542991589617023251288806267631093448083394515544618638845928547832460044038292435572851554260619021760866427253825483418880480399521427352565138134035902630770138597483355305812111168007235670057702906258510005950670661330109621214247951153560768206763825990061502076737957276320336111215839713776093034563641943787159546740747990375480807230662169606118965248000000000000000000000000000000 681 1250985266238871030727823491368971833214949949721942733115101589926412263255501514995911390488841409782554762427842436713742930317926603451924452748585573698323112106812460230542362932163391725554677811126799746615899652230742281011911858379879831292330891352762383720378779824173391974863461968399302211957861439049239571332371675837860648933810899358475895850771486608832826378968270713126750943060286423023375270356325521340728476012424958051438783896665747854608643780034900541835314597807220359855039900390859615938413932426670480822238748082621669373977506611200000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass681 : Run 681 1250985266238871030727823491368971833214949949721942733115101589926412263255501514995911390488841409782554762427842436713742930317926603451924452748585573698323112106812460230542362932163391725554677811126799746615899652230742281011911858379879831292330891352762383720378779824173391974863461968399302211957861439049239571332371675837860648933810899358475895850771486608832826378968270713126750943060286423023375270356325521340728476012424958051438783896665747854608643780034900541835314597807220359855039900390859615938413932426670480822238748082621669373977506611200000000000000000000 691 3924879579825309793338360895937831953924597863598739476313635147725954479654891368754539189773773238777500984497591143013010778473137055410691153990503264047874210277380565987757673666184868905853920810307908480074509048815463048351483936580902007211586884439735385152697950812466771780606498604095008904070933641204160820897440485199470886179213167939203430163687508136934836850395487373599415041445560352749135506993709722352610608336622568880916619907860570340080583062739835410262455495248926938562922626567609863754553005922390301288024286014247686167611320582537216000000000000000000000000 :=
  sound [
    ([(b0,170),(b1,63),(b2,20),(b3,21),(b4,10),(b5,11),(b6,7),(b7,7),(b8,1),(b9,2),(b10,4),(b11,5),(b56,2),(b12,1),(b13,2),(b14,2),(b47,2),(b15,4),(b93,3),(b16,1),(b50,2),(b17,2),(b18,1),(b20,1),(b22,1),(b25,1),(b26,1),(b27,1),(b28,1),(b94,1),(b126,1),(b30,1),(b31,1),(b87,1),(b292,1),(b726,1),(b193,1),(b191,1),(b36,1),(b129,1),(b67,1),(b590,1),(b598,1),(b489,1),(b485,1),(b416,1),(b161,1),(b369,1),(b417,1),(b143,1),(b83,1),(b419,1),(b420,1),(b312,1),(b249,1),(b135,1),(b1040,1),(b1854,1),(b570,1),(b2163,1),(b798,1),(b377,1),(b1485,1),(b873,1),(b379,1),(b507,1),(b705,1),(b431,1),(b974,1),(b999,1),(b606,1),(b265,1),(b976,1),(b905,1),(b2574,1),(b61,1),(b148,1),(b1262,1),(b510,1),(b1646,1),(b1526,1),(b2577,1),(b444,1),(b2578,1),(b214,1),(b2579,1),(b2581,1),(b1531,1),(b1651,1),(b2071,1),(b2582,1),(b488,1),(b1015,1),(b2585,1),(b2587,1),(b2592,1),(b2606,1)],9),
    ([(b0,178),(b1,55),(b2,30),(b3,23),(b4,7),(b5,7),(b6,8),(b7,6),(b8,6),(b9,4),(b10,4),(b11,2),(b56,2),(b12,4),(b13,2),(b14,1),(b15,4),(b93,2),(b16,1),(b50,1),(b17,1),(b20,1),(b21,2),(b22,1),(b24,1),(b25,2),(b26,1),(b176,1),(b28,1),(b41,1),(b227,1),(b29,2),(b32,1),(b299,1),(b87,1),(b292,1),(b726,1),(b36,2),(b275,1),(b129,1),(b366,1),(b590,1),(b258,1),(b555,1),(b161,1),(b194,1),(b1012,1),(b246,1),(b98,1),(b466,1),(b43,1),(b346,1),(b956,1),(b536,1),(b224,1),(b312,1),(b249,1),(b682,1),(b1532,1),(b2607,1),(b1347,1),(b140,1),(b1798,1),(b1485,1),(b468,1),(b2608,1),(b1029,1),(b941,1),(b1657,1),(b473,1),(b266,1),(b745,1),(b59,1),(b1159,1),(b2609,1),(b433,1),(b1546,1),(b333,1),(b2610,1),(b513,1),(b76,1),(b2612,1),(b78,1),(b393,1),(b2613,1),(b1549,1),(b281,1),(b2614,1),(b85,1),(b2408,1),(b1550,1),(b2616,1),(b2618,1),(b1047,1),(b2620,1),(b2409,1),(b1558,1),(b2628,1)],9),
    ([(b0,184),(b1,67),(b2,28),(b3,22),(b4,10),(b5,8),(b6,7),(b7,7),(b8,5),(b9,2),(b10,3),(b11,5),(b56,2),(b12,2),(b13,1),(b14,1),(b47,1),(b15,5),(b93,2),(b16,1),(b50,2),(b17,1),(b18,1),(b20,1),(b21,1),(b24,2),(b25,1),(b176,1),(b28,1),(b94,1),(b41,1),(b227,1),(b122,3),(b237,1),(b315,1),(b124,1),(b87,1),(b125,1),(b33,1),(b726,1),(b336,1),(b193,1),(b129,1),(b366,1),(b441,1),(b39,2),(b321,1),(b245,1),(b1482,1),(b739,1),(b133,1),(b466,1),(b134,1),(b1007,1),(b600,1),(b1053,1),(b312,1),(b45,1),(b2629,1),(b602,1),(b317,1),(b259,1),(b603,1),(b902,1),(b1607,1),(b145,1),(b146,1),(b58,1),(b474,1),(b545,1),(b1560,1),(b475,1),(b905,1),(b745,1),(b326,1),(b1159,1),(b2630,1),(b2632,1),(b268,1),(b1562,1),(b2633,1),(b482,1),(b2634,1),(b483,1),(b484,1),(b2636,1),(b82,1),(b832,1),(b776,1),(b1563,1),(b2638,1),(b2639,1),(b2641,1),(b1618,1),(b661,1),(b1567,1),(b2015,1)],9),
    ([(b0,157),(b1,70),(b2,20),(b3,18),(b4,7),(b5,13),(b6,3),(b7,5),(b8,3),(b9,1),(b10,5),(b11,3),(b56,2),(b12,2),(b13,5),(b14,1),(b47,1),(b15,1),(b93,3),(b17,2),(b20,2),(b71,1),(b121,1),(b21,1),(b22,1),(b288,1),(b89,1),(b86,1),(b41,1),(b227,1),(b252,1),(b122,1),(b30,1),(b31,1),(b123,1),(b138,1),(b315,1),(b87,1),(b33,1),(b35,1),(b127,1),(b366,1),(b368,1),(b489,1),(b307,1),(b38,2),(b39,1),(b65,1),(b1140,1),(b308,1),(b131,1),(b132,2),(b134,1),(b1569,1),(b687,1),(b312,1),(b249,1),(b135,1),(b1209,1),(b502,1),(b1484,1),(b503,1),(b137,1),(b423,1),(b2642,1),(b140,1),(b1570,1),(b381,1),(b1571,1),(b506,1),(b574,1),(b941,1),(b325,1),(b266,1),(b1501,1),(b2643,1),(b2644,1),(b148,1),(b207,1),(b333,1),(b862,1),(b801,1),(b2645,1),(b158,1),(b281,1),(b2646,1),(b2647,1),(b169,1),(b2018,1),(b2650,1),(b1623,1),(b1574,1),(b233,1),(b697,1),(b178,1),(b1864,1),(b2021,1),(b2030,1),(b1872,1)],9),
    ([(b0,182),(b1,73),(b2,26),(b3,27),(b4,11),(b5,6),(b6,8),(b7,4),(b8,2),(b9,3),(b10,2),(b11,2),(b56,5),(b12,2),(b13,1),(b14,2),(b15,6),(b16,3),(b17,1),(b20,1),(b121,1),(b22,1),(b24,2),(b25,1),(b26,2),(b28,2),(b30,2),(b124,1),(b87,2),(b33,1),(b34,1),(b36,1),(b127,1),(b37,2),(b366,1),(b367,1),(b590,1),(b416,1),(b192,1),(b65,1),(b308,1),(b194,1),(b157,1),(b383,1),(b516,1),(b312,1),(b46,1),(b317,1),(b1309,1),(b1094,1),(b318,1),(b1873,1),(b2651,1),(b1380,1),(b146,1),(b1290,1),(b821,1),(b260,1),(b326,1),(b59,1),(b1348,1),(b60,1),(b2652,1),(b2032,1),(b70,1),(b210,1),(b2653,1),(b78,1),(b277,1),(b212,1),(b1584,1),(b1638,1),(b588,1),(b2036,1),(b2038,1),(b2654,1),(b1316,1),(b226,1),(b1319,1),(b455,1),(b1877,1),(b2039,1),(b1883,1),(b1320,1),(b2660,1)],9),
    ([(b0,157),(b1,54),(b2,23),(b3,23),(b4,5),(b5,8),(b6,6),(b7,9),(b8,1),(b9,2),(b10,3),(b11,5),(b56,1),(b12,4),(b13,3),(b15,2),(b93,2),(b50,2),(b17,2),(b18,1),(b71,1),(b22,1),(b23,2),(b176,1),(b123,1),(b306,1),(b124,1),(b87,1),(b33,1),(b63,1),(b365,1),(b34,1),(b242,1),(b191,2),(b129,1),(b37,1),(b67,1),(b366,1),(b368,1),(b228,1),(b38,1),(b39,1),(b295,1),(b308,1),(b500,1),(b370,1),(b131,1),(b247,2),(b278,1),(b133,1),(b143,1),(b198,1),(b312,1),(b881,1),(b849,1),(b759,1),(b2661,1),(b788,1),(b379,1),(b282,1),(b381,1),(b430,1),(b2305,1),(b2049,1),(b1644,1),(b263,1),(b904,1),(b746,1),(b823,1),(b793,1),(b476,1),(b2031,1),(b1323,1),(b2662,1),(b2053,1),(b2663,1),(b269,1),(b72,1),(b2060,1),(b82,1),(b613,1),(b2061,1),(b588,1),(b1161,1),(b1324,1),(b2664,1),(b1888,1),(b1330,1),(b2665,1),(b1892,1),(b1784,1),(b1165,1),(b1332,1),(b2666,1),(b1896,1),(b2669,1),(b2040,1),(b2048,1)],9),
    ([(b0,249),(b1,42),(b2,26),(b3,20),(b4,14),(b5,19),(b6,9),(b7,5),(b8,5),(b9,4),(b10,6),(b11,3),(b56,2),(b12,6),(b14,2),(b47,2),(b15,3),(b93,2),(b50,1),(b17,1),(b18,2),(b20,2),(b121,3),(b22,1),(b23,1),(b25,2),(b26,1),(b27,1),(b176,1),(b41,2),(b227,1),(b29,1),(b31,1),(b315,1),(b32,2),(b87,2),(b305,2),(b129,1),(b366,1),(b65,1),(b665,1),(b500,1),(b149,1),(b247,1),(b311,1),(b278,2),(b815,1),(b134,2),(b421,1),(b784,1),(b249,1),(b422,1),(b1309,1),(b1790,1),(b1112,1),(b352,1),(b2670,1),(b850,1),(b320,1),(b2066,1),(b2671,1),(b2050,1),(b1175,1),(b2067,1),(b2672,1),(b1899,1),(b2051,1),(b2058,1),(b339,1),(b1176,1),(b714,1),(b613,1),(b158,1),(b1794,1),(b1900,1),(b1335,1),(b832,1),(b1336,1),(b2062,1),(b217,1),(b1339,1),(b1316,1),(b2676,1),(b2678,1),(b2065,1),(b1319,1),(b459,1),(b1320,1)],9),
    ([(b0,153),(b1,52),(b2,19),(b3,25),(b4,10),(b5,8),(b6,4),(b7,9),(b8,3),(b9,3),(b10,6),(b11,2),(b56,2),(b12,2),(b14,2),(b15,1),(b93,1),(b16,1),(b50,1),(b17,2),(b19,2),(b20,1),(b71,3),(b21,1),(b22,3),(b24,2),(b25,2),(b26,1),(b27,2),(b41,3),(b252,1),(b31,1),(b306,1),(b124,1),(b87,1),(b446,1),(b292,1),(b193,1),(b191,1),(b129,1),(b67,1),(b366,2),(b367,1),(b598,1),(b465,1),(b65,2),(b295,1),(b53,1),(b351,1),(b500,2),(b370,1),(b418,1),(b312,1),(b373,1),(b249,1),(b45,1),(b1194,1),(b1854,1),(b48,1),(b316,1),(b318,1),(b52,1),(b720,1),(b1347,1),(b253,1),(b541,1),(b788,1),(b379,1),(b761,1),(b2679,1),(b1342,1),(b265,1),(b905,1),(b823,1),(b1902,1),(b330,1),(b793,1),(b2680,1),(b1323,1),(b438,1),(b769,1),(b210,1),(b1343,1),(b862,1),(b484,1),(b1346,1),(b2682,1),(b1324,1),(b2071,1),(b90,1),(b2683,1),(b1330,1),(b170,1),(b488,1),(b1332,1),(b2685,1),(b492,1),(b657,1),(b2688,1),(b2692,1)],9),
    ([(b0,151),(b1,50),(b2,24),(b3,20),(b4,8),(b5,9),(b6,7),(b7,2),(b8,6),(b9,1),(b10,2),(b11,1),(b56,3),(b12,4),(b13,3),(b14,3),(b47,2),(b15,1),(b93,4),(b16,2),(b50,1),(b18,1),(b19,1),(b71,2),(b121,1),(b21,2),(b22,1),(b23,1),(b24,1),(b26,1),(b27,1),(b176,1),(b86,2),(b126,1),(b29,1),(b30,1),(b32,1),(b305,1),(b365,1),(b34,1),(b242,1),(b275,1),(b129,2),(b67,1),(b366,1),(b228,1),(b258,1),(b499,1),(b485,1),(b40,1),(b321,1),(b295,1),(b308,1),(b351,1),(b500,1),(b310,1),(b247,1),(b567,2),(b98,1),(b815,1),(b198,1),(b501,1),(b312,1),(b785,1),(b422,1),(b1798,1),(b1321,1),(b381,1),(b850,1),(b506,1),(b256,1),(b2693,1),(b941,1),(b705,1),(b384,1),(b266,1),(b822,1),(b905,1),(b1270,1),(b206,1),(b2694,1),(b1349,1),(b477,1),(b1289,1),(b1323,1),(b438,1),(b513,1),(b2696,1),(b2697,1),(b158,1),(b2698,1),(b281,1),(b1335,1),(b1336,1),(b1339,1),(b163,1),(b518,1),(b734,1),(b2701,1),(b170,1),(b735,1),(b1332,1),(b702,1),(b1394,1),(b1275,1),(b2707,1)],9),
    ([(b0,171),(b1,59),(b2,31),(b3,15),(b4,11),(b5,9),(b6,6),(b7,9),(b8,4),(b9,8),(b10,2),(b11,4),(b13,2),(b14,2),(b47,2),(b16,3),(b50,2),(b17,1),(b18,1),(b71,1),(b121,2),(b21,1),(b23,1),(b24,2),(b27,1),(b359,2),(b28,1),(b122,1),(b29,1),(b30,1),(b31,3),(b306,1),(b87,1),(b125,1),(b34,2),(b612,1),(b366,1),(b367,1),(b228,1),(b555,1),(b465,1),(b665,1),(b671,1),(b223,1),(b1280,1),(b371,1),(b198,1),(b135,1),(b314,1),(b740,1),(b316,1),(b1276,1),(b1333,1),(b317,1),(b1347,1),(b873,1),(b426,1),(b379,1),(b319,1),(b743,1),(b744,1),(b941,1),(b342,1),(b508,1),(b1342,1),(b999,1),(b2403,1),(b545,1),(b326,1),(b546,1),(b1356,1),(b1303,1),(b206,1),(b330,1),(b148,1),(b333,1),(b477,1),(b510,1),(b747,1),(b2708,1),(b391,1),(b713,1),(b210,1),(b392,1),(b1343,1),(b2709,1),(b1279,1),(b2711,1),(b393,1),(b394,1),(b2712,1),(b1346,1),(b395,1),(b214,1),(b1335,1),(b2714,1),(b832,1),(b776,1),(b955,1),(b1283,1),(b718,1),(b1413,1),(b488,1),(b1015,1),(b415,1)],9)]
    681 1250985266238871030727823491368971833214949949721942733115101589926412263255501514995911390488841409782554762427842436713742930317926603451924452748585573698323112106812460230542362932163391725554677811126799746615899652230742281011911858379879831292330891352762383720378779824173391974863461968399302211957861439049239571332371675837860648933810899358475895850771486608832826378968270713126750943060286423023375270356325521340728476012424958051438783896665747854608643780034900541835314597807220359855039900390859615938413932426670480822238748082621669373977506611200000000000000000000 691 3924879579825309793338360895937831953924597863598739476313635147725954479654891368754539189773773238777500984497591143013010778473137055410691153990503264047874210277380565987757673666184868905853920810307908480074509048815463048351483936580902007211586884439735385152697950812466771780606498604095008904070933641204160820897440485199470886179213167939203430163687508136934836850395487373599415041445560352749135506993709722352610608336622568880916619907860570340080583062739835410262455495248926938562922626567609863754553005922390301288024286014247686167611320582537216000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass691 : Run 691 3924879579825309793338360895937831953924597863598739476313635147725954479654891368754539189773773238777500984497591143013010778473137055410691153990503264047874210277380565987757673666184868905853920810307908480074509048815463048351483936580902007211586884439735385152697950812466771780606498604095008904070933641204160820897440485199470886179213167939203430163687508136934836850395487373599415041445560352749135506993709722352610608336622568880916619907860570340080583062739835410262455495248926938562922626567609863754553005922390301288024286014247686167611320582537216000000000000000000000000 701 15116995636451365173986391099123728003660650224660958371029168632827183644048005000693950243341139535044341361032252462635967367827420281395479615471733596867565657303274411030813580053349763476763472197691322163139123321025746368193461526126495533989220136461154455302523262828220444319850007889031770030541910883452657322832148560990021630574527093228767400297366120959677312827268483839650777924557229345120826473217899250248421189845463241222826097357895837218563757715261154935308664931869099388943315106355442063150204474112698851335979431785339289558531493989166385786257408000000000000000000000000 :=
  sound [
    ([(b0,209),(b1,63),(b2,24),(b3,22),(b4,12),(b5,12),(b6,9),(b7,7),(b8,4),(b9,6),(b10,6),(b11,3),(b56,1),(b12,2),(b13,3),(b14,1),(b15,4),(b93,3),(b16,1),(b50,1),(b17,2),(b19,1),(b71,1),(b121,1),(b24,2),(b25,1),(b27,1),(b176,1),(b28,1),(b94,1),(b89,1),(b126,1),(b122,1),(b29,1),(b31,1),(b123,1),(b138,1),(b32,1),(b87,1),(b190,1),(b305,1),(b365,1),(b34,1),(b242,1),(b129,1),(b366,1),(b368,1),(b485,1),(b321,1),(b194,1),(b369,1),(b110,1),(b246,1),(b247,1),(b98,1),(b143,1),(b346,1),(b419,1),(b248,1),(b134,1),(b536,1),(b2101,1),(b249,1),(b682,1),(b1366,1),(b422,1),(b316,1),(b49,1),(b849,1),(b374,1),(b798,1),(b1347,1),(b201,1),(b425,1),(b1277,1),(b141,1),(b381,1),(b1029,1),(b574,1),(b2715,1),(b1758,1),(b508,1),(b1342,1),(b432,1),(b1312,1),(b2245,1),(b2716,1),(b330,1),(b2246,1),(b437,1),(b1349,1),(b2717,1),(b1759,1),(b651,1),(b513,1),(b444,1),(b155,1),(b725,1),(b1760,1),(b862,1),(b801,1),(b1765,1),(b1424,1),(b88,1),(b217,1),(b1614,1),(b1281,1),(b450,1),(b1047,1),(b1772,1),(b1773,1)],9),
    ([(b0,203),(b1,64),(b2,28),(b3,18),(b4,15),(b5,7),(b6,7),(b7,5),(b8,4),(b9,2),(b10,1),(b11,2),(b56,4),(b12,5),(b13,3),(b14,6),(b47,1),(b15,1),(b93,2),(b16,5),(b17,1),(b18,2),(b19,1),(b20,1),(b71,3),(b21,1),(b22,1),(b23,1),(b24,1),(b25,1),(b26,2),(b176,1),(b28,1),(b41,1),(b126,1),(b227,1),(b252,1),(b29,1),(b30,1),(b237,1),(b31,1),(b306,1),(b87,1),(b125,1),(b292,1),(b34,3),(b726,1),(b191,1),(b36,1),(b127,1),(b612,1),(b368,1),(b590,1),(b441,1),(b465,1),(b40,1),(b321,1),(b65,1),(b308,1),(b130,1),(b847,1),(b739,1),(b466,1),(b1022,1),(b420,1),(b956,1),(b1053,1),(b46,1),(b1286,1),(b200,1),(b137,1),(b140,1),(b381,2),(b2253,1),(b55,1),(b2254,1),(b821,1),(b1778,1),(b473,1),(b1433,1),(b265,1),(b545,1),(b1159,1),(b1356,1),(b2718,1),(b1430,1),(b479,1),(b947,1),(b438,1),(b2719,1),(b440,1),(b2720,1),(b731,1),(b274,1),(b155,1),(b1292,1),(b2721,1),(b1620,1),(b2722,1),(b280,1),(b955,1),(b2408,1),(b1781,1),(b1095,1),(b170,1),(b1453,1),(b1783,1),(b178,1),(b2409,1)],9),
    ([(b0,213),(b1,71),(b2,32),(b3,28),(b4,16),(b5,8),(b6,7),(b7,10),(b8,4),(b9,3),(b10,5),(b11,2),(b56,2),(b12,2),(b13,3),(b14,2),(b47,3),(b15,3),(b93,4),(b16,1),(b50,1),(b17,3),(b18,1),(b19,1),(b20,1),(b71,2),(b121,1),(b23,1),(b24,1),(b25,1),(b26,1),(b27,1),(b288,1),(b94,2),(b122,2),(b30,1),(b124,1),(b87,2),(b33,1),(b305,1),(b191,1),(b275,1),(b129,1),(b37,1),(b485,1),(b39,1),(b192,1),(b308,1),(b230,1),(b223,1),(b698,1),(b739,1),(b2723,1),(b198,1),(b2107,1),(b1040,2),(b570,1),(b1536,1),(b1366,1),(b234,1),(b571,1),(b1321,1),(b319,1),(b2724,1),(b470,1),(b1607,1),(b2725,1),(b146,1),(b55,1),(b574,1),(b1295,1),(b1704,1),(b2726,1),(b474,1),(b1001,1),(b206,1),(b207,1),(b333,1),(b437,1),(b477,1),(b334,1),(b1791,1),(b155,1),(b2727,1),(b1792,1),(b859,1),(b2728,1),(b549,1),(b1120,1),(b1227,1),(b897,1),(b2729,1),(b226,1),(b2731,1),(b1475,1),(b1618,1),(b455,1),(b233,1),(b1232,1)],9),
    ([(b0,180),(b1,49),(b2,22),(b3,22),(b4,12),(b5,6),(b6,6),(b7,8),(b8,2),(b9,3),(b10,3),(b11,4),(b56,4),(b12,1),(b13,1),(b14,1),(b47,2),(b15,1),(b93,3),(b16,1),(b50,3),(b17,2),(b71,2),(b24,1),(b25,1),(b26,1),(b27,1),(b176,1),(b28,2),(b89,1),(b227,1),(b122,2),(b190,1),(b34,2),(b179,1),(b129,1),(b67,1),(b367,1),(b38,1),(b40,1),(b308,1),(b130,1),(b289,1),(b500,1),(b369,1),(b223,1),(b370,1),(b278,1),(b98,1),(b1660,1),(b727,1),(b600,1),(b1234,1),(b687,1),(b312,1),(b816,1),(b45,1),(b1333,1),(b374,1),(b423,1),(b541,1),(b1235,1),(b573,1),(b55,1),(b342,1),(b260,1),(b508,1),(b1030,1),(b606,1),(b2732,1),(b823,1),(b1303,1),(b1032,1),(b476,1),(b333,1),(b2733,1),(b2735,1),(b1526,1),(b72,1),(b155,1),(b2736,1),(b582,1),(b2220,1),(b1489,1),(b277,1),(b2737,1),(b158,1),(b486,1),(b1531,1),(b1605,1),(b1244,1),(b1623,1),(b2224,1),(b693,1),(b1606,1),(b898,1),(b2743,1),(b2746,1)],9),
    ([(b0,269),(b1,42),(b2,27),(b3,19),(b4,10),(b5,6),(b6,4),(b7,8),(b8,6),(b9,4),(b10,5),(b11,3),(b56,6),(b12,3),(b13,3),(b15,2),(b93,2),(b16,1),(b17,2),(b18,1),(b20,1),(b121,2),(b21,2),(b22,2),(b24,3),(b25,1),(b176,1),(b28,1),(b94,1),(b29,1),(b30,1),(b36,1),(b127,1),(b67,1),(b366,1),(b309,1),(b590,2),(b228,1),(b598,1),(b38,1),(b321,1),(b295,1),(b161,1),(b1154,1),(b131,1),(b567,1),(b466,1),(b420,1),(b2041,1),(b2747,1),(b1532,1),(b137,1),(b1245,1),(b1347,1),(b425,1),(b902,1),(b2748,1),(b141,1),(b2749,1),(b850,1),(b55,1),(b430,1),(b676,1),(b257,1),(b507,1),(b342,1),(b2750,1),(b606,1),(b1312,1),(b1059,1),(b329,1),(b1608,1),(b2260,1),(b1610,1),(b2225,1),(b210,1),(b1503,1),(b678,1),(b859,1),(b2261,1),(b2228,1),(b1638,1),(b588,1),(b2262,1),(b684,1),(b217,1),(b716,1),(b1453,1),(b921,1),(b294,1),(b178,1),(b2756,1),(b2278,1)],9),
    ([(b0,195),(b1,54),(b2,25),(b3,26),(b4,12),(b5,8),(b6,3),(b7,8),(b8,6),(b9,6),(b10,3),(b11,2),(b56,1),(b12,3),(b13,1),(b14,1),(b15,2),(b93,1),(b50,1),(b17,1),(b18,1),(b19,1),(b20,3),(b71,1),(b121,1),(b21,2),(b24,3),(b25,2),(b26,1),(b176,1),(b126,1),(b29,1),(b30,1),(b31,2),(b124,1),(b87,2),(b125,2),(b34,2),(b726,1),(b242,2),(b35,1),(b366,1),(b590,1),(b407,1),(b38,1),(b39,1),(b416,1),(b192,2),(b308,1),(b244,1),(b635,1),(b149,1),(b645,2),(b224,1),(b1075,1),(b937,1),(b48,1),(b200,1),(b539,1),(b377,1),(b201,1),(b202,1),(b2238,1),(b1644,1),(b1619,1),(b265,1),(b2757,1),(b266,1),(b59,1),(b1214,1),(b329,1),(b1647,1),(b438,1),(b444,1),(b723,1),(b1216,1),(b484,1),(b2279,1),(b613,1),(b281,1),(b588,1),(b776,1),(b1527,1),(b1729,1),(b1383,1),(b349,1),(b226,1),(b1475,1),(b959,1),(b2283,1),(b2759,1),(b1223,1),(b2763,1),(b657,1),(b2290,1)],9),
    ([(b0,163),(b1,63),(b2,21),(b3,14),(b4,13),(b5,7),(b6,7),(b7,9),(b8,6),(b9,6),(b10,1),(b11,6),(b56,1),(b12,4),(b13,4),(b14,1),(b15,1),(b93,1),(b17,1),(b18,1),(b20,2),(b22,2),(b23,1),(b24,4),(b25,1),(b26,1),(b27,1),(b41,1),(b252,1),(b124,1),(b32,1),(b299,1),(b365,1),(b375,1),(b485,1),(b38,1),(b40,1),(b500,1),(b194,1),(b284,1),(b635,1),(b566,1),(b642,1),(b466,1),(b1331,1),(b636,1),(b421,1),(b1568,1),(b1053,1),(b1075,1),(b250,1),(b1897,1),(b317,1),(b1189,1),(b377,1),(b1094,1),(b352,1),(b604,1),(b141,1),(b675,1),(b1396,1),(b1911,1),(b2764,1),(b506,1),(b473,1),(b2765,1),(b905,1),(b326,1),(b1398,1),(b842,1),(b823,1),(b329,1),(b609,1),(b477,1),(b1533,1),(b2766,1),(b72,1),(b2767,1),(b1489,1),(b978,1),(b801,1),(b613,1),(b158,1),(b1901,1),(b776,1),(b405,1),(b2292,1),(b1095,1),(b622,1),(b1453,1),(b2299,1),(b2769,1),(b2303,1),(b2770,1),(b1805,1),(b2772,1),(b1228,1),(b459,1),(b702,1)],9),
    ([(b0,163),(b1,63),(b2,25),(b3,15),(b4,12),(b5,5),(b6,4),(b7,10),(b8,6),(b9,6),(b10,3),(b11,3),(b56,4),(b12,4),(b14,2),(b47,1),(b15,1),(b93,2),(b16,3),(b50,1),(b17,1),(b18,1),(b121,1),(b21,1),(b22,1),(b25,1),(b176,1),(b28,1),(b288,1),(b89,1),(b227,1),(b122,2),(b31,1),(b123,1),(b32,1),(b299,1),(b63,1),(b242,1),(b367,1),(b368,1),(b307,1),(b39,1),(b416,1),(b351,1),(b500,1),(b1280,1),(b370,1),(b247,1),(b698,1),(b637,1),(b1233,1),(b422,1),(b817,1),(b200,1),(b317,1),(b539,1),(b377,1),(b318,1),(b641,1),(b1211,1),(b469,1),(b584,1),(b850,1),(b941,1),(b1420,1),(b2773,1),(b821,1),(b508,1),(b1956,1),(b474,1),(b203,1),(b1000,1),(b333,1),(b648,1),(b509,1),(b2316,1),(b2774,1),(b713,1),(b548,1),(b210,1),(b2775,1),(b1503,1),(b2776,1),(b1120,1),(b801,1),(b1543,1),(b2320,1),(b832,1),(b776,1),(b2778,1),(b486,1),(b2408,1),(b1149,1),(b2779,1),(b1095,1),(b2781,1),(b1239,1),(b2782,1),(b2327,1),(b1475,1),(b718,1),(b1783,1),(b1829,1),(b492,1),(b2409,1)],9),
    ([(b0,195),(b1,63),(b2,35),(b3,17),(b4,10),(b5,6),(b6,6),(b7,8),(b8,4),(b9,5),(b10,4),(b11,4),(b56,3),(b12,2),(b13,2),(b14,3),(b47,1),(b15,3),(b17,1),(b18,3),(b19,1),(b20,1),(b71,1),(b121,1),(b22,1),(b23,2),(b26,2),(b27,1),(b28,4),(b94,1),(b41,1),(b227,2),(b124,1),(b87,1),(b125,1),(b305,1),(b365,2),(b34,1),(b179,1),(b242,1),(b129,1),(b368,1),(b375,1),(b858,1),(b465,1),(b40,1),(b295,1),(b223,1),(b110,1),(b466,1),(b134,1),(b568,1),(b638,1),(b501,1),(b1708,1),(b48,1),(b49,1),(b849,1),(b2783,1),(b2784,1),(b604,1),(b1607,1),(b1036,1),(b2785,1),(b507,1),(b2773,1),(b821,1),(b606,1),(b1956,1),(b2786,1),(b2787,1),(b1158,1),(b609,1),(b2788,1),(b438,1),(b1526,1),(b651,1),(b2775,1),(b2356,1),(b1791,1),(b725,1),(b2357,1),(b859,1),(b862,1),(b1489,1),(b1256,1),(b1120,1),(b801,1),(b1838,1),(b832,1),(b776,1),(b2778,1),(b2408,1),(b2779,1),(b1531,1),(b1095,1),(b518,1),(b2781,1),(b622,1),(b1453,1),(b1783,1),(b1618,1),(b2409,1)],9),
    ([(b0,151),(b1,61),(b2,33),(b3,14),(b4,11),(b5,8),(b6,5),(b7,4),(b8,4),(b9,4),(b10,6),(b11,6),(b56,4),(b12,4),(b13,3),(b14,4),(b47,2),(b15,2),(b93,2),(b50,1),(b17,1),(b18,1),(b20,1),(b121,1),(b21,1),(b22,2),(b23,3),(b24,3),(b25,1),(b359,1),(b28,2),(b227,2),(b252,1),(b30,2),(b237,2),(b138,1),(b124,1),(b32,1),(b87,2),(b125,1),(b179,1),(b191,1),(b368,1),(b139,1),(b38,2),(b39,1),(b858,1),(b65,2),(b308,1),(b161,1),(b230,1),(b223,1),(b800,1),(b417,1),(b370,1),(b278,1),(b642,1),(b98,1),(b637,1),(b224,1),(b1708,1),(b687,1),(b313,1),(b45,1),(b1532,2),(b641,1),(b2784,1),(b425,1),(b380,1),(b1607,1),(b819,1),(b2785,1),(b821,1),(b1382,1),(b2787,1),(b266,1),(b745,1),(b546,1),(b329,1),(b648,1),(b477,1),(b2378,1),(b876,1),(b731,1),(b1791,1),(b155,1),(b1503,1),(b862,1),(b1120,1),(b801,1),(b2789,1),(b281,1),(b588,1),(b2791,1),(b2408,1),(b217,1),(b1475,1),(b1623,1),(b2769,1),(b1618,1),(b2770,1),(b1805,1),(b2772,1),(b2409,1)],9)]
    691 3924879579825309793338360895937831953924597863598739476313635147725954479654891368754539189773773238777500984497591143013010778473137055410691153990503264047874210277380565987757673666184868905853920810307908480074509048815463048351483936580902007211586884439735385152697950812466771780606498604095008904070933641204160820897440485199470886179213167939203430163687508136934836850395487373599415041445560352749135506993709722352610608336622568880916619907860570340080583062739835410262455495248926938562922626567609863754553005922390301288024286014247686167611320582537216000000000000000000000000 701 15116995636451365173986391099123728003660650224660958371029168632827183644048005000693950243341139535044341361032252462635967367827420281395479615471733596867565657303274411030813580053349763476763472197691322163139123321025746368193461526126495533989220136461154455302523262828220444319850007889031770030541910883452657322832148560990021630574527093228767400297366120959677312827268483839650777924557229345120826473217899250248421189845463241222826097357895837218563757715261154935308664931869099388943315106355442063150204474112698851335979431785339289558531493989166385786257408000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass701 : Run 701 15116995636451365173986391099123728003660650224660958371029168632827183644048005000693950243341139535044341361032252462635967367827420281395479615471733596867565657303274411030813580053349763476763472197691322163139123321025746368193461526126495533989220136461154455302523262828220444319850007889031770030541910883452657322832148560990021630574527093228767400297366120959677312827268483839650777924557229345120826473217899250248421189845463241222826097357895837218563757715261154935308664931869099388943315106355442063150204474112698851335979431785339289558531493989166385786257408000000000000000000000000 711 58569951648196145538409325467758045580959026436689122551706986998059724144377738617643047423394691049131531439657050379828765180140389514825444169201345772293110930384741455367336513991554524160437033700903430760445359426309137272795158107263815847166579530183850522288160216306158511435745106164088712107634473013051276474312266705454040816356069646347146198629224981670718600611694310021959251363934777760757528424090109779323871095788675750219523688643788846875857857398054473170799115971262827158019499979389634496118040954830465346740655722377568274596348838166064983882648780800000000000000000000000000000000 :=
  sound [
    ([(b0,167),(b1,56),(b2,24),(b3,22),(b4,9),(b5,8),(b6,5),(b7,13),(b8,2),(b9,1),(b10,6),(b11,6),(b56,4),(b12,2),(b13,1),(b47,1),(b15,3),(b16,1),(b50,2),(b17,2),(b18,2),(b19,2),(b20,1),(b121,2),(b21,1),(b22,2),(b23,1),(b24,2),(b25,1),(b26,2),(b176,1),(b94,1),(b89,2),(b227,1),(b122,1),(b30,2),(b237,1),(b31,2),(b315,1),(b87,1),(b33,1),(b726,1),(b336,1),(b191,1),(b36,1),(b129,1),(b228,1),(b40,1),(b416,1),(b500,1),(b671,1),(b370,1),(b247,1),(b98,1),(b143,1),(b371,1),(b1331,1),(b1075,1),(b687,1),(b2101,1),(b313,1),(b1532,1),(b817,1),(b317,2),(b539,1),(b377,1),(b571,1),(b1347,1),(b760,1),(b1607,2),(b1380,1),(b819,1),(b55,1),(b430,1),(b384,1),(b821,1),(b508,1),(b265,1),(b904,1),(b326,1),(b823,1),(b61,1),(b2792,1),(b2774,1),(b1611,1),(b391,1),(b548,1),(b392,1),(b155,1),(b2776,1),(b393,1),(b394,1),(b859,1),(b1489,1),(b484,1),(b613,1),(b158,1),(b1638,1),(b832,1),(b1612,1),(b1149,1),(b593,1),(b168,1),(b170,1),(b1623,1),(b1618,2),(b1829,1),(b415,1)],9),
    ([(b0,170),(b1,58),(b2,31),(b3,24),(b4,16),(b5,9),(b6,3),(b7,12),(b8,3),(b9,3),(b10,1),(b11,4),(b56,3),(b12,5),(b13,3),(b15,2),(b93,1),(b16,4),(b50,1),(b17,1),(b18,1),(b19,1),(b20,2),(b71,1),(b121,1),(b21,1),(b23,2),(b24,1),(b25,1),(b28,1),(b41,2),(b252,1),(b30,1),(b31,2),(b123,1),(b315,1),(b306,2),(b299,1),(b125,1),(b33,1),(b726,1),(b179,1),(b193,1),(b191,1),(b612,1),(b368,1),(b375,1),(b416,1),(b295,1),(b308,1),(b500,1),(b245,1),(b149,1),(b568,1),(b727,1),(b198,1),(b600,1),(b44,1),(b249,1),(b45,1),(b786,1),(b137,1),(b1701,1),(b52,1),(b728,1),(b201,1),(b426,1),(b381,2),(b850,1),(b1036,1),(b55,1),(b506,1),(b256,1),(b1644,1),(b575,1),(b729,1),(b904,1),(b607,1),(b1158,1),(b2793,1),(b206,1),(b824,1),(b437,1),(b2788,1),(b268,1),(b210,1),(b1694,1),(b74,1),(b444,1),(b2795,1),(b1503,1),(b77,1),(b2796,1),(b859,1),(b862,1),(b158,1),(b1638,1),(b1838,1),(b2797,1),(b216,1),(b955,1),(b732,1),(b1149,1),(b170,1),(b92,1),(b2800,1),(b450,1),(b738,1),(b178,1)],9),
    ([(b0,197),(b1,67),(b2,35),(b3,10),(b4,23),(b5,15),(b6,11),(b7,7),(b8,5),(b9,5),(b10,1),(b11,1),(b56,3),(b12,1),(b13,3),(b14,3),(b93,2),(b16,1),(b50,1),(b17,4),(b18,1),(b19,1),(b20,2),(b121,1),(b22,1),(b23,1),(b25,1),(b26,1),(b27,2),(b86,1),(b41,2),(b122,1),(b29,1),(b30,3),(b237,1),(b124,1),(b32,1),(b305,2),(b34,1),(b179,2),(b336,1),(b242,1),(b127,2),(b67,1),(b367,1),(b485,1),(b192,1),(b321,1),(b308,1),(b800,1),(b278,1),(b739,1),(b526,1),(b198,1),(b536,1),(b314,1),(b402,1),(b602,1),(b316,1),(b1333,1),(b798,1),(b539,1),(b318,1),(b643,1),(b425,1),(b2801,1),(b742,1),(b1644,1),(b432,1),(b325,1),(b473,1),(b2802,1),(b1158,1),(b206,1),(b2803,1),(b330,1),(b1546,1),(b150,1),(b479,1),(b151,1),(b2804,1),(b271,1),(b210,1),(b2805,1),(b393,1),(b1549,1),(b1614,1),(b1550,1),(b2807,1),(b226,1),(b2808,1),(b751,1),(b521,1),(b1390,1),(b898,1),(b529,1),(b1558,1)],9),
    ([(b0,202),(b1,70),(b2,30),(b3,23),(b4,12),(b5,14),(b6,8),(b7,9),(b8,5),(b9,6),(b10,4),(b11,3),(b56,1),(b12,1),(b14,1),(b47,1),(b15,1),(b93,3),(b16,1),(b50,1),(b17,3),(b18,2),(b19,2),(b71,2),(b121,2),(b23,1),(b27,1),(b359,1),(b94,1),(b41,3),(b126,1),(b122,2),(b29,1),(b30,2),(b237,1),(b32,1),(b87,1),(b125,1),(b33,2),(b365,1),(b242,1),(b35,1),(b127,1),(b375,1),(b139,1),(b499,1),(b65,1),(b500,1),(b230,1),(b671,1),(b370,1),(b195,1),(b311,1),(b132,1),(b143,1),(b43,1),(b196,1),(b956,1),(b1294,1),(b135,1),(b1209,1),(b254,1),(b200,1),(b318,1),(b140,1),(b902,1),(b2809,1),(b380,1),(b2210,1),(b2810,1),(b146,1),(b544,1),(b2811,1),(b474,1),(b1560,1),(b2812,1),(b2813,1),(b576,1),(b148,1),(b1249,1),(b2814,1),(b2439,1),(b72,1),(b76,1),(b1562,1),(b772,1),(b583,1),(b2645,1),(b1620,1),(b1563,1),(b2791,1),(b552,1),(b653,1),(b556,1),(b2815,1),(b1839,1),(b1410,1),(b2650,1),(b2441,1),(b921,1),(b2444,1),(b1567,1)],9),
    ([(b0,183),(b1,58),(b2,32),(b3,18),(b4,10),(b5,10),(b6,6),(b7,10),(b8,3),(b9,1),(b10,1),(b11,2),(b56,1),(b12,5),(b13,2),(b14,3),(b47,3),(b15,1),(b93,1),(b16,3),(b50,5),(b17,1),(b18,2),(b19,1),(b121,2),(b23,1),(b24,1),(b26,1),(b176,2),(b28,1),(b89,1),(b41,2),(b126,1),(b227,2),(b123,1),(b125,1),(b33,1),(b365,1),(b191,1),(b129,1),(b368,1),(b590,1),(b489,1),(b38,1),(b243,1),(b194,1),(b157,1),(b370,1),(b131,1),(b247,1),(b516,1),(b132,1),(b466,1),(b81,1),(b134,1),(b569,1),(b1569,1),(b45,1),(b1209,1),(b1040,1),(b672,1),(b1155,1),(b601,1),(b422,1),(b423,1),(b674,1),(b201,1),(b1570,1),(b1247,1),(b1571,1),(b256,1),(b342,1),(b605,1),(b1845,1),(b606,1),(b822,1),(b904,1),(b745,1),(b330,1),(b2792,1),(b1263,1),(b1421,1),(b2652,1),(b2816,1),(b2445,1),(b1252,1),(b585,1),(b82,1),(b2817,1),(b1095,1),(b2818,1),(b2654,1),(b959,1),(b1453,1),(b1574,1),(b2449,1),(b661,1),(b2660,1),(b2829,1)],9),
    ([(b0,167),(b1,60),(b2,23),(b3,19),(b4,9),(b5,5),(b6,4),(b7,7),(b8,9),(b9,1),(b10,3),(b11,2),(b56,1),(b12,1),(b13,3),(b14,4),(b15,3),(b93,2),(b50,2),(b17,3),(b18,1),(b21,1),(b25,1),(b27,2),(b359,1),(b41,1),(b126,1),(b122,1),(b30,1),(b315,1),(b446,1),(b125,1),(b242,1),(b191,2),(b37,2),(b489,1),(b39,1),(b465,1),(b599,1),(b65,1),(b308,1),(b1419,1),(b383,1),(b131,1),(b195,1),(b516,1),(b703,1),(b567,1),(b466,1),(b83,1),(b134,1),(b2107,1),(b816,1),(b313,1),(b249,1),(b46,1),(b314,1),(b881,1),(b1426,1),(b849,1),(b1094,1),(b1701,1),(b201,1),(b2661,1),(b2450,1),(b744,1),(b2305,1),(b266,1),(b204,1),(b1269,1),(b2109,1),(b1262,1),(b2830,1),(b2662,1),(b1526,1),(b1118,1),(b978,1),(b1120,1),(b1584,1),(b281,1),(b1122,1),(b486,1),(b2831,1),(b217,1),(b1531,1),(b1475,1),(b2665,1),(b521,1),(b2453,1),(b693,1),(b2669,1),(b455,1),(b697,1),(b529,1),(b2120,1),(b2841,1)],9),
    ([(b0,191),(b1,49),(b2,30),(b3,21),(b4,9),(b5,15),(b6,10),(b7,2),(b8,1),(b9,2),(b10,5),(b11,3),(b56,2),(b12,6),(b13,9),(b14,1),(b47,1),(b15,4),(b93,3),(b17,1),(b18,1),(b19,1),(b20,3),(b71,1),(b22,1),(b23,1),(b24,1),(b25,2),(b26,1),(b27,1),(b176,1),(b28,1),(b94,2),(b41,1),(b126,1),(b252,1),(b29,1),(b30,1),(b31,1),(b315,1),(b125,1),(b63,1),(b305,1),(b726,1),(b193,1),(b275,1),(b37,1),(b499,2),(b39,1),(b40,1),(b65,2),(b161,1),(b1419,1),(b370,1),(b195,1),(b278,1),(b739,1),(b727,1),(b784,1),(b1075,1),(b249,1),(b45,1),(b557,1),(b1532,1),(b317,1),(b539,1),(b423,1),(b52,1),(b728,1),(b1112,1),(b140,1),(b202,1),(b2545,1),(b2670,1),(b381,2),(b760,1),(b544,1),(b507,1),(b2671,1),(b575,1),(b263,1),(b265,1),(b729,1),(b326,1),(b1000,1),(b60,1),(b476,1),(b438,1),(b70,1),(b155,1),(b2471,1),(b339,1),(b1350,1),(b1489,1),(b552,1),(b732,1),(b556,1),(b2124,1),(b716,1),(b2676,1),(b738,1),(b2132,1),(b1355,1),(b2849,1)],9),
    ([(b0,185),(b1,57),(b2,31),(b3,23),(b4,10),(b5,13),(b6,7),(b7,10),(b8,5),(b10,3),(b11,1),(b56,2),(b12,2),(b13,2),(b14,2),(b15,1),(b93,2),(b16,1),(b50,1),(b17,1),(b18,1),(b20,1),(b71,4),(b121,1),(b22,3),(b24,2),(b25,1),(b26,2),(b176,1),(b28,1),(b86,1),(b41,1),(b227,1),(b122,1),(b30,1),(b123,1),(b315,1),(b124,2),(b299,1),(b305,1),(b34,1),(b726,1),(b179,1),(b367,1),(b368,1),(b590,1),(b375,1),(b53,1),(b161,1),(b566,1),(b860,1),(b311,1),(b739,1),(b43,1),(b526,1),(b224,1),(b569,1),(b312,1),(b373,1),(b45,1),(b250,1),(b602,1),(b786,1),(b52,1),(b253,1),(b742,1),(b761,1),(b2679,1),(b55,1),(b676,1),(b384,1),(b575,1),(b474,1),(b203,1),(b905,1),(b1159,1),(b1357,1),(b1358,1),(b1032,1),(b477,1),(b827,1),(b1362,1),(b769,1),(b723,1),(b76,1),(b1503,1),(b678,1),(b585,1),(b2850,1),(b834,1),(b85,1),(b836,1),(b684,1),(b2147,1),(b1839,1),(b1365,1),(b751,1),(b1048,1),(b2152,1),(b661,1),(b846,1),(b2856,1)],9),
    ([(b0,166),(b1,57),(b2,26),(b3,21),(b4,14),(b5,14),(b6,1),(b7,8),(b8,1),(b9,5),(b10,4),(b11,5),(b56,1),(b12,3),(b13,1),(b14,1),(b47,1),(b15,2),(b93,2),(b16,1),(b50,4),(b17,3),(b18,4),(b20,1),(b71,1),(b21,1),(b24,2),(b26,1),(b28,2),(b86,3),(b41,1),(b227,2),(b122,1),(b30,2),(b237,1),(b125,2),(b305,1),(b34,1),(b726,1),(b336,1),(b35,2),(b129,2),(b366,1),(b228,1),(b489,1),(b407,1),(b307,1),(b38,1),(b599,1),(b308,1),(b351,1),(b131,1),(b310,1),(b311,1),(b847,1),(b42,1),(b134,1),(b638,1),(b848,1),(b312,1),(b785,1),(b602,1),(b49,1),(b798,1),(b426,1),(b1056,1),(b381,1),(b1368,1),(b1397,1),(b145,1),(b941,1),(b508,1),(b432,1),(b1845,1),(b1059,1),(b266,1),(b1348,1),(b1399,1),(b2155,1),(b333,1),(b1526,1),(b772,1),(b2857,1),(b281,1),(b1373,1),(b863,1),(b588,1),(b1402,1),(b1069,1),(b1404,1),(b1614,1),(b1531,1),(b2860,1),(b777,1),(b778,1),(b2862,1),(b2865,1),(b2161,1),(b697,1),(b2867,1),(b868,1),(b2869,1)],9),
    ([(b0,199),(b1,71),(b2,24),(b3,23),(b4,10),(b5,10),(b6,4),(b7,7),(b8,9),(b9,5),(b10,3),(b11,3),(b56,1),(b12,4),(b13,5),(b14,1),(b47,3),(b15,4),(b93,2),(b50,1),(b17,2),(b18,1),(b20,1),(b22,4),(b24,1),(b25,1),(b28,2),(b41,1),(b227,1),(b31,1),(b87,4),(b33,1),(b34,1),(b35,1),(b127,1),(b37,1),(b366,1),(b367,1),(b590,1),(b38,2),(b218,1),(b65,1),(b161,1),(b230,1),(b284,1),(b1419,1),(b370,1),(b418,1),(b43,1),(b956,1),(b224,1),(b313,1),(b1532,1),(b317,1),(b423,1),(b52,1),(b788,1),(b1247,1),(b381,1),(b1397,1),(b430,1),(b2870,1),(b904,1),(b745,1),(b326,1),(b2871,1),(b60,1),(b1399,1),(b329,1),(b330,1),(b793,1),(b2873,1),(b510,1),(b1423,1),(b70,1),(b1252,1),(b2875,1),(b76,1),(b878,1),(b613,1),(b1620,1),(b614,1),(b1425,1),(b803,1),(b883,1),(b1402,1),(b85,1),(b1404,1),(b2398,1),(b2422,1),(b90,1),(b2166,1),(b2879,1),(b2881,1),(b634,1)],9)]
    701 15116995636451365173986391099123728003660650224660958371029168632827183644048005000693950243341139535044341361032252462635967367827420281395479615471733596867565657303274411030813580053349763476763472197691322163139123321025746368193461526126495533989220136461154455302523262828220444319850007889031770030541910883452657322832148560990021630574527093228767400297366120959677312827268483839650777924557229345120826473217899250248421189845463241222826097357895837218563757715261154935308664931869099388943315106355442063150204474112698851335979431785339289558531493989166385786257408000000000000000000000000 711 58569951648196145538409325467758045580959026436689122551706986998059724144377738617643047423394691049131531439657050379828765180140389514825444169201345772293110930384741455367336513991554524160437033700903430760445359426309137272795158107263815847166579530183850522288160216306158511435745106164088712107634473013051276474312266705454040816356069646347146198629224981670718600611694310021959251363934777760757528424090109779323871095788675750219523688643788846875857857398054473170799115971262827158019499979389634496118040954830465346740655722377568274596348838166064983882648780800000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass711 : Run 711 58569951648196145538409325467758045580959026436689122551706986998059724144377738617643047423394691049131531439657050379828765180140389514825444169201345772293110930384741455367336513991554524160437033700903430760445359426309137272795158107263815847166579530183850522288160216306158511435745106164088712107634473013051276474312266705454040816356069646347146198629224981670718600611694310021959251363934777760757528424090109779323871095788675750219523688643788846875857857398054473170799115971262827158019499979389634496118040954830465346740655722377568274596348838166064983882648780800000000000000000000000000000000 721 199438457172922421420377609967773624567662540794135243537088857023735621088046887397743503653424740175105732089097209685999848928673878285612824104782084291035958268759966779272517316287370771756776143138970529315579281621774860193998379257322648253418661093662754073297775426355766347088438856438857130503047108878844014799794814031587348833929497346372376667650538964011066969086819483638197755701554107404216017468618657686597126358787756121496293837848816281601959977205343048659589656125023147898941682495857687934608316133064038387833228045683345818129788948526794767766719643973413230346240000000000000000000000000000 :=
  sound [
    ([(b0,168),(b1,67),(b2,32),(b3,21),(b4,9),(b5,11),(b6,5),(b7,8),(b8,3),(b9,1),(b10,6),(b11,5),(b56,4),(b12,3),(b13,1),(b47,3),(b15,2),(b93,2),(b16,2),(b50,3),(b18,3),(b19,1),(b20,1),(b71,2),(b121,1),(b24,1),(b25,1),(b26,1),(b89,1),(b86,1),(b41,3),(b126,2),(b227,1),(b29,1),(b30,2),(b123,1),(b138,1),(b315,1),(b306,3),(b87,2),(b125,1),(b726,1),(b612,2),(b129,1),(b37,1),(b368,1),(b65,1),(b500,1),(b245,1),(b1419,1),(b369,1),(b149,1),(b195,1),(b815,1),(b83,1),(b134,1),(b166,1),(b638,1),(b536,1),(b224,1),(b312,1),(b816,1),(b249,1),(b1040,1),(b254,1),(b1054,1),(b377,1),(b640,1),(b140,1),(b541,1),(b573,1),(b1380,1),(b145,1),(b1295,1),(b430,1),(b2882,1),(b2426,1),(b266,1),(b204,1),(b1159,1),(b1224,1),(b647,1),(b1429,1),(b1262,1),(b825,1),(b907,1),(b908,1),(b1034,1),(b438,1),(b1423,1),(b2884,1),(b2885,1),(b2401,1),(b155,1),(b2886,1),(b2220,1),(b2180,1),(b281,1),(b1425,1),(b2887,1),(b832,1),(b2395,1),(b955,1),(b2889,1),(b163,1),(b654,1),(b2890,1),(b2224,1),(b670,1)],9),
    ([(b0,179),(b1,74),(b2,30),(b3,22),(b4,11),(b5,15),(b6,7),(b7,6),(b8,7),(b9,2),(b10,5),(b11,3),(b56,4),(b12,3),(b13,3),(b14,5),(b15,1),(b93,3),(b16,2),(b17,1),(b20,4),(b121,1),(b22,2),(b24,2),(b28,2),(b41,2),(b122,3),(b237,1),(b138,2),(b306,1),(b125,1),(b292,1),(b33,2),(b34,1),(b36,1),(b275,1),(b366,1),(b309,1),(b590,2),(b598,1),(b485,1),(b38,1),(b321,1),(b65,1),(b244,1),(b230,1),(b149,1),(b567,1),(b132,1),(b43,1),(b816,1),(b135,1),(b601,1),(b924,1),(b1366,1),(b673,1),(b317,1),(b1054,1),(b52,1),(b541,1),(b103,1),(b319,1),(b55,1),(b744,1),(b342,1),(b575,1),(b822,1),(b904,1),(b326,1),(b2891,1),(b823,1),(b1429,1),(b2195,1),(b944,1),(b433,1),(b329,1),(b1061,1),(b148,1),(b477,1),(b2225,1),(b2893,1),(b76,1),(b859,1),(b862,1),(b680,1),(b2645,1),(b681,1),(b2228,1),(b214,1),(b85,1),(b486,1),(b686,1),(b690,1),(b170,1),(b2650,1),(b693,1),(b923,1),(b935,1)],9),
    ([(b0,184),(b1,68),(b2,27),(b3,22),(b4,9),(b5,10),(b6,6),(b7,8),(b8,6),(b9,3),(b10,4),(b11,4),(b56,2),(b12,2),(b13,4),(b14,1),(b15,2),(b93,4),(b50,3),(b17,1),(b18,2),(b20,1),(b22,2),(b25,3),(b26,1),(b27,1),(b176,1),(b94,1),(b89,1),(b86,1),(b41,3),(b122,1),(b30,1),(b123,1),(b125,1),(b34,2),(b336,1),(b129,1),(b67,1),(b368,1),(b590,2),(b416,1),(b65,1),(b308,1),(b244,1),(b245,1),(b194,1),(b157,2),(b246,1),(b577,1),(b567,1),(b143,1),(b421,1),(b198,1),(b45,1),(b936,1),(b937,1),(b1076,1),(b602,1),(b374,1),(b377,1),(b2894,1),(b137,1),(b1277,1),(b319,1),(b381,1),(b850,1),(b145,1),(b744,1),(b430,1),(b704,1),(b2238,1),(b2895,1),(b676,1),(b507,1),(b2468,1),(b508,1),(b58,1),(b474,1),(b1501,1),(b1214,1),(b206,1),(b945,1),(b333,1),(b708,1),(b1525,1),(b2652,1),(b268,1),(b709,1),(b711,1),(b877,1),(b1547,1),(b948,1),(b678,1),(b859,1),(b952,1),(b1527,1),(b1528,1),(b2654,1),(b1839,1),(b716,1),(b2477,1),(b178,1),(b661,1),(b973,1)],9),
    ([(b0,179),(b1,55),(b2,27),(b3,18),(b4,11),(b5,16),(b6,1),(b7,7),(b8,3),(b9,6),(b10,8),(b11,3),(b56,3),(b12,8),(b13,5),(b93,2),(b17,2),(b20,2),(b71,1),(b22,1),(b23,1),(b24,1),(b25,1),(b27,1),(b176,1),(b28,1),(b227,1),(b29,1),(b30,1),(b237,1),(b31,1),(b124,1),(b87,2),(b446,1),(b125,1),(b191,1),(b35,2),(b37,1),(b67,1),(b590,1),(b489,1),(b485,1),(b38,1),(b416,1),(b192,1),(b308,1),(b351,1),(b194,1),(b223,1),(b149,1),(b131,1),(b195,1),(b420,1),(b719,1),(b224,1),(b899,1),(b312,1),(b937,1),(b1286,1),(b673,1),(b849,1),(b374,1),(b137,1),(b52,1),(b2661,1),(b1559,1),(b425,1),(b2489,1),(b141,1),(b2305,1),(b1171,1),(b2896,1),(b1290,1),(b325,1),(b1845,1),(b575,1),(b203,1),(b822,1),(b745,1),(b204,1),(b59,1),(b1303,1),(b329,1),(b1533,1),(b723,1),(b776,1),(b1534,1),(b979,1),(b217,1),(b1383,1),(b169,1),(b226,1),(b350,1),(b2500,1),(b697,1),(b178,1),(b984,1),(b1864,1),(b2898,1),(b1872,1)],9),
    ([(b0,193),(b1,62),(b2,23),(b3,28),(b4,11),(b5,12),(b6,6),(b7,9),(b8,6),(b9,6),(b10,3),(b11,4),(b56,3),(b12,3),(b13,2),(b14,3),(b47,1),(b15,6),(b16,1),(b50,2),(b17,2),(b18,1),(b19,1),(b20,3),(b121,2),(b22,2),(b24,2),(b25,1),(b26,1),(b27,1),(b176,1),(b288,1),(b86,1),(b41,3),(b122,1),(b29,1),(b31,1),(b315,1),(b124,2),(b34,3),(b37,2),(b366,1),(b309,1),(b590,1),(b485,1),(b39,1),(b192,1),(b1140,1),(b308,2),(b131,1),(b466,1),(b143,1),(b420,1),(b421,1),(b1536,1),(b602,1),(b49,1),(b200,1),(b377,1),(b2899,1),(b318,1),(b787,1),(b140,1),(b1873,1),(b282,1),(b1396,1),(b744,1),(b1312,1),(b265,1),(b475,1),(b59,1),(b1398,1),(b2900,1),(b60,1),(b1214,1),(b823,1),(b1003,1),(b1525,1),(b829,1),(b70,1),(b72,1),(b482,1),(b483,1),(b801,1),(b212,1),(b398,1),(b1527,1),(b1528,1),(b1095,1),(b1383,1),(b2904,1),(b226,1),(b2508,1),(b1019,1),(b455,1),(b2436,1),(b1877,1),(b1883,1)],9),
    ([(b0,185),(b1,53),(b2,31),(b3,19),(b4,12),(b5,14),(b6,5),(b7,6),(b8,4),(b9,5),(b10,5),(b11,7),(b56,4),(b12,2),(b13,4),(b14,5),(b47,1),(b15,4),(b93,2),(b16,1),(b50,1),(b18,1),(b71,1),(b121,1),(b21,1),(b26,1),(b27,1),(b176,1),(b126,1),(b31,1),(b124,1),(b125,1),(b33,2),(b305,1),(b365,1),(b35,1),(b367,1),(b39,1),(b416,1),(b218,1),(b65,1),(b665,1),(b351,1),(b369,1),(b247,1),(b566,1),(b847,1),(b278,1),(b42,1),(b466,1),(b143,1),(b1943,1),(b1568,1),(b1027,1),(b249,1),(b1040,1),(b422,1),(b502,1),(b503,1),(b423,1),(b201,1),(b424,1),(b425,1),(b381,1),(b1396,1),(b850,1),(b1420,1),(b821,1),(b1572,1),(b263,1),(b822,1),(b1398,1),(b991,1),(b476,1),(b1573,1),(b2510,1),(b1033,1),(b1533,1),(b2437,1),(b269,1),(b72,1),(b274,1),(b748,1),(b339,1),(b1120,1),(b280,1),(b2906,1),(b776,1),(b1534,1),(b217,1),(b1095,1),(b1605,1),(b1888,1),(b1892,1),(b2666,1),(b1896,1),(b1606,1),(b927,1),(b1577,1),(b1583,1)],9),
    ([(b0,196),(b1,61),(b2,28),(b3,22),(b4,14),(b5,10),(b6,10),(b7,6),(b8,3),(b9,2),(b10,6),(b11,8),(b12,4),(b13,3),(b14,5),(b15,3),(b93,2),(b50,1),(b17,1),(b19,2),(b121,2),(b22,3),(b23,1),(b25,1),(b26,2),(b27,2),(b28,2),(b86,1),(b126,1),(b30,2),(b31,2),(b315,1),(b87,2),(b125,1),(b33,2),(b305,1),(b34,2),(b336,1),(b36,1),(b127,1),(b129,1),(b367,1),(b309,1),(b228,1),(b39,1),(b465,1),(b665,1),(b308,1),(b245,1),(b157,1),(b369,1),(b370,1),(b131,1),(b577,1),(b311,1),(b278,1),(b466,1),(b373,1),(b1536,1),(b798,1),(b539,1),(b202,1),(b1247,1),(b584,1),(b320,1),(b744,1),(b382,1),(b1420,1),(b1287,1),(b432,1),(b2907,1),(b265,1),(b203,1),(b385,1),(b386,1),(b1159,1),(b1608,1),(b330,1),(b765,1),(b1899,1),(b268,1),(b1610,1),(b1252,1),(b155,1),(b859,1),(b1120,1),(b801,1),(b1900,1),(b1614,1),(b2860,1),(b777,1),(b1586,1),(b1588,1),(b778,1),(b2862,1),(b1453,1),(b2678,1),(b965,1),(b1593,1),(b2869,1)],9),
    ([(b0,197),(b1,64),(b2,30),(b3,13),(b4,9),(b5,9),(b6,4),(b7,6),(b8,2),(b9,3),(b10,6),(b11,4),(b56,2),(b12,2),(b13,5),(b14,2),(b47,2),(b15,1),(b93,4),(b50,2),(b17,1),(b18,1),(b19,1),(b20,1),(b71,1),(b24,1),(b25,1),(b26,1),(b176,1),(b28,1),(b89,1),(b86,1),(b41,1),(b126,1),(b227,1),(b122,1),(b31,1),(b123,1),(b191,1),(b36,1),(b127,1),(b129,2),(b37,1),(b366,1),(b228,1),(b375,1),(b499,1),(b39,1),(b500,1),(b245,1),(b157,1),(b417,1),(b195,1),(b577,1),(b418,1),(b83,1),(b956,1),(b45,1),(b250,1),(b49,1),(b137,1),(b52,1),(b201,1),(b141,1),(b1594,1),(b1607,1),(b456,1),(b55,1),(b256,1),(b430,1),(b431,1),(b1595,1),(b821,1),(b325,1),(b974,1),(b1619,1),(b904,1),(b976,1),(b204,1),(b2871,1),(b823,1),(b1902,1),(b207,1),(b1262,1),(b268,1),(b2908,1),(b1611,1),(b2875,1),(b1620,1),(b803,1),(b832,1),(b1612,1),(b2682,1),(b90,1),(b170,1),(b1475,1),(b1600,1),(b1618,1),(b1048,1),(b233,1),(b178,1),(b2881,1),(b2922,1)],9),
    ([(b0,177),(b1,67),(b2,24),(b3,19),(b4,11),(b5,7),(b6,2),(b7,10),(b8,8),(b9,3),(b10,2),(b11,1),(b56,4),(b12,1),(b13,1),(b14,1),(b47,3),(b15,3),(b93,2),(b16,1),(b50,1),(b17,2),(b19,2),(b20,3),(b71,1),(b121,2),(b23,2),(b25,1),(b26,2),(b86,1),(b41,1),(b122,1),(b31,1),(b138,1),(b124,1),(b305,1),(b193,1),(b191,1),(b275,1),(b129,1),(b67,1),(b368,1),(b307,1),(b40,1),(b192,1),(b308,1),(b500,1),(b245,2),(b223,1),(b149,1),(b247,1),(b198,1),(b687,1),(b312,1),(b249,1),(b45,1),(b1040,1),(b314,1),(b682,1),(b316,1),(b200,2),(b901,1),(b52,1),(b1347,1),(b425,1),(b379,1),(b468,1),(b1056,1),(b2210,1),(b850,1),(b2693,1),(b2882,1),(b260,1),(b325,1),(b575,1),(b576,1),(b2923,1),(b1303,1),(b206,1),(b330,1),(b825,1),(b510,1),(b268,1),(b438,1),(b2439,1),(b1604,1),(b862,1),(b583,1),(b1489,1),(b549,1),(b277,1),(b1227,1),(b1069,1),(b2889,1),(b163,1),(b226,1),(b170,1),(b1623,1),(b2441,1),(b1232,1),(b2444,1),(b2927,1),(b661,1),(b2935,1)],9),
    ([(b0,183),(b1,71),(b2,32),(b3,23),(b4,12),(b5,7),(b6,9),(b7,9),(b8,5),(b9,5),(b10,4),(b11,3),(b56,5),(b12,3),(b14,1),(b15,1),(b93,1),(b16,1),(b50,1),(b17,2),(b19,1),(b71,1),(b121,1),(b22,1),(b24,1),(b28,3),(b94,1),(b86,2),(b126,3),(b227,1),(b122,2),(b29,1),(b30,1),(b306,2),(b32,1),(b87,1),(b125,2),(b33,2),(b63,1),(b34,1),(b179,1),(b612,1),(b67,1),(b366,1),(b368,1),(b228,1),(b489,1),(b485,1),(b1280,1),(b1154,1),(b566,1),(b278,1),(b739,1),(b132,1),(b143,1),(b198,1),(b536,1),(b1234,1),(b816,1),(b45,1),(b135,1),(b601,2),(b602,1),(b539,1),(b201,1),(b202,1),(b1235,1),(b256,1),(b605,1),(b325,1),(b262,1),(b1312,1),(b474,1),(b206,1),(b148,1),(b477,1),(b1526,1),(b2445,1),(b72,1),(b1503,1),(b582,1),(b1038,1),(b859,1),(b2645,1),(b1638,1),(b214,1),(b2407,1),(b955,1),(b1903,1),(b1531,1),(b1244,1),(b2650,1),(b2937,1),(b2449,1),(b697,1),(b1907,1),(b2942,1),(b1910,1)],9)]
    711 58569951648196145538409325467758045580959026436689122551706986998059724144377738617643047423394691049131531439657050379828765180140389514825444169201345772293110930384741455367336513991554524160437033700903430760445359426309137272795158107263815847166579530183850522288160216306158511435745106164088712107634473013051276474312266705454040816356069646347146198629224981670718600611694310021959251363934777760757528424090109779323871095788675750219523688643788846875857857398054473170799115971262827158019499979389634496118040954830465346740655722377568274596348838166064983882648780800000000000000000000000000000000 721 199438457172922421420377609967773624567662540794135243537088857023735621088046887397743503653424740175105732089097209685999848928673878285612824104782084291035958268759966779272517316287370771756776143138970529315579281621774860193998379257322648253418661093662754073297775426355766347088438856438857130503047108878844014799794814031587348833929497346372376667650538964011066969086819483638197755701554107404216017468618657686597126358787756121496293837848816281601959977205343048659589656125023147898941682495857687934608316133064038387833228045683345818129788948526794767766719643973413230346240000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass721 : Run 721 199438457172922421420377609967773624567662540794135243537088857023735621088046887397743503653424740175105732089097209685999848928673878285612824104782084291035958268759966779272517316287370771756776143138970529315579281621774860193998379257322648253418661093662754073297775426355766347088438856438857130503047108878844014799794814031587348833929497346372376667650538964011066969086819483638197755701554107404216017468618657686597126358787756121496293837848816281601959977205343048659589656125023147898941682495857687934608316133064038387833228045683345818129788948526794767766719643973413230346240000000000000000000000000000 731 737925815714970287066800902101954977315303450925648780887260279252938650803648458694315881960607723729402967637776276457407174608763689014989534004178136513225476347775978513946459359196164666068638523458035477491189400821707010598309275061905595767160795200559022493628619953281469956090388932439723859478949443486183374052217382578282543499243555682922222123528125697331285929320717344970777555038617402245795580666231704432273817069657910666981205387469285551152302746663375167772797249708316388956694830917308257834413044589023110301584760578730926444074044979163281231563959523636135991282041177577095168000000000000000000000000 :=
  sound [
    ([(b0,279),(b1,57),(b2,28),(b3,18),(b4,14),(b5,15),(b6,12),(b7,8),(b8,3),(b9,5),(b10,4),(b11,5),(b56,2),(b12,5),(b13,4),(b14,1),(b15,2),(b93,4),(b16,1),(b50,3),(b17,3),(b18,2),(b20,2),(b71,2),(b121,1),(b22,2),(b24,1),(b25,1),(b26,2),(b359,1),(b176,1),(b28,1),(b41,1),(b227,2),(b122,1),(b29,1),(b31,1),(b87,1),(b446,1),(b242,1),(b35,1),(b36,1),(b129,1),(b37,1),(b590,1),(b375,1),(b485,1),(b39,1),(b295,1),(b161,1),(b194,1),(b284,1),(b157,1),(b369,1),(b246,1),(b247,1),(b567,1),(b466,1),(b134,1),(b1007,1),(b536,1),(b848,1),(b2107,1),(b312,1),(b314,1),(b250,1),(b422,1),(b1532,1),(b1172,1),(b1245,1),(b873,1),(b2450,1),(b573,1),(b1644,1),(b508,1),(b1912,1),(b606,1),(b474,1),(b745,1),(b60,1),(b2109,1),(b2652,1),(b438,1),(b2943,1),(b70,1),(b2415,1),(b1118,1),(b2944,1),(b2220,1),(b1122,1),(b1913,1),(b486,1),(b2654,1),(b2947,1),(b1453,1),(b2453,1),(b2224,1),(b693,1),(b2950,1),(b2120,1)],9),
    ([(b0,169),(b1,58),(b2,26),(b3,16),(b4,8),(b5,14),(b6,5),(b7,8),(b8,2),(b9,2),(b10,4),(b11,5),(b56,4),(b12,6),(b14,2),(b47,3),(b93,2),(b16,1),(b50,1),(b17,1),(b20,1),(b121,1),(b21,1),(b23,1),(b24,2),(b26,1),(b27,2),(b176,1),(b94,2),(b227,1),(b252,1),(b237,1),(b138,1),(b315,1),(b32,1),(b87,1),(b125,1),(b292,1),(b726,1),(b336,1),(b191,2),(b36,1),(b37,1),(b366,1),(b309,1),(b598,1),(b307,1),(b38,2),(b39,1),(b465,1),(b416,1),(b192,1),(b321,1),(b65,1),(b308,1),(b1419,1),(b223,1),(b370,1),(b739,1),(b879,1),(b346,1),(b1075,1),(b312,1),(b313,1),(b1716,1),(b423,1),(b318,1),(b52,1),(b2951,1),(b2661,1),(b1246,1),(b2952,1),(b381,1),(b1397,1),(b456,1),(b2305,1),(b507,1),(b342,1),(b474,1),(b203,1),(b745,1),(b1303,1),(b1399,1),(b329,1),(b207,1),(b2427,1),(b477,1),(b1034,1),(b947,1),(b2225,1),(b440,1),(b1965,1),(b2471,1),(b2953,1),(b2228,1),(b1402,1),(b953,1),(b732,1),(b1404,1),(b957,1),(b2124,1),(b90,1),(b1839,1),(b716,1),(b1475,1),(b1975,1),(b455,1),(b233,1),(b2132,1),(b2958,1)],9),
    ([(b0,170),(b1,73),(b2,22),(b3,28),(b4,10),(b5,11),(b6,8),(b7,10),(b8,3),(b9,2),(b10,4),(b11,4),(b12,6),(b13,4),(b15,2),(b93,2),(b50,3),(b17,3),(b18,1),(b20,1),(b71,2),(b22,1),(b24,4),(b26,1),(b28,1),(b94,1),(b86,1),(b126,1),(b227,1),(b30,2),(b315,1),(b32,1),(b299,1),(b87,3),(b33,1),(b365,2),(b129,1),(b366,1),(b499,1),(b38,1),(b40,1),(b130,1),(b244,1),(b1419,1),(b370,1),(b131,1),(b278,1),(b526,1),(b224,2),(b816,1),(b49,1),(b377,1),(b1112,1),(b1347,1),(b788,1),(b1247,1),(b381,1),(b742,1),(b761,1),(b470,1),(b1380,1),(b2238,1),(b260,1),(b508,1),(b1845,1),(b1312,1),(b1296,1),(b745,1),(b1032,1),(b329,1),(b1061,1),(b330,1),(b793,1),(b476,1),(b437,1),(b827,1),(b1423,1),(b334,1),(b769,1),(b1252,1),(b723,1),(b859,1),(b1489,1),(b277,1),(b395,1),(b1425,1),(b980,1),(b2147,1),(b163,1),(b2961,1),(b1299,1),(b521,1),(b2964,1),(b2152,1),(b529,1),(b2136,1),(b2141,1)],9),
    ([(b0,183),(b1,51),(b2,33),(b3,22),(b4,18),(b5,10),(b6,3),(b7,3),(b8,5),(b9,1),(b10,3),(b11,1),(b56,5),(b12,4),(b13,3),(b14,2),(b47,1),(b15,2),(b93,3),(b50,2),(b17,1),(b18,3),(b20,2),(b121,1),(b25,2),(b28,1),(b126,1),(b237,1),(b315,1),(b306,1),(b299,1),(b87,1),(b33,1),(b34,2),(b367,1),(b228,1),(b375,1),(b500,1),(b194,1),(b369,1),(b195,1),(b311,1),(b815,1),(b83,1),(b419,1),(b199,1),(b785,1),(b1076,1),(b1054,1),(b759,1),(b377,1),(b423,1),(b425,1),(b873,1),(b761,1),(b998,1),(b544,1),(b257,1),(b342,1),(b1059,1),(b1382,1),(b203,1),(b266,1),(b904,1),(b745,1),(b231,1),(b746,1),(b1429,1),(b433,1),(b1546,1),(b2155,1),(b2096,1),(b1262,1),(b1526,1),(b2663,1),(b769,1),(b2965,1),(b2142,1),(b1503,1),(b393,1),(b1549,1),(b82,1),(b2146,1),(b281,1),(b214,1),(b1161,1),(b552,1),(b556,1),(b2664,1),(b1531,1),(b1550,1),(b1605,1),(b2782,1),(b1305,1),(b2969,1),(b1165,1),(b2161,1),(b2149,1),(b294,1),(b1606,1),(b1558,1)],9),
    ([(b0,218),(b1,60),(b2,29),(b3,17),(b4,9),(b5,10),(b6,12),(b7,7),(b8,13),(b9,4),(b10,5),(b11,4),(b56,1),(b12,3),(b13,4),(b14,2),(b47,1),(b15,3),(b93,2),(b50,1),(b17,2),(b18,1),(b19,1),(b20,2),(b71,1),(b22,1),(b41,3),(b30,1),(b31,1),(b315,1),(b87,2),(b446,1),(b125,1),(b292,1),(b305,1),(b36,2),(b275,1),(b129,2),(b37,1),(b590,3),(b39,1),(b599,1),(b161,1),(b195,1),(b246,1),(b567,1),(b346,1),(b134,1),(b569,1),(b2107,1),(b312,1),(b249,1),(b785,1),(b48,1),(b1532,1),(b49,1),(b317,1),(b2154,1),(b571,1),(b137,1),(b2783,1),(b318,1),(b141,1),(b2786,1),(b58,1),(b1560,1),(b905,1),(b326,1),(b204,1),(b2109,1),(b1608,1),(b1175,1),(b2672,1),(b1610,1),(b2156,1),(b2157,1),(b1118,1),(b2971,1),(b1562,1),(b582,1),(b1176,1),(b549,1),(b585,1),(b1122,1),(b832,1),(b1563,1),(b1314,1),(b593,1),(b168,1),(b349,1),(b2166,1),(b779,1),(b178,1),(b1567,1),(b2972,1),(b2120,1)],9),
    ([(b0,146),(b1,65),(b2,21),(b3,23),(b4,13),(b5,4),(b6,5),(b7,5),(b8,4),(b9,1),(b10,8),(b11,4),(b56,1),(b12,5),(b13,2),(b14,4),(b15,2),(b16,2),(b50,1),(b18,1),(b19,1),(b20,1),(b71,1),(b26,1),(b27,1),(b176,1),(b28,1),(b94,1),(b41,2),(b252,1),(b122,1),(b237,1),(b31,1),(b123,1),(b124,1),(b63,2),(b365,1),(b34,1),(b726,1),(b129,1),(b37,1),(b366,1),(b368,2),(b485,1),(b38,1),(b192,1),(b599,1),(b65,1),(b295,1),(b161,1),(b1482,1),(b370,1),(b195,1),(b739,1),(b132,1),(b642,1),(b600,1),(b1569,1),(b816,1),(b45,1),(b1209,1),(b1194,1),(b48,1),(b200,1),(b2541,1),(b318,1),(b52,1),(b140,1),(b2661,1),(b425,1),(b1570,1),(b381,1),(b1571,1),(b2162,1),(b819,1),(b1322,1),(b941,1),(b575,1),(b1619,1),(b203,1),(b822,1),(b607,1),(b204,1),(b823,1),(b510,1),(b547,1),(b876,1),(b1965,1),(b582,1),(b862,1),(b1350,1),(b484,1),(b2180,1),(b1951,1),(b776,1),(b216,1),(b405,1),(b2973,1),(b2124,1),(b808,1),(b2975,1),(b226,1),(b1975,1),(b1574,1),(b1958,1),(b2132,1),(b2978,1),(b2984,1),(b1355,1)],9),
    ([(b0,153),(b1,78),(b2,27),(b3,30),(b4,10),(b5,14),(b6,9),(b7,10),(b8,5),(b9,2),(b10,4),(b11,4),(b56,2),(b12,6),(b13,2),(b14,1),(b15,1),(b93,5),(b16,2),(b50,3),(b17,2),(b18,2),(b19,1),(b20,2),(b71,2),(b121,2),(b22,2),(b24,3),(b25,2),(b27,2),(b86,1),(b41,1),(b126,1),(b227,1),(b252,1),(b30,1),(b123,1),(b87,1),(b33,1),(b365,1),(b34,1),(b726,2),(b127,1),(b129,1),(b295,1),(b308,1),(b351,1),(b383,1),(b516,1),(b134,1),(b1052,1),(b2351,1),(b536,1),(b46,1),(b602,1),(b49,1),(b234,1),(b1094,1),(b787,1),(b1963,1),(b352,1),(b572,1),(b643,1),(b425,1),(b2985,1),(b319,1),(b469,1),(b760,1),(b850,1),(b506,1),(b744,1),(b1357,1),(b1358,1),(b1596,1),(b2195,1),(b61,1),(b330,1),(b509,1),(b2986,1),(b829,1),(b1362,1),(b1964,1),(b271,1),(b831,1),(b1597,1),(b72,1),(b2987,1),(b155,1),(b1968,1),(b2989,1),(b801,1),(b1584,1),(b1543,1),(b486,1),(b2147,1),(b2990,1),(b1365,1),(b1261,1),(b1805,1),(b2992,1),(b2152,1),(b1812,1)],9),
    ([(b0,180),(b1,61),(b2,20),(b3,14),(b4,13),(b5,12),(b6,5),(b7,4),(b8,3),(b9,2),(b10,3),(b11,3),(b56,6),(b12,6),(b13,3),(b14,2),(b47,1),(b15,2),(b93,3),(b16,3),(b17,2),(b18,2),(b19,3),(b20,2),(b71,1),(b121,3),(b21,2),(b24,1),(b27,1),(b94,1),(b41,1),(b126,1),(b31,1),(b446,1),(b63,2),(b305,1),(b34,1),(b191,1),(b35,1),(b367,1),(b590,1),(b228,1),(b499,1),(b416,1),(b65,1),(b295,1),(b351,1),(b500,1),(b671,1),(b157,1),(b1419,1),(b649,1),(b1331,1),(b727,1),(b1075,1),(b312,1),(b48,1),(b254,1),(b374,1),(b786,1),(b318,1),(b201,1),(b425,1),(b931,1),(b1247,1),(b319,1),(b1368,1),(b761,1),(b2679,1),(b1601,1),(b55,1),(b1602,1),(b507,1),(b342,1),(b821,1),(b1814,1),(b266,1),(b905,1),(b745,1),(b59,1),(b1850,1),(b330,1),(b2155,1),(b2993,1),(b1986,1),(b1323,1),(b438,1),(b1526,1),(b769,1),(b1252,1),(b2995,1),(b281,1),(b1266,1),(b1373,1),(b1531,1),(b2996,1),(b1383,1),(b2997,1),(b1332,1),(b2161,1),(b1829,1),(b3001,1),(b3005,1),(b1833,1),(b1394,1),(b1857,1)],9),
    ([(b0,190),(b1,54),(b2,27),(b3,16),(b4,9),(b5,15),(b6,9),(b7,9),(b8,6),(b9,1),(b10,3),(b11,2),(b56,1),(b12,5),(b13,3),(b14,2),(b47,2),(b93,1),(b16,3),(b50,1),(b17,3),(b18,1),(b19,2),(b20,1),(b121,1),(b22,1),(b23,2),(b24,1),(b26,3),(b27,1),(b176,1),(b28,1),(b126,1),(b31,1),(b123,1),(b315,1),(b124,1),(b299,1),(b33,1),(b365,1),(b34,1),(b336,1),(b242,1),(b191,2),(b36,1),(b612,1),(b129,2),(b366,1),(b590,2),(b489,1),(b665,1),(b161,1),(b500,1),(b383,1),(b662,1),(b247,1),(b698,1),(b418,1),(b83,1),(b420,1),(b198,1),(b1267,1),(b224,1),(b785,1),(b1532,1),(b849,1),(b374,1),(b317,1),(b539,1),(b318,1),(b1858,1),(b2985,1),(b761,1),(b1396,1),(b1607,1),(b1036,1),(b1834,1),(b941,1),(b326,1),(b59,1),(b1398,1),(b1262,1),(b2260,1),(b477,1),(b509,1),(b1611,1),(b769,1),(b548,1),(b274,1),(b3006,1),(b78,1),(b3007,1),(b2261,1),(b3008,1),(b1543,1),(b280,1),(b1838,1),(b1335,1),(b1612,1),(b2262,1),(b1729,1),(b2166,1),(b1413,1),(b1618,1),(b1860,1),(b3011,1),(b1844,1),(b2278,1)],9),
    ([(b0,214),(b1,64),(b2,34),(b3,18),(b4,21),(b5,13),(b6,5),(b7,7),(b8,7),(b9,3),(b10,2),(b11,3),(b56,1),(b12,2),(b13,1),(b14,4),(b47,2),(b15,2),(b93,2),(b16,1),(b50,1),(b17,1),(b18,2),(b20,4),(b71,1),(b121,2),(b21,1),(b24,2),(b27,2),(b176,1),(b41,1),(b126,1),(b30,1),(b31,1),(b123,1),(b124,1),(b365,2),(b726,1),(b179,1),(b242,1),(b193,1),(b127,1),(b275,1),(b129,1),(b368,2),(b590,1),(b375,1),(b308,2),(b289,1),(b800,1),(b247,1),(b278,1),(b133,1),(b568,1),(b1331,1),(b420,1),(b421,1),(b1568,1),(b687,1),(b538,1),(b785,1),(b937,1),(b48,1),(b422,1),(b849,1),(b423,1),(b52,1),(b1112,1),(b1347,1),(b352,1),(b256,1),(b1420,1),(b508,1),(b1342,1),(b2012,1),(b575,1),(b1296,1),(b474,1),(b3012,1),(b59,1),(b3013,1),(b510,1),(b438,1),(b1846,1),(b2279,1),(b2180,1),(b1424,1),(b1876,1),(b776,1),(b1383,1),(b1839,1),(b1849,1),(b1623,1),(b1299,1),(b3014,1),(b3018,1),(b2283,1),(b3020,1),(b459,1),(b3025,1),(b2290,1)],9)]
    721 199438457172922421420377609967773624567662540794135243537088857023735621088046887397743503653424740175105732089097209685999848928673878285612824104782084291035958268759966779272517316287370771756776143138970529315579281621774860193998379257322648253418661093662754073297775426355766347088438856438857130503047108878844014799794814031587348833929497346372376667650538964011066969086819483638197755701554107404216017468618657686597126358787756121496293837848816281601959977205343048659589656125023147898941682495857687934608316133064038387833228045683345818129788948526794767766719643973413230346240000000000000000000000000000 731 737925815714970287066800902101954977315303450925648780887260279252938650803648458694315881960607723729402967637776276457407174608763689014989534004178136513225476347775978513946459359196164666068638523458035477491189400821707010598309275061905595767160795200559022493628619953281469956090388932439723859478949443486183374052217382578282543499243555682922222123528125697331285929320717344970777555038617402245795580666231704432273817069657910666981205387469285551152302746663375167772797249708316388956694830917308257834413044589023110301584760578730926444074044979163281231563959523636135991282041177577095168000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass731 : Run 731 737925815714970287066800902101954977315303450925648780887260279252938650803648458694315881960607723729402967637776276457407174608763689014989534004178136513225476347775978513946459359196164666068638523458035477491189400821707010598309275061905595767160795200559022493628619953281469956090388932439723859478949443486183374052217382578282543499243555682922222123528125697331285929320717344970777555038617402245795580666231704432273817069657910666981205387469285551152302746663375167772797249708316388956694830917308257834413044589023110301584760578730926444074044979163281231563959523636135991282041177577095168000000000000000000000000 741 3034983891656291849456758189127436362665839289099950000336736037623294693687039528805433811970982359900988418316368800336005039069081095077197544680405500083468983269609348484770069724493435457840115721352136807736807330543440375624277725416035124298957114520096408636866226468680734122700438993503400494336624564814685974558355398314473225168036514036492267837251858033761648448028730115855460584011769531729219483029621054244377457369627931221298751046343120922996578795617418960361982218131800340049914669534121816098455124745201649874346543301933899848434993527677250547736180849472575521021489458222214083824844800000000000000000000000000 :=
  sound [
    ([(b0,160),(b1,64),(b2,24),(b3,16),(b4,9),(b5,10),(b6,5),(b7,8),(b8,6),(b9,4),(b10,7),(b11,5),(b56,3),(b12,3),(b13,1),(b14,1),(b47,1),(b15,1),(b93,1),(b16,2),(b19,1),(b20,2),(b71,1),(b121,1),(b21,1),(b22,1),(b25,2),(b26,1),(b86,1),(b41,1),(b227,1),(b122,2),(b29,1),(b30,1),(b124,1),(b33,2),(b305,1),(b34,1),(b191,2),(b37,1),(b67,1),(b366,1),(b367,2),(b375,1),(b489,1),(b499,1),(b485,1),(b465,1),(b308,2),(b351,1),(b131,1),(b949,1),(b636,1),(b536,1),(b501,1),(b687,1),(b249,1),(b1209,1),(b314,1),(b602,1),(b1347,1),(b201,1),(b140,1),(b1246,1),(b381,1),(b760,1),(b1396,1),(b1758,1),(b1845,1),(b1382,1),(b266,1),(b59,1),(b1398,1),(b1348,1),(b2195,1),(b1430,1),(b477,1),(b3026,1),(b877,1),(b1547,1),(b1851,1),(b549,1),(b801,1),(b281,1),(b1638,1),(b1887,1),(b1765,1),(b3027,1),(b3029,1),(b1227,1),(b588,1),(b2292,1),(b3030,1),(b1259,1),(b1305,1),(b3032,1),(b2299,1),(b2303,1),(b3035,1),(b455,1),(b492,1),(b1232,1),(b3036,1),(b3042,1)],9),
    ([(b0,175),(b1,69),(b2,18),(b3,12),(b4,10),(b5,12),(b6,6),(b7,6),(b8,5),(b9,6),(b10,4),(b11,3),(b56,2),(b12,5),(b13,4),(b14,2),(b47,2),(b15,3),(b93,1),(b16,2),(b18,2),(b20,1),(b71,2),(b24,2),(b25,1),(b26,2),(b359,1),(b28,1),(b288,2),(b94,1),(b126,1),(b29,2),(b31,1),(b123,1),(b306,1),(b124,1),(b87,1),(b33,2),(b34,2),(b179,1),(b35,1),(b36,1),(b612,1),(b129,1),(b37,1),(b367,1),(b38,1),(b39,1),(b40,1),(b351,1),(b157,2),(b195,1),(b649,1),(b516,1),(b698,1),(b278,1),(b467,1),(b568,1),(b152,1),(b501,1),(b899,1),(b1208,1),(b1234,1),(b570,1),(b317,1),(b786,1),(b318,1),(b52,1),(b3043,1),(b1112,1),(b3045,1),(b1559,1),(b319,1),(b1235,1),(b1644,1),(b1420,1),(b821,1),(b508,1),(b606,1),(b575,1),(b1296,1),(b905,1),(b326,1),(b204,1),(b1898,1),(b329,1),(b476,1),(b2316,1),(b3046,1),(b1118,1),(b3047,1),(b582,1),(b484,1),(b549,1),(b613,1),(b1370,1),(b2320,1),(b1227,1),(b776,1),(b1314,1),(b955,1),(b518,1),(b2327,1),(b1244,1),(b1299,1),(b3050,1),(b1376,1),(b3053,1),(b3055,1),(b1232,1),(b1379,1)],9),
    ([(b0,150),(b1,55),(b2,30),(b3,19),(b4,13),(b5,8),(b6,9),(b7,11),(b8,6),(b9,4),(b10,8),(b11,3),(b56,1),(b12,6),(b13,1),(b14,2),(b15,1),(b93,4),(b16,1),(b50,1),(b17,3),(b19,1),(b20,1),(b121,1),(b21,1),(b23,2),(b24,1),(b25,1),(b26,2),(b27,1),(b359,1),(b176,2),(b86,1),(b126,1),(b252,1),(b30,1),(b123,1),(b124,1),(b32,1),(b87,1),(b305,1),(b365,1),(b34,1),(b179,1),(b336,1),(b242,1),(b191,1),(b275,1),(b129,1),(b367,1),(b368,1),(b375,1),(b485,1),(b39,1),(b416,1),(b295,1),(b308,1),(b500,2),(b245,1),(b157,1),(b739,1),(b466,1),(b1294,1),(b638,1),(b1234,1),(b312,1),(b45,1),(b570,1),(b602,1),(b374,1),(b377,1),(b1245,1),(b1347,1),(b319,1),(b141,1),(b1235,1),(b381,1),(b1115,1),(b506,1),(b1322,1),(b941,1),(b1381,1),(b2896,1),(b1104,1),(b342,1),(b203,1),(b266,1),(b745,1),(b546,1),(b268,1),(b3056,1),(b2356,1),(b1999,1),(b274,1),(b582,1),(b2357,1),(b801,1),(b280,1),(b281,1),(b1123,1),(b3058,1),(b217,1),(b1095,1),(b2000,1),(b1305,1),(b3059,1),(b1244,1),(b2656,1),(b1909,1),(b735,1),(b1384,1),(b2005,1),(b3062,1),(b1387,1),(b2659,1)],9),
    ([(b0,207),(b1,66),(b2,30),(b3,29),(b4,9),(b5,12),(b6,5),(b7,3),(b8,7),(b9,6),(b10,2),(b11,3),(b56,4),(b12,3),(b13,1),(b14,2),(b47,2),(b15,2),(b93,1),(b16,1),(b50,1),(b17,1),(b18,2),(b71,2),(b121,2),(b21,1),(b24,2),(b26,2),(b176,2),(b28,1),(b41,1),(b126,2),(b252,1),(b122,2),(b30,1),(b31,1),(b138,2),(b315,1),(b87,1),(b125,1),(b34,1),(b191,2),(b35,1),(b129,1),(b366,1),(b367,1),(b139,1),(b39,2),(b192,1),(b295,1),(b230,1),(b671,1),(b223,1),(b480,1),(b278,1),(b466,2),(b420,1),(b1052,1),(b45,1),(b49,1),(b374,1),(b200,1),(b317,1),(b539,1),(b759,1),(b423,1),(b1245,1),(b787,1),(b202,1),(b1722,1),(b761,1),(b357,1),(b1725,1),(b430,1),(b821,1),(b325,1),(b265,1),(b475,1),(b326,1),(b1462,1),(b1303,1),(b1400,1),(b509,1),(b2378,1),(b1464,1),(b1289,1),(b829,1),(b66,1),(b3063,1),(b438,1),(b747,1),(b2006,1),(b769,1),(b1466,1),(b2007,1),(b482,1),(b1401,1),(b3064,1),(b483,1),(b484,1),(b1120,1),(b3066,1),(b158,1),(b1543,1),(b1472,1),(b776,1),(b1314,1),(b1407,1),(b3067,1),(b661,1),(b1481,1)],9),
    ([(b0,197),(b1,57),(b2,35),(b3,19),(b4,13),(b5,10),(b6,10),(b7,7),(b8,5),(b9,1),(b10,8),(b11,4),(b56,5),(b12,1),(b13,4),(b14,4),(b47,1),(b15,2),(b16,2),(b50,4),(b17,1),(b18,1),(b20,2),(b71,1),(b121,2),(b21,1),(b23,1),(b24,2),(b25,1),(b26,1),(b28,1),(b288,1),(b94,1),(b89,1),(b41,2),(b126,1),(b29,1),(b30,1),(b31,1),(b123,1),(b124,1),(b33,2),(b34,1),(b191,1),(b128,1),(b129,1),(b368,1),(b375,1),(b489,1),(b192,1),(b1140,1),(b149,1),(b370,1),(b847,1),(b466,1),(b420,1),(b1075,1),(b45,1),(b785,1),(b250,1),(b48,1),(b502,1),(b872,1),(b503,1),(b539,1),(b2894,1),(b423,1),(b52,1),(b1112,1),(b1347,1),(b201,1),(b381,1),(b506,1),(b744,1),(b1322,1),(b342,1),(b605,1),(b606,1),(b575,1),(b1312,1),(b3068,1),(b1486,1),(b477,1),(b3069,1),(b1422,1),(b877,1),(b548,1),(b210,1),(b1801,1),(b274,1),(b1487,1),(b582,1),(b859,1),(b3070,1),(b801,1),(b280,1),(b3071,1),(b1095,1),(b3073,1),(b1804,1),(b697,1),(b1807,1),(b661,1),(b1499,1),(b3074,1)],9),
    ([(b0,198),(b1,66),(b2,20),(b3,19),(b4,15),(b5,8),(b6,10),(b7,8),(b8,9),(b9,1),(b10,3),(b11,3),(b56,4),(b12,4),(b13,2),(b14,2),(b47,1),(b15,2),(b93,3),(b50,1),(b17,3),(b18,2),(b19,1),(b20,1),(b21,2),(b25,2),(b27,1),(b359,1),(b176,2),(b86,1),(b41,1),(b126,1),(b122,1),(b30,2),(b299,1),(b87,1),(b125,1),(b33,1),(b34,1),(b726,1),(b242,1),(b127,1),(b37,2),(b367,2),(b375,1),(b489,1),(b307,1),(b38,1),(b39,2),(b65,1),(b295,1),(b500,2),(b157,1),(b417,1),(b370,1),(b195,1),(b1813,1),(b568,1),(b1052,1),(b899,1),(b312,1),(b937,1),(b602,1),(b539,1),(b318,1),(b201,1),(b3075,1),(b787,1),(b140,1),(b1858,1),(b202,1),(b425,1),(b319,1),(b380,1),(b2210,1),(b381,1),(b760,1),(b1397,1),(b821,1),(b508,1),(b203,1),(b1500,1),(b204,1),(b576,1),(b3076,1),(b60,1),(b1399,1),(b509,1),(b829,1),(b1817,1),(b70,1),(b2439,1),(b1818,1),(b583,1),(b1120,1),(b1819,1),(b1543,1),(b1402,1),(b2791,1),(b1404,1),(b2398,1),(b1823,1),(b2441,1),(b1048,1),(b697,1),(b1514,1),(b2444,1),(b3077,1)],9),
    ([(b0,192),(b1,56),(b2,35),(b3,18),(b4,6),(b5,10),(b6,9),(b7,7),(b8,1),(b10,5),(b11,7),(b56,3),(b12,4),(b13,2),(b47,1),(b15,4),(b16,1),(b18,2),(b19,1),(b20,3),(b121,3),(b21,1),(b23,1),(b24,2),(b25,1),(b26,2),(b176,1),(b28,1),(b288,1),(b41,1),(b126,3),(b29,1),(b31,1),(b87,1),(b125,1),(b365,1),(b191,2),(b35,1),(b36,1),(b129,1),(b37,1),(b366,1),(b368,1),(b590,1),(b375,1),(b485,1),(b38,1),(b1140,1),(b289,1),(b1419,1),(b466,1),(b224,1),(b639,1),(b1208,1),(b250,1),(b601,1),(b48,1),(b49,1),(b374,1),(b1189,1),(b786,1),(b539,1),(b423,1),(b202,1),(b1056,1),(b146,1),(b605,1),(b263,1),(b904,1),(b905,1),(b59,1),(b1835,1),(b60,1),(b329,1),(b2792,1),(b1289,1),(b1423,1),(b70,1),(b1836,1),(b2445,1),(b1801,1),(b2401,1),(b155,1),(b78,1),(b859,1),(b1837,1),(b158,1),(b1425,1),(b832,1),(b1069,1),(b897,1),(b1522,1),(b2455,1),(b1804,1),(b1048,1),(b2449,1),(b1807,1),(b3078,1),(b2467,1)],9),
    ([(b0,183),(b1,56),(b2,31),(b3,20),(b4,12),(b5,9),(b6,8),(b7,11),(b8,4),(b9,7),(b10,2),(b11,5),(b56,3),(b12,2),(b13,5),(b14,3),(b15,1),(b93,1),(b16,2),(b50,1),(b17,2),(b19,1),(b71,1),(b21,1),(b22,1),(b24,1),(b25,3),(b26,1),(b359,1),(b41,2),(b30,1),(b31,1),(b124,1),(b190,1),(b33,1),(b34,1),(b336,1),(b191,2),(b37,2),(b375,1),(b307,1),(b38,1),(b39,1),(b65,1),(b370,1),(b195,1),(b766,1),(b1813,1),(b566,1),(b311,1),(b133,1),(b418,1),(b467,1),(b420,1),(b44,1),(b250,1),(b1054,1),(b377,1),(b1701,1),(b1112,1),(b140,1),(b1056,1),(b380,1),(b381,1),(b2450,1),(b55,1),(b941,1),(b1287,1),(b2469,1),(b204,1),(b1159,1),(b1429,1),(b509,1),(b438,1),(b1817,1),(b210,1),(b1818,1),(b74,1),(b77,1),(b862,1),(b1819,1),(b832,1),(b1069,1),(b2791,1),(b3079,1),(b92,1),(b1823,1),(b2453,1),(b2474,1),(b455,1),(b2483,1),(b2487,1),(b3083,1),(b3084,1),(b3091,1)],9),
    ([(b0,186),(b1,69),(b2,35),(b3,20),(b4,10),(b5,9),(b6,8),(b7,5),(b8,5),(b9,6),(b10,4),(b11,2),(b12,6),(b13,4),(b47,1),(b15,1),(b93,1),(b16,2),(b17,1),(b18,2),(b19,1),(b20,2),(b71,1),(b121,3),(b22,1),(b23,1),(b24,1),(b25,1),(b26,1),(b27,1),(b28,1),(b41,2),(b122,2),(b30,1),(b31,1),(b87,1),(b446,1),(b125,1),(b33,1),(b305,1),(b34,1),(b242,1),(b127,1),(b67,1),(b367,1),(b590,1),(b307,1),(b308,1),(b244,1),(b1419,1),(b480,1),(b278,1),(b567,1),(b466,1),(b467,1),(b44,1),(b1075,1),(b2107,1),(b2488,1),(b316,1),(b798,1),(b1112,1),(b379,1),(b319,1),(b1171,1),(b774,1),(b432,1),(b263,1),(b3092,1),(b2490,1),(b1835,1),(b2109,1),(b330,1),(b476,1),(b2792,1),(b150,1),(b477,1),(b151,1),(b3094,1),(b2492,1),(b1836,1),(b1118,1),(b74,1),(b155,1),(b1005,1),(b77,1),(b2471,1),(b862,1),(b1837,1),(b82,1),(b1122,1),(b1614,1),(b2495,1),(b2499,1),(b92,1),(b1453,1),(b488,1),(b2502,1),(b3100,1),(b3105,1),(b3111,1),(b2120,1)],9),
    ([(b0,164),(b1,56),(b2,29),(b3,24),(b4,15),(b5,8),(b6,4),(b7,8),(b8,5),(b9,1),(b10,6),(b11,1),(b56,1),(b12,1),(b13,3),(b47,1),(b15,1),(b93,2),(b16,1),(b50,1),(b17,4),(b18,1),(b19,1),(b121,1),(b22,1),(b23,1),(b24,2),(b27,2),(b176,2),(b28,1),(b126,1),(b252,1),(b122,1),(b29,1),(b30,1),(b32,2),(b299,1),(b87,1),(b33,1),(b191,2),(b127,2),(b367,1),(b39,2),(b65,1),(b1140,1),(b1012,1),(b480,1),(b370,2),(b1154,1),(b1636,1),(b311,1),(b739,1),(b645,1),(b418,1),(b98,1),(b466,1),(b467,1),(b419,1),(b134,1),(b196,1),(b2380,1),(b956,1),(b2200,1),(b1155,1),(b316,1),(b374,1),(b200,1),(b2154,1),(b318,1),(b1701,1),(b379,1),(b319,1),(b380,1),(b381,1),(b761,1),(b55,1),(b2503,1),(b508,1),(b606,1),(b203,1),(b3112,1),(b266,1),(b745,1),(b330,1),(b150,1),(b3113,1),(b151,1),(b334,1),(b769,1),(b3115,1),(b513,1),(b1726,1),(b3117,1),(b82,1),(b1620,1),(b281,1),(b2791,1),(b1095,1),(b2124,1),(b2506,1),(b1475,1),(b2656,1),(b3120,1),(b488,1),(b2659,1),(b3123,1),(b3125,1),(b2132,1),(b1743,1)],9)]
    731 737925815714970287066800902101954977315303450925648780887260279252938650803648458694315881960607723729402967637776276457407174608763689014989534004178136513225476347775978513946459359196164666068638523458035477491189400821707010598309275061905595767160795200559022493628619953281469956090388932439723859478949443486183374052217382578282543499243555682922222123528125697331285929320717344970777555038617402245795580666231704432273817069657910666981205387469285551152302746663375167772797249708316388956694830917308257834413044589023110301584760578730926444074044979163281231563959523636135991282041177577095168000000000000000000000000 741 3034983891656291849456758189127436362665839289099950000336736037623294693687039528805433811970982359900988418316368800336005039069081095077197544680405500083468983269609348484770069724493435457840115721352136807736807330543440375624277725416035124298957114520096408636866226468680734122700438993503400494336624564814685974558355398314473225168036514036492267837251858033761648448028730115855460584011769531729219483029621054244377457369627931221298751046343120922996578795617418960361982218131800340049914669534121816098455124745201649874346543301933899848434993527677250547736180849472575521021489458222214083824844800000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass741 : Run 741 3034983891656291849456758189127436362665839289099950000336736037623294693687039528805433811970982359900988418316368800336005039069081095077197544680405500083468983269609348484770069724493435457840115721352136807736807330543440375624277725416035124298957114520096408636866226468680734122700438993503400494336624564814685974558355398314473225168036514036492267837251858033761648448028730115855460584011769531729219483029621054244377457369627931221298751046343120922996578795617418960361982218131800340049914669534121816098455124745201649874346543301933899848434993527677250547736180849472575521021489458222214083824844800000000000000000000000000 751 10735995917751268442423298771828958848467045021691264961820452856259073218288530583516208812291622769809914262458300095911878774394380943169736166209281779476562561828288992242431812514056251272384685780069113822887364272558246227339915148038579377938910126254030154914559560384272740056064035996289995253115765488211258791474291970762741183795621357077500872885200473858647981417616671314754783680861123395003292850010797448943910155851549946534493367203970429094531164416644763024513200097819793135826291392673491551916509233428476234088818473871952204981131959786913734068259555782295157111258688965862368477184000000000000000000000000000000000000000 :=
  sound [
    ([(b0,180),(b1,69),(b2,26),(b3,24),(b4,14),(b5,12),(b6,8),(b7,5),(b8,4),(b10,6),(b11,2),(b56,2),(b12,3),(b14,2),(b47,3),(b15,3),(b93,1),(b16,1),(b50,1),(b17,2),(b19,2),(b71,1),(b121,1),(b21,2),(b22,1),(b23,1),(b24,1),(b176,1),(b288,2),(b94,1),(b41,1),(b126,2),(b29,1),(b31,1),(b123,1),(b138,1),(b315,1),(b32,1),(b87,1),(b292,2),(b33,1),(b365,1),(b275,1),(b590,1),(b499,1),(b485,1),(b38,1),(b39,1),(b40,1),(b65,1),(b243,1),(b1140,1),(b662,1),(b98,1),(b42,1),(b466,1),(b134,1),(b196,1),(b420,1),(b44,1),(b816,1),(b1040,1),(b785,1),(b49,1),(b1333,1),(b374,1),(b200,1),(b317,1),(b539,1),(b759,1),(b1055,1),(b1112,1),(b2542,1),(b381,1),(b3126,1),(b357,1),(b146,1),(b819,1),(b1595,1),(b262,1),(b545,1),(b326,1),(b3128,1),(b329,1),(b2792,1),(b1746,1),(b438,1),(b2814,1),(b1062,1),(b513,1),(b74,1),(b77,1),(b3064,1),(b583,1),(b1489,1),(b1120,1),(b158,1),(b897,1),(b3129,1),(b653,1),(b2147,1),(b170,1),(b92,1),(b3131,1),(b1749,1),(b1390,1),(b2152,1),(b1074,1),(b1757,1)],9),
    ([(b0,167),(b1,43),(b2,36),(b3,27),(b4,17),(b5,8),(b6,8),(b7,10),(b8,4),(b9,3),(b10,4),(b11,4),(b12,4),(b13,2),(b14,5),(b47,1),(b15,6),(b93,3),(b16,1),(b17,1),(b18,1),(b20,1),(b121,1),(b21,1),(b22,2),(b24,2),(b25,1),(b26,2),(b359,1),(b176,1),(b122,2),(b123,1),(b87,2),(b190,1),(b33,2),(b127,1),(b129,1),(b367,1),(b368,1),(b375,1),(b489,1),(b38,1),(b39,2),(b65,1),(b243,1),(b370,1),(b466,1),(b420,1),(b198,1),(b312,1),(b816,1),(b45,1),(b672,1),(b601,1),(b1333,1),(b1077,1),(b539,1),(b377,1),(b1701,1),(b52,1),(b674,1),(b788,1),(b574,1),(b256,1),(b545,1),(b3068,1),(b206,1),(b793,1),(b2155,1),(b150,1),(b2260,1),(b477,1),(b151,1),(b2511,1),(b1081,1),(b3132,1),(b210,1),(b274,1),(b3133,1),(b155,1),(b1503,1),(b2261,1),(b82,1),(b280,1),(b2262,1),(b1768,1),(b90,1),(b1410,1),(b170,1),(b2656,1),(b1771,1),(b2161,1),(b2659,1),(b1390,1),(b1777,1),(b1087,1),(b2278,1)],9),
    ([(b0,179),(b1,58),(b2,25),(b3,23),(b4,12),(b5,10),(b6,6),(b7,11),(b8,4),(b9,5),(b10,2),(b11,5),(b56,3),(b12,3),(b15,4),(b93,2),(b16,3),(b50,1),(b18,2),(b19,1),(b20,1),(b21,1),(b23,2),(b24,1),(b25,1),(b359,3),(b288,1),(b86,1),(b126,1),(b30,1),(b138,1),(b315,1),(b299,1),(b33,1),(b726,1),(b242,2),(b129,1),(b67,1),(b366,1),(b590,2),(b375,1),(b39,1),(b416,1),(b1140,1),(b351,1),(b161,1),(b157,2),(b800,1),(b247,1),(b577,1),(b703,1),(b815,1),(b134,1),(b196,1),(b727,1),(b198,1),(b899,1),(b314,1),(b200,1),(b759,1),(b728,1),(b352,1),(b425,1),(b379,1),(b381,2),(b791,1),(b357,1),(b1089,1),(b55,1),(b574,1),(b508,1),(b606,1),(b729,1),(b745,1),(b823,1),(b3134,1),(b206,1),(b1421,1),(b1526,1),(b1779,1),(b155,1),(b799,1),(b3064,1),(b2512,1),(b82,1),(b2279,1),(b158,1),(b395,1),(b832,1),(b732,1),(b1531,1),(b163,1),(b1410,1),(b2166,1),(b1784,1),(b3138,1),(b2666,1),(b738,1),(b2283,1),(b3141,1),(b1107,1),(b1789,1),(b2290,1)],9),
    ([(b0,159),(b1,67),(b2,30),(b3,17),(b4,19),(b5,13),(b6,6),(b7,12),(b8,6),(b9,4),(b10,9),(b11,6),(b56,5),(b12,4),(b13,1),(b15,3),(b93,2),(b16,2),(b50,2),(b19,1),(b20,1),(b21,2),(b22,2),(b23,1),(b24,1),(b25,2),(b26,1),(b176,1),(b94,1),(b41,3),(b227,1),(b29,1),(b315,1),(b32,1),(b87,1),(b33,1),(b305,1),(b34,3),(b726,1),(b191,1),(b36,1),(b129,1),(b37,1),(b499,1),(b65,1),(b243,1),(b308,1),(b289,1),(b161,1),(b369,1),(b480,1),(b195,1),(b278,1),(b739,1),(b466,1),(b419,1),(b134,2),(b636,2),(b421,1),(b526,1),(b557,1),(b937,1),(b1532,1),(b1426,1),(b849,1),(b1790,1),(b51,1),(b1113,1),(b604,1),(b742,1),(b850,1),(b1911,1),(b55,1),(b2896,1),(b3142,1),(b204,1),(b1159,1),(b1214,1),(b3068,1),(b609,1),(b1421,1),(b1525,1),(b210,1),(b155,1),(b2514,1),(b1793,1),(b862,1),(b2180,1),(b3143,1),(b1794,1),(b214,1),(b2292,1),(b1527,1),(b217,1),(b1528,1),(b622,1),(b751,1),(b1453,1),(b2678,1),(b521,1),(b2299,1),(b1797,1),(b2303,1),(b1131,1),(b529,1)],9),
    ([(b0,201),(b1,48),(b2,23),(b3,21),(b4,13),(b5,10),(b6,4),(b7,8),(b8,3),(b9,3),(b10,9),(b11,3),(b56,4),(b12,3),(b13,1),(b14,2),(b47,3),(b15,3),(b93,2),(b16,1),(b17,1),(b18,3),(b20,3),(b71,1),(b121,1),(b21,1),(b22,2),(b24,1),(b25,2),(b27,1),(b28,1),(b122,1),(b30,2),(b237,1),(b31,1),(b124,1),(b32,1),(b292,2),(b33,1),(b726,1),(b179,1),(b242,1),(b36,1),(b366,1),(b258,2),(b485,1),(b39,2),(b416,1),(b321,1),(b351,1),(b195,1),(b246,1),(b698,1),(b311,1),(b132,1),(b642,1),(b637,1),(b312,1),(b249,1),(b45,2),(b135,1),(b1040,1),(b2523,1),(b1426,1),(b1309,1),(b52,1),(b641,1),(b1798,1),(b319,1),(b55,1),(b544,1),(b575,1),(b265,1),(b822,1),(b905,1),(b745,1),(b764,1),(b1348,1),(b1142,1),(b2195,1),(b2803,1),(b148,1),(b648,1),(b1144,1),(b1034,1),(b827,1),(b1533,1),(b2680,1),(b2316,1),(b876,1),(b1035,1),(b772,1),(b484,1),(b2645,1),(b2320,1),(b832,1),(b2682,1),(b588,1),(b776,1),(b552,1),(b1534,1),(b217,1),(b1149,1),(b556,1),(b2807,1),(b3144,1),(b2327,1),(b1475,1),(b2650,1),(b1046,1),(b1051,1),(b661,1)],9),
    ([(b0,211),(b1,70),(b2,37),(b3,28),(b4,13),(b5,8),(b6,2),(b7,4),(b8,7),(b9,4),(b10,4),(b11,2),(b56,1),(b12,3),(b13,1),(b14,4),(b47,1),(b15,1),(b16,2),(b50,2),(b17,1),(b19,1),(b121,1),(b22,1),(b23,1),(b24,1),(b25,1),(b26,1),(b359,1),(b288,1),(b86,1),(b41,1),(b237,1),(b31,1),(b315,1),(b299,1),(b305,3),(b34,2),(b726,1),(b179,1),(b35,1),(b129,1),(b37,1),(b67,1),(b366,1),(b489,1),(b407,1),(b38,1),(b40,1),(b416,2),(b65,1),(b1140,1),(b351,1),(b194,1),(b157,1),(b1154,1),(b131,1),(b195,1),(b566,1),(b466,1),(b43,1),(b638,1),(b569,1),(b816,1),(b45,1),(b1209,1),(b1536,1),(b602,1),(b374,1),(b1054,1),(b787,1),(b818,1),(b506,1),(b2693,1),(b744,1),(b820,1),(b941,1),(b265,1),(b904,1),(b1060,1),(b905,1),(b745,1),(b1158,1),(b204,1),(b764,1),(b61,1),(b329,1),(b1061,1),(b509,1),(b826,1),(b2652,1),(b2511,1),(b438,1),(b830,1),(b2356,1),(b76,1),(b1067,1),(b339,1),(b2357,1),(b859,1),(b862,1),(b1489,1),(b801,1),(b585,1),(b1121,1),(b613,1),(b1543,1),(b85,1),(b2654,1),(b1070,1),(b3147,1),(b697,1),(b3151,1),(b3152,1)],9),
    ([(b0,198),(b1,62),(b2,35),(b3,14),(b4,12),(b5,8),(b6,2),(b7,5),(b8,5),(b9,2),(b10,2),(b11,1),(b56,4),(b12,3),(b13,2),(b14,2),(b47,1),(b15,3),(b93,7),(b50,1),(b18,1),(b20,2),(b71,2),(b121,2),(b21,2),(b22,2),(b25,3),(b176,2),(b28,2),(b86,1),(b41,2),(b126,1),(b29,1),(b30,2),(b138,1),(b315,1),(b125,1),(b33,2),(b34,1),(b191,1),(b35,2),(b37,1),(b367,1),(b590,1),(b139,1),(b39,1),(b599,1),(b161,1),(b500,2),(b230,1),(b223,1),(b1280,1),(b247,1),(b516,1),(b420,1),(b373,1),(b249,1),(b1076,1),(b48,1),(b377,1),(b787,1),(b2661,1),(b319,1),(b141,1),(b2210,1),(b760,1),(b733,1),(b1115,1),(b504,1),(b145,1),(b1078,1),(b2305,1),(b941,1),(b821,1),(b745,1),(b1885,1),(b576,1),(b60,1),(b1080,1),(b851,1),(b477,1),(b509,1),(b2378,1),(b511,1),(b877,1),(b70,1),(b1886,1),(b1503,1),(b80,1),(b484,1),(b3153,1),(b158,1),(b1543,1),(b1123,1),(b1084,1),(b3154,1),(b515,1),(b3156,1),(b1605,1),(b3157,1),(b3161,1),(b2745,1),(b1606,1),(b2444,1),(b3162,1),(b2660,1)],9),
    ([(b0,174),(b1,61),(b2,36),(b3,26),(b4,13),(b5,10),(b6,6),(b7,8),(b8,2),(b9,2),(b10,5),(b11,7),(b56,1),(b12,3),(b13,3),(b14,4),(b15,4),(b93,3),(b50,2),(b17,2),(b18,2),(b121,1),(b21,1),(b22,1),(b23,1),(b24,3),(b26,1),(b27,1),(b359,1),(b89,1),(b86,1),(b41,1),(b126,1),(b315,1),(b32,2),(b446,1),(b33,1),(b34,1),(b726,1),(b129,1),(b590,1),(b499,1),(b416,1),(b65,1),(b157,1),(b369,1),(b370,1),(b131,1),(b516,1),(b466,3),(b83,1),(b196,1),(b420,1),(b899,1),(b537,1),(b45,1),(b881,1),(b48,1),(b374,1),(b200,1),(b786,1),(b539,1),(b318,1),(b540,1),(b201,1),(b1088,1),(b3163,1),(b380,1),(b506,1),(b430,1),(b1171,1),(b342,1),(b605,1),(b3164,1),(b508,1),(b904,1),(b1608,1),(b1090,1),(b1289,1),(b1610,1),(b2662,1),(b66,1),(b154,1),(b548,1),(b210,1),(b3165,1),(b748,1),(b859,1),(b3167,1),(b3168,1),(b158,1),(b2791,1),(b2665,1),(b1453,1),(b2455,1),(b3170,1),(b2669,1),(b2449,1),(b3172,1),(b927,1),(b2467,1)],9),
    ([(b0,184),(b1,44),(b2,38),(b3,23),(b4,13),(b5,10),(b6,7),(b7,12),(b8,5),(b9,3),(b10,1),(b11,4),(b56,3),(b12,6),(b13,3),(b15,1),(b93,3),(b16,2),(b50,1),(b17,1),(b18,2),(b19,1),(b20,1),(b71,1),(b121,2),(b22,2),(b24,2),(b25,3),(b26,1),(b27,1),(b359,2),(b86,1),(b41,1),(b29,1),(b138,1),(b190,1),(b365,1),(b34,1),(b336,1),(b242,1),(b191,2),(b36,1),(b275,1),(b37,1),(b367,1),(b590,1),(b375,1),(b38,1),(b39,1),(b65,1),(b243,1),(b1140,1),(b500,1),(b635,1),(b149,1),(b195,1),(b110,1),(b642,1),(b568,1),(b420,1),(b784,1),(b1075,1),(b249,2),(b881,1),(b1897,1),(b2670,1),(b760,1),(b1607,1),(b3173,1),(b1287,1),(b2671,1),(b1619,1),(b2469,1),(b204,1),(b1159,1),(b3174,1),(b329,1),(b2792,1),(b765,1),(b436,1),(b509,1),(b1611,1),(b3175,1),(b440,1),(b210,1),(b1543,1),(b1901,1),(b1612,1),(b217,1),(b445,1),(b3177,1),(b3179,1),(b1475,1),(b2676,1),(b3138,1),(b1618,1),(b2453,1),(b2474,1),(b965,1),(b3141,1),(b2483,1),(b2487,1),(b464,1)],9),
    ([(b0,198),(b1,66),(b2,32),(b3,18),(b4,8),(b5,14),(b6,4),(b7,9),(b8,5),(b9,6),(b10,6),(b11,1),(b56,3),(b12,4),(b14,2),(b47,1),(b16,1),(b50,1),(b17,2),(b18,1),(b20,1),(b71,2),(b121,3),(b23,1),(b25,1),(b26,1),(b41,4),(b227,1),(b122,2),(b30,1),(b31,1),(b124,1),(b299,1),(b33,1),(b242,2),(b193,1),(b191,1),(b129,2),(b37,1),(b67,1),(b368,2),(b590,1),(b139,1),(b40,1),(b416,1),(b321,1),(b1419,1),(b369,1),(b195,1),(b577,1),(b467,1),(b134,1),(b636,1),(b1535,1),(b687,1),(b2488,1),(b557,1),(b48,1),(b786,1),(b377,1),(b1701,1),(b1112,1),(b253,1),(b201,1),(b1211,1),(b425,1),(b1277,1),(b319,1),(b381,1),(b761,1),(b2679,1),(b470,1),(b472,1),(b1171,1),(b774,1),(b3142,1),(b974,1),(b265,1),(b976,1),(b204,1),(b2490,1),(b1358,1),(b2803,1),(b333,1),(b509,1),(b3180,1),(b2492,1),(b3181,1),(b769,1),(b2471,1),(b1489,1),(b1537,1),(b1543,1),(b3143,1),(b3183,1),(b2495,1),(b2807,1),(b622,1),(b169,1),(b2499,1),(b1623,1),(b2502,1),(b1663,1),(b1864,1),(b498,1),(b1872,1)],9)]
    741 3034983891656291849456758189127436362665839289099950000336736037623294693687039528805433811970982359900988418316368800336005039069081095077197544680405500083468983269609348484770069724493435457840115721352136807736807330543440375624277725416035124298957114520096408636866226468680734122700438993503400494336624564814685974558355398314473225168036514036492267837251858033761648448028730115855460584011769531729219483029621054244377457369627931221298751046343120922996578795617418960361982218131800340049914669534121816098455124745201649874346543301933899848434993527677250547736180849472575521021489458222214083824844800000000000000000000000000 751 10735995917751268442423298771828958848467045021691264961820452856259073218288530583516208812291622769809914262458300095911878774394380943169736166209281779476562561828288992242431812514056251272384685780069113822887364272558246227339915148038579377938910126254030154914559560384272740056064035996289995253115765488211258791474291970762741183795621357077500872885200473858647981417616671314754783680861123395003292850010797448943910155851549946534493367203970429094531164416644763024513200097819793135826291392673491551916509233428476234088818473871952204981131959786913734068259555782295157111258688965862368477184000000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass751 : Run 751 10735995917751268442423298771828958848467045021691264961820452856259073218288530583516208812291622769809914262458300095911878774394380943169736166209281779476562561828288992242431812514056251272384685780069113822887364272558246227339915148038579377938910126254030154914559560384272740056064035996289995253115765488211258791474291970762741183795621357077500872885200473858647981417616671314754783680861123395003292850010797448943910155851549946534493367203970429094531164416644763024513200097819793135826291392673491551916509233428476234088818473871952204981131959786913734068259555782295157111258688965862368477184000000000000000000000000000000000000000 761 37147453943985383687495201105493378313140870850394708422598566456352244382156170332072497623713198666902467518075069925927988228281832851567178381996115260401611142380534636858988640064411564309801180539048673055189785008101034463477224124930289992438885116679457924137483606182196579555436411579438980011314688719846086410189869508178522682526117623071945226020695225089611299257790605379053974599419361307605370618277046234845025747284864349946092063249680861233698409556161501019919686084514314080619903072981293781577391219620224588007503978359482404237790165896125594476098317409223845116160936315136105231407043942671338560290816000000000000000000000000000 :=
  sound [
    ([(b0,182),(b1,52),(b2,39),(b3,24),(b4,7),(b5,8),(b6,1),(b7,11),(b8,5),(b9,2),(b10,5),(b11,1),(b56,3),(b12,3),(b13,2),(b15,2),(b93,2),(b16,2),(b50,2),(b17,1),(b19,2),(b20,3),(b121,2),(b21,1),(b23,2),(b24,1),(b26,1),(b27,1),(b176,1),(b28,1),(b288,2),(b41,1),(b122,1),(b29,1),(b32,1),(b87,2),(b179,1),(b336,1),(b36,1),(b129,1),(b37,1),(b367,1),(b258,1),(b65,1),(b1140,1),(b351,1),(b500,1),(b1012,1),(b1545,1),(b480,1),(b635,1),(b310,1),(b247,1),(b645,1),(b418,1),(b1209,1),(b785,1),(b682,1),(b1155,1),(b48,1),(b422,1),(b1286,1),(b374,1),(b2154,1),(b641,1),(b1873,1),(b1247,1),(b1911,1),(b342,1),(b2503,1),(b606,1),(b3184,1),(b330,1),(b648,1),(b510,1),(b438,1),(b1252,1),(b1801,1),(b1673,1),(b1503,1),(b1540,1),(b212,1),(b395,1),(b1638,1),(b1675,1),(b832,1),(b486,1),(b3185,1),(b1095,1),(b2506,1),(b170,1),(b2455,1),(b693,1),(b1804,1),(b455,1),(b1877,1),(b1807,1),(b535,1),(b1883,1),(b2467,1)],9),
    ([(b0,173),(b1,54),(b2,28),(b3,34),(b4,10),(b5,13),(b6,5),(b7,10),(b8,5),(b9,4),(b10,5),(b11,5),(b56,2),(b12,1),(b13,1),(b14,3),(b47,1),(b15,3),(b93,2),(b16,1),(b17,3),(b18,1),(b19,1),(b20,1),(b71,3),(b21,2),(b24,1),(b288,2),(b94,2),(b41,1),(b126,1),(b315,1),(b292,1),(b33,1),(b305,2),(b34,2),(b191,1),(b275,1),(b407,1),(b485,1),(b465,1),(b369,1),(b480,1),(b1813,1),(b516,1),(b566,1),(b278,2),(b739,1),(b83,1),(b419,1),(b420,1),(b198,1),(b536,1),(b249,1),(b1333,1),(b539,1),(b1893,1),(b3186,1),(b201,1),(b319,1),(b146,1),(b256,1),(b1644,1),(b507,1),(b705,1),(b2469,1),(b1542,1),(b1270,1),(b823,1),(b206,1),(b476,1),(b1262,1),(b477,1),(b2031,1),(b1817,1),(b269,1),(b1818,1),(b862,1),(b1120,1),(b1819,1),(b158,1),(b1888,1),(b1696,1),(b716,1),(b1823,1),(b1892,1),(b2474,1),(b1896,1),(b565,1),(b1390,1),(b2040,1),(b2483,1),(b1275,1),(b2487,1),(b2048,1)],9),
    ([(b0,232),(b1,55),(b2,17),(b3,29),(b4,14),(b5,9),(b6,8),(b7,4),(b8,4),(b9,7),(b10,4),(b11,2),(b56,1),(b12,2),(b13,3),(b14,3),(b47,2),(b15,1),(b93,3),(b16,1),(b17,1),(b20,2),(b71,1),(b121,1),(b22,2),(b24,1),(b27,1),(b359,1),(b28,1),(b41,2),(b122,1),(b30,1),(b123,1),(b315,1),(b32,1),(b446,1),(b125,1),(b292,1),(b33,1),(b34,1),(b36,1),(b275,1),(b375,1),(b555,1),(b38,1),(b278,1),(b81,1),(b467,1),(b421,1),(b224,1),(b312,1),(b45,1),(b2488,1),(b314,1),(b1155,1),(b1276,1),(b374,1),(b539,1),(b423,1),(b352,1),(b1156,1),(b1544,1),(b379,1),(b1321,1),(b141,1),(b850,1),(b320,1),(b774,1),(b508,1),(b1697,1),(b266,1),(b2490,1),(b1835,1),(b1348,1),(b2050,1),(b1032,1),(b207,1),(b1899,1),(b580,1),(b2051,1),(b2492,1),(b1526,1),(b1836,1),(b210,1),(b1279,1),(b723,1),(b2058,1),(b1837,1),(b484,1),(b281,1),(b1900,1),(b803,1),(b588,1),(b2062,1),(b596,1),(b1531,1),(b2495,1),(b1283,1),(b1410,1),(b2499,1),(b3188,1),(b2065,1),(b3190,1),(b2502,1),(b1168,1),(b233,1),(b459,1),(b1169,1)],9),
    ([(b0,214),(b1,74),(b2,32),(b3,23),(b4,13),(b5,8),(b6,8),(b7,10),(b8,3),(b9,2),(b10,7),(b56,4),(b12,4),(b13,4),(b93,1),(b16,1),(b17,2),(b18,2),(b19,1),(b21,1),(b22,1),(b23,1),(b24,1),(b25,1),(b27,2),(b176,1),(b94,1),(b126,1),(b122,1),(b30,1),(b32,2),(b87,1),(b125,2),(b292,1),(b33,1),(b242,1),(b193,1),(b191,1),(b67,1),(b366,1),(b590,1),(b598,1),(b375,1),(b39,1),(b416,1),(b308,1),(b351,1),(b161,1),(b1012,1),(b1545,1),(b480,1),(b370,1),(b247,1),(b645,1),(b466,1),(b467,1),(b420,1),(b637,1),(b719,1),(b1854,1),(b1155,2),(b1532,1),(b316,1),(b49,1),(b1333,1),(b200,1),(b317,1),(b2154,1),(b539,1),(b318,1),(b52,1),(b1347,1),(b380,1),(b506,1),(b1174,1),(b2503,1),(b260,1),(b1059,1),(b475,1),(b745,1),(b326,1),(b1902,1),(b330,1),(b825,1),(b1421,1),(b2068,1),(b548,1),(b155,1),(b1005,1),(b482,1),(b2069,1),(b483,1),(b277,1),(b82,1),(b613,1),(b3191,1),(b3071,1),(b619,1),(b88,1),(b2071,1),(b90,1),(b2506,1),(b3193,1),(b492,1),(b1193,1),(b2082,1)],9),
    ([(b0,208),(b1,72),(b2,25),(b3,17),(b4,15),(b5,11),(b6,5),(b7,9),(b8,11),(b9,3),(b10,4),(b11,3),(b56,2),(b12,4),(b13,2),(b14,2),(b47,1),(b15,2),(b93,4),(b16,1),(b50,1),(b17,1),(b18,1),(b71,1),(b22,3),(b23,1),(b26,1),(b176,2),(b28,1),(b288,1),(b94,1),(b86,1),(b41,1),(b126,1),(b227,2),(b122,1),(b29,1),(b123,1),(b315,1),(b292,1),(b33,1),(b365,1),(b34,1),(b726,1),(b191,1),(b275,1),(b129,2),(b366,1),(b367,1),(b368,1),(b228,1),(b258,1),(b375,1),(b499,1),(b39,1),(b40,1),(b65,1),(b500,1),(b284,1),(b467,1),(b419,1),(b134,2),(b568,1),(b501,1),(b687,1),(b46,1),(b502,1),(b1426,1),(b1077,1),(b503,1),(b423,1),(b1798,1),(b1277,1),(b55,1),(b676,1),(b2083,1),(b2468,1),(b1758,1),(b203,1),(b644,1),(b3076,1),(b509,1),(b2084,1),(b1526,1),(b3194,1),(b678,1),(b3195,1),(b859,1),(b3198,1),(b82,1),(b158,1),(b1543,1),(b1765,1),(b832,1),(b486,1),(b1531,1),(b163,1),(b518,1),(b3032,1),(b693,1),(b3035,1),(b2477,1),(b1207,1),(b2086,1),(b3042,1),(b2094,1)],9),
    ([(b0,183),(b1,64),(b2,44),(b3,23),(b4,14),(b5,14),(b6,4),(b7,6),(b8,7),(b9,1),(b10,1),(b11,4),(b56,2),(b12,2),(b13,2),(b14,4),(b47,1),(b15,4),(b93,1),(b17,2),(b18,1),(b19,2),(b20,1),(b121,1),(b22,1),(b23,1),(b25,2),(b26,3),(b359,1),(b176,1),(b28,1),(b94,1),(b41,1),(b122,1),(b29,1),(b30,1),(b31,1),(b299,1),(b125,1),(b292,1),(b33,1),(b34,1),(b35,1),(b127,1),(b129,1),(b67,1),(b228,1),(b161,1),(b223,1),(b247,1),(b642,1),(b466,1),(b134,1),(b568,1),(b501,1),(b312,1),(b313,1),(b2747,1),(b48,1),(b422,1),(b1532,1),(b1286,1),(b49,1),(b1189,1),(b1212,1),(b3045,1),(b2489,1),(b604,1),(b146,1),(b3199,1),(b3200,1),(b507,1),(b3201,1),(b745,1),(b546,1),(b3202,1),(b2095,1),(b1303,1),(b433,1),(b609,1),(b510,1),(b2680,1),(b2097,1),(b876,1),(b210,1),(b3047,1),(b393,1),(b862,1),(b2099,1),(b214,1),(b832,1),(b897,1),(b2100,1),(b622,1),(b1219,1),(b716,1),(b3204,1),(b3050,1),(b2500,1),(b3053,1),(b3206,1),(b3209,1),(b3214,1),(b2106,1),(b3221,1)],9),
    ([(b0,192),(b1,46),(b2,34),(b3,25),(b4,11),(b5,5),(b6,6),(b7,9),(b8,5),(b10,4),(b11,2),(b56,2),(b12,4),(b13,4),(b14,3),(b15,2),(b16,1),(b50,1),(b17,2),(b18,1),(b22,2),(b24,2),(b25,3),(b359,1),(b176,1),(b288,1),(b41,2),(b227,2),(b122,1),(b29,1),(b30,2),(b31,1),(b315,1),(b32,1),(b446,1),(b190,1),(b726,1),(b242,1),(b129,1),(b366,1),(b38,1),(b39,1),(b465,1),(b416,1),(b65,1),(b308,1),(b351,1),(b245,1),(b370,1),(b246,1),(b516,1),(b567,1),(b73,1),(b467,1),(b419,1),(b134,1),(b637,1),(b536,1),(b224,1),(b2107,1),(b312,1),(b816,1),(b2108,1),(b538,1),(b3222,1),(b52,1),(b641,1),(b425,1),(b658,1),(b1247,1),(b760,1),(b256,1),(b3223,1),(b1312,1),(b58,1),(b905,1),(b1159,1),(b3224,1),(b61,1),(b2109,1),(b330,1),(b648,1),(b268,1),(b2492,1),(b438,1),(b3225,1),(b877,1),(b1252,1),(b3056,1),(b3226,1),(b1118,1),(b723,1),(b1226,1),(b862,1),(b549,1),(b3228,1),(b1122,1),(b1227,1),(b3058,1),(b2112,1),(b90,1),(b3230,1),(b3231,1),(b3233,1),(b3235,1),(b2508,1),(b3062,1),(b3237,1),(b1232,1),(b2119,1),(b2120,1)],9),
    ([(b0,175),(b1,67),(b2,22),(b3,18),(b4,12),(b5,18),(b7,3),(b8,3),(b10,2),(b11,2),(b56,3),(b12,4),(b13,4),(b14,3),(b47,1),(b15,2),(b93,4),(b16,4),(b17,3),(b18,2),(b19,3),(b20,1),(b22,2),(b23,1),(b24,1),(b25,1),(b26,1),(b27,3),(b359,1),(b176,2),(b28,1),(b86,1),(b126,1),(b252,1),(b122,1),(b29,1),(b30,1),(b237,1),(b31,1),(b125,1),(b292,1),(b305,1),(b34,2),(b179,1),(b193,1),(b366,1),(b307,1),(b416,1),(b65,2),(b308,1),(b370,1),(b247,1),(b739,1),(b143,1),(b2170,1),(b83,1),(b197,1),(b1943,1),(b956,1),(b1233,1),(b899,1),(b1234,1),(b312,1),(b313,1),(b314,1),(b422,1),(b786,1),(b1246,1),(b1235,1),(b381,2),(b3238,1),(b3239,1),(b1171,1),(b941,1),(b3240,1),(b763,1),(b2503,1),(b325,1),(b203,1),(b904,1),(b745,1),(b59,1),(b205,1),(b1236,1),(b2510,1),(b1262,1),(b477,1),(b3063,1),(b3241,1),(b582,1),(b2121,1),(b3066,1),(b832,1),(b3243,1),(b215,1),(b3245,1),(b3079,1),(b217,1),(b1259,1),(b220,1),(b163,1),(b2124,1),(b734,1),(b3067,1),(b1244,1),(b735,1),(b2128,1),(b2132,1),(b3083,1),(b3091,1)],9),
    ([(b0,195),(b1,64),(b2,34),(b3,16),(b4,10),(b5,7),(b6,8),(b7,9),(b8,8),(b9,4),(b10,5),(b11,1),(b56,1),(b12,1),(b13,3),(b14,2),(b47,1),(b93,1),(b16,1),(b17,2),(b18,2),(b19,2),(b20,3),(b71,1),(b121,2),(b24,2),(b25,1),(b26,1),(b28,1),(b94,1),(b41,2),(b126,1),(b29,1),(b30,1),(b237,1),(b31,1),(b123,2),(b315,1),(b124,2),(b87,1),(b125,1),(b33,3),(b305,1),(b34,1),(b336,1),(b242,1),(b191,1),(b275,3),(b37,1),(b366,1),(b39,1),(b465,1),(b40,1),(b416,1),(b192,1),(b1140,1),(b295,1),(b665,1),(b244,2),(b500,1),(b671,1),(b223,1),(b739,1),(b132,1),(b466,2),(b600,1),(b135,1),(b740,1),(b570,1),(b402,1),(b49,1),(b423,1),(b1245,1),(b789,1),(b141,1),(b743,1),(b257,1),(b384,1),(b763,1),(b605,1),(b508,1),(b265,2),(b203,1),(b1303,1),(b148,1),(b3069,1),(b3094,1),(b747,1),(b272,1),(b1999,1),(b862,1),(b2645,1),(b2144,1),(b286,1),(b214,1),(b832,1),(b3247,1),(b2147,1),(b2000,1),(b2650,1),(b1909,1),(b1453,1),(b2005,1),(b294,1),(b455,1),(b3249,1),(b2152,1),(b3100,1),(b3111,1)],9),
    ([(b0,172),(b1,57),(b2,28),(b3,24),(b4,14),(b5,7),(b6,12),(b7,8),(b8,7),(b9,3),(b10,2),(b12,7),(b13,3),(b14,2),(b47,2),(b15,1),(b93,1),(b16,2),(b50,1),(b17,3),(b18,1),(b71,3),(b121,1),(b21,1),(b22,1),(b23,1),(b24,2),(b25,2),(b26,1),(b27,1),(b359,1),(b176,4),(b28,1),(b252,1),(b122,1),(b29,3),(b30,2),(b87,1),(b33,2),(b34,1),(b191,2),(b127,1),(b129,1),(b192,1),(b308,1),(b194,1),(b1636,1),(b246,1),(b247,1),(b566,1),(b278,1),(b42,1),(b2380,1),(b2200,1),(b1854,1),(b48,1),(b422,1),(b2153,1),(b49,1),(b200,1),(b201,1),(b1246,1),(b1722,1),(b426,1),(b789,1),(b381,1),(b429,1),(b256,1),(b430,1),(b1312,1),(b1296,1),(b474,1),(b3112,1),(b3250,1),(b266,1),(b59,1),(b476,1),(b2155,1),(b2652,1),(b2006,1),(b2007,1),(b3115,1),(b582,1),(b862,1),(b341,1),(b484,1),(b549,1),(b3251,1),(b82,1),(b3253,1),(b281,1),(b1227,1),(b2407,1),(b3254,1),(b1259,1),(b2654,1),(b349,1),(b1475,1),(b1299,1),(b2769,1),(b2161,1),(b3123,1),(b3125,1),(b2770,1),(b1805,1),(b2772,1),(b1232,1)],9)]
    751 10735995917751268442423298771828958848467045021691264961820452856259073218288530583516208812291622769809914262458300095911878774394380943169736166209281779476562561828288992242431812514056251272384685780069113822887364272558246227339915148038579377938910126254030154914559560384272740056064035996289995253115765488211258791474291970762741183795621357077500872885200473858647981417616671314754783680861123395003292850010797448943910155851549946534493367203970429094531164416644763024513200097819793135826291392673491551916509233428476234088818473871952204981131959786913734068259555782295157111258688965862368477184000000000000000000000000000000000000000 761 37147453943985383687495201105493378313140870850394708422598566456352244382156170332072497623713198666902467518075069925927988228281832851567178381996115260401611142380534636858988640064411564309801180539048673055189785008101034463477224124930289992438885116679457924137483606182196579555436411579438980011314688719846086410189869508178522682526117623071945226020695225089611299257790605379053974599419361307605370618277046234845025747284864349946092063249680861233698409556161501019919686084514314080619903072981293781577391219620224588007503978359482404237790165896125594476098317409223845116160936315136105231407043942671338560290816000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass761 : Run 761 37147453943985383687495201105493378313140870850394708422598566456352244382156170332072497623713198666902467518075069925927988228281832851567178381996115260401611142380534636858988640064411564309801180539048673055189785008101034463477224124930289992438885116679457924137483606182196579555436411579438980011314688719846086410189869508178522682526117623071945226020695225089611299257790605379053974599419361307605370618277046234845025747284864349946092063249680861233698409556161501019919686084514314080619903072981293781577391219620224588007503978359482404237790165896125594476098317409223845116160936315136105231407043942671338560290816000000000000000000000000000 771 175523360124125307812276269565317591720233444299071799829054219154666747860740219272277432519543441322340935044569071906471075999309140494931953101232775298605858680572735827279980671772317834729653869714849530794579651302776260525687408137945123496086803745994485262587995455806367663407197823024162727693519512964128100299912673584269723813209719306667906171306142026653373822422088222732746356944775109756352788307482481742901825891328087534577025633126873500937417622068269137980672652963346500675169792327702451464502067478180357344889451390013692959354682660447868941302425492154518294958585685915236778320686355955655247920139439641534136320000000000000000000000000 :=
  sound [
    ([(b0,188),(b1,53),(b2,27),(b3,12),(b4,17),(b5,9),(b6,14),(b7,11),(b8,5),(b9,1),(b10,3),(b11,6),(b56,3),(b12,2),(b13,3),(b14,3),(b47,3),(b16,2),(b50,2),(b17,2),(b18,1),(b121,2),(b22,1),(b23,1),(b24,1),(b26,1),(b176,1),(b28,1),(b89,1),(b126,1),(b227,2),(b252,1),(b29,1),(b30,1),(b237,1),(b123,1),(b124,1),(b87,1),(b34,1),(b179,1),(b129,1),(b67,1),(b590,2),(b375,1),(b485,1),(b38,2),(b39,1),(b465,1),(b40,2),(b295,1),(b157,1),(b149,1),(b370,1),(b195,1),(b847,1),(b134,1),(b1234,1),(b314,1),(b817,1),(b1333,1),(b317,2),(b539,1),(b376,1),(b423,1),(b52,1),(b1112,1),(b1347,1),(b2661,1),(b1321,1),(b319,1),(b380,1),(b1235,1),(b381,1),(b3126,1),(b1397,1),(b506,1),(b2305,1),(b1595,1),(b474,1),(b904,1),(b905,1),(b326,1),(b3128,1),(b3255,1),(b1399,1),(b329,1),(b207,1),(b2774,1),(b877,1),(b2415,1),(b1965,1),(b582,1),(b2776,1),(b1489,1),(b2404,1),(b2405,1),(b1402,1),(b405,1),(b1404,1),(b3257,1),(b90,1),(b1305,1),(b1244,1),(b2166,1),(b1975,1),(b3131,1),(b1829,1),(b233,1),(b1390,1),(b2412,1),(b2414,1)],9),
    ([(b0,185),(b1,80),(b2,21),(b3,30),(b4,9),(b5,14),(b6,9),(b7,10),(b8,6),(b9,11),(b10,2),(b11,4),(b56,1),(b12,5),(b13,1),(b14,2),(b15,3),(b16,2),(b50,2),(b17,2),(b18,2),(b20,1),(b121,2),(b22,4),(b24,4),(b26,2),(b359,1),(b28,1),(b94,1),(b86,1),(b41,2),(b227,1),(b29,1),(b30,1),(b123,1),(b87,1),(b125,2),(b33,1),(b726,1),(b191,1),(b367,3),(b590,1),(b375,1),(b65,1),(b295,2),(b665,1),(b308,1),(b245,1),(b1419,1),(b369,1),(b480,1),(b224,1),(b899,1),(b816,1),(b313,1),(b249,1),(b937,1),(b316,1),(b1333,1),(b374,1),(b377,1),(b318,1),(b1245,1),(b201,1),(b319,1),(b2504,1),(b1380,1),(b1036,1),(b382,1),(b941,1),(b260,1),(b385,1),(b59,1),(b386,1),(b330,1),(b3258,1),(b2427,1),(b2788,1),(b438,1),(b1415,1),(b1423,1),(b444,1),(b3133,1),(b1503,1),(b2796,1),(b2416,1),(b2512,1),(b1414,1),(b277,1),(b2227,1),(b2180,1),(b395,1),(b1838,1),(b1425,1),(b1314,1),(b2418,1),(b1149,1),(b2421,1),(b163,1),(b1383,1),(b1410,1),(b3259,1),(b735,1),(b2425,1),(b2237,1)],9),
    ([(b0,156),(b1,55),(b2,29),(b3,18),(b4,13),(b5,12),(b6,4),(b7,4),(b8,6),(b9,3),(b10,4),(b11,3),(b56,2),(b12,2),(b13,6),(b14,3),(b15,2),(b93,5),(b16,2),(b50,1),(b17,3),(b18,1),(b19,1),(b20,3),(b71,2),(b121,1),(b22,3),(b24,1),(b27,2),(b359,1),(b28,1),(b288,1),(b41,1),(b126,2),(b30,1),(b237,1),(b306,1),(b124,1),(b87,1),(b63,1),(b305,1),(b365,1),(b34,2),(b179,2),(b191,1),(b36,1),(b129,1),(b67,1),(b367,1),(b228,1),(b489,1),(b485,2),(b192,1),(b308,1),(b671,1),(b284,1),(b369,2),(b800,2),(b417,1),(b703,1),(b419,1),(b420,1),(b373,1),(b249,1),(b45,1),(b374,1),(b1054,1),(b52,1),(b201,1),(b1698,1),(b3260,1),(b425,1),(b1247,1),(b319,1),(b469,1),(b1396,1),(b382,1),(b1322,1),(b431,1),(b473,1),(b575,1),(b1158,1),(b3261,1),(b1398,1),(b1850,1),(b1224,1),(b1429,1),(b2195,1),(b330,1),(b477,1),(b1421,1),(b438,1),(b1526,1),(b747,1),(b1252,1),(b2805,1),(b2514,1),(b2428,1),(b1699,1),(b3263,1),(b214,1),(b776,1),(b486,1),(b1531,1),(b2782,1),(b2860,1),(b777,1),(b778,1),(b2862,1),(b2430,1),(b1703,1),(b2869,1),(b1857,1),(b2244,1)],9),
    ([(b0,208),(b1,46),(b2,31),(b3,19),(b4,4),(b5,13),(b6,6),(b7,6),(b8,3),(b9,2),(b10,7),(b11,2),(b56,3),(b12,4),(b13,3),(b14,4),(b47,1),(b15,2),(b16,2),(b17,2),(b18,1),(b19,2),(b20,1),(b22,1),(b25,1),(b26,2),(b27,1),(b176,1),(b28,2),(b94,1),(b86,2),(b41,2),(b126,1),(b227,1),(b122,1),(b29,2),(b30,1),(b237,1),(b31,2),(b125,1),(b190,1),(b292,1),(b128,1),(b37,1),(b67,1),(b590,1),(b228,1),(b258,1),(b499,2),(b485,1),(b39,1),(b308,1),(b161,1),(b157,1),(b417,1),(b662,1),(b246,1),(b247,1),(b566,1),(b736,1),(b418,1),(b466,1),(b83,1),(b420,1),(b1294,1),(b1052,1),(b312,1),(b816,1),(b602,1),(b1532,1),(b1426,1),(b1333,1),(b374,1),(b423,1),(b2783,1),(b1858,1),(b541,1),(b1166,1),(b931,1),(b468,1),(b319,1),(b141,1),(b819,1),(b507,1),(b1420,1),(b342,1),(b508,1),(b2786,1),(b1538,1),(b475,1),(b745,1),(b2812,1),(b2871,1),(b2431,1),(b1262,1),(b477,1),(b509,1),(b3264,1),(b438,1),(b2875,1),(b274,1),(b482,1),(b1705,1),(b483,1),(b801,1),(b2432,1),(b1543,1),(b280,1),(b803,1),(b776,1),(b1326,1),(b1178,1),(b1707,1),(b1860,1),(b1182,1),(b1185,1),(b455,1),(b2881,1),(b1188,1),(b2252,1)],9),
    ([(b0,206),(b1,71),(b2,27),(b3,31),(b4,9),(b5,13),(b6,8),(b7,4),(b8,4),(b9,8),(b10,1),(b11,6),(b56,3),(b12,5),(b13,3),(b14,1),(b47,1),(b15,2),(b93,4),(b16,1),(b50,1),(b17,3),(b18,1),(b19,2),(b20,4),(b71,1),(b121,2),(b22,2),(b25,2),(b26,2),(b27,1),(b28,1),(b41,2),(b126,1),(b29,1),(b30,2),(b237,1),(b31,2),(b138,1),(b315,1),(b125,1),(b63,1),(b305,1),(b726,1),(b191,1),(b35,1),(b275,1),(b129,1),(b366,1),(b228,1),(b38,1),(b39,1),(b289,1),(b245,2),(b278,1),(b567,1),(b879,1),(b467,1),(b197,1),(b420,1),(b1713,1),(b224,1),(b48,1),(b502,1),(b374,1),(b798,1),(b200,1),(b503,1),(b539,1),(b423,1),(b52,1),(b202,1),(b873,1),(b319,1),(b760,1),(b256,1),(b430,1),(b2882,1),(b1714,1),(b821,1),(b508,1),(b432,1),(b205,1),(b1348,1),(b2255,1),(b476,1),(b825,1),(b477,1),(b268,1),(b1715,1),(b2438,1),(b393,1),(b801,1),(b832,1),(b1876,1),(b215,1),(b588,1),(b1198,1),(b1338,1),(b1199,1),(b1202,1),(b217,1),(b2889,1),(b1614,1),(b220,1),(b1205,1),(b2259,1),(b3206,1),(b3209,1),(b3221,1)],9),
    ([(b0,203),(b1,57),(b2,21),(b3,14),(b4,10),(b5,11),(b6,8),(b7,4),(b8,3),(b9,6),(b10,2),(b11,3),(b56,3),(b12,3),(b13,2),(b14,2),(b15,2),(b93,2),(b16,1),(b50,3),(b17,2),(b20,2),(b121,1),(b22,2),(b23,2),(b24,1),(b25,1),(b26,1),(b27,2),(b176,1),(b28,2),(b86,1),(b41,1),(b227,1),(b122,2),(b30,1),(b31,2),(b32,1),(b125,1),(b33,1),(b242,1),(b127,2),(b590,1),(b375,1),(b139,1),(b416,1),(b243,1),(b308,1),(b244,1),(b284,1),(b369,1),(b223,1),(b149,1),(b247,1),(b703,1),(b73,1),(b346,1),(b134,1),(b420,1),(b956,1),(b639,1),(b314,1),(b250,1),(b601,1),(b374,1),(b786,1),(b423,1),(b52,1),(b1210,1),(b201,1),(b1211,1),(b1717,1),(b573,1),(b256,1),(b821,1),(b508,1),(b325,1),(b3223,1),(b575,1),(b265,1),(b58,1),(b1213,1),(b2245,1),(b904,1),(b905,1),(b59,1),(b1348,1),(b3224,1),(b1303,1),(b2246,1),(b3265,1),(b2492,1),(b272,1),(b651,1),(b1118,1),(b1344,1),(b1547,1),(b155,1),(b1038,1),(b2220,1),(b862,1),(b82,1),(b613,1),(b1620,1),(b1887,1),(b286,1),(b588,1),(b1149,1),(b1383,1),(b3266,1),(b3233,1),(b3235,1),(b3267,1),(b3237,1),(b2224,1),(b2266,1),(b3270,1),(b1133,1),(b3274,1)],9),
    ([(b0,241),(b1,71),(b2,24),(b3,25),(b4,11),(b5,11),(b6,3),(b7,10),(b8,9),(b9,3),(b10,5),(b11,3),(b56,2),(b12,3),(b13,2),(b14,1),(b47,4),(b15,3),(b93,2),(b16,1),(b17,1),(b18,1),(b20,3),(b71,1),(b121,1),(b22,1),(b23,1),(b24,1),(b26,3),(b176,2),(b28,1),(b94,1),(b86,1),(b41,2),(b252,1),(b30,2),(b237,1),(b31,1),(b124,1),(b33,2),(b365,2),(b34,2),(b179,1),(b336,1),(b191,1),(b36,1),(b129,2),(b67,1),(b309,1),(b590,1),(b598,1),(b499,2),(b307,1),(b38,1),(b416,1),(b321,1),(b65,1),(b500,1),(b131,1),(b247,1),(b698,1),(b278,1),(b2170,1),(b134,1),(b420,1),(b956,1),(b1040,1),(b314,1),(b3275,1),(b1536,1),(b602,1),(b539,1),(b234,1),(b571,1),(b318,1),(b1211,1),(b1041,1),(b1559,1),(b469,1),(b1396,1),(b1397,1),(b3276,1),(b3238,1),(b2724,1),(b2253,1),(b3239,1),(b55,1),(b430,1),(b941,1),(b2254,1),(b2503,1),(b1704,1),(b606,1),(b1312,1),(b2726,1),(b266,1),(b1158,1),(b1398,1),(b1001,1),(b433,1),(b1399,1),(b1898,1),(b1143,1),(b437,1),(b2225,1),(b3241,1),(b334,1),(b2814,1),(b3277,1),(b548,1),(b341,1),(b82,1),(b613,1),(b2228,1),(b281,1),(b1402,1),(b3245,1),(b486,1),(b1404,1),(b3278,1),(b1095,1),(b3281,1),(b2731,1),(b2280,1)],9),
    ([(b0,234),(b1,69),(b2,39),(b3,27),(b4,12),(b5,7),(b6,5),(b7,16),(b8,10),(b9,4),(b10,7),(b11,5),(b56,3),(b12,3),(b13,2),(b14,3),(b47,1),(b15,6),(b93,2),(b16,2),(b50,2),(b17,2),(b19,2),(b71,3),(b21,1),(b22,2),(b25,1),(b26,1),(b27,3),(b176,2),(b28,1),(b94,2),(b41,1),(b29,2),(b30,2),(b31,1),(b123,1),(b306,1),(b365,1),(b34,2),(b35,1),(b275,1),(b612,1),(b67,1),(b367,1),(b375,1),(b489,1),(b192,1),(b65,1),(b244,1),(b289,1),(b500,2),(b284,1),(b157,1),(b1419,1),(b369,1),(b149,1),(b110,1),(b566,1),(b466,1),(b143,1),(b134,1),(b568,1),(b1660,1),(b727,1),(b224,1),(b600,1),(b312,1),(b45,1),(b538,1),(b317,1),(b376,1),(b141,1),(b573,1),(b2238,1),(b507,1),(b1420,1),(b1030,1),(b265,1),(b58,1),(b1382,1),(b904,1),(b326,1),(b433,1),(b510,1),(b1423,1),(b1526,1),(b3282,1),(b155,1),(b3283,1),(b2220,1),(b1120,1),(b2737,1),(b1425,1),(b955,1),(b1531,1),(b3284,1),(b734,1),(b2296,1),(b735,1),(b2224,1),(b3290,1),(b3297,1)],9),
    ([(b0,149),(b1,56),(b2,24),(b3,24),(b4,10),(b5,11),(b6,7),(b7,9),(b8,6),(b9,4),(b10,6),(b11,5),(b56,1),(b12,4),(b13,3),(b14,1),(b15,3),(b93,2),(b16,2),(b17,2),(b121,1),(b22,2),(b23,1),(b24,1),(b27,1),(b28,1),(b41,1),(b122,1),(b29,1),(b31,2),(b123,1),(b138,1),(b315,1),(b125,1),(b33,1),(b305,3),(b191,1),(b36,2),(b127,1),(b129,1),(b366,1),(b368,2),(b309,1),(b590,1),(b598,1),(b485,2),(b39,2),(b416,1),(b321,1),(b65,1),(b161,1),(b245,1),(b671,1),(b194,1),(b131,1),(b247,1),(b466,3),(b467,1),(b536,1),(b224,1),(b249,1),(b740,1),(b1532,1),(b1476,1),(b200,1),(b1054,1),(b1485,1),(b379,1),(b1321,1),(b319,1),(b141,1),(b743,1),(b55,1),(b256,1),(b705,1),(b763,1),(b293,1),(b58,1),(b474,1),(b904,1),(b1429,1),(b1032,1),(b1289,1),(b3298,1),(b2225,1),(b747,1),(b484,1),(b2228,1),(b3300,1),(b2324,1),(b1490,1),(b3301,1),(b1696,1),(b1923,1),(b2656,1),(b1453,1),(b1784,1),(b2666,1),(b1924,1),(b2659,1),(b3305,1),(b3308,1),(b3311,1),(b3315,1),(b3318,1),(b1933,1)],9),
    ([(b0,173),(b1,68),(b2,27),(b3,23),(b4,12),(b5,10),(b6,5),(b7,4),(b8,6),(b9,5),(b10,10),(b11,4),(b56,4),(b12,4),(b13,4),(b14,2),(b15,5),(b93,3),(b16,3),(b50,2),(b17,2),(b20,2),(b71,2),(b21,1),(b23,1),(b24,1),(b25,1),(b27,1),(b176,2),(b28,2),(b288,1),(b41,4),(b126,1),(b227,1),(b29,2),(b31,2),(b123,1),(b138,1),(b306,2),(b32,1),(b190,2),(b34,1),(b726,1),(b612,1),(b67,1),(b590,1),(b555,1),(b39,1),(b416,2),(b65,1),(b1140,1),(b244,1),(b1482,1),(b247,1),(b44,1),(b249,1),(b45,1),(b314,1),(b570,1),(b422,1),(b1820,1),(b1333,2),(b374,1),(b200,1),(b539,1),(b759,1),(b1790,1),(b2543,1),(b541,1),(b789,1),(b319,1),(b357,1),(b506,1),(b2238,1),(b1059,1),(b1697,1),(b266,1),(b3174,1),(b433,1),(b3319,1),(b333,1),(b2350,1),(b547,1),(b74,1),(b77,1),(b1504,1),(b3064,1),(b484,1),(b281,1),(b1794,1),(b832,1),(b776,1),(b955,1),(b551,1),(b3320,1),(b3322,1),(b170,1),(b1475,1),(b92,1),(b3324,1),(b2678,1),(b3326,1),(b561,1),(b3329,1),(b1390,1),(b1942,1)],9)]
    761 37147453943985383687495201105493378313140870850394708422598566456352244382156170332072497623713198666902467518075069925927988228281832851567178381996115260401611142380534636858988640064411564309801180539048673055189785008101034463477224124930289992438885116679457924137483606182196579555436411579438980011314688719846086410189869508178522682526117623071945226020695225089611299257790605379053974599419361307605370618277046234845025747284864349946092063249680861233698409556161501019919686084514314080619903072981293781577391219620224588007503978359482404237790165896125594476098317409223845116160936315136105231407043942671338560290816000000000000000000000000000 771 175523360124125307812276269565317591720233444299071799829054219154666747860740219272277432519543441322340935044569071906471075999309140494931953101232775298605858680572735827279980671772317834729653869714849530794579651302776260525687408137945123496086803745994485262587995455806367663407197823024162727693519512964128100299912673584269723813209719306667906171306142026653373822422088222732746356944775109756352788307482481742901825891328087534577025633126873500937417622068269137980672652963346500675169792327702451464502067478180357344889451390013692959354682660447868941302425492154518294958585685915236778320686355955655247920139439641534136320000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass771 : Run 771 175523360124125307812276269565317591720233444299071799829054219154666747860740219272277432519543441322340935044569071906471075999309140494931953101232775298605858680572735827279980671772317834729653869714849530794579651302776260525687408137945123496086803745994485262587995455806367663407197823024162727693519512964128100299912673584269723813209719306667906171306142026653373822422088222732746356944775109756352788307482481742901825891328087534577025633126873500937417622068269137980672652963346500675169792327702451464502067478180357344889451390013692959354682660447868941302425492154518294958585685915236778320686355955655247920139439641534136320000000000000000000000000 781 721621224017620319350825603780939156831777666421191030299135016966779069126079500969448997335605671122552696742885521840876859835123665581255016661026288646174636355273176022406082150278851101917104172771782351629029038699485301519653498129172634426632462280866278757648630468501511308734457084161720576398612165216182825135215079131222949439834691690135481651015614577165822269793309259071020344591233705649250488212730603662889049751588186301118346697089131035529450899319034804673827247080248745300733309814705504129977224332025864935860722750338744745441041751523379166234872935943024725113680002795636874583767532288988175213905561512757859964850012160000000000000000000000000 :=
  sound [
    ([(b0,145),(b1,63),(b2,25),(b3,20),(b4,12),(b5,13),(b6,7),(b7,6),(b8,6),(b9,2),(b10,4),(b11,1),(b56,2),(b12,5),(b13,3),(b14,2),(b47,1),(b15,3),(b93,3),(b50,2),(b17,2),(b18,1),(b19,1),(b20,3),(b121,1),(b25,1),(b26,1),(b359,1),(b176,4),(b28,1),(b94,1),(b41,2),(b227,1),(b252,1),(b122,1),(b29,1),(b123,1),(b32,1),(b87,2),(b446,1),(b33,2),(b191,1),(b127,1),(b275,1),(b129,2),(b37,1),(b366,1),(b367,1),(b590,2),(b375,1),(b485,1),(b38,1),(b465,1),(b40,1),(b295,1),(b244,1),(b194,1),(b195,1),(b247,1),(b577,1),(b567,1),(b466,2),(b81,1),(b134,1),(b1943,1),(b420,1),(b198,1),(b536,1),(b249,1),(b1155,1),(b570,1),(b2041,1),(b849,1),(b374,1),(b317,1),(b318,1),(b572,1),(b1156,1),(b425,1),(b3330,1),(b506,1),(b430,1),(b342,1),(b58,1),(b203,1),(b326,1),(b204,1),(b3331,1),(b59,1),(b2375,1),(b3332,1),(b3068,1),(b206,1),(b150,1),(b151,1),(b859,1),(b862,1),(b1489,1),(b801,1),(b803,1),(b832,1),(b2682,1),(b589,1),(b776,1),(b3333,1),(b3335,1),(b3185,1),(b3338,1),(b1383,1),(b3341,1),(b1410,1),(b350,1),(b1453,1),(b597,1),(b1168,1),(b1169,1),(b1949,1),(b2898,1)],9),
    ([(b0,199),(b1,74),(b2,26),(b3,22),(b4,10),(b5,18),(b6,7),(b7,8),(b8,8),(b9,5),(b10,5),(b11,2),(b56,2),(b12,3),(b13,1),(b14,3),(b93,2),(b16,2),(b17,4),(b19,1),(b20,4),(b71,1),(b121,1),(b22,1),(b24,1),(b25,2),(b27,3),(b176,1),(b227,1),(b122,1),(b30,1),(b31,1),(b123,1),(b124,1),(b446,1),(b125,1),(b305,1),(b365,1),(b129,1),(b367,1),(b368,2),(b590,1),(b65,1),(b665,1),(b308,1),(b245,1),(b671,1),(b157,1),(b149,1),(b1154,1),(b566,1),(b466,1),(b196,1),(b420,1),(b637,1),(b312,1),(b2133,1),(b537,1),(b249,1),(b45,1),(b937,1),(b1155,1),(b49,1),(b200,1),(b1893,1),(b3186,1),(b379,1),(b604,1),(b1396,1),(b2693,1),(b1174,1),(b821,1),(b3342,1),(b1950,1),(b745,1),(b1398,1),(b2900,1),(b1348,1),(b823,1),(b609,1),(b333,1),(b825,1),(b1421,1),(b510,1),(b3343,1),(b268,1),(b3345,1),(b1503,1),(b582,1),(b862,1),(b801,1),(b1951,1),(b398,1),(b615,1),(b588,1),(b776,1),(b2408,1),(b621,1),(b3257,1),(b622,1),(b2904,1),(b1475,1),(b1453,1),(b488,1),(b1955,1),(b1958,1),(b2409,1),(b1193,1),(b1962,1)],9),
    ([(b0,182),(b1,64),(b2,34),(b3,20),(b4,13),(b5,6),(b6,6),(b7,12),(b8,6),(b9,2),(b10,10),(b11,2),(b56,4),(b12,3),(b13,3),(b14,4),(b15,1),(b93,3),(b16,1),(b17,2),(b18,1),(b20,1),(b71,1),(b22,4),(b23,1),(b24,1),(b27,2),(b28,4),(b126,1),(b30,1),(b31,2),(b315,1),(b306,1),(b32,2),(b87,3),(b125,1),(b34,1),(b191,1),(b612,1),(b366,1),(b485,1),(b38,1),(b39,1),(b40,1),(b65,2),(b243,1),(b295,1),(b1280,1),(b635,1),(b370,1),(b110,1),(b98,1),(b637,1),(b727,1),(b536,1),(b312,1),(b249,1),(b1426,1),(b137,1),(b641,1),(b424,1),(b1963,1),(b541,1),(b788,1),(b1277,1),(b319,1),(b850,1),(b3346,1),(b1607,1),(b1295,1),(b676,1),(b2468,1),(b763,1),(b1420,1),(b821,1),(b325,1),(b266,1),(b905,1),(b329,1),(b793,1),(b333,1),(b648,1),(b3258,1),(b1034,1),(b1964,1),(b513,1),(b1547,1),(b2885,1),(b1967,1),(b2886,1),(b1968,1),(b678,1),(b1489,1),(b801,1),(b613,1),(b652,1),(b281,1),(b2887,1),(b2906,1),(b2407,1),(b3247,1),(b653,1),(b1475,1),(b2890,1),(b1618,1),(b2477,1),(b3249,1),(b178,1),(b1207,1),(b1981,1)],9),
    ([(b0,188),(b1,50),(b2,23),(b3,20),(b4,14),(b5,10),(b6,9),(b7,5),(b8,5),(b9,7),(b10,4),(b11,1),(b56,2),(b12,2),(b13,1),(b14,1),(b47,1),(b93,4),(b16,4),(b18,2),(b19,1),(b20,2),(b121,1),(b21,1),(b22,2),(b23,1),(b25,4),(b26,1),(b27,1),(b176,1),(b28,1),(b41,1),(b126,1),(b29,1),(b124,1),(b125,1),(b292,1),(b191,1),(b35,1),(b275,1),(b366,1),(b368,1),(b590,2),(b499,1),(b40,1),(b192,1),(b321,1),(b295,1),(b308,1),(b500,1),(b1419,1),(b567,1),(b815,1),(b1568,1),(b687,1),(b785,1),(b672,1),(b924,1),(b1366,1),(b1286,1),(b374,1),(b317,1),(b377,1),(b674,1),(b1212,1),(b541,1),(b1246,1),(b1559,1),(b379,1),(b2489,1),(b789,1),(b760,1),(b941,1),(b384,1),(b821,1),(b2907,1),(b545,1),(b326,1),(b59,1),(b1224,1),(b2803,1),(b1061,1),(b2096,1),(b509,1),(b2031,1),(b677,1),(b1986,1),(b2415,1),(b2893,1),(b1503,1),(b859,1),(b1489,1),(b549,1),(b3251,1),(b3253,1),(b1543,1),(b2789,1),(b1227,1),(b588,1),(b776,1),(b217,1),(b1259,1),(b2807,1),(b3338,1),(b226,1),(b1219,1),(b1623,1),(b488,1),(b2500,1),(b1232,1),(b1997,1),(b2040,1),(b2048,1)],9),
    ([(b0,232),(b1,64),(b2,29),(b3,26),(b4,13),(b5,9),(b6,3),(b7,12),(b8,9),(b9,1),(b10,1),(b11,3),(b56,3),(b12,2),(b13,4),(b14,2),(b15,2),(b93,1),(b16,3),(b50,1),(b17,4),(b18,1),(b20,1),(b71,2),(b121,4),(b22,1),(b23,2),(b24,2),(b25,1),(b26,2),(b176,3),(b288,1),(b41,1),(b126,1),(b122,1),(b29,2),(b237,1),(b31,1),(b123,1),(b124,1),(b32,1),(b305,1),(b726,1),(b179,1),(b336,1),(b191,2),(b37,1),(b67,1),(b368,1),(b39,1),(b40,1),(b416,1),(b65,1),(b308,1),(b223,1),(b195,1),(b703,1),(b567,1),(b98,1),(b467,1),(b420,1),(b1234,1),(b312,1),(b2133,1),(b313,1),(b135,1),(b1209,1),(b937,1),(b1076,1),(b402,1),(b48,1),(b786,1),(b318,1),(b52,1),(b426,1),(b379,1),(b380,1),(b1235,1),(b574,1),(b2895,1),(b707,1),(b999,1),(b265,1),(b745,1),(b204,1),(b1303,1),(b2050,1),(b148,1),(b2427,1),(b2051,1),(b438,1),(b1415,1),(b72,1),(b513,1),(b444,1),(b2058,1),(b1503,1),(b1005,1),(b339,1),(b582,1),(b1226,1),(b1414,1),(b801,1),(b2446,1),(b613,1),(b2227,1),(b1638,1),(b2062,1),(b90,1),(b1244,1),(b488,1),(b2004,1),(b2508,1),(b2065,1),(b1015,1),(b2237,1)],9),
    ([(b0,197),(b1,58),(b2,32),(b3,20),(b4,17),(b5,15),(b6,8),(b7,10),(b8,4),(b9,10),(b10,6),(b11,4),(b56,4),(b12,4),(b13,2),(b15,1),(b16,2),(b50,1),(b17,1),(b18,1),(b19,1),(b20,2),(b71,1),(b121,1),(b21,1),(b22,3),(b23,1),(b24,2),(b25,1),(b26,2),(b27,1),(b176,1),(b28,2),(b288,1),(b86,1),(b41,1),(b29,2),(b30,1),(b315,1),(b124,1),(b32,1),(b292,1),(b365,1),(b336,1),(b193,1),(b129,1),(b366,1),(b598,1),(b489,1),(b499,1),(b485,3),(b321,1),(b295,1),(b308,2),(b500,1),(b194,1),(b635,1),(b110,1),(b516,1),(b278,1),(b703,1),(b642,1),(b98,1),(b419,1),(b1943,1),(b719,1),(b816,1),(b373,2),(b175,1),(b1854,1),(b1897,1),(b316,1),(b849,1),(b1245,1),(b1112,1),(b1963,1),(b381,1),(b1029,1),(b819,1),(b1644,1),(b342,1),(b821,1),(b473,1),(b1312,1),(b203,1),(b545,1),(b1236,1),(b2803,1),(b330,1),(b2510,1),(b477,1),(b509,1),(b2068,1),(b513,1),(b155,1),(b2069,1),(b549,1),(b1543,1),(b1901,1),(b1227,1),(b2397,1),(b653,1),(b163,1),(b2807,1),(b2071,1),(b1047,1),(b1232,1),(b2244,1),(b2082,1)],9),
    ([(b0,180),(b1,62),(b2,29),(b3,21),(b4,13),(b5,9),(b6,4),(b7,9),(b8,4),(b9,5),(b10,4),(b11,7),(b56,4),(b12,4),(b13,1),(b14,1),(b15,2),(b93,5),(b16,3),(b50,2),(b19,1),(b20,2),(b121,4),(b21,1),(b22,1),(b23,2),(b24,1),(b176,1),(b41,1),(b126,1),(b122,3),(b32,1),(b87,1),(b292,1),(b33,3),(b179,1),(b242,1),(b367,2),(b368,1),(b228,1),(b258,1),(b499,1),(b441,1),(b192,1),(b321,1),(b665,1),(b500,1),(b719,1),(b1053,1),(b1234,1),(b1209,1),(b672,1),(b48,1),(b49,1),(b1077,1),(b318,1),(b674,1),(b1211,1),(b1798,1),(b425,1),(b379,1),(b319,1),(b1235,1),(b2210,1),(b381,1),(b55,1),(b574,1),(b430,1),(b2083,1),(b508,1),(b474,1),(b545,1),(b576,1),(b2084,1),(b1526,1),(b3347,1),(b2439,1),(b155,1),(b582,1),(b859,1),(b2512,1),(b583,1),(b82,1),(b395,1),(b214,1),(b832,1),(b486,1),(b1531,1),(b1839,1),(b1244,1),(b170,1),(b488,1),(b521,1),(b2441,1),(b693,1),(b3350,1),(b2444,1),(b2086,1),(b529,1),(b2252,1),(b2094,1)],9),
    ([(b0,170),(b1,52),(b2,43),(b3,19),(b4,15),(b5,7),(b6,9),(b7,6),(b8,7),(b9,3),(b10,4),(b11,3),(b12,3),(b13,1),(b14,2),(b47,1),(b15,2),(b93,3),(b16,2),(b17,1),(b18,1),(b19,3),(b20,1),(b22,1),(b24,1),(b25,1),(b26,1),(b176,1),(b28,1),(b94,1),(b41,1),(b126,1),(b227,1),(b31,1),(b32,1),(b299,1),(b87,3),(b365,1),(b368,1),(b485,1),(b295,1),(b161,1),(b369,2),(b149,1),(b131,1),(b195,2),(b246,1),(b247,1),(b516,1),(b278,1),(b703,1),(b98,1),(b466,1),(b43,1),(b419,1),(b134,1),(b198,1),(b1208,1),(b816,1),(b249,1),(b601,1),(b422,1),(b1532,1),(b316,1),(b849,1),(b374,1),(b318,1),(b594,1),(b1245,1),(b931,1),(b819,1),(b55,1),(b574,1),(b544,1),(b507,1),(b605,1),(b1287,1),(b1845,1),(b745,1),(b1501,1),(b2255,1),(b2095,1),(b206,1),(b330,1),(b2260,1),(b509,1),(b438,1),(b2097,1),(b2445,1),(b513,1),(b155,1),(b76,1),(b2514,1),(b748,1),(b859,1),(b862,1),(b2099,1),(b2261,1),(b1543,1),(b832,1),(b2262,1),(b3352,1),(b2397,1),(b85,1),(b552,1),(b556,1),(b2100,1),(b716,1),(b2449,1),(b2259,1),(b927,1),(b2106,1),(b2278,1)],9),
    ([(b0,228),(b1,69),(b2,36),(b3,25),(b4,22),(b5,10),(b6,9),(b7,5),(b8,6),(b9,2),(b10,2),(b11,2),(b12,3),(b13,1),(b14,3),(b15,2),(b93,6),(b16,2),(b50,3),(b17,2),(b18,1),(b19,2),(b20,4),(b71,1),(b121,3),(b21,3),(b22,1),(b24,2),(b25,1),(b26,1),(b359,1),(b86,1),(b41,1),(b126,2),(b30,1),(b237,1),(b123,1),(b315,1),(b125,2),(b292,1),(b305,1),(b365,1),(b726,1),(b242,1),(b129,1),(b67,1),(b590,1),(b258,1),(b499,1),(b39,1),(b465,1),(b192,1),(b65,1),(b245,1),(b420,1),(b224,1),(b569,1),(b2108,1),(b48,1),(b539,1),(b1717,1),(b202,1),(b319,1),(b469,1),(b2450,1),(b145,1),(b146,1),(b55,1),(b1290,1),(b474,1),(b1538,1),(b545,1),(b745,1),(b1270,1),(b1546,1),(b2096,1),(b765,1),(b477,1),(b268,1),(b438,1),(b877,1),(b3353,1),(b723,1),(b393,1),(b862,1),(b585,1),(b1549,1),(b2279,1),(b897,1),(b2112,1),(b486,1),(b1550,1),(b2453,1),(b965,1),(b2266,1),(b2283,1),(b1302,1),(b1275,1),(b2119,1),(b2290,1),(b1558,1)],9),
    ([(b0,173),(b1,69),(b2,28),(b3,22),(b4,15),(b5,13),(b6,5),(b7,3),(b8,2),(b9,3),(b10,2),(b11,4),(b56,2),(b12,4),(b13,3),(b14,3),(b47,1),(b15,2),(b93,2),(b16,4),(b17,1),(b18,1),(b20,1),(b71,1),(b22,3),(b24,2),(b26,1),(b27,1),(b359,2),(b28,1),(b94,1),(b227,1),(b29,1),(b30,1),(b31,1),(b315,1),(b125,1),(b190,1),(b365,1),(b34,1),(b129,1),(b37,1),(b375,1),(b38,1),(b39,1),(b599,1),(b284,1),(b1419,1),(b370,1),(b195,1),(b879,1),(b418,1),(b466,1),(b636,1),(b1075,1),(b899,1),(b250,1),(b1276,1),(b374,1),(b282,1),(b319,1),(b381,1),(b574,1),(b256,1),(b507,1),(b763,1),(b508,1),(b325,1),(b974,1),(b1560,1),(b976,1),(b204,1),(b3354,1),(b477,1),(b438,1),(b3355,1),(b1547,1),(b1279,1),(b1562,1),(b2471,1),(b3356,1),(b2121,1),(b2319,1),(b776,1),(b1563,1),(b2292,1),(b2326,1),(b3358,1),(b1283,1),(b734,1),(b2656,1),(b2280,1),(b1308,1),(b3138,1),(b735,1),(b2299,1),(b2303,1),(b2128,1),(b2659,1),(b3359,1),(b3141,1),(b2331,1),(b1567,1),(b2347,1)],9)]
    771 175523360124125307812276269565317591720233444299071799829054219154666747860740219272277432519543441322340935044569071906471075999309140494931953101232775298605858680572735827279980671772317834729653869714849530794579651302776260525687408137945123496086803745994485262587995455806367663407197823024162727693519512964128100299912673584269723813209719306667906171306142026653373822422088222732746356944775109756352788307482481742901825891328087534577025633126873500937417622068269137980672652963346500675169792327702451464502067478180357344889451390013692959354682660447868941302425492154518294958585685915236778320686355955655247920139439641534136320000000000000000000000000 781 721621224017620319350825603780939156831777666421191030299135016966779069126079500969448997335605671122552696742885521840876859835123665581255016661026288646174636355273176022406082150278851101917104172771782351629029038699485301519653498129172634426632462280866278757648630468501511308734457084161720576398612165216182825135215079131222949439834691690135481651015614577165822269793309259071020344591233705649250488212730603662889049751588186301118346697089131035529450899319034804673827247080248745300733309814705504129977224332025864935860722750338744745441041751523379166234872935943024725113680002795636874583767532288988175213905561512757859964850012160000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass781 : Run 781 721621224017620319350825603780939156831777666421191030299135016966779069126079500969448997335605671122552696742885521840876859835123665581255016661026288646174636355273176022406082150278851101917104172771782351629029038699485301519653498129172634426632462280866278757648630468501511308734457084161720576398612165216182825135215079131222949439834691690135481651015614577165822269793309259071020344591233705649250488212730603662889049751588186301118346697089131035529450899319034804673827247080248745300733309814705504129977224332025864935860722750338744745441041751523379166234872935943024725113680002795636874583767532288988175213905561512757859964850012160000000000000000000000000 791 3497463794683810852382927853236296287913491178606362240182471980432312772604203957158468877596972268481775257622546293923627450122458966303463263220619506275141325977707639174993054903665571343498977318715772386601021736907930810114956075348758530465779733077314864762786398383686497458014666494624320901641988351981917432249309291780547963624463697671994208472729854628387025962255773222667591979599253073307564948570817781400057347278321953282343042704162916294838621843310992621542179712571456380128641983348471582816176376178018706216137507074163116535848393456591596331394299729432772301492202366392289804603986304977549446427830441139156390080675840000000000000000000000000000000000000 :=
  sound [
    ([(b0,178),(b1,58),(b2,25),(b3,20),(b4,12),(b5,8),(b6,4),(b7,3),(b8,3),(b9,2),(b10,5),(b11,2),(b56,4),(b12,3),(b13,5),(b14,3),(b47,5),(b15,2),(b93,1),(b16,3),(b50,1),(b17,2),(b18,3),(b20,3),(b71,1),(b121,2),(b23,1),(b24,1),(b25,1),(b26,1),(b288,1),(b41,1),(b126,1),(b29,1),(b237,1),(b123,1),(b138,2),(b32,1),(b299,1),(b87,1),(b125,1),(b33,1),(b34,1),(b67,1),(b228,1),(b307,1),(b39,2),(b665,1),(b671,1),(b698,1),(b132,1),(b466,1),(b81,1),(b420,1),(b636,1),(b224,1),(b600,1),(b1569,1),(b312,1),(b537,1),(b1209,1),(b314,1),(b682,1),(b740,1),(b557,1),(b1155,1),(b402,1),(b1897,1),(b49,1),(b374,1),(b1484,1),(b759,1),(b137,1),(b1156,1),(b1559,1),(b425,1),(b1570,1),(b789,1),(b381,1),(b1571,1),(b743,1),(b357,1),(b146,1),(b1311,1),(b3142,1),(b508,1),(b3360,1),(b1348,1),(b207,1),(b477,1),(b2316,1),(b747,1),(b3361,1),(b3064,1),(b801,1),(b2144,1),(b3143,1),(b803,1),(b2320,1),(b832,1),(b588,1),(b897,1),(b88,1),(b3362,1),(b2327,1),(b2296,1),(b2359,1),(b2656,1),(b1574,1),(b2659,1),(b1168,1),(b233,1),(b178,1),(b2367,1),(b1169,1),(b2374,1)],9),
    ([(b0,216),(b1,76),(b2,22),(b3,24),(b4,11),(b5,10),(b6,3),(b7,6),(b8,7),(b9,3),(b10,5),(b11,4),(b56,4),(b12,3),(b13,3),(b14,5),(b15,4),(b93,3),(b16,1),(b50,1),(b17,1),(b18,1),(b19,1),(b20,1),(b71,1),(b121,1),(b21,1),(b24,1),(b25,1),(b359,1),(b176,1),(b28,1),(b288,3),(b94,1),(b41,1),(b126,1),(b29,2),(b31,1),(b138,1),(b124,1),(b87,1),(b125,2),(b190,1),(b305,1),(b34,1),(b179,1),(b193,1),(b127,1),(b366,1),(b258,1),(b489,1),(b38,1),(b39,1),(b465,2),(b40,1),(b192,1),(b1140,1),(b383,1),(b110,1),(b516,1),(b566,1),(b739,1),(b466,1),(b371,1),(b420,1),(b637,1),(b638,1),(b1007,1),(b46,2),(b1155,1),(b2153,1),(b849,1),(b759,1),(b2894,1),(b1094,1),(b1802,1),(b1347,1),(b201,1),(b1325,1),(b379,1),(b604,1),(b357,1),(b1174,1),(b821,1),(b260,1),(b508,1),(b3068,1),(b2376,1),(b609,1),(b825,1),(b438,1),(b2356,1),(b2357,1),(b859,1),(b3064,1),(b862,1),(b277,1),(b613,1),(b1584,1),(b158,1),(b2379,1),(b2324,1),(b622,1),(b226,1),(b1453,1),(b488,1),(b521,1),(b1193,1),(b529,1),(b2383,1),(b2015,1)],9),
    ([(b0,216),(b1,62),(b2,37),(b3,17),(b4,13),(b5,8),(b6,9),(b7,7),(b8,6),(b9,4),(b10,3),(b11,7),(b56,5),(b12,4),(b13,2),(b14,1),(b15,3),(b93,2),(b16,1),(b17,1),(b18,2),(b20,1),(b71,1),(b22,3),(b23,1),(b24,1),(b25,3),(b26,1),(b176,1),(b28,3),(b30,1),(b138,2),(b32,2),(b33,1),(b63,1),(b34,1),(b129,1),(b37,1),(b67,1),(b368,1),(b590,1),(b228,1),(b139,1),(b39,1),(b192,1),(b500,1),(b230,1),(b245,1),(b284,1),(b149,1),(b195,2),(b577,1),(b98,1),(b466,1),(b143,1),(b637,1),(b2108,1),(b1333,1),(b3363,1),(b1484,1),(b539,1),(b641,1),(b352,1),(b425,1),(b1656,1),(b544,1),(b257,1),(b1104,1),(b204,1),(b1159,1),(b3068,1),(b648,1),(b477,1),(b2378,1),(b2176,1),(b268,1),(b2384,1),(b2350,1),(b877,1),(b210,1),(b2385,1),(b72,1),(b513,1),(b859,1),(b3364,1),(b552,1),(b556,1),(b3366,1),(b2018,1),(b1475,1),(b778,1),(b3368,1),(b3370,1),(b2390,1),(b294,1),(b1390,1),(b1207,1),(b2021,1),(b2030,1),(b2189,1),(b2192,1)],9),
    ([(b0,227),(b1,58),(b2,23),(b3,19),(b4,11),(b5,11),(b6,8),(b7,11),(b8,5),(b9,4),(b10,3),(b11,5),(b56,1),(b12,4),(b13,1),(b15,3),(b93,1),(b16,1),(b17,1),(b18,1),(b19,3),(b20,1),(b71,1),(b121,1),(b21,2),(b22,2),(b23,1),(b24,1),(b25,1),(b26,2),(b359,2),(b28,1),(b89,1),(b41,1),(b126,1),(b252,1),(b122,1),(b29,1),(b31,1),(b87,2),(b305,1),(b242,1),(b191,1),(b35,1),(b309,1),(b590,1),(b228,1),(b375,1),(b485,1),(b39,2),(b40,1),(b1545,1),(b369,1),(b223,1),(b642,1),(b466,1),(b467,1),(b569,1),(b899,1),(b312,1),(b537,1),(b45,1),(b48,1),(b2894,1),(b140,1),(b1212,1),(b1656,1),(b1115,1),(b1171,1),(b1287,1),(b508,1),(b325,1),(b545,1),(b1885,1),(b2375,1),(b1356,1),(b2196,1),(b3371,1),(b509,1),(b2392,1),(b2176,1),(b438,1),(b876,1),(b2032,1),(b1886,1),(b3353,1),(b748,1),(b1489,1),(b484,1),(b585,1),(b2394,1),(b158,1),(b1543,1),(b2199,1),(b832,1),(b1123,1),(b776,1),(b2036,1),(b2038,1),(b3373,1),(b349,1),(b1410,1),(b1219,1),(b778,1),(b2204,1),(b2039,1),(b2209,1),(b927,1),(b2189,1),(b2192,1)],9),
    ([(b0,229),(b1,71),(b2,36),(b3,25),(b4,10),(b5,15),(b6,9),(b7,8),(b8,4),(b9,4),(b10,5),(b11,7),(b56,1),(b12,4),(b13,1),(b14,3),(b47,1),(b15,2),(b93,1),(b16,2),(b50,3),(b17,2),(b121,2),(b22,1),(b23,1),(b24,3),(b176,1),(b28,3),(b288,1),(b86,1),(b41,2),(b126,1),(b31,2),(b123,1),(b32,1),(b125,1),(b33,1),(b305,2),(b36,1),(b37,1),(b366,1),(b228,1),(b485,1),(b39,1),(b416,2),(b599,1),(b65,1),(b1140,2),(b480,1),(b110,1),(b143,1),(b467,1),(b638,1),(b198,1),(b639,1),(b45,1),(b1366,1),(b48,1),(b539,1),(b202,1),(b3375,1),(b506,1),(b574,1),(b2049,1),(b2212,1),(b2399,1),(b823,1),(b433,1),(b61,1),(b3354,1),(b2196,1),(b1546,1),(b765,1),(b477,1),(b1421,1),(b66,1),(b2053,1),(b3376,1),(b3377,1),(b2214,1),(b210,1),(b3378,1),(b392,1),(b1503,1),(b339,1),(b1226,1),(b393,1),(b394,1),(b862,1),(b484,1),(b801,1),(b2060,1),(b1549,1),(b82,1),(b2199,1),(b2061,1),(b832,1),(b405,1),(b3382,1),(b521,1),(b965,1),(b3383,1),(b2204,1),(b2217,1),(b2209,1),(b529,1)],9),
    ([(b0,198),(b1,64),(b2,37),(b3,26),(b4,15),(b5,11),(b6,5),(b7,9),(b8,5),(b9,3),(b10,1),(b11,2),(b56,5),(b12,3),(b13,4),(b14,1),(b15,1),(b16,4),(b50,1),(b17,2),(b18,2),(b19,1),(b20,2),(b71,2),(b121,1),(b22,3),(b23,1),(b24,1),(b25,1),(b26,2),(b27,1),(b359,1),(b176,1),(b41,3),(b30,1),(b31,1),(b125,1),(b34,2),(b242,1),(b129,1),(b367,1),(b368,1),(b258,1),(b375,1),(b38,1),(b65,1),(b230,2),(b369,1),(b1482,1),(b195,1),(b134,1),(b639,1),(b1075,1),(b373,1),(b250,1),(b1426,1),(b201,1),(b319,1),(b2219,1),(b850,1),(b573,1),(b506,1),(b2066,1),(b544,1),(b1287,1),(b821,1),(b508,1),(b974,1),(b2212,1),(b58,1),(b474,1),(b3384,1),(b3360,1),(b266,1),(b3385,1),(b1560,1),(b976,1),(b2528,1),(b1236,1),(b329,1),(b437,1),(b3386,1),(b2067,1),(b3387,1),(b3388,1),(b438,1),(b2214,1),(b1118,1),(b444,1),(b155,1),(b2220,1),(b862,1),(b484,1),(b281,1),(b1122,1),(b832,1),(b3389,1),(b552,1),(b556,1),(b3392,1),(b2223,1),(b734,1),(b1839,1),(b3393,1),(b3138,1),(b735,1),(b2224,1),(b3141,1),(b3396,1),(b2217,1),(b3399,1)],9),
    ([(b0,195),(b1,74),(b2,27),(b3,24),(b4,14),(b5,11),(b6,4),(b7,9),(b8,3),(b9,1),(b10,4),(b11,6),(b56,1),(b12,7),(b13,3),(b47,1),(b15,2),(b93,1),(b50,1),(b17,1),(b18,1),(b19,1),(b20,1),(b71,1),(b121,1),(b22,2),(b23,2),(b25,4),(b176,2),(b28,1),(b86,1),(b126,1),(b227,1),(b252,3),(b29,1),(b30,1),(b31,1),(b315,1),(b299,1),(b87,1),(b33,1),(b34,1),(b191,1),(b36,1),(b67,1),(b367,1),(b309,1),(b228,2),(b258,1),(b598,1),(b489,1),(b307,1),(b39,1),(b321,1),(b65,2),(b671,1),(b223,1),(b1482,1),(b635,1),(b131,1),(b247,1),(b642,1),(b636,1),(b569,1),(b1569,1),(b312,1),(b682,1),(b740,1),(b557,1),(b402,1),(b422,1),(b1897,1),(b374,1),(b317,1),(b1484,1),(b377,1),(b318,1),(b1861,1),(b2542,1),(b141,1),(b381,1),(b2219,1),(b743,1),(b1115,1),(b146,1),(b55,1),(b506,1),(b3400,1),(b3401,1),(b3142,1),(b342,1),(b473,1),(b1845,1),(b203,1),(b822,1),(b326,1),(b1885,1),(b433,1),(b3402,1),(b477,1),(b2225,1),(b747,1),(b1886,1),(b862,1),(b3403,1),(b549,1),(b585,1),(b2228,1),(b3143,1),(b1901,1),(b1227,1),(b1123,1),(b2230,1),(b897,1),(b2223,1),(b3405,1),(b2455,1),(b3409,1),(b1232,1),(b2467,1)],9),
    ([(b0,219),(b1,69),(b2,44),(b3,22),(b4,16),(b5,16),(b6,6),(b7,6),(b8,4),(b9,6),(b10,2),(b11,4),(b56,1),(b12,1),(b13,2),(b14,4),(b15,5),(b16,2),(b17,2),(b18,2),(b20,2),(b71,1),(b21,1),(b22,1),(b23,1),(b24,2),(b25,1),(b26,1),(b176,1),(b28,1),(b288,1),(b227,1),(b252,2),(b122,1),(b29,3),(b30,1),(b237,1),(b123,1),(b32,1),(b87,1),(b190,1),(b365,1),(b179,3),(b242,1),(b366,1),(b367,1),(b368,1),(b590,1),(b228,1),(b258,1),(b485,1),(b38,1),(b465,1),(b416,1),(b599,1),(b65,1),(b244,1),(b1154,1),(b247,1),(b278,1),(b739,1),(b879,1),(b466,1),(b420,1),(b1234,1),(b422,1),(b49,1),(b1333,1),(b200,1),(b539,1),(b52,1),(b1211,1),(b2433,1),(b2513,1),(b298,1),(b1277,1),(b1235,1),(b744,1),(b2238,1),(b676,1),(b384,1),(b2468,1),(b1744,1),(b508,1),(b58,1),(b2469,1),(b745,1),(b59,1),(b433,1),(b66,1),(b438,1),(b678,1),(b582,1),(b2446,1),(b2230,1),(b1149,1),(b90,1),(b3411,1),(b1383,1),(b1244,1),(b2769,1),(b2474,1),(b3414,1),(b2477,1),(b2770,1),(b1805,1),(b2772,1),(b1390,1),(b2483,1),(b2487,1)],9),
    ([(b0,186),(b1,61),(b2,19),(b3,15),(b4,20),(b5,8),(b6,7),(b7,11),(b8,5),(b9,6),(b10,6),(b11,2),(b56,4),(b12,5),(b13,2),(b14,3),(b47,1),(b15,3),(b16,3),(b50,1),(b17,1),(b19,2),(b20,2),(b71,1),(b121,1),(b23,1),(b24,1),(b25,2),(b359,1),(b89,1),(b86,1),(b41,1),(b252,1),(b31,2),(b315,1),(b124,2),(b32,1),(b125,1),(b34,1),(b179,1),(b191,1),(b35,1),(b275,1),(b309,1),(b375,1),(b38,1),(b39,2),(b465,1),(b295,1),(b308,2),(b244,1),(b500,1),(b245,1),(b194,1),(b370,2),(b662,1),(b879,1),(b466,1),(b467,1),(b419,1),(b1234,1),(b816,1),(b2488,1),(b1395,1),(b570,1),(b802,1),(b1286,1),(b817,1),(b317,1),(b1541,1),(b137,1),(b318,1),(b1055,1),(b1245,1),(b425,1),(b426,1),(b2489,1),(b319,1),(b381,1),(b760,1),(b1396,1),(b774,1),(b3415,1),(b58,1),(b1158,1),(b1398,1),(b2490,1),(b3416,1),(b477,1),(b268,1),(b2492,1),(b2774,1),(b3226,1),(b1062,1),(b155,1),(b2776,1),(b3417,1),(b217,1),(b3419,1),(b1095,1),(b2495,1),(b163,1),(b3230,1),(b1410,1),(b2499,1),(b2656,1),(b1829,1),(b2659,1),(b3422,1),(b2500,1),(b2502,1),(b3425,1),(b2436,1),(b178,1),(b898,1)],9),
    ([(b0,194),(b1,70),(b2,25),(b3,19),(b4,8),(b5,17),(b6,5),(b7,7),(b8,5),(b9,4),(b10,2),(b11,3),(b56,2),(b12,1),(b13,2),(b14,2),(b15,3),(b93,2),(b16,3),(b50,1),(b17,2),(b18,1),(b19,2),(b20,1),(b121,2),(b22,1),(b23,1),(b24,1),(b25,1),(b27,1),(b176,1),(b28,1),(b288,2),(b41,2),(b126,1),(b122,1),(b29,1),(b30,2),(b31,3),(b138,1),(b124,1),(b32,2),(b87,2),(b125,2),(b292,1),(b33,1),(b365,1),(b193,1),(b367,1),(b368,1),(b485,1),(b39,1),(b192,2),(b65,1),(b1140,1),(b295,1),(b308,1),(b500,1),(b671,1),(b1012,1),(b1545,1),(b480,2),(b645,1),(b42,2),(b134,1),(b312,1),(b373,1),(b45,1),(b1155,1),(b849,1),(b374,1),(b2154,1),(b786,1),(b759,1),(b318,1),(b902,1),(b1884,1),(b357,1),(b1607,1),(b1036,1),(b55,1),(b256,1),(b3426,1),(b705,1),(b1420,1),(b2503,1),(b508,1),(b325,1),(b265,1),(b905,1),(b991,1),(b3427,1),(b333,1),(b3428,1),(b509,1),(b2788,1),(b1421,1),(b2437,1),(b1081,1),(b1611,1),(b334,1),(b651,1),(b859,1),(b3064,1),(b1726,1),(b1120,1),(b158,1),(b1838,1),(b214,1),(b1612,1),(b1095,1),(b2506,1),(b226,1),(b170,1),(b3430,1),(b1618,1),(b2508,1),(b3431,1),(b921,1),(b1743,1)],9)]
    781 721621224017620319350825603780939156831777666421191030299135016966779069126079500969448997335605671122552696742885521840876859835123665581255016661026288646174636355273176022406082150278851101917104172771782351629029038699485301519653498129172634426632462280866278757648630468501511308734457084161720576398612165216182825135215079131222949439834691690135481651015614577165822269793309259071020344591233705649250488212730603662889049751588186301118346697089131035529450899319034804673827247080248745300733309814705504129977224332025864935860722750338744745441041751523379166234872935943024725113680002795636874583767532288988175213905561512757859964850012160000000000000000000000000 791 3497463794683810852382927853236296287913491178606362240182471980432312772604203957158468877596972268481775257622546293923627450122458966303463263220619506275141325977707639174993054903665571343498977318715772386601021736907930810114956075348758530465779733077314864762786398383686497458014666494624320901641988351981917432249309291780547963624463697671994208472729854628387025962255773222667591979599253073307564948570817781400057347278321953282343042704162916294838621843310992621542179712571456380128641983348471582816176376178018706216137507074163116535848393456591596331394299729432772301492202366392289804603986304977549446427830441139156390080675840000000000000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass791 : Run 791 3497463794683810852382927853236296287913491178606362240182471980432312772604203957158468877596972268481775257622546293923627450122458966303463263220619506275141325977707639174993054903665571343498977318715772386601021736907930810114956075348758530465779733077314864762786398383686497458014666494624320901641988351981917432249309291780547963624463697671994208472729854628387025962255773222667591979599253073307564948570817781400057347278321953282343042704162916294838621843310992621542179712571456380128641983348471582816176376178018706216137507074163116535848393456591596331394299729432772301492202366392289804603986304977549446427830441139156390080675840000000000000000000000000000000000000 801 17300257309866382959765983532022701631795205819686601865736901008897590255993762952969693561138288325032346466815939399808664543882325557801659628627630595534049447906276642257035489237353274080804934402235079042986633561228504536906470092668210578734448023831585169668972713652170066798794967164174021281493244424290463748786377546128535311733331961276112223743442025817477801940958198965613762531434128636134315317749764006232957468343877714698651222519288267474850757277704999238684989887588042284600486018616721490283275844945558279110327678300149645160594887410431398608172069668740370324339804371834625801780445790774976037483375869363598717171080662022358934812350218240000000000000000000000000 :=
  sound [
    ([(b0,209),(b1,53),(b2,37),(b3,33),(b4,22),(b5,12),(b6,7),(b7,13),(b8,5),(b9,2),(b10,8),(b11,5),(b56,3),(b12,5),(b13,1),(b14,4),(b15,3),(b93,2),(b16,1),(b17,6),(b20,1),(b121,2),(b22,2),(b25,1),(b26,2),(b27,1),(b176,1),(b28,2),(b288,1),(b94,1),(b86,1),(b41,1),(b126,1),(b122,1),(b237,1),(b87,1),(b125,1),(b190,1),(b292,2),(b33,2),(b365,1),(b34,1),(b179,1),(b336,2),(b193,1),(b191,1),(b275,1),(b129,1),(b366,1),(b368,1),(b555,1),(b65,1),(b308,1),(b284,1),(b800,1),(b110,1),(b246,1),(b516,1),(b1943,1),(b420,1),(b198,1),(b687,1),(b312,1),(b45,1),(b314,1),(b682,2),(b1426,1),(b849,1),(b539,1),(b201,1),(b140,1),(b202,1),(b1166,1),(b604,1),(b675,1),(b2137,1),(b1089,1),(b256,1),(b744,1),(b941,1),(b904,1),(b823,1),(b3068,1),(b206,1),(b2510,1),(b609,1),(b1746,1),(b1082,1),(b210,1),(b72,1),(b484,1),(b1120,1),(b158,1),(b395,1),(b3432,1),(b622,1),(b1623,1),(b959,1),(b1749,1),(b895,1),(b1757,1),(b3440,1),(b2660,1)],9),
    ([(b0,193),(b1,56),(b2,22),(b3,27),(b4,10),(b5,10),(b6,6),(b7,13),(b8,4),(b9,4),(b10,4),(b11,6),(b56,4),(b12,5),(b13,4),(b14,3),(b47,1),(b93,3),(b16,3),(b50,1),(b17,2),(b18,1),(b20,1),(b121,1),(b22,1),(b24,1),(b25,2),(b27,1),(b176,1),(b94,1),(b41,1),(b126,1),(b252,1),(b122,2),(b29,1),(b237,1),(b31,1),(b315,1),(b32,1),(b125,2),(b33,1),(b34,3),(b726,2),(b242,1),(b366,1),(b367,1),(b368,1),(b375,1),(b416,1),(b665,1),(b308,1),(b245,1),(b157,1),(b369,2),(b223,1),(b370,1),(b131,1),(b419,1),(b152,1),(b637,1),(b45,1),(b314,1),(b250,1),(b682,1),(b881,1),(b1536,1),(b641,1),(b201,1),(b1113,1),(b787,1),(b1467,1),(b381,1),(b760,1),(b850,1),(b1115,1),(b506,1),(b382,1),(b430,1),(b1296,1),(b385,1),(b1885,1),(b386,1),(b2718,1),(b333,1),(b648,1),(b268,1),(b829,1),(b2662,1),(b2511,1),(b947,1),(b2719,1),(b440,1),(b2720,1),(b210,1),(b1886,1),(b1694,1),(b274,1),(b3441,1),(b2721,1),(b978,1),(b2722,1),(b280,1),(b1638,1),(b1123,1),(b3358,1),(b3443,1),(b1768,1),(b3445,1),(b3446,1),(b1299,1),(b2665,1),(b1771,1),(b918,1),(b3359,1),(b2669,1),(b3447,1),(b1777,1)],9),
    ([(b0,233),(b1,51),(b2,39),(b3,21),(b4,16),(b5,10),(b6,4),(b7,8),(b8,4),(b9,3),(b10,4),(b11,3),(b56,6),(b12,4),(b13,2),(b14,3),(b47,2),(b15,2),(b93,1),(b16,2),(b17,1),(b18,2),(b19,2),(b21,1),(b22,2),(b23,1),(b24,2),(b26,1),(b27,1),(b28,1),(b288,1),(b94,2),(b252,1),(b30,1),(b237,1),(b31,1),(b138,1),(b32,1),(b87,1),(b125,1),(b292,1),(b242,1),(b191,1),(b37,1),(b367,1),(b590,1),(b375,1),(b307,1),(b308,1),(b161,1),(b245,1),(b284,1),(b157,1),(b417,1),(b149,1),(b195,1),(b649,1),(b247,1),(b847,1),(b739,1),(b2723,1),(b421,1),(b784,1),(b1568,1),(b44,1),(b899,1),(b1040,1),(b849,1),(b786,1),(b2670,1),(b3375,1),(b379,1),(b3448,1),(b470,1),(b2725,1),(b1644,1),(b257,1),(b431,1),(b1572,1),(b325,1),(b2671,1),(b606,1),(b203,1),(b1538,1),(b266,1),(b905,1),(b745,1),(b204,1),(b1000,1),(b3449,1),(b1573,1),(b268,1),(b3452,1),(b66,1),(b3453,1),(b1779,1),(b1694,1),(b74,1),(b155,1),(b2727,1),(b3454,1),(b77,1),(b859,1),(b484,1),(b2728,1),(b281,1),(b217,1),(b1149,1),(b3362,1),(b1305,1),(b92,1),(b2676,1),(b1784,1),(b962,1),(b294,1),(b1789,1),(b1577,1),(b1583,1)],9),
    ([(b0,201),(b1,86),(b2,28),(b3,16),(b4,8),(b5,9),(b6,6),(b7,9),(b8,7),(b9,1),(b10,6),(b11,3),(b56,3),(b12,2),(b13,3),(b14,2),(b47,1),(b15,2),(b93,1),(b16,2),(b50,1),(b17,3),(b20,3),(b71,4),(b21,1),(b22,1),(b24,2),(b25,1),(b26,3),(b359,1),(b28,1),(b41,1),(b122,1),(b31,1),(b315,2),(b124,1),(b32,2),(b87,1),(b446,1),(b125,1),(b63,1),(b305,1),(b726,1),(b179,1),(b336,1),(b191,2),(b36,1),(b127,1),(b37,1),(b67,1),(b228,1),(b485,1),(b38,1),(b465,1),(b416,1),(b351,1),(b500,1),(b370,1),(b195,1),(b516,1),(b879,1),(b43,1),(b699,1),(b48,1),(b49,1),(b317,1),(b872,1),(b1790,1),(b1347,1),(b253,1),(b468,1),(b319,1),(b584,1),(b381,1),(b2679,1),(b542,1),(b55,1),(b506,1),(b256,1),(b744,1),(b941,1),(b705,1),(b325,1),(b265,1),(b2732,1),(b745,1),(b326,1),(b1158,1),(b204,1),(b1032,1),(b329,1),(b150,1),(b151,1),(b3455,1),(b438,1),(b1082,1),(b155,1),(b76,1),(b2736,1),(b582,1),(b1793,1),(b977,1),(b549,1),(b1794,1),(b832,1),(b1314,1),(b85,1),(b911,1),(b1729,1),(b349,1),(b1696,1),(b1586,1),(b1588,1),(b779,1),(b3457,1),(b1797,1),(b1593,1),(b898,1),(b3459,1)],9),
    ([(b0,208),(b1,54),(b2,39),(b3,19),(b4,12),(b5,13),(b6,8),(b7,8),(b8,9),(b9,7),(b10,3),(b11,1),(b56,1),(b12,3),(b13,4),(b14,3),(b47,2),(b15,3),(b93,3),(b50,1),(b17,1),(b18,3),(b20,2),(b121,1),(b22,1),(b23,1),(b24,1),(b25,2),(b26,2),(b27,1),(b176,1),(b28,1),(b94,1),(b89,1),(b29,1),(b30,1),(b31,2),(b123,2),(b315,1),(b32,1),(b87,1),(b125,1),(b292,1),(b365,1),(b34,1),(b129,1),(b367,1),(b368,1),(b407,1),(b555,1),(b858,1),(b295,1),(b308,1),(b500,1),(b1154,1),(b310,1),(b247,1),(b566,1),(b196,1),(b638,1),(b1568,1),(b538,1),(b314,1),(b422,1),(b316,1),(b849,1),(b374,1),(b200,1),(b1309,1),(b377,1),(b423,1),(b1112,1),(b1798,1),(b902,1),(b319,1),(b381,1),(b1594,1),(b2749,1),(b2833,1),(b145,1),(b55,1),(b1322,1),(b942,1),(b1595,1),(b1296,1),(b1059,1),(b1697,1),(b385,1),(b1399,1),(b330,1),(b207,1),(b477,1),(b3460,1),(b3461,1),(b877,1),(b582,1),(b862,1),(b395,1),(b405,1),(b1404,1),(b217,1),(b3462,1),(b808,1),(b170,1),(b1299,1),(b1600,1),(b921,1),(b3147,1),(b233,1),(b3464,1),(b3151,1),(b3467,1),(b3152,1)],9),
    ([(b0,209),(b1,63),(b2,35),(b3,25),(b4,17),(b5,8),(b6,6),(b7,10),(b8,4),(b9,3),(b10,5),(b11,6),(b56,6),(b12,1),(b13,1),(b14,3),(b15,2),(b93,2),(b16,3),(b50,1),(b17,2),(b18,1),(b19,1),(b20,2),(b121,1),(b22,3),(b24,1),(b27,1),(b28,1),(b94,1),(b86,1),(b41,1),(b126,2),(b29,1),(b30,2),(b31,1),(b315,1),(b306,1),(b87,1),(b125,2),(b33,1),(b305,2),(b35,1),(b67,1),(b367,1),(b590,1),(b375,1),(b485,1),(b38,1),(b465,1),(b243,1),(b295,1),(b500,1),(b230,1),(b1419,1),(b369,1),(b480,1),(b645,1),(b466,1),(b419,1),(b420,1),(b421,1),(b1052,1),(b198,1),(b899,1),(b45,1),(b374,1),(b539,1),(b901,1),(b318,1),(b1347,1),(b1325,1),(b352,1),(b202,1),(b2210,1),(b429,1),(b705,1),(b431,1),(b260,1),(b508,1),(b265,1),(b203,1),(b905,1),(b576,1),(b1348,1),(b206,1),(b329,1),(b1423,1),(b831,1),(b1604,1),(b155,1),(b1005,1),(b393,1),(b277,1),(b3153,1),(b82,1),(b588,1),(b3468,1),(b3156,1),(b1305,1),(b1696,1),(b959,1),(b1453,1),(b3161,1),(b3469,1),(b3206,1),(b2444,1),(b459,1),(b3209,1),(b3473,1),(b3221,1)],9),
    ([(b0,207),(b1,70),(b2,28),(b3,26),(b4,16),(b5,10),(b6,6),(b7,8),(b8,6),(b9,2),(b10,5),(b11,4),(b56,4),(b12,7),(b13,3),(b14,3),(b15,2),(b16,2),(b17,1),(b19,1),(b20,1),(b121,1),(b21,1),(b22,1),(b24,1),(b25,1),(b26,1),(b359,1),(b176,2),(b89,1),(b41,2),(b126,1),(b227,2),(b29,2),(b31,1),(b306,1),(b125,2),(b292,1),(b365,1),(b34,2),(b726,1),(b36,1),(b67,1),(b228,2),(b375,1),(b555,1),(b39,1),(b65,1),(b351,1),(b284,1),(b370,1),(b1154,1),(b566,1),(b73,1),(b83,1),(b419,1),(b134,1),(b196,1),(b420,1),(b250,1),(b601,1),(b49,1),(b849,1),(b377,1),(b318,1),(b2556,1),(b3163,1),(b468,1),(b380,1),(b3474,1),(b381,1),(b55,1),(b941,1),(b605,1),(b3223,1),(b1697,1),(b904,1),(b3224,1),(b1429,1),(b2718,1),(b2492,1),(b947,1),(b1526,1),(b2719,1),(b440,1),(b2720,1),(b3475,1),(b155,1),(b2512,1),(b2721,1),(b978,1),(b3167,1),(b3476,1),(b613,1),(b2722,1),(b158,1),(b395,1),(b3477,1),(b2791,1),(b1314,1),(b2408,1),(b217,1),(b1149,1),(b1531,1),(b1729,1),(b734,1),(b1475,1),(b3233,1),(b735,1),(b3235,1),(b3237,1),(b2449,1),(b492,1),(b2409,1)],9),
    ([(b0,180),(b1,69),(b2,35),(b3,27),(b4,9),(b5,12),(b6,7),(b7,6),(b8,10),(b9,3),(b10,2),(b11,3),(b56,4),(b12,2),(b13,3),(b14,3),(b47,1),(b15,1),(b93,2),(b16,1),(b17,1),(b18,1),(b19,1),(b20,4),(b121,2),(b22,3),(b24,1),(b26,1),(b27,1),(b359,1),(b28,2),(b94,1),(b41,2),(b227,1),(b29,2),(b31,1),(b124,1),(b87,2),(b125,1),(b292,1),(b365,2),(b34,3),(b179,1),(b275,1),(b37,1),(b307,1),(b485,1),(b38,1),(b40,1),(b65,1),(b243,1),(b161,1),(b500,1),(b671,1),(b284,1),(b369,1),(b635,1),(b195,1),(b649,1),(b642,1),(b466,1),(b2170,1),(b419,1),(b956,1),(b2723,1),(b501,1),(b1568,1),(b1075,1),(b313,1),(b740,1),(b1532,1),(b1897,1),(b872,1),(b52,1),(b425,1),(b319,1),(b141,1),(b3238,1),(b743,1),(b470,1),(b1607,1),(b2725,1),(b3239,1),(b55,1),(b744,1),(b1322,1),(b1744,1),(b2503,1),(b265,1),(b1158,1),(b204,1),(b1000,1),(b329,1),(b2792,1),(b207,1),(b3478,1),(b3241,1),(b747,1),(b210,1),(b2514,1),(b2727,1),(b859,1),(b1489,1),(b2728,1),(b3070,1),(b1901,1),(b776,1),(b3245,1),(b217,1),(b518,1),(b3073,1),(b1618,1),(b2453,1),(b233,1),(b898,1),(b3074,1),(b2660,1)],9),
    ([(b0,224),(b1,70),(b2,38),(b3,25),(b4,11),(b5,10),(b6,2),(b7,11),(b8,3),(b9,8),(b10,9),(b11,3),(b56,1),(b12,3),(b13,1),(b14,1),(b47,1),(b15,2),(b93,2),(b16,3),(b17,1),(b18,1),(b19,3),(b20,2),(b71,1),(b23,1),(b25,3),(b26,1),(b27,1),(b359,1),(b86,1),(b122,1),(b29,1),(b30,2),(b31,1),(b123,1),(b299,1),(b125,1),(b292,1),(b34,1),(b726,2),(b242,2),(b36,1),(b275,1),(b67,1),(b228,1),(b258,1),(b39,2),(b192,1),(b65,1),(b308,1),(b500,2),(b245,1),(b1419,1),(b370,1),(b131,1),(b247,1),(b466,1),(b1052,1),(b687,1),(b1040,1),(b881,1),(b374,1),(b200,1),(b377,1),(b1701,1),(b52,1),(b201,1),(b3075,1),(b1211,1),(b1858,1),(b902,1),(b379,1),(b380,1),(b430,1),(b260,1),(b575,1),(b265,2),(b1382,1),(b2732,1),(b546,1),(b823,1),(b333,1),(b2260,1),(b268,1),(b2662,1),(b1547,1),(b274,1),(b1503,1),(b2471,1),(b2736,1),(b859,1),(b277,1),(b801,1),(b2261,1),(b280,1),(b2791,1),(b2262,1),(b1623,1),(b2656,1),(b2665,1),(b1784,1),(b921,1),(b2659,1),(b3308,1),(b2669,1),(b3077,1),(b2278,1)],9),
    ([(b0,186),(b1,75),(b2,35),(b3,29),(b4,8),(b5,9),(b6,8),(b7,11),(b8,3),(b9,2),(b10,4),(b11,3),(b56,8),(b12,2),(b13,3),(b14,3),(b15,4),(b93,2),(b50,2),(b17,2),(b18,3),(b19,1),(b20,2),(b121,1),(b21,1),(b24,2),(b25,1),(b26,1),(b176,1),(b28,1),(b288,1),(b86,1),(b41,1),(b126,1),(b122,2),(b29,1),(b30,1),(b31,2),(b123,1),(b138,1),(b32,1),(b33,1),(b242,1),(b36,1),(b37,1),(b228,1),(b39,1),(b65,1),(b1140,1),(b308,1),(b289,1),(b480,1),(b149,1),(b1154,1),(b195,1),(b649,1),(b143,1),(b420,1),(b784,1),(b249,1),(b602,1),(b849,1),(b759,1),(b1790,1),(b318,1),(b2670,1),(b1559,1),(b2749,1),(b850,1),(b1911,1),(b357,1),(b1171,1),(b821,1),(b325,1),(b2671,1),(b2245,1),(b904,1),(b745,1),(b204,1),(b764,1),(b1214,1),(b2792,1),(b2246,1),(b1289,1),(b547,1),(b3479,1),(b3064,1),(b3480,1),(b2279,1),(b1638,1),(b1794,1),(b551,1),(b3254,1),(b734,1),(b622,1),(b3322,1),(b3481,1),(b959,1),(b2676,1),(b735,1),(b2283,1),(b1663,1),(b3484,1),(b2290,1),(b3078,1),(b2660,1)],9)]
    791 3497463794683810852382927853236296287913491178606362240182471980432312772604203957158468877596972268481775257622546293923627450122458966303463263220619506275141325977707639174993054903665571343498977318715772386601021736907930810114956075348758530465779733077314864762786398383686497458014666494624320901641988351981917432249309291780547963624463697671994208472729854628387025962255773222667591979599253073307564948570817781400057347278321953282343042704162916294838621843310992621542179712571456380128641983348471582816176376178018706216137507074163116535848393456591596331394299729432772301492202366392289804603986304977549446427830441139156390080675840000000000000000000000000000000000000 801 17300257309866382959765983532022701631795205819686601865736901008897590255993762952969693561138288325032346466815939399808664543882325557801659628627630595534049447906276642257035489237353274080804934402235079042986633561228504536906470092668210578734448023831585169668972713652170066798794967164174021281493244424290463748786377546128535311733331961276112223743442025817477801940958198965613762531434128636134315317749764006232957468343877714698651222519288267474850757277704999238684989887588042284600486018616721490283275844945558279110327678300149645160594887410431398608172069668740370324339804371834625801780445790774976037483375869363598717171080662022358934812350218240000000000000000000000000 (by decide) (by decide +kernel)

lemma trajectory : Run 521 169411865133839586338687707303949306250812481081574196549119301568921845618885755575476825284696333969764887600563188334124143854043728630597180842603057940985520684468321335465235881735340062303503344385890326201694950154151925269014929187698068925651828043734798873130175815926339270544102827925952122924020294032386273013519873616990710879669506496994904855030431540316834913249035854873188975271583439102906350960640000000000000000 801 17300257309866382959765983532022701631795205819686601865736901008897590255993762952969693561138288325032346466815939399808664543882325557801659628627630595534049447906276642257035489237353274080804934402235079042986633561228504536906470092668210578734448023831585169668972713652170066798794967164174021281493244424290463748786377546128535311733331961276112223743442025817477801940958198965613762531434128636134315317749764006232957468343877714698651222519288267474850757277704999238684989887588042284600486018616721490283275844945558279110327678300149645160594887410431398608172069668740370324339804371834625801780445790774976037483375869363598717171080662022358934812350218240000000000000000000000000 :=
  (glue (glue (glue (glue pass521 (glue pass531 pass541)) (glue (glue pass551 pass561) (glue pass571 pass581))) (glue (glue pass591 (glue pass601 pass611)) (glue (glue pass621 pass631) (glue pass641 pass651)))) (glue (glue (glue pass661 (glue pass671 pass681)) (glue (glue pass691 pass701) (glue pass711 pass721))) (glue (glue pass731 (glue pass741 pass751)) (glue (glue pass761 pass771) (glue pass781 pass791)))))

end Iter7497

theorem OMA.solution : OMA.R_oeis_a007497_R2_H4_R1.H3 :=
  Iter7497.trajectory
