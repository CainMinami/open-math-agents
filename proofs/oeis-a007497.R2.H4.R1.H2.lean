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
def b2 : P := ⟨7,by decide +kernel⟩
def b3 : P := ⟨5,by decide +kernel⟩
def b4 : P := ⟨31,by decide +kernel⟩
def b5 : P := ⟨127,by decide +kernel⟩
def b6 : P := ⟨13,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b7 : P := certify 8191 13 17 [b0,b1,b1,b3,b2,b6] (by decide +kernel)
def b8 : P := ⟨43,by decide +kernel⟩
def b9 : P := ⟨11,by decide +kernel⟩
def b10 : P := ⟨23,by decide +kernel⟩
def b11 : P := ⟨89,by decide +kernel⟩
def b12 : P := ⟨17,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b13 : P := certify 3221 12 10 [b0,b0,b3,b2,b10] (by decide +kernel)
def b14 : P := ⟨179,by decide +kernel⟩
def b15 : P := ⟨19,by decide +kernel⟩
def b16 : P := ⟨151,by decide +kernel⟩
def b17 : P := ⟨61,by decide +kernel⟩
def b18 : P := ⟨73,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b19 : P := certify 262657 19 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b15] (by decide +kernel)
def b20 : P := ⟨37,by decide +kernel⟩
def b21 : P := ⟨47,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b22 : P := certify 11939 14 2 [b0,b21,b5] (by decide +kernel)
def b23 : P := ⟨199,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b24 : P := certify 257 9 3 [b0,b0,b0,b0,b0,b0,b0,b0] (by decide +kernel)
set_option maxRecDepth 8192 in
def b25 : P := certify 337 9 10 [b0,b0,b0,b0,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b26 : P := certify 524287 19 3 [b0,b1,b1,b1,b2,b15,b18] (by decide +kernel)
def b27 : P := ⟨109,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b28 : P := certify 1093 11 5 [b0,b0,b1,b2,b6] (by decide +kernel)
def b29 : P := ⟨67,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b30 : P := certify 547 10 2 [b0,b1,b2,b6] (by decide +kernel)
def b31 : P := ⟨137,by decide +kernel⟩
def b32 : P := ⟨71,by decide +kernel⟩
def b33 : P := ⟨241,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b34 : P := certify 331 9 3 [b0,b1,b3,b9] (by decide +kernel)
def b35 : P := ⟨41,by decide +kernel⟩
def b36 : P := ⟨83,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b37 : P := certify 131071 17 3 [b0,b1,b3,b12,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b38 : P := certify 293 9 2 [b0,b0,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b39 : P := certify 599479 20 6 [b0,b1,b9,b4,b38] (by decide +kernel)
def b40 : P := ⟨107,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b41 : P := certify 2141 12 2 [b0,b0,b3,b40] (by decide +kernel)
def b42 : P := ⟨29,by decide +kernel⟩
def b43 : P := ⟨113,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b44 : P := certify 2731 12 3 [b0,b1,b3,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b45 : P := certify 683 10 5 [b0,b9,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b46 : P := certify 757 10 2 [b0,b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b47 : P := certify 379 9 2 [b0,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b48 : P := certify 601 10 7 [b0,b0,b0,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b49 : P := certify 1801 11 11 [b0,b0,b0,b1,b1,b3,b3] (by decide +kernel)
def b50 : P := ⟨53,by decide +kernel⟩
def b51 : P := ⟨181,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b52 : P := certify 43691 16 6 [b0,b3,b12,b24] (by decide +kernel)
def b53 : P := ⟨97,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b54 : P := certify 178481 18 3 [b0,b0,b0,b0,b3,b10,b53] (by decide +kernel)
def b55 : P := ⟨197,by decide +kernel⟩
def b56 : P := ⟨223,by decide +kernel⟩
def b57 : P := ⟨167,by decide +kernel⟩
def b58 : P := ⟨173,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b59 : P := certify 1039 11 3 [b0,b1,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b60 : P := certify 616318177 30 5 [b0,b0,b0,b0,b0,b1,b20,b57,b59] (by decide +kernel)
set_option maxRecDepth 8192 in
def b61 : P := certify 21391 15 6 [b0,b1,b3,b10,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b62 : P := certify 898423 20 3 [b0,b1,b2,b61] (by decide +kernel)
set_option maxRecDepth 8192 in
def b63 : P := certify 4733 13 5 [b0,b0,b2,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b64 : P := certify 5419 13 3 [b0,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b65 : P := certify 367 9 6 [b0,b1,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b66 : P := certify 112303 17 3 [b0,b1,b1,b12,b65] (by decide +kernel)
def b67 : P := ⟨131,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b68 : P := certify 263 9 5 [b0,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b69 : P := certify 271 9 6 [b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b70 : P := certify 7019 13 2 [b0,b9,b9,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b71 : P := certify 397 9 5 [b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b72 : P := certify 2113 12 5 [b0,b0,b0,b0,b0,b0,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b73 : P := certify 307 9 5 [b0,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b74 : P := certify 2801 12 3 [b0,b0,b0,b0,b3,b3,b2] (by decide +kernel)
def b75 : P := ⟨233,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b76 : P := certify 467 9 2 [b0,b75] (by decide +kernel)
def b77 : P := ⟨157,by decide +kernel⟩
def b78 : P := ⟨79,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b79 : P := certify 431 9 7 [b0,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b80 : P := certify 9719 14 17 [b0,b8,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b81 : P := certify 2713 12 5 [b0,b0,b0,b1,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b82 : P := certify 2099863 22 3 [b0,b1,b1,b8,b81] (by decide +kernel)
set_option maxRecDepth 8192 in
def b83 : P := certify 2351 12 13 [b0,b3,b3,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b84 : P := certify 4513 13 7 [b0,b0,b0,b0,b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b85 : P := certify 569 10 3 [b0,b0,b0,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b86 : P := certify 13264529 24 3 [b0,b0,b0,b0,b4,b21,b85] (by decide +kernel)
def b87 : P := ⟨239,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b88 : P := certify 442151 19 13 [b0,b3,b3,b20,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b89 : P := certify 797161 20 17 [b0,b0,b0,b1,b3,b2,b6,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b90 : P := certify 398581 19 2 [b0,b0,b1,b3,b2,b6,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b91 : P := certify 617 10 3 [b0,b0,b0,b2,b9] (by decide +kernel)
def b92 : P := ⟨103,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b93 : P := certify 174763 18 17 [b0,b1,b1,b2,b15,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b94 : P := certify 2796203 22 5 [b0,b10,b11,b45] (by decide +kernel)
set_option maxRecDepth 8192 in
def b95 : P := certify 5233 13 10 [b0,b0,b0,b0,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b96 : P := certify 2617 12 5 [b0,b0,b0,b1,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b97 : P := certify 3851 12 2 [b0,b3,b3,b2,b9] (by decide +kernel)
def b98 : P := ⟨163,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b99 : P := certify 13367 14 5 [b0,b35,b98] (by decide +kernel)
def b100 : P := ⟨59,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b101 : P := certify 8501 14 7 [b0,b0,b3,b3,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b102 : P := certify 164511353 28 3 [b0,b0,b0,b35,b100,b101] (by decide +kernel)
def b103 : P := ⟨139,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b104 : P := certify 557 10 2 [b0,b0,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b105 : P := certify 911 10 17 [b0,b3,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b106 : P := certify 15241 14 11 [b0,b0,b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b107 : P := certify 7621 13 2 [b0,b0,b1,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b108 : P := certify 2147483647 31 7 [b0,b1,b1,b2,b9,b4,b16,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b109 : P := certify 15790321 24 19 [b0,b0,b0,b0,b1,b1,b3,b2,b6,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b110 : P := certify 1361 11 3 [b0,b0,b0,b0,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b111 : P := certify 5801 13 3 [b0,b0,b0,b3,b3,b42] (by decide +kernel)
def b112 : P := ⟨227,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b113 : P := certify 967 10 5 [b0,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b114 : P := certify 1201 11 11 [b0,b0,b0,b0,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b115 : P := certify 65537 17 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0] (by decide +kernel)
set_option maxRecDepth 8192 in
def b116 : P := certify 4432676798593 43 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b2,b8,b25,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b117 : P := certify 10433 14 3 [b0,b0,b0,b0,b0,b0,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b118 : P := certify 125197 17 2 [b0,b0,b1,b117] (by decide +kernel)
set_option maxRecDepth 8192 in
def b119 : P := certify 751183 20 5 [b0,b1,b118] (by decide +kernel)
set_option maxRecDepth 8192 in
def b120 : P := certify 6296415907 33 3 [b0,b1,b9,b5,b119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b121 : P := certify 100742654513 37 3 [b0,b0,b0,b0,b120] (by decide +kernel)
set_option maxRecDepth 8192 in
def b122 : P := certify 201485309027 38 2 [b0,b121] (by decide +kernel)
set_option maxRecDepth 8192 in
def b123 : P := certify 7589 13 2 [b0,b0,b2,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b124 : P := certify 2212471 22 6 [b0,b1,b1,b3,b6,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b125 : P := certify 347 9 2 [b0,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b126 : P := certify 797 10 2 [b0,b0,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b127 : P := certify 439 9 15 [b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b128 : P := certify 122921 17 3 [b0,b0,b0,b3,b2,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b129 : P := certify 1103 11 5 [b0,b15,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b130 : P := certify 2089 12 7 [b0,b0,b0,b1,b1,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b131 : P := certify 4561 13 11 [b0,b0,b0,b0,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b132 : P := certify 6829 13 2 [b0,b0,b1,b85] (by decide +kernel)
set_option maxRecDepth 8192 in
def b133 : P := certify 2281 12 7 [b0,b0,b0,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b134 : P := certify 1063 11 3 [b0,b1,b1,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b135 : P := certify 1871 11 14 [b0,b3,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b136 : P := certify 34511 16 7 [b0,b3,b2,b12,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b137 : P := certify 359 9 7 [b0,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b138 : P := certify 719 10 11 [b0,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b139 : P := certify 19531 15 13 [b0,b1,b1,b3,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b140 : P := certify 1321 11 13 [b0,b0,b0,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b141 : P := certify 661 10 2 [b0,b0,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b142 : P := certify 715827883 30 5 [b0,b1,b2,b9,b4,b16,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b143 : P := certify 2179 12 7 [b0,b1,b1,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b144 : P := certify 3033169 22 7 [b0,b0,b0,b0,b1,b42,b143] (by decide +kernel)
set_option maxRecDepth 8192 in
def b145 : P := certify 32377 15 5 [b0,b0,b0,b1,b15,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b146 : P := certify 619 10 2 [b0,b1,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b147 : P := certify 43331 16 2 [b0,b3,b2,b146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b148 : P := certify 10639 14 6 [b0,b1,b1,b1,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b149 : P := certify 1212847 21 5 [b0,b1,b15,b148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b150 : P := certify 16189 14 2 [b0,b0,b1,b15,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b151 : P := certify 389 9 2 [b0,b0,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b152 : P := certify 121369 17 7 [b0,b0,b0,b1,b6,b151] (by decide +kernel)
def b153 : P := ⟨229,by decide +kernel⟩
def b154 : P := ⟨101,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b155 : P := certify 809 10 3 [b0,b0,b0,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b156 : P := certify 1619 11 2 [b0,b155] (by decide +kernel)
set_option maxRecDepth 8192 in
def b157 : P := certify 631 10 3 [b0,b1,b1,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b158 : P := certify 1597 11 11 [b0,b0,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b159 : P := certify 23311 15 3 [b0,b1,b1,b3,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b160 : P := certify 363889 19 13 [b0,b0,b0,b0,b1,b1,b2,b15,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b161 : P := certify 827 10 2 [b0,b2,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b162 : P := certify 36389 16 3 [b0,b0,b9,b161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b163 : P := certify 1213 11 2 [b0,b0,b1,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b164 : P := certify 607 10 3 [b0,b1,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b165 : P := certify 673 10 5 [b0,b0,b0,b0,b0,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b166 : P := certify 1181 11 7 [b0,b0,b3,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b167 : P := certify 5229043 23 26 [b0,b1,b2,b6,b17,b77] (by decide +kernel)
set_option maxRecDepth 8192 in
def b168 : P := certify 829 10 2 [b0,b0,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b169 : P := certify 401 9 3 [b0,b0,b0,b0,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b170 : P := certify 1307261 21 2 [b0,b0,b3,b98,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b171 : P := certify 313 9 10 [b0,b0,b0,b1,b6] (by decide +kernel)
def b172 : P := ⟨193,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b173 : P := certify 433 9 5 [b0,b0,b0,b0,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b174 : P := certify 269 9 2 [b0,b0,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b175 : P := certify 38737 16 5 [b0,b0,b0,b0,b1,b1,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b176 : P := certify 461 9 2 [b0,b0,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b177 : P := certify 2767 12 3 [b0,b1,b176] (by decide +kernel)
def b178 : P := ⟨191,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b179 : P := certify 409 9 21 [b0,b0,b0,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b180 : P := certify 2143 12 3 [b0,b1,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b181 : P := certify 11119 14 3 [b0,b1,b12,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b182 : P := certify 281 9 3 [b0,b0,b0,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b183 : P := certify 30941 15 2 [b0,b0,b3,b2,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b184 : P := certify 1231 11 3 [b0,b1,b3,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b185 : P := certify 86171 17 7 [b0,b3,b2,b184] (by decide +kernel)
set_option maxRecDepth 8192 in
def b186 : P := certify 5113 13 19 [b0,b0,b0,b1,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b187 : P := certify 2557 12 2 [b0,b0,b1,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b188 : P := certify 1279 11 3 [b0,b1,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b189 : P := certify 368089 19 11 [b0,b0,b0,b1,b2,b2,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b190 : P := certify 36809 16 3 [b0,b0,b0,b8,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b191 : P := certify 881 10 3 [b0,b0,b0,b0,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b192 : P := certify 3191 12 11 [b0,b3,b9,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b193 : P := certify 201961 18 13 [b0,b0,b0,b1,b1,b1,b3,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b194 : P := certify 100981 17 7 [b0,b0,b1,b1,b1,b3,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b195 : P := certify 7213 13 5 [b0,b0,b1,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b196 : P := certify 1001523179 30 2 [b0,b10,b42,b20,b92,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b197 : P := certify 3607 12 5 [b0,b1,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b198 : P := certify 6361 13 19 [b0,b0,b0,b1,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b199 : P := certify 69431 17 13 [b0,b3,b50,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b200 : P := certify 6551 13 17 [b0,b3,b3,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b201 : P := certify 170327 18 5 [b0,b6,b200] (by decide +kernel)
set_option maxRecDepth 8192 in
def b202 : P := certify 2384579 22 2 [b0,b2,b201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b203 : P := certify 20394401 25 3 [b0,b0,b0,b0,b0,b3,b3,b6,b20,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b204 : P := certify 277 9 5 [b0,b0,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b205 : P := certify 1753 11 7 [b0,b0,b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b206 : P := certify 3181 12 7 [b0,b0,b1,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b207 : P := certify 3613 12 2 [b0,b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b208 : P := certify 877 10 2 [b0,b0,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b209 : P := certify 7321 13 7 [b0,b0,b0,b1,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b210 : P := certify 499 9 7 [b0,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b211 : P := certify 523 10 2 [b0,b1,b1,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b212 : P := certify 179951 18 7 [b0,b3,b3,b100,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b213 : P := certify 421 9 2 [b0,b0,b1,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b214 : P := certify 8060489 23 3 [b0,b0,b0,b10,b32,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b215 : P := certify 3203431780337 42 3 [b0,b0,b0,b0,b100,b213,b214] (by decide +kernel)
set_option maxRecDepth 8192 in
def b216 : P := certify 136193 18 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b217 : P := certify 349 9 2 [b0,b0,b1,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b218 : P := certify 18149 15 2 [b0,b0,b6,b217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b219 : P := certify 145193 18 3 [b0,b0,b0,b218] (by decide +kernel)
set_option maxRecDepth 8192 in
def b220 : P := certify 3457 12 7 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b221 : P := certify 22699 15 12 [b0,b1,b1,b6,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b222 : P := certify 61681 16 29 [b0,b0,b0,b0,b1,b3,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b223 : P := certify 457 9 13 [b0,b0,b0,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b224 : P := certify 30841 15 7 [b0,b0,b0,b1,b3,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b225 : P := certify 88741 17 2 [b0,b0,b1,b1,b3,b12,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b226 : P := certify 525313 20 5 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b227 : P := certify 2203 12 5 [b0,b1,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b228 : P := certify 44371 16 2 [b0,b1,b1,b3,b12,b42] (by decide +kernel)
def b229 : P := ⟨211,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b230 : P := certify 11093 14 2 [b0,b0,b21,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b231 : P := certify 92737 17 5 [b0,b0,b0,b0,b0,b0,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b232 : P := certify 1289 11 6 [b0,b0,b0,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b233 : P := certify 649657 20 5 [b0,b0,b0,b1,b1,b2,b232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b234 : P := certify 487 9 3 [b0,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b235 : P := certify 521 10 3 [b0,b0,b0,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b236 : P := certify 45319 16 3 [b0,b1,b2,b6,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b237 : P := certify 3500201 22 3 [b0,b0,b0,b3,b3,b9,b20,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b238 : P := certify 3571 12 2 [b0,b1,b3,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b239 : P := certify 947 10 2 [b0,b9,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b240 : P := certify 41669 16 2 [b0,b0,b9,b239] (by decide +kernel)
set_option maxRecDepth 8192 in
def b241 : P := certify 583367 20 5 [b0,b2,b240] (by decide +kernel)
set_option maxRecDepth 8192 in
def b242 : P := certify 3169 12 7 [b0,b0,b0,b0,b0,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b243 : P := certify 317 9 2 [b0,b0,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b244 : P := certify 87211 17 13 [b0,b1,b1,b1,b3,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b245 : P := certify 991 10 6 [b0,b1,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b246 : P := certify 21803 15 2 [b0,b9,b245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b247 : P := certify 733 10 6 [b0,b0,b1,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b248 : P := certify 1609669 21 6 [b0,b0,b1,b1,b17,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b249 : P := certify 8620289 24 3 [b0,b0,b0,b0,b0,b0,b0,b0,b16,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b250 : P := certify 2534364967 32 3 [b0,b1,b2,b2,b249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b251 : P := certify 145295143558111 48 7 [b0,b1,b1,b3,b2,b2,b6,b250] (by decide +kernel)
set_option maxRecDepth 8192 in
def b252 : P := certify 160967 18 5 [b0,b6,b35,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b253 : P := certify 941 10 2 [b0,b0,b3,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b254 : P := certify 1823659 21 2 [b0,b1,b12,b15,b253] (by decide +kernel)
set_option maxRecDepth 8192 in
def b255 : P := certify 1659529691 31 2 [b0,b3,b2,b6,b254] (by decide +kernel)
set_option maxRecDepth 8192 in
def b256 : P := certify 3319059383 32 5 [b0,b255] (by decide +kernel)
set_option maxRecDepth 8192 in
def b257 : P := certify 19914356299 35 2 [b0,b1,b256] (by decide +kernel)
set_option maxRecDepth 8192 in
def b258 : P := certify 238972275589 38 2 [b0,b0,b1,b257] (by decide +kernel)
set_option maxRecDepth 8192 in
def b259 : P := certify 353 9 3 [b0,b0,b0,b0,b0,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b260 : P := certify 1087 11 3 [b0,b1,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b261 : P := certify 5367751 23 3 [b0,b1,b3,b3,b3,b12,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b262 : P := certify 225445543 28 3 [b0,b1,b2,b261] (by decide +kernel)
set_option maxRecDepth 8192 in
def b263 : P := certify 23897227559 35 7 [b0,b50,b262] (by decide +kernel)
set_option maxRecDepth 8192 in
def b264 : P := certify 311 9 17 [b0,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b265 : P := certify 1861 11 2 [b0,b0,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b266 : P := certify 640333 20 6 [b0,b0,b1,b1,b1,b2,b2,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b267 : P := certify 2521 12 17 [b0,b0,b0,b1,b1,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b268 : P := certify 1613 11 3 [b0,b0,b6,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b269 : P := certify 1621 11 2 [b0,b0,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b270 : P := certify 32668561 25 19 [b0,b0,b0,b0,b1,b1,b3,b12,b12,b77] (by decide +kernel)
set_option maxRecDepth 8192 in
def b271 : P := certify 811 10 3 [b0,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b272 : P := certify 19993 15 10 [b0,b0,b0,b1,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b273 : P := certify 769 10 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b274 : P := certify 701 10 2 [b0,b0,b3,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b275 : P := certify 70841 17 3 [b0,b0,b0,b3,b2,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b276 : P := certify 953 10 3 [b0,b0,b0,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b277 : P := certify 5903 13 5 [b0,b6,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b278 : P := certify 11807 14 5 [b0,b277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b279 : P := certify 26317 15 6 [b0,b0,b1,b1,b12,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b280 : P := certify 13159 14 3 [b0,b1,b1,b12,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b281 : P := certify 1723 11 3 [b0,b1,b2,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b282 : P := certify 1777 11 5 [b0,b0,b0,b0,b1,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b283 : P := certify 8951 14 13 [b0,b3,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b284 : P := certify 3911 12 13 [b0,b3,b12,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b285 : P := certify 7823 13 5 [b0,b284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b286 : P := certify 391151 19 13 [b0,b3,b3,b285] (by decide +kernel)
set_option maxRecDepth 8192 in
def b287 : P := certify 116131 17 2 [b0,b1,b3,b2,b2,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b288 : P := certify 25781083 25 5 [b0,b1,b20,b287] (by decide +kernel)
set_option maxRecDepth 8192 in
def b289 : P := certify 373 9 2 [b0,b0,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b290 : P := certify 8221 14 2 [b0,b0,b1,b3,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b291 : P := certify 920753 20 3 [b0,b0,b0,b0,b2,b290] (by decide +kernel)
set_option maxRecDepth 8192 in
def b292 : P := certify 8209 14 7 [b0,b0,b0,b0,b1,b1,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b293 : P := certify 821 10 2 [b0,b0,b3,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b294 : P := certify 6091 13 7 [b0,b1,b3,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b295 : P := certify 121789 17 6 [b0,b0,b1,b1,b12,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b296 : P := certify 1609 11 7 [b0,b0,b0,b1,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b297 : P := certify 228479 18 11 [b0,b32,b296] (by decide +kernel)
set_option maxRecDepth 8192 in
def b298 : P := certify 4273 13 5 [b0,b0,b0,b0,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b299 : P := certify 17093 15 2 [b0,b0,b298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b300 : P := certify 48544121 26 3 [b0,b0,b0,b3,b32,b299] (by decide +kernel)
set_option maxRecDepth 8192 in
def b301 : P := certify 7349 13 2 [b0,b0,b9,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b302 : P := certify 212885833 28 11 [b0,b0,b0,b1,b12,b32,b301] (by decide +kernel)
set_option maxRecDepth 8192 in
def b303 : P := certify 283 9 3 [b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b304 : P := certify 641 10 3 [b0,b0,b0,b0,b0,b0,b0,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b305 : P := certify 761 10 6 [b0,b0,b0,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b306 : P := certify 1523 11 2 [b0,b305] (by decide +kernel)
set_option maxRecDepth 8192 in
def b307 : P := certify 21149 15 3 [b0,b0,b12,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b308 : P := certify 292561 19 7 [b0,b0,b0,b0,b1,b3,b10,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b309 : P := certify 1283 11 2 [b0,b304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b310 : P := certify 7699 13 3 [b0,b1,b309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b311 : P := certify 2677 12 2 [b0,b0,b1,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b312 : P := certify 193707721 28 59 [b0,b0,b0,b1,b1,b1,b3,b29,b311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b313 : P := certify 2551 12 6 [b0,b1,b3,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b314 : P := certify 1423 11 3 [b0,b1,b1,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b315 : P := certify 8539 14 2 [b0,b1,b314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b316 : P := certify 761838257287 40 3 [b0,b1,b1,b42,b29,b313,b315] (by decide +kernel)
set_option maxRecDepth 8192 in
def b317 : P := certify 11321 14 3 [b0,b0,b0,b3,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b318 : P := certify 67927 17 3 [b0,b1,b317] (by decide +kernel)
set_option maxRecDepth 8192 in
def b319 : P := certify 1693 11 2 [b0,b0,b1,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b320 : P := certify 10159 14 3 [b0,b1,b319] (by decide +kernel)
set_option maxRecDepth 8192 in
def b321 : P := certify 1401943 21 5 [b0,b1,b10,b320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b322 : P := certify 727 10 5 [b0,b1,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b323 : P := certify 7450297 23 35 [b0,b0,b0,b1,b2,b17,b322] (by decide +kernel)
def b324 : P := ⟨149,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b325 : P := certify 5653 13 5 [b0,b0,b1,b1,b77] (by decide +kernel)
set_option maxRecDepth 8192 in
def b326 : P := certify 1123 11 2 [b0,b1,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b327 : P := certify 14281 14 19 [b0,b0,b0,b1,b3,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b328 : P := certify 13339 14 2 [b0,b1,b1,b1,b6,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b329 : P := certify 293459 19 2 [b0,b9,b328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b330 : P := certify 12207031 24 6 [b0,b1,b3,b9,b32,b235] (by decide +kernel)
set_option maxRecDepth 8192 in
def b331 : P := certify 2932031007403 42 3 [b0,b1,b2,b2,b8,b5,b25,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b332 : P := certify 571 10 3 [b0,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b333 : P := certify 9137 14 3 [b0,b0,b0,b0,b332] (by decide +kernel)
set_option maxRecDepth 8192 in
def b334 : P := certify 2991673 22 7 [b0,b0,b0,b1,b1,b20,b326] (by decide +kernel)
set_option maxRecDepth 8192 in
def b335 : P := certify 8831418697 34 15 [b0,b0,b0,b1,b1,b35,b334] (by decide +kernel)
set_option maxRecDepth 8192 in
def b336 : P := certify 28537 15 5 [b0,b0,b0,b1,b42,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b337 : P := certify 2213 12 2 [b0,b0,b2,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b338 : P := certify 252283 18 3 [b0,b1,b15,b337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b339 : P := certify 351397 19 2 [b0,b0,b1,b1,b8,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b340 : P := certify 20381027 25 2 [b0,b42,b339] (by decide +kernel)
set_option maxRecDepth 8192 in
def b341 : P := certify 2305843009213693951 61 37 [b0,b1,b1,b3,b3,b2,b9,b6,b4,b35,b17,b16,b34,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b342 : P := certify 751 10 3 [b0,b1,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b343 : P := certify 1069 11 6 [b0,b0,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b344 : P := certify 16651 15 2 [b0,b1,b1,b3,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b345 : P := certify 99907 17 2 [b0,b1,b344] (by decide +kernel)
set_option maxRecDepth 8192 in
def b346 : P := certify 3121 12 7 [b0,b0,b0,b0,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b347 : P := certify 14951 14 19 [b0,b3,b3,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b348 : P := certify 24977 15 3 [b0,b0,b0,b0,b2,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b349 : P := certify 1097 11 3 [b0,b0,b0,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b350 : P := certify 4036961 22 3 [b0,b0,b0,b0,b0,b3,b10,b349] (by decide +kernel)
set_option maxRecDepth 8192 in
def b351 : P := certify 6247 13 5 [b0,b1,b1,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b352 : P := certify 2473813 22 2 [b0,b0,b1,b1,b9,b351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b353 : P := certify 1098372973 31 5 [b0,b0,b1,b20,b352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b354 : P := certify 2646507710984041 52 13 [b0,b0,b0,b1,b1,b1,b3,b10,b53,b353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b355 : P := certify 8713 14 5 [b0,b0,b0,b1,b1,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b356 : P := certify 672827 20 2 [b0,b2,b9,b12,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b357 : P := certify 14015431 24 6 [b0,b1,b1,b1,b1,b3,b9,b9,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b358 : P := certify 151871210317 38 2 [b0,b0,b1,b1,b2,b8,b357] (by decide +kernel)
set_option maxRecDepth 8192 in
def b359 : P := certify 18199 15 11 [b0,b1,b1,b1,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b360 : P := certify 1310329 21 7 [b0,b0,b0,b1,b1,b359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b361 : P := certify 13528921548413 44 2 [b0,b0,b15,b18,b265,b360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b362 : P := certify 581283643249112959 60 6 [b0,b1,b1,b2,b9,b4,b361] (by decide +kernel)
set_option maxRecDepth 8192 in
def b363 : P := certify 4357 13 2 [b0,b0,b1,b1,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b364 : P := certify 8011 13 14 [b0,b1,b1,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b365 : P := certify 816547 20 3 [b0,b1,b10,b17,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b366 : P := certify 218834597 28 2 [b0,b0,b29,b365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b367 : P := certify 278639 19 7 [b0,b5,b349] (by decide +kernel)
set_option maxRecDepth 8192 in
def b368 : P := certify 3892029553 32 5 [b0,b0,b0,b0,b1,b1,b53,b367] (by decide +kernel)
set_option maxRecDepth 8192 in
def b369 : P := certify 1699 11 3 [b0,b1,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b370 : P := certify 2003 11 5 [b0,b2,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b371 : P := certify 20857 15 10 [b0,b0,b0,b1,b9,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b372 : P := certify 2683 12 2 [b0,b1,b1,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b373 : P := certify 10733 14 2 [b0,b0,b372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b374 : P := certify 21467 15 2 [b0,b373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b375 : P := certify 2188993 22 5 [b0,b0,b0,b0,b0,b0,b1,b6,b208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b376 : P := certify 1789 11 6 [b0,b0,b1,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b377 : P := certify 10429 14 7 [b0,b0,b1,b9,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b378 : P := certify 29581 15 10 [b0,b0,b1,b3,b12,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b379 : P := certify 6481 13 7 [b0,b0,b0,b0,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b380 : P := certify 463 9 3 [b0,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b381 : P := certify 773 10 2 [b0,b0,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b382 : P := certify 9277 14 5 [b0,b0,b1,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b383 : P := certify 4639 13 3 [b0,b1,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b384 : P := certify 787 10 2 [b0,b1,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b385 : P := certify 2298041 22 13 [b0,b0,b0,b3,b18,b384] (by decide +kernel)
set_option maxRecDepth 8192 in
def b386 : P := certify 105465631 27 3 [b0,b1,b3,b68,b99] (by decide +kernel)
set_option maxRecDepth 8192 in
def b387 : P := certify 9361973132609 44 3 [b0,b0,b0,b0,b0,b0,b15,b18,b386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b388 : P := certify 449 9 3 [b0,b0,b0,b0,b0,b0,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b389 : P := certify 3691 12 2 [b0,b1,b1,b3,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b390 : P := certify 127669 17 2 [b0,b0,b1,b148] (by decide +kernel)
set_option maxRecDepth 8192 in
def b391 : P := certify 389621 19 10 [b0,b0,b3,b2,b9,b9,b10] (by decide +kernel)
def b392 : P := ⟨251,by decide +kernel⟩
set_option maxRecDepth 8192 in
def b393 : P := certify 4051 12 10 [b0,b1,b1,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b394 : P := certify 2029 11 2 [b0,b0,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b395 : P := certify 8117 13 2 [b0,b0,b394] (by decide +kernel)
set_option maxRecDepth 8192 in
def b396 : P := certify 64937 16 3 [b0,b0,b0,b395] (by decide +kernel)
set_option maxRecDepth 8192 in
def b397 : P := certify 1013 10 3 [b0,b0,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b398 : P := certify 108943 17 3 [b0,b1,b29,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b399 : P := certify 10052678938039 44 6 [b0,b1,b9,b10,b11,b45,b398] (by decide +kernel)
set_option maxRecDepth 8192 in
def b400 : P := certify 853 10 2 [b0,b0,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b401 : P := certify 1151 11 17 [b0,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b402 : P := certify 36833 16 3 [b0,b0,b0,b0,b0,b401] (by decide +kernel)
set_option maxRecDepth 8192 in
def b403 : P := certify 16148168401 34 22 [b0,b0,b0,b0,b1,b3,b3,b2,b6,b15,b8,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b404 : P := certify 709 10 2 [b0,b0,b1,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b405 : P := certify 18427 15 2 [b0,b1,b20,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b406 : P := certify 110563 17 2 [b0,b1,b405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b407 : P := certify 8269 14 2 [b0,b0,b1,b6,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b408 : P := certify 1277 11 2 [b0,b0,b9,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b409 : P := certify 20261 15 2 [b0,b0,b3,b397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b410 : P := certify 658812288653553079 60 21 [b0,b1,b1,b9,b4,b36,b16,b34,b408,b409] (by decide +kernel)
set_option maxRecDepth 8192 in
def b411 : P := certify 1907 11 2 [b0,b276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b412 : P := certify 3630929 22 6 [b0,b0,b0,b0,b2,b12,b411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b413 : P := certify 350432068432741 49 6 [b0,b0,b1,b3,b2,b10,b53,b92,b412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b414 : P := certify 1427 11 2 [b0,b10,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b415 : P := certify 8563 14 2 [b0,b1,b414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b416 : P := certify 1657 11 11 [b0,b0,b0,b1,b1,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b417 : P := certify 7297429 23 2 [b0,b0,b1,b65,b416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b418 : P := certify 29189717 25 2 [b0,b0,b417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b419 : P := certify 159871 18 6 [b0,b1,b3,b18,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b420 : P := certify 1249 11 7 [b0,b0,b0,b0,b0,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b421 : P := certify 3541 12 7 [b0,b0,b1,b3,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b422 : P := certify 102673 17 5 [b0,b0,b0,b0,b1,b1,b10,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b423 : P := certify 4404047 23 5 [b0,b4,b392,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b424 : P := certify 4177 13 5 [b0,b0,b0,b0,b1,b1,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b425 : P := certify 4217 13 3 [b0,b0,b0,b12,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b426 : P := certify 51871 16 7 [b0,b1,b3,b2,b6,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b427 : P := certify 9857737155463 44 5 [b0,b1,b2,b42,b20,b425,b426] (by decide +kernel)
set_option maxRecDepth 8192 in
def b428 : P := certify 653 10 2 [b0,b0,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b429 : P := certify 1307 11 2 [b0,b428] (by decide +kernel)
set_option maxRecDepth 8192 in
def b430 : P := certify 1229 11 2 [b0,b0,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b431 : P := certify 2459 12 2 [b0,b430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b432 : P := certify 4919 13 13 [b0,b431] (by decide +kernel)
set_option maxRecDepth 8192 in
def b433 : P := certify 9839 14 7 [b0,b432] (by decide +kernel)
set_option maxRecDepth 8192 in
def b434 : P := certify 2857 12 11 [b0,b0,b0,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b435 : P := certify 6529 13 7 [b0,b0,b0,b0,b0,b0,b0,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b436 : P := certify 1429 11 6 [b0,b0,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b437 : P := certify 14449 14 22 [b0,b0,b0,b0,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b438 : P := certify 1772893 21 17 [b0,b0,b1,b1,b9,b9,b9,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b439 : P := certify 1009 10 11 [b0,b0,b0,b0,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b440 : P := certify 1171 11 2 [b0,b1,b1,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b441 : P := certify 305175781 29 6 [b0,b0,b1,b1,b3,b2,b6,b4,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b442 : P := certify 3499 12 2 [b0,b1,b9,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b443 : P := certify 43609 16 14 [b0,b0,b0,b1,b10,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b444 : P := certify 479 9 13 [b0,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b445 : P := certify 3833 12 3 [b0,b0,b0,b444] (by decide +kernel)
set_option maxRecDepth 8192 in
def b446 : P := certify 2687 12 5 [b0,b12,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b447 : P := certify 599 10 7 [b0,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b448 : P := certify 154543 18 3 [b0,b1,b8,b447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b449 : P := certify 60889 16 21 [b0,b0,b0,b1,b8,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b450 : P := certify 202029703 28 3 [b0,b1,b2,b78,b449] (by decide +kernel)
set_option maxRecDepth 8192 in
def b451 : P := certify 36871 16 15 [b0,b1,b3,b430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b452 : P := certify 466344409 29 7 [b0,b0,b0,b1,b12,b4,b451] (by decide +kernel)
set_option maxRecDepth 8192 in
def b453 : P := certify 11177 14 3 [b0,b0,b0,b9,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b454 : P := certify 8583937 24 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b453] (by decide +kernel)
set_option maxRecDepth 8192 in
def b455 : P := certify 1113491139767 41 5 [b0,b78,b293,b454] (by decide +kernel)
set_option maxRecDepth 8192 in
def b456 : P := certify 743 10 5 [b0,b2,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b457 : P := certify 6662063 23 5 [b0,b9,b12,b21,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b458 : P := certify 21523361 25 6 [b0,b0,b0,b0,b0,b3,b12,b35,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b459 : P := certify 25253713 25 5 [b0,b0,b0,b0,b1,b1,b9,b40,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b460 : P := certify 3821 12 3 [b0,b0,b3,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b461 : P := certify 7643 13 2 [b0,b460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b462 : P := certify 15287 14 5 [b0,b461] (by decide +kernel)
set_option maxRecDepth 8192 in
def b463 : P := certify 736435939 30 2 [b0,b1,b2,b4,b20,b462] (by decide +kernel)
set_option maxRecDepth 8192 in
def b464 : P := certify 2593 12 7 [b0,b0,b0,b0,b0,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b465 : P := certify 71119 17 3 [b0,b1,b1,b1,b1,b127] (by decide +kernel)
set_option maxRecDepth 8192 in
def b466 : P := certify 5783 13 7 [b0,b2,b2,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b467 : P := certify 138793 18 5 [b0,b0,b0,b1,b466] (by decide +kernel)
set_option maxRecDepth 8192 in
def b468 : P := certify 12626857 24 10 [b0,b0,b0,b1,b1,b9,b40,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b469 : P := certify 36821797 26 2 [b0,b0,b1,b9,b12,b17,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b470 : P := certify 27409 15 13 [b0,b0,b0,b0,b1,b332] (by decide +kernel)
set_option maxRecDepth 8192 in
def b471 : P := certify 602999 20 11 [b0,b9,b470] (by decide +kernel)
set_option maxRecDepth 8192 in
def b472 : P := certify 97685839 27 6 [b0,b1,b1,b1,b1,b471] (by decide +kernel)
set_option maxRecDepth 8192 in
def b473 : P := certify 1297 11 10 [b0,b0,b0,b0,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b474 : P := certify 2393 12 3 [b0,b0,b0,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b475 : P := certify 9181 14 2 [b0,b0,b1,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b476 : P := certify 203659 18 2 [b0,b1,b2,b6,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b477 : P := certify 1416223 21 3 [b0,b1,b1,b15,b35,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b478 : P := certify 4591 13 11 [b0,b1,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b479 : P := certify 17351 15 11 [b0,b3,b3,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b480 : P := certify 44257 16 5 [b0,b0,b0,b0,b0,b1,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b481 : P := certify 22129 15 19 [b0,b0,b0,b0,b1,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b482 : P := certify 11447 14 5 [b0,b100,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b483 : P := certify 11489 14 3 [b0,b0,b0,b0,b0,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b484 : P := certify 12959 14 7 [b0,b9,b15,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b485 : P := certify 224968241 28 6 [b0,b0,b0,b0,b3,b2,b4,b484] (by decide +kernel)
set_option maxRecDepth 8192 in
def b486 : P := certify 3415403 22 2 [b0,b12,b12,b15,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b487 : P := certify 6113571371 33 2 [b0,b3,b14,b486] (by decide +kernel)
set_option maxRecDepth 8192 in
def b488 : P := certify 13753593975618284111 64 11 [b0,b3,b485,b487] (by decide +kernel)
set_option maxRecDepth 8192 in
def b489 : P := certify 13842607235828485645766393 84 3 [b0,b0,b0,b53,b473,b488] (by decide +kernel)
set_option maxRecDepth 8192 in
def b490 : P := certify 383 9 5 [b0,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b491 : P := certify 12791 14 7 [b0,b3,b188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b492 : P := certify 1009081991 30 11 [b0,b3,b2,b2,b2,b10,b491] (by decide +kernel)
set_option maxRecDepth 8192 in
def b493 : P := certify 527987 20 2 [b0,b12,b50,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b494 : P := certify 2011630471 31 3 [b0,b1,b3,b5,b493] (by decide +kernel)
set_option maxRecDepth 8192 in
def b495 : P := certify 5821 13 6 [b0,b0,b1,b3,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b496 : P := certify 10613 14 2 [b0,b0,b2,b47] (by decide +kernel)
set_option maxRecDepth 8192 in
def b497 : P := certify 37991 16 7 [b0,b3,b42,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b498 : P := certify 75983 17 5 [b0,b497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b499 : P := certify 659 10 2 [b0,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b500 : P := certify 859 10 2 [b0,b1,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b501 : P := certify 190699 18 2 [b0,b1,b20,b500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b502 : P := certify 154826229713 38 5 [b0,b0,b0,b0,b2,b9,b499,b501] (by decide +kernel)
set_option maxRecDepth 8192 in
def b503 : P := certify 309652459427 39 2 [b0,b502] (by decide +kernel)
set_option maxRecDepth 8192 in
def b504 : P := certify 273399736511044418098908817 88 10 [b0,b0,b0,b0,b1,b1,b21,b78,b92,b229,b498,b503] (by decide +kernel)
set_option maxRecDepth 8192 in
def b505 : P := certify 1786393878363164227858270210279 101 3 [b0,b1,b1,b1,b9,b9,b504] (by decide +kernel)
set_option maxRecDepth 8192 in
def b506 : P := certify 70621 17 6 [b0,b0,b1,b3,b9,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b507 : P := certify 18649457 25 3 [b0,b0,b0,b0,b2,b18,b133] (by decide +kernel)
set_option maxRecDepth 8192 in
def b508 : P := certify 38977 16 5 [b0,b0,b0,b0,b0,b0,b1,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b509 : P := certify 110532535681 37 11 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b2,b229,b508] (by decide +kernel)
set_option maxRecDepth 8192 in
def b510 : P := certify 33909171296217181 55 2 [b0,b0,b1,b3,b186,b509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b511 : P := certify 4271 13 7 [b0,b3,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b512 : P := certify 35311 16 11 [b0,b1,b3,b9,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b513 : P := certify 21277 15 6 [b0,b0,b1,b1,b1,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b514 : P := certify 15532211 24 2 [b0,b3,b18,b513] (by decide +kernel)
set_option maxRecDepth 8192 in
def b515 : P := certify 1146277171801 41 7 [b0,b0,b0,b1,b1,b3,b3,b35,b514] (by decide +kernel)
set_option maxRecDepth 8192 in
def b516 : P := certify 2207 12 5 [b0,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b517 : P := certify 299731 19 2 [b0,b1,b3,b53,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b518 : P := certify 3596773 22 2 [b0,b0,b1,b517] (by decide +kernel)
set_option maxRecDepth 8192 in
def b519 : P := certify 302128933 29 2 [b0,b0,b1,b2,b518] (by decide +kernel)
set_option maxRecDepth 8192 in
def b520 : P := certify 419 9 2 [b0,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b521 : P := certify 839 10 11 [b0,b520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b522 : P := certify 16493 15 2 [b0,b0,b2,b15,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b523 : P := certify 45013 16 2 [b0,b0,b1,b9,b9,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b524 : P := certify 180053 18 2 [b0,b0,b523] (by decide +kernel)
set_option maxRecDepth 8192 in
def b525 : P := certify 2749 12 6 [b0,b0,b1,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b526 : P := certify 70123 17 2 [b0,b1,b6,b42,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b527 : P := certify 22366891 25 3 [b0,b1,b1,b3,b2,b6,b44] (by decide +kernel)
set_option maxRecDepth 8192 in
def b528 : P := certify 10039 14 3 [b0,b1,b2,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b529 : P := certify 4278255361 32 23 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b3,b12,b115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b530 : P := certify 2139127681 31 14 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b12,b115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b531 : P := certify 75641 17 3 [b0,b0,b0,b3,b4,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b532 : P := certify 10589741 24 2 [b0,b0,b3,b2,b531] (by decide +kernel)
set_option maxRecDepth 8192 in
def b533 : P := certify 13421 14 10 [b0,b0,b3,b9,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b534 : P := certify 14009 14 3 [b0,b0,b0,b12,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b535 : P := certify 34607 16 10 [b0,b9,b9,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b536 : P := certify 153649 18 7 [b0,b0,b0,b0,b1,b1,b9,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b537 : P := certify 15923 14 2 [b0,b15,b520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b538 : P := certify 31847 15 5 [b0,b537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b539 : P := certify 2767631689 32 29 [b0,b0,b0,b1,b1,b12,b32,b538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b540 : P := certify 1451 11 2 [b0,b3,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b541 : P := certify 220553 18 3 [b0,b0,b0,b15,b540] (by decide +kernel)
set_option maxRecDepth 8192 in
def b542 : P := certify 33057806959 35 3 [b0,b1,b1,b9,b46,b541] (by decide +kernel)
set_option maxRecDepth 8192 in
def b543 : P := certify 2237 12 2 [b0,b0,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b544 : P := certify 154823 18 5 [b0,b23,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b545 : P := certify 732541 20 10 [b0,b0,b1,b3,b42,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b546 : P := certify 9473 14 3 [b0,b0,b0,b0,b0,b0,b0,b0,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b547 : P := certify 276763169 29 6 [b0,b0,b0,b0,b0,b9,b36,b546] (by decide +kernel)
set_option maxRecDepth 8192 in
def b548 : P := certify 6451 13 3 [b0,b1,b3,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b549 : P := certify 7793 13 3 [b0,b0,b0,b0,b234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b550 : P := certify 24571 15 7 [b0,b1,b1,b1,b3,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b551 : P := certify 66851 17 2 [b0,b3,b3,b2,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b552 : P := certify 9225439 24 3 [b0,b1,b10,b551] (by decide +kernel)
set_option maxRecDepth 8192 in
def b553 : P := certify 6143 13 5 [b0,b20,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b554 : P := certify 8237 14 2 [b0,b0,b42,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b555 : P := certify 1223 11 5 [b0,b6,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b556 : P := certify 44029 16 6 [b0,b0,b1,b1,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b557 : P := certify 278557 19 2 [b0,b0,b1,b103,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b558 : P := certify 7432339208719 43 3 [b0,b1,b154,b556,b557] (by decide +kernel)
set_option maxRecDepth 8192 in
def b559 : P := certify 79241 17 3 [b0,b0,b0,b3,b2,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b560 : P := certify 1627 11 3 [b0,b1,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b561 : P := certify 195241 18 11 [b0,b0,b0,b1,b3,b560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b562 : P := certify 295985357 29 2 [b0,b0,b47,b561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b563 : P := certify 341117531003194129 59 13 [b0,b0,b0,b0,b1,b1,b154,b559,b562] (by decide +kernel)
set_option maxRecDepth 8192 in
def b564 : P := certify 1373 11 2 [b0,b0,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b565 : P := certify 937 10 5 [b0,b0,b0,b1,b1,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b566 : P := certify 858293 20 2 [b0,b0,b153,b565] (by decide +kernel)
set_option maxRecDepth 8192 in
def b567 : P := certify 1571 11 2 [b0,b3,b77] (by decide +kernel)
set_option maxRecDepth 8192 in
def b568 : P := certify 8879293 24 2 [b0,b0,b1,b1,b77,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b569 : P := certify 106551517 27 2 [b0,b0,b1,b568] (by decide +kernel)
set_option maxRecDepth 8192 in
def b570 : P := certify 31981 15 6 [b0,b0,b1,b3,b6,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b571 : P := certify 745988807 30 5 [b0,b40,b27,b570] (by decide +kernel)
set_option maxRecDepth 8192 in
def b572 : P := certify 79259 17 2 [b0,b10,b281] (by decide +kernel)
set_option maxRecDepth 8192 in
def b573 : P := certify 8718491 24 2 [b0,b3,b9,b572] (by decide +kernel)
set_option maxRecDepth 8192 in
def b574 : P := certify 7742020009 33 14 [b0,b0,b0,b1,b20,b573] (by decide +kernel)
set_option maxRecDepth 8192 in
def b575 : P := certify 92904240109 37 2 [b0,b0,b1,b574] (by decide +kernel)
set_option maxRecDepth 8192 in
def b576 : P := certify 13049 14 3 [b0,b0,b0,b2,b75] (by decide +kernel)
set_option maxRecDepth 8192 in
def b577 : P := certify 26099 15 2 [b0,b576] (by decide +kernel)
set_option maxRecDepth 8192 in
def b578 : P := certify 521981 19 2 [b0,b0,b3,b577] (by decide +kernel)
set_option maxRecDepth 8192 in
def b579 : P := certify 88736771 27 2 [b0,b3,b12,b578] (by decide +kernel)
set_option maxRecDepth 8192 in
def b580 : P := certify 5895671065241 43 6 [b0,b0,b0,b3,b9,b16,b579] (by decide +kernel)
set_option maxRecDepth 8192 in
def b581 : P := certify 11791342130483 44 2 [b0,b580] (by decide +kernel)
set_option maxRecDepth 8192 in
def b582 : P := certify 16910977804748891839 64 3 [b0,b1,b1,b1,b1,b1,b6,b112,b581] (by decide +kernel)
set_option maxRecDepth 8192 in
def b583 : P := certify 870035986098720987332873 80 3 [b0,b0,b0,b100,b27,b582] (by decide +kernel)
set_option maxRecDepth 8192 in
def b584 : P := certify 1163 11 5 [b0,b2,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b585 : P := certify 4673 13 3 [b0,b0,b0,b0,b0,b0,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b586 : P := certify 46601 16 3 [b0,b0,b0,b3,b3,b75] (by decide +kernel)
set_option maxRecDepth 8192 in
def b587 : P := certify 45691 16 7 [b0,b1,b3,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b588 : P := certify 1005203 20 2 [b0,b9,b587] (by decide +kernel)
set_option maxRecDepth 8192 in
def b589 : P := certify 503 9 5 [b0,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b590 : P := certify 224491 18 2 [b0,b1,b3,b2,b343] (by decide +kernel)
set_option maxRecDepth 8192 in
def b591 : P := certify 2693893 22 2 [b0,b0,b1,b590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b592 : P := certify 111912126900880183 57 3 [b0,b1,b589,b49,b461,b591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b593 : P := certify 863 10 5 [b0,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b594 : P := certify 100801 17 11 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b595 : P := certify 87671 17 11 [b0,b3,b9,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b596 : P := certify 3331499 22 2 [b0,b15,b595] (by decide +kernel)
set_option maxRecDepth 8192 in
def b597 : P := certify 10567201 24 11 [b0,b0,b0,b0,b0,b1,b3,b3,b2,b12,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b598 : P := certify 4337 13 3 [b0,b0,b0,b0,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b599 : P := certify 3096619 22 2 [b0,b1,b2,b12,b598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b600 : P := certify 37159429 26 7 [b0,b0,b1,b599] (by decide +kernel)
set_option maxRecDepth 8192 in
def b601 : P := certify 2221 12 2 [b0,b0,b1,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b602 : P := certify 3877 12 2 [b0,b0,b1,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b603 : P := certify 48259 16 2 [b0,b1,b1,b2,b490] (by decide +kernel)
set_option maxRecDepth 8192 in
def b604 : P := certify 5283601 23 41 [b0,b0,b0,b0,b1,b3,b3,b2,b12,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b605 : P := certify 2641801 22 11 [b0,b0,b0,b1,b3,b3,b2,b12,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b606 : P := certify 1320901 21 6 [b0,b0,b1,b3,b3,b2,b12,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b607 : P := certify 60041 16 3 [b0,b0,b0,b3,b15,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b608 : P := certify 5003 13 2 [b0,b35,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b609 : P := certify 10007 14 5 [b0,b608] (by decide +kernel)
set_option maxRecDepth 8192 in
def b610 : P := certify 4297 13 5 [b0,b0,b0,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b611 : P := certify 2664097031 32 7 [b0,b3,b2,b12,b235,b610] (by decide +kernel)
set_option maxRecDepth 8192 in
def b612 : P := certify 2549 12 2 [b0,b0,b2,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b613 : P := certify 581173 20 2 [b0,b0,b1,b15,b612] (by decide +kernel)
set_option maxRecDepth 8192 in
def b614 : P := certify 26417 15 3 [b0,b0,b0,b0,b6,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b615 : P := certify 4049 12 3 [b0,b0,b0,b0,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b616 : P := certify 4481 13 3 [b0,b0,b0,b0,b0,b0,b0,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b617 : P := certify 8963 14 2 [b0,b616] (by decide +kernel)
set_option maxRecDepth 8192 in
def b618 : P := certify 19628971 25 2 [b0,b1,b3,b18,b617] (by decide +kernel)
set_option maxRecDepth 8192 in
def b619 : P := certify 2812085643403 42 3 [b0,b1,b1,b1,b2,b47,b618] (by decide +kernel)
set_option maxRecDepth 8192 in
def b620 : P := certify 11248342573613 44 2 [b0,b0,b619] (by decide +kernel)
set_option maxRecDepth 8192 in
def b621 : P := certify 57912614113275649087721 76 6 [b0,b0,b0,b3,b36,b490,b615,b620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b622 : P := certify 188379101 28 3 [b0,b0,b3,b3,b2,b6,b5,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b623 : P := certify 1705961138657 41 3 [b0,b0,b0,b0,b0,b303,b622] (by decide +kernel)
set_option maxRecDepth 8192 in
def b624 : P := certify 30707300495827 45 2 [b0,b1,b1,b623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b625 : P := certify 268993 19 5 [b0,b0,b0,b0,b0,b0,b1,b1,b76] (by decide +kernel)
set_option maxRecDepth 8192 in
def b626 : P := certify 1999693963 31 2 [b0,b1,b1,b2,b100,b625] (by decide +kernel)
set_option maxRecDepth 8192 in
def b627 : P := certify 2741 12 2 [b0,b0,b3,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b628 : P := certify 5483 13 2 [b0,b627] (by decide +kernel)
set_option maxRecDepth 8192 in
def b629 : P := certify 9161 14 3 [b0,b0,b0,b3,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b630 : P := certify 509 9 2 [b0,b0,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b631 : P := certify 13627 14 2 [b0,b1,b1,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b632 : P := certify 2413941289 32 34 [b0,b0,b0,b1,b9,b9,b17,b631] (by decide +kernel)
set_option maxRecDepth 8192 in
def b633 : P := certify 484727 19 5 [b0,b9,b9,b370] (by decide +kernel)
set_option maxRecDepth 8192 in
def b634 : P := certify 2908363 22 2 [b0,b1,b633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b635 : P := certify 1493 11 2 [b0,b0,b289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b636 : P := certify 1741 11 2 [b0,b0,b1,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b637 : P := certify 14437 14 5 [b0,b0,b1,b1,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b638 : P := certify 41203 16 3 [b0,b1,b1,b1,b2,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b639 : P := certify 613 10 2 [b0,b0,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b640 : P := certify 7219 13 2 [b0,b1,b1,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b641 : P := certify 10301 14 2 [b0,b0,b3,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b642 : P := certify 2083 12 2 [b0,b1,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b643 : P := certify 530713 20 5 [b0,b0,b0,b1,b1,b1,b1,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b644 : P := certify 67254877 27 2 [b0,b0,b1,b1,b6,b67,b349] (by decide +kernel)
set_option maxRecDepth 8192 in
def b645 : P := certify 28059810762433 45 5 [b0,b0,b0,b0,b0,b0,b1,b35,b50,b644] (by decide +kernel)
set_option maxRecDepth 8192 in
def b646 : P := certify 162259276829213363391578010288127 107 3 [b0,b1,b40,b198,b199,b203,b645] (by decide +kernel)
set_option maxRecDepth 8192 in
def b647 : P := certify 443 9 2 [b0,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b648 : P := certify 4057 12 5 [b0,b0,b0,b1,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b649 : P := certify 1129 11 11 [b0,b0,b0,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b650 : P := certify 4517 13 2 [b0,b0,b649] (by decide +kernel)
set_option maxRecDepth 8192 in
def b651 : P := certify 6740339310641 43 3 [b0,b0,b0,b0,b3,b6,b6,b15,b20,b77,b650] (by decide +kernel)
set_option maxRecDepth 8192 in
def b652 : P := certify 1033 11 5 [b0,b0,b0,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b653 : P := certify 64609 16 35 [b0,b0,b0,b0,b0,b1,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b654 : P := certify 258437 18 2 [b0,b0,b653] (by decide +kernel)
set_option maxRecDepth 8192 in
def b655 : P := certify 4423 13 3 [b0,b1,b9,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b656 : P := certify 2653801 22 7 [b0,b0,b0,b1,b3,b3,b655] (by decide +kernel)
set_option maxRecDepth 8192 in
def b657 : P := certify 26538011 25 6 [b0,b3,b656] (by decide +kernel)
set_option maxRecDepth 8192 in
def b658 : P := certify 23249989386455731 55 3 [b0,b1,b3,b43,b654,b657] (by decide +kernel)
set_option maxRecDepth 8192 in
def b659 : P := certify 3340762283952395329506327023033 102 3 [b0,b0,b0,b9,b9,b6,b6,b21,b78,b153,b652,b658] (by decide +kernel)
set_option maxRecDepth 8192 in
def b660 : P := certify 29363 15 2 [b0,b50,b204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b661 : P := certify 541 10 2 [b0,b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b662 : P := certify 292141 19 7 [b0,b0,b1,b1,b1,b3,b661] (by decide +kernel)
set_option maxRecDepth 8192 in
def b663 : P := certify 82811 17 2 [b0,b3,b2,b2,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b664 : P := certify 5465527 23 6 [b0,b1,b9,b663] (by decide +kernel)
set_option maxRecDepth 8192 in
def b665 : P := certify 1747 11 2 [b0,b1,b1,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b666 : P := certify 27953 15 3 [b0,b0,b0,b0,b665] (by decide +kernel)
set_option maxRecDepth 8192 in
def b667 : P := certify 2437 12 2 [b0,b0,b1,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b668 : P := certify 2598660833 32 3 [b0,b0,b0,b0,b0,b21,b404,b667] (by decide +kernel)
set_option maxRecDepth 8192 in
def b669 : P := certify 9520972806333758431 64 15 [b0,b1,b3,b12,b24,b666,b668] (by decide +kernel)
set_option maxRecDepth 8192 in
def b670 : P := certify 72871 17 6 [b0,b1,b3,b2,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b671 : P := certify 2381 12 3 [b0,b0,b3,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b672 : P := certify 3642931 22 2 [b0,b1,b1,b3,b12,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b673 : P := certify 297438030289 39 19 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b1,b2,b672] (by decide +kernel)
set_option maxRecDepth 8192 in
def b674 : P := certify 13091462449934590277 64 2 [b0,b0,b16,b670,b673] (by decide +kernel)
set_option maxRecDepth 8192 in
def b675 : P := certify 238238433663909673860847 78 3 [b0,b1,b1,b1,b25,b674] (by decide +kernel)
set_option maxRecDepth 8192 in
def b676 : P := certify 952953734655638695443389 80 2 [b0,b0,b675] (by decide +kernel)
set_option maxRecDepth 8192 in
def b677 : P := certify 1905907469311277390886779 81 2 [b0,b676] (by decide +kernel)
set_option maxRecDepth 8192 in
def b678 : P := certify 2447 12 5 [b0,b555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b679 : P := certify 6163 13 3 [b0,b1,b6,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b680 : P := certify 21827051 25 2 [b0,b3,b3,b2,b2,b100,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b681 : P := certify 3083 12 2 [b0,b10,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b682 : P := certify 26185717 25 2 [b0,b0,b1,b1,b35,b43,b77] (by decide +kernel)
set_option maxRecDepth 8192 in
def b683 : P := certify 161461131023 38 5 [b0,b681,b682] (by decide +kernel)
set_option maxRecDepth 8192 in
def b684 : P := certify 2887 12 5 [b0,b1,b6,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b685 : P := certify 15271 14 11 [b0,b1,b3,b630] (by decide +kernel)
set_option maxRecDepth 8192 in
def b686 : P := certify 165768537521 38 3 [b0,b0,b0,b0,b3,b21,b684,b685] (by decide +kernel)
set_option maxRecDepth 8192 in
def b687 : P := certify 2027 11 2 [b0,b397] (by decide +kernel)
set_option maxRecDepth 8192 in
def b688 : P := certify 1232417 21 3 [b0,b0,b0,b0,b0,b15,b687] (by decide +kernel)
set_option maxRecDepth 8192 in
def b689 : P := certify 31121 15 3 [b0,b0,b0,b0,b3,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b690 : P := certify 373453 19 2 [b0,b0,b1,b689] (by decide +kernel)
set_option maxRecDepth 8192 in
def b691 : P := certify 1455309949498963 51 2 [b0,b1,b12,b4,b688,b690] (by decide +kernel)
set_option maxRecDepth 8192 in
def b692 : P := certify 587 10 2 [b0,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b693 : P := certify 7151 13 7 [b0,b3,b3,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b694 : P := certify 14303 14 5 [b0,b693] (by decide +kernel)
set_option maxRecDepth 8192 in
def b695 : P := certify 2591 12 7 [b0,b3,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b696 : P := certify 46639 16 6 [b0,b1,b1,b695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b697 : P := certify 154877 18 2 [b0,b0,b4,b420] (by decide +kernel)
set_option maxRecDepth 8192 in
def b698 : P := certify 85297 17 15 [b0,b0,b0,b0,b1,b282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b699 : P := certify 39918997 26 2 [b0,b0,b1,b1,b6,b698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b700 : P := certify 958055929 30 7 [b0,b0,b0,b1,b699] (by decide +kernel)
set_option maxRecDepth 8192 in
def b701 : P := certify 256758988973 38 2 [b0,b0,b29,b700] (by decide +kernel)
set_option maxRecDepth 8192 in
def b702 : P := certify 593 10 3 [b0,b0,b0,b0,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b703 : P := certify 1733 11 2 [b0,b0,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b704 : P := certify 41641 16 13 [b0,b0,b0,b1,b3,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b705 : P := certify 25646167 25 3 [b0,b1,b1,b1,b2,b6,b12,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b706 : P := certify 2333 12 2 [b0,b0,b9,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b707 : P := certify 13999 14 3 [b0,b1,b706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b708 : P := certify 883 10 2 [b0,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b709 : P := certify 10597 14 5 [b0,b0,b1,b708] (by decide +kernel)
set_option maxRecDepth 8192 in
def b710 : P := certify 169553 18 3 [b0,b0,b0,b0,b709] (by decide +kernel)
set_option maxRecDepth 8192 in
def b711 : P := certify 8101 13 6 [b0,b0,b1,b1,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b712 : P := certify 268501 19 6 [b0,b0,b1,b3,b3,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b713 : P := certify 1471 11 6 [b0,b1,b3,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b714 : P := certify 8971 14 2 [b0,b1,b3,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b715 : P := certify 18837001 25 19 [b0,b0,b0,b1,b1,b3,b3,b3,b2,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b716 : P := certify 9781 14 6 [b0,b0,b1,b3,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b717 : P := certify 332207361361 39 13 [b0,b0,b0,b0,b1,b1,b3,b2,b10,b38,b716] (by decide +kernel)
set_option maxRecDepth 8192 in
def b718 : P := certify 2243 12 2 [b0,b15,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b719 : P := certify 491 9 2 [b0,b3,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b720 : P := certify 67759 17 6 [b0,b1,b10,b719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b721 : P := certify 6907 13 2 [b0,b1,b401] (by decide +kernel)
set_option maxRecDepth 8192 in
def b722 : P := certify 400607 19 5 [b0,b42,b721] (by decide +kernel)
set_option maxRecDepth 8192 in
def b723 : P := certify 612928711 30 13 [b0,b1,b1,b3,b12,b722] (by decide +kernel)
set_option maxRecDepth 8192 in
def b724 : P := certify 248753 18 3 [b0,b0,b0,b0,b2,b601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b725 : P := certify 497507 19 2 [b0,b724] (by decide +kernel)
set_option maxRecDepth 8192 in
def b726 : P := certify 6965099 23 2 [b0,b2,b725] (by decide +kernel)
set_option maxRecDepth 8192 in
def b727 : P := certify 5153 13 5 [b0,b0,b0,b0,b0,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b728 : P := certify 17293 15 7 [b0,b0,b1,b9,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b729 : P := certify 660071 20 11 [b0,b3,b324,b647] (by decide +kernel)
set_option maxRecDepth 8192 in
def b730 : P := certify 242906129 28 3 [b0,b0,b0,b0,b10,b729] (by decide +kernel)
set_option maxRecDepth 8192 in
def b731 : P := certify 54410972897 36 3 [b0,b0,b0,b0,b0,b2,b730] (by decide +kernel)
set_option maxRecDepth 8192 in
def b732 : P := certify 8647 14 3 [b0,b1,b9,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b733 : P := certify 20610217 25 5 [b0,b0,b0,b1,b1,b9,b50,b719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b734 : P := certify 4534247741 33 3 [b0,b0,b3,b9,b733] (by decide +kernel)
set_option maxRecDepth 8192 in
def b735 : P := certify 9068495483 34 2 [b0,b734] (by decide +kernel)
set_option maxRecDepth 8192 in
def b736 : P := certify 1999 11 3 [b0,b1,b1,b1,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b737 : P := certify 66739 17 2 [b0,b1,b2,b2,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b738 : P := certify 2531 12 2 [b0,b3,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b739 : P := certify 420778751 29 7 [b0,b3,b3,b3,b3,b2,b15,b738] (by decide +kernel)
set_option maxRecDepth 8192 in
def b740 : P := certify 2216897 22 3 [b0,b0,b0,b0,b0,b0,b9,b21,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b741 : P := certify 17735177 25 3 [b0,b0,b0,b740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b742 : P := certify 30327152671 35 3 [b0,b1,b1,b3,b15,b741] (by decide +kernel)
set_option maxRecDepth 8192 in
def b743 : P := certify 1117 11 2 [b0,b0,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b744 : P := certify 55897 16 5 [b0,b0,b0,b1,b12,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b745 : P := certify 547889 20 3 [b0,b0,b0,b0,b9,b9,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b746 : P := certify 123401 17 3 [b0,b0,b0,b3,b3,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b747 : P := certify 246803 18 2 [b0,b746] (by decide +kernel)
set_option maxRecDepth 8192 in
def b748 : P := certify 947723521 30 7 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b3,b747] (by decide +kernel)
set_option maxRecDepth 8192 in
def b749 : P := certify 2609 12 3 [b0,b0,b0,b0,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b750 : P := certify 1511 11 11 [b0,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b751 : P := certify 6491257 23 7 [b0,b0,b0,b1,b14,b750] (by decide +kernel)
set_option maxRecDepth 8192 in
def b752 : P := certify 5347 13 3 [b0,b1,b1,b1,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b753 : P := certify 6271 13 11 [b0,b1,b3,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b754 : P := certify 3981071 22 17 [b0,b3,b15,b10,b105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b755 : P := certify 82939 17 2 [b0,b1,b10,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b756 : P := certify 42521761 26 11 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b3,b12,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b757 : P := certify 2251 12 7 [b0,b1,b1,b3,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b758 : P := certify 21260881 25 21 [b0,b0,b0,b0,b1,b1,b1,b1,b3,b12,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b759 : P := certify 563 10 2 [b0,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b760 : P := certify 10630441 24 7 [b0,b0,b0,b1,b1,b1,b1,b3,b12,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b761 : P := certify 6373 13 2 [b0,b0,b1,b1,b1,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b762 : P := certify 38239 16 13 [b0,b1,b761] (by decide +kernel)
set_option maxRecDepth 8192 in
def b763 : P := certify 519499 19 2 [b0,b1,b1,b2,b2,b15,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b764 : P := certify 1913 11 3 [b0,b0,b0,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b765 : P := certify 8707 14 5 [b0,b1,b540] (by decide +kernel)
set_option maxRecDepth 8192 in
def b766 : P := certify 2931542417 32 3 [b0,b0,b0,b0,b9,b764,b765] (by decide +kernel)
set_option maxRecDepth 8192 in
def b767 : P := certify 3256411 22 11 [b0,b1,b3,b15,b42,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b768 : P := certify 2939 12 2 [b0,b6,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b769 : P := certify 62020897 26 15 [b0,b0,b0,b0,b0,b1,b2,b12,b17,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b770 : P := certify 2663 12 5 [b0,b9,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b771 : P := certify 91127 17 5 [b0,b2,b10,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b772 : P := certify 2369303 22 5 [b0,b6,b771] (by decide +kernel)
set_option maxRecDepth 8192 in
def b773 : P := certify 18584774046020617 55 13 [b0,b0,b0,b1,b2,b11,b55,b770,b772] (by decide +kernel)
set_option maxRecDepth 8192 in
def b774 : P := certify 618970019642690137449562111 89 3 [b0,b1,b3,b12,b10,b11,b259,b71,b45,b72,b766] (by decide +kernel)
set_option maxRecDepth 8192 in
def b775 : P := certify 1433 11 3 [b0,b0,b0,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b776 : P := certify 1637 11 2 [b0,b0,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b777 : P := certify 12611 14 2 [b0,b3,b6,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b778 : P := certify 10451851 24 2 [b0,b1,b3,b3,b100,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b779 : P := certify 1051 11 7 [b0,b1,b3,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b780 : P := certify 5167 13 6 [b0,b1,b1,b2,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b781 : P := certify 7487 13 5 [b0,b15,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b782 : P := certify 344263 19 6 [b0,b1,b51,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b783 : P := certify 7175817973 33 2 [b0,b0,b1,b1,b1,b172,b782] (by decide +kernel)
set_option maxRecDepth 8192 in
def b784 : P := certify 37888318897441 46 14 [b0,b0,b0,b0,b0,b1,b3,b9,b783] (by decide +kernel)
set_option maxRecDepth 8192 in
def b785 : P := certify 86656268566282183151 67 11 [b0,b3,b3,b324,b73,b784] (by decide +kernel)
set_option maxRecDepth 8192 in
def b786 : P := certify 7673 13 3 [b0,b0,b0,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b787 : P := certify 3581 12 2 [b0,b0,b3,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b788 : P := certify 21487 15 3 [b0,b1,b787] (by decide +kernel)
set_option maxRecDepth 8192 in
def b789 : P := certify 174775259 28 2 [b0,b2,b2,b36,b788] (by decide +kernel)
set_option maxRecDepth 8192 in
def b790 : P := certify 3145954663 32 3 [b0,b1,b1,b789] (by decide +kernel)
set_option maxRecDepth 8192 in
def b791 : P := certify 572381836983566689 59 11 [b0,b0,b0,b0,b0,b1,b6,b15,b786,b790] (by decide +kernel)
set_option maxRecDepth 8192 in
def b792 : P := certify 8235109336690846723986161 83 15 [b0,b0,b0,b0,b3,b12,b32,b324,b791] (by decide +kernel)
set_option maxRecDepth 8192 in
def b793 : P := certify 3413 12 2 [b0,b0,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b794 : P := certify 57251 16 2 [b0,b3,b3,b3,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b795 : P := certify 2355853 22 6 [b0,b0,b1,b31,b775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b796 : P := certify 23558531 25 2 [b0,b3,b795] (by decide +kernel)
set_option maxRecDepth 8192 in
def b797 : P := certify 141351187 28 2 [b0,b1,b796] (by decide +kernel)
set_option maxRecDepth 8192 in
def b798 : P := certify 2261618993 32 3 [b0,b0,b0,b0,b797] (by decide +kernel)
set_option maxRecDepth 8192 in
def b799 : P := certify 1187 11 2 [b0,b702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b800 : P := certify 7229 13 2 [b0,b0,b6,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b801 : P := certify 101207 17 5 [b0,b2,b800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b802 : P := certify 97640293 27 2 [b0,b0,b1,b92,b55,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b803 : P := certify 46919171622574949 56 2 [b0,b0,b799,b801,b802] (by decide +kernel)
set_option maxRecDepth 8192 in
def b804 : P := certify 2909 12 2 [b0,b0,b322] (by decide +kernel)
set_option maxRecDepth 8192 in
def b805 : P := certify 19433 15 3 [b0,b0,b0,b2,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b806 : P := certify 30269 15 3 [b0,b0,b2,b10,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b807 : P := certify 1889 11 3 [b0,b0,b0,b0,b0,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b808 : P := certify 3779 12 2 [b0,b807] (by decide +kernel)
set_option maxRecDepth 8192 in
def b809 : P := certify 7559 13 13 [b0,b808] (by decide +kernel)
set_option maxRecDepth 8192 in
def b810 : P := certify 5533189 23 2 [b0,b0,b1,b17,b809] (by decide +kernel)
set_option maxRecDepth 8192 in
def b811 : P := certify 188468249 28 3 [b0,b0,b0,b796] (by decide +kernel)
set_option maxRecDepth 8192 in
def b812 : P := certify 376936499 29 2 [b0,b811] (by decide +kernel)
set_option maxRecDepth 8192 in
def b813 : P := certify 1933 11 5 [b0,b0,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b814 : P := certify 251291 18 2 [b0,b3,b6,b813] (by decide +kernel)
set_option maxRecDepth 8192 in
def b815 : P := certify 18041 15 3 [b0,b0,b0,b3,b9,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b816 : P := certify 1811 11 6 [b0,b3,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b817 : P := certify 3961333 22 2 [b0,b0,b1,b1,b1,b8,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b818 : P := certify 402546032623057 49 13 [b0,b0,b0,b0,b1,b2,b57,b816,b817] (by decide +kernel)
set_option maxRecDepth 8192 in
def b819 : P := certify 380808546861411923 59 2 [b0,b9,b8,b818] (by decide +kernel)
set_option maxRecDepth 8192 in
def b820 : P := certify 10303 14 3 [b0,b1,b12,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b821 : P := certify 1669 11 2 [b0,b0,b1,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b822 : P := certify 4027 12 3 [b0,b1,b9,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b823 : P := certify 525040261 29 10 [b0,b0,b1,b3,b35,b50,b822] (by decide +kernel)
set_option maxRecDepth 8192 in
def b824 : P := certify 31734045571784327 55 5 [b0,b15,b276,b821,b823] (by decide +kernel)
set_option maxRecDepth 8192 in
def b825 : P := certify 41761 16 19 [b0,b0,b0,b0,b0,b1,b1,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b826 : P := certify 38149 16 6 [b0,b0,b1,b9,b12,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b827 : P := certify 152597 18 2 [b0,b0,b826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b828 : P := certify 2081 12 3 [b0,b0,b0,b0,b0,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b829 : P := certify 41621 16 3 [b0,b0,b3,b828] (by decide +kernel)
set_option maxRecDepth 8192 in
def b830 : P := certify 2888330917 32 2 [b0,b0,b1,b466,b829] (by decide +kernel)
set_option maxRecDepth 8192 in
def b831 : P := certify 6553 13 10 [b0,b0,b0,b1,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b832 : P := certify 86113 17 5 [b0,b0,b0,b0,b0,b1,b1,b6,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b833 : P := certify 34513 16 11 [b0,b0,b0,b0,b1,b138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b834 : P := certify 414157 19 2 [b0,b0,b1,b833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b835 : P := certify 108643 17 5 [b0,b1,b15,b276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b836 : P := certify 7830118297 33 5 [b0,b0,b0,b1,b1,b2,b9,b6,b835] (by decide +kernel)
set_option maxRecDepth 8192 in
def b837 : P := certify 6151 13 3 [b0,b1,b3,b3,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b838 : P := certify 7333 13 6 [b0,b0,b1,b6,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b839 : P := certify 97213 17 5 [b0,b0,b1,b711] (by decide +kernel)
set_option maxRecDepth 8192 in
def b840 : P := certify 207079 18 6 [b0,b1,b833] (by decide +kernel)
set_option maxRecDepth 8192 in
def b841 : P := certify 3739 12 7 [b0,b1,b2,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b842 : P := certify 1031 11 14 [b0,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b843 : P := certify 2063 12 5 [b0,b842] (by decide +kernel)
set_option maxRecDepth 8192 in
def b844 : P := certify 4127 13 5 [b0,b843] (by decide +kernel)
set_option maxRecDepth 8192 in
def b845 : P := certify 1560007 21 6 [b0,b1,b1,b1,b2,b844] (by decide +kernel)
set_option maxRecDepth 8192 in
def b846 : P := certify 3449 12 3 [b0,b0,b0,b79] (by decide +kernel)
set_option maxRecDepth 8192 in
def b847 : P := certify 47111 16 7 [b0,b3,b2,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b848 : P := certify 376889 19 3 [b0,b0,b0,b847] (by decide +kernel)
set_option maxRecDepth 8192 in
def b849 : P := certify 1346341 21 2 [b0,b0,b1,b3,b15,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b850 : P := certify 751258279 30 7 [b0,b1,b1,b4,b849] (by decide +kernel)
set_option maxRecDepth 8192 in
def b851 : P := certify 90150993481 37 7 [b0,b0,b0,b1,b3,b850] (by decide +kernel)
set_option maxRecDepth 8192 in
def b852 : P := certify 207617485544258392970753527 88 5 [b0,b1,b1,b1,b2,b8,b27,b846,b848,b851] (by decide +kernel)
set_option maxRecDepth 8192 in
def b853 : P := certify 997 10 7 [b0,b0,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b854 : P := certify 830833 20 15 [b0,b0,b0,b0,b1,b15,b105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b855 : P := certify 274517 19 2 [b0,b0,b9,b12,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b856 : P := certify 11898664849 34 13 [b0,b0,b0,b0,b1,b1,b2,b8,b855] (by decide +kernel)
set_option maxRecDepth 8192 in
def b857 : P := certify 100393 17 5 [b0,b0,b0,b1,b21,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b858 : P := certify 41851 16 15 [b0,b1,b1,b1,b3,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b859 : P := certify 418511 19 7 [b0,b3,b858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b860 : P := certify 24014161181 35 2 [b0,b0,b3,b15,b16,b859] (by decide +kernel)
set_option maxRecDepth 8192 in
def b861 : P := certify 2209302828653 42 2 [b0,b0,b10,b860] (by decide +kernel)
set_option maxRecDepth 8192 in
def b862 : P := certify 159694947991411652881 68 7 [b0,b0,b0,b0,b1,b1,b3,b857,b861] (by decide +kernel)
set_option maxRecDepth 8192 in
def b863 : P := certify 3271 12 3 [b0,b1,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b864 : P := certify 222613 18 2 [b0,b0,b1,b6,b414] (by decide +kernel)
set_option maxRecDepth 8192 in
def b865 : P := certify 907 10 2 [b0,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b866 : P := certify 5443 13 2 [b0,b1,b865] (by decide +kernel)
set_option maxRecDepth 8192 in
def b867 : P := certify 685819 20 3 [b0,b1,b1,b2,b866] (by decide +kernel)
set_option maxRecDepth 8192 in
def b868 : P := certify 55903 16 11 [b0,b1,b2,b9,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b869 : P := certify 14567874577 34 10 [b0,b0,b0,b0,b1,b17,b11,b868] (by decide +kernel)
set_option maxRecDepth 8192 in
def b870 : P := certify 87407247463 37 5 [b0,b1,b869] (by decide +kernel)
set_option maxRecDepth 8192 in
def b871 : P := certify 2158039837721779093 61 2 [b0,b0,b1,b1,b867,b870] (by decide +kernel)
set_option maxRecDepth 8192 in
def b872 : P := certify 15901 14 10 [b0,b0,b1,b3,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b873 : P := certify 21491 15 2 [b0,b3,b2,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b874 : P := certify 22817 15 3 [b0,b0,b0,b0,b0,b10,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b875 : P := certify 6761 13 3 [b0,b0,b0,b3,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b876 : P := certify 13523 14 2 [b0,b875] (by decide +kernel)
set_option maxRecDepth 8192 in
def b877 : P := certify 18451 15 3 [b0,b1,b1,b3,b3,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b878 : P := certify 47290174819691 46 6 [b0,b3,b9,b281,b876,b877] (by decide +kernel)
set_option maxRecDepth 8192 in
def b879 : P := certify 1901 11 2 [b0,b0,b3,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b880 : P := certify 3803 12 2 [b0,b879] (by decide +kernel)
set_option maxRecDepth 8192 in
def b881 : P := certify 7951 13 6 [b0,b1,b3,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b882 : P := certify 2693 12 2 [b0,b0,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b883 : P := certify 5387 13 2 [b0,b882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b884 : P := certify 3967 12 6 [b0,b1,b141] (by decide +kernel)
set_option maxRecDepth 8192 in
def b885 : P := certify 587117 20 2 [b0,b0,b20,b884] (by decide +kernel)
set_option maxRecDepth 8192 in
def b886 : P := certify 562978271663 40 5 [b0,b11,b883,b885] (by decide +kernel)
set_option maxRecDepth 8192 in
def b887 : P := certify 3909571331 32 6 [b0,b3,b2,b2,b20,b56,b113] (by decide +kernel)
set_option maxRecDepth 8192 in
def b888 : P := certify 3391 12 3 [b0,b1,b3,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b889 : P := certify 23279 15 7 [b0,b92,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b890 : P := certify 65993 17 3 [b0,b0,b0,b18,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b891 : P := certify 1868569 21 11 [b0,b0,b0,b1,b6,b50,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b892 : P := certify 106123 17 2 [b0,b1,b10,b273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b893 : P := certify 325797611 29 2 [b0,b3,b73,b892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b894 : P := certify 838631 20 31 [b0,b3,b6,b548] (by decide +kernel)
set_option maxRecDepth 8192 in
def b895 : P := certify 122440127 27 5 [b0,b18,b894] (by decide +kernel)
set_option maxRecDepth 8192 in
def b896 : P := certify 1066818132868207 50 5 [b0,b1,b32,b43,b51,b895] (by decide +kernel)
set_option maxRecDepth 8192 in
def b897 : P := certify 647 10 5 [b0,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b898 : P := certify 1021 10 10 [b0,b0,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b899 : P := certify 16987 15 3 [b0,b1,b15,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b900 : P := certify 32869 16 6 [b0,b0,b1,b1,b9,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b901 : P := certify 3878543 22 5 [b0,b100,b900] (by decide +kernel)
set_option maxRecDepth 8192 in
def b902 : P := certify 55901 16 2 [b0,b0,b3,b3,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b903 : P := certify 9525161900609 44 3 [b0,b0,b0,b0,b0,b0,b56,b22,b902] (by decide +kernel)
set_option maxRecDepth 8192 in
def b904 : P := certify 13267 14 3 [b0,b1,b1,b9,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b905 : P := certify 80803 17 2 [b0,b1,b1,b29,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b906 : P := certify 8273 14 3 [b0,b0,b0,b0,b9,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b907 : P := certify 9721 14 7 [b0,b0,b0,b1,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b908 : P := certify 105835132229 37 2 [b0,b0,b2,b21,b906,b907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b909 : P := certify 2269 12 2 [b0,b0,b1,b1,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b910 : P := certify 1987 11 2 [b0,b1,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b911 : P := certify 7949 13 2 [b0,b0,b910] (by decide +kernel)
set_option maxRecDepth 8192 in
def b912 : P := certify 20201 15 6 [b0,b0,b0,b3,b3,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b913 : P := certify 229153 18 15 [b0,b0,b0,b0,b0,b1,b2,b9,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b914 : P := certify 119782433 27 3 [b0,b0,b0,b0,b0,b2,b9,b58,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b915 : P := certify 4951 13 6 [b0,b1,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b916 : P := certify 43872038849 36 3 [b0,b0,b0,b0,b0,b0,b9,b35,b73,b915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b917 : P := certify 4339 13 10 [b0,b1,b1,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b918 : P := certify 114577 17 15 [b0,b0,b0,b0,b1,b2,b9,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b919 : P := certify 4519 13 3 [b0,b1,b1,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b920 : P := certify 189799 18 3 [b0,b1,b2,b919] (by decide +kernel)
set_option maxRecDepth 8192 in
def b921 : P := certify 971 10 6 [b0,b3,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b922 : P := certify 577 10 5 [b0,b0,b0,b0,b0,b0,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b923 : P := certify 3463 12 3 [b0,b1,b922] (by decide +kernel)
set_option maxRecDepth 8192 in
def b924 : P := certify 155542661 28 2 [b0,b0,b3,b2,b2,b6,b42,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b925 : P := certify 11053036065049294753459639 84 13 [b0,b1,b1,b2,b9,b8,b50,b53,b5,b25,b64,b924] (by decide +kernel)
set_option maxRecDepth 8192 in
def b926 : P := certify 5839 13 6 [b0,b1,b2,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b927 : P := certify 29989 15 2 [b0,b0,b1,b1,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b928 : P := certify 158341 18 2 [b0,b0,b1,b3,b2,b6,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b929 : P := certify 7877 13 2 [b0,b0,b9,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b930 : P := certify 30493 15 6 [b0,b0,b1,b1,b2,b9,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b931 : P := certify 1441160167 31 5 [b0,b1,b929,b930] (by decide +kernel)
set_option maxRecDepth 8192 in
def b932 : P := certify 4649 13 3 [b0,b0,b0,b2,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b933 : P := certify 2837879773 32 5 [b0,b0,b1,b2,b6,b6,b8,b932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b934 : P := certify 191738508982973 48 2 [b0,b0,b2,b15,b5,b933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b935 : P := certify 1931 11 2 [b0,b3,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b936 : P := certify 1499 11 2 [b0,b2,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b937 : P := certify 2999 12 17 [b0,b936] (by decide +kernel)
set_option maxRecDepth 8192 in
def b938 : P := certify 8431 14 3 [b0,b1,b3,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b939 : P := certify 50587 16 14 [b0,b1,b938] (by decide +kernel)
set_option maxRecDepth 8192 in
def b940 : P := certify 89669 17 2 [b0,b0,b42,b381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b941 : P := certify 7726063 23 3 [b0,b1,b25,b460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b942 : P := certify 136565889589 37 2 [b0,b0,b1,b1,b719,b941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b943 : P := certify 10652139387943 44 6 [b0,b1,b6,b942] (by decide +kernel)
set_option maxRecDepth 8192 in
def b944 : P := certify 6323 13 2 [b0,b42,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b945 : P := certify 12647 14 5 [b0,b944] (by decide +kernel)
set_option maxRecDepth 8192 in
def b946 : P := certify 5637007 23 5 [b0,b1,b1,b1,b103,b342] (by decide +kernel)
set_option maxRecDepth 8192 in
def b947 : P := certify 57892061891 36 2 [b0,b3,b6,b78,b946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b948 : P := certify 3307 12 2 [b0,b1,b15,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b949 : P := certify 13229 14 2 [b0,b0,b948] (by decide +kernel)
set_option maxRecDepth 8192 in
def b950 : P := certify 246241 18 11 [b0,b0,b0,b0,b0,b1,b1,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b951 : P := certify 279073 19 10 [b0,b0,b0,b0,b0,b1,b1,b1,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b952 : P := certify 2526913 22 10 [b0,b0,b0,b0,b0,b0,b1,b1,b35,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b953 : P := certify 86950696619 37 2 [b0,b35,b35,b57,b392,b91] (by decide +kernel)
set_option maxRecDepth 8192 in
def b954 : P := certify 5717 13 2 [b0,b0,b436] (by decide +kernel)
set_option maxRecDepth 8192 in
def b955 : P := certify 123121 17 17 [b0,b0,b0,b0,b1,b1,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b956 : P := certify 139537 18 5 [b0,b0,b0,b0,b1,b1,b1,b12,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b957 : P := certify 613279 20 3 [b0,b1,b1,b1,b35,b204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b958 : P := certify 9967 14 3 [b0,b1,b9,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b959 : P := certify 61561 16 7 [b0,b0,b0,b1,b1,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b960 : P := certify 30781 15 2 [b0,b0,b1,b1,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b961 : P := certify 390001 19 7 [b0,b0,b0,b0,b1,b3,b3,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b962 : P := certify 4363953127297 42 5 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b2,b5,b25,b64] (by decide +kernel)
set_option maxRecDepth 8192 in
def b963 : P := certify 15391 14 12 [b0,b1,b1,b1,b1,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b964 : P := certify 99877 17 2 [b0,b0,b1,b2,b42,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b965 : P := certify 49939 16 7 [b0,b1,b2,b42,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b966 : P := certify 115903 17 3 [b0,b1,b1,b21,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b967 : P := certify 22253377 25 5 [b0,b0,b0,b0,b0,b0,b1,b966] (by decide +kernel)
set_option maxRecDepth 8192 in
def b968 : P := certify 2971 12 10 [b0,b1,b1,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b969 : P := certify 5501 13 2 [b0,b0,b3,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b970 : P := certify 570461 20 7 [b0,b0,b3,b9,b464] (by decide +kernel)
set_option maxRecDepth 8192 in
def b971 : P := certify 19333 15 2 [b0,b0,b1,b1,b1,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b972 : P := certify 48912491 26 10 [b0,b3,b9,b10,b971] (by decide +kernel)
set_option maxRecDepth 8192 in
def b973 : P := certify 3067 12 2 [b0,b1,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b974 : P := certify 5749 13 2 [b0,b0,b1,b444] (by decide +kernel)
set_option maxRecDepth 8192 in
def b975 : P := certify 117307 17 5 [b0,b1,b1,b2,b2,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b976 : P := certify 3158528101 32 2 [b0,b0,b1,b3,b3,b2,b6,b5,b105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b977 : P := certify 21997 15 7 [b0,b0,b1,b1,b6,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b978 : P := certify 29327 15 5 [b0,b9,b4,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b979 : P := certify 858001 20 17 [b0,b0,b0,b0,b1,b3,b3,b3,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b980 : P := certify 5112661 23 10 [b0,b0,b1,b3,b2,b2,b20,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b981 : P := certify 1028263 20 3 [b0,b1,b12,b12,b702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b982 : P := certify 96656723 27 2 [b0,b21,b981] (by decide +kernel)
set_option maxRecDepth 8192 in
def b983 : P := certify 1237 11 2 [b0,b0,b1,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b984 : P := certify 49481 16 3 [b0,b0,b0,b3,b983] (by decide +kernel)
set_option maxRecDepth 8192 in
def b985 : P := certify 308761441 29 17 [b0,b0,b0,b0,b0,b1,b3,b6,b984] (by decide +kernel)
set_option maxRecDepth 8192 in
def b986 : P := certify 1579264051 31 2 [b0,b1,b3,b3,b2,b6,b5,b105] (by decide +kernel)
set_option maxRecDepth 8192 in
def b987 : P := certify 15913 14 5 [b0,b0,b0,b1,b1,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b988 : P := certify 9613 14 2 [b0,b0,b1,b1,b1,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b989 : P := certify 57679 16 3 [b0,b1,b988] (by decide +kernel)
set_option maxRecDepth 8192 in
def b990 : P := certify 576791 20 13 [b0,b3,b989] (by decide +kernel)
set_option maxRecDepth 8192 in
def b991 : P := certify 4534166740403 43 2 [b0,b6,b15,b987,b990] (by decide +kernel)
set_option maxRecDepth 8192 in
def b992 : P := certify 3583 12 3 [b0,b1,b1,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b993 : P := certify 3917 12 2 [b0,b0,b9,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b994 : P := certify 31723 15 3 [b0,b1,b12,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b995 : P := certify 141311 18 7 [b0,b3,b6,b260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b996 : P := certify 1091 11 2 [b0,b3,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b997 : P := certify 693877 20 13 [b0,b0,b1,b50,b996] (by decide +kernel)
set_option maxRecDepth 8192 in
def b998 : P := certify 2556331 22 2 [b0,b1,b3,b2,b2,b20,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b999 : P := certify 13097927 24 5 [b0,b20,b68,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1000 : P := certify 638147 20 5 [b0,b12,b31,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1001 : P := certify 16591823 24 5 [b0,b6,b1000] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1002 : P := certify 232285523 28 2 [b0,b2,b1001] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1003 : P := certify 17189128703 35 5 [b0,b20,b1002] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1004 : P := certify 4603 13 2 [b0,b1,b6,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1005 : P := certify 35081 16 3 [b0,b0,b0,b3,b208] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1006 : P := certify 346939 19 3 [b0,b1,b50,b996] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1007 : P := certify 545747 20 2 [b0,b67,b642] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1008 : P := certify 319541 19 2 [b0,b0,b3,b6,b430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1009 : P := certify 639083 20 2 [b0,b1008] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1010 : P := certify 1949 11 2 [b0,b0,b234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1011 : P := certify 2803 12 2 [b0,b1,b76] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1012 : P := certify 7331 13 2 [b0,b3,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1013 : P := certify 43987 16 2 [b0,b1,b1012] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1014 : P := certify 175949 18 2 [b0,b0,b1013] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1015 : P := certify 160465489 28 17 [b0,b0,b0,b0,b1,b15,b1014] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1016 : P := certify 12119 14 7 [b0,b18,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1017 : P := certify 24239 15 13 [b0,b1016] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1018 : P := certify 48479 16 7 [b0,b1017] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1019 : P := certify 5281 13 7 [b0,b0,b0,b0,b0,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1020 : P := certify 15797 14 2 [b0,b0,b9,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1021 : P := certify 36721 16 37 [b0,b0,b0,b0,b1,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1022 : P := certify 274177 19 5 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1023 : P := certify 1806113 21 3 [b0,b0,b0,b0,b0,b2,b9,b247] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1024 : P := certify 17449 15 14 [b0,b0,b0,b1,b322] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1025 : P := certify 6700417 23 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1026 : P := certify 16657 15 5 [b0,b0,b0,b0,b1,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1027 : P := certify 166571 18 2 [b0,b3,b1026] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1028 : P := certify 2998279 22 3 [b0,b1,b1,b1027] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1029 : P := certify 67280421310721 46 3 [b0,b0,b0,b0,b0,b0,b0,b0,b3,b21,b289,b1028] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1030 : P := certify 2633 12 3 [b0,b0,b0,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1031 : P := certify 17707 15 3 [b0,b1,b6,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1032 : P := certify 18401 15 3 [b0,b0,b0,b0,b0,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1033 : P := certify 137089 18 11 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1034 : P := certify 46589 16 2 [b0,b0,b15,b639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1035 : P := certify 93179 17 2 [b0,b1034] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1036 : P := certify 1863581 21 2 [b0,b0,b3,b1035] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1037 : P := certify 3350209 22 13 [b0,b0,b0,b0,b0,b0,b1,b1024] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1038 : P := certify 18446744069414584321 64 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b3,b12,b24,b115] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1039 : P := certify 13709 14 2 [b0,b0,b10,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1040 : P := certify 335021 19 2 [b0,b0,b3,b2,b474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1041 : P := certify 2017 11 5 [b0,b0,b0,b0,b0,b1,b1,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1042 : P := certify 8069 13 2 [b0,b0,b1041] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1043 : P := certify 22996651 25 2 [b0,b1,b3,b3,b15,b1042] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1044 : P := certify 16693 15 2 [b0,b0,b1,b6,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1045 : P := certify 10699921 24 26 [b0,b0,b0,b0,b1,b1,b3,b2,b9,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1046 : P := certify 7361031152998637 53 2 [b0,b0,b820,b1044,b1045] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1047 : P := certify 55837 16 5 [b0,b0,b1,b1,b1,b9,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1048 : P := certify 2131 12 2 [b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1049 : P := certify 379319 19 13 [b0,b11,b1048] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1050 : P := certify 5310467 23 2 [b0,b2,b1049] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1051 : P := certify 656276671 30 3 [b0,b1,b1,b3,b2,b12,b42,b72] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1052 : P := certify 27919 15 3 [b0,b1,b1,b1,b9,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1053 : P := certify 49171 16 2 [b0,b1,b3,b9,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1054 : P := certify 10254323 24 2 [b0,b6,b235,b46] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1055 : P := certify 7121 13 3 [b0,b0,b0,b0,b3,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1056 : P := certify 142421 18 2 [b0,b0,b3,b1055] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1057 : P := certify 854527 20 3 [b0,b1,b1056] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1058 : P := certify 768614336404564651 60 3 [b0,b1,b3,b3,b2,b9,b6,b4,b35,b17,b16,b34,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1059 : P := certify 2833 12 5 [b0,b0,b0,b0,b1,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1060 : P := certify 4019 12 2 [b0,b2,b2,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1061 : P := certify 8233 14 10 [b0,b0,b0,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1062 : P := certify 37171 16 3 [b0,b1,b1,b3,b2,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1063 : P := certify 51157 16 5 [b0,b0,b1,b1,b2,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1064 : P := certify 131713 18 5 [b0,b0,b0,b0,b0,b0,b0,b1,b2,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1065 : P := certify 20897 15 3 [b0,b0,b0,b0,b0,b428] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1066 : P := certify 1824726041 31 3 [b0,b0,b0,b3,b20,b100,b1065] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1067 : P := certify 5987 13 2 [b0,b35,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1068 : P := certify 8387 14 2 [b0,b2,b447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1069 : P := certify 9293 14 2 [b0,b0,b10,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1070 : P := certify 11471 14 11 [b0,b3,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1071 : P := certify 25579 15 2 [b0,b1,b1,b2,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1072 : P := certify 73471 17 3 [b0,b1,b3,b4,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1073 : P := certify 1409 11 3 [b0,b0,b0,b0,b0,b0,b0,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1074 : P := certify 2819 12 2 [b0,b1073] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1075 : P := certify 5639 13 7 [b0,b1074] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1076 : P := certify 4649919401 33 3 [b0,b0,b0,b3,b3,b2,b15,b4,b1075] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1077 : P := certify 75979 17 2 [b0,b1,b1,b1,b1,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1078 : P := certify 18158209813151 45 11 [b0,b3,b3,b9,b4,b40,b67,b1077] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1079 : P := certify 1549 11 2 [b0,b0,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1080 : P := certify 1489 11 14 [b0,b0,b0,b0,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1081 : P := certify 14891 14 2 [b0,b3,b1080] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1082 : P := certify 178693 18 2 [b0,b0,b1,b1081] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1083 : P := certify 3931247 22 5 [b0,b9,b1082] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1084 : P := certify 259462303 28 3 [b0,b1,b9,b1083] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1085 : P := certify 1481 11 3 [b0,b0,b0,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1086 : P := certify 43607 16 5 [b0,b246] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1087 : P := certify 261643 18 2 [b0,b1,b1086] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1088 : P := certify 774986567 30 5 [b0,b1085,b1087] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1089 : P := certify 7703 13 5 [b0,b97] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1090 : P := certify 246497 18 3 [b0,b0,b0,b0,b0,b1089] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1091 : P := certify 8737 14 5 [b0,b0,b0,b0,b0,b1,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1092 : P := certify 34949 16 2 [b0,b0,b1091] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1093 : P := certify 279593 19 3 [b0,b0,b0,b1092] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1094 : P := certify 354689 19 3 [b0,b0,b0,b0,b0,b0,b0,b12,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1095 : P := certify 1205951 21 13 [b0,b3,b3,b11,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1096 : P := certify 2879347902817 42 15 [b0,b0,b0,b0,b0,b1,b2,b9,b12,b15,b1095] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1097 : P := certify 5869 13 2 [b0,b0,b1,b1,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1098 : P := certify 455341 19 10 [b0,b0,b1,b3,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1099 : P := certify 3161749 22 7 [b0,b0,b1,b58,b306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1100 : P := certify 1783 11 10 [b0,b1,b1,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1101 : P := certify 227671 18 6 [b0,b1,b3,b123] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1102 : P := certify 4562284561 33 11 [b0,b0,b0,b0,b1,b3,b12,b15,b153,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1103 : P := certify 107449 17 7 [b0,b0,b0,b1,b9,b9,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1104 : P := certify 207376571 28 2 [b0,b3,b172,b1103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1105 : P := certify 1329337 21 5 [b0,b0,b0,b1,b1,b20,b210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1106 : P := certify 664669 20 6 [b0,b0,b1,b1,b20,b210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1107 : P := certify 22071677 25 2 [b0,b0,b9,b29,b781] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1108 : P := certify 5091715167131 43 2 [b0,b3,b12,b10,b100,b1107] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1109 : P := certify 560088668384411 49 2 [b0,b3,b9,b1108] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1110 : P := certify 66467 17 2 [b0,b57,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1111 : P := certify 289897 19 10 [b0,b0,b0,b1,b21,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1112 : P := certify 50442079 26 6 [b0,b1,b42,b1111] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1113 : P := certify 46674055698701 46 2 [b0,b0,b3,b3,b15,b234,b1112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1114 : P := certify 88079 17 31 [b0,b21,b565] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1115 : P := certify 111155699 27 2 [b0,b157,b1114] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1116 : P := certify 19501 15 2 [b0,b0,b1,b3,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1117 : P := certify 112901153 27 3 [b0,b0,b0,b0,b0,b2,b6,b31,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1118 : P := certify 23140471537 35 43 [b0,b0,b0,b0,b1,b1,b2,b6,b12,b27,b276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1119 : P := certify 1061 11 2 [b0,b0,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1120 : P := certify 14713 14 5 [b0,b0,b0,b1,b639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1121 : P := certify 184831 18 3 [b0,b1,b3,b17,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1122 : P := certify 990361 20 43 [b0,b0,b0,b1,b1,b1,b3,b2,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1123 : P := certify 495181 19 10 [b0,b0,b1,b1,b1,b3,b2,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1124 : P := certify 247591 18 6 [b0,b1,b1,b1,b3,b2,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1125 : P := certify 2579 12 2 [b0,b232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1126 : P := certify 30949 15 10 [b0,b0,b1,b1125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1127 : P := certify 9661 14 2 [b0,b0,b1,b3,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1128 : P := certify 4831 13 3 [b0,b1,b3,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1129 : P := certify 15193 14 5 [b0,b0,b0,b1,b1,b229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1130 : P := certify 9311 14 7 [b0,b3,b2,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1131 : P := certify 353819 19 2 [b0,b15,b1130] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1132 : P := certify 36767 16 5 [b0,b4,b702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1133 : P := certify 504590309 29 2 [b0,b0,b21,b18,b1132] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1134 : P := certify 1009180619 30 2 [b0,b1133] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1135 : P := certify 20183612381 35 2 [b0,b0,b3,b1134] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1136 : P := certify 60272956433838849161 66 3 [b0,b0,b0,b3,b229,b1131,b1135] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1137 : P := certify 9547 14 2 [b0,b1,b20,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1138 : P := certify 38189 16 2 [b0,b0,b1137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1139 : P := certify 47889007 26 3 [b0,b1,b9,b15,b1138] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1140 : P := certify 15516038269 34 2 [b0,b0,b1,b1,b1,b1,b1139] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1141 : P := certify 4157 13 2 [b0,b0,b59] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1142 : P := certify 3635377 22 13 [b0,b0,b0,b0,b1,b50,b436] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1143 : P := certify 1390328121389 41 3 [b0,b0,b10,b1141,b1142] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1144 : P := certify 15739 14 2 [b0,b1,b8,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1145 : P := certify 15401 14 6 [b0,b0,b0,b3,b3,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1146 : P := certify 30803 15 2 [b0,b1145] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1147 : P := certify 10669663641337 44 5 [b0,b0,b0,b1,b2,b67,b1144,b1146] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1148 : P := certify 3593875704495823757388199894268773153439 132 7 [b0,b20,b229,b1140,b1143,b1147] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1149 : P := certify 15733 14 6 [b0,b0,b1,b1,b15,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1150 : P := certify 36343 16 13 [b0,b1,b1,b1,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1151 : P := certify 1654351 21 3 [b0,b1,b3,b3,b35,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1152 : P := certify 5227 13 2 [b0,b1,b6,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1153 : P := certify 129702779 27 2 [b0,b15,b428,b1152] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1154 : P := certify 6866365508525729 53 3 [b0,b0,b0,b0,b0,b1151,b1153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1155 : P := certify 131447 18 5 [b0,b2,b35,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1156 : P := certify 3058681 22 7 [b0,b0,b0,b1,b3,b32,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1157 : P := certify 85643069 27 2 [b0,b0,b2,b1156] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1158 : P := certify 56675157341441 46 6 [b0,b0,b0,b0,b0,b0,b0,b0,b3,b9,b21,b1157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1159 : P := certify 98381786849639578047163 77 2 [b0,b1,b4,b32,b1155,b1158] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1160 : P := certify 2851 12 2 [b0,b1,b3,b3,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1161 : P := certify 691 10 3 [b0,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1162 : P := certify 6911 13 7 [b0,b3,b1161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1163 : P := certify 7867 13 3 [b0,b1,b1,b15,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1164 : P := certify 28057 15 5 [b0,b0,b0,b1,b2,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1165 : P := certify 23561 15 3 [b0,b0,b0,b3,b15,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1166 : P := certify 47123 16 2 [b0,b1165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1167 : P := certify 101917 17 5 [b0,b0,b1,b1,b15,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1168 : P := certify 321679 19 3 [b0,b1,b1,b1,b2,b10,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1169 : P := certify 5081 13 3 [b0,b0,b0,b3,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1170 : P := certify 548749 20 2 [b0,b0,b1,b1,b1,b1169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1171 : P := certify 24534827 25 2 [b0,b4,b73,b232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1172 : P := certify 26295457 25 5 [b0,b0,b0,b0,b0,b1,b9,b20,b165] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1173 : P := certify 3557 12 2 [b0,b0,b2,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1174 : P := certify 319020217 29 5 [b0,b0,b0,b1,b20,b154,b1173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1175 : P := certify 1997 11 2 [b0,b0,b210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1176 : P := certify 8527 14 5 [b0,b1,b2,b2,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1177 : P := certify 34056839 26 11 [b0,b1175,b1176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1178 : P := certify 59327013539 36 2 [b0,b6,b29,b1177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1179 : P := certify 4021 12 2 [b0,b0,b1,b3,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1180 : P := certify 14029 14 6 [b0,b0,b1,b2,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1181 : P := certify 18397 15 6 [b0,b0,b1,b1,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1182 : P := certify 38261 16 2 [b0,b0,b3,b764] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1183 : P := certify 681523 20 2 [b0,b1,b53,b440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1184 : P := certify 2011 11 3 [b0,b1,b3,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1185 : P := certify 2543 12 5 [b0,b4,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1186 : P := certify 9199 14 3 [b0,b1,b1,b2,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1187 : P := certify 2411 12 6 [b0,b3,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1188 : P := certify 20231 15 29 [b0,b3,b2,b12,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1189 : P := certify 8663 14 5 [b0,b17,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1190 : P := certify 17327 15 5 [b0,b1189] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1191 : P := certify 5336717 23 3 [b0,b0,b2,b9,b1190] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1192 : P := certify 19457 15 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1193 : P := certify 62983048367 36 5 [b0,b2,b2,b12,b42,b29,b1192] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1194 : P := certify 1579 11 3 [b0,b1,b68] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1195 : P := certify 6709 13 2 [b0,b0,b1,b6,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1196 : P := certify 131105292137 37 3 [b0,b0,b0,b2,b6,b12,b1194,b1195] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1197 : P := certify 340801 19 11 [b0,b0,b0,b0,b0,b0,b1,b3,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1198 : P := certify 889453 20 2 [b0,b0,b1,b1,b4,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1199 : P := certify 2696641 22 7 [b0,b0,b0,b0,b0,b0,b1,b3,b50,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1200 : P := certify 2787601 22 7 [b0,b0,b0,b0,b1,b3,b3,b10,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1201 : P := certify 1890701 21 2 [b0,b0,b3,b3,b2,b20,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1202 : P := certify 3781403 22 2 [b0,b1201] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1203 : P := certify 6947 13 2 [b0,b10,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1204 : P := certify 3173389601 32 6 [b0,b0,b0,b0,b0,b3,b3,b332,b1203] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1205 : P := certify 2161 12 23 [b0,b0,b0,b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1206 : P := certify 3037 12 2 [b0,b0,b1,b9,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1207 : P := certify 5581 13 6 [b0,b0,b1,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1208 : P := certify 6101 13 2 [b0,b0,b3,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1209 : P := certify 8681 14 15 [b0,b0,b0,b3,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1210 : P := certify 10847 14 5 [b0,b9,b12,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1211 : P := certify 49477 16 11 [b0,b0,b1,b2,b15,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1212 : P := certify 13597 14 5 [b0,b0,b1,b9,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1213 : P := certify 244747 18 14 [b0,b1,b1,b1212] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1214 : P := certify 384773 19 3 [b0,b0,b42,b4,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1215 : P := certify 1447 11 3 [b0,b1,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1216 : P := certify 2791 12 6 [b0,b1,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1217 : P := certify 4933 13 2 [b0,b0,b1,b1,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1218 : P := certify 8741 14 2 [b0,b0,b3,b15,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1219 : P := certify 3887047 22 17 [b0,b1,b1,b10,b35,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1220 : P := certify 6113 13 3 [b0,b0,b0,b0,b0,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1221 : P := certify 8641 14 17 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1222 : P := certify 155539 18 2 [b0,b1,b1,b1221] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1223 : P := certify 24721057583 35 5 [b0,b6,b1220,b1222] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1224 : P := certify 177722253954175633 58 5 [b0,b0,b0,b0,b1,b6,b35,b182,b1223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1225 : P := certify 2467 12 2 [b0,b1,b1,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1226 : P := certify 44171 16 2 [b0,b3,b2,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1227 : P := certify 139201 18 21 [b0,b0,b0,b0,b0,b0,b1,b3,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1228 : P := certify 383165786209 39 7 [b0,b0,b0,b0,b0,b1,b50,b661,b1227] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1229 : P := certify 70687 17 5 [b0,b1,b1,b1,b2,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1230 : P := certify 17191 15 3 [b0,b1,b1,b3,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1231 : P := certify 3393713 22 3 [b0,b0,b0,b0,b2,b77,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1232 : P := certify 6417545220131 43 2 [b0,b3,b9,b1230,b1231] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1233 : P := certify 2741672362528725535068727 82 3 [b0,b1,b2,b2,b17,b25,b1229,b1232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1234 : P := certify 15277 14 6 [b0,b0,b1,b15,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1235 : P := certify 275658839 29 7 [b0,b2,b6,b65,b844] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1236 : P := certify 7027 13 2 [b0,b1,b440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1237 : P := certify 7757809 23 13 [b0,b0,b0,b0,b1,b10,b1236] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1238 : P := certify 10566135859 34 3 [b0,b1,b112,b1237] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1239 : P := certify 969950139584483 50 2 [b0,b2,b78,b36,b1238] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1240 : P := certify 380220454717117337 59 3 [b0,b0,b0,b2,b2,b1239] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1241 : P := certify 7639 13 7 [b0,b1,b15,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1242 : P := certify 5011 13 2 [b0,b1,b3,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1243 : P := certify 39883 16 3 [b0,b1,b12,b12,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1244 : P := certify 12206750513 34 5 [b0,b0,b0,b0,b9,b20,b21,b1243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1245 : P := certify 856352375489003 50 2 [b0,b2,b1242,b1244] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1246 : P := certify 63370075786186223 56 5 [b0,b20,b1245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1247 : P := certify 99347 17 2 [b0,b6,b460] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1248 : P := certify 4903 13 3 [b0,b1,b15,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1249 : P := certify 20533 15 2 [b0,b0,b1,b42,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1250 : P := certify 1208079589 31 7 [b0,b0,b1,b1248,b1249] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1251 : P := certify 919 10 7 [b0,b1,b1,b1,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1252 : P := certify 1327 11 3 [b0,b1,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1253 : P := certify 329177 19 3 [b0,b0,b0,b10,b376] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1254 : P := certify 14425532687 34 5 [b0,b50,b100,b29,b58,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1255 : P := certify 3847 12 5 [b0,b1,b304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1256 : P := certify 449131 19 3 [b0,b1,b3,b9,b110] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1257 : P := certify 5960866633 33 5 [b0,b0,b0,b1,b2,b78,b1256] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1258 : P := certify 489769993189671059 59 2 [b0,b100,b51,b1255,b1257] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1259 : P := certify 2699 12 2 [b0,b15,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1260 : P := certify 5399 13 7 [b0,b1259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1261 : P := certify 1543 11 5 [b0,b1,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1262 : P := certify 4204230617 32 3 [b0,b0,b0,b213,b155,b1261] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1263 : P := certify 75676151107 37 3 [b0,b1,b1,b1262] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1264 : P := certify 800502326409847 50 3 [b0,b1,b35,b8,b1263] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1265 : P := certify 75582488424179347083438319 86 6 [b0,b1,b1,b12,b29,b400,b1260,b1264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1266 : P := certify 8693 14 2 [b0,b0,b35,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1267 : P := certify 13170431 24 7 [b0,b3,b2,b6,b35,b259] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1268 : P := certify 42933133 26 6 [b0,b0,b1,b1,b1,b9,b32,b630] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1269 : P := certify 7607 13 5 [b0,b880] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1270 : P := certify 2206031 22 7 [b0,b3,b42,b1269] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1271 : P := certify 388261457 29 3 [b0,b0,b0,b0,b9,b1270] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1272 : P := certify 4889 13 3 [b0,b0,b0,b6,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1273 : P := certify 2256281 22 3 [b0,b0,b0,b3,b6,b917] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1274 : P := certify 2433363106918547 52 2 [b0,b9,b20,b69,b1272,b1273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1275 : P := certify 1559 11 19 [b0,b15,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1276 : P := certify 7001 13 3 [b0,b0,b0,b3,b3,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1277 : P := certify 5303 13 5 [b0,b9,b33] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1278 : P := certify 933329 20 6 [b0,b0,b0,b0,b9,b1277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1279 : P := certify 48037081 26 17 [b0,b0,b0,b1,b3,b2,b6,b50,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1280 : P := certify 699053 20 2 [b0,b0,b93] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1281 : P := certify 77158673929 37 11 [b0,b0,b0,b1,b1,b1,b2,b18,b1280] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1282 : P := certify 1877 11 2 [b0,b0,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1283 : P := certify 27641801923 35 2 [b0,b1,b2,b235,b165,b1282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1284 : P := certify 110567207693 37 2 [b0,b0,b1283] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1285 : P := certify 221134415387 38 2 [b0,b1284] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1286 : P := certify 3637 12 2 [b0,b0,b1,b1,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1287 : P := certify 10037 14 2 [b0,b0,b6,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1288 : P := certify 14621 14 2 [b0,b0,b3,b12,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1289 : P := certify 4241 13 3 [b0,b0,b0,b0,b3,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1290 : P := certify 1908451 21 2 [b0,b1,b1,b3,b3,b1289] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1291 : P := certify 5066777 23 3 [b0,b0,b0,b9,b6,b8,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1292 : P := certify 42223 16 5 [b0,b1,b4,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1293 : P := certify 422231 19 37 [b0,b3,b1292] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1294 : P := certify 844463 20 5 [b0,b1293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1295 : P := certify 348031 19 3 [b0,b1,b1,b1,b3,b232] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1296 : P := certify 11329 14 7 [b0,b0,b0,b0,b0,b0,b1,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1297 : P := certify 45317 16 2 [b0,b0,b1296] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1298 : P := certify 102103 17 5 [b0,b1,b2,b9,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1299 : P := certify 49971617830801 46 11 [b0,b0,b0,b0,b1,b1,b1,b3,b3,b1297,b1298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1300 : P := certify 2719 12 3 [b0,b1,b1,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1301 : P := certify 24985808915401 45 7 [b0,b0,b0,b1,b1,b1,b3,b3,b1297,b1298] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1302 : P := certify 180567223 28 3 [b0,b1,b9,b15,b264,b380] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1303 : P := certify 12239 14 13 [b0,b42,b229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1304 : P := certify 17657 15 3 [b0,b0,b0,b516] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1305 : P := certify 1275445943747 41 2 [b0,b6,b112,b1303,b1304] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1306 : P := certify 3853 12 2 [b0,b0,b1,b1,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1307 : P := certify 778307 20 2 [b0,b154,b1306] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1308 : P := certify 1759 11 6 [b0,b1,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1309 : P := certify 453823 19 5 [b0,b1,b8,b1308] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1310 : P := certify 1221691517 31 2 [b0,b0,b165,b1309] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1311 : P := certify 9619 14 2 [b0,b1,b2,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1312 : P := certify 807997 20 2 [b0,b0,b1,b2,b1311] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1313 : P := certify 22623917 25 2 [b0,b0,b2,b1312] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1314 : P := certify 3109 12 6 [b0,b0,b1,b2,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1315 : P := certify 88009573 27 17 [b0,b0,b1,b2,b25,b1314] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1316 : P := certify 27127 15 3 [b0,b1,b1,b9,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1317 : P := certify 830279 20 7 [b0,b67,b242] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1318 : P := certify 12377 14 6 [b0,b0,b0,b2,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1319 : P := certify 643 10 11 [b0,b1,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1320 : P := certify 2647 12 3 [b0,b1,b1,b1,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1321 : P := certify 408485041 29 14 [b0,b0,b0,b0,b1,b3,b1319,b1320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1322 : P := certify 1795918038741070627 61 3 [b0,b1,b18,b271,b1318,b1321] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1323 : P := certify 1553 11 3 [b0,b0,b0,b0,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1324 : P := certify 20846431 25 3 [b0,b1,b1,b1,b3,b9,b70] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1325 : P := certify 194247044059 38 10 [b0,b1,b1323,b1324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1326 : P := certify 448979509685267657 59 3 [b0,b0,b0,b100,b100,b36,b1325] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1327 : P := certify 2053 12 2 [b0,b0,b1,b1,b1,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1328 : P := certify 3491 12 2 [b0,b3,b217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1329 : P := certify 41893 16 2 [b0,b0,b1,b1328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1330 : P := certify 1675721 21 3 [b0,b0,b0,b3,b1329] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1331 : P := certify 2620619 22 2 [b0,b2,b2,b9,b9,b6,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1332 : P := certify 5241239 23 11 [b0,b1331] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1333 : P := certify 1247165304681299 51 2 [b0,b32,b1330,b1332] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1334 : P := certify 24943306093625981 55 2 [b0,b0,b3,b1333] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1335 : P := certify 1667 11 2 [b0,b2,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1336 : P := certify 130027 17 2 [b0,b1,b6,b1335] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1337 : P := certify 3860241577 32 5 [b0,b0,b0,b1,b983,b1336] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1338 : P := certify 15440966309 34 2 [b0,b0,b1337] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1339 : P := certify 414721 19 13 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1340 : P := certify 17029 15 10 [b0,b0,b1,b1,b9,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1341 : P := certify 6096383 23 5 [b0,b14,b1340] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1342 : P := certify 44479210368001 46 13 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b3,b3,b3,b15,b1341] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1343 : P := certify 17041 15 7 [b0,b0,b0,b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1344 : P := certify 30133 15 5 [b0,b0,b1,b1,b1,b1,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1345 : P := certify 301331 19 2 [b0,b3,b1344] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1346 : P := certify 12329 14 3 [b0,b0,b0,b10,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1347 : P := certify 64875199 26 3 [b0,b1,b208,b1346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1348 : P := certify 5077 13 2 [b0,b0,b1,b1,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1349 : P := certify 1238789 21 2 [b0,b0,b17,b1348] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1350 : P := certify 7109 13 2 [b0,b0,b282] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1351 : P := certify 227489 18 3 [b0,b0,b0,b0,b0,b1350] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1352 : P := certify 114282372716711 47 11 [b0,b3,b9,b10,b42,b35,b57,b1351] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1353 : P := certify 4114641232003272535381657 82 10 [b0,b0,b0,b1,b2,b58,b1349,b1352] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1354 : P := certify 10350794431055162386718619237468234569 123 3 [b0,b0,b0,b20,b67,b1347,b1353] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1355 : P := certify 2711 12 7 [b0,b3,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1356 : P := certify 8521 14 13 [b0,b0,b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1357 : P := certify 25111 15 3 [b0,b1,b1,b1,b1,b3,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1358 : P := certify 89113 17 7 [b0,b0,b0,b1,b21,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1359 : P := certify 356453 19 2 [b0,b0,b1358] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1360 : P := certify 4277437 23 5 [b0,b0,b1,b1359] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1361 : P := certify 1052249503 30 3 [b0,b1,b35,b1360] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1362 : P := certify 9041 14 3 [b0,b0,b0,b0,b3,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1363 : P := certify 1402711151 31 7 [b0,b3,b3,b42,b40,b1362] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1364 : P := certify 2805422303 32 5 [b0,b1363] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1365 : P := certify 336650676361 39 17 [b0,b0,b0,b1,b3,b1364] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1366 : P := certify 21465522331181621122125609701 95 2 [b0,b0,b3,b3,b53,b351,b1361,b1365] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1367 : P := certify 4261 13 2 [b0,b0,b1,b3,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1368 : P := certify 30211 15 2 [b0,b1,b3,b15,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1369 : P := certify 10099 14 2 [b0,b1,b1,b1,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1370 : P := certify 3331 12 3 [b0,b1,b1,b3,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1371 : P := certify 219847 18 3 [b0,b1,b9,b1370] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1372 : P := certify 7474799 23 13 [b0,b12,b1371] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1373 : P := certify 59798393 26 3 [b0,b0,b0,b1372] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1374 : P := certify 1661126041959455923 61 2 [b0,b1,b43,b648,b1369,b1373] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1375 : P := certify 22901 15 2 [b0,b0,b3,b3,b153] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1376 : P := certify 5431 13 3 [b0,b1,b3,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1377 : P := certify 6967 13 5 [b0,b1,b1,b1,b1,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1378 : P := certify 195077 18 2 [b0,b0,b2,b1377] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1379 : P := certify 46616380229 36 2 [b0,b0,b9,b1376,b1378] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1380 : P := certify 83233 17 7 [b0,b0,b0,b0,b0,b1,b1,b12,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1381 : P := certify 24071 15 11 [b0,b3,b42,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1382 : P := certify 221982763 28 5 [b0,b1,b42,b50,b1381] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1383 : P := certify 4787 13 2 [b0,b474] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1384 : P := certify 11593 14 5 [b0,b0,b0,b1,b1,b2,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1385 : P := certify 41617 16 5 [b0,b0,b0,b0,b1,b1,b12,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1386 : P := certify 677 10 2 [b0,b0,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1387 : P := certify 264031 19 12 [b0,b1,b3,b6,b1386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1388 : P := certify 69371 17 2 [b0,b3,b2,b245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1389 : P := certify 1803647 21 5 [b0,b6,b1388] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1390 : P := certify 20809 15 7 [b0,b0,b0,b1,b1,b12,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1391 : P := certify 107367629 27 3 [b0,b0,b42,b43,b7] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1392 : P := certify 536903681 30 7 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b0,b3,b42,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1393 : P := certify 59221 16 2 [b0,b0,b1,b1,b3,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1394 : P := certify 579281 20 11 [b0,b0,b0,b0,b3,b6,b104] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1395 : P := certify 29611 15 3 [b0,b1,b1,b3,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1396 : P := certify 170141183460469231731687303715884105727 127 43 [b0,b1,b1,b1,b2,b2,b15,b8,b18,b5,b25,b64,b233,b231,b1281] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1397 : P := certify 1793161 21 14 [b0,b0,b0,b1,b1,b3,b12,b38] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1398 : P := certify 10223 14 5 [b0,b15,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1399 : P := certify 269089806001 38 37 [b0,b0,b0,b0,b1,b3,b3,b3,b35,b40,b1398] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1400 : P := certify 184711 18 3 [b0,b1,b3,b21,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1401 : P := certify 842887 20 3 [b0,b1,b1,b1,b1,b9,b9,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1402 : P := certify 4710883168879506001 63 19 [b0,b0,b0,b0,b1,b1,b3,b3,b3,b35,b35,b1400,b1401] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1403 : P := certify 1721 11 3 [b0,b0,b0,b3,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1404 : P := certify 37813 16 2 [b0,b0,b1,b10,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1405 : P := certify 58537 16 7 [b0,b0,b0,b1,b1,b1,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1406 : P := certify 234149 18 2 [b0,b0,b1405] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1407 : P := certify 1459 11 3 [b0,b1,b1,b1,b1,b1,b1] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1408 : P := certify 262621 19 6 [b0,b0,b1,b1,b3,b1407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1409 : P := certify 4073 12 3 [b0,b0,b0,b630] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1410 : P := certify 8147 13 2 [b0,b1409] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1411 : P := certify 236458529 28 3 [b0,b0,b0,b0,b0,b865,b1410] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1412 : P := certify 3259 12 3 [b0,b1,b1,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1413 : P := certify 567067 20 2 [b0,b1,b42,b1412] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1414 : P := certify 731516431 30 3 [b0,b1,b3,b8,b1413] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1415 : P := certify 10589 14 2 [b0,b0,b1320] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1416 : P := certify 3769 12 7 [b0,b0,b0,b1,b77] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1417 : P := certify 37691 16 6 [b0,b3,b1416] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1418 : P := certify 514851898711 39 6 [b0,b1,b3,b8,b1415,b1417] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1419 : P := certify 3527 12 5 [b0,b35,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1420 : P := certify 9497 14 3 [b0,b0,b0,b799] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1421 : P := certify 2311 12 3 [b0,b1,b3,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1422 : P := certify 79087 17 3 [b0,b1,b2,b2,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1423 : P := certify 5117561597 33 2 [b0,b0,b2,b1421,b1422] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1424 : P := certify 60305345859049 46 13 [b0,b0,b0,b1,b719,b1423] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1425 : P := certify 297927289744047764444862191 88 7 [b0,b3,b2,b2,b2,b8,b1419,b1420,b1424] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1426 : P := certify 2069 12 2 [b0,b0,b9,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1427 : P := certify 4139 13 2 [b0,b1426] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1428 : P := certify 131311 18 3 [b0,b1,b1,b3,b1407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1429 : P := certify 333721 19 13 [b0,b0,b0,b1,b1,b1,b1,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1430 : P := certify 73037 17 2 [b0,b0,b15,b4,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1431 : P := certify 108386909 27 2 [b0,b0,b2,b50,b1430] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1432 : P := certify 24278667617 35 3 [b0,b0,b0,b0,b0,b2,b1431] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1433 : P := certify 420967 19 3 [b0,b1,b1,b2,b6,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1434 : P := certify 39570899 26 2 [b0,b21,b1433] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1435 : P := certify 1512716326973 41 2 [b0,b0,b15,b589,b1434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1436 : P := certify 7129 13 7 [b0,b0,b0,b1,b1,b1,b1,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1437 : P := certify 166861 18 2 [b0,b0,b1,b1,b1,b1,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1438 : P := certify 13841 14 6 [b0,b0,b0,b0,b3,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1439 : P := certify 7086593 23 3 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1438] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1440 : P := certify 37537 16 13 [b0,b0,b0,b0,b0,b1,b12,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1441 : P := certify 9384251 24 2 [b0,b3,b3,b3,b1440] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1442 : P := certify 15313 14 5 [b0,b0,b0,b0,b1,b9,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1443 : P := certify 31541 15 3 [b0,b0,b3,b15,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1444 : P := certify 84039795943 37 3 [b0,b1,b42,b1442,b1443] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1445 : P := certify 4159 13 3 [b0,b1,b1,b1,b2,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1446 : P := certify 31051 15 11 [b0,b1,b1,b1,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1447 : P := certify 83431 17 12 [b0,b1,b1,b1,b1,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1448 : P := certify 3623 12 5 [b0,b816] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1449 : P := certify 1181099 21 2 [b0,b98,b1448] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1450 : P := certify 808074961 30 23 [b0,b0,b0,b0,b1,b3,b2,b9,b18,b447] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1451 : P := certify 1109 11 2 [b0,b0,b204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1452 : P := certify 2861 12 2 [b0,b0,b3,b9,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1453 : P := certify 57221 16 2 [b0,b0,b3,b1452] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1454 : P := certify 38923 16 2 [b0,b1,b6,b210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1455 : P := certify 4795973261 33 2 [b0,b0,b3,b6,b6,b11,b40,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1456 : P := certify 1709 11 3 [b0,b0,b2,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1457 : P := certify 587897 20 3 [b0,b0,b0,b8,b1456] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1458 : P := certify 15285323 24 2 [b0,b6,b1457] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1459 : P := certify 168749965921 38 17 [b0,b0,b0,b0,b0,b1,b3,b10,b1458] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1460 : P := certify 823 10 3 [b0,b1,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1461 : P := certify 161873 18 3 [b0,b0,b0,b0,b29,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1462 : P := certify 266442959 28 31 [b0,b1460,b1461] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1463 : P := certify 16067 14 2 [b0,b42,b204] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1464 : P := certify 1068037759 30 21 [b0,b1,b1,b1,b184,b1463] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1465 : P := certify 23535794707 35 5 [b0,b1,b10,b29,b141,b97] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1466 : P := certify 12739 14 2 [b0,b1,b9,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1467 : P := certify 158597 18 2 [b0,b0,b4,b188] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1468 : P := certify 38039 16 7 [b0,b2,b9,b6,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1469 : P := certify 74480363 27 2 [b0,b9,b11,b1468] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1470 : P := certify 26881 15 11 [b0,b0,b0,b0,b0,b0,b0,b0,b1,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1471 : P := certify 98519 17 7 [b0,b2,b4,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1472 : P := certify 13441 14 11 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1473 : P := certify 409891 19 14 [b0,b1,b3,b6,b779] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1474 : P := certify 7623851 23 6 [b0,b3,b3,b6,b20,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1475 : P := certify 3011 12 2 [b0,b3,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1476 : P := certify 14639 14 11 [b0,b6,b759] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1477 : P := certify 248749 18 2 [b0,b0,b1,b15,b996] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1478 : P := certify 1824179209 31 7 [b0,b0,b0,b1,b15,b15,b264,b1386] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1479 : P := certify 10513 14 7 [b0,b0,b0,b0,b1,b1,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1480 : P := certify 252313 18 5 [b0,b0,b0,b1,b1479] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1481 : P := certify 23761 15 7 [b0,b0,b0,b0,b1,b1,b1,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1482 : P := certify 2281057 22 5 [b0,b0,b0,b0,b0,b1,b1481] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1483 : P := certify 77555939 27 2 [b0,b12,b1482] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1484 : P := certify 2087 12 5 [b0,b2,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1485 : P := certify 85880051 27 2 [b0,b3,b3,b1460,b1484] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1486 : P := certify 231017337191 38 7 [b0,b3,b174,b1485] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1487 : P := certify 163537220852725398851434325720959 108 3 [b0,b1,b1,b1,b1,b2,b15,b10,b18,b1480,b1483,b1486] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1488 : P := certify 68041 17 22 [b0,b0,b0,b1,b1,b1,b1,b1,b3,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1489 : P := certify 492103 19 23 [b0,b1,b1,b1,b6,b274] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1490 : P := certify 28751 15 14 [b0,b3,b3,b3,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1491 : P := certify 487824887233 39 5 [b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b996,b1490] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1492 : P := certify 6956471 23 11 [b0,b3,b15,b15,b35,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1493 : P := certify 13189469017 34 5 [b0,b0,b0,b1,b78,b1492] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1494 : P := certify 6221 13 3 [b0,b0,b3,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1495 : P := certify 48541 16 2 [b0,b0,b1,b3,b155] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1496 : P := certify 68473 17 10 [b0,b0,b0,b1,b1,b1,b243] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1497 : P := certify 620311069270591 50 15 [b0,b1,b3,b1494,b1495,b1496] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1498 : P := certify 9686777657729549057 64 3 [b0,b0,b0,b0,b0,b0,b0,b0,b17,b1497] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1499 : P := certify 255526907582383435705366133939 98 2 [b0,b1493,b1498] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1500 : P := certify 2273 12 3 [b0,b0,b0,b0,b0,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1501 : P := certify 4547 13 2 [b0,b1500] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1502 : P := certify 5851 13 2 [b0,b1,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1503 : P := certify 19181 15 2 [b0,b0,b3,b2,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1504 : P := certify 748021 20 2 [b0,b0,b1,b3,b2,b6,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1505 : P := certify 67057 17 5 [b0,b0,b0,b0,b1,b9,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1506 : P := certify 1207027 21 2 [b0,b1,b1,b1505] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1507 : P := certify 983 10 5 [b0,b719] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1508 : P := certify 2703251 22 10 [b0,b3,b3,b3,b9,b1507] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1509 : P := certify 197807 18 5 [b0,b2,b32,b23] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1510 : P := certify 3560527 22 5 [b0,b1,b1,b1509] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1511 : P := certify 192499963465541 48 11 [b0,b0,b3,b1508,b1510] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1512 : P := certify 4327 13 3 [b0,b1,b2,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1513 : P := certify 36821 16 2 [b0,b0,b3,b2,b68] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1514 : P := certify 5625767248687 43 3 [b0,b1,b1,b6,b20,b50,b103,b172,b223] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1515 : P := certify 28571 15 2 [b0,b3,b434] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1516 : P := certify 4285651 23 2 [b0,b1,b3,b3,b1515] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1517 : P := certify 22247 15 5 [b0,b2,b2,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1518 : P := certify 1973 11 2 [b0,b0,b12,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1519 : P := certify 168513931 28 2 [b0,b1,b1,b3,b6,b18,b1518] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1520 : P := certify 19254501516307153 55 5 [b0,b0,b0,b0,b1,b40,b1517,b1519] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1521 : P := certify 123876132205208335762278423601 97 7 [b0,b0,b0,b0,b1,b1,b1,b3,b3,b103,b1516,b1520] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1522 : P := certify 3547 12 2 [b0,b1,b1,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1523 : P := certify 2109127 22 3 [b0,b1,b32,b915] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1524 : P := certify 2432543 22 5 [b0,b2,b87,b322] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1525 : P := certify 13451 14 2 [b0,b3,b3,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1526 : P := certify 23473 15 5 [b0,b0,b0,b0,b1,b1,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1527 : P := certify 938921 20 3 [b0,b0,b0,b3,b1526] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1528 : P := certify 345389552394109 49 6 [b0,b0,b1,b8,b50,b1525,b1527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1529 : P := certify 541750420721207848681 69 7 [b0,b0,b0,b1,b1,b3,b363,b1528] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1530 : P := certify 887 10 5 [b0,b647] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1531 : P := certify 25339 15 3 [b0,b1,b35,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1532 : P := certify 6277 13 2 [b0,b0,b1,b211] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1533 : P := certify 37663 16 3 [b0,b1,b1532] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1534 : P := certify 41213 16 2 [b0,b0,b820] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1535 : P := certify 2472781 22 2 [b0,b0,b1,b3,b1534] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1536 : P := certify 256128979 28 10 [b0,b1,b2,b2,b75,b841] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1537 : P := certify 3379619 22 2 [b0,b9,b324,b842] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1538 : P := certify 6759239 23 7 [b0,b1537] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1539 : P := certify 3933877099 32 2 [b0,b1,b53,b1538] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1540 : P := certify 15648963099823 44 3 [b0,b1,b1,b6,b12,b1539] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1541 : P := certify 20947 15 3 [b0,b1,b1328] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1542 : P := certify 95107 17 5 [b0,b1,b9,b9,b67] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1543 : P := certify 266801 19 3 [b0,b0,b0,b0,b3,b3,b10,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1544 : P := certify 12806449 24 7 [b0,b0,b0,b0,b1,b1543] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1545 : P := certify 11887 14 3 [b0,b1,b2,b303] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1546 : P := certify 46692137 26 3 [b0,b0,b0,b719,b1545] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1547 : P := certify 5237 13 3 [b0,b0,b2,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1548 : P := certify 28393 15 15 [b0,b0,b0,b1,b2,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1549 : P := certify 31379 15 2 [b0,b42,b661] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1550 : P := certify 251033 18 3 [b0,b0,b0,b1549] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1551 : P := certify 256129 18 7 [b0,b0,b0,b0,b0,b0,b0,b1,b10,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1552 : P := certify 3659 12 2 [b0,b4,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1553 : P := certify 14197 14 11 [b0,b0,b1,b2,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1554 : P := certify 35671 16 3 [b0,b1,b3,b42,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1555 : P := certify 17573 15 2 [b0,b0,b10,b178] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1556 : P := certify 13624382047 34 5 [b0,b1,b9,b12,b1161,b1555] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1557 : P := certify 22125996444329 45 3 [b0,b0,b0,b2,b42,b1556] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1558 : P := certify 8779 14 11 [b0,b1,b2,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1559 : P := certify 59497 16 15 [b0,b0,b0,b1,b20,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1560 : P := certify 6994333 23 6 [b0,b0,b1,b1,b20,b100,b11] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1561 : P := certify 27977333 25 2 [b0,b0,b1560] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1562 : P := certify 32032215596496435569 65 3 [b0,b0,b0,b0,b31,b1558,b1559,b1561] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1563 : P := certify 483869 19 2 [b0,b0,b2,b9,b567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1564 : P := certify 195677 18 2 [b0,b0,b6,b50,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1565 : P := certify 397073 19 3 [b0,b0,b0,b0,b6,b10,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1566 : P := certify 104827273 27 5 [b0,b0,b0,b1,b9,b1565] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1567 : P := certify 41024572597643 46 2 [b0,b1564,b1566] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1568 : P := certify 5439042183600204290159 73 11 [b0,b31,b1563,b1567] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1569 : P := certify 2383 12 5 [b0,b1,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1570 : P := certify 11069 14 2 [b0,b0,b177] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1571 : P := certify 49139 16 2 [b0,b78,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1572 : P := certify 523741 19 2 [b0,b0,b1,b3,b2,b42,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1573 : P := certify 58757 16 2 [b0,b0,b20,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1574 : P := certify 822599 20 7 [b0,b2,b1573] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1575 : P := certify 16033 14 5 [b0,b0,b0,b0,b0,b1,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1576 : P := certify 96199 17 3 [b0,b1,b1575] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1577 : P := certify 8456276897 33 5 [b0,b0,b0,b0,b0,b35,b29,b1576] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1578 : P := certify 4691 13 2 [b0,b3,b2,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1579 : P := certify 37529 16 3 [b0,b0,b0,b1578] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1580 : P := certify 22142111 25 19 [b0,b3,b100,b1579] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1581 : P := certify 47339833319 36 7 [b0,b343,b1580] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1582 : P := certify 6703 13 5 [b0,b1,b743] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1583 : P := certify 3371783 22 5 [b0,b69,b1494] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1584 : P := certify 234750601 28 13 [b0,b0,b0,b1,b1,b3,b3,b2,b4,b48] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1585 : P := certify 5953 13 7 [b0,b0,b0,b0,b0,b0,b1,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1586 : P := certify 19717 15 2 [b0,b0,b1,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1587 : P := certify 9859 14 2 [b0,b1,b4,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1588 : P := certify 13537 14 7 [b0,b0,b0,b0,b0,b1,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1589 : P := certify 707983 20 3 [b0,b1,b9,b12,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1590 : P := certify 403241 19 7 [b0,b0,b0,b3,b12,b702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1591 : P := certify 806483 20 2 [b0,b1590] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1592 : P := certify 28681761413 35 2 [b0,b0,b12,b211,b1591] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1593 : P := certify 6689 13 3 [b0,b0,b0,b0,b0,b9,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1594 : P := certify 8969 14 3 [b0,b0,b0,b15,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1595 : P := certify 1197187 21 2 [b0,b1,b17,b863] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1596 : P := certify 25576703069 35 2 [b0,b0,b2,b2,b27,b1595] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1597 : P := certify 2992157106676109246551 72 6 [b0,b1,b3,b3,b6,b1593,b1594,b1596] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1598 : P := certify 771976533522436185610159 80 6 [b0,b1,b8,b1597] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1599 : P := certify 9263718402269234227321909 83 2 [b0,b0,b1,b1598] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1600 : P := certify 1032670816743843860998850056278950666491537 140 5 [b0,b0,b0,b0,b1,b9,b12,b173,b1592,b1599] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1601 : P := certify 5531 13 10 [b0,b3,b2,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1602 : P := certify 44249 16 3 [b0,b0,b0,b1601] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1603 : P := certify 39449441 26 7 [b0,b0,b0,b0,b0,b3,b78,b346] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1604 : P := certify 48779 16 2 [b0,b42,b42,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1605 : P := certify 3849245618819 42 2 [b0,b10,b165,b612,b1604] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1606 : P := certify 3323 12 2 [b0,b9,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1607 : P := certify 9071791 24 7 [b0,b1,b3,b2,b6,b1606] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1608 : P := certify 16753783618801 44 7 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b3,b3,b15,b1607] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1609 : P := certify 702773 20 2 [b0,b0,b2,b15,b140] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1610 : P := certify 192971705688577 48 10 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b1,b1,b1,b1,b516,b1609] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1611 : P := certify 6367 13 3 [b0,b1,b1119] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1612 : P := certify 382021 19 6 [b0,b0,b1,b3,b1611] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1613 : P := certify 39443 16 2 [b0,b6,b20,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1614 : P := certify 236659 18 10 [b0,b1,b1613] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1615 : P := certify 952315817 30 3 [b0,b0,b0,b589,b1614] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1616 : P := certify 3712990163251158343 62 5 [b0,b1,b1,b1,b1,b1,b1,b2,b1612,b1615] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1617 : P := certify 43997 16 2 [b0,b0,b12,b897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1618 : P := certify 31327 15 6 [b0,b1,b10,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1619 : P := certify 191744627 28 2 [b0,b11,b245,b260] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1620 : P := certify 684773368023307 50 2 [b0,b1,b15,b1618,b1619] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1621 : P := certify 497145465184920883 59 2 [b0,b1,b9,b9,b1620] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1622 : P := certify 7393043252728445862200639 83 7 [b0,b6,b6,b1617,b1621] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1623 : P := certify 4790692027768032918706014073 92 10 [b0,b0,b0,b1,b1,b1,b1,b1622] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1624 : P := certify 19162768111072131674824056293 94 2 [b0,b0,b1623] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1625 : P := certify 1993 11 5 [b0,b0,b0,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1626 : P := certify 3299 12 2 [b0,b12,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1627 : P := certify 11317 14 2 [b0,b0,b1,b10,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1628 : P := certify 71483 17 2 [b0,b92,b125] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1629 : P := certify 428899 19 3 [b0,b1,b1628] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1630 : P := certify 829097 20 3 [b0,b0,b0,b20,b74] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1631 : P := certify 10103633 24 3 [b0,b0,b0,b0,b2,b9,b100,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1632 : P := certify 36929 16 3 [b0,b0,b0,b0,b0,b0,b922] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1633 : P := certify 24668573 25 2 [b0,b0,b57,b1632] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1634 : P := certify 49337147 26 2 [b0,b1633] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1635 : P := certify 260329 18 7 [b0,b0,b0,b1,b1210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1636 : P := certify 93718441 27 14 [b0,b0,b0,b1,b1,b3,b1635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1637 : P := certify 20399 15 7 [b0,b2,b4,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1638 : P := certify 1468729 21 13 [b0,b0,b0,b1,b1,b1637] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1639 : P := certify 5874917 23 2 [b0,b0,b1638] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1640 : P := certify 9164870521 34 17 [b0,b0,b0,b1,b3,b6,b1639] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1641 : P := certify 24421 15 7 [b0,b0,b1,b3,b9,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1642 : P := certify 1082128357507 40 5 [b0,b1,b2,b2,b10,b831,b1641] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1643 : P := certify 2539 12 2 [b0,b1,b1,b1,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1644 : P := certify 228511 18 3 [b0,b1,b1,b3,b1643] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1645 : P := certify 87681719 27 11 [b0,b14,b24,b276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1646 : P := certify 3807886897042230451 62 2 [b0,b1,b3,b3,b2,b51,b1644,b1645] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1647 : P := certify 1531 11 2 [b0,b1,b1,b3,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1648 : P := certify 4289 13 3 [b0,b0,b0,b0,b0,b0,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1649 : P := certify 5659 13 2 [b0,b1,b10,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1650 : P := certify 46061 16 2 [b0,b0,b3,b2,b2,b21] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1651 : P := certify 104281 17 26 [b0,b0,b0,b1,b3,b9,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1652 : P := certify 215573 18 2 [b0,b0,b2,b310] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1653 : P := certify 561313 20 5 [b0,b0,b0,b0,b0,b1,b1,b1010] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1654 : P := certify 46859221 26 2 [b0,b0,b1,b1,b3,b1635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1655 : P := certify 1567 11 3 [b0,b1,b1,b1,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1656 : P := certify 9403 14 3 [b0,b1,b1655] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1657 : P := certify 282091 19 3 [b0,b1,b3,b1656] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1658 : P := certify 62060021 26 2 [b0,b0,b3,b9,b1657] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1659 : P := certify 3855937 22 10 [b0,b0,b0,b0,b0,b0,b1,b2,b15,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1660 : P := certify 31479823396757 45 2 [b0,b0,b2,b2,b10,b816,b1659] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1661 : P := certify 7507 13 2 [b0,b1,b1,b1,b103] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1662 : P := certify 30029 15 2 [b0,b0,b1661] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1663 : P := certify 3963829 22 2 [b0,b0,b1,b9,b1662] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1664 : P := certify 15855317 24 2 [b0,b0,b1663] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1665 : P := certify 41390074967850331 56 7 [b0,b1,b3,b12,b29,b33,b243,b1664] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1666 : P := certify 2267 12 2 [b0,b9,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1667 : P := certify 21589 15 2 [b0,b0,b1,b2,b24] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1668 : P := certify 446041 19 11 [b0,b0,b0,b1,b1,b1,b3,b2,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1669 : P := certify 23429611 25 3 [b0,b1,b1,b3,b1635] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1670 : P := certify 56409643 26 3 [b0,b1,b1,b1,b32,b1120] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1671 : P := certify 12923 14 2 [b0,b2,b6,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1672 : P := certify 826632619 30 3 [b0,b1,b2,b306,b1671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1673 : P := certify 15581 14 2 [b0,b0,b3,b15,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1674 : P := certify 744451 20 3 [b0,b1,b3,b3,b2,b404] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1675 : P := certify 23198582063 35 5 [b0,b1673,b1674] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1676 : P := certify 38381927 26 5 [b0,b9,b9,b23,b126] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1677 : P := certify 307055417 29 3 [b0,b0,b0,b1676] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1678 : P := certify 13952598148481 44 3 [b0,b0,b0,b0,b0,b0,b0,b3,b32,b1677] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1679 : P := certify 3863 12 5 [b0,b935] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1680 : P := certify 17509 15 2 [b0,b0,b1,b1407] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1681 : P := certify 197759 18 7 [b0,b9,b11,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1682 : P := certify 14102411 24 2 [b0,b3,b2,b42,b1203] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1683 : P := certify 131759 18 11 [b0,b9,b50,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1684 : P := certify 263519 19 7 [b0,b1683] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1685 : P := certify 18973369 25 11 [b0,b0,b0,b1,b1,b1684] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1686 : P := certify 16381 14 2 [b0,b0,b1,b1,b3,b2,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1687 : P := certify 145949 18 2 [b0,b0,b9,b4,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1688 : P := certify 1270657 21 5 [b0,b0,b0,b0,b0,b0,b0,b1,b1,b129] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1689 : P := certify 4447 13 3 [b0,b1,b1,b6,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1690 : P := certify 391337 19 3 [b0,b0,b0,b9,b1689] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1691 : P := certify 25654001 25 6 [b0,b0,b0,b0,b3,b3,b3,b154,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1692 : P := certify 625552508473588471 60 3 [b0,b1,b3,b4,b29,b1690,b1691] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1693 : P := certify 48823 16 5 [b0,b1,b78,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1694 : P := certify 1319 11 13 [b0,b499] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1695 : P := certify 63313 16 5 [b0,b0,b0,b0,b1,b1694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1696 : P := certify 22937536978351 45 6 [b0,b1,b3,b3,b10,b58,b164,b1695] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1697 : P := certify 23087 15 5 [b0,b2,b12,b53] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1698 : P := certify 37049 16 6 [b0,b0,b0,b9,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1699 : P := certify 74099 17 2 [b0,b1698] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1700 : P := certify 148199 18 7 [b0,b1699] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1701 : P := certify 724153 20 5 [b0,b0,b0,b1,b9,b6,b229] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1702 : P := certify 5381 13 3 [b0,b0,b3,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1703 : P := certify 107621 17 2 [b0,b0,b3,b1702] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1704 : P := certify 860969 20 3 [b0,b0,b0,b1703] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1705 : P := certify 158822951431 38 11 [b0,b1,b3,b9,b6,b8,b1704] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1706 : P := certify 55829 16 2 [b0,b0,b12,b293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1707 : P := certify 15894170606833 44 11 [b0,b0,b0,b0,b1,b2,b30,b1079,b1706] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1708 : P := certify 5782172113400990737 63 5 [b0,b0,b0,b0,b1,b9,b6,b50,b1707] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1709 : P := certify 43151 16 11 [b0,b3,b3,b593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1710 : P := certify 460079 19 7 [b0,b176,b210] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1711 : P := certify 4571251 23 2 [b0,b1,b3,b3,b3,b3,b10,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1712 : P := certify 5521 13 11 [b0,b0,b0,b0,b1,b3,b10] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1713 : P := certify 2729 12 3 [b0,b0,b0,b9,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1714 : P := certify 120077 17 2 [b0,b0,b9,b1713] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1715 : P := certify 632449641619 40 10 [b0,b1,b1,b50,b1712,b1714] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1716 : P := certify 14401 14 11 [b0,b0,b0,b0,b0,b0,b1,b1,b3,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1717 : P := certify 20407 15 5 [b0,b1,b15,b14] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1718 : P := certify 81629 17 2 [b0,b0,b1717] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1719 : P := certify 163259 18 2 [b0,b1718] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1720 : P := certify 19919 15 7 [b0,b10,b173] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1721 : P := certify 956113 20 5 [b0,b0,b0,b0,b1,b1720] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1722 : P := certify 43981199 26 11 [b0,b10,b1721] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1723 : P := certify 150287 18 5 [b0,b98,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1724 : P := certify 704161 20 19 [b0,b0,b0,b0,b0,b1,b1,b1,b3,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1725 : P := certify 6037 13 5 [b0,b0,b1,b589] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1726 : P := certify 110211473 27 3 [b0,b0,b0,b0,b2,b98,b1725] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1727 : P := certify 10061 14 3 [b0,b0,b3,b589] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1728 : P := certify 27669118297 35 11 [b0,b0,b0,b1,b15,b20,b98,b1727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1729 : P := certify 51341 16 2 [b0,b0,b3,b12,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1730 : P := certify 22392890561 35 3 [b0,b0,b0,b0,b0,b0,b3,b42,b21,b1729] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1731 : P := certify 36230454570129675721 65 7 [b0,b0,b0,b1,b3,b98,b51,b223,b1730] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1732 : P := certify 3371 12 2 [b0,b3,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1733 : P := certify 5449 13 7 [b0,b0,b0,b1,b112] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1734 : P := certify 8293 14 2 [b0,b0,b1,b1161] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1735 : P := certify 352081 19 13 [b0,b0,b0,b0,b1,b1,b1,b3,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1736 : P := certify 7466033 23 3 [b0,b0,b0,b0,b2,b2,b11,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1737 : P := certify 90599 17 11 [b0,b53,b76] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1738 : P := certify 22177548013 35 2 [b0,b0,b1,b1637,b1737] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1739 : P := certify 1596783456937 41 5 [b0,b0,b0,b1,b1,b1738] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1740 : P := certify 6387133827749 43 2 [b0,b0,b1739] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1741 : P := certify 114968408899483 47 2 [b0,b1,b1,b1740] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1742 : P := certify 7681 13 17 [b0,b0,b0,b0,b0,b0,b0,b0,b0,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1743 : P := certify 176041 18 14 [b0,b0,b0,b1,b1,b1,b3,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1744 : P := certify 64499 16 2 [b0,b2,b12,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1745 : P := certify 534567713 29 3 [b0,b0,b0,b0,b0,b2,b20,b1744] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1746 : P := certify 170353 18 5 [b0,b0,b0,b0,b1,b1,b2,b6,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1747 : P := certify 4483 13 2 [b0,b1,b1,b1,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1748 : P := certify 19441 15 13 [b0,b0,b0,b0,b1,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1749 : P := certify 19927 15 6 [b0,b1,b1,b1,b1,b1,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1750 : P := certify 1623931 21 17 [b0,b1,b3,b2,b9,b15,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1751 : P := certify 48847 16 3 [b0,b1,b2,b584] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1752 : P := certify 10746341 24 3 [b0,b0,b3,b9,b1751] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1753 : P := certify 4861 13 11 [b0,b0,b1,b1,b1,b1,b1,b3] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1754 : P := certify 7193 13 3 [b0,b0,b0,b42,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1755 : P := certify 201487636602438195784363 78 3 [b0,b1,b2,b78,b44,b7,b152,b527] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1756 : P := certify 78233 17 3 [b0,b0,b0,b2,b9,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1757 : P := certify 35532364099 36 10 [b0,b1,b2,b9,b153,b68,b408] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1758 : P := certify 312709 19 7 [b0,b0,b1,b9,b10,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1759 : P := certify 3144457 22 5 [b0,b0,b0,b1,b1,b2,b12,b65] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1760 : P := certify 4327489 23 7 [b0,b0,b0,b0,b0,b0,b1,b1,b9,b45] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1761 : P := certify 228511817 28 5 [b0,b0,b0,b6,b65,b1067] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1762 : P := certify 6263 13 5 [b0,b4,b154] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1763 : P := certify 11311 14 3 [b0,b1,b3,b6,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1764 : P := certify 31271 15 7 [b0,b3,b50,b100] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1765 : P := certify 108187 17 5 [b0,b1,b6,b15,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1766 : P := certify 432749 19 2 [b0,b0,b1765] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1767 : P := certify 1303 11 6 [b0,b1,b2,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1768 : P := certify 5385997 23 5 [b0,b0,b1,b1,b2,b9,b42,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1769 : P := certify 2692999 22 11 [b0,b1,b1,b2,b9,b42,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1770 : P := certify 7691 13 2 [b0,b3,b273] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1771 : P := certify 430697 19 5 [b0,b0,b0,b2,b1770] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1772 : P := certify 647753 20 5 [b0,b0,b0,b2,b8,b174] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1773 : P := certify 2297 12 5 [b0,b0,b0,b2,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1774 : P := certify 6883 13 2 [b0,b1,b4,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1775 : P := certify 7369 13 7 [b0,b0,b0,b1,b73] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1776 : P := certify 162119 18 11 [b0,b9,b1775] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1777 : P := certify 324239 19 11 [b0,b1776] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1778 : P := certify 22434744889 35 11 [b0,b0,b0,b1,b1,b4,b4,b1777] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1779 : P := certify 195019441 28 13 [b0,b0,b0,b0,b1,b3,b2,b9,b17,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1780 : P := certify 2157187 22 2 [b0,b1,b16,b671] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1781 : P := certify 280434311 29 19 [b0,b3,b6,b1780] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1782 : P := certify 2243474489 32 3 [b0,b0,b0,b1781] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1783 : P := certify 12853 14 5 [b0,b0,b1,b1,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1784 : P := certify 857 10 3 [b0,b0,b0,b40] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1785 : P := certify 6857 13 3 [b0,b0,b0,b1784] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1786 : P := certify 1823963 21 2 [b0,b2,b15,b1785] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1787 : P := certify 97509721 27 47 [b0,b0,b0,b1,b3,b2,b9,b17,b58] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1788 : P := certify 739 10 3 [b0,b1,b1,b35] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1789 : P := certify 20693 15 2 [b0,b0,b2,b1788] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1790 : P := certify 1903757 21 2 [b0,b0,b10,b1789] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1791 : P := certify 99810171997 37 2 [b0,b0,b1,b12,b24,b1790] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1792 : P := certify 6427 13 3 [b0,b1,b1,b1,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1793 : P := certify 8941 14 6 [b0,b0,b1,b3,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1794 : P := certify 6961 13 13 [b0,b0,b0,b0,b1,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1795 : P := certify 2867933 22 2 [b0,b0,b92,b1794] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1796 : P := certify 49905085999 36 6 [b0,b1,b12,b24,b1790] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1797 : P := certify 1607 11 5 [b0,b9,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1798 : P := certify 1367 11 5 [b0,b45] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1799 : P := certify 82021 17 22 [b0,b0,b1,b3,b1798] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1800 : P := certify 95393 17 3 [b0,b0,b0,b0,b0,b9,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1801 : P := certify 608459012088799 50 3 [b0,b1,b6,b853,b1799,b1800] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1802 : P := certify 240589 18 6 [b0,b0,b1,b1,b35,b98] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1803 : P := certify 75269 17 2 [b0,b0,b4,b164] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1804 : P := certify 3161299 22 2 [b0,b1,b2,b1803] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1805 : P := certify 917087137 30 5 [b0,b0,b0,b0,b0,b1,b2,b2,b15,b4,b34] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1806 : P := certify 43499 16 2 [b0,b2,b6,b87] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1807 : P := certify 782983 20 6 [b0,b1,b1,b1806] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1808 : P := certify 31280679788951 45 13 [b0,b3,b3,b24,b1314,b1807] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1809 : P := certify 28729 15 22 [b0,b0,b0,b1,b1,b1,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1810 : P := certify 261241 18 11 [b0,b0,b0,b1,b3,b2,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1811 : P := certify 397608803 29 2 [b0,b305,b1810] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1812 : P := certify 795217607 30 5 [b0,b1811] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1813 : P := certify 11833 14 5 [b0,b0,b0,b1,b12,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1814 : P := certify 51853 16 11 [b0,b0,b1,b42,b324] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1815 : P := certify 927001 20 14 [b0,b0,b0,b1,b1,b3,b3,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1816 : P := certify 2357 12 2 [b0,b0,b15,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1817 : P := certify 463501 19 2 [b0,b0,b1,b1,b3,b3,b3,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1818 : P := certify 17827 15 2 [b0,b1,b968] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1819 : P := certify 18121 15 23 [b0,b0,b0,b1,b3,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1820 : P := certify 55871 16 7 [b0,b3,b20,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1821 : P := certify 165799 18 7 [b0,b1,b1,b17,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1822 : P := certify 2332951 22 21 [b0,b1,b3,b3,b92,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1823 : P := certify 4703 13 5 [b0,b83] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1824 : P := certify 196271 18 11 [b0,b3,b15,b652] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1825 : P := certify 77537251093 37 22 [b0,b0,b1,b2,b1823,b1824] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1826 : P := certify 13009975360894471 54 3 [b0,b1,b3,b2,b12,b21,b1825] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1827 : P := certify 7289088383388253664437433 83 3 [b0,b0,b0,b2,b100,b16,b326,b1826] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1828 : P := certify 4457 13 3 [b0,b0,b0,b104] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1829 : P := certify 31321 15 7 [b0,b0,b0,b1,b1,b1,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1830 : P := certify 291619 19 2 [b0,b1,b1,b12,b276] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1831 : P := certify 6569 13 3 [b0,b0,b0,b293] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1832 : P := certify 62192927161 36 33 [b0,b0,b0,b1,b1,b3,b2,b6,b12,b12,b1831] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1833 : P := certify 4309668216560569151 62 7 [b0,b3,b3,b58,b364,b1832] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1834 : P := certify 15661 14 2 [b0,b0,b1,b1,b1,b3,b42] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1835 : P := certify 2441 12 6 [b0,b0,b0,b3,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1836 : P := certify 61667 16 2 [b0,b9,b1011] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1837 : P := certify 8263379 23 2 [b0,b29,b1836] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1838 : P := certify 16526759 24 7 [b0,b1837] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1839 : P := certify 33053519 25 7 [b0,b1838] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1840 : P := certify 1652675951 31 11 [b0,b3,b3,b1839] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1841 : P := certify 209777463812333 48 2 [b0,b0,b6,b1835,b1840] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1842 : P := certify 1583 11 5 [b0,b2,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1843 : P := certify 7327657 23 19 [b0,b0,b0,b1,b1,b2,b2,b4,b29] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1844 : P := certify 73061 17 2 [b0,b0,b3,b6,b182] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1845 : P := certify 13297103 24 5 [b0,b2,b6,b1844] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1846 : P := certify 127540261 27 10 [b0,b0,b1,b1,b3,b42,b50,b176] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1847 : P := certify 1058389 21 2 [b0,b0,b1,b11,b245] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1848 : P := certify 2385608807 32 5 [b0,b2,b2,b10,b1847] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1849 : P := certify 6713103182899 43 19 [b0,b1,b2,b29,b1848] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1850 : P := certify 71316922984999 47 3 [b0,b1,b42,b14,b1161,b1507,b1732] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1851 : P := certify 5119 13 3 [b0,b1,b400] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1852 : P := certify 25171 15 3 [b0,b1,b3,b521] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1853 : P := certify 30703 15 3 [b0,b1,b2,b12,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1854 : P := certify 10259 14 2 [b0,b10,b56] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1855 : P := certify 82073 17 3 [b0,b0,b0,b1854] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1856 : P := certify 11743 14 3 [b0,b1,b15,b92] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1857 : P := certify 281833 19 5 [b0,b0,b0,b1,b1856] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1858 : P := certify 977 10 3 [b0,b0,b0,b0,b17] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1859 : P := certify 13679 14 7 [b0,b2,b1858] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1860 : P := certify 24169 15 11 [b0,b0,b0,b1,b15,b50] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1861 : P := certify 15152453 24 11 [b0,b0,b2,b35,b29,b55] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1862 : P := certify 1951 11 3 [b0,b1,b3,b3,b6] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1863 : P := certify 42875177 26 3 [b0,b0,b0,b35,b29,b1862] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1864 : P := certify 83761 17 11 [b0,b0,b0,b0,b1,b3,b217] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1865 : P := certify 2559066073 32 15 [b0,b0,b0,b1,b15,b29,b1864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1866 : P := certify 2371 12 2 [b0,b1,b3,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1867 : P := certify 10607 14 5 [b0,b1277] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1868 : P := certify 9739278030221 44 3 [b0,b0,b3,b12,b12,b29,b1866,b1867] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1869 : P := certify 252401 18 3 [b0,b0,b0,b0,b3,b3,b157] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1870 : P := certify 14177 14 3 [b0,b0,b0,b0,b0,b647] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1871 : P := certify 1000527599 30 7 [b0,b2,b32,b32,b1870] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1872 : P := certify 140073863861 38 2 [b0,b0,b3,b2,b1871] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1873 : P := certify 3747607031112307667 62 2 [b0,b50,b1869,b1872] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1874 : P := certify 1217 11 3 [b0,b0,b0,b0,b0,b0,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1875 : P := certify 2417 12 3 [b0,b0,b0,b0,b16] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1876 : P := certify 148961 18 3 [b0,b0,b0,b0,b0,b3,b2,b2,b15] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1877 : P := certify 268069 19 6 [b0,b0,b1,b11,b392] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1878 : P := certify 62683 16 3 [b0,b1,b4,b25] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1879 : P := certify 7145863 23 3 [b0,b1,b15,b1878] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1880 : P := certify 61261 16 2 [b0,b0,b1,b3,b898] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1881 : P := certify 115293203 27 2 [b0,b253,b1880] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1882 : P := certify 13471643 24 2 [b0,b8,b490,b179] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1883 : P := certify 188603003 28 2 [b0,b2,b1882] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1884 : P := certify 1279533037 31 2 [b0,b0,b1,b15,b29,b1864] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1885 : P := certify 2309 12 2 [b0,b0,b922] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1886 : P := certify 85607 17 5 [b0,b10,b265] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1887 : P := certify 684857 20 3 [b0,b0,b0,b1886] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1888 : P := certify 24517014940753 45 15 [b0,b0,b0,b0,b1,b12,b15,b1885,b1887] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1889 : P := certify 10711 14 3 [b0,b1,b1,b3,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1890 : P := certify 81203 17 2 [b0,b9,b389] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1891 : P := certify 2287 12 19 [b0,b1,b1,b5] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1892 : P := certify 13723 14 2 [b0,b1,b1891] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1893 : P := certify 2470141 22 6 [b0,b0,b1,b1,b3,b1892] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1894 : P := certify 15716917 24 2 [b0,b0,b1,b1,b1,b1,b14,b69] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1895 : P := certify 2339 12 2 [b0,b2,b57] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1896 : P := certify 18713 15 3 [b0,b0,b0,b1895] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1897 : P := certify 2732099 22 2 [b0,b18,b1896] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1898 : P := certify 19676576999 35 7 [b0,b6,b204,b1897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1899 : P := certify 39841 16 31 [b0,b0,b0,b0,b0,b1,b3,b36] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1900 : P := certify 29021 15 2 [b0,b0,b3,b540] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1901 : P := certify 58043 16 2 [b0,b1900] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1902 : P := certify 21673 15 10 [b0,b0,b0,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1903 : P := certify 7416361 23 11 [b0,b0,b0,b1,b1,b1,b1,b1,b3,b2,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1904 : P := certify 47392381 26 6 [b0,b0,b1,b1,b3,b2,b42,b473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1905 : P := certify 10837 14 2 [b0,b0,b1,b1,b2,b8] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1906 : P := certify 23696191 25 3 [b0,b1,b1,b3,b2,b42,b473] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1907 : P := certify 33791 16 7 [b0,b3,b4,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1908 : P := certify 1133836730401 41 13 [b0,b0,b0,b0,b0,b1,b3,b3,b9,b4,b35,b1907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1909 : P := certify 353641 19 11 [b0,b0,b0,b1,b3,b2,b213] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1910 : P := certify 566918365201 40 7 [b0,b0,b0,b0,b1,b3,b3,b9,b4,b35,b1907] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1911 : P := certify 11969 14 3 [b0,b0,b0,b0,b0,b0,b9,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1912 : P := certify 22286279 25 7 [b0,b2,b2,b15,b1911] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1913 : P := certify 39551 16 7 [b0,b3,b3,b2,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1914 : P := certify 60816001 26 29 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b3,b3,b2,b51] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1915 : P := certify 261389 18 2 [b0,b0,b154,b897] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1916 : P := certify 6203 13 2 [b0,b2,b647] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1917 : P := certify 15319 14 3 [b0,b1,b1,b10,b20] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1918 : P := certify 1330332599 31 7 [b0,b2,b1916,b1917] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1919 : P := certify 535347624791488552837151 79 7 [b0,b3,b3,b2,b53,b31,b34,b1915,b1918] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1920 : P := certify 10139 14 2 [b0,b20,b31] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1921 : P := certify 790843 20 2 [b0,b1,b6,b1920] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1922 : P := certify 2088221 21 2 [b0,b0,b3,b68,b71] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1923 : P := certify 6563 13 5 [b0,b12,b172] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1924 : P := certify 562790377 30 5 [b0,b0,b0,b1,b1,b1,b71,b1923] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1925 : P := certify 5576537758244672425387 73 2 [b0,b1,b1921,b1922,b1924] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1926 : P := certify 56501 16 3 [b0,b0,b3,b3,b3,b43] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1927 : P := certify 1808033 21 3 [b0,b0,b0,b0,b0,b1926] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1928 : P := certify 90401651 27 2 [b0,b3,b3,b1927] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1929 : P := certify 213167093059 38 2 [b0,b1,b1,b67,b1928] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1930 : P := certify 4811607624527749 53 2 [b0,b0,b1,b1,b1,b9,b15,b1929] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1931 : P := certify 15320158676496352817 64 3 [b0,b0,b0,b0,b23,b1930] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1932 : P := certify 7841 13 12 [b0,b0,b0,b0,b0,b3,b2,b2] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1933 : P := certify 15683 14 2 [b0,b1932] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1934 : P := certify 71263553 27 3 [b0,b0,b0,b0,b0,b0,b32,b1933] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1935 : P := certify 17666519842913 45 3 [b0,b0,b0,b0,b0,b17,b5,b1934] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1936 : P := certify 2399 12 11 [b0,b9,b27] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1937 : P := certify 123341 17 3 [b0,b0,b3,b2,b191] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1938 : P := certify 3550740709 32 7 [b0,b0,b1,b1936,b1937] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1939 : P := certify 10357 14 2 [b0,b0,b1,b593] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1940 : P := certify 62143 16 3 [b0,b1,b1939] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1941 : P := certify 16313904647 34 5 [b0,b6,b10,b127,b1940] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1942 : P := certify 19810844310673733755267 75 5 [b0,b1,b1,b15,b1938,b1941] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1943 : P := certify 328017025014102923449988663752960080886511412965881 168 23 [b0,b0,b0,b1,b1,b3,b2,b2,b6,b42,b8,b40,b43,b5,b25,b436,b64,b437,b1942] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1944 : P := certify 33023 16 5 [b0,b9,b15,b78] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1945 : P := certify 66047 17 5 [b0,b1944] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1946 : P := certify 46181 16 2 [b0,b0,b3,b1885] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1947 : P := certify 92363 17 2 [b0,b1946] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1948 : P := certify 554179 20 2 [b0,b1,b1947] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1949 : P := certify 721207 20 3 [b0,b1,b1,b92,b151] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1950 : P := certify 3359 12 11 [b0,b10,b18] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1951 : P := certify 1592167 21 3 [b0,b1,b78,b1950] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1952 : P := certify 44580677 26 2 [b0,b0,b2,b1951] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1953 : P := certify 4524167363 33 2 [b0,b9,b6,b29,b14,b1694] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1954 : P := certify 1411181 21 2 [b0,b0,b3,b20,b411] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1955 : P := certify 49603 16 3 [b0,b1,b2,b166] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1956 : P := certify 68867124217 37 5 [b0,b0,b0,b1,b9,b10,b4,b32,b727] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1957 : P := certify 752016224236259541004837 80 2 [b0,b0,b1,b6,b1954,b1955,b1956] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1958 : P := certify 20413483548817050099668662683208987 114 3 [b0,b1,b1953,b1957] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1959 : P := certify 17841384621666101787110411185124654639 124 17 [b0,b15,b10,b1958] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1960 : P := certify 13633 14 5 [b0,b0,b0,b0,b0,b0,b1,b32] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1961 : P := certify 6449 13 3 [b0,b0,b0,b0,b6,b4] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1962 : P := certify 12899 14 2 [b0,b1961] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1963 : P := certify 25799 15 7 [b0,b1962] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1964 : P := certify 7430113 23 5 [b0,b0,b0,b0,b0,b1,b1,b1963] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1965 : P := certify 10037641 24 14 [b0,b0,b0,b1,b3,b75,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1966 : P := certify 3301 12 6 [b0,b0,b1,b3,b3,b9] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1967 : P := certify 1670411 21 2 [b0,b3,b2,b2,b2,b234] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1968 : P := certify 1867 11 2 [b0,b1,b264] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1969 : P := certify 3584641 22 23 [b0,b0,b0,b0,b0,b0,b0,b1,b3,b1968] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1970 : P := certify 11975647514903 44 5 [b0,b1967,b1969] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1971 : P := certify 2846276096162025817 62 5 [b0,b0,b0,b1,b1,b1966,b1970] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1972 : P := certify 19249 15 7 [b0,b0,b0,b0,b1,b169] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1973 : P := certify 91397 17 2 [b0,b0,b18,b171] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1974 : P := certify 2129549 22 2 [b0,b0,b77,b888] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1975 : P := certify 5018821 23 6 [b0,b0,b1,b3,b75,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1976 : P := certify 15233 14 3 [b0,b0,b0,b0,b0,b0,b0,b2,b12] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1977 : P := certify 2509411 22 2 [b0,b1,b3,b75,b137] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1978 : P := certify 627353 20 3 [b0,b0,b0,b9,b1436] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1979 : P := certify 147073 18 5 [b0,b0,b0,b0,b0,b0,b0,b1,b490] (by decide +kernel)
set_option maxRecDepth 8192 in
def b1980 : P := certify 1155061 21 2 [b0,b0,b1,b1,b1,b1,b3,b10,b4] (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass1 : Run 1 2 11 1512 :=
  sound [
    ([(b0,1)],0),
    ([(b1,1)],1),
    ([(b0,2)],1),
    ([(b2,1)],2),
    ([(b0,3)],2),
    ([(b1,1),(b3,1)],2),
    ([(b0,3),(b1,1)],2),
    ([(b0,2),(b1,1),(b3,1)],3),
    ([(b0,3),(b1,1),(b2,1)],3),
    ([(b0,5),(b1,1),(b3,1)],3)]
    1 2 11 1512 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass11 : Run 11 1512 21 50328576 :=
  sound [
    ([(b0,3),(b1,3),(b2,1)],3),
    ([(b0,6),(b1,1),(b3,2)],3),
    ([(b0,2),(b4,1),(b5,1)],3),
    ([(b0,12),(b2,1)],3),
    ([(b0,3),(b7,1)],3),
    ([(b0,13),(b1,1),(b3,1)],4),
    ([(b0,3),(b1,2),(b8,1),(b5,1)],4),
    ([(b0,9),(b1,1),(b3,1),(b9,1),(b6,1)],4),
    ([(b0,6),(b1,3),(b2,1),(b9,1),(b4,1)],4),
    ([(b0,13),(b1,1),(b3,1),(b5,1)],4)]
    11 1512 21 50328576 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass21 : Run 21 50328576 31 33151875434496 :=
  sound [
    ([(b0,10),(b1,2),(b8,1),(b5,1)],4),
    ([(b0,9),(b9,1),(b6,1),(b10,1),(b11,1)],4),
    ([(b0,7),(b1,5),(b3,1),(b2,1),(b9,1),(b4,1)],4),
    ([(b0,13),(b1,3),(b3,1),(b2,1),(b6,1),(b12,1)],4),
    ([(b0,9),(b1,4),(b3,1),(b2,1),(b8,1),(b5,1)],4),
    ([(b0,13),(b1,2),(b9,4),(b4,1)],4),
    ([(b0,5),(b1,1),(b3,1),(b6,1),(b8,1),(b5,1),(b13,1)],4),
    ([(b0,14),(b1,5),(b2,2),(b9,1),(b14,1)],4),
    ([(b0,6),(b1,4),(b3,1),(b2,2),(b6,1),(b15,1),(b4,1),(b16,1)],4),
    ([(b0,12),(b1,2),(b3,1),(b2,1),(b9,2),(b15,2),(b5,1)],4)]
    21 50328576 31 33151875434496 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass31 : Run 31 33151875434496 41 36790009800671232000 :=
  sound [
    ([(b0,11),(b1,2),(b2,1),(b6,1),(b15,1),(b5,1),(b7,1)],4),
    ([(b0,26),(b1,2),(b3,2),(b2,2),(b6,2)],5),
    ([(b1,2),(b2,1),(b6,1),(b15,1),(b4,1),(b17,1),(b18,1),(b19,1)],5),
    ([(b0,14),(b3,1),(b2,1),(b9,1),(b6,1),(b4,1),(b20,1),(b22,1)],5),
    ([(b0,15),(b1,3),(b3,1),(b2,2),(b15,1),(b4,1),(b16,1),(b23,1)],5),
    ([(b0,17),(b1,3),(b3,5),(b12,1),(b15,2),(b24,1)],5),
    ([(b0,6),(b1,9),(b3,1),(b2,2),(b15,1),(b4,1),(b8,1),(b18,1),(b5,1)],5),
    ([(b0,20),(b1,2),(b3,1),(b9,3),(b15,1),(b20,1),(b17,1),(b5,1)],5),
    ([(b0,15),(b1,2),(b3,1),(b2,2),(b6,1),(b15,1),(b4,1),(b17,1),(b5,1),(b25,1)],5),
    ([(b0,18),(b1,3),(b3,2),(b2,1),(b6,3),(b12,1),(b15,1),(b4,1),(b24,1)],5)]
    31 33151875434496 41 36790009800671232000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass41 : Run 41 36790009800671232000 51 620187038393672916812169216 :=
  sound [
    ([(b0,17),(b1,3),(b3,3),(b2,1),(b12,1),(b4,1),(b8,1),(b26,1)],5),
    ([(b0,35),(b1,6),(b3,1),(b2,1),(b9,1),(b6,1),(b15,1),(b18,1)],5),
    ([(b0,10),(b1,5),(b3,2),(b2,2),(b6,1),(b15,1),(b20,2),(b18,1),(b27,1),(b28,1)],5),
    ([(b0,8),(b1,2),(b3,2),(b2,3),(b9,1),(b6,1),(b15,1),(b10,1),(b4,1),(b20,1),(b29,1),(b11,1),(b30,1)],5),
    ([(b0,23),(b1,4),(b3,4),(b2,2),(b6,1),(b12,1),(b15,1),(b4,1),(b18,1),(b31,1)],5),
    ([(b0,11),(b1,6),(b3,2),(b2,2),(b9,3),(b6,1),(b12,1),(b15,1),(b10,1),(b20,1),(b32,1),(b33,1)],5),
    ([(b0,15),(b1,9),(b3,2),(b2,2),(b9,2),(b6,1),(b15,2),(b4,1),(b17,1),(b28,1)],5),
    ([(b0,10),(b1,3),(b3,1),(b2,2),(b9,2),(b12,1),(b15,2),(b4,2),(b17,1),(b5,1),(b24,1),(b30,1)],5),
    ([(b0,16),(b1,7),(b3,1),(b2,1),(b15,2),(b10,1),(b4,1),(b8,1),(b11,1),(b5,1),(b31,1),(b34,1)],5),
    ([(b0,29),(b1,6),(b3,2),(b9,1),(b10,1),(b35,1),(b36,1),(b5,1),(b37,1)],5)]
    41 36790009800671232000 51 620187038393672916812169216 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass51 : Run 51 620187038393672916812169216 61 5717971141888917677221923205939200 :=
  sound [
    ([(b0,32),(b1,6),(b2,3),(b9,1),(b4,2),(b16,1),(b34,1),(b28,1)],5),
    ([(b0,12),(b1,2),(b3,2),(b2,1),(b15,1),(b10,1),(b36,1),(b11,1),(b34,1),(b30,1),(b28,1),(b39,1)],5),
    ([(b0,19),(b1,4),(b3,3),(b2,2),(b6,1),(b4,1),(b36,1),(b31,1),(b30,1),(b41,1),(b7,1)],5),
    ([(b0,27),(b1,7),(b3,2),(b2,3),(b9,3),(b6,1),(b12,1),(b15,1),(b10,1),(b4,1),(b35,1),(b31,1)],5),
    ([(b0,25),(b1,7),(b3,5),(b2,2),(b10,1),(b42,1),(b4,1),(b35,1),(b8,1),(b17,1),(b43,1),(b5,1)],5),
    ([(b0,26),(b1,8),(b3,2),(b2,2),(b9,1),(b15,2),(b4,2),(b35,1),(b44,1),(b7,1)],5),
    ([(b0,18),(b1,5),(b2,2),(b6,1),(b15,1),(b4,1),(b18,1),(b5,1),(b34,1),(b45,1),(b46,1),(b19,1)],5),
    ([(b0,24),(b1,3),(b3,1),(b2,2),(b9,1),(b6,1),(b15,2),(b20,1),(b36,1),(b47,1),(b22,1),(b26,1)],5),
    ([(b0,33),(b1,6),(b3,3),(b2,2),(b15,3),(b4,1),(b5,1),(b23,1),(b48,1),(b49,1)],5),
    ([(b0,22),(b1,3),(b3,3),(b2,1),(b6,1),(b12,1),(b15,1),(b8,1),(b50,1),(b51,1),(b28,1),(b52,1),(b37,1)],5)]
    51 620187038393672916812169216 61 5717971141888917677221923205939200 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass61 : Run 61 5717971141888917677221923205939200 71 87270515279767364704934542806006024376320 :=
  sound [
    ([(b0,36),(b1,7),(b3,2),(b2,2),(b9,2),(b6,2),(b21,1),(b34,1),(b30,1),(b54,1)],5),
    ([(b0,13),(b1,4),(b3,1),(b2,1),(b15,2),(b4,1),(b35,1),(b17,1),(b36,1),(b31,1),(b16,1),(b55,1),(b56,1),(b60,1)],5),
    ([(b0,24),(b1,8),(b2,6),(b9,3),(b15,1),(b10,1),(b4,1),(b8,1),(b5,2),(b62,1)],5),
    ([(b0,18),(b1,3),(b3,1),(b9,1),(b6,1),(b42,1),(b4,1),(b17,1),(b48,1),(b46,1),(b49,1),(b63,1),(b64,1),(b66,1)],6),
    ([(b0,24),(b1,5),(b3,3),(b2,2),(b12,1),(b4,1),(b8,1),(b50,1),(b68,1),(b69,1),(b47,1),(b70,1),(b26,1)],6),
    ([(b0,43),(b1,11),(b3,2),(b2,1),(b9,2),(b6,3),(b12,1),(b15,2),(b4,1),(b48,1),(b49,1)],6),
    ([(b0,16),(b1,4),(b3,3),(b2,4),(b6,1),(b12,2),(b15,1),(b10,1),(b4,1),(b8,1),(b50,1),(b18,1),(b11,1),(b5,1),(b71,1),(b45,1),(b72,1)],6),
    ([(b0,29),(b1,9),(b3,2),(b2,2),(b9,3),(b6,1),(b15,1),(b20,1),(b16,1),(b23,1),(b73,1),(b74,1),(b37,1)],6),
    ([(b0,35),(b1,5),(b3,3),(b2,3),(b9,4),(b15,3),(b4,2),(b17,2),(b16,1),(b34,1),(b76,1)],6),
    ([(b0,18),(b1,8),(b3,5),(b2,2),(b6,5),(b15,2),(b20,1),(b18,1),(b36,1),(b53,1),(b27,1),(b51,1),(b34,1),(b13,1)],6)]
    61 5717971141888917677221923205939200 71 87270515279767364704934542806006024376320 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass71 : Run 71 87270515279767364704934542806006024376320 81 2208579608081802748418763130632333284349126377472 :=
  sound [
    ([(b0,12),(b1,8),(b3,1),(b2,6),(b9,1),(b6,2),(b15,2),(b4,1),(b20,1),(b17,1),(b36,1),(b5,1),(b77,1),(b14,1),(b46,1),(b26,1)],6),
    ([(b0,42),(b1,7),(b3,1),(b2,1),(b6,1),(b15,1),(b42,1),(b4,1),(b17,1),(b78,1),(b5,1),(b47,1),(b46,1),(b63,1),(b7,1)],6),
    ([(b0,46),(b1,4),(b3,5),(b2,1),(b15,1),(b4,1),(b35,1),(b68,1),(b47,1),(b79,1),(b80,1),(b82,1)],6),
    ([(b0,27),(b1,12),(b3,3),(b2,2),(b9,3),(b6,1),(b15,1),(b4,1),(b17,1),(b34,1),(b83,1),(b84,1),(b86,1)],6),
    ([(b0,22),(b1,6),(b3,3),(b2,3),(b6,1),(b15,1),(b42,1),(b4,1),(b20,1),(b8,1),(b17,2),(b36,1),(b43,1),(b5,1),(b88,1),(b89,1)],6),
    ([(b0,32),(b1,8),(b3,4),(b2,2),(b9,1),(b6,2),(b15,2),(b10,1),(b21,1),(b11,1),(b53,1),(b28,1),(b54,1),(b90,1)],6),
    ([(b0,14),(b1,9),(b3,1),(b2,3),(b9,1),(b6,1),(b12,1),(b15,2),(b10,1),(b17,1),(b32,1),(b11,1),(b5,1),(b16,1),(b55,1),(b30,1),(b91,1),(b46,1),(b39,1)],6),
    ([(b0,37),(b1,13),(b3,4),(b2,3),(b9,3),(b15,1),(b4,2),(b17,1),(b92,1),(b5,1),(b31,1),(b16,1),(b47,1),(b41,1)],6),
    ([(b0,29),(b1,6),(b3,4),(b2,1),(b9,1),(b6,1),(b12,1),(b15,2),(b10,1),(b4,1),(b17,1),(b32,1),(b34,1),(b30,1),(b28,1),(b93,1),(b26,1)],6),
    ([(b0,45),(b1,9),(b2,2),(b9,2),(b4,2),(b32,1),(b36,1),(b5,1),(b31,1),(b16,1),(b34,1),(b30,1),(b28,1),(b52,1)],6)]
    71 87270515279767364704934542806006024376320 81 2208579608081802748418763130632333284349126377472 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass81 : Run 81 2208579608081802748418763130632333284349126377472 91 65598389261614386312310725493251236088658686511329312768 :=
  sound [
    ([(b0,25),(b1,8),(b2,2),(b9,3),(b15,3),(b10,1),(b21,1),(b17,1),(b36,1),(b31,1),(b34,2),(b30,1),(b54,1),(b94,1)],6),
    ([(b0,22),(b1,10),(b3,1),(b2,2),(b6,1),(b15,1),(b10,1),(b4,1),(b8,1),(b17,1),(b31,1),(b16,1),(b51,1),(b55,1),(b46,1),(b44,1),(b95,1),(b64,1),(b7,1)],6),
    ([(b0,40),(b1,6),(b3,2),(b2,2),(b9,2),(b6,1),(b15,2),(b10,2),(b4,1),(b21,1),(b69,1),(b47,1),(b45,1),(b96,1),(b97,1),(b54,1)],6),
    ([(b0,22),(b1,8),(b3,1),(b2,4),(b9,1),(b12,2),(b15,4),(b4,1),(b78,1),(b40,1),(b5,1),(b16,1),(b55,1),(b28,1),(b99,1),(b102,1)],6),
    ([(b0,30),(b1,9),(b3,1),(b2,1),(b9,1),(b6,1),(b15,1),(b21,1),(b16,1),(b24,1),(b73,1),(b30,1),(b104,1),(b46,1),(b105,1),(b74,1),(b106,1),(b54,1)],6),
    ([(b0,32),(b1,9),(b3,1),(b2,2),(b9,3),(b15,2),(b4,1),(b8,1),(b17,1),(b31,1),(b16,1),(b55,1),(b47,1),(b76,1),(b107,1),(b108,1)],6),
    ([(b0,55),(b1,9),(b3,1),(b2,1),(b9,4),(b6,1),(b15,3),(b10,2),(b4,1),(b20,1),(b17,2),(b11,1),(b92,1),(b5,1),(b39,1)],6),
    ([(b0,30),(b1,5),(b3,5),(b2,3),(b9,2),(b6,2),(b12,1),(b15,1),(b42,1),(b8,1),(b17,1),(b78,1),(b53,1),(b43,1),(b5,1),(b51,1),(b41,1),(b13,1),(b109,1)],6),
    ([(b0,31),(b1,11),(b3,5),(b2,7),(b9,1),(b6,2),(b12,1),(b15,2),(b4,2),(b17,1),(b14,1),(b110,1),(b111,1),(b108,1)],6),
    ([(b0,48),(b1,13),(b3,5),(b2,2),(b6,1),(b12,1),(b4,2),(b17,1),(b18,1),(b5,1),(b112,1),(b24,1),(b34,1),(b113,1),(b114,1),(b115,1)],6)]
    81 2208579608081802748418763130632333284349126377472 91 65598389261614386312310725493251236088658686511329312768 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass91 : Run 91 65598389261614386312310725493251236088658686511329312768 101 2972648508456959686477689735325484246606843303655482359755571200 :=
  sound [
    ([(b0,24),(b1,10),(b2,2),(b9,3),(b15,2),(b4,2),(b20,1),(b8,1),(b36,1),(b5,1),(b34,2),(b30,1),(b48,1),(b28,1),(b116,1)],6),
    ([(b0,20),(b1,6),(b2,3),(b9,2),(b15,2),(b10,1),(b4,1),(b8,1),(b17,1),(b5,1),(b31,1),(b34,1),(b30,1),(b48,1),(b49,1),(b97,1),(b95,1),(b122,1)],6),
    ([(b0,34),(b1,6),(b3,2),(b2,4),(b9,1),(b12,1),(b15,1),(b10,1),(b4,1),(b8,1),(b50,1),(b36,1),(b40,1),(b5,2),(b31,1),(b25,1),(b28,1),(b96,1),(b123,1),(b124,1)],6),
    ([(b0,28),(b1,14),(b3,2),(b2,2),(b9,3),(b6,2),(b12,1),(b10,2),(b4,2),(b32,1),(b5,1),(b125,1),(b30,1),(b126,1),(b28,1),(b74,1),(b64,1),(b128,1)],6),
    ([(b0,24),(b1,13),(b3,1),(b2,2),(b9,2),(b6,1),(b15,2),(b42,1),(b4,1),(b17,2),(b78,1),(b31,1),(b75,1),(b69,1),(b34,1),(b76,1),(b30,1),(b129,1),(b130,1),(b131,1),(b132,1)],6),
    ([(b0,33),(b1,11),(b3,4),(b2,2),(b9,1),(b6,3),(b12,1),(b15,3),(b10,2),(b4,1),(b36,1),(b53,1),(b5,1),(b31,1),(b30,1),(b48,1),(b45,1),(b28,1),(b49,1),(b133,1)],6),
    ([(b0,35),(b1,9),(b3,3),(b2,8),(b9,1),(b6,1),(b12,2),(b15,2),(b10,1),(b8,1),(b50,1),(b32,1),(b18,1),(b78,1),(b31,1),(b98,1),(b51,1),(b30,1),(b52,1),(b37,1)],6),
    ([(b0,46),(b1,16),(b3,2),(b2,3),(b9,4),(b6,3),(b15,2),(b10,1),(b20,3),(b35,1),(b17,1),(b18,1),(b27,1),(b5,1),(b31,1),(b73,1),(b34,1),(b134,1)],6),
    ([(b0,30),(b1,4),(b3,6),(b2,4),(b9,2),(b12,1),(b15,2),(b10,1),(b4,2),(b20,1),(b36,1),(b5,1),(b31,1),(b135,1),(b83,1),(b13,1),(b84,1),(b136,1),(b86,1)],6),
    ([(b0,30),(b1,14),(b3,1),(b2,4),(b9,2),(b6,1),(b15,2),(b10,1),(b20,1),(b17,1),(b5,1),(b14,1),(b34,1),(b138,1),(b74,1),(b139,1),(b88,1),(b108,1)],6)]
    91 65598389261614386312310725493251236088658686511329312768 101 2972648508456959686477689735325484246606843303655482359755571200 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass101 : Run 101 2972648508456959686477689735325484246606843303655482359755571200 111 254902344467407305224623050997491859878915540083720658347375858810880000 :=
  sound [
    ([(b0,59),(b1,11),(b3,2),(b2,2),(b9,2),(b6,1),(b15,3),(b10,1),(b4,1),(b36,1),(b11,1),(b5,1),(b24,1),(b76,1),(b74,1),(b131,1),(b108,1)],6),
    ([(b0,61),(b1,11),(b3,5),(b2,5),(b9,1),(b6,3),(b15,2),(b4,2),(b35,1),(b8,1),(b17,1),(b18,1),(b16,1),(b51,1),(b34,1),(b76,1),(b140,1),(b133,1)],6),
    ([(b0,26),(b1,10),(b3,2),(b2,6),(b9,1),(b6,3),(b12,1),(b15,2),(b4,2),(b20,1),(b8,1),(b18,1),(b36,1),(b5,1),(b98,1),(b34,1),(b141,1),(b142,1),(b108,1)],6),
    ([(b0,56),(b1,6),(b3,1),(b2,3),(b9,1),(b12,1),(b15,1),(b10,1),(b42,1),(b4,1),(b20,1),(b35,1),(b100,1),(b18,1),(b36,1),(b5,1),(b34,2),(b97,1),(b63,1),(b19,1),(b144,1)],6),
    ([(b0,38),(b1,14),(b3,6),(b2,5),(b9,1),(b15,1),(b20,1),(b40,1),(b68,1),(b28,1),(b95,1),(b22,1),(b145,1),(b147,1),(b26,1),(b149,1)],6),
    ([(b0,43),(b1,8),(b3,2),(b2,4),(b9,3),(b6,2),(b12,1),(b15,2),(b10,1),(b8,1),(b78,1),(b77,1),(b23,1),(b30,1),(b96,1),(b131,1),(b7,1),(b150,1),(b139,1),(b152,1)],6),
    ([(b0,38),(b1,7),(b3,6),(b2,1),(b9,2),(b6,1),(b12,1),(b15,1),(b10,1),(b4,1),(b50,1),(b17,2),(b78,1),(b11,1),(b5,1),(b31,1),(b153,1),(b24,1),(b71,1),(b45,1),(b46,1),(b156,1),(b72,1),(b133,1),(b74,1)],6),
    ([(b0,44),(b1,18),(b3,6),(b2,5),(b6,1),(b15,2),(b10,2),(b35,1),(b8,1),(b78,1),(b53,1),(b16,1),(b98,1),(b23,1),(b47,1),(b76,1),(b7,1),(b139,1),(b152,1)],6),
    ([(b0,40),(b1,5),(b3,5),(b2,6),(b9,1),(b6,1),(b15,4),(b4,1),(b35,1),(b8,1),(b50,1),(b18,1),(b78,1),(b5,1),(b16,1),(b153,1),(b24,1),(b157,1),(b158,1),(b139,1),(b159,1),(b160,1)],6),
    ([(b0,43),(b1,8),(b3,3),(b2,4),(b9,1),(b6,1),(b12,1),(b15,2),(b10,1),(b42,1),(b4,2),(b20,1),(b8,1),(b21,2),(b78,1),(b16,1),(b24,1),(b105,1),(b63,1),(b99,1),(b162,1),(b102,1)],6)]
    101 2972648508456959686477689735325484246606843303655482359755571200 111 254902344467407305224623050997491859878915540083720658347375858810880000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass111 : Run 111 254902344467407305224623050997491859878915540083720658347375858810880000 121 37256180055564894079060139338300238404353436034630214640956946561839352774656000 :=
  sound [
    ([(b0,31),(b1,16),(b3,4),(b2,2),(b9,1),(b6,2),(b15,3),(b10,1),(b20,1),(b8,1),(b17,1),(b11,1),(b5,1),(b24,1),(b68,1),(b34,1),(b71,1),(b104,1),(b45,1),(b46,1),(b163,1),(b72,1),(b74,1),(b106,1)],6),
    ([(b0,35),(b1,14),(b3,3),(b2,1),(b9,3),(b12,1),(b15,3),(b4,2),(b8,1),(b17,1),(b32,1),(b36,1),(b16,1),(b51,1),(b23,1),(b24,1),(b47,1),(b76,1),(b164,1),(b135,1),(b107,1),(b136,1),(b115,1)],6),
    ([(b0,47),(b1,19),(b3,5),(b2,3),(b9,4),(b6,6),(b15,4),(b4,1),(b20,2),(b8,1),(b17,1),(b18,1),(b92,1),(b27,1),(b51,1),(b34,2),(b138,1),(b131,1)],6),
    ([(b0,27),(b1,8),(b3,8),(b2,5),(b9,4),(b6,3),(b12,1),(b4,2),(b20,1),(b17,1),(b29,1),(b53,1),(b16,1),(b33,1),(b24,1),(b165,1),(b105,1),(b166,1),(b133,1),(b13,1),(b95,1),(b167,1)],6),
    ([(b0,27),(b1,10),(b3,3),(b2,4),(b9,2),(b6,1),(b12,2),(b15,5),(b42,1),(b4,2),(b8,3),(b43,1),(b5,1),(b98,1),(b14,1),(b55,1),(b34,1),(b25,1),(b46,1),(b168,1),(b96,1),(b13,1),(b170,1)],6),
    ([(b0,30),(b1,13),(b3,7),(b2,6),(b9,4),(b6,3),(b12,1),(b15,2),(b10,1),(b42,2),(b20,1),(b35,1),(b8,1),(b36,2),(b43,1),(b5,2),(b14,1),(b73,1),(b34,1),(b47,1),(b45,1),(b74,1),(b97,1)],6),
    ([(b0,29),(b1,15),(b3,4),(b2,3),(b9,2),(b6,2),(b12,1),(b15,5),(b42,1),(b29,1),(b36,1),(b40,1),(b5,1),(b171,1),(b65,1),(b76,1),(b30,1),(b28,1),(b13,1),(b63,1),(b64,1),(b108,1)],6),
    ([(b0,71),(b1,17),(b3,6),(b2,6),(b9,2),(b6,1),(b12,2),(b15,1),(b10,1),(b4,1),(b35,1),(b17,1),(b32,1),(b5,1),(b31,1),(b16,1),(b77,1),(b14,1),(b172,1),(b68,1),(b69,1),(b34,1),(b30,1)],6),
    ([(b0,44),(b1,11),(b3,3),(b2,5),(b9,1),(b6,2),(b12,2),(b15,4),(b10,1),(b42,1),(b4,1),(b20,2),(b18,1),(b78,1),(b36,1),(b53,1),(b27,1),(b31,1),(b33,1),(b73,1),(b173,1),(b46,1),(b63,1),(b139,1),(b175,1)],6),
    ([(b0,38),(b1,11),(b3,4),(b2,9),(b9,4),(b6,2),(b15,2),(b10,1),(b4,2),(b20,1),(b8,1),(b17,1),(b29,1),(b18,2),(b16,2),(b24,1),(b68,1),(b73,1),(b47,1),(b157,1),(b105,1),(b177,1),(b159,1)],6)]
    111 254902344467407305224623050997491859878915540083720658347375858810880000 121 37256180055564894079060139338300238404353436034630214640956946561839352774656000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass121 : Run 121 37256180055564894079060139338300238404353436034630214640956946561839352774656000 131 6137664224618750950230942129450288672281180052735859592999882860410500266769724211200000 :=
  sound [
    ([(b0,38),(b1,9),(b3,3),(b2,4),(b9,5),(b6,1),(b12,1),(b15,3),(b4,2),(b8,1),(b21,1),(b17,1),(b32,1),(b18,1),(b78,2),(b5,1),(b58,1),(b178,1),(b34,1),(b28,1),(b49,1),(b74,1),(b13,1),(b7,1),(b152,1)],6),
    ([(b0,56),(b1,15),(b3,2),(b2,5),(b9,3),(b6,1),(b12,1),(b15,1),(b42,1),(b4,1),(b20,2),(b8,1),(b50,2),(b17,1),(b78,1),(b36,1),(b14,1),(b51,1),(b153,1),(b34,1),(b76,1),(b30,1),(b74,1),(b7,1),(b152,1)],6),
    ([(b0,55),(b1,12),(b3,7),(b2,6),(b9,1),(b6,2),(b12,1),(b15,1),(b10,1),(b4,2),(b35,1),(b8,1),(b50,1),(b17,1),(b29,1),(b36,1),(b31,1),(b172,1),(b153,1),(b179,1),(b76,1),(b145,1),(b26,1),(b149,1)],6),
    ([(b0,50),(b1,16),(b3,4),(b2,5),(b9,1),(b6,3),(b12,3),(b10,2),(b42,2),(b4,1),(b35,1),(b8,1),(b17,1),(b53,1),(b43,1),(b5,1),(b171,1),(b34,1),(b63,1),(b150,1),(b89,1),(b109,1)],6),
    ([(b0,34),(b1,8),(b3,3),(b2,6),(b9,2),(b6,1),(b12,1),(b15,2),(b42,1),(b4,1),(b8,1),(b29,1),(b32,1),(b78,1),(b36,1),(b92,1),(b77,1),(b68,1),(b110,1),(b156,1),(b135,1),(b180,1),(b111,1),(b181,1),(b136,1),(b37,1),(b90,1)],6),
    ([(b0,69),(b1,18),(b3,4),(b2,3),(b9,2),(b6,4),(b12,2),(b15,2),(b42,1),(b4,1),(b29,1),(b32,1),(b78,1),(b5,2),(b103,1),(b112,1),(b91,1),(b138,1),(b46,1),(b113,1),(b63,1),(b128,1)],6),
    ([(b0,34),(b1,14),(b3,6),(b2,2),(b9,4),(b12,1),(b15,2),(b4,1),(b8,1),(b32,2),(b92,1),(b5,2),(b68,1),(b182,1),(b73,1),(b47,1),(b158,1),(b64,1),(b132,1),(b183,1),(b185,1),(b128,1),(b160,1)],6),
    ([(b0,28),(b1,14),(b3,5),(b2,1),(b9,5),(b6,2),(b12,1),(b15,2),(b4,1),(b8,1),(b21,2),(b32,1),(b5,2),(b57,1),(b178,1),(b69,1),(b45,1),(b13,1),(b131,1),(b186,1),(b64,1),(b132,1),(b139,1),(b162,1),(b128,1)],7),
    ([(b0,42),(b1,20),(b3,3),(b2,3),(b9,3),(b6,1),(b12,1),(b15,3),(b4,1),(b20,2),(b17,2),(b5,1),(b14,1),(b75,1),(b24,1),(b69,1),(b45,1),(b129,1),(b163,1),(b130,1),(b133,1),(b187,1),(b131,1),(b64,1),(b132,1)],7),
    ([(b0,48),(b1,14),(b3,7),(b2,3),(b9,1),(b6,4),(b12,1),(b15,2),(b10,1),(b8,1),(b17,1),(b29,1),(b53,1),(b98,1),(b51,1),(b69,1),(b79,1),(b164,1),(b45,1),(b28,1),(b188,1),(b133,1),(b80,1),(b189,1),(b82,1)],7)]
    121 37256180055564894079060139338300238404353436034630214640956946561839352774656000 131 6137664224618750950230942129450288672281180052735859592999882860410500266769724211200000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass131 : Run 131 6137664224618750950230942129450288672281180052735859592999882860410500266769724211200000 141 658187236072319947224214497597645925070786165570225246640702585215691417980572013824359530496000 :=
  sound [
    ([(b0,54),(b1,16),(b3,5),(b2,4),(b9,3),(b6,4),(b12,2),(b15,2),(b4,1),(b35,1),(b17,1),(b5,2),(b98,1),(b171,1),(b34,1),(b30,1),(b131,1),(b183,1),(b190,1),(b116,1)],7),
    ([(b0,22),(b1,12),(b3,1),(b2,2),(b9,1),(b10,1),(b4,3),(b35,1),(b17,1),(b36,1),(b11,1),(b5,1),(b31,1),(b77,1),(b178,1),(b73,1),(b179,1),(b191,1),(b135,1),(b133,1),(b74,1),(b192,1),(b64,1),(b183,1),(b136,1),(b193,1),(b122,1)],7),
    ([(b0,55),(b1,22),(b3,3),(b2,7),(b9,1),(b6,2),(b15,2),(b10,1),(b4,1),(b20,1),(b35,1),(b21,1),(b78,1),(b98,1),(b178,1),(b69,1),(b76,1),(b138,1),(b123,1),(b194,1),(b54,1),(b89,1),(b124,1)],7),
    ([(b0,52),(b1,15),(b3,6),(b2,2),(b9,1),(b6,2),(b12,2),(b15,1),(b10,1),(b42,1),(b35,1),(b8,1),(b21,1),(b17,1),(b43,1),(b5,2),(b16,1),(b55,1),(b125,1),(b126,1),(b114,1),(b195,1),(b90,1),(b109,1),(b196,1)],7),
    ([(b0,35),(b1,14),(b3,4),(b2,3),(b9,2),(b12,2),(b15,5),(b42,1),(b4,1),(b35,1),(b17,1),(b172,1),(b73,1),(b48,1),(b91,1),(b110,1),(b197,1),(b64,1),(b111,1),(b198,1),(b139,1),(b199,1),(b202,1),(b203,1)],7),
    ([(b0,35),(b1,12),(b3,7),(b2,9),(b9,7),(b6,2),(b15,3),(b4,1),(b20,1),(b35,1),(b8,1),(b32,1),(b18,1),(b53,1),(b92,1),(b27,1),(b5,1),(b112,1),(b24,1),(b68,1),(b69,1),(b204,1),(b73,1),(b113,1),(b205,1),(b206,1),(b207,1),(b131,1)],7),
    ([(b0,58),(b1,12),(b3,3),(b2,5),(b9,7),(b6,4),(b12,1),(b15,3),(b20,3),(b8,2),(b17,2),(b18,1),(b27,1),(b103,2),(b51,1),(b178,1),(b171,1),(b208,1),(b133,1),(b74,1),(b209,1),(b89,1)],7),
    ([(b0,30),(b1,10),(b3,3),(b2,3),(b9,1),(b6,4),(b15,2),(b20,1),(b8,1),(b17,1),(b53,1),(b31,1),(b77,1),(b98,1),(b51,1),(b127,1),(b76,1),(b210,1),(b211,1),(b157,1),(b209,1),(b183,1),(b212,1),(b90,1),(b89,1),(b215,1)],7),
    ([(b0,39),(b1,15),(b3,6),(b2,4),(b9,2),(b6,3),(b12,1),(b15,2),(b10,3),(b4,1),(b35,1),(b78,2),(b5,1),(b67,1),(b98,1),(b178,1),(b211,1),(b91,1),(b97,1),(b183,1),(b216,1),(b219,1),(b90,1),(b108,1)],7),
    ([(b0,75),(b1,18),(b3,5),(b2,6),(b9,2),(b12,4),(b15,2),(b4,1),(b35,3),(b8,1),(b50,1),(b92,1),(b40,1),(b5,1),(b67,1),(b178,1),(b172,1),(b91,1),(b74,1),(b220,1),(b139,1),(b221,1),(b222,1)],7)]
    131 6137664224618750950230942129450288672281180052735859592999882860410500266769724211200000 141 658187236072319947224214497597645925070786165570225246640702585215691417980572013824359530496000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass141 : Run 141 658187236072319947224214497597645925070786165570225246640702585215691417980572013824359530496000 151 98271027036147956783511203607552375008875942988059629308135203138702622954877970102853625029905612800000 :=
  sound [
    ([(b0,40),(b1,15),(b3,3),(b2,4),(b9,2),(b6,2),(b15,3),(b42,3),(b4,1),(b53,1),(b92,1),(b5,1),(b112,1),(b153,1),(b24,1),(b223,1),(b76,1),(b158,1),(b63,1),(b224,1),(b225,1),(b93,1),(b160,1),(b26,1),(b226,1)],7),
    ([(b0,62),(b1,9),(b3,5),(b2,4),(b6,3),(b12,2),(b15,2),(b10,1),(b35,1),(b8,1),(b21,1),(b17,1),(b51,1),(b172,1),(b153,1),(b68,1),(b213,1),(b227,1),(b74,1),(b99,1),(b162,1),(b52,1),(b228,1),(b19,1),(b102,1)],7),
    ([(b0,36),(b1,12),(b3,3),(b2,7),(b9,6),(b6,1),(b12,1),(b15,1),(b10,1),(b42,1),(b4,2),(b17,1),(b18,1),(b53,1),(b5,2),(b229,1),(b24,1),(b73,1),(b34,1),(b25,1),(b76,1),(b104,1),(b163,1),(b74,1),(b230,1),(b22,1),(b106,1),(b231,1),(b233,1)],7),
    ([(b0,37),(b1,15),(b3,5),(b2,4),(b9,1),(b6,4),(b10,1),(b42,1),(b4,2),(b20,1),(b8,4),(b50,1),(b36,1),(b11,1),(b23,1),(b56,1),(b34,1),(b76,1),(b234,1),(b235,1),(b164,1),(b114,1),(b64,1),(b107,1),(b236,1),(b89,1),(b60,1)],7),
    ([(b0,47),(b1,17),(b3,7),(b2,6),(b9,1),(b6,1),(b12,1),(b15,2),(b42,1),(b4,1),(b20,1),(b35,1),(b17,1),(b36,1),(b92,2),(b172,1),(b69,1),(b34,1),(b48,1),(b74,1),(b183,1),(b93,1),(b90,1),(b26,1),(b62,1),(b237,1)],7),
    ([(b0,56),(b1,17),(b3,2),(b2,6),(b6,3),(b12,3),(b15,3),(b42,1),(b4,1),(b20,1),(b8,1),(b36,1),(b53,2),(b5,1),(b178,1),(b33,1),(b24,1),(b171,1),(b76,1),(b91,1),(b165,1),(b46,1),(b238,1),(b63,1),(b52,1),(b66,1),(b241,1)],7),
    ([(b0,53),(b1,14),(b3,4),(b2,4),(b9,4),(b6,2),(b12,1),(b15,3),(b42,2),(b4,1),(b20,1),(b8,1),(b21,1),(b92,1),(b27,1),(b77,1),(b51,1),(b56,1),(b68,1),(b34,1),(b25,1),(b47,1),(b46,1),(b242,1),(b63,1),(b70,1),(b145,1),(b26,1),(b149,1)],7),
    ([(b0,64),(b1,14),(b3,6),(b2,6),(b9,6),(b6,8),(b12,1),(b15,3),(b17,1),(b29,1),(b32,1),(b18,1),(b78,1),(b36,1),(b51,1),(b68,1),(b243,1),(b47,1),(b74,1),(b13,1),(b131,1),(b150,1),(b244,1),(b19,1)],7),
    ([(b0,31),(b1,12),(b3,4),(b2,2),(b9,4),(b6,2),(b12,1),(b15,1),(b42,1),(b4,2),(b20,1),(b8,1),(b50,1),(b17,1),(b14,1),(b51,1),(b76,1),(b156,1),(b133,1),(b131,1),(b63,1),(b7,1),(b22,1),(b139,1),(b246,1),(b236,1),(b248,1),(b251,1)],7),
    ([(b0,47),(b1,22),(b3,9),(b2,2),(b9,3),(b6,2),(b12,1),(b15,4),(b10,1),(b4,1),(b17,1),(b32,1),(b78,1),(b92,1),(b98,1),(b23,1),(b24,2),(b68,1),(b34,1),(b133,1),(b13,1),(b115,1),(b252,1),(b89,1),(b258,1)],7)]
    141 658187236072319947224214497597645925070786165570225246640702585215691417980572013824359530496000 151 98271027036147956783511203607552375008875942988059629308135203138702622954877970102853625029905612800000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass151 : Run 151 98271027036147956783511203607552375008875942988059629308135203138702622954877970102853625029905612800000 161 15036079857783007973020047939730963035137587095831605556439235602426777547720065850622608854364279707291720089600 :=
  sound [
    ([(b0,42),(b1,17),(b3,5),(b2,2),(b9,3),(b6,2),(b12,1),(b15,2),(b4,1),(b35,1),(b21,1),(b17,3),(b32,1),(b36,1),(b53,1),(b16,1),(b98,1),(b14,1),(b33,1),(b24,1),(b34,1),(b259,1),(b235,1),(b165,1),(b105,1),(b260,1),(b90,1),(b196,1),(b263,1)],7),
    ([(b0,55),(b1,22),(b3,3),(b2,7),(b9,2),(b6,1),(b12,2),(b15,5),(b42,1),(b4,2),(b20,1),(b35,1),(b8,1),(b100,1),(b17,2),(b36,1),(b5,1),(b264,1),(b25,1),(b79,1),(b91,1),(b46,1),(b265,1),(b80,1),(b266,1),(b82,1),(b202,1)],7),
    ([(b0,46),(b1,20),(b3,8),(b2,9),(b9,2),(b6,6),(b12,1),(b15,3),(b42,1),(b8,1),(b21,1),(b17,1),(b53,1),(b92,1),(b43,1),(b5,3),(b73,1),(b34,2),(b47,1),(b114,1),(b267,1),(b207,1),(b109,1),(b196,1)],7),
    ([(b0,38),(b1,7),(b3,5),(b2,6),(b9,3),(b6,4),(b15,4),(b4,2),(b53,1),(b103,1),(b51,1),(b178,1),(b48,1),(b168,1),(b28,1),(b110,1),(b268,1),(b83,1),(b74,1),(b84,1),(b95,1),(b111,1),(b189,1),(b202,1),(b167,1),(b86,1)],7),
    ([(b0,37),(b1,12),(b3,6),(b2,9),(b9,1),(b6,1),(b42,1),(b4,1),(b20,1),(b35,1),(b8,1),(b17,2),(b78,1),(b36,1),(b16,1),(b112,1),(b174,1),(b34,1),(b76,1),(b30,1),(b105,1),(b113,1),(b96,1),(b207,1),(b63,1),(b7,1),(b183,1),(b190,1),(b152,1),(b88,1),(b170,1)],7),
    ([(b0,64),(b1,25),(b3,5),(b2,4),(b9,6),(b6,3),(b12,1),(b15,4),(b10,1),(b42,1),(b50,1),(b36,1),(b11,1),(b53,1),(b31,1),(b103,1),(b178,2),(b153,1),(b68,1),(b179,1),(b45,1),(b74,1),(b139,1),(b93,1),(b26,1),(b89,1)],7),
    ([(b0,50),(b1,17),(b3,6),(b2,7),(b9,1),(b6,2),(b12,1),(b15,2),(b10,2),(b4,3),(b35,1),(b8,1),(b16,1),(b24,1),(b76,1),(b105,1),(b74,1),(b7,1),(b52,1),(b236,1),(b90,2),(b89,1),(b251,1)],7),
    ([(b0,54),(b1,13),(b3,3),(b2,4),(b9,3),(b6,3),(b15,4),(b20,2),(b8,1),(b17,1),(b78,1),(b92,2),(b5,1),(b34,1),(b76,1),(b46,1),(b114,1),(b269,1),(b180,1),(b181,1),(b139,1),(b37,1),(b90,1),(b270,1),(b258,1)],7),
    ([(b0,61),(b1,6),(b3,4),(b2,2),(b9,1),(b6,2),(b12,2),(b15,3),(b10,1),(b4,2),(b8,1),(b17,1),(b29,2),(b36,1),(b11,1),(b103,1),(b16,1),(b24,1),(b47,1),(b30,1),(b48,1),(b91,1),(b271,1),(b191,1),(b105,1),(b28,1),(b74,1),(b192,1),(b238,1),(b272,1),(b193,1),(b263,1)],7),
    ([(b0,45),(b1,18),(b3,5),(b2,9),(b9,2),(b6,1),(b15,6),(b42,1),(b4,2),(b8,2),(b21,1),(b17,1),(b32,1),(b92,1),(b31,1),(b51,1),(b73,1),(b264,1),(b34,1),(b76,1),(b30,1),(b273,1),(b28,1),(b194,1),(b266,1),(b142,1),(b108,1)],7)]
    151 98271027036147956783511203607552375008875942988059629308135203138702622954877970102853625029905612800000 161 15036079857783007973020047939730963035137587095831605556439235602426777547720065850622608854364279707291720089600 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass161 : Run 161 15036079857783007973020047939730963035137587095831605556439235602426777547720065850622608854364279707291720089600 171 3309857957726206075973538800584204456042922048597717996573686822429677681024662728815564165126686908963714167629414400000 :=
  sound [
    ([(b0,67),(b1,13),(b3,2),(b2,7),(b9,3),(b6,4),(b15,1),(b10,1),(b4,2),(b21,1),(b100,1),(b36,1),(b5,1),(b31,1),(b178,1),(b34,1),(b30,1),(b157,1),(b274,1),(b158,1),(b267,1),(b74,1),(b195,1),(b275,1),(b54,1),(b160,1),(b94,1),(b144,1)],7),
    ([(b0,55),(b1,16),(b3,7),(b2,2),(b6,2),(b12,1),(b10,1),(b4,1),(b8,1),(b21,1),(b17,1),(b78,1),(b36,1),(b53,1),(b31,2),(b16,1),(b55,1),(b34,1),(b76,1),(b30,1),(b276,1),(b28,1),(b114,1),(b197,1),(b64,1),(b278,1),(b279,1),(b183,1),(b162,1),(b147,1),(b52,1),(b37,1)],7),
    ([(b0,73),(b1,24),(b3,4),(b2,4),(b9,4),(b6,2),(b12,1),(b15,2),(b10,1),(b42,1),(b4,1),(b20,1),(b35,2),(b8,1),(b50,1),(b17,1),(b18,1),(b36,1),(b43,1),(b5,1),(b31,1),(b77,1),(b178,1),(b69,1),(b171,1),(b34,1),(b30,1),(b48,1),(b163,1),(b135,1),(b280,1),(b136,1),(b109,1)],7),
    ([(b0,57),(b1,17),(b3,3),(b2,3),(b9,4),(b6,1),(b12,1),(b15,2),(b10,1),(b4,1),(b20,1),(b8,1),(b21,1),(b17,1),(b32,1),(b78,1),(b36,1),(b5,1),(b31,1),(b77,1),(b56,1),(b164,1),(b138,1),(b110,1),(b281,1),(b282,1),(b74,1),(b13,1),(b111,1),(b283,1),(b286,1),(b288,1),(b60,1)],7),
    ([(b0,75),(b1,20),(b3,5),(b2,9),(b9,1),(b6,2),(b15,3),(b10,1),(b42,1),(b4,1),(b20,1),(b100,1),(b78,1),(b5,2),(b14,1),(b112,1),(b75,1),(b182,1),(b289,1),(b79,1),(b76,1),(b46,1),(b113,1),(b129,1),(b130,1),(b13,1),(b62,1),(b291,1),(b144,1)],7),
    ([(b0,53),(b1,26),(b3,8),(b2,2),(b9,5),(b6,3),(b12,3),(b15,3),(b10,1),(b4,1),(b21,1),(b100,1),(b17,1),(b14,1),(b51,1),(b178,1),(b153,1),(b47,1),(b223,1),(b28,1),(b74,1),(b64,1),(b147,1),(b66,1),(b93,1),(b189,1),(b26,1),(b226,1)],7),
    ([(b0,70),(b1,17),(b3,9),(b2,4),(b6,2),(b12,1),(b15,5),(b10,2),(b42,1),(b4,2),(b20,1),(b18,1),(b27,1),(b77,1),(b51,1),(b153,1),(b69,1),(b173,1),(b76,1),(b30,1),(b46,1),(b168,1),(b70,1),(b292,1),(b190,1),(b52,1),(b244,1),(b19,2)],7),
    ([(b0,32),(b1,16),(b3,8),(b2,7),(b9,3),(b6,4),(b12,1),(b15,2),(b10,1),(b4,2),(b20,2),(b17,1),(b32,1),(b78,2),(b36,1),(b5,1),(b31,1),(b34,2),(b47,1),(b179,1),(b235,1),(b46,1),(b293,1),(b74,1),(b294,1),(b246,1),(b295,1),(b297,1),(b300,1),(b302,1)],7),
    ([(b0,47),(b1,20),(b3,6),(b2,8),(b9,1),(b12,1),(b15,3),(b10,4),(b42,1),(b4,2),(b35,1),(b8,1),(b17,1),(b29,1),(b78,1),(b11,1),(b43,1),(b5,1),(b31,1),(b303,1),(b34,1),(b47,1),(b76,1),(b304,1),(b138,1),(b168,1),(b114,1),(b306,1),(b135,1),(b95,1),(b307,1),(b183,1),(b136,1),(b39,1)],7),
    ([(b0,58),(b1,29),(b3,11),(b2,3),(b9,1),(b6,4),(b12,2),(b15,3),(b10,1),(b4,1),(b20,1),(b21,1),(b32,1),(b36,2),(b53,1),(b40,1),(b5,1),(b51,1),(b178,1),(b33,1),(b24,1),(b34,1),(b48,1),(b165,1),(b138,1),(b134,1),(b28,1),(b41,1),(b96,1),(b139,1),(b308,1),(b189,1)],7)]
    161 15036079857783007973020047939730963035137587095831605556439235602426777547720065850622608854364279707291720089600 171 3309857957726206075973538800584204456042922048597717996573686822429677681024662728815564165126686908963714167629414400000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass171 : Run 171 3309857957726206075973538800584204456042922048597717996573686822429677681024662728815564165126686908963714167629414400000 181 1006064280706481364667572490824925259861910624334511086841962438319903231033623045959408050478490359358923803729143529472000000000 :=
  sound [
    ([(b0,66),(b1,16),(b3,5),(b2,9),(b9,5),(b6,3),(b12,2),(b15,5),(b4,2),(b8,2),(b17,1),(b36,1),(b51,1),(b24,1),(b69,1),(b73,1),(b25,1),(b65,1),(b30,1),(b48,1),(b131,1),(b310,1),(b183,1),(b190,1),(b212,1),(b215,1)],7),
    ([(b0,39),(b1,20),(b3,5),(b2,11),(b9,3),(b6,3),(b12,2),(b15,1),(b10,2),(b4,2),(b20,1),(b8,2),(b5,1),(b31,1),(b98,1),(b178,2),(b73,1),(b34,1),(b179,1),(b157,1),(b135,1),(b133,1),(b74,1),(b136,1),(b216,1),(b219,1),(b312,1),(b316,1)],7),
    ([(b0,47),(b1,14),(b3,7),(b2,7),(b9,2),(b6,6),(b12,2),(b15,2),(b10,1),(b4,3),(b35,3),(b8,1),(b17,1),(b78,2),(b36,1),(b98,1),(b51,1),(b73,1),(b34,1),(b76,1),(b157,1),(b138,1),(b28,1),(b220,1),(b221,1),(b222,1),(b318,1),(b189,1),(b321,1),(b323,1)],7),
    ([(b0,53),(b1,12),(b3,7),(b2,10),(b9,4),(b6,7),(b12,1),(b15,2),(b10,1),(b42,2),(b4,2),(b20,1),(b35,1),(b8,1),(b78,1),(b36,1),(b53,1),(b5,1),(b324,1),(b112,1),(b33,1),(b24,1),(b73,1),(b171,1),(b30,1),(b165,1),(b260,1),(b114,1),(b163,1),(b131,1),(b325,1),(b224,1),(b190,1),(b167,1)],7),
    ([(b0,53),(b1,17),(b3,6),(b2,8),(b9,5),(b6,2),(b12,2),(b15,3),(b8,1),(b29,1),(b18,1),(b5,1),(b31,1),(b77,1),(b24,1),(b171,1),(b34,1),(b25,1),(b179,1),(b48,1),(b164,1),(b326,1),(b227,1),(b133,1),(b13,1),(b327,1),(b244,1),(b19,1),(b329,1),(b89,1),(b170,1)],7),
    ([(b0,47),(b1,15),(b3,3),(b2,5),(b9,3),(b6,3),(b12,1),(b15,6),(b10,1),(b42,2),(b20,5),(b35,1),(b8,2),(b17,1),(b29,1),(b18,2),(b78,1),(b36,1),(b77,1),(b98,1),(b14,1),(b51,1),(b172,1),(b182,1),(b73,1),(b45,1),(b46,1),(b134,1),(b22,1),(b139,1),(b246,1),(b244,1),(b19,1),(b90,1)],7),
    ([(b0,56),(b1,20),(b3,6),(b2,8),(b9,2),(b6,4),(b12,5),(b15,6),(b10,1),(b4,2),(b35,2),(b8,2),(b21,1),(b17,1),(b29,2),(b78,2),(b53,2),(b172,1),(b23,1),(b33,1),(b24,2),(b47,1),(b91,1),(b157,1),(b165,1),(b274,1),(b49,1),(b22,1),(b246,1),(b275,1)],7),
    ([(b0,28),(b1,19),(b3,4),(b2,7),(b9,2),(b6,3),(b12,1),(b15,3),(b10,1),(b4,2),(b20,1),(b8,1),(b50,1),(b17,1),(b78,2),(b53,1),(b92,1),(b23,1),(b73,1),(b34,1),(b25,1),(b157,1),(b274,1),(b134,1),(b260,1),(b28,1),(b281,1),(b242,1),(b278,1),(b139,1),(b183,1),(b145,1),(b275,1),(b189,1),(b26,1),(b149,1)],7),
    ([(b0,85),(b1,18),(b3,10),(b2,11),(b9,5),(b6,5),(b12,3),(b15,4),(b4,1),(b35,1),(b8,1),(b17,1),(b32,1),(b78,1),(b36,1),(b51,1),(b178,1),(b75,1),(b24,1),(b243,1),(b34,1),(b79,1),(b30,1),(b129,1),(b166,1),(b114,1),(b130,1),(b278,1),(b150,1),(b190,1)],7),
    ([(b0,59),(b1,25),(b3,7),(b2,5),(b9,2),(b6,3),(b15,3),(b10,1),(b42,1),(b4,1),(b20,1),(b35,1),(b8,2),(b50,1),(b17,1),(b36,1),(b31,1),(b16,1),(b77,1),(b51,1),(b55,1),(b179,1),(b79,1),(b48,1),(b105,1),(b158,1),(b156,1),(b80,1),(b160,1),(b82,1),(b330,1),(b331,1)],7)]
    171 3309857957726206075973538800584204456042922048597717996573686822429677681024662728815564165126686908963714167629414400000 181 1006064280706481364667572490824925259861910624334511086841962438319903231033623045959408050478490359358923803729143529472000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass181 : Run 181 1006064280706481364667572490824925259861910624334511086841962438319903231033623045959408050478490359358923803729143529472000000000 191 247717507380570924640244038686476779770926767611329343361304022697731825065015325908694454258177659322023520024279643439759360000000000000 :=
  sound [
    ([(b0,60),(b1,28),(b3,9),(b2,7),(b9,2),(b6,4),(b12,2),(b15,5),(b10,1),(b4,2),(b35,2),(b8,2),(b21,1),(b17,2),(b78,1),(b36,1),(b16,1),(b57,1),(b51,1),(b171,1),(b34,2),(b157,1),(b140,1),(b333,1),(b162,1),(b90,1),(b89,1),(b335,1)],7),
    ([(b0,38),(b1,12),(b3,5),(b2,8),(b9,1),(b6,2),(b12,1),(b15,3),(b10,1),(b100,1),(b32,1),(b78,1),(b53,1),(b5,1),(b77,1),(b73,1),(b34,1),(b235,1),(b91,1),(b157,1),(b141,1),(b305,1),(b114,1),(b163,1),(b306,1),(b281,1),(b95,1),(b336,1),(b183,1),(b338,1),(b90,1),(b340,1),(b341,1)],7),
    ([(b0,114),(b1,22),(b3,3),(b2,5),(b9,1),(b12,2),(b15,3),(b42,1),(b4,1),(b20,1),(b100,1),(b17,1),(b78,3),(b36,1),(b92,1),(b5,2),(b51,1),(b178,1),(b34,1),(b79,1),(b48,1),(b164,1),(b91,1),(b342,1),(b134,1),(b343,1),(b96,1),(b7,1),(b345,1),(b152,1),(b89,1)],7),
    ([(b0,76),(b1,12),(b3,6),(b2,5),(b9,1),(b6,3),(b12,1),(b15,4),(b4,2),(b8,2),(b21,3),(b50,1),(b36,1),(b92,1),(b40,1),(b51,1),(b153,1),(b73,1),(b346,1),(b64,1),(b347,1),(b348,1),(b54,1),(b90,1),(b350,1),(b196,1),(b354,1)],7),
    ([(b0,38),(b1,19),(b3,5),(b2,7),(b9,1),(b6,3),(b12,3),(b15,2),(b10,3),(b8,1),(b11,2),(b5,1),(b16,2),(b51,1),(b55,1),(b56,1),(b69,1),(b34,1),(b91,1),(b157,1),(b105,1),(b355,1),(b139,1),(b356,1),(b89,1),(b202,1),(b358,1),(b362,1)],7),
    ([(b0,65),(b1,14),(b3,9),(b2,6),(b9,5),(b6,3),(b12,2),(b15,3),(b42,2),(b4,1),(b50,1),(b17,1),(b78,2),(b36,1),(b92,1),(b5,1),(b112,1),(b24,1),(b125,1),(b146,1),(b28,1),(b166,1),(b114,1),(b207,1),(b363,1),(b364,1),(b7,1),(b152,1),(b90,1),(b366,1),(b368,1)],7),
    ([(b0,58),(b1,15),(b3,4),(b2,7),(b9,3),(b6,4),(b12,2),(b15,3),(b10,1),(b42,2),(b4,2),(b20,1),(b8,2),(b50,1),(b29,2),(b32,1),(b11,1),(b5,1),(b103,1),(b51,1),(b55,1),(b153,1),(b73,1),(b235,1),(b30,1),(b48,1),(b91,1),(b45,1),(b369,1),(b370,1),(b143,1),(b131,1),(b63,1),(b371,1),(b374,1),(b39,1),(b375,1)],7),
    ([(b0,61),(b1,23),(b3,11),(b2,7),(b9,3),(b6,2),(b12,2),(b15,2),(b10,1),(b42,1),(b4,1),(b20,1),(b35,1),(b8,1),(b17,1),(b29,1),(b32,1),(b92,1),(b27,1),(b31,1),(b57,1),(b51,1),(b172,1),(b68,1),(b73,1),(b34,1),(b157,1),(b114,1),(b376,1),(b41,1),(b133,1),(b377,1),(b378,1),(b183,1),(b212,1),(b215,1)],7),
    ([(b0,65),(b1,25),(b3,7),(b2,10),(b9,4),(b6,4),(b12,2),(b15,1),(b10,2),(b4,2),(b35,1),(b17,2),(b18,1),(b78,1),(b36,1),(b53,1),(b5,1),(b324,1),(b98,2),(b14,1),(b178,1),(b73,1),(b48,2),(b114,1),(b72,1),(b379,1),(b216,1),(b219,1),(b142,1),(b108,1)],7),
    ([(b0,72),(b1,15),(b3,6),(b2,11),(b9,1),(b6,3),(b15,1),(b10,1),(b20,1),(b100,1),(b29,2),(b78,1),(b11,1),(b53,1),(b16,1),(b73,1),(b171,1),(b34,1),(b380,1),(b48,1),(b45,1),(b326,1),(b13,1),(b220,1),(b382,1),(b371,1),(b221,1),(b183,1),(b329,1),(b90,1),(b39,1),(b89,1),(b144,1)],7)]
    181 1006064280706481364667572490824925259861910624334511086841962438319903231033623045959408050478490359358923803729143529472000000000 191 247717507380570924640244038686476779770926767611329343361304022697731825065015325908694454258177659322023520024279643439759360000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass191 : Run 191 247717507380570924640244038686476779770926767611329343361304022697731825065015325908694454258177659322023520024279643439759360000000000000 201 84144861881242513659868354527717591897437354746094463264773592198477766667281674259983931514660566173637587095549125950383913860764145182310400000 :=
  sound [
    ([(b0,59),(b1,16),(b3,13),(b2,10),(b9,1),(b6,2),(b12,3),(b15,6),(b42,1),(b4,1),(b35,1),(b8,2),(b29,1),(b18,1),(b36,1),(b77,1),(b14,1),(b51,1),(b178,1),(b172,1),(b112,1),(b182,1),(b127,1),(b91,1),(b41,1),(b383,1),(b377,1),(b139,1),(b147,1),(b90,1),(b385,1),(b387,1)],7),
    ([(b0,49),(b1,23),(b3,9),(b2,7),(b9,2),(b6,2),(b12,3),(b15,3),(b10,1),(b42,3),(b4,2),(b20,1),(b35,1),(b21,1),(b17,2),(b78,1),(b53,1),(b92,1),(b324,1),(b16,1),(b77,1),(b24,1),(b34,1),(b388,1),(b91,1),(b157,1),(b274,1),(b326,1),(b140,1),(b135,1),(b389,1),(b139,1),(b136,1),(b275,1),(b390,1),(b329,1),(b391,1)],7),
    ([(b0,68),(b1,25),(b3,13),(b2,5),(b9,2),(b6,6),(b12,1),(b15,4),(b42,1),(b4,1),(b35,1),(b8,1),(b17,1),(b29,1),(b32,2),(b18,2),(b78,2),(b36,1),(b53,1),(b92,1),(b51,1),(b392,1),(b24,1),(b182,1),(b34,1),(b213,1),(b235,1),(b48,1),(b141,1),(b138,1),(b342,1),(b114,1),(b49,1),(b393,1),(b379,1),(b278,1),(b396,1)],7),
    ([(b0,55),(b1,20),(b3,2),(b2,12),(b9,1),(b6,2),(b12,2),(b15,2),(b42,2),(b4,1),(b35,1),(b8,4),(b21,3),(b50,1),(b78,1),(b36,1),(b31,1),(b16,1),(b229,1),(b34,1),(b388,1),(b380,1),(b48,1),(b105,1),(b397,1),(b49,1),(b186,1),(b139,1),(b54,1),(b90,1),(b89,1),(b167,1),(b399,1)],7),
    ([(b0,51),(b1,16),(b3,6),(b2,3),(b6,5),(b12,4),(b15,5),(b10,1),(b42,2),(b4,1),(b8,2),(b50,2),(b17,1),(b29,1),(b36,1),(b43,1),(b5,2),(b16,1),(b55,1),(b24,1),(b73,1),(b213,1),(b91,1),(b400,1),(b28,1),(b187,1),(b402,1),(b189,1),(b90,1),(b170,1),(b237,1),(b109,1),(b403,1)],7),
    ([(b0,40),(b1,15),(b3,5),(b2,9),(b9,3),(b6,1),(b12,2),(b15,3),(b42,1),(b4,1),(b8,1),(b50,1),(b17,2),(b29,1),(b92,2),(b5,1),(b77,2),(b229,1),(b179,1),(b30,1),(b91,1),(b157,1),(b45,1),(b404,1),(b208,1),(b188,1),(b110,1),(b268,1),(b135,1),(b44,1),(b64,1),(b111,1),(b7,1),(b139,1),(b136,1),(b190,1),(b225,1),(b406,1),(b241,1)],7),
    ([(b0,92),(b1,22),(b3,8),(b2,2),(b9,2),(b6,2),(b12,2),(b15,2),(b4,1),(b35,2),(b50,1),(b17,1),(b32,1),(b78,1),(b53,1),(b92,1),(b27,1),(b67,1),(b31,1),(b51,1),(b178,1),(b172,1),(b229,1),(b56,1),(b112,1),(b24,1),(b174,1),(b69,1),(b73,1),(b179,1),(b127,1),(b45,1),(b138,1),(b113,1),(b74,1),(b238,1),(b407,1),(b99,1),(b228,1),(b102,1)],7),
    ([(b0,70),(b1,23),(b3,7),(b2,8),(b9,6),(b6,2),(b12,1),(b15,6),(b10,1),(b4,2),(b35,1),(b8,1),(b21,2),(b50,1),(b17,1),(b53,1),(b5,1),(b24,1),(b73,1),(b76,1),(b104,1),(b161,1),(b168,1),(b281,1),(b230,1),(b106,1),(b196,1),(b108,1),(b410,1)],7),
    ([(b0,73),(b1,21),(b3,4),(b2,6),(b9,2),(b6,3),(b15,1),(b10,1),(b4,2),(b20,2),(b35,1),(b8,4),(b21,1),(b17,2),(b18,1),(b36,1),(b171,1),(b34,1),(b79,1),(b274,1),(b134,1),(b379,1),(b107,1),(b236,1),(b275,1),(b297,1),(b202,1),(b300,1),(b302,1),(b413,1)],7),
    ([(b0,46),(b1,18),(b3,5),(b2,9),(b9,4),(b6,2),(b12,2),(b15,2),(b10,2),(b42,1),(b20,2),(b29,2),(b32,1),(b36,1),(b53,1),(b92,2),(b43,1),(b77,1),(b56,1),(b303,1),(b34,1),(b380,1),(b141,1),(b274,1),(b138,1),(b282,1),(b207,1),(b97,1),(b63,1),(b415,1),(b278,1),(b307,1),(b237,1),(b288,1),(b418,1),(b60,1)],7)]
    191 247717507380570924640244038686476779770926767611329343361304022697731825065015325908694454258177659322023520024279643439759360000000000000 201 84144861881242513659868354527717591897437354746094463264773592198477766667281674259983931514660566173637587095549125950383913860764145182310400000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass201 : Run 201 84144861881242513659868354527717591897437354746094463264773592198477766667281674259983931514660566173637587095549125950383913860764145182310400000 211 27906722101199470647100655146390351504988221615745573671408150322025106935521889992825223027432270128819120400261150882861498183551572374454272000000000000 :=
  sound [
    ([(b0,50),(b1,28),(b3,5),(b2,14),(b9,1),(b6,2),(b15,1),(b42,2),(b4,2),(b35,1),(b21,1),(b17,1),(b29,1),(b32,1),(b78,2),(b36,1),(b40,1),(b5,2),(b103,1),(b178,1),(b23,1),(b68,1),(b182,1),(b73,1),(b34,1),(b158,1),(b41,1),(b83,1),(b74,1),(b13,1),(b238,1),(b84,1),(b160,1),(b241,1),(b62,1),(b291,1),(b86,1)],7),
    ([(b0,59),(b1,30),(b3,6),(b2,11),(b9,2),(b6,1),(b12,5),(b15,2),(b4,3),(b20,1),(b8,1),(b21,3),(b100,2),(b17,2),(b29,1),(b36,1),(b92,1),(b27,1),(b14,1),(b56,1),(b34,1),(b76,1),(b180,1),(b74,1),(b64,1),(b181,1),(b336,1),(b162,1),(b66,1),(b37,1),(b419,1),(b88,1),(b340,1)],7),
    ([(b0,86),(b1,20),(b3,10),(b2,6),(b9,3),(b6,8),(b12,3),(b15,4),(b10,1),(b4,1),(b20,1),(b35,1),(b8,1),(b17,1),(b29,1),(b36,1),(b11,1),(b53,1),(b5,1),(b103,1),(b16,1),(b51,1),(b69,1),(b73,1),(b34,1),(b76,1),(b45,1),(b342,1),(b163,1),(b420,1),(b140,1),(b421,1),(b70,1),(b139,1),(b345,1),(b422,1),(b423,1)],7),
    ([(b0,68),(b1,18),(b3,8),(b2,9),(b9,5),(b6,5),(b12,2),(b15,5),(b10,1),(b42,2),(b4,1),(b21,1),(b17,2),(b36,1),(b16,1),(b75,1),(b24,1),(b137,1),(b127,1),(b164,1),(b141,1),(b105,1),(b28,1),(b129,1),(b130,1),(b424,1),(b63,1),(b348,1),(b189,1),(b248,1),(b330,1),(b427,1)],7),
    ([(b0,60),(b1,18),(b3,6),(b2,7),(b9,4),(b6,3),(b15,6),(b10,2),(b4,2),(b20,1),(b8,1),(b21,1),(b17,1),(b29,1),(b53,1),(b5,1),(b77,1),(b57,1),(b51,1),(b178,1),(b68,1),(b182,1),(b73,1),(b34,1),(b30,1),(b168,1),(b429,1),(b158,1),(b130,1),(b74,1),(b333,1),(b433,1),(b190,1),(b252,1),(b54,1),(b160,1),(b399,1)],7),
    ([(b0,66),(b1,14),(b3,10),(b2,7),(b9,4),(b6,1),(b12,3),(b15,4),(b4,1),(b35,1),(b21,2),(b78,2),(b36,2),(b27,1),(b31,1),(b16,1),(b55,1),(b34,1),(b259,1),(b179,1),(b213,1),(b76,1),(b274,1),(b400,1),(b114,1),(b306,1),(b158,1),(b13,1),(b139,1),(b162,1),(b402,1),(b275,1),(b160,1),(b341,1)],7),
    ([(b0,101),(b1,19),(b3,8),(b2,6),(b9,4),(b6,3),(b12,1),(b15,3),(b10,1),(b42,1),(b20,1),(b35,1),(b8,1),(b21,1),(b100,1),(b17,2),(b36,1),(b5,1),(b16,1),(b14,1),(b229,1),(b24,1),(b65,1),(b48,1),(b208,1),(b105,1),(b114,1),(b163,1),(b13,1),(b131,1),(b278,1),(b162,1),(b330,1),(b312,1),(b316,1)],7),
    ([(b0,67),(b1,20),(b3,9),(b2,5),(b9,3),(b6,2),(b12,1),(b15,4),(b10,1),(b42,1),(b4,1),(b35,1),(b8,2),(b50,1),(b17,1),(b53,1),(b92,1),(b57,1),(b14,1),(b51,1),(b73,1),(b127,1),(b48,1),(b164,1),(b168,1),(b166,1),(b163,1),(b180,1),(b133,1),(b434,1),(b13,1),(b63,1),(b435,1),(b333,1),(b181,1),(b52,1),(b318,1),(b37,1),(b321,1),(b323,1)],7),
    ([(b0,85),(b1,24),(b3,7),(b2,9),(b9,4),(b6,3),(b15,2),(b10,1),(b4,2),(b8,2),(b17,2),(b29,1),(b32,1),(b36,1),(b31,1),(b103,1),(b324,1),(b16,1),(b98,1),(b14,1),(b55,1),(b68,1),(b34,1),(b235,1),(b164,1),(b157,1),(b428,1),(b105,1),(b276,1),(b260,1),(b28,1),(b163,1),(b436,1),(b306,1),(b325,1),(b279,1),(b52,1),(b37,1),(b189,1)],7),
    ([(b0,83),(b1,25),(b3,8),(b2,3),(b9,8),(b6,3),(b12,3),(b15,3),(b10,1),(b42,1),(b35,1),(b50,1),(b78,1),(b36,1),(b53,1),(b27,1),(b5,2),(b178,1),(b24,1),(b171,1),(b34,2),(b79,1),(b30,1),(b164,1),(b157,1),(b74,1),(b13,1),(b283,1),(b80,1),(b280,1),(b190,1),(b286,1),(b82,1),(b331,1)],7)]
    201 84144861881242513659868354527717591897437354746094463264773592198477766667281674259983931514660566173637587095549125950383913860764145182310400000 211 27906722101199470647100655146390351504988221615745573671408150322025106935521889992825223027432270128819120400261150882861498183551572374454272000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass211 : Run 211 27906722101199470647100655146390351504988221615745573671408150322025106935521889992825223027432270128819120400261150882861498183551572374454272000000000000 221 11574536810061528833733555015919020768396039381659944414339253848439755211355031537428999165785293917565220891499797338444267438229338530811821165879226269696000000 :=
  sound [
    ([(b0,70),(b1,30),(b3,12),(b2,10),(b9,1),(b6,2),(b12,1),(b15,3),(b42,3),(b4,1),(b8,2),(b21,1),(b17,1),(b78,1),(b36,1),(b43,1),(b5,1),(b31,1),(b77,1),(b14,1),(b51,1),(b182,1),(b34,1),(b25,1),(b289,1),(b179,1),(b76,1),(b168,1),(b436,1),(b95,1),(b64,2),(b437,1),(b90,1),(b89,1),(b438,1),(b335,1)],7),
    ([(b0,53),(b1,16),(b3,9),(b2,2),(b9,2),(b6,5),(b12,4),(b15,2),(b10,2),(b4,2),(b35,1),(b21,1),(b17,1),(b78,1),(b36,2),(b51,1),(b171,1),(b213,1),(b91,1),(b157,1),(b45,1),(b46,1),(b305,1),(b439,1),(b326,1),(b440,1),(b96,1),(b422,1),(b297,1),(b338,1),(b329,1),(b90,1),(b423,1),(b300,1),(b302,1),(b441,1)],7),
    ([(b0,49),(b1,19),(b3,4),(b2,9),(b9,5),(b6,2),(b12,3),(b15,7),(b10,1),(b4,1),(b100,1),(b17,1),(b29,1),(b32,1),(b18,2),(b78,2),(b154,1),(b92,1),(b43,1),(b5,2),(b77,2),(b229,1),(b182,1),(b303,1),(b38,1),(b34,1),(b137,1),(b65,1),(b47,1),(b127,1),(b235,1),(b91,1),(b138,1),(b343,1),(b135,1),(b442,1),(b307,1),(b136,1),(b443,1),(b244,1),(b225,1),(b19,1)],7),
    ([(b0,78),(b1,30),(b3,16),(b2,8),(b9,7),(b6,2),(b12,3),(b15,3),(b10,1),(b42,2),(b4,2),(b20,1),(b8,1),(b21,2),(b50,1),(b17,2),(b32,2),(b36,1),(b11,1),(b92,1),(b40,1),(b51,1),(b178,1),(b392,1),(b48,1),(b138,1),(b166,1),(b49,2),(b74,1),(b445,1),(b393,1),(b64,1),(b407,1),(b22,1),(b246,1),(b228,1)],7),
    ([(b0,52),(b1,31),(b3,7),(b2,5),(b9,1),(b6,4),(b15,2),(b10,1),(b42,1),(b20,2),(b8,1),(b17,3),(b29,1),(b32,1),(b78,1),(b53,1),(b51,1),(b55,1),(b23,1),(b69,1),(b34,1),(b179,1),(b76,1),(b45,1),(b161,1),(b397,1),(b134,1),(b446,1),(b186,1),(b209,1),(b230,1),(b422,1),(b448,1),(b423,1),(b450,1),(b452,1),(b455,1)],7),
    ([(b0,80),(b1,24),(b3,7),(b2,9),(b9,4),(b6,7),(b12,3),(b15,4),(b10,1),(b4,1),(b35,2),(b8,3),(b29,1),(b36,1),(b5,1),(b172,1),(b171,1),(b137,1),(b127,1),(b211,1),(b456,1),(b265,1),(b187,1),(b198,1),(b183,1),(b199,1),(b457,1),(b203,1),(b458,1),(b459,1),(b463,1)],7),
    ([(b0,62),(b1,16),(b3,8),(b2,7),(b9,6),(b6,1),(b12,2),(b15,1),(b42,1),(b4,2),(b20,1),(b17,1),(b18,1),(b53,1),(b67,1),(b16,1),(b77,1),(b178,2),(b68,1),(b69,1),(b204,1),(b171,1),(b105,1),(b188,1),(b281,1),(b205,1),(b464,1),(b74,1),(b206,1),(b13,1),(b283,1),(b327,1),(b465,1),(b467,1),(b19,1),(b286,1),(b468,1),(b469,1),(b472,1)],7),
    ([(b0,67),(b1,10),(b3,7),(b2,8),(b9,3),(b6,3),(b12,1),(b15,5),(b42,2),(b4,4),(b20,3),(b8,2),(b18,1),(b78,1),(b5,2),(b103,1),(b77,1),(b14,1),(b172,1),(b182,1),(b73,1),(b34,1),(b25,1),(b289,1),(b79,1),(b76,1),(b168,1),(b208,1),(b114,1),(b473,1),(b135,1),(b474,1),(b475,1),(b22,1),(b136,1),(b236,1),(b231,1),(b476,1),(b233,1),(b477,1)],7),
    ([(b0,65),(b1,24),(b3,12),(b2,7),(b9,5),(b6,6),(b12,3),(b15,3),(b10,2),(b42,1),(b20,2),(b21,1),(b100,1),(b17,1),(b29,1),(b78,1),(b36,2),(b11,1),(b53,1),(b92,1),(b5,1),(b31,2),(b23,1),(b171,1),(b127,1),(b234,1),(b235,1),(b447,1),(b48,1),(b157,1),(b138,1),(b276,1),(b134,1),(b97,1),(b478,1),(b64,1),(b479,1),(b279,1),(b52,1),(b480,1),(b37,1)],7),
    ([(b0,96),(b1,24),(b3,15),(b2,10),(b9,4),(b6,1),(b12,1),(b15,3),(b10,1),(b42,2),(b4,1),(b20,2),(b35,1),(b8,1),(b50,1),(b17,1),(b29,2),(b18,1),(b78,2),(b11,1),(b40,1),(b77,1),(b51,1),(b33,1),(b69,1),(b34,1),(b65,1),(b45,1),(b114,1),(b283,1),(b280,1),(b371,1),(b481,1),(b286,1),(b39,1),(b167,1),(b441,1)],7)]
    211 27906722101199470647100655146390351504988221615745573671408150322025106935521889992825223027432270128819120400261150882861498183551572374454272000000000000 221 11574536810061528833733555015919020768396039381659944414339253848439755211355031537428999165785293917565220891499797338444267438229338530811821165879226269696000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass221 : Run 221 11574536810061528833733555015919020768396039381659944414339253848439755211355031537428999165785293917565220891499797338444267438229338530811821165879226269696000000 231 6489091565380575604497285627782445348446771573055431972919730425648594766980189166484693990768561554950638644627252151351477200065628837619128880559040757760000000000000000 :=
  sound [
    ([(b0,60),(b1,20),(b3,6),(b2,10),(b9,5),(b6,3),(b12,2),(b15,1),(b10,1),(b42,1),(b4,2),(b20,1),(b8,1),(b21,1),(b29,2),(b78,1),(b36,1),(b51,1),(b182,1),(b171,1),(b289,1),(b48,1),(b326,1),(b41,1),(b337,1),(b13,1),(b442,1),(b283,1),(b377,1),(b482,1),(b483,1),(b443,1),(b329,1),(b286,1),(b170,1),(b489,1)],7),
    ([(b0,52),(b1,26),(b3,11),(b2,12),(b9,3),(b6,2),(b12,3),(b15,2),(b42,2),(b4,1),(b20,1),(b35,1),(b8,1),(b21,1),(b50,1),(b29,1),(b18,1),(b11,1),(b324,1),(b77,1),(b14,1),(b182,2),(b73,1),(b34,1),(b289,1),(b490,1),(b223,1),(b45,1),(b168,1),(b28,1),(b326,1),(b139,1),(b329,1),(b189,1),(b492,1),(b494,1),(b341,1)],7),
    ([(b0,120),(b1,22),(b3,8),(b2,3),(b9,3),(b6,3),(b12,2),(b15,4),(b42,2),(b4,2),(b20,1),(b8,1),(b17,2),(b29,2),(b18,1),(b78,1),(b36,2),(b27,2),(b5,1),(b153,1),(b75,1),(b24,1),(b182,1),(b173,1),(b30,1),(b48,1),(b322,1),(b46,1),(b495,1),(b198,1),(b292,1),(b496,1),(b190,1),(b199,1),(b203,1),(b403,1)],7),
    ([(b0,46),(b1,14),(b3,7),(b2,8),(b9,2),(b6,4),(b12,1),(b15,3),(b10,2),(b42,1),(b4,3),(b20,1),(b35,1),(b8,2),(b21,2),(b17,2),(b29,1),(b32,1),(b11,1),(b53,1),(b92,1),(b31,1),(b16,1),(b68,1),(b204,1),(b73,1),(b34,1),(b65,1),(b47,1),(b179,1),(b332,1),(b404,1),(b322,1),(b293,1),(b168,1),(b105,1),(b205,1),(b206,1),(b406,1),(b196,1),(b505,1)],7),
    ([(b0,66),(b1,18),(b3,9),(b2,8),(b9,5),(b6,7),(b12,1),(b15,6),(b10,2),(b20,4),(b35,1),(b8,1),(b17,1),(b32,1),(b78,1),(b36,2),(b53,1),(b67,1),(b31,1),(b103,1),(b51,1),(b229,1),(b171,1),(b157,1),(b208,1),(b134,1),(b83,1),(b84,1),(b131,1),(b183,1),(b506,1),(b202,1),(b86,1),(b507,1),(b510,1)],7),
    ([(b0,48),(b1,21),(b3,5),(b2,12),(b9,5),(b6,1),(b12,1),(b15,4),(b10,2),(b4,1),(b20,3),(b35,1),(b50,1),(b17,1),(b32,1),(b78,2),(b40,1),(b77,1),(b178,1),(b65,1),(b213,1),(b127,1),(b235,1),(b274,1),(b134,1),(b158,1),(b72,1),(b133,1),(b207,1),(b511,1),(b327,1),(b512,1),(b275,1),(b160,1),(b88,1),(b312,1),(b316,1),(b515,1)],7),
    ([(b0,65),(b1,27),(b3,3),(b2,11),(b9,1),(b6,3),(b12,1),(b15,3),(b10,3),(b42,1),(b4,2),(b20,2),(b8,1),(b21,1),(b29,1),(b78,2),(b11,2),(b5,1),(b31,1),(b103,1),(b16,2),(b98,1),(b172,1),(b229,1),(b69,1),(b141,1),(b105,1),(b516,1),(b97,1),(b278,1),(b162,1),(b318,1),(b321,1),(b323,1),(b519,1),(b403,1),(b116,1)],7),
    ([(b0,77),(b1,22),(b3,9),(b2,8),(b9,2),(b6,2),(b12,3),(b15,2),(b10,4),(b42,1),(b4,1),(b35,2),(b8,2),(b50,2),(b29,2),(b11,1),(b53,1),(b92,1),(b40,1),(b324,1),(b51,2),(b34,2),(b30,1),(b45,1),(b404,1),(b521,1),(b260,1),(b28,2),(b163,2),(b325,1),(b364,1),(b522,1),(b371,1),(b406,1),(b524,1),(b39,1),(b122,1)],7),
    ([(b0,44),(b1,29),(b3,8),(b2,12),(b9,2),(b6,1),(b12,1),(b15,3),(b42,1),(b4,1),(b20,1),(b21,1),(b17,1),(b32,2),(b78,2),(b5,1),(b67,1),(b31,1),(b103,1),(b229,1),(b24,1),(b179,1),(b235,1),(b157,1),(b134,1),(b436,1),(b281,1),(b370,1),(b41,1),(b44,1),(b525,1),(b95,1),(b123,1),(b7,1),(b377,1),(b526,1),(b152,1),(b308,1),(b90,1),(b124,1),(b527,1),(b196,1)],7),
    ([(b0,79),(b1,15),(b3,12),(b2,11),(b9,6),(b6,2),(b12,2),(b15,6),(b10,2),(b42,1),(b4,4),(b35,1),(b8,2),(b21,1),(b50,2),(b17,1),(b18,1),(b78,1),(b324,1),(b16,1),(b57,1),(b51,1),(b153,1),(b69,1),(b125,1),(b289,1),(b79,1),(b104,1),(b91,1),(b157,1),(b45,1),(b126,1),(b168,1),(b96,1),(b131,1),(b186,1),(b310,1),(b528,1),(b159,1),(b202,1),(b403,1)],7)]
    221 11574536810061528833733555015919020768396039381659944414339253848439755211355031537428999165785293917565220891499797338444267438229338530811821165879226269696000000 231 6489091565380575604497285627782445348446771573055431972919730425648594766980189166484693990768561554950638644627252151351477200065628837619128880559040757760000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass231 : Run 231 6489091565380575604497285627782445348446771573055431972919730425648594766980189166484693990768561554950638644627252151351477200065628837619128880559040757760000000000000000 241 2444258744173790025409854956903398943380672245175021368993162813877814244786571060740263690172422981204624523844083022820655086572122148003900256185482119007235231816089600000000000 :=
  sound [
    ([(b0,65),(b1,20),(b3,16),(b2,8),(b9,6),(b6,2),(b12,5),(b15,4),(b10,1),(b42,1),(b4,4),(b20,1),(b35,2),(b8,2),(b21,1),(b17,1),(b78,2),(b36,1),(b92,2),(b51,1),(b172,1),(b392,1),(b24,1),(b73,1),(b179,1),(b157,1),(b274,1),(b404,1),(b133,1),(b187,1),(b207,1),(b479,1),(b236,1),(b222,1),(b275,1),(b406,1),(b441,1),(b529,1)],7),
    ([(b0,41),(b1,24),(b3,5),(b2,9),(b9,3),(b6,5),(b15,2),(b10,1),(b4,1),(b20,1),(b35,1),(b8,3),(b17,1),(b29,1),(b32,1),(b78,1),(b11,1),(b53,1),(b92,1),(b67,1),(b103,1),(b16,1),(b98,1),(b229,1),(b33,1),(b73,1),(b179,1),(b157,1),(b45,1),(b105,1),(b134,1),(b28,1),(b188,1),(b281,1),(b442,1),(b238,1),(b278,1),(b479,1),(b371,1),(b224,1),(b443,1),(b236,1),(b189,1),(b39,1),(b452,1),(b530,1)],7),
    ([(b0,98),(b1,21),(b3,15),(b2,16),(b9,9),(b6,1),(b12,1),(b15,6),(b4,2),(b20,1),(b35,3),(b8,1),(b21,1),(b50,1),(b17,2),(b78,1),(b11,1),(b154,1),(b92,1),(b5,2),(b77,1),(b178,1),(b33,1),(b25,1),(b79,1),(b30,1),(b41,1),(b227,1),(b74,1),(b64,1),(b283,1),(b377,1),(b190,1),(b286,1),(b457,1),(b532,1)],7),
    ([(b0,64),(b1,29),(b3,6),(b2,5),(b9,3),(b6,5),(b12,4),(b15,2),(b10,2),(b42,4),(b29,1),(b18,1),(b78,1),(b11,1),(b53,1),(b31,1),(b324,1),(b23,1),(b69,1),(b182,1),(b171,1),(b34,1),(b289,1),(b179,1),(b76,1),(b141,1),(b274,1),(b13,1),(b97,1),(b64,1),(b483,1),(b533,1),(b534,1),(b535,1),(b275,1),(b467,1),(b536,1),(b39,1),(b539,1),(b542,1)],7),
    ([(b0,60),(b1,23),(b3,15),(b2,8),(b9,3),(b6,3),(b12,4),(b15,1),(b10,1),(b42,1),(b4,2),(b20,1),(b35,1),(b8,1),(b21,1),(b17,3),(b78,1),(b36,1),(b92,1),(b40,1),(b5,1),(b77,3),(b14,1),(b69,2),(b34,1),(b490,1),(b127,1),(b76,1),(b41,1),(b543,1),(b474,1),(b131,1),(b7,1),(b278,1),(b139,1),(b225,1),(b544,1),(b545,1),(b547,1),(b251,1)],7),
    ([(b0,100),(b1,28),(b3,10),(b2,6),(b9,2),(b6,4),(b12,4),(b15,5),(b42,1),(b4,1),(b20,1),(b35,2),(b21,1),(b17,1),(b18,1),(b78,1),(b36,1),(b24,1),(b171,1),(b34,1),(b289,1),(b134,1),(b265,1),(b133,1),(b548,1),(b379,1),(b549,1),(b483,1),(b550,1),(b228,1),(b225,1),(b552,1),(b258,1),(b341,1)],7),
    ([(b0,108),(b1,8),(b3,6),(b2,11),(b9,1),(b12,1),(b15,4),(b42,1),(b4,1),(b20,1),(b8,1),(b100,1),(b36,1),(b5,1),(b77,1),(b98,1),(b490,1),(b173,1),(b380,1),(b268,1),(b281,1),(b63,1),(b553,1),(b554,1),(b230,1),(b336,1),(b183,1),(b228,1),(b225,1),(b330,1),(b340,1),(b263,1),(b558,1),(b563,1)],7),
    ([(b0,77),(b1,20),(b3,7),(b2,2),(b9,1),(b6,2),(b12,1),(b15,3),(b42,1),(b4,1),(b35,1),(b8,3),(b78,1),(b16,1),(b57,1),(b51,1),(b178,1),(b68,1),(b174,1),(b264,1),(b289,1),(b79,1),(b342,1),(b46,1),(b105,1),(b564,1),(b333,1),(b230,1),(b139,1),(b228,1),(b345,1),(b266,1),(b566,1),(b569,1),(b571,1),(b575,1),(b583,1)],7),
    ([(b0,74),(b1,28),(b3,7),(b2,4),(b9,4),(b6,4),(b12,1),(b15,4),(b10,1),(b42,1),(b20,1),(b35,1),(b8,2),(b21,1),(b50,1),(b17,1),(b29,1),(b78,1),(b36,1),(b5,1),(b324,1),(b51,1),(b153,1),(b75,1),(b24,1),(b171,1),(b47,1),(b28,1),(b584,1),(b163,1),(b306,1),(b267,1),(b44,1),(b585,1),(b7,1),(b230,1),(b348,1),(b586,1),(b152,1),(b189,1),(b588,1),(b527,1),(b592,1)],7),
    ([(b0,74),(b1,25),(b3,9),(b2,4),(b6,4),(b12,1),(b15,3),(b10,2),(b4,2),(b35,1),(b8,3),(b50,1),(b100,1),(b53,2),(b43,1),(b5,1),(b16,2),(b77,1),(b51,1),(b229,1),(b153,1),(b171,1),(b71,1),(b30,1),(b104,1),(b48,1),(b164,1),(b157,1),(b45,1),(b593,1),(b105,1),(b49,1),(b74,1),(b13,1),(b528,1),(b336,1),(b183,1),(b190,1),(b594,1),(b596,1),(b597,1),(b340,1),(b600,1)],7)]
    231 6489091565380575604497285627782445348446771573055431972919730425648594766980189166484693990768561554950638644627252151351477200065628837619128880559040757760000000000000000 241 2444258744173790025409854956903398943380672245175021368993162813877814244786571060740263690172422981204624523844083022820655086572122148003900256185482119007235231816089600000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass241 : Run 241 2444258744173790025409854956903398943380672245175021368993162813877814244786571060740263690172422981204624523844083022820655086572122148003900256185482119007235231816089600000000000 251 1480867444844387935567811674284558524389470017433026482033589683295800688293004719847563083122597020588921865235031477282619437535314358506602377436862383995887667317309440000000000000000000 :=
  sound [
    ([(b0,68),(b1,31),(b3,11),(b2,7),(b9,3),(b6,2),(b12,2),(b15,5),(b10,1),(b4,2),(b20,1),(b8,1),(b50,2),(b32,1),(b78,3),(b31,1),(b16,1),(b77,1),(b14,1),(b51,1),(b178,1),(b23,1),(b392,1),(b34,1),(b179,1),(b76,1),(b235,1),(b48,1),(b342,1),(b28,1),(b49,1),(b601,1),(b74,1),(b242,1),(b602,1),(b183,1),(b603,1),(b345,1),(b594,1),(b90,1),(b89,1),(b604,1),(b597,1)],7),
    ([(b0,78),(b1,24),(b3,11),(b2,10),(b9,2),(b6,4),(b12,3),(b15,4),(b10,1),(b42,1),(b4,1),(b35,2),(b8,1),(b21,2),(b50,1),(b17,2),(b78,1),(b36,1),(b154,1),(b5,2),(b178,1),(b172,1),(b204,1),(b73,1),(b243,1),(b34,1),(b179,1),(b76,1),(b30,1),(b48,1),(b91,1),(b114,1),(b346,1),(b602,1),(b348,1),(b54,1),(b90,1),(b605,1),(b604,1),(b458,1),(b399,1)],7),
    ([(b0,55),(b1,21),(b3,5),(b2,8),(b9,4),(b6,3),(b12,2),(b15,3),(b10,1),(b42,1),(b4,2),(b20,1),(b35,1),(b8,1),(b50,1),(b17,2),(b36,1),(b53,2),(b92,1),(b31,1),(b103,1),(b16,2),(b51,1),(b55,1),(b56,1),(b69,1),(b204,1),(b213,1),(b48,2),(b91,1),(b400,1),(b105,1),(b326,1),(b281,1),(b446,1),(b64,1),(b283,1),(b183,1),(b402,1),(b329,1),(b286,1),(b606,1),(b605,1),(b450,1),(b455,1)],7),
    ([(b0,76),(b1,34),(b3,8),(b2,12),(b9,3),(b6,4),(b12,3),(b15,3),(b10,2),(b42,2),(b4,1),(b20,1),(b8,1),(b17,1),(b29,2),(b18,1),(b53,1),(b92,1),(b43,1),(b5,1),(b103,1),(b51,1),(b178,1),(b229,1),(b69,1),(b182,2),(b73,1),(b34,1),(b289,1),(b79,1),(b141,1),(b208,1),(b134,1),(b28,1),(b242,1),(b13,1),(b97,1),(b382,1),(b607,1),(b606,1),(b109,1),(b459,1),(b463,1)],7),
    ([(b0,71),(b1,14),(b3,5),(b2,9),(b9,6),(b6,3),(b12,2),(b15,4),(b10,1),(b42,1),(b4,3),(b20,1),(b50,1),(b17,1),(b29,1),(b32,1),(b78,1),(b36,1),(b11,1),(b40,1),(b27,1),(b5,1),(b14,1),(b51,1),(b243,1),(b34,1),(b127,1),(b30,1),(b322,1),(b168,1),(b28,1),(b110,1),(b383,1),(b111,1),(b609,1),(b183,1),(b607,1),(b468,1),(b469,1),(b611,1),(b403,1),(b362,1)],7),
    ([(b0,82),(b1,31),(b3,11),(b2,6),(b9,5),(b6,7),(b12,3),(b15,2),(b42,2),(b4,3),(b20,2),(b8,1),(b50,1),(b18,1),(b36,2),(b92,1),(b27,1),(b31,1),(b103,1),(b16,1),(b178,3),(b112,1),(b33,1),(b73,1),(b173,1),(b30,1),(b146,1),(b404,1),(b105,1),(b113,1),(b74,1),(b131,1),(b609,1),(b175,1),(b236,1),(b406,1),(b476,1),(b613,1),(b477,1),(b368,1)],7),
    ([(b0,80),(b1,18),(b3,9),(b2,9),(b9,9),(b6,4),(b12,4),(b15,5),(b10,1),(b42,3),(b4,3),(b20,4),(b35,1),(b29,2),(b32,1),(b92,1),(b5,2),(b67,1),(b31,1),(b103,1),(b57,1),(b172,1),(b229,1),(b65,1),(b76,1),(b447,1),(b48,1),(b133,1),(b177,1),(b63,1),(b327,1),(b614,1),(b480,1),(b375,1),(b458,1),(b621,1)],7),
    ([(b0,59),(b1,24),(b3,6),(b2,13),(b9,4),(b6,3),(b12,1),(b10,4),(b4,2),(b20,4),(b35,1),(b8,1),(b50,1),(b100,1),(b17,1),(b32,1),(b18,1),(b53,1),(b5,1),(b98,1),(b58,1),(b178,1),(b172,1),(b68,1),(b69,1),(b289,1),(b213,1),(b235,1),(b158,1),(b464,1),(b74,1),(b13,1),(b511,1),(b64,1),(b533,1),(b481,1),(b378,1),(b183,1),(b465,1),(b225,1),(b19,1),(b160,1),(b472,1),(b624,1)],7),
    ([(b0,72),(b1,26),(b3,10),(b2,8),(b9,9),(b6,1),(b12,4),(b15,1),(b42,3),(b4,2),(b20,1),(b35,3),(b21,1),(b17,1),(b11,1),(b53,1),(b43,1),(b5,1),(b16,1),(b14,1),(b178,1),(b229,1),(b69,1),(b34,2),(b217,1),(b76,1),(b105,1),(b473,1),(b140,1),(b72,1),(b337,1),(b543,1),(b13,1),(b511,1),(b63,1),(b283,1),(b475,1),(b22,1),(b139,1),(b162,1),(b228,1),(b308,1),(b286,1),(b626,1)],7),
    ([(b0,78),(b1,30),(b3,9),(b2,7),(b9,1),(b6,2),(b12,1),(b15,7),(b42,3),(b4,1),(b20,1),(b35,1),(b50,1),(b100,1),(b18,1),(b11,1),(b27,1),(b16,1),(b14,1),(b23,1),(b24,1),(b68,1),(b182,1),(b34,1),(b289,2),(b213,1),(b173,1),(b127,1),(b141,1),(b46,1),(b134,1),(b163,1),(b420,1),(b13,1),(b478,1),(b95,1),(b628,1),(b310,1),(b292,1),(b230,1),(b533,1),(b225,1),(b385,1),(b330,1),(b387,1)],7)]
    241 2444258744173790025409854956903398943380672245175021368993162813877814244786571060740263690172422981204624523844083022820655086572122148003900256185482119007235231816089600000000000 251 1480867444844387935567811674284558524389470017433026482033589683295800688293004719847563083122597020588921865235031477282619437535314358506602377436862383995887667317309440000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass251 : Run 251 1480867444844387935567811674284558524389470017433026482033589683295800688293004719847563083122597020588921865235031477282619437535314358506602377436862383995887667317309440000000000000000000 261 982638258108307577303671658192143614068948332468634036846846765217792220500642661972422500097085661608694505165181403136636328157341878691841131353060593904602706555494693870099050266624000000000000 :=
  sound [
    ([(b0,74),(b1,27),(b3,19),(b2,8),(b9,5),(b6,1),(b12,1),(b15,3),(b4,2),(b20,1),(b35,1),(b8,3),(b21,1),(b17,1),(b32,1),(b18,1),(b36,1),(b57,1),(b14,1),(b51,1),(b229,1),(b34,1),(b47,1),(b213,1),(b223,1),(b235,1),(b164,1),(b45,1),(b293,1),(b114,1),(b543,1),(b96,1),(b446,1),(b389,1),(b445,1),(b333,1),(b228,1),(b422,1),(b390,1),(b391,1),(b423,1),(b450,1),(b455,1)],7),
    ([(b0,80),(b1,32),(b3,7),(b2,10),(b9,5),(b6,4),(b12,2),(b15,7),(b42,2),(b4,2),(b20,4),(b35,1),(b50,1),(b32,3),(b36,1),(b31,1),(b16,1),(b51,1),(b229,1),(b153,1),(b34,1),(b137,1),(b289,1),(b127,1),(b235,1),(b30,1),(b48,2),(b342,1),(b134,1),(b28,1),(b306,1),(b49,1),(b629,1),(b230,1),(b522,1),(b396,1),(b594,1),(b597,1),(b459,1),(b463,1)],7),
    ([(b0,57),(b1,23),(b3,5),(b2,6),(b9,3),(b6,6),(b12,3),(b15,3),(b10,3),(b42,1),(b20,1),(b35,1),(b8,2),(b21,1),(b50,2),(b29,1),(b18,1),(b78,1),(b36,1),(b5,1),(b31,2),(b51,1),(b73,1),(b171,1),(b34,1),(b630,1),(b30,1),(b326,1),(b267,1),(b464,1),(b525,1),(b445,1),(b97,1),(b602,1),(b511,1),(b382,1),(b183,1),(b465,1),(b19,1),(b329,1),(b604,1),(b468,1),(b469,1),(b472,1),(b632,1)],7),
    ([(b0,79),(b1,24),(b3,14),(b2,11),(b9,3),(b6,4),(b12,2),(b15,2),(b42,2),(b4,2),(b20,2),(b35,1),(b50,1),(b100,1),(b17,1),(b29,1),(b32,1),(b18,3),(b36,2),(b11,1),(b53,1),(b40,1),(b5,1),(b31,1),(b77,1),(b51,1),(b178,1),(b75,1),(b204,1),(b182,1),(b179,1),(b157,1),(b129,1),(b473,1),(b130,1),(b383,1),(b63,1),(b379,1),(b475,1),(b22,1),(b476,1),(b477,1),(b605,1),(b634,1),(b144,1),(b167,1)],7),
    ([(b0,75),(b1,27),(b3,13),(b2,7),(b9,6),(b6,5),(b12,3),(b15,3),(b10,2),(b42,1),(b4,3),(b20,1),(b35,3),(b8,1),(b21,1),(b100,1),(b17,1),(b29,2),(b32,1),(b78,2),(b5,1),(b103,1),(b51,2),(b23,1),(b24,1),(b68,1),(b73,1),(b34,1),(b65,1),(b380,1),(b234,1),(b447,1),(b635,1),(b636,1),(b478,1),(b283,1),(b183,1),(b147,1),(b480,1),(b222,1),(b286,1),(b170,1),(b606,1),(b529,1)],7),
    ([(b0,92),(b1,27),(b3,13),(b2,10),(b9,5),(b6,2),(b15,1),(b10,2),(b42,8),(b4,2),(b20,1),(b35,1),(b8,3),(b17,2),(b29,1),(b78,2),(b36,2),(b103,1),(b77,2),(b51,1),(b178,1),(b153,1),(b182,1),(b289,1),(b388,1),(b223,1),(b30,1),(b45,1),(b28,1),(b114,1),(b522,1),(b139,1),(b481,1),(b224,1),(b236,1),(b607,1),(b93,1),(b26,1),(b226,1),(b530,1)],8),
    ([(b0,67),(b1,17),(b3,10),(b2,9),(b9,3),(b6,3),(b12,2),(b15,5),(b10,1),(b42,2),(b20,2),(b8,1),(b21,1),(b17,1),(b29,1),(b78,1),(b53,1),(b154,1),(b92,1),(b31,1),(b153,1),(b24,1),(b34,1),(b65,1),(b388,1),(b30,2),(b48,1),(b28,1),(b326,1),(b227,1),(b337,1),(b525,1),(b407,1),(b609,1),(b637,1),(b522,1),(b139,1),(b638,1),(b52,1),(b19,1),(b329,1),(b532,1),(b108,1),(b410,1)],8),
    ([(b0,101),(b1,22),(b3,13),(b2,9),(b9,5),(b6,3),(b12,4),(b15,3),(b10,3),(b42,1),(b4,1),(b20,1),(b35,1),(b8,2),(b21,1),(b17,1),(b29,3),(b18,1),(b36,1),(b5,1),(b31,1),(b103,1),(b98,1),(b178,1),(b24,1),(b182,1),(b73,1),(b34,1),(b30,1),(b639,1),(b46,1),(b161,1),(b276,1),(b525,1),(b74,1),(b640,1),(b641,1),(b22,1),(b279,1),(b535,1),(b52,1),(b37,1),(b330,1),(b413,1)],8),
    ([(b0,100),(b1,24),(b3,11),(b2,8),(b9,4),(b12,3),(b15,4),(b10,2),(b42,1),(b4,1),(b20,2),(b35,1),(b8,1),(b21,2),(b50,2),(b36,1),(b154,1),(b92,2),(b31,1),(b57,1),(b51,1),(b178,1),(b23,1),(b73,2),(b34,1),(b47,1),(b388,2),(b76,1),(b157,1),(b274,1),(b180,1),(b74,1),(b434,1),(b435,1),(b415,1),(b333,1),(b181,1),(b280,1),(b139,1),(b52,1),(b225,1),(b37,1),(b418,1),(b196,1)],8),
    ([(b0,83),(b1,27),(b3,10),(b2,10),(b9,4),(b6,4),(b12,1),(b15,3),(b10,1),(b42,2),(b4,1),(b20,2),(b8,1),(b21,1),(b17,1),(b29,2),(b78,2),(b36,1),(b53,1),(b103,1),(b16,1),(b23,1),(b24,1),(b182,1),(b34,1),(b179,1),(b76,1),(b48,1),(b428,1),(b247,1),(b105,1),(b134,1),(b436,1),(b306,1),(b642,1),(b41,1),(b13,1),(b238,1),(b283,1),(b228,1),(b286,1),(b202,1),(b558,1),(b563,1)],8)]
    251 1480867444844387935567811674284558524389470017433026482033589683295800688293004719847563083122597020588921865235031477282619437535314358506602377436862383995887667317309440000000000000000000 261 982638258108307577303671658192143614068948332468634036846846765217792220500642661972422500097085661608694505165181403136636328157341878691841131353060593904602706555494693870099050266624000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass261 : Run 261 982638258108307577303671658192143614068948332468634036846846765217792220500642661972422500097085661608694505165181403136636328157341878691841131353060593904602706555494693870099050266624000000000000 271 531821438547127290900704321483429259752081329273594856799809294163712628757162613513704775501792887076225073361616990871427598512289151619651707219884490604938992921301917515043809765914759581925376000000000 :=
  sound [
    ([(b0,75),(b1,24),(b3,12),(b2,14),(b9,3),(b6,4),(b12,1),(b15,4),(b42,3),(b4,2),(b35,1),(b8,4),(b21,2),(b29,2),(b36,1),(b27,1),(b43,1),(b5,2),(b14,1),(b51,1),(b182,1),(b25,1),(b65,1),(b289,2),(b235,1),(b30,1),(b28,1),(b326,1),(b436,1),(b13,1),(b207,1),(b64,1),(b230,1),(b437,1),(b522,1),(b183,1),(b329,1),(b566,1),(b330,1),(b569,1),(b575,1)],8),
    ([(b0,43),(b1,29),(b3,10),(b2,7),(b9,5),(b6,6),(b12,2),(b15,2),(b10,1),(b42,1),(b4,2),(b20,1),(b35,1),(b8,2),(b21,1),(b50,1),(b17,2),(b29,1),(b18,2),(b31,1),(b103,1),(b324,1),(b16,1),(b57,1),(b14,1),(b178,1),(b153,1),(b69,1),(b182,1),(b34,1),(b213,1),(b223,1),(b30,1),(b105,1),(b584,1),(b163,1),(b525,1),(b74,1),(b585,1),(b64,1),(b283,1),(b333,1),(b183,1),(b419,1),(b93,1),(b286,1),(b26,1),(b226,1),(b588,1),(b237,1),(b441,1)],8),
    ([(b0,106),(b1,35),(b3,13),(b2,5),(b9,3),(b6,2),(b12,2),(b15,5),(b10,3),(b42,1),(b4,1),(b20,1),(b35,1),(b21,1),(b17,1),(b36,1),(b11,1),(b53,2),(b5,1),(b31,1),(b178,1),(b229,2),(b153,1),(b69,2),(b182,1),(b73,1),(b34,1),(b289,1),(b71,2),(b76,1),(b164,1),(b157,1),(b45,1),(b114,1),(b420,1),(b306,1),(b49,1),(b72,1),(b442,1),(b131,1),(b443,1),(b52,1),(b19,1),(b241,1),(b167,1),(b330,1)],8),
    ([(b0,86),(b1,26),(b3,14),(b2,11),(b9,4),(b6,3),(b12,2),(b15,5),(b10,2),(b42,1),(b4,3),(b20,2),(b8,1),(b21,1),(b50,2),(b17,2),(b18,1),(b78,1),(b36,1),(b11,1),(b27,1),(b5,2),(b16,1),(b57,1),(b56,1),(b73,1),(b34,1),(b388,1),(b48,1),(b46,1),(b369,1),(b133,1),(b242,1),(b333,1),(b22,1),(b139,1),(b550,1),(b643,1),(b170,1),(b646,1)],8),
    ([(b0,168),(b1,16),(b3,15),(b2,14),(b9,5),(b6,4),(b12,2),(b15,3),(b42,1),(b4,1),(b20,2),(b8,2),(b29,1),(b32,1),(b78,1),(b36,1),(b53,1),(b27,1),(b5,1),(b98,1),(b51,2),(b23,1),(b75,1),(b24,1),(b73,1),(b243,1),(b47,1),(b179,1),(b173,1),(b647,1),(b447,1),(b45,1),(b46,1),(b129,1),(b306,1),(b636,1),(b130,1),(b13,1),(b424,1),(b64,1),(b553,1),(b292,1),(b427,1)],8),
    ([(b0,84),(b1,24),(b3,13),(b2,7),(b9,4),(b6,3),(b12,2),(b15,5),(b10,1),(b4,3),(b20,2),(b35,2),(b8,1),(b50,1),(b29,2),(b78,1),(b5,1),(b103,1),(b14,1),(b51,1),(b69,1),(b182,1),(b73,1),(b171,1),(b47,1),(b157,1),(b293,1),(b429,1),(b135,1),(b130,1),(b74,1),(b648,1),(b7,1),(b433,1),(b483,1),(b183,1),(b136,1),(b419,1),(b651,1),(b659,1)],8),
    ([(b0,93),(b1,25),(b3,12),(b2,11),(b9,5),(b6,3),(b12,2),(b15,2),(b42,1),(b4,2),(b20,1),(b35,1),(b21,1),(b29,1),(b78,1),(b27,1),(b5,1),(b31,1),(b77,1),(b178,1),(b73,1),(b490,1),(b388,1),(b76,1),(b138,1),(b114,1),(b420,1),(b281,1),(b394,1),(b13,1),(b283,1),(b139,1),(b660,1),(b37,1),(b662,1),(b286,1),(b664,1),(b669,1),(b677,1)],8),
    ([(b0,100),(b1,24),(b3,15),(b2,5),(b9,2),(b6,3),(b12,2),(b15,4),(b10,2),(b42,2),(b20,1),(b8,3),(b78,2),(b5,1),(b14,1),(b51,1),(b24,1),(b69,1),(b182,1),(b303,1),(b73,1),(b34,1),(b289,1),(b79,1),(b48,1),(b83,1),(b678,1),(b267,1),(b84,1),(b679,1),(b90,1),(b89,1),(b86,1),(b680,1),(b441,1),(b683,1),(b686,1),(b691,1)],8),
    ([(b0,66),(b1,18),(b3,5),(b2,12),(b9,5),(b6,6),(b12,6),(b15,4),(b10,1),(b20,3),(b8,4),(b21,1),(b17,1),(b29,2),(b32,1),(b78,2),(b36,1),(b53,1),(b27,1),(b16,1),(b73,1),(b171,1),(b210,1),(b692,1),(b91,1),(b105,1),(b442,1),(b283,1),(b483,1),(b694,1),(b443,1),(b696,1),(b697,1),(b286,1),(b90,1),(b88,1),(b701,1),(b558,1),(b563,1)],8),
    ([(b0,66),(b1,23),(b3,13),(b2,15),(b9,3),(b12,1),(b15,5),(b10,1),(b42,1),(b4,3),(b20,1),(b8,1),(b50,1),(b36,1),(b11,2),(b92,1),(b31,1),(b324,1),(b16,1),(b77,1),(b182,1),(b264,1),(b289,2),(b490,1),(b702,1),(b91,1),(b105,1),(b158,1),(b703,1),(b704,1),(b160,1),(b566,1),(b237,1),(b167,1),(b705,1),(b569,1),(b312,1),(b403,1),(b575,1),(b316,1)],8)]
    261 982638258108307577303671658192143614068948332468634036846846765217792220500642661972422500097085661608694505165181403136636328157341878691841131353060593904602706555494693870099050266624000000000000 271 531821438547127290900704321483429259752081329273594856799809294163712628757162613513704775501792887076225073361616990871427598512289151619651707219884490604938992921301917515043809765914759581925376000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass271 : Run 271 531821438547127290900704321483429259752081329273594856799809294163712628757162613513704775501792887076225073361616990871427598512289151619651707219884490604938992921301917515043809765914759581925376000000000 281 449435363039080295697286023784571366334120606750207088523986779702619750461948042852433554870577044974502406082915958090255169282711073650703568454719282609555471796909043689193455158498501221363440680960000000000000 :=
  sound [
    ([(b0,77),(b1,26),(b3,9),(b2,7),(b9,3),(b6,6),(b12,4),(b15,3),(b10,1),(b42,1),(b20,1),(b35,2),(b21,3),(b50,1),(b17,1),(b18,2),(b78,1),(b92,2),(b5,1),(b324,1),(b153,1),(b647,1),(b388,1),(b404,1),(b584,1),(b114,1),(b163,1),(b585,1),(b379,1),(b364,1),(b707,1),(b139,1),(b162,1),(b318,1),(b406,1),(b710,1),(b241,1),(b588,1),(b170,1),(b321,1),(b323,1),(b312,1),(b316,1)],8),
    ([(b0,76),(b1,23),(b3,16),(b2,5),(b9,3),(b6,3),(b12,1),(b15,3),(b10,2),(b42,1),(b4,2),(b20,1),(b35,1),(b17,1),(b32,2),(b78,1),(b53,1),(b27,2),(b67,1),(b324,1),(b51,1),(b229,2),(b56,1),(b24,1),(b65,1),(b71,1),(b173,1),(b380,1),(b235,1),(b48,1),(b164,1),(b45,1),(b46,1),(b260,1),(b114,1),(b163,2),(b281,1),(b49,1),(b370,1),(b44,1),(b238,1),(b325,1),(b7,1),(b292,1),(b318,1),(b225,1),(b152,1),(b321,1),(b167,1),(b323,1),(b527,1)],8),
    ([(b0,99),(b1,18),(b3,9),(b2,13),(b9,2),(b6,3),(b12,3),(b15,5),(b10,3),(b42,2),(b4,4),(b20,1),(b35,1),(b8,3),(b21,1),(b50,2),(b17,1),(b18,1),(b78,1),(b11,1),(b5,1),(b324,1),(b57,1),(b51,1),(b23,1),(b153,1),(b24,1),(b34,1),(b47,1),(b179,1),(b79,1),(b104,1),(b332,1),(b48,1),(b45,1),(b293,1),(b260,1),(b163,1),(b186,1),(b325,1),(b379,1),(b528,1),(b228,1),(b526,1),(b170,1),(b452,1),(b362,1)],8),
    ([(b0,89),(b1,22),(b3,22),(b2,12),(b9,7),(b6,4),(b12,2),(b15,4),(b10,1),(b42,4),(b4,3),(b20,2),(b35,2),(b8,2),(b21,1),(b50,1),(b29,1),(b32,1),(b36,1),(b154,1),(b43,1),(b5,1),(b31,1),(b392,2),(b24,1),(b289,1),(b179,1),(b380,1),(b235,1),(b48,1),(b164,1),(b146,1),(b45,1),(b105,1),(b158,1),(b49,1),(b187,1),(b393,1),(b63,1),(b711,1),(b230,1),(b479,1),(b712,1),(b160,1),(b457,1),(b368,1)],8),
    ([(b0,75),(b1,29),(b3,3),(b2,5),(b9,2),(b6,2),(b12,5),(b15,5),(b10,2),(b42,2),(b4,2),(b20,1),(b35,1),(b8,5),(b21,2),(b50,1),(b17,1),(b29,1),(b18,1),(b5,1),(b16,2),(b33,1),(b68,1),(b73,1),(b34,1),(b388,1),(b157,2),(b105,1),(b397,1),(b188,1),(b713,1),(b281,1),(b393,1),(b209,1),(b714,1),(b159,1),(b183,1),(b162,1),(b467,1),(b545,1),(b375,1),(b715,1),(b196,1),(b403,1),(b717,1)],8),
    ([(b0,75),(b1,27),(b3,7),(b2,12),(b9,7),(b6,7),(b12,1),(b15,4),(b10,1),(b42,1),(b4,3),(b20,3),(b8,1),(b21,2),(b17,3),(b29,1),(b78,1),(b36,1),(b92,1),(b5,1),(b103,2),(b178,1),(b153,1),(b69,2),(b73,2),(b34,1),(b79,1),(b173,1),(b223,1),(b211,1),(b157,1),(b404,1),(b397,1),(b28,1),(b163,1),(b718,1),(b474,1),(b131,1),(b549,1),(b378,1),(b720,1),(b406,1),(b93,1),(b26,1),(b226,1),(b202,1),(b723,1)],8),
    ([(b0,111),(b1,22),(b3,10),(b2,6),(b9,6),(b6,6),(b12,3),(b15,2),(b10,1),(b42,1),(b4,2),(b20,2),(b8,1),(b17,2),(b32,1),(b78,1),(b36,1),(b67,2),(b31,1),(b16,1),(b229,1),(b153,2),(b171,1),(b173,1),(b223,1),(b210,1),(b30,2),(b164,1),(b247,1),(b105,1),(b28,1),(b265,1),(b72,1),(b133,1),(b207,1),(b209,1),(b327,1),(b522,1),(b550,1),(b52,1),(b93,1),(b19,1),(b26,1),(b226,1),(b726,1),(b403,1)],8),
    ([(b0,76),(b1,20),(b3,9),(b2,8),(b9,3),(b6,2),(b12,1),(b15,4),(b10,1),(b42,3),(b4,1),(b20,1),(b8,2),(b21,1),(b50,1),(b29,1),(b32,1),(b53,2),(b92,1),(b27,1),(b43,1),(b5,2),(b103,1),(b16,1),(b77,1),(b98,2),(b51,1),(b172,1),(b153,1),(b24,1),(b34,2),(b65,1),(b211,1),(b30,1),(b639,1),(b404,1),(b525,1),(b63,1),(b727,1),(b553,1),(b22,1),(b728,1),(b52,1),(b236,1),(b406,1),(b19,1),(b167,1),(b330,1),(b109,1),(b196,1),(b731,1)],8),
    ([(b0,85),(b1,30),(b3,11),(b2,5),(b9,6),(b6,3),(b12,1),(b15,5),(b10,3),(b20,1),(b8,1),(b17,2),(b29,1),(b32,2),(b78,1),(b11,1),(b53,1),(b92,1),(b5,1),(b67,2),(b31,1),(b16,1),(b57,1),(b23,1),(b229,1),(b68,1),(b73,1),(b34,1),(b213,1),(b235,1),(b157,1),(b500,1),(b105,1),(b134,1),(b28,1),(b110,1),(b242,1),(b95,1),(b64,1),(b111,1),(b732,1),(b333,1),(b22,1),(b189,1),(b170,1),(b202,1),(b735,1),(b362,1)],8),
    ([(b0,94),(b1,24),(b3,14),(b2,10),(b9,5),(b6,4),(b12,2),(b15,6),(b10,2),(b42,3),(b4,1),(b8,3),(b21,1),(b50,2),(b78,1),(b36,1),(b53,1),(b154,1),(b5,1),(b55,1),(b23,1),(b229,1),(b112,1),(b69,1),(b243,1),(b79,1),(b30,1),(b48,1),(b146,1),(b45,2),(b113,1),(b306,1),(b736,1),(b96,1),(b207,1),(b186,1),(b80,1),(b728,1),(b190,1),(b236,1),(b422,1),(b82,1),(b423,1),(b368,1),(b331,1)],8)]
    271 531821438547127290900704321483429259752081329273594856799809294163712628757162613513704775501792887076225073361616990871427598512289151619651707219884490604938992921301917515043809765914759581925376000000000 281 449435363039080295697286023784571366334120606750207088523986779702619750461948042852433554870577044974502406082915958090255169282711073650703568454719282609555471796909043689193455158498501221363440680960000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass281 : Run 281 449435363039080295697286023784571366334120606750207088523986779702619750461948042852433554870577044974502406082915958090255169282711073650703568454719282609555471796909043689193455158498501221363440680960000000000000 291 363759602161898127311460231827448588997410475725859971797600721842555336440968877845467369934235941844586080669392222474475940348578943418388526590791826300474327490114197292331231481496285887490145071923200000000000000000000 :=
  sound [
    ([(b0,84),(b1,22),(b3,13),(b2,10),(b9,11),(b6,3),(b12,3),(b15,3),(b4,3),(b20,2),(b8,1),(b50,2),(b17,1),(b32,1),(b78,1),(b36,1),(b92,1),(b5,2),(b31,1),(b103,1),(b51,1),(b178,1),(b73,1),(b34,1),(b137,1),(b179,2),(b213,1),(b127,1),(b274,1),(b326,1),(b636,1),(b187,1),(b732,1),(b283,1),(b183,1),(b737,1),(b275,1),(b329,1),(b286,1),(b26,1),(b375,1),(b739,1),(b335,1),(b742,1)],8),
    ([(b0,108),(b1,27),(b3,9),(b2,8),(b9,3),(b6,6),(b12,1),(b15,1),(b10,3),(b42,3),(b4,2),(b20,3),(b21,3),(b17,1),(b29,3),(b32,1),(b18,1),(b36,1),(b51,1),(b178,1),(b229,1),(b182,2),(b289,1),(b179,1),(b388,1),(b305,1),(b743,1),(b326,1),(b188,1),(b64,1),(b278,1),(b139,1),(b378,1),(b744,1),(b37,1),(b338,1),(b329,1),(b745,1),(b748,1),(b196,1),(b669,1)],8),
    ([(b0,98),(b1,22),(b3,15),(b2,5),(b9,2),(b6,4),(b12,3),(b15,4),(b10,1),(b42,1),(b4,1),(b20,2),(b35,2),(b8,1),(b50,2),(b100,1),(b17,1),(b29,1),(b32,1),(b18,2),(b27,1),(b5,1),(b31,1),(b24,1),(b69,1),(b182,1),(b34,1),(b213,1),(b388,1),(b235,1),(b30,1),(b322,1),(b134,1),(b343,1),(b28,1),(b713,1),(b72,1),(b749,1),(b679,1),(b522,1),(b202,1),(b167,1),(b751,1),(b571,1),(b683,1),(b583,1)],8),
    ([(b0,82),(b1,25),(b3,9),(b2,7),(b9,3),(b6,2),(b12,3),(b15,3),(b10,5),(b42,4),(b4,1),(b20,1),(b8,2),(b21,2),(b29,3),(b18,1),(b36,2),(b11,1),(b40,1),(b31,1),(b16,2),(b23,1),(b229,1),(b75,1),(b171,1),(b179,1),(b30,1),(b692,1),(b164,1),(b105,1),(b281,1),(b49,1),(b525,1),(b207,1),(b752,1),(b483,1),(b183,1),(b586,1),(b536,1),(b697,1),(b39,1),(b170,1),(b196,1),(b542,1),(b592,1)],8),
    ([(b0,79),(b1,30),(b3,18),(b2,8),(b9,3),(b6,4),(b12,3),(b15,4),(b10,1),(b42,2),(b20,2),(b35,1),(b50,2),(b17,3),(b32,1),(b78,1),(b36,1),(b43,1),(b31,1),(b103,1),(b77,2),(b57,1),(b51,1),(b178,2),(b264,1),(b65,1),(b490,1),(b79,1),(b127,1),(b388,1),(b235,1),(b157,1),(b45,1),(b593,1),(b28,1),(b114,1),(b41,1),(b544,1),(b90,1),(b545,1),(b89,1),(b202,1),(b596,1),(b600,1),(b621,1)],8),
    ([(b0,76),(b1,39),(b3,13),(b2,10),(b9,4),(b6,5),(b12,3),(b15,4),(b10,4),(b42,2),(b4,3),(b20,1),(b35,1),(b21,1),(b100,1),(b17,1),(b29,2),(b78,1),(b16,1),(b178,1),(b24,1),(b289,1),(b179,1),(b30,1),(b48,1),(b91,1),(b45,1),(b105,1),(b134,1),(b265,1),(b601,1),(b207,1),(b753,1),(b548,1),(b549,1),(b407,1),(b183,1),(b603,1),(b222,1),(b422,1),(b90,1),(b754,1),(b423,1),(b529,1),(b624,1)],8),
    ([(b0,83),(b1,22),(b3,9),(b2,10),(b9,7),(b6,4),(b12,2),(b15,9),(b10,1),(b42,2),(b4,2),(b20,1),(b35,2),(b8,2),(b17,2),(b29,1),(b11,1),(b154,1),(b92,1),(b5,2),(b31,1),(b103,1),(b16,1),(b77,1),(b178,1),(b217,1),(b137,1),(b173,1),(b127,1),(b388,1),(b91,1),(b161,1),(b105,1),(b326,1),(b166,1),(b268,1),(b13,1),(b139,1),(b224,1),(b755,1),(b308,1),(b329,1),(b756,1),(b626,1),(b530,1),(b362,1)],8),
    ([(b0,71),(b1,27),(b3,14),(b2,6),(b9,4),(b6,6),(b12,2),(b15,5),(b10,2),(b42,3),(b4,1),(b8,1),(b21,1),(b17,1),(b29,2),(b32,1),(b18,2),(b78,1),(b53,1),(b154,1),(b92,1),(b43,1),(b5,1),(b16,1),(b14,1),(b55,1),(b24,1),(b174,1),(b182,1),(b73,1),(b34,1),(b25,1),(b235,1),(b146,1),(b157,1),(b105,1),(b326,1),(b420,1),(b436,1),(b281,1),(b227,1),(b757,1),(b64,2),(b628,1),(b209,1),(b310,1),(b437,1),(b183,1),(b329,1),(b532,1),(b758,1),(b196,1),(b368,1)],8),
    ([(b0,87),(b1,34),(b3,20),(b2,14),(b9,6),(b6,5),(b12,5),(b15,5),(b42,4),(b4,5),(b20,1),(b8,1),(b21,1),(b29,1),(b32,1),(b18,2),(b78,2),(b36,1),(b27,1),(b5,2),(b51,1),(b178,1),(b33,1),(b182,1),(b73,1),(b171,1),(b213,1),(b79,1),(b173,1),(b223,1),(b211,1),(b30,1),(b759,1),(b439,1),(b28,1),(b636,1),(b49,1),(b13,1),(b63,1),(b522,1),(b535,1),(b175,1),(b375,1),(b202,1),(b167,1),(b760,1)],8),
    ([(b0,67),(b1,28),(b3,5),(b2,15),(b9,8),(b6,3),(b12,3),(b15,3),(b10,1),(b4,3),(b20,1),(b8,2),(b21,2),(b50,1),(b17,1),(b29,1),(b32,1),(b11,1),(b154,1),(b92,1),(b5,1),(b67,1),(b31,1),(b103,1),(b77,2),(b14,1),(b229,1),(b153,1),(b68,1),(b73,1),(b34,1),(b259,1),(b47,1),(b71,1),(b30,1),(b45,1),(b28,1),(b49,1),(b72,1),(b525,1),(b177,1),(b74,1),(b207,1),(b64,1),(b139,1),(b378,1),(b762,1),(b236,1),(b419,1),(b763,1),(b545,1),(b170,1),(b611,1),(b766,1)],8)]
    281 449435363039080295697286023784571366334120606750207088523986779702619750461948042852433554870577044974502406082915958090255169282711073650703568454719282609555471796909043689193455158498501221363440680960000000000000 291 363759602161898127311460231827448588997410475725859971797600721842555336440968877845467369934235941844586080669392222474475940348578943418388526590791826300474327490114197292331231481496285887490145071923200000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass291 : Run 291 363759602161898127311460231827448588997410475725859971797600721842555336440968877845467369934235941844586080669392222474475940348578943418388526590791826300474327490114197292331231481496285887490145071923200000000000000000000 301 249955128730373024447346685491714577186033577921202269142941862968458911513701027397407672607653127955735178122558911283411789741769108339750481973810731756651929561093379884670398964729987449568546178183029495576945229824000000000000 :=
  sound [
    ([(b0,106),(b1,28),(b3,20),(b2,8),(b9,6),(b6,3),(b12,5),(b15,5),(b10,3),(b42,2),(b4,2),(b20,2),(b21,1),(b50,2),(b100,2),(b17,1),(b36,1),(b92,1),(b31,2),(b103,1),(b16,1),(b58,1),(b51,1),(b178,1),(b23,1),(b87,1),(b24,1),(b69,1),(b65,1),(b76,1),(b30,1),(b157,1),(b45,1),(b276,1),(b59,1),(b114,1),(b420,1),(b72,1),(b549,1),(b407,2),(b279,1),(b336,1),(b52,1),(b37,1),(b710,1),(b613,1),(b438,1),(b340,1)],8),
    ([(b0,92),(b1,27),(b3,12),(b2,14),(b9,3),(b6,6),(b12,3),(b15,4),(b10,1),(b42,1),(b4,2),(b20,2),(b8,2),(b50,2),(b100,1),(b29,2),(b18,1),(b78,1),(b5,1),(b31,1),(b16,1),(b73,1),(b34,2),(b65,1),(b47,1),(b179,1),(b173,1),(b48,1),(b342,1),(b46,1),(b134,1),(b440,1),(b421,1),(b280,1),(b139,1),(b614,1),(b336,1),(b236,1),(b345,1),(b763,1),(b767,1),(b340,1),(b646,1)],8),
    ([(b0,177),(b1,15),(b3,12),(b2,13),(b9,3),(b12,2),(b15,6),(b10,3),(b42,2),(b4,3),(b20,2),(b35,1),(b8,1),(b21,2),(b17,1),(b29,1),(b92,1),(b16,1),(b24,1),(b204,1),(b38,1),(b34,1),(b47,1),(b179,1),(b30,1),(b157,1),(b342,1),(b105,1),(b59,1),(b28,1),(b74,1),(b768,1),(b95,1),(b522,1),(b348,1),(b345,1),(b419,1),(b167,1),(b441,1),(b108,1),(b410,1)],8),
    ([(b0,111),(b1,12),(b3,7),(b2,6),(b9,1),(b6,4),(b12,2),(b15,3),(b10,1),(b42,1),(b4,1),(b20,2),(b35,2),(b8,1),(b21,2),(b50,1),(b17,2),(b29,2),(b78,1),(b36,1),(b43,1),(b31,1),(b103,1),(b14,1),(b51,1),(b172,1),(b73,1),(b76,1),(b30,1),(b274,1),(b105,1),(b420,1),(b96,1),(b525,1),(b442,1),(b63,1),(b348,1),(b443,1),(b275,1),(b170,1),(b769,1),(b441,1),(b413,1),(b773,1),(b774,1)],8),
    ([(b0,148),(b1,27),(b3,17),(b2,11),(b9,5),(b6,5),(b12,2),(b15,2),(b10,2),(b42,3),(b4,1),(b20,1),(b8,1),(b17,1),(b29,1),(b11,1),(b53,2),(b43,1),(b5,1),(b31,1),(b51,2),(b24,1),(b68,1),(b73,1),(b171,1),(b47,1),(b45,1),(b274,1),(b775,1),(b776,1),(b281,1),(b431,1),(b442,1),(b63,1),(b727,1),(b415,1),(b278,1),(b777,1),(b183,1),(b443,1),(b89,1),(b778,1),(b109,1),(b418,1),(b731,1)],8),
    ([(b0,73),(b1,39),(b3,11),(b2,9),(b9,3),(b6,3),(b12,1),(b15,7),(b10,1),(b42,2),(b4,2),(b20,1),(b35,2),(b8,2),(b17,1),(b78,2),(b11,1),(b5,1),(b103,1),(b77,2),(b51,1),(b178,1),(b23,1),(b87,1),(b68,1),(b182,1),(b73,1),(b217,1),(b213,1),(b79,1),(b30,1),(b168,1),(b500,1),(b779,1),(b28,1),(b110,1),(b41,1),(b242,1),(b780,1),(b111,1),(b781,1),(b522,1),(b90,1),(b735,1),(b785,1),(b792,1)],8),
    ([(b0,91),(b1,31),(b3,14),(b2,9),(b9,5),(b6,4),(b12,5),(b15,4),(b4,2),(b35,1),(b8,2),(b21,1),(b17,2),(b29,1),(b18,1),(b36,1),(b154,1),(b31,1),(b51,1),(b178,2),(b55,1),(b229,1),(b56,1),(b112,1),(b68,1),(b243,1),(b34,1),(b30,1),(b48,1),(b91,1),(b157,1),(b113,1),(b166,1),(b281,1),(b282,1),(b736,1),(b525,1),(b74,1),(b434,1),(b793,1),(b445,1),(b407,1),(b794,1),(b288,1),(b756,1),(b60,1),(b798,1),(b803,1)],8),
    ([(b0,73),(b1,29),(b3,11),(b2,13),(b9,7),(b6,6),(b12,3),(b15,2),(b10,1),(b4,2),(b20,2),(b35,1),(b8,1),(b21,1),(b50,2),(b32,2),(b78,1),(b36,1),(b53,1),(b92,1),(b5,1),(b31,1),(b16,1),(b51,1),(b178,1),(b172,1),(b55,1),(b204,1),(b73,1),(b34,1),(b65,1),(b79,1),(b76,1),(b85,1),(b157,1),(b161,1),(b105,1),(b397,1),(b436,1),(b416,1),(b636,1),(b74,1),(b804,1),(b805,1),(b806,1),(b183,1),(b54,1),(b62,1),(b291,1),(b94,1),(b810,1),(b758,1),(b458,1),(b812,1)],8),
    ([(b0,99),(b1,42),(b3,10),(b2,11),(b9,6),(b6,10),(b12,2),(b15,3),(b10,3),(b42,2),(b4,4),(b35,1),(b8,1),(b100,1),(b17,3),(b29,2),(b78,2),(b36,1),(b53,2),(b43,1),(b5,1),(b103,1),(b16,1),(b178,1),(b55,1),(b56,1),(b69,2),(b34,1),(b179,1),(b76,1),(b48,1),(b168,1),(b105,1),(b439,1),(b564,1),(b282,1),(b131,1),(b63,1),(b186,1),(b64,1),(b209,1),(b66,1),(b814,1),(b167,1),(b760,1),(b288,1),(b60,1)],8),
    ([(b0,77),(b1,21),(b3,14),(b2,15),(b9,4),(b6,3),(b15,4),(b10,1),(b4,3),(b35,2),(b8,5),(b50,1),(b29,1),(b36,2),(b154,2),(b5,1),(b103,1),(b51,2),(b153,1),(b392,1),(b68,1),(b69,1),(b73,1),(b520,1),(b79,1),(b234,1),(b211,1),(b48,1),(b500,1),(b49,1),(b265,1),(b133,1),(b187,1),(b242,1),(b393,1),(b70,1),(b711,1),(b479,1),(b815,1),(b550,1),(b762,1),(b236,1),(b712,1),(b62,1),(b291,1),(b170,1),(b330,1),(b819,1)],8)]
    291 363759602161898127311460231827448588997410475725859971797600721842555336440968877845467369934235941844586080669392222474475940348578943418388526590791826300474327490114197292331231481496285887490145071923200000000000000000000 301 249955128730373024447346685491714577186033577921202269142941862968458911513701027397407672607653127955735178122558911283411789741769108339750481973810731756651929561093379884670398964729987449568546178183029495576945229824000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass301 : Run 301 249955128730373024447346685491714577186033577921202269142941862968458911513701027397407672607653127955735178122558911283411789741769108339750481973810731756651929561093379884670398964729987449568546178183029495576945229824000000000000 311 244566881029823927559085869587735664608469747513314600604135026825902538902744805520335713669186287217148851192690689312048772782360702252421493705595007363634169284600583064620376618158920141224766067515531046668560803168969031680000000000000 :=
  sound [
    ([(b0,94),(b1,26),(b3,12),(b2,10),(b9,6),(b6,4),(b12,7),(b15,2),(b10,3),(b42,1),(b4,2),(b20,1),(b8,2),(b50,1),(b100,1),(b17,1),(b29,1),(b32,1),(b78,2),(b53,1),(b92,1),(b67,1),(b103,2),(b16,1),(b98,1),(b57,1),(b51,1),(b87,1),(b33,1),(b243,1),(b65,1),(b388,1),(b157,1),(b141,1),(b45,1),(b105,1),(b397,1),(b114,1),(b188,1),(b281,1),(b636,1),(b44,1),(b13,1),(b97,1),(b393,1),(b553,1),(b7,1),(b333,1),(b820,1),(b66,1),(b152,1),(b710,1),(b527,1),(b824,1)],8),
    ([(b0,116),(b1,34),(b3,9),(b2,8),(b9,4),(b6,7),(b12,1),(b15,4),(b10,2),(b42,1),(b4,2),(b35,1),(b8,2),(b50,3),(b29,1),(b78,1),(b40,1),(b27,1),(b5,1),(b14,1),(b178,1),(b153,1),(b34,2),(b65,1),(b79,1),(b173,1),(b210,1),(b104,1),(b48,1),(b157,1),(b45,1),(b46,1),(b397,1),(b326,1),(b306,1),(b70,1),(b292,1),(b528,1),(b183,1),(b825,1),(b236,1),(b827,1),(b329,1),(b26,1),(b441,1),(b739,1),(b830,1),(b742,1)],8),
    ([(b0,106),(b1,38),(b3,16),(b2,8),(b9,6),(b6,3),(b12,2),(b15,3),(b10,2),(b42,1),(b4,2),(b20,1),(b8,1),(b29,1),(b32,2),(b18,2),(b78,3),(b92,1),(b5,1),(b16,1),(b77,1),(b178,1),(b392,1),(b182,2),(b243,1),(b34,1),(b47,1),(b235,1),(b157,1),(b293,1),(b208,1),(b105,1),(b565,1),(b134,1),(b28,1),(b13,1),(b442,1),(b95,1),(b831,1),(b7,1),(b327,1),(b443,1),(b832,1),(b152,1),(b834,1),(b745,1),(b748,1),(b611,1),(b836,1)],8),
    ([(b0,87),(b1,17),(b3,11),(b2,10),(b9,1),(b6,3),(b12,3),(b15,6),(b10,1),(b42,2),(b20,2),(b8,1),(b50,2),(b29,1),(b18,1),(b78,3),(b36,1),(b11,1),(b92,1),(b27,1),(b43,1),(b31,1),(b14,1),(b51,1),(b178,1),(b172,1),(b153,1),(b73,1),(b171,1),(b34,1),(b179,1),(b127,1),(b30,1),(b322,1),(b134,1),(b49,1),(b749,1),(b96,1),(b346,1),(b186,1),(b837,1),(b831,1),(b838,1),(b236,1),(b839,1),(b840,1),(b613,1),(b89,1),(b751,1),(b452,1),(b646,1)],8),
    ([(b0,188),(b1,18),(b3,14),(b2,13),(b9,7),(b6,7),(b12,5),(b15,4),(b10,3),(b42,3),(b4,2),(b20,2),(b35,1),(b50,1),(b29,2),(b36,1),(b11,1),(b53,1),(b92,1),(b43,1),(b31,1),(b77,1),(b57,1),(b172,1),(b56,1),(b259,1),(b71,1),(b179,1),(b48,1),(b164,1),(b45,1),(b274,1),(b46,1),(b273,1),(b326,1),(b72,1),(b187,1),(b346,1),(b841,1),(b752,1),(b614,1),(b275,1),(b329,1),(b90,1),(b457,1),(b766,1)],8),
    ([(b0,71),(b1,30),(b3,8),(b2,20),(b9,3),(b6,3),(b12,4),(b15,4),(b10,2),(b42,1),(b4,2),(b20,1),(b35,1),(b8,1),(b50,1),(b100,1),(b17,1),(b29,2),(b32,1),(b18,2),(b78,1),(b53,1),(b43,1),(b5,1),(b16,2),(b51,1),(b178,1),(b23,1),(b56,1),(b182,1),(b73,1),(b34,1),(b25,1),(b65,1),(b47,1),(b213,1),(b91,1),(b105,2),(b188,1),(b158,1),(b636,1),(b63,1),(b209,1),(b407,1),(b278,1),(b327,1),(b231,1),(b467,1),(b19,1),(b160,1),(b233,1),(b845,1),(b852,1)],8),
    ([(b0,89),(b1,25),(b3,11),(b2,13),(b9,3),(b6,5),(b12,3),(b15,6),(b10,2),(b42,3),(b4,3),(b20,2),(b35,1),(b21,2),(b17,1),(b29,1),(b18,1),(b78,1),(b36,1),(b11,1),(b92,1),(b27,2),(b16,1),(b98,1),(b172,1),(b229,1),(b33,1),(b68,1),(b34,1),(b173,1),(b234,1),(b235,1),(b211,1),(b45,1),(b161,1),(b168,1),(b105,1),(b853,1),(b28,1),(b376,1),(b49,1),(b474,1),(b63,1),(b22,1),(b162,1),(b175,1),(b225,1),(b422,1),(b854,1),(b423,1),(b856,1),(b862,1)],8),
    ([(b0,85),(b1,31),(b3,10),(b2,11),(b9,6),(b6,4),(b12,2),(b15,6),(b10,1),(b42,3),(b4,4),(b20,4),(b35,1),(b50,2),(b17,4),(b29,1),(b18,1),(b78,1),(b36,2),(b53,1),(b43,1),(b5,1),(b67,1),(b16,1),(b77,1),(b14,1),(b23,1),(b68,1),(b34,1),(b137,1),(b213,1),(b127,1),(b210,1),(b30,1),(b332,1),(b48,1),(b157,1),(b274,1),(b105,1),(b343,1),(b163,1),(b177,1),(b863,1),(b63,1),(b159,1),(b228,1),(b275,1),(b864,1),(b90,1),(b89,1),(b715,1),(b871,1)],8),
    ([(b0,92),(b1,19),(b3,16),(b2,6),(b9,6),(b6,3),(b12,3),(b15,6),(b4,1),(b20,1),(b35,2),(b8,3),(b21,1),(b78,2),(b36,1),(b40,1),(b67,1),(b31,1),(b103,1),(b58,1),(b51,1),(b172,1),(b229,1),(b68,1),(b73,1),(b65,1),(b179,2),(b213,1),(b79,1),(b164,1),(b91,1),(b274,1),(b511,1),(b80,1),(b230,1),(b278,1),(b872,1),(b479,1),(b873,1),(b874,1),(b183,1),(b236,1),(b720,1),(b275,1),(b90,1),(b82,1),(b330,1),(b458,1),(b331,1),(b878,1)],8),
    ([(b0,96),(b1,42),(b3,10),(b2,11),(b9,9),(b6,3),(b12,2),(b15,3),(b10,2),(b42,3),(b4,1),(b20,1),(b35,1),(b8,4),(b50,1),(b17,3),(b36,1),(b11,1),(b53,1),(b92,2),(b57,1),(b178,1),(b23,1),(b229,1),(b33,1),(b69,1),(b34,1),(b179,1),(b91,1),(b274,1),(b166,1),(b281,1),(b880,1),(b63,1),(b881,1),(b333,1),(b278,1),(b236,1),(b744,1),(b275,1),(b452,1),(b108,1),(b335,1),(b886,1),(b410,1)],8)]
    301 249955128730373024447346685491714577186033577921202269142941862968458911513701027397407672607653127955735178122558911283411789741769108339750481973810731756651929561093379884670398964729987449568546178183029495576945229824000000000000 311 244566881029823927559085869587735664608469747513314600604135026825902538902744805520335713669186287217148851192690689312048772782360702252421493705595007363634169284600583064620376618158920141224766067515531046668560803168969031680000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass311 : Run 311 244566881029823927559085869587735664608469747513314600604135026825902538902744805520335713669186287217148851192690689312048772782360702252421493705595007363634169284600583064620376618158920141224766067515531046668560803168969031680000000000000 321 193670232413086497626076641681782669451643319983000073969326878475382842257147960666634358924218594725718479844564042684077443212066626720929271260942397506274045926331570832028766706735997604128591956290954916496036838343577633411826998661087232000000 :=
  sound [
    ([(b0,112),(b1,27),(b3,13),(b2,9),(b9,3),(b6,2),(b12,2),(b15,3),(b10,1),(b4,1),(b35,2),(b8,1),(b21,1),(b50,1),(b32,1),(b78,1),(b36,1),(b92,2),(b51,2),(b55,1),(b68,1),(b73,1),(b243,1),(b213,1),(b79,2),(b305,1),(b713,1),(b306,1),(b265,1),(b13,1),(b238,1),(b482,1),(b278,1),(b533,1),(b338,1),(b237,1),(b457,1),(b330,1),(b887,1),(b413,1),(b819,1),(b489,1)],8),
    ([(b0,83),(b1,33),(b3,3),(b2,5),(b9,5),(b15,2),(b10,1),(b42,2),(b35,1),(b21,1),(b50,2),(b100,1),(b17,2),(b29,1),(b78,1),(b5,2),(b103,1),(b57,1),(b14,1),(b51,1),(b178,1),(b229,1),(b73,1),(b71,1),(b388,1),(b223,1),(b30,1),(b274,1),(b168,1),(b343,1),(b28,1),(b281,1),(b543,1),(b74,1),(b888,1),(b238,1),(b415,1),(b333,1),(b522,1),(b139,1),(b889,1),(b890,1),(b467,1),(b241,1),(b891,1),(b418,1),(b893,1),(b492,1),(b494,1),(b896,1),(b824,1)],8),
    ([(b0,96),(b1,35),(b3,11),(b2,11),(b9,2),(b6,6),(b12,2),(b15,5),(b42,4),(b4,1),(b20,1),(b8,3),(b21,1),(b50,2),(b29,1),(b36,1),(b53,2),(b92,1),(b40,1),(b27,1),(b43,1),(b5,2),(b31,1),(b23,2),(b56,1),(b153,1),(b75,1),(b24,1),(b182,1),(b73,1),(b25,1),(b289,1),(b179,1),(b79,1),(b76,1),(b30,1),(b897,1),(b898,1),(b436,1),(b306,1),(b135,1),(b41,1),(b474,1),(b525,1),(b64,2),(b495,1),(b496,1),(b437,1),(b899,1),(b136,1),(b827,1),(b901,1),(b830,1),(b903,1)],8),
    ([(b0,88),(b1,41),(b3,16),(b2,13),(b9,7),(b6,10),(b12,5),(b15,6),(b10,2),(b42,2),(b4,3),(b20,2),(b35,2),(b8,2),(b21,1),(b17,1),(b32,1),(b18,2),(b5,2),(b31,2),(b51,1),(b73,1),(b171,1),(b243,1),(b179,1),(b48,1),(b138,1),(b46,1),(b208,1),(b439,1),(b242,1),(b64,1),(b482,1),(b904,1),(b905,1),(b834,1),(b643,1),(b545,1),(b167,1),(b908,1),(b489,1)],8),
    ([(b0,55),(b1,20),(b3,6),(b2,9),(b9,1),(b6,5),(b10,1),(b42,1),(b4,2),(b20,2),(b35,1),(b8,2),(b21,1),(b50,2),(b17,1),(b29,2),(b18,1),(b78,1),(b154,1),(b40,1),(b43,1),(b77,1),(b69,1),(b73,1),(b243,1),(b47,2),(b179,1),(b520,1),(b127,1),(b647,1),(b223,1),(b30,1),(b447,1),(b157,1),(b274,1),(b168,1),(b500,1),(b105,1),(b28,1),(b440,1),(b281,1),(b49,1),(b909,1),(b63,1),(b64,1),(b209,1),(b549,1),(b911,1),(b815,1),(b912,1),(b275,1),(b840,1),(b189,1),(b170,1),(b452,1),(b492,1),(b494,1),(b774,1)],8),
    ([(b0,175),(b1,35),(b3,17),(b2,11),(b9,4),(b6,3),(b12,4),(b15,3),(b42,3),(b4,5),(b20,3),(b35,1),(b8,3),(b50,3),(b17,2),(b29,1),(b78,2),(b36,1),(b53,1),(b43,1),(b5,1),(b31,1),(b77,1),(b57,1),(b178,1),(b112,1),(b153,1),(b75,1),(b68,1),(b69,1),(b38,1),(b34,1),(b179,1),(b79,1),(b173,1),(b211,1),(b30,1),(b157,1),(b45,1),(b384,1),(b28,1),(b74,1),(b495,1),(b496,1),(b278,1),(b139,1),(b190,1),(b189,1),(b457,1),(b109,1)],8),
    ([(b0,101),(b1,35),(b3,16),(b2,15),(b9,2),(b6,4),(b12,4),(b15,9),(b10,3),(b42,1),(b4,2),(b20,2),(b35,3),(b8,2),(b17,1),(b32,1),(b18,1),(b78,2),(b36,1),(b11,1),(b53,1),(b67,1),(b31,2),(b51,2),(b55,1),(b24,2),(b182,1),(b34,1),(b259,1),(b71,1),(b179,1),(b213,1),(b76,1),(b30,1),(b45,1),(b46,1),(b168,1),(b110,1),(b72,1),(b13,1),(b780,1),(b111,1),(b190,1),(b225,1),(b467,1),(b913,1),(b643,1),(b914,1),(b766,1),(b916,1)],8),
    ([(b0,61),(b1,33),(b3,13),(b2,13),(b9,3),(b6,2),(b12,2),(b15,4),(b10,2),(b42,3),(b4,1),(b20,3),(b35,1),(b8,2),(b21,1),(b50,1),(b100,1),(b17,1),(b29,2),(b18,2),(b78,1),(b36,2),(b92,1),(b40,1),(b31,1),(b103,1),(b16,2),(b14,1),(b23,1),(b229,1),(b112,1),(b73,1),(b34,1),(b65,1),(b47,1),(b179,2),(b647,1),(b447,1),(b157,1),(b46,1),(b105,1),(b113,1),(b260,1),(b114,1),(b180,1),(b757,1),(b474,1),(b434,1),(b917,1),(b435,1),(b407,1),(b181,1),(b183,1),(b52,1),(b228,1),(b225,1),(b918,1),(b37,1),(b710,1),(b920,1),(b643,1),(b452,1)],8),
    ([(b0,128),(b1,34),(b3,18),(b2,11),(b9,5),(b6,2),(b12,1),(b15,6),(b10,2),(b42,2),(b4,3),(b20,1),(b50,1),(b100,1),(b17,2),(b29,1),(b18,1),(b78,2),(b36,1),(b92,1),(b43,1),(b31,1),(b103,1),(b16,1),(b178,1),(b73,2),(b34,1),(b65,2),(b47,1),(b213,1),(b647,1),(b388,1),(b759,1),(b447,1),(b48,1),(b157,1),(b428,1),(b161,1),(b105,2),(b921,1),(b898,1),(b28,1),(b436,1),(b49,1),(b135,1),(b63,1),(b230,1),(b139,1),(b136,1),(b228,1),(b744,1),(b457,1),(b142,1),(b108,1)],8),
    ([(b0,116),(b1,38),(b3,10),(b2,9),(b9,3),(b6,8),(b12,2),(b15,8),(b10,2),(b20,4),(b8,6),(b21,1),(b50,1),(b100,1),(b17,1),(b29,1),(b32,1),(b18,1),(b78,2),(b36,1),(b53,1),(b27,1),(b51,1),(b178,1),(b229,1),(b24,1),(b68,1),(b79,1),(b30,1),(b274,1),(b138,1),(b247,1),(b28,1),(b713,1),(b923,1),(b753,1),(b80,1),(b230,1),(b275,1),(b467,1),(b854,1),(b82,1),(b144,1),(b754,1),(b611,1),(b925,1)],8)]
    311 244566881029823927559085869587735664608469747513314600604135026825902538902744805520335713669186287217148851192690689312048772782360702252421493705595007363634169284600583064620376618158920141224766067515531046668560803168969031680000000000000 321 193670232413086497626076641681782669451643319983000073969326878475382842257147960666634358924218594725718479844564042684077443212066626720929271260942397506274045926331570832028766706735997604128591956290954916496036838343577633411826998661087232000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass321 : Run 321 193670232413086497626076641681782669451643319983000073969326878475382842257147960666634358924218594725718479844564042684077443212066626720929271260942397506274045926331570832028766706735997604128591956290954916496036838343577633411826998661087232000000 331 181546556275513446614451981963510926172338952446997604972828550088608349592991169243622715427394862257532893212925474576173010129373535712622391926993843014237158974602643528288852324803470132890097369264351687618675430779145529140610887542688972800000000000000 :=
  sound [
    ([(b0,87),(b1,34),(b3,6),(b2,12),(b9,4),(b6,5),(b12,1),(b10,1),(b42,1),(b4,1),(b20,1),(b35,1),(b8,4),(b50,1),(b17,3),(b18,1),(b78,2),(b5,2),(b31,1),(b178,2),(b73,1),(b171,1),(b34,1),(b65,1),(b173,1),(b211,1),(b30,1),(b565,1),(b474,1),(b74,1),(b863,1),(b511,1),(b926,1),(b831,2),(b838,1),(b7,1),(b278,1),(b927,1),(b147,1),(b755,1),(b832,1),(b152,1),(b928,1),(b613,1),(b89,1),(b248,1),(b330,1),(b931,1),(b836,1),(b934,1)],8),
    ([(b0,84),(b1,23),(b3,8),(b2,12),(b9,5),(b6,3),(b12,2),(b15,3),(b10,5),(b42,1),(b4,3),(b20,1),(b35,3),(b8,1),(b50,1),(b17,1),(b29,1),(b32,1),(b18,1),(b36,1),(b11,2),(b92,1),(b67,1),(b31,1),(b77,3),(b57,1),(b172,1),(b153,1),(b303,1),(b259,1),(b71,1),(b179,1),(b76,1),(b45,1),(b28,1),(b265,1),(b935,1),(b72,1),(b937,1),(b13,1),(b64,1),(b837,1),(b333,1),(b139,1),(b614,1),(b939,1),(b940,1),(b839,1),(b252,1),(b90,1),(b237,1),(b611,1),(b766,1),(b403,1),(b943,1)],8),
    ([(b0,93),(b1,31),(b3,13),(b2,15),(b9,2),(b6,7),(b12,5),(b15,8),(b10,5),(b42,3),(b4,3),(b20,4),(b35,2),(b100,1),(b17,1),(b32,1),(b18,1),(b78,2),(b53,1),(b92,1),(b16,1),(b14,1),(b51,1),(b178,1),(b23,1),(b24,1),(b69,1),(b73,1),(b259,1),(b65,1),(b30,1),(b91,1),(b404,1),(b273,1),(b168,1),(b306,1),(b841,1),(b379,1),(b364,1),(b407,1),(b945,1),(b406,1),(b37,1),(b613,1),(b241,1),(b403,1),(b947,1),(b669,1)],8),
    ([(b0,114),(b1,24),(b3,14),(b2,13),(b9,5),(b6,7),(b12,6),(b15,2),(b10,2),(b42,1),(b4,2),(b20,2),(b35,2),(b8,2),(b100,2),(b32,1),(b78,1),(b36,1),(b92,2),(b27,1),(b5,2),(b67,1),(b31,1),(b172,1),(b229,1),(b56,1),(b303,1),(b73,1),(b213,1),(b388,1),(b380,1),(b211,1),(b404,1),(b161,1),(b708,1),(b114,1),(b281,1),(b370,1),(b83,1),(b511,1),(b84,1),(b679,1),(b949,1),(b327,1),(b139,1),(b614,1),(b927,1),(b406,1),(b710,1),(b86,1),(b458,1),(b683,1),(b686,1)],8),
    ([(b0,79),(b1,30),(b3,10),(b2,16),(b9,7),(b6,1),(b12,3),(b15,2),(b10,3),(b42,2),(b4,3),(b20,5),(b21,1),(b50,1),(b17,2),(b29,2),(b32,3),(b78,2),(b11,1),(b53,1),(b43,1),(b5,1),(b67,2),(b57,1),(b51,1),(b172,1),(b229,2),(b24,1),(b69,1),(b34,1),(b65,1),(b79,1),(b210,1),(b692,1),(b48,1),(b157,1),(b105,1),(b281,1),(b636,1),(b937,1),(b421,1),(b238,1),(b63,1),(b64,1),(b283,1),(b327,1),(b694,1),(b347,1),(b697,1),(b54,1),(b286,1),(b88,1),(b350,1),(b705,1),(b354,1)],8),
    ([(b0,107),(b1,40),(b3,12),(b2,15),(b9,2),(b6,6),(b12,2),(b15,4),(b10,3),(b42,2),(b4,4),(b20,3),(b35,1),(b8,4),(b21,1),(b50,1),(b17,1),(b29,3),(b78,1),(b36,2),(b11,2),(b53,2),(b5,1),(b324,1),(b16,1),(b172,1),(b55,1),(b153,1),(b24,1),(b68,1),(b69,1),(b182,1),(b264,1),(b289,1),(b79,1),(b45,1),(b267,1),(b209,1),(b355,1),(b707,1),(b534,1),(b728,1),(b222,1),(b422,1),(b356,1),(b423,1),(b330,1),(b539,1),(b529,1),(b358,1)],8),
    ([(b0,82),(b1,26),(b3,16),(b2,5),(b9,6),(b6,6),(b12,4),(b15,8),(b10,1),(b4,1),(b20,1),(b8,1),(b21,1),(b50,1),(b29,1),(b18,1),(b36,1),(b53,2),(b27,1),(b31,1),(b16,1),(b57,1),(b112,1),(b73,1),(b125,1),(b137,1),(b65,1),(b127,1),(b388,1),(b76,1),(b211,1),(b105,1),(b114,1),(b242,1),(b363,1),(b364,1),(b732,1),(b333,1),(b479,1),(b224,1),(b244,1),(b710,1),(b950,1),(b19,1),(b951,1),(b952,1),(b237,1),(b167,1),(b366,1),(b547,1),(b441,1),(b530,1),(b953,1)],8),
    ([(b0,86),(b1,29),(b3,8),(b2,5),(b9,6),(b6,3),(b12,3),(b15,5),(b10,3),(b42,1),(b20,1),(b8,2),(b21,1),(b154,1),(b27,1),(b5,1),(b67,1),(b103,1),(b57,1),(b33,1),(b243,1),(b65,1),(b179,1),(b173,1),(b211,1),(b48,1),(b46,1),(b306,1),(b369,1),(b370,1),(b143,1),(b227,1),(b242,1),(b442,1),(b954,1),(b292,1),(b22,1),(b374,1),(b246,1),(b927,1),(b443,1),(b236,1),(b225,1),(b955,1),(b956,1),(b241,1),(b957,1),(b170,1),(b167,1),(b552,1),(b532,1),(b452,1),(b621,1)],8),
    ([(b0,97),(b1,26),(b3,23),(b2,16),(b9,8),(b6,1),(b12,4),(b15,4),(b10,4),(b42,3),(b4,3),(b35,1),(b8,3),(b50,2),(b100,1),(b17,1),(b78,1),(b11,1),(b92,1),(b27,2),(b5,2),(b67,1),(b57,1),(b23,1),(b56,1),(b75,1),(b69,1),(b243,1),(b289,1),(b47,1),(b157,1),(b45,1),(b293,1),(b168,1),(b276,1),(b129,1),(b376,1),(b130,1),(b937,1),(b445,1),(b424,1),(b131,1),(b554,1),(b958,1),(b535,1),(b228,1),(b236,1),(b959,1),(b170,1),(b457,1),(b427,1),(b624,1)],8),
    ([(b0,94),(b1,29),(b3,16),(b2,10),(b9,8),(b6,5),(b12,2),(b15,4),(b10,1),(b42,1),(b4,3),(b20,2),(b8,1),(b50,2),(b32,1),(b78,1),(b36,1),(b11,1),(b92,2),(b27,1),(b5,1),(b31,1),(b16,1),(b14,1),(b182,1),(b171,1),(b217,1),(b179,1),(b213,1),(b173,1),(b332,1),(b48,1),(b45,1),(b46,1),(b105,1),(b429,1),(b564,1),(b130,1),(b133,1),(b64,1),(b292,1),(b433,1),(b230,1),(b534,1),(b960,1),(b225,1),(b467,1),(b308,1),(b961,1),(b438,1),(b626,1),(b539,1),(b962,1),(b116,1)],8)]
    321 193670232413086497626076641681782669451643319983000073969326878475382842257147960666634358924218594725718479844564042684077443212066626720929271260942397506274045926331570832028766706735997604128591956290954916496036838343577633411826998661087232000000 331 181546556275513446614451981963510926172338952446997604972828550088608349592991169243622715427394862257532893212925474576173010129373535712622391926993843014237158974602643528288852324803470132890097369264351687618675430779145529140610887542688972800000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass331 : Run 331 181546556275513446614451981963510926172338952446997604972828550088608349592991169243622715427394862257532893212925474576173010129373535712622391926993843014237158974602643528288852324803470132890097369264351687618675430779145529140610887542688972800000000000000 341 150645722123875510408288250078603455065131681701852379096828070754736450674034674570647385066826196106324759254883634703654588780476150947199657774841366868338639876359228251443727592733833678264041125643308371724484759083077994781114216424027455488000000000000000000000 :=
  sound [
    ([(b0,80),(b1,22),(b3,14),(b2,10),(b9,7),(b6,3),(b15,8),(b10,1),(b42,1),(b4,3),(b20,1),(b35,2),(b8,3),(b21,1),(b17,2),(b29,1),(b18,2),(b27,2),(b16,1),(b77,2),(b98,1),(b178,1),(b229,1),(b153,1),(b69,2),(b73,1),(b47,1),(b179,2),(b76,1),(b46,1),(b293,1),(b168,1),(b105,1),(b326,1),(b440,1),(b420,1),(b376,1),(b474,1),(b238,1),(b131,1),(b628,1),(b310,1),(b963,1),(b228,1),(b964,1),(b329,1),(b26,1),(b438,1),(b547,1),(b739,1),(b452,1),(b742,1),(b122,1)],8),
    ([(b0,114),(b1,24),(b3,17),(b2,7),(b9,4),(b6,4),(b12,2),(b15,6),(b10,1),(b4,1),(b20,3),(b35,1),(b21,2),(b50,1),(b17,1),(b29,1),(b32,1),(b18,2),(b36,1),(b53,1),(b5,1),(b31,1),(b14,1),(b51,1),(b182,1),(b38,1),(b47,1),(b223,1),(b211,1),(b332,1),(b46,1),(b326,1),(b440,1),(b281,1),(b636,1),(b49,1),(b133,1),(b464,1),(b209,1),(b123,1),(b407,1),(b230,1),(b550,1),(b927,1),(b965,1),(b744,1),(b465,1),(b19,1),(b329,1),(b745,1),(b124,1),(b457,1),(b552,1),(b472,1),(b748,1),(b196,1)],8),
    ([(b0,95),(b1,23),(b3,16),(b2,15),(b9,6),(b6,3),(b12,2),(b15,5),(b10,2),(b4,3),(b20,1),(b8,2),(b21,2),(b50,1),(b17,1),(b29,2),(b18,2),(b5,1),(b67,1),(b31,1),(b98,1),(b112,1),(b153,1),(b182,1),(b38,1),(b73,1),(b125,1),(b47,1),(b79,1),(b211,1),(b274,1),(b126,1),(b161,1),(b168,1),(b114,1),(b473,1),(b713,1),(b49,1),(b749,1),(b937,1),(b13,1),(b780,1),(b553,1),(b554,1),(b283,1),(b475,1),(b22,1),(b347,1),(b183,1),(b275,1),(b467,1),(b54,1),(b286,1),(b202,1),(b350,1),(b751,1),(b354,1)],8),
    ([(b0,109),(b1,43),(b3,15),(b2,14),(b9,4),(b6,4),(b12,5),(b15,5),(b10,4),(b42,4),(b4,2),(b20,2),(b35,2),(b8,1),(b21,1),(b50,1),(b100,1),(b17,1),(b18,1),(b78,1),(b36,1),(b11,1),(b53,1),(b5,1),(b67,1),(b16,1),(b14,1),(b178,1),(b172,1),(b55,1),(b23,1),(b33,1),(b24,1),(b182,1),(b73,1),(b289,1),(b179,1),(b48,1),(b164,1),(b157,1),(b165,1),(b114,1),(b564,1),(b49,1),(b474,1),(b207,1),(b478,1),(b752,1),(b379,1),(b355,1),(b278,1),(b236,1),(b115,1),(b710,1),(b356,1),(b967,1),(b452,1),(b358,1)],8),
    ([(b0,99),(b1,34),(b3,12),(b2,17),(b9,12),(b6,4),(b12,3),(b15,5),(b10,2),(b4,3),(b20,1),(b35,3),(b8,2),(b21,1),(b50,1),(b29,2),(b78,1),(b11,1),(b53,1),(b92,1),(b5,1),(b103,1),(b178,1),(b112,1),(b153,1),(b73,1),(b171,1),(b34,2),(b25,1),(b125,1),(b65,1),(b380,1),(b48,1),(b141,1),(b45,1),(b191,1),(b921,1),(b776,1),(b281,1),(b74,1),(b968,1),(b192,1),(b13,1),(b97,1),(b363,1),(b969,1),(b483,1),(b183,1),(b419,1),(b193,1),(b308,1),(b970,1),(b545,1),(b457,1),(b972,1),(b366,1)],8),
    ([(b0,103),(b1,46),(b3,10),(b2,18),(b9,4),(b6,5),(b15,6),(b10,2),(b42,5),(b4,3),(b20,2),(b35,1),(b8,2),(b21,1),(b32,1),(b78,1),(b154,1),(b40,1),(b5,1),(b67,1),(b77,1),(b14,1),(b178,1),(b392,1),(b34,1),(b490,1),(b79,1),(b76,1),(b48,1),(b157,1),(b404,1),(b456,1),(b134,1),(b28,2),(b420,1),(b369,1),(b49,1),(b143,1),(b973,1),(b393,1),(b95,1),(b974,1),(b310,1),(b549,1),(b711,1),(b374,1),(b183,1),(b194,1),(b975,1),(b467,1),(b712,1),(b441,1),(b611,1),(b976,1)],8),
    ([(b0,98),(b1,36),(b3,18),(b2,9),(b9,2),(b6,5),(b12,4),(b15,1),(b10,2),(b42,1),(b4,1),(b20,1),(b8,1),(b50,2),(b100,1),(b17,1),(b29,2),(b32,1),(b78,3),(b36,1),(b27,1),(b77,2),(b178,2),(b69,1),(b520,1),(b173,1),(b388,1),(b157,1),(b274,1),(b397,1),(b555,1),(b268,1),(b376,1),(b474,1),(b96,1),(b44,1),(b13,1),(b442,1),(b393,1),(b195,1),(b7,1),(b977,1),(b978,1),(b443,1),(b275,1),(b90,1),(b613,1),(b979,1),(b980,1),(b330,1),(b982,1),(b985,1),(b986,1),(b991,1)],8),
    ([(b0,91),(b1,27),(b3,13),(b2,17),(b9,6),(b6,6),(b12,6),(b15,6),(b10,1),(b4,4),(b21,1),(b17,1),(b29,1),(b18,1),(b78,2),(b11,2),(b154,1),(b77,1),(b57,1),(b14,2),(b178,2),(b23,1),(b174,1),(b25,1),(b179,1),(b85,1),(b91,1),(b897,1),(b45,1),(b245,1),(b397,1),(b74,1),(b346,1),(b992,1),(b197,1),(b993,1),(b753,1),(b407,1),(b333,1),(b278,1),(b614,1),(b994,1),(b225,1),(b995,1),(b536,1),(b39,1),(b997,1),(b998,1),(b754,1),(b999,1),(b1003,1),(b542,1)],8),
    ([(b0,113),(b1,31),(b3,13),(b2,13),(b9,4),(b6,6),(b12,4),(b15,3),(b10,1),(b42,3),(b4,3),(b20,3),(b35,3),(b8,3),(b21,1),(b78,1),(b92,2),(b77,1),(b56,1),(b204,1),(b127,1),(b388,1),(b76,1),(b30,1),(b428,1),(b274,1),(b161,1),(b397,1),(b134,1),(b28,1),(b306,1),(b416,1),(b41,1),(b1004,1),(b364,1),(b522,1),(b479,1),(b139,1),(b806,1),(b1005,1),(b228,1),(b236,1),(b275,1),(b755,1),(b975,1),(b544,1),(b54,1),(b1006,1),(b1007,1),(b1009,1),(b94,1),(b167,1),(b705,1)],8),
    ([(b0,106),(b1,34),(b3,15),(b2,6),(b9,5),(b6,6),(b12,2),(b15,5),(b10,1),(b42,5),(b20,2),(b35,1),(b8,1),(b18,1),(b78,1),(b36,1),(b11,1),(b92,1),(b27,1),(b43,1),(b5,1),(b31,2),(b103,1),(b16,1),(b51,1),(b172,1),(b55,1),(b153,1),(b33,1),(b24,1),(b213,1),(b388,1),(b30,1),(b332,1),(b168,1),(b105,1),(b439,1),(b401,1),(b1010,1),(b370,1),(b525,1),(b1011,1),(b13,1),(b238,1),(b63,1),(b64,1),(b548,1),(b230,1),(b278,1),(b707,1),(b139,1),(b978,1),(b145,1),(b225,1),(b93,1),(b26,1),(b149,1),(b170,1),(b167,1),(b458,1),(b1015,1)],8)]
    331 181546556275513446614451981963510926172338952446997604972828550088608349592991169243622715427394862257532893212925474576173010129373535712622391926993843014237158974602643528288852324803470132890097369264351687618675430779145529140610887542688972800000000000000 341 150645722123875510408288250078603455065131681701852379096828070754736450674034674570647385066826196106324759254883634703654588780476150947199657774841366868338639876359228251443727592733833678264041125643308371724484759083077994781114216424027455488000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass341 : Run 341 150645722123875510408288250078603455065131681701852379096828070754736450674034674570647385066826196106324759254883634703654588780476150947199657774841366868338639876359228251443727592733833678264041125643308371724484759083077994781114216424027455488000000000000000000000 351 171654566856453283763689765699739867336863381834881988278228245115567155832852936730561513610175645883676271043882770908187987166440510392277907212904932618543877210452294035348953638819960897468196221461778398728652680705031298873803914417780380750250560498696192000000000000000 :=
  sound [
    ([(b0,127),(b1,33),(b3,21),(b2,15),(b9,10),(b6,8),(b12,2),(b15,6),(b10,1),(b42,2),(b4,1),(b20,3),(b35,1),(b8,3),(b21,2),(b17,1),(b29,2),(b32,1),(b18,1),(b36,1),(b53,1),(b154,1),(b5,1),(b31,1),(b57,1),(b14,1),(b229,1),(b24,1),(b68,1),(b69,3),(b73,1),(b171,1),(b34,1),(b45,1),(b274,1),(b28,1),(b268,1),(b63,1),(b483,1),(b150,1),(b52,1),(b228,1),(b1018,1),(b170,1),(b167,1),(b611,1),(b646,1)],8),
    ([(b0,191),(b1,30),(b3,10),(b2,8),(b9,5),(b6,2),(b12,4),(b15,2),(b10,2),(b42,1),(b4,2),(b20,3),(b8,1),(b50,1),(b17,2),(b29,2),(b36,1),(b154,1),(b92,1),(b31,1),(b77,1),(b178,1),(b24,1),(b68,1),(b174,1),(b73,2),(b34,1),(b490,1),(b30,1),(b304,1),(b45,1),(b274,1),(b898,1),(b114,1),(b156,1),(b135,1),(b1019,1),(b230,1),(b1020,1),(b136,1),(b1021,1),(b115,1),(b275,1),(b710,1),(b1022,1),(b613,1),(b170,1),(b248,1),(b1023,1),(b1025,1),(b330,1),(b1029,1)],8),
    ([(b0,71),(b1,49),(b3,6),(b2,9),(b9,6),(b6,5),(b12,3),(b15,5),(b10,1),(b42,1),(b4,1),(b20,2),(b8,5),(b17,2),(b18,1),(b78,2),(b36,1),(b53,2),(b40,1),(b27,1),(b5,1),(b31,2),(b103,1),(b57,1),(b172,1),(b33,1),(b24,1),(b34,2),(b65,1),(b48,1),(b304,1),(b165,1),(b45,2),(b138,1),(b247,1),(b134,1),(b1030,1),(b333,1),(b278,1),(b1031,1),(b1032,1),(b614,1),(b115,1),(b225,1),(b422,1),(b1033,1),(b252,1),(b1036,1),(b1037,1),(b423,1),(b1025,1),(b330,1),(b967,1),(b1038,1)],8),
    ([(b0,87),(b1,35),(b3,9),(b2,20),(b9,10),(b6,4),(b12,2),(b15,5),(b10,1),(b42,1),(b20,4),(b35,1),(b8,4),(b17,2),(b29,1),(b18,2),(b53,2),(b40,1),(b27,1),(b5,1),(b103,1),(b16,1),(b77,1),(b57,1),(b14,1),(b178,1),(b75,1),(b33,1),(b34,1),(b25,1),(b259,1),(b137,1),(b65,1),(b173,1),(b127,2),(b157,1),(b921,1),(b306,1),(b776,1),(b74,1),(b973,1),(b242,1),(b95,1),(b283,1),(b333,1),(b1039,1),(b139,1),(b175,1),(b228,2),(b236,1),(b737,1),(b1040,1),(b286,1),(b1037,1),(b1043,1),(b1046,1)],8),
    ([(b0,89),(b1,42),(b3,13),(b2,11),(b9,6),(b6,7),(b12,2),(b15,4),(b10,2),(b42,3),(b4,3),(b20,1),(b35,1),(b21,2),(b100,2),(b29,1),(b32,2),(b18,1),(b78,2),(b36,1),(b11,1),(b53,1),(b92,1),(b5,3),(b56,1),(b24,1),(b182,1),(b73,2),(b243,1),(b259,1),(b289,1),(b71,1),(b223,1),(b76,1),(b235,1),(b702,1),(b45,1),(b46,1),(b306,1),(b49,1),(b72,1),(b96,1),(b177,1),(b242,1),(b511,1),(b63,1),(b1020,1),(b183,1),(b1047,1),(b1040,1),(b643,1),(b1023,1),(b237,1),(b1050,1),(b1051,1),(b766,1),(b856,1)],8),
    ([(b0,87),(b1,41),(b3,9),(b2,13),(b9,4),(b6,4),(b12,6),(b15,4),(b10,1),(b42,2),(b4,1),(b20,3),(b8,5),(b21,1),(b50,2),(b100,1),(b17,1),(b18,1),(b78,1),(b11,1),(b5,1),(b16,3),(b58,1),(b51,1),(b178,1),(b23,1),(b153,1),(b68,1),(b73,1),(b243,1),(b34,1),(b65,1),(b47,1),(b213,1),(b79,1),(b647,1),(b388,1),(b447,1),(b157,1),(b247,1),(b105,1),(b343,1),(b268,1),(b1030,1),(b421,1),(b186,1),(b407,1),(b327,1),(b1031,1),(b139,1),(b159,1),(b1052,1),(b236,1),(b1053,1),(b1047,1),(b864,1),(b241,1),(b1054,1),(b715,1),(b819,1)],8),
    ([(b0,121),(b1,25),(b3,18),(b2,7),(b9,6),(b6,5),(b12,1),(b15,7),(b10,4),(b42,2),(b4,2),(b20,3),(b8,1),(b21,1),(b50,1),(b29,1),(b32,1),(b78,1),(b36,1),(b11,1),(b92,1),(b40,1),(b27,1),(b43,1),(b31,1),(b103,2),(b16,1),(b172,1),(b229,1),(b56,1),(b75,1),(b24,1),(b174,1),(b217,1),(b259,1),(b65,1),(b71,1),(b179,1),(b127,1),(b235,1),(b30,1),(b157,1),(b897,1),(b45,1),(b161,1),(b208,1),(b105,2),(b28,1),(b72,1),(b909,1),(b187,1),(b13,1),(b63,1),(b872,1),(b1052,1),(b183,1),(b720,1),(b189,1),(b1057,1),(b705,1),(b766,1),(b824,1)],8),
    ([(b0,114),(b1,48),(b3,16),(b2,7),(b9,5),(b6,4),(b12,2),(b15,4),(b10,4),(b42,1),(b35,1),(b8,2),(b50,1),(b100,1),(b17,1),(b29,1),(b78,1),(b53,1),(b31,2),(b16,1),(b77,1),(b14,1),(b51,1),(b178,2),(b23,1),(b112,1),(b153,1),(b68,1),(b34,1),(b217,1),(b65,1),(b127,1),(b210,1),(b30,1),(b114,1),(b188,1),(b821,1),(b445,1),(b753,1),(b881,1),(b407,1),(b707,1),(b190,1),(b236,1),(b827,1),(b308,1),(b90,1),(b89,1),(b854,1),(b754,1),(b830,1),(b1058,1),(b341,1)],8),
    ([(b0,154),(b1,20),(b3,23),(b2,12),(b9,4),(b6,3),(b12,2),(b15,5),(b10,2),(b42,1),(b4,3),(b20,2),(b21,1),(b32,2),(b18,1),(b78,1),(b36,1),(b92,1),(b5,1),(b31,1),(b16,1),(b57,1),(b73,1),(b243,1),(b179,2),(b719,1),(b48,1),(b91,1),(b157,1),(b161,1),(b208,1),(b105,1),(b28,1),(b114,1),(b1059,1),(b863,1),(b1060,1),(b310,1),(b1061,1),(b347,1),(b183,1),(b1062,1),(b1063,1),(b755,1),(b1064,1),(b54,1),(b308,1),(b90,1),(b834,1),(b350,1),(b452,1),(b1066,1),(b354,1)],8),
    ([(b0,88),(b1,28),(b3,10),(b2,14),(b9,4),(b6,6),(b12,3),(b15,4),(b10,3),(b42,1),(b4,3),(b20,2),(b35,1),(b8,1),(b50,1),(b29,2),(b78,3),(b11,1),(b92,1),(b27,1),(b5,1),(b16,1),(b14,1),(b178,1),(b55,1),(b73,1),(b264,1),(b171,1),(b179,1),(b127,1),(b30,1),(b48,2),(b91,1),(b28,1),(b13,1),(b186,1),(b1067,1),(b310,1),(b1068,1),(b355,1),(b1069,1),(b1070,1),(b1071,1),(b744,1),(b1072,1),(b840,1),(b189,1),(b961,1),(b356,1),(b457,1),(b108,1),(b1076,1),(b403,1),(b358,1),(b1078,1)],8)]
    341 150645722123875510408288250078603455065131681701852379096828070754736450674034674570647385066826196106324759254883634703654588780476150947199657774841366868338639876359228251443727592733833678264041125643308371724484759083077994781114216424027455488000000000000000000000 351 171654566856453283763689765699739867336863381834881988278228245115567155832852936730561513610175645883676271043882770908187987166440510392277907212904932618543877210452294035348953638819960897468196221461778398728652680705031298873803914417780380750250560498696192000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass351 : Run 351 171654566856453283763689765699739867336863381834881988278228245115567155832852936730561513610175645883676271043882770908187987166440510392277907212904932618543877210452294035348953638819960897468196221461778398728652680705031298873803914417780380750250560498696192000000000000000 361 160514353316993658959183526419617893787884563326428547012852539274054952520735780543283702627667135196296662452612328422364006988351038847036494425910450735260104678804297974029155127831191611766680758540681180228090524945528961195682653088558458926724406819249329875504332800000000000000 :=
  sound [
    ([(b0,135),(b1,38),(b3,15),(b2,7),(b9,6),(b6,5),(b15,4),(b42,1),(b4,3),(b20,1),(b35,2),(b50,1),(b100,1),(b29,1),(b92,2),(b27,1),(b31,1),(b16,1),(b77,1),(b57,1),(b14,1),(b112,1),(b75,1),(b87,1),(b125,1),(b210,1),(b30,1),(b404,1),(b105,1),(b188,1),(b713,1),(b1079,1),(b376,1),(b187,1),(b74,1),(b346,1),(b13,1),(b363,1),(b382,1),(b336,1),(b190,1),(b406,1),(b467,1),(b419,1),(b167,1),(b330,1),(b340,1),(b366,1),(b1084,1),(b1088,1),(b774,1)],8),
    ([(b0,191),(b1,27),(b3,17),(b2,3),(b9,1),(b6,5),(b12,5),(b15,5),(b10,2),(b42,3),(b4,1),(b20,1),(b8,1),(b17,1),(b32,1),(b78,1),(b67,2),(b31,2),(b16,1),(b77,1),(b57,1),(b14,2),(b229,1),(b56,1),(b171,2),(b179,1),(b76,1),(b342,1),(b105,1),(b276,1),(b114,1),(b420,1),(b188,1),(b369,1),(b281,1),(b143,1),(b474,1),(b238,1),(b383,1),(b831,1),(b838,1),(b333,1),(b483,1),(b374,1),(b279,1),(b52,1),(b236,1),(b345,1),(b37,1),(b1090,1),(b1093,1),(b1094,1),(b89,1),(b170,1),(b1096,1)],8),
    ([(b0,119),(b1,33),(b3,20),(b2,17),(b9,4),(b6,3),(b12,2),(b15,7),(b42,4),(b4,2),(b20,1),(b35,1),(b21,2),(b50,2),(b17,1),(b18,1),(b78,2),(b53,1),(b92,1),(b27,1),(b43,1),(b5,1),(b77,1),(b51,2),(b172,2),(b33,1),(b24,1),(b73,1),(b243,1),(b34,1),(b490,1),(b213,1),(b79,1),(b30,1),(b759,1),(b48,1),(b304,1),(b165,1),(b45,1),(b168,1),(b28,1),(b306,1),(b376,1),(b1004,1),(b780,1),(b1097,1),(b280,1),(b522,1),(b728,1),(b348,1),(b115,1),(b90,1),(b1098,1),(b1099,1),(b1025,1),(b967,1),(b1038,1)],8),
    ([(b0,82),(b1,25),(b3,13),(b2,14),(b9,6),(b6,2),(b12,5),(b15,6),(b10,1),(b4,3),(b20,3),(b35,1),(b8,4),(b21,2),(b50,1),(b17,2),(b78,2),(b36,2),(b92,1),(b40,1),(b5,1),(b31,1),(b103,1),(b16,1),(b14,2),(b51,2),(b229,1),(b33,1),(b73,2),(b34,3),(b25,1),(b47,1),(b179,1),(b30,1),(b692,1),(b91,1),(b921,1),(b898,1),(b134,1),(b401,1),(b140,1),(b776,1),(b1100,1),(b135,1),(b525,1),(b13,1),(b445,1),(b732,1),(b945,1),(b139,1),(b136,1),(b222,1),(b975,1),(b1101,1),(b763,1),(b545,1),(b1037,1),(b1102,1),(b1046,1)],8),
    ([(b0,99),(b1,43),(b3,11),(b2,11),(b9,4),(b6,8),(b12,1),(b15,7),(b10,2),(b42,2),(b4,2),(b20,2),(b35,1),(b8,3),(b21,3),(b50,1),(b17,2),(b32,1),(b18,1),(b78,1),(b36,1),(b53,1),(b92,1),(b31,2),(b103,1),(b324,1),(b57,1),(b14,1),(b178,1),(b56,1),(b24,1),(b73,2),(b65,1),(b388,1),(b702,1),(b141,1),(b274,1),(b138,1),(b247,1),(b59,1),(b807,1),(b74,1),(b1004,1),(b549,1),(b139,1),(b978,1),(b224,1),(b236,1),(b275,1),(b419,1),(b1040,1),(b90,1),(b89,1),(b237,1),(b1050,1),(b1104,1),(b621,1)],8),
    ([(b0,107),(b1,54),(b3,22),(b2,13),(b9,4),(b6,10),(b12,3),(b15,3),(b10,4),(b4,2),(b20,3),(b35,1),(b8,3),(b21,1),(b100,1),(b17,1),(b29,3),(b18,1),(b78,1),(b53,1),(b154,1),(b92,1),(b51,2),(b392,1),(b24,1),(b34,2),(b65,1),(b289,1),(b173,1),(b76,1),(b48,2),(b91,1),(b141,1),(b247,1),(b401,1),(b420,1),(b49,1),(b227,1),(b13,1),(b445,1),(b97,1),(b393,1),(b969,1),(b711,1),(b278,1),(b1053,1),(b1047,1),(b712,1),(b90,1),(b970,1),(b241,1),(b1105,1),(b248,1),(b624,1)],8),
    ([(b0,85),(b1,34),(b3,15),(b2,8),(b9,6),(b6,5),(b12,5),(b15,5),(b10,4),(b42,3),(b4,3),(b20,3),(b35,1),(b8,1),(b50,1),(b32,1),(b18,1),(b78,1),(b92,1),(b40,1),(b27,2),(b43,1),(b67,1),(b31,1),(b103,1),(b14,1),(b51,1),(b56,1),(b34,2),(b217,1),(b65,1),(b520,1),(b388,2),(b91,1),(b897,1),(b500,1),(b105,1),(b397,1),(b140,1),(b973,1),(b13,1),(b97,1),(b393,1),(b63,1),(b95,1),(b714,1),(b382,1),(b815,1),(b1052,1),(b244,1),(b252,1),(b950,1),(b19,1),(b951,1),(b308,1),(b1106,1),(b626,1),(b717,1),(b1109,1)],8),
    ([(b0,100),(b1,43),(b3,12),(b2,13),(b9,5),(b6,8),(b12,1),(b15,6),(b10,2),(b4,1),(b20,3),(b8,2),(b100,1),(b17,1),(b32,1),(b18,1),(b53,2),(b92,1),(b40,1),(b5,1),(b31,1),(b77,1),(b14,1),(b68,1),(b69,1),(b73,1),(b171,1),(b217,1),(b259,1),(b213,1),(b79,1),(b332,1),(b141,1),(b397,1),(b134,1),(b28,1),(b420,1),(b642,1),(b718,1),(b96,1),(b383,1),(b95,1),(b628,1),(b310,1),(b80,1),(b483,1),(b22,1),(b246,1),(b236,1),(b1110,1),(b955,1),(b956,1),(b308,1),(b82,1),(b723,1),(b611,1),(b331,1),(b1113,1)],8),
    ([(b0,108),(b1,36),(b3,17),(b2,8),(b9,8),(b6,5),(b12,3),(b15,4),(b10,3),(b42,3),(b4,1),(b20,2),(b21,1),(b100,1),(b17,2),(b29,1),(b78,3),(b36,1),(b92,1),(b43,1),(b31,1),(b77,1),(b178,2),(b23,1),(b229,1),(b34,2),(b490,1),(b223,1),(b235,1),(b30,1),(b157,1),(b141,1),(b274,1),(b105,1),(b1080,1),(b96,1),(b242,1),(b97,1),(b63,1),(b969,1),(b310,1),(b958,1),(b959,1),(b275,1),(b970,1),(b613,1),(b248,1),(b726,1),(b1115,1),(b441,1),(b335,1),(b558,1),(b563,1)],8),
    ([(b0,90),(b1,35),(b3,18),(b2,11),(b9,3),(b6,5),(b12,2),(b15,6),(b10,2),(b42,2),(b4,3),(b20,1),(b50,2),(b17,1),(b29,1),(b32,1),(b78,2),(b11,1),(b53,1),(b40,1),(b27,1),(b67,1),(b31,1),(b324,1),(b16,1),(b77,1),(b153,1),(b68,1),(b243,1),(b34,1),(b289,1),(b213,1),(b305,1),(b168,1),(b105,1),(b134,1),(b973,1),(b346,1),(b442,1),(b780,1),(b95,1),(b278,1),(b1116,1),(b614,1),(b960,1),(b443,1),(b252,1),(b338,1),(b566,1),(b438,1),(b999,1),(b569,1),(b571,1),(b1003,1),(b575,1),(b583,1)],8)]
    351 171654566856453283763689765699739867336863381834881988278228245115567155832852936730561513610175645883676271043882770908187987166440510392277907212904932618543877210452294035348953638819960897468196221461778398728652680705031298873803914417780380750250560498696192000000000000000 361 160514353316993658959183526419617893787884563326428547012852539274054952520735780543283702627667135196296662452612328422364006988351038847036494425910450735260104678804297974029155127831191611766680758540681180228090524945528961195682653088558458926724406819249329875504332800000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass361 : Run 361 160514353316993658959183526419617893787884563326428547012852539274054952520735780543283702627667135196296662452612328422364006988351038847036494425910450735260104678804297974029155127831191611766680758540681180228090524945528961195682653088558458926724406819249329875504332800000000000000 371 185285005779981618609694681454774933344880013167778003505328413464962749136322135178000975521218022189671018354039804853299376748845800366104232903869594546692907629854271045017903946571763415927923788428101252244433664033471095357822714742248919250895486689240312164337624023040000000000000000000 :=
  sound [
    ([(b0,99),(b1,28),(b3,14),(b2,16),(b9,6),(b6,5),(b12,4),(b15,8),(b10,3),(b42,2),(b4,1),(b20,3),(b35,2),(b8,2),(b50,2),(b100,2),(b17,2),(b29,2),(b18,1),(b78,2),(b36,3),(b11,1),(b5,2),(b324,1),(b77,1),(b51,1),(b178,1),(b23,1),(b229,1),(b56,1),(b75,1),(b73,1),(b259,1),(b179,1),(b274,1),(b46,2),(b105,1),(b343,1),(b584,1),(b440,1),(b163,1),(b96,1),(b585,1),(b753,1),(b7,1),(b963,1),(b1005,1),(b586,1),(b275,1),(b643,1),(b1007,1),(b588,1),(b754,1),(b1117,1),(b1118,1),(b592,1)],8),
    ([(b0,96),(b1,35),(b3,13),(b2,14),(b9,4),(b6,8),(b12,1),(b15,4),(b4,3),(b20,2),(b35,3),(b8,2),(b50,3),(b100,3),(b17,1),(b29,1),(b32,1),(b18,1),(b78,1),(b11,1),(b53,2),(b154,1),(b40,1),(b43,1),(b5,1),(b31,1),(b77,1),(b51,1),(b229,1),(b392,1),(b38,1),(b71,1),(b179,1),(b647,1),(b211,1),(b447,1),(b48,1),(b164,1),(b157,1),(b593,1),(b1119,1),(b281,1),(b636,1),(b49,1),(b1010,1),(b421,1),(b393,1),(b64,1),(b711,1),(b278,1),(b534,1),(b1120,1),(b336,1),(b927,1),(b236,1),(b755,1),(b225,1),(b1121,1),(b712,1),(b1122,1),(b596,1),(b340,1),(b600,1),(b539,1)],8),
    ([(b0,116),(b1,40),(b3,21),(b2,11),(b9,4),(b6,7),(b12,4),(b15,7),(b10,3),(b42,4),(b4,2),(b20,4),(b35,2),(b8,1),(b50,2),(b100,1),(b17,1),(b29,2),(b18,1),(b78,2),(b92,1),(b67,1),(b16,1),(b23,1),(b69,1),(b182,1),(b79,1),(b388,2),(b76,1),(b157,1),(b342,1),(b46,1),(b105,1),(b397,1),(b779,1),(b636,1),(b601,1),(b74,1),(b937,1),(b242,1),(b13,1),(b393,1),(b482,1),(b139,1),(b228,1),(b603,1),(b345,1),(b419,1),(b1123,1),(b643,1),(b248,1),(b547,1),(b489,1)],8),
    ([(b0,92),(b1,26),(b3,16),(b2,7),(b9,4),(b6,6),(b12,3),(b15,5),(b10,1),(b4,2),(b20,1),(b35,1),(b8,2),(b21,2),(b50,2),(b29,2),(b18,1),(b78,2),(b36,1),(b53,1),(b154,1),(b5,1),(b14,1),(b51,2),(b24,1),(b68,1),(b243,1),(b34,1),(b47,1),(b179,1),(b647,1),(b223,1),(b76,1),(b447,1),(b168,1),(b565,1),(b397,1),(b420,1),(b281,1),(b642,1),(b13,1),(b445,1),(b511,1),(b1019,1),(b831,1),(b7,1),(b230,1),(b327,1),(b348,1),(b832,1),(b225,1),(b152,1),(b252,1),(b1124,1),(b545,1),(b952,1),(b552,1),(b330,1),(b492,1),(b494,1),(b836,1),(b953,1)],8),
    ([(b0,106),(b1,33),(b3,18),(b2,16),(b9,1),(b6,5),(b12,4),(b15,5),(b10,2),(b42,3),(b4,2),(b20,4),(b35,1),(b8,5),(b21,1),(b50,2),(b17,1),(b29,1),(b32,1),(b78,1),(b36,2),(b11,1),(b92,1),(b27,1),(b43,1),(b5,1),(b103,3),(b57,1),(b14,1),(b51,1),(b172,1),(b153,2),(b75,1),(b34,1),(b259,1),(b179,2),(b79,1),(b173,1),(b235,1),(b157,1),(b46,1),(b114,1),(b13,1),(b954,1),(b495,1),(b837,1),(b549,1),(b292,1),(b554,1),(b333,1),(b496,1),(b1126,1),(b228,1),(b839,1),(b957,1),(b167,1),(b452,1),(b108,1),(b410,1)],8),
    ([(b0,121),(b1,34),(b3,13),(b2,12),(b9,3),(b6,5),(b12,1),(b15,2),(b42,2),(b4,2),(b35,2),(b21,1),(b100,1),(b17,2),(b32,1),(b78,2),(b36,1),(b53,2),(b92,1),(b5,1),(b103,1),(b77,1),(b14,1),(b51,1),(b178,1),(b73,1),(b34,1),(b65,1),(b47,1),(b179,1),(b213,1),(b173,1),(b48,1),(b146,1),(b157,1),(b273,1),(b293,1),(b276,1),(b898,1),(b564,1),(b306,1),(b135,1),(b841,1),(b445,1),(b511,1),(b753,1),(b1127,1),(b230,1),(b534,1),(b136,1),(b744,1),(b225,1),(b170,1),(b754,1),(b457,1),(b539,1),(b413,1),(b646,1)],8),
    ([(b0,210),(b1,36),(b3,10),(b2,13),(b9,6),(b6,5),(b12,1),(b15,2),(b10,1),(b42,2),(b4,2),(b35,1),(b8,4),(b50,1),(b17,2),(b29,1),(b32,2),(b18,1),(b78,2),(b36,1),(b11,1),(b53,1),(b5,2),(b31,1),(b77,1),(b229,1),(b153,1),(b34,1),(b388,1),(b76,1),(b45,1),(b274,1),(b138,1),(b28,1),(b713,1),(b281,1),(b242,1),(b1128,1),(b415,1),(b139,1),(b228,1),(b755,1),(b467,1),(b418,1),(b547,1),(b611,1),(b403,1),(b1058,1),(b341,1)],8),
    ([(b0,127),(b1,32),(b3,8),(b2,7),(b9,1),(b6,5),(b12,1),(b15,2),(b10,3),(b42,4),(b20,1),(b8,2),(b50,1),(b17,1),(b29,1),(b78,1),(b36,1),(b53,1),(b92,1),(b43,1),(b5,1),(b16,1),(b77,1),(b178,1),(b23,1),(b24,1),(b182,1),(b243,1),(b34,1),(b79,1),(b30,1),(b404,1),(b105,1),(b41,1),(b474,1),(b1059,1),(b63,1),(b186,1),(b64,1),(b230,1),(b1129,1),(b1062,1),(b236,1),(b406,1),(b613,1),(b237,1),(b552,1),(b330,1),(b999,1),(b1066,1),(b1003,1),(b1136,1),(b1148,1)],8),
    ([(b0,110),(b1,37),(b3,12),(b2,8),(b9,4),(b6,3),(b12,4),(b15,7),(b10,1),(b42,1),(b4,2),(b8,3),(b21,1),(b50,2),(b17,1),(b32,2),(b78,2),(b36,1),(b92,1),(b40,1),(b27,1),(b5,1),(b67,1),(b31,1),(b77,1),(b57,2),(b229,1),(b24,1),(b68,1),(b69,1),(b157,1),(b304,1),(b126,1),(b168,1),(b114,1),(b187,1),(b97,1),(b554,1),(b1068,1),(b333,1),(b1069,1),(b1149,1),(b614,1),(b1005,1),(b1150,1),(b115,1),(b1022,1),(b1007,1),(b241,1),(b545,1),(b1025,1),(b632,1),(b1029,1),(b1154,1),(b1159,1)],8),
    ([(b0,84),(b1,34),(b3,10),(b2,10),(b9,6),(b6,1),(b12,5),(b15,3),(b10,1),(b4,1),(b20,3),(b8,2),(b21,1),(b50,1),(b100,1),(b29,1),(b18,1),(b78,2),(b36,2),(b11,1),(b40,2),(b27,2),(b51,1),(b56,2),(b75,1),(b34,2),(b179,1),(b48,1),(b134,1),(b188,1),(b564,1),(b306,1),(b1079,1),(b158,1),(b1010,1),(b1160,1),(b13,1),(b445,1),(b186,1),(b1162,1),(b549,1),(b1163,1),(b1032,1),(b1164,1),(b1166,1),(b225,1),(b1167,1),(b1033,1),(b1168,1),(b160,1),(b1170,1),(b1036,1),(b634,1),(b1037,1),(b1171,1),(b1172,1),(b441,1),(b1174,1),(b60,1),(b1178,1)],8)]
    361 160514353316993658959183526419617893787884563326428547012852539274054952520735780543283702627667135196296662452612328422364006988351038847036494425910450735260104678804297974029155127831191611766680758540681180228090524945528961195682653088558458926724406819249329875504332800000000000000 371 185285005779981618609694681454774933344880013167778003505328413464962749136322135178000975521218022189671018354039804853299376748845800366104232903869594546692907629854271045017903946571763415927923788428101252244433664033471095357822714742248919250895486689240312164337624023040000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass371 : Run 371 185285005779981618609694681454774933344880013167778003505328413464962749136322135178000975521218022189671018354039804853299376748845800366104232903869594546692907629854271045017903946571763415927923788428101252244433664033471095357822714742248919250895486689240312164337624023040000000000000000000 381 208859050844676589089508954392230382841349765394296240043964039687862847577082685400465193577788858712929122345972964434052046001979916506320409424669285116667697233135673079262138218247094011195160272697249066030047435144213492481987071093509285857805811073660370884640454703951506309120000000000000000000 :=
  sound [
    ([(b0,88),(b1,38),(b3,19),(b2,18),(b9,4),(b6,5),(b12,3),(b15,3),(b10,1),(b4,3),(b20,1),(b35,1),(b8,3),(b21,1),(b32,3),(b5,2),(b67,1),(b31,1),(b14,2),(b51,1),(b153,1),(b182,1),(b73,1),(b65,1),(b47,1),(b151,1),(b173,1),(b127,1),(b234,1),(b332,1),(b157,1),(b46,1),(b28,1),(b326,1),(b635,1),(b936,1),(b187,1),(b973,1),(b442,1),(b1179,1),(b95,1),(b1039,1),(b1180,1),(b344,1),(b1181,1),(b162,1),(b1182,1),(b443,1),(b228,2),(b236,1),(b37,1),(b329,1),(b1040,1),(b1183,1),(b62,1),(b330,1),(b611,1),(b669,1)],8),
    ([(b0,118),(b1,24),(b3,21),(b2,10),(b9,7),(b6,9),(b15,2),(b10,6),(b42,1),(b4,1),(b20,2),(b35,1),(b21,1),(b100,1),(b17,3),(b29,2),(b32,1),(b18,1),(b78,1),(b36,1),(b11,1),(b92,1),(b77,1),(b57,1),(b51,2),(b178,1),(b182,1),(b171,1),(b47,1),(b520,1),(b223,1),(b235,1),(b30,1),(b105,1),(b163,1),(b188,1),(b1184,1),(b267,1),(b1185,1),(b96,1),(b13,1),(b1004,1),(b64,1),(b679,1),(b831,1),(b838,1),(b333,1),(b629,1),(b1186,1),(b1047,1),(b66,1),(b613,1),(b89,1),(b1051,1),(b683,1),(b991,1),(b774,1)],8),
    ([(b0,199),(b1,30),(b3,10),(b2,10),(b9,5),(b6,2),(b12,2),(b15,3),(b10,3),(b42,3),(b4,2),(b20,2),(b21,1),(b50,1),(b17,1),(b29,3),(b78,2),(b53,1),(b154,1),(b43,1),(b5,2),(b31,1),(b103,1),(b77,1),(b14,1),(b172,1),(b153,1),(b87,1),(b69,1),(b589,1),(b630,1),(b692,1),(b164,1),(b245,1),(b326,1),(b401,1),(b306,1),(b265,1),(b1187,1),(b1019,1),(b70,1),(b209,1),(b283,1),(b1188,1),(b614,1),(b1052,1),(b183,1),(b994,1),(b37,1),(b697,1),(b329,1),(b286,1),(b90,1),(b1191,1),(b1054,1),(b330,1),(b1193,1),(b1196,1)],8),
    ([(b0,123),(b1,48),(b3,15),(b2,15),(b9,2),(b6,1),(b12,7),(b15,6),(b10,2),(b42,1),(b4,3),(b20,3),(b35,1),(b8,1),(b50,1),(b17,1),(b29,3),(b18,2),(b78,1),(b36,1),(b53,1),(b154,1),(b92,1),(b5,1),(b103,1),(b57,1),(b51,1),(b178,1),(b392,1),(b182,3),(b73,1),(b264,1),(b34,1),(b125,1),(b217,1),(b289,1),(b169,1),(b213,1),(b388,1),(b211,1),(b48,1),(b91,1),(b45,1),(b326,1),(b49,1),(b393,1),(b64,1),(b711,1),(b333,1),(b222,1),(b422,1),(b712,1),(b329,1),(b1197,1),(b1057,1),(b1198,1),(b1199,1),(b1200,1),(b1202,1),(b423,1),(b330,1),(b1204,1)],8),
    ([(b0,122),(b1,33),(b3,15),(b2,15),(b9,7),(b6,9),(b12,7),(b15,4),(b10,1),(b42,2),(b4,1),(b20,1),(b35,1),(b8,1),(b21,1),(b50,1),(b29,3),(b32,1),(b18,1),(b78,1),(b36,1),(b92,1),(b67,1),(b31,1),(b57,1),(b229,1),(b69,1),(b182,1),(b38,1),(b171,1),(b137,1),(b127,1),(b388,2),(b719,1),(b274,1),(b397,1),(b1119,1),(b28,1),(b114,1),(b306,1),(b821,1),(b49,1),(b1205,1),(b337,1),(b1206,1),(b1060,1),(b393,1),(b1207,1),(b1208,1),(b1061,1),(b1209,1),(b333,1),(b1210,1),(b483,1),(b224,1),(b825,1),(b1211,1),(b1063,1),(b275,1),(b1064,1),(b710,1),(b1213,1),(b1214,1),(b142,1),(b108,1)],8),
    ([(b0,146),(b1,42),(b3,10),(b2,13),(b9,7),(b6,8),(b12,5),(b15,2),(b10,3),(b42,1),(b4,1),(b20,1),(b35,2),(b21,2),(b50,2),(b100,2),(b17,1),(b29,2),(b53,1),(b92,1),(b43,2),(b5,1),(b16,1),(b77,2),(b57,1),(b58,1),(b14,1),(b73,1),(b171,1),(b65,1),(b490,1),(b388,1),(b30,1),(b48,1),(b105,1),(b397,1),(b898,1),(b114,1),(b1215,1),(b306,1),(b135,1),(b642,1),(b227,1),(b1187,1),(b1216,1),(b1217,1),(b1067,1),(b209,1),(b1218,1),(b483,1),(b278,1),(b99,1),(b1071,1),(b183,1),(b136,1),(b825,1),(b710,1),(b144,1),(b1219,1),(b102,1),(b1224,1)],8),
    ([(b0,112),(b1,38),(b3,8),(b2,18),(b9,4),(b6,6),(b15,5),(b10,1),(b42,4),(b4,3),(b20,1),(b35,1),(b8,1),(b21,1),(b50,1),(b17,3),(b29,1),(b18,1),(b43,1),(b5,3),(b31,1),(b77,2),(b51,1),(b178,1),(b24,1),(b73,1),(b25,1),(b217,1),(b65,1),(b490,1),(b179,1),(b79,1),(b210,1),(b235,1),(b211,1),(b104,1),(b48,1),(b138,1),(b322,1),(b105,1),(b245,1),(b188,1),(b281,1),(b1225,1),(b421,1),(b63,1),(b209,1),(b407,1),(b106,1),(b147,1),(b1226,1),(b248,1),(b330,1),(b1228,1),(b116,1),(b819,1),(b1233,1)],8),
    ([(b0,118),(b1,30),(b3,14),(b2,11),(b9,4),(b6,7),(b12,1),(b15,4),(b10,4),(b42,1),(b4,4),(b20,2),(b35,1),(b8,2),(b100,1),(b5,1),(b67,1),(b103,1),(b77,1),(b57,1),(b68,1),(b171,1),(b179,1),(b520,1),(b79,1),(b211,1),(b91,1),(b161,1),(b168,1),(b268,1),(b265,1),(b13,1),(b888,1),(b831,1),(b838,1),(b107,1),(b407,1),(b333,1),(b1234,1),(b889,1),(b890,1),(b252,1),(b545,1),(b89,1),(b891,1),(b167,1),(b1235,1),(b122,1),(b991,1),(b896,1),(b824,1),(b1240,1)],8),
    ([(b0,87),(b1,32),(b3,15),(b2,10),(b9,5),(b6,1),(b12,3),(b15,5),(b10,1),(b42,1),(b4,1),(b20,1),(b35,1),(b8,1),(b21,1),(b50,1),(b29,1),(b32,1),(b78,1),(b36,1),(b53,1),(b154,1),(b92,2),(b43,1),(b5,1),(b67,1),(b16,1),(b77,1),(b14,1),(b51,2),(b178,1),(b172,1),(b229,1),(b87,1),(b174,1),(b259,1),(b157,1),(b897,1),(b45,1),(b161,1),(b105,1),(b245,1),(b306,1),(b636,1),(b13,1),(b123,1),(b1241,1),(b549,1),(b327,1),(b899,1),(b479,1),(b1188,1),(b994,1),(b422,1),(b37,1),(b827,1),(b308,1),(b90,1),(b170,1),(b124,1),(b423,1),(b830,1),(b1193,1),(b1196,1),(b903,1),(b1246,1)],8),
    ([(b0,152),(b1,58),(b3,11),(b2,10),(b9,9),(b6,4),(b12,5),(b15,9),(b10,4),(b42,3),(b4,2),(b20,3),(b50,1),(b100,1),(b29,1),(b18,1),(b78,3),(b11,1),(b53,1),(b92,1),(b5,2),(b31,1),(b103,1),(b14,1),(b178,1),(b172,1),(b33,1),(b182,1),(b171,1),(b243,1),(b125,2),(b259,1),(b137,1),(b71,1),(b173,1),(b127,1),(b91,1),(b45,2),(b126,1),(b208,1),(b326,1),(b72,1),(b238,1),(b97,1),(b310,1),(b483,1),(b1247,1),(b329,1),(b834,1),(b1199,1),(b1202,1),(b1250,1),(b632,1),(b766,1),(b908,1)],8)]
    371 185285005779981618609694681454774933344880013167778003505328413464962749136322135178000975521218022189671018354039804853299376748845800366104232903869594546692907629854271045017903946571763415927923788428101252244433664033471095357822714742248919250895486689240312164337624023040000000000000000000 381 208859050844676589089508954392230382841349765394296240043964039687862847577082685400465193577788858712929122345972964434052046001979916506320409424669285116667697233135673079262138218247094011195160272697249066030047435144213492481987071093509285857805811073660370884640454703951506309120000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass381 : Run 381 208859050844676589089508954392230382841349765394296240043964039687862847577082685400465193577788858712929122345972964434052046001979916506320409424669285116667697233135673079262138218247094011195160272697249066030047435144213492481987071093509285857805811073660370884640454703951506309120000000000000000000 391 276083109403823793943554429442580049246607775237618509554156949266422594854028513551986496248367454940411570598236508952548308483171435906238162037251542947677246980876198937869251099932289242338319075220960975270069583154513022900522534020961649688682205839376725052747623287913345505281366325800730624000000000000 :=
  sound [
    ([(b0,77),(b1,37),(b3,19),(b2,13),(b9,6),(b6,5),(b12,3),(b15,3),(b10,2),(b4,2),(b20,1),(b21,2),(b50,1),(b100,1),(b29,1),(b18,2),(b36,1),(b53,1),(b92,2),(b40,1),(b31,1),(b16,2),(b77,1),(b23,1),(b182,1),(b73,1),(b34,1),(b65,2),(b47,1),(b490,1),(b213,1),(b127,1),(b234,1),(b48,1),(b105,1),(b1251,1),(b1119,1),(b326,1),(b440,1),(b1252,1),(b180,1),(b757,1),(b346,1),(b13,1),(b64,1),(b1208,1),(b911,1),(b407,1),(b181,1),(b533,1),(b183,1),(b737,1),(b37,1),(b840,1),(b308,1),(b329,1),(b1253,1),(b634,1),(b1254,1),(b1258,1),(b1265,1)],8),
    ([(b0,125),(b1,40),(b3,18),(b2,11),(b9,3),(b6,2),(b12,1),(b15,4),(b10,2),(b42,2),(b4,1),(b20,1),(b35,1),(b8,2),(b21,2),(b50,1),(b100,1),(b17,3),(b29,2),(b32,2),(b18,1),(b78,3),(b36,4),(b43,2),(b103,1),(b77,1),(b57,1),(b14,1),(b51,1),(b178,1),(b229,1),(b56,1),(b69,1),(b182,1),(b38,1),(b34,1),(b234,1),(b235,1),(b759,1),(b141,1),(b161,1),(b500,1),(b105,1),(b28,1),(b635,1),(b158,1),(b49,1),(b543,1),(b44,1),(b1160,1),(b923,1),(b238,1),(b63,1),(b310,1),(b7,1),(b1266,1),(b629,1),(b236,1),(b1167,1),(b152,1),(b160,1),(b1267,1),(b527,1),(b1268,1),(b1271,1),(b1274,1)],8),
    ([(b0,123),(b1,42),(b3,12),(b2,15),(b9,3),(b6,5),(b12,3),(b15,5),(b10,4),(b42,1),(b4,3),(b20,2),(b8,3),(b21,4),(b50,3),(b17,4),(b29,1),(b18,1),(b78,3),(b36,3),(b92,1),(b5,1),(b67,2),(b16,1),(b51,1),(b178,1),(b153,1),(b68,1),(b34,1),(b25,1),(b289,1),(b151,1),(b173,1),(b630,1),(b30,1),(b104,1),(b157,1),(b45,1),(b105,1),(b245,1),(b1275,1),(b265,1),(b346,1),(b186,1),(b64,1),(b753,1),(b1276,1),(b528,1),(b162,1),(b231,1),(b233,1),(b1278,1),(b952,1),(b754,1),(b1279,1),(b1281,1),(b953,1),(b1285,1)],8),
    ([(b0,119),(b1,29),(b3,22),(b2,13),(b9,4),(b6,10),(b12,6),(b15,4),(b10,2),(b42,2),(b4,4),(b20,3),(b50,2),(b17,2),(b29,1),(b78,1),(b36,1),(b11,1),(b5,1),(b67,1),(b31,1),(b103,1),(b77,1),(b56,1),(b392,1),(b69,1),(b182,1),(b264,1),(b151,1),(b79,1),(b234,1),(b235,1),(b692,1),(b114,1),(b163,1),(b474,1),(b187,1),(b346,1),(b1286,1),(b1207,1),(b954,1),(b1209,1),(b1287,1),(b1288,1),(b728,1),(b873,1),(b1211,1),(b755,1),(b710,1),(b308,1),(b1214,1),(b957,1),(b1290,1),(b1291,1),(b441,1),(b142,1),(b108,1),(b819,1)],8),
    ([(b0,119),(b1,32),(b3,11),(b2,17),(b9,8),(b6,10),(b12,4),(b15,3),(b10,2),(b42,3),(b4,2),(b35,1),(b21,1),(b100,1),(b17,3),(b29,1),(b78,2),(b53,1),(b40,2),(b43,1),(b31,1),(b16,2),(b58,1),(b23,1),(b56,1),(b87,1),(b33,1),(b69,1),(b34,1),(b65,1),(b179,1),(b520,1),(b48,1),(b164,1),(b500,1),(b105,2),(b276,1),(b188,1),(b140,1),(b1215,1),(b667,1),(b1216,1),(b13,1),(b442,1),(b445,1),(b131,1),(b63,1),(b1217,1),(b310,1),(b732,1),(b714,1),(b479,1),(b815,1),(b443,1),(b222,1),(b1294,1),(b144,1),(b705,1),(b1102,1),(b717,1),(b824,1)],8),
    ([(b0,109),(b1,33),(b3,19),(b2,19),(b9,5),(b6,4),(b12,3),(b15,4),(b10,6),(b42,1),(b4,4),(b20,1),(b35,2),(b8,4),(b21,1),(b50,2),(b17,1),(b32,1),(b18,1),(b78,1),(b36,1),(b11,1),(b53,1),(b5,1),(b16,1),(b14,1),(b51,2),(b153,1),(b33,3),(b68,1),(b69,1),(b34,2),(b217,1),(b520,1),(b213,1),(b48,1),(b141,1),(b500,1),(b134,1),(b28,1),(b140,1),(b265,1),(b718,1),(b133,1),(b1225,1),(b97,1),(b707,1),(b815,1),(b224,1),(b147,1),(b222,1),(b225,1),(b975,1),(b827,1),(b854,1),(b438,1),(b1104,1),(b723,1),(b632,1),(b830,1),(b1102,1)],8),
    ([(b0,97),(b1,26),(b3,18),(b2,15),(b9,12),(b6,2),(b12,2),(b15,5),(b10,3),(b42,3),(b4,3),(b20,2),(b35,1),(b8,2),(b32,1),(b78,1),(b36,1),(b11,1),(b53,1),(b92,1),(b40,1),(b43,1),(b5,1),(b103,1),(b16,1),(b77,1),(b98,1),(b178,1),(b229,1),(b24,1),(b182,1),(b73,1),(b243,1),(b34,1),(b179,1),(b235,1),(b30,1),(b91,1),(b141,1),(b45,1),(b46,1),(b208,1),(b191,1),(b105,1),(b898,1),(b440,1),(b281,1),(b135,1),(b227,1),(b74,1),(b968,1),(b192,1),(b863,1),(b1179,1),(b95,1),(b629,1),(b479,1),(b978,1),(b224,1),(b183,1),(b136,1),(b228,1),(b193,1),(b834,1),(b1105,1),(b634,1),(b237,1),(b1191,1),(b726,1),(b972,1),(b1104,1)],8),
    ([(b0,134),(b1,49),(b3,11),(b2,15),(b9,1),(b6,6),(b12,1),(b15,6),(b42,2),(b20,1),(b35,2),(b8,2),(b21,2),(b50,3),(b17,1),(b29,1),(b32,1),(b18,1),(b78,1),(b36,1),(b92,1),(b27,2),(b5,2),(b31,1),(b178,2),(b33,1),(b38,1),(b73,1),(b34,1),(b47,1),(b179,1),(b213,1),(b79,1),(b173,1),(b127,1),(b76,1),(b234,1),(b630,1),(b157,1),(b404,1),(b138,1),(b456,1),(b46,1),(b28,1),(b114,1),(b635,1),(b1184,1),(b227,1),(b96,1),(b974,1),(b753,1),(b292,1),(b230,1),(b194,1),(b710,1),(b840,1),(b241,1),(b1106,1),(b1198,1),(b1105,1),(b754,1),(b976,1),(b962,1),(b116,1)],8),
    ([(b0,105),(b1,31),(b3,16),(b2,14),(b9,9),(b6,6),(b12,4),(b15,5),(b10,2),(b42,1),(b4,7),(b20,2),(b35,2),(b8,2),(b17,3),(b29,1),(b32,1),(b18,2),(b78,1),(b36,2),(b27,1),(b16,2),(b57,1),(b229,1),(b56,1),(b69,1),(b182,1),(b65,1),(b47,1),(b589,1),(b30,1),(b332,1),(b48,2),(b157,2),(b274,1),(b293,1),(b168,1),(b114,1),(b281,1),(b64,1),(b195,1),(b283,1),(b1210,1),(b159,1),(b1110,1),(b275,1),(b755,1),(b964,1),(b710,1),(b19,1),(b1295,1),(b286,1),(b1106,1),(b167,1),(b1043,1),(b986,1),(b122,1),(b1299,1)],8),
    ([(b0,108),(b1,28),(b3,11),(b2,11),(b9,5),(b6,5),(b12,3),(b15,3),(b10,1),(b42,4),(b4,3),(b20,1),(b35,1),(b21,2),(b50,1),(b29,1),(b78,1),(b36,1),(b40,1),(b43,1),(b5,2),(b31,2),(b178,1),(b172,1),(b56,1),(b69,1),(b182,1),(b73,1),(b65,2),(b289,1),(b179,2),(b79,1),(b173,1),(b85,1),(b48,1),(b157,1),(b28,1),(b649,1),(b281,1),(b49,1),(b265,1),(b1300,1),(b74,1),(b13,1),(b197,1),(b198,1),(b123,1),(b382,1),(b278,1),(b22,1),(b533,1),(b965,1),(b1110,1),(b199,1),(b225,1),(b419,1),(b997,1),(b170,1),(b124,1),(b167,1),(b203,1),(b458,1),(b452,1),(b1301,1),(b645,1)],8)]
    381 208859050844676589089508954392230382841349765394296240043964039687862847577082685400465193577788858712929122345972964434052046001979916506320409424669285116667697233135673079262138218247094011195160272697249066030047435144213492481987071093509285857805811073660370884640454703951506309120000000000000000000 391 276083109403823793943554429442580049246607775237618509554156949266422594854028513551986496248367454940411570598236508952548308483171435906238162037251542947677246980876198937869251099932289242338319075220960975270069583154513022900522534020961649688682205839376725052747623287913345505281366325800730624000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass391 : Run 391 276083109403823793943554429442580049246607775237618509554156949266422594854028513551986496248367454940411570598236508952548308483171435906238162037251542947677246980876198937869251099932289242338319075220960975270069583154513022900522534020961649688682205839376725052747623287913345505281366325800730624000000000000 401 383934564019229952136368311681920997117261182226494624562578697273561371035277825184473779438656396082882323652950836439788681235904468169168374879914262385580082538064318056594864398803857027400346983422164003637324059290385796791225826575312168904547477709329445300482466773263398520719563351977660042444800000000000000000 :=
  sound [
    ([(b0,121),(b1,40),(b3,12),(b2,15),(b9,8),(b6,4),(b12,5),(b15,6),(b10,1),(b42,3),(b4,3),(b20,4),(b35,2),(b8,3),(b21,1),(b50,1),(b100,1),(b17,3),(b18,1),(b78,1),(b53,1),(b43,1),(b77,1),(b14,1),(b51,2),(b178,1),(b23,1),(b112,1),(b68,1),(b69,1),(b204,1),(b125,1),(b79,1),(b76,1),(b30,1),(b48,1),(b45,1),(b126,1),(b420,1),(b296,1),(b205,1),(b543,1),(b206,1),(b923,1),(b383,1),(b64,1),(b336,1),(b228,1),(b744,1),(b1006,1),(b545,1),(b170,1),(b457,1),(b340,1),(b1302,1),(b571,1),(b1305,1),(b583,1)],8),
    ([(b0,111),(b1,35),(b3,18),(b2,7),(b9,5),(b6,3),(b12,3),(b15,8),(b10,2),(b42,6),(b4,1),(b20,4),(b35,1),(b8,2),(b21,1),(b29,1),(b78,2),(b36,3),(b31,1),(b103,2),(b75,1),(b69,1),(b73,1),(b289,1),(b213,1),(b173,1),(b45,1),(b274,1),(b342,1),(b208,1),(b114,1),(b713,1),(b281,1),(b265,1),(b511,1),(b549,1),(b230,1),(b183,1),(b586,1),(b275,1),(b345,1),(b467,1),(b710,1),(b1307,1),(b438,1),(b952,1),(b441,1),(b1310,1),(b953,1),(b592,1),(b1058,1),(b341,1)],8),
    ([(b0,145),(b1,39),(b3,8),(b2,14),(b9,4),(b6,6),(b12,7),(b15,4),(b10,2),(b42,3),(b4,1),(b20,2),(b35,1),(b8,4),(b21,1),(b50,1),(b18,1),(b78,2),(b11,1),(b43,2),(b5,2),(b103,1),(b178,2),(b229,1),(b24,1),(b65,1),(b79,1),(b173,1),(b127,1),(b210,1),(b211,1),(b48,1),(b157,1),(b46,2),(b293,1),(b593,1),(b440,1),(b114,1),(b474,1),(b1059,1),(b442,1),(b511,1),(b727,1),(b954,1),(b753,1),(b278,1),(b348,1),(b927,1),(b1062,1),(b443,1),(b643,1),(b957,1),(b596,1),(b754,1),(b109,1),(b1313,1),(b600,1),(b1315,1),(b1066,1),(b731,1)],8),
    ([(b0,101),(b1,40),(b3,21),(b2,16),(b9,4),(b6,5),(b12,1),(b15,3),(b10,2),(b42,1),(b4,4),(b20,1),(b35,2),(b8,3),(b50,2),(b17,1),(b29,1),(b78,3),(b11,2),(b27,1),(b67,1),(b31,1),(b103,1),(b16,1),(b51,1),(b38,1),(b213,1),(b127,1),(b647,1),(b447,1),(b48,1),(b168,1),(b500,1),(b105,1),(b276,1),(b245,1),(b166,1),(b110,1),(b205,1),(b601,1),(b74,1),(b937,1),(b13,1),(b445,1),(b64,1),(b111,1),(b1068,1),(b1069,1),(b1120,1),(b1316,1),(b825,1),(b603,1),(b755,1),(b419,1),(b1317,1),(b385,1),(b237,1),(b167,1),(b756,1),(b735,1),(b387,1),(b1322,1)],8),
    ([(b0,98),(b1,34),(b3,22),(b2,12),(b9,8),(b6,2),(b12,2),(b15,6),(b10,2),(b42,1),(b4,3),(b20,3),(b8,2),(b50,1),(b17,1),(b29,1),(b32,1),(b78,1),(b36,2),(b154,2),(b92,1),(b5,1),(b77,2),(b14,1),(b51,1),(b55,2),(b229,1),(b112,1),(b75,1),(b69,1),(b73,1),(b179,1),(b76,1),(b208,1),(b113,1),(b779,1),(b420,1),(b1079,1),(b281,1),(b736,1),(b180,1),(b434,1),(b346,1),(b13,1),(b888,1),(b389,1),(b1019,1),(b435,1),(b364,1),(b181,1),(b534,1),(b479,1),(b52,1),(b390,1),(b37,1),(b391,1),(b241,1),(b170,1),(b952,1),(b330,1),(b758,1),(b539,1),(b953,1),(b1326,1)],8),
    ([(b0,123),(b1,28),(b3,20),(b2,6),(b9,7),(b6,7),(b12,5),(b15,6),(b10,1),(b42,1),(b4,2),(b20,1),(b35,1),(b50,2),(b17,1),(b29,1),(b32,2),(b18,1),(b78,1),(b11,1),(b27,1),(b31,1),(b103,3),(b57,1),(b14,1),(b23,1),(b56,2),(b33,1),(b68,1),(b73,1),(b34,1),(b65,1),(b79,1),(b127,1),(b76,1),(b157,1),(b428,1),(b45,1),(b274,1),(b342,1),(b28,1),(b436,1),(b370,1),(b1327,1),(b954,1),(b407,1),(b714,1),(b333,1),(b820,1),(b396,1),(b275,1),(b536,1),(b39,1),(b957,1),(b438,1),(b760,1),(b547,1),(b611,1),(b403,1),(b542,1),(b717,1),(b1334,1)],8),
    ([(b0,108),(b1,36),(b3,19),(b2,10),(b9,7),(b6,5),(b12,3),(b15,2),(b10,3),(b42,1),(b4,2),(b20,1),(b21,1),(b100,1),(b17,1),(b78,3),(b36,1),(b92,1),(b27,1),(b31,1),(b103,1),(b16,1),(b77,1),(b57,1),(b178,1),(b69,1),(b73,1),(b34,1),(b47,1),(b179,1),(b127,1),(b30,1),(b274,1),(b404,1),(b46,1),(b161,1),(b276,1),(b440,1),(b306,1),(b1100,1),(b41,1),(b718,1),(b445,1),(b63,1),(b186,1),(b1207,1),(b209,1),(b1209,1),(b1127,1),(b278,1),(b327,1),(b344,1),(b139,1),(b336,1),(b762,1),(b1211,1),(b275,1),(b406,1),(b544,1),(b1214,1),(b763,1),(b613,1),(b552,1),(b340,1),(b723,1),(b142,1),(b108,1),(b1338,1)],8),
    ([(b0,159),(b1,39),(b3,17),(b2,9),(b9,9),(b6,5),(b12,4),(b15,5),(b10,3),(b42,1),(b4,1),(b20,1),(b35,3),(b50,2),(b100,1),(b17,2),(b32,3),(b78,1),(b36,1),(b5,2),(b67,1),(b31,1),(b77,1),(b58,1),(b51,1),(b172,1),(b229,1),(b56,1),(b87,1),(b24,1),(b68,1),(b38,1),(b34,1),(b47,1),(b235,1),(b211,1),(b342,1),(b59,1),(b326,1),(b1215,1),(b816,1),(b187,1),(b1216,1),(b346,1),(b389,1),(b1128,1),(b1217,1),(b548,1),(b209,1),(b554,1),(b629,1),(b278,1),(b614,1),(b345,1),(b329,1),(b144,1),(b726,1),(b999,1),(b571,1),(b1003,1),(b583,1)],8),
    ([(b0,130),(b1,39),(b3,17),(b2,16),(b9,7),(b6,4),(b12,2),(b15,3),(b10,2),(b42,6),(b4,2),(b20,1),(b35,3),(b8,1),(b21,1),(b50,2),(b17,2),(b29,2),(b32,2),(b18,1),(b78,1),(b36,2),(b53,2),(b27,1),(b5,1),(b67,1),(b16,2),(b77,1),(b51,1),(b178,1),(b56,1),(b75,1),(b24,1),(b182,1),(b217,1),(b179,1),(b630,1),(b211,1),(b168,1),(b166,1),(b188,1),(b564,1),(b268,1),(b1225,1),(b267,1),(b74,1),(b13,1),(b780,1),(b64,1),(b533,1),(b348,1),(b1005,1),(b147,1),(b586,1),(b222,1),(b115,1),(b225,1),(b1339,1),(b1007,1),(b756,1),(b529,1),(b1342,1),(b592,1)],8),
    ([(b0,98),(b1,35),(b3,12),(b2,13),(b9,7),(b6,4),(b12,2),(b15,4),(b10,2),(b42,2),(b4,2),(b20,1),(b35,2),(b8,1),(b21,1),(b17,3),(b32,1),(b18,1),(b78,2),(b36,1),(b11,1),(b53,2),(b43,1),(b67,1),(b77,1),(b14,1),(b51,2),(b55,1),(b153,1),(b68,1),(b174,1),(b69,1),(b73,1),(b34,2),(b65,1),(b179,1),(b76,1),(b91,1),(b168,1),(b593,1),(b28,1),(b166,1),(b1010,1),(b543,1),(b882,1),(b242,1),(b186,1),(b780,1),(b209,1),(b534,1),(b1343,1),(b224,1),(b183,1),(b228,1),(b1345,1),(b596,1),(b758,1),(b600,1),(b756,1),(b1315,1),(b530,1),(b539,1),(b1354,1)],8)]
    391 276083109403823793943554429442580049246607775237618509554156949266422594854028513551986496248367454940411570598236508952548308483171435906238162037251542947677246980876198937869251099932289242338319075220960975270069583154513022900522534020961649688682205839376725052747623287913345505281366325800730624000000000000 401 383934564019229952136368311681920997117261182226494624562578697273561371035277825184473779438656396082882323652950836439788681235904468169168374879914262385580082538064318056594864398803857027400346983422164003637324059290385796791225826575312168904547477709329445300482466773263398520719563351977660042444800000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass401 : Run 401 383934564019229952136368311681920997117261182226494624562578697273561371035277825184473779438656396082882323652950836439788681235904468169168374879914262385580082538064318056594864398803857027400346983422164003637324059290385796791225826575312168904547477709329445300482466773263398520719563351977660042444800000000000000000 411 482139229337313472599146442734012752804859313569116014904216094949356782706128780136983092064973593916865054069068463443690964764354790118372252854196708303482958044827136211294069227210661005877197007619932791546508994494004150327158427052040879086979263378150029093237307804239675565147417535995359376077789177612284723200000000000 :=
  sound [
    ([(b0,87),(b1,40),(b3,17),(b2,13),(b9,8),(b6,4),(b12,2),(b15,4),(b10,3),(b42,1),(b4,1),(b20,2),(b35,1),(b8,1),(b50,1),(b17,1),(b29,1),(b18,2),(b78,3),(b36,1),(b11,1),(b154,1),(b92,1),(b43,1),(b103,1),(b16,1),(b178,1),(b55,1),(b23,1),(b73,1),(b243,1),(b34,1),(b289,1),(b388,1),(b76,1),(b211,1),(b30,1),(b46,1),(b105,2),(b281,1),(b265,1),(b227,1),(b601,1),(b187,1),(b1355,1),(b242,1),(b63,1),(b95,1),(b209,1),(b1356,1),(b230,1),(b1357,1),(b183,1),(b603,1),(b536,1),(b643,1),(b39,1),(b1317,1),(b532,1),(b760,1),(b758,1),(b547,1),(b441,1),(b542,1),(b1366,1)],8),
    ([(b0,103),(b1,40),(b3,18),(b2,12),(b9,6),(b6,2),(b12,7),(b15,7),(b10,1),(b42,2),(b4,2),(b20,1),(b8,3),(b50,2),(b29,1),(b18,1),(b36,2),(b11,3),(b154,1),(b43,2),(b5,1),(b67,1),(b31,1),(b103,1),(b16,1),(b77,1),(b178,1),(b68,1),(b73,1),(b243,1),(b259,1),(b47,1),(b71,1),(b79,1),(b127,1),(b647,1),(b211,1),(b447,1),(b45,1),(b168,1),(b105,2),(b188,1),(b49,1),(b72,1),(b41,1),(b96,1),(b346,1),(b442,1),(b1367,1),(b63,1),(b780,1),(b1368,1),(b183,1),(b535,1),(b762,1),(b443,1),(b544,1),(b854,1),(b438,1),(b952,1),(b552,1),(b760,1),(b766,1),(b953,1),(b1374,1)],8),
    ([(b0,120),(b1,34),(b3,20),(b2,14),(b9,6),(b6,4),(b12,11),(b15,6),(b10,2),(b42,1),(b20,3),(b8,1),(b50,3),(b100,1),(b17,1),(b29,1),(b78,1),(b36,3),(b11,1),(b92,1),(b5,1),(b67,1),(b103,2),(b16,1),(b77,1),(b51,1),(b178,2),(b23,1),(b56,1),(b75,1),(b87,1),(b68,1),(b34,1),(b65,2),(b151,1),(b179,1),(b46,1),(b245,1),(b440,1),(b268,1),(b1048,1),(b44,1),(b863,1),(b445,1),(b954,1),(b753,1),(b548,1),(b7,1),(b554,1),(b407,1),(b1375,1),(b762,1),(b825,1),(b236,1),(b957,1),(b854,1),(b979,1),(b952,1),(b754,1),(b985,1),(b403,1),(b1379,1),(b953,1)],8),
    ([(b0,128),(b1,30),(b3,19),(b2,10),(b9,8),(b6,12),(b12,3),(b15,5),(b10,1),(b42,1),(b4,5),(b35,2),(b8,1),(b50,1),(b29,1),(b32,2),(b78,2),(b36,1),(b11,1),(b92,2),(b5,1),(b31,1),(b103,1),(b77,1),(b87,1),(b174,1),(b182,1),(b38,1),(b73,1),(b25,1),(b125,1),(b47,2),(b179,1),(b210,1),(b45,1),(b274,1),(b404,1),(b322,1),(b161,1),(b276,1),(b28,1),(b564,1),(b268,1),(b74,1),(b863,1),(b923,1),(b992,1),(b445,1),(b993,1),(b954,1),(b139,1),(b183,1),(b236,1),(b275,1),(b755,1),(b1380,1),(b406,1),(b419,1),(b763,1),(b957,1),(b1382,1),(b611,1),(b505,1)],8),
    ([(b0,115),(b1,47),(b3,19),(b2,16),(b9,5),(b6,6),(b12,1),(b15,4),(b10,2),(b42,3),(b35,2),(b8,1),(b21,1),(b50,2),(b17,1),(b32,3),(b78,1),(b92,1),(b5,1),(b67,1),(b178,2),(b229,1),(b153,1),(b24,1),(b174,1),(b34,1),(b179,1),(b79,1),(b173,1),(b76,1),(b235,1),(b30,1),(b428,1),(b45,1),(b384,1),(b276,1),(b59,1),(b326,1),(b420,1),(b281,1),(b238,1),(b445,1),(b1383,1),(b186,1),(b629,1),(b80,1),(b1384,1),(b278,1),(b1385,1),(b506,1),(b422,1),(b1387,1),(b329,1),(b613,1),(b438,1),(b1389,1),(b82,1),(b423,1),(b507,1),(b510,1),(b925,1)],8),
    ([(b0,119),(b1,46),(b3,15),(b2,9),(b9,8),(b6,9),(b12,2),(b15,5),(b10,2),(b42,1),(b4,4),(b20,2),(b35,4),(b8,1),(b21,1),(b50,2),(b100,1),(b17,2),(b29,1),(b32,2),(b18,2),(b78,1),(b36,1),(b53,1),(b40,1),(b27,1),(b31,1),(b16,1),(b172,1),(b55,1),(b56,1),(b75,1),(b182,1),(b34,1),(b137,1),(b179,1),(b213,2),(b79,1),(b127,1),(b630,1),(b235,1),(b922,1),(b46,1),(b273,1),(b105,1),(b129,1),(b440,1),(b281,1),(b130,1),(b72,1),(b267,1),(b187,1),(b379,1),(b629,1),(b534,1),(b1390,1),(b614,1),(b512,1),(b144,1),(b167,1),(b1391,1),(b1392,1),(b931,1),(b539,1),(b515,1),(b934,1)],8),
    ([(b0,98),(b1,39),(b3,20),(b2,23),(b9,10),(b6,5),(b12,7),(b15,4),(b10,2),(b42,1),(b4,1),(b20,1),(b35,3),(b21,1),(b17,1),(b29,1),(b78,1),(b36,1),(b53,3),(b5,1),(b16,2),(b178,1),(b33,1),(b69,1),(b38,1),(b73,1),(b171,1),(b34,1),(b25,1),(b47,1),(b179,1),(b213,1),(b79,1),(b380,1),(b76,1),(b630,1),(b555,1),(b188,1),(b140,1),(b49,1),(b828,1),(b516,1),(b1187,1),(b74,1),(b186,1),(b64,1),(b101,1),(b483,1),(b479,1),(b977,1),(b183,1),(b147,1),(b1393,1),(b222,1),(b940,1),(b1394,1),(b170,1),(b438,1),(b980,1),(b982,1),(b547,1),(b519,1),(b1102,1),(b943,1)],8),
    ([(b0,126),(b1,39),(b3,16),(b2,13),(b9,8),(b6,5),(b12,6),(b15,4),(b10,4),(b42,5),(b4,2),(b35,2),(b8,1),(b50,1),(b17,3),(b29,2),(b18,2),(b78,1),(b36,1),(b11,1),(b27,1),(b67,1),(b16,1),(b77,3),(b51,1),(b178,1),(b172,1),(b23,1),(b229,1),(b33,1),(b69,1),(b125,1),(b47,1),(b490,1),(b179,1),(b76,1),(b897,1),(b141,1),(b45,1),(b46,1),(b521,1),(b105,1),(b253,1),(b28,1),(b440,1),(b166,1),(b114,1),(b187,1),(b1020,1),(b139,1),(b1395,1),(b224,1),(b825,1),(b995,1),(b536,1),(b524,1),(b763,1),(b39,1),(b1023,1),(b998,1),(b552,1),(b756,1),(b1104,1),(b542,1),(b947,1)],8),
    ([(b0,124),(b1,35),(b3,21),(b2,14),(b9,8),(b6,4),(b12,4),(b15,7),(b10,1),(b42,3),(b4,2),(b35,2),(b50,1),(b100,1),(b17,2),(b29,1),(b78,1),(b53,1),(b43,1),(b16,1),(b77,4),(b55,1),(b24,1),(b69,1),(b38,1),(b34,2),(b47,1),(b179,1),(b127,1),(b30,1),(b48,1),(b165,1),(b708,1),(b105,2),(b59,1),(b166,1),(b188,1),(b436,1),(b281,1),(b49,1),(b265,1),(b41,1),(b227,1),(b1030,1),(b63,1),(b554,1),(b949,1),(b1031,1),(b544,1),(b308,1),(b1009,1),(b1105,1),(b438,1),(b758,1),(b705,1),(b756,1),(b452,1),(b1396,1)],8),
    ([(b0,214),(b1,28),(b3,13),(b2,14),(b9,4),(b6,5),(b12,6),(b15,11),(b10,1),(b42,1),(b4,3),(b20,1),(b35,1),(b8,2),(b50,1),(b29,1),(b18,1),(b53,1),(b31,1),(b51,1),(b55,1),(b153,1),(b75,1),(b68,1),(b34,1),(b25,1),(b213,1),(b79,1),(b127,1),(b48,1),(b46,2),(b440,1),(b564,1),(b281,1),(b49,1),(b74,1),(b1011,1),(b445,1),(b95,1),(b1019,1),(b548,1),(b310,1),(b707,1),(b183,1),(b225,1),(b419,1),(b643,1),(b1106,1),(b854,1),(b438,1),(b1397,1),(b457,1),(b760,1),(b330,1),(b758,1),(b1399,1),(b1402,1)],8)]
    401 383934564019229952136368311681920997117261182226494624562578697273561371035277825184473779438656396082882323652950836439788681235904468169168374879914262385580082538064318056594864398803857027400346983422164003637324059290385796791225826575312168904547477709329445300482466773263398520719563351977660042444800000000000000000 411 482139229337313472599146442734012752804859313569116014904216094949356782706128780136983092064973593916865054069068463443690964764354790118372252854196708303482958044827136211294069227210661005877197007619932791546508994494004150327158427052040879086979263378150029093237307804239675565147417535995359376077789177612284723200000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass411 : Run 411 482139229337313472599146442734012752804859313569116014904216094949356782706128780136983092064973593916865054069068463443690964764354790118372252854196708303482958044827136211294069227210661005877197007619932791546508994494004150327158427052040879086979263378150029093237307804239675565147417535995359376077789177612284723200000000000 421 758537157807219117581784517966775287734241688697974416469312831034202543216410799449923583738966112889421872931134679783613943600746608577509079234355721464903953401488745164904944331801683587942150902537689522764156238445722730196966391462377720255945924488869510640891743282461576555087018027081388217435644137440380568207360000000000000000 :=
  sound [
    ([(b0,87),(b1,31),(b3,11),(b2,12),(b9,4),(b6,8),(b12,2),(b15,3),(b10,2),(b42,1),(b4,2),(b20,2),(b8,1),(b50,1),(b100,1),(b17,1),(b32,1),(b36,1),(b5,2),(b103,2),(b77,1),(b57,1),(b51,1),(b178,1),(b229,1),(b153,1),(b38,1),(b217,1),(b65,1),(b79,2),(b647,1),(b388,1),(b76,1),(b85,1),(b447,1),(b157,1),(b274,1),(b46,1),(b273,1),(b397,1),(b440,1),(b420,1),(b268,1),(b1403,1),(b96,1),(b74,1),(b13,1),(b863,1),(b333,1),(b80,1),(b1120,1),(b139,1),(b336,1),(b1404,1),(b762,1),(b228,1),(b1110,1),(b467,1),(b419,1),(b1406,1),(b1408,1),(b82,1),(b760,1),(b340,1),(b705,1),(b1411,1),(b1414,1),(b1418,1),(b1425,1)],8),
    ([(b0,119),(b1,48),(b3,24),(b2,17),(b9,4),(b6,10),(b12,4),(b15,3),(b10,3),(b42,2),(b4,2),(b20,2),(b35,2),(b50,1),(b100,1),(b17,2),(b29,2),(b18,1),(b78,3),(b11,1),(b31,1),(b103,1),(b324,1),(b14,1),(b51,1),(b178,1),(b172,1),(b229,1),(b56,1),(b153,2),(b87,1),(b24,1),(b174,1),(b38,1),(b73,1),(b34,2),(b259,1),(b47,1),(b71,2),(b179,1),(b76,1),(b210,1),(b48,1),(b45,1),(b342,1),(b779,1),(b420,2),(b306,1),(b72,1),(b474,1),(b13,1),(b1427,1),(b64,1),(b230,1),(b707,1),(b762,1),(b345,1),(b1428,1),(b1429,1),(b248,1),(b458,1),(b766,1),(b403,1),(b1432,1),(b1435,1)],8),
    ([(b0,99),(b1,48),(b3,26),(b2,17),(b9,3),(b6,5),(b12,1),(b15,4),(b10,4),(b42,1),(b4,4),(b20,2),(b35,2),(b8,5),(b21,1),(b50,2),(b100,1),(b17,2),(b29,2),(b32,1),(b18,1),(b53,3),(b154,1),(b92,1),(b5,1),(b16,2),(b14,1),(b51,2),(b87,1),(b33,1),(b392,1),(b68,1),(b69,2),(b303,1),(b34,2),(b65,1),(b169,1),(b520,1),(b719,1),(b332,1),(b404,1),(b500,1),(b134,1),(b28,1),(b140,1),(b369,1),(b281,1),(b346,1),(b13,1),(b1060,1),(b95,1),(b1436,1),(b1061,1),(b407,1),(b815,1),(b348,1),(b1063,1),(b222,1),(b225,1),(b406,1),(b975,1),(b1064,1),(b252,1),(b1437,1),(b1439,1),(b1441,1),(b1102,1),(b1444,1)],8),
    ([(b0,100),(b1,38),(b3,17),(b2,13),(b9,9),(b6,5),(b12,2),(b15,5),(b10,4),(b4,5),(b20,2),(b35,2),(b8,2),(b17,2),(b29,3),(b32,2),(b78,2),(b53,2),(b154,1),(b27,1),(b67,1),(b103,2),(b16,1),(b77,1),(b14,2),(b51,1),(b229,1),(b56,1),(b392,1),(b69,1),(b259,1),(b179,1),(b79,1),(b719,1),(b235,1),(b30,1),(b48,1),(b157,1),(b141,1),(b161,1),(b168,1),(b105,1),(b253,1),(b134,1),(b28,2),(b281,1),(b49,1),(b96,1),(b1060,1),(b393,1),(b1445,1),(b95,1),(b1067,1),(b711,1),(b1061,1),(b479,1),(b550,1),(b1071,1),(b978,1),(b224,1),(b1446,1),(b228,1),(b1063,1),(b1447,1),(b975,1),(b1064,1),(b712,1),(b308,1),(b1449,1),(b1104,1),(b1450,1)],8),
    ([(b0,115),(b1,36),(b3,11),(b2,19),(b9,4),(b6,9),(b12,5),(b15,6),(b10,4),(b42,2),(b4,2),(b35,2),(b8,2),(b21,1),(b50,2),(b100,1),(b17,1),(b29,2),(b78,2),(b36,1),(b53,1),(b43,1),(b5,2),(b31,1),(b77,2),(b14,1),(b33,1),(b73,2),(b171,1),(b34,2),(b79,1),(b388,2),(b210,2),(b157,1),(b168,1),(b105,1),(b397,1),(b1451,1),(b188,1),(b281,1),(b227,1),(b96,1),(b242,1),(b13,1),(b393,1),(b1004,1),(b63,1),(b186,1),(b780,1),(b1067,1),(b553,1),(b831,1),(b838,1),(b310,1),(b377,1),(b230,1),(b533,1),(b1071,1),(b978,1),(b1453,1),(b308,1),(b90,1),(b89,1),(b1105,1),(b558,1),(b563,1)],8),
    ([(b0,99),(b1,39),(b3,17),(b2,16),(b9,7),(b6,6),(b12,5),(b15,7),(b10,1),(b42,2),(b4,3),(b20,1),(b8,4),(b21,1),(b100,1),(b29,1),(b78,1),(b36,1),(b53,1),(b27,2),(b43,1),(b324,1),(b77,1),(b14,1),(b178,1),(b172,1),(b75,1),(b68,1),(b182,1),(b73,1),(b243,1),(b34,1),(b289,1),(b179,1),(b79,1),(b210,1),(b48,1),(b91,1),(b157,1),(b274,1),(b247,1),(b397,1),(b129,1),(b401,1),(b188,1),(b281,1),(b642,1),(b130,1),(b543,1),(b1187,1),(b187,1),(b74,1),(b13,1),(b1179,1),(b95,1),(b64,1),(b310,1),(b407,1),(b183,1),(b275,1),(b308,1),(b90,1),(b1106,1),(b566,1),(b144,1),(b999,1),(b569,1),(b1391,1),(b1392,1),(b1003,1),(b575,1)],8),
    ([(b0,137),(b1,51),(b3,25),(b2,12),(b9,10),(b6,7),(b12,4),(b15,6),(b10,1),(b42,1),(b4,2),(b20,1),(b35,4),(b8,1),(b21,1),(b50,2),(b17,2),(b29,2),(b78,2),(b36,1),(b53,1),(b154,1),(b92,1),(b324,1),(b14,1),(b51,1),(b178,1),(b392,1),(b69,1),(b73,1),(b25,1),(b65,1),(b289,1),(b213,1),(b79,1),(b76,1),(b235,1),(b332,1),(b48,1),(b91,1),(b161,1),(b168,1),(b584,1),(b166,1),(b163,1),(b188,1),(b49,1),(b1184,1),(b96,1),(b445,1),(b393,1),(b585,1),(b780,1),(b64,1),(b209,1),(b310,1),(b711,1),(b101,1),(b278,1),(b534,1),(b1005,1),(b147,1),(b1110,1),(b712,1),(b1007,1),(b588,1),(b237,1),(b167,1),(b756,1),(b539,1)],8),
    ([(b0,116),(b1,45),(b3,14),(b2,18),(b9,6),(b6,9),(b12,7),(b15,3),(b10,4),(b42,2),(b4,1),(b35,2),(b8,2),(b21,1),(b50,2),(b32,1),(b18,1),(b36,1),(b11,1),(b53,2),(b92,1),(b27,1),(b103,1),(b77,1),(b178,1),(b55,1),(b229,2),(b69,1),(b34,1),(b71,1),(b179,1),(b388,1),(b76,1),(b589,1),(b211,1),(b164,1),(b274,1),(b397,1),(b1010,1),(b393,1),(b1152,1),(b327,1),(b1020,1),(b1454,1),(b275,1),(b225,1),(b54,1),(b90,1),(b1394,1),(b241,1),(b89,1),(b170,1),(b1023,1),(b94,1),(b758,1),(b547,1),(b441,1),(b1455,1),(b403,1),(b1459,1),(b399,1)],8),
    ([(b0,93),(b1,36),(b3,12),(b2,6),(b9,6),(b6,8),(b12,3),(b15,3),(b42,2),(b4,2),(b20,4),(b35,1),(b8,2),(b21,1),(b29,2),(b32,1),(b18,1),(b78,3),(b36,1),(b92,1),(b27,1),(b67,2),(b16,1),(b51,2),(b172,1),(b55,1),(b23,1),(b56,1),(b68,1),(b179,1),(b520,1),(b213,1),(b91,1),(b157,1),(b45,1),(b404,1),(b400,1),(b565,1),(b397,1),(b429,1),(b281,1),(b636,1),(b1187,1),(b1030,1),(b242,1),(b442,1),(b64,1),(b831,1),(b7,1),(b278,1),(b1031,1),(b183,1),(b402,1),(b825,1),(b443,1),(b228,1),(b236,1),(b832,1),(b406,1),(b152,1),(b308,1),(b90,1),(b552,1),(b760,1),(b1462,1),(b196,1),(b1464,1),(b836,1),(b1465,1),(b991,1)],8),
    ([(b0,128),(b1,36),(b3,21),(b2,18),(b9,5),(b6,5),(b12,3),(b15,6),(b10,1),(b42,3),(b4,1),(b20,1),(b35,3),(b8,1),(b50,1),(b17,2),(b29,4),(b32,1),(b78,3),(b11,1),(b53,1),(b154,1),(b92,3),(b27,1),(b43,1),(b67,2),(b103,2),(b77,1),(b51,1),(b178,1),(b229,2),(b153,1),(b75,1),(b69,1),(b303,1),(b243,1),(b34,1),(b79,1),(b127,1),(b91,1),(b157,1),(b208,1),(b245,1),(b83,1),(b346,1),(b511,1),(b84,1),(b63,1),(b837,1),(b310,1),(b554,1),(b230,1),(b1466,1),(b728,1),(b994,1),(b762,1),(b236,1),(b839,1),(b1467,1),(b248,1),(b202,1),(b999,1),(b86,1),(b1469,1),(b441,1),(b1003,1),(b686,1)],8)]
    411 482139229337313472599146442734012752804859313569116014904216094949356782706128780136983092064973593916865054069068463443690964764354790118372252854196708303482958044827136211294069227210661005877197007619932791546508994494004150327158427052040879086979263378150029093237307804239675565147417535995359376077789177612284723200000000000 421 758537157807219117581784517966775287734241688697974416469312831034202543216410799449923583738966112889421872931134679783613943600746608577509079234355721464903953401488745164904944331801683587942150902537689522764156238445722730196966391462377720255945924488869510640891743282461576555087018027081388217435644137440380568207360000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass421 : Run 421 758537157807219117581784517966775287734241688697974416469312831034202543216410799449923583738966112889421872931134679783613943600746608577509079234355721464903953401488745164904944331801683587942150902537689522764156238445722730196966391462377720255945924488869510640891743282461576555087018027081388217435644137440380568207360000000000000000 431 994579480508798853245166464861964542853640369163930918084380000417670392936425680967549934758578011862228790992760279812383845886360932020017339443694138197874465567730440628397629991786942173822040834902436619636741915245762136902641951473855236595404397289645891501482204110010646138641348733498168611239113580025604682939747555449241600000000000000 :=
  sound [
    ([(b0,128),(b1,47),(b3,16),(b2,17),(b9,9),(b6,8),(b12,2),(b15,3),(b10,2),(b42,4),(b4,2),(b20,3),(b8,2),(b50,1),(b17,2),(b29,1),(b32,1),(b78,3),(b36,1),(b11,2),(b53,1),(b92,3),(b77,1),(b56,1),(b87,1),(b68,1),(b520,1),(b213,1),(b79,1),(b127,1),(b210,2),(b274,1),(b305,1),(b273,1),(b1119,1),(b564,1),(b346,1),(b442,1),(b207,1),(b841,1),(b1019,1),(b732,1),(b80,1),(b694,1),(b728,1),(b1470,1),(b1005,1),(b443,1),(b275,1),(b1471,1),(b252,1),(b88,1),(b1007,1),(b82,1),(b330,1),(b999,1),(b1003,1),(b991,1),(b925,1)],8),
    ([(b0,118),(b1,46),(b3,18),(b2,16),(b9,5),(b6,6),(b12,4),(b15,4),(b10,2),(b42,1),(b20,1),(b35,1),(b8,1),(b21,1),(b100,1),(b17,2),(b18,2),(b78,2),(b11,3),(b53,2),(b154,1),(b27,2),(b5,1),(b31,1),(b103,2),(b324,1),(b57,1),(b51,1),(b172,1),(b229,1),(b56,1),(b153,1),(b73,1),(b34,2),(b259,1),(b179,1),(b79,1),(b922,1),(b157,1),(b273,1),(b293,1),(b245,1),(b1119,1),(b134,1),(b1010,1),(b346,1),(b13,1),(b379,1),(b364,1),(b732,1),(b333,1),(b80,1),(b278,1),(b533,1),(b1472,1),(b994,1),(b1005,1),(b975,1),(b1007,1),(b545,1),(b248,1),(b82,1),(b452,1),(b931,1),(b934,1),(b925,1)],8),
    ([(b0,101),(b1,43),(b3,14),(b2,20),(b9,5),(b6,6),(b12,4),(b15,3),(b10,3),(b4,1),(b20,1),(b35,3),(b8,1),(b21,3),(b50,1),(b100,2),(b17,1),(b18,1),(b78,2),(b11,1),(b53,2),(b92,1),(b5,1),(b31,1),(b16,1),(b14,1),(b178,1),(b56,1),(b75,1),(b87,1),(b34,1),(b380,1),(b210,1),(b332,1),(b105,1),(b555,1),(b306,1),(b49,1),(b1010,1),(b370,1),(b543,1),(b242,1),(b95,1),(b753,1),(b549,1),(b534,1),(b1188,1),(b977,1),(b978,1),(b225,1),(b940,1),(b37,1),(b252,1),(b754,1),(b980,1),(b167,1),(b457,1),(b982,1),(b931,1),(b539,1),(b1193,1),(b1196,1),(b943,1),(b934,1)],8),
    ([(b0,154),(b1,46),(b3,16),(b2,12),(b9,3),(b6,6),(b12,4),(b15,7),(b10,3),(b42,4),(b4,2),(b20,3),(b35,1),(b8,1),(b21,1),(b50,2),(b17,1),(b29,1),(b32,1),(b18,1),(b36,1),(b92,1),(b5,1),(b57,1),(b51,2),(b182,1),(b73,1),(b243,1),(b125,1),(b259,1),(b289,1),(b173,1),(b76,1),(b897,1),(b141,1),(b636,1),(b180,1),(b96,1),(b434,1),(b242,1),(b421,1),(b97,1),(b63,1),(b969,1),(b435,1),(b181,1),(b52,1),(b228,1),(b755,1),(b225,1),(b940,1),(b37,1),(b467,1),(b995,1),(b970,1),(b170,1),(b998,1),(b1199,1),(b1202,1),(b167,1),(b547,1),(b856,1),(b947,1),(b943,1)],8),
    ([(b0,129),(b1,36),(b3,11),(b2,12),(b9,9),(b6,5),(b12,5),(b15,1),(b10,3),(b42,4),(b4,5),(b20,1),(b21,1),(b50,2),(b100,2),(b17,2),(b29,2),(b78,1),(b40,1),(b67,1),(b31,1),(b103,2),(b51,1),(b68,1),(b264,1),(b243,1),(b34,3),(b179,2),(b428,1),(b45,1),(b708,1),(b1119,1),(b343,1),(b555,1),(b436,1),(b474,1),(b973,1),(b445,1),(b1208,1),(b230,1),(b1070,1),(b949,1),(b977,1),(b228,1),(b1072,1),(b225,1),(b864,1),(b1009,1),(b545,1),(b170,1),(b980,1),(b167,1),(b552,1),(b982,1),(b452,1),(b108,1),(b1076,1),(b403,1),(b947,1),(b1078,1)],8),
    ([(b0,132),(b1,56),(b3,9),(b2,17),(b9,5),(b6,9),(b12,3),(b15,6),(b10,1),(b42,2),(b4,3),(b35,1),(b8,2),(b21,1),(b50,2),(b100,3),(b17,1),(b32,1),(b36,1),(b53,1),(b92,1),(b40,1),(b27,1),(b43,1),(b67,1),(b77,1),(b87,1),(b73,1),(b34,1),(b179,1),(b210,1),(b48,1),(b897,1),(b45,1),(b404,1),(b708,1),(b807,1),(b44,1),(b1011,1),(b13,1),(b421,1),(b549,1),(b7,1),(b554,1),(b230,1),(b949,1),(b533,1),(b872,1),(b228,1),(b744,1),(b406,1),(b995,1),(b1473,1),(b545,1),(b170,1),(b998,1),(b457,1),(b1474,1),(b999,1),(b1084,1),(b1088,1),(b403,1),(b1003,1),(b251,1)],8),
    ([(b0,143),(b1,47),(b3,11),(b2,14),(b9,8),(b6,5),(b12,1),(b15,6),(b10,2),(b42,4),(b4,1),(b20,3),(b35,1),(b8,4),(b21,1),(b29,1),(b32,2),(b78,1),(b36,1),(b92,1),(b5,1),(b67,2),(b14,1),(b229,2),(b153,1),(b179,1),(b173,1),(b235,1),(b157,1),(b45,2),(b274,2),(b404,1),(b134,1),(b564,1),(b713,1),(b158,1),(b636,1),(b543,1),(b1187,1),(b1475,1),(b549,1),(b881,1),(b230,1),(b1476,1),(b183,1),(b1005,1),(b275,1),(b406,1),(b975,1),(b467,1),(b1090,1),(b1477,1),(b1093,1),(b160,1),(b26,1),(b1007,1),(b1009,1),(b1478,1),(b258,1),(b1487,1)],8),
    ([(b0,120),(b1,38),(b3,17),(b2,17),(b6,6),(b12,4),(b15,6),(b10,2),(b42,2),(b4,4),(b20,2),(b35,2),(b8,2),(b21,1),(b17,2),(b29,2),(b32,2),(b18,3),(b78,2),(b11,1),(b53,2),(b27,1),(b67,1),(b31,1),(b77,1),(b178,1),(b172,1),(b23,1),(b229,1),(b153,1),(b33,1),(b392,1),(b24,1),(b243,1),(b289,1),(b490,1),(b173,2),(b922,2),(b48,1),(b165,1),(b274,1),(b273,1),(b1010,1),(b474,1),(b74,1),(b1011,1),(b186,1),(b1097,1),(b379,1),(b278,1),(b728,1),(b978,1),(b162,1),(b175,1),(b737,1),(b1488,1),(b275,1),(b419,1),(b1489,1),(b545,1),(b438,1),(b237,1),(b263,1),(b1491,1),(b1499,1)],8),
    ([(b0,89),(b1,39),(b3,15),(b2,13),(b9,7),(b6,9),(b12,2),(b15,4),(b10,3),(b42,1),(b4,2),(b20,3),(b35,2),(b8,4),(b21,3),(b50,2),(b29,2),(b32,1),(b78,2),(b11,1),(b53,2),(b31,1),(b103,1),(b264,1),(b171,1),(b25,1),(b388,1),(b380,1),(b76,1),(b692,1),(b157,1),(b274,2),(b322,1),(b46,1),(b168,1),(b134,1),(b440,1),(b163,1),(b420,1),(b319,1),(b281,1),(b187,1),(b96,1),(b177,1),(b242,1),(b1501,1),(b186,1),(b780,1),(b1502,1),(b831,1),(b838,1),(b549,1),(b732,1),(b278,1),(b479,1),(b1503,1),(b275,1),(b225,1),(b975,1),(b241,1),(b266,1),(b1504,1),(b89,1),(b1506,1),(b167,1),(b1511,1),(b505,1)],8),
    ([(b0,116),(b1,34),(b3,17),(b2,15),(b9,11),(b6,7),(b12,4),(b15,6),(b10,3),(b42,3),(b4,2),(b35,2),(b8,1),(b21,1),(b50,1),(b17,2),(b18,1),(b78,2),(b36,1),(b27,1),(b43,2),(b5,1),(b31,1),(b103,1),(b16,2),(b77,1),(b58,1),(b172,1),(b56,1),(b33,1),(b182,1),(b38,1),(b73,1),(b171,1),(b243,1),(b34,2),(b289,1),(b47,2),(b179,1),(b79,1),(b173,1),(b164,1),(b157,1),(b155,1),(b105,2),(b166,1),(b188,1),(b281,1),(b1187,1),(b267,1),(b612,1),(b187,1),(b242,1),(b1512,1),(b63,1),(b209,1),(b483,1),(b278,1),(b159,1),(b978,1),(b183,1),(b1513,1),(b228,1),(b506,1),(b90,1),(b1489,1),(b170,1),(b237,1),(b507,1),(b715,1),(b756,1),(b510,1)],8)]
    421 758537157807219117581784517966775287734241688697974416469312831034202543216410799449923583738966112889421872931134679783613943600746608577509079234355721464903953401488745164904944331801683587942150902537689522764156238445722730196966391462377720255945924488869510640891743282461576555087018027081388217435644137440380568207360000000000000000 431 994579480508798853245166464861964542853640369163930918084380000417670392936425680967549934758578011862228790992760279812383845886360932020017339443694138197874465567730440628397629991786942173822040834902436619636741915245762136902641951473855236595404397289645891501482204110010646138641348733498168611239113580025604682939747555449241600000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass431 : Run 431 994579480508798853245166464861964542853640369163930918084380000417670392936425680967549934758578011862228790992760279812383845886360932020017339443694138197874465567730440628397629991786942173822040834902436619636741915245762136902641951473855236595404397289645891501482204110010646138641348733498168611239113580025604682939747555449241600000000000000 441 1325788040149907352635021566337350546828560141988659093953717329656816435211981281689516481613991287745823848664699490067783978088917430970824845376538342782421555381479726422062156101354688218135710878470293715688918908535847914277471588112039864824480178499706521991116486582922944326775615712103478950259307156936957310225686200320000000000000000000000000000 :=
  sound [
    ([(b0,122),(b1,49),(b3,14),(b2,17),(b9,9),(b6,5),(b12,6),(b15,6),(b10,2),(b42,2),(b4,3),(b20,2),(b35,2),(b8,1),(b21,3),(b50,2),(b17,2),(b29,1),(b32,1),(b18,1),(b78,3),(b53,3),(b40,1),(b31,1),(b103,1),(b77,1),(b178,1),(b55,1),(b68,1),(b243,1),(b34,1),(b490,1),(b213,2),(b79,1),(b388,1),(b211,1),(b661,1),(b91,1),(b45,1),(b274,1),(b384,1),(b168,1),(b565,1),(b245,1),(b28,2),(b743,1),(b114,1),(b188,1),(b281,1),(b72,1),(b780,1),(b95,1),(b831,1),(b7,1),(b230,1),(b327,1),(b512,1),(b720,1),(b275,1),(b832,1),(b225,1),(b152,1),(b710,1),(b241,1),(b854,1),(b758,1),(b611,1),(b836,1),(b515,1)],8),
    ([(b0,138),(b1,37),(b3,11),(b2,14),(b9,9),(b6,6),(b12,4),(b15,3),(b10,2),(b42,1),(b4,2),(b20,4),(b8,4),(b50,2),(b17,2),(b29,3),(b32,1),(b78,2),(b36,2),(b53,1),(b92,2),(b27,1),(b43,1),(b5,1),(b67,1),(b16,2),(b77,1),(b51,1),(b178,1),(b172,1),(b55,1),(b56,1),(b153,1),(b69,2),(b65,1),(b179,1),(b79,1),(b48,1),(b274,1),(b253,1),(b134,1),(b281,1),(b636,1),(b516,1),(b96,1),(b346,1),(b13,1),(b863,1),(b837,1),(b283,1),(b278,1),(b99,1),(b533,1),(b228,1),(b1393,1),(b275,1),(b839,1),(b975,1),(b286,1),(b90,1),(b613,1),(b1219,1),(b760,1),(b1043,1),(b705,1),(b102,1),(b519,1),(b1224,1)],8),
    ([(b0,113),(b1,36),(b3,7),(b2,16),(b9,8),(b6,6),(b12,3),(b15,5),(b10,3),(b42,3),(b4,2),(b35,3),(b8,2),(b29,1),(b78,2),(b53,2),(b5,1),(b103,1),(b77,1),(b14,1),(b51,1),(b56,2),(b153,1),(b24,1),(b182,1),(b34,1),(b65,1),(b289,1),(b179,2),(b79,1),(b388,1),(b104,1),(b48,1),(b91,1),(b322,1),(b273,1),(b521,1),(b28,1),(b158,1),(b543,1),(b74,1),(b1160,1),(b13,1),(b238,1),(b841,1),(b511,1),(b230,1),(b278,1),(b533,1),(b707,1),(b106,1),(b550,1),(b614,1),(b978,1),(b1395,1),(b762,1),(b1226,1),(b225,1),(b1167,1),(b419,1),(b524,1),(b160,1),(b237,1),(b167,1),(b1228,1),(b1514,1),(b1521,1)],8),
    ([(b0,118),(b1,45),(b3,18),(b2,17),(b9,4),(b6,4),(b12,5),(b15,2),(b10,3),(b42,3),(b4,2),(b20,1),(b35,1),(b8,5),(b21,6),(b50,1),(b78,1),(b36,1),(b11,1),(b92,1),(b5,1),(b67,1),(b103,1),(b14,1),(b87,1),(b171,1),(b34,1),(b289,1),(b151,1),(b179,1),(b213,1),(b76,1),(b30,1),(b332,1),(b157,1),(b165,1),(b420,1),(b436,1),(b543,1),(b242,1),(b1522,1),(b553,1),(b107,1),(b534,1),(b344,1),(b145,1),(b162,1),(b228,1),(b744,1),(b93,1),(b26,1),(b241,1),(b149,1),(b170,1),(b438,1),(b1523,1),(b1524,1),(b167,1),(b999,1),(b1015,1),(b1235,1),(b539,1),(b1003,1),(b1529,1)],8),
    ([(b0,145),(b1,35),(b3,21),(b2,9),(b9,7),(b6,8),(b12,2),(b15,4),(b10,1),(b42,2),(b20,2),(b35,1),(b8,2),(b21,1),(b50,1),(b78,1),(b36,1),(b92,1),(b27,1),(b5,2),(b31,1),(b103,1),(b77,1),(b51,1),(b178,2),(b229,2),(b56,1),(b87,1),(b73,1),(b243,1),(b34,2),(b25,1),(b289,1),(b213,1),(b76,1),(b157,1),(b45,1),(b46,1),(b1530,1),(b134,1),(b440,1),(b163,1),(b713,1),(b13,1),(b753,1),(b230,1),(b150,1),(b1188,1),(b1531,1),(b183,1),(b1005,1),(b1533,1),(b52,1),(b1018,1),(b975,1),(b37,1),(b1007,1),(b170,1),(b1535,1),(b754,1),(b1536,1),(b547,1),(b196,1),(b1465,1),(b1193,1),(b1196,1),(b1540,1)],8),
    ([(b0,145),(b1,46),(b3,11),(b2,16),(b9,7),(b6,11),(b12,1),(b15,3),(b10,3),(b42,1),(b4,2),(b20,4),(b8,2),(b50,1),(b17,2),(b29,3),(b18,3),(b78,3),(b11,1),(b154,1),(b40,1),(b16,1),(b14,1),(b51,1),(b178,2),(b229,1),(b182,1),(b38,1),(b73,1),(b34,1),(b125,1),(b47,1),(b127,1),(b164,1),(b157,1),(b45,1),(b46,1),(b105,1),(b156,1),(b205,1),(b1010,1),(b74,1),(b95,1),(b1019,1),(b64,1),(b209,1),(b1541,1),(b978,1),(b755,1),(b1542,1),(b643,1),(b248,1),(b385,1),(b202,1),(b1199,1),(b1202,1),(b552,1),(b330,1),(b1544,1),(b1546,1),(b1469,1),(b387,1),(b1322,1)],8),
    ([(b0,111),(b1,48),(b3,22),(b2,11),(b9,6),(b6,11),(b12,4),(b15,6),(b42,2),(b4,5),(b20,1),(b35,2),(b21,2),(b50,2),(b100,1),(b17,2),(b78,1),(b36,1),(b53,1),(b103,1),(b77,1),(b57,1),(b51,1),(b69,1),(b34,1),(b47,1),(b127,1),(b647,1),(b388,1),(b76,1),(b211,1),(b447,1),(b48,1),(b157,1),(b208,1),(b1119,1),(b555,1),(b205,1),(b96,1),(b346,1),(b207,1),(b389,1),(b511,1),(b1547,1),(b1208,1),(b209,1),(b554,1),(b333,1),(b534,1),(b977,1),(b1548,1),(b1471,1),(b390,1),(b252,1),(b1550,1),(b1551,1),(b391,1),(b385,1),(b980,1),(b982,1),(b539,1),(b387,1),(b1326,1),(b1322,1)],8),
    ([(b0,95),(b1,39),(b3,19),(b2,17),(b9,2),(b6,7),(b12,7),(b15,6),(b42,1),(b4,1),(b20,2),(b8,5),(b100,1),(b17,2),(b29,1),(b32,1),(b78,2),(b36,1),(b11,1),(b53,2),(b43,2),(b5,1),(b67,1),(b103,2),(b77,1),(b51,1),(b56,1),(b24,1),(b34,1),(b259,1),(b179,1),(b127,1),(b76,1),(b719,1),(b211,1),(b897,1),(b274,1),(b342,1),(b293,1),(b208,1),(b28,1),(b564,1),(b306,1),(b281,1),(b1552,1),(b389,1),(b1060,1),(b727,1),(b1061,1),(b714,1),(b1553,1),(b1548,1),(b236,1),(b1063,1),(b396,1),(b275,1),(b225,1),(b390,1),(b1064,1),(b995,1),(b391,1),(b998,1),(b109,1),(b547,1),(b731,1),(b717,1),(b1334,1),(b1326,1)],8),
    ([(b0,120),(b1,48),(b3,15),(b2,9),(b9,8),(b6,10),(b12,4),(b15,2),(b10,2),(b42,1),(b4,1),(b20,1),(b35,4),(b8,3),(b21,1),(b100,1),(b17,2),(b29,2),(b32,2),(b78,2),(b36,1),(b53,2),(b92,1),(b5,1),(b67,1),(b31,2),(b103,1),(b16,1),(b14,1),(b172,1),(b153,2),(b33,1),(b24,1),(b69,1),(b79,1),(b127,1),(b210,1),(b235,1),(b30,1),(b157,1),(b165,1),(b274,1),(b342,1),(b500,1),(b245,1),(b134,1),(b166,1),(b110,1),(b1100,1),(b718,1),(b242,1),(b111,1),(b1067,1),(b629,1),(b278,1),(b1553,1),(b327,1),(b1071,1),(b825,1),(b228,1),(b396,1),(b115,1),(b275,1),(b975,1),(b1009,1),(b552,1),(b967,1),(b756,1),(b723,1),(b735,1),(b1338,1),(b1334,1)],8),
    ([(b0,127),(b1,40),(b3,16),(b2,14),(b9,10),(b6,4),(b12,3),(b15,7),(b10,2),(b42,1),(b4,3),(b20,3),(b35,1),(b8,3),(b21,1),(b18,1),(b78,3),(b11,1),(b53,3),(b154,1),(b5,1),(b31,2),(b16,1),(b77,1),(b51,1),(b178,1),(b172,1),(b55,2),(b56,1),(b112,1),(b153,1),(b171,1),(b243,1),(b34,1),(b25,1),(b520,1),(b719,1),(b210,1),(b630,1),(b322,1),(b500,1),(b113,1),(b921,1),(b28,1),(b188,1),(b776,1),(b1100,1),(b816,1),(b736,1),(b74,1),(b1011,1),(b242,1),(b389,1),(b1060,1),(b186,1),(b1061,1),(b554,1),(b230,1),(b483,1),(b278,1),(b815,1),(b978,1),(b1063,1),(b225,1),(b1064,1),(b1394,1),(b438,1),(b726,1),(b758,1),(b1338,1),(b505,1)],8)]
    431 994579480508798853245166464861964542853640369163930918084380000417670392936425680967549934758578011862228790992760279812383845886360932020017339443694138197874465567730440628397629991786942173822040834902436619636741915245762136902641951473855236595404397289645891501482204110010646138641348733498168611239113580025604682939747555449241600000000000000 441 1325788040149907352635021566337350546828560141988659093953717329656816435211981281689516481613991287745823848664699490067783978088917430970824845376538342782421555381479726422062156101354688218135710878470293715688918908535847914277471588112039864824480178499706521991116486582922944326775615712103478950259307156936957310225686200320000000000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass441 : Run 441 1325788040149907352635021566337350546828560141988659093953717329656816435211981281689516481613991287745823848664699490067783978088917430970824845376538342782421555381479726422062156101354688218135710878470293715688918908535847914277471588112039864824480178499706521991116486582922944326775615712103478950259307156936957310225686200320000000000000000000000000000 451 1993302285606439647831373440878811137480758350703599193459535706424796287674027024747477444895453548276659104342474018402600946252246481393379082480109266465754103886907939168595598566021657058188496343872112946940688314801538713267015490735759655692948383702562712375476158090568562072618139930261754020919649491608728736594353797938338673368783830248325120000000000000 :=
  sound [
    ([(b0,136),(b1,37),(b3,28),(b2,11),(b9,6),(b6,8),(b12,4),(b15,5),(b10,2),(b42,1),(b4,2),(b20,4),(b35,2),(b8,3),(b21,1),(b50,1),(b29,2),(b32,2),(b18,1),(b78,2),(b36,2),(b53,2),(b27,1),(b67,1),(b31,1),(b16,1),(b77,1),(b14,1),(b51,1),(b56,1),(b24,1),(b243,1),(b490,1),(b179,1),(b76,1),(b30,1),(b304,1),(b274,1),(b46,1),(b253,1),(b440,1),(b564,1),(b816,1),(b1327,1),(b187,1),(b74,1),(b346,1),(b389,1),(b445,1),(b1067,1),(b1020,1),(b1071,1),(b183,1),(b228,1),(b115,1),(b506,1),(b419,1),(b1022,1),(b1023,1),(b952,1),(b1025,1),(b760,1),(b507,1),(b452,1),(b953,1),(b1029,1),(b510,1)],8),
    ([(b0,92),(b1,47),(b3,12),(b2,13),(b9,5),(b6,7),(b12,3),(b15,3),(b10,2),(b4,1),(b20,2),(b35,2),(b8,4),(b50,1),(b100,1),(b17,1),(b32,2),(b78,3),(b40,2),(b27,1),(b5,1),(b31,1),(b103,2),(b16,1),(b77,1),(b51,1),(b178,1),(b56,1),(b153,1),(b38,1),(b34,2),(b65,1),(b47,1),(b213,1),(b76,1),(b210,1),(b420,1),(b188,2),(b158,1),(b281,1),(b72,1),(b1030,1),(b1160,1),(b242,1),(b511,1),(b186,1),(b954,1),(b230,1),(b1031,1),(b1032,1),(b512,1),(b1554,1),(b762,1),(b236,1),(b225,1),(b1167,1),(b1033,1),(b160,1),(b957,1),(b248,1),(b1036,1),(b1037,1),(b457,1),(b515,1),(b1557,1),(b1562,1),(b1568,1)],8),
    ([(b0,127),(b1,34),(b3,27),(b2,19),(b9,2),(b6,6),(b12,5),(b15,4),(b10,4),(b42,2),(b4,2),(b20,1),(b35,1),(b8,3),(b21,1),(b29,1),(b18,1),(b78,2),(b11,1),(b53,1),(b92,1),(b43,1),(b5,1),(b67,1),(b16,1),(b51,1),(b172,1),(b229,1),(b153,1),(b75,1),(b87,1),(b69,1),(b243,1),(b151,1),(b79,1),(b127,1),(b210,1),(b922,1),(b273,1),(b105,1),(b276,1),(b281,1),(b516,1),(b1569,1),(b187,1),(b973,1),(b346,1),(b445,1),(b63,1),(b186,1),(b95,1),(b379,1),(b1570,1),(b1039,1),(b327,1),(b162,1),(b228,2),(b1571,1),(b467,1),(b252,1),(b1040,1),(b1572,1),(b1574,1),(b237,1),(b519,1),(b441,1),(b108,1),(b1577,1),(b1581,1),(b410,1)],8),
    ([(b0,145),(b1,49),(b3,23),(b2,12),(b9,7),(b6,10),(b12,5),(b15,6),(b10,2),(b42,2),(b20,3),(b35,1),(b8,1),(b21,1),(b50,3),(b100,1),(b29,1),(b32,2),(b53,1),(b27,1),(b324,1),(b16,1),(b178,1),(b172,1),(b56,1),(b24,1),(b68,1),(b182,1),(b73,2),(b34,1),(b259,1),(b79,1),(b388,1),(b223,2),(b380,1),(b304,1),(b1319,1),(b521,1),(b400,1),(b105,1),(b28,1),(b163,1),(b188,1),(b474,1),(b187,1),(b96,1),(b74,1),(b442,1),(b1179,1),(b1582,1),(b139,1),(b443,1),(b1047,1),(b115,1),(b524,1),(b1022,1),(b308,1),(b241,1),(b1583,1),(b167,1),(b1025,1),(b1584,1),(b1051,1),(b611,1),(b1029,1),(b413,1)],8),
    ([(b0,121),(b1,41),(b3,14),(b2,17),(b9,7),(b6,4),(b12,2),(b15,6),(b10,2),(b42,1),(b4,1),(b8,2),(b21,1),(b100,1),(b17,3),(b29,1),(b78,1),(b36,1),(b11,1),(b53,1),(b154,1),(b40,2),(b27,2),(b31,1),(b16,1),(b178,1),(b56,1),(b24,1),(b182,1),(b73,1),(b171,1),(b34,1),(b520,2),(b127,1),(b76,1),(b30,1),(b48,1),(b164,1),(b274,2),(b247,1),(b500,1),(b188,1),(b436,1),(b205,1),(b1184,1),(b186,1),(b1585,1),(b209,1),(b310,1),(b415,1),(b283,1),(b958,1),(b815,1),(b1032,1),(b1586,1),(b1052,1),(b275,1),(b1033,1),(b961,1),(b286,1),(b613,1),(b170,1),(b1036,1),(b385,1),(b1037,1),(b1054,1),(b1043,1),(b418,1),(b403,1),(b387,1),(b1322,1)],8),
    ([(b0,126),(b1,32),(b3,14),(b2,17),(b9,7),(b6,6),(b12,2),(b15,3),(b10,1),(b42,4),(b4,4),(b20,1),(b8,5),(b21,1),(b17,1),(b32,1),(b78,1),(b36,1),(b11,1),(b53,1),(b92,1),(b27,1),(b5,2),(b31,1),(b77,1),(b51,1),(b23,1),(b56,1),(b153,1),(b182,2),(b73,1),(b217,1),(b65,1),(b289,1),(b589,1),(b211,1),(b30,1),(b332,1),(b157,1),(b45,1),(b274,1),(b404,1),(b208,1),(b134,1),(b28,1),(b636,1),(b376,1),(b265,1),(b41,1),(b909,1),(b187,1),(b973,1),(b389,1),(b209,1),(b1587,1),(b278,1),(b1588,1),(b1039,1),(b614,1),(b183,1),(b228,1),(b275,1),(b406,1),(b975,1),(b390,1),(b1040,1),(b189,1),(b391,1),(b1489,1),(b1057,1),(b1326,1),(b1058,1),(b341,1)],8),
    ([(b0,186),(b1,35),(b3,17),(b2,15),(b9,7),(b6,9),(b12,5),(b15,5),(b10,4),(b42,1),(b4,2),(b20,2),(b35,1),(b8,1),(b100,1),(b17,1),(b29,1),(b32,3),(b78,2),(b27,1),(b67,2),(b31,2),(b103,1),(b14,1),(b51,2),(b178,1),(b229,1),(b112,1),(b73,1),(b127,1),(b388,1),(b223,1),(b211,1),(b30,1),(b157,1),(b322,1),(b342,1),(b113,1),(b134,1),(b188,1),(b821,1),(b636,1),(b1059,1),(b97,1),(b64,1),(b209,1),(b230,1),(b278,1),(b479,1),(b978,1),(b190,1),(b1062,1),(b1047,1),(b396,1),(b975,1),(b545,1),(b167,1),(b1066,1),(b632,1),(b1334,1),(b1396,1)],8),
    ([(b0,242),(b1,39),(b3,17),(b2,17),(b9,7),(b6,6),(b12,3),(b15,4),(b10,1),(b4,2),(b20,2),(b35,1),(b8,3),(b21,3),(b50,1),(b17,1),(b29,2),(b18,2),(b78,4),(b36,1),(b11,1),(b40,1),(b27,1),(b5,1),(b67,1),(b31,2),(b103,1),(b16,1),(b57,1),(b153,1),(b33,1),(b69,1),(b73,1),(b34,1),(b179,1),(b211,1),(b46,1),(b168,1),(b114,1),(b1100,1),(b1187,1),(b267,1),(b780,1),(b209,1),(b549,1),(b1068,1),(b1069,1),(b728,1),(b1052,1),(b978,1),(b183,1),(b37,1),(b710,1),(b308,1),(b643,1),(b1589,1),(b170,1),(b634,1),(b1338,1),(b1600,1)],8),
    ([(b0,121),(b1,41),(b3,14),(b2,15),(b9,11),(b6,3),(b12,3),(b15,5),(b10,1),(b42,2),(b4,3),(b20,3),(b35,2),(b8,1),(b21,1),(b17,2),(b29,2),(b18,2),(b36,2),(b53,1),(b67,1),(b16,1),(b178,1),(b56,1),(b75,1),(b34,1),(b217,1),(b65,1),(b47,1),(b173,1),(b647,1),(b234,2),(b211,1),(b447,1),(b48,1),(b45,1),(b168,1),(b105,1),(b134,1),(b166,1),(b635,1),(b1079,1),(b49,1),(b816,1),(b464,1),(b389,1),(b780,1),(b209,1),(b310,1),(b732,1),(b1602,1),(b465,1),(b975,1),(b19,1),(b167,1),(b1603,1),(b756,1),(b472,1),(b1605,1),(b1608,1),(b1610,1),(b1616,1),(b1624,1)],8),
    ([(b0,123),(b1,29),(b3,22),(b2,22),(b9,5),(b6,7),(b12,5),(b15,10),(b10,2),(b42,2),(b4,4),(b20,3),(b8,2),(b21,1),(b50,1),(b100,1),(b17,1),(b29,1),(b32,2),(b36,3),(b53,1),(b5,2),(b67,2),(b31,1),(b16,1),(b51,1),(b55,1),(b69,1),(b65,1),(b211,1),(b30,1),(b28,1),(b743,1),(b114,1),(b473,1),(b281,1),(b636,1),(b49,1),(b1625,1),(b909,1),(b1626,1),(b475,1),(b1627,1),(b22,1),(b978,1),(b710,1),(b189,1),(b1629,1),(b1630,1),(b170,1),(b1631,1),(b758,1),(b1634,1),(b1636,1),(b1640,1),(b1642,1),(b1058,1),(b341,1),(b1646,1)],8)]
    441 1325788040149907352635021566337350546828560141988659093953717329656816435211981281689516481613991287745823848664699490067783978088917430970824845376538342782421555381479726422062156101354688218135710878470293715688918908535847914277471588112039864824480178499706521991116486582922944326775615712103478950259307156936957310225686200320000000000000000000000000000 451 1993302285606439647831373440878811137480758350703599193459535706424796287674027024747477444895453548276659104342474018402600946252246481393379082480109266465754103886907939168595598566021657058188496343872112946940688314801538713267015490735759655692948383702562712375476158090568562072618139930261754020919649491608728736594353797938338673368783830248325120000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass451 : Run 451 1993302285606439647831373440878811137480758350703599193459535706424796287674027024747477444895453548276659104342474018402600946252246481393379082480109266465754103886907939168595598566021657058188496343872112946940688314801538713267015490735759655692948383702562712375476158090568562072618139930261754020919649491608728736594353797938338673368783830248325120000000000000 461 3345322231190491092574811480008824986503255853613762427105824054920019586843443503142019158391522227009242610327339952527031942943568068083485117421465452989028000383777114910242993755144550226824471100237959105829190731224052345818595899578241014114302219481174865146085498332036724109051272261388320083074926139496399074570015533870749695260756629136521297920000000000000000000 :=
  sound [
    ([(b0,141),(b1,27),(b3,13),(b2,11),(b9,9),(b6,8),(b12,4),(b15,5),(b10,3),(b42,2),(b4,2),(b20,1),(b8,2),(b21,2),(b50,2),(b100,1),(b17,1),(b29,2),(b78,1),(b67,1),(b31,2),(b57,1),(b23,1),(b112,1),(b69,1),(b73,1),(b65,1),(b79,1),(b30,1),(b48,1),(b157,1),(b45,1),(b247,1),(b853,1),(b1647,1),(b560,1),(b543,1),(b1059,1),(b681,1),(b1648,1),(b131,1),(b478,1),(b186,1),(b64,1),(b1207,1),(b1649,1),(b1209,1),(b714,1),(b327,1),(b728,1),(b479,1),(b190,1),(b1062,1),(b1650,1),(b1211,1),(b1651,1),(b1652,1),(b1214,1),(b1653,1),(b760,1),(b1654,1),(b1658,1),(b142,1),(b1066,1),(b108,1),(b717,1),(b1660,1),(b1665,1)],8),
    ([(b0,136),(b1,40),(b3,14),(b2,11),(b9,6),(b6,7),(b12,2),(b15,5),(b10,2),(b42,2),(b4,3),(b20,4),(b35,1),(b8,2),(b21,1),(b50,1),(b100,1),(b17,3),(b29,1),(b18,1),(b78,2),(b27,2),(b5,1),(b31,1),(b103,1),(b58,1),(b51,1),(b172,1),(b33,1),(b24,1),(b69,2),(b303,1),(b34,1),(b65,1),(b289,1),(b490,1),(b179,2),(b388,1),(b210,1),(b30,1),(b922,1),(b157,1),(b165,1),(b400,1),(b28,1),(b1215,1),(b718,1),(b1666,1),(b133,1),(b187,1),(b1216,1),(b13,1),(b1217,1),(b1068,1),(b732,1),(b1069,1),(b533,1),(b522,1),(b139,1),(b1667,1),(b762,1),(b225,1),(b297,1),(b1668,1),(b248,1),(b144,1),(b1669,1),(b300,1),(b1670,1),(b302,1),(b723,1),(b1672,1),(b1675,1),(b1678,1)],8),
    ([(b0,128),(b1,35),(b3,17),(b2,19),(b9,9),(b6,4),(b12,8),(b15,3),(b10,4),(b42,1),(b4,2),(b20,2),(b35,1),(b8,4),(b21,1),(b17,3),(b29,1),(b32,2),(b78,2),(b36,3),(b53,1),(b43,1),(b5,2),(b67,1),(b31,1),(b98,1),(b14,1),(b51,3),(b75,1),(b87,1),(b24,1),(b303,1),(b38,1),(b73,1),(b25,1),(b217,1),(b30,1),(b332,1),(b157,1),(b138,1),(b247,1),(b188,1),(b1079,1),(b636,1),(b265,1),(b543,1),(b1225,1),(b446,1),(b525,1),(b1679,1),(b511,1),(b327,1),(b1680,1),(b307,1),(b550,1),(b147,1),(b228,1),(b236,1),(b744,1),(b252,1),(b1681,1),(b952,1),(b726,1),(b1682,1),(b1685,1),(b953,1),(b1562,1),(b1568,1)],8),
    ([(b0,127),(b1,42),(b3,30),(b2,20),(b9,6),(b6,10),(b12,6),(b15,7),(b10,3),(b4,3),(b20,2),(b35,1),(b8,3),(b21,1),(b50,1),(b29,2),(b32,2),(b18,1),(b78,1),(b11,1),(b92,3),(b27,1),(b67,1),(b31,1),(b103,1),(b77,1),(b51,1),(b178,1),(b172,1),(b182,1),(b73,1),(b34,1),(b259,1),(b65,1),(b289,1),(b79,1),(b91,1),(b46,1),(b168,1),(b713,1),(b265,1),(b74,1),(b13,1),(b1179,1),(b186,1),(b780,1),(b64,1),(b954,1),(b553,1),(b714,1),(b80,1),(b230,1),(b533,1),(b1686,1),(b183,1),(b1571,1),(b1687,1),(b308,1),(b1572,1),(b643,1),(b957,1),(b1688,1),(b82,1),(b237,1),(b1577,1),(b1581,1),(b925,1)],8),
    ([(b0,127),(b1,47),(b3,19),(b2,11),(b9,5),(b6,6),(b12,4),(b15,4),(b10,6),(b42,1),(b4,1),(b20,3),(b8,3),(b21,1),(b50,1),(b100,1),(b17,1),(b29,1),(b78,1),(b36,2),(b53,1),(b92,1),(b27,1),(b103,1),(b14,1),(b51,1),(b178,1),(b24,1),(b69,1),(b73,1),(b34,1),(b47,1),(b520,1),(b79,1),(b647,1),(b76,1),(b447,1),(b304,1),(b1319,1),(b400,1),(b500,1),(b276,1),(b1119,1),(b114,1),(b265,1),(b1184,1),(b543,1),(b718,1),(b187,1),(b445,2),(b63,1),(b186,1),(b1582,1),(b310,1),(b7,1),(b815,1),(b236,1),(b115,1),(b1022,1),(b241,1),(b1583,1),(b1025,1),(b705,1),(b931,1),(b856,1),(b1029,1),(b934,1),(b819,1),(b1692,1)],8),
    ([(b0,142),(b1,42),(b3,23),(b2,17),(b9,8),(b6,7),(b12,5),(b15,6),(b10,1),(b42,1),(b4,2),(b20,3),(b35,3),(b8,4),(b50,1),(b100,1),(b17,1),(b32,1),(b18,1),(b36,1),(b53,2),(b154,1),(b92,1),(b40,2),(b27,2),(b31,1),(b16,1),(b51,1),(b172,1),(b56,1),(b153,1),(b24,1),(b68,1),(b34,1),(b65,1),(b289,1),(b520,1),(b234,1),(b589,1),(b235,1),(b922,1),(b48,1),(b304,1),(b273,1),(b105,1),(b343,1),(b188,1),(b187,1),(b379,1),(b629,1),(b707,1),(b1032,1),(b1693,1),(b115,1),(b225,1),(b940,1),(b1033,1),(b864,1),(b1022,1),(b1036,1),(b1037,1),(b167,1),(b1191,1),(b1025,1),(b943,1),(b1696,1),(b1029,1),(b824,1)],8),
    ([(b0,115),(b1,43),(b3,15),(b2,20),(b9,4),(b6,5),(b12,6),(b15,5),(b10,5),(b42,3),(b4,2),(b20,2),(b8,3),(b17,2),(b36,1),(b11,1),(b53,1),(b40,2),(b27,1),(b5,1),(b31,1),(b73,1),(b171,1),(b34,2),(b137,1),(b520,1),(b79,1),(b380,1),(b630,1),(b332,1),(b48,1),(b274,1),(b134,1),(b188,1),(b973,1),(b242,1),(b7,1),(b1039,1),(b327,1),(b872,1),(b1032,1),(b1697,1),(b228,2),(b275,1),(b975,1),(b1033,1),(b1700,1),(b827,1),(b1040,1),(b961,1),(b1701,1),(b1198,1),(b170,1),(b438,1),(b1036,1),(b1037,1),(b237,1),(b830,1),(b947,1),(b1705,1),(b819,1),(b1708,1)],8),
    ([(b0,113),(b1,39),(b3,19),(b2,17),(b9,6),(b6,10),(b12,2),(b15,3),(b10,2),(b42,4),(b20,3),(b35,1),(b8,1),(b100,3),(b17,1),(b29,2),(b78,1),(b53,1),(b27,1),(b5,3),(b77,2),(b172,1),(b75,1),(b171,1),(b243,2),(b34,1),(b213,1),(b223,1),(b141,1),(b45,1),(b46,1),(b208,1),(b708,1),(b129,1),(b440,1),(b376,1),(b130,1),(b1160,1),(b973,1),(b13,1),(b97,1),(b63,1),(b95,1),(b969,1),(b881,1),(b1210,1),(b483,1),(b278,1),(b949,1),(b1039,1),(b978,1),(b1709,1),(b228,1),(b1047,1),(b1040,1),(b834,1),(b1710,1),(b970,1),(b241,1),(b144,1),(b1711,1),(b705,1),(b1391,1),(b1392,1),(b1051,1),(b856,1),(b1715,1),(b824,1)],8),
    ([(b0,125),(b1,42),(b3,19),(b2,16),(b9,6),(b6,5),(b12,1),(b15,4),(b10,3),(b42,1),(b4,5),(b20,1),(b35,3),(b8,2),(b21,1),(b100,1),(b17,1),(b32,3),(b78,1),(b36,1),(b53,1),(b40,1),(b27,1),(b43,1),(b67,1),(b31,1),(b77,1),(b14,2),(b51,1),(b229,1),(b56,1),(b153,2),(b68,1),(b38,1),(b73,1),(b34,1),(b25,1),(b47,1),(b490,1),(b520,1),(b213,1),(b127,1),(b223,1),(b235,1),(b332,1),(b138,1),(b500,1),(b134,1),(b343,1),(b166,1),(b268,1),(b636,1),(b96,1),(b973,1),(b64,1),(b407,1),(b101,1),(b629,1),(b230,1),(b707,1),(b1716,1),(b815,1),(b1052,1),(b145,1),(b147,1),(b236,1),(b1047,1),(b975,1),(b827,1),(b1719,1),(b93,1),(b840,1),(b864,1),(b26,1),(b545,1),(b149,1),(b1054,1),(b756,1),(b1722,1),(b1015,1),(b830,1)],8),
    ([(b0,162),(b1,46),(b3,23),(b2,23),(b9,10),(b6,9),(b12,2),(b15,8),(b10,2),(b42,4),(b4,3),(b35,1),(b8,5),(b21,1),(b50,2),(b100,1),(b17,1),(b29,1),(b32,1),(b18,1),(b78,1),(b36,1),(b53,2),(b92,1),(b40,1),(b27,1),(b5,1),(b16,1),(b77,2),(b57,1),(b51,1),(b55,1),(b229,1),(b153,1),(b174,1),(b69,1),(b243,1),(b34,2),(b25,1),(b217,1),(b47,1),(b79,1),(b630,1),(b235,1),(b157,1),(b1319,1),(b161,1),(b208,1),(b865,1),(b105,1),(b267,1),(b1004,1),(b64,1),(b549,1),(b629,1),(b534,1),(b872,1),(b150,1),(b1052,1),(b978,1),(b52,1),(b236,1),(b1018,1),(b231,1),(b834,1),(b233,1),(b1057,1),(b758,1),(b539,1),(b1281,1),(b819,1)],8)]
    451 1993302285606439647831373440878811137480758350703599193459535706424796287674027024747477444895453548276659104342474018402600946252246481393379082480109266465754103886907939168595598566021657058188496343872112946940688314801538713267015490735759655692948383702562712375476158090568562072618139930261754020919649491608728736594353797938338673368783830248325120000000000000 461 3345322231190491092574811480008824986503255853613762427105824054920019586843443503142019158391522227009242610327339952527031942943568068083485117421465452989028000383777114910242993755144550226824471100237959105829190731224052345818595899578241014114302219481174865146085498332036724109051272261388320083074926139496399074570015533870749695260756629136521297920000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass461 : Run 461 3345322231190491092574811480008824986503255853613762427105824054920019586843443503142019158391522227009242610327339952527031942943568068083485117421465452989028000383777114910242993755144550226824471100237959105829190731224052345818595899578241014114302219481174865146085498332036724109051272261388320083074926139496399074570015533870749695260756629136521297920000000000000000000 471 4998794346658487549260810781886802886710584309132734967354228685961416338978145574178769501796174053990008491858135774271539144920477357348598428488350047501891814859784263513757871043973129908148124666590677516700818680478172216318494124025504179377487862829356415216891917596153677497984634054224628783537303202155626367900419576063486596960427298285124536867225600000000000000000000000 :=
  sound [
    ([(b0,136),(b1,43),(b3,19),(b2,11),(b9,6),(b6,11),(b12,3),(b15,4),(b10,4),(b42,2),(b4,2),(b20,2),(b8,1),(b21,1),(b50,2),(b18,1),(b78,2),(b11,1),(b53,1),(b154,1),(b92,1),(b5,1),(b103,1),(b51,1),(b172,1),(b112,1),(b69,1),(b73,1),(b264,1),(b171,1),(b34,1),(b217,1),(b179,2),(b173,1),(b127,1),(b76,1),(b234,1),(b630,1),(b235,1),(b211,1),(b48,1),(b157,1),(b401,1),(b114,1),(b555,1),(b156,1),(b821,1),(b1187,1),(b242,1),(b95,1),(b881,1),(b407,1),(b1020,1),(b977,1),(b927,1),(b183,1),(b1723,1),(b840,1),(b961,1),(b1724,1),(b545,1),(b1023,1),(b1290,1),(b980,1),(b760,1),(b982,1),(b1726,1),(b547,1),(b1728,1),(b824,1),(b1731,1)],8),
    ([(b0,120),(b1,43),(b3,18),(b2,17),(b9,4),(b6,8),(b12,8),(b15,4),(b10,1),(b42,2),(b4,3),(b20,1),(b35,1),(b8,4),(b21,1),(b17,2),(b29,4),(b32,2),(b78,1),(b36,1),(b53,1),(b154,1),(b40,1),(b27,2),(b67,1),(b103,1),(b16,1),(b77,2),(b57,2),(b51,1),(b178,1),(b243,1),(b34,1),(b179,1),(b235,1),(b48,1),(b897,1),(b141,1),(b161,1),(b105,1),(b376,1),(b96,1),(b1030,1),(b937,1),(b1732,1),(b97,1),(b1733,1),(b969,1),(b549,1),(b1734,1),(b629,1),(b1031,1),(b1548,1),(b762,1),(b236,1),(b744,1),(b995,1),(b827,1),(b308,1),(b1735,1),(b970,1),(b998,1),(b1736,1),(b552,1),(b830,1),(b1741,1),(b1562,1),(b1568,1)],8),
    ([(b0,119),(b1,46),(b3,16),(b2,13),(b9,5),(b6,5),(b12,4),(b15,8),(b10,4),(b42,3),(b4,1),(b20,2),(b35,1),(b8,3),(b50,1),(b17,2),(b29,2),(b36,1),(b11,1),(b53,1),(b92,1),(b40,1),(b27,1),(b67,1),(b16,1),(b14,1),(b178,1),(b75,1),(b87,1),(b182,1),(b73,1),(b243,1),(b34,1),(b173,1),(b127,1),(b630,1),(b332,1),(b141,1),(b322,1),(b305,1),(b208,1),(b105,1),(b134,1),(b713,1),(b973,1),(b13,1),(b97,1),(b186,1),(b969,1),(b753,1),(b1742,1),(b310,1),(b554,1),(b407,1),(b1553,1),(b1637,1),(b1470,1),(b1164,1),(b1571,1),(b975,1),(b1743,1),(b834,1),(b1572,1),(b970,1),(b1009,1),(b1688,1),(b248,1),(b237,1),(b754,1),(b1745,1),(b1577,1),(b1581,1),(b505,1)],8),
    ([(b0,129),(b1,53),(b3,20),(b2,19),(b9,8),(b6,9),(b12,3),(b15,5),(b10,5),(b42,1),(b4,5),(b20,2),(b35,1),(b8,1),(b21,1),(b50,1),(b100,1),(b17,2),(b29,1),(b36,1),(b11,1),(b53,1),(b40,1),(b27,1),(b43,1),(b5,2),(b67,1),(b16,1),(b77,1),(b57,1),(b14,1),(b153,1),(b33,1),(b73,1),(b34,2),(b179,1),(b213,1),(b127,1),(b211,2),(b1319,1),(b161,1),(b400,1),(b105,1),(b114,1),(b555,1),(b140,1),(b564,1),(b187,1),(b1011,1),(b973,1),(b63,1),(b1582,1),(b1472,1),(b1180,1),(b977,1),(b978,1),(b927,1),(b222,1),(b506,1),(b755,1),(b225,1),(b252,1),(b1746,1),(b840,1),(b308,1),(b241,1),(b1583,1),(b980,1),(b507,1),(b982,1),(b452,1),(b1102,1),(b510,1)],8),
    ([(b0,119),(b1,46),(b3,18),(b2,21),(b9,13),(b6,10),(b12,3),(b15,10),(b10,5),(b42,2),(b4,3),(b20,1),(b35,1),(b21,2),(b100,1),(b17,2),(b29,1),(b78,2),(b53,1),(b154,1),(b40,2),(b27,2),(b5,1),(b67,1),(b57,1),(b178,1),(b229,1),(b56,1),(b153,1),(b68,1),(b182,1),(b34,1),(b259,1),(b47,1),(b520,1),(b213,1),(b173,1),(b48,1),(b897,1),(b141,1),(b274,1),(b46,1),(b188,1),(b72,1),(b1187,1),(b44,1),(b74,1),(b937,1),(b1179,1),(b1747,1),(b95,1),(b64,1),(b1236,1),(b310,1),(b7,1),(b292,1),(b1748,1),(b139,1),(b1749,1),(b224,1),(b183,1),(b512,1),(b228,1),(b995,1),(b1473,1),(b763,1),(b438,1),(b998,1),(b457,1),(b1474,1),(b1104,1),(b515,1),(b251,1)],8),
    ([(b0,157),(b1,39),(b3,18),(b2,20),(b9,4),(b6,9),(b12,3),(b15,5),(b10,4),(b42,1),(b4,2),(b20,2),(b35,1),(b8,3),(b21,2),(b50,2),(b100,2),(b17,2),(b29,2),(b78,1),(b36,1),(b53,1),(b5,1),(b16,2),(b178,2),(b229,2),(b33,1),(b392,1),(b24,1),(b69,2),(b34,2),(b47,1),(b520,1),(b76,1),(b332,1),(b45,1),(b46,1),(b293,1),(b500,1),(b59,1),(b326,1),(b440,1),(b555,1),(b140,1),(b1184,1),(b227,1),(b516,1),(b96,1),(b1475,1),(b753,1),(b907,1),(b230,1),(b1476,1),(b815,1),(b977,1),(b236,1),(b222,1),(b1651,1),(b467,1),(b329,1),(b1009,1),(b1105,1),(b1750,1),(b754,1),(b980,1),(b1752,1),(b1658,1),(b982,1),(b519,1),(b1102,1),(b258,1)],8),
    ([(b0,110),(b1,41),(b3,17),(b2,20),(b9,10),(b6,7),(b12,3),(b15,6),(b10,2),(b42,4),(b4,4),(b20,3),(b35,1),(b8,4),(b21,1),(b17,3),(b29,2),(b18,1),(b36,1),(b53,2),(b92,1),(b27,1),(b5,1),(b31,1),(b51,1),(b178,1),(b392,1),(b182,1),(b38,1),(b34,1),(b47,1),(b179,1),(b589,1),(b897,1),(b141,1),(b165,1),(b521,1),(b28,1),(b166,1),(b718,1),(b1666,1),(b474,1),(b1187,1),(b446,1),(b1011,1),(b13,1),(b421,1),(b63,1),(b1753,1),(b95,1),(b753,1),(b1754,1),(b550,1),(b224,1),(b183,1),(b755,1),(b995,1),(b524,1),(b308,1),(b1106,1),(b998,1),(b754,1),(b756,1),(b450,1),(b1104,1),(b856,1),(b263,1),(b455,1),(b1755,1)],8),
    ([(b0,131),(b1,53),(b3,13),(b2,25),(b9,7),(b6,6),(b12,3),(b15,6),(b10,3),(b42,3),(b4,3),(b20,1),(b35,1),(b8,2),(b21,1),(b29,1),(b78,1),(b36,1),(b27,1),(b31,1),(b14,1),(b178,1),(b55,1),(b56,1),(b68,1),(b264,1),(b34,1),(b25,1),(b30,2),(b91,1),(b45,1),(b274,2),(b168,1),(b343,1),(b28,1),(b436,1),(b265,1),(b227,1),(b909,1),(b96,1),(b242,1),(b63,1),(b780,1),(b553,1),(b310,1),(b327,1),(b1020,1),(b479,1),(b1110,1),(b275,1),(b1756,1),(b755,1),(b864,1),(b1168,1),(b189,1),(b1009,1),(b266,1),(b545,1),(b1105,1),(b1023,1),(b237,1),(b758,1),(b459,1),(b1172,1),(b1174,1),(b60,1),(b463,1),(b856,1),(b1757,1)],8),
    ([(b0,128),(b1,36),(b3,22),(b2,15),(b9,8),(b6,9),(b12,5),(b15,7),(b10,2),(b42,5),(b20,3),(b21,1),(b50,2),(b100,1),(b17,1),(b29,1),(b36,2),(b11,1),(b92,1),(b40,1),(b27,1),(b43,1),(b5,1),(b98,1),(b14,1),(b178,1),(b172,1),(b112,1),(b33,1),(b68,1),(b243,1),(b47,1),(b71,1),(b213,1),(b173,1),(b388,1),(b30,1),(b639,1),(b157,1),(b45,1),(b274,1),(b46,1),(b343,1),(b936,1),(b72,1),(b267,1),(b1030,1),(b1011,1),(b1179,1),(b209,1),(b549,1),(b292,1),(b278,1),(b872,1),(b1031,1),(b1748,1),(b139,1),(b1749,1),(b371,1),(b190,1),(b1182,1),(b275,1),(b864,1),(b1758,1),(b1489,1),(b241,1),(b39,1),(b1106,1),(b62,1),(b1759,1),(b1760,1),(b167,1),(b760,1),(b468,1),(b469,1),(b1761,1),(b403,1)],8),
    ([(b0,127),(b1,39),(b3,22),(b2,12),(b9,5),(b6,6),(b12,3),(b15,9),(b4,3),(b35,2),(b21,1),(b50,2),(b29,1),(b78,2),(b53,2),(b92,1),(b40,1),(b27,1),(b31,3),(b103,2),(b16,1),(b51,1),(b23,1),(b229,1),(b56,1),(b75,1),(b24,1),(b69,1),(b73,2),(b65,1),(b47,1),(b179,2),(b79,1),(b173,1),(b127,1),(b388,1),(b211,1),(b274,1),(b404,1),(b293,1),(b105,1),(b114,1),(b1184,1),(b687,1),(b41,1),(b1187,1),(b445,1),(b1762,1),(b881,1),(b714,1),(b80,1),(b907,1),(b377,1),(b1763,1),(b278,1),(b872,1),(b183,1),(b1764,1),(b762,1),(b1110,1),(b406,1),(b66,1),(b710,1),(b476,1),(b1766,1),(b170,1),(b477,1),(b438,1),(b82,1),(b999,1),(b1003,1),(b717,1),(b925,1)],8)]
    461 3345322231190491092574811480008824986503255853613762427105824054920019586843443503142019158391522227009242610327339952527031942943568068083485117421465452989028000383777114910242993755144550226824471100237959105829190731224052345818595899578241014114302219481174865146085498332036724109051272261388320083074926139496399074570015533870749695260756629136521297920000000000000000000 471 4998794346658487549260810781886802886710584309132734967354228685961416338978145574178769501796174053990008491858135774271539144920477357348598428488350047501891814859784263513757871043973129908148124666590677516700818680478172216318494124025504179377487862829356415216891917596153677497984634054224628783537303202155626367900419576063486596960427298285124536867225600000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass471 : Run 471 4998794346658487549260810781886802886710584309132734967354228685961416338978145574178769501796174053990008491858135774271539144920477357348598428488350047501891814859784263513757871043973129908148124666590677516700818680478172216318494124025504179377487862829356415216891917596153677497984634054224628783537303202155626367900419576063486596960427298285124536867225600000000000000000000000 481 9649973481051001299282550136291443102048734726243169870392167431328540880650204266368887020203673743564169317684653420002058579267682082362463494417536125231123802004680770700567351622677584009469368259203755040822265755470481854523429200135909181354378910255383054567077229371463638553037368830939283087008628184833715152018758468041056553983495946002291146396515718185086038835200000000000000000 :=
  sound [
    ([(b0,154),(b1,57),(b3,23),(b2,12),(b9,8),(b6,9),(b12,5),(b15,4),(b10,2),(b42,5),(b4,1),(b20,2),(b35,2),(b8,3),(b50,1),(b17,2),(b29,1),(b32,3),(b154,1),(b67,2),(b31,1),(b324,1),(b16,1),(b178,2),(b229,1),(b87,1),(b24,1),(b69,1),(b34,1),(b65,1),(b179,1),(b210,1),(b589,1),(b922,1),(b447,1),(b48,1),(b304,1),(b45,1),(b247,1),(b46,1),(b105,1),(b440,1),(b166,1),(b1767,1),(b281,1),(b1282,1),(b718,1),(b757,1),(b242,1),(b1753,1),(b70,1),(b881,1),(b714,1),(b1005,1),(b480,1),(b744,1),(b115,1),(b1022,1),(b1007,1),(b167,1),(b1025,1),(b756,1),(b723,1),(b931,1),(b403,1),(b717,1),(b1029,1),(b934,1)],8),
    ([(b0,110),(b1,41),(b3,14),(b2,13),(b9,6),(b6,8),(b12,7),(b15,5),(b10,2),(b4,4),(b20,1),(b35,2),(b8,2),(b50,1),(b100,1),(b29,2),(b32,1),(b18,1),(b78,1),(b36,1),(b11,1),(b53,1),(b92,1),(b40,1),(b27,1),(b16,1),(b98,1),(b55,1),(b69,2),(b38,1),(b73,1),(b264,1),(b171,2),(b243,1),(b34,1),(b65,1),(b47,1),(b79,1),(b211,1),(b759,1),(b48,1),(b404,1),(b105,1),(b713,1),(b281,1),(b1010,1),(b718,1),(b1187,1),(b267,1),(b294,1),(b1070,1),(b728,1),(b1032,1),(b481,1),(b336,1),(b183,1),(b1072,1),(b940,1),(b406,1),(b1033,1),(b961,1),(b170,1),(b438,1),(b1036,1),(b1037,1),(b1768,1),(b726,1),(b340,1),(b758,1),(b723,1),(b108,1),(b1076,1),(b403,1),(b943,1),(b1078,1)],8),
    ([(b0,159),(b1,55),(b3,17),(b2,20),(b9,8),(b6,5),(b12,2),(b15,5),(b10,3),(b42,3),(b4,2),(b20,1),(b35,2),(b8,3),(b21,1),(b50,1),(b17,2),(b29,1),(b32,3),(b78,1),(b36,1),(b53,1),(b92,1),(b27,2),(b43,1),(b5,1),(b67,2),(b51,3),(b178,1),(b229,1),(b56,1),(b87,1),(b79,1),(b30,1),(b157,1),(b45,1),(b404,1),(b342,1),(b46,1),(b105,1),(b28,1),(b440,1),(b306,1),(b281,1),(b636,1),(b376,1),(b337,1),(b909,1),(b973,1),(b63,1),(b732,1),(b1039,1),(b479,1),(b550,1),(b825,1),(b228,1),(b236,1),(b345,1),(b406,1),(b1168,1),(b1040,1),(b189,1),(b248,1),(b1769,1),(b726,1),(b760,1),(b1172,1),(b1084,1),(b1174,1),(b60,1),(b1088,1),(b947,1)],8),
    ([(b0,146),(b1,42),(b3,23),(b2,19),(b9,4),(b6,5),(b12,2),(b15,8),(b10,1),(b42,3),(b4,2),(b20,1),(b35,3),(b21,2),(b50,2),(b100,2),(b17,1),(b29,1),(b32,2),(b78,1),(b53,1),(b92,1),(b27,1),(b5,2),(b67,2),(b31,1),(b103,1),(b77,2),(b14,2),(b229,1),(b112,1),(b33,1),(b24,1),(b68,1),(b38,1),(b73,1),(b34,1),(b47,2),(b213,1),(b79,1),(b223,1),(b30,2),(b332,1),(b168,1),(b708,1),(b28,1),(b936,1),(b281,1),(b267,1),(b882,1),(b1179,1),(b63,1),(b780,1),(b553,1),(b230,1),(b949,1),(b1686,1),(b522,1),(b728,1),(b348,1),(b190,1),(b762,1),(b1182,1),(b1047,1),(b222,1),(b115,1),(b252,1),(b1090,1),(b1093,1),(b1339,1),(b1771,1),(b1772,1),(b62,1),(b438,1),(b529,1),(b856,1),(b1342,1)],8),
    ([(b0,111),(b1,43),(b3,17),(b2,21),(b9,9),(b6,5),(b12,3),(b15,4),(b10,3),(b42,2),(b4,2),(b20,1),(b8,3),(b21,1),(b50,1),(b17,4),(b32,1),(b36,2),(b53,1),(b5,2),(b77,1),(b98,1),(b51,1),(b178,1),(b229,1),(b153,1),(b87,1),(b68,1),(b182,1),(b73,1),(b171,1),(b243,1),(b34,2),(b25,1),(b259,1),(b179,2),(b213,1),(b79,2),(b388,1),(b211,1),(b30,1),(b48,1),(b639,1),(b46,1),(b384,1),(b105,1),(b343,1),(b440,1),(b1184,1),(b1773,1),(b882,1),(b525,1),(b74,1),(b346,1),(b13,1),(b421,1),(b1179,1),(b1004,1),(b186,1),(b64,1),(b1097,1),(b7,1),(b407,1),(b732,1),(b1343,1),(b728,1),(b1052,1),(b927,1),(b224,1),(b66,1),(b864,1),(b1345,1),(b961,1),(b530,1),(b116,1),(b819,1),(b1233,1)],8),
    ([(b0,130),(b1,35),(b3,21),(b2,13),(b9,6),(b6,4),(b12,1),(b15,4),(b10,5),(b42,2),(b4,1),(b20,1),(b35,1),(b8,2),(b21,2),(b50,3),(b100,2),(b17,1),(b29,3),(b78,1),(b154,1),(b40,1),(b27,1),(b43,1),(b5,1),(b67,2),(b31,1),(b16,1),(b77,2),(b14,1),(b55,1),(b229,1),(b56,1),(b24,1),(b69,1),(b38,1),(b73,1),(b34,1),(b217,1),(b65,1),(b47,1),(b490,1),(b71,1),(b388,1),(b76,1),(b589,1),(b692,1),(b141,1),(b161,1),(b168,1),(b105,1),(b326,1),(b401,1),(b376,1),(b1184,1),(b227,1),(b187,1),(b937,1),(b13,1),(b97,1),(b727,1),(b780,1),(b95,1),(b64,1),(b969,1),(b70,1),(b1356,1),(b732,1),(b533,1),(b1234,1),(b872,1),(b873,1),(b1357,1),(b744,1),(b329,1),(b970,1),(b532,1),(b1752,1),(b109,1),(b731,1),(b122,1),(b824,1),(b1240,1)],8),
    ([(b0,153),(b1,61),(b3,19),(b2,12),(b9,3),(b6,6),(b12,5),(b15,9),(b10,5),(b42,2),(b4,2),(b20,2),(b8,3),(b21,1),(b50,1),(b17,1),(b29,3),(b18,3),(b78,1),(b36,3),(b40,1),(b43,1),(b67,1),(b16,1),(b14,2),(b23,2),(b68,1),(b69,1),(b182,2),(b34,1),(b388,1),(b589,1),(b157,1),(b46,1),(b500,1),(b105,2),(b188,1),(b110,1),(b713,1),(b543,1),(b96,1),(b973,1),(b421,1),(b1367,1),(b63,1),(b1019,1),(b111,1),(b1754,1),(b123,1),(b1241,1),(b881,1),(b407,1),(b728,1),(b183,1),(b535,1),(b236,1),(b827,1),(b643,1),(b124,1),(b330,1),(b830,1),(b735,1),(b1246,1),(b1354,1)],8),
    ([(b0,120),(b1,42),(b3,17),(b2,12),(b9,14),(b6,8),(b12,3),(b15,4),(b10,4),(b42,1),(b4,1),(b20,2),(b35,2),(b8,2),(b50,1),(b100,1),(b17,1),(b29,2),(b32,2),(b78,2),(b36,1),(b11,1),(b154,1),(b92,2),(b27,2),(b5,1),(b103,1),(b16,1),(b57,1),(b178,2),(b55,1),(b112,1),(b68,1),(b73,1),(b243,1),(b34,1),(b125,1),(b289,1),(b47,1),(b647,1),(b388,1),(b235,1),(b447,1),(b91,1),(b45,2),(b322,1),(b126,1),(b161,1),(b208,1),(b105,1),(b113,1),(b736,1),(b1048,1),(b757,1),(b1355,1),(b1004,1),(b1774,1),(b732,1),(b333,1),(b629,1),(b904,1),(b1756,1),(b1247,1),(b422,1),(b834,1),(b854,1),(b423,1),(b167,1),(b1250,1),(b403,1),(b1778,1),(b1757,1),(b362,1),(b1366,1)],8),
    ([(b0,117),(b1,50),(b3,19),(b2,16),(b9,8),(b6,7),(b12,4),(b15,8),(b10,3),(b42,4),(b4,5),(b20,1),(b35,1),(b8,1),(b21,1),(b50,1),(b100,1),(b17,1),(b29,1),(b36,1),(b11,3),(b92,2),(b40,1),(b43,2),(b5,1),(b16,1),(b137,1),(b65,1),(b79,1),(b127,2),(b234,1),(b630,1),(b759,1),(b332,1),(b146,1),(b157,1),(b404,1),(b322,1),(b168,1),(b105,1),(b401,1),(b306,1),(b1403,1),(b281,1),(b13,1),(b863,1),(b238,1),(b186,1),(b780,1),(b1368,1),(b737,1),(b406,1),(b840,1),(b308,1),(b1253,1),(b170,1),(b248,1),(b1759,1),(b1779,1),(b1782,1),(b368,1),(b403,1),(b819,1),(b1374,1),(b505,1)],8),
    ([(b0,125),(b1,38),(b3,14),(b2,10),(b9,4),(b6,6),(b12,5),(b15,8),(b10,1),(b42,1),(b4,5),(b35,3),(b21,3),(b50,1),(b17,1),(b29,1),(b32,3),(b78,1),(b36,3),(b92,1),(b5,3),(b67,1),(b103,1),(b57,1),(b14,1),(b229,1),(b75,1),(b34,1),(b151,1),(b179,1),(b79,1),(b235,1),(b211,1),(b141,1),(b45,1),(b404,1),(b245,1),(b135,1),(b187,1),(b1059,1),(b238,1),(b310,1),(b629,1),(b1763,1),(b1783,1),(b534,1),(b327,1),(b1375,1),(b927,1),(b136,1),(b1062,1),(b506,1),(b225,1),(b406,1),(b252,1),(b212,1),(b545,1),(b438,1),(b1786,1),(b375,1),(b507,1),(b1787,1),(b1066,1),(b539,1),(b1379,1),(b1791,1),(b215,1),(b824,1),(b510,1)],8)]
    471 4998794346658487549260810781886802886710584309132734967354228685961416338978145574178769501796174053990008491858135774271539144920477357348598428488350047501891814859784263513757871043973129908148124666590677516700818680478172216318494124025504179377487862829356415216891917596153677497984634054224628783537303202155626367900419576063486596960427298285124536867225600000000000000000000000 481 9649973481051001299282550136291443102048734726243169870392167431328540880650204266368887020203673743564169317684653420002058579267682082362463494417536125231123802004680770700567351622677584009469368259203755040822265755470481854523429200135909181354378910255383054567077229371463638553037368830939283087008628184833715152018758468041056553983495946002291146396515718185086038835200000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass481 : Run 481 9649973481051001299282550136291443102048734726243169870392167431328540880650204266368887020203673743564169317684653420002058579267682082362463494417536125231123802004680770700567351622677584009469368259203755040822265755470481854523429200135909181354378910255383054567077229371463638553037368830939283087008628184833715152018758468041056553983495946002291146396515718185086038835200000000000000000 491 17892274667098580444804562076365944537524136394590493478893332391026440299023257645763349095413254902091165891750530214590412968786930983924906764163748415526352292111608699165088008653780862524603558627639534770898078530231962221109778245050247759186483399642267744776905751116372321282423852144592778190968295471127611508608664164571572504577551639981307207009891455561342178138521600000000000000000000000 :=
  sound [
    ([(b0,128),(b1,56),(b3,17),(b2,13),(b9,4),(b6,10),(b12,5),(b15,5),(b10,2),(b42,3),(b4,3),(b20,2),(b35,1),(b8,1),(b21,2),(b50,2),(b32,2),(b18,1),(b78,1),(b36,1),(b154,1),(b40,1),(b27,1),(b5,2),(b67,2),(b98,1),(b51,1),(b172,1),(b229,1),(b73,1),(b171,1),(b34,2),(b25,1),(b125,1),(b259,1),(b213,1),(b76,1),(b630,1),(b211,1),(b138,1),(b46,1),(b326,1),(b440,1),(b188,1),(b268,1),(b636,1),(b72,1),(b267,1),(b937,1),(b13,1),(b64,1),(b1792,1),(b831,1),(b838,1),(b549,1),(b1068,1),(b1793,1),(b1069,1),(b378,1),(b927,1),(b512,1),(b228,1),(b231,1),(b216,1),(b219,1),(b827,1),(b329,1),(b233,1),(b89,1),(b1795,1),(b167,1),(b1382,1),(b547,1),(b830,1),(b1796,1),(b1281,1),(b515,1)],8),
    ([(b0,113),(b1,39),(b3,19),(b2,19),(b9,5),(b6,10),(b12,4),(b15,2),(b10,2),(b42,5),(b4,2),(b20,3),(b35,1),(b50,1),(b100,1),(b17,1),(b29,3),(b18,1),(b78,1),(b11,1),(b53,2),(b43,2),(b5,1),(b67,1),(b16,1),(b77,1),(b14,1),(b172,1),(b229,1),(b153,1),(b75,1),(b68,1),(b174,1),(b69,2),(b182,1),(b38,1),(b73,1),(b264,1),(b243,1),(b47,1),(b179,1),(b520,1),(b213,1),(b79,1),(b173,1),(b234,1),(b235,1),(b661,1),(b447,1),(b168,1),(b500,1),(b208,1),(b865,1),(b105,1),(b1079,1),(b158,1),(b1797,1),(b72,1),(b516,1),(b937,1),(b13,1),(b220,1),(b63,1),(b1383,1),(b186,1),(b780,1),(b95,1),(b64,1),(b80,1),(b230,1),(b1384,1),(b728,1),(b815,1),(b221,1),(b1477,1),(b160,1),(b90,1),(b834,1),(b170,1),(b1290,1),(b82,1),(b552,1),(b519,1),(b1478,1),(b925,1)],8),
    ([(b0,146),(b1,56),(b3,38),(b2,17),(b9,9),(b6,8),(b12,5),(b15,9),(b10,3),(b42,2),(b4,5),(b20,2),(b35,3),(b8,3),(b21,2),(b50,2),(b17,3),(b29,2),(b32,1),(b78,2),(b36,1),(b53,2),(b40,1),(b5,1),(b31,1),(b16,1),(b14,1),(b178,1),(b23,1),(b229,1),(b112,2),(b68,1),(b69,3),(b182,1),(b34,2),(b490,1),(b520,1),(b127,1),(b388,1),(b235,1),(b332,1),(b91,1),(b45,1),(b521,1),(b500,1),(b245,1),(b166,1),(b187,1),(b96,1),(b74,1),(b242,1),(b1179,1),(b554,1),(b732,1),(b629,1),(b815,1),(b550,1),(b145,1),(b162,1),(b1488,1),(b225,1),(b93,1),(b524,1),(b840,1),(b26,1),(b149,1),(b756,1),(b1015,1),(b931,1),(b934,1)],8),
    ([(b0,146),(b1,49),(b3,19),(b2,24),(b9,6),(b6,6),(b12,3),(b15,4),(b10,2),(b42,3),(b4,6),(b20,3),(b35,1),(b8,3),(b21,2),(b50,2),(b17,2),(b29,2),(b18,1),(b78,1),(b53,1),(b92,1),(b5,1),(b16,1),(b57,1),(b55,1),(b153,1),(b73,1),(b243,1),(b34,2),(b25,1),(b179,1),(b76,1),(b630,1),(b404,1),(b105,1),(b134,1),(b163,1),(b188,1),(b564,1),(b436,1),(b158,1),(b265,1),(b1184,1),(b757,1),(b96,1),(b242,1),(b13,1),(b95,1),(b553,1),(b533,1),(b150,1),(b1021,1),(b52,1),(b228,1),(b1018,1),(b940,1),(b975,1),(b1477,1),(b160,1),(b248,1),(b758,1),(b441,1),(b1478,1),(b116,1),(b943,1),(b1801,1),(b1233,1)],8),
    ([(b0,119),(b1,24),(b3,25),(b2,21),(b9,10),(b6,7),(b12,3),(b15,5),(b10,2),(b42,1),(b4,1),(b20,3),(b35,2),(b8,2),(b21,1),(b50,1),(b100,1),(b17,4),(b32,2),(b78,1),(b53,1),(b154,1),(b5,1),(b31,1),(b16,2),(b14,1),(b23,1),(b153,1),(b243,1),(b34,1),(b25,1),(b490,1),(b179,1),(b213,1),(b589,1),(b235,1),(b759,1),(b164,1),(b105,1),(b156,1),(b543,1),(b313,1),(b96,1),(b74,1),(b442,1),(b95,1),(b283,1),(b629,1),(b230,1),(b1234,1),(b978,1),(b162,1),(b443,1),(b236,1),(b1488,1),(b252,1),(b1802,1),(b286,1),(b1804,1),(b167,1),(b760,1),(b1043,1),(b1805,1),(b947,1),(b122,1),(b116,1),(b1808,1),(b1240,1),(b1233,1)],8),
    ([(b0,129),(b1,44),(b3,25),(b2,18),(b9,9),(b6,5),(b12,4),(b15,4),(b10,3),(b42,5),(b4,1),(b35,2),(b8,2),(b21,2),(b50,1),(b100,2),(b17,1),(b78,1),(b36,1),(b11,1),(b154,1),(b92,1),(b5,2),(b67,1),(b31,1),(b103,1),(b324,1),(b16,1),(b229,1),(b56,1),(b33,1),(b182,1),(b171,1),(b34,1),(b259,1),(b289,2),(b76,1),(b719,1),(b630,1),(b157,1),(b708,1),(b28,1),(b326,1),(b163,1),(b140,1),(b540,1),(b281,1),(b96,2),(b186,1),(b1152,1),(b123,1),(b1241,1),(b283,1),(b949,1),(b327,1),(b1234,1),(b1020,1),(b873,1),(b1809,1),(b762,1),(b1454,1),(b222,1),(b329,1),(b286,1),(b170,1),(b1023,1),(b124,1),(b1752,1),(b441,1),(b1812,1),(b1102,1),(b122,1),(b1246,1),(b1240,1)],8),
    ([(b0,117),(b1,49),(b3,15),(b2,8),(b9,12),(b6,8),(b12,5),(b15,1),(b10,2),(b42,2),(b4,2),(b20,3),(b35,1),(b21,1),(b50,2),(b100,1),(b17,2),(b29,2),(b32,1),(b18,2),(b78,1),(b36,2),(b67,1),(b16,1),(b77,2),(b51,1),(b178,1),(b172,2),(b23,1),(b87,1),(b68,1),(b69,1),(b182,2),(b125,1),(b289,1),(b520,1),(b79,1),(b30,1),(b164,1),(b157,1),(b141,1),(b45,1),(b46,1),(b126,1),(b105,1),(b429,1),(b269,1),(b281,1),(b187,1),(b1030,1),(b44,1),(b13,1),(b442,1),(b421,1),(b131,1),(b1152,1),(b64,1),(b1754,1),(b123,1),(b1241,1),(b7,1),(b1813,1),(b533,1),(b1031,1),(b224,1),(b1454,1),(b443,1),(b1814,1),(b225,1),(b1247,1),(b1473,1),(b1815,1),(b124,1),(b1474,1),(b1104,1),(b441,1),(b1250,1),(b991,1),(b251,1),(b1246,1)],8),
    ([(b0,150),(b1,45),(b3,16),(b2,17),(b9,10),(b6,6),(b12,5),(b15,10),(b10,2),(b42,1),(b4,1),(b20,2),(b17,3),(b29,1),(b78,2),(b11,1),(b53,2),(b154,1),(b27,3),(b31,2),(b16,1),(b14,1),(b178,1),(b229,1),(b75,1),(b68,1),(b69,1),(b73,1),(b171,1),(b34,2),(b125,1),(b65,2),(b47,1),(b179,1),(b79,1),(b127,1),(b234,1),(b45,1),(b322,1),(b126,1),(b271,1),(b245,1),(b134,1),(b28,1),(b188,1),(b429,1),(b1100,1),(b49,1),(b227,1),(b543,1),(b133,1),(b1816,1),(b1059,1),(b1475,1),(b442,1),(b407,1),(b283,1),(b483,1),(b1476,1),(b994,1),(b1062,1),(b443,1),(b228,1),(b1247,1),(b212,1),(b1253,1),(b286,1),(b1817,1),(b1105,1),(b248,1),(b1043,1),(b1250,1),(b1066,1),(b976,1),(b258,1),(b215,1)],8),
    ([(b0,137),(b1,47),(b3,18),(b2,18),(b9,5),(b6,7),(b12,6),(b15,7),(b10,1),(b42,5),(b4,2),(b20,2),(b35,1),(b8,2),(b21,1),(b50,2),(b17,2),(b29,1),(b18,1),(b78,2),(b36,1),(b11,1),(b92,1),(b27,2),(b5,1),(b67,1),(b77,1),(b98,2),(b56,2),(b392,1),(b182,1),(b73,1),(b65,1),(b289,2),(b490,1),(b179,1),(b223,1),(b234,1),(b30,1),(b141,1),(b161,1),(b134,1),(b265,1),(b242,1),(b923,1),(b95,1),(b1068,1),(b1069,1),(b230,1),(b1020,1),(b1818,1),(b1819,1),(b1820,1),(b1651,1),(b975,1),(b216,1),(b219,1),(b252,1),(b1821,1),(b1253,1),(b1106,1),(b1023,1),(b1822,1),(b167,1),(b1658,1),(b452,1),(b196,1),(b986,1),(b1465,1),(b263,1),(b1827,1)],8),
    ([(b0,122),(b1,47),(b3,13),(b2,22),(b9,2),(b6,6),(b12,6),(b15,5),(b10,3),(b20,2),(b35,3),(b8,3),(b21,3),(b17,1),(b29,3),(b18,2),(b78,2),(b36,1),(b53,3),(b27,1),(b31,1),(b103,1),(b51,1),(b178,1),(b172,1),(b153,1),(b75,1),(b69,1),(b264,1),(b243,1),(b34,2),(b259,1),(b179,1),(b520,1),(b173,1),(b85,1),(b332,1),(b922,1),(b157,1),(b141,1),(b165,1),(b273,1),(b168,1),(b1079,1),(b1666,1),(b96,1),(b1030,1),(b220,1),(b445,1),(b1828,1),(b753,1),(b379,1),(b327,1),(b344,1),(b1031,1),(b221,1),(b978,1),(b1829,1),(b1110,1),(b54,1),(b1830,1),(b266,1),(b997,1),(b170,1),(b202,1),(b94,1),(b754,1),(b457,1),(b705,1),(b1469,1),(b1459,1),(b991,1),(b399,1),(b1833,1)],8)]
    481 9649973481051001299282550136291443102048734726243169870392167431328540880650204266368887020203673743564169317684653420002058579267682082362463494417536125231123802004680770700567351622677584009469368259203755040822265755470481854523429200135909181354378910255383054567077229371463638553037368830939283087008628184833715152018758468041056553983495946002291146396515718185086038835200000000000000000 491 17892274667098580444804562076365944537524136394590493478893332391026440299023257645763349095413254902091165891750530214590412968786930983924906764163748415526352292111608699165088008653780862524603558627639534770898078530231962221109778245050247759186483399642267744776905751116372321282423852144592778190968295471127611508608664164571572504577551639981307207009891455561342178138521600000000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass491 : Run 491 17892274667098580444804562076365944537524136394590493478893332391026440299023257645763349095413254902091165891750530214590412968786930983924906764163748415526352292111608699165088008653780862524603558627639534770898078530231962221109778245050247759186483399642267744776905751116372321282423852144592778190968295471127611508608664164571572504577551639981307207009891455561342178138521600000000000000000000000 501 38356128187646679356190653143568133236283850406646495132146480088186015397257966368343704192081678090503323035907803002920638336495170529969602775438992020958440594148133415993912753535428235830291628004043688241161831291147907798301317593700191883144729956142816170683775317089891699746521826797776159540769933231029306001957890447358917519918824034182010768183277050047585958180669509127960002560000000000000000000 :=
  sound [
    ([(b0,133),(b1,41),(b3,23),(b2,28),(b9,7),(b6,8),(b12,8),(b15,5),(b10,3),(b42,5),(b4,3),(b20,2),(b35,2),(b8,2),(b21,2),(b50,2),(b100,1),(b29,1),(b32,1),(b18,1),(b78,2),(b36,1),(b53,2),(b154,1),(b40,1),(b5,2),(b16,1),(b51,1),(b178,1),(b172,2),(b55,1),(b112,1),(b153,1),(b75,1),(b34,1),(b25,1),(b213,1),(b127,1),(b388,2),(b380,1),(b922,1),(b45,1),(b456,1),(b273,1),(b400,1),(b253,1),(b245,1),(b49,1),(b642,1),(b267,1),(b681,1),(b207,1),(b95,1),(b64,1),(b379,1),(b99,1),(b707,1),(b1834,1),(b139,1),(b994,1),(b402,1),(b755,1),(b1471,1),(b467,1),(b1006,1),(b1219,1),(b167,1),(b705,1),(b102,1),(b1464,1),(b1660,1),(b1841,1),(b1224,1)],8),
    ([(b0,126),(b1,41),(b3,15),(b2,20),(b9,10),(b6,11),(b12,5),(b15,6),(b10,1),(b42,4),(b4,3),(b20,3),(b35,1),(b8,2),(b50,2),(b100,1),(b17,4),(b29,2),(b36,2),(b53,2),(b92,1),(b5,1),(b67,1),(b103,1),(b16,1),(b77,1),(b178,1),(b229,1),(b153,1),(b24,3),(b69,2),(b73,1),(b171,1),(b179,1),(b380,1),(b235,1),(b30,1),(b104,1),(b922,1),(b48,1),(b157,1),(b322,1),(b293,1),(b208,1),(b28,1),(b1842,1),(b281,1),(b1100,1),(b642,1),(b909,1),(b474,1),(b96,1),(b242,1),(b64,1),(b209,1),(b1466,1),(b707,1),(b106,1),(b1226,1),(b189,1),(b961,1),(b1688,1),(b170,1),(b248,1),(b1843,1),(b1845,1),(b1846,1),(b312,1),(b1672,1),(b1228,1),(b316,1),(b1849,1),(b1850,1)],8),
    ([(b0,125),(b1,31),(b3,26),(b2,19),(b9,7),(b6,9),(b12,5),(b15,6),(b10,3),(b42,4),(b4,3),(b20,2),(b35,1),(b8,3),(b50,1),(b17,2),(b29,1),(b78,2),(b40,1),(b27,1),(b67,1),(b31,3),(b103,1),(b77,2),(b56,1),(b112,1),(b69,1),(b73,1),(b171,1),(b243,1),(b65,1),(b179,2),(b79,1),(b127,1),(b235,2),(b211,1),(b30,2),(b157,1),(b45,1),(b274,1),(b593,1),(b28,1),(b114,1),(b140,1),(b376,1),(b909,1),(b242,1),(b63,1),(b1851,1),(b107,1),(b483,1),(b1020,1),(b873,1),(b550,1),(b1852,1),(b1548,1),(b1853,1),(b190,1),(b318,1),(b275,1),(b1855,1),(b252,1),(b1681,1),(b1857,1),(b189,1),(b545,1),(b321,1),(b1023,1),(b323,1),(b1235,1),(b856,1),(b1396,1)],8),
    ([(b0,267),(b1,52),(b3,22),(b2,14),(b9,7),(b6,4),(b12,4),(b15,7),(b10,3),(b42,1),(b4,5),(b20,3),(b35,2),(b8,2),(b21,1),(b50,2),(b17,1),(b29,1),(b18,1),(b78,1),(b53,1),(b154,1),(b92,2),(b27,1),(b5,1),(b67,1),(b324,1),(b77,1),(b98,1),(b14,1),(b178,2),(b172,1),(b23,1),(b229,1),(b112,1),(b68,1),(b69,1),(b182,1),(b303,1),(b73,1),(b243,1),(b25,1),(b259,1),(b490,1),(b179,1),(b719,1),(b30,1),(b48,1),(b639,1),(b141,1),(b274,1),(b168,1),(b343,1),(b260,1),(b163,1),(b1282,1),(b1187,1),(b1030,1),(b74,1),(b1179,1),(b1445,1),(b64,1),(b325,1),(b553,1),(b209,1),(b549,1),(b407,1),(b278,1),(b1859,1),(b1553,1),(b1031,1),(b183,1),(b1446,1),(b190,1),(b744,1),(b275,1),(b231,1),(b864,1),(b233,1),(b545,1),(b458,1),(b1281,1)],8),
    ([(b0,151),(b1,44),(b3,21),(b2,12),(b9,5),(b6,7),(b12,5),(b15,7),(b10,1),(b42,1),(b4,5),(b20,1),(b35,4),(b8,1),(b21,2),(b50,3),(b100,1),(b17,2),(b29,1),(b32,1),(b78,1),(b36,1),(b11,1),(b53,1),(b40,2),(b31,2),(b51,1),(b178,1),(b153,1),(b75,1),(b24,1),(b174,1),(b69,2),(b73,1),(b264,1),(b171,1),(b34,2),(b179,2),(b173,1),(b127,1),(b76,1),(b234,1),(b235,1),(b211,1),(b164,1),(b157,1),(b161,1),(b1451,1),(b713,1),(b281,1),(b1184,1),(b74,1),(b238,1),(b445,1),(b209,1),(b549,1),(b714,1),(b278,1),(b872,1),(b1860,1),(b183,1),(b225,1),(b419,1),(b1290,1),(b1843,1),(b1861,1),(b1863,1),(b312,1),(b1865,1),(b717,1),(b316,1),(b1849,1),(b1868,1),(b1873,1)],8),
    ([(b0,130),(b1,58),(b3,16),(b2,18),(b9,5),(b6,12),(b12,4),(b15,7),(b10,4),(b42,2),(b4,1),(b20,4),(b35,1),(b8,1),(b21,1),(b17,2),(b29,1),(b32,2),(b18,1),(b78,1),(b53,1),(b40,1),(b5,1),(b67,1),(b77,1),(b51,2),(b178,1),(b153,1),(b69,1),(b204,1),(b182,1),(b73,1),(b34,1),(b79,1),(b173,1),(b223,1),(b76,1),(b589,1),(b235,1),(b211,1),(b46,1),(b397,1),(b1874,1),(b420,1),(b269,1),(b718,1),(b1875,1),(b445,1),(b131,1),(b1851,1),(b95,1),(b1019,1),(b881,1),(b327,1),(b550,1),(b1852,1),(b228,1),(b744,1),(b318,1),(b1876,1),(b93,1),(b1877,1),(b1857,1),(b26,1),(b226,1),(b1394,1),(b1815,1),(b321,1),(b1879,1),(b323,1),(b330,1),(b1881,1),(b1883,1),(b723,1),(b1884,1),(b403,1),(b1888,1)],8),
    ([(b0,153),(b1,33),(b3,9),(b2,14),(b9,10),(b6,7),(b12,4),(b15,3),(b10,3),(b42,3),(b4,4),(b20,5),(b35,2),(b21,1),(b50,1),(b17,1),(b29,2),(b32,2),(b78,2),(b36,1),(b11,1),(b53,1),(b92,1),(b67,2),(b103,3),(b324,1),(b57,1),(b51,1),(b172,1),(b153,1),(b68,1),(b47,1),(b179,1),(b520,1),(b719,1),(b404,1),(b271,1),(b260,1),(b163,1),(b713,1),(b133,1),(b667,1),(b96,1),(b445,1),(b511,1),(b186,1),(b325,1),(b553,1),(b333,1),(b1889,1),(b230,1),(b52,1),(b1890,1),(b225,1),(b406,1),(b19,1),(b1387,1),(b308,1),(b1817,1),(b1389,1),(b1893,1),(b726,1),(b1894,1),(b452,1),(b1254,1),(b1898,1),(b991,1),(b1258,1),(b1354,1)],8),
    ([(b0,130),(b1,37),(b3,22),(b2,23),(b9,10),(b6,4),(b12,4),(b15,4),(b10,4),(b42,1),(b4,5),(b20,1),(b35,2),(b8,5),(b50,2),(b17,1),(b29,2),(b32,4),(b36,1),(b11,2),(b53,1),(b154,2),(b92,2),(b27,1),(b43,1),(b5,1),(b67,1),(b98,1),(b51,1),(b229,1),(b56,1),(b24,1),(b73,1),(b34,1),(b213,1),(b235,1),(b85,1),(b164,1),(b91,1),(b45,1),(b500,1),(b245,1),(b898,1),(b306,1),(b281,1),(b135,1),(b1518,1),(b187,1),(b1355,1),(b74,1),(b186,1),(b310,1),(b1266,1),(b1127,1),(b22,1),(b327,1),(b1020,1),(b728,1),(b479,1),(b1818,1),(b994,1),(b136,1),(b1899,1),(b228,1),(b1901,1),(b1756,1),(b225,1),(b419,1),(b1023,1),(b457,1),(b1267,1),(b1268,1),(b1757,1),(b362,1),(b1366,1)],8),
    ([(b0,138),(b1,38),(b3,13),(b2,17),(b9,9),(b6,6),(b12,2),(b15,7),(b10,2),(b42,2),(b4,3),(b20,1),(b35,1),(b8,3),(b21,1),(b50,1),(b100,1),(b18,2),(b36,1),(b11,2),(b92,2),(b43,2),(b5,1),(b103,1),(b16,1),(b51,1),(b172,2),(b23,1),(b229,2),(b33,1),(b68,1),(b34,1),(b179,2),(b79,1),(b76,1),(b146,1),(b157,1),(b1161,1),(b138,1),(b105,1),(b114,1),(b420,1),(b188,1),(b1275,1),(b158,1),(b281,1),(b816,1),(b601,1),(b187,1),(b1030,1),(b1160,1),(b238,1),(b1828,1),(b1128,1),(b364,1),(b732,1),(b714,1),(b820,1),(b230,1),(b1020,1),(b1031,1),(b1368,1),(b183,1),(b228,1),(b225,1),(b1167,1),(b467,1),(b308,1),(b160,1),(b1278,1),(b1023,1),(b1759,1),(b368,1),(b717,1),(b1374,1),(b1354,1)],8),
    ([(b0,139),(b1,38),(b3,19),(b2,11),(b9,7),(b6,10),(b12,3),(b15,7),(b10,3),(b42,2),(b4,3),(b20,4),(b8,3),(b21,3),(b50,1),(b29,1),(b78,2),(b36,2),(b154,1),(b5,1),(b67,1),(b103,1),(b16,2),(b58,1),(b51,1),(b178,1),(b75,1),(b69,1),(b73,1),(b171,1),(b151,2),(b79,1),(b127,1),(b388,1),(b692,1),(b48,1),(b456,1),(b245,1),(b134,1),(b188,1),(b1100,1),(b49,1),(b370,1),(b718,1),(b474,1),(b1030,1),(b1355,1),(b13,1),(b238,1),(b445,1),(b831,1),(b838,1),(b310,1),(b364,1),(b230,1),(b1763,1),(b533,1),(b1031,1),(b139,1),(b1375,1),(b162,1),(b228,1),(b744,1),(b975,1),(b89,1),(b375,1),(b167,1),(b723,1),(b1379,1),(b1514,1),(b1366,1),(b1521,1)],8)]
    491 17892274667098580444804562076365944537524136394590493478893332391026440299023257645763349095413254902091165891750530214590412968786930983924906764163748415526352292111608699165088008653780862524603558627639534770898078530231962221109778245050247759186483399642267744776905751116372321282423852144592778190968295471127611508608664164571572504577551639981307207009891455561342178138521600000000000000000000000 501 38356128187646679356190653143568133236283850406646495132146480088186015397257966368343704192081678090503323035907803002920638336495170529969602775438992020958440594148133415993912753535428235830291628004043688241161831291147907798301317593700191883144729956142816170683775317089891699746521826797776159540769933231029306001957890447358917519918824034182010768183277050047585958180669509127960002560000000000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass501 : Run 501 38356128187646679356190653143568133236283850406646495132146480088186015397257966368343704192081678090503323035907803002920638336495170529969602775438992020958440594148133415993912753535428235830291628004043688241161831291147907798301317593700191883144729956142816170683775317089891699746521826797776159540769933231029306001957890447358917519918824034182010768183277050047585958180669509127960002560000000000000000000 511 84646720532497922150217296085978990461964700921765612531468103691787019756235817993340956437757453346119748651820871804989341887792190505812249842992940287359880010319080607172032959313018071536231901284035739431064564817339827625082230803647056896625483542490084200456874057779860460492768663911610876684382925289531209872516993390935857836062265214392233557835414172784023706511878009275978949557974329909575680000000000000 :=
  sound [
    ([(b0,149),(b1,45),(b3,19),(b2,15),(b9,11),(b6,9),(b12,7),(b15,9),(b10,1),(b42,4),(b4,3),(b20,3),(b35,3),(b8,6),(b21,3),(b50,2),(b17,1),(b29,1),(b32,3),(b11,2),(b154,1),(b43,3),(b5,1),(b77,1),(b57,1),(b14,1),(b51,2),(b172,1),(b56,1),(b75,1),(b24,1),(b182,1),(b171,1),(b125,1),(b65,1),(b520,1),(b127,1),(b235,1),(b500,1),(b28,1),(b163,1),(b713,1),(b370,1),(b543,1),(b1522,1),(b445,1),(b511,1),(b831,1),(b209,1),(b838,1),(b629,1),(b230,1),(b815,1),(b1902,1),(b978,1),(b378,1),(b1368,1),(b185,1),(b128,1),(b90,1),(b89,1),(b170,1),(b1523,1),(b1524,1),(b726,1),(b1903,1),(b1904,1),(b1382,1),(b1374,1),(b1529,1)],8),
    ([(b0,139),(b1,44),(b3,14),(b2,14),(b9,6),(b6,7),(b12,5),(b15,5),(b10,2),(b42,7),(b4,3),(b20,2),(b35,1),(b8,5),(b21,3),(b17,1),(b32,3),(b18,1),(b78,3),(b36,1),(b11,1),(b53,2),(b27,1),(b43,1),(b31,1),(b103,1),(b16,2),(b77,1),(b57,2),(b172,1),(b392,1),(b34,1),(b289,1),(b151,1),(b179,1),(b630,1),(b235,1),(b211,1),(b30,1),(b48,1),(b164,1),(b91,1),(b1319,1),(b45,1),(b1530,1),(b105,1),(b743,1),(b114,1),(b408,1),(b49,1),(b72,1),(b757,1),(b1187,1),(b267,1),(b393,1),(b1383,1),(b926,1),(b132,1),(b364,1),(b629,1),(b1905,1),(b1384,1),(b1375,1),(b1531,1),(b183,1),(b1533,1),(b825,1),(b594,1),(b928,1),(b710,1),(b90,1),(b545,1),(b1535,1),(b597,1),(b1906,1),(b196,1),(b1465,1),(b1379,1),(b1908,1),(b1540,1)],8),
    ([(b0,132),(b1,47),(b3,18),(b2,21),(b9,11),(b6,11),(b12,7),(b15,9),(b10,2),(b42,2),(b4,5),(b20,3),(b35,3),(b8,4),(b21,1),(b50,1),(b29,2),(b32,3),(b18,1),(b78,3),(b36,1),(b53,2),(b92,1),(b40,1),(b43,1),(b5,2),(b67,1),(b31,1),(b103,1),(b16,1),(b77,1),(b51,3),(b178,1),(b182,1),(b73,1),(b125,1),(b65,1),(b213,1),(b630,1),(b759,1),(b48,1),(b91,1),(b157,1),(b45,1),(b46,1),(b397,1),(b28,1),(b936,1),(b269,1),(b636,1),(b935,1),(b370,1),(b267,1),(b74,1),(b346,1),(b242,1),(b602,1),(b131,1),(b64,1),(b549,1),(b327,1),(b1541,1),(b1164,1),(b236,1),(b185,1),(b1542,1),(b128,1),(b419,1),(b1909,1),(b1815,1),(b202,1),(b604,1),(b1903,1),(b1546,1),(b1904,1),(b1469,1),(b1382,1),(b1910,1)],8),
    ([(b0,139),(b1,46),(b3,16),(b2,19),(b9,5),(b6,10),(b12,3),(b15,6),(b10,5),(b42,4),(b4,3),(b20,3),(b35,1),(b8,2),(b21,2),(b100,1),(b17,2),(b29,2),(b18,2),(b78,5),(b53,2),(b92,2),(b5,1),(b31,1),(b16,2),(b77,1),(b57,2),(b178,1),(b172,2),(b229,1),(b56,1),(b69,1),(b204,1),(b243,1),(b34,1),(b47,1),(b173,1),(b76,1),(b30,1),(b922,1),(b1319,1),(b273,1),(b271,1),(b105,1),(b743,1),(b326,1),(b440,1),(b420,1),(b757,1),(b133,1),(b267,1),(b346,1),(b242,1),(b207,1),(b1383,1),(b1547,1),(b64,1),(b753,1),(b379,1),(b132,1),(b1384,1),(b1180,1),(b1686,1),(b1548,1),(b825,1),(b1471,1),(b1550,1),(b329,1),(b1817,1),(b26,1),(b605,1),(b237,1),(b754,1),(b1752,1),(b1912,1),(b1906,1),(b1487,1)],8),
    ([(b0,154),(b1,37),(b3,23),(b2,22),(b9,4),(b6,10),(b12,4),(b15,7),(b10,4),(b42,3),(b4,4),(b20,3),(b35,1),(b8,4),(b50,2),(b17,2),(b29,1),(b32,1),(b18,1),(b78,2),(b36,2),(b53,3),(b43,1),(b5,1),(b31,2),(b103,3),(b77,1),(b98,1),(b178,1),(b56,1),(b153,1),(b69,1),(b182,3),(b38,1),(b243,1),(b179,1),(b520,1),(b380,1),(b759,1),(b157,1),(b45,1),(b274,1),(b271,1),(b293,1),(b500,1),(b28,1),(b555,1),(b936,1),(b1100,1),(b49,1),(b74,1),(b242,1),(b238,1),(b1179,1),(b679,1),(b1754,1),(b7,1),(b1553,1),(b1818,1),(b815,1),(b977,1),(b1164,1),(b275,1),(b755,1),(b185,1),(b128,1),(b241,1),(b545,1),(b606,1),(b980,1),(b1903,1),(b1904,1),(b982,1),(b452,1),(b1499,1)],8),
    ([(b0,132),(b1,35),(b3,18),(b2,15),(b9,4),(b6,5),(b12,6),(b15,6),(b10,3),(b42,4),(b4,5),(b20,2),(b35,2),(b8,3),(b21,5),(b50,2),(b29,1),(b18,2),(b78,3),(b53,2),(b27,2),(b31,2),(b103,1),(b57,1),(b51,1),(b56,2),(b153,1),(b264,1),(b171,1),(b243,1),(b65,1),(b179,1),(b520,1),(b213,1),(b76,1),(b30,1),(b48,1),(b1319,1),(b897,1),(b500,1),(b253,1),(b158,1),(b1184,1),(b1160,1),(b1206,1),(b681,1),(b13,1),(b445,1),(b1828,1),(b1501,1),(b132,1),(b549,1),(b1127,1),(b1070,1),(b278,1),(b1180,1),(b479,1),(b815,1),(b607,1),(b1072,1),(b225,1),(b1167,1),(b995,1),(b308,1),(b160,1),(b961,1),(b1506,1),(b998,1),(b237,1),(b457,1),(b1906,1),(b108,1),(b1076,1),(b1078,1),(b1660,1),(b1511,1)],8),
    ([(b0,175),(b1,51),(b3,16),(b2,18),(b9,2),(b6,5),(b12,3),(b15,4),(b10,6),(b4,3),(b20,4),(b35,3),(b8,2),(b21,1),(b50,2),(b17,3),(b29,1),(b32,1),(b18,2),(b78,1),(b53,1),(b92,1),(b27,1),(b5,1),(b67,1),(b31,1),(b77,3),(b14,1),(b178,1),(b229,1),(b87,1),(b33,1),(b24,1),(b34,1),(b289,1),(b47,1),(b151,1),(b179,1),(b173,1),(b589,1),(b332,1),(b922,1),(b45,1),(b274,1),(b456,1),(b46,1),(b155,1),(b114,1),(b936,1),(b281,1),(b376,1),(b49,1),(b612,1),(b346,1),(b242,1),(b13,1),(b1512,1),(b1128,1),(b753,1),(b310,1),(b609,1),(b344,1),(b162,1),(b1513,1),(b228,1),(b275,1),(b467,1),(b710,1),(b26,1),(b643,1),(b241,1),(b1009,1),(b545,1),(b754,1),(b705,1),(b1084,1),(b1088,1),(b1672,1),(b1487,1)],8),
    ([(b0,174),(b1,44),(b3,25),(b2,13),(b9,10),(b6,5),(b12,9),(b15,7),(b10,3),(b42,7),(b4,3),(b20,1),(b35,2),(b8,1),(b21,1),(b50,3),(b17,1),(b78,1),(b36,1),(b11,1),(b27,1),(b67,1),(b103,1),(b16,2),(b77,1),(b14,2),(b51,1),(b56,2),(b153,1),(b24,1),(b243,1),(b259,1),(b65,1),(b47,1),(b71,1),(b179,2),(b520,1),(b79,1),(b647,1),(b661,1),(b447,1),(b48,1),(b157,1),(b45,1),(b105,1),(b163,1),(b49,1),(b265,1),(b72,1),(b474,1),(b1011,1),(b511,1),(b549,1),(b230,1),(b278,1),(b707,1),(b755,1),(b1681,1),(b913,1),(b1090,1),(b1093,1),(b90,1),(b89,1),(b1191,1),(b914,1),(b452,1),(b766,1),(b1455,1),(b916,1),(b991,1),(b1499,1)],8),
    ([(b0,126),(b1,49),(b3,22),(b2,19),(b9,7),(b6,4),(b12,4),(b15,7),(b10,4),(b42,3),(b4,2),(b20,2),(b35,1),(b8,5),(b50,3),(b100,1),(b17,1),(b29,1),(b32,2),(b78,2),(b11,1),(b154,2),(b92,1),(b40,1),(b43,1),(b5,1),(b103,1),(b16,1),(b77,1),(b51,2),(b23,1),(b69,1),(b182,1),(b243,1),(b65,1),(b213,1),(b173,1),(b48,1),(b164,1),(b91,1),(b274,1),(b46,1),(b105,1),(b245,1),(b28,1),(b269,1),(b281,1),(b49,1),(b445,1),(b917,1),(b1501,1),(b131,1),(b1004,1),(b63,1),(b1152,1),(b1097,1),(b407,1),(b1020,1),(b344,1),(b994,1),(b1454,1),(b1913,1),(b744,1),(b225,1),(b918,1),(b128,1),(b920,1),(b1909,1),(b90,1),(b1198,1),(b1815,1),(b1506,1),(b1023,1),(b457,1),(b1914,1),(b1462,1),(b441,1),(b1511,1),(b1919,1)],8),
    ([(b0,141),(b1,40),(b3,17),(b2,10),(b9,5),(b6,6),(b12,6),(b15,6),(b10,3),(b4,4),(b20,1),(b35,1),(b8,2),(b21,1),(b50,2),(b100,1),(b17,2),(b29,1),(b32,1),(b18,1),(b78,3),(b92,3),(b103,2),(b16,2),(b51,2),(b178,1),(b229,1),(b68,2),(b182,2),(b34,1),(b289,1),(b47,2),(b213,1),(b79,1),(b30,1),(b692,1),(b91,1),(b157,1),(b155,1),(b271,1),(b161,1),(b921,1),(b401,1),(b440,1),(b429,1),(b713,1),(b133,1),(b612,1),(b1030,1),(b74,1),(b442,1),(b445,1),(b1179,1),(b1512,1),(b186,1),(b132,1),(b209,1),(b285,1),(b283,1),(b714,1),(b820,1),(b1210,1),(b1031,1),(b183,1),(b1513,1),(b443,1),(b228,1),(b225,1),(b467,1),(b1467,1),(b308,1),(b286,1),(b1817,1),(b1043,1),(b717,1),(b1925,1),(b1396,1)],8)]
    501 38356128187646679356190653143568133236283850406646495132146480088186015397257966368343704192081678090503323035907803002920638336495170529969602775438992020958440594148133415993912753535428235830291628004043688241161831291147907798301317593700191883144729956142816170683775317089891699746521826797776159540769933231029306001957890447358917519918824034182010768183277050047585958180669509127960002560000000000000000000 511 84646720532497922150217296085978990461964700921765612531468103691787019756235817993340956437757453346119748651820871804989341887792190505812249842992940287359880010319080607172032959313018071536231901284035739431064564817339827625082230803647056896625483542490084200456874057779860460492768663911610876684382925289531209872516993390935857836062265214392233557835414172784023706511878009275978949557974329909575680000000000000 (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
lemma pass511 : Run 511 84646720532497922150217296085978990461964700921765612531468103691787019756235817993340956437757453346119748651820871804989341887792190505812249842992940287359880010319080607172032959313018071536231901284035739431064564817339827625082230803647056896625483542490084200456874057779860460492768663911610876684382925289531209872516993390935857836062265214392233557835414172784023706511878009275978949557974329909575680000000000000 521 169411865133839586338687707303949306250812481081574196549119301568921845618885755575476825284696333969764887600563188334124143854043728630597180842603057940985520684468321335465235881735340062303503344385890326201694950154151925269014929187698068925651828043734798873130175815926339270544102827925952122924020294032386273013519873616990710879669506496994904855030431540316834913249035854873188975271583439102906350960640000000000000000 :=
  sound [
    ([(b0,260),(b1,57),(b3,13),(b2,18),(b9,3),(b6,6),(b12,4),(b15,7),(b10,3),(b42,4),(b4,1),(b20,2),(b50,2),(b17,1),(b32,1),(b78,2),(b36,2),(b11,2),(b53,1),(b92,1),(b27,3),(b43,1),(b5,1),(b31,1),(b103,1),(b98,2),(b178,1),(b229,1),(b56,1),(b75,1),(b69,1),(b182,1),(b38,1),(b289,1),(b179,1),(b127,1),(b76,1),(b210,1),(b211,1),(b661,1),(b157,1),(b45,1),(b274,1),(b322,1),(b384,1),(b168,1),(b1119,1),(b28,1),(b326,1),(b1184,1),(b718,1),(b474,1),(b187,1),(b346,1),(b780,1),(b310,1),(b230,1),(b479,1),(b1818,1),(b228,1),(b275,1),(b297,1),(b329,1),(b952,1),(b167,1),(b705,1),(b300,1),(b1670,1),(b302,1),(b723,1),(b953,1),(b1678,1),(b1931,1)],8),
    ([(b0,136),(b1,40),(b3,15),(b2,19),(b9,7),(b6,7),(b12,8),(b15,6),(b10,2),(b42,1),(b4,1),(b35,1),(b8,3),(b21,1),(b50,3),(b100,2),(b17,1),(b29,3),(b18,2),(b78,1),(b36,1),(b154,1),(b43,1),(b67,1),(b103,1),(b51,1),(b55,1),(b56,1),(b153,1),(b75,1),(b33,1),(b69,1),(b182,1),(b303,1),(b65,1),(b179,1),(b520,1),(b388,1),(b223,1),(b589,1),(b211,1),(b30,1),(b138,1),(b129,1),(b188,1),(b130,1),(b445,1),(b424,1),(b1828,1),(b954,1),(b294,1),(b364,1),(b230,1),(b278,1),(b707,1),(b1680,1),(b139,1),(b307,1),(b336,1),(b225,1),(b957,1),(b545,1),(b170,1),(b167,1),(b1768,1),(b726,1),(b1682,1),(b1685,1),(b340,1),(b991,1),(b427,1),(b1935,1),(b1943,1)],9),
    ([(b0,145),(b1,43),(b3,29),(b2,11),(b9,9),(b6,4),(b12,8),(b15,5),(b10,4),(b42,1),(b4,2),(b20,1),(b35,2),(b8,2),(b21,3),(b17,1),(b32,3),(b78,1),(b36,1),(b154,1),(b92,1),(b27,1),(b67,2),(b31,1),(b178,1),(b153,1),(b24,1),(b182,3),(b73,1),(b171,1),(b388,1),(b45,1),(b274,1),(b456,1),(b342,1),(b276,1),(b245,1),(b429,1),(b306,1),(b49,1),(b370,1),(b130,1),(b74,1),(b421,1),(b445,1),(b1179,1),(b209,1),(b549,1),(b714,1),(b433,1),(b483,1),(b327,1),(b994,1),(b228,1),(b1945,1),(b275,1),(b345,1),(b1687,1),(b1948,1),(b1949,1),(b1688,1),(b170,1),(b952,1),(b1769,1),(b1952,1),(b953,1),(b1562,1),(b1568,1),(b1959,1)],9),
    ([(b0,128),(b1,51),(b3,25),(b2,11),(b9,10),(b6,6),(b12,8),(b15,5),(b10,6),(b42,1),(b4,4),(b20,1),(b35,1),(b8,4),(b21,2),(b50,2),(b17,1),(b29,1),(b32,2),(b92,1),(b27,1),(b5,2),(b103,2),(b77,1),(b57,1),(b51,2),(b172,1),(b153,1),(b73,1),(b34,1),(b490,1),(b173,1),(b127,1),(b76,1),(b235,1),(b211,1),(b157,1),(b141,1),(b45,1),(b114,1),(b281,1),(b636,1),(b205,1),(b1184,1),(b718,1),(b267,1),(b882,1),(b1206,1),(b13,1),(b97,1),(b1277,1),(b969,1),(b954,1),(b107,1),(b230,1),(b278,1),(b533,1),(b1960,1),(b728,1),(b479,1),(b348,1),(b183,1),(b1571,1),(b308,1),(b1572,1),(b970,1),(b957,1),(b1688,1),(b385,1),(b1964,1),(b1965,1),(b1577,1),(b1581,1),(b387,1),(b1322,1),(b1971,1)],9),
    ([(b0,109),(b1,48),(b3,13),(b2,14),(b9,5),(b6,9),(b12,5),(b15,5),(b10,4),(b42,2),(b4,5),(b20,2),(b35,1),(b8,3),(b50,1),(b17,1),(b29,1),(b78,3),(b36,1),(b53,2),(b92,1),(b40,1),(b27,1),(b5,1),(b67,2),(b103,1),(b14,1),(b51,2),(b178,1),(b172,1),(b33,1),(b73,2),(b34,1),(b490,1),(b169,1),(b179,1),(b79,2),(b388,1),(b210,1),(b589,1),(b48,1),(b1319,1),(b400,1),(b208,1),(b276,1),(b326,1),(b114,1),(b543,1),(b973,1),(b389,1),(b445,1),(b186,1),(b1152,1),(b64,1),(b1582,1),(b310,1),(b732,1),(b80,1),(b1020,1),(b479,1),(b1972,1),(b1454,1),(b1973,1),(b390,1),(b391,1),(b90,1),(b89,1),(b1688,1),(b1023,1),(b82,1),(b1974,1),(b1583,1),(b237,1),(b1975,1),(b167,1),(b1191,1),(b441,1),(b1455,1),(b1326,1),(b925,1)],9),
    ([(b0,133),(b1,56),(b3,24),(b2,19),(b9,9),(b6,7),(b12,4),(b15,4),(b10,5),(b42,1),(b4,3),(b20,3),(b35,1),(b8,2),(b21,1),(b50,1),(b100,1),(b17,2),(b29,4),(b32,2),(b78,1),(b36,1),(b11,1),(b53,1),(b154,1),(b40,1),(b5,1),(b103,1),(b33,1),(b68,1),(b69,1),(b182,1),(b73,1),(b34,2),(b289,1),(b71,1),(b520,1),(b127,1),(b388,1),(b719,1),(b48,1),(b91,1),(b45,1),(b247,1),(b342,1),(b191,1),(b28,1),(b114,1),(b429,1),(b1187,1),(b187,1),(b1030,1),(b74,1),(b968,1),(b346,1),(b242,1),(b192,1),(b442,1),(b1060,1),(b1061,1),(b1553,1),(b1976,1),(b728,1),(b1031,1),(b139,1),(b183,1),(b443,1),(b1063,1),(b396,1),(b1064,1),(b419,1),(b193,1),(b308,1),(b90,1),(b241,1),(b1198,1),(b170,1),(b1977,1),(b972,1),(b1462,1),(b931,1),(b934,1),(b1334,1)],9),
    ([(b0,141),(b1,52),(b3,22),(b2,21),(b9,10),(b6,5),(b12,5),(b15,7),(b10,1),(b42,1),(b4,1),(b20,1),(b35,3),(b8,1),(b21,2),(b29,2),(b32,1),(b78,2),(b11,1),(b53,1),(b154,1),(b92,1),(b27,2),(b31,2),(b16,2),(b14,1),(b178,2),(b23,1),(b56,2),(b153,2),(b75,1),(b392,1),(b24,1),(b182,1),(b243,1),(b65,1),(b169,1),(b127,1),(b76,1),(b30,1),(b48,1),(b91,1),(b157,1),(b45,1),(b404,1),(b456,1),(b305,1),(b105,1),(b420,1),(b188,1),(b158,1),(b1100,1),(b1643,1),(b74,1),(b13,1),(b1179,1),(b186,1),(b95,1),(b974,1),(b1067,1),(b310,1),(b732,1),(b1210,1),(b533,1),(b327,1),(b1071,1),(b1470,1),(b225,1),(b940,1),(b194,1),(b1467,1),(b1477,1),(b160,1),(b1978,1),(b1843,1),(b1441,1),(b312,1),(b1478,1),(b1338,1),(b316,1),(b1849,1),(b943,1)],9),
    ([(b0,130),(b1,52),(b3,30),(b2,22),(b9,5),(b6,9),(b12,3),(b15,4),(b10,5),(b42,2),(b4,3),(b20,3),(b8,3),(b21,3),(b50,1),(b17,3),(b29,1),(b32,1),(b18,1),(b78,2),(b11,1),(b53,1),(b92,1),(b40,1),(b43,1),(b5,2),(b31,1),(b77,1),(b14,1),(b51,2),(b172,1),(b23,1),(b56,1),(b73,1),(b490,2),(b76,1),(b210,1),(b235,2),(b332,1),(b28,1),(b326,1),(b188,1),(b816,1),(b1184,1),(b543,1),(b187,1),(b96,1),(b389,1),(b445,1),(b1851,1),(b195,1),(b714,1),(b1472,1),(b1020,1),(b344,1),(b1860,1),(b1852,1),(b162,1),(b228,1),(b318,1),(b1488,1),(b297,1),(b1857,1),(b329,1),(b321,1),(b1023,1),(b323,1),(b1752,1),(b300,1),(b1670,1),(b302,1),(b947,1),(b717,1),(b1678,1),(b1873,1)],9),
    ([(b0,136),(b1,43),(b3,18),(b2,17),(b9,7),(b6,11),(b12,5),(b15,3),(b10,4),(b42,3),(b4,5),(b20,4),(b35,1),(b8,1),(b21,2),(b100,1),(b29,2),(b32,3),(b18,1),(b78,3),(b36,1),(b53,1),(b40,1),(b43,1),(b31,1),(b103,1),(b324,1),(b16,2),(b51,1),(b68,1),(b69,1),(b182,1),(b303,2),(b289,1),(b719,1),(b589,1),(b30,1),(b138,1),(b708,1),(b105,1),(b260,1),(b163,2),(b188,1),(b265,2),(b718,1),(b1187,1),(b1875,1),(b96,1),(b1030,1),(b681,1),(b197,1),(b64,1),(b325,1),(b1754,1),(b230,1),(b949,1),(b1680,1),(b1031,1),(b307,1),(b1860,1),(b183,1),(b1979,1),(b1877,1),(b1682,1),(b1685,1),(b1883,1),(b723,1),(b1660,1),(b1692,1),(b1873,1),(b1354,1)],9),
    ([(b0,130),(b1,56),(b3,20),(b2,21),(b9,14),(b6,5),(b12,8),(b15,5),(b10,2),(b42,1),(b4,2),(b20,3),(b35,3),(b8,3),(b21,2),(b17,3),(b29,2),(b32,1),(b18,1),(b92,1),(b27,1),(b67,1),(b31,1),(b16,1),(b77,1),(b51,1),(b178,2),(b75,1),(b24,2),(b69,1),(b73,1),(b34,1),(b65,1),(b213,1),(b127,1),(b234,2),(b922,1),(b141,1),(b134,1),(b28,1),(b1875,1),(b667,1),(b267,1),(b1355,1),(b346,1),(b97,1),(b511,1),(b969,1),(b753,1),(b209,1),(b714,1),(b1548,1),(b526,1),(b975,1),(b1687,1),(b1877,1),(b308,1),(b970,1),(b1980,1),(b754,1),(b726,1),(b1894,1),(b1883,1),(b1672,1),(b1696,1),(b1562,1),(b1568,1),(b1366,1)],9)]
    511 84646720532497922150217296085978990461964700921765612531468103691787019756235817993340956437757453346119748651820871804989341887792190505812249842992940287359880010319080607172032959313018071536231901284035739431064564817339827625082230803647056896625483542490084200456874057779860460492768663911610876684382925289531209872516993390935857836062265214392233557835414172784023706511878009275978949557974329909575680000000000000 521 169411865133839586338687707303949306250812481081574196549119301568921845618885755575476825284696333969764887600563188334124143854043728630597180842603057940985520684468321335465235881735340062303503344385890326201694950154151925269014929187698068925651828043734798873130175815926339270544102827925952122924020294032386273013519873616990710879669506496994904855030431540316834913249035854873188975271583439102906350960640000000000000000 (by decide) (by decide +kernel)

lemma trajectory : Run 1 2 521 169411865133839586338687707303949306250812481081574196549119301568921845618885755575476825284696333969764887600563188334124143854043728630597180842603057940985520684468321335465235881735340062303503344385890326201694950154151925269014929187698068925651828043734798873130175815926339270544102827925952122924020294032386273013519873616990710879669506496994904855030431540316834913249035854873188975271583439102906350960640000000000000000 :=
  (glue (glue (glue (glue (glue pass1 (glue pass11 pass21)) (glue pass31 (glue pass41 pass51))) (glue (glue pass61 (glue pass71 pass81)) (glue (glue pass91 pass101) (glue pass111 pass121)))) (glue (glue (glue pass131 (glue pass141 pass151)) (glue pass161 (glue pass171 pass181))) (glue (glue pass191 (glue pass201 pass211)) (glue (glue pass221 pass231) (glue pass241 pass251))))) (glue (glue (glue (glue pass261 (glue pass271 pass281)) (glue pass291 (glue pass301 pass311))) (glue (glue pass321 (glue pass331 pass341)) (glue (glue pass351 pass361) (glue pass371 pass381)))) (glue (glue (glue pass391 (glue pass401 pass411)) (glue pass421 (glue pass431 pass441))) (glue (glue pass451 (glue pass461 pass471)) (glue (glue pass481 pass491) (glue pass501 pass511))))))

end Iter7497

theorem OMA.solution : OMA.R_oeis_a007497_R2_H4_R1.H2 :=
  Iter7497.trajectory
