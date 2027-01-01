import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H2_R1

/-!
Survivor counts across 929 queries. Split into residues 1 and 5 mod 6,
with a mask for each prime from 5 to 4999. Each step checks all rank
queries in its window and passes one count to the next window.

Credit to @Eloitor for the initial prime mask and column sums (PR #263289)
and to @para1lel and @ksepehr for the two-residue sieve used in
proofs/OeisA238902.conjecture_1.R1.H1.R2.H3.lean.
The geometric series identity below and the initial mask argument draw
on the certificate by @Dolcruz for conjecture 2, which credits work
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.)
-/

namespace DirectRanks
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]


theorem count_bits {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    (a b : ℕ) (ha : lo ≤ a) (hab : a ≤ b) (hN : b ≤ lo+N) (hlen : (b-a)/16+1 < 65535) :
    let x := (B >>> (a-lo)) % 2^(b-a)
    let L := (b-a)/16+1
    let mask := ((2^16)^L - 1) / (2^16 - 1)
    Nat.count Nat.Prime b = Nat.count Nat.Prime a +
      ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum := by
  intro x L mask
  unfold mask
  rw [columns x L hlen]
  conv_lhs => rw [← Nat.add_sub_of_le hab, Nat.count_add]
  congr 1
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range, x, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Bool.and_eq_true, decide_eq_true_iff]
  unfold L
  by_cases hi : i < b - a
  · rw [hb _ (by omega), show lo + (a-lo+i) = a+i by omega]
    simp [hi, show i < 16 * ((b-a)/16+1) by omega]
  · simp [hi]

/-- Endpoints are stored as exclusive bounds, so counting below x+1 gives π(x). -/
theorem table_sound {lo N B : ℕ} (hb : ∀ i < N, B.testBit i = true ↔ Nat.Prime (lo+i))
    {p c : ℕ → ℕ} {t : ℕ} (m : ℕ) (prev : ∀ i ≤ t, Nat.count Nat.Prime (p i) = c i)
    (ok : (List.range m).all (fun r =>
      let i := t+r
      let a := p i
      let b := p (i+1)
      let x := (B >>> (a-lo)) % 2^(b-a)
      let L := (b-a)/16+1
      let mask := ((2^16)^L - 1) / (2^16 - 1)
      decide (lo ≤ a ∧ a ≤ b ∧ b ≤ lo+N ∧ L < 65535 ∧ c (i+1) = c i +
        ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum)) = true) :
    ∀ i ≤ t+m, Nat.count Nat.Prime (p i) = c i := by
  intro i hi
  induction i with
  | zero => exact prev 0 (Nat.zero_le _)
  | succ i ih =>
    by_cases h : i < t
    · exact prev _ h
    have e := List.all_eq_true.mp ok (i-t) (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_iff, Nat.add_sub_of_le (by omega : t ≤ i)] at e
    rw [count_bits hb _ _ e.1 e.2.1 e.2.2.1 e.2.2.2.1, ih (by omega)]
    exact e.2.2.2.2.symm


theorem prime_mask {N D : ℕ} (hN : N ≤ D*D) (hD : D ≤ 65536) :
    let S := (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)
    let ds := (List.range D).filter (fun p => S.testBit p)
    let B := ds.foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)
    ∀ i < N, B.testBit i = true ↔ Nat.Prime (0+i) := by
  intro S ds B
  have sm : ∀ i < D, S.testBit i = true ↔ Nat.Prime i := by
    refine fun i hi => bit_sieve D (List.range' 2 254) ?_ ?_ hi
    · intro p hp h
      have := hp.two_le
      have h' : p < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨p-2, by omega, by omega⟩
    · intro p h
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp h
      omega
  simp only [Nat.zero_add]
  refine fun i hi => bit_sieve N ds ?_ ?_ hi
  · intro p hp h
    have e : p < D := by nlinarith
    exact List.mem_filter.mpr ⟨List.mem_range.mpr e, (sm p e).mpr hp⟩
  · intro p h
    obtain ⟨hh, ht⟩ := List.mem_filter.mp h
    exact ((sm p (List.mem_range.mp hh)).mp ht).two_le



private def rough (x : ℕ) := 5000 ≤ x.minFac
instance (x : ℕ) : Decidable (rough x) := inferInstanceAs (Decidable (5000 ≤ x.minFac))

private def mass := Nat.count rough
private lemma mass_at {a : ℕ} (_ha : 3000000 ≤ a) (_hu : a < 3918000000) :
    mass (a+1) = mass a + if rough a then 1 else 0 := by
  exact Nat.count_succ _ _
namespace Wheel
/-- Double the number of repeats at every step. -/
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n/d+1).log2+1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

/-- A word stores a prime and the inverse of six modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%65536
    let v := c/65536
    let M := stripeFor S p >>> ((a + r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 6*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 6*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 6*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 6*(a+r*v+i) ≡ 6*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (6*(a+i)) using 1 <;> ring
  have hn : (6*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 6)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r=1 ∨ r=5) (hp : Nat.Prime p)
    (hd : p ∣ 6*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

theorem comp_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 5000)
    (ha : 5000 ≤ 6*a)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ rough (6*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < 5000 ∧
      6*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 6*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 6*(a+i)+r := by
        rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega),progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  unfold composites
  rw [aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    unfold rough
    by_contra! h
    have hlow : 2 ≤ 6*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 6*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (6*(a+i)+r)

    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) h
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    exact hD.not_ge (h.trans (Nat.minFac_le_of_dvd (by omega) hv))

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 5000)
    (ha : 5000 ≤ 6*a)
    (hr : r=1 ∨ r=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ rough (6*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hr hi

/-- The length of the first class is (n+4)/6 and that of the second is n/6. -/
lemma split6 (a n : ℕ) (ha : 3000000 ≤ 6*a) (hu : 6*a+n ≤ 3918000000) :
    mass (6*a+n) = mass (6*a) +
    Nat.count (fun i => rough (6*(a+i)+1)) ((n+4)/6) +
    Nat.count (fun i => rough (6*(a+i)+5)) (n/6) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, mass_at (by omega) (by omega),ih (by omega)]
    rcases show n%6 = 1 ∨ n%6 = 5 ∨ n%6 = 0 ∨ n%6 = 2 ∨ n%6 = 3 ∨ n%6 = 4 by omega with h|h|h
    · rw [show (n+1+4)/6=(n+4)/6+1 by omega,show (n+1)/6=n/6 by omega,
        Nat.count_succ (fun i => rough (6*(a+i)+1)), show 6*(a+(n+4)/6)+1=6*a+n by omega]
      omega
    · rw [show (n+1+4)/6=(n+4)/6 by omega, show (n+1)/6=n/6+1 by omega,
        Nat.count_succ (fun i => rough (6*(a+i)+5)),show 6*(a+n/6)+5=6*a+n by omega]
      exact Nat.add_assoc _ _ _
    · have hn : ¬ rough (6*a+n) := by
        intro hp
        have ht : 2 ∣ 6*a+n ∨ 3 ∣ 6*a+n := by omega

        unfold rough at hp
        rcases ht with h|h
        · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) h; omega
        · have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) h; omega
      rw [if_neg hn,add_zero,show (n+1+4)/6=(n+4)/6 by omega,show (n+1)/6=n/6 by omega]

def pop (b n : ℕ) : ℕ :=
  let x := b % 2^n
  let L := n/16+1
  let mask := ((2^16)^L - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

lemma pop_spec {b n S : ℕ} {p : ℕ → Prop} [DecidablePred p] (hS : S ≤ 1000000)
    (hn : n ≤ S) (hb : ∀ i < S, b.testBit i = true ↔ p i) :
    pop b n = Nat.count p n := by
  unfold pop
  rw [columns _ _ (by omega),Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_iff]
  by_cases hi : i < n
  · rw [hb i (hi.trans_le hn)]
    simp [hi,show i < 16*(n/16+1) by omega]
  · simp [hi]

def segment (ps : List ℕ) (a S n : ℕ) : ℕ :=
  pop (primeBits ps a S 1) ((n+4)/6) + pop (primeBits ps a S 5) (n/6)

theorem segment_spec {ps : List ℕ} {a S n : ℕ} (hc : correct ps 5000)
    (ha : 3000000 ≤ 6*a) (hb : 6*a+n ≤ 3918000000)
    (hs : S ≤ 1000000) (hn : n ≤ 6*S) :
    mass (6*a+n) = mass (6*a) + segment ps a S n := by
  have h₁ := pop_spec (p:=fun i => rough (6*(a+i)+1)) hs (by omega : (n+4)/6 ≤ S)
    (fun _ hi => bits_spec hc (by omega) (Or.inl rfl) hi)
  have h₅ := pop_spec (p:=fun i => rough (6*(a+i)+5)) hs (by omega : n/6 ≤ S)
    (fun _ hi => bits_spec hc (by omega) (Or.inr rfl) hi)
  rw [split6 a n ha hb,segment,h₁,h₅,add_assoc]

def hits (ps : List ℕ) : ℕ := ps.foldl (fun m c => m ||| (1 <<< (c%65536))) 12

lemma hits_spec {ps : List ℕ} {i : ℕ} (hi : 5 ≤ i)
    (hv : (hits ps).testBit i=true) : ∃ c ∈ ps, i=c%65536 := by
  have aux (l : List ℕ) (m : ℕ) (h : (l.foldl (fun m c => m ||| (1 <<< (c%65536))) m).testBit i=true) :
      m.testBit i=true ∨ ∃ c ∈ l, i=c%65536 := by
    induction l generalizing m with
    | nil => exact Or.inl h
    | cons c l ih =>
      rcases ih _ h with hm|⟨j,hj,he⟩
      · rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
        rcases hm with hm|⟨h₁,h₂⟩
        · exact Or.inl hm
        · exact Or.inr ⟨c,List.mem_cons_self,by omega⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem c hj,he⟩
  apply (aux ps 12 hv).resolve_left
  have hl : 12 < 2^i := lt_of_lt_of_le (by decide : 12 < 2^5)
    (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_false_of_lt hl]
  decide

def basic (D : ℕ) : ℕ :=
  (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)

lemma supply_ok {ps : List ℕ} {D : ℕ} (hl : D ≤ 65536) (hp : basic D = hits ps)
    (hv : ps.all (fun c => decide (5 ≤ c%65536 ∧ c%65536 < D ∧
      6*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
  constructor
  · intro p h h5 hD
    apply hits_spec h5
    rw [← hp]
    unfold basic
    apply (bit_sieve D (List.range' 2 254) _ _ hD).mpr h
    · intro q hq hsq
      have ht := hq.two_le
      have hx : q < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨q-2, by omega, by omega⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hq
      omega
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp hv c hc)
    exact ⟨h₁,h₂,h₃.trans (Nat.mod_eq_of_lt (by omega : 1 < c%65536)).symm⟩

/-- Field zero is least significant. The width is measured in bits. -/
def unpack (data width i : ℕ) := (data >>> (width*i)) % 2^width

def supplyList (data n : ℕ) := (List.range n).map (unpack data 32)

private def ds := supplyList 0x1046138710411381103c137b033d136d102d1369033c13671023135d101e13570338134f03371349100f134503361343033413370ffb132d0ff61327032f1319032d130d032c13070fd312fd0fba12df032312d10fab12cd0fa112c1032012bf031f12b90f9712b5031e12b30f9212af0f7e12970318128f0315127d0f6512790f601273031312710310125f030e1253030c1247030b12410f2e12370f2912310f24122b03071229030612230f1a121f0305121d0f0b120d0efc11fb0ef711f50ef211ef02fc11e70ede11d70ed911d10ecf11c502f611c302f211ab0eb611a702f111a50eb111a10eac119b02ed118d0e98118302eb118102e8116f02e7116902e611630e7a115f0e7511590e66114702e1114502df113902dd112d02dc112702d911150e34110b0e2f110502d510fd0e2010f302d310f10e1610e70dfd10c902cb10c102ca10bb0de910b102c810af0ddf10a502c610a302c5109d0dd0109302c310910dc6108702c110850dbc107b02bf107902be10730dad10690d9910510d8a103f02b5103d0d85103902b2102b02b110250d71102102b0101f0d62100f0d5810030d530ffd02aa0ffb02a80fef02a70fe90d350fd90d300fd302a30fd10d1c0fbb0d170fb5029e0fb3029d0fad029c0fa70d080fa3029b0fa102990f950cea0f7f02920f6b0cd60f670ccc0f5b028f0f59028e0f530cc20f4f028d0f4d028c0f470cb80f430ca90f3102870f290c9f0f2502840f170c8b0f0d02820f0b0c860f07027f0ef90c720eef027d0eed027a0edb02790ed50c590ed102760ec30c450eb902740eb702730eb10c2c0e9b0c270e950c220e8f026c0e870c130e7d02690e750c090e710c040e6b02650e5d0bf50e5902640e5702620e4b0bdc0e3b0bd70e350bd20e2f025c0e27025b0e210bc30e1d0bbe0e1702570e090baa0dff02550dfd0ba00df30b960de702510de50b8c0ddb0b870dd5024e0dd3024d0dcd0b7d0dc9024c0dc70b730dbd0b6e0db70b640dab02460da30b4b0d8d02420d8b0b460d8702410d850b410d81023f0d790b2d0d6902390d5502380d4f0b0a0d3f02350d3d0afb0d2d02320d2b0af10d2102300d1f022e0d130ae20d0f0ad80d03022b0d01022a0cfb0ace0cf70ac90cf10ac40ceb0abf0ce502260ce30aa60cc70a9c0cbb021f0cb90a970cb5021e0cb30a830c9d02190c950a790c9102170c8902160c8302140c770a600c730a5b0c6d0a510c6102100c5f0a4c0c5b020b0c410a290c3102080c2f0a1f0c2502030c1102020c0b0a060c0709fc0bfb09f70bf509ed0be901fb0be109e30bdd01f80bcf09d40bcb01f60bc309c50bb901f40bb709ac0b9b01ef0b9901ee0b9301ed0b8d099d0b8901ea0b7b01e80b6f097f0b6501e50b5d01e40b5701e30b5109660b4701e00b3f01dd0b2d094d0b2909480b2301da0b1b01d90b1509390b1101d60b0309200af301d30af1091b0aed09160ae701d10ae501cf0ad909020acf01cb0ac108f30abd01c90ab508e40aab01c70aa908da0a9f08d50a9901c40a9708d00a9301c20a8b01c10a8508c10a8101c00a7f08bc0a7b08b70a7508b20a6f01bc0a6708a80a6301bb0a61089e0a5701b70a4901b50a3d08850a3901b30a3108710a2101b00a1f01ae0a13085309fd084e09f701a909f501a809ef084409eb01a609e3083509d9082609c7019d09ad080d09a9080809a3019a099b0198098f0197098907ef098501940977019309710192096b0190095f018f095907c7095507c2094f018d094d07bd094907b80943018909350188092f07a4092b079f0925018609230185091d0786090701810905017f08f9077708f5077208ef076d08e9017b08e1076308dd017a08db075408cb017608c3074a08bf017508bd073b08ad017108a50170089f072c089b07180883070908710167086906fa085f0165085d06f5085906f008530163085106e108410160083f015e083306cd0829015c082706c80823015b0821015908150158080f06af0805015407f7069b07ed015207eb069107e1068c07db014e07d3068207cf014d07cd067d07c9067807c3014a07bb014907b5065a079f0145079d064b078d0142078b013f0779013e0773013d076d013b0761061e075701390755061907510138074f0614074b060f07450134073705f607270130071f012e071305dd070905d306fd012a06fb05ce06f705c906f105ba06df05b506d905b006d305ab06cd012106c5059c06bb011f06b9011d06ad058806a3011b06a10583069d056f068501160683056a067f0565067901110665054c065b05470655010e0653010d064d053d0649010c0647010b06410533063d0108062f0524062b01060623051a061f0104061701030611050b060d0506060704fc05fb00fe05f300fc05e700fa05db00f905d504d905d100f805cf04d405cb00f705c904ca05bf04c005b304bb05ad00f205ab04b605a700f0059f00ef059904a7059500ee059304a2058f00eb0581048e0577047f056500e5055d00e4055700e305510452052f044d052900dc052700da051b043e051700d90515043905110434050b00d7050900d60503042a04ff00d504fd00d204eb041104e1040704d5040204cf00cd04cd00cc04c700cb04c103f304bd03e904b100c704a900c604a300c5049d03d0049300c2048b03c1048100c0047f03ad046903a8046303a3045d00b9045500b8044f00b70449038f044500b60443038a043f037b042d0376042700b10425036c041b00af04190362040f035d040900ac0407035303fd00aa03fb00a903f5034903f1033f03e5033a03df00a403d700a303d100a203cb032603c7009f03b9009e03b3009d03ad030d03a9009b03a102fe03970098038f02f4038b0094037702e003730093037102db036d0090035f02cc035b008f035902c70355008c034702b3033d008a033b02ae03370089033502a4032b008703290085031d029003130081030502810301007f02f9027702f5027202ef007c02e7026802e3026302dd025e02d7007802cf024f02c5007502bd024002b3007202ab007102a5023102a102270295006e0293006d028d006c028702180283006b0281020e02770204026b0067026901ff026501fa025f01f5025900640257006302510062024b01e1024101dc023b005f0239005e0233005d022d01c8022301c3021d01b4020b00570209005501fd005401f701a001f3005201eb019601e7005001df004e01d3018201cf004d01cd017d01c9004b01c1004a01bb016e01b7016901b1004801af015f01a5004601a30155019900430191014b018d004101850040017f013c017b013701750132016f003c0167003b01610123015d003a015b011901510114014b0035013d0105013900340137010001330031012500ec011b002f011900e7011500e2010f002d010d002c0107002b0101002a00fb00c900f1002800ef002700e900bf00e5002600e300ba00df00b000d300a600c7002100c500a100c1002000bf009700b5001e00b3001d00ad001c00a7008800a30083009d007e0097001900950074008b0017008900160083006a007f00130071005b006d0012006b005600670011006500510061000f0059000e00530042004f003d0049000c0047003800430033003d000a003b000900350008002f0024002b00070029001f0025001a001f0005001d000400170010001300030011000b000d0002000b0006000700010005 667
set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem correct_ds : correct ds 5000 := by
  apply supply_ok (by decide) (by decide +kernel) (by decide +kernel)
end Wheel
open Wheel

private def rankData : ℕ := 0xbe13faa7a42b6e46d684d94c7b1ea394499d8e94435fa6251da489f7dbcce5e8908de856c7f8d3395b01ff5e2a4dd5de257f8589350e4ad361269d3ec9ca38463d4f6b3d7e0a0f5343cabf7fd2949bd730dfe26d259815f7f837495c3dadf4e2d1a731cb7c483457fd14def43d13c8c4b79d9742a5a5c5e461d072075778f13419a4695e2a75051fb77778873fffc1c5dd824ff49d89775db3fc96405dacd4fc2fb997629b3e7364fdd8034f91b0dd7590b3dc9f575d488cf536c5f744a93c5f7bb5cd494ed40bfb7310f3b0ab6bdcb064eacfa37726653a4c65f5c953ce8ecaf1724953a329395c9044e8a73f17171d394a644dc5a74e507b1f7162939396a4dc38ece2c475f70b0d387e37a5c1c64e0ea2d37041d3807cdc5c00c4df11ac16ff2137b35135bf6acde67fc76fb9337785945beae4dd9de3b6fa07375f0b9dbe664dd5a91b6f32136e9dde5ba8a4d94f25d6e48f35f85485b82a4d6d86376dfa535a57c8db783cd63290d6d19534bf7c85b40a4d29c0476cf1b34969dd5b3834d21913f6cd91347e022db3204d1b6c4f6c7173413f625b1684cfee6b76ba3b33414035abe4cca620176a91b32307995aa074c881b1f6a4b131e8d105a8844c70471f6a13531b13865a7a9cc62590f69e1731818afda74fcc5c6f7769b8d3159fddda646cc4ca5b769695310b1e4da521cc3ae593690b530acb9bda3ec4c27417568c1b306644bda2a94c13aeb5687b9301fd62da0f04bf85cb567fa92fa367c59f45cbdf279567b152f5d851d9e874bd3886f678bd2f36f7159da1cbc5fac9673af2ee9a1d59be4cbaafa1b66cc32e7dcac59ae0cb9ba80966a972e5f437d99654b84c461663052ded03bd98634b758b2f660a52dc6fdc597624b664c7f65b9d2d7ac21d96b64b5ae5a965a272d63f60595e44b4f8cb7656172d27854d95674b47fe55652872cf2ccf594834b3ace2164f852cc5a15d9366cb29e29b64c4b2c911edd92e64b226767649012c6434ad91234b084243644532c19799590024af78b9163f8d2bd6c3558fb64af1fa0b63d892bb92c2d8ee74ae6df4563a192b85216d8e494add8e49637132b589d458da2cad44f03630172af116d58be5caba6f3362ba32aaf35358ac94aa9f66362a2d2a99483589a04a9985876260b2a5ed5f588494a85838b61e2329ea7e2587444a76fb3961ca329d4a37586e94a7194736198f29a956bd85274a583c816140f2959cf3d84c8ca52d9f76129b29443d2d840aca48104b60c0328e6cd9d82eeca37ea8760b1328d882fd82a34a345ac9606ad28983cdd818f4a2449036020d28584a658043ca1285a15ff05282db1fd7f86ca07dfa35fbb327fc12657e46c9f62d0d5f88527d1ae257d8449eb9ae95f59f27a75dcd7d2349e6566d5f325278439457cb149df476d5f08b2760e7657be1c9d4b5c55ef0b274bc65d7b8c49cf6ee15ed0d272fbeed7b2dc9ca304f5ec052721b90d7a8a49c16eb35e99526fec56579eec9b8bed55e50326c022f578ad49a754275e21926964fd5782a49a05a855df9d2673745577aec99962715dc232642fe7d76c7498d4c495daa3262e550576874989d9f55d81b260bd91575aa497dca795d61325f03bbd74c24971ba8f5d12925ab5e0d73c74963fab55ce23258243dd7325c95b6d5d5caa52552537d7160494397275c4af2500b55570a5c93960295c21f24deb44570644935feeb5c11b24d1392d702549329b695bf0124b6063d6f6a492871315bc8b2494490d6ee24921afcf5ba85247949556e67c91af24f5b889245e615d6de44914386d5b613243c8f6d6d60c90d755d5b41d2421a57d6c4d48fe550b5ad0b23c3cad56b0448ed990b5ab8b23afc0ed6a6248e542df5a7112373b7f5698448d99f135a5112359267d68e148d14f055a311233ea00d688148cc55b95a11123241dc567e4c8c40f5f59e0d22fc7d8d674448bbd58f59c2122e2158d6660c8b053075991f22bab855662448ad0a875980b22ad8e6565a648a674335932f226bd8dd6488c897b2eb58f132237a1f563ad488c487f58da122242ab562ef48828ad758b352203ae356285c87da8d95898521f02ecd6165c86f1d695852f21b5ecf560e24868a76d5828f21959e0d60874863c1715811121822a056002485d4ac957f91216eb6fd5facc85872bb57e0b215b70b55ec2484d3aef57a85212e7ffd5e82c84a02555799321219ca55de7484200895760520f4c6655d444839fb21574a320e176355d02c836c2a35730720ce34cd5ca64831f6cb5720f20c1967d5c65c82eccb95709120ae70955c01482a02eb56f9720a1ac9d5bc2c826ceaf56e952094e02d5b61482213d956d1b208207e55ae5481bbcd5569b1205588055a42c813c55d5678d203c191559604808ba1956521201ca5c5590a4803fb93563a92009a5b558c2c800d79f5621b1ff6d7655864c7fc24a9561171fea39055805c7f766fb55f231fd0ef255782c7f11e4555d8f1fbe124556ea47e943bb55b011f9ecaad56a6c7e61f035598b1f8bfb1d564ac7e170095589d1f7f86dd560747de4e45557931f72f7cd55a2c7d99b7b5560f1f6043a5556747d67f05555031f53c125550ac7d1d2c5553971f41193d54a5c7cd2c5b551971f285805542447c6fc6d550151f15b2a553e147c3e09754e8f1f0308ad5385c7bf35ed54b331ed7a34d528147b2d72b5499b1ec52595524747afbe8b548111eb2b3dd51eec7ab265b547131ea6775d51a2c7a81599546231e9a2f3550e0479ed9d9543151e75444550aec79bcc79542071e68f9e550634798b705541111e5cb7cd50244795a3f9540151e5061ad4fc9c791108b53c1b1e1f8f1d4ee447865d2f53b111e135e254e654780493f5393d1dfb1d154e03c77bbaff537951de8d30d4da3477728f1536011dd6a5bd4d65c77421df5330d1db237c54ca3476b07df532531da60de54c64c76802f35310f1d9a11a54c14c7637ccf52f1d1d81ec354ba2475efc5352e211d75e60d4b44c75a768d52c911d63cf754aa7c752ed3f52a051d45c8654a65c74ff3b95293d1d39d6a54a26c74cf227528151d2db54d49e74749e9fd526951d1ba0dd4983c7456aef525951d0fb27d4925c740f1615240b1cfdafdd48eac73deead523091cf1cc8d48ac473af49b521871cdfccfd480ec733829551f471cc2004d47a3c72f02a751d051caa12c54723472906e951c051c9e3e1546c1c7249ff751a051c8697054644c71eb05f518a31c74d175460a471bbb51516931c5d0d0d4547c712cdf95148b1c454c9d44e3c70e606d513011c339665446347087a39510911c1629dd43e1470295e150e271bf8b78d436646fcb76b50d271bed043d4325c6f9c91750c091be14e4d42e0c6f6dc9350b091bd586154283c6f273375099d1bc3f16d4244c6ef89b55089d1bb853154202c6ec9beb507911bac9fc54161c6e55c0b505111b8f98054126c6e271b5502171b6ca985406bc6d9b4fd501111b610c6d402546d6ceeb4ff851b4fa7653fc446d271e14fe9f1b43e4053f8346cf8b1f4fd051b32a3a53f0646c9c1014fb051b1b647d3e83c6c3f0374f79d1af3017d3dc1c6bb4fb14f6051ae1bffd3d23c6b421494f41d1acab50d3ce6c6b141dd4f3071abf3de53ca546ae63d94f1031aa86e853c22c6a8af4b4f00b1a9d08b53be646a5d0e54ef011a9181753ba646a2f14f4ee1f1a8608453b6746a015b14ed311a7a985d3b04469bcef74ebb71a6987e53ac44698f6754ea9b1a5e307d3a8446961ab14e90b1a4d02c539c0468d8f934e5011a1f9f45393dc6867ffb4e38b1a0eb06538c2c68243814e2851a0373a53882467f71f14e19b19f81abd3841467c99fd4e08519ecd5dd38004679c90d4df8b19e17fd537c4c676fb114de8b19d65bed3783c67432154ddad19cb38453707c66e90cf4db9519b4a38d36c9466bc1f54da8b19a97945367046678d5b4d7931987fc6535c2c66097e74d683197cc0ed3586c65dcd094d511196bf6453522c65999634d4051960d48d34e4c656d13d4d3091955bad534a5c65408094d209194a808d3431c64e733f4d0051934464d33e5464babcd4cf1b19291b4d33a5c648e0654ce0d191e03dd33424644b9634cc2b1907ce6532a1463dccc94ca1718f1a51d32434639a59b4c89f18e11b5d3201c636e1dd4c7a518d614a531d4c63426a34c68518cb299d318546316d414c58d18c03045314bc62eaabf4c19f1894205d3044c623ad2b4c0b118892f4d3002c620ef454bfc1187e3b6d2fcac61e2fe74bea318734bb52f82c61b74f54bc0d185815f52ec746134f214ba9b1847d31d2e89c61097d74b989183ce3152e46460dd9cf4b88d1831fc352e05c60b22f74b6191816e3152d6446045fbf4b509180c1a8d2d28c601a8c14b28d17f0e8bd2c92c5fadc3f4b19d17e605ed2c40c5f82a5d4b09117db47252be3c5f421314af5117cb25bd2baa45f16e034ae1917c044dd2b4a45ed6a954ac8f17b038ad2b02c5eab5e34ab0d179ff90d2aa4c5e6ac934aa01179547ed2a62c5e3f86d4a8b51785073d2a0345dfeb8b4a799177a5b0d29c8c5dd41474a619176a5f552964c5d9405b4a50b175f9a252927c5d68c874a397174f9a8528c3c5d2908f4a2b11744ea35288445cfe88b4a10517351765282145cbf1094a037172a644527e5c5c9426549f1d171fc16527a145c69e7949d8d170fcf9d274ec5c2a25b49c9717054d45270045bffdf349bd116faaff526b345bc04bd4998b16e572252641c5b80c714988316daed7d25c245b2c3c74950b16b60d852503c5aae1754939316a637bd24c745a841a549291169bd5a5244445a30b69490a11686ec8d2408c5a06c4948f8b167c6b4d23c2c59dcba148e05166cbdb52343c598975948c85165d2dfd2311c595fd0548b9f1652aa7d22c545935be548a93164838452265c58f77894891f163897f52228c58cdafd487891628eabd21a14587a47548611161961ad2168c5850fcb48525160f07fd2122c5827753484171604b23520e4c57fdda54831f15fa4a7520a6457d45e54818b15ead6652045c57968ad4800515db493d1fe5c5758a2f47f1d15d0f7151fa5c572f37547e1715c6a2ad1f62457060c147d0b15bc747d1f22456dd27347b8f15ad09151ec14569f7b347a9d15a2ccdd1e8445676af9479bd15987f451e40c564d5914789f158e3dcd1de4456103ad47709157ef6f51da2c55e782f476051574d3ed1d6b455bec0b4751d156a9ffd1d24c5595e154740715604f651ce8c556ca7d4732315560a8d1ca5c5543a9747205154bce5d1c65c551acaf4711d1541ac151c22c54f26ff47007153778dd1be7454c9bfb46f1d152d67dd1b81c548d0b346d97151e43051b44454644e946c1d150ee4251ae24542790146b231504e8751aa2c53ff3b746a1114fad2ad1a48c53c323d4689714ebbdf51a044539aaf94670914dca09d1963c5335d714648f14c3638d190d452f9a4d4638d14b9606518c4c52d18814628f14af5f5d1881c52a95254618114a5588d1843452814db460cf149b5efd18084525989b45fa514916ac517c54523177945e81148759351761451f58f345c8314736d6d1700c51b9d9145b8f14697eed16c8c5191d7745a89145f80c516824516a77d459891455b0151620c512ef334585f1446c71d15ca450f3201456911437cc5d1566450b7b074552f1428f1b51502c507c4d345331141531ed146bc50191434511314016e251422c4ff24c74501313f7a32d13e244fcb1b744f0b13edd03d13abc4fa387b44e3b13e3fe0d1362c4f7c4d944d1113da2c6d1322c4f54e4144c0d13d0477d12e2c4f2d66d44a8b13c18ff51283c4ef3151449b913b7d8cd120144ea50d74478b13a4637511d1c4e7e17f44685139a9ce51188c4e567b94458d1390ca6d114044e2ff57444111382489d10c2c4de232944213136ed25d1065c4da7e6d44011135b761d0fc344d4755943e9d134d1b1d0f9344d210b343d9113437dc50f42c4cfaec743c891339e19d0f0444cd41ff43bbf1330378d0ec544cada7543a8b13269cbd0e82c4c876914390513183aed0e2244c4dd0343803130e95a50de5c4c273314370d1304fd8d0da544c00c634360912fb686d0d6044bda6d54341712e847650ce5c4b8ddf34328312d9ef350c69c4b4193b4310512cb9a450c2544b1b4ab4302f12c213bd0be6c4af52d942f1f12b89a0d0ba2c4acf58d42e1112af0c250b6144aa91f742d0312a57b4d0b2244a82dbd42c05129bfded0ae3c4a5d0b342b0d12928c050aa444a3750f42a35128912bd0a66c4a1184f42915127f9c0d0a20c49eb8ab428111276266509e7449c58ef42709126caec509a04499fd814261112634bdd09614497a4ed4251f1259e4e5092344954ccd4232112470e6d08a24490968142231123db23d0862c48e3a7d42105123445050823c48be28b42005122acd0d07ebc489887f41f0512216efd0784c486083f41d0b120ee4a5072044828c9141b851200d8f506c6c47f0cad41a8d11f797ad0681447cbdfb419d111ee57ad0642c47a6f6d4180911e06da505e14476f10d4170d11d7247d05a44474a3734162711cdeee50541447129cb4149911bff7cd0506446ed7db4139311b6c9ad04a7446b609b4121111a8e1750468c4690aef41123119f905d0427c466c0c74101d119666cd03e5c46472e740f13118d3bf503a34462293340e13118416ed0366c45fda6b40d05117adc150323445d92d740c051171ac2502e3c45b436d40b1911687bdd0282c457d7d340997115adfad024244558dfb408a51151b46d0203445342d7407a911488b150185c44eb81b405951136632d0101444a34254039711244b3d00cec447f0b5402a3111b26fd00824445a6414018511120fe50041444363b7400a911090aad0008444126893ff0910fb8af4ffa3443dc0cf3fe0910f289bcff42c43a61073fc8b10e50434ff08c4381f0f3fba910dbf724fec4c435db653fa8b10d2e5a4fe82c43399a33f98910c9f744fe444431607d3f8a110c105ccfe01442f226f3f70710b395fcfda2c42bc6273f61b10aa98ecfd62442985693f50310a199acfd2244274a733f4111098bdf4fce1c425129f3f31b108fda5cfc82c421c3073f1bb10829a94fc45441f85013f08910799dacfc05441d4b673ef05106c4b94fba44419f79d3ee1710636304fb62c417bccf3ed0b105a862cfb22441584e13ec051051b4dcfae7c413505b3eb091048c6b4faa6441118a13ea2f103ff85cfa41440dc75f3e80b102e54fcf9e4440a7cbf3e72310258454f9a6c4084a173e61b101cbc54f967c40616813e48b100fa15cf904c402d1153e309100298bcf8a143ff8ad73e20b0ff9c6c4f86243fd59a33e1110ff10574f82543fb287f3e01d0fe841f4f7e943f8fa233df0b0fdf9664f7a543f6cca93de070fd6d9e4f762c3f4a11f3dc850fc9e374f704c3f167093db910fc138bcf6a043ee28693da050fb448acf66743ec005d3d9270faba3b4f602c3e8bc0b3d7970f9e959cf5c143e694613d6850f9610acf58a43e46cd93d5850f8d667cf542c3e243ff3d4850f84ba2cf50443e01aaf3d3950f7c2244f4c343ddf7dd3d2890f7389acf48743dbcce93d1a30f6ae23cf44443d9a3cb3d08b0f6233a4f406c3d779eb3cf970f59a314f3c8c3d556093ce890f511dd4f38c43d334f33cda10f4888b4f32943cffebd3cc050f3bb804f2e743cde0253cb0b0f334e64f282c3cab14f3c9930f2686acf24043c890b13c8910f1e0f5cf20543c675df3c7910f158ad4f1c2c3c455753c68f0f0d1a7cf18443c238af3c5090f005a1cf12743bf09333c4090ef7e7acf0ec43bced9f3c3310eef86ecf0a743bad2cd3c22d0ee6ff54f062c3b8b1693c10b0ede867cf02fc3b69a4f3c0170ed62c3cefe943b47b9b3bf0b0ecdc3d4ef73c3b04bc33bd030ebd0734ef21c3ae34133bc150eb49c74eee343ac1b373bb130eac350ceea2c3aa016b3b9070e9b7114ee23c3a5d2193b8030e9308fcedf0c3a3b5c93b7050e8ab0b4eda3c3a1a16f3b6150e825674ed42c39e8a2f3b48d0e75f7bced04439c78ef3b3a30e6db74cecd8439a65053b2910e65711cec87c398534f3b12f0e590bdcec26c3953b3f3b00f0e50c954ebe9c3932b0f3af110e48803ceb84c39012653ad170e38073ceb25438cfcef3ac0b0e2fdadceae1c38aeef73ab050e279b54eaa2c388deff3aa0b0e1f671cea644386d0a33a9110e1721ccea204384c2393a8030e0ef30ce9e4c382b37d3a73b0e06b5c4e9a1c380adf73a60f0dfea744e967c37ea3553a5130df68074e921437c9ec53a41d0dee6194e8e0437a91473a3150de63ba4e8a2c3788ccb3a20d0dde1e4ce862c37682b93a1030dd604c4e82343747b933a0010dcdde54e7ea4372751939f170dc5c694e7a4c3706ca339e0d0dbda4ece760c36e648b39d050db58cb4e723c36c5f8939c070dad70f4e6e5c36a5bf939b050da57c3ce6a143685c3939a0b0d9d740ce66443665add399070d9566bce62643645767398170d8d4fbce5e7436254cb3971f0d8559f4e5a643605bd9396290d7d7454e541435d5e613949f0d716554e4ebc35a59653930d0d655c3ce4a143585c3b392050d5d8874e46bc3566209391050d558f84e426435463b9390050d4d99c4e3e6c352697b38f1f0d45bbfce3a4c350730538e050d3dcf0ce361434e738738d050d35dd14e324434c79db38c0b0d2df1fce2e3434a7ea538b050d26073ce2a0434882b538a3d0d1e2c5ce262c34690613890f0d1659cce221434495b13880d0d0e6884e1e443429c2b387530d067e9ce1a54340a7f7386130cfebc34e161c33eb073385010cf6ce84e121433cba49384150ceefaece0e4c33ac1a5383190ce714b4e0aa4338cb09382250cdf412ce0704336d7a5381070cd785a4e0214334e5ad3800b0ccfac6cdfe24332f1d937f030cc7ed3cdfa1c330ff6b37e290cc014b4df63c32f0ac137d030cb837ecdf2a432d192b37c110cb084ecdee0432b291d37b110ca8c914dea643293cf337a0b0ca117fcde6343274cd3379050c99598cde2dc3255dc7378090c91a02cdde6c3237187377050c89f5f4dda0c32186e9375890c7e610cdd47431ea531374890c76b13cdd03431cb695373850c6efdacdcc6c31ac929372970c6756dcdc84c318df6d371870c5fadf4dc444316f5cb370d10c5814c4dc0a431512a736f830c50719cdbc2431326df36e130c450fd4db6443104bbd36d070c3d7894db27430e68f736c110c35dc74dae2c30c83d736b170c2e477cdaa4c30a9db136a050c26a2fcda644308b4b1369050c1f05f4da23c306d0db368110c178754d9e1c304ef71367030c0fed1cd9a743030c1f366030c08704cd96443012ca13651f0c00e264d922c2ff4a49364210bf9662cd8ea42fd67133630d0bf1e3ccd8a642fb87e5362410bea557cd86842f9a5cb361090be2ddecd82242f7c859360090bdb6ac4d7e142f5ea3d35f010bd3e924d7a2c2f40efb35e050bcc836cd76442f2340f35c890bc16f7cd70042ef6ca335b830bba044cd6c2c2ed91f735a910bb28e4cd662c2eac869359170ba76c24d62442e8edad358030ba00f64d5e3c2e71301357050b989ab4d5a1c2e53a8b3560b0b912ca4d56142e3632b355230b89cf7cd525c2e18801354210b827a8cd4e5c2dfb07b353050b7b129cd4a142dddadd3520b0b73add4d468c2dbfef7351590b6c4a24d42342da2a433500d0b6507fcd3e2c2d8552b34f090b5daebcd3a442d67ebf34e110b564f8cd36442d4ab3f34d1d0b4f03bcd32942d2d7f734c1d0b47b514d2c142d01c6334a8d0b3cd2b4d260c2cd61f9349070b31e3fcd22042cb90f7348370b2aa4acd1e442c9c2d3347090b2365dcd1a0c2c7f3eb3461b0b1c3cdcd145c2c54113344970b11634cd10142c37397343910b0a33acd0c742c1a439342a10b02f57cd082c2bfd731341870afbba2cd04142be0a31340830af4890cd00ac2bc402133f890aed73eccfc0c2ba71ed33e830ae63c34cf8242b8aac533d910adf173ccf44c2b6e16733c890ad7f97ccf09c2b51e9733b8b0ad0de74cec0c2b358b933a930ac9dc0cce8542b195c9339990ac2bc24ce4d42afcaf33389b0abbacacce02c2ae083f337970ab49afccdc042ac43df336890aad7bdccd8342aa7e733359f0aa67ac4cd4642a8ba873348b0a9f72e4cd0a42a6fb6b333950a986424ccc642a5377d332910a9153e4cc8842a3755b3318b0a8a5014cc4742a1b4bd330810a8344fccc05c29ff0a732f870a7c3a14cbc4c29e345732e8b0a75408ccb60c29b929132d0b0a6ac36ccb2d4299cd9d32c350a63ad14caea42980fb132b0f0a5cc67ccaa2c296543332a010a55d704ca614294986f3290d0a4edec4ca2ac292d9f9328010a47f38cc9e7429120b73271d0a4106ecc9a2428f605d3261b0a3a0d64c979428da1cd325170a3318c4c925428be7f73240b0a2c2a14c8e1428a2efb323190a2542b4c8b4c288736f321a30a1aeb1cc842c285e0e1320870a141b5cc80142842d7b31f890a0d4c1cc7c24282787331e830a067794c7824280c31531d9109ff9394c745427f06c731cb709f8b4b4c6e2c27c7b2b31b1109ee8cd4c6a3427ac58331a1709e7a40cc643427836ed318a709dd6d94c600427683873178709d6a324c5c34274ceb93169309cfd184c582c2731d233158309c91924c54042716e113148509c25bdcc500426fb93d3138d09bb8e54c4c5426e0cf33129b09b4e7c4c482c26c63233118b09ae2a44c441c26aafb5310a909a767acc405426902b130fa909a0ac3cc3c1c267554f30e8b099a0d44c381c265aea930d9109935bf4c3414264020330c83098cb45cc302426256bb30b9509860254c2c14260a90b30a93097f4e04c282425efc793099d0978a25cc242c25d51f53088d0971fe4cc20a425bae1d307a1096b6a7cc1c0c25a06ef306890964d4dcc187c258602930583095e3dd4c1464256bf113049b0957b35cc10042551ae7303b1095125acc0c4425374cb30287094a81fcc0824251cfb3301850943f31cc04142502bdd3008b093d6fdcc003424e8e832ff850936f34cbfc2c24cea312fea30930602cbf80c24b46972fd950929d274bf44c249a41b2fc970923497cbf00c24805032fb81091cd7d4bec0c24667bd2fa9509166324be814244c9c92f987090fef24be4142432b8b2f88b09096ee4be02c2418a1b2f7910902e9acbdc3c23feae32f69108fc71f4bd84c23e4de32f58508f6035cbd43c23cb0092f39308e91ffcbcc042397b092f28908e2b374bc804237db472f18908dc385cbc41c23643ad2f09108d5e624bc08c234acc92ef8b08cf8c04bbc24233148d2ee8308c915ecbb81c23177db2ed8708c2bb6cbb41422fdfbf2ec8b08bc4984bb04c22e44392eb8d08b5ea14bac2422cae992ea8708af93a4ba81422b16f92e98508a93914ba44422985412e89108a2f72cba014227f11f2e7a3089c962cb9c142265ce52e681089647acb9854224ca4f2e5850890030cb947c22333792e4950889a914b9084221a1752e38308836714b8c2c2200fd52e291087d214cb88a421e7e172e1830876d96cb842c21ced232e08f0870970cb805421b5def2df8f086a5e3cb7c64219cf3b2dea108642a94b783421842ab2dd85085dec24b743c216b2632dc890857a664b7084215225b2db8b085176ecb6c3421399232da97084b4c94b68442120b0d2d98108451314b64442107a212d881083ed384b601420eee5d2d7850838ab1cb5cbc20d667f2d68f0832891cb584420bda192d583082c4d34b546420a4e112d48308261fa4b502c208c0cd2d381081ff0a4b4c24207363d2d2910819c34cb4824205a8f92d1a1081396c4b444420421952d093080d8324b40242029fa52cf810807734cb3c5c20119bd2ce8908015374b38141ff94452cd9107fb38bcb34541fe0d332cc8b07f531e4b301c1fc8c172cb2f07ec2d74b2abc1fa49eb2ca0307e6220cb265c1f8c87d2c91307e015ecb228c1f743472c80507da1354b1e2c1f5c6492c70107d4140cb1a3c1f4433d2c60707ce07f4b16041f2c3472c50907c8076cb12141f142ad2c40d07c20efcb0e2c1efc53b2c32b07bc2564b0a0c1ee488f2c22b07b62b7cb065c1eccc792c10f07b039f4b025c1eb4fe32c00107aa3cecafe4c1e9d5112bf0507a45a74afa1c1e856552be01079e653caf60c1e6dc3f2bd0507987634af2841e562c92bc0b07929f4caee141e3e6cb2bb23078cb18caea4c1e270052ba030786cf1cae6341e0f7eb2b9110780e62cae22c1df7bbd2b80b077afd24ade141de04512b71b077526acada0c1dc8dbf2b605076f50ecad6541db164d2b50507696c6cad2741d99c0f2b40507638a94ace141d8243f2b30f075da8b4aca041d6b28f2b2170757e314ac61c1d53d7b2b10507520a1cac2541d3c9bf2b00d074c4d94abe741d25c052af0507469404aba041d0ebd72ae090740b90cab62c1cf764b2ad01073afabcab2241ce08472ac2907353c4caae141cc989b2ab01072f827caaa0c1cb28092aa1d0729ccc4aa61c1c9bd672a91107241a64aa2141c852eb2a80d071e78dca9e041c6e9d72a7050718c43ca9a441c5776f2a60b07130d7ca96041c40d952a505070d636ca92241c2a23d2a40b0707b0f4a8e3c1c136b92a3250701f684a8a141bfc9d72a18906f99064a842c1bdacb12a0b306f3dad4a80cc1bc41e329f9306ee367ca7c041bad83d29e8506e892bca78041b96dd329d8706e2ec74a740c1b808a529c8506dd4ddca70141b69df129b8506d7ad3ca6c3c1b536dd29a9106d2167ca68441b3d26d2998306cc7b1ca64041b26f6f2988506c6f49ca610c1b109b52978106c154dca5c041afa6a72969306bbd1eca58341ae46f92959d06b645d4a543c1ace1232948306b0c314a502c1ab7e3d2939306ab347ca4c341aa1d5d2928b06a5bcfca480c1a8be3b2910d069d691ca42441a6ae89290090697f39ca3e441a54b2b28f0306927f7ca3a0c1a3f14928e17068d049ca361c1a291d528d3b068795e4a32141a135ab28c4106821854a2e2c19fd67528b07067c9d3ca2a6419e76a928a1506772aa4a261419d1f6d289050671c41ca223c19bc3bb28805066c5ce4a1e0c19a6afd287050666fb8ca1a0419912e52861706619984a1614197b45928503065c26fca122c1965d85284070656c2c4a0e7419505dd2831306516be4a0a1c193b2b12821d064c1044a06041925cc3281130646c1fca021419106d1280110641620c9fe4418fae8f27f07063c09a49fa1c18e591327e030636b77c9f62418d047127d2906316a149f22c18bb08727c11062c18b49ee1418a5cbf27b050626d7949ea241890c3127a090621913c9e4041871327278a10619a4949e01c185c0cf27781061462ac9dc04184714727685060f25249d84c183223d275850609ddfc9d44c181d0d5274910604a5f49d03c1807e0d2738905ff587c9cc1417f2bd72728d05fa1dfc9c80417ddf252719705f4e21c9c49417c94412708b05efadf49c0b417b461726f9b05ea74849bc14179f80126eb905e541d49b854178ada326d8305e02c649b41c17764c726c9d05dafd8c9b0741761b3926b8f05d5ded49ac0c174cf1326a8905d0adec9a82417388bb2698305cb8bec9a43c1724275268c305c67e3c9a044170fb272678305c16d9c99c0416fb6232668105bc46b49980416e6dc7265ab05b735349940c16d28fd2649705b21d8c9905c16be5cd263af05ad05ec98c1416a9f232628505a7f1cc9885416958cb2619905a2e04c98434168165526091059dcf649804c166d3a525f850598c2bc97c0c165929525e890593bf3c978141644df925d91058eb3ec9740c1630f2725c8f0589bf049702c161cd0b25b850584bbbc96c1c1608dcd25a87057fb42c9684415f4d3f2598b057ac1e49641c15e105f2588b0575c3fc9604415cd38b2578f0570da2c95c2c15b95a325685056bd8cc9582415a58d7255970566f654954541591e8b254890561ffdc9502c157e3f125387055d1fbc94c44156aad1252b105582f6c948041556cff251a905533c6c9443c15433b12508b054e556494074152f6c524f830549616c93c34151bb8124e8905447a7c938441507cab24d8b053f93749342c14f48a524c83053aba7c9300414e14b924b9b0535e85c92c1414cdfd324a8d0531173c9286414bab552498f052c44649247414a77e12488b0527714c920441494389247a90522a3cc91c8c1480c2124697051dcd6c9184c146dc292459f05190a7c91434145a8c72449105143b449100c14478af24393050f816c90c4414345e724291050aab6490814142130b2419f0505e2e490444140e11d2408305012e249004c13fb47323f8f04fc6fb48fc4c13e837b23e0b04f54ed48f64413cbb9b23d2304f091bc8f24c13b90ef23c1704ebecac8ee1413a644323b2904e73ce48ea4c139381723a2d04e2935c8e60c1380e0b2390504ddd7d48e24c136df7b2380104d92ab48de0c135b4a92370f04d47a148da1c13489a32361104cfc31c8d64c1335f6b2350504cb220c8d22413233a92341104c681e48ce441310d552330504c1e8a48ca1412fe7f72320304bd50048c61412ec1a32310504b8b2c48c21412d9b5b2300904b427e48be2412c775f22f0b04af91d48ba2412b51dd22e1904aafe9c8b64c12a291d22d0504a656ac8b22412901d522c0504a1c3f48ae1c127df5122b13049d3f6c8aa24126bef322a070498b8c48a6141259e2d22905049428ec8a27412479d122803048fa92489e1c123578322717048b1a6c89a1412236452261d04869f8c8961c12115b522507048225448921411ff57322405047da00488e1c11ed85b2231b04791ed488a3c11dbb63222090474af848863411c9a9b22103047037348825411b81e122003046bcd8487e2411a654721f0504674fec87a1411946af21e1d0462e3d4876141182a1f21d0d045e67748721c1170ee721c13045a0dfc86e44115f8e921b150455a82c86a3c114db9d21a0304513d748660c113c2e12190b044ccffc86244112a5a92181d04486cf485e6411193712171904441dfc85a7c1107d9121601043fbdac8568c10f647521507043b68fc8521c10e4c912141104370d0484e2410d340d213010432af0484a1410c206721205042e5e448460410b0cb921101042a1cb484214109fc6f210010425d37483e44108ea5f20f370421837483a54107dc8b20e39041d4e9483624106cb1f20d05041905948320c105b58d20c030414ab9482e1c104a27520b0104106ce482a04103930d20a0f040c332482644102888b2090d0408026c8222410178b9208270403c1ec81e041006a632071b03ff93ac81a740ff5e432063703fb63b4816240fe51952050103f72efc8120c0fd45e72040703f3034480e340fc38f92030903eec74480a8c0fb2e972018503e88d1c8046c0f99e472008903e45a34800640f890ff1ff8703e032ac7fc2c0f788451fe8b03dc1a647f82c0f67f971fd9703d7ed847f41c0f576e91fc8f03d3c9cc7f01c0f46eb31fb8f03cfa7d47ec3c0f366d31fac103cb8e647e80c0f25edf1f99703c778547e4540f15e1d1f88303c366347e0140f055f31f79d03bf47cc7dc0c0ef512f1f69503bb3fb47d8640ee4c811f59903b731047d4440ed4b251f48703b32c1c7d00c0ec4ba71f38303af2b747cc140eb47d91f29103ab163c7c8bc0ea41ed1f18503a7033c7c4440e940e31f08503a307247c0140e842a31efad039f06647bc240e741ad1ee81039b04ec7b81c0e640d11eda1039702347b4340e541ef1ec8303930b147b00c0e4410b1eb87038f11947ac040e343231ea97038b0c6c7a8140e245571e98503871c6c7a4440e149e11e88f03832fe47a02c0e04f0b1e7a7037f456c79c040df52db1e68b037b4b347982c0de579d1e581037768dc794640dd5d271e4a90373808c7903c0dc62131e383036f924478c5c0db69351e28b036bbf947882c0da73531e1850367ddac7845c0d97d731e09d036408c47806c0d8854b1df9b03601f2477c1c0d78db11debb035c4b547780c0d698c11dd8d03587054774240d5a1e31dc89035494847701c0d4a8f31db870350b99476c4c0d3b6bf1da8b034cf6cc7685c0d2c3671d99103492d4c7641c0d1d12b1d88303455d1c760140d0dde51d78b03419ad475c4c0cfef391d68f033dd944758140cefebb1d58b033a14947542c0ce0bcd1d4a703364c54750340cd18df1d3a70332847474c1c0cc27f51d2bf032ec63c748b40cb38b11d1a7032b09fc7441c0ca4bd91d0a103274d2c740040c95d411cf8103239edc73c2c0c8702f1ce95031fe6ac7383c0c7815d1cd91031c261c7346c0c692591cc850318788c730340c5a6471cb850314bf0472c740c4b88d1ca81031106fc7283c0c3cd031c981030d6124724040c2e3731c88b0309bcbc720340c1fdc91c791030622f471c0c0c1143d1c68503028144718140c02cff1c58502fee784714240bf44751c48d02fb4834710a40be5bb91c38902f79e8c70c140bd74171c28902f40a84708240bc91b51c18d02f07914704040bbad291c08102ecef5c700740bac8571bf8702e95d4c6fc6c0b9e5191be8b02e5c83c6f81c0b900c91bd9102e240546f40c0b81bb71bc8b02deb06c6f01c0b73acd1bb8302db22946ec040b657e11ba9702d7a1146e8140b578191b99b02d41f5c6e41c0b497071b88502d0958c6e0340b3b9311b78302cd1bac6dc4c0b2d6db1b68502c99c2c6d82c0b1f6bf1b58b02c61dcc6d40c0b11a951b48f02c2b0dc6d08c0b03ccf1b38b02bf45cc6cc140af61a11b28102bbcbfc6c81c0ae86871b18102b85bac6c4440ada8c51b09902b4e5d46c0140accbc11af8302b173ac6bc0c0abef3b1ae9b02ae09ec6b82c0ab13e71ad9302aa9a3c6b44c0aa3bd91ac9d02a73e146b0140a960f31ab9702a3da2c6ac1c0a88b131aa8102a07e446a86c0a7b1e31a983029d14bc6a4340a6da591a88b0299bbac6a0440a604d11a78b02965f3469c040a52f1b1a68502930f2c6985c0a458431a5b1028fa9cc6941c0a37ff91a491028c5ab4690640a2aea71a3870289135468c140a1db471a2850285c37c6884c0a1080d1a189028276e4684440a034391a08b027f2dac6801409f634f19f85027bea2c67c6c09e93e919e8f0278ad0c6782c09dc1a119d8302756c146740c09cf0fd19c8d0272285c670bc09c215519b83026ee5ec66c1409b506f19a85026b9c0c6682409a807f199810268673c66434099b3331988702652eb46602c098e6c31979d0261ff0465c1409816df19691025ebd34658140974a1f19589025b8b54654140967b3b1948b025850e465024095ae8319385025529cc64c14094e3e3192830251f7ac6483c09419f519191024ecbe46445c0934f3319091024ba8246406c092858b18f8f02488d5c63ca4091bfdd18e8502456e1c6388c090f80518d8702424b9c634040902ea918c97023f29346300c08f665918b85023c074462c3c08e9f4b18a9d0238f3e46285c08dda17189850235dc2c6242c08d1537188930232cbbc6202408c517118799022fc03461c2c08b8d0118683022cb07c6181c08ac977185870229a2c46140408a06ad184930226925c6102c0894127183830223866460cbc0887f5d182a502207dbc60894087bed318183021d7d346046c086fdbb18081021a742c6006c0863b5d17f9102176f4c5fc2c0857d8317e85021476d45f81c084bf4b17d8f021180dc5f42408401ab17c95020e87b45f01c083438f17b83020b912c5ec64082868f17a850208a5ac5e80c081cc911799b0205be8c5e4040811169178850202c9345e05408054051778501ffd48c5dc1407f97e91768d01fced1c5d83c07edd471759b01fa038c5d41c07e24b31748701f717dc5d0ac07d69cf1738501f43b645cc4407cb2571728301f1602c5c81407bf97d1718901ee7c4c5c43407b4127170a701eb96bc5c03407a89cd16f8101e8b6c45bc34079d20116e8501e5dc1c5b8040791c3f16d8b01e303145b40c07865a716c9701e0326c5b0d4077b27316b9101dd652c5ac4c077001b16a8901da90945a8740764a971698501d7be1c5a47c07595e71688901d4f3ac5a00c074e3871679501d22b5c59c4c07431e31668b01cf6cac5981c07381311658301cca22459424072d1171649901c9dfe45904c0721df31638b01c7167c58c740716dd91628b01c45cfc5880c070be4d1618301c19d345844407010dd1608b01bedd7c5800c06f602515f9501bc26ec57c1406eb3c115e8101b9785c5785406e070715dcb01b6c2145746406d59d115c8701b40e2c5701406cac5715b9101b15b4456c8406c015d15a9d01aeac9c5681406b57171598901ac0f145644406aae991589301a963cc5607406a05111578f01a6c4f455ccc0695cef1569301a420845583c068b51f1559901a18c0c5542c0680e3d15485019ef0445501406767231538d019c4ce454c0c066c0491528d0199b7c4548740661c93151810197216c545740657433150850194853454034064ce8914f810191f15c53c0c0642ba114e9b018f65ec5382c06387fd14d83018cd6fc53404062e54114cb1018a4a2c5307406241e514b850187bdac52c440619e7114a8b01852fb452874060f90d149930182a0445246c06057f11488f0180250c5206c05fb8f714785017dac2451c2405f1ac314691017b258c5180c05e7a7f1459f0178a3b45143405dda8d1448901762c6c5101405d3b811438b0173b5f450c7405c9eb51429d01713fd45080c05bfd9b141a7016ec49c5043405b62b314085016c51545001c05ac50913f870169df3c4fc9c05a2c0513e8101677c444f824059935313dad0165145c4f41c058f83513c930162a5a44f0440585db113b8301603ffc4ec14057c1a313a8f015dd23c4e814057297113981015b76ec4e41405691b91388b015914bc4e02c055f7f5137870156aff44dc04055602b1369101544f144d81c054c9b3135830151f21c4d494054311f13483014f98b44d01c0539bd313387014d3efc4cc04053054f1328d014aef544c8740527161131950148972c4c46c051dd3b1308b01464a544c0740514a3b12f830143fd644bc1c050b76912e950141b4944b82c05023d912d89013f71dc4b40c04f93e712c8d013d300c4b00c04f02c112b8b013ae7444ac3c04e70b112a9b0138a5644a83404de0f7129910136631c4a4b404d518f128970134282c4a02c04cc153127850131e93c49c1c04c319912685012fb2fc4986c04ba5df1258d012d7fe44949404b194912493012b48244901404a8e73123910129217448c1404a02d3122850126f79448864049777d121850124c8dc4844c048ebb512085012296d44800c0485f4111f9701206bfc47cac047d62f11edf011e432c478540474e0511d9d011c25c44742c046c3d911c970119fc144701c0463bb311b850117dd6c46c2c045b36311aa90115c37c468040452c331198b0113a0a446424044a3b511885011184d4460140441ecb11783010f704445c0c0439a8f11683010d677c45824043170111585010b52544540404292691149101093ccc4501c0420d07113af01072c3c44c44041893d1128101051afc4484404103fb111a501030b5c4443404080e3110850100fea44401403fff7710f9d00ff004c43c2403f7f3310e9500fcfd544384403efdc710d9300faee9c434b403e7be910c8300f8f11c4303403dfd4510b8b00f6f41c42c1403d7fb910a8300f503144284403d01ef1098300f3016c4241c03c817d1088700f104244201403c02f91078b00ef14fc41c1c03b86af1069900ed26544184403b0a1d1058b00eb2fd44140403a8e391048500e941c44100c03a13a71038b00e75b4c40c0c03999311028100e566ac408140391d231018900e3806c40414038a4fd1009300e19eb4400440382b6b0ff8100dfc31c3fc6c037b3e50fe8100ddd7343f8140373b1d0fd8300dc04d43f414036c63d0fc8300da28943f0340364eb90fb8300d84dbc3ec2c035d7490fa8100d669343e8140355f850f98900d48b943e424034e68b0f88500d2a8643e03403471110f78500d0decc3dc04033fdaf0f68500cf134c3d8140338ad10f58b00cd4cb43d414033165d0f48700cb741c3d034032a3470f38500c9acb43cc2c032308d0f28300c7e0043c814031bee90f18b00c619e43c4340314e370f08100c4562c3c00c030ddd70ef8500c2a0643bc5c0306fc10ee9100c0e2043b81c030019d0eda100bf21bc3b40c02f92150ec8300bd6cdc3b07402f23570eb8100bbb4343ac0c02eb6d30ea8100b9fe343a82c02e48510e98f00b846443a44402dda410e88900b694f43a07c02d6f530e78300b4e38c39c0402d02ff0e68f00b3335c3988402c96950e58300b1850c3944402c2bdd0e48500afda2c3901c02bbf9b0e38b00ae2c3c38c0c02b55950e29b00ac88a43884402aee270e18500aaef643840402a872f0e09500a94b0c3802c02a1fa90df9b00a7acac37c74029b6b50de8100a6064c378340294f530dd8300a4712437464028e9b30dc8500a2d73c3700402883470db9500a1440c36c3c0281f6b0da87009fae4436804027b9690d98b009e1a343648c02755210d889009c904c36014026f2bb0d78b009afe9435c2c0268de90d685009974b43586c0262c810d5a70097e93435454025c9c90d4870096616435004025680b0d3830094df7434c2c02506130d29b009357943480c024a5010d1850091d3ec34424024456d0d0930090539c34004023e6010cf89008ed68c33c54023854f0ce8d008d553433844023257f0cd81008bda5c33404022c6430cc91008a61fc330140226b650cb910088f22c32c740220db90ca91008780243282c021b0c30c9950086085432424021545b0c8850084992c32024020f7a90c78500832ccc31c1c0209e4f0c68b0081c5bc3186402044430c58f00805c6c3142c01fea430c495007ef46c3101401f90210c385007d915c30c5401f37230c285007c288c3081401ede950c18f007acdac3040401e882b0c095007977043000c01e32710bf95007813cc2fc4401dd8ab0be870076b74c2f83401d83250bd83007563342f45401d2e6d0bc8b00740f0c2f05401cd8b70bb910072bbb42ec5c01c83b30ba8500716b542e82c01c31890b98b00701e7c2e42401bdd950b89b006ed01c2e0dc01b8b5b0b781006d895c2dc3401b38630b68d006c41e42d82c01ae79f0b58d006af2bc2d4ec01a95150b4a90069b12c2d00c01a43370b383006868542cc04019f1f30b28d00672a342c81c019a14d0b1810065e8442c41401953130b0850064b01c2c02c01904230af950063706c2bc04018b5d90aec1006239542b844018685f0ad85006103342b45401819870ac85005fcb042b05c017cb990ab8d005e97e42ac140177f970aaa1005d62d42a824017324b0a985005c30442a474016e7d30a883005b09fc2a00c0169d410a7a10059e1bc29c44016529b0a6950058b9c42999401609d50a5830057940c29434015c1c70a4850056719429044015779f0a38500554bcc28c2c0152f5d0a28300542c8c28804014e7f30a197005310bc284ac014a0ad0a08f0051f10c2801c014596d09f8b0050d63427c24014132b09e95004fbe5c27834013cc4f09d81004ea5742740c013874b09c83004d91c42702401342e709b87004c871c26c0c012ff3d09a89004b775c26814012ba3b09991004a605c26474012779309885004951642601401232e1097870048488c25c64011f24909687004745242581c011b163095a30046444c25444011706b0948500453dac250540112fff0938900443aac24c1c010ef350928b004340bc2481c010b06b091910042445c2442c01071cb090850041488c2401401032f108f8500404ccc23c7c00ff2f908e89003f50442384c00fb50708d8f003e58042341c00f783b08c83003d6a74230dc00f3ca108b97003c7ab422c0c00f004f08a83003b83242286400ec3f3089a9003a99342240400e87d5088890039a69c2201400e4ca10878b0038bc6421c1400e12ab086830037d71c2180400dd8cd085910036f1242141400d9f550848700360c142101c00d66d3083950035284c20c5c00d2f350828b00344d7c2084c00cf74f0819300336c8c2042400cbf830808d00328f7c2001400c898907f810031b89c1fc4400c530907e850030de5c1f82400c1d6507d9900300c441f47400be8b507c81002f37a41f00c00bb39907b8b002e696c1ec3c00b803907a99002d99a41e81400b4ad50799d002cc5e41e41400b17db0788d002bfcac1e02c00ae4c707785002b315c1dc0400ab3d707683002a694c1d80c00a813f075830029a28c1d40400a50590749d0028e0941d02c00a1fdd0738b00281dd41cc14009ef5f0728b00275cbc1c84c009becd0718d00269a8c1c41c0098e9d070990025daa41c0bc0095f4b06f81002521c41bc4c009312b06e83002469641b824009034306d8b0023b4541b49c008d67f06c850023002c1b014008aa3f06b9900224edc1ac540087d3f06a8500219b9c1a81c0085097069970020e9941a44400824bd0688900203aac1a034007f97f0678b001f927419c44007cf8106691001ee9741984c007a4dd06595001e40fc1944c0077c03064af001d9e3c1907400752a506387001cfa6c18c0c0072af906297001c5c5c18804007024d06185001bb91418444006da6b0608d001b16f41800c006b2c305f9b001a7cf417c140068d3105e830019e4cc17834006666505d8100194f541741c00640df05c870018b8941702c0061a4505b8b00181e2c16c34005f63305a9300178f341680c005d1bd0598b0016fdbc16444005adff0589d00166ab41603c00589c9057850015de4c15c14005660f056850015536c1585400543bb055a10014cbcc1548c00521bd0548d0014429c1504400500090538b0013bfbc14c1c004df9f0528b00134044148a4004bfc5051830012bc141444c0049fcd05089001240241402c0047f9904f830011bd8c13c0c0045f9104e8900113f741383c00440ad04d850010c67c1344400421f904c8900104f4413014004050d04b9d000fd76c12c0c003e6dd04a81000f610412824003c9eb0498b000eef4c12414003ae190488b000e809c1200400391970478d000e0bac11c1400375d90468d000da06c118240035ab50458b000d3684114140033ff504489000cca841109400325df0438b000c63ac10c140030bf904289000bfd341089c002f2450418f000b97641040c002d98504089000b36441001c002c11703f8b000ad6d40fc0c002a99703e89000a78240f80c002924b03d85000a19440f4140027abd03c910009bc840f01c00263b103b8b0009602c0ec140024d7503a8500090b840e8240023821039850008b3240e42400222550388300085edc0e00c0020dbb0378500080d5c0dc14001f9010368d0007bbfc0d804001e5150358100076c7c0d414001d1c503485000720dc0d02c001be7b033850006d3dc0cc24001ab8103283000688b40c83400199190318700063ee40c4340018749030830005f95c0c034001757302f810005b49c0bc1400164f502e8d0005735c0b86c001546f02d8b000530b40b42c00143cb02c830004f0840b004001348102b850004b3640ac2c001250902a81000475940a85c001165f0298100043c640a41400107a50288b0004025c0a034000f941027910003ca0409c0c000eb81026950003934c09814000de7702591000361540946c000d1e30248500032e6409014000c56f023850002fe3408c14000b9a70229f0002ce940880c000add10218900029efc08414000a2a9020850002749c0804400097d901f85000249f407c2c0008d7901e95000220840780c000834d01d8b0001fab40741c00079f701c8b0001d57c07034000707901b830001b16c06c4400067cd01a8100018df40682c0005f270198500016c7c0648c00057230188500014e3c060140004fa9017850001303c05c4c000481d0168d000113240582c000416b015830000f814054140003afd0148d0000dfdc0503400034bb0138d0000c71c04c540002f11012870000b0e40480c00029830118900009b2c04404000247d0108300008884040140001fe100f830000765403c0c0001b5500e89000065440380c000177700d810000563c0341c00013bb00c810000487403014000107300b9100003b6c02c040000d8500a850000302c0281c0000ab5009830000261402424000085f0088900001d5c020040000653007810000164c01c1c00004a90068300000fc401804000033b0058b00000a5401414000021d004810000068c010040000137003810000038c00c1400000970028300000184008140000035001850000005c0040c00000070008000000008000040000000
private def totalData : ℕ := 0xae8807e93790197676060364487ff4d3df0a7995bfd25161596f518e681414c555009cb5366fed4a321ed27600049cdfd51beb5845d60a515123d42e878508153341d642506070b40316a5000c0c3ff9b78fcde373e9b4f8f9b6373dedae0f5b99f3c7a8d4ed93733b1db98eb13af3a5ae78e924f33a40784e8de653953464e52a3d3941dace2d9f238826c4e0f4af38093f0df114137b3028de64bb3776cccdd966b375cfecdd51af36e52e4d92f6535ee838d6abaa3599f70d6028434aefccd257de348540cd1d251346c348d16e633400110cf9ce03329228c9f3ce3212fb8c80ab931c9e08c685c83191418c5a30f3160becc542703138690c440e630e8030c31fbe3087ef0c1dfa73040104c0a07a2ff8710bee3d02f79aa0bd48a42f328d0bc8b852f0b470bbaf272ebcc00b9f83b2e4f220b8fe6a2e30098b789742dbbaecb691eb2d95074b59a772d47be0b4e15a2d30978b4287d2cf3168b3adbe2cbd798b2d7502c8f888b1c4012c5a220b14a012c2c820afa0ea2be099cae90c82b9ca60ae365c2b7e7e4ad81842b49b60acea8a2b1c9c8ac54682ab3ba4aab11d2a70b8ca9a5132a5a6f4a899d32a1f0f8a7546229a8da0a668892992c7ca610642966b74a4756429160c0a41de72900340a36ed428a1724a268b82892eb8a22eda2851b88a12a042810c14a0097527e59109f5cc027b33b89e3d8127883449d920b275d6189d3c5a2739a609cc9fa27160289c1f322700ad49bc9ea26e44f09b74f626d62309ae71a26b2ae89a5995267321c993f7b2648cd898cef42625a58985e4325f48e8979a7925dfa3497628625bcb3c969f1f25a0ca495dc53255b3d894fdb4253197894734725011cc92f12224ae8ac924c2d248c320921542247e7b091de8b2463188913a4f2440f2890cd2c2425abc906009240a6748ff34b23e85e88f863623cd31c8e91f1236e6308d8399235a2c48cfcdf231d9c08c40c92302bfc8bbab822e80048b6a6222cd32c8ae4af22a52a88a5f66228a7fc89a5142262a8089702322556388905b9221319888179b21de648875f3321cab1086c19c21a9d148672d421962988587ab215b5fc851f71213acc084d0e9212730c8468a62113ab8841a9f21002c083652820d2ce883314e20c5db882b0212098a6c822ee920853fc81fb4d2071f4881ae2420651d0817ad72051e74812dc8204504c80fa6420382c080adb6202503880475a1ff83ac7fc74a1fdeb147f15051fbee887ec8b41fabd607e95e41f98cf47e49eb1f8c1f07dfdca1f72c087d98831f5fc307d1a551f404707ce7da1f2d5e87c9c661f20ce07c6a111f1436c7c1e841f015f07bec3a1ef4cc47ba1181ee20287b56121ec8ff07af20b1eb64747ac0261ea38947a752f1e77edc79ae221e6556c797c931e52bf479323f1e465e07900941e39fcc786c181e14d9c783aec1e0887478096c1dfc2d077d80a1defd90778e2b1dbeb3876e23d1db26387680241d99f0c7636d31d879b475ed791d754c075bca01d50b28752a731d4483874f9e91d3868474b0f81d202347468561d140fc741fb71d01dd873a6961ce39ec7376511cd78c473460a1ccb7287315801cb95a072cd571cad5307285331c9b4187255041c8f3f87224f51c7d36871ad4c1c5f4087165221c4757071055f1c3b6d070be081c2391c705ed61c11bdc702f301bf9f506fa0891be235c6f598c1bd07446efae61bb2e686e9c521b9571c6e3e3a1b89afc6e0f401b7dea46de0181b722ac6d99ae1b608cc6d6ab51b54ce06d3bd31b491d06cc6fe1b2be106c98201b08e306c0c301afd44c6bddc61aebd486b97ec1ae022c6b69631acec386b0c861ab78ec6aafbf1a8f1c46a255c1a7dcfc69b2281a66c2469841a1a5b40069563a1a445ac68fa7f1a38ecc68ccae1a2d6d0689ec31a21fd06871101a1694c682c9b1a056e067fef619fa09c67d11c19e8ec46748b019bb77066d71e19aa7ac669348199f2e06666201993e446638e11988978660bbe197d4f865deb419720d065b1b31966d206557b219504b4652ac1194519c64e76d192383864779f19184f4644af119078e46407e018fc65c63db5818f148863aed918e62286355e118cfe7c63295018c4c3862fcc118b9a6c62ba2d18a37e0624b9d188d5d4620961187ccf461dd241871ccc61b1351866d18618547185bd0861593e182fe0860a9a21824ed4607df51819ff0605220180f13c60266b17f3d605fa3c117e37f85f784317d89b45f4cb417cdc345f214717b2a945eb51417a7da05e89d3178cd085e1da1178206c5df29417774005db1ed17671b85d86ec175c4f45d4676174c3a05d1b7c173c1d45cdb3e17316805cb01a17214e85c6fd01716a4c5c45491706ab85c057a16fc03c5bdaa116ec0945b9aca16e162c5b706216d186c5b30cf16c6e285b064716bc49c5adc0016ac69c5a9c8a16a1dac5a7245169750c5a3309168235c59f3d31677b84599fa61652f34592202164342c58f8251638ce058a49e1623f0c587aea161987058513c1609db457fdfc15fa4d457d45415efdf457aab815e5804576c9615d5f6457433215c66d056f06415b6eac56c70015ac928569d9115a240456746a1597f24564b3915888c0560d9c15791bc55cfe3156ed5055a6cb1564944557db5155a5b4555503154b0205517951540d2854eee415369c054c60b152c6bc5488f6151d2a454607615130945437c01508dfc540f0514feaec53e67514f487053bddc14ea68853957014e0544536d1d14d63405344b014cc28853083c14bd0cc52dfeb14adecc52a3ba14a3e78527b761499db8523f5b148ad78521769147bdb451b3791462e285177981458e18514fb3144ef585127ff1445050510012143b0f450d858143122050b0a8142734850753d141368c5039eb14098f850126d13ffab84feb1313f5d604fafc813e707c4f749c13d83f04f39bd13c98b04efeef13b5f3c4e9cda13a25fc4e75f213989d84e4efe138edb84e27e513851844e0102137b6244dd9f31371a644db31b136315c4d790213596884d2b9c13461084d04f4133c6184cde201332b284cb7b9132446c4c6ab413110d44c30ec12fdcf84bd10612ef7f44baad112e5ec44b849b12dc5f04b5e5b12d2d044b382c12c94384b121e12bafa04ad8e312b17584ab2cb12a7f504a8cda129e7444a66b7128b7d04a1aff127d4f449cf7a126f28849a9c51265b74498403125c4dc495e6c1252e504938ca12497b8491332124018c48ed9e1236bc848c825122d58c48a2af1224010487d5f121aaa84857f5121152848329d1208020480d5511feb1c47e83011ec1cc479df511e2d544778bc11d99544753c511d047c472e9c11c709046f73211b498c46bfed11a6c204688ac119d8f04663d41194614463f321186a44460824117d77445e3a4117459045accd1166a2c458836115d79c455169114fc5c452cba1146a5845088c113d97044e437113486c44c007112b7d8449bc811226d04477a011196084453641110548441d421102ce843f91610f9ce043d50f10f0cc4438d5610dedc04345bd10ccf5843220510c400c42fe2010bb0d842da7710b227c42b6d210a4c4042814f109be34424be8108e89042285e1085a684204e1107cc6841e15e1073eac41be14106b18c419ab8105dd604165ba1055064414271104c348411f48104370c40fc22103aa2c40c782102d7c840a4591024b4840814f1017964404cdd100ed604029f110061ec4007070ffd6943fe4220ff4af03fc1570fec0183f8d3d0fdaa7c3f594b0fd1fd83f36a80fc95483f140a0fbc5d03ee0410faf7203eac7e0fa6d303e8a2b0f9e3d83e67c10f95a743e45880f8d1483e232f0f8481c3e00e10f77afc3dcdb60f6f2483d9a6d0f625083d78480f59d0c3d45430f4d0fc3d23480f449843d013e0f3c18c3cdf680f339983cbd760f2b2403c9bb20f22ad43c79b90f1a3683c580c0f11c683c36510f096183c14ad0f00fc03bf31b0ef89243bc0b80eebff43b9f410ee3a603b6d1d0ed716c3b4baa0ecec483b2a740ec67203b092f0ebe1f83ae7ea0eb1a2c3ab6080ea959c3a94d10ea11543a73c90e98c743a528c0e908103a31960e884083a10760e8003039ce980e6f8b039adbc0e67540398ce80e5f1fc396c140e4ec14392aa60e469383909f70e3e6b038e9610e3644038b8900e2a1443898110e21f483877920e19d983857310e0db2838269c0e059b038063a0dfd82037d5ca0ded63c37a5630de558037854f0ddd4f83765210dd54403744f80dcd3a03724e10dc53743704da0dbd36c36e5000db543036c5180dad4e836a55b0da559436856d0d9d6303665b30d957583645e80d8d8543626320d8597c3606840d7dad035e6e30d75c5035c7410d6ddcc35a7990d65f6835881a0d5e17c35689a0d563943549290d4e5d03529c30d46820350a6e0d3eb1434eb2a0d36e0c34bc3e0d2b27c348d810d1f768346e4b0d17b20344f3f0d0fef03430350d082d43411310d0073033f2450cf8b1833d34e0cf0f3c33b44b0ce934c33955d0ce17c83376890cd9ce83357da0cd21d83339090cca6bc331a4b0cc2bac32fbb10cbb1b032dd080cb36d032be600cabc74329fe60ca428032815c0c9c86c3262fa0c94ecc32447e0c8d5243226180c85b903207b30c7e22431e9690c7690c31cb270c6f01031ace20c6774c318ec00c5fec831709a0c5864831527f0c50de031346d0c495dc31167e0c3e19030e9600c369e030cb810c2f24c30ada50c27ae8308fcb0c203743071f10c18c783054480c115a430368a0c0637c3009f50bfecc02fec6a0bf76242fced40bf002c2fb1460be89f42f93bf0be13e82f764c0bd9e542f58f90bd28b82f3b770bcb3602f1e2a0bc3e042f00ec0bbc9002ee3a70bb54202ec6700badfa02ea9500ba6b182e8c220b9f6742e6f110b982302e52160b90e442e35200b860b82e09b30b7ed242deccd0b7796c2dc1850b6cc682da4ba0b659402d87fe0b5e6bc2d6b470b573e42d4ea70b501642d32180b48f082d156e0b41c982cf8de0b3aa602cdc480b338242cbfda0b2c67c2ca3680b254a42c86fc0b1e2d82c6a8b0b171742c4e380b100582c23c60b056a42bf9890afadf02bdd640af3d582bc1530aeccec2ba5420ae5d1c2b7b400adb54c2b5f580ad45982b43870acd62c2b27930ac66b02b0bd40abf74c2af0040ab88882ad43e0ab19442ab87e0aaaaac2a9cd80aa3c382a813e0a9cdec2a65c00a960142a4a440a8f1fc2a2ebe0a883ec2a13540a8169429f7ef0a7a8e429dc880a73b6829c1360a6ce9429a5e80a6611c298ab10a5f42c296f6a0a5873c29543c0a51a802939180a4ae28291e0c0a441b828f55d0a39f6028da530a3334828bf550a2c78428a4820a25c502889ae0a1f0fc286ee40a1860c28541b0a11b102839650a0b04c281eb80a045382803ff09fdaa427e96109f706027cecb09ed10027a70509e66f8278c8a09dfd3c27721a09d939c2757bf09d2a44273d5e09cc0bc2715e309c231026fba709bb9f426d45109b1cd826ba2a09ab444269ffa09a4bac2685ee099e3c0266bea0997bb82651d1099136c2637e8098aba8261dff0984444260414097dcd825ea4809775a425d0940970ed425b6cb096a7c8259d1a096411c25837a095da982569cd095740c25503b0950dbc25368f094a73c251d16094413c25038e093db8424ea2009375c024d0c1093103824b767092ab18249e1209245a82484cb091e0c4246b900917bb824525a091171c243931090b2802420050904db82406df08fe97823eddc08f857023d4d408f217c23bbe608ebdbc23a2fb08e5a28238a1108df68423713608d933c23587508d303c233fb608c6ae0230e6708c087022f5c508ba5d822dd2b08b43b422c4a508ae19422ac1f08a7f8022939f08a1dac227b2f089bbf02262c40895a6c224a70088f90022321e08897e82219dc08836e8220197087d5ec21e969087752821d131087147421b915086b44821a10c08654042188f4085f3d42170ef08593c02158ed08533d02140fa084d42c21291d08474ec21114f084158820f97e083b64020e1b1083575c20c9f2082f88c20b25408299f8209aa70823b4c208302081dcd8206b7a0817eb42053df0812074203c62080c2782024e408064a0200d7408007041ff61107fa9b01fdebf07f4c941fc78007eef9c1fb05207e92b01f990f07e35fc1f81e907dd9301f6abf07d4eac1f482e07cf2841f312307c96641f1a1207c3a741f032507bdecc1eec4307b83281ed56407b27f41ebe9d07acce81ea7df07a71ec1e911907a16f01e7a62079bc081e63b307961881e4d1007906f81e366c078ac7c1e1fd107852241e0948077f8241df2c50779e301ddc5607744641dc5ed076eaf81daf8707691841d994307638641d82fb075df841d6cc2075869c1d56870752dd81d4062074d53c1d2a480747d0c1d143307424b01cfe26073cc841ce82107374a41cd2340731cfc1cbc49072c58c1ca66c0726dec1c909b07216e01c7ad6071bfd81c651407168e01c4f5807112201c39b0070bb4c1c240007064d01c0e670700e6c1bf8ce06fb8301be34706f620c1bcdc106ee11c1bad9506e8b8c1b982906e35fc1b82d506de0e01b6d9406d8bbc1b584e06d36a81b430c06ce1c81b2ddb06c8d301b18b706c38b81b039d06be4481aee8a06b90081ad97f06b3c001ac48806ae8241aaf9406a94941a9ab406a40f81a85cc069ed941a70fb06970d01a51d10691dc81a3d0c068cacc1a285a06878101a13b1068258c19ff18067d33419ea84067810419d5fb0672ef419c17e066dd1819ad0d0668b5c1998a306639e419844d065e88c196ff90659748195baf065462819476d064f540193337064a46c191f0806453d4190ae4064035018f6ca063b2f818e2bb06362d818ceb306312c418bab1062c2dc18a6bd06273201892d3062239818750a061ac741861330615d30184d6a0610e241839ac060bf441825f7060708818124c06021e817feaa05fd36c17eb1005f852417d78405f370417c40005ee90417b08405e9b24179d1005e4d641789a405dffc417764005db2441762e405d64e4174f9005d17a4173c4405cca8417290005c7d841715c405c30a417029005be3e416ef6405b974416dc4005b4ac416c92405afe6416b61005ab22416a30405a660416900005a1a04167d04059ce24166a10059826416572405936c4164440058eb441631640589fe4161e9005854a4160bc4058098415f900057be8415e64405773a415d39005728e415c0e4056de4415ae4005693c4159ba40564964158910055ff24157684055b5041564000556b041551840552124153f10054d764152ca40548dc4151a4005444441507e4053fae414f590053b1a414e344053688414d1000531f8414bec4052d6a414ac900528de4149a640524544148840051fcc4147624051b4641464100516c241452040512404144000050dc04142e040507040141319050289014013104fe10013ef5104f999013dd7904f524013cba904f0b1013b9e104ec40013a82104e7d1013966904e36401384b904def9013731104da90013617104d6290134fd904d1c40133e4904cd610132cc104c9000131b4104c4a101309c904c044012f85904bbe9012e6f104b790012d59104b339012c43904aee4012b2e904aa91012a1a104a640012906104a1f10127f29049da40126df90499590125cd10495100124bb10490c90123a99048c84012298904884101218810484000120781047fc1011f689047b84011e599047749011d4b1047310011c3d1046ed9011b2f9046aa4011a229046671011916104624001180a1045e110116fe90459e40115f390455b90114e910451900113df1044d690112d590449440111cc90445210110c41044100010fbc1043ce1010eb490438c4010dad90434a9010ca71043090010ba11042c79010a9b90428640109969042451010892104204001078e1041c3101068a9041824010587904141901048510410100103831040c0901028190406024101004040200410000003fe0040ff00403fa0240fe01003f60640fd02403f20c40fc04003ee1440fb06403ea1e40fa09003e62a40f90c403e23840f810003de4840f714403da5a40f619003d66e40f51e403d28440f424003ce9c40f32a403cab640f231003c6d240f138403c2f040f040003bf1040ef48403bb3240ee51003b75640ed5a403b37c40ec64003afa440eb6e403abce40ea79003a7fa40e984403a42840e890003a05840e79c4039c8a40e6a900398be40e5b640394f440e4c4003912c40e3d24038d6640e2e100389a240e1f040385e040e100003822040e0104037e6240df210037aa640de3240376ec40dd44003733440dc564036f7e40db690036bca40da7c403681840d990003646840d8a440360ba40d7b90035d0e40d6ce403596440d5e400355bc40d4fa403521640d4110034e7240d3284034ad040d240003473040d158403439240d0710033ff640cf8a4033c5c40cea400338c440cdbe403352e40ccd9003319a40cbf44032e0840cb100032a7840ca2c40326ea40c949003235e40c8664031fd440c7840031c4c40c6a240318c640c5c1003154240c4e040311c040c4000030e4040c3204030ac240c241003074640c16240303cc40c084003005440bfa6402fcde40bec9002f96a40bdec402f5f840bd10002f28840bc34402ef1a40bb59002ebae40ba7e402e84440b9a4002e4dc40b8ca402e17640b7f1002de1240b718402dab040b640002d75040b568402d3f240b491002d09640b3ba402cd3c40b2e4002c9e440b20e402c68e40b139002c33a40b064402bfe840af90002bc9840aebc402b94a40ade9002b5fe40ad16402b2b440ac44002af6c40ab72402ac2640aaa1002a8e240a9d0402a5a040a900002a26040a8304029f2240a7610029be640a69240298ac40a5c4002957440a4f6402923e40a4290028f0a40a35c4028bd840a29000288a840a1c4402857a40a0f9002824e40a02e4027f24409f640027bfc409e9a40278d6409dd100275b2409d084027290409c400026f70409b784026c52409ab100269364099ea402661c409924002630440985e4025fee4097990025cda4096d440259c840961000256b840954c40253aa409489002509e4093c64024d944093040024a8c409242402478640918100244824090c040241804090000023e80408f404023b82408e810023886408dc2402358c408d040023294408c464022f9e408b890022caa408acc40229b8408a1000226c840895440223da40889900220ee4087de4021e044087240021b1c40866a40218364085b100215524084f840212704084400020f904083884020cb24082d100209d640821a40206fc40816400204244080ae402014e407ff9001fe7a407f44401fba8407e90001f8d8407ddc401f60a407d29001f33e407c76401f074407bc4001edac407b12401eae6407a61001e8224079b0401e560407900001e2a0407850401dfe24077a1001dd264076f2401da6c407644001d7b4407596401d4fe4074e9001d24a40743c401cf98407390001cce84072e4401ca3a407239001c78e40718e401c4e44070e4001c23c40703a401bf96406f91001bcf2406ee8401ba50406e40001b7b0406d98401b512406cf1001b276406c4a401afdc406ba4001ad44406afe401aaae406a59001a81a4069b4401a588406910001a2f840686c401a06a4067c90019dde4067264019b5440668400198cc4065e2401964640654100193c24064a040191404064000018ec04063604018c424062c100189c6406222401874c40618400184d44060e6401825e4060490017fea405fac4017d78405f100017b08405e74401789a405dd9001762e405d3e40173c4405ca4001715c405c0a4016ef6405b710016c92405ad84016a30405a4000167d04059a84016572405911001631640587a40160bc4057e40015e6440574e4015c0e4056b900159ba405624401576840559000155184054fc40152ca405469001507e4053d64014e344053440014bec4052b240149a64052210014762405190401452040510000142e040507040140a2404fe10013e66404f524013c2c404ec400139f4404e3640137be404da9001358a404d1c4013358404c900013128404c044012efa404b790012cce404aee4012aa4404a64001287c4049da401265640495100124324048c840122104048400011ff04047b84011dd24047310011bb64046aa401199c404624001178440459e401156e404519001135a40449440111484044100010f3840438c4010d2a4043090010b1e4042864010914404204001070c404182401050640410100103024040804010100404000000ff00403f80400fd02403f01000fb06403e82400f90c403e04000f714403d86400f51e403d09000f32a403c8c400f138403c10000ef48403b94400ed5a403b19000eb6e403a9e400e984403a24000e79c4039aa400e5b6403931000e3d24038b8400e1f0403840000e0104037c8400de32403751000dc564036da400da7c403664000d8a44035ee400d6ce403579000d4fa403504400d328403490000d15840341c400cf8a4033a9000cdbe403336400cbf44032c4000ca2c403252400c8664031e1000c6a2403170400c4e0403100000c320403090400c162403021000bfa6402fb2400bdec402f44000bc34402ed6400ba7e402e69000b8ca402dfc400b718402d90000b568402d24400b3ba402cb9000b20e402c4e400b064402be4000aebc402b7a400ad16402b11000ab72402aa8400a9d0402a40000a8304029d8400a692402971000a4f640290a400a35c4028a4000a1c440283e400a02e4027d90009e9a4027744009d084027100009b784026ac40099ea402649000985e4025e640096d4402584000954c40252240093c64024c1000924240246040090c04024000008f404023a04008dc24023410008c464022e24008acc402284000895440222640087de4021c9000866a40216c40084f840211000083884020b4400821a40205900080ae401ffe4007f44401fa40007ddc401f4a4007c76401ef10007b12401e9840079b0401e400007850401de840076f2401d910007596401d3a400743c401ce400072e4401c8e400718e401c39000703a401be44006ee8401b900006d98401b3c4006c4a401ae90006afe401a9640069b4401a44000686c4019f240067264019a100065e240195040064a040190000063604018b0400622240186100060e64018124005fac4017c40005e744017764005d3e4017290005c0a4016dc4005ad840169000059a8401644400587a4015f9000574e4015ae400562440156400054fc40151a40053d64014d100052b2401488400519040144000050704013f84004f524013b10004e3640136a4004d1c4013240004c044012de4004aee40129900049da40125440048c840121000047b84011cc40046aa401189000459e4011464004494401104000438c4010c24004286401081000418240104040040804010000003f80400fc04003e82400f810003d86400f424003c8c400f040003b94400ec64003a9e400e8900039aa400e4c40038b8400e1000037c8400dd440036da400d9900035ee400d5e4003504400d24000341c400cea4003336400cb10003252400c784003170400c400003090400c084002fb2400bd10002ed6400b9a4002dfc400b640002d24400b2e4002c4e400af90002b7a400ac44002aa8400a9000029d8400a5c400290a400a29000283e4009f640027744009c400026ac40099240025e64009610002522400930400246040090000023a04008d040022e24008a10002226400872400216c40084400020b44008164001ffe4007e90001f4a4007bc4001e984007900001de84007644001d3a4007390001c8e40070e4001be44006e40001b3c4006ba4001a9640069100019f2400668400195040064000018b040061840018124005f100017764005ca40016dc4005a4000164440057e40015ae400559000151a400534400148840051000013f84004ec400136a4004c900012de4004a6400125440048400011cc400462400114640044100010c240042040010404004000000fc04003e04000f424003c10000ec64003a24000e4c4003840000dd44003664000d5e4003490000cea40032c4000c784003100000c084002f44000b9a4002d90000b2e4002be4000ac44002a40000a5c40028a40009f64002710000992400258400093040024000008d0400228400087240021100008164001fa40007bc4001e400007644001ce400070e4001b900006ba4001a44000668400190000061840017c40005ca400169000057e400156400053440014400004ec40013240004a64001210000462400110400042040010000003e04000f040003a24000e100003664000d2400032c4000c400002f44000b640002be4000a9000028a40009c4000258400090000022840008440001fa40007900001ce40006e40001a4400064000017c40005a40001564000510000132400048400011040004000000f040003840000d240003100000b640002a400009c400024000008440001e400006e400019000005a4000144000048400010000003840000c400002a400009000001e4000064000014400004000000c4000024000006400001000000240000040000004000000
private def arg (i : ℕ) := unpack rankData 50 i % 1073741824 + 1
private def val (i : ℕ) := unpack totalData 26 i
private def edge (j : ℕ) := min 715530000 (60030000 + j*6000000)
private def boundary := unpack 0x2ba9dfaae48252b327eaab4bea6a73886a85025a9b47d5a55443e8f5aefa2592c2836d8b9f5dde67781179c62d4e6b95b7996835e5faa9c966d5ba53c135937366a47d82690792863bf00a8d7f22e30091b8a857f62423e6878c66a183f18849302a0c5b27819a3ea0078347ea19c9f4951a7ba9741e8b5ec78b1de5dcd79675ba1a9d0f99c72c2835c51c476fcb745b9408f6cd4d59ad66ae69de54da18e0366e8ad195b64663f2f9989e17760fdbdd7e0d985e0930d723bfc5b14e056669ee5820c155a9c04552d8354ed070523ad594305de4f48911373e6f4c56da52b788549656f51fb3fe4674ad113f1a74384c010833bb40955f4fc783c3da6f98f0c0353ab9440e50af037cc220d9584534e02e8cdaac131f53c8c200362f0b198b65a9b2c2279caabadc293ab849f1ce126541c09386ef236fbac87f7f0208c7e07c6f081dab45870ece71acbf746574bf17ef2585a07e315153984ea6e1123eaa44353970f6c138381329 26
private def pos := unpack 0x2ba95d2ae9574aba55d2ae9574aba15d0ae85742ba15d0ae85742ba15ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab995caae55722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c6ae35712b895c4ae25712b855beadf56f2b795b6adb56d2b615b0ad756a2b4159aacb5642b0957aab55582aa1548a99547aa194eea6b52fa94147aa2b50c28093d69c74d1a5ed2aa92b47fa32d12c85d40f9f74f2a749 13

private def fitWith (seg : ℕ → ℕ → ℕ → ℕ) (j : ℕ) :=
  let e := edge j
  let window := seg (e/6) 1000000
  let t := pos j
  let b := pos (j+1)
  decide (t ≤ b ∧ boundary (j+1) = boundary j + window (edge (j+1)-e)) &&
    (List.range (b-t)).all fun u =>
      let i := t+u
      let x := arg i
      decide (e ≤ x ∧ x ≤ edge (j+1) ∧ val i = boundary j + window (x-e))

private def Result (j : ℕ) := mass (edge j) + 3674921 = mass 60030000 + boundary j ∧
    ∀ i, 1865 ≤ i → i < pos j → 60030000 ≤ arg i ∧
      mass (arg i) + 3674921 = mass 60030000 + val i

private theorem start : Result 0 := by
  refine ⟨?_, ?_⟩
  · have b : boundary 0 = 3674921 := by decide +kernel
    have e : edge 0 = 60030000 := by decide +kernel
    rw [b,e]
  · intro i l h
    have z : pos 0 = 1865 := by decide +kernel
    omega

private lemma advance {j : ℕ} (h : Result j) (hj : j < 110)
    (ok : fitWith (segment ds) j = true) : Result (j+1) := by
  have he : edge j = 6*(edge j/6) := by unfold edge; omega
  have ha : 60030000 ≤ edge j := by unfold edge; omega
  have hb : edge (j+1) ≤ 715530000 := by unfold edge; omega
  have inc : edge (j+1)-edge j ≤ 6000000 := by unfold edge; omega
  have rhs : edge j ≤ edge (j+1) := by unfold edge; omega
  have slice (x : ℕ) (l : edge j ≤ x) (u : x ≤ edge (j+1)) :
      mass x + 3674921 = mass 60030000 + (boundary j + segment ds (edge j/6) 1000000 (x-edge j)) := by
    have ht := segment_spec (a:=edge j/6) (n:=x-edge j) (S:=1000000)
      correct_ds (by omega) (by omega) (by decide) (by omega)
    rw [←he,Nat.add_sub_of_le l] at ht
    rw [ht,Nat.add_right_comm (mass (edge j)),h.1,Nat.add_assoc]
  simp only [fitWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hl,hs⟩,hv⟩ := ok
  constructor
  · have f := slice _ rhs le_rfl
    rw [hs]; exact f
  intro i hlow hi
  by_cases li : i < pos j
  · exact h.2 i hlow li
  have h1 := hv (i-pos j) (List.mem_range.mpr (by clear * - hi li; omega))
  rw [Nat.add_sub_of_le (le_of_not_gt li)] at h1
  obtain ⟨lx,ux,heq⟩ := h1
  refine ⟨ha.trans lx, ?_⟩
  rw [heq]; exact slice (arg i) lx ux

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem checked : Result 110 := by
  have h := start
  have h : Result 1 := advance h (by decide) (by decide +kernel)
  have h : Result 2 := advance h (by decide) (by decide +kernel)
  have h : Result 3 := advance h (by decide) (by decide +kernel)
  have h : Result 4 := advance h (by decide) (by decide +kernel)
  have h : Result 5 := advance h (by decide) (by decide +kernel)
  have h : Result 6 := advance h (by decide) (by decide +kernel)
  have h : Result 7 := advance h (by decide) (by decide +kernel)
  have h : Result 8 := advance h (by decide) (by decide +kernel)
  have h : Result 9 := advance h (by decide) (by decide +kernel)
  have h : Result 10 := advance h (by decide) (by decide +kernel)
  have h : Result 11 := advance h (by decide) (by decide +kernel)
  have h : Result 12 := advance h (by decide) (by decide +kernel)
  have h : Result 13 := advance h (by decide) (by decide +kernel)
  have h : Result 14 := advance h (by decide) (by decide +kernel)
  have h : Result 15 := advance h (by decide) (by decide +kernel)
  have h : Result 16 := advance h (by decide) (by decide +kernel)
  have h : Result 17 := advance h (by decide) (by decide +kernel)
  have h : Result 18 := advance h (by decide) (by decide +kernel)
  have h : Result 19 := advance h (by decide) (by decide +kernel)
  have h : Result 20 := advance h (by decide) (by decide +kernel)
  have h : Result 21 := advance h (by decide) (by decide +kernel)
  have h : Result 22 := advance h (by decide) (by decide +kernel)
  have h : Result 23 := advance h (by decide) (by decide +kernel)
  have h : Result 24 := advance h (by decide) (by decide +kernel)
  have h : Result 25 := advance h (by decide) (by decide +kernel)
  have h : Result 26 := advance h (by decide) (by decide +kernel)
  have h : Result 27 := advance h (by decide) (by decide +kernel)
  have h : Result 28 := advance h (by decide) (by decide +kernel)
  have h : Result 29 := advance h (by decide) (by decide +kernel)
  have h : Result 30 := advance h (by decide) (by decide +kernel)
  have h : Result 31 := advance h (by decide) (by decide +kernel)
  have h : Result 32 := advance h (by decide) (by decide +kernel)
  have h : Result 33 := advance h (by decide) (by decide +kernel)
  have h : Result 34 := advance h (by decide) (by decide +kernel)
  have h : Result 35 := advance h (by decide) (by decide +kernel)
  have h : Result 36 := advance h (by decide) (by decide +kernel)
  have h : Result 37 := advance h (by decide) (by decide +kernel)
  have h : Result 38 := advance h (by decide) (by decide +kernel)
  have h : Result 39 := advance h (by decide) (by decide +kernel)
  have h : Result 40 := advance h (by decide) (by decide +kernel)
  have h : Result 41 := advance h (by decide) (by decide +kernel)
  have h : Result 42 := advance h (by decide) (by decide +kernel)
  have h : Result 43 := advance h (by decide) (by decide +kernel)
  have h : Result 44 := advance h (by decide) (by decide +kernel)
  have h : Result 45 := advance h (by decide) (by decide +kernel)
  have h : Result 46 := advance h (by decide) (by decide +kernel)
  have h : Result 47 := advance h (by decide) (by decide +kernel)
  have h : Result 48 := advance h (by decide) (by decide +kernel)
  have h : Result 49 := advance h (by decide) (by decide +kernel)
  have h : Result 50 := advance h (by decide) (by decide +kernel)
  have h : Result 51 := advance h (by decide) (by decide +kernel)
  have h : Result 52 := advance h (by decide) (by decide +kernel)
  have h : Result 53 := advance h (by decide) (by decide +kernel)
  have h : Result 54 := advance h (by decide) (by decide +kernel)
  have h : Result 55 := advance h (by decide) (by decide +kernel)
  have h : Result 56 := advance h (by decide) (by decide +kernel)
  have h : Result 57 := advance h (by decide) (by decide +kernel)
  have h : Result 58 := advance h (by decide) (by decide +kernel)
  have h : Result 59 := advance h (by decide) (by decide +kernel)
  have h : Result 60 := advance h (by decide) (by decide +kernel)
  have h : Result 61 := advance h (by decide) (by decide +kernel)
  have h : Result 62 := advance h (by decide) (by decide +kernel)
  have h : Result 63 := advance h (by decide) (by decide +kernel)
  have h : Result 64 := advance h (by decide) (by decide +kernel)
  have h : Result 65 := advance h (by decide) (by decide +kernel)
  have h : Result 66 := advance h (by decide) (by decide +kernel)
  have h : Result 67 := advance h (by decide) (by decide +kernel)
  have h : Result 68 := advance h (by decide) (by decide +kernel)
  have h : Result 69 := advance h (by decide) (by decide +kernel)
  have h : Result 70 := advance h (by decide) (by decide +kernel)
  have h : Result 71 := advance h (by decide) (by decide +kernel)
  have h : Result 72 := advance h (by decide) (by decide +kernel)
  have h : Result 73 := advance h (by decide) (by decide +kernel)
  have h : Result 74 := advance h (by decide) (by decide +kernel)
  have h : Result 75 := advance h (by decide) (by decide +kernel)
  have h : Result 76 := advance h (by decide) (by decide +kernel)
  have h : Result 77 := advance h (by decide) (by decide +kernel)
  have h : Result 78 := advance h (by decide) (by decide +kernel)
  have h : Result 79 := advance h (by decide) (by decide +kernel)
  have h : Result 80 := advance h (by decide) (by decide +kernel)
  have h : Result 81 := advance h (by decide) (by decide +kernel)
  have h : Result 82 := advance h (by decide) (by decide +kernel)
  have h : Result 83 := advance h (by decide) (by decide +kernel)
  have h : Result 84 := advance h (by decide) (by decide +kernel)
  have h : Result 85 := advance h (by decide) (by decide +kernel)
  have h : Result 86 := advance h (by decide) (by decide +kernel)
  have h : Result 87 := advance h (by decide) (by decide +kernel)
  have h : Result 88 := advance h (by decide) (by decide +kernel)
  have h : Result 89 := advance h (by decide) (by decide +kernel)
  have h : Result 90 := advance h (by decide) (by decide +kernel)
  have h : Result 91 := advance h (by decide) (by decide +kernel)
  have h : Result 92 := advance h (by decide) (by decide +kernel)
  have h : Result 93 := advance h (by decide) (by decide +kernel)
  have h : Result 94 := advance h (by decide) (by decide +kernel)
  have h : Result 95 := advance h (by decide) (by decide +kernel)
  have h : Result 96 := advance h (by decide) (by decide +kernel)
  have h : Result 97 := advance h (by decide) (by decide +kernel)
  have h : Result 98 := advance h (by decide) (by decide +kernel)
  have h : Result 99 := advance h (by decide) (by decide +kernel)
  have h : Result 100 := advance h (by decide) (by decide +kernel)
  have h : Result 101 := advance h (by decide) (by decide +kernel)
  have h : Result 102 := advance h (by decide) (by decide +kernel)
  have h : Result 103 := advance h (by decide) (by decide +kernel)
  have h : Result 104 := advance h (by decide) (by decide +kernel)
  have h : Result 105 := advance h (by decide) (by decide +kernel)
  have h : Result 106 := advance h (by decide) (by decide +kernel)
  have h : Result 107 := advance h (by decide) (by decide +kernel)
  have h : Result 108 := advance h (by decide) (by decide +kernel)
  have h : Result 109 := advance h (by decide) (by decide +kernel)
  have h : Result 110 := advance h (by decide) (by decide +kernel)
  exact h


end DirectRanks

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H2_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H2_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.ranks, Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H2_R1.totals]
  intro i l h
  have e : DirectRanks.pos 110 = 2794 := by decide +kernel
  exact DirectRanks.checked.2 i l (by omega)
