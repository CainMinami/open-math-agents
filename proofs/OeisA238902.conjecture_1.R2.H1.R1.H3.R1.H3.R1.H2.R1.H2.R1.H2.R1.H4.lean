import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 109.
A word gives each prime and the inverse of 162 modulo that prime.
Masks for the 2358 primes between 5 and 20999 account for all possible
divisors below 21000, since the progression avoids two and three.
The span of a mask is 400000 progression indices.

Adapted from the wheel sieve by @para1lel and @ksepehr in
proofs/OeisA238902.conjecture_1.R1.H1.R2.H3.lean, with the initial mask
and column lemmas of @Eloitor in PR #263289.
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

namespace LaneSieve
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



private abbrev rough (x : ℕ) := 21000 ≤ x.minFac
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

/-- A word stores a prime and the inverse of the stride modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%65536
    let v := c/65536
    let M := stripeFor S p >>> ((a + r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 162*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 162*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 162*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 162*(a+r*v+i) ≡ 162*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (162*(a+i)) using 1 <;> ring
  have hn : (162*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 162)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r%6=1 ∨ r%6=5) (hp : Nat.Prime p)
    (hd : p ∣ 162*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

theorem comp_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 21000)
    (ha : 21000 ≤ r)
    (hr : r%6=1 ∨ r%6=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ rough (162*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < 21000 ∧
      162*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 162*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 162*(a+i)+r := by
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
    have hlow : 2 ≤ 162*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 162*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (162*(a+i)+r)

    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) h
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    exact hD.not_ge (h.trans (Nat.minFac_le_of_dvd (by omega) hv))

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 21000)
    (ha : 21000 ≤ r)
    (hr : r%6=1 ∨ r%6=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ rough (162*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hr hi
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
      162*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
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

private def ds := supplyList 0x331a51f73d3751f54f5c51e326ea51df3c1b51d327e351cb17b851c1038851b930e451a7512251a3008151a11db751974900518f068b518929be5179159e517123a0514924a051471b92513511885125128851230381511709825111448b510d3387510b0b815107207e50fb477150ef486f50ed2f6f50e3187350d5365b50c92d5750b70e6f50a14e22509f1b5b5093116550834a025077087150711d4150534ccf50470671504538f7503f2918503534f250290279501d41c4501b240e50030e524fff4d854ffd172b4fdb21064fd908604fcf007e4fbb1ffc4fb70c4c4faf474d4fa94c344fa518114f9134874f8735814f8505664f8102744f7b2ba74f753b534f6d1de64f6722cb4f630f2c4f49111f4f3f084f4f2d32524f25007d4f1945c44f0946bc4f0738114efb14f24ee940ba4ed72c464ed131214ecd22844ec125694eb5495b4eb319be4eaf26584ea111f44e9b20804e9548434e91083e4e8b42674e854dfd4e7945354e67064a4e5f3d674e53281f4e4f05504e3d026a4e3740354e3530bc4e2b23334e1d0dfb4e194bae4e171a7f4e0b0eee4e0510d94dfb11cf4df9035e4ded31844de14d5c4dd742c34dcf0c014dc93bf44db33ce84db105454d9b02654d952b904d8d139e4d831d2f4d8119544d6b38da4d6510b64d591ffa4d5141554d41007a4d331ef84d2f1c1a4d290be84d2706304d1b3c694d0f3e484d0533cd4cfd02604cf33f2b4cf12ff24ce713754ce147964ccd0ae04c994c1a4c931eb74c8d44784c7f06234c7936454c73171c4c6714464c61052f4c57280d4c5529ea4c4b0da44c3324354c2d37ec4c2135164c1b10704c1516114c0f1f744c0d03494c0708ea4c010ac94bf74b794bf141224be91ba44be50bb64be342f94bdf43e74bdd48924bd93b6b4bcb141b4bbf32054bbb05244bb527b84bb33e214bad18b54b8524cd4b7715e24b6d03424b652fe84b591e354b491b694b4343564b3b2c184b3126804b253cbf4b1f05194b1302514b0d3d9c4b0b29384b070d6a4aef489d4aed0e534adb247e4ad544c54ac5033b4ac32cb94ab12bb94a8f39834a893a6d4a8716894a813c3c4a7d024c4a6b378b4a5d1bfe4a57453a4a45184b4a410e344a3944304a2307c74a1d2c584a0f3f814a03390649e739ee49e525da49e1165849df31ac49d31bc149b50d3049ab0e1549972eb349732bf7496d48f549691d72496341a34955388949451627493d136f49372664492b2913491f3699491920eb490d22b44903359948f7239148ef152648e50a5648cd0b3948b938f048a115f6489b3ab348972d2f48791fbe486d20a2486b17ac485b1890485935224855108248474271483d3d0d48313de0481d1a4248193f9f481305c8480b2a3d4807378f480124e147fb306547ed3b0347e1277b47dd1f7747cb458c47c3221a47bf0db847b1105d47a5031847990a2847892ad44787471247831caf477d3f1047713ff0476f37f2475d12ee47512f18474d2ff8474b280247392c6547351204472f1f3047290cbc4723174247170d99470f0f584705414746f92a7346e5007046df19cc46d50aee46d33e8146cf43ba46c905ae46c7392a46b12f8b46a939f9469d11db468d1a90468b0c9f46814452467f2180467b41b04679146a465d09fa46452a124643006f463d1c2d463919914633431f462705a14625153246132e42460904c1460324bb4601267045f7274c45f5343c45ef1f7e45e3213345d930ac45c7143b45bb075045af082c45ad09e345a30abc458f28c1457f3154457d3675457704b645612617455526f14553118945491f35454116a3453132cf452b3f88451302fc45112be24505448e44fb006d44f930e144db351e44d7124244c904ab44bf241144bd2ad144ad334a44ab19d944a51e1444a1166e448f2fca448302f5446f39d7446543ed44591b6a44533a9e44510a8a444b3d1b4445057a443f2803443b371e44292d014423021a44172a6c440b32d144090c2b43f93f5443f1163943ed170f43eb31e143e72f5943e13e5e43cf07f343c7099e43bd006b43b53a1343af0a7143a93bb643a534244393229c438d146e438b2a0743690c0e43573ebd434f0e8643390f5a4337137f4333070c432707e043252aad431f1ae8430f0a58430733a742f111c142e32cfd42dd021042d3258542cb31df42c50bf142b52e77429d0e6342971350429102e0428906fb428507cd42832a46427d420a42733a9842613f7d425b26e642552f154253359542433656422f252a42293166422310bc421f1cf84219159a4207166a4205202c41f90f1041f3132141ef02d941e71a6641cb3a0941bf3ad741bd054641b7337b41ab2268419318a8417b1cb141771f18416b156541652d95415907a7413f372a413b09424135270a41330a0d412105394115262841113230410b32fc41092aea40f92bb640f7354c40eb307440df106a40db2f8e40bd2d2440b70dfa40b11abe40a902cb40a326a9409119e440872dbc406d327d406713794061340c405d234f404524194043280e403f1ced40313e30402b3bca402514fb40212f17401b06b73ffd09143ff13f863feb00653fe909db3fdd3d113fd3256a3fcd13483fbf21693fad1bdc3f910b603f8b158e3f7d2ea03f7912653f671a383f6502bd3f5f076e3f5936463f4117083f3d09c23f3b37cd3f3704483f0d21143f0b23633eff1b953eef3cf63ee73a9c3ee115573edb2e293ed70e573ec912363ec519f53ec339b63ebf02b63ebd06953eb919213ea12c633e8731003e8132833e7701ed3e6533383e632e903e571d973e410be73e332b603e2f0d6e3e2912073e2339213e1d347d3e1127753e0f25253e093da33e0536af3df328d33dcf04323dc932b33dc122ad3dbb2e173db5173a3daf1b073dab396e3d9d14e93d970bc83d910e0d3d85388c3d7b02a83d7906733d7507353d7333f43d6f2b7d3d432f423d3f12843d37317d3d3328683d2d01e33d21322e3d1f21923d1b22523d1916fd3d0d0aec3d0313f23cf72cc43cf111a93cdf192c3cdd07223cd108a13cc700603cbf161c3cb504de3ca71f0b3c9728bb3c89041c3c852d253c7116c03c6b1b373c651cb03c5b147b3c532c4d3c4f0d053c43029a3c3526403c293bc03c1f338f3c1709453c1135023c0d23303c012a973bff1eb83bf504113be31f6b3be120e03bd7254b3bd10f223bcb1aee3bc31c633bb937a93bb72bd63bad299c3ba71d163ba50d9e3b9f114b3b9b32593b8923a13b81005e3b7b15a63b7122d13b5f2dcb3b591e653b5327e13b45309f3b392c333b2d19eb3b231aa53b2139483b1b13533b111cc73b030d793afd36383af306e93aeb25723ae5085c3ae1179b3ad509133acd2d4e3ab70f923aa926bc3aa50ed03a8738ab3a7913d63a6d0b2d3a6728ba3a630d543a5b35a33a51061e3a4b31ee3a3108fa3a2b33553a2704aa3a1f2cd13a152d873a1326513a031e6c39fb208b39ef241c39eb0ea739e51a1339dd12e939cd1c2939bf0c7939bb17dd39b3350e39af06c339a724a439a1227e399b005b39951719399114f5398b337a3983049d397d21b43979115e396b03e5395b2030394d158f39411916393d354d392f1368392929fa39250aef39231bda391d30353901243d38ff323738e332e938e1366838dd215538d7285838d52c8938cf112d38c92de838c51dc238b7235238a7198138991ae2388f2767387d106038711757386f05eb38652fac385f21bc385737fa3853304d384b147f384731a8384120f6383527e538330ee638211eca380b22ed3805193837f70a0437f3363737f10ab137df0c1037d5334f37c9165637ab2fc237a9089637a32add378d0ebb377f03c43775295d37610e03375d359a374f33883749121537452895373f2e9a371b2f37370714093703087d3701349736f72b0c36e9109a36e31cc336d101b136cd0dda36bb149b36b909ca36af34fd36ad0c76368f0fd3368b3617366d0056366b13ce366130a53659045c36531fd9364f268c364d0e65363b23cf36372479363503ae36311e693623185d361119ae3607325a36050ba735ef164b35e705a735dd223a35d52e2135c3139335bf084b35bd301435b71b7a35a12b59359b0e3a359903a3358f1c19358d1e0e35812159357d27f2357b0d883577176c35711814356f196135651a00355130fb35410596353b21d335331fd7352d1358351d2edd351725a635091b2734ff239f34f11d0d34e113e434d3097334c911e734bb19b134af0f4634a50246349d062b3497216c34911f76348b151134810435346d1ebc3469286c34632a5334570de43455019d344527003437110c341b11b0341909f734132450340f158234012fd133fd2bed33f1075f33eb2dbf33d3042833cb27ef33c10fa533b922c533ad019833a32a6333a131ec3383187a337f10d7337925cb33731913336b0b1b3367153f335f2f3c335b1eb433470051334107e733352dd0332f30f5332b1dfe3325037733071ca232f9260e32f3132d32ed165032e9255432d109b932cf236e32cb18c432c9023132b7055232b32adb32ad073132a70050329f2b6a32992d3f328d2793327b19db32770f4332750d63326f214d326b1a7032632959325d1ba93259106d323522fd32290e8a321d2e123217022a32151fd0320931b031ff2adf31f72c1231ed267831db198831d5217e31c7036131c31efb31b112b331a908e2319f1793319910d431910b4e317f0223317305cc316d1f6931671d913161310f315d2b83314b2f24314503f4314325fb313927c4312d2077312703563121284f31190c693109157b310308c530fd2f7830fb109d30ef221b30e50a8f30df143330d7021c30d105b930cb294030c71d3030bf004d30b92af430a92e8930a32616309518e23091200c30851971307d017f30791b3630710c40306708a8305b2edb305916f930550b04303b0dfd303705a630291e9b30231180300d2dee3001220e2ff925012ff50e7f2fed0cb72fe703402fdd191c2fdb1a452fd11adb2fcf11fc2fc316ac2fb3102f2fab091e2fa5282e2f831e342f8106be2f7d004b2f7528b32f6f219b2f5725182f51183c2f4d0e4e2f4b0c8c2f451f362f411d672f2923382f27165f2f110f642f0b0ff82f09228a2f0502072eeb04ec2ee7004a2ed328282ecd29472ec329d92ec11b652eb724072eb125b82ea50c612ea31f5d2e9d18722e9701702e9322bf2e8511822e7f14f12e7916122e6f169b2e5b0a032e57271c2e3f06902e391bac2e372dea2e3312872e2d071f2e2529482e1f03b32e19241a2e0d0dec2e0725352e030c362e010b9c2ddf08342dd30efa2dc70f8a2dc509e02db50a702db329ff2da9055a2da126932d9d27122d8920422d710dbb2d6524b22d6125312d4d18e12d491c382d4311082d3b21252d1f08a22d1d296a2d0705472cff2ca82cef12052ce910592ce306ed2ce128262cdb1fcf2ccf22902ccb1e162cb703092cb301612cad21542c9f14162c9329812c870f1c2c811f042c77125e2c6925812c591c312c57101e2c4127952c392a4c2c3519e92c2f169d2c231d1f2c17171e2c0f24272c0920db2bfd0b212bf913432bf32a902beb14de2be70a012bcd04972bbd00452ba911832ba525712ba3267c2b9927042b97198a2b8d23292b7b02f32b6f16c92b6d01572b6910512b5513842b4f07c02b4b0e262b3f0eae2b3d1e222b3315102b310c852b271b632b1306a22afb29162af1192b2aeb219f2ae30cf72add02e82acd231d2ac51aa42abb1fe92ab90df12a9d1f492a9709312a8b09b72a8911952a8323e62a7306062a6d19662a6b00432a65245b2a5f255e2a55287b2a4f1c622a2f014d2a2517a82a1d0aa62a1313f72a01080729f3147229ed090e29e90c2729e3046429d704e829d5004229c310c029bf035829ab186d29a7201f29a11551299b1b73298f15ca2987014829831ef729750f9a296f12a9296907692965268e295d08eb2947110f293f28e229230041292124402911180e29051d1d29030c6428f71b0828ed218e28df167228db16f228d9197528d5277f28c1135d28bd25f728bb0bc9289f01c12897284128810ebc2875033e28671caa28611f25285d1fa3285b209a28511b1b2849013e283f2109283d1e052831072f282126e2281f1310281b0d9b281307aa280d1385280708a5280304af27ef17e227e3062527d1033127c5175027c11f2427b90c0227b3201727af1aae27a70139279d2084279b163c27950712277f24c927770ce827731cf6276d078b276b08fe275f242d275501b32753049c274d0fbc273721a427351e2b27191ea52717156726f5184626ef06f526dd243226d51c7f26cb076c26c912e726c3239826b3040f26ad1720269f265e269b0e0b268f24d92683031726811b51267b0ba0266f0a322669195c2665012f2659150e26531c9a264b113c263f06d8263b122926351c082629074d26270fc0261501a5260f03fe260b2027260525bd25f9003c25f7243e25e11ade25d9135f25cf0b6f25cd029025bd14b525b1177c25ab107d259f10f3259d246e259711dc25930c49258d1a2925810f7d25732003254f0d95254b215a254302fd253d1d2825311e0b2527137725191e7025131ba825070def250110aa24fb069e24f723d124f519b824df11fa24dd07f624d9086a24d721d924cd019724cb045024c5053724bb247b24b50eb824af20c924a102f0249b1d882485181b247f188d247d027a24791475246b16b224670db2245f21d6244d1aa3244306f024411947243d0190242905202419159c24171eed240b058f240502e323f9198523f31bba23ef1d0523e317b023dd12cd23d5141a23c9164d23c5090c23bf229723b110f523ad0baa23a707b023950a51238f03ba23830e36236b0576236321d2235914b72353191223510aab234502642335127823330116232f1351232913bf232710a8230b20a823090be32303110d22f70a2222ed018222e503a922e11d7a22db1eaa22bd213722b70a7a22a31bff229f0930229d1223229112f822871364228519c4227f0f1a22750f862273201122670b40226307d6224f09f3224b1cf12239147922310036222b1d4c22250c6e22211e1b221b13f9220f1a432209116d2203090521fb16d921f5024e21f11bd721e9129f21e5194b21dd0cbe21d7100e21c70b0b21c1178321b5106f21b3074721af017421a11c682197155a21950d732185052b217d200121730a18215f1af9215b08da21590243214f0107214912ae21410c812135171221130724210d016d20ff037620fb04ad20ef13b720ed003420e70d3220e3194920c519af20c31a7620b915ff20b1112420ab11ed20a105d320890aa1207d17d9207707672069096620650d6520631dc6205f148c20510496204d201420471cd220330295202d12dc202916d320271074201d09b6201b152e201111941fff08161ff30e621feb05b61fe70f271fe106171fd3015f1fbb03b81fb514251faf1f731fa51b201f9d0b821f9904e01f971c411f9116601f8510211f7b19701f75107a1f6707ed1f510db71f4b0e191f490a371f391c9c1f1b1a441f0f13be1f0d00311f010c6f1efd0b471ef71bb01eef15ed1ee318321edd14b81ecb02171ec710251ec500f31ec110e21ebb0b8d1ead1daf1ea10a621e9505d91e8f0ee41e8903921e7119bb1e6d1ac11e4f1b1f1e4d1cfa1e4917551e3d08031e2f13ed1e2b020c1e2510e71e1712c01e130b501e0b0d291e07055f1e011bf01df909cd1df506d31de10c591ddb1b721dd7043a1dc5197f1db70ad11db31c5f1da702611da515071d9f17341d990f281d9513821d8913de1d8700e91d7d18341d7b108c1d75125b1d710b131d690d3e1d631c751d5d09981d53059b1d4b06521d4106ae1d3f0c161d391add1d3504231d2311711d21002e1d1b19fd1d09165b1cf90ed51cf301f61ce107491cc90da61cb71ac21cb513fb1ca50df71ca3084c1c9902ff1c8d03591c8b040c1c8118691c7316361c5508901c4f16e11c4b12ac1c450ed11c3d0f7e1c3311911c2d150a1c2b07201c271b3b1c191a2b1c1314981c09081d1bf701351bef1bad1bd9002c1bd717de1bd118db1bc5023a1bbf07571ba701e01b9d0f251b910a5c1b830c0d1b7f0d0c1b73094f1b6b053e1b65063f1b5907ee1b55191e1b4f03331b4711541b41104e1b3b1b0c1b370ae91b3117531b2f17f61b25184a1b23072c1b05122a1aff01d51afb16201af306ce1ae304ce1ad71a011ad518fd1acf09181ac905c61ab90b0a1ab118891aad01271aab02cc1aa7002a1a9309aa1a8904181a8719581a7d02201a7b0d891a6b07fd1a69159b1a510e731a4d09e21a3f04b11a350c721a2f18661a2d13331a2305001a2105a31a1707901a1102bb1a05030d1a03108619fd0a6719ed18bd19db13ea19cf07cc19c70d7d19b500cb19b10e1a19ab0e6a19a9132619a30b3819990b8819970494199312bc19810c6c1979101f195b1929195115b21949093419450ec7193311e219311095191b01b41915065318fd0b3f18f50bd818eb082518e5124518df115518d90c1d18d705ab18d116ca18c7029918c10fb818b90eca18b3002718ad152718a715ba189d1606189b116f188f0c90188513cf187f0680187d107618770cd318710d6818670aaa1855178d184d0b8b184907f0184304a3183b10e418370bce183502d4181d036b181309a4180703b417ff16ec17f501ec17f3127317e9073917e1100917d500bc17cb138717c90ece17bf060117b90a6317b3160a17a50805179f1157179b107317950561178d02c1177b13d8177714111763039b175d0bea17410f9c1733130217270cb617230a64170f1653170910e016f9046516f704f416ed053c16eb097816e5150b16e1026616db02ae16d90e8316d3033d16cf092216c3084816bd145316b501d216af101616a90b97169f05ff16970ee9169305af167509d5166f0a1b166d04031669044616550ae1164f0676164500f6163d0255163912c6163300231625080d161b03691619137e161513c21613151b160f0cec16090fa3160711c315f7105015d7098e15cd151915c50a5715c1071c15bb0ff215b500ef159b02441597123d15910db5158f0022158308a0157f1270157d01b8156b0c8d15670f30156510c1155f0172154900a81543117315410bab153d0d3a15370947152b0989152903c915250a0a151f07291517040815110a43150b04cd15050c8414e714c214e3033714d513e514cb104214bd064414b7057e14b100a314a110ee149f0b92149907bd148d06f214750f04147103e9146f0e3e146b12b71459112b144d0c231445081e143b031e143311d1142f0e4a14210fc3141b009e13ff0af913f90c7013f3050b13ed078013eb134213df128013d9067d13d5044513c3082913bb024f13af1380139f001f139d0721139303051391117e138b12af13870b7013810f08137b0528136d0cd213690d0e13670099135d0aa013570e6c134f074313490872134508ae134311e913370e16132d0d5c132707e61319023c130d0c19130712df12fd0b1112df05b112d10f3412cd014612c109d612bf0f5f12b90a4712b50a8112b30ba612af08d61297064d128f0439127d055c127910f8127300cc12710b00125f0fb91253105c1247017712410e0e1237095212310eb1122b04d212290c341223013b121f0981121d0b41120d033811fb088911f505de11ef036d11e7052d11d7106311d10f0711c50b4b11c302ba11ab0f9511a70fcb11a510de11a10a53119b054f118d0b9111830bc7118109cb116f0d011169068c1163079d115f031b11590cb11147034e114503ef113900be112d02031127001b11150635110b0f061105015d10fd0d1410f30d4810f10dab10e70a7710c9064f10c1078a10bb07ef10b10f8d10af0c3a10a5032f10a3081a109d04cf109306da109101bc108701f010850257107b09dd1079001a107305fa10690c9710510abb103f0aed103d011a10390915102b0c0f1025041510210612101f07a2100f0bc310030b270ffd07cb0ffb06970fef00b00fe902400fd90fba0fd300190fd10f0d0fbb09360fb50b250fb30c4a0fad04bc0fa70ca50fa304260fa1082d0f9503ec0f7f0e5f0f6b050a0f670ab60f5b077c0f5903800f5304710f4f06540f4d00a90f47019a0f430f190f310d020f2905840f2501360f170b9d0f0d0bcb0f0b07b30f070a130ef900760eef0c410eed05980edb06af0ed502a70ed105030ec30a450eb9072d0eb7035b0eb10c5a0e9b02120e950e780e8f0c770e870cca0e7d01290e7508780e710b200e6b03d00e5d097a0e5909a60e570bbc0e4b039a0e3b063a0e35028a0e2f0d310e2704cc0e210a5e0e1d09d40e1705ce0e0901780dff01a40dfd01fb0df305940de70bec0de50c3b0ddb0d3c0dd5011c0dd309cc0dcd0aa30dc90acd0dc70b1c0dbd090f0db7006c0dab07a90da3026d0d8d0d200d8b066e0d870c9a0d85046b0d8102940d7903e40d69087a0d5507f80d4f04d30d3f020b0d3d07ba0d2d09590d2b06ba0d2103f80d1f08cc0d1300e30d0f07260d03074e0d0109b20cfb03480cf705ac0cf102500ceb06210ce50c030ce303b50cc701560cbb017e0cb90abf0cb508130cb304980c9d0b430c950c060c9108e60c8909cf0c83034f0c7708390c7300d80c6d06cd0c6106f30c5f07b40c5b0b6c0c4108810c3105f10c2f03860c2507ac0c1107360c0b0bf40c07045d0bfb0a8e0bf506fc0be909500be106140bdd07f20bcf00cd0bcb09a80bc3074f0bb908c00bb703cc0b9b03f00b9902370b9305a20b8d027e0b89007f0b7b07450b6f0b530b6509c00b5d01c00b570a210b51069d0b4708d10b3f07850b2d00c20b2900580b23063d0b1b08470b1502cd0b110aac0b03080b0af302180af1079f0aed025b0ae7027d0ae500780ad909240acf00110ac1044f0abd01a70ab50a350aab00db0aa908320a9f056e0a9903340a97088d0a9307180a8b05850a8500530a81089e0a7f05c20a7b06850a7502a40a6f04b00a6701dc0a630a0f0a6103620a5705040a49043c0a3d09670a3901320a310a110a2100100a1f018e0a1307b509fd051b09f7030309f502a309ef068d09eb053009e3056909d9044909c701da09ad06bd09a9021509a303f9099b011f098f06100989015a0985081f097701750971086e096b06a7095f0754095904c809550787094f0278094d0622094900a10943052c093506dc092f0252092b04020925041e092308d5091d064c09070466090503b608f9083d08f500f008ef078908e9055108e108cf08dd000e08db07c308cb00b408c3052108bf063408bd070408ad05d108a50486089f0044089b03bb088302c30871019c086901cf085f01e9085d026c085907a80853005c0851012c084104f0083f0709083307340829074c082707c9082300a70821065608150270080f054c0805068a07f704f107ed05ea07eb037407e1016807db074b07d3028e07cf02a607cd05b807c9056a07c301c407bb033007b50115079f048f079d02c0078d012a078b054e077905d70773023f076d04f70761003a07570605075504050751041b074f048c074b01d7074506fe0737054107270379071f02ed071300bd070900fe06fd042e06fb06ec06f702c906f1069306df040406d9054406d3037c06cd01cc06c5007506bb038706b903c006ad01ae06a3027f06a102e6069d04ca0685013f06830488067f0166067900c0066500e7065b064b0655000a06530568064d024a064900f806470599064105f8063d04d9062f0329062b01a10623040b061f0332061704fb06110353060d03c20607029f05fb05c405f3020105e702db05db015505d501b005d1026705cf055405cb004005c904dc05bf05aa05b3024705ad04dd05ab020f05a70508059f007305990346059503f50593044a058f01760581005f0577035d05650205055d02680557052705510181052f04bf052900390527033f051b00b90517030b0515050905110206050b0452050900c60503046904ff047704fd03db04eb03f204e1005404d5002604cf03f104cd02af04c7038d04c1013304bd00d704b1045804a9019304a300e2049d00fd049301e1048b007904810087047f01c504690199046303da045d00590455030f044f035c044902300445014a0443036f043f0021042d0248042702540425010a041b018b041900ba040f01eb040903c1040702ee03fd00c303fb01ee03f500da03f1039503e5006803df027103d7024903d1000603cb018403c7035503b9004c03b3029c03ad02d303a9011903a1025f039701de038f001c038b014e037701830373018d0371009d036d0125035f0277035b00a4035902530355015b03470057033d0061033b02b80337020a03350326032b00050329007b031d02f10313025e0305018a030100ca02f901f402f5003302ef026202e7019602e301c902dd00b802d7014402cf015102c500ee02bd01e202b3009c02ab011802a5026b02a1022f029501a302930187028d000402870102028302260281022d0277016b026b01b6026901d902650137025f01e60259009f0257018f02510134024b013d02410164023b01a9023900d4023300fb022d0104022300b1021d0071020b00770209001601fd003b01f701a601f3012601eb01e401e7019b01df01a201d301bb01cf002501cd010c01c9016001c1008601bb016301b7011e01b1012201af000d01a5015801a300ff01990097019100ae018d017901850165017f007c017b011201750100016f00520167009201610141015d000f015b011d0151002f014b0110013d0072013900300137010f013300d001250091011b0055011900e0011500b3010f00b5010d008a010700d30101008d00fb003d00f1005a00ef006900e9002900e500dc00e3006a00df009b00d3002b00c7002d00c5003800c1004f00bf001300b5001500b3006e00ad006400a700a200a3003f009d00370097001700950085008b000b0089005d00830062007f001e00710048006d0048006b00070067003500650003006100320059003e00530014004f0020004900200047000c0043001d003d0037003b001200350009002f001e002b00140029000800250009001f000c001d000100170002001300020011000b000d0007000b0001000700030005 2358
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem correct_ds : correct ds 21000 := by
  apply supply_ok (by decide) (by decide +kernel) (by decide +kernel)
end Wheel
open Wheel

private abbrev pred (i : ℕ) := rough (21000+162*i+109)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21109) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21109) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21109=21000+162*(a+i)+109 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf62a03dfb1481d3308e0e9984606ad82d0356c16416900f00b4807805998bf02ccc5f815b475c0ada3ac03f6cde81fb66f40f32a62079952f037ea2481bf51240dc1ec806e0f62036d36601b69b2c0d4552e06a2a96032a32b019519540c98a40064c51f0325b3e8192d9e80c15c7e060ae3f02f867c017c33e00bc7aa205e3d5102d7093016b84940b33af20599d7902cad1a816568d40b1c3b0058e1d802b8176015c0bac0ad8234056c11a02b59df015acef00ab4126055a09302a616581530b2c0a904240548212029e657014f32b80a63076053183b028defc0146f7e00a069b205034d9027e828013f414009ea49e04f524f0275e2b813af15009d471404ea38a0274b94013a5c9c09d154204e8aa1026a37081351b8409a751c04d3a8e02697230134b918098d3c204c69e00261057813082b80977d2e04bbe97025bad2812dd690096284a04b14240257de0812beefc095aec404ad7620255372812a9b940951cc204a8e60025412e812a0974094eca604a7652024ec8f81276478092004a04900250243e250121f128090395e0481caf02402820120140808fc1da047e0ec0235d30811ae98408d2ed8046976c0233fe80119ff4008cd05e046682e0232e290119714808c8a300464518022e256011712ac08b4358045a1ac0224aee811257700874882043a440021877c010c3bd8085f046042f823021541a810aa0d0084deb20426f590212c49810962480843e580421f2b02109ee01084f70083fa1c041fd0c020ed9b01076cd408345c8041a2e3020b5478105aa380827aec0413d7502071b801038db8081998e040ccc60203f430101fa10080ba080405d040200d0e8100687407f829603fc14a01fb47800fda3bc07e62fa03f317b01f828a00fc145007dde4e03eef2601f673700fb39ac07d444603ea22301f2fe980f97f4807c100a03e080401ee2fa00f717c007b61fa03db0fd01ecd7d00f66be407a5c6203d2e3001e7bf500f3dfa4079af5e03cd7af01e611f80f308f8079025c03c812d01e2add00f156e007880a803c405001e1abc00f0d5dc077ffb203bffd901defb080ef7d7c077a95203bd4a901dca5480ee52a4077140c03b8a0501daa4b80ed5258076545203b2a2901d851200ec2888075ff5003affa701d654700eb2a38074d66203a6b3101d302d00e9815c074197403a0cba01d011600e808a8073d9e0039ecf001cec0880e760440735c70039ae3701cc72c00e63960072f268039793301ca7de80e53ef40728a8c039454601c5e7080e2f384071647e038b23e01c2fb900e17dc8070a9e603854f301c200c00e1005c06fee9c037f74e01bf68e80dfb47406f0bc403785e101ba44880dd224406e681a037340d01b94d880dca6c406e2b12037158901b767e80dbb3f006d0dc603686e301b3e5c80d9f2d806cd060036683001b2f1780d978b406c56220362b1001aeced00d7676806b9f82035cfbe01ae2cc80d7166406b774e035bba701ab56580d5ab2806ac134035609801a881980d440cc069f876034fc3b01a6a3900d351c806980ea034c07401a472e80d23970068b8680345c3301a291080d148800684136034209b01a0b6000d05afc06806700340337019f2bb80cf95d8067b6e2033db6f019d9da80ceced40673fae0339fd7019cafe00ce57f00670442033821f019b75300cdba98066c9c803364e3019ad7380cd6b9c06666b0033335701994b080cca57c06604e2033027101968b080cb45800654134032a0990194b5280ca5a94064f2de032796d019332580c99928064a536032529a019111200c8888c0641d740320eb8019027f00c813f8063f6bc031fb5d018ea6880c753440636ff6031b7f9018d71500c6b8a4062e7f403173fa018a6ad00c535680624ec803127640188a2500c45124061ee86030f743018685a80c342d4060e31403071890182f1480c178a40606f8603037c3018172180c0b90406049b003024d80180db080c06d7c06023e603011f3017fa8300bfd41805fb13a02fd89c017e2ee00bf176c05f65d802fb2ec017d01d00be80e805f1a7c02f8d3d017bd4600bdea3005ecefe02f677f017a55680bd2ab405e828e02f4147017929780bc94bc05dd9cc02eece601750f700ba87b805d1e7e02e8f3e017430e80ba187405cc09c02e604d01718c400b8c61c05c3e4a02e1f25017065480b832a005be07e02df03f016f38100b79c0405ba8b002dd458016e0e400b7072005b4c4402da622016c53780b629bc05af0da02d786d016b2fc80b597e405a70da02d386d01697a780b4bd3c05a4c2a02d26150168e8580b4742c05a02a002d0150016608f00b304740595db602caeda0163c1f80b1e0fc058de6802c6f330162e8200b1741005871c802c38e201617f000b0bf740583bb602c1dda0160a5d80b052ec057986802bcc32015e17d80af0be8057501002ba807015cafd80ae57e805719ca02b8ce4015bd6780adeb3c056d16202b68b1015afd780ad7eb80569b3202b4d98015a27a00ad13d00561f1c02b0f8e015835900ac1ac8055fb1c02afd8e0157a4680abd230055a1ec02ad0f60155b0380aad81c055491c02aa48e0154dd700aa6eb005525bc02a92de015407f80aa03fc054f07602a783a01537c480a9be20054cd1402a668a0152a6000a952fc05497d002a4be8015219400a90ca0054744802a3a24015189800a8c4c00543fc002a1fe00150b9180a85c88053f94c029fca5014ecb100a76588053a08c029d046014dae900a6d74805325240299292014c50d00a62864052f17202978b8014b7fd00a5bfdc052cec40296762014ab1c00a558dc0529afe0294d7e014a25180a5128c0526678029333b01490d880a486c005220ac029105601483a500a41d28051c998028e4cc0146e1680a370b4051a70e028d386014611e80a308f4051732e028b997014586a80a2c350051507c028a83e0144fd480a27ea40511d1a0288e8d014432580a2192c050fb3e0287d9e0143a9000a1d480050c79002863c70142d9c00a16ce005094120284a080141c7000a0e3800504f3e028279f0140f7b00a07bd80502c9e028164f014027f00a013f404ff884027fc40013e485809f242804f6fea027b7f5013d7c1009ebe0404f4dee027a6f6013cae6809e573404f1aac0278d55013c271809e138c04ef8f20277c79013ba02009dd00c04e92e40274972013a080009d03fc04e712c0273896013980c009cc06004e4f5e02727af0138f9a809c7cd404e2d6a02716b3013871b809c38dc04dface026fd66013658e009b2c6c04d8578026c2bb0135d22009ae90c04d418c026a0c50134c4f009a627404d0fa602687d30133f960099fcac04cdcee0266e7701333288099994404cbba60265dd30131a138098d09804c578c0262bc601311b480988d9804c364e0261b26013098180984c0804c05140260287012f8f28097c79004bd322025e991012f0918097848404ba0ec025d076012e4258097212c04b4e02025a701012cf6a00967b5004b2d6402596b2012c74900963a4004b0c520258628012beeb0095f75404aeaae0257557012b27e809593f404ab9ae0255cd7012aa3a809551d404a885a025442d0129dec8094ef6404a6740025339f01295b00094ad7c04a46280252314012895400944aa0049f47a024fa3c01274c30093a610049c2ba024e15d0126475809323ac0498180024c0c00125c678092e33c0495112024a8890124c18809260c00490ffa02487fc0123ff70091ffb0048ef5002477a70122f7600917bac0488cfc024467d0121f1d0090f8e80485c1c0242e0e01212ea809097540481b0e0240d87011feaa808ff550047da86023ed43011ea70008f53780479958023ccab011e245008f1224047794a023bca4011da55008ed2a8047592a023ac94011d233808e919c04728860239443011c620008e30f804708c80238464011be48808df244046e8ac0237456011b63b008db1d804699520234ca8011a239008d11c8046791e0233c8f0118a49008c524004619300230c97011825f808c12fc045f974022fcb90117665808bb32c045c918022e48a0116e48808b723c045a990022d4c8011628f008b14780456a24022b5120115293808a949c0452a6a022953501136f78089b7bc044cc0602266030112b278089593c0447d3c0223e9e0111b320088d9900445d3c0222e9e011136480889b240443dea0221ef301103ca80881e54043ff54021ffaa010fbfe8087dff0043e0a2021f051010f4568087a2b4043c1ac021e0d6010ec720087638c043a1f8021d0fc010e4828087241404372dc021b96e010d8c80086c6380435390021a9c7010d1018086880c04334500219a27010c55880862ac4042d7500216ba8010a67d808533ec0428a5e021452d0109ae88084d7440425c4e0212e27010935280849a940423d8c0211ec60108b7900845bc80421e9e0210f4f01083da00841ed0041ffcc020ffe60107c270083e138041e122020f09101074910083a488041c346020e1a20106d100083687c04185ca020c2e40105da40082ed200416748020b3a201056020082b01004138d60209c6b0103ef50081f7a8040ecbe020765f010375a8081bad4040ce6a02067350102be400815f20040a0400205020010244a80812254040824a02041240101cc50080e6280406402020320101015280080a940040271a020138d0100606008030300400910020048800ffe71807ff38803fea6401ff53200ff6f4007fb79c03fbd6c01fdeb600fe7a5807f3d2c03f71b201fb8d900fd8b5007ec5a003f449001fa24800fcd4e007e6a7003f25f201f92f900fc5ce807e2e7003f088c01f844300fbe73007df39803eeb2001f759000fb710007db87c03ecd1801f668a00f9945807cca2803e567801f2b3c00f91d5807c8ea403e38a401f1c5200f8a7b007c53d403e1ae001f0d7000f8302807c181403dfd3a01efe9d00f7087807b843c03da46601ed23300f656b807b2b5803d86d801ec36b00f5e07007af03403d68f201eb47800f56a6807ab53403d4bb201ea5d900f4442007a221003d025001e812800f3ce70079e73803ce4a401e725100f2a668079533403c9aa001e4d4f00f23010079180803c7d6601e3eb300f1bb60078ddb003c520c01e290600f10e70078873003c34b401e1a5900f097f00784bf403c093801e049b00efeb58077f5ac03bec7401df63a00ef3d300779e9403bc0c401de06200eec708077638403ba36201dd1b000ee18c80770c5803b781a01dbc0d00eda518076d28c03b5b1201dad8800ecf9e80767cf403b300201d980000ec8698076434c03b12fc01d897d00ebda28075ed1003ae7f601d73fa00eb6758075b3ac03acbb401d65d900eabb900755dc403aa09201d504900ea4920075248803a83ac01d41d400e9d668074eb3403a675201d33a900e929a007494d003a3c3e01d1e1e00e8b6480745b2003a1f6001d0fb000e844180742208039f45601cfa2a00e75fb0073afd4039c9d201ce4e900e6ee900737748039909c01cc84e00e55f48072afa40393b5e01c9daf00e4b36807259b40391ef401c8f7a00e4439807221cc038e60c01c730600e35ff0071aff8038c99601c64c900e2ed9007176c4038ad4a01c56a500e243a807121d4038759801c3acb00e19df0070cef8038594a01c2ca200e12c20070960c0383d1801c1e8c00e0bb800705dc0038133601c099900e013b007009d8037f6fa01bfb7c00df69f006fb4f8037bea601bdf5200dec2c006f6160037a30601bd18200de53d006f29e8037867a01bc33d00dde1f006ef0f40376a6601bb53200dd715806eb8a80374e9001ba74700dcccd006e6668037253601b929a00dc263806e131c036fbce01b7de700dbb67806ddb3c036dff401b6ffa00db48d806da468036c49201b624800dadb5006d6da4036a8c801b546400da371806d1b8c0367fcc01b3fe600d9c7a006ce3d003663ee01b31f700d9586806cac2c036482401b241200d8e9d006c74e40361ee001b0f7000d844e806c2270036034601b01a300d7d61006beb08035e82201af40e00d769d006bb4e4035cc2801ae61400d6f8e806b7c70035b08c01ad84500d68ac806b456403594b401aca5a00d61ab806b0d5c035791201abc8900d5acf006ad6740355daa01aaed500d5412806aa09403542c401aa16200d4d41006a6a040351a3201a8d1900d4339006a19c8034fed201a7f6900d38dd8069c6e8034d65801a6b2c00d3238006991c0034bb5401a5da900d2b9080695c8403492c801a496300d215580690aac03477a401a3bd200d17270068b93803433b601a19db00d064d006832680340bf201a05f800cff900067fc78033f0de019f86e00cf8ce8067c674033d5ee019eaf700cf21e006790f0033bb04019dd8200ceb6a80675b4c033a03e019d01f00ce4bc006725dc03385a6019c2d300cde148066f0a40335dd6019aeea00cd0ba806685d403335b20199ad900cca28806651400331b1c0198d8d00cc38200661c1003300fc019807e00cbcf28065e794032d8ea0196c7500cb2eb00659758032b130019589800ca8e000654700032893c019449e00c9ef40064f7a003261bc01930de00c91d100648e840321f120190f8800c8496006424b00320530019029800c7e068063f030031eb1c018f58e00c77650063bb28031d054018e82800c70cf00638674031b65e018db2f00c6a5b806352dc0319ca4018ce5200c63e180631f0c031826a018c13500c5a190062d0c80315b96018adcb00c53a000629d00031281c018940e00c46c8006236400310e3e018871e00c402e80620174030f37201879b800c39ab0061cd58030d9c00186ce000c2ff100617f88030a53c018529e00c22b4806115a40307e080183f0400c15d98060aecc0303de00181ef000c0c40006062000302444018122000c05e180602f0c0300aee018057700bff81805ffc0c02ff13a017f89d00bf904805fc82002fd742017eba100bf297005f94b802fbdb8017dedb00be8f7005f47b802f96fc017cb7d00be288805f144402f7d50017bea600bdc11005ee08802f635c017b1ae00bd5bc805eade402f4ab4017a55a00bc918805e48c402f17860178bc300bbf96805dfcb402ee4e8017727200bb601805db00c02ecbb801765dc00bafc9805d7e4c02eb290017594800ba981005d4c0802e991e0174c8f00ba30e805d187002e7fba0173fdd00b9cae805ce57402e6610017330800b9666005cb33002e4d32017269900b9025805c812802e33e001719f000b89d3005c4e9402e1ae40170d7100b83a4805c1d2402e01ec01700f600b7d48005bea3c02de8ac016f45500b7705005bb82402dcf9c016e7ce00b70ce005b866c02db692016db4900b6a9b805b54dc02d9ddc016ceee00b5e27805af13402d6c7e016b63e00b57f5805abfac02d5332016a99900b51dd805a8eec02d3ae60169d7300b4b9f005a5cf802d2212016910700b457e005a2bf002cfd5a0167ead00b39388059c9c402cd8700166c3800b2fe700597f3802cb36c01659b500b29c280594e1002c9a820164d4100b239300591c9402c8212016410900b1a5c0058d2e002c5d3c0162e9e00b14378058a1bc02c44d2016226900b0e2e0058716c02c206e016103700b04f30058279802c07aa01603d400afeed8057f76802be330015f19600af5b48057ada402bcaac015e55500aef9d00577ce802bb25c015d92e00ae98680574c3402b99e4015ccf100ae38c00571c6002b8222015c11000add8e0056ec6c02b6a04015b50000ad77e8056bbf402b51ec015a8f600ad15600568aac02b39460159ca300acb5380565a9c02b15320158a9900ac256805612b402afd080157e8400abc640055e32002ae516015728b00ab6360055b1ac02ab4400155a2000aaa138055509802a848e015424700a9e2e0054f17002a6cfe015367e00a983d8054c1ec02a55720152ab900a92460054923002a3cd60151e6b00a8c39005461c802a25a401512d000a836400541b2002a01aa01500d500a7d6c0053eb60029ddd8014eeec00a74848053a424029c622014e31100a6e95005374a0029ae68014d73300a68aa8053455002996ea014cb7500a62d8005316c00297fba014bfdd00a5cf90052e7c402967d8014b3ec00a541a0052a0d00294494014a24a00a4e2c0052715c0292cc8014966400a4838805241c4029154a0148aa400a4255805212a8028fdbc0147ede00a3c850051e428028dada0146d6c00a33c600519e24028c316014618b00a2dd200516e90028abb401455d900a252c0051296002888de014446f00a1f450050fa28028718a01438c400a19890050cc480285a700142d3800a13bb80509ddc028435a01421ad00a0de700506f340282be401415f200a08200050410002809220140491009fc81004fe408027e6fa013f37c009f6d9804fb6c8027cfe6013e7f2009f117004f88b8027b8fc013dc7c009e882004f441002796b6013cb5b009dffc804effe4027747e013ba3f009da43004ed2140275dae013aed7009d48a004ea44c02746c2013a360009ceca004e764c0272f9c01397ce009c909004e484802718d40138c6a009c35f004e1af802701d801380ec009bac7004dd634026e0240137012009b525804da92c026bdc40135ee2009aca0004d6500026a736013539b009a70c004d385c0268518013428c0099e6a804cf3540266e6e013373700998d3804cc69c026581a0132c0d0099339004c99c802641ca01320e50098d85804c6c2c0262aca013156500987f1004c3f8002614840130a410098234804c11a4025fd7a012febd0097c85804be42c025e6a2012f35100976c7004bb634025d010012e8080097138004b89bc025b998012dccb0096b9a004b5cd0025a344012d1a20096603004b3014025820a012c1030095db7804aedbc0256bda012b5ed0095845004ac2280254af8012a57c0095022804a8114025352e0129a970094a8b004a54580251ef40128f7a00944f6804a27b002508b001284580093f788049fbc0024f2da012796d00937418049ba0c024d220012690f00931cd80498e6c024bc260125e130092c5b004962d8024a664012533200926d20049368c024901a012480d009215d00490ae80247ac40123d620091bec0048df6002464a0012324f00916648048b32402438de0121c6e0090b8780485c3c024236201211b1009061b004830d80240d5c01206ae009008900480448023f742011fba0008f5948047aca4023cb70011e5b8008f01a804780d0023b5a0011dacf008eaba004755d00239fda011cfed008e5280047293c0237f48011bfa4008dd0e8046e874023698a011b4c5008d7958046bcac02353f8011a9fb008d252004692900233e680119f33008ca48804652400231ec40118f61008c4f7804627bc023094401184a2008bf9a0045fcd0022e8fe011747d008b4ef0045a778022c9240116491008afa700457d38022b4220115a11008aa55004552a80229eee0114f77008a514804528a0022894c01144a50089fac8044fd6402274480113a240089a720044d3900225f0a0112f8500895270044a9340224a0401125020088fd800447ec002234f80111a7b0088a90804454840221ff60110ffb008855300442a940220aac011055600880038044001c021f59e010face0087ad40043d698021e0b6010f05b008758f8043ac7c021cbaa010e5d5008703e804381f4021b6a8010db530086b1b004358d8021a1c8010d0e400865ce80432e740218ca2010c651008608e8043047402177d2010bbe80085b470042da3802162de010b16f008562b8042b15c0214e08010a70400850ef0042877802139360109c990084bbc80425de4021247e010923f0084679804233c00210ff201087f8008417f80420bf8020fbd20107de90083c5f8041e2f0020dcf40106e7a00834a48041a524020bdca0105ee30082ccb00416658020a90e010548700827af00413d7802094840104a41008229e804114f40207fec0103ff60081d6f8040eb7c0206ba201035d1008186c0040c35c02057aa0102bd4008135f00409af8020437801021bc0080e3e804071f40202ec201017610080925004049280201a3a0100d1c008040a8040205402005de01002ef007ff03803ff81c01ff21000ff908007f9f3003fcf9801fdd4600feea3007f4cd803fa66c01fc91200fe489007efbb003f7dd401fb50e00fda87007eab5803f55ac01fa07400fd03a007e59a803f2cd401f8c2800fc614007e07b003f03d801f77fa00fbbfd007db6f803edb7401f63d000fb1e8007d678803eb3c401f4fb000fa7d8007d173003e8b9801f3b8800f9dc4007cc5d803e62e801f279600f93cb007c780003e3c0001f13b800f89dc007c275003e13a001eff5a00f7fac007bd4d003dea6801eeb8800f75c4007b867803dc33c01ed7d800f6bec007b384003d9c1c01ec47600f623a007ae96803d74b001eb07c00f583e007a9a4003d4d2001e9c8a00f4e44007a4c5003d262401e88f400f44790079fd3803cfe9c01e759000f3ac80079860803cc30401e57ce00f2be70079388803c9c4401e444c00f22260078e96803c74b401e306400f183200789b5003c4da401e1cec00f0e7600784b9003c25c801e094a00f04a50077fe6803bff3401df60000efafe0077b07003bd83801de20e00ef10700773be003b9df001dc51a00ee28d0076ef4003b77a001db22e00ed9170076a1c003b50e001d9ea800ecf540076543003b2a1801d8aec00ec575007604b803b025c01d772c00ebb960075b6f803adb7c01d643400eb21a00756b2803ab59001d50da00ea86d00751bf003a8df801d3d8c00e9ec40074d0e003a687001d2ab800e955b007482a803a415001d173400e8b9a0074361003a1b0801d03b400e81d90073e898039f44801cf07200e7838007399a8039ccd401cdcde00e6e6e00734c20039a61001cc98800e64c400730040039801c01cb68000e5b400072b5500395aa801ca3d000e51e8007268f8039347c01c90d400e486a0071f830038fc1801c748a00e3a450071ac78038d63c01c619600e30cb00715f18038af8c01c44ce00e22670070ed38038769801c31b400e18d90070a028038501401c1e6e00e0f37007054780382a3801c0bc000e05e000700a78038053c01bf98a00dfcc5006fbee0037df7001be64200df321006f7430037ba1801bd38600de9c2006f296803794b401bc19000de0c8006ee0d8037706c01baec800dd764006e95b00374ad001b9c1a00dce0c006e4c90037264401b896c00dc4b6006e0130037009401b76dc00dbb6e006db580036dac001b646a00db234006d6c48036b62001b520800da904006d21a803690d401b364200d9b20006cb4a80365a5401b1a8000d8d40006c44d0036226801b081e00d840f006bfb58035fda801af5ba00d7adc006bb280035d94001ae3c400d71e2006b69f8035b4fc01ac7ea00d63f5006afa880357d4001ab5c000d5ae0006ab17003558b801aa31c00d518e006a6820035340c01a90b600d485b006a1e480350f2001a7e8600d3f430069d590034eac801a6c5600d362b00698d38034c69801a5a1a00d2d0d006943d8034a1ec01a481800d240c0068fca80347e5401a363a00d1b1c0068b4c00345a6001a249a00d124c00686d9003436c801a128600d0943006826f8034137c01a00e800d00740067dee8033ef74019ee7a00cf73b00679580033cabc019dc8e00cee4600674f20033a78c019ca8400ce5420067055003382a8019b86e00cdc370066bf480335fa0019a6de00cd36e006677e80333bf401994de00cca6d00663078033183c019833600cc19b0065ea48032f52001971a400cb8d20065a3b0032d1d80195ff400caff900655c98032ae4c0194e5400ca72a006514b80328a5c0193c9200c9e480064ce800326740019224400c9122006465e803232f401910a600c885200641e600320f28018ff5a00c7fad0063da60031ed2c018ee0a00c770500639438031ca1c018dcb000c6e5800634f48031a7a4018cb1400c658900630a700318538018ba1000c5d080062c4d80316268018a84000c542000627e480313f2401896a400c4b50006237f00311bf8018852a00c42950061f2a8030f95001873f200c39f90061ac80030d63c018625800c312b00614440030a21c01848b400c245a006101a803080d401837e600c1bf30060bd600305eb001826a000c1350006077080303b84018153200c0a99006030c00301860018036600c01b3005feca802ff654017ea3800bf51c005f85b002fc2d4017d8e600bec73005f418002fa0bc017bf3400bdf9a005eda6802f6d2c017ae7200bd739005e976802f4bb40179d4600bcea3005e525002f29280178bde00bc5ef005e0e0002f07000177b1e00bbd8f005dcb7802ee5bc0176a3200bb519005d882802ec41401759fe00bacfe005d46e802ea374017495a00ba4ac005d047802e823c017384c00b9c26005cbfb802e5fd8017276e00b93b7005c7c0002e3e0001716ce00b8b67005c39b802e1cdc01705d800b82ec005bf53802dfa9c016f53a00b7a9c005bb4c802dda64016e48800b7244005b715002db8a4016d3be00b69df005b2db002d96d4016c2e400b6172005aeae802d7574016b21a00b590d005aa87802d543c016a1da00b50ec005a669002d3344016915e00b48af005a24d002d126801680ba00b405d0059e2d002cf168016707c00b383d0059a0d802cd06c016601000b300800595e7002caf380164f1e00b278e00591bc002c8de00163ebe00b1f5f0058da8802c6d440162ea000b1750005899c002c4ce00161e9a00b0f4b0058595802c2cac0160e4000b0720005817d802c0be8015fdb600afedb0057d4e802bea74015ed2000af690005794a002bca4c015dd4800aeea4005753f802ba9fc015ccc600ae6630057126002b8930015bc8400ade420056d28002b6940015aca400ad6520056920002b49000159c3400ace1a005650f002b28780158c5200ac6290056106002b08300157bbe00abdde0055cf1802ae78c0156b8600ab5c300554ff002aa7f80154c2400aa6120055109002a88480153c2000a9e100054d20802a69040152c3c00a961e0054922802a49140151cb400a8e59005452c802a29640150c8e00a86470054129002a0948014fcb000a7e580053d3e8029e9f4014ed1200a768900539428029ca14014dd1800a6e8c005353c0029a9dc014ccfe00a667f005314780298a3c014bd3600a5e9b0052d5780296abc014ad7e00a56bf005297c00294be00149e1e00a4f0f005258680292c300148e4c00a4726005219800290cc00147ede00a3f6e0051dcb8028ee5c0146f0000a378000519d80028cec00145fa600a2fd300516000028b000014504400a282200512228028911401440b600a205b0050e3e002871f0014312000a188f0050a508028527c014216a00a10b4005066b8028335c014122800a09140050298802814c001402e000a0170004fed60027f6b0013f374009f9ba004faf08027d784013e434009f219004f7230027b918013d4bc009ea5e004f32b8027995c013c4f0009e277004ef4a00277a50013b59e009dacd004eb7300275b98013a63e009d31f004e79b80273cdc013972e009cb96004e3dc80271edc01387ae009c3d7004dffd8026ffec0137866009bc32004dc390026e1c80136922009b490004d8740026c3a00135a12009ad09004d49d0026a4e40134a8e009a547004d0bc802685e00133b980099dcc004cd080026683c0132cfc009967e004c95f80264afc0131de80098ef4004c58a00262c500130eee0098777004c1c580260e2c012ffbc0097fdd004be328025f194012f12a0097895004b88f8025c47c012daec0096d74004b4dc8025a6e4012cc060096603004b11e802588f4012bcf20095e78004ad6480256b24012ae5c009572e004a9b700254db40129f5a0094fad004a5f580252fac012909a009484c004a24a0025125001281f000940f80049eaf8024f57c012736800939b40049b080024d83c01264ac0093256004975b0024bad8012563c0092b1d00493a900249d48012476600923b200490068024803401239420091ca10048c6c002463600122a46009152300488c18024460c0121bc00090de00048528802429440120d7000906b8004818880240c44011fec4008ff620047ddd0023eee8011f00c008f8060047a360023d1b0011e1de008f0ef00476a58023b52c011d342008e9a1004730f80239878011c534008e2990046f8d80237c6c011b708008db840046c0080236004011a940008d49f0046899002344c80119b14008cd8a0046511802328880118cae008c657004616b00230b580117eb8008bf5c0045ddc8022eee0011705e008b82f0045a558022d2ac0116254008b12900456d88022b6c00115420008aa10004534880229a440114610008a3080044fa600227d3001137700089bb80044c30802261840112a02008950100448b6802245b40111bf40088dfa004453e002229f00110dda00886ed00441b680220db4010ffe20087ff10043e3e8021f1f4010f1e600878f30043ab78021d5bc010e3be00871df004373a0021b9d0010d5f00086af700433b500219da8010c7fe00863ff004305000218280010ba420085d210042cdd802166e8010ac440085621004294880214a440109e360084f1b00424288021214401089c400844e100420ac0021055c0107bb60083dd90041d2e0020e9700106dee00836f700419cc8020ce64010606a008303500416720020b390010534e00829a6004131e002098f001045aa00822d50040fc400207e20010381e0081c0f0040c57002062b80102abe008155f00408f18020478c0101d2e0080e9700405a280202d140100fae00807d6004022800201140010024c0080126003fee0001ff70000ff4f8007fa7c003fb80001fdc0000fe736007f39b003f820001fc10000fd9c2007ece0003f4c3801fa61800fcc74007e63a003f182001f8c1000fbf62007dfb1003ec7f801f63fc00fabbc007d5de003e944001f4a2000f9e58007cf2c003e60a001f305000f91a6007c8d2003e2d2001f169000f847c007c23e003df8f801efc7c00f778a007bbc5003dc2e801ee17000f6a0c007b506003d8dc801ec6e400f5ca0007ae4f003d58a001eac4c00f4fca007a7e5003d23a001e91d000f423a007a11d003ceeb001e775800f353a0079a9d003cbb4001e5da000f28920079449003c883801e441800f1b480078da4003c532001e299000f0e58007872c003c1f3001e0f9800f016000780b0003bec2801df61400ef4940077a4a003bb88001ddc4000ee7b800773db003b852801dc29000edad80076d6c003b513801da89800ecdee00766f6003b1e0001d8f0000ec15c00760ad003aebd801d75ec00eb4c60075a63003ab8a001d5c4c00ea7b000753d8003a84e001d427000e9b420074da1003a53b801d29d800e8e7c007473e003a218001d10c000e7bde0073dee0039d53801cea9c00e6f3c007379e0039a43801cd21c00e62c80073164003971f001cb8f800e56540072b290039405801ca02c00e4a0000724ff00390ed801c876800e3d720071eb90038dc5801c6e2c00e3098007184c0038aa3801c551c00e244000712200038795001c3ca800e18240070c11003847d001c23e800e0bb800705da0038156801c0ab000dfef4006ff7a0037e28001bf13c00df2d4006f9690037b2e001bd97000de64e006f327003780b801bc05800dda14006ed0a00374f6001ba7ac00dcdb2006e6d900371f1001b8f8800dc1c4006e0e20036eee001b777000db5c6006dae30036bf0001b5f7c00da9b2006d4d900368f3001b479800d9d8c006cec600365e5001b2f2800d916a006c8b500362da001b16c800d8562006c2b10035fe4001aff2000d7950006bca70035cd0001ae68000d6d2e006b69700359cf801ace7c00d6100006b08000356c0801ab60400d54be006aa5f00353b6001a9db000d4904006a48200350b3801a859c00d3cd40069e6a0034dba001a6dd000d310a00698850034ab9001a55c400d2506006928300347cc001a3e6000d195e0068caf00344e6001a273000d0da000686d000341dc001a0ee000d017600680ba0033ef10019f78800cf5f40067afa0033c170019e0b800cea12006750900339160019c8b000cde600066f3000336158019b0ac00cd254006692a003331d801998ec00cc67e006633f003303e001981f000cbaf00065d780032d4000196a0000caf3a006579d0032a610019530400ca39400651ca003276b80193b5c00c98020064c01003248a0019245000c8c58006462c003219600190cb000c807c006403e0031eae8018f57400c74e60063a730031bd48018dea400c699600634cb00319000018c80000c5e6c0062f3600316290018b14400c52ce0062967003134700189a3800c476800623b4003106f8018837c00c3be80061df40030d9200186c9000c30a200618510030ab7001855b400c254a00612a500307df00183ef400c19f60060cfb003051a001828d000c0eb8006075c003024a8018125000c03a800601d4002ff800017fc0000bf824005fc12002fca98017e54c00bed16005f68b002f9db8017ced800be226005f113002f7230017b91800bd6fc005eb7e002f45c8017a2e000bcbb8005e5db002f02c8017816400bbb16005dd8b002ed5500176aa800bafb6005d7db002ea98001754c000ba48c005d246002e7b300173d9800b992e005cc97002e4ef0017277800b8e0c005c706002e219801710cc00b831a005c18d002df6a0016fb5000b7838005bc1c002dcaa8016e55400b6d3a005b69d002d9f10016cf8400b6298005b14b002d7348016b9a400b5772005abb8002d47f0016a3f400b4c4c005a626002d1ba00168dd000b419a005a0cd002cefe001677f000b369e0059b4f002cc4e8016627400b2bae00595d7002c9a180164d0c00b210a0059085002c6e10016370400b16100058b07002c42b0016215800b0b0c0058586002c16900160b4800b00060058003002beaa8015f55400af54a0057aa5002bc020015e01000aeacc0057566002b94d0015ca6800ae016005700b002b6a58015b52c00ad5040056a82002b3ee80159f7400aca400056520002b138001589bc00abf780055fbc002ae878015743c00ab4a80055a54002abda00155ed000aaa1a005550d002a92e8015497000a9f440054fa2002a674801533a400a945e0054a2e002a3bf80151dfc00a89b800544dc002a1210015090400a7f6c0053fb50029e820014f41000a74d60053a6b0029be70014df3800a6a400053520002993a8014c9d400a5f9e0052fcf002969c0014b4e000a555a0052aad00294198014a0cc00a4b320052599002918880148c4000a40e400520720028ee80014774000a36620051b310028c5c001462e000a2be600515f3002899a00144ccc00a218600510c2002870e0014387000a17200050b8f0028474001423a000a0ca6005065300281db80140edc00a022400501110027f490013fa44009f7de004fbee0027cc08013e604009ede2004f6f00027a3f0013d1f8009e3ec004f1f600277bf0013bdf8009d9e8004ecf4002753f8013a9fc009cfae004e7d600272a600139524009c59e004e2cf002702000138100009bb60004ddb00026d9100136c88009b140004d8a00026b15801358ac009a732004d3990026887001344380099d1a004ce8d0026602001330100099332004c999002639100131c880098946004c4a30026108801308400097f2c004bf960025e840012f420009750e004ba850025c0c0012e0600096b28004b59400259900012cc800096164004b0b2002571e8012b8f4009576c004abb600254950012a4a40094d64004a6b200250df001286f80093e6e0049f370024e4c0012725c00934620049a310024bda00125ed00092a520049528002495600124ab0009209c004904e00246fc801237e400917000048b80002448a001224500090d3a004869c0024216801210b4009039000481c80023fb70011fdb0008f9ca0047ce50023d430011ea18008f02a00478140023ad60011d6b0008e68c004734600238738011c398008dcda0046e6d002360a8011b050008d33c004699e00233a580119d2c008c9c800464e3002314700118a38008c04200460210022ee600117730008b6cc0045b660022c7f801163f8008ad3e004569f0022a1a801150d4008a38600451c300227b880113dc40089a360044d1b002254f80112a780089086004484200222fb801117dc0088716004438b002209b001104d80087da40043ed20021e3d8010f1ec00873de00439ef0021bc78010de3c0086a7c004353e00219768010cbb0008613e004309f002171f8010b8fc00857a40042bd200214b68010a5b40084e38004271b0021269001093440084514004228a002100b8010805c0083bd00041de80020dcc80106e64008327000419380020b7200105b8c008293c004149e0020926001049300081ff20040ff800206e20010371000816d60040b6b002048a001024500080d8000406bf00202478010123800804880040244001ffed800fff6c007fb44003fda1001fdb5000feda4007f23e003f91f001fb72000fdb90007e910003f488001f91d800fc8ec007dfe2003eff1001f6d3000fb694007d6aa003eb55001f495800fa4ac007cda0003e6d0001f246000f9230007c49a003e24d001efff800f7ffc007bb84003ddc2001edcc800f6e64007b2e4003d971001eb92800f5c94007a9ee003d4f7001e966000f4b2c007a128003d093001e736800f39ac0079866003cc33001e501800f280c0078fa0003c7d0001e2cc000f165c0078698003c34c001e087000f04380077d86003bec3001de51800ef28800774ea003ba75001dc11800ee08c0076bfe003b5ff001d9e5000ecf28007630e003b186001d7a3800ebd1c0075a22003ad10001d575800eabac0075170003a8b8001d333800e99980074874003a439001d100000e88000073fba0039fdd001ced6800e76b4007371e0039b8f001ccb6800e65b40072eac0039756001ca99800e54cc00725f200392f9001c869800e434c0071da20038ed1001c650800e328400715120038a89001c425000e21280070c020038601001c1f1000e0f84007036800381b4001bfcb000dfe58006fb020037d81001bdba000dedd0006f2b20037959001bb99800ddccc006e9cc00374e6001b95c800dcae4006e11e003708f001b731000db988006d8ae0036c56001b519000da8c8006d034003681a001b305800d9824006c7d600363eb001b0f2000d8790006bfb20035fd9001aee6000d7730006b7960035bcb001acea800d674c006af7c00357be001aaca000d5650006a72c0035395001a8bd800d45ec0069ede0034f6f001a6ae800d357400696980034b4c001a49e000d24f00068e54003472a001a294800d14a4006863a003431d001a07c000d03dc0067da80033ed40019e5d800cf2ec00675680033ab40019c4e800ce2740066d4a00336a40019a3f800cd1f800664f000332780019827800cc13c0065ca20032e510019622000cb10c00654780032a3c001941c000ca0dc0064c8000326400019215800c90a8006444e0032227001901a800c80d00063c500031e280018e15800c70ac00634720031a390018c18000c60c00062c5200316290018a13800c5098006246a00312350018815000c40a80061c940030e4a001861f800c30f800614480030a23001841b800c20d40060c660030633001820f800c107c006047c003023e001802a800c0154005fcb2002fe580017e2e800bf170005f4c6002fa620017c2f800be174005ed0e002f6860017a45800bd22c005e534002f29a0017854800bc2a4005dd64002eeb2001766b000bb358005d5a8002ead40017479800ba3c8005ce0e002e7070017290000b9480005c67c002e33d00170a0800b8504005bea4002df510016eb5800b75ac005b700002db7f0016ccc000b6660005af2c002d7960016ad2000b5690005a7ac002d3d600168f8000b47bc005a024002d0120016710800b38840059888002cc44001652f800b297c00590e4002c871001633b800b19dc005892a002c4950016160000b0b000058188002c0c40015f6f000afb780057a26002bd130015d8a800aec500057262002b92f0015bad000add680056afe002b57e00159dc800acee400563e2002b1f00015810000ac0800055c8c002ae46001563e800ab1f40055560002aab00015468800aa3440054e28002a7140015291800a948c0054690002a34800150c1800a86080053f4c0029fa60014eec800a776400537f60029bfb0014d23800a691800530d4002986a0014b40800a5a04005296200294b0001496f800a4b7c0052220002911000147a7800a3d380051af40028d7a00145d7000a2eb800513d600289eb0014410800a20840050ca20028651001423d800a11ec005058200282c00014083800a041c004fe580027f2c0013eae8009f574004f7220027b8f0013ce98009e74c004f02600278120013b2d0009d968004e914002748900139638009cb1c004e20e0027107001379e0009bcf0004db2a0026d9500135e28009af14004d3e400269f100134230009a118004cd06002668300132678009933c004c61200263090013097000984b8004bef80025f7b0012ed8000976c0004b7dc0025bee0012d18800968c4004b0b000258580012b4a80095a54004a9bc00254de001299980094cc8004a314002518900127f400093fa00049c620024e30001264b0009325800495d80024aec0012494800924a40048eee002477600122e8800917400048814002440900121230009091800480e600240730011f5f0008faf80047a220023d110011db30008ed98004737e00239bf0011c120008e0900046cfa002367a0011a720008d38c0046698002334b00118d08008c6840045ff20022ff9001172c0008b960004594a0022ca400115838008ac1c0045290002294800113dd80089eec0044c320022619001123d000891e800445a800222d400110938008849c0043f260021f930010ef5000877a8004386a0021c340010d3d800869ec00431ae00218d70010b9b80085cd80042b2600215930010a008008500400424be002125f0010853000842980041df80020efc00106ad0008356800417a20020bd1001052d8008296c004116a00208b5001039300081c940040b1e002058f00101ff80080ff800404d00020268001006e80080374003febc001ff5e000fedb0007f6d8003f868001fc34000fd578007eab8003f232001f919000fbc30007de18003ebd2001f5e9000fa3a8007d1d4003e5be001f2dd000f8a38007c51c003dfa4001efd2000f7258007b928003d9b0001ecd8000f5b08007ad84003d368001e9b4000f40c0007a05c003cd42001e6a1000f28e0007946c003c75a001e3ac000f10500078828003c0fe001e07d000ef7380077b9c003badc001dd6e000edf700076fb8003b4de001da6f000ec7e800763f4003aee4001d772000eaea80075754003a8aa001d455000e96b80074b54003a2ac001d156000e7de80073ef40039c54001ce2a000e659800732cc0039644001cb21000e4d0000726780039078001c83c000e35b80071ad80038a66001c532000e1e280070f140038488001c244000e063800703180037e92001bf49000def20006f79000378ce001bc67000dd7c0006ebdc0037312001b989000dc080006e0400036d2e001b697000da938006d4980036766001b3b3000d92e0006c97000361e4001b0f2000d7c00006be000035bf0001adf8000d64c8006b2640035684001ab41000d4e70006a73800350cc001a866000d38300069c180034b18001a58c000d2068006902c0034560001a2b0000d09e000684f00033f920019fc9000cf2f8006797c00339e00019cf0000cdc580066e2c00334360019a1b000cc5f000662f80032ea80019754000cafd000657e800329220019491000c98900064c48003238e00191c7000c832000641900031dfa0018efc000c6c200063610003184e0018c27000c55580062aac0031276001893b000c3f080061f840030d0c0018684000c28900061444003077200183b8000c1220006090c00301d400180ea000bfc78005fe3c002fc7c0017e3e000be6e0005f36c002f6f00017b78000bd158005e8ac002f1aa00178d5000bbbf0005ddf8002ec4e0017627000ba610005d308002e7020017381000b9140005c89c002e19200170c8000b7b78005bdbc002dc240016e11000b6610005b308002d6ba0016b5d000b5090005a848002d1a400168d2000b3cd00059e68002cc9e001664f000b28080059400002c74400163a2000b12300058918002c1e600160f3000afd400057ea0002bcda0015e6d000ae9200057490002b7bc0015bdd000ad4d00056a68002b2920015948000ac0200056010002ad7a00156bd000aabe000555f0002a85c001542d000a97400054b9c002a36200151b1000a836800541b00029e400014f20000a6f7000537b800299540014caa000a5b680052db0002945a0014a2d000a479000523c40028f4800147a4000a33e000519f00028a820014540000a2058005102c002858600142c3000a0bb800505dc0028096001404b0009f928004fc940027bc60013de30009e4c8004f26400276e00013b700009d190004e8c400271e200138f10009bd60004deac0026d0e00136860009a9c8004d4e400267f800133fb000996d0004cb60002633c001319e000983b8004c1dc0025e940012f4a00097108004b88000259fc0012cfe00095e68004af3000255600012aaf00094b10004a588002506c0012834000938380049c1c0024bca00125e4000925c800492e0002471c001238e0009135000489a80024274001213a0009000800480040023da20011ed10008ed4800476a400238de0011c6f0008dac00046d60002347e0011a3f0008c96000464ac002302200118100008b7a80045bd00022b8800115c40008a5080045284002272e0011397000894100044a08002229a001114d000880d000440680021e2c0010f1600086f4000437a000219b40010cda00085d900042ec400214f40010a7a00084ae0004257000210540010828000838300041c180020bc800105e4000826f8004137c002076800103b4000814d00040a68002030400101820008034800401a4001fe78000ff3c0007f038003f81c001f9be000fcdf0007ddf0003eef8001f53a000fa9d0007cc08003e604001f0d6000f86b0007bb28003dd94001eccc000f6660007aa78003d53c001e87c000f43d000799d0003cce4001e422000f211000787b8003c3dc001dfce000efe700077758003bbac001dba8000edd3000765e8003b2f4001d74e000eba700075518003aa8c001d344000e9a2000744c8003a264001cf38000e79b000734700039a38001caea000e574000723e800391f0001c6fe000e37f0007139800389c8001c2f8000e17c000703e800381f4001beec000df760006f338003799c001baec000dd760006e2e80037174001b6a8000db540006d298003694c001b2a4000d9520006c2080036104001ae6c000d7360006b1a800358d4001aa98000d54c0006a2280035114001a690000d34700069278003493c001a2ae000d156000682d8003416c0019e94000cf4a0006730800339840019ab8000cd5c0006635800331ac00196c8000cb64000653e800329f000192f4000c97a000643d800321e80018ee8000c774000633d800319ec0018b02000c5810006244800312240018738000c39c000614d80030a6c0018366000c1b20006057800302bc0017f96000bfcb0005f6a0002fb500017bc6000bde30005e7b0002f3d8001781e000bc0f0005d898002ec4c0017430000ba170005c988002e4c40017090000b8480005baf8002dd780016cd4000b66a0005ac58002d62c0016956000b4ab00059df8002cefc00165ae000b2d700058ef0002c77800161dc000b0ee000580e8002c0740015e40000af20000571c8002b8e00015aa0000ad50000563a8002b1d4001572e000ab97000555a8002aad000153a8000a9d400054700002a37c0014ff2000a7f8000539300029c980014c94000a64a00052ba000295d00014922000a49100051db00028ed800145b4000a2da0005100000288000014232000a118000501b800280d80013eac0009f550004f35000279a80013b220009d910004e600002730000137b40009bda0004d7e80026bf400134420009a210004ca68002653400130e200098710004bc880025e440012d6400096b20004aef000257780012a0800095040004a230002511800126e60009373000494e00024a7000123a400091d20004879000243c80012066000903300047bb80023ddc0011d540008eaa00046e20002371000119f20008cf90004615000230a800116d40008b6a000455800022ac000113c600089e200044918002248c00110ba000885d00043cb80021e5c0010d7a00086bc00042fe800217f40010a7a000853d000424500021228001075800083ab000417480020ba4001044e000822600040b300020598001014000080a00003ff78001ffbc000fe5a0007f2d0003f2c0001f960000fb220007d900003e678001f334000f8320007c190003dac0001ed60000f5100007a880003cf10001e788000f22c00079150003c338001e19c000ef8400077c20003b820001dc10000ec8e00076470003ac00001d5f8000e99600074cb0003a088001d03c000e6c0000735f000394f8001ca7c000e3d400071e8000389a8001c4d4000e0e2000707100037e20001bf0c000de120006f0900037280001b93c000db160006d8b000366e0001b370000d8620006c3100035be0001adf0000d5920006ac9000350f0001a874000d2f4000697a00034600001a2fc000d022000680f00033b480019da4000cd8200066c100033098001984c000cade000656f000326480019324000c858000642c00031be80018df4000c59e00062cf000310f8001887c000c30a0006185000306a80018350000c06400060320002fbf00017df8000bdb00005ed70002f1e000178ec000bb140005d890002e7300017398000b8720005c390002dc780016e3c000b5ec0005af60002d2e0001696c000b38600059c30002c8e80016474000b0f6000587b0002bea00015f50000ae7200057390002b4380015a1c000abc600055e30002a9d000154e8000a94c00054a60002a038001501c000a6f00005378000297380014b98000a490000524800028d5000146a8000a2280005114000283f800141fc0009fc20004fe100027a500013d240009d600004eb00002710800138840009af60004d7b000266e8001337400098980004c4c00025da00012ecc00096220004b11000254080012a0400093d600049eb00024b28001259400091c200048e10002422000121100008f6800047b3000239500011ca80008d34000469a000230a000118500008b18000458c00022840001141c00088e2000447100021ed00010f6800086aa0004355000216580010b2c0008488000424300020e18001070c000826200041310002057000102b4000805200040290001fcf8000fe7c0007e400003f200001f480000fa3c0007c180003e0b0001ec70000f6380007a060003d030001e3a0000f1d000077ee0003bf70001dbb0000edd400075fe0003aff0001d3f0000e9f800074000003a000001cbe0000e5f0000721000039080001c4b0000e2580007038000381b0001bd08000de840006e3c000371e0001b560000dab00006c54000362a0001ad38000d69c0006a4e00035270001a5c8000d2e40006872000343900019df0000cef4000667e000333f000195e8000caf4000648a000324500018eb8000c75c00062c0000316000018770000c3b800060f0000307800018028000c0100005f200002f90000178a0000bc4c0005d4e0002ea7000171c0000b8e00005b8e0002dc600016ad8000b56c00059ba0002cdc000163f0000b1f800058260002c1300015d70000aeb8000567c0002b3d000156d0000ab6800054e00002a7000014f70000a7b800052fe000297e00014848000a424000513c000289e00014190000a0c80004f8000027bf00013ad00009d680004dec00026f6000134600009a300004c64000263200012e18000970c0004aae0002557000127a800093d4000493a000249d000121b000090d800047b200023d900011bb80008dd800046300002317000116000008b0000044bc000225e000110480008824000434c00021a600010a50000852800041ba00020dd000104500008228000405e000202f0000fe600007f300003ee40001f720000f8c80007c640003d800001ec00000f2f8000797c0003bfc0001dfe0000ed4000076a00003a8e0001d470000e78800073c400039420001ca10000e228000711000037ca0001be50000dc700006e3800036700001b380000d6f00006b78000351e0001a8f0000d1100006888000339600019ca0000cbe800065f40003256000192b0000c6e8000637000030fc000187e0000c18000060bc0002fae00017d60000bc700005e380002e74000173a0000b7480005ba40002d36000169b0000b25000059280002c1a000160c0000ae0000056fc0002b0200015810000aa0000054fc00029e800014f40000a4e8000527000028b000014580000a0400005020000278a00013c500009c000004dfc00026660001333000097a00004bd0000257000012b80000938000049bc000245a000122d00008f8800047c4000235200011a900008ac8000456400022260001112000086b000043580002112000108900008218000410c0002012000100900007e280003f140001f080000f8400007aa00003d500001e300000f18000076b00003b580001d3a0000e9d000072d800039640001c420000e2100006f0800037840001b540000da900006b6800035b40001a760000d3b0000680000033fc00019820000cc100006478000323c00018b00000c5800006138000309c00017e40000bf200005dd80002eec00017060000b8300005a480002d2400016240000b12000056f80002b7c00015660000ab3000054380002a1800014b00000a5800005110000288400013de00009ef00004e200002710000131e000098f00004ae800025740001262000093100004818000240c00011a000008d000004530000229800010ee000087700004218000210c0001022000081100003f080001f800000f5a00007ad00003c000001e000000eb20000759000039680001cb40000e1c000070d000036f80001b780000d7200006b9000034980001a4c0000cd000006680000322800019140000c42000062000002f9000017c80000b8a00005c500002d18000168c0000af6000057b00002ab000015580000a64000053200002860000143000009e000004ef000026300001318000093a000049d000023d800011ec00008ac0000456000021f800010f8000084a000042500002018000100800007c800003e400001e780000f38000076800003b400001ca80000e5400006e8000037400001ae80000d74000067e000033f000019200000c9000006100000308000017600000bb000005a800002d4000015d00000ae8000054800002a4000014700000a3800004ee0000277000012e80000974000047c000023e0000116000008b00000434000021a00001008000080400003d800001ec00000ec00000760000039200001c800000d6800006b0000032c000019600000c20000061000002e0000016f00000ae0000057000002920000149000009d000004e8000024e000012700000898000044c000020e0000107000007c000003e000001d800000ec000006d80000368000019600000ca000005d000002e8000015e00000af000004f8000027c0000126000009300000450000022400001060000083000003b000001d800000d6000006a00000300000018000000aa000005500000260000013000000860000043000001b800000dc0000060000003000000138000009c000003e000001f000000b000000540000024000001200000058000002c000000a000000500000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+52)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8345a03dcbef00f62adf03d496580f4209203cc70d00f217ac03c44bbc0f00e3303bc27a80ee05d603b405b40ebfcc103abe08c0e9f3dd03a3bc5c0e7eabd039b97e00e5e1e70393749c0e3d86c038b4f740e1cf8303832bd80dfc6f0037b059c0ddbcbe0372e3fc0dbb53d036ac4dc0d9acfc0362a4e00d7a548035a82a40d59d0d035262a40d393cf034a40600d18c3a03421e400cf8408033a002c0cd7bba0331de840cb73910329c0540c96b2e03219b080c762d103197c9c0c55abc03115c880c3526e03093e680c14ba703011e480bf431b02f8fc9c0bd3b8802f0de080bb33b502e8beb80b92b9602e09e740b723b402d880680b51c1702d063100b314d202c842840b10c9c02c023900af056202b809800acff1a02aff0200aaf82d02a7d3500a8f17b029fb9640a6eb5c0297a24c0a4e545028f86500a2de2d02876ec40a0d896027f57a009ed2b202773f1009ccbfd026f23d009ac66502670de4098c063025ef514096ba8a0256de8c094b3ed024ec55c092aed10246b120090a9a0023e985408ea3660236803408c9d5b022e6a6008a98c8022656880889261021e43ac0868eaf0216338c0848b12020e21d0082860802060bc8080804501fdf8ac07e7c8d01f5e93407c776d01edd6f407a738801e5c520078709501ddb9c00766c7a01d5ab4c07468cd01cd9e08072653e01c58e50070624a01bd81c406e5f1701b578ec06c5d6d01ad6e1806a596b01a5606c068569e019d53a406653ea01954b44064514c018d3f380624faf018538d00604d94017d337405e4c2b01752b2805c4a6b016d276005a499d016522400584780015d1be8056472801551bd00544746014d1ccc0524689014519bc0504688013d1a5c04e46fd01351a4004c474c012d1fe804a48a501252118048485c011d25e40464a1401152bd80444c3a010d34b40424df101053b000404fa700fd44d003e529e00f54fe803c55ff00ed606003a5a1f00e572a40385e8900dd809803662b500d59158034665300cda3dc0326bcf00c5ba5003071e100bdd14002e771400b5e5a002c7cdb00adfe2c02a834600a61ae00288bad009e3dac02693d7009661880249d3e008e857c022a6040086ab5c020b0a0007ed6e401ebbbc0077087801cc8b5006f3c3c01ad554006770b0018e35d005fac1c016f2f50057ef38015048c005036640131706004885b00112bab0040d98000f41f20039374c00d5a810031a0cc00b7687002a1340009944d002293bc007b6a5001b2900005de8d0013c1bc003ffb9000c2db80021370000455140000000 30
private def pos := unpack 0x15d4ae9574aba55d2ae9574aba55d2ae9574aba55d2ae9574aba15d0ae85742ba15d0ae85742ba15d0ae85742ba15d0ae85742ba15d0ae8573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab995caae5572ab955caae55722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c6ae3571ab8d5c6ae25712b895c4ae25712b895c4ae25712b855c2adf56fab7d5beade56f2b795bcade56dab6d5b6adb56d2b695b2ad856c2b615aead556a2b515a2ad05672b35598acb565ab21588ac35602af556cab5559aac1556aa8553aa99542a9b54b2a4d51aa8954229f14eaa6e534a9914b8a55527a90d474a30515a87542aa0b50127d93d09d74e226cd34298f4bd259d2a893f49424491f68e3464a2c112087242b20e102c7f53e99eb4f1276139d1c34db86ac33e191cc225d82cd1564a2a4cb23d908877e34d1618828000 13

private def fits (j : ℕ) :=
  let e := edge j
  let t := pos j
  let b := pos (j+1)
  decide (t ≤ b ∧ boundary (j+1) = boundary j + window e 400000) &&
    (List.range (b-t)).all fun u =>
      let i := t+u
      let x := arg i
      decide (e ≤ x ∧ x ≤ edge (j+1) ∧ val i = boundary j + window e (x-e))

private def Result (j : ℕ) := count (edge j) = boundary j ∧
    ∀ i < pos j, count (arg i) = val i

private theorem start : Result 0 := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  have e : pos 0 = 0 := by decide +kernel
  omega

private lemma advance {j : ℕ} (h : Result j) (ok : fits j = true) : Result (j+1) := by
  have inc : edge (j+1)-edge j = 400000 := by unfold edge; omega
  have rhs : edge j ≤ edge (j+1) := by unfold edge; omega
  have slice (x : ℕ) (l : edge j ≤ x) (u : x ≤ edge (j+1)) :
      count x = boundary j + window (edge j) (x-edge j) := by
    have ht := shift (a:=edge j) (n:=x-edge j) (by omega)
    rw [Nat.add_sub_of_le l,h.1] at ht
    exact ht
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hl,hs⟩,hv⟩ := ok
  constructor
  · have f := slice _ rhs le_rfl
    rw [inc] at f
    exact f.trans hs.symm
  intro i hi
  by_cases li : i < pos j
  · exact h.2 i li
  have h1 := hv (i-pos j) (List.mem_range.mpr (by clear * - hi li; omega))
  rw [Nat.add_sub_of_le (le_of_not_gt li)] at h1
  obtain ⟨lx,ux,heq⟩ := h1
  exact (slice (arg i) lx ux).trans heq.symm

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem compiled : Result 248 := by
  have h := start
  have h : Result 1 := advance h (by decide +kernel)
  have h : Result 2 := advance h (by decide +kernel)
  have h : Result 3 := advance h (by decide +kernel)
  have h : Result 4 := advance h (by decide +kernel)
  have h : Result 5 := advance h (by decide +kernel)
  have h : Result 6 := advance h (by decide +kernel)
  have h : Result 7 := advance h (by decide +kernel)
  have h : Result 8 := advance h (by decide +kernel)
  have h : Result 9 := advance h (by decide +kernel)
  have h : Result 10 := advance h (by decide +kernel)
  have h : Result 11 := advance h (by decide +kernel)
  have h : Result 12 := advance h (by decide +kernel)
  have h : Result 13 := advance h (by decide +kernel)
  have h : Result 14 := advance h (by decide +kernel)
  have h : Result 15 := advance h (by decide +kernel)
  have h : Result 16 := advance h (by decide +kernel)
  have h : Result 17 := advance h (by decide +kernel)
  have h : Result 18 := advance h (by decide +kernel)
  have h : Result 19 := advance h (by decide +kernel)
  have h : Result 20 := advance h (by decide +kernel)
  have h : Result 21 := advance h (by decide +kernel)
  have h : Result 22 := advance h (by decide +kernel)
  have h : Result 23 := advance h (by decide +kernel)
  have h : Result 24 := advance h (by decide +kernel)
  have h : Result 25 := advance h (by decide +kernel)
  have h : Result 26 := advance h (by decide +kernel)
  have h : Result 27 := advance h (by decide +kernel)
  have h : Result 28 := advance h (by decide +kernel)
  have h : Result 29 := advance h (by decide +kernel)
  have h : Result 30 := advance h (by decide +kernel)
  have h : Result 31 := advance h (by decide +kernel)
  have h : Result 32 := advance h (by decide +kernel)
  have h : Result 33 := advance h (by decide +kernel)
  have h : Result 34 := advance h (by decide +kernel)
  have h : Result 35 := advance h (by decide +kernel)
  have h : Result 36 := advance h (by decide +kernel)
  have h : Result 37 := advance h (by decide +kernel)
  have h : Result 38 := advance h (by decide +kernel)
  have h : Result 39 := advance h (by decide +kernel)
  have h : Result 40 := advance h (by decide +kernel)
  have h : Result 41 := advance h (by decide +kernel)
  have h : Result 42 := advance h (by decide +kernel)
  have h : Result 43 := advance h (by decide +kernel)
  have h : Result 44 := advance h (by decide +kernel)
  have h : Result 45 := advance h (by decide +kernel)
  have h : Result 46 := advance h (by decide +kernel)
  have h : Result 47 := advance h (by decide +kernel)
  have h : Result 48 := advance h (by decide +kernel)
  have h : Result 49 := advance h (by decide +kernel)
  have h : Result 50 := advance h (by decide +kernel)
  have h : Result 51 := advance h (by decide +kernel)
  have h : Result 52 := advance h (by decide +kernel)
  have h : Result 53 := advance h (by decide +kernel)
  have h : Result 54 := advance h (by decide +kernel)
  have h : Result 55 := advance h (by decide +kernel)
  have h : Result 56 := advance h (by decide +kernel)
  have h : Result 57 := advance h (by decide +kernel)
  have h : Result 58 := advance h (by decide +kernel)
  have h : Result 59 := advance h (by decide +kernel)
  have h : Result 60 := advance h (by decide +kernel)
  have h : Result 61 := advance h (by decide +kernel)
  have h : Result 62 := advance h (by decide +kernel)
  have h : Result 63 := advance h (by decide +kernel)
  have h : Result 64 := advance h (by decide +kernel)
  have h : Result 65 := advance h (by decide +kernel)
  have h : Result 66 := advance h (by decide +kernel)
  have h : Result 67 := advance h (by decide +kernel)
  have h : Result 68 := advance h (by decide +kernel)
  have h : Result 69 := advance h (by decide +kernel)
  have h : Result 70 := advance h (by decide +kernel)
  have h : Result 71 := advance h (by decide +kernel)
  have h : Result 72 := advance h (by decide +kernel)
  have h : Result 73 := advance h (by decide +kernel)
  have h : Result 74 := advance h (by decide +kernel)
  have h : Result 75 := advance h (by decide +kernel)
  have h : Result 76 := advance h (by decide +kernel)
  have h : Result 77 := advance h (by decide +kernel)
  have h : Result 78 := advance h (by decide +kernel)
  have h : Result 79 := advance h (by decide +kernel)
  have h : Result 80 := advance h (by decide +kernel)
  have h : Result 81 := advance h (by decide +kernel)
  have h : Result 82 := advance h (by decide +kernel)
  have h : Result 83 := advance h (by decide +kernel)
  have h : Result 84 := advance h (by decide +kernel)
  have h : Result 85 := advance h (by decide +kernel)
  have h : Result 86 := advance h (by decide +kernel)
  have h : Result 87 := advance h (by decide +kernel)
  have h : Result 88 := advance h (by decide +kernel)
  have h : Result 89 := advance h (by decide +kernel)
  have h : Result 90 := advance h (by decide +kernel)
  have h : Result 91 := advance h (by decide +kernel)
  have h : Result 92 := advance h (by decide +kernel)
  have h : Result 93 := advance h (by decide +kernel)
  have h : Result 94 := advance h (by decide +kernel)
  have h : Result 95 := advance h (by decide +kernel)
  have h : Result 96 := advance h (by decide +kernel)
  have h : Result 97 := advance h (by decide +kernel)
  have h : Result 98 := advance h (by decide +kernel)
  have h : Result 99 := advance h (by decide +kernel)
  have h : Result 100 := advance h (by decide +kernel)
  have h : Result 101 := advance h (by decide +kernel)
  have h : Result 102 := advance h (by decide +kernel)
  have h : Result 103 := advance h (by decide +kernel)
  have h : Result 104 := advance h (by decide +kernel)
  have h : Result 105 := advance h (by decide +kernel)
  have h : Result 106 := advance h (by decide +kernel)
  have h : Result 107 := advance h (by decide +kernel)
  have h : Result 108 := advance h (by decide +kernel)
  have h : Result 109 := advance h (by decide +kernel)
  have h : Result 110 := advance h (by decide +kernel)
  have h : Result 111 := advance h (by decide +kernel)
  have h : Result 112 := advance h (by decide +kernel)
  have h : Result 113 := advance h (by decide +kernel)
  have h : Result 114 := advance h (by decide +kernel)
  have h : Result 115 := advance h (by decide +kernel)
  have h : Result 116 := advance h (by decide +kernel)
  have h : Result 117 := advance h (by decide +kernel)
  have h : Result 118 := advance h (by decide +kernel)
  have h : Result 119 := advance h (by decide +kernel)
  have h : Result 120 := advance h (by decide +kernel)
  have h : Result 121 := advance h (by decide +kernel)
  have h : Result 122 := advance h (by decide +kernel)
  have h : Result 123 := advance h (by decide +kernel)
  have h : Result 124 := advance h (by decide +kernel)
  have h : Result 125 := advance h (by decide +kernel)
  have h : Result 126 := advance h (by decide +kernel)
  have h : Result 127 := advance h (by decide +kernel)
  have h : Result 128 := advance h (by decide +kernel)
  have h : Result 129 := advance h (by decide +kernel)
  have h : Result 130 := advance h (by decide +kernel)
  have h : Result 131 := advance h (by decide +kernel)
  have h : Result 132 := advance h (by decide +kernel)
  have h : Result 133 := advance h (by decide +kernel)
  have h : Result 134 := advance h (by decide +kernel)
  have h : Result 135 := advance h (by decide +kernel)
  have h : Result 136 := advance h (by decide +kernel)
  have h : Result 137 := advance h (by decide +kernel)
  have h : Result 138 := advance h (by decide +kernel)
  have h : Result 139 := advance h (by decide +kernel)
  have h : Result 140 := advance h (by decide +kernel)
  have h : Result 141 := advance h (by decide +kernel)
  have h : Result 142 := advance h (by decide +kernel)
  have h : Result 143 := advance h (by decide +kernel)
  have h : Result 144 := advance h (by decide +kernel)
  have h : Result 145 := advance h (by decide +kernel)
  have h : Result 146 := advance h (by decide +kernel)
  have h : Result 147 := advance h (by decide +kernel)
  have h : Result 148 := advance h (by decide +kernel)
  have h : Result 149 := advance h (by decide +kernel)
  have h : Result 150 := advance h (by decide +kernel)
  have h : Result 151 := advance h (by decide +kernel)
  have h : Result 152 := advance h (by decide +kernel)
  have h : Result 153 := advance h (by decide +kernel)
  have h : Result 154 := advance h (by decide +kernel)
  have h : Result 155 := advance h (by decide +kernel)
  have h : Result 156 := advance h (by decide +kernel)
  have h : Result 157 := advance h (by decide +kernel)
  have h : Result 158 := advance h (by decide +kernel)
  have h : Result 159 := advance h (by decide +kernel)
  have h : Result 160 := advance h (by decide +kernel)
  have h : Result 161 := advance h (by decide +kernel)
  have h : Result 162 := advance h (by decide +kernel)
  have h : Result 163 := advance h (by decide +kernel)
  have h : Result 164 := advance h (by decide +kernel)
  have h : Result 165 := advance h (by decide +kernel)
  have h : Result 166 := advance h (by decide +kernel)
  have h : Result 167 := advance h (by decide +kernel)
  have h : Result 168 := advance h (by decide +kernel)
  have h : Result 169 := advance h (by decide +kernel)
  have h : Result 170 := advance h (by decide +kernel)
  have h : Result 171 := advance h (by decide +kernel)
  have h : Result 172 := advance h (by decide +kernel)
  have h : Result 173 := advance h (by decide +kernel)
  have h : Result 174 := advance h (by decide +kernel)
  have h : Result 175 := advance h (by decide +kernel)
  have h : Result 176 := advance h (by decide +kernel)
  have h : Result 177 := advance h (by decide +kernel)
  have h : Result 178 := advance h (by decide +kernel)
  have h : Result 179 := advance h (by decide +kernel)
  have h : Result 180 := advance h (by decide +kernel)
  have h : Result 181 := advance h (by decide +kernel)
  have h : Result 182 := advance h (by decide +kernel)
  have h : Result 183 := advance h (by decide +kernel)
  have h : Result 184 := advance h (by decide +kernel)
  have h : Result 185 := advance h (by decide +kernel)
  have h : Result 186 := advance h (by decide +kernel)
  have h : Result 187 := advance h (by decide +kernel)
  have h : Result 188 := advance h (by decide +kernel)
  have h : Result 189 := advance h (by decide +kernel)
  have h : Result 190 := advance h (by decide +kernel)
  have h : Result 191 := advance h (by decide +kernel)
  have h : Result 192 := advance h (by decide +kernel)
  have h : Result 193 := advance h (by decide +kernel)
  have h : Result 194 := advance h (by decide +kernel)
  have h : Result 195 := advance h (by decide +kernel)
  have h : Result 196 := advance h (by decide +kernel)
  have h : Result 197 := advance h (by decide +kernel)
  have h : Result 198 := advance h (by decide +kernel)
  have h : Result 199 := advance h (by decide +kernel)
  have h : Result 200 := advance h (by decide +kernel)
  have h : Result 201 := advance h (by decide +kernel)
  have h : Result 202 := advance h (by decide +kernel)
  have h : Result 203 := advance h (by decide +kernel)
  have h : Result 204 := advance h (by decide +kernel)
  have h : Result 205 := advance h (by decide +kernel)
  have h : Result 206 := advance h (by decide +kernel)
  have h : Result 207 := advance h (by decide +kernel)
  have h : Result 208 := advance h (by decide +kernel)
  have h : Result 209 := advance h (by decide +kernel)
  have h : Result 210 := advance h (by decide +kernel)
  have h : Result 211 := advance h (by decide +kernel)
  have h : Result 212 := advance h (by decide +kernel)
  have h : Result 213 := advance h (by decide +kernel)
  have h : Result 214 := advance h (by decide +kernel)
  have h : Result 215 := advance h (by decide +kernel)
  have h : Result 216 := advance h (by decide +kernel)
  have h : Result 217 := advance h (by decide +kernel)
  have h : Result 218 := advance h (by decide +kernel)
  have h : Result 219 := advance h (by decide +kernel)
  have h : Result 220 := advance h (by decide +kernel)
  have h : Result 221 := advance h (by decide +kernel)
  have h : Result 222 := advance h (by decide +kernel)
  have h : Result 223 := advance h (by decide +kernel)
  have h : Result 224 := advance h (by decide +kernel)
  have h : Result 225 := advance h (by decide +kernel)
  have h : Result 226 := advance h (by decide +kernel)
  have h : Result 227 := advance h (by decide +kernel)
  have h : Result 228 := advance h (by decide +kernel)
  have h : Result 229 := advance h (by decide +kernel)
  have h : Result 230 := advance h (by decide +kernel)
  have h : Result 231 := advance h (by decide +kernel)
  have h : Result 232 := advance h (by decide +kernel)
  have h : Result 233 := advance h (by decide +kernel)
  have h : Result 234 := advance h (by decide +kernel)
  have h : Result 235 := advance h (by decide +kernel)
  have h : Result 236 := advance h (by decide +kernel)
  have h : Result 237 := advance h (by decide +kernel)
  have h : Result 238 := advance h (by decide +kernel)
  have h : Result 239 := advance h (by decide +kernel)
  have h : Result 240 := advance h (by decide +kernel)
  have h : Result 241 := advance h (by decide +kernel)
  have h : Result 242 := advance h (by decide +kernel)
  have h : Result 243 := advance h (by decide +kernel)
  have h : Result 244 := advance h (by decide +kernel)
  have h : Result 245 := advance h (by decide +kernel)
  have h : Result 246 := advance h (by decide +kernel)
  have h : Result 247 := advance h (by decide +kernel)
  have h : Result 248 := advance h (by decide +kernel)
  exact h

end LaneSieve

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.table109]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
