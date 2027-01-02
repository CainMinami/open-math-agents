import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 13.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+13)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21013) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21013) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21013=21000+162*(a+i)+13 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf3c783df9e2c1d323860e991c106ad4d00356a680168f32c0b47996059960702ccb03415b3c120ad9e0803f6b9501fb5c9c0f324ce0799267037e7f481bf3fa40dc15e006e0aef036d0e401b687180d44d9806a26cb032a18d01950c680c9855a064c2ad0325a278192d1340c1551e060aa8e02f845e017c22f00bc72d805e396b02d6e1e816b70f00b332f2059997902cab2b816559580b1bc2c058de1602b7fca815bfe540ad7af8056bd7c02b5824015ac1180ab390e0559c8602a5f790152fbc40a8fc7e0547e3f029e466814f23340a628ae0531457028dd3b0146e9d80a060d6050306a027e5ea013f2f5009e9c3004f4e170275c7e013ae3e409d403404ea01902749df813a4ef809d0e1604e870a026a17881350bc409a6dc604d36e202695540134aa9c098cb0804c65840260dbd81306de809773ea04bb9f3025b843012dc2100961ea404b0f500257b1f812bd8f8095a3b604ad1da02550bf812a85fc095125c04a892d0253e828129f414094e16004a70ae024ea2681275130091f80a048fc050243c668121e33009031d404818e802400498120024008fb9a4047dcd20235b32011ad99008d26f6046937a0233dea0119ef5008cc92004664900232c440119622008c81fc04640fe022e0130117009808b39f40459cfa02248940112449c0874050043a0270218577010c2bb8085e7c2042f3e0021520f010a9078084d5ee0426af70212a17010950b408436e20421b7102108338108419c083f3b0041f9d4020ec08810760440833f6e0419fb7020b37f01059bf0082735604139ab0206fc601037e30081925c040c92d0203d820101ec10080b2e404059710200b7181005b8407f7b5603fbda901fb29000fd947c07e5b4603f2da301f80e800fc073c07dd74603eeba301f655a80fb2ad407d3c0403e9e0201f2e1880f970c007c083803e041c01ee16f80f70b7407b5a7603dad3b01ecbb180f65d8807a55a803d2ad401e7a4d00f3d268079a8a003cd44f01e5f6080f2fb04078fb2a03c7d9501e290d80f1486c078793603c3c9701e18ce80f0c670077f7b203bfbd901dede000ef6f00077a24403bd12201dc86080ee43040770c2403b861201da84100ed42080764bc203b25e001d82f480ec1798075f6aa03afb5501d631900eb18c8074cdc803a66e401d2e1900e970c4074101c03a080e01cfec880e7f644073d174039e8ba01ce9eb80e74f5c073539e039a9ce01cc4d700e626b8072e96803974b301ca55c00e52adc072805c039402e01c5bf100e2df840715ae4038ad7201c2d4f80e16a7c070a082038504001c1dba80e0edd406fe5e6037f2f301bf45300dfa29806f038403781c101ba23a80dd11cc06e5fdc0372fee01b92a580dc952c06e22b2037115801b745800dba2c006d0486036824301b3c2400d9e12006cc88c036644601b2d0c80d9686006c4ec8036276301aeb1900d758c806b982a035cc1401ae10680d7083006b6fe6035b7f301ab3c680d59e2c06abac60355d6201a869b00d434d4069f2ae034f95701a689e00d344f00697a54034bd2a01a45a980d22d44068b2b6034595b01a27a300d13d180683aee0341d7701a09ae00d04d70067ffd4033ffea019f0fd80cf87e8067b002033d801019d81200cec09006738d00339c67019c95480ce4aa4066fdf00337ef7019b5b000cdad80066c3240336191019abd080cd5e8406660ae0333056019934880cc9a44065fe8e032ff47019673000cb39800653a900329d4601949c380ca4e18064ebca03275e4019311a80c988d00649d6c0324eb50190f4600c87a2c06416280320b1301900ae80c80570063eee8031f772018e85f80c742fc0636814031b40a018d53080c6a980062e0d00317067018a4c280c52614062462a0312315018880580c4402c061e610030f308018667b80c333d8060db660306db30182d5300c16a98060696a03034b501815a180c0ad0c06043a403021d00180c1e80c060f40601dba0300edc017f91980bfc8cc05fabea02fd5f4017e18600bf0c3005f5fda02fafed017ce9d00be74e805f145202f8a28017bbaf80bddd7c05ec8ec02f6476017a40700bd203805e7d9802f3ecc017915100bc8a8405dd48602eea420174fc200ba7e1005d197a02e8cbc01741b980ba0dc805cbc7802e5e3c01717d500b8bea005c3a6a02e1d34017055800b82ac005bddaa02deed5016f2bb00b795d405ba57c02dd2be016e02c80b7016405b492802da493016c45e00b622f005aed0202d7680016b1f500b58fa405a6cd202d366901696ab80b4b55c05a485c02d242c0168d7b80b46bdc059ff9a02cffcd0165fd100b2fe880595aca02cad640163b6880b1db40058db1c02c6d8d0162db480b16da00586eca02c3764016171980b0b8c8058384202c1c21016098e80b04c74057968202bcb40015e0fd80af07ec0574edc02ba76e015caba80ae55d4057189002b8c48015bd3780ade9bc056d0ee02b6877015afcb00ad7e500569b7c02b4dbb015a26580ad132c0561dac02b0ed601582fc00ac17e0055fa3802afd1c01579fc00abcfe0055a19202ad0c90155b2a80aad950055495802aa4ab0154dd000aa6e7c055257202a92b8015406880aa0340054efea02a77f5015378b80a9bc58054cc9a02a664c0152a5200a9528c054980802a4c0401521a000a90cfc05474aa02a3a5501518cc00a8c65c054405802a202c0150bbe80a85df4053fa96029fd4b014ece200a7670c053a1be029d0df014db4100a6da04053274c02993a6014c58d80a62c68052f33a029799c014b86500a5c328052d0480296824014ab6a80a55b500529c860294e42014a2b380a5159c052675c02933ae014912100a4890405222080291103014841700a420b8051cb04028e5820146e6a80a37354051a878028d43b014617580a30ba80517402028ba0001458bc80a2c5e00515172028a8b90144fee80a27f740511d2c0288e96014430380a2181c050fa8e0287d470143a3700a1d1b4050c674028633a0142d6080a16afc050934602849a20141c5400a0e29c0504f0202827810140f6300a07b180502c860281643014028900a0144004ff8fe027fc7e013e478009f23c004f6ffe027b7ff013d7ac809ebd6404f4d72027a6b8013cae5009e572404f1af00278d77013c28d809e146804ef9240277c92013ba02009dd00c04e938e02749c7013a0c3809d061804e722e02739150139839809cc1cc04e502202728110138fd8809c7ec004e2eb6027175a013876b009c3b5404dfc8c026fe4601365f3009b2f9804d86ec026c3760135d8e009aec6804d4418026a20c0134ccc809a666004d11e402688f10134038809a01c004cdf1c0266f8e013339880999cc404cbdd40265ee90131ad48098d6a404c5a360262d1b013125c809892e004c38cc0261c650130a0d0098506804c06cc0260366012f95f0097caf804bd512025ea89012f137009789b804ba348025d1a4012e48c8097246004b4fa8025a7d3012cfc880967e4404b2ed20259767012c78e80963c6c04b0dba02586dd012bf398095f9cc04aec1e025760d012b2b5009595a404aba3e0255d1f012aa690095534804a890802544840129dff8094eff404a676802533b301295d58094aeac04a46f4025237a012898f80944c7c049f522024fa8f01274f80093a7b4049c3a0024e1d001264880093243c0498156024c0aa0125c488092e2440495122024a8910124c1b009260d80490f8202487c00123fc68091fe30048eece02477670122f6500917b280488cb6024465a0121f128090f8940485c440242e2201212fb809097dc0481c260240e13011ff19008ff8c4047dbb6023eddb011ead6008f56ac0479b28023cd93011e2d3008f16980477b02023bd80011dac3808ed6180475acc023ad66011d2a5808e952c0472a800239540011c694808e34a00470ae00238570011beac808df560046ea900237547011b6ac808db5640469ae20234d71011a2b7008d15b80467acc0233d660118af9008c57c80461ba00230dd001182f9008c17c8045fc02022fe010117748808bba44045cd20022e6900116f4e008b7a70045ad96022d6ca0116369808b1b4c0456de2022b6f00115395008a9ca80452e84022974101138050089c024044d05202268290112c338089619c04481e202240f00111c778088e3bc0446280022314001114ab8088a55c04442ea0222175011051b808828dc04405040220282010fd598087eacc043e59a021f2cd010f57a0087abd0043c636021e31a010ed9180876c88043a6a4021d352010e5a880872d3c043773c021bb9e010d9e68086cf280435860021ac2e010d2220086910c04338ec0219c76010c67d808633ec042dbca0216de5010a77400853ba00428e7602147390109be08084df0404260480213024010943a8084a1d404241a602120d30108c890084644404222d6021116b01084e38084271c0420436021021b0107d330083e998041e5a0020f2cf01075a78083ad3c041c7be020e3de0106e12008370900418a08020c5040105ebc0082f5e00416b36020b59b01056fc0082b7e00413da60209ed2010403d808201ec040f136020789b010388d0081c468040d2d402069690102d0f80816878040a4c00205260010256300812b18040864a02043240101de00080ef000406890020344801016540080b29c0402c3c020161e010075380803a980400df802006fb00fff9e807ffcf003fef7001ff7b800ff81d007fc0e803fc26201fe13100fe904007f481c03f774e01fbba600fda08807ed04403f4a1801fa50c00fcedc007e76e003f2c1801f960c00fc75c807e3ae403f0e5e01f872e00fbfe8807dff4003ef0ca01f786500fb892007dc49003ed36001f69af00f9a86007cd42c03e5b4801f2da300f9314807c989c03e3d5c01f1eae00f8b9d007c5cdc03e1f8801f0fc300f8434007c219803e01d201f00e900f71b3807b8d9c03da99a01ed4cb00f66bd007b35e003d8c3601ec61a00f5f4a007afa5003d6db001eb6d800f57c0007abdfc03d508001ea83f00f456c007a2b6003d06ea01e837500f3e1f8079f0f803ce9be01e74de00f2ba700795d3803c9fc001e4fde00f243d007921e803c821e01e410f00f1ce38078e71c03c565601e2b2b00f11f100788f8003c393401e1c9900f0a9d007854e003c0da801e06d200effbe8077fdf403bf06a01df83500ef4b08077a58003bc47c01de23e00eed5e80776af003ba74601dd3a300ee2928077149003b7b7201dbdb900edb4d8076da6803b5e9c01daf4e00ed076807683b003b334601d99a300ec90b8076485803b158a01d8ac500ebe468075f23003aeaae01d755700eb7278075b93803ace0201d66ff00eac708075638403aa36a01d51b500ea53a807529d403a862201d431100e9de30074ef1003a69ba01d34dd00e934a00749a5003a3ed201d1f6900e8c37007461b803a22b201d115900e851f807428f8039f7f201cfbf600e76ac0073b560039cc2401ce61200e6f7f00737bf8039932201cc99100e56bc0072b5e00393e5401c9f2900e4bee00725f68039222601c911300e450b00722850038ea9801c754b00e371a8071b8d0038ce1001c670800e2ff900717fc4038b1f401c58fa00e257f80712bfc038798401c3cc200e1b068070d8300385db401c2eda00e13d880709ec4038417201c20b900e0cbe807065f403816c601c0b6200e022680701130037fabc01bfd5c00df7a4806fbd24037c2f401be17a00ded4e806f6a74037a6fe01bd37f00de63f006f31f80378b3201bc59900ddf50806efa840376ef201bb77900dd83a006ec1cc03752c601ba96200dcdbc006e6de003728f201b947900dc34e006e1a70036ff5001b7fa700dbc61806de30c036e35001b71a700db56e006dab6c036c80801b640400dae9a806d74d4036ace401b567200da441806d220c036836c01b41b600d9d79006cebc403667c201b33e100d966f006cb3780364bac01b25d600d8f79806c7bcc03622f001b117700d8559006c2ac8036083201b041900d7eb8006bf5bc035ed0801af68300d77dc006bbee0035d17001ae8b800d70dd006b86e8035b5aa01adad500d69ea006b4f4403599f801accfc00d6313006b18980357e2e01abf1600d5c31006ae184035632001ab19000d554e806aaa74035477401aa3ba00d4e76806a73b40351eca01a8f6500d445b806a22d803503a801a81d300d39ef8069cf78034da1e01a6d0f00d3336806999ac034bfa601a5fd300d2c7c806963e003496f401a4b7900d2255006912a40347bb801a3ddc00d18410068c208034387e01a1c3f00d077980683bcc034109c01a084c00d00c700680638033f572019fab900cfa0c0067d060033daa2019ed5000cf34300679a18033bf54019dfaa00cec79806763c4033a4b4019d25a00ce5c800672e3c033897e019c4bf00cdefc0066f7e00336120019b09000cd1ac80668d6403339760199cbb00ccb08806658400331ef40198f7800cc4728066239403304d4019826a00cbddb0065eed4032dd160196e8b00cb3fc00659fdc032b4c60195a6300ca9e200654f100328cf6019467b00c9fd90064fec0032655601932ab00c92bb806495d403222e6019117200c857000642b8003208c4019046200c7ef10063f784031ee52018f72900c78490063c248031d40e018ea0700c71cf80638e7c031ba52018dd2900c6b7200635b88031a076018d03b00c64bb806325dc03185d8018c2eb00c5af08062d7800315efe018af7f00c54838062a4180312a9c018954e00c476900623b480311082018883f00c40bb006205d8030f5620187ab000c3a430061d218030dc9a0186e4d00c3097806184bc030a89a018544d00c23b300611d9403081f601840fb00c16ca0060b64c030415801820ac00c0d4780606a3c03027e601813f100c06d2806036900300e8a018074400c00730060039802ff49a017fa4d00bf9f4005fcfa002fdb2c017ed9600bf396005f9cb002fc20c017e10600bea3b005f51d802f9c4a017ce2400be3cc805f1e6402f8284017c14000bdd5c805eeae402f68be017b45e00bd704005eb82002f4fb6017a7db00bca75805e53ac02f1d2c0178e9600bc0f0005e078002eea4a017752500bb77d005dbbe802ed108017688400bb11c005d88dc02eb7a60175bd300baacb005d565802e9e500174f2800ba464805d232002e84cc017426600b9e18005cf0c002e6ba801735d400b97c3805cbe1c02e52c0017296000b9196805c8cac02e39ee0171cf700b8b5d005c5ae402e20fe017107e00b8518805c28c402e07d001703e800b7eb8005bf5bc02dee7a016f73b00b7880805bc40402dd58a016eac500b723c005b91e002dbc8e016de4700b6bf0005b5f7c02da376016d1bb00b5f6b805afb5802d7146016b8a300b5933005ac99802d584a016ac2400b52f6005a97b002d3f980169fca00b4ca1805a650c02d260c016930500b4685805a342c02d01b601680db00b3a518059d28c02cdd0c0166e8600b31208059890402cb82a0165c1400b2af4805957a402c9f5c0164fae00b24bf805925f002c86a6016435300b1b8b0058dc5802c61ce01630e600b15850058ac2802c4a2e016251700b0f7f80587bfc02c254601612a300b062f0058317802c0ca0016065000b001a005800d002be802015f40000af6e88057b74002bcf22015e79000af0b28057859402bb752015dba700aead5005756a802b9f1a015cf8d00ae4c58057262802b86f6015c37b00adec08056f60002b6e74015b73a00ad8980056c4c002b562a015ab1400ad2848056942402b3dda0159eed00acc6f8056637802b19260158c9200ac34e00561a7002b00c0015805f00abd4f0055ea7402ae8d8015746c00ab74e8055ba7402ab9540155ca900aab6400555b2002a8a10015450800a9f8b8054fc5c02a7232015391800a99740054cba002a59ee0152cf700a938000549bfc02a4244015212100a8d9600546cac02a2a92015154900a84b4805425a402a06b4015035900a7ecc8053f660029e386014f1c300a75f40053afa0029cbca014e5e500a6ff680537fac029b3a8014d9d300a69fb80534fdc0299bc6014cde300a64078053203c029841c014c20e00a5e150052f0a40296c84014b64200a55558052aaac02949ae014a4d700a4f6700527b3402931e201498f100a498400524c200291a6e0148d3600a43c180521e0c029034601481a300a3deb8051ef58028e0b0014705800a354c8051aa60028c96401464b200a2f6e00517b6c028b204014590200a26a6805135300288ec0014476000a20b200510588028771a0143b8d00a1aca0050d64c0285f6c0142fb600a14ef8050a77802847cc01423e400a0f0a0050784c0283062014183100a0940805049fc0280daa01406d5009fda8004fed40027eb44013f5a1009f7fa004fbfd0027d434013ea1a009f223804f9118027bcea013de75009e99a804f4cd40279aa2013cd51009e107804f083c027784c013bc26009db3e804ed9f402761e8013b0f4009d59b804eacdc0274af0013a578009cfed804e7f68027343e0139a1f009ca2e004e51700271d160138e8a009c475004e23a8027063e013831f009bbff004ddff8026e5040137281009b662804db310026c2b20136159009ade0004d6f00026ac80013563e009a83e804d41f402689fa01344fd0099fae804cfd74026735401339aa0099a1a804cd0d40265d120132e87009948c804ca460026471201323880098eec804c7764026303a013181d0098946804c4a340261a1a0130d0d009839e004c1cf002602ea01301730097dea004bef50025ec34012f6190097845804bc22c025d5ca012eae4009729c804b94e4025bf24012df920096d08804b6844025a8e6012d4710096770004b3b7c0258760012c3b00095f0f804af87c0257150012b8a70095994804acca40254fe6012a7f30095136804a89b402539980129ccc0094bad804a5d6c02524120129209009464a804a32540250dce01286e700940ac004a055c024f7980127bcb00938508049c284024d6640126b3200932d9004996c4024c09c012604c0092d5e00496ae8024aa6e012553500927bd00493de802493f801249fb009223b004911d40247e4a0123f210091cd80048e6bc024681a012340b009174f8048ba780243d060121e820090c78004863c00242704012138100907030048381802410d40120869009017100480b88023faec011fd76008f6778047b3bc023ceee011e776008f0e900478748023b8b2011dc58008eb7580475bac023a32e011d195008e6070047303402382da011c16d008de048046f0240236d46011b6a2008d8a20046c50802357da011abe8008d34c00469a5c0234250011a127008cb2e804659740232220011910f008c5e000462f000230cce0118666008c06f00460378022ec220117610008b5ac8045ad60022cc16011660a008b056004582b0022b6c40115b62008aaf8804557c4022a15801150ac008a5bb00452dd80228c400114620008a0668045033402277380113b9c0089b260044d9300226202011310000895de0044aee80224d3e011269f008909d804484ec02237ca0111be50088b5300445a9802222a2011115100885fa00442fcc0220d1a011068d00880a780440538021f86c010fc360087b6b8043db5c021e330010f19800876270043b138021ce30010e71800870e480438724021b904010dc810086ba800435d40021a410010d208008665b804332dc0218ecc010c7660086107004308380217a00010bd000085bec0042df6002164d4010b26a00856aa0042b54c021501e010a80f008517e00428bf00213b3c0109d9e0084c318042618c0212696010934b00847118042388c0211212010890800841e800420f38020fdb60107edb0083cce8041e670020def40106f7a008351d0041a8e8020bfee0105ff50082d5900416ac8020ab5c01055ae00828318041418c02096680104b3400822f8804117c402081ba01040dc0081ded0040ef680206d26010369300818be0040c5f002059120102c89008139a80409cd00204434010221a0080e8b0040745802030040101802008096b00404b580201ba60100dd300804488040224402006e00100370007ff36003ff9b001ff2a400ff952007fa1c003fd0e001fde0e00fef07007f4f8003fa7c001fc97400fe4ba007efd3003f7e8c01fb55e00fdaae007eadb803f56dc01fa13000fd098007e5ba803f2dd401f8d1800fc68c007e0b1003f058001f786a00fbc34007db82803edc1001f645c00fb22d007d681003eb40001f500000fa7fd007d180003e8c0001f3be800f9df4007cc67003e633801f27c800f93e4007c77a803e3bd401f13f600f89fb007c275003e13a801effbc00f7fde007bd5b003dead801eeb8200f75c0007b85e803dc2f401ed7a400f6bd2007b37b003d9bd801ec42600f6211007ae93803d749c01eb03a00f581c007a993803d4c9c01e9ca200f4e51007a4bf003d25f801e890600f44830079fd2803cfe9401e75a800f3ad40079875003cc3a801e585000f2c26007939e003c9cec01e448200f22410078e8d003c746801e307000f183700789a4803c4d2001e1ca600f0e5300784bd803c25ec01e091600f048a0077fd2003bfe8c01df5b000efad80077af9003bd7c801de1ee00ef0f700773ae803b9d7401dc49a00ee24d0076edb003b76d801db19400ed8c900769ed003b4f6801d9e0400ecf01007651b803b28d801d8ac000ec55f0076034803b01a401d772800ebb940075b54803adaa001d63b000eb1d80075690003ab48001d50b200ea858007519a803a8cd401d3cdc00e9e6d0074cd4803a66a401d29d000e94e8007480d003a406801d16c600e8b630074352003a1a8c01d03b600e81db0073e880039f44001cf0ae00e785700739b30039cd9001cdd7600e6ebb00735058039a82c01ccac400e656200730518039828c01cb78a00e5bc50072b6700395b3801ca44e00e522700726a50039352801c90e400e48720071fad0038fd6801c753200e3a990071b000038d80001c628000e3140007163a8038b1d401c460a00e23050070f348038799c01c337400e19ba0070a95803854a801c20a200e105100705d980382ecc01c0dfc00e06fe0070119003808c801bfb0a00dfd85006fc628037e31401be82400df412006f7ac8037bd6001bd56e00deab7006f30d8037986c01bc2d200de168006ee4e8037726c01bb00000dd7ff006e9b300374d9001b9d9c00dcecd006e51d003728e801b8ace00dc566006e0668037033401b77a200dbbd0006db910036dc8401b651e00db28f006d7008036b80001b527200da939006d24a0036925001b364a00d9b25006cb4b00365a5401b1a9000d8d48006c44e8036227401b082800d8414006bfb48035fda001af59e00d7ace006bb140035d89c01ae35400d71aa006b6a30035b51401ac87a00d643d006afc980357e4801ab66a00d5b35006ab4680355a3401aa3ee00d51f6006a6b6003535b001a918200d48c1006a20a8035105001a7f1a00d3f8d0069d698034eb4c01a6cb400d365800698fb0034c7d801a5aa000d2d50006946a8034a35401a48a800d24540068fd480347ea401a365000d1b280068b5300345a9401a24e200d127100686ec0034376001a130400d09820068279803413cc01a012c00d00960067df88033efc0019eeea00cf77500679888033cc44019dd7e00ceebf00675160033a8b0019cb7a00ce5bd00670ad00338564019ba3000cdd180066c4c00336260019a7d800cd3eb00667ca80333e54019963e00ccb1d006635e80331af0019847000cc2380065ef18032f78c01972e000cb96e0065a840032d41c019614200cb0a1006561f0032b0f80194f9e00ca7cf00651aa00328d500193dcc00c9ee60064d3e803269f4019235000c91a800646af0032357801911ee00c88f50064236003211ac019003600c80180063dda0031eed0018ee7600c773a006396f8031cb7c018dd1400c6e8a006351f8031a8fc018cbee00c65f700630d000318680018bafa00c5d7d0062c840031641c018a90e00c54870062820003140fc018976c00c4bb300623b580311dac01885fe00c42fd0061f628030fb1401874b600c3a5a0061b0b8030d858018635c00c31ad006147a8030a3d4018495a00c24ad0061034003081a001838b600c1c5b0060bf980305fcc01826f600c137b00607a700303d38018160400c0b02006034a80301a50018049800c024c005ff06002ff830017eae600bf573005f8a4002fc520017d9f600becfb005f44f002fa274017c00a00be005005edea002f6f48017af4800bd7a4005e9b7802f4dbc0179e3a00bcf1c005e579802f2bcc0178d8c00bc6c6005e13f802f09fc0177c6800bbe34005dd0e802ee8740176b5400bb5aa005d8c3802ec61c0175a9200bad48005d48a802ea454017499800ba4cc005d04b802e825c017389c00b9c4e005cc17002e60ac01727be00b93df005c7ca802e3e5001716ae00b8b57005c39f002e1cf8017063400b831a005bf69802dfb4c016f57a00b7abd005bb52802dda94016e4fe00b727f005b71f802db8fc016d3f000b69f7005b2e4002d9720016c35e00b61af005aec3002d7618016b29a00b594d005aa8d802d546c016a20800b5103005a667002d3338016915c00b48ae005a247002d123801680cc00b40660059e0b002cf058016704c00b38250059a0d802cd06c0165ff400b2ffa00595fb002cafd40164fd000b27e700591dd002c8ee80163f2e00b1f950058dca802c6e540162e9a00b174d00589b8002c4dc00161ed200b0f6900585a4002c2d200160e6e00b07370058197802c0cb8015fe3200aff190057d86002bec30015edee00af6f70057980802bcc04015ddae00aeed70057571002bab84015cd9200ae6c9005715f802b8afc015bd6600adeb30056d6c802b6b64015ada600ad6d30056951802b4a880159d3c00ace9e0056557002b2ab80158d2c00ac6960056152802b0a900157d0a00abe840055d4e802aea740156d2e00ab6970055547802aaa380154d0600aa683005513f802a89fc0153d2400a9e920054d2f802a697c0152d2c00a96950054965802a4b280151dbc00a8edd005457f002a2bf80150e2800a87140054180802a0c04014fdf600a7efb0053d898029ec48014ee0000a770000539850029cc28014de6600a6f33005359a8029acd4014ce6800a673400531a300298d18014be7a00a5f3c0052dac80296d64014af0600a578300529c380294e180149f3c00a4f9e00525d180292e8c0148f6a00a47b500521d480290ea40147fe200a3ff10051e150028f0a8014703400a381a0051a160028d0b001460c200a306000516420028b210014512e00a28970051255802892ac01441c000a20de0050e7a002873d0014320800a19040050a8d80285468014228c00a114600506a28028351401412c800a096300502d28028168c014037800a01bb004ff000027f800013f45a009fa2d004fb188027d8c4013e4b0009f258004f73f0027b9f8013d5b8009eadb004f37f80279bfc013c654009e32a004efbb80277ddc013b70a009db84004ebc900275e48013a766009d3b2004e7f980273fcc0139848009cc23004e42c002721600138930009c498004e05b802702dc01379ee009bcf6004dc988026e4c40136b02009b581004d8cd8026c66c0135b5a009adad004d4eb0026a7540134c02009a600004d138802689c40133d7e0099ebe004cd8480266c200132ebc009975d004c9cb80264e5c0131f7e0098fbe004c5fb80262fd801310c80098864004c2498026124c01301cc00980e6004be960025f4ac012f3320097999004b92c8025c95c012dd6c0096eb5004b5708025ab84012ce56009672b004b1c480258e24012bf640095fb2004ae0c00257060012b0f6009587b004aa8100255408012a298009514c004a6c98025364c01293d000949e8004a3068025183401284ce00942670049f518024fa8c01276140093b0a0049bbf8024ddfc012678800933c400498170024c0b801259580092cac00494818024a40c0124aa4009255200490c9002486480123bec0091df60048d258024692c0122d38009169c004898600244c300121f100090f8800485e000242f0001210300090818004824400241220012018a00900c50047eaf8023f578011f348008f9a30047afa0023d7d0011e4d0008f26700477600023bb00011d652008eb2800473bc00239de0011c7d0008e3e7004702a80238150011b966008dcb30046c94002364a0011ab24008d5920046901002348080119cc8008ce63004656f00232b780118eba008c75d00461dd00230ee80118074008c03a0045e528022f29401171f4008b8fa0045ac38022d61c01163ec008b1f600457370022b9b801155e6008aaf200453c600229e30011482a008a41500450330022819801139c20089ce10044ca8002265400112bba00895dc0044924802249240111dca0088ee500445a080222d040110f8e00887c7004422a00221150011019800880cc0043ea20021f510010f3b800879dc0043b2a8021d954010e5e000872f000437b48021bda4010d7680086bb4004342d8021a16c010c9b200864d900430b5802185ac010bc340085e1a0042d5380216a9c010ae6a008573500429e180214f0c010a04c008502600424b9002125c80108bf000845f8004213a802109c80107e020083f000041dc98020ee4c010702200838110041a5c0020d2e00106268008313400416df0020b6f801054820082a41004136d00209b6401046d20082369004100d8020806c01039400081ca00040c9f002064f80102c0a0081605004095980204acc0101eb60080f5b004060c00203060010118000808be00402a80020154001004420080221003ff5d801ffae800ff6ce007fb67003fc04801fe01c00fe98a007f4c5003f8c5801fc62c00fdc7e007ee3f003f571001fab8800fcf08007e784003f221801f910800fc1b8007e0dc003ed2b801f695c00fadf4007d6fa003e9d1001f4e8800fa074007d03a003e679801f33cc00f936e007c9b7003e32a801f195400f85fa007c2fd003dfd5801efea800f78c6007bc63003dc80001ee3f800f6b7c007b5be003d929801ec94c00f5e2a007af14003d5e9801eaf4400f5162007a8b1003d2a3001e951800f4440007a21f003cf73801e7b9c00f375c0079bae003cc36001e61b000f2a54007952a003c909001e484800f1d6e0078eb6003c5d1801e2e8c00f10d00078868003c293001e149800f03b400781d9003bf48001dfa4000ef69a0077b4d003bc09001de04800ee9e400774f2003b8d2801dc69000edcc80076e63003b57f801dabf800ecf9200767c9003b244801d922400ec2820076141003aefe001d77f000eb5680075ab4003abc3801d5e1800ea8a80075454003a893001d449800e9c040074e02003a55f801d2afc00e8f4c00747a6003a249801d124c00e7c720073e390039d99801ceccc00e6fda00737ec0039a72001cd39000e635400731aa003974e001cba6c00e570e0072b870039441801ca20c00e4b060072583003913c801c89e400e3e720071f390038e1a001c70d000e31fa00718fd0038af4801c57a400e259400712ca00387cc001c3e6000e19160070c8b00384a9801c254800e0c7c007063d0038197001c0cb000e004a00700250037e91001bf48800df410006fa070037b7b801bdbdc00de7aa006f3d5003786f801bc37c00ddb8e006edc70037559001baac800dcf20006e790003723d001b91e800dc2ec006e1760036f42001b7a1000db70c006db850036c2c001b615c00daabe006d55e003692f001b497800d9eb0006cf58003661e001b30f000d9266006c933003632e801b196c00d86ba006c35d003602b801b015800d7ae4006bd710035d3c801ae9dc00d6f04006b7820035a3b001ad1d800d62ce006b1660035735001ab9a800d56d2006ab690035434001aa19c00d4aae006a5570035134801a89a400d3eec0069f760034e39001a71c800d32b8006995b0034b34001a59a000d27040069382003484e001a427000d1b1e0068d8f003454d801a2a6c00d0f5c00687ae003425f801a12fc00d038000681bf0033f760019fbb000cf7be0067bdf0033c798019e3cc00cec22006761000339a78019cd3c00ce0ac006705600336a80019b54000cd49e0066a4f00333b480199da000cc8cc006646600330b7001985b800cbd100065e880032dd700196eb800cb18a00658c50032af08019578400ca5b600652db00327f600193fb000c9a360064d1b00325200019290000c8e9c006474e003222d0019116800c82fc006417e0031f4e8018fa7400c774a0063ba50031c7e0018e3ec00c6c16006360b00319898018cc4c00c605c006302e00316a20018b50c00c54e60062a7300313d200189e9000c497e00624bf00310f6001887b000c3eac0061f560030e3e801871f400c335800619ac0030b5e00185aec00c27ae00613d60030878001843bc00c1c720060e3900305a880182d4400c10e4006087200302cb0018165800c057800602bc002fff78017ffbc00bfa24005fd12002fd2f0017e97000bef06005f783002fa580017d2bc00be392005f1c9002f78d0017bc6800bd8ee005ec76002f4d40017a6a000bcd8a005e6c5002f0920017848c00bbc76005de3b002edc380176e1800bb188005d8c4002eaf30017579800ba650005d328002e8268017413400b9b36005cd9b002e56d00172b6800b9042005c821002e2a08017150400b852e005c296002dff48016ffa400b7a5a005bd2d002dd3a0016e9cc00b6f1a005b78d002da5a0016d2d000b6436005b21b002d7a70016bd3800b5914005ac8a002d4e78016a73c00b4e16005a709002d2270016913400b4354005a1aa002cf7c00167be000b38440059c22002ccaf0016657800b2d6200596b1002ca028016501400b228a0059145002c74080163a0400b17b00058bd8002c48c0016246000b0ca00058650002c1c900160e4800b01a400580d2002bf0a0015f85000af69e0057b4f002bc588015e2c400aebf600575fb002b9960015ccac00ae0d8005706b002b6cb0015b65800ad5ea0056af4002b4220015a10c00acb320056599002b17100158b8800ac0640056032002aec78015763c00ab5940055aca002ac18001560c000aaabc005555e002a96100154b0800aa03e005501f002a6ad0015356400a956c0054ab6002a4090015204800a8ae40054572002a16780150b3c00a80b8005405c0029ed30014f69800a762c0053b160029c2f0014e17800a6b5400535aa00299840014cc2000a60c6005306300296e88014b74400a569c0052b4e002945a8014a2d400a4c46005262200291b600148da800a418a00520c50028f210014790800a37680051bb40028c77801463bc00a2cac005165600289e580144f2800a2276005113b002875580143aac00a18380050c1b00284cc8014266400a0e200050710002823e001411f000a03b000501d80027fa60013fd30009f90a004fc850027cf98013e7cc009ee7c004f73e0027a5e8013d2f4009e464004f23200277c80013be40009d9f6004ecfb00275390013a9c8009d008004e80300272b8001395bc009c5f6004e2fa0027036001381a4009bbca004dde50026da700136d38009b186004d8c30026b138013589c009a76e004d3b7002688c801344640099d22004ce9100265ff80132ffc00992fa004c97d002637000131b8000988b2004c45900260ee801307740097ee0004bf700025e7a0012f3d000974ca004ba650025bf08012df7c0096aae004b55700259658012cb2c0096092004b04900256ee0012b77000956aa004ab55002546e8012a3740094ce2004a67000250be801285f40093e0a0049f050024e408012720400934020049a000024bc000125e000092a300049517002495c80124ae40092088004904400246f00012378000916dc0048b6e002448c801224600090d5c00486ae00242280012113800903d400481ea0023fc18011fe08008fa300047d180023d548011eaa4008f0d000478680023ae80011d73c008e6c40047362002387a8011c3d4008dd240046e9200236180011b0c0008d37200469b900233ae00119d6c008c9e400464f2002314800118a40008c036004601b0022ede801176f4008b6660045b330022c5a001162d0008ac88004564400229ef00114f78008a2de004516f002278480113c2400899840044cc2002252f801129740088fc400447e100222ba801115d4008862800443140022059801102c80087c9a0043e4c0021df08010ef84008732200439910021b9c0010dce0008699800434cc00219368010c9b40086072004303900216f48010b7a000857380042b9c002149e8010a4f00084dee00426f700212518010928c008444e00422270020ff000107f800083b400041da00020dac00106d6000831fa00418fd0020b6380105b1c00828e600414730020920801049040081ff60040ffa00206d9801036cc00816940040b4a002047c801023e40080d7400406b90020238001011c0008046e0040236001fffd000fffe4007fb96003fdcb001fdc4800fee18007f26a003f935001fb76800fdbb4007e926003f493001f91f000fc8f8007dfd6003efeb001f6ca800fb654007d67a003eb3d001f47f000fa3f8007cd68003e6b3001f239800f91c8007c484003e242001eff7800f7fbc007bb5e003ddaf001edbc000f6ddc007b2c0003d960001eb8b000f5c54007a9ea003d4f5001e95b800f4adc007a118003d08c001e721000f390000797f2003cbf8001e4e8800f27400078ee4003c772001e29e800f14f000785c2003c2e1001e050800f02840077ccc003be66001de19000ef0c4007743a003ba1d001dbf9800edfcc0076b92003b5c8001d9c7800ece3c007627c003b13e001d77c800ebbe40075988003acc4001d55a000eaacc0075100003a880001d326000e99300074822003a411001d0e7800e873c0073f500039fa8001cebe800e75f400736840039b42001cc9c800e64e00072e460039723001ca88000e544000725ac00392d6001c85e000e42f00071d140038e8a001c62f000e317400714560038a2b001c411800e208c0070bbe00385de001c1d5000e0ea800703060038183001bfb1000dfd88006fa8c0037d46001bd98000decc0006f22c0037916001bb89000ddc48006e9d000374e8001b96f000dcb78006e18800370c4001b747800dba3c006d8f20036c79001b529000da944006d0480036824001b301000d9808006c7d800363ec001b0f1800d878c006bf680035fb4001aeda800d76d4006b74a0035ba5001acbd000d65e4006aede003576f001aaa6000d5530006a6800035340001a88e800d44740069e220034f11001a66e800d337400695400034aa0001a45b000d22d80068d9a00346cc001a258000d12c0006852e0034296001a049800d024c0067cd00033e680019e28800cf144006749a0033a4d0019c27000ce1380066c5a003362d0019a1e800cd0f4006645000332280019806000cc0300065c0a0032e0500195fc000cafe000653e000329f000193ee800c9f740064bf000325f800191ff000c8ff400643ec00321f60019003800c80180063c060031e030018df7000c6fb800633f000319f70018bff800c5ffc0062c0000315ff00189fa000c4fcc00623da00311ec00187f9800c3fc80061bfa0030dfd0018609800c304c006143a0030a1b001840c000c205c0060c420030621001821b000c10d800604b6003025b0018025800c0128005fcb8002fe5c0017e30800bf184005f4f8002fa7c0017c47000be238005ed16002f68a0017a4a000bd250005e588002f2c4001786d000bc368005dddc002eeed0017679000bb3c4005d5f8002eafc001747c800ba3e4005ce0a002e7050017293800b949c005c67e002e33f00170a4800b8524005beb2002df590016eaf000b7578005b6dc002db6e0016cc5800b662c005af34002d7990016ad4800b56a0005a7a4002d3d200168fb800b47d80059fc6002cfe20016702000b38100059844002cc22001651b800b28dc00590b4002c85a0016338800b19c400588fc002c47e001615b800b0adc0058188002c0c40015f75800afbac0057a1c002bd0e0015d98000aecbc00572bc002b95e0015bbc800adde40056b4a002b5a500159ee800acf740056422002b2100015822000ac1100055cb0002ae580015640000ab2000055544002aaa20015472800aa3940054df8002a6fb0015290800a94840054670002a33700150ba800a85d40053f120029f890014ee4000a771c00537dc0029bee0014d09000a684800530b000298580014b41000a5a08005297400294ba001497a000a4bd00052244002912200147af000a3d740051b180028d8c00145de000a2ef0005141e0028a0f0014419000a20c80050cd000286680014252000a128c00505b600282db001408b800a045c004fe8c0027f460013ecd8009f66c004f7b20027bd80013d078009e83c004f0ba002785d0013b500009da80004e98800274c4001398b8009cc5c004e2c6002716300137c88009be44004db8e0026dc700136088009b044004d4b20026a5900134500009a280004cdce00266e700132918009948c004c6f8002637c00130d7800986bc004bfe20025ff00012f18000978c0004b8dc0025c6e0012d5580096aac004b21000259070012bab80095d58004ab38002559c00129e900094f48004a3f600251fa0012821000941040049d0e0024e8700126720009339000496400024b2000124b2800925940048f7200247b900123028009181000488aa0024455001214a80090a5400481e200240f10011fa40008fd200047b2a0023d950011df68008efb0004745c0023a2e0011c3c0008e1e00046db600236db0011aa00008d500004674400233a200118fd0008c7e40046092002304900117518008ba8c0045a160022d0900115aa8008ad54004535600229ab00114080008a0380044ccc0022666001125a000892d0004462c002231600110b0800885840043f900021fc80010f1f000878f4004392a0021c930010d7580086bac00432a800219540010bd880085ec40042c2800216140010a38800851c400425ba00212db001089e800844f40041f520020fa900107060008383000418ba0020c5d001056780082b38004125c002092d00103d180081e800040bda00205ed001022b00081158004056200202b1001008a00080450003ff16001ff8a000fefa8007f7d0003f8de001fc6f000fd6c0007eb60003f2a4001f952000fbe60007df2c003ec6a001f635000fa560007d2b0003e618001f30b000f8bb8007c5dc003dfea001eff4000f7398007b9c8003d994001ecca000f5a90007ad48003d366001e9b3000f4178007a0bc003cd6c001e6b5000f29d000794e8003c75a001e3ab000f116800788b4003c132001e096000ef8800077c40003bb02001dd81000ee018007700c003b4f6001da7a000ec840007641c003aefa001d77d000eaff000757f8003a8ee001d477000e97b00074bd8003a2f4001d178000e7f480073fa40039ce6001ce73000e66a80073354003968e001cb47000e4dc000726e00039084001c842000e36280071b140038ac8001c564000e1f780070fbc00384f4001c27a000e077800703bc0037f50001bfa8000df0f8006f878003793a001bc9d000dd948006eca40037374001b9b9000dc260006e1300036d8a001b6c5000daa50006d5240036784001b3c2000d9288006c93c00361c0001b0e0000d7bb0006bdd80035bd4001ade9000d63d8006b1ec0035622001ab0f000d4ce8006a6740035060001a82f000d35f00069af40034aba001a55d000d1f300068f980034502001a280000d08f8006847c0033f980019fcc000cf258006792800339fc0019cfe000cdc480066e2400334480019a24000cc56000662b00032e680019734000caeb8006575c00328f20019479000c98900064c48003237000191b8000c8278006413c0031de40018ef1000c6c98006364c00318160018c0b000c55100062a8800312700018938000c3f780061fbc0030ce60018673000c2900006147c003076400183b2000c1290006094800301fc00180fe000bfd28005fe94002fc940017e4a000be798005f3cc002f7220017b91000bd1e8005e8f4002f1d400178ea000bbbc0005dde0002ec460017623000ba640005d320002e6bc001735e000b8fd0005c7e8002e15000170a7000b7a58005bd2c002dbf40016dfa000b65a8005b2d4002d6de0016b6f000b5100005a880002d18c00168c6000b3bf00059df8002cc4e0016626000b27200059390002c74000163a0000b11a000588cc002c1f400160fa000afdc80057ee4002bcde0015e6f000ae95000574a8002b7ac0015bd4000ad4c80056a64002b2a20015951000abf880055fc4002ad4e00156a6000aab38005559c002a80e0015406000a96c80054b54002a3220015191000a827800541380029e040014f01000a6dc800536e000299000014c80000a59700052cb800293e600149f2000a459000522c80028eac0014756000a3110005188800289b200144d9000a1d480050ea400284e40014272000a099800504cc002802400140120009f6f8004fb780027b400013da00009e3a0004f1d000276460013b230009cfb8004e7d8002716e00138b70009bc38004de100026c8a00136440009a7e0004d3f0002679600133ca00099508004ca8400262ba001315c00098198004c0cc0025e1e0012f0f00096f00004b77800259700012cb800095cc8004ae6400254ba0012a5d000949a8004a4d4002500c0012805000936700049b380024b4e00125a7000923200049190002468c001234500091078004883c00241c000120e00008fd180047e8c0023d020011e810008eb4000475a0002387e0011c3f0008d9280046c9000233da00119ed0008c65000463280022f0c00117860008b2d8004596c0022a8000115400008a0b0004505800225f600112fb00088ef00044778002216e00110b700087b980043dcc0021cce0010e6600086a58004352c00218740010c3a000858e00042c7000213ec00109f5000846b8004235c0020f6600107b3000834900041a480020af8001057c000823b000411d800206cc0010366000811c000408e0002022800101130007ffe0003fff0001fdd2000fee80007ee00003f700001f952000fca80007dc78003ee3c001f4f6000fa7b0007ca98003e548001f094000f8490007b9d0003dce4001ec46000f6230007a880003d440001e7f8000f3fc00079730003cb94001e388000f1c3000786c0003c35c001dfa0000efd000077658003bb2c001db5e000edaf000764f0003b278001d732000eb9900075480003aa3c001d30c000e98600074368003a1b4001cee8000e774000733c800399e4001cade000e56f000722c00039160001c6bc000e35e000711f000388f0001c290000e148000702200038110001be90000df480006f1c000378e0001ba76000dd3a0006e1f000370f8001b674000db3a0006d1e800368f0001b27c000d93e0006c1b000360d8001ae5c000d72d0006b1d800358ec001aa84000d5420006a220003510c001a67c000d33d000692400034920001a290000d14800068238003411c0019ea0000cf500006728000339400019a9e000cd4f000662e8003317400196cc000cb660006539800329cc00192de000c96f0006440000321fc0018f18000c78c000635300031a980018b6c000c5b50006258800312c400187b6000c3db000617380030b9800183c8000c1e40006075800303ac0017ffc000bffe0005f878002fc380017c64000be310005ea48002f52000178ac000bc560005daa8002ed5400174f2000ba780005cc48002e6240017128000b8940005bd50002dea40016d7c000b6be0005aee8002d77400169ba000b4dc00059f70002cfb40016622000b31100059140002c8a0001629a000b14d00058320002c1900015efc000af7e00057508002ba840015b82000adc1000566c8002b36400157fe000abff00055898002ac4c001547c000aa3e00054ab8002a55c00150de000a86f00053c900029e480014d72000a6b900052ec0002976000149f4000a4fa000521080029080001467a000a33d000512e0002896c00142fc000a17e0005051800282880013f700009fb80004f6680027b340013c040009e010004e9a000274cc001389e0009c4e0004dc200026e0c001356e0009ab70004ced8002676c001322800099140004c21000261040012ef4000977a0004b5000025a7c0012b8a00095c50004a720002539000127fa00093fc000499d80024cec00124f2000927900048d8000246c000121a800090d40004807000240380011e900008f48000474000023a000011b580008dab000466f0002337400118180008c0b000459d80022cec00114e00008a7000044db000226d800111e800088f3000441c000220e00010ec20008761000434c80021a640010b9800085cc0004286800214340010890000844800041be80020df0001058600082c200040fc800207e4001029a000814c000404a80020254000ffa20007fd10003f878001fc38000fcac0007e560003eca0001f650000f9ac0007cd60003e058001f02c000f6a60007b530003d520001ea90000f3be00079df0003c908001e484000f0c600078630003bd90001dec8000ede800076f40003b1b0001d8d8000eaf4000757a0003a610001d2fc000e808000740400039a40001cd20000e52e000729500038f00001c780000e246000712300038360001c1b0000df5a0006fad00037748001bba4000dc600006e3000036c18001b60c000d9b40006cda00036158001b0ac000d6fe0006b7f000356a0001ab50000d43a0006a1c00034b10001a584000d16a00068b300033ff00019ff8000ceaa0006754000335380019a9c000cbe800065f3000329c800194e4000c928000649300031f280018f94000c6820006341000315500018aa4000c3f200061f800030a98001854c000c15600060ab00030018001800c000beb80005f5c0002f5800017ac0000bc240005e120002eb5800175ac000b98a0005cc40002e0d00017068000b6ec0005b750002d6980016b4c000b4620005a310002cc800016640000b1da00058ed0002c2700016138000af6400057b10002b8a00015c50000acf6000567b0002aea00015750000aa80000553f0002a518001528c000a80c000540500029b880014dc4000a5aa00052d5000292080014904000a34600051a3000287f000143f8000a0de000506f00027ea80013f540009e860004f43000275700013ab40009c3c0004e1e00026c08001360400099ca0004ce5000262b8001315c000977c0004bbd000259980012ccc000952c0004a9600025058001282c000930c00049860002479800123cc00090ce000486500023eb00011f580008e9a000474d000235e80011af40008c60000463000022cf000116780008a0800045040002237000111b800087b800043dc00021a680010d34000858400042c2000211a800108d4000835a00041ad0002090800104840008136000409b0002008800100440007f200003f900001f838000fc1c0007d0a0003e840001f018000f80c0007af80003d7c0001e7d0000f3e800078e60003c730001df90000efc800077100003b880001d7e0000ebf000074ee0003a770001cfd8000e7ec00072fc000397e0001c7f0000e3f4000710a00038840001c010000e0080006efe000377f0001b838000dc1c0006d1400036890001b088000d8440006afa000357d0001a878000d438000693200034990001a100000d07c000673c000339e00019970000ccb8000656a00032b500019190000c8c8000638200031c1000189e0000c4f000061b000030d800018338000c1980005fc80002fe400017bd0000bde80005e080002f0400017470000ba380005c2c0002e1600016d50000b6a80005a7a0002d3d00016650000b32800058bc0002c5d00015f88000afc400057060002b83000158e8000ac74000556a0002ab500015260000a93000053b600029da00014ba0000a5d0000521a000290d000144f8000a27c0005078000283c00013e680009f340004ede000276f000138100009c040004d1e000268f0001315000098a80004b9200025c800012b5800095ac0004a0a00025050001252800092940004868000243300011e980008f4c00046f20002379000118e00008c6c000457e00022be000112e000089700004404000220200010d6800086b0000429000021480001077800083bc000412e00020970001016800080b40003f9a0001fcd0000fb700007db80003e480001f240000f6080007b040003cd20001e690000f038000781c0003b5a0001dad0000ea60000753000039e40001cf20000e4880007240000387e0001c3e0000df900006fc800037320001b990000d9d00006ce800035c20001ae00000d4600006a2c00034720001a390000cf080006784000331200019890000c9a000064d000031c400018e20000c478000623c000307e000183e0000bf680005fb00002f3c000179e0000bab00005d580002e0a00017050000b5f80005afc0002ce600016720000b12800058940002bb600015db0000ac7000056380002a8c00015450000a79000053c8000295800014ac0000a2e00005170000282a000141400009e600004f30000270e000138700009a200004d1000025f600012fb000095700004ab800024d6000126b00009118000488c00023d400011e900008d7800046bc00022d2000116900008900000448000021c400010e200008490000424800020b00001058000080b000040580001fba0000fdd00007cd00003e640001eb20000f59000078b00003c580001dc00000edf000075500003aa80001cc00000e600000712800038900001bd00000de700006d38000369c0001ad80000d6c000069b000034d400019fe0000cff00006640000332000019080000c84000062680003134000182a0000c1500005f300002f98000175e0000baf00005b700002db800016700000b38000058200002c0c00015980000acc000054b80002a5c00014d20000a69000051e800028f4000140e0000a0700004e500002728000132a000099500004b38000259c000126c000093600004818000240c00011b600008db0000454000022a000011060000883000042680002134000103c000081e00003f980001fcc0000f8a00007c400003c980001e4c0000ee0000076f00003a180001d0c0000e2c0000716000037700001bb80000d7600006ba000034700001a380000cce00006670000320800019040000c38000061c00002f9800017cc0000b8c00005c600002d2000016900000b08000058400002b0000015800000a7c000053e000028d8000146c00009fa00004fc000026c00001360000096200004b100002470000123800008d000004680000226800011300000858000042c00002060000103000007da00003ed00001e480000f24000076200003b100001c800000e3c00006e8000037400001ac00000d60000067c000033e000019100000c8400006120000309000017480000ba400005a200002d1000015f80000afc000054c00002a4000014780000a3c00004e60000272000013100000988000048200002410000116800008b4000042c000021600001028000081400003e200001f100000ec00000760000037e00001bf00000d4800006a40000328000019400000c30000061800002ea000017500000b20000059000002a4000015200000a000000500000025a000012c00000908000048400002220000111000007f800003fc00001e000000f000000708000038400001a600000d3000006200000310000016c00000b60000055000002a4000012e000009700000458000022c000010000000800000038000001c000000d4000006a00000300000018000000aa000005500000260000013000000880000044000001c000000e0000006200000300000015000000a800000440000021000000d0000006800000260000013000000500000028000000e000000700000018000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+148)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf82feb03dcaab00f626a803d488a00f41dc703cc64880f2148903c43f440f00ad203bc16ec0ee016203b3f1ac0ebf77003abcab00e9ed8703a3a4080e7e423039b7f600e5db5503935c740e3d220038b38200e1ca3f038313e40dfc0b8037af1640ddb8450372d1c00dbb07a036ab0840d9a79f03628d500d79f37035a6a340d5962603524aec0d38d7f034a25cc0d18592034204c00cf7d1c0339e6800cd753d0331c5280cb6d010329a3a40c964630321821c0c75c6d0319602c0c5545803113d800c34bbe03091f640c143de0300fda80bf3af502f8db900bd326e02f0bb280bb2b8d02e8a0a80b9249202e0841c0b71e2102d86a5c0b5160202d048f00b30f3302c82fbc0b107e302c010300af00ed02b7f5a40acf9f202afd9500aaf2c702a7ba080a8eabf029f9cbc0a6e3e8029783380a4dd9f028f6b1c0a2d79c028751b80a0d1a6027f397c09ecb94027723a409cc602026f0d8409abfed0266f45c098b926025ed8b8096b3e70256c548094ae8d024eae04092a85e024697d8090a2c3023e81a808e9de202366dfc08c98b3022e5a0408a9438022645080888eb0021e3088086898f02161cc408484ee020e0b6808281480205fbf40807ca101fdee3007e78ff01f5dcc407c748601edca2007a70a901e5ba840786c5b01dda9c4076684f01d59d38074659101cd8e60072624d01c582800705e5601bd718006e5ad501b565b006c58d801ad5eb006a560c01a55248068538f019d471806650da01953eb40644e3a018d34000624b9901852a3406049df017d226805e482501751b8405c460b016d17c005a456e016513cc0584423015d0ddc056430c01550c4405442c4014d0ccc05242a501450ab8050422c013d09c404e435b01350a6004c42da012d0a9c04a434801250ffc048446a011d154004645fb011519f40444744010d22f4042497b01052b800404c1800fd36d003e4ef600f5427803c526300ed501803a55f600e55f1803859c000dd6f740365eb100d58464034636000cd96c003267da00c5ac340306e0900bdc45002e749800b5dde002c7b4e00adfc5c02a833b00a61e900288b6c009e3d90026950a0096646c0249d31008e88e0022a81e0086b510020b2a1007ee1b401ebe4600770ff001cc9e6006f43b801ad7e700677944018e54c005fb3f4016f5ce0057f90c015070500503fa001319ae00488d5c0112d230040dcc800f4218003937a400d5aeb0031a24400b7699002a161c0099506002297a0007b753001b2a80005df4d0013c27c003ffd0000c2d6000213cc000452f40000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.table13]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
