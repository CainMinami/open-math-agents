import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 7.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+7)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21007) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21007) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21007=21000+162*(a+i)+7 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf55c83dfaae41d328d00e9946606ad4d30356a694168f6060b47b03059961402ccb09815b3e480ad9f2403f6a5701fb52b00f3234607991a1037e77901bf3bc80dc133e06e099d036d02101b681000d4487c06a243c032a069819503400c980b6064c05b03258f40192c7980c152ec060a97602f83d0017c1e800bc6f9805e37cb02d6da2016b6d0c0b3303c059981e02caa96816554b00b1b96a058dcb502b7f97815bfcbc0ad7a5c056bd2e02b580e015ac0680ab37c80559be302a5ede8152f6f40a8f9ca0547ce5029e3d0014f1e7c0a6257405312b9028dc928146e48c0a05f3a0502f9c027e5ab813f2d5c09e9c3e04f4e1f0275be6013adf2c09d3de604e9ef2027493a813a49d409d0b7604e85bb026a16b81350b5809a6d8804d36c402695448134aa24098cb8804c65c20260e208130710009774c004bba5f025b8c5812dc628096209804b104a0257bbf012bddf8095a53204ad29902550ff012a87f8095130404a89800253e9c0129f4e0094e23e04a711d024ea4481275224091f7ca048fbe50243c590121e2c409031b804818db0240076812003b008fbb96047ddca0235bb8811addc008d2898046944b0233e6b8119f35c08cca8204665400232cc88119664008c8478046423c022e0a18117050c08b3c740459e39022499e81124cf0087447a043a23d0218662810c3310085ec02042f600021530b010a9854084da340426d190212b12810958900843a960421d4b02108fa010847d0083f692041fb48020eca0010765000834194041a0c9020b4590105a2c8082770c0413b8602070c481038620081967c040cb3c0203ea88101f544080b7460405ba20200c518100628807f7f4803fbfa101fb38700fd9c3007e5f1c03f2f8e01f818180fc0c0807dda5c03eed2e01f65fd80fb2fe007d3f6203e9fb101f2ef400f977a007c0ad403e056a01ee1bb00f70dd407b5cca03dae6501ecc3f00f661f007a574c03d2ba501e7a8f80f3d47c079a97803cd4bb01e5fb580f2fda8078fc0403c7e0201e297080f14b7c0787a3803c3d1b01e193300f0c994077f92203bfc9001dee3880ef71c4077a31403bd18901dc8a280ee45140770d0003b868001da8b680ed45b40764d4c03b26a601d835c80ec1ae4075f7ee03afbf701d636180eb1b0c074cefc03a677d01d2e6900e9733c07410f003a087801cfef900e7f7c8073d1e4039e8ed01cea0880e750440735366039a9b101cc4fb00e627d8072e98a03974c401ca57c00e52be007280f4039407a01c5c4600e2e2300715c3c038ae1e01c2d5f80e16af8070a0d4038506901c1dca80e0ee5006fe654037f32a01bf48100dfa40406f03b403781da01ba23a80dd11d006e6074037303a01b92e600dc972c06e22fe037117e01b743c80dba1e406d0458036822c01b3bfa80d9dfd406cc77403663b801b2ccc80d9666406c4d5c03626ad01aeae700d7573806b9790035cbc501ae0e200d7070c06b6f88035b7c401ab37580d59bac06ab9820355cc001a866000d43300069f1a8034f8d401a687380d3439c06979da034bcec01a458e80d22c74068b30c034598501a27ca00d13e500683b8c0341dc601a09f980d04fcc06800bc034005e019f16100cf8b00067b1ce033d8e7019d88f00cec4780673ae00339d70019c9c800ce4e40066fefa0337f7b019b5ef80cdaf7c066c44e0336225019ac3c80cd61e006662f0033317601993d780cc9ebc06600c8033006101967d580cb3eac0653d780329eb80194a6180ca530c064ee0003276ff01931b580c98da80649fd60324fea0190f9b00c87cd806417a00320bd0019011000c80880063f0d6031f86b018e8e880c747440636a2c031b515018d5b300c6ad98062e35803171ac018a56180c52b0806248600312430018888780c44434061e88a030f44401866c180c3360c060ddc40306ee20182dd500c16e9c0606a92030354801815e200c0af0806044b003022570180c8480c064240601f020300f80017f98d00bfcc6805fad4c02fd6a5017e1e100bf0f0805f614402fb0a2017cee800be774005f15aa02f8ad4017bc0280bde01405eca7202f6539017a49b00bd24d405e7fa202f3fd101791ce00bc8e6805dd63e02eeb1e017503780ba81bc05d1ba402e8dd1017423f80ba11fc05cbe2802e5f13017185700b8c2b805c3cb402e1e5a01705d180b82e8805bdeda02def6d016f31680b798b405ba72602dd393016e06900b7034405b4aa202da550016c4f100b6278405aeef802d777c016b28c00b5945c05a6ebc02d375e016970d00b4b86405a49de02d24ef0168dc380b46e1c059ffe802cfff30165fc000b2fdfc0595a2c02cad140163b5700b1dab8058db3602c6d990162dd800b16ebc0586f1602c378a016175980b0bac805838a802c1c5401609b200b04d9005796f602bcb7a015e13a80af09d40574e9602ba74b015ca9700ae54b8057184002b8c1f015bd1a00ade8d0056cfbe02b67de015af7a00ad7bc80569a0a02b4d04015a20f80ad107c0561dca02b0ee501582ee80ac1774055fa0c02afd060157a1280abd094055a0da02ad06c0155afa80aad7d4055480c02aa4060154d7a80aa6bd4055245002a9228015401d00aa00e8054eee602a7773015376980a9bb4c054cc2402a66120152a3680a951b4054977202a4bb9015216a80a90b54054739202a39c9015189380a8c4980543f3802a1f9c0150b7600a85ba8053f8a8029fc54014ec9f00a764f4053a140029d0a0014db2f00a6d978053271a029938d014c56080a62b04052f1c802978e3014b80a00a5c048052cf140296789014ab0700a558380529a9e0294d4f014a24780a5123c0526636029331a01490bd00a485e405220c8029106401483b780a41db8051c8bc028e45c0146dd500a36ea8051a5dc028d2ee01460c500a3062805171b2028b8d8014581800a2c0c00514f28028a7930144f7480a27ba40511b120288d88014427a80a213d0050f8e20287c6f01439dc80a1cee4050c54202862a00142d1780a168bc050917e02848bf0141bc480a0de240504cf002826770140ef980a077c80502ab00281558014020a80a0105004ff75c027fbae013e421009f210404f6e5e027b72f013d74b809eba5404f4c2a027a615013ca92809e549404f19a20278ccd013c22b809e115404ef79c0277bce013b99f809dccfc04e91fa02748fd013a04c809d026004e706c027383501397d7009cbeb804e4e6602727320138f5d809c7aec04e2c70027163801386dc009c36e004df9f8026fcfc013654b809b2a5804d84b8026c25b0135d05009ae82804d41f2026a0f80134c48809a624404d0fb402687da0133fbc0099fde004cdd300266e98013333c809999e404cbc760265e3b0131a1a8098d0d404c57c60262be201311c280988e0c04c36880261b43013097380984b9c04c0478026023a012f8e00097c6fc04bd2f0025e978012f0898097844804ba09c025d04d012e4218097210c04b4e90025a747012cf9580967cac04b2dae02596d7012c74b80963a5404b0c2a0258615012beed0095f76804aeb080257584012b297009594b804aba5e0255d2f012aa7a809553d404a893e025449f0129e120094f09004a67aa02533d501295b00094ad8004a463a025231a0128938009449c0049f43a024fa1b01274c90093a63c049c2aa024e1540126454009322a004980ba024c05d0125c3c0092e1e00495032024a8190124c02809260140490fa202487cf0123fd90091fec8048ef6402477b00122f8300917c180488de402446f10121f740090fba00485cfa0242e7d0121323009099180481b7a0240dbd011fef3808ff798047db18023ed8c011eaa6808f55340479aae023cd56011e2a3808f15180477ac0023bd5f011da98808ed4c40475ad4023ad6a011d299008e94c40472a000239500011c676808e33b404709e402384f2011be76008df3ac046e9f802374fc011b675008db3a804699f20234cf9011a28d008d14640467a2c0233d160118aac008c55600461b1c0230d8d01182d6808c16b4045fb94022fdca01176e8808bb744045cbbe022e5df0116ee7008b7738045ac2a022d6150116332008b19900456d0a022b6840115344008a9a200452d2a022969501137b58089bdac044cf18022678c0112bf880895fc4044816402240b20111c6c8088e36004461ea02230f3011147a8088a3d40444276022213b01104f100882788044047e022023f010fd408087ea04043e548021f2a3010f5660087ab30043c608021e304010ed8b80876c58043a66e021d336010e5b500872da004377aa021bbd4010da1e0086d0e804358e2021ac71010d255808692ac04339680219cb3010c6b200863590042dcd20216e69010a78f00853c780428ee0021476d0109c068084e0340426140021309f01094778084a3bc042428a02121440108cb38084659c042235002111a801084f4008427a0042041002102080107d290083e948041e572020f2b801075968083acb4041c718020e38c0106dee00836f700418962020c4b10105e9e8082f4f40416b58020b5ac01056f58082b7ac0413d460209ea2010401b808200d8040f114020788a010386e0081c370040d296020694b0102d0b80816858040a4d4020526a010258900812c48040870402043820101df18080ef8c0406850020342801016450080b2280402b5c02015ae010070e008038700400ce8020067200fff78007ffbb803fee9001ff74800ff7cc007fbe6003fc19601fe0cb00fe8ee807f476803f76b001fbb5800fd9de807ecef403f48f401fa47a00fce7d007e73e403f2aa601f955300fc6fd807e37e403f0d1e01f868f00fbf95007dfca803eefb001f77d700fb816007dc0b003ed13001f689500f9a06007cd02803e593601f2c9b00f928d007c946403e3b2e01f1d9700f8b04007c581c03e1d4201f0ea100f8398807c1cc003dffbc01effde00f712a007b894c03da71001ed38800f6606007b302c03d896e01ec4b700f5e99807af4cc03d6b7401eb5b900f572f807ab97c03d4d7a01ea6bd00f44c2007a260c03d043601e821b00f3d818079ec0c03ce76401e73b000f2b1a007958cc03c9de201e4ef000f23b980791dc803c809201e404900f1c668078e33403c53ee01e29f600f115780788ab803c368a01e1b4300f09e880784f4003c0b2a01e059500eff2c0077f96003bee5c01df72e00ef43c8077a1e403bc26e01de13700eecf6807767b403ba52c01dd29600ee1e700770f3403b78f801dbc7c00eda9c0076d4d803b5c4601dae2300ecfeb00767f5803b310601d988200ec89a007644d003b13e401d89f200ebdda0075eed003ae8d201d746800eb69a0075b4d003acc6401d663100eabe600755f3003aa15401d50aa00ea4b6807525b403a847e01d423f00e9d830074ec1803a67aa01d33d500e92c60074963003a3ce001d1e6e00e8bbd80745dec03a205a01d102d00e84920074248c039f5c001cfadf00e76218073b10c039ca9c01ce54d00e6f238073791c03991ba01cc8dd00e56310072b1880393cac01c9e5500e4ba300725d14039206a01c903400e449280722490038e85801c742c00e368a8071b44c038cc3401c661a00e2f6f80717b78038af7a01c57bd00e24f28071279403877f601c3bfb00e1a6d0070d3680385c0201c2dfe00e137980709bcc0383fa801c1fd300e0c79007063c403815ea01c0af400e01ec00700f60037f97001bfcb700df73b006fb9d8037c14001be09f00decc7006f6638037a54801bd2a300de5b8806f2dc0037894e01bc4a700ddee1006ef7080376cec01bb67500dd7bb806ebddc03750da01ba86d00dcd63006e6b18037277401b93ba00dc2f4006e17a0036fddc01b7eee00dbc0f006de078036e29401b714a00db52e806da970036c71c01b638d00dae6d006d7368036abc601b55e300da3f8006d1fc003681be01b40df00d9d11006ce88003666c401b336200d962a006cb1440364ae601b257300d8f55806c7aa803621d201b10e900d84f4006c27a003605f001b02f800d7e0c806bf064035ea6601af53100d7735806bb9ac035cf1201ae78900d7044806b8224035b37801ad9bb00d697b806b4bdc03597b401acbd900d62a3806b15180357cde01abe6e00d5be0806adf0403561da01ab0ec00d54f6806aa7b4035464e01aa32700d4e2c006a71600351d6001a8eaf00d4401806a200c035025c01a812e00d39ce8069ce74034d9a401a6cd200d3316806998b0034bed801a5f6c00d2c6280696314034966601a4b3300d223e806911f00347b6e01a3db700d18080068c03c034375601a1bab00d070a006838500340ebe01a075f00d004e00680270033f41a019fa0c00cf9a48067cd24033d912019ec8900cf2fd806797ec033be6a019df3400cec518067628c033a404019d20000ce5c280672e10033895e019c4ae00cdf070066f8380336204019b10200cd1f580668fac0333a960199d4b00ccb4280665a140331fae0198fd500cc48e0066247003304ec019827500cbde10065ef08032dd4a0196ea500cb41c0065a0d8032b5ba0195adc00caa2f006551780328e62019473000ca03f806501f8032668c019334600c92e88064974403223bc01911dd00c85a880642d4403209b201904d900c7f0f8063f87c031eed0018f76800c78798063c3cc031d4c0018ea5f00c71eb80638f58031ba78018dd3c00c6b5980635ac8031a014018d00a00c64a50063252803185a2018c2d100c5af18062d78c0315f6c018afb500c54940062a4980312b7201895b900c47a600623d30031118401888c100c4119806208cc030f73a0187b9c00c3a8e8061d474030dd180186e8c00c30d300618694030a98601854c300c23d280611e8c0308264018413100c16ea0060b74c030425e018212f00c0d8a80606c50030296a01814b300c0733006039980301042018082100c00cc8060066402ff652017fb2900bfa59005fd2c402fdcde017ee6f00bf418005fa0c002fc3a4017e1d200bea63005f531802f9d12017ce8900be40c005f206002f8368017c1b300bdda3005eed1402f69d4017b4ea00bd73e005eb9f002f5024017a81200bca6c005e536002f1d0a0178e8500bc0cf005e067802ee9a601774d200bb75b805dbadc02ed090017684800bb0fe005d87ec02eb7160175b8a00baaa0005d54fc02e9da20174ed100ba44d805d226c02e849e017424f00b9df7005cefb402e6ae8017357400b9797805cbcbc02e518001728c000b913d805c89ec02e38980171c4c00b8aea005c574c02e1f5c0170fac00b84c2005c261002e0688017034400b7e86005bf43002ded58016f6ab00b782e805bc17402dd44e016ea2700b7202805b901402dbba6016ddd300b6bcd005b5e6402da274016d13a00b5f45805afa2c02d70dc016b86e00b591d805ac8ec02d57cc016abe600b52e2005a971002d3f640169fb100b4cba005a65d002d264a016932300b4666805a333402d0114016808900b3a160059d0a802cdbe20166df100b30c80059864002cb6b60165b5b00b2a9b005954d402c9e600164f3000b24828059240c02c85e801642f400b1b648058db2002c6130016309800b15390058a9c802c48b4016245a00b0f18805878c402c23f001611f700b05dd80582ee802c0b6401605b200affca8057fe5402be704015f38000af6a88057b54002bce4e015e72600af095005784a402bb650015db2700aea860057543002b9dd6015ceeb00ae4700057238002b85f0015c2f700ade7b8056f3d402b6db0015b6d700ad8808056c40402b55dc015aaed00ad2528056929402b3d140159e8a00acc37005661b802b18d60158c6b00ac33a805619d402b00b0015805700abd388055e9b802ae8c0015746000ab7348055b9a402ab8860155c4200aab108055588402a88e4015447200a9f508054fa8002a714801538a300a995a8054cad002a59820152cc100a936800549b3c02a419001520c800a8d7c80546be002a2a2c015151600a847c005423e002a0608015030200a7e8d8053f46c029e2b8014f15c00a75b48053ada0029ca80014e54000a6faa00537d50029b25e014d92f00a699800534cc00299a5a014cd2c00a63af00531d780298338014c19b00a5de70052ef380296b96014b5ca00a54f20052a7900294806014a40200a4f0900527848029307c014983e00a494c80524a6402919a00148ccf00a437200521b90029023a014811d00a3d978051ecbc028df160146f8b00a34cb0051a654028c728014639300a2ee800517740028b058014582b00a26258051312c0288ce0014467000a20530051029402875820143ac100a1a6f8050d37c0285e200142f1000a14c50050a6280284714014238900a0ef6805077b40283030014181800a0925005049200280d2e0140697009fd99004fecc8027eac6013f562009f7ba804fbdd4027d35a013e9ac009f1f1004f8f88027bc20013de10009e946004f4a2c02799c4013cce1009e0be004f05f00277708013bb84009daf0804ed784027602a013b014009d528804ea9440274968013a4b4009cf68804e7b40027325a013992b009c9c1004e4e080271b5a0138dad009c3fa004e1fcc02704200138210009bb6e004ddb70026e29a013714c009b5c0804dae04026c15601360ab009ad7d804d6bec026aac20135560009a7c5004d3e20026882c01344160099f47004cfa3402671fc01338fe00999b9804ccdcc0265bc80132de20099418004ca0c002644e201322710098e65004c73240262e10013170800988a4004c451c026175e0130baf0098300804c180402600f001300780097d71804beb8c025ea9e012f54f00977d6004bbeb0025d3ea012e9f4009723e804b91f4025bdba012dedc0096cb8004b65c0025a7a0012d3d0009671d804b38e40258590012c2c70095ea6004af5300256f68012b7b40095918804ac8c00254ddc012a6ee00950b2004a859002537b20129bd90094b29004a5944025219001290c8009458c004a2c600250b6e01285b70094014004a00a0024f55c0127aae00937db0049bed8024d4780126a3b00932518049928c024be8e0125f470092ced00496764024a8b8012545b009277180493b8402492a6012495300921ef00490f780247d040123e810091c6d0048e36802466a60123353009170d0048b8680243b820121dbe0090c35804861ac02425fa01212fd00906bc004835dc02410660120833009016d80480b68023fab2011fd59008f6800047b400023cf54011e7a9008f0fd804787ec023b92e011dc96008ebb100475d88023a3e6011d1f3008e6468047323402383ca011c1e4008de438046f21c0236e48011b724008d8e18046c7080235898011ac49008d36a80469b540234302011a181008cb6a00465b4802322d4011916a008c5fe80462ff40230d6401186b2008c0a100460508022ed18011768c008b5fb8045afdc022cd7a01166bc008b0a880458544022b8040115c02008ab5080455a84022a2e60115173008a610004530800228d9001146c8008a0bd004505e802278160113c0b0089b4b8044da5c022627e011313f00896010044b0040224de601126f300890d4804486a402238ca0111c650088b9780445cbc02223f401111fa0088642004432100220e680110734008810f00440878021f9c2010fce10087bc08043de04021e49c010f24e00876898043b44c021cf1c010e78d008712a80438954021ba4c010dd260086bfa80435fd4021a55c010d2ae00866b5004335a40219068010c834008618880430c440217ba6010bdd30085c3e0042e1f002166d2010b36800857138042b89c02151e8010a8f400851e680428f2c0213d040109e820084c96804264b40212820010940f008475880423ac002113060108982008421d004210e0020fe3a0107f1d0083d0b8041e858020dfd40106fea00835490041aa48020c080010603f0082d7a80416bd4020ac00010560000828828041441402097ac0104bd5008235080411a840208320010418f0081e298040f14c0206e64010373200819160040c8ac0205a640102d3200813f600409fb0020456801022b40080ed9804076cc02030f6010187b00809a580404d2c0201c2a0100e14008047e004023f0020079401003ca007ff70003ffb8001ff38a00ff9c5007fa75803fd3ac01fdf5600fefab007f55b003faad801fcb5a00fe5ac007f053803f829801fb76200fdbb1007eb55003f5aa801fa2f200fd178007e62c003f316001f8eb000fc758007e12c003f096001f7a8400fbd42007dc08003ee03c01f660a00fb303007d70a803eb85401f51f000fa8f6007d213803e909c01f3e0200f9f01007cd04003e682001f2a4e00f9527007c816803e40b401f165c00f8b2e007c316803e18b401f028400f8142007be03803df01c01eeea800f7753007b938803dc9c001edac200f6d61007b432003da19001ec70e00f6386007af3f003d79f801eb2f600f597b007aa44803d522401e9f1600f4f89007a551003d2a8801e8b3e00f459f007a05b003d02d801e778a00f3bc500798f2003cc79001e59d000f2ce600793eb003c9f5801e460c00f23050078f0c803c786401e324200f19200078a1c003c50dc01e1e8200f0f41007852a803c295401e0ad800f056c0078046803c023401df75800efbab0077b5d003bdae801de3c800ef1e40077412003ba09001dc63400ee3180076f29003b794801db2c200ed95e0076a48003b524001d9f4000ecf9f007655e003b2aec01d8bf400ec5fa0076096803b04b401d789000ebc480075bbb803adddc01d651600eb28a00756e2803ab71401d51d000ea8e80075212003a909001d3eb800e9f5c0074d68003a6b4001d2bd000e95e7007489e003a44f001d194200e8ca100743dd803a1eec01d05b400e82da0073f080039f84001cf25c00e792e0073a2f0039d17801cdf0800e6f8400735690039ab4801ccc1e00e660e00730a90039854801cb94a00e5ca50072bea80395f5401ca66800e5334007272a0039395001c931600e498a00720118039008c01c764000e3b200071b428038da1401c63a600e31d300716960038b4b001c475000e23a70070f6380387b1c01c344400e1a220070ac08038560401c218c00e10c500705fe00382ff001c0ea800e0754007013a803809d001bfb9200dfdc9006fc708037e38001be83000df418006f7b40037bda001bd55400deaa9006f3038037981c01bc30e00de187006ee5c003772e001bb02a00dd814006e9b000374d7801b9d8a00dcec5006e50f8037287c01b8a8a00dc545006e04d8037026c01b782600dbc13006dbb58036dda801b65a400db2d1006d70c8036b85c01b52c400da962006d25b003692d401b370800d9b84006cb7d80365bec01b1bca00d8de5006c4af0036257801b09ac00d84d6006c0288036014001af7fc00d7bfd006bb938035dc9c01ae53800d729c006b7180035b8c001aca1c00d650e006b03c003581dc01ab7f600d5bfb006abb180355d8801aa5a000d52cf006a7208035390001a938a00d49c4006a28f0035147801a80ec00d40760069dda0034eed001a6e5000d372600699550034caa801a5be000d2df000694bb0034a5d801a49e200d24f10069039003481c801a37cc00d1be60068bb500345da801a25f200d12f80068738803439c401a142000d0a1000682bb003415d401a021e00d010f0067e4e8033f270019f00400cf80100679cc8033ce60019de4400cef2200675478033aa38019cc5200ce62900670db803386dc019ba5000cdd280066c6980336348019a90000cd480006681000334080019975200ccba900663a500331d28019858200cc2c10065f218032f90c01973c400cb9e00065abb0032d5d8019621e00cb10f00656538032b29c019503a00ca81d00651c080328e040193e1a00c9f0d0064d4400326a20019239a00c91cc00646b8003235c001911c400c88e2006422880321144019000600c80030063dd00031ee7c018ee7400c773a00639730031cb98018dd0600c6e8300634f90031a7c8018cb3600c659a00630b8003185c0018ba4800c5d230062c6880316340018a8fe00c547f00628118031408c018976c00c4bb400623b280311d9401885fc00c42fe0061f550030faa4018749800c3a4c0061af88030d7c001862e000c316e00614680030a33c018495400c24aa006103c003081e0018389600c1c4b0060c0400306020018278c00c13c600607c800303e40018168600c0b43006036e00301b7001804de00c026f005ff14002ff898017eb2800bf594005f8a2802fc514017d9d200bece9005f448802fa244017c03200be018005edec802f6f64017af6400bd7b2005e9b4802f4da40179e7a00bcf3d005e579002f2bc80178d2c00bc695005e122002f09100177c1800bbe0c005dcdf802ee6fc0176ace00bb567005d8a3002ec5180175a3200bad19005d470802ea38401749a600ba4d3005d04b802e825c01738a400b9c52005cc19002e60c8017281c00b940e005c7ea802e3f44017174600b8ba3005c3b1802e1d8c01706d600b836a005bf99802dfccc016f62000b7b10005bb75002ddba8016e5a200b72d0005b749802dba4c016d4c200b6a61005b31d002d98e8016c41600b620b005aeee002d7770016b35400b59aa005aad4002d569c016a34600b51a3005a6b1802d358c016929e00b494f005a2a7002d1538016822800b41140059e74002cf3a0016719e00b38cf0059a61002cd304016614800b30a4005964b002cb24c01650d600b286b0059222002c9110016404600b20230058e08802c70440162fec00b17f600589f2802c4f940161f9a00b0fcc00585e0802c2f040160ef200b077800581b0002c0d80015fe7800aff3c0057d99002becc8015ee6800af734005798b802bcc5c015de5200aef290057581002bac08015cdde00ae6ee0057174002b8b9c015bdc400adee20056d73802b6b9c015adee00ad6f7005696a002b4b500159d6e00aceb7005655d802b2aec0158d6200ac6b00056152802b0a940157d6a00abeb40055d54802aeaa00156d4a00ab6a40055562802aab140154d6200aa6b10055151002a8a880153d2000a9e900054d4b802a6a5c0152d6600a96b30054964002a4b200151dae00a8ed6005457d002a2be80150de000a86f00054160002a0b00014fd5800a7eac0053d658029eb2c014ed1000a768700539488029ca40014dd1c00a6e8d005355c8029aae4014cd8c00a66c6005317400298b9c014bda200a5ed00052d8700296c38014ae2000a5710005299f80294cfc0149e4c00a4f26005258d00292c680148e7200a4739005219e80290cf40147ea400a3f520051dc28028ee140146f4600a37a300519e58028cf2c0145fc600a2fe300516010028b008014506200a2830005123e002891f0014410400a20810050e718028738c01431ee00a18f70050a900028548001422ba00a115b00506c480283624014132000a098f00502df002816f401403bc00a01de004fefb0027f7d8013f46a009fa35004fb2f8027d978013e4b2009f259004f74f8027ba7c013d562009eab1004f37a00279bd0013c64a009e325004ef9580277cac013b696009db4b004ebc800275e40013a77e009d3bf004e7ee00273f700139862009cc30004e43080272184013890a009c484004e04d00270268013798a009bcc4004dc790026e3c80136a2c009b515004d8a10026c5080135adc009ad6e004d4c10026a6080134bac009a5d6004d10d8026886c0133ca20099e51004cd4c00266a600132da800996d4004c99600264cb00131ed00098f68004c5ca80262e540130fbe00987df004c20a0026105001300a20098051004be4e8025f270012f1c800978e4004b8bc8025c5e0012dbb20096dd9004b50d0025a868012ccc80096664004b14d00258a68012bda40095ed2004ad9e80256cf0012af1e009578f004aa0080255004012a07e009503e004a6490025324801291c600948e3004a28e80251474012830e00941870049ef28024f790012747c0093a3e0049b5b0024dad801265fe00932ff00497b30024bd98012576e0092bb600494090024a04801248ee00924770049068002483400123aba0091d5d0048ccc002466600122bd200915e90048922802449140121d2e0090e97004859080242c840120f28009079300482010024100801200ae00900570047e6c0023f360011f27c008f93e0047add8023d6ec011e43a008f21d00477340023b9a0011d5a0008eacf004739680239cb4011c722008e3910046ffc00237fdc011b8dc008dc6e0046c6d00236368011aa54008d52900468c7002346380119bfc008cdfe004654580232a2c0118df4008c6f900461b680230db40117fc6008bfe30045e208022f104011713e008b89f0045a980022d4c00116338008b19c00457310022b98801155a6008aad200453a880229d440114768008a3b4004500f0022807801139500089ca80044c96802264b40112b7c00895bd004491b002248d80111d600088eb0004459280222c940110f080088783004421b802210dc01101a200880d10043eb50021f5a4010f3fc00879fe0043b4f8021da78010e63c008731e00437c88021be44010d7fa0086bfc00434488021a244010ca40008652000430da802186d4010bc260085e130042d5f00216af8010ae8c008574600429e200214f0c010a096008504b00424c7002126340108bc600845e2004213b802109d80107dfc0083efd0041dc80020ee40010700a00838050041a410020d2080106240008312000416d88020b6c401054700082a38004136b00209b5801046b4008235a0040ff000207f8001039420081ca10040ca6802065340102be600815f3004094a80204a540101e5c0080f2e00405f580202fac0101134008089a0040296802014b401003d400801ea003ff48001ffa4000ff672007fb38003fbf5801fdfac00fe92c007f496003f899801fc4cc00fdb98007edcc003f546801faa3400fce80007e740003f203801f901c00fc17a007e0bd003ecf7001f67b800fad58007d6ab003e9ad001f4d6800fa02c007d016003e681801f340c00f934e007c9a7003e325001f192400f8608007c304003dfdb801efed800f78b8007bc5c003dc98801ee4c400f6b9a007b5cd003d936001ec9b000f5e52007af29003d5fe001eafec00f5162007a8b0003d2ba801e95d000f449c007a24e003cf83801e7c1c00f37d40079bea003cc72801e639400f2b5c00795ae003c92e801e497400f1de80078ef4003c5df001e2ef800f110a0078884003c2a6801e153400f03e000781f0003bf57001dfab800ef7420077ba1003bc32801de19400eea4a0077525003b8fa001dc7cc00edd400076e9f003b5b4001dada000ed0740076839003b287001d943800ec3ae00761d7003af51001d7a8800eb6c80075b63003ac2a801d614c00eaa5c007552e003a8f9801d47cc00e9d940074eca003a5cd801d2e6800e91020074881003a2a7001d153800e7de80073ef40039dec001cef6000e713c007389e0039ac1001cd60800e6474007323a003978a801cbc5400e580a0072c050039467801ca33c00e4b36007259a0039141801c8a0c00e3e740071f3a0038e0a801c705400e31ec00718f60038af7801c57bc00e257400712ba00387d6801c3eac00e196c0070cb500384c5001c262400e0cd8007066b00381ab001c0d5800e009c007004e0037e89801bf44c00df40e006fa060037b75801bdbac00de786006f3c30037864801bc32400ddb76006edbb0037556801baab400dcf00006e780003723a001b91d000dc2fe006e17e0036f29001b794800db6aa006db550036c21001b610400daa5e006d52e0036931001b498800d9ea6006cf530036617001b30b800d91f8006c8fc0036306001b182c00d85fa006c2fd0035ff8801affc400d7a3e006bd1d0035cff801ae7f800d6dd0006b6e800359f4001acfa000d61b4006b0d900356f5801ab7a800d5626006ab13003540f801aa07c00d4a6a006a535003510d801a886c00d3e320069f190034df9801a6fc800d31be00698df0034afa001a57d000d25d800692ec0034804001a402000d1a580068d2c003451b801a28d800d0e5a006872d003421c801a10e000d025a006812d0033f238019f91c00cf6bc0067b5e0033c490019e24800ceb280067594003394f0019ca7800cdf520066fa900336698019b34c00cd4060066a02003339400199ca000cc8600066430003309e801984f400cbcc60065e620032dc600196e3000cb17e00658bf0032ae50019572400ca5a000652d000327ec80193f5c00c9a0c0064d0600325010019280800c8e28006471400322068019103400c823200641180031f180018f8bc00c765a0063b2c0031c320018e19000c6b5800635ac003196f0018cb7400c60020063001003168f8018b47800c54c40062a6200313c180189e0c00c494a00624a400310d4801886a000c3d860061ec20030df480186fa400c322e00619170030b218018590800c26ac006135500308460018422c00c1b8e0060dc7003057380182b9800c1010006080700302918018148c00c04c00060260002ffca0017fe5000bf970005fcb8002fce10017e70800bee00005f700002fa058017d02800be294005f14a002f7418017ba0c00bd77a005ebbd002f4808017a40400bcc3e005e61f002f0460017822c00bbb68005ddb4002ed6d00176b6400bb080005d840002eabd001755e800ba540005d2a0002e7e780173f3c00b99d2005cce8002e51d801728e800b8ee8005c774002e25a801712d400b83ee005c1f7002df9b8016fcdc00b78d0005bc68002dcd58016e6ac00b6dc0005b6e0002da070016d03800b62b6005b15b002d7400016ba0000b5774005abba002d47f0016a3f800b4c72005a639002d1cb80168e5c00b41c2005a0e1002cf238016791c00b37000059b80002cc4a8016625400b2bbc00595de002c9aa00164d5000b216800590b4002c6e80016374000b162a0058b14002c4288016214400b0b18005858c002c16580160b2c00afff20057ff9002bea58015f52c00af54c0057aa6002bc030015e01400aeac40057562002b9608015cb0000ae00c0057005002b6920015b49000ad4fe0056a7f002b3f200159f9000aca720056539002b15280158a9400abfdc0055fee002aea50015752000ab5180055a8c002abf580155fac00aaa4c0055526002a939001549c800a9fa40054fd2002a6930015349800a95140054a8a002a3ef00151f7800a8a280054514002a13e801509f400a7fe40053ff10029e9a0014f4d000a74fa0053a7c0029be68014df3400a6a840053542002994f0014ca7400a5fea0052ff5002969d8014b4ec00a557e0052abf00294150014a0a400a4b4200525a0002917400148ba000a407e005203f0028ed00014768000a35f00051af80028c2d0014616800a2b7800515bc00289a000144d0000a21a000510d0002871f801438f800a17740050bba00284910014248800a0d10005068700281f800140fc000a02b200501590027f6a0013fb50009f84a004fc250027cd28013e694009ee30004f7170027a500013d280009e422004f21100277bf8013bdfc009d9e4004ecf200275380013a9c0009cfcc004e7e500272a300139518009c5d0004e2e8002702580138128009bba0004ddcf0026da480136d24009b152004d8a90026afe801357f4009a6e4004d3720026876001343b00099cd4004ce6a00265ff00132ff4009931a004c98d002638400131c1c00988f8004c47c00261028013080c0097ee0004bf700025e720012f39000974cc004ba650025bef0012df780096ade004b56f00259708012cb8400960d0004b06800256f58012b7ac00956d2004ab6900254858012a42c0094d48004a6a300250de801286f40093eb80049f5c0024e668012733400934aa0049a550024bf600125fb00092b060049583002498800124c3c0092114004908a002470c8012386400917140048b8a0024486801224340090d0e0048687002420c80121064009035a00481ac0023f9d8011fce8008f9680047cb40023d1d8011e8ec008ef8c00477c60023ab10011d588008e5f600472fb00238418011c208008dc460046e2200235e28011af14008d2b6004695b002337f80119bfc008c95800464aa0023114801188a4008bfaa0045fd50022ebb801175dc008b61e0045b0e0022c5000116280008ac48004562400229d580114eac008a2aa0045155002277980113bcc00899320044c990022520001128fc0088fac00447d600222a98011154c00885f200442f9002204e001102700087c500043e280021dfd8010efec008734c00439a60021bab0010dd5800869f000434f800219510010ca840086084004304100216fa0010b7d000857260042b9200214958010a4ac0084dbe00426df002123e801091f4008446400422320020fed80107f680083afc0041d7e0020da080106d04008322600419130020b6000105b0000828c200414610020902801048140081f4e0040fa700206c30010361800816920040b49002048b001024580080daa00406d4002024b0010125400804a40040251002000380100014007fb6e003fdb7001fdb9800fedc8007f270003f938001fb73800fdb9c007e950003f4a8001f931000fc988007e02a003f015001f6e5800fb72c007d73a003eb9d001f4bb000fa5d8007ce4e003e727001f279800f93cc007c540003e29f001f032800f8194007bc3e003de1f001edee000f6f6c007b372003d9b9001ebbc000f5de0007aa80003d540001e97c000f4be0007a142003d0a1001e736800f39b0007986a003cc35001e4f2800f27900078f2e003c797001e2b5000f15a0007863a003c31c001e083000f04140077d9e003becf001de4b800ef25c00774ae003ba57001dc18800ee0c40076bd4003b5ea001d9e1000ecf04007631c003b18e001d7a2000ebd0c0075a04003ad01001d573000eab98007514e003a8a7001d335000e99a8007483c003a41d001d0f2000e87900073f800039fc0001cecc800e766400736ec0039b75001cca9000e65440072e8a0039745001ca94800e54a4007262a0039315001c883000e44180071db00038ed8001c65e800e32f400715260038a93001c43d000e21e80070c720038639001c210800e108400703d800381ec001bfe1800dff04006fb2a0037d94001bdba800dedd4006f2b20037959001bb9f800ddcfc006ea220037511001b979800dcbcc006e1aa00370d4001b762000dbb10006d9160036c8b001b54c000daa60006d0fa003687d001b334000d99a0006c8a80036454001b117800d88bc006c0260036013001af02800d7814006b7f00035bf7001acf2800d6790006af8a00357c5001aad2800d5694006a7300035398001a8c2000d460c0069ef20034f79001a6b3800d359c006967c0034b3e001a49a000d24d00068e74003473a001a2a0000d14fc00686820034340001a0a4000d05200067e6a0033f350019e91800cf48c00676240033b120019c7d000ce3e80066dc200336e10019a70800cd38400665f200332f9001987d000cc3e80065dba0032edd001965d800cb2e8006553c0032a9e001944a000ca2500064d42003269f0019245000c922400644ec00322760019048000c823c0063d1c0031e8e0018e49000c724800635060031a820018c45000c62280062d1000316880018a45000c522800625240031292001884b800c425c0061d1a0030e8d0018651000c328800615140030a8a0018446000c22240060d2400306910018254800c12a0006056800302b30018066800c0334005fde6002fef30017e77000bf3b8005f5ee002faf70017c8e800be470005ee4c002f7260017aa3000bd518005e6c2002f36100178b9800bc5cc005df1c002ef8e00176d0000bb680005d764002ebb200174ed000ba768005cfd2002e7e8001730a800b9854005c866002e4310017121800b890c005c09c002e04e0016f35800b79ac005b914002dc8a0016d48000b6a40005b146002d8a20016b5d000b5ae4005a98e002d4c70016977000b4bb8005a210002d1080016782000b3c0c0059a62002cd3100165a9800b2d4c00592b0002c95800163c0800b1e000058b54002c5aa00161ec000b0f5c00583fa002c1fd001601a800b00d40057cc4002be620015e41800af20c0057550002baa80015c63000ae3140056dd2002b6e90015a8c000ad4600056658002b32c00158a7800ac53c0055ed4002af6900156cd000ab668005578e002abc700154f4800aa7a40055016002a80b001530f800a987c00548d2002a4680015148000a8a400054164002a0b10014f6b800a7b5c0053a180029d0c0014d9c000a6cdc00532aa00299550014bc1000a5e080052b36002959b00149de000a4ef000523e200291f10014810000a40800051cd20028e69001464f800a327800515940028aca0014486000a24300050e90002874600142c4800a1620005078c00283c50014104800a08240050074002803a0013f2d8009f96c004f92c0027c950013d720009eb90004f22800279140013ba58009dd2c004eb26002759200139e28009cf14004e3ec00271f5001381e0009c0f0004dd3a0026e9d00136788009b3c4004d64e0026b2600134b68009a5b4004cf7c00267be00132ff000997f4004c8800026440001314300098a18004c17800260bb0012f7d80097bec004bab20025d590012dd880096ec4004b3ee00259f70012c1100096084004acee00256770012a54800952a4004a5e400252f000128a5000945280049f140024f8a00126f38009379c00498580024c2c001253b800929dc004915e00248af001237880091bc00048a7e002453e00121c680090e3400483bc00241de00120120009008c0047ccc0023e660011e5b8008f2dc00475e20023af10011caf8008e57c0046f9800237ca0011b130008d89800468fc002347e001195a0008cad0004620c002310400117a58008bd2c0045b440022da000115fb0008afd800454a20022a5100114508008a2800044de000226f000112b200089590004476c00223b6001110e0008887000440e600220730010f6180087b0c0043a5c0021d2e0010dc180086e0c00433ce00219e70010c27000861340042d4800216a40010a8a0008545000426f6002137b00108f4800847a400420a60021052001075800083abc0041a340020d1a00105c600082e30004139c00209cd001042e000821680040d8000206bf0010297800814bc00406f4002037a00100ef0008077800400900020048000ff5c0007fadc003fa52001fd29000fdd20007ee90003f44c001fa26000fc488007e244003edea001f6f5000faa80007d540003e762001f3ae000f9190007c8c4003e15c001f0ad000f7908007bc80003db38001ed9c000f60e8007b074003d51a001ea8d000f4800007a400003cef0001e778000f30080079804003c8f6001e47b000f17180078b8c003c286001e142000efe400077f20003bc98001de4b000ee6080077304003b672001db39000ecd7000766b8003b04a001d824000eb4b80075a5c003aa3e001d51f000e9cb80074e58003a438001d21c000e8438007421c0039e1a001cf0c000e6c18007360c00397fe001cbff000e5300007298000391de001c8ef000e3c800071e400038c16001c60a000e24d000712680038612001c309000e0be800705f40038002001c001000df488006fa440037a3c001bd1e000ddca0006ee500037460001ba30000dc5b0006e2d80036e46001b721000dad70006d6b80036832001b419000d9610006cb08003629e001b14f000d7f10006bf880035cc2001ae61000d66f8006b37c00356ba001ab5c000d4fa8006a7d40035112001a888000d38580069c2c0034b0e001a587000d215000690a80034586001a2c3000d0b0000685800033ffe0019fff000cf3f000679f80033a260019d13000cdde00066ef000334aa0019a55000cc7e000663f00032f1a001978d000cb2000065900003299c00194ce000c9af00064d7400324000019200000c848000642400031e7c0018f3d000c6e58006372c00318be0018c5f000c57800062bbc00312f6001897b000c4108006207c0030d9e00186cf000c2ad8006156800307e600183f3000c14d00060a6800302bc001815e000c0018006000c002fd7a0017ebd000bea60005f530002f7c20017be1000bd4b0005ea58002f2700017938000bbf58005dfac002ed220017691000ba9f0005d4f8002e7ce00173e6000b94b0005ca58002e2880017144000b7f98005bfcc002dd520016ea7000b6aa8005b550002d7de0016bef000b5588005aac4002d2a00016950000b3fb00059fd8002cd38001669c000b2ac00059560002c7f400163f9000b15c00058ae0002c2d6001616a000b00b8005805c002bd900015ec8000aec480057620002b86a0015c34000ad6a00056b50002b3100015988000ac15000560a8002ada400156d2000aacd80055668002a89a001544d000a98300054c10002a3a200151d1000a842800542100029ea40014f52000a70400053820002998c0014cc6000a5c300052e1800294980014a4c000a480000523f80028f3a001479d000a3338005199c0028a240014512000a1eb80050f5c002855200142a9000a0b8800505c4002809000140480009f870004fc380027ba40013dd20009e4e8004f27400276bc0013b5e0009d0f0004e87400271ca00138e50009bd28004de940026cd4001366a0009a8d8004d46c00267e400133f200099568004cab000262e0001316f000981e0004c0f00025e240012f1200096f80004b7bc002596e0012cb600095bf8004adfc00254780012a3c00094840004a4200024fc400127e1000935e00049af00024b18001258b000922c0004915c0024676001233b00091090004884800241d800120ec0008fe300047f180023d360011e9b0008ead0004756400238740011c3a0008d9280046c9400233f600119fb0008c73000463940022f6400117b20008b4a80045a540022acc00115660008a2900045148002265e001132f000890b0004485800221e200110f100087e580043f2c0021d2e0010e9700086ba800435d400218c40010c62000859e80042cf4002143c0010a1d0008474800423a00020f9400107ca000834f00041a780020b1a001058d0008239000411c800206a000103500008115000408a8002021c001010e0007ff58003ffac001fda8000fed40007ed48003f6a4001f936000fc9b0007dc08003ee00001f4d2000fa690007ca38003e51c001f062000f8310007b958003dca8001ec38000f61b0007a870003d438001e820000f41000079808003cc04001e3ca000f1e5000786e0003c36c001dfa8000efd300077700003bb80001db78000edbc00076618003b30c001d754000ebaa00075558003aaa8001d326000e99200074430003a218001cee0000e770000733c000399dc001cac2000e561000723280039194001c6ba000e35c000712800038940001c278000e13c0007018000380c0001be56000df2b0006f17800378bc001ba56000dd2b0006e15000370a8001b64c000db260006d0d8003686c001b236000d91a0006c0d00036068001ae14000d70a0006b0300035818001aa2e000d5170006a138003509c001a632000d317000690000034800001a20c000d1060006809000340480019e38000cf1c00067118003388c0019a20000cd100006619000330c8001969e000cb4e0006539800329cc00192f8000c97c0006444800322200018f12000c789000634700031a340018b3a000c59c0006259000312c80018794000c3ca000616d80030b6800183d2000c1e90006078000303c00017ffc000bffe0005f880002fc3c0017c3c000be1e0005e8d0002f4680017878000bc3c0005da20002ed1000174ac000ba560005cb58002e5ac00170f0000b8780005bc88002de440016d6e000b6b60005ae58002d72c00169c8000b4e400059f70002cfb40016606000b303000590e0002c86c0016262000b131000582a8002c1540015ee8000af74000574e8002ba740015b6c000adb600056670002b3380015800000ac0000055908002ac800015464000aa3100054a50002a52800150e2000a87000053b800029dc00014d2c000a69600052d9800296cc00149c4000a4e2000520480029020001465c000a32e00051210002890800142de000a16f0005047000282340013f620009fb00004f6380027b140013bf00009df80004e8d0002746800138780009c3b0004db600026db0001354a0009aa50004ce900026748001320200099000004c16800260ac0012e98000974c0004b3b000259d40012b2a00095950004a5e800252f400127cc00093e5000498e00024c7000124a0000925000048c500024624001217400090ba00047f880023fc40011e460008f23000472d000239680011b200008d900004658800232c400117e80008bf4000459580022cac00114b60008a5a00044c700022634001116e00088b700043f980021fcc0010e5e000872e0004334800219a00010b5a00085ad000427280021394001084a000842500041b900020dc8001056400082b100040f18002078c00102240008112000402b8002015c000ff340007f9a0003f680001fb40000fc3c0007e1d0003eaa8001f550000f9220007c910003de38001ef18000f61a0007b0d0003d258001e92c000f31000079880003c630001e318000f03c000781e0003bae0001dd70000ed4a00076a50003af80001d7c0000ea7e000753f0003a3f0001d1f4000e78800073c300039830001cc18000e49e000724f00038d10001c688000e1f000070f8000381c0001c0dc000defe0006f7f00037618001bb08000dc060006e0300036ad8001b568000d9780006cbc00036038001b01c000d69e0006b4f000354c8001aa64000d3c400069e200034988001a4c4000d106000688200033e380019f1c000ce600006730000334300019a18000cbb000065d80003298000194c0000c908000648300031e300018f18000c64800063240003140000189fc000c3a400061cf0003095800184ac000c116000608a0002fef00017f78000be700005f380002f4280017a10000bbc60005de20002e9e000174f0000b91a0005c8d0002df280016f94000b6a00005b500002d5d00016ae4000b4180005a0c0002cb080016584000b16c00058b60002c0d80016068000af0c00057860002b7080015b84000ac6200056310002acb00015658000aa16000550a0002a35000151a8000a7be00053df00029a380014d18000a55200052a9000290b8001485c000a2f6000517a0002875000143a4000a09c000504e00027d980013ecc0009e380004f1b000273e800139f40009bc80004de400026a700013538000997c0004cbe000260e8001307400097040004b81000257900012bc800094be0004a5f00024ec00012760000928800049440002459000122c80009042000482100023c900011e440008e1200047090002339800119c80008be400045f200022b4000115a000089ac00044d6000222480011124000876c00043b6000219580010cac000854600042a3000210d0001086800083220004191000208580010428000810c00040860002008800100440007f380003f9c0001f888000fc440007d0e0003e860001f010000f8080007aee0003d750001e780000f3c000078d60003c6b0001dfa0000efd000076de0003b6f0001d798000ebcc00074dc0003a6d0001cf68000e7b400072e200039700001c770000e3b800070e000038700001bf48000dfa40006ec200037610001b740000dba00006ccc00036660001af38000d7980006ad000035670001a7d8000d3e800068fa000347d0001a0b0000d0540006736000339a00019950000cca8000655600032ab000191c0000c8e0000638600031c300018a58000c52c00061ac00030d5000182e8000c1740005fd20002fe900017b98000bdc80005dee0002ef700017410000ba080005c1c0002e0e00016ca8000b6540005a580002d2c000165d8000b2ec00058980002c4c00015ec0000af5c00056da0002b6c000157f8000abfc000551c0002a8e000150e0000a870000536a00029b500014a50000a52400051dc00028ee000143e8000a1f00005022000281100013d580009eac0004e860002742000136880009b3c0004cdc000266e0001301000098080004b4000025a0000129d800094ec00049bc00024de0001233800091980004808000240400011d180008e88000468c0002346000117480008ba000045120002289000111280008894000438800021c400010af0000857400041f200020f9000104c80008264000407c000203d0000fec00007f600003efc0001f7d0000f9200007c900003da00001ecf0000f36000079b00003c360001e1b0000ede800076f40003ac60001d630000e8280007414000396c0001cb50000e2d0000716800038240001c120000dd600006eb000036aa0001b550000d8100006c08000356a0001ab50000d2e0000696c00034060001a030000cd9800066cc00032b000019580000c7e800063f4000317600018bb0000c37000061b4000303a000181d0000bea00005f500002ef6000177b0000b9380005c980002db200016d90000b4580005a2c0002c8c00016450000af6000057b00002b4800015a40000aa58000552c00029e600014f30000a55000052a800028d400014690000a16000050b000027c000013df00009c880004e4400026880001344000098400004c20000257e00012bf000094080004a00000246e000123700008fa000047d0000236400011b100008b9000045c80002274000113a000087c000043e0000216e00010b70000838800041c00002062000103100007f580003fac0001f4e0000fa700007b480003da40001e680000f33000077880003bc40001d660000eb30000736800039b40001c5c0000e2e00006f3800037980001b420000da000006b5000035a80001a540000d2a000067a000033d000019780000cbc00006480000324000018a40000c52000060d8000306c00017c60000be300005d300002e9800016e60000b73000059d80002cec00016020000b01000056980002b4c00015340000a9a0000537800029bc00014740000a3a00004ff800027fc00013b000009d700004d20000269000012dc000096e000049e800024f4000121c000090d00004718000238c000115c00008ae00004430000221800010aa00008550000412800020940000ff800007fc00003e680001f340000f4200007a100003ba00001dd00000e880000744000038e00001c700000df400006fa000036600001b300000d4c00006a6000033e800019f40000ca200006510000317000018b80000c14000060a00002f18000178c0000b8800005c400002ce800016740000ae6000057300002a8000015400000a5a000052d00002848000142400009ce00004e6000026700001338000095a00004ad00002470000123800008dc000046d0000227000011380000860000043000002080000103c00007da00003ed00001e500000f28000076000003af00001c780000e3c00006da000036d00001aa80000d54000066a0000335000018f80000c7c000060c0000306000017480000ba000005aa00002d5000015b80000adc0000536000029a000014100000a0800004d6000026b0000128000009400000476000023b000011300000898000041a000020d00000fc800007e400003c800001e400000e680000734000036e00001b700000d18000068c0000324000019100000c28000061400002e6000017200000af8000057c00002900000148000009b800004dc00002480000124000008a00000450000020a0000105000007a000003d000001cc00000e6000006b8000035c000019400000ca000005f000002f8000016800000b400000538000029c0000130000009800000458000022c00001040000082000003c000001e000000d2000006900000300000018000000b00000058000002680000134000008e0000047000001f000000f8000006a00000350000016000000b0000004a0000024000000e80000070000003000000180000008000000400000012000000900000010000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+154)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf832c003dcb6ac0f629c103d492d00f41f7303cc6ca40f2165c03c445d00f00d2b03bc1fb40ee02de03b3f7d80ebf89703abd0c00e9efb503a3ad680e7e641039b85800e5dcdc03935f240e3d3d2038b3aa80e1ca1a038316d80dfc1e3037af3400ddb82f0372d0380dbaec1036aad5c0d9a6df036289b80d79e21035a69300d5960503524af00d38df8034a29080d185d9034209480cf7dad0339e4b00cd748a0331c2200cb6c610329a0b00c96418032183480c75c1303195fc40c553e103113e500c34afb03091f900c144ab0301029c0bf3cc102f8e1d00bd346502f0c3d80bb2cf102e8a4b00b9263602e086880b71e0e02d868d00b5171b02d04d200b30f7102c82dec0b1083002c011c80af010302b7f7800acfa4f02afd8340aaf2a902a7bab40a8eaa7029f9f8c0a6e4af029788700a4de7d028f6cd00a2d76f028753f00a0d1a1027f385009ecb6a02771eb009cc4b9026f08dc09abf640266f0a8098b925025eda60096b36e0256c200094ade1024eab68092a81602469430090a232023e7d5008e9cf0023664fc08c9617022e4d9408a909d02263a380888c53021e29b008687f70216162c0848328020e038c0827f130205f1d80807aa501fde36007e76dd01f5d45807c733001edc51407a6fcd01e5b8b40786c4501dda80407667c301d596c8074639801cd878807260a601c57a300705d6d01bd6e0c06e5a0801b55fec06c565401ad519c06a53ba01a547d4068510e019d3dc40664e5b019534780644c47018d2da40624a3d0185258c0604895017d1f6c05e4686017517dc05c44c6016d12b005a441401650e640584275015d0d9c05642ef0155096405441b6014d04dc05241ce01450798050416a013d08f804e41e8013509dc04c432d012d0ec404a437d01250f540484483011d16dc046474c0115214004449c2010d2cc40424b9f010533480404e3d00fd3db003e509900f546f403c532900ed533003a568a00e5602403859d100dd6ef80365e1b00d58134034635d00cd98cc03268f500c5b1580306f3400bdc6f802e758500b5e1e802c7af200adfb5002a829a00a61cec0288a74009e3b3c02693f00096629c0249d14008e8848022a7790086b608020b28f007ee09001ebcea00770aa001cc943006f3ff001ad6cb00677758018e592005fb760016f52e0057f650015068e00503e7401318a000488a140112d740040df1000f432400393bdc00d5ba20031a15000b76e1002a15ac00994a700229658007b768001b2a3c005debe0013c1c8003ffe1000c2f34002147a000453dc0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.table7]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
