import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 25.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+25)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21025) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21025) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21025=21000+162*(a+i)+25 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf64083dfb1fc1d32d520e996a706ad6918356b484168fc700b47e3705997bf02ccbdf815b447c0ada23d03f6b3f81fb59fc0f323be07991dd037e8f081bf47840dc198006e0cc0036d1b081b68d7c0d44eba06a275c032a1b801950dc00c984f8064c27c0325a130192d08c0c158c8060ac6402f855c017c2ae00bc76d405e3b6a02d6f71816b7b840b3370a0599b8502cac500165627c0b1c1a8058e0d302b818c815c0c640ad81ca056c0e402b59af815acd700ab3e860559f4102a6061015303000a8ffc80547fe4029e55d014f2ae80a62cc0053165e028de118146f0880a065e405032f2027e751013f3a8809ea12804f50940275d7c813aebe409d43fc04ea1fb0274ab5013a55a809d110204e8881026a2e88135174409a72da04d396d02696960134b4ac098d15c04c68ac0260f9601307cac0977a0004bbd00025ba1f812dd0f809626fa04b137c0257d59012beac8095ac0604ad60202552cc012a966009519ec04a8cf50254067012a0338094e9b604a74da024ec0001275ffc091ffc2048ffe10243e098121f04c0903a1e0481d0e02402ae8120157408fc336047e19b0235d1d011ae8e808d2d7204696b70233f7e0119fbec08ccf6804667b40232dee81196f7408c88660464433022e1f201170f8c08b417a045a0bd0224a41011252040874678043a33c02186d6010c36b0085ede2042f6f102153a1810a9d0c084dc9a0426e4d0212bce81095e6c0843d6c0421eb602109e701084f30083fa28041fd12020ed8581076c280834530041a297020b4e98105a74c082794e0413ca702071b101038d8408199d0040cce70203f5f8101fafc080ba0e0405d070200d230100691807f826a03fc13401fb44400fda21807e62b003f315801f82a400fc152007ddea403eef5101f673f00fb39f007d440c03ea20601f2ff700f97fb807c0fde03e07ef01ee32200f7190c07b613403db09a01ecd6e80f66b7407a5bf803d2dfa01e7bdf00f3def8079ae0a03cd70501e60bb80f305dc078ffd203c7fe801e2a6700f153380787e6803c3f3201e1a2700f0d134077fd9403bfec901def3200ef798c077a77a03bd3bc01dc9ec00ee4f60077123a03b891c01da9e480ed4f2407651f403b28f901d848800ec2434075fcea03afe7401d64d600eb26b0074d48e03a6a4601d2fb000e97d74074160203a0b0101d003a80e801d4073d6d2039eb6601ceb5e80e75af00735912039ac8801cc67980e633cc072efde03977ef01ca70180e5380c0728728039439401c5d3a00e2e9d00716012038b00801c2ec000e175f8070a628038531201c1f0c00e0f86006fea86037f54301bf58d80dfac6c06f095003784a801ba38c80dd1c6406e64d8037326c01b93fb80dc9fdc06e275a03713ac01b755680dbaaac06d0910036848701b3d2a80d9e95406ccc54036662a01b2df180d96f8c06c51b203628d901aebe680d75f3406b9bcc035cde501ae1eb80d70f5806b739c035b9cd01ab47700d5a3b406abdb20355ed801a876b00d43b58069f5b0034fad801a693800d349c00697d2a034be9401a464c80d23260068b5920345ac801a286980d1434c0683e7e0341f3e01a0a9200d0549006802f6034017b019f1de00cf8eec067b344033d9a1019d92400cec9200673d2c0339e96019ca6680ce533406701c603380e3019b68500cdb424066c6c80336363019aca780cd653c06663c403331e2019941b80cca0d806601aa03300d4019680980cb404c0653e860329f420194a9100ca5484064efd203277e7019320980c9904c064a13e032509c019102780c8813c06419560320cab019017e00c80bec063f260031f92f018e92b80c7495c0636afa031b57d018d5cd00c6ae68062e23c031711e018a55980c52ac806247b203123d9018885a00c442cc061e7d2030f3e9018669880c334c4060dc9a0306e4d0182db300c16d8c06069e203034f101815bd80c0adec06043a403021d10180c2900c061480601e260300f13017f91f80bfc8fc05fac6002fd62e017e1a600bf0d3005f60a802fb054017cebd80be75ec05f152002f8a90017bbb480bddda405ec91c02f648e017a46280bd231005e7e2802f3f13017917e00bc8bf005dd4f402eea7a0174ffe00ba7ff005d1b3c02e8d9e017422800ba114005cbd1602e5e8b01717fc80b8bfe405c3ad202e1d69017057280b82b9005bde4202def21016f2f880b797c405ba66602dd333016e04e00b7027005b4a3202da518016c4d780b626b805aeed202d7769016b27e80b593f005a6f1602d378b016973200b4b98405a4a3e02d251f0168dea00b46f5005a002e02d00150165fec00b2ff600595b1002cad860163b8500b1dc28058dbd402c6de80162ded80b16f6c0586f1002c3787016173100b0b980058387a02c1c3d01609a580b04d2c057974402bcba1015e16500af0b240574fac02ba7d5015cafd80ae57ec05719b602b8cd9015bd8880adec40056d1de02b68ef015afee00ad7f6c0569c0202b4e00015a29600ad14b00561f5a02b0fac015838600ac1c30055fc9c02afe4e0157aac00abd55c055a35802ad1ac0155b6680aadb3405549f602aa4fb0154df900aa6fc8055261602a930b01540ac80aa0564054f13c02a789e01537fe00a9bfec054cdc002a66de0152a9c80a954dc054987a02a4c3d01521ae80a90d7005474ec02a3a7501518d680a8c6b4054404802a20240150ba580a85d2c053f9aa029fcd5014ecf100a76784053a1a8029d0d4014db3500a6d9a805326c80299364014c56c80a62b64052f25e029792f014b83680a5c1b0052cfa002967d0014ab3b80a559d80529b700294db8014a29580a514ac052671c029338e014910780a488380522134029109901483cd00a41e68051c9f0028e4f40146e1d00a370e8051a734028d39a014612080a30900051735e028b9ae014587e00a2c3ec051506c028a8350144fca80a27e540511c3e0288e1e01442e780a2173c050fa8c0287d440143a5c00a1d2e0050c6bc028635d0142d5900a16ac805092ea02849740141c2f80a0e1780504e9202827480140f4f80a07a780502c56028162b01402a700a0153804ff93c027fc9d013e497009f24b004f7064027b832013d7be009ebde804f4dd4027a6ea013cae7009e573804f1ab60278d5b013c272809e139404ef8f20277c78013ba03009dd01804e92cc0274966013a081809d040c04e714602738a20139811009cc08804e4f8e02727c70138f98009c7cc004e2d4602716a30138708009c384004dfad2026fd680136579009b2bc404d84cc026c2660135cdf809ae6fc04d4250026a1280134c68009a633804d1038026881c0133fd18099fe8804cde6c0266f36013337180999b8c04cbcc60265e630131a4c0098d26004c583c0262c1d01311d100988e7c04c36f60261b7b013099f00984cf804c055802602ac012f9160097c8b004bd40c025ea06012f0d6809786b404ba282025d140012e4838097241c04b4fd2025a7e7012cfda80967ed004b2ef00259778012c78780963c3404b0d6202586b0012bf140095f8a004aeb6402575b1012b28d8095946804ab9a20255cd0012aa400095520004a880a02544040129de80094ef4004a672e025339601295b60094adb004a46f00252378012894300944a18049f436024fa1901274d28093a690049c2ce024e167012645a009322d00498120024c08f0125c478092e23804950d8024a86c0124c10809260840490f9802487cc0123fbd0091fde4048eeb602477590122f4c00917a5c0488c3a024461c0121f020090f80c0485bae0242dd701212ed009097680481b2e0240d97011feb4008ff5a0047da2e023ed17011ea5a008f52cc04799d0023cce7011e27a008f13d0047796e023bcb7011da5d008ed2e40475906023ac83011d228008e9140047286e0239437011c61c008e30dc047088e0238446011be1b808df0dc046e876023743b011b61d008db0e404698f80234c7c011a23c008d11e004678ea0233c750118a59008c52c804619600230cad0118259008c12c4045f9a6022fcd10117671808bb38c045c9c2022e4e10116e62808b7310045a9cc022d4e501162a6008b15300456af4022b57a01152c8808a96440452b6802295b401137280089b93c044ccb202266590112b6a80895b540447eca0223f640111bb28088dd900445fa20222fd101113e500889f280443fae0221fd5011042c0088216004400f00220078010fc488087e244043e15e021f0af010f45c0087a2e0043c220021e10f010ec9f808764f4043a2ea021d175010e4c5808726280437444021ba21010d92c0086c95c04354ce021aa67010d15000868a7c04335bc0219ade010c5a800862d40042d8640216c32010a6bc008535e00428bac02145d50109b390084d9c80425d300212e97010937580849bac0423e4c0211f260108bba00845dd00421f9a0210fcd010841b808420dc04200d202100690107c670083e338041e292020f14701074e58083a72c041c46a020e2340106d5100836a7c041873a020c39d0105dfd0082efe404168b6020b45b01056700082b3800413b6a0209db30103fa50081fd28040ef24020779201037fb8081bfdc040d0ce02068650102c9200816490040a37002051b8010250b0081285804084ea02042750101d930080ec9404066e6020337201015e98080af480402a34020151901006bd008035e80400bfe02005ff00fff0c807ff85c03fecf001ff67600ff773807fbb9c03fbf9201fdfc900fe864007f431c03f752201fba9100fd978007ecbb803f47dc01fa3ee00fce45007e722403f29e401f94f200fc6cb807e365803f0c1401f860900fbf70807dfb8403eef2601f779300fb801007dc00403ed12e01f689700f9a1c007cd0d803e59d001f2ce800f92bd807c95ec03e3c1001f1e0600f8b4d807c5a6003e1e3a01f0f1d00f83d5007c1ea403e00a201f005100f714f007b8a7403da75c01ed3ae00f663a807b31d403d8a1201ec50700f5ecc007af66003d6c5a01eb62b00f577e807abbf403d4f4401ea7a200f4526807a292c03d05fc01e82fe00f3dc38079ee1c03ce80601e740200f2b5500795aa803c9e8e01e4f4600f240a0079204c03c816201e40b100f1ca98078e54c03c55ae01e2ad700f11c680788e2c03c384801e1c2400f0a6c8078536003c0cf801e067b00eff928077fc9403bf00001df80000ef4978077a4bc03bc42201de21100eed5b80776adc03ba6c801dd36400ee25b007712d403b7ad001dbd6800edb188076d8c403b5de001daef000ed01d807680ec03b319c01d98ce00ec8d6007646ac03b14e001d8a6f00ebe1d8075f0ec03aea0e01d750700eb6eb8075b75803acd7401d66b900eac39807561cc03aa23801d511c00ea4eb8075275403a854801d42a400e9db60074edac03a685201d342900e92e38074971c03a3dae01d1ed700e8bd400745ea003a208401d104200e848d80742464039f57001cfab700e761b0073b0d4039ca3801ce51c00e6f078073783c039913401cc89a00e56198072b0cc0393bfc01c9dfe00e4b5700725ab80391f6e01c8fb600e445f007222f4038e75401c73aa00e36638071b31c038cb5601c65ab00e2f3f007179f8038af0801c578400e24a78071253c03876a001c3b5000e1a250070d1280385a3401c2d1900e1309007098400383dba01c1edd00e0bc200705e10038130201c098100e0138807009c0037f6d601bfb6b00df6a0806fb504037bef801bdf7c00dec35806f61a8037a2e801bd17400de535806f29a803786e201bc37100dde52806ef2940376b8401bb5c200dd773006ebb98037500c01ba80500dcd10806e6884037268001b933e00dc2b6806e15b4036fcfc01b7e7c00dbbae806ddd6c036e0bc01b705e00db4b9006da5c4036c56c01b62b600dadf1806d6f88036aa0001b550000da399006d1cc8036803001b401800d9c9e806ce4f403664f801b327c00d95cb006cae50036497001b24b700d8eea806c7754036200001b100000d849e806c24f4036043e01b021f00d7db9006bedc8035e91801af48b00d76de006bb6ec035ce2c01ae71500d7026806b8130035b2ae01ad95600d6940006b49fc035970201acb8100d6244806b12240357b9e01abdcf00d5b8c806adc6403560a201ab05100d54be006aa5f0035456001aa2af00d4ddd806a6ee00351c7c01a8e3d00d43ad806a1d6803500b001a805800d39660069cb2c034d7fc01a6bfe00d32a980699548034bd2001a5e9000d2bfc00695fdc03494b801a4a5c00d21d700690eb403479cc01a3ce600d17c48068be2403435f401a1afa00d06d00068367c0340dd201a06e800d0018006800bc033f2da019f96c00cf93c8067c9e4033d802019ec0100cf2b300679598033bd7a019debd00cec080067603c033a2a8019d15200ce56100672b0803387e8019c3f300cdea28066f5140335f92019afc900cd13f806689fc03337940199bca00cca900066547c0331c560198e2a00cc3c200661e100330248019812400cbd3a8065e9d4032da2c0196d1600cb33000659974032b1ee01958f600ca925006549280328a70019453800c9f440064fa1c0326268019313300c92138064909803220a8019105400c84fa006427d003206e4019037200c7e748063f3a4031ecc8018f66400c77e78063bf3c031d2d4018e96a00c716280638b10031b866018dc3300c6ad1006356880319dee018cef700c6423006321140318358018c1ab00c5a480062d2400315c2a018ae1500c53d280629e9003128ce018946700c46e60062372c0310e5a018872b00c404f00620274030f3ee01879f400c39cd0061ce68030da600186d3000c302900618144030a654018532a00c22fb806117dc0307f260183f9300c16198060b0cc0303eca0181f6500c0c848060641c0302526018129200c0625006031280300bc801805e400bffbb805ffdd802ff220017f91000bf955005fcaa402fd8da017ec6c00bf2fe805f97f402fbf6c017dfb500be95d005f4ae802f9928017cc9400be2fe005f17f002f7f40017bf9f00bdc87005ee43802f6556017b2ab00bd61c805eb0e402f4bb0017a5d800bc961805e4b0c02f18e40178c7100bbfe7805dff3c02ee5fe01772ff00bb65b005db2d802ecc6a017663500baff2005d7f8c02eb32c017599600ba9af805d4d7802e9a0a0174d0500ba34d005d1a6802e80a8017405400b9d04005ce82002e67e001733f000b96cc805cb66402e4eba017275c00b906e805c837402e35720171ab900b8a38805c51c402e1c1e0170e0e00b83ed805c1f6802e0332017019900b7da2005bed1002dea04016f50200b7765005bbb2802dd112016e88900b7117805b88bc02db7ba016dbdd00b6abd805b55e402d9eac016cf5400b5e5b805af2d802d6cf8016b67b00b582c805ac15c02d53d8016a9ec00b51da805a8ed402d3afe0169d7f00b4b8c805a5c6402d223c016911e00b4569805a2b4c02cfd480167ea400b39418059ca0c02cd89a0166c4d00b2fca00597e5002cb2b2016595800b299480594ca002c9a3e0164d1f00b238580591c2002c81da01640ed00b1a410058d20802c5c7e0162e3f00b14258058a12c02c4458016222c00b0e14805870a402c2016016100b00b04f10058278402c076801603b300afed50057f6a802be2ce015f16600af5a08057ad0002bca3c015e51e00aef7a80577bd402bb206015d90200ae97680574bb402b99da015ccec00ae36e80571b7402b81a4015c0d000add780056ebc002b6972015b4b900ad75c0056bae002b5140015a8a000ad14280568a1002b39200159c9000acb4100565a0802b153a0158a9d00ac23a805611d402afcd40157e6a00abc428055e21002ae504015728100ab6460055b23002ab5100155a8800aaa488055524402a856401542b200a9e668054f33402a6db601536d800a98688054c34002a55b20152ad900a9279805493cc02a3da00151ecf00a8c78805463c402a25d201512e900a836e80541b7402a019801500cc00a7d730053eb98029de60014ef3000a749c8053a4e4029c6be014e35f00a6ec200537610029aeb2014d75900a68a98053454c0299728014cb9300a62e40053171c0298008014c00300a5d038052e810029682a014b41500a54278052a13c02944d0014a26800a4e2c005271600292cc8014966400a48258052412c02914fc0148a7e00a4259005212c8028fda80147ed400a3c800051e400028db040146d8200a33c600519e28028c326014619300a2dd480516ea4028aba001455d000a250e005128700288906014448200a1f568050fab002871b401438da00a19830050cc180285a620142d3100a13c680509e34028437201421b900a0de980506f4c0282c4e014162600a08290050414402809b601404db009fca2804fe514027e6fa013f37c009f6cc804fb660027cfe6013e7f1009f11c804f88e4027b8e6013dc72009e87d004f43e80279652013cb28009dff6004effb00277432013ba19009da18004ed0c00275cfc013ae7e009d457804ea2b80274602013a301009cea1804e75080272f060139782009c8f5004e47a802718660138c32009c339004e19c8027014801380a3009babf004dd5f4026dfda0136fec009b518004da8bc026be140135f0a009aca8004d6540026a74c01353a6009a6f9804d37cc026850401342820099e51004cf2880266e1a013370c00998ca804cc65402657ae0132bd6009932e804c997402641ae01320d70098da4804c6d240262b02013158100987fa004c3fd002614b60130a5b0098265004c1328025fe1c012ff0d0097cae004be56c025e77e012f3bf009770a004bb84c025d118012e88b0097172004b8b90025bab0012dd580096bf0004b5f7c025a472012d238009663e804b31f4025830a012c1830095dfe004aeff00256d0a012b685009588e004ac4700254c12012a609009504e804a827002536020129b010094aba804a55d402520120129007009453a004a29cc0250a16012850a0093fca0049fe50024f3d601279eb009374f0049ba78024d262012693000931d400498ea0024bc6c0125e340092c58004962bc024a65e012532f00926cd004936680248fda01247ed0092139004909c402479fc0123cfd0091bba8048ddd002463fe01231fe00916478048b23c02437d40121be70090b4480485a24024220c012110600905d600482eac0240c680120634009006600480330023f6ae011fb57008f5700047ab7c023cab8011e55c008efe800477f40023b53a011da9b008ea97004754b40239fa6011cfd3008e52b8047295c0237f16011bf8b008dd140046e8a002369ce011b4e6008d7bd0046bde40235474011aa39008d273004693980233f1a0119f8c008ca71004653840231eec0118f75008c4f7804627bc023091c011848d008bf908045fc7c022e94801174a4008b4f88045a7c0022c95e01164ae008af9580457cac022b3ca01159e5008aa43004552180229e5e0114f2f008a4eb8045275c0228916011448b0089f9d0044fce802273ea01139f50089a548044d2a40225eb60112f5b00894fd8044a7e00224a0801125040088fe680447f3402234a20111a510088a95004454a80221fdc0110fee008854380442a1c0220a6e0110537008800e80440074021f5e6010faf30087aeb0043d758021e122010f09100875a40043ad20021cbe6010e5f300870698043834c021b720010db8e0086b2200435908021a210010d10800865e980432f480218ce6010c67300860a60043052c021782c010bc160085b6e8042db740216370010b1b800856468042b2340214e6c010a736008510680428834021397c0109cbd0084bc300425e1402124a6010925200846898042344c02110080108804008418b00420c54020fc220107e110083c728041e38c020dd2a0106e9500834ae8041a574020be240105f110082cfc804167e4020a9dc01054ed00827f300413f9802095420104aa000822bc004115e00208078010403b0081d9e8040ecf40206c080103604008188e8040c47002057fa0102bfc008138080409c04020436e01021b70080e54004072a00202f5c01017ad0080936804049ac0201aae0100d5700804278040213c020063a010031d007ff13803ff89801ff26600ff933007fa12803fd09001fde4c00fef26007f508803fa84401fc9e800fe4f4007efed003f7f5c01fb5d000fdae8007eae4803f571c01fa14400fd0a2007e5bd003f2de801f8cde00fc66f007e0c6003f063001f792800fbc94007dbdd803edeec01f656800fb2b4007d6d8003eb6b801f516000fa8b0007d1da803e8ed001f3d2c00f9e96007ccba803e65d401f291200f9488007c7bf003e3df801f14ea00f8a75007c2c0003e15fc01f00e400f8072007bdb3803ded9c01eecfc00f767e007b8be003dc5f001ed92c00f6c96007b3dd003d9ee001ec59800f62cb007aee6003d773001eb18c00f58c5007a9e6003d4f2c01e9d5400f4eaa007a4e1003d270401e897e00f44bf0079ff2003cff9001e75dc00f3aee00798a5003cc52401e591600f2c8b00793a7803c9d3c01e44b800f225c0078ebc003c75e001e310800f188400789d7003c4eb801e1d1200f0e8900784e6803c273001e09ac00f04d60078001803c000801df62800efb120077b29003bd94801de2c600ef16300773f2803b9f9401dc5c000ee2e00076f14003b78a001db29600ed94b0076a36803b51b001d9f3600ecf9b0076559803b2acc01d8bac00ec5d6007607d003b03e801d77f400ebbfa0075b8f803adc7c01d64ba00eb25d00756d9003ab6c401d518800ea8c400751ed803a8f6c01d3e0000e9f000074d11003a688801d2ad600e956a0074840003a41fc01d178c00e8bc60074378003a1bbc01d042800e82140073e990039f4c801cf08e00e784700739ce0039ce6c01cddb400e6eda00735158039a8ac01ccac000e656000730508039828401cb7a400e5bd20072b7b80395bdc01ca46600e523300726b9003935c801c912c00e48960071f800038fc0001c746200e3a310071ac28038d61001c616c00e30b600715ea0038af5001c449c00e224e0070ec50038762401c319600e18ca0070a258038512c01c1f3e00e0f9e007057a00382bd001c0cb200e065900700e20038071001bfa4800dfd23006fc348037e1a401be77800df3bb006f77e0037bbec01bd45600dea2b006f2c30037961801bc1ac00de0d6006ee0a8037705001bae7000dd738006e9350037499801b9bbe00dcddf006e4b30037259801b897200dc4b9006e019003700c801b76dc00dbb6e006db698036db4c01b644800db223006d6c28036b61401b518e00da8c7006d21d003690e401b365e00d9b2f006cb4980365a4c01b1a8000d8d40006c4510036228401b084600d8423006bfbb8035fddc01af58200d7ac1006bb0b0035d85401ae30c00d7186006b6720035b38c01ac78a00d63c5006af8980357c4801ab50400d5a82006aaf5803557ac01aa26400d5130006a64e8035327001a903c00d481e006a1b580350dac01a7dc600d3ee20069d158034e8ac01a6bc200d35e100698ba0034c5d001a599400d2cca006942c8034a16001a47be00d23df0068f9e80347cf001a356200d1ab10068b1d003458e801a23a400d11d200686a58034352c01a11a200d08d1006822280341110019ff6800cffb20067d900033ec80019ed2600cf69200679240033c920019db0200ced8100674700033a380019c8b200ce4590066ff800337fc0019b70400cdb820066b9600335ca8019a55000cd2a700667268033393401993e600cc9f300662cb8033165c019821e00cc10e0065e568032f2b0019709600cb84b00659f80032cfc00195f5600cafab00655920032ac900194d4400ca6a00065128803289440193c6400c9e310064ce20032670c019219800c90cc00646260032312c0190f8600c87c200641a580320d28018fdd000c7ee80063d428031ea14018ec5a00c762d00638ee8031c774018db3000c6d98006348f8031a478018c9a200c64d0006303a803181d4018b84e00c5c270062be100315f08018a68400c5342006277600313bb001894f600c4a780062314803118a0018838600c41c10061eb10030f58801871e000c38f00061a530030d294018607000c303700613c280309e10018469000c23470060f7f00307bf4018355c00c1aae0060b36003059b0018245c00c122e00606f5803037ac018134000c09a000602aa0030155001801ca00c00e4005fe5e802ff2ec017e86c00bf435005f803802fc018017d72600beb93005f3aa802f9d54017bd6800bdeb4005ed2a802f694c017ac1a00bd60d005e8e0002f46fc0179b0000bcd7f005e4ac802f25640178a3c00bc51e005e073802f039c017795a00bbcad005dc3f802ee1fc017684000bb420005d80d002ec06801757aa00babd5005d3df802e9efc017470e00ba387005cfa0002e7d0001735f000b9af8005cb5e002e5aec01724b400b9258005c725802e392801713fa00b89fd005c2ec802e1764017037000b81b8005becd802df66c016f2ea00b7975005ba9d002dd4e8016e24400b7122005b67e802db3e8016d14000b68a0005b245802d922c016c0a800b6054005ae12002d708c016b03400b581a005a9fb802d4fd80169fda00b4fec005a5ea002d2f500168f3a00b479d005a1c3002d0e180167ecc00b3f650059da4802ced240166e7c00b373d0059995002ccca40165de600b2ef30059565002cab240164d4000b26a00059146802c8a340163d2600b1e930058d46802c6a340162cfa00b167d005893d002c49e80161d1c00b0e8e0058542802c2a140160d3a00b069d005813f002c09f0015fc5a00afe2d0057d18002be8bc015ec1000af60800578f2002bc78c015dbc400aede200574f2002ba790015cbb800ae5dc00570eb002b8758015bbbe00adddf0056ce7802b673c015abbc00ad5de00568f7802b47bc0159b8c00acdc500564e5802b272c0158bb800ac5dc00560f4802b07a40157b9600abdcb0055cd6802ae6b40156b3800ab59c00554c5002aa6240154b2400aa59200550d1002a86880153b4800a9da40054ccf002a66780152b4a00a95a500548f1002a47880151bc600a8de300544f8002a27c00150c2200a861100540f3002a0798014fbda00a7ded0053d010029e808014ec0e00a760700538f20029c790014dbc600a6de300535058029a828014cc6a00a6635005312480298924014bc5200a5e290052d2500296928014acd600a566b0052935802949ac0149d1a00a4e8d005255b80292adc0148d7600a46bb005216a00290b500147dd000a3ee80051d798028ebc80146d7000a36b8005196e0028cb700145e3600a2f1b005159c0028ace00144eb800a275c00511bf00288df80143efc00a1f7d0050dbf00286df80142f5200a17a900509e100284f080141ff200a0ff80050615002830a8014108400a08420050234802811a4014011e00a008e004fe5f0027f2f8013f1f0009f8f8004fa928027d494013e2e0009f16f004f6d58027b6ac013d3d4009e9ea004f3138027989c013c4be009e25e004ef39002779c8013b51a009da8c004eb6980275b4c013a648009d324004e7b000273d800139736009cb99004e3ec80271f640138818009c40c004e02880270144013791a009bc8d004dc4f8026e27c0136998009b4cc004d8850026c4280135a52009ad29004d4b30026a5940134b34009a59a004d0e98026874c0133c060099e03004cd16802668b40132cbe009965f004c95200264a900131ddc0098eed004c59200262c900130f020098781004c1de00260ef0013002c0098016004be2f0025f178012f134009789a004b8998025c4cc012dade0096d6e004b4d70025a6b8012cc18009660c004b12600258930012bcfe0095e7e004ad6e80256b74012ae1c009570e004a9aa00254d500129f300094f98004a5fd80252fec012909a009484d004a24a8025125401281d800940ec0049ec18024f60801273b600939db0049b210024d908012655200932a8004977a8024bbd001256ac0092b5600493c380249e1c0124806009240300490128024809401239620091cb10048c9f002464f80122af0009157800488df002446f80121c860090e43004855f00242af80120e38009071c00481b300240d98011ff58008ffab0047e068023f034011f0d2008f8690047a6f8023d37c011e276008f13b00476d08023b684011d436008ea1b0047334802399a4011c55c008e2ad0046f8e80237c70011b718008db8b0046c058023602c011a8ec008d4760046874802343a40119a50008cd2800464bd002325e80118b78008c5bc004611d002308e80117d40008bea00045d960022ecb00116f6e008b7b70045a158022d0ac0116188008b0c300456a80022b54001153ae008a9d7004533d002299e801145f0008a2f80044fae80227d7001137aa0089bd50044c268022613401129b600894db00448b5002245a40111c480088e24004455b80222adc0110e66008873300441d300220e94011007000880380043e620021f310010f29000879480043aec0021d75c010e4dc008726e00437840021bc20010d6d00086b6700434028021a014010c8ea0086475004308f80218478010bb3c0085d9e0042d18802168c4010ad5600856aa004298680214c340109f640084fb20042474802123a40108ac4008456200420ff802107f80107d220083e900041d960020ecb00106f9400837ca0041a3a0020d1d00106248008312400416e68020b73001055040082a82004137700209bb801047000082380004100700208034010392c0081c960040c9c002064e00102b8000815c00040924002049200101dee0080ef700405cd00202e680101068008083300402650020132801002f00080178003ff11801ff88800ff5a6007fad3003fbaf001fdd7400fe846007f423003f86d001fc36800fdaa2007ed51003f505801fa82c00fcd9c007e6ce003f1bd801f8dec00fc03e007e01f003ecc2801f661400fac92007d649003e973801f4b9c00f9f2e007cf97003e627001f313800f91de007c8ef003e2cf001f167800f84e6007c273003dfa0001efcfc00f7808007bc04003dc53001ee29800f6a96007b54b003d906001ec83000f5d4e007aea6003d5b8801eadc000f504a007a825003d26d001e936800f431e007a18e003cf27801e793c00f36160079b0b003cbdf801e5efc00f28ea0079475003c894001e44a000f1bbe0078ddf003c55c801e2ae400f0ec40078762003c214001e10a000f01e000780f0003beda001df6cc00ef5200077a90003bba3801ddd1c00ee87a007743d003b876001dc3b000edb860076dc3003b549001daa4400ecea40076752003b20d001d906800ec1ca00760e5003aedc001d76e000eb5300075a98003abb5801d5da400ea89a007544d003a882001d441000e9bb20074dd8003a569801d2b4c00e8f18007478c003a240001d120000e7c420073e210039d7c801cebe000e6fb400737da0039a59001cd2c800e62fa007317d0039725001cb92800e563a0072b1d00393ed801c9f6c00e499600724cb00390cd801c866c00e3cc80071e620038d9c001c6ce000e2fe400717f20038a85801c542c00e23b200711d9003875b801c3ad800e17760070bb9003844b001c225800e0ac400705620038111801c088c00dfe3e006ff1f0037df7801befb400df1e0006f8f00037aee801bd77400de59e006f2cf00377e9001bbf4800dd9a2006ecd100374e8801ba74400dcd4a006e6a500371e0001b8efc00dc140006e0a00036ebd801b75ec00db50e006da870036bd1001b5e8400da934006d49a00368ca001b465000d9cf2006ce7900365b2001b2d9000d90b0006c85800362a4801b152000d8454006c22a0035f98801afcc000d7876006bc3b0035c8a801ae45000d6c4c006b6260035993001acc9800d603a006b01d003568e801ab47400d5428006aa14003538e001a9c7000d4876006a43b003509c001a84e000d3c900069e480034da1001a6d0400d30a000698500034aa8001a554000d24da006926d00347b8801a3dc400d19200068c9000344c8001a263c00d0d12006868800341bb001a0dd800d00e800680740033eb80019f5bc00cf4da0067a6c0033bbd0019dde800ce910006748800338cd8019c66c00cdd400066e9f00335df0019aef800cd17c00668be00332f28019979000cc5c800662e40032ffe80197ff400cba460065d230032d15001968a800cae6a00657350032a200019510000ca2f20065179003273a801939cc00c96f20064b79003243b801921dc00c8b0a0064584003214c80190a6400c7f940063fca0031e6f0018f37800c73a200639d10031b7f0018dbf800c6832006341900318a68018c53400c5d100062e8800315d60018aeb000c51a000628d000312ea8018975400c45a200622d10030ffd00187fe800c3a2c0061d160030d230018691800c2f0a00617840030a430018521400c23300061197003075e00183af000c17fc0060bfe0030495001824a800c0ca8006065300301c900180e4800c01b000600d8002ff008017f80400bf5ea005faf5002fc120017e08c00bead4005f56a002f9468017ca2c00bdf70005efb8002f67c8017b3e400bd484005ea42002f3ba00179dd000bc964005e4b2002ef8900177c4800bb888005dc44002ecbe801765f400bad7c005d6be002e9e980174f4c00ba202005d101002e7300017398000b96e4005cb71002e45b001722d400b8bae005c5d7002e17c80170be400b806c005c036002debf8016f5fc00b753c005ba9e002dbe08016df0400b69a4005b4d2002d8fc8016c7e400b5e70005af37002d63a8016b1d400b5358005a9ac002d38500169c2400b48fc005a47d002d0de801686f400b3dfc0059efe002ce2e0016717000b333e005999f002cb7200165b9000b28400059420002c8c10016460800b1d9a0058ecd002c6078016303c00b1294005894a002c34400161a1800b076400583b1002c078001603c000afc5e0057e2f002bdbf8015edfc00af1ae00578d7002bb178015d8bc00ae70e0057386002b8788015c3c400adc860056e43002b5c58015ae2c00ad19c00568ce002b319801598cc00ac736005639b002b074001583a000abcaa0055e55002add800156ebc00ab20e0055907002ab2f0015597800aa72c0055396002a8830015441800a9c960054e4b002a5f100152f8400a9298005494c002a34f80151a7c00a879800543cb002a09e001504f000a7d160053e8b0029de68014ef3400a724800539240029b250014d92400a677400533ba00298970014c4b800a5d2c0052e9600295f80014afc000a52d00052968002936580149b2c00a4832005241900290bd001485e800a3d9c0051ece0028e1c001470e000a335a00519ad0028b8080145c0400a288e005144700288d4001446a000a1e420050f1f002863d801431e800a140a0050a0500283bb00141dd800a0a100050508002812e80140974009ff64004ffb20027e820013f408009f4da004fa6d0027bfe0013dff0009eaf2004f57900279800013cc00009e106004f08300277058013b82c009d6e4004eb7200274860013a430009cce2004e671002720280139010009c324004e1910026f7980137bcc009b8e0004dc700026ce98013674c009ae80004d7400026a54801352a4009a47c004d23e00267e300133f180099a82004cd41002656a80132b5400990d6004c86a00262e78013173c0098688004c343002605c801302e00097c56004be2b0025de40012ef20009729a004b94d0025b620012db100096890004b44800258f00012c7800095eb0004af58002566a0012b3500095494004aa4a00253e880129f440094abe004a55c00250300012817c0093bd00049de80024dc100126e04009320600499030024b3c801259e400927fc00493fd00248c4801246200091e0a0048f0500246410012320800914280048a1400243d100121e880090a7e004853f002416480120b24009006200480310023ef50011f7a4008f6e60047b720023c858011e42c008ed7e00476bf0023a2c0011d160008e3bc00471de00237bb8011bddc008da360046d1b002355e8011aaf4008d0b00046857002330600119830008c714004638a002309d801184ec008bdaa0045ed50022e2f00117178008b3ea00459f50022bc100115e04008aa0c0045505002295480114aa0008a0c20045061002270300113818008971a0044b8d0022496001124b00088d6c00446b60022236001111b0008847200442390021ff70010ffb00087b460043da20021da40010ed2000871be00438df0021b510010da840086882004344100218fb8010c7dc0085f580042fac00216aa8010b55000856400042b2000214638010a31c0084cf6004267b002121200109090008437000421b80020fac00107d600083a1a0041d0d0020d6400106b20008312c00418960020b1c001058dc008279600413ca00208ad8010456c0081dfe0040eff002066680103334008150c0040a860020427001021380080c3e004061f00201f700100fac008035200401a8001ffa9800ffd4c007fa4e003fd27001fd6d800feb64007f14a003f8a5001fb2c000fd960007e84a003f425001f8dc000fc6e0007de96003ef4b001f67f000fb3f8007d5b8003eadc001f44f000fa278007cce0003e670001f21e800f90f0007c3f0003e1f7001efe3000f7f18007bb18003dd8c001eda8000f6d40007b216003d90b001eb60800f5b04007a926003d493001e925000f4928007a02c003d016001e6ec000f37580079720003cb90001e4b1800f25880078e58003c72b001e283800f141800785c4003c2e2001e065000f03280077d28003be93001de38000ef1c00077484003ba42001dc01800ee00c0076be0003b5f0001d9e1000ecf080076346003b1a3001d7bf000ebdf40075a48003ad24001d57e000eabf000751a6003a8d3001d34a000e9a5000748de003a46f001d118000e88c00074010003a008001ceec000e776000737940039bca001ccc7000e66380072eac0039756001ca9b800e54dc00725f400392fa001c876800e43b40071d6e0038eb7001c644800e322400714b20038a59001c423000e21180070c34003861a001c200000e0ffc007039000381c8001bfd5000dfea8006fb1a0037d8d001bdb0800ded84006f2c40037962001bba7800ddd3c006ea660037533001b98b000dcc58006e1dc00370ed001b765800dbb2c006d97e0036cbf001b545000daa28006d0e20036871001b32e000d9970006c8ae0036457001b112000d8890006c0260036013001aef0000d7780006b7aa0035bd5001acd6800d66b0006af3e003579f001aabb800d55dc006a6d8003536c001a8a6000d45300069e580034f2c001a68e800d3474006960a0034b05001a46c800d23640068db800346dc001a271000d138800685b000342d7001a073800d039c0067da80033ed40019e64000cf320006758a0033ac50019c56000ce2b00066d5800336aa0019a49800cd24c00665260033293001983c800cc1e40065cbe0032e5f001962f800cb17800654820032a410019420000ca0fc0064c8c00326460019228000c9140006448e0032246001901c800c80e40063c8c0031e460018e31800c718c00634cc0031a650018c30000c617c0062cbc003165e0018a33800c519c0062518003128c0018850800c42840061d200030e90001864c800c326400615360030a9a0018451800c22800060d7800306bb001825d800c12ec006059400302c90018061000c0308005fd72002feb90017e5a800bf2d4005f59a002facd0017c69800be34c005edd2002f6e90017a8c000bd45c005e644002f322001789e800bc4f0005deaa002ef5500176b3000bb598005d6da002eb6d00174c7000ba638005cf16002e78b00172dd800b96ec005c7b2002e3d800170ff000b87f8005c03c002e01e0016f13000b7898005b84c002dc260016d21800b690c005b0a6002d8520016b32000b5990005a922002d4900016950800b4a84005a16e002d0b70016760800b3b04005997e002ccbf0016572000b2b9000591ec002c8f60016386000b1c300058a2c002c51600161ab800b0d5c00582fc002c17e0015fc6000afe300057b6a002bdb50015dee800aef7400573f2002b9f90015c13000ae0980056ca6002b6530015a48000ad240005654e002b2a60015855800ac2ac0055d9c002aece0015674800ab3a40055620002ab10001549b000aa4d00054ebc002a75d00152bd800a95ec005476a002a3b50015100800a88040054042002a0210014f30000a798000539280029c940014d68800a6b4400531d400298ea0014b91800a5c8c0052abc002955e00149d4000a4ea0005239800291cc00147ff000a3ff80051c4a0028e25001462f000a317000514f80028a7b001445d800a22ec0050dec00286f50014296000a14a800506c8002836300140d2800a0694004ffcc0027fe60013f058009f82c004f8620027c300013d340009e9a0004f15400278aa0013b748009dba4004ea76002753b00139c80009ce40004e38600271c300138018009c00c004dc980026e4c00136408009b204004d5b00026ad8001348c0009a460004ceb8002675c00132cd00099668004c7a600263d300130fa800987d4004c04a00260250012f2700097938004b9760025cba0012d7b80096bdc004b27c002593e0012bc900095e48004abee00255f70012a1c000950e0004a512002528900128638009431c0049e0c0024f0500126ae0009357000497160024b8b00124e6000927300048ffa00247fc001231d800918ec004890a0024485001217200090b90004822a00241150011fbf8008fdfc0047bbc0023dde0011e060008f03000474a60023a530011c568008e2b40046df200236f70011aa90008d544004674400233a100118f08008c7840046086002304300117450008ba2800459c00022ce000115978008acbc00452de002296f00113e400089f1c0044c5a002262d001124b0008925800445ee00222f700110a1000885080043f480021fa40010f088008783c00438de0021c6f0010d6400086b20004323600219190010bc100085e080042bc000215e00010a2300085118004258e00212c700108858008442c0041ecc0020f6600106ed8008376c004187e0020c3f001056280082b140041272002093700103c600081e2c0040bcc00205e6001023000081180004058200202c10010098000804c0003ff1a001ff8c000feff8007f7fc003f8c8001fc64000fd6d0007eb68003f296001f94a000fbe20007df10003ec6e001f637000fa510007d288003e612001f307000f8bc0007c5dc003dfec001eff6000f7458007ba2c003d9fc001ecfe000f5b10007ad88003d3b6001e9db000f4280007a140003cd92001e6c8000f2a080079504003c766001e3b3000f11300078898003c126001e08f000ef9580077cac003bb58001ddac000ee0e80077070003b54a001daa5000ec938007649c003af60001d7b0000eb0d8007586c003a94a001d4a5000e98b00074c58003a336001d19b000e811000740880039d40001ce9f000e68b00073458003973a001cb9d000e50a800728500039116001c88a000e38500071c240038b0c001c586000e20f00071078003852e001c297000e089000704440037f4e001bfa7000df0c8006f85c0037956001bcaa000dd920006ec90003735a001b9ad000dc278006e13c0036dae001b6d6000dab38006d59c003680a001b405000d9450006ca28003621a001b10d000d7ca8006be540035c28001ae14000d65b0006b2d40035676001ab3a000d4f18006a78c00350e4001a872000d38300069c140034b2a001a594000d1fd00068fe80034534001a299000d09a000684d00033f6a0019fb4000cf258006792c00339d40019cea000cdc400066e20003344e0019a27000cc55000662a80032e74001973a000cae28006571400328c40019462000c98180064c0c003235000191a8000c81e800640f40031d780018ebb000c6ad8006356c00318100018c08000c55080062a8400312800018940000c3ef00061f780030d100018688000c2918006148c00307c400183e1000c14700060a3800302700018137000bfec0005ff60002fcf00017e77000be848005f424002f7800017bc0000bd328005e994002f2420017921000bbe80005df40002ecfc001767e000ba8f0005d478002e77000173b7000b9360005c9ac002e216001710b000b7d58005beac002dc9a0016e4c000b6878005b43c002d7380016b9c000b5228005a914002d2040016902000b3e280059f10002ccdc001666d000b28e80059474002c78000163bf000b13a000589cc002c2660016133000aff800057fc0002bd560015eab000aeb6800575b4002b8420015c21000ad6280056b14002b2e40015972000ac1280056094002ad8200156c1000aac880055644002a88e0015447000a97e80054bf0002a37400151ba000a838800541c00029e580014f2c000a6f9800537cc002997a0014cbc000a5b400052da000294240014a12000a462800523100028f000014780000a315800518ac00289fc00144fe000a1e980050f4c0028516001428b000a0aa80050554002804200140210009f6e8004fb700027b200013d900009e2d8004f16c00276480013b240009cf20004e790002716a00138b50009bbd0004dde80026c5e001362f0009a838004d41c00267aa00133d500099508004ca8000262f6001317b000981c8004c0e40025e0a0012f0500096eb8004b75c00259760012cba00095cb0004ae5800254d20012a6800094978004a4b80024ff200127f7000936480049b240024b2600125930009232000491900024676001233b00091010004880400241a200120d10008fcf80047e7c0023cfe0011e7f0008ea50004752800238460011c230008d7a80046bd0002339c00119ce0008c54000462a00022f2800117930008b36800459b40022ab000115580008a14000450a00022622001131100088f7000447b8002218600110c300087cd80043e6c0021ce80010e7400086a50004352800218800010c40000858c80042c6400213f800109fc0008471000423880020f9c00107cd000835400041aa00020b0e00105870008239800411cc00206b00010358000812000040900002025c001012d0008017800400bc001fe1a000ff0d0007ef30003f798001f99c000fccd0007dd60003eeac001f522000fa910007cb90003e5c8001f102000f8810007bb28003dd94001ecae000f6570007aaa8003d554001e87c000f43e00079a18003cd0c001e41c000f20e00078828003c410001dfc2000efe1000776a0003bb50001db68000edb4000764a0003b250001d724000eb92000754f0003aa78001d30a000e98500074448003a224001cef0000e7780007337800399bc001cad6000e56a000722c80039164001c6c6000e363000712700038934001c286000e143000702300038118001be68000df330006f0e00037870001ba22000dd110006dff80036ffc001b626000db120006d0900036848001b222000d9110006c060003602c001ae0e000d7070006afe800357f4001aa02000d5010006a0680035034001a61e000d30e000690900034848001a258000d12c0006818000340c00019e5a000cf2d0006716800338b40019a52000cd29000661d000330e80019692000cb48000652c8003296400192bc000c95e0006436000321b00018ed6000c76b000633e800319f40018b0a000c5850006242800312140018734000c39a000614e80030a74001834c000c1a60006064800303240017f9c000bfce0005f758002fbac0017c10000be080005e8a8002f450001783a000bc1d0005d958002ecac0017462000ba2f0005ca28002e514001709c000b84e0005bad8002dd680016cdc000b66e0005ac98002d64c0016966000b4b200059e40002cf1c00165b2000b2d800058f58002c7ac001620c000b106000580d0002c0680015e88000af4400057308002b9800015aea000ad75000564d8002b268001577c000abbe00055708002ab840015400000aa00000548f0002a478001505c000a82e00053ac80029d640014cee000a67700052cb00029658001493a000a49d00051df80028efc00145d0000a2e800051080002883c0014254000a129000502a800281540013f020009f810004f5a80027acc0013bc20009de10004e7c800273e4001384a0009c250004da080026d0400134dc0009a6e0004cd00002668000131a000098d00004bff00025ff40012e54000972a0004b2c800259640012b2000095900004a5c000252e000127c000093df000498400024c20001247c000923e00048be800245f00012130000909800047e700023f380011e000008f000004715800238ac0011a9e0008d4f000463f000231f8001175c0008bae000457400022ba000114420008a2100044a58002252c00110fa000887d00043df80021efc0010df600086fb000431b000218d80010b0600085820004257000212b400107be00083df000419000020c7c00104d4000826a00040dc000206e000101e400080f10004018800200c4000fee60007f720003f548001faa4000fbd80007dec0003e8e0001f46c000f8d00007c680003dd68001eeb4000f5de0007aef0003d0f8001e87c000f2ac00079560003c4e0001e270000efce00077e70003b978001dcbc000ecde000766f0003adb0001d6d8000e9fc00074fe0003a218001d10c000e71e000738e000396a0001cb50000e422000721100038af0001c578000e140000709f00037f48001bfa4000de820006f4100037478001ba3c000dbb80006ddc000368e8001b474000d8c80006c6400035df0001aef8000d5fe0006aff00035308001a980000d33e000699f00034788001a3c0000d07e000683d00033ca80019e54000cdde00066ef000331d800198e8000cb1e000658e000326c80019364000c884000644200031c280018e14000c5ba00062dd0003119000188c8000c3120006186000306c80018360000c05a000602d0002fc800017e40000bdd20005ee90002f2880017944000bb480005da30002e75000173a8000b8860005c430002dca00016e50000b61a0005b0c0002d4300016a18000b3a600059d30002c96000164b0000b12000058900002bfb80015fdc000aeac00057560002b5180015a88000ac16000560b0002ab300015598000a9a600054d20002a1a800150d0000a74800053a3000298480014c20000a4b8000525c00028d9000146c8000a2320005119000283e000141f00009fd80004fec00027ac00013d600009d8a0004ec50002719800138c80009b520004da900026858001342c00098f80004c7c00025f800012fc0000968e0004b46000255980012acc000944a0004a2500024cb00012658000920e0004906000243f800121fc0008fe200047ee00023b000011d800008da200046d1000231c000118e00008b8600045c3000229c000114e0000895000044a800022138001109800087320004398000218b80010c5c0008516000428b00021018001080c0008302000418100020830001041800080f6000407b0001ff90000ffc80007ec00003f600001f680000fb400007ca80003e540001ee58000f72c0007aac0003d560001e6a0000f34800078a00003c500001de70000ef3400076900003b480001d638000eb1c00074940003a4a0001cdf0000e6f80007276000393b0001c5c8000e2e40007076000383a0001be08000df040006e9e000374f0001b680000db400006cb000036580001af50000d7a80006ac200035610001a710000d38400068c4000346200019fa8000cfd000067120003389000198a8000cc54000654000032a000019148000c8a4000635400031aa00018988000c4c4000618800030c400018280000c1400005fb80002fdb00017b20000bd900005de80002ef400017418000ba0c0005c120002e0900016c68000b6340005a2e0002d1600016500000b28000058660002c3100015e38000af1c00056ca0002b65000157d8000abec000550e0002a87000150d8000a86c000537200029b900014a90000a54800051ca00028e5000143e8000a1f00005036000281a00013d880009ec00004e9c000274e000136d80009b6c0004cfa000267d0001307800098380004b4c00025a600012a0000094fc00049be00024de000123f000091f80004832000241900011d780008eb800046a00002350000117980008bcc000452a00022950001117800088bc00043b200021d900010ba800085d4000422e0002117000105a800082d400040ba000205d0000ffc80007fe40003f380001f9b0000f9f80007cfc0003de00001ef00000f4a00007a500003c6c0001e360000eec800077640003b0e0001d870000e95000074a8000397e0001cbf0000e34000071a0000382a0001c150000de000006f0000036c60001b630000d8980006c4c00035840001ac20000d37800069b4000343c0001a1e0000cdf800066fc00032cc00019650000c878000643c000316e00018b70000c3380006194000303000018180000be680005f340002efa000177d0000b9700005cb80002dc800016e40000b4c00005a600002cbc000165c0000b02000058100002b8a00015c50000aba800055d40002a5200015290000a6b8000535c000290e00014870000a1d000050e800027e600013f300009db80004edc00026ca0001365000098e80004c7000025b400012da000094a00004a48000248e000124700008ff800047fc000237400011ba00008b6800045b40002254000112a00008738000439c000215000010a8000082d00004168000203c000101e00007ee00003f700001f420000fa100007b400003da00001e5e0000f2f000077780003bbc0001d660000eb3000073a000039d00001c520000e2900006f8000037c00001b600000daf00006b8800035c40001a6a0000d3500006830000341800019980000ccc00006488000324400018aa0000c5500006128000309400017e80000bf300005dc00002ee000017040000b8100005a680002d3400016160000b0a000056a00002b50000154c0000aa60000534000029a0000147a0000a3c00005050000282800013b200009d900004d18000268c00012f6000097b00004a280002514000123000009180000474000023a0000116e00008b700004430000221800010c000008600000417000020b80000fe200007f100003e280001f140000f2c000079600003b580001dac0000e820000741000038d00001c680000de000006ef000036200001b100000d300000698000033a000019d00000c96000064b00003138000189c0000bfc00005fd00002e8800017440000b5e00005af00002c7000016380000ada000056d00002a6800015340000a4c000052500002810000140800009be00004de000026400001320000095200004a800002450000122400008ce00004660000223000011140000842000042100002028000101400007d000003e800001e580000f2c000075a00003ad00001c500000e2800006de000036f00001a980000d4c00006740000339000018f80000c7c000060a0000304000017080000b84000059200002c9000015780000abc00005300000298000014080000a0000004d4000026a000012900000948000047c000023e0000116000008b00000422000021100000fd800007ec00003c800001e400000eb00000758000038400001c200000d38000069c0000330000019800000c40000062000002ea000017500000b30000059400002a6000015300000a0000005000000258000012c00000910000048800002280000113000007e000003f000001dc00000ee000006d8000036c000019e00000cf000006100000308000016800000b40000053000002980000134000009a000004880000244000010a0000085000003b800001dc00000d8000006c00000300000018000000a800000540000025800001280000080000003f000001b000000d8000005a000002d00000138000009c000003e000001f000000d00000068000002c00000160000006800000340000012000000900000010000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+136)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8344403dcbee80f62aa003d498340f4219703cc75300f2180f03c44b580f00d8d03bc23fc0ee041a03b3fe900ebfb3403abd9f80e9f26403a3b8e40e7e975039b94780e5e0c603936f4c0e3d750038b4cb80e1ce28038327340dfc59b037b01fc0ddbc670372e1e40dbb45a036abf480d9aaf003629a6c0d7a259035a78580d599af035255500d3910d034a33bc0d1880203420f680cf80e60339f1280cd78530331d0ec0cb70320329b0d40c9678303218f040c75fc503196e900c557e903114d940c34f5203092dc40c1473503010bd40bf3fc002f8eebc0bd37a102f0cefc0bb2fbd02e8afc00b927da02e091c40b7205c02d875940b519cb02d059640b312c802c83e340b10bfd02c020880af050902b806240acfd6802afe8200aaf69b02a7cd340a8f062029fb4040a6e947029797280a4e2ee028f7ff00a2dca1028767900a0d6fb027f502409ed126027736b809cc9b7026f19bc09ac371026700b8098bd0d025eeb30096b7d80256d504094b25d024ebdc4092ac920246a808090a789023e939808ea1e102367e3008c9cf0022e6ba008a98a1022656340889338021e41580868df602162bc008488e5020e18d8082836b020603280807d8301fdec1407e78ba01f5d7e407c73c501edcb1807a70f101e5b78c0786bd201dda7b4076686c01d59ab4074660201cd9094072634701c586280705fce01bd791406e5c7601b56b1806c594901ad619806a568f01a5555c06853c4019d48d806650ed01953f7c0644e91018d37cc0624d11018531ec0604be0017d2b6005e4a510175279405c4825016d1eec05a472701651d2c0584739015d1cdc0564616015514d805444c0014d140805244ab01451200050449d013d13f804e4538013515e804c462f012d1bac04a475601251f040484874011d255c046496101152a640444ae8010d2f680424cee010537cc0404ff600fd441003e52e800f5500c03c551400ed5d3403a590d00e56c840385c9400dd79a0036607700d589e8034649500cd9d3803269da00c5af880306eb000bdc52802e752500b5e1a402c7b9000adfed002a83db00a61dc80288b25009e3d5802694250096650c0249d24008e8518022a68d0086adf0020b171007eddc001ebd4e00770e8801cc906006f3b1801ad6710067753c018e496005faf64016f38d0057eeb8015049100503744013173a0048835c0112b660040da9c00f423a0039388000d5a3600319dc400b7528002a1228009941400229364007b6ed001b2740005dd450013bc10003ff33000c2f2400213ba0004534c0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.table25]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
