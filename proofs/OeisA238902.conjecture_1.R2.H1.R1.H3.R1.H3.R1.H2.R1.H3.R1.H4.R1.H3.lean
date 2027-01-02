import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 97.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+97)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21097) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21097) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21097=21000+162*(a+i)+97 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf55503dfaaa81d328c20e9945e06ad5520356aa90168f8740b47c39059972502ccb92815b420e0ada10503f6bea01fb5f440f3257407992b8037e7ae01bf3d700dc157006e0ab7036d0ee01b687680d447ae06a23d50329f548194faa00c97c2a064be1503257ef0192bf740c14f3a060a79d02f8377017c1bb80bc6d2005e368f02d6d6c816b6b640b32f5005997a802caa62016553100b1b97c058dcbe02b7f23015bf9140ad788a056bc4502b5779015abbbc0ab364a0559b2302a5e968152f4b40a8f7e00547bef029e380014f1c000a6256005312b0028dcae8146e5700a05eee0502f77027e575813f2bac09e99bc04f4cde0275b2e013ad96c09d3b0604e9d83027487d813a43e809d091404e848a026a11a813508d009a6c0e04d360702694bd0134a5e4098c96a04c64b40260daf81306d7c097730a04bb985025b837012dc1b80961f4004b0f9f0257b81812bdc0c095a5b204ad2d9025510e812a8874095137c04a89be0253ebb8129f5dc094e2ea04a7175024ea5e812752f0091f9c2048fce00243ca50121e528090337604819bb024010d8120086408fbc62047de300235bb7811addbc08d290404694810233e6b0119f35408ccab204665580232cb8811965c008c84040464202022e09b011704d808b3cca0459e6402249040112481408740ee043a07602185c6010c2e2c085e92c042f4960215243810a9214084d7080426b840212a6981095348084373e0421b9f021082c0108415c083f3ba041f9dc020ec10810760840833f9e0419fcf020b3a681059d3408274500413a28020706f0103837408194b0040ca560203df70101efb8080b4700405a370200b9781005cb007f7bc803fbde401fb2a000fd950007e5c5003f2e2801f811400fc08a007dd82603eec1201f658d00fb2c5c07d3cf403e9e7a01f2e2d80f9716407c087603e043b01ee16a80f70b4807b5a8e03dad4701ecbd400f65ea007a578203d2bc001e7af200f3d790079aa6803cd53401e5fe300f2ff18078fc5803c7e2c01e294f00f14a780787a3e03c3d1d01e190c00f0c85c077f9a203bfcd101dee3680ef71b0077a34e03bd1a601dc8c680ee46340770d6e03b86b601da89a00ed44d00764d2203b269101d835b00ec1ad4075f7fa03afbfd01d63a100eb1d08074d02203a681101d2eaa00e97544074133803a099c01cff8c00e7fc60073d410039ea0601cea9f00e754f407355ac039aad601cc58480e62c24072ebe203975f101ca5e580e52f2c07282be039415e01c5c9b00e2e4d40715d06038ae8301c2dcc80e16e64070a2b6038515b01c1e5480e0f29806fe7e4037f3f201bf4ed00dfa76806f04f8037827c01ba28e00dd146c06e60f0037307601b931800dc98bc06e237e03711bf01b745380dba29c06d034603681a201b3bc700d9de3806cc650036632701b2c8d00d9646806c4c66036263301aeac480d7562406b96c2035cb6101ae0c980d7064c06b6edc035b76e01ab38d80d59c6c06aba260355d1001a86a600d4352c069f250034f92801a687c00d343dc069792e034bc9701a457600d22bac068b19003458c701a277180d13b8c0683b2a0341d9501a09ed00d04f68067ffb2033ffd9019f12580cf8924067b030033d818019d82480cec12006738dc0339c6e019c93000ce4980066fd2e0337e95019b58580cdac2c066c2060336100019ab9680cd5cb406660080333003019932980cc9948065fe88032ff43019672a00cb39500653ac20329d5f01949b980ca4dcc064ec620327631019315600c98ab00649e180324f0b0190f3b80c879dc064164a0320b2401900be80c805f4063efc6031f7e2018e8a280c7451406368c0031b45e018d54100c6aa04062e14203170a0018a50980c52848062470c0312385018882d80c44164061e638030f31b018669300c33494060da380306d1c0182d0480c1682006067cc03033e6018152c80c0a96006041be03020de0180bc380c05e180601c100300e07017f8a900bfc54805fa9ca02fd4e5017e0f980bf07c805f5d9c02faece017ce1900be70c405f11d402f88e8017bb4380bdda1c05ec77c02f63be017a38180bd1c0c05e7b2402f3d9201790be00bc85ec05dd1f202ee8f70174f0b80ba785c05d16ba02e8b5d017411700ba08b805cb9e402e5cf2017174e00b8ba6805c385602e1c2a01704ae00b8257005bdb3e02ded9f016f24800b7923805ba40e02dd207016dfbd80b6fdec05b46f802da37c016c42c00b6216005aebe602d75f2016b1b000b58d7c05a6b1402d358a016963a00b4b1d005a466202d23310168cea80b46754059fca802cfe530165f2e80b2f97005958c002cac5e0163ae600b1d730058d9b602c6cda0162d5180b16a8c0586ce202c367001616a400b0b514058365a02c1b2c016092b80b0495c057949002bca46015e0b000af057c0574c8e02ba647015ca1280ae5094057160402b8b01015bca900ade548056ceba02b675d015af5580ad7aa8056998202b4cc0015a1f780ad0fbc0561c4c02b0e2601582a180ac150c055f8a002afc4f01579b400abcda00559ff402acffa0155aa700aad538055474a02aa3a30154d5e00aa6ae8055236c02a91b60153fee80a9ff74054ee1a02a770d015372200a9b910054cad002a656801529f780a94fbc054962802a4b14015212f00a90978054729e02a394f015183480a8c1a40543e1c02a1f0e0150b2900a85940053f806029fc02014ec5780a762b40539f26029cf93014da8480a6d424053240e0299207014c4c400a6261c052f020029780e014b7a680a5bd2c052cd3c029669e014aac680a5563005299a80294cd3014a20600a51028052656a02932b5014908880a484440521ffe0290fff014839400a41ca0051c96e028e4b50146e0400a37020051a6a4028d35201460f380a3079c05172d8028b96c014585d80a2c2e80514fc8028a7e30144f9f80a27cfc0511b240288d92014428f00a21478050f8fc0287c7d0143a0280a1d014050c54402862a10142d0800a1684005091a802848d40141be080a0df040504c78028263b0140eba00a075cc05029ea02814f501401f200a00f8c04ff6ae027fb57013e3cf009f1e7404f6ccc027b666013d6e4809eb72004f4aa6027a551013ca22809e511404f17ac0278bd5013c19f009e0cf404ef5ee0277af7013b92b809dc95c04e8fc002747e00139faf009cfd7804e6e4e0273724013973c009cb9e004e4c0202726010138ecf009c767804e2a6802715340138647009c323404df7b2026fbd90136490009b248004d813a026c09d0135c29809ae14804d3eba0269f5d0134b8c809a5c5804d0c4602686230133ef10099f78804cda540266d2a01332868099943004cb93c0265c9c01319678098cb3c04c54c60262a6301311060098882004c338c02619c601308be009845f004c017802600b8012f8320097c18c04bd034025e81a012efee80977f7404b9ea2025cf51012e37280971b9404b4b84025a5c0012cece0096767004b2b1a025958d012c6b00096357c04b0a5a025852c012be600095f30004ae8f20257478012b1ef80958f7c04ab7560255bab012a9b800954db804a864e02543250129d510094ea8804a64e0025327001295130094a89804a43a802521d101288a900944548049f19c024f8cd01274120093a08c049bfde024dfef01263b380931d980497e9e024bf4e0125b8f8092dc7c0494da8024a6d40124b3e009259f00490c6602486330123f0a8091f854048ebde02475ef0122ebb009175d80488a6e02445340121e868090f43404859cc0242ce6012125f809092fc04819340240c99011fe57008ff2b4047d8d4023ec6a011ea1c008f50e00479846023cc22011e202008f100c04777bc023bbde011da05808ed02c047580c023ac06011d1fd008e8fe804727d402393e9011c5ff008e2ff804708420238421011be0d008df060046e820023740f011b605008db02804698200234c0f011a211008d1084046784c0233c250118a21808c510c04618740230c390118226808c1134045f8cc022fc650117644808bb220045c90e022e4870116e51808b728c045a990022d4c70116276808b13b404569e2022b4f1011529d808a94ec0452b100229588011372e0089b970044ccba022665d0112b6b00895b580447e540223f290111ba30088dd140445ea00222f5001113a800889d400443f3c0221f9d0110434808821a404401240220092010fc648087e324043e1f8021f0fc010f4840087a420043c264021e132010ecba008765d0043a34a021d1a3010e4f5008727a404374da021ba6c010d94b8086ca5804355c0021aae0010d18f80868c7804336aa0219b55010c5de00862ef0042d8dc0216c6e010a6e98085374c0428c6a02146340109b6e0084db680425e640212f3201093ab80849d5c0423f2a0211f950108bec00845f5c04220480211024010843b808421dc042019a02100cd0107c7f0083e3f8041e296020f14b01074f10083a788041c474020e23a0106d5800836abc0418792020c3c90105e0c8082f06404168be020b45f01056670082b3380413b6e0209db60103fed8081ff68040efd202077e901038160081c0b0040d0fa020687c0102c7e808163f4040a2ec020517601024e78081273c04084ea02042750101d840080ec2004066c0020335f01015d28080ae9004029f202014f801006bc808035e40400b3a020059c00ffefe807ff7f403fecc201ff66000ff775807fbbac03fbf7401fdfba00fe850807f428003f743c01fba1e00fd93f807ec9fc03f470e01fa38600fce0d807e706403f28c401f946200fc674807e339803f0ae801f857200fbf0d007df86403eed6a01f76b500fb7aa807dbd5403ecfc201f67df00f99c3007cce1803e582001f2c1000f9255007c92a403e3a9e01f1d4f00f8ae3807c571403e1cd401f0e6900f8391807c1c8003dff2c01eff9600f70e6007b873003da6c601ed36300f660f007b307403d896e01ec4b700f5e90007af48003d6b3a01eb59d00f5720007ab90003d4d9201ea6c800f44b6007a25b003d043401e821a00f3d5e0079eaf003ce6b401e735a00f2add807956ec03c9cf801e4e7c00f238a00791c4c03c7f8401e3fc200f1c3a8078e1d403c539c01e29ce00f115800788ab803c36ac01e1b5500f09ee00784f7003c0ade01e056e00eff120077f89003bed9201df6c900ef40a8077a05403bc1bc01de0dd00eecc28077661403ba46601dd23300ee1ef00770f7803b794401dbca200eda9f0076d4f403b5c1c01dae0e00ecfe800767f3c03b30e401d987200ec899807644cc03b139401d89c900ebdbe0075edec03ae86001d743000eb6820075b40c03acbb401d65da00eabec00755f6003aa1a001d50cf00ea4c20075261003a84d201d426900e9da08074ed0403a683e01d341f00e92ee8074977403a3d5801d1eab00e8bd580745ea803a20f401d107a00e84b40074258c039f61e01cfb0d00e766a0073b34c039cb5a01ce5ad00e6f4b00737a5803991fa01cc8fd00e56400072b1fc0393c8001c9e3f00e4b8b80725c5c039200c01c900600e448300722418038e85401c742a00e365b0071b2d4038cb3c01c659e00e2f4500717a24038af0601c578300e2494807124a4038763a01c3b1c00e1a200070d1000385a8801c2d4400e12fc807097e00383dfe01c1eff00e0c0d00706064038143a01c0a1d00e019200700c90037f85001bfc2800df6eb806fb75c037bfa201bdfd000dec50806f6284037a36601bd1b200de54f806f2a70037875601bc3ab00dde5e806ef2f40376b7c01bb5bd00dd774006ebb980374fd801ba7ec00dccfc806e67e403725ca01b92e300dc26b006e1358036fc3001b7e1700dbb7e006ddbe8036e00201b700100db479006da3c8036c42001b621000dad9c006d6cdc036a8f001b547800da34e006d1a700367f3e01b3f9f00d9c63806ce31c03663e401b31f100d957f806cabf403647cc01b23e600d8e77806c73b80361e3201b0f1800d8423006c211803602f001b017800d7d67006beb38035e79401af3ca00d766b806bb35c035cc2a01ae61500d6f92806b7c90035b05a01ad82c00d689d006b44e803594bc01aca5e00d61bc806b0de4035792e01abc9700d5ae6006ad72c0355e5601aaf2b00d5429806aa14c035433201aa19800d4d6e806a6b740351a6401a8d3200d434b006a1a58034ff9201a7fc900d390f8069c878034d6f001a6b7700d325f006992f8034bba001a5dd000d2b9200695c8c034941c01a4a0c00d21b280690d90034790201a3c8100d17800068bc0003435ca01a1ae500d06b9806835c80340d9001a06c700d001280680094033f304019f98200cf95b0067cad8033d7de019ebef00cf29f006794f8033bcf4019de7a00cebe280675f0c033a202019d10100ce524806729240338722019c39000cde608066f3040335e78019af3c00cd0ff006687f803336a20199b5100cca61806653080331c100198e0800cc3c400661e20033023e019811e00cbd498065ea4c032da5e0196d2f00cb34f80659a74032b222019591100ca93a806549d40328af8019457a00c9f6a8064fb5003262e2019317100c921f006490f00322070019103700c84dc806426e4032069a019034d00c7e418063f208031ec34018f61900c77bf0063bdf4031d21c018e90d00c71308063897c031b77a018dbbd00c6aa38063551c0319d6e018ceb700c641d806320ec03182ea018c17500c5a1e0062d0f00315bf8018adfc00c53b200629d8c03127ea01893f500c46c0806236040310e18018870c00c4035806201ac030f3da01879ec00c39bb0061cdd4030da220186d1100c30258061812c030a724018539200c235200611a900308076018403900c16588060b2c40303fc20181fe100c0cd4006066a00302696018134a00c068d006034640300d9c01806ce00c001d806000ec02ff372017f9b900bf9ac805fcd6002fd9ae017ecd600bf32d805f996c02fc000017e00000be994005f4ca002f99ac017ccd600be341805f1a0c02f8010017c00700bdcc9805ee64c02f6618017b30c00bd656005eb2ac02f4c82017a64100bc9a0005e4d0002f199a0178ccc00bc006805e003402ee6be017735d00bb68c005db45c02ecd9601766ca00bb03b805d81d402eb3e801759f300ba9f4005d4f9802e9b680174db300ba38b005d1c5802e81aa01740d500b9d55805ceaac02e6896017344b00b9703005cb81802e4efc017277e00b90b9805c85cc02e35f60171afb00b8a77805c53b802e1dbc0170ede00b8445005c222802e0486017024300b7df1005bef8802deb14016f58900b77b4005bbda002dd228016e91400b7178005b8bbc02db95e016dcaf00b6b2c005b595c02da034016d01a00b5ec0005af60002d6e2c016b71600b5871805ac38802d5506016aa8300b5224005a912002d3c020169e0000b4bdf005a5ef802d235801691ab00b4599005a2cc802cfdda0167eed00b39620059cb1002cd8de0166c6f00b30018059800c02cb3e401659f200b29e500594f2802c9b840164dc200b23ec00591f5802c832e016419700b1a9d0058d4e802c5e220162f1000b14830058a41802c459e01622ce00b0e540058729c02c20ba016105d00b05110058288402c0850016042800aff110057f88802be41a015f20d00af6158057b0ac02bcc0a015e60400aeff780577fb802bb3ce015d9e700ae9da00574ed002b9b6e015cdb700ae3bd80571dec02b8302015c18100addc08056ee0402b6ac4015b56100ad79a0056bcd002b52a6015a95300ad18780568c3c02b39fa0159cfd00acb8480565c2402b16380158b1c00ac295805614ac02afe040157f0200abc878055e43c02ae5a801572d400ab6698055b34802ab6260155b1300aaa9a005554d002a86cc015436600a9eb20054f59002a6f04015378000a98a10054c50402a56c20152b6000a92a90054954802a3ee60151f7300a8cb7805465b402a278401513c200a83d600541eb002a037401501b900a7dde8053eef0029dfb0014efd700a74ec8053a760029c7b2014e3d900a6ee60053772c029b000014d80000a69018053480c029985e014cc2f00a63238053191c02980ac014c05600a5d360052e9b002968e6014b47200a543d0052a1e802944f8014a27c00a4e42805272100292d6801496b400a486880524344029162c0148b1600a42a500521524028fed60147f6b00a3cd60051e6ac028dc360146e1b00a341b0051a0d0028c4a2014625100a2e4500517228028ad9801456ca00a259480512ca40288ad4014456a00a1fdf8050fefc02873d001439e800a1a0c8050d0600285cdc0142e6e00a144a0050a25002845ba01422dd00a0e7f005073f80282eb2014175900a08c1005046080280bc401405e2009fd10804fe884027e8fe013f47f009f73d804fb9ec027d15e013e8ae009f17a804f8bd0027ba1e013dd0d009e8d8004f46c002797bc013cbde009e050004f02800277588013bac4009da90004ed4800275ec2013af61009d4e4804ea7240274804013a402009cf1c004e78dc0273138013989a009c973004e4b980271a320138d19009c3ab804e1d5c027034c01381a5009bb2f804dd978026e1b401370da009b580804dac00026bfbe0135fdf009ad11004d6888026a8f40135479009a771804d3b8c02686e801343740099ee0804cf70002670920133849009994e804cca7402659980132ccc0099396804c9cb402642e601321730098de5804c6f2c0262c5a013162c0098857804c42bc02616180130b0c00982bc804c15e4025ffba012ffdb0097d19804be8cc025e900012f480009776f004bbb78025d28a012e94400971ef804b8f78025bc5a012de2d0096c47804b6238025a600012d2ff00966a7804b3538025844c012c2240095e57004af2b80256e98012b74b00958ea804ac7500254d34012a69a0095097004a84b802537960129bcb0094b18004a58bc025218001290bf00945a2004a2d100250b14012858a0093ffd0049ffe8024f4f60127a7b00937990049bcc4024d37c01269bd0093219004990c8024bd4c0125ea50092c97804964b4024a74001253a0009270500493828024915801248ac009219980490ccc0247bb80123dda0091c290048e14402465f001232f800916c40048b61c0243a320121d180090bc900485e4802424300121218009064c004832600240e88012074400900d18048068c023f814011fc09008f5da0047aed0023cc9c011e64e008f06e00478370023b6c0011db60008eb118047588c023a158011d0ac008e59d80472ce80238112011c088008dd758046ebac0236b76011b5bb008d83d8046c1e402355f8011aafa008d2d38046969c023406e011a036008cac48046562402320860119043008c56780462b3c0230b4401185a1008c017804600b8022eb4601175a2008b5468045aa2c022cab6011655b008b00e0045806c022b5b40115ada008aacc00455660022a0aa0115054008a57f80452bf80228b0a0114585008a0020045000c02275500113aa80089ab98044d5cc02260040113002008955c8044aae40224b34011259a008901e004480f002235de0111aef0088ac38044561802220a80111054008858280442c140220b7201105b9008804480440220021f672010fb390087ae90043d748021e162010f0b100875af0043ad78021cc52010e6290087075804383ac021b74c010dba60086b38804359c4021a282010d140008661b804330dc0218e38010c71c00860e700430738021794a010bca50085bb68042ddb0021649e010b24f008569a0042b4d00215028010a814008517500428ba80213b0e0109d870084c34004261a0021264c010932500846f9804237c8021118a01088c300841ce80420e70020fd460107ea30083cae8041e56c020de2a0106f1500834f38041a794020bf040105f810082d2500416928020aa8e010554700828130041409802096320104b1700822f300411794020815e01040af0081dcf0040ee740206cf8010367b00818b98040c5cc020586a0102c35008139b80409cdc02043d001021e80080e72004073900202f8801017c4008095600404aac0201b0a0100d850080435004021a402006a80100354007ff25803ff92801ff27e00ff93f007fa19003fd0c401fde0800fef04007f50f803fa87c01fc9d600fe4eb007efef803f7f7401fb59400fdaca007eade803f56f001fa10e00fd087007e5c1803f2e0c01f8cd200fc669007e09c003f04e001f780600fbc02007db7e003edbf001f639400fb1c9007d66b803eb35c01f4fb000fa7d6007d169803e8b4c01f3b7200f9db9007cc5b003e62d801f274600f93a3007c75b803e3ad801f133000f8998007c251003e128801efef000f7f78007bd33003de99801eeb3800f759c007b85a003dc2d001ed7ca00f6be5007b366803d9b3401ec3a200f61d1007ae76803d73b401eb03800f581b007a996803d4cb401e9c4a00f4e22007a4a6003d253001e888200f44400079fba803cfdd401e755c00f3aae007987e003cc3f001e583200f2c190079385803c9c2801e445800f222c0078eac003c756001e30b600f185b00789c5003c4e2801e1d1c00f0e8e00784de803c26f401e09a400f04d20078007003c003401df63200efb180077b1b003bd8d801de25a00ef12d00773ce003b9e7001dc57e00ee2bf0076efc003b77e001db23000ed9180076a1f003b50f801d9ebc00ecf5d0076540803b2a0401d8b6c00ec5b60076066003b033001d781000ebc080075b97803adcbc01d64bc00eb25d00756b9003ab5c801d512e00ea89700751d8803a8ec401d3dd400e9eea0074d08803a684401d2acc00e95660074841803a420c01d177600e8bbb007436b003a1b5001d03d600e81ea0073e9f0039f4f801cf0f200e787700739ce8039ce7001cdd8c00e6ec400734f58039a7ac01cca4000e651f007303a803981d401cb72200e5b910072b5480395aa401ca3f400e51f900726a10039350801c90e200e48710071f830038fc1401c748600e3a430071ab00038d58001c613800e309c00715fd8038afec01c451800e228c0070ef00038777c01c324000e19200070a330038519801c1f0a00e0f85007055800382ac001c0c8200e064100700c10038060801bf9a600dfcd3006fc120037e08c01be6e400df372006f7788037bbbc01bd44400dea21006f2ae0037957001bc14600de0a3006edf200376f9001baeda00dd76b006e95100374a8001b9bd600dcdea006e48b8037245801b88ac00dc456006dfcf0036fe7801b75ea00dbaf5006db208036d8fc01b632800db193006d66e0036b36c01b508e00da846006d1cb80368e5801b34cc00d9a66006caec8036576001b194400d8ca2006c3fd00361fe801b067e00d833f006bf580035fab401af40800d7a04006babe0035d5f001ae1ce00d70e7006b6418035b20c01ac6a200d6350006af4f80357a7c01ab41000d5a08006aacb8035565c01aa1fe00d50fd006a63f803531f801a8fd200d47e8006a1b080350d8401a7d9c00d3ece0069d2d8034e96c01a6be000d35f000698a10034c50801a591800d2c8c00694078034a03c01a476400d23b20068f8d80347c6801a34f200d1a790068afa003457d001a231a00d118c00686730034339801a111200d08890068216003410b0019ff4600cffa30067d898033ec4c019ed4400cf6a200679178033c8bc019db6400cedb200674970033a4b8019c95200ce4a90066ffe80337ff0019b73c00cdb9e0066b9800335cbc019a55400cd2aa00667298033394801993d400cc9ea00662c08033160401981e800cc0f40065e3b0032f1d8019700800cb80300659ad0032cd680195dea00caef500655440032aa200194c7a00ca63c00650ec803287640193b5200c9da90064c98803264c4019211400c908a006460a803230540190efe00c877e006418980320c4c018fd8c00c7ec50063d398031e9cc018ec3e00c761f00638ce0031c670018da7200c6d39006346b0031a358018c8ca00c6464006300400318020018b74a00c5ba50062ba700315d38018a59e00c52cf0062740003139fc018944000c4a1e00622e88031174401882d400c416a0061e7e0030f3f0018713200c38990061a260030d12c0185fec00c2ff500613ab00309d54018465600c232b0060f7880307bc001834f600c1a7b0060b130030589801823a400c11d200606cc00303660018127000c093800602718030138c018010e00c0087005fe2c802ff164017e77e00bf3bf005f7c2802fbe14017d69a00beb4d005f386002f9c30017bd5200bdea9005ed34802f699c017ac6600bd633005e8ff002f47f80179b5400bcdaa005e4a9002f25480178a5000bc528005e075002f03a8017797e00bbcbf005dc4e802ee274017687c00bb43e005d7fe802ebff4017576600babb3005d3c0802e9e00017468600ba343005cf81802e7c0c017354e00b9aa7005cb40802e5a00017247400b9239005c6f6002e37b0017137a00b89bd005c2dc802e16e4017032c00b8196005bea3802df51c016f24e00b7927005ba71002dd388016e16e00b70b6005b646802db234016d0c000b6860005b224802d9124016c03800b601c005ae10002d7080016afe200b57f1005a9f3802d4f9c0169fac00b4fd5005a5d4802d2ea40168f0e00b4786005a1c9002d0e480167eb800b3f5b0059da8802ced440166e5200b3729005997f002ccbf40165dd800b2eec0059578002cabbc0164d5800b26ab0059141002c8a080163c9200b1e490058d11802c688c0162c1600b160b00588f7802c47b80161bfe00b0dff00584f0802c27800160b7000b05b800580d4802c069c015fac000afd600057ca3002be514015ea7200af5390057893802bc490015d9fc00aecfd005747a802ba3d4015c9ea00ae4f50057075802b83a8015b9ec00adcf60056c78802b63c4015a9e200ad4f1005687d802b43ec01599e000accf0005646b802b235c01589c000ac4e00056077802b03b80157a0000abcff0055c79802ae3cc01569a800ab4d40055476802aa3b401549d600aa4eb005506a002a834c015395400a9caa0054c64802a6324015298600a94c30054868002a434001519c400a8ce10054475802a23ac0150a4a00a8524005409c802a04e4014fa6e00a7d370053ca08029e504014ea6200a753100538a18029c508014dac400a6d6200534a80029a540014cac000a656000530c880298644014bb4200a5da10052ce480296724014abfa00a55fd0052905002948280149c1000a4e070052511002928840148c5800a462b0052125002909280147cee00a3e770051d4d0028ea680146d6a00a36b300519718028cb880145e0a00a2f0500515878028ac3c0144e3400a2719005119e00288cec0143ede00a1f6f0050dba80286dd00142f0c00a178500509d780284ebc0141f7200a0fb700505f800282fc0014103000a0818005023080281180014014000a009f004fe650027f328013f1ee009f8f6004fa888027d444013e24a009f125004f6a68027b534013d332009e999004f2e400279720013c39e009e1cf004eef6802777b4013b43a009da1d004eb1d002758e8013a514009d28a004e75c80273ae401395e4009caf2004e39580271cac01386b6009c35b004dfbd8026fdec0137764009bbb1004dbf40026dfa0013683c009b41e004d81f8026c0fc01358d8009ac6c004d44a8026a2540134990009a4c8004d072802683900133a5c0099d2e004ccb8802665c40132b9600995cb004c905002648280131ccc0098e65004c55080262a840130dd400986ea004c17300260b98012fe800097f40004bdc58025ee2c012efb200977d9004b84e0025c268012d9980096cca004b47f0025a3f8012cada009656c004b0ca80258650012bba40095dd1004ad18802568c4012ad020095681004a95780254abc0129df80094efc004a5ab80252d5c0128fae00947d7004a20800251040012809c009404e0049e4f0024f278012720400939020049abc0024d5d8012636000931b0004971a8024b8d001254da0092a6d004936000249b00012467e009233f0048fd100247e8801237ae0091bd70048c15802460ac0122934009149a0048887002444380121ae60090d7300484db802426dc0120c74009063a004815200240a90011fde4008fef20047daf8023ed7c011ef7e008f7be0047a110023d088011e0e2008f07100476688023b344011d2bc008e95e00472da802396d4011c42a008e2150046f4480237a24011b608008db040046bc900235e44011a7f4008d3f90046836002341b001199b6008ccdb00464ae002325700118b6c008c5b60046110802308840117cee008be770045d7b0022ebd80116ec0008b76000459e88022cf440116076008b03a00456590022b2c40115278008a93c00452f20022979001144d0008a2680044f5f80227afc01136ce0089b660044c0200226010011295000894a80044887002244380111b020088d8100444f6802227b40110cc00088660004416380220b14010fe660087f330043dec0021ef60010f0f200878790043a7d0021d3e8010e32e008719700437040021b820010d5520086aa9004339a00219ccc010c79200863c9004302000218100010b96a0085cb50042c99802164cc010ab5000855a8004290d802148680109d680084eb400424010021200801088f4008447a00420840021041c0107b800083dc00041d228020e9100106d8600836c200419b10020cd880105faa0082fd500416458020b22c0105264008293200412f3002097980104516008228b0040f9500207ca801037ac0081bd60040c2a0020615001029fa00814fd00408d0002046800101c940080e4a004058800202c400100f32008079900402138020109c01001ce00800e7003fec0001ff60000ff47a007fa3d003fb5c801fdae000fe6dc007f36e003f802001fc01000fd958007ecac003f49f001fa4f800fcc02007e601003f159001f8ac800fbef0007df78003ec61801f630c00fab26007d593003e926801f493400f9e0e007cf06003e5e4801f2f2000f9106007c883003e2ac801f156400f842e007c217003df63001efb1800f775a007bbad003dc29001ee13c00f69f6007b4fb003d8e1001ec70400f5cfa007ae7d003d5a1801ead0c00f4fc8007a7e4003d254001e92a000f42a0007a14f003cefd801e77e800f35a40079ad1003cbd6801e5eb400f28f00079478003c898801e44c400f1bbe0078ddf003c55e801e2af000f0f2e0078797003c222801e111400f023e007811f003bef1801df78c00ef5580077aac003bbbd801dddec00ee8a00077450003b88a001dc44800edbe60076df3003b55b801daadc00ecf0c0076786003b225801d912c00ec214007610a003aef1001d778800eb59c0075ace003abd1001d5e8800ea8c40075461003a8ac001d456000e9c420074e20003a57d801d2bec00e8fb400747da003a258001d12c000e7cec0073e760039d97001cecb400e700600738030039a61801cd30c00e635c00731ae0039744001cba2000e56dc0072b6e0039419801ca0cc00e4a1a007250d00390f4001c87a000e3da00071ed00038dcf801c6e7800e3116007188b0038abb801c55dc00e24a80071254003879b801c3cdc00e186a0070c340038494001c24a000e0bfa00705fc0038177801c0bbc00dff8a006ffc50037e56801bf2b000df33c006f99e0037b47801bda3c00de6e8006f374003782d001bc16400ddac4006ed600037533801ba99800dce86006e743003720a801b905400dc23a006e11d0036f0e801b787400db66a006db350036c18001b60b800daa34006d5190036910001b488000d9e64006cf320036615001b30a800d9236006c91b0036329801b194800d8696006c34b0036026001b012c00d7a80006bd400035d2c801ae96000d6eb4006b75a0035a29801ad14c00d6288006b144003571c801ab8e400d5664006ab31003541a801aa0d000d4aba006a55d0035121001a890800d3eaa0069f550034e27801a713c00d32ac00699560034b29801a594c00d26e000693700034832801a419000d1aae0068d57003453c801a29e400d0f1a006878d003423d001a11e800d02f8006817c0033f4d0019fa6400cf7580067bac0033c698019e34c00ceb8e00675c700339590019cac800cdf780066fbc003365e8019b2f400cd36600669b3003336680199b3000cc7e600663f300330890019844800cbc540065e2a0032da100196d0800cb0f6006587a0032ac10019560800ca4f4006527a00327ce80193e6c00c993e0064c9f00324dc801926e400c8db000646d800321eb80190f5800c81cc00640e60031eff0018f7f800c76520063b280031c1e8018e0f400c6ac6006356300319480018ca4000c5f340062f9a003165e0018b2ec00c53ec00629f6003139900189cc800c48ea006247500310d08018868400c3da00061ed00030df500186fa800c320e00619060030b15001858a800c26ba006135b00308458018422c00c1b520060da9003056b00182b5800c103a006081d00302908018148400c04a40060252002ffbd8017fde800bf8fc005fc7d002fcc20017e61000bed56005f6ab002f9f30017cf9800be218005f10b002f72a8017b95400bd6b2005eb59002f43b0017a1d800bcb66005e5b2002f00a8017805400bbac2005dd61002ed4300176a1800baf9a005d7cd002ea76801753b000ba444005d222002e7b500173da400b9946005cca3002e4f00017278000b8e2a005c715002e22a0017115000b831a005c18b002df538016fa9c00b77e4005bbf2002dc9a8016e4d000b6d1c005b68e002d9df8016cef800b6268005b134002d7308016b98400b5742005aba0002d46c8016a36000b4c32005a619002d1a380168d1c00b4118005a08c002ceee0016777000b35fe0059aff002cc1a801660d400b2b1c005958e002c96500164b2400b1ff40058ffa002c6a40016352000b15000058a80002c3ea80161f4c00b0a38005851c002c13d801609ec00aff600057fb0002be790015f3c800af4a80057a54002bbda8015ded000ae9fc00574fe002b91f0015c8f800adf340056f9a002b6710015b38800ad43e0056a1f002b3ba80159dd400ac97c00564be002b0f8801587c400abe880055f44002ae59801572cc00ab3d800559ec002abb780155dbc00aa97e00554be002a916001548b000a9ef00054f78002a67f801533f800a94d40054a69002a3e600151f3000a8a060054503002a1230015091800a7f940053fc90029e8c0014f46000a74de0053a6f0029be10014df0800a6a42005352100299310014c98800a5f440052fa2002967f8014b3f400a54be0052a5f00293e600149f3000a4a660052533002914100148a0400a3fbc0051fde0028eb18014758c00a35440051aa20028c0f8014607c00a2b18005158b002897700144bb800a20a0005105000286d9801436cc00a16600050b2f00284490014224800a0c10005060600281bc00140de000a019e00500cf0027f178013f8bc009f70a004fb850027c7e0013e3f0009ec9a004f64d00279dc0013cee0009e282004f14100277620013bb10009d888004ec4300274e60013a730009ce44004e722002724580139228009c440004e2200026fc780137e3c009ba22004dd110026d4500136a28009afc2004d7e10026aa900135548009a588004d2c40026828801341440099b62004cdb100265a000132d000099180004c8c000263258013192c0098774004c3ba002609b001304d40097d82004bec10025e278012f13c009739e004b9ce0025bad8012dd6400969d8004b4ec002593e8012c9f40096004004b00200256c98012b64c009562c004ab1600254400012a2000094c2e004a61600250a38012851c0093dc20049ee10024e37001271b800933e200499f00024bba00125dd00092a1c004950e002495280124a900091fee0048ff600246c68012363000916300048b180024458801222c40090c78004863c00241d780120ebc00902a400481520023f730011fb8c008f8e00047c700023d050011e824008ef3a004779c0023a9f8011d4fc008e57a00472bd00238350011c1a8008dbf00046df800235da8011aed0008d2880046943002336d80119b68008c8f40046479002310b00118858008bf9c0045fce0022eb8001175c0008b5fe0045aff0022c538011629c008ac72004563900229ee80114f74008a2dc004516e002278b00113c58008995c0044cae00225300011297c008900c004480500222d2801116940088678004433c002207b001103d80087d320043e980021e158010f0a8008737e00439bf0021bae0010dd700086a0e004350700219568010cab000860ba004305d00217008010b80400857ba0042bdc00214ba8010a5d00084e5c004272d00212740010939c00844f200422790021001801080080083b460041da30020dad00106d68008321c004190d0020b5500105aa8008287a004143d00208ff001047f80081f840040fc200206c30010361400816940040b4900204878010243c0080da400406d10020237801011b800804100040208001ffd8800ffec4007fae0003fd70001fda9800fed4c007f224003f912001fb53800fda9c007e8bc003f45e001f90f800fc87c007df94003efca001f6c9000fb648007d6e0003eb6f001f490800fa484007cdb4003e6da001f24c800f9264007c4ae003e257001f00c800f8064007bbe2003ddf0001edd7000f6eb8007b31c003d98e001eba1000f5d00007aa2e003d517001e970000f4b80007a15a003d0ad001e747800f3a3c00798c2003cc61001e505000f28280078f7e003c7bf001e2c4000f1614007868a003c344001e08d800f046c0077dec003bef6001de59000ef2c80077500003ba80001dc27800ee13c0076bfe003b5ff001d9db000eced4007630a003b185001d79f000ebcf80075a5e003ad2f001d57f000eabf80075176003a8ba001d340000e9a000074872003a439001d109800e884c0073fbc0039fde001cedb000e76d800736ee0039b77001cca9800e654c0072e98003974c001ca92800e549400725d400392ea001c868000e43400071d600038eb0001c64d800e326c00714b40038a5a001c421000e21040070c420038621001c1f3800e0f9c007033e003819e001bfc1000dfe08006fade0037d6f001bdaa800ded54006f274003793a001bb87800ddc3c006e9ac00374d6001b963000dcb18006e11e003708f001b740800dba00006d8b60036c5b001b523000da918006d0040036802001b2fe800d97f0006c79a00363cd001b0cf800d867c006bf280035f94001aec8000d7640006b70a0035b85001acb9000d65c4006aeae0035757001aaa5800d552c006a6ae0035357001a895800d44ac0069e420034f21001a684800d342400695fa0034afd001a47a000d23c80068dc200346e1001a268800d1340006859600342cb001a079000d03c40067df60033efb0019e7a800cf3d400675fe0033aff0019c86000ce4300066db400336da0019a61800cd30c006656800332b30019851000cc2880065d360032e9b0019653000cb29800655000032a80001944b000ca2580064d4a00326a50019249000c92400064534003229a0019061800c830c0063db40031eda0018e67000c733800635680031ab30018c58800c62c40062d5400316a90018a4f000c5278006250800312840018838000c41c00061cec0030e760018642800c321400615340030a990018457800c22b40060d6400306b2001825f800c12fc00605bc00302dd0018074000c03a0005fdb6002fedb0017e73800bf398005f5fc002fafe0017c7e800be3f0005ee16002f70a0017a8e000bd470005e660002f32f001789f800bc4fc005de70002ef38001769e000bb4f0005d67c002eb3e00174ac800ba564005cee8002e77400172c3000b9618005c6fc002e37d00170c3000b8618005bf30002df980016ece800b7674005b746002dba30016cd6000b66b0005af8c002d7c60016af0800b5784005a80e002d407001690b000b4858005a04e002d0270016721000b390400598e4002cc72001654b000b2a580059140002c8a00016364800b1b2400589f6002c4fb0016193800b0c9c005826a002c1350015fab000afd580057adc002bd6d0015dc3000aee180057348002b9a30015be7000adf340056be2002b5f10015a1e800ad0f400564be002b25e001583e800ac1f40055d56002aeaa0015665000ab32800555d2002aae9001547f800aa3fc0054e32002a71900152a7000a953800546f8002a37b00150d0000a86800053f880029fc40014eea000a775000537f80029bfc0014d1c800a68e000530e800298740014b4e800a5a74005299200294c90014976800a4bb40052256002912a00147b3800a3d9c0051b2e0028d9700145d7000a2eb000513b600289db001440b800a20580050c62002862f0014234000a11a000505300028296001406e000a0370004fe280027f130013ea30009f518004f6e60027b720013cd18009e688004efce00277e70013b0e0009d870004e8c4002746200139580009cac0004e206002710300137a50009bd24004db0e0026d8700135d78009aebc004d3ee00269f700134188009a0c4004ccca00266650013257000992b0004c5e400262f2001308a80098454004beb80025f5b0012ed280097694004b7dc0025bed0012d14800968a4004b0e600258730012b5f80095afc004aa0a0025505001299a80094cd4004a324002519100127ec00093f600049c7e0024e3e00126498009324800495a00024ad0001249e000924f00048ef8002477c00122df800916fc00487fc00243fe001212900090948004814400240a10011f7c8008fbe40047a8c0023d460011dce8008ee74004740e0023a070011c358008e1a80046d8e00236c40011a948008d4a400466fa002337d00118da8008c6d40046024002301200117318008b98c00459740022cba00115918008ac8800452f8002297c00113ef00089f780044c6c002263600112518008928c00445d800222ec001109b000884d80043f380021f9c0010ef38008779c004389e0021c4f0010d5d80086aec004323e002191f0010bbe80085df00042bae00215d70010a2080085104004257000212b80010883000844140041ed20020f6900106e68008372c004187c0020c3e001054480082a2400411cc00208e6001039e00081cf00040b4800205a400102060008102c00404cc0020266001006600080330003fe68001ff34000fecc8007f660003f7ee001fbf7000fd3a8007e9d0003f1a4001f8d2000fba60007dd2c003eb9c001f5ce000fa1c0007d0e0003e56c001f2b6000f88e8007c470003defe001ef7f000f7040007b820003d8fe001ec7e000f56a0007ab50003d282001e941000f3db80079edc003cc7a001e63d000f257000792b8003c666001e333000f0db000786d8003c04e001e023000ef4580077a2c003ba00001dd00000edbd00076de8003b3fe001d9ff000ec4280076214003ae02001d701000eac300075618003a82c001d416000e94380074a1c003a20e001d106000e7ad00073d680039b8e001cdc7000e62c80073164003958e001cac7000e4a8000725400038fa0001c7cf000e338000719c000389c4001c4e1000e1b800070dc000383ee001c1f7000e039000701c80037df2001bef9000debb0006f5d800377e8001bbf4000dd3a0006e9d000371f0001b8f8000dbcd0006de680036c58001b62c000da5a0006d2d00036648001b324000d8e68006c73400360d6001b06b000d7770006bbb80035ade001ad6f000d5fe8006aff40035542001aaa0000d4978006a4bc0034f82001a7c1000d32d0006996400349ee001a4f6000d1c580068e2c003444e001a227000d059800682cc0033e7a0019f3d000cee18006770400338c00019c60000cd7d80066bec003336000199af000cc2b8006615c0032da800196d3000cabd800655e800327fe00193ff000c94d00064a680032258001912c000c7e200063f100031cd20018e69000c6828006341400317440018ba2000c51a800628d400311a000188d0000c3b780061db80030c18001860b000c256000612ac00306c60018362000c10a00060850003016c00180b6000bfb48005fda0002fc1e0017e0f000be598005f2cc002f6b40017b59000bd018005e808002f14e00178a7000bba38005dd1c002ebc800175e4000ba448005d224002e6840017341000b9000005c800002e17000170b7000b7b00005bd80002dc3a0016e1d000b6600005b300002d6d40016b6a000b5080005a840002d16800168b4000b3b600059db0002cc36001661a000b25a800592d4002c6fe001637e000b116800588b4002c1d000160e8000afc800057e3c002bc7c0015e3e000ae76000573b0002b7560015bab000ad4280056a14002b25e001592f000abf380055f9c002ad4a00156a5000aab4000555a0002a83a001541c000a96f00054b70002a33c001519e000a835000541a80029e2c0014f16000a6e980053748002990e0014c86000a59f00052cf800294060014a03000a45c800522e40028ef4001477a000a3110005188800289da00144ed000a1d800050ec000284e00014270000a09a800504d0002800c00140060009f6a8004fb540027b2a0013d950009e288004f14400276300013b180009ceb8004e75c002711c001388d0009ba98004dd440026c3600136190009a6b8004d35c0026718001338c00099278004c9380026228001311400097f10004bf880025d620012eb100096d08004b68400258cc0012c6600095a68004ad3000254440012a2200094770004a3b80024f7000127b8000933d800499ec0024a920012549000920b8004905c0024606001230300090e18004870c002414400120a10008fbf00047df80023c9e0011e4f0008e910004748800238100011c080008d7a00046bd0002337600119ba0008c4a800462540022ed000117680008b26000459300022a58001152c0008a038004501c002259e00112cf00088d6000446b00022102001108100087ae00043d700021c6c0010e36000868e0004347000217f80010bfc000856c00042b60002137a00109bd0008452800422940020f0e0010784000832e800419740020a820010540000821f000410f80020660001033000080fd800407ec00201ac00100d50007fdb8003fedc001fd0a000fe850007eb58003f5ac001f892000fc490007d8e0003ec70001f3ec000f9f60007c6a0003e350001efb6000f7db0007b658003db2c001eb80000f5c00007a560003d2b0001e72a000f395000794c0003ca60001e2fc000f17e000783e8003c1f4001dee0000ef7000077348003b9a4001daba000ed5d000762e8003b174001d682000eb4000075148003a8a4001d264000e93100074180003a0c0001ce80000e7400007316000398b0001ca58000e52b000721080039080001c64a000e3250007114000388a0001c246000e123000700d8003806c001bdf6000def80006efc800377e4001b9ee000dcf70006df680036fb4001b5b6000dadb0006ced8003676c001b1a8000d8d40006bed80035f6c001add8000d6ec0006af38003579c001a9be000d4df00069ec80034f60001a5ca000d2e300068f300034798001a1c8000d0e400067f480033fa40019dc8000cee400066f7000337b800199f4000ccfa000660180033008001961e000cb0e0006508000328400019248000c9240006413800320980018e5c000c72e000631a000318d00018a4e000c52700062118003108c001868a000c34500061290003094800182ac000c1550006035800301ac0017f24000bf920005f478002fa380017b4c000bda60005e5d8002f2ec00177c0000bbe00005d768002ebb00017414000ba090005c940002e4a00017098000b84b0005bae0002dd700016cf2000b6790005ac90002d648001693e000b49e00059d28002ce9000165b4000b2d900058f30002c7940016202000b101000580c0002c0600015e4c000af2600057190002b8c80015a96000ad4b000563e8002b1f40015766000abb300055600002aafc00153ac000a9d6000547d0002a3e80014ffa000a7fc000538f00029c780014c56000a62b00052a60002953000148ac000a45600051be80028df40014564000a2b200050ee0002877000141fa000a0fc0005010800280840013ea00009f4f0004f3f800279fc0013b4a0009da50004e640002732000137e80009bf40004d9200026c9000134740009a3a0004cba800265d4001312800098930004bd580025eac0012dc800096e40004b07000258380012a8800095440004a35000251a8001271e000938d000495880024ac400123ce00091e700048900002448000120a0000905000047c580023e240011d6a0008eb500046ea800237540011a180008d0c000461e000230f000116d80008b6c000455a00022ad000113ec00089f6000449a800224d400110da000886d00043cb00021e580010d8000086c000042fe000217f00010a6e0008537000422d8002116800107300008398000416480020b1c001040e0008207000409f800204fc00100ea00080740003fde0001fef0000fe1a0007f0d0003f218001f90c000fb2e0007d950003e6c0001f35c000f8320007c190003da90001ed48000f5240007a920003cf60001e7b0000f26200079310003c420001e210000ef9000077c80003b8c8001dc64000eca800076540003ace8001d674000e9da00074ed0003a148001d0a0000e6c80007364000394d8001ca6c000e3c000071e000038948001c4a4000e0c0000705f00037d18001be8c000dde40006ef2000371f0001b8f8000db100006d87000366c0001b35c000d8660006c3300035c58001ae2c000d5c60006ae3000351d0001a8e4000d31c000698d00034770001a3b4000d07c000683c00033c880019e44000cdcc00066e60003318800198c4000cb020006581000326600019330000c842000642100031bd80018dec000c5a800062d40003119000188c8000c3040006181000306900018348000c076000603b0002fcc80017e64000bdda0005eed0002f2280017914000bb2a0005d950002e76000173b0000b8900005c480002dd100016e84000b6140005b0a0002d38000169bc000b3b600059db0002c9c000164e0000b13000058980002bfe80015ff4000aebe000575e0002b6100015b08000ac5a000562d0002ac400015620000a9e000054f00002a2c80015164000a79200053c9000299600014ca8000a50a000528500028f300014798000a298000514c0002858800142c4000a044000502200027c780013e3c0009df80004efc000272f8001397c0009ba80004dd300026a40001351c00099500004ca8000260a0001305000096f80004b7c000257a80012bd400094da0004a6d00024dd000126e8000923e000491f0002446800122340009006000480100023bc80011de40008dd600046eb000232f000119780008b9200045c8000229c800114e4000895200044a9000220c80011064000872a0004395000218700010c380008518000428c0002104800108240008314000418a000207b000103d800080c800040640001fec8000ff640007ea80003f540001f678000fb380007caa0003e550001eea8000f7540007a9e0003d4f0001e690000f34400078b00003c570001de70000ef3800076960003b4b0001d638000eb1c00074920003a490001ce18000e70c000727e000393f0001c650000e324000709200038490001be28000df140006e98000374c0001b680000db400006ca800036540001aef8000d77c0006ac800035640001a7c0000d3d800068f6000347a0001a018000d00800066ea000337500019828000cc140006512000328900019038000c81c0006316000318b00018908000c484000615a00030ad00018238000c11c0005fa20002fd100017b28000bd940005de20002ef100017438000ba180005c2e0002e1600016cc8000b6640005a540002d2a000165c8000b2e400058a80002c5400015f40000afa000056ee0002b7700015898000ac4c00055380002a9c00015190000a8c8000538800029c300014aa0000a55000051d000028e800014408000a2040005034000281900013d400009ea00004e76000273b000136a00009b500004ce0000266e0001300800098040004b2e0002597000129a800094d4000498200024c1000122b0000915400047de00023ef00011c280008e10000463c000231e000116000008af800044bc000225e000110100008808000435600021ab00010aa8000855400041e200020f1000104c80008264000408800020440000ff080007f840003f080001f840000f9300007c980003d920001ec90000f39800079cc0003c420001e210000ee58000772c0003adc0001d6e0000e8a80007450000396e0001cb70000e328000719000038300001c180000de180006f0c00036d60001b6b0000d8a80006c5400035760001abb0000d310000698400034140001a0a0000cde000066f000032d6000196b0000c900000648000031a200018d10000c4300006214000305e000182f0000bf100005f880002f2800017940000bac00005d600002e2000017100000b5d80005aec0002cd4000166a0000b0d000058680002b9200015c90000ac0000056000002a54000152a0000a7200005390000292c00014960000a268000513400027fa00013fd00009d980004ecc00026d8000136c000099600004cb000025d200012e9000094c00004a60000249e000124f000090100004808000239400011ca00008c38000461c0002292000114900008858000442c000218800010c4000083e800041f40002070000103800007fc00003fe00001f780000fbc00007c500003e280001e8e0000f47000078780003c380001d980000ecb000074680003a300001ca20000e5100007118000388c0001bca0000de500006d38000369c0001ad80000d6c00006938000349c00019e00000cef000065b000032d800019020000c80000062600003130000181e0000c0f00005ef80002f7c000174a0000ba500005b580002da800016620000b31000057e00002bf0000158a0000ac5000054a00002a5000014ba0000a5d0000514800028a400013f600009fb00004e680002734000134000009a000004b9000025c40001276000093b00004838000241800011c000008e000004538000229c00010fc000087e00004258000212c0001038000081c00003f680001fb40000f8200007c100003ca80001e540000ed00000767000039b80001cd80000e200000710000036f00001b780000d7200006b9000034700001a380000cde000066f0000322000019100000c3e000061f00002fb000017d80000b9a00005cd00002d38000169c0000b02000058100002ab000015580000a6a000053500002898000144c00009e200004f1000026800001340000095600004ab00002478000123c00008d8000046c00002258000112c0000860000043000002088000104400007f200003f900001ef00000f78000078200003c100001d500000ea80000712000038900001b800000dc000006a20000351000019b00000cd00000636000031b000017e00000bf000005c200002e1000016500000b28000056000002af000014b00000a58000050000002800000133000009940000496000024a000011a800008d4000043c000021e00001028000081400003da00001ed00000ea00000750000038000001bf00000d5000006a80000330000019700000c38000061c00002f0000017700000b18000058c000029e000014f000009e800004f400002520000129000008e000004700000214000010a000007d000003e800001dc00000ee00000700000037c000019e00000cf000005f800002fc000016c00000b60000056000002b0000013c000009e00000490000024800001040000082000003b000001d800000d6000006b000002f0000017800000ac000005600000258000012c000008a0000045000001d800000ec000006c00000360000019000000c8000004e0000027000000f80000078000002e000001700000080000003c000000c000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+64)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8329a03dcb88c0f629f103d494e00f41fff03cc6cd00f215fd03c445400f00c8503bc1e840ee03a903b3fa580ebfa1103abd56c0e9f08a03a3ae400e7e6b0039b89c00e5ddf9039364640e3d513038b43800e1cc2c038322000dfc2ff037afc640ddba230372d6000dbb13f036ab2100d9a891036292f80d79f9f035a6aac0d59722035249cc0d38dca034a2a680d1871d034208700cf7dc90339e6380cd75070331c1080cb6b9b0329a0500c9641b0321804c0c75c1a031961c80c553b3031142040c34c5d03091ef00c143ed0300fd540bf3c5202f8e29c0bd348e02f0c2200bb2d2702e8a6b00b925f502e089280b71e8e02d86f800b5179a02d053240b3116102c836980b10a7e02c01c980af031a02b7ff040acfbf902afe3580aaf57d02a7cad40a8eeaa029faeac0a6e885029793100a4e175028f75780a2dab902875c8c0a0d463027f466809ece1502772d2c09cc838026f148009ac24b0266fd08098bb6f025ee4c4096b6630256d160094b1ad024eb940092abcf0246a548090a6ef023e8e8c08ea1b602367c1008c9c24022e688c08a977a0226539808891f0021e3f300868d1c02162c9c0848829020e1828082832b020603480807e7401fdee3807e7a1601f5e0ac07c75e501edca5807a709d01e5bc440786d5901ddacc4076690e01d59cc8074648f01cd8c60072613701c57eb00705dbe01bd6d4006e5a6301b5676406c57a701ad580c06a52d001a5476c068502e019d3af40664c6701952cd80644a95018d26fc06248f701851f940604784017d1b7c05e457001750fe405c4460016d10b005a438b01650d5405842ce015d099405641fa0155064c054412a014d0400052415401450700050414d013d02f804e40840135077404c423d012d0ba004a439f012512f40484580011d1470046473301151f340444831010d26900424a0c01052d2c0404cb700fd386403e4f7400f5464803c52ee00ed52c403a570000e564800385ab800dd71f40365d8d00d582c003462c500cd952c032685400c5ac780306d7b00bdc15402e736600b5dba002c7a5800adf7bc02a824000a6188c0288a89009e3768026928900965d500249b5b008e841c022a62f0086afbc020b164007edbf001ebcd700770ae401cc95e006f3c5c01ad54400677454018e42d005fb118016f4390057f080015055f00503b9c01317dc004887c40112c060040dc4800f41cc003937cc00d59ba00319c5c00b74da002a0ee00099395002290ac007b69f001b2a74005de520013bf08003ff85000c2f0000213a6000452ac0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.table97]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
