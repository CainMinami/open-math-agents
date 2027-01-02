import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 31.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+31)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21031) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21031) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21031=21000+162*(a+i)+31 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf65e03dfb2e01d32d200e9968e06ad6d08356b684168f7ca0b47be505996c182ccb60c15b3fca0ad9fe303f6b2481fb59140f3256c07992b6037e83d01bf41e80dc187e06e0c3e036d1b301b68d940d44ccc06a2663032a1ff81950ffc0c98702064c37f0325a840192d4180c1578c060abc502f851c017c28e00bc74f205e3a7802d6eb1016b75840b3346e0599a3602cabc581655e2c0b1bed2058df6802b809a815c04d40ad7e8c056bf4602b590d015ac8600ab3c4a0559e2302a5fef0152ff740a8fd800547ebf029e4f3814f279c0a62a7a053153d028dddc8146eee00a064d4050326a027e6cb013f365409ea04c04f50250275cf0013ae77809d417004ea0b70274a40813a520009d0f8804e87c4026a28c8135146009a713e04d389e026963d8134b1e8098cfcc04c67e40260f2c81307964097792204bbc90025b99b012dccd4096233404b11990257c55012be2a0095a8e604ad47302551e4812a8f2409516f804a8b7b0253fc68129fe34094e6ca04a7364024eb1c812758e0091fb5e048fdaf0243cf00121e78009034fa0481a7c024014e81200a7008fbd38047de9c0235bf9811adfc808d293e046949f0233e700119f37c08ccac204665610232cdc811966e008c846c0464236022e10c8117086408b3e720459f3702249e101124f0408742b0043a1570218642810c3214085eb1a042f58b02152b0010a9578084d8ee0426c770212acb8109565c08439000421c7f021089e010844f0083f5aa041fad1020ec4e0107626c0834088041a044020b42f8105a17808276080413b04020708d010384640819534040ca990203e478101f23c080b5d60405aeb0200bc601005e2c07f7d0a03fbe8401fb32980fd994807e5e0003f2eff01f814b00fc0a5807dd94a03eeca301f65b400fb2d9807d3ef003e9f7801f2ea200f9751007c0b3603e059b01ee1b380f70d9407b5b6203dadb101ecbfb80f65fdc07a567003d2b3801e7ab580f3d5ac079aa3a03cd51d01e5fc300f2fe14078fd0e03c7e8701e29b380f14d980787b4a03c3da301e196e80f0cb6c077f9d203bfce901dee6680ef7334077a3e203bd1f101dc8f980ee47cc0770e8e03b874701da8c500ed46280764d5e03b26af01d835080ec1a74075f7ee03afbf601d634700eb1a38074ce0003a670001d2e2000e970f4074106a03a083501cfeeb00e7f758073d1ca039e8e301ce9ed80e74f6c0735398039a9cb01cc52c00e6295c072eb08039758301ca5d500e52ea8072824a039412501c5c5c00e2e2dc0715c8a038ae4501c2dc600e16e2c070a252038512801c1e5c00e0f2e006fe960037f4b001bf52280dfa91406f065a037832c01ba2be00dd15e806e618a03730c501b934200dc9a0c06e24b6037125b01b74cd00dba66406d0628036831301b3c8780d9e43c06cc99203664c901b2d6380d96b1806c5000036280001aeb9780d75cbc06b9a08035cd0301ae16580d70b2806b71aa035b8d501ab43380d5a19406abcca0355e6501a872100d43904069f466034fa3301a690100d348080697c58034be2b01a463880d231bc068b5940345ac901a285f80d142f80683d9a0341ecb01a0a7180d0538806802300340117019f18e00cf8c70067b268033d931019d89580cec4ac0673afe0339d7f019c9a980ce4d4c066ffce0337fe6019b63200cdb190066c50e0336284019ac4700cd6238066617403330ba019938700cc9c38066005e033002f01967a580cb3d2c0653d180329e8c0194a4180ca5204064ee5e032772d01931bf80c98dfc0649fe20324ff00190fb200c87d8c064185e0320c2e019015400c80a9c063f1fc031f8fd018e91300c7489406369e4031b4f1018d59a80c6acd4062e2460317123018a51e00c528f0062478e03123c6018885a80c442d0061e7ea030f3f401866a880c33544060db560306dab0182d4480c16a2406068500303427018155980c0aac40604296030214b0180be600c05f2c0601c540300e2a017f8c500bfc62805faad802fd56c017e11980bf08cc05f5ec802faf64017ce2100be710805f129002f8948017bb4280bdda1005ec78602f63c1017a3af00bd1d7405e7bc202f3de101790c980bc864405dd19a02ee8cc0174f1100ba788805d16e202e8b71017410a80ba085405cb92c02e5c9601716e800b8b73c05c36d802e1b6b017047300b8239405bdaa802ded53016f20080b7900405ba30c02dd186016df7580b6fba805b460e02da307016c3e000b61f0005aead202d7569016b17800b58bc005a6a2802d351401695e280b4af0c05a452402d22910168cae80b46574059fb7c02cfdbe0165edb80b2f6dc059576e02cabb50163a7d00b1d3e8058d7e802c6bf40162cfa80b167d00586bc202c35e0016166b00b0b354058352a02c1a9501608d280b0469405792f202bc979015e02000af01000574aa202ba550015c9b400ae4da0057148802b8a43015bc2800ade140056cca202b6651015aea580ad752c056971202b4b88015a14300ad0a1405619da02b0cec015820600ac102c055f60002afb0001578ef80abc77c0559c9802ace4b01559b600aacdac055438802aa1c30154c7580aa63ac055203602a901b0153f0e00a9f870054eab802a755a015365100a9b288054c73602a639a01528e800a9474005491ba02a48dc0151ff580a8ffa80546e0602a3703015173000a8b98005439a602a1cd30150a1100a85080053f306029f983014eb3600a759a80539b12029cd89014d9b980a6cdc805321080299084014c3fc80a61fe4052ed040297680014b6bf80a5b5f8052c9a802964d4014a9b200a54d8c05295820294ac0014a0f900a507c8052604802930240148f3c80a479e00521a340290d19014824800a41240051c3aa028e1d40146c9080a36484051a070028d0360145f6d80a2fb680516c52028b62901456c700a2b63805149b6028a4da0144e0f00a2707005115ce0288ae6014413c00a209dc050f38602879c2014389680a1c4b4050bf800285fc00142b8f00a15c780508c2402846120141a7c80a0d3e005047a602823d30140d9100a06c840502506028128301400ac80a0056404ff166027f8b3013e2a4009f151c04f68ae027b457013d5da809eaed004f467c027a33c013c923809e491c04f136202789af013c096809e04b404ef18602778c2013b830809dc18004e8c4002746200139ed2009cf68804e6ab4027355a0139666009cb33004e489c027244e0138de5009c6f2804e266e0271336013857a809c2bd404df488026fa43013639d009b1ce804d7d6c026beb60135b38009ad9c004d3a580269d2b0134a7b809a53d404d089a026844c0133df60099efac04cd6660266b32013318280998c1404cb5b20265ad901318810098c40404c51020262880013101c809880dc04c2fdc02617ee01307ca00983e5004bfe0c025ff02012f7310097b98804bcca6025e653012eef48097779c04b9ab4025cd5a012e2818097140c04b4726025a393012cdc100966e0804b26a2025934f012c58b80962c5404b059602582cb012bd480095ea4004ae4bc025725e012b0d28095869404ab2920255949012a8a30095451804a81da02540ed0129c3b8094e1dc04a609a025304d012941d8094a0ec04a3fe40251ff101287af00943d78049eeb8024f75a0127340009399f8049bcd0024de6801262c4009316200497ad2024bd690125aaf8092d57c0494a68024a5340124a6300925318049089402484490123e028091f014048e860024742f0122de900916f48048869402443490121da20090ed1004855b80242adc012116180908b0c04814f60240a7b011fd11808fe88c047d3d0023e9e8011e8ba008f45cc047930a023c985011e0bc808f05dc04772da023b96d011d8bb808ec5dc0475300023a980011d0b8008e85c004722de023916f011c4d6008e26ac047034a02381a4011bcde808de6f4046e30a0237185011b4e6008da73004693e602349f3011a112008d0890046742e0233a170118933008c499804614ce0230a660118145008c0a28045f50e022fa870117555008baaa8045c54a022e2a40116d35008b69a8045a55a022d2ad0116174808b0ba40456650022b32601151a3808a8d1c04526ec022937501135f70089afb4044c7ac02263d60112a0300895018044795c0223cae0111a650088d3280445a500222d2801112a9008895480443b2c0221d950110315008818a8043fd0c021fe86010fb6a0087db50043de12021ef09010f39800879cc0043befc021df7e010ebcb00875e540439f66021cfb2010e3eb80871f5c04370e0021b86f010d8568086c2b00435210021a908010d0ad8086856c04332ac0219955010c4dc808626e0042d55a0216aad010a60f00853078042890a02144820109a878084d4380425a8e0212d4701092dd808496ec0423bd80211deb0108b0e808458740421ca00210e4f010836300841b14041fdcc020fee60107ba38083dd1c041dfa8020efd401074120083a090041c0e6020e0730106c838083641004183d2020c1e80105d1c0082e8e00416584020b2c2010558f0082ac78041375e0209baf0103ea70081f534040ebba02075dd01037180081b8c0040cd2c02066950102baa80815d500409f780204fbc0102419008120c8040810e02040860101c850080e42804062b6020315a01014e00080a6fc04025da02012e901005bb00802dd804007f602003fa00ffe35807ff1ac03fe9a401ff4d200ff6a2807fb51403fbbee01fddf600fe757807f3abc03f707801fb83c00fd85e807ec2f003f436401fa1b100fcd2e007e696803f25c601f92e300fc5b5007e2da803f07ea01f83f300fbe47807df23c03eea3801f751c00fb6dd007db6e803ecc9601f664b00f9916007cc8b003e554c01f2aa500f9187807c8c3403e373a01f1b9d00f8a15007c509c03e19a401f0cd200f82c6807c163403dfc0c01efe0500f702d807b816c03da37401ed1b900f6543007b2a1803d866801ec33200f5ded807aef6c03d68ac01eb45600f5665807ab32c03d4ace01ea56700f4409807a204c03d011c01e808d00f3c970079e4b803ce37601e71ba00f2a0f8079507c03c995201e4ca700f22b7007915b803c7cc601e3e6200f1b950078dca403c512401e289200f10a18078850403c33c601e19e100f094380784a1403c08da01e046b00efe700077f37c03beb6801df5b400ef39a00779cd003bbfe401ddff200eec5c807762e403ba2a601dd15300ee13b807709d403b761401dbb0a00eda038076d01c03b599801dacca00ecf1f007678f803b2de801d96f400ec7c400763e1c03b104c01d882600ebcf10075e78803ae50e01d728700eb5a40075ad1c03ac89401d644a00eab048075582403a9d7e01d4ebf00ea3b900751dbc03a80bc01d405d00e9cc00074e5fc03a64bc01d325e00e91fb00748fd403a39ca01d1ce500e8ae78074573c03a1d2e01d0e9700e83c400741e10039f25201cf92900e75600073ab00039c70801ce38400e6e32007371900398e2401cc71200e55498072aa4c03938cc01c9c6600e4aae807255740391c9001c8e4800e43a880721d40038e3de01c71ef00e35730071ab98038c78201c63c000e2e6080717304038ab6001c55af00e23d900711ec803873e401c39f100e195b0070cad8038573401c2b9700e123c807091e00383aec01c1d7600e0b4480705a24038110801c088400e00a78070053c037f4fa01bfa7d00df60c806fb064037bc8a01bde4500deba5006f5d24037a0ea01bd07300de4bb806f25d8037858401bc2c100dddd3806eee98037695001bb4a800dd6c2806eb6100374d3e01ba69f00dcc5e806e62f4037234a01b91a400dc1d6806e0eb4036f97801b7cbc00dbae2006dd710036dda801b6ed400db40c806da064036c23801b611b00dad2b006d6954036a68801b534300da2cc806d16640367d0e01b3e8700d9be0806cdf00036619201b30c900d94e8806ca74003645ca01b22e500d8e07806c70380361cce01b0e6700d83ca806c1e54036019001b00c700d7d07006be834035e65a01af32c00d7635006bb1a4035cad601ae56b00d6f45806b7a2c035aef201ad77900d684b806b4254035934e01ac9a700d6164806b0b2403577ec01abbf600d5aa8806ad53c0355cde01aae6f00d53aa806a9d54035417801aa0ba00d4d04006a681c035190c01a8c8600d42ec006a1760034fdde01a7eef00d38880069c43c034d49a01a6a4d00d31ce80698e74034b9a401a5cd200d2b228069591403491be01a48de00d211d006908e003476b001a3b5800d16f00068b77c03433a201a19d100d0630806831840340b2201a059100cff6f0067fb78033f064019f83100cf8b68067c5b4033d58a019eac400cf1ff80678ffc033ba72019dd3800ceb4980675a3c033a012019d00700ce4b4006725a00338558019c2ac00cdde88066ef440335cc4019ae6200cd0840066842003334ee0199a7700cc9df00664ef80331a660198d3200cc3318066198c032ffb80197fdc00cbca78065e53c032d7da0196bed00cb29e006594f0032afb601957d900ca88d0065446803287f001943f800c9eb28064f59003260d6019306b00c91a180648d080321e5a0190f2d00c846000642300032049a019024d00c7de60063ef30031eaca018f56500c775e8063baf0031d03a018e81c00c70df806386fc031b676018db3b00c6a52006352900319c32018ce1800c63d000631e7803181d2018c0e900c59f58062cfac0315b24018ad9200c537980629bc803126e8018937400c466c806233640310cc0018866000c3fec8061ff64030f24c018792600c39570061cab8030d8840186c4200c2fb680617db0030a4e8018527400c22bf806115f80307e600183f3000c15cb8060ae5c0303d860181ec200c0c51006062840302496018124900c05dd00602ee80300aba018055c00bff72805ffb9402ff0fc017f87d00bf902805fc81002fd744017eba200bf2ad805f956c02fbe04017df0100be924005f492002f97fe017cbfe00be2b5005f15a802f7e2e017bf1600bdc6f005ee37402f650a017b28500bd60f005eb07402f4b48017a5a400bc935805e49a802f185e0178c2e00bbfc2005dfe1002ee5ce01772e700bb638805db1c402ecbd401765e900bafd3805d7e9802eb302017598000ba9af005d4d7402e9a440174d2200ba363005d1b1802e80c6017406300b9d0a005ce85002e67ce01733e700b96cc805cb66002e4e7a017273d00b909a005c84cc02e35e00171aee00b8a41805c520802e1c580170e2b00b83eb805c1f5802e02ca017016500b7d71005beb8802de948016f4a300b7738805bb9c402dd02c016e81600b70e4005b872002db6f0016db7800b6aa2005b550802d9dd4016cee900b5e29005af14402d6c6c016b63600b5814005ac0a002d5382016a9c100b51bf005a8df802d3a700169d3700b4b70005a5b8002d217001690b700b453b005a29d802cfbe20167df100b38c88059c64002cd6a60166b5300b2f7880597bc402cb15e01658af00b294a80594a5002c99400164ca000b23300059197802c808e016404600b1a0f8058d07c02c5c220162e1100b13f700589fb402c439c01621cd00b0dd600586eac02c1efe0160f7f00b04ac8058256402c06b0016035800afe9b0057f4d802be222015f11000af57b8057abdc02bc99e015e4cf00aef5a00577ad002bb140015d8a000ae93b805749dc02b990a015cc8500ae34280571a1402b8142015c0a100add4c0056ea6002b68c8015b46300ad7428056ba1402b513a015a89c00ad14300568a1802b38960159c4a00acb14805658a002b14220158a1100ac219005610c802afc080157e0400abc008055dffc02ae408015720400ab6078055b03802ab37201559b900aa9d000554e8002a83ba01541dc00a9df38054ef9802a6bf001535f600a97ec0054bf6002a54160152a0b00a9217005490b802a3c520151e2900a8c250054612402a24ee015127700a836880541b4402a017201500b900a7d660053eb2c029dd0e014ee8700a744e0053a270029c546014e2a200a6e5e005372f0029adbe014d6df00a688a0053444c0299646014cb2200a629c005314dc0297ed4014bf6a00a5cd68052e6b002967ba014b3dd00a54180052a0c0029444a014a22500a4e07005270300292c0c014960500a48020052400c029142c0148a1600a422c80521164028fcd60147e6a00a3c548051e2a4028da080146d0400a339880519cc4028c2aa014615500a2dc600516e30028ab9801455cc00a2515805128ac028889a014444d00a1f440050fa20028714601438a300a19658050cb2c02859fc0142cfe00a13a300509d1802842d4014216a00a0dc900506e480282be401415f200a080d00504064028090e0140487009fc8e004fe46c027e6e6013f373009f6cf804fb67c027cfce013e7e7009f11c004f88dc027b8bc013dc5c009e882004f4410027964a013cb25009dfe7004eff3802773c2013b9e1009da29004ed1480275d7a013aebd009d484804ea42402746bc013a35d009cec8804e76440272fa401397d2009c915804e48ac02718f00138c77009c369804e1b4c0270274013813a009baf3004dd798026e0a20137051009b551804daa8c026be6c0135f36009acb7004d65b8026a7c001353df009a70e804d387402685a801342d40099ea1004cf5080266f4001337a00099903004cc81802658940132c490099361004c9b0802641fe01320ff0098dad004c6d680262b3e013159f0098810004c408002615560130aab009826d804c1368025feb2012ff590097cc7004be638025e7be012f3df0097721804bb90c025d0c8012e8640097166004b8b30025ba6e012dd350096bcf804b5e7c025a400012d1fe0096628804b31440258254012c1290095dcd004aee680256c78012b63b009585b804ac2d80254b34012a59a0094ffb004a7fd802534b80129a5c0094a77804a53b40251f040128f8200944ee004a277002508e801284730093f638049fb18024f284012794200936ff8049b7fc024d0fa012687c009317f00498bf8024bb060125d820092c1380496098024a50c0125284009267f804933fc0248ea2012475100920d4804906a002478b40123c570091b688048db4002462fc012317c00916108048b08402437700121bb80090b34804859a0024217401210b9009059c00482ce00240b9601205cb009000f00480078023f532011fa99008f52b0047a958023c9f6011e4fb008efb800477dc0023b40c011da04008ea40004752000239e26011cf12008e4c9004726480237df6011befb008dcbc0046e5e00236864011b431008d75a8046bad40235290011a945008d1f380468f9c0233d2a0119e94008c9e100464efc0231d120118e89008c48c0046245c023079201183c9008bf290045f948022e72a0117395008b4638045a31c022c6f00116378008af240045791c022b216011590b008a9ea80454f540229cc00114e60008a48500452428022877a01143bd0089f1f8044f8f402271ac01138d600899ca0044ce500225c500112e2600894778044a3b4022474a01123a50088f33004479980223236011191b00889ed00444f680221d2c0110e9600884a18044250c022080201104010087f778043fbbc021f344010f9a10087a2f8043d178021de68010ef3400875050043a828021c934010e49a0086fa680437d34021b42a010da150086a52804352940219f18010cf8c00865280043293c0218a98010c54c0086011004300880217626010bb130085ae90042d7480216164010b0b200855b78042adbc0214caa010a655008508b8042845c021379e0109bce0084b5180425a8c02122e00109170008460d8042306c0210dfe01086fd00840f380420794020f9980107cca0083bd60041deb0020daf00106d7800834168041a0b4020bb8a0105dc50082c39004161c8020a6a60105352008271d804138ec02091e001048ef00821fb00410fd80207d6a0103eb50081cc90040e64802068d00103467008179c8040bce002054400102a20008128d004094680203fc60101fe30080d7000406b800202b7e01015bf00808438040421c02016c60100b62008032f0040197802002ac0100156007fe3b003ff1cc01fee9c00ff74e007f91d803fc8e801fda2a00fed15007f3f4003f9fa001fc58400fe2c2007eeda003f76c401fb18400fd8c1007e9e9803f4f4401f9dbe00fcedf007e4d1803f268c01f898000fc4c0007dfd7803efeb801f758600fbac3007dad8803ed6c401f615200fb0a7007d5cf003eae7801f4d8800fa6c2007d0e7003e873801f39a600f9cd3007cbe1003e5f0801f259a00f92cd007c6e6803e373401f11bc00f88de007c1d7003e0eb401efd0800f7e84007bcb5803de5a801ee92a00f7495007b7d9803dbecc01ed59000f6ac8007b2f1803d978c01ec1e200f60f1007ae09003d704801eae1800f570c007a910803d488401e9a1a00f4d0c007a416803d20b401e86a400f43510079f2e803cf97401e72c000f396000797d9003cbec801e557e00f2abf00792fb803c97dc01e41ae00f20d70078dfe003c6ff001e2df200f16f80078916003c48b001e1aa200f0d51007841f803c20fc01e06a200f03510077f2e803bf97401df2ce00ef9650077a54803bd2a401ddf7000eefb800772f8803b97c001dc21800ee10c0076e1c003b70e001daeb800ed75b0076935003b49a801d9b4c00ecda6007647a003b23d001d87fa00ec3fd0075f8c003afc6001d747200eba380075aaa803ad55401d60ca00eb06500755da003aaed001d4dea00ea6f5007510e003a887001d3ac200e9d610074c57003a62b801d278c00e93c6007477d803a3be401d148400e8a4100742ad003a156801d00dc00e806e0073dda8039eed001cee0200e770100739230039c91801cdaf000e6d78007345b0039a2d801cc7f200e63f90072fb380397d9c01cb51200e5a890072ae20039571001ca1fa00e50fd00726308039318401c8f7a00e47bc0071f2b0038f95801c732600e39930071a7e8038d3f401c608e00e304700715bd8038adec01c43be00e21df0070e9b803874dc01c310200e188100709f200384f9001c1e0000e0eff00705230038291801c0b1a00e058d007005d803802ec01bf84000dfc20006fbb68037ddb401be5a200df2d0006f7238037b91c01bd2e200de971006f259003792c801bc01a00de00d006edae00376d6c01badba00dd6dc006e917003748b401b9b1a00dcd8d006e4698037234c01b886600dc433006dfd80036fec001b760400dbb02006db400036d9fc01b63dc00db1ee006d69a8036b4d001b512e00da896006d1ea00368f5001b356800d9ab4006cb040036582001b19de00d8cef006c416803620b401b06ea00d8375006bf738035fb9001af4a000d7a50006bae28035d71401ae2aa00d7155006b6710035b38401ac74200d63a1006af9280357c9401ab50c00d5a86006aafc003557e001aa2b600d515a006a64d8035326c01a900e00d4807006a1c680350e3401a7e2a00d3f140069d380034e9c001a6c0200d35ff00698bb8034c5dc01a59c200d2ce100694300034a18001a47b800d23db0068fb400347da001a35d600d1aeb0068b37003459b801a241e00d120e00686c20034361001a122a00d091500682440034122001a004400d00210067dc38033ee1c019edfa00cf6fd00679460033ca30019dc5000cee2800674e68033a734019ca5000ce528006703c003381e0019b7c600cdbe20066bbc80335de0019a60600cd303006674080333a04019941a00cca0d00662cb8033165c019825400cc12a0065e578032f2bc019709e00cb84f00659e98032cf480195f4c00cafa6006558b8032ac5c0194d7000ca6b7006513c003289e00193c7a00c9e3d0064cdc003266d8019220600c9103006465080323284019104c00c882600641cf80320e78018fec000c7f5e0063d7f8031ebfc018ed6e00c76b700639248031c924018dbf400c6dfa00634c58031a62c018ca7000c65360063076003183b0018b97600c5cbb0062c1f003160f8018a7d200c53e900627c080313e0401895e000c4aef006235900311ac4018847000c42370061eda0030f6d001872e400c39720061a8b8030d458018619a00c30cd00614328030a194018486200c24300060ff780307fbc018372e00c1b970060bb500305da4018261600c130b006075880303ac401814d400c0a6a006030d8030186c018033a00c019c005fea3802ff514017e95c00bf4ae005f847002fc238017d85200bec29005f3e3802f9f1c017bebe00bdf5f005ed97002f6cb8017ade600bd6f3005e951002f4a880179c7e00bce3f005e50c802f28640178ba200bc5d1005e0d5002f06a80177b0400bbd82005dc99002ee4c801769e800bb4f4005d866002ec330017590e00bac87005d43e002ea1e8017487800ba43c005cff1002e7f88017375600b9bab005cbbd002e5de8017266600b9332005c76d802e3b64017159e00b8acf005c356802e1ab4017053000b8298005bf24002df920016f3fa00b79fd005bae2002dd710016e2f600b717b005b6a8802db544016d22400b6912005b26a802d9354016c11c00b608e005ae31802d7188016b08600b5843005aa15802d50ac016a01400b5009005a5f9002d2fc40168f5800b47ac005a1c1802d0e0c0167f0200b3f800059da9002ced480166e6c00b373500599a8002ccd400165e7800b2f3c0059594802caca40164df200b26f90059163002c8b180163dac00b1ed60058d5f802c6afc0162d6e00b16b70058960002c4b000161d5e00b0eaf005854a802c2a540160d3400b069a0058139802c09c8015fcaa00afe550057d11802be888015ebfa00af5fd00578f0802bc784015dbca00aede500574f3002ba798015cc1600ae60b0057106002b8830015bc0000ade000056d08802b6844015ac0000ad60000568eb002b47580159b7c00acdbe00564d9002b26c80158bae00ac5d700560e3002b07180157b7e00abdbf0055cd8802ae6c40156b4c00ab5a500554dc802aa6e40154b8400aa5c200550dc002a86dc0153b6000a9db00054ce5802a672c0152bba00a95dd00548ed802a476c0151bb000a8dd8005450c802a28640150c7600a863b0054117002a08b8014fc6e00a7e360053d2e0029e96c014ecba00a765d00539380029c9c0014dcc800a6e6400535340029a99c014cce200a6671005315b00298ad8014bd5200a5ea90052d5780296abc014ad7a00a56bd005296e00294b700149da800a4ed4005257b00292bd40148e5e00a472f00521a100290d080147eb600a3f5b0051db60028edb00146ed400a376900519cc8028ce600145f7200a2fb800515f30028af980144ff200a27f8005121280289094014408400a20410050e37002871b8014310c00a18840050a4400285220014212c00a109600506628028331401411ce00a08e7005027e802813f4014024400a0122004fea80027f540013f2de009f96f004fabf8027d5fc013e336009f19b004f6e48027b720013d3ea009e9f5004f32b00279954013c4c0009e260004ef4e00277a70013b558009daac004eb8580275c2c013a636009d31b004e7a900273d48013972c009cb96004e3e280271f1401387e4009c3f2004e01b002700d801378cc009bc66004dc538026e29c01369d8009b4ec004d8838026c41c0135a3e009ad1f004d4aa0026a54c0134afc009a57e004d0d6802686ac0133b8e0099dc6004cd17802668bc0132d0a0099684004c96000264b000131e1a0098f0c004c5a900262d480130f240098792004c1dc80260ee0012fffc0097ffc004be248025f124012f134009789a004b8a58025c528012db240096d91004b4ef0025a778012cc860096643004b139002589c8012bd960095eca004ad8c00256c60012aee80095773004a9da00254ed00129fe40094ff1004a62d00253168012919000948c8004a2888025144001282c600941630049edc8024f6e401274300093a180049b4c0024da5c01265f800932fc004979c8024bce001257300092b9700493fc00249fdc012485000924280049043002482180123a0e0091d070048c90002464800122aba009155c00488e58024472c0121c480090e24004854180242a0c0120dc600906e100481a600240d30011ff7c008ffbe0047e1d0023f0e4011f11c008f88d0047a780023d3c0011e26a008f13500476c20023b610011d3d0008e9e8004732e80239974011c5a6008e2d30046fa180237d0c011b746008dba30046c1200236090011a91a008d48c0046878802343c40119a40008cd2000464c98023264c0118bf4008c5fa004613a802309d00117df2008bef90045dbc0022eddc0116fdc008b7ee0045a228022d110011619a008b0cd00456aa0022b550011536e008a9b7004531e802298f40114578008a2bc0044f8f80227c7c01137580089bac0044c0e80226074011298a00894c5004489c002244dc0111b7a0088dbd0044527002229380110dc200886e100441bd00220de8011002600880130043e3f8021f1fc010f20800879040043ad68021d6b0010e47c008723e004376e0021bb70010d6d60086b6b00434098021a04c010c94400864a2004309f002184f8010bb700085db80042d1080216880010ada400856d100429ac00214d600109fb80084fdc004248d8021246c0108b20008458f0042115002108a80107d9c0083ecd0041db00020ed800106fc200837e10041a358020d1ac01061d600830eb00416c30020b61801054580082a2c004135f00209af80104678008233c0040fec80207f64010392c0081c960040c96802064b00102bcc00815e6004094d00204a680101ebc0080f5e00405f880202fc4010110c0080883004028e8020147401003d400801ea003ff46001ffa2c00ff6bc007fb5e003fbf1001fdf8800fe91e007f48e003f8a0801fc50400fdbfc007edfe003f553001faa9800fceb4007e75a003f20c801f906400fc15a007e0ad003ed14001f68a000fadd4007d6e9003e9c6001f4e3000fa03a007d01d003e671801f338c00f9344007c9a2003e329801f194c00f8636007c31a003dfeb001eff5000f7912007bc89003dcab801ee55800f6bba007b5dc003d957801ecabc00f5eb0007af57003d5fe801eaff400f515e007a8af003d2ba001e95d000f445e007a22e003cf8b001e7c5800f37e80079bf4003cc67801e633c00f2b200079590003c939801e49c800f1e280078f14003c5f0801e2f8400f116600788b3003c2c0001e160000f04a20078251003bf93801dfc9c00ef7e20077bf0003bc52001de28c00eeace0077567003b918801dc8c400eddfa0076efd003b5d9801daecc00ed136007689b003b2b9801d95cc00ec45a007622d003af7f001d7bf800eb7820075bc1003ac46801d622c00eaa860075543003a90f801d487800e9dc80074ee4003a5de801d2ef400e9114007488a003a2b2001d159000e7e1e0073f0f0039dee801cef7400e712a00738950039aba001cd5d000e64ba007325d0039794001cbca000e58160072c0a003946b801ca35c00e4b7c00725bd0039150801c8a8400e3efa0071f7d0038e27001c713800e326600719330038aff001c57f800e25d600712eb00387e9001c3f4400e198a0070cc500384c9801c264c00e0d4800706a400381c4801c0e2400e00ce00700670037e9e801bf4f000df46c006fa350037b9c801bdce400de82a006f414003787c001bc3dc00ddbc8006ede40037566001bab3000dcf4e006e7a70037247001b923800dc342006e1a10036f43801b7a1800db6ec006db760036c33801b619800daab0006d5570036923801b491c00d9e4c006cf260036617801b30bc00d91b4006c8da00362f9001b17c800d85fa006c2fd0036010801b008400d7a58006bd2c0035d02001ae81000d6e06006b7030035a0d801ad06c00d6234006b11a003570e001ab87000d5650006ab28003540d001aa06800d4a64006a5310035113001a889800d3e3a0069f1d0034e15001a70a800d324200699210034b08801a584400d26620069331003481d801a40e400d1a3c0068d1d0034529801a294c00d0e78006873b003421f801a10fc00d029c006814e0033f2f0019f97800cf6f40067b7a0033c468019e23400ceb6600675b300339798019cbcc00cdfc20066fe100336688019b34000cd4080066a04003339780199cbc00cc8a2006645100330a60019853000cbcf40065e7a0032dc580196e2c00cb15600658ab0032ae20019570c00ca5c200652e100328030019401400c9a160064d0b003251a001928d000c8e80006474000322330019119800c82f6006417a0031f4b0018fa5800c76f00063b780031c5a8018e2d000c6b5c00635ae003196c0018cb6000c5ff80062ffc00316928018b49400c54a60062a5300313bc00189de000c494a00624a500310ed0018876800c3e100061f070030e14801870a400c32c000619600030b258018592c00c26a20061351003084c0018426000c1b9c0060dce003057c00182bdc00c10220060811003029f801814fc00c04da006026d002ffc90017fe4400bf97a005fcbd002fcf88017e7c400bee1e005f70f002fa1f8017d0f800be2ae005f156002f7418017ba0c00bd7ae005ebd7002f4858017a42400bcc84005e640002f0528017829400bbbe0005ddf0002ed8c00176c5c00bb080005d83f002eac80017563c00ba54e005d2a7002e7f900173fc400b99f6005ccfb002e5258017292800b8f04005c782002e26a0017135000b8402005c201002dfa30016fd1800b790e005bc87002dcde8016e6f000b6de6005b6f3002da108016d08400b62d6005b169002d7590016bac800b57ca005abe5002d4850016a42800b4c9e005a64f002d1c580168e2c00b41a6005a0d2002cf0a0016785000b36d80059b6c002cc5e001662f000b2bea00595f5002c99a00164cd000b21300059098002c6ec0016376000b16280058b13002c4328016219000b0b3c005859e002c16b80160b5c00b00220058011002bea60015f53000af5740057aba002bc0e8015e07400aeaee0057576002b9598015cacc00ae018005700c002b6b48015b5a000ad5660056ab3002b4058015a02c00aca7e005653f002b14280158a1400abfd60055feb002aeaa8015755400ab54e0055aa7002ac078015603c00aaa600055530002a94700154a3800a9fce0054fe7002a69d801534e800a95520054aa9002a419801520cc00a8b240054592002a17d00150be800a80dc005406e0029ef30014f79800a76bc0053b5e0029c518014e28c00a6c1e005360f00299b88014cdc400a616a00530b500296f48014b7a400a56ac0052b56002945b8014a2dc00a4c3a005261c00291c900148e4400a41c200520e10028f1b801478dc00a36f80051b7c0028c678014633c00a2c0c005160500289c280144e1400a21ea00510f400287298014394800a17c60050be30028499801424cc00a0cfc005067d00282000014100000a02d000501680027f630013fb18009f820004fc100027cbf8013e5fc009edf8004f6fc0027a398013d1cc009e3da004f1ed00277be8013bdf4009d9ee004ecf700275368013a9b4009cfe0004e7f000272b100139580009c5ae004e2d7002702c00138158009bbc0004dde00026db500136da8009b198004d8cc0026b2c80135964009a798004d3cc00268b5001345a80099da0004ced0002663a001331d000993f2004c9f900263be80131df400989f6004c4fb0026134801309a40098004004c0010025ec78012f638009761e004bb0d0025c548012e2a00096c22004b61100259df0012cef80096252004b128002574d8012ba6c00957e8004abf400254ad0012a5680094de2004a6ef00251018012880c0093f260049f920024e8b8012745c009352a0049a950024c00801260040092af8004957c002499300124c98009216000490af00247230012391800917700048bb800244a5001225280090d8200486c100242328012119400903ec00481f50023fc28011fe10008fa1a0047d0c0023d470011ea34008f06600478320023ad58011d6ac008e650004732800238630011c314008dcd40046e6a00235fd8011afec008d300004697f002338600119c30008c95a00464ad002312e80118974008bffe0045fff0022ec480117624008b61a0045b0d0022c58801162c4008aca4004565200229f880114fc4008a3140045189002279a80113cd4008999c0044cce0022537801129bc008901a004480d00222d18011168c008867e004433f002207f001103f80087d0e0043e870021e1c0010f0e000873c800439e40021bcf8010de7c0086a7c004353e002196a0010cb4800860f0004307800217120010b89000857e00042bf000214c48010a6240084e800042740002126d00109364008454c00422a6002102c801081640083c3a0041e1d0020dd480106ea4008325000419270020b6d80105b68008293000414980020922001049100081fe00040ff000206d6801036b4008169c0040b4c0020488801024400080d9c00406ce0020250801012800080476004023b001fff3800fff9c007fb70003fdb8001fdbd000fede0007f27a003f93d001fb71000fdb88007e934003f49a001f920800fc904007dfda003efed001f6cc800fb664007d6b6003eb5b001f48f800fa47c007cdaa003e6d5001f255000f92a8007c51a003e28d001f023800f811c007bc04003de01001ede5800f6f2c007b338003d99b001ebad000f5d64007aa56003d52b001e971000f4b88007a144003d0a0001e72e800f3974007980e003cc06001e4eb800f275c0078efc003c77e001e2a4000f15180078612003c309001e075800f03a80077d50003bea8001de2f800ef17c007745c003ba2e001dc02800ee0140076ba2003b5d1001d9cb000ece5800762a6003b153001d787800ebc3800759b4003acd9001d561000eab080075156003a8ab001d353800e9a9c00748dc003a46e001d117000e88b80073ff60039ffb001cee6000e773000737440039ba2001ccc6800e66340072ede003976f001caa1800e550c00726240039312001c875000e43a80071daa0038ed5001c65c800e32e400715120038a89001c42e000e216c0070c3e003861f001c1ff800e0ffc007037c00381be001bfd2800dfe94006fb260037d93001bdb6000dedb0006f2c20037961001bb9d000ddce8006e9fc00374fd001b96e800dcb74006e1a400370d2001b756000dbab0006d9360036c9b001b545800daa2c006d0d6003686b001b334000d99a0006c89c003644e001b119000d88c8006c02a0036015001af0d800d786c006b8140035c0a001acfe800d67f0006afc400357e1001aae7000d5738006a7a200353d0001a8d5800d46ac0069f360034f9b001a6c3000d361800696f80034b7b001a4b7000d25b80068eec0034776001a2ab000d155800686a40034352001a0b2000d05900067e840033f420019e97000cf4b800676740033b3a0019c9f000ce4f80066e4600337220019a92000cd48c0066658003332b001988d000cc4680065e280032f14001967c000cb3e000655ba0032add001945e000ca2ec0064d8400326c10019256000c92b000645280032294001904b000c82580063d3c0031e9e0018e4a000c724c006352a0031a940018c47800c623c0062d34003169a0018a54000c529c006255600312aa0018854800c42a00061d800030ec00018658000c32c000615620030ab00018452000c22900060d7400306ba0018262800c131400605c400302e10018069800c034c005fdc0002fee00017e81000bf408005f642002fb210017c98800be4c0005ee92002f7490017aa6000bd530005e6ae002f35700178a9800bc54c005deec002ef7600176c8000bb640005d75a002ebad00174e9800ba74c005cf90002e7c800172f2000b9790005c7ce002e3e700170f6000b87b0005bfd8002dfeb0016ef8800b77c0005b7da002dbed0016d07800b683c005b08e002d8470016b1f000b58f4005a8a8002d4540016942000b4a10005a150002d0a8001675f800b3afc00599ce002cce7001657d800b2bec0059204002c9020016387800b1c380058a50002c52800161ad000b0d680058304002c1820015fcc800afe640057b72002bdb90015dee800aef700057410002ba080015c1a000ae0d00056cba002b65d0015a46800ad2340056578002b2bb0015877000ac3b80055e2a002af1400156a1000ab50400556ca002ab6500154d1000aa6840054f86002a7c300152f1000a978800547da002a3ed0015119000a88c800540b2002a0580014f3e000a79f0005397a0029cbd0014d70000a6b8000531ea00298f50014b8b800a5c5c0052ab2002955800149d0000a4e80005236e00291b700147fe000a3ff00051c540028e2a0014628800a314400515040028a810014464800a23240050e120028708001429f000a14f800506ce002836600140cb800a065c004ff980027fcc0013f008009f804004f8720027c380013d358009e9ac004f16600278b30013b740009dba0004ea78002753c00139ba8009cdd0004e35c00271ae00137e30009bf18004dc200026e10001361c8009b0e4004d51e0026a8f00134678009a33c004cdfa00266fd00132a800099540004c702002638100130dd000986e8004bfe60025ff30012f1100097888004b9260025c930012d7080096b84004b22000259100012ba900095d44004ab7600255bb00129ff80094ffc004a48000252400012848800942440049de80024ef400126a98009354c004972c0024b9600124f0000927800049034002481a001232a00091950004892c0024495001216a00090b50004826e00241370011fc58008fe2c0047b9c0023dcd0011e0e8008f07400474f40023a7a0011c660008e3300046e2600237130011ab38008d598004677e00233be001190e0008c87000460d8002306c00117568008bab40045a300022d1800115be8008adf400453ac00229d600114190008a0c80044d08002268400112828008941400446c2002236100110d5000886a8004402a00220150010f35800879ac00439340021c990010d7d80086bec00432a200219500010bd880085ec00042c1c002160e0010a448008522400425b200212d9001089d000844e80041f140020f8a00106f4000837a0004189e0020c4f001056000082b000041256002092b00103c680081e2c0040c2800206130010237000811b800405d600202eb00100ac80080564003ff68001ffb2000ff0c8007f860003f906001fc83000fd808007ec04003f2ee001f975000fbf00007df80003ec94001f64a000fa678007d33c003e69e001f34f000f8d78007c6bc003e060001f030000f74a0007ba50003da20001ed10000f5c90007ae48003d41c001ea0e000f43d0007a1e8003cdec001e6f6000f2b6800795b0003c7e0001e3f0000f12c00078960003c15e001e0ad000ef9400077ca0003bb7e001ddbf000ee16800770b4003b546001daa3000ec8900076448003aee8001d773000eaf5000757a8003a8e2001d471000e96280074b10003a280001d140000e7e880073f440039cb0001ce58000e661000733040039676001cb3b000e4e3000727180039072001c839000e36880071b440038aa8001c553000e1f780070fb800384d4001c26a000e077000703b80037ece001bf67000deeb8006f75800378b0001bc58000dd748006eba40037302001b981000dc0d0006e0680036d60001b6b0000da928006d4940036730001b398000d91b8006c8d80036196001b0cb000d7a00006bd000035ba8001add4000d6320006b1900035610001ab07000d4d20006a6900035040001a820000d35880069ac40034a68001a534000d1d480068ea00034496001a24b000d06c800683640033ee00019f70000cf0b00067854003394e0019ca7000cd9180066c8c003338800199c4000cc27000661380032dc400196e2000cab30006559800328080019404000c94980064a4800322740019139000c7ed80063f680031cf20018e77000c68d0006346800317700018bb8000c5290006294800311cc00188e6000c3c080061e040030c5c001862e000c25f000612f800306ca0018365000c0fd800607ec003015800180ab000bfa80005fd40002fbd20017de9000be478005f238002f6980017b4c000bcfe8005e7f4002f16200178b1000bba48005dd24002ebc200175e1000ba4b8005d25c002e6880017343000b8fa8005c7d0002e14000170a0000b7aa8005bd54002dc000016dff000b6548005b29c002d6b00016b57000b5058005a828002d17800168bc000b3b980059dcc002cc58001662b000b27a000593d0002c75200163a9000b12c00058960002c2240016112000afdc80057ee4002bcee0015e77000ae99000574c8002b7ee0015bf7000ad5700056ab8002b2ba001595d000ac078005603c002ad9200156c9000aacb8005565c002a8840015441000a97c00054bdc002a36000151b0000a834800541a40029e3c0014f1e000a6e20005371000298fe0014c7f000a59e80052cf400294000014a00000a460800522fc0028f0a0014785000a3228005191400289dc00144ed000a1d100050e8400284c60014263000a097800504bc0027fe80013ff40009f5e0004faec0027b080013d840009e218004f10800276140013b0a0009ce58004e72c002712a00138950009ba70004dd380026c18001360b0009a6e0004d370002675800133ac00099398004c9cc002627e001313f000980a0004c0500025dcc0012ee600096e18004b70c002590a0012c8500095b10004ad8400254640012a32000946f0004a3780024f8600127c1000934200049a100024ad8001256b00092218004910c002463a001231d00090f080048784002418600120c20008fcf00047e780023cd20011e680008e9c000474e0002383c0011c1e0008d7a00046bd000233b600119db0008c5d800462ec0022f2000117900008b36000459ac0022a8400115420008a1300045098002261c001130e000890080044804002219e00110cf00087d480043ea40021d2a0010e9500086c60004363000218de0010c6f00085a300042d1800214380010a1c0008480000424000020fd800107eb000835f80041afc0020b4000105a0000823c000411dc00206c6001036300081258004092c002027a001013d000801300040098001fe0c000ff060007eee8003f774001f9c0000fce00007dda8003eed4001f52e000fa960007cbe0003e5f0001f0a4000f8520007b9d8003dcec001ec64000f6320007a920003d490001e820000f41000079858003cc2c001e3fe000f1ff00078768003c3b4001dfcc000efe6000776c8003bb64001dba2000edcf000765e0003b2f0001d75a000ebad00075570003aab8001d338000e99c00074438003a21c001cf06000e783000734900039a48001cb14000e58a00072438003921c001c700000e380000713380038998001c2d8000e16c000702d8003816c001bec0000df600006f2d8003796c001baba000dd5d0006e1f800370fc001b684000db420006d1f000368f4001b278000d93c0006c1c000360dc001ae62000d7310006b1a800358d4001aa54000d52a0006a1b000350d4001a684000d341000692400034920001a292000d148000682f800341780019ea0000cf500006729800339480019aa6000cd52000662f0003317800196bc000cb5e0006535000329a800192d2000c9690006436800321b40018ef4000c77a0006338000319c00018b04000c5820006237800311bc001870c000c386000615000030a80001837c000c1be0006062000303100017f98000bfcc0005f700002fb800017be2000bdf10005e7d8002f3ec0017822000bc110005d900002ec7c0017466000ba330005cac0002e56000170f6000b87b0005bc60002de300016d2a000b6950005ad60002d6b00016988000b4c400059ee0002cf6c00165ec000b2f500059090002c848001626c000b13600058270002c1380015eb4000af5a00057388002b9c40015b14000ad8900056590002b2c800157a2000abd100055750002aba800153f6000a9fb00054878002a43c0015066000a83300053a800029d400014cea000a67500052c0000296000014934000a49a00051dd00028ee800145da000a2ed000510600028830001425e000a12e000502a000281500013efe0009f7f0004f5480027aa40013b900009dc80004e75800273a800138100009c080004d9700026cb400134ce0009a670004ccc80026664001318c00098c50004bfc00025fe00012e4c00097260004b2e000259700012af4000957a0004a508002528400127b400093da000497680024bb40012456000922b00048a8800245440012108000908400047da80023ed40011dbc0008ede0004704000238200011a560008d2b00046318002318c00117480008ba3000456a80022b5400114220008a1000044a98002254c0011116000888b00043e200021f0c0010e120008708000431d000218e80010ae80008574000425a800212d000107dc00083ee000419680020cb000104ce000826600040d20002069000101b600080db000400d00020068000fea60007f520003f360001f9b0000fb700007db80003e830001f414000f8820007c410003dba8001edd4000f5760007abb0003d080001e83c000f2ae00079570003c4b8001e25c000efb000077d80003b928001dc94000ecfc000767e0003adb8001d6dc000e9f000074f80003a258001d128000e7240007391000396b0001cb58000e44e000722700038b10001c588000e14e00070a700037f68001bfb4000de820006f4100037408001ba00000db9a0006dcd00036910001b488000d8f40006c7a00035e58001af2c000d6240006b1200035348001a9a4000d36600069b300034818001a40c000d0c8000686100033d280019e94000ce000006700000332200019910000cb2200065900003275800193ac000c878000643c00031cb80018e5c000c5dc00062ee000311c800188e4000c320000618f0003078000183bc000c096000604b0002fd200017e90000bdfc0005efe0002f2880017940000bb520005da90002e8300017418000b8cc0005c660002ddf00016ef8000b6320005b190002d3e800169f4000b3ac00059d60002c98800164c4000b10200058810002be880015f44000ae7e000573d0002b4c80015a64000ac0c00056060002abc000155e0000a9c200054e10002a2600015130000a78e00053c7000299700014cb8000a516000528b00028f8000147bc000a2c20005161000285c000142e0000a048000502400027cb80013e5c0009e0e0004f070002738800139c40009bb60004ddb00026a08001350400099700004cb8000260f0001307800096fc0004b7d000257280012b94000949c0004a4e00024de800126f4000926c0004936000245f800122fc0009064000483000023d000011e800008e1a000470d000233b000119d80008bd600045ea00022b4000115a000089ae00044d7000222680011134000879e00043ce00021aa00010d5000085a000042d0000211f800108fc000837c00041be000209c000104e0000815400040aa0002010000100800007f280003f940001f848000fc240007cfe0003e7f0001eff0000f7f80007af20003d780001e790000f3c400078d60003c6b0001df10000ef8800076bc0003b5e0001d700000eb8000074c60003a620001cf58000e7ac00072e200039710001c788000e3c400070ee00038770001c028000e0140006f0600037830001b808000dc040006d0c00036860001b080000d8400006b16000358b0001a890000d444000692e00034970001a0f8000d07c000674a00033a500019a10000cd0800065a400032d200019268000c93400063c000031e000018ae0000c57000061e600030f300018410000c2080006024000301200017c98000be4c0005e4c0002f26000175e0000baf00005c8c0002e4600016ea8000b7500005aaa0002d5500016738000b39800058cc0002c6400016080000b040000572e0002b9700015950000aca800055620002ab100015220000a91000053be00029df00014bc0000a5e0000522a000291500014568000a2b40005084000284000013ed00009f680004ef6000277b000138500009c280004d4a00026a4000131a800098d00004b9400025c900012ae000095700004a060002503000124b8000925c0004860000243000011ea00008f4c00046ec0002375000118a00008c4c000456800022b300011288000894400043f200021f900010cc8000866400042720002139000106d8000836c000410400020820001010000080800003f8e0001fc70000fb200007d900003e160001f0b0000f5480007aa40003ca40001e520000efb000077d80003b380001d9c0000ea00000750000039d60001ceb0000e490000724800038800001c400000df600006fb000037200001b900000d9a00006cd000035b40001ada0000d3f000069f400034520001a290000ceb00006758000330800019840000c96800064b400031b000018d70000c43000062140003064000182f0000bf500005fa40002f3c000179e0000ba880005d440002e0800017040000b5b00005ad80002ce200016700000b10800058840002bb600015da0000ac2000056100002a8600015430000a76800053b4000294c00014a60000a3100005188000283c000141e00009e800004f4000027020001381000099e00004cec00026020001300000095e80004af400024e600012730000915800048ac00023c400011e200008d18000468c00022cc000116600008918000448c00021c800010e4000084e8000427400020b4000105a000080c800040600001fb60000fdb00007ce80003e700001ec00000f60000078980003c4c0001d980000ecc000074580003a2c0001c9a0000e4d00007098000384c0001b9e0000dcf00006ca000036500001a9e0000d4f000068b8000345c00019ac0000cd600006510000328800018da0000c6d000061a800030d400017f60000bfa00005e280002f1400017240000b9200005ac80002d64000163e0000b1f000057500002ba8000156a0000ab5000054180002a0c000149a0000a4c000050c8000286400013d400009e900004db000026d8000130a000098500004a98000254c000124a00009250000479000023c8000118e00008c7000044a0000225000010d20000869000042080002100000102e000081700003f600001fb00000f7a00007bd00003ce80001e740000edc000076e00003a680001d340000e400000720000037a00001bd00000d8600006c2000034d00001a680000cde000066f0000325000019280000c3c000061e0000300000018000000bb600005db00002db800016dc0000b30000059800002b6800015b40000a8c00005460000292000014900000a0a000050400002718000138c000098e00004c7000024d0000126800008fc000047e000022f8000117c0000876000043b000020f000010740000802000040100001f280000f94000079000003c700001d400000ea00000712000038900001ba00000dd000006b20000358000019d00000ce80000638000031c000018000000bfc00005d000002e8000016880000b44000057400002ba000014f80000a7c000050c000028500001340000099c0000498000024c0000119800008cc000043c000021e00001068000083400003e400001f100000ef00000778000039a00001cd00000dd800006ec000034400001a200000c68000063400002ec000017500000b20000059000002a6000015300000a100000508000026400001320000091000004880000222000011000000810000040800001de00000ef00000720000038c00001aa00000d4000006300000314000017400000b80000055000002a8000014000000a000000498000024c00001080000084000003d800001ec00000e0000007000000310000018800000ae0000057000002700000138000008c0000046000001e800000f4000006a00000350000015000000a800000460000023000000e80000074000002c00000160000008000000400000010000000800000018000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+130)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8351203dcc1440f62c0e03d49c300f4219503cc72c00f2183703c44bcc0f00e7c03bc287c0ee04d103b400b80ebfb4f03abdcdc0e9f27a03a3b7400e7e908039b91100e5dfd203936ec80e3d791038b4c940e1cece038328980dfc5ea037b06500ddbd5e0372e3a00dbb37c036abee80d9abd403629e9c0d7a279035a77640d59a3c035259340d39174034a34300d188f0034212f40cf80680339ef380cd782b0331ce800cb6fa20329b0540c96826032192800c75fdf03196f540c557d803114b140c34eb5030928d80c14604030108ac0bf3e1d02f8ea140bd36fd02f0cc6c0bb2e8a02e8aa780b926fb02e08b980b71f2e02d86f380b5183002d04f4c0b3106402c8345c0b109c102c017800af026202b7fabc0acfb8e02afdf800aaf49302a7c4b80a8eddf029fad000a6e79f029792540a4e190028f7b140a2dbf30287619c0a0d474027f434809ece430277295009cc768026f0fac09ac1500266fb48098bbb1025ee324096b5b00256cd18094b02f024eb664092a9bd02469c98090a4ac023e892c08ea0040236756408c9a61022e5c6408a948b022647e80888f76021e32680868af1021623480848656020e115c08281970205fdfc0807d3801fdeb1007e78f601f5db7007c74a701edcc7807a70c101e5bbcc0786cfc01ddae4807669e501d59e74074657001cd9028072622301c581340705e9901bd748c06e5bfc01b569f806c58a501ad5ed406a561101a553900685444019d4a5c0665225019541f80644f95018d3ad80624d55018531b80604b4e017d28b405e4938017520d805c4796016d1ba805a45da0165170c0584535015d1464056456d015511b00544400014d0f580524433014511500504444013d11e404e44120135133404c4551012d15cc04a457a012517d804845f2011d187404647660115240404449d6010d2a980424ac4010531600404d6300fd3b7403e503e00f5454c03c53b400ed546803a55fc00e563340385aa500dd73c80365f5000d58844034648d00cd9af0032692b00c5af140306e0b00bdc16802e732400b5d99002c798600adf3e002a809200a6126402887c4009e2ee80269062009654400249a05008e7954022a4290086a838020afc2007ed45c01ebb8c0077050401cc777006f376c01ad49300676f54018e378005fac44016f3320057ecf0015048f005035f80131747004882bc0112a3e0040d3b000f40ea003933fc00d5a3d00319f6000b75b5002a12f800994360022922c007b792001b29dc005deeb0013c1b4003ffbd000c2f9800213e8000453140000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1.table31]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
