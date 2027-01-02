import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 151.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+151)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21151) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21151) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21151=21000+162*(a+i)+151 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf2b003df95781d320320e9901806ad3af03569d70168f7540b47baa059966002ccb30015b3eca0ad9f6503f6a8a81fb54500f323ca07991e3037e7bd81bf3dec0dc145c06e0a2e036d03381b681980d4489e06a244b032a125019509200c983ee064c1f603259d20192ce840c154e4060aa7102f8463017c23180bc733e05e399e02d6e09016b70440b332fe059997f02cab4b81655a580b1be60058df2f02b80ac015c05600ad7ee2056bf7102b590c815ac8540ab3cbc0559e5d02a6056815302b00a8ff000547f80029e53d014f29e80a62af8053157b028de2a8146f1540a067ac05033d4027e752013f3a8c09ea19e04f50cf0275ddf813aeef009d454204ea29f0274b21013a590809d12aa04e8955026a31a813518d009a73ae04d39d702696e80134b738098d0fc04c687e0260f8e01307c700977a3e04bbd1e025b9d6012dceac096246604b12330257cb1012be584095aa1404ad50a0255231812a918809517bc04a8bde0253fd70129feb8094e6ac04a7354024eb7901275bc8091fd10048fe870243d598121eacc09036700481b3602401a601200d2c08fbf70047dfb70235c37011ae1b008d2ad404695690233ef18119f78808ccc9a046664d0232d300119698008c860c0464306022e10d0117086008b3db40459ed902249b781124db8087426e043a1370218642810c320c085eada042f56c02152cf010a9674084d9cc0426ce60212b34010959a00843a180421d0a02108d7810846bc083f66c041fb35020ec858107642c083411a041a08d020b4418105a20c082767c0413b3e020705e010382f008194ac040ca560203e160101f0b0080b5460405aa20200bcd81005e6407f7cde03fbe6e01fb2fc00fd97e007e5ccc03f2e6601f80ef00fc077807dd77403eebba01f654500fb2a2407d3cd603e9e6b01f2e0e00f9707007c08c003e046001ee17100f70b8007b5ac003dad6001ecbb780f65dbc07a551603d2a8b01e7a1a80f3d0d4079a74803cd3a401e5f0900f2f844078fa3803c7d1b01e28fa80f147d0078788003c3c4001e18ba80f0c5cc077f77403bfbba01dedec00ef6f5c077a24c03bd12401dc8a500ee45240770d5403b86aa01da8ce00ed46700764da403b26d101d838180ec1c0c075f8da03afc6d01d639b00eb1cd8074cf6803a67b201d2e8300e9741007411ca03a08e501cff3200e7f990073d2a2039e94e01cea4e80e752740735508039aa8301cc54000e62a00072ea46039752201ca5d900e52ec40728256039412b01c5c9580e2e4a80715dd4038aeea01c2dd680e16eac070a27e038513e01c1e6680e0f33006fe86e037f43701bf50b00dfa85806f0690037834601ba2c300dd161406e6200037310001b936c80dc9b6406e251c037128c01b74ca80dba65006d06f8036837c01b3cc780d9e63806cca7c036653e01b2d9d00d96ce806c512a036289401aeba280d75d1406b9a2a035cd1301ae17780d70bbc06b71cc035b8e601ab40c00d5a05c06abc3e0355e1f01a870280d43814069f466034fa3301a692880d349440697d04034be8201a463480d2319c068b4b00345a5701a285200d142900683e360341f1b01a0a9900d054c4068034403401a2019f1f700cf8fb4067b3ee033d9f6019d92280cec9100673cfc0339e7e019ca4480ce5224067013a033809d019b68680cdb434066c6200336310019ac7c00cd63e0066631a033318c01993cf80cc9e7c06600b6033005a01967c100cb3e040653cbe0329e5d0194a3200ca518c064eec4032776201931e900c98f48064a0ca0325065019100b00c8805406419280320c93019018080c80bfc063f282031f941018e95100c74a840636a64031b532018d5b800c6adc0062e2f00317178018a55800c52abc062493e031249e01888c500c44628061e9e4030f4f1018673c00c339dc060de440306f220182def00c16f780606c36030361b018164f00c0b2780604618030230c0180ccd00c066640602016030100b017f9cd00bfce6805faf3202fd798017e24d80bf126c05f63c002fb1e0017cf5980be7acc05f180202f8c00017bcc700bde63805ecd9402f66c9017a53780bd29b805e81f402f40f9017924880bc923c05dd8ce02eec6701750ac80ba856405d1d7402e8eba01742b880ba15c005cc00402e600201718a980b8c54c05c3df202e1ef9017063980b831cc05be1b802df0dc016f3f080b79f8005baa4a02dd525016e14e00b70a7005b4e0e02da707016c5ba80b62dd405af21a02d790d016b35c00b59adc05a71a202d38d101697eb80b4bf5805a4d3602d269b0168eaa00b4754c05a03b602d01db01660d280b3068c0595ec002caf600163c9800b1e4c0058e07402c70390162f0d00b17860058740802c3a04016188100b0c4080583dc802c1ee30160aef80b0577c0579c1002bce08015e27f80af13fc05753e402ba9f2015cc0400ae601c0571d9c02b8ecd015be6c00adf360056d5e002b6af0015b0e980ad874c0569ff602b4ffb015a3a180ad1d0c056235402b11aa015844200ac2210055ff0202aff800157b5580abdaac055a64602ad3220155c4600aae2300554d5602aa6ab0154ec200aa760c055297602a94bb015416e00aa0b70054f47a02a7a3d01538df00a9c6f8054d1c802a68e30152ba800a95d400549d1802a4e8c01522dc80a916e4054799802a3ccc0151a0980a8d04c054451e02a228f0150d0300a86818053ff08029ff83014ee1180a77088053a6c2029d361014dc7b80a6e3dc0532bb402995da014c69300a63498052f71c0297b8d014b96880a5cb44052d4500296a28014ac6e80a563740529fda0294fed014a3ab80a51d5c0526b5c02935ad014921380a4909c05225f402912fa014850880a42840051cee4028e7700146f6900a37b48051ac16028d60b014625880a312c405177ec028bbf601459ae00a2cd70051554c028aaa601450eb80a287540512078028903c01443f480a21fa4050fe3c0287f1e0143b3d00a1d9e8050ca3002865170142e4580a1722c05097380284b9b0141d4300a0ea1405052da028296d014106c00a0835c05030520281829014036d00a01b6804ffcd0027fe68013e560009f2af404f739c027b9ce013d8af009ec57004f51d8027a8ec013cc04809e602404f1f520278fa9013c397809e1cbc04efd760277ebb013bb05809dd82c04e96780274b3c013a155809d0aac04e749a0273a4b01398e0809cc70004e52840272942013904f009c827804e3024027181201387c1809c3e0c04dfd5a026fead0136627009b313404d87ac026c3d60135db2809aed9404d43ec026a1f50134cea009a675004d120402689010134059809a02cc04cdfec0266ff601333d280999e9404cbea60265f530131abc0098d5e004c5a880262d4401312698098934404c39160261c8b0130a35809851ac04c07160260387012f97f0097cbf404bd5ea025eaf5012f14d00978a6804ba3ee025d1f5012e4d8009726c004b50e8025a873012d016809680b004b2ff002597f8012c7e180963f0804b0edc025876e012bf870095fc3804aed8202576c0012b317809598bc04abc340255e1a012aaf10095578404a8ae802545740129e820094f40c04a699002534c801296348094b1a404a491e025248e0128a0c80945064049f6d6024fb6901275700093ab78049c586024e2c3012651f009328f80498414024c20a0125d030092e81804953ec024a9f60124cc70092663804912640248930012407a009203cc048f17602478ba012303f809181f80488fd802447ec0121fe70090ff380485f8a0242fc501213c800909e400481e9a0240f4d011ff96808ffcb0047ddc4023eee2011eb30808f597c0479c9a023ce4c011e332008f198c0477c86023be43011db24008ed9200475cda023ae6d011d31b808e98dc0472bac02395d6011c6d9808e36cc0470b8202385c1011beca008df650046eb2c0237596011b6c0808db6000469b720234db8011a2d7008d16b80467b540233daa0118aea808c574c0461bd60230dea0118305008c1828045fc6e022fe37011772b008bb958045cc58022e62c0116efb008b77d4045ac66022d6320116330808b19840456cc2022b661011534c808a9a640452dae02296d701137ae0089bd6c044cf0a02267840112be500895f24044803202240190111c2e0088e170044610a022308401114558088a2a804441e002220ef011049d808824ec04402e00220170010fcc88087e644043e38c021f1c4010f4f60087a7b0043c3f2021e1f9010ed17008768b4043a4f8021d27b010e55400872a98043764c021bb26010d99c0086ccdc043571c021ab8e010d20300869014043383a0219c1c010c64600863230042db200216d90010a7278085393c0428d4402146a00109b9d0084dce80425eea0212f7501093e200849f10042401c021200e0108c238084611c042211c021108e010847b008423d804201f802100fc0107cbf0083e5f8041e34c020f1a501075078083a838041c4ea020e2750106d7700836bb804187bc020c3de0105e1a0082f0d004168cc020b466010565c8082b2e40413b560209da90103f9c8081fce4040ef3e020779e01037ec8081bf64040d094020684a0102c6b80816358040a26c020513501024df008126f8040844e02042270101d4d0080ea680406608020330201015af8080ad7c04029aa02014d2010069f008034f80400b7a02005bd00fff0a007ff85003fecc801ff66400ff782807fbc1403fbff401fdffa00fe86e807f437403f745201fba2900fd966007ecb2c03f476601fa3b300fce3b807e71d803f298e01f94c700fc6c2007e361003f0bf001f85f700fbf3b807df9dc03eee1401f770900fb7c6007dbe3003ed07401f683700f99e4007ccf1c03e58b001f2c5800f9279807c93cc03e3b0401f1d8100f8afc007c57d403e1cc401f0e6000f8393007c1c9803dffc401effe200f7132007b899003da7c401ed3e100f661e807b30f003d89c001ec4df00f5eae807af57403d6c0a01eb60400f5757007abab803d4eaa01ea75400f450a007a285003d055401e82a900f3dab8079ed5803ce80201e740100f2b38807959c403c9de801e4ef200f23e200791f1003c80cc01e406600f1c8c0078e46003c553a01e2a9d00f11ab00788d5003c382601e1c1300f0a6a8078534c03c0d0c01e068500eff970077fcb803bef7001df7b800ef4590077a2c403bc35201de1a800eed250077692803ba5fe01dd2fe00ee2518077128803b7abe01dbd5f00edb058076d82803b5e2401daf1100ed0820076841003b33b201d99d900ec936807649b003b15fa01d8afd00ebe6e0075f36c03aeb2a01d759500eb72f0075b97403ace8601d674100eac8b0075645803aa3fe01d51ff00ea56600752b2c03a86c001d436000e9e1b0074f0d803a6a1201d350900e937000749b7c03a3f9001d1fc700e8c480074623c03a22be01d115f00e850c80742858039f7f201cfbf800e76df0073b6f8039cd3001ce69800e6fbd00737de803993ca01cc9e400e56c30072b6180393ecc01c9f6600e4c1d007260e8039227801c913a00e452280722914038ea9401c754a00e37158071b8a8038ce6601c673200e2fee80717f74038b1c201c58e100e256a00712b50038798201c3cc000e1af00070d7800385dc801c2ee400e13e780709f3803841cc01c20e600e0ce78070673c038176801c0bb400e023080701184037fade01bfd6f00df7a7006fbd38037c26e01be13600ded22006f690c037a66801bd33400de628006f31400378ad801bc56b00ddf44006efa200376ee801bb77300dd845806ec22c03752fc01ba97d00dcdd4006e6ea003729be01b94de00dc38b806e1c5c037009001b804800dbcbc006de5dc036e53a01b729d00db5d1806dae88036c93401b649900daedd806d76ec036ad8601b56c300da46d806d236c03683dc01b41ee00d9d83006cec18036686c01b343600d9699006cb4c40364cca01b266500d8fc7006c7e3403623b801b11db00d857d806c2be8036085401b042900d7eae006bf570035ed4e01af6a500d77ed806bbf68035d1f401ae8f900d7107006b8838035b60001adafe00d6a09806b504c0359a9c01acd4d00d6345006b1a280357f7401abfba00d5c83006ae414035648e01ab24700d559d806aacec03548f801aa47c00d4ed4806a76a00351ffa01a8ffd00d4494006a249c035049201a824800d3a500069d280034dbcc01a6de600d339200699c90034c05001a602800d2ca28069651403497b401a4bd800d22920069148c0347ca001a3e4f00d18870068c43003438a401a1c5200d076e80683b74034105c01a082c00d00a700680538033f554019faa900cfa000067d000033daa6019ed5300cf34400679a20033bfba019dfdc00ceca60067652c033a5a0019d2cf00ce61b006730d40338aa6019c55300cdf400066fa000336228019b11400cd1e480668f240333a9a0199d4d00ccb4400665a200331f9a0198fcd00cc49d006624e80330522019829100cbe078065f03c032dd740196eba00cb4108065a080032b5780195abc00caa04806550200328e0a019470500ca0268065012c032668c019334600c9320806498fc03224c6019126300c85ea80642f540320a86019054200c7f6f0063fb74031f0d2018f86800c78d98063c6cc031d648018eb2300c726500639320031bc46018de2200c6bc380635e1c031a1bc018d0de00c65270063293803187a6018c3d300c5b698062db4c0316104018b08200c55088062a8400312d12018968800c47fb00623fd4031131e018898f00c417800620bc0030f8840187c4100c3af28061d790030deec0186f7600c313c006189e0030aac4018556200c2439006121c803083e601841f300c176a8060bb5003043ae01821d700c0dca00606e500302a26018151000c076900603b4403010ec018087500c010d8060086c02ff730017fb9600bfa9d005fd4e802fddde017eeef00bf457805fa2bc02fc4d8017e26c00beaa0005f550002f9e36017cf1b00be447005f223802f8444017c22200bddee005eef7002f6af2017b57800bd78c805ebc6402f5140017a8a000bcad0005e568002f1e560178f2b00bc14d805e0a6802eec26017761200bb7cf005dbe7802ed2c6017696100bb173005d8b9802eb94e0175ca700bab36005d59ac02ea062017503000ba4eb005d275002e870e017438700b9e9e805cf4f402e6dd401736ea00b9854005cc2a002e54ca0172a6500b9209805c904c02e3bce0171de700b8bc6005c5e2802e22be017115e00b8589005c2c4802e09bc01704de00b7f59805bfacc02df084016f84200b7901005bc80402dd7d4016ebea00b72d2805b969002dbe4c016df2600b6c7f805b63fc02da5b8016d2dc00b5ff0005aff8002d72e0016b97000b59a3005acd1402d59c8016ace400b5357005a9ab802d40de016a06f00b4d1a005a68d002d2810016940700b46f0005a378002d034601681a300b3ab38059d59c02cde1c0166f0e00b312d0059896802cb88a0165c4400b2b0d8059586802c9fde0164fef00b24db805926d802c8714016438900b1b928058dc9402c61ca01630e500b15580058aac002c496001624b000b0f318058798c02c241e016120e00b05f600582fb002c0bf201605f600afffb0057ffd802be714015f38a00af6bd8057b5e802bce48015e72400af07a005783d002bb5ea015daf500aea718057538802b9dae015ced700ae45a805722d402b8576015c2bb00ade690056f34402b6d2c015b69400ad84f8056c27c02b54de015aa6f00ad2230056911802b3c8c0159e4500acc2b0056615802b18ce0158c6700ac35100561a8802b0106015808300abd2e8055e97402ae8aa015745500ab7328055b98c02ab8460155c2200aab220055591002a88de015446f00a9f330054f99802a710e015388600a99300054c97802a588e0152c4700a931b805498dc02a406a015203500a8d0e0054686802a289a015144c00a842e8054217402a04de015026e00a7e478053f23c029e144014f0a100a756b8053ab5c029c99c014e4ce00a6f5180537a88029b184014d8c200a696c80534b640299962014ccb100a638c80531c640298252014c12900a5d8e0052ec6c0296a18014b50c00a54b00052a57c029472e014a39600a4edc005276dc0292fc801497e400a48fd805247ec029182a0148c1500a432a805219540290104014808200a3d5f8051eaf8028de720146f3900a34b00051a57c028c728014639300a2edc005176e0028afdc01457ed00a2609005130480288cc0014466000a202a0051014c02874fa0143a7c00a1a3a0050d1d00285d340142e9a00a146a0050a35002845cc01422e400a0e89005074480282e68014173400a08a98050454c0280af4014057a009fcf0804fe784027e82e013f416009f72e004fb970027d16c013e8b5009f176804f8bb0027ba92013dd48009e8ff804f47f802798a8013cc53009e062804f03140277612013bb09009da9c004ed4e00275f2c013af96009d4fe004ea7f0027482a013a414009cf2a804e7950027314a01398a5009c97f004e4bf80271a580138d2c009c3b1804e1d8c027037601381bb009bb31804dd98c026e17801370bb009b588804dac40026bf9e0135fcf009ad0b804d685c026a91c013548e009a77a804d3bd0026870801343830099f00804cf80402670b001338580099961004ccb080265a220132d0f00993bb804c9dd802643a401321d20098e24004c71200262d0e01316860098887804c443c02617160130b8a00982fa004c17d002600b4013005a0097d4c004bea5c025ea08012f50400977a3004bbd18025d35a012e9ac009720b004b9054025bd54012deaa0096c92004b648c025a70c012d38500966eb004b3754025855a012c2ac0095e85804af42c0256f20012b790009590f004ac8780254da0012a6d00095098804a84c402537440129ba20094b10804a5884025210c01290860094577004a2bb80250aa401285520093fdc8049fedc024f4360127a1a00937878049bc3c024d35001269a6009320a80499050024bd360125e9b0092c8480496424024a730012539800927108049387c024915c01248ae009218f80490c7c0247b880123dc30091c2b0048e154024656001232b000916948048b4a002438f40121c790090b8f00485c78024235e01211af0090610004830800240d2c012069600900838048041c023f730011fb98008f5c98047ae4c023ccb6011e65b008f06680478334023b67c011db3c008eae500475728023a0c2011d060008e57880472bc002380cc011c066008dd780046ebc00236b12011b588008d80a0046c04c02355a8011aad3008d2a8804695400234008011a004008ca9e004654f00231f9c0118fcd008c54c80462a640230ab6011855a008c00e80460074022eafe011757e008b59b8045acdc022cbac01165d6008b05200458290022b6380115b1c008aaf8804557c4022a0d00115068008a5a200452d0c0228bb001145d8008a0498045024c02276900113b480089aee0044d770022613a011309d00895ad8044ad680224c420112621008907180448388022372c0111b960088b3280445990022226a011113500885e480442f200220d0e01106870088099804404cc021f7de010fbef0087b588043dac4021e2ce010f16700876158043b0ac021ce2e010e71700870dd004386e8021b93c010dc9e0086bab00435d54021a42e010d217008666b8043335c0218f2c010c796008614580430a2c0217a86010bd430085c018042e0080216596010b2ca00856d68042b6b402150c0010a85f008519380428c9c0213c400109e200084c6a00426350021277401093b90084724804239200211216010890a00841f400420fa0020fd780107ebc0083cd08041e680020deb60106f5b008350c8041a864020bfbc0105fdd0082d6480416b20020ab7a01055bd008285f004142f802097140104b890082321004119080208234010411a0081e080040f0400206e10010370800819060040c83002059b60102cdb00813e100409f08020455001022a80080ed8004076c0020317801018bc00809cf80404e7c0201cf60100e7a00804ae00402570020087c010043e007ff90003ffc7801ff3c400ff9e2007fa70803fd38401fdf8e00fefc7007f556803faab401fcb0200fe580007f032003f819001fb6c000fdb5f007eb41003f5a0401fa28c00fd145007e62c803f316401f8e2e00fc717007e114803f08a001f7a1c00fbd0d007dc01803ee00c01f65e600fb2f2007d6f3803eb79c01f51e800fa8f1007d201803e900c01f3dfa00f9efd007ccfb803e67dc01f29f600f94fb007c7f8803e3fc401f15cc00f8ae6007c2ec003e176001f01d200f80e9007bde1003def0801eed5600f76a9007b8d8803dc6c401ed93800f6c9c007b3dd803d9eec01ec5d600f62ea007aeec003d776001eb1f200f58f9007aa05803d502c01e9e2600f4f12007a4fd003d27e401e8a1200f4509007a008803d004401e75e000f3af00079876803cc3b401e57ec00f2bf6007938a803c9c5401e448400f22420078e9b803c74d801e303a00f181d007899e803c4cf401e1c8800f0e4400784a6803c253401e08c600f04630077fb5803bfda401df55800efaaa0077ae3803bd71c01de17a00ef0bc0077384003b9c1c01dc42200ee2110076e97003b74b801db08600ed84200769ad003b4d6801d9cbc00ece5d00764c7803b263801d894200ec4a10075fde003afeec01d75ac00ebad50075af6003ad7b001d623400eb11a0075627803ab13801d4f3000ea7980075162803a8b1001d3bec00e9df50074c96003a64b001d287800e943b00747b9803a3dc801d153800e8a9c00742db003a16d801d01ee00e80f60073e038039f01c01cee8a00e774400739360039c9a801cdb6800e6db200734790039a3c801cc88400e64420072fc600397e3001cb5bc00e5ade0072b050039582801ca2ea00e517400726478039323c01c8faa00e47d50071f5a0038fad001c73f400e39fa0071ab20038d59001c610400e308200715eb0038af5801c448a00e22450070ecd8038766801c31e400e18f20070a228038511001c1f0000e0f80007056480382b2401c0c1a00e060d00700a30038051401bf95a00dfcad006fbfa8037dfd401be65a00df32d006f7540037baa001bd3f200de9f9006f2aa8037955401bc18600de0c3006edfe00376ff001bae7a00dd73c006e94900374a4401b9c0200dce01006e4b4003725a001b895a00dc4ad006dffe0036fff001b767e00dbb3e006db438036da1801b63ca00db1e5006d69f8036b4fc01b516600da8b3006d2098036904801b355a00d9aad006cb0e0036587001b19f000d8cf8006c42c8036216401b076000d83b0006bf920035fc8401af50600d7a81006baf28035d79001ae2aa00d7155006b6708035b37c01ac75400d63aa006af8b80357c5c01ab52c00d5a96006aafb003557d401aa30600d5183006a6830035341801a90d600d486b006a1e380350f1c01a7e9000d3f480069d5e8034eaf001a6caa00d365500698e40034c72001a5a2c00d2d1500694550034a2a801a485200d24290068fd080347e8401a363000d1b170068b4700345a3801a240000d11ff00686d08034368401a127800d093b00682668034133401a008600d00420067dca0033ee50019ee4c00cf725006795e0033caec019dc8000cee3f00674ec8033a764019caa200ce551006707f003383f8019b92000cdc900066c0900336044019a75e00cd3ae00667a900333d4801995a000ccacf006633c003319e001983e200cc1f00065ec50032f624019720e00cb9070065a618032d30c019609000cb04600655e90032af480194ede00ca76f006517480328ba40193d3a00c9e9d0064d080032684001922e600c9173006467e803233f4019115800c88ab006421b003210d4019000000c7ffe0063ddf0031eef8018eebe00c775f00639668031cb34018dd0e00c6e8700635078031a83c018cb2e00c65970063095803184ac018b9a200c5ccf0062c4900316248018a85800c542b00627fb80313fd801896d800c4b6a006239200311c8c018857a00c42bd0061f2a0030f950018740800c3a040061acc0030d660018625800c312a006142c0030a15c018486c00c24350060fe880307f44018372400c1b920060b9600305cb001825d000c12e80060737003039b8018148400c0a4100602f5003017a8018031c00c018d005fea6002ff52c017e97e00bf4bf005f843802fc21c017d89400bec49005f3f5802f9fa8017beb000bdf58005ed82802f6c0c017ad9a00bd6cd005e95f002f4af80179d1800bce8c005e51e002f28f00178bf800bc5fc005e0ea802f07540177b2000bbd90005dc9c802ee4e401769a000bb4d0005d845802ec22c017588200bac41005d403002ea018017476800ba3b3005cfc5002e7e24017369e00b9b4f005cb9b002e5cd4017266200b9331005c771002e3b8401715ce00b8ae7005c358802e1ac4017052000b8290005bf32002df990016f48600b7a43005bb02002dd810016e3a000b71d0005b6de002db6ec016d30600b6983005b2b1002d9588016c25e00b612f005ae86002d7428016b1ee00b58f7005aa72002d5390016a18e00b50c7005a64a802d3250016912200b4891005a245002d122801680ba00b405d0059e1a002cf0d0016706c00b38350059a18802cd0c4016601800b300c00595ff802caff80164fb600b27db00591d0802c8e800163ee400b1f720058dac802c6d640162e6c00b17350058985002c4c280161dec00b0ef60058571002c2b880160dd000b06e70058176002c0bac015fddc00afeee0057d7a802bebd0015ed9c00af6cd005795e802bcaf4015dd8800aeec30057572802bab94015cde600ae6f3005717e002b8bf0015bdce00adee70056d68002b6b40015ad5a00ad6ad005694d002b4a680159d1c00ace8d005653b002b29d80158cbc00ac65d005611d002b08e80157c5200abe280055d08002ae8400156c4400ab6220055513802aa89c0154c3c00aa61e005510b802a885c0153c0000a9e000054d09002a68480152c2c00a96160054911002a48840151c7400a8e390054528802a29400150c5600a862b0054112802a0894014fc1c00a7e0e0053d138029e89c014ecc400a7662005392d0029c968014dcfe00a6e7d005354e0029aa70014cd3000a6698005314c80298a60014bd3200a5e990052d5900296ac8014add200a56e9005299180294c8c0149e9200a4f49005259b00292cd80148ebc00a475e00521c080290e040147f0200a3f810051dc68028ee340146ef600a377b00519bd0028cde40145f1800a2f8a00515d90028aec40144f6800a27b400511ed80288f6c0143f9a00a1fca0050e0300287018014309000a18480050a3a802851d4014215000a10a7005066a8028335001411fe00a08fe00502a08028150401402b200a0159004feb08027f584013f318009f98c004fadd0027d6e8013e40c009f205004f71f0027b8f4013d506009ea83004f36200279b0c013c5ea009e2f4004ef9c00277ce0013b6ba009db5d004ebb880275dc4013a736009d39b004e7e300273f180139818009cc0c004e4308027218401388d4009c46a004e046002702300137986009bcc2004dc778026e3bc0136a66009b533004d8c20026c6100135b5a009adad004d5000026a7fc0134c2c009a615004d1318026898c0133d380099e9c004cd8180266c0c0132e5a009972c004c9b980264dcc0131f680098fb4004c5f180262f8c01310b4009885a004c24a8026124c013019600980c9004be888025f444012f2c00097960004b8fb0025c7d4012dc900096e47004b54b0025aa58012cd9e00966cf004b17e00258bec012be8a0095f45004add880256ec4012b0080095804004aa2d00255168012a17600950bb004a6890025344401292e80094974004a2d8002516bc01283da00941ed0049f2c8024f96401275960093acb0049ba10024dd0401266f4009337a00497fb8024bfd8012588a0092c44004946a8024a3500124a320092519004909f802484fc0123b640091db20048d0e002468700122d16009168b004898400244c200121eba0090f5d00485d300242e9801210340090819004824900241248012019800900cc0047ea88023f544011f392008f9c90047b150023d8a8011e546008f2a3004778d0023bc64011d722008eb9100473ed80239f68011c8b8008e45c004706a80238354011ba6c008dd360046cea80236754011ac1e008d60f0046935802349ac0119d78008ceba00465a300232d180118f28008c794004620c00231060011813c008c09e0045e870022f43401172ce008b9670045ada0022d6d0011648a008b24400457700022bb8001156b2008ab5800453eb80229f5c0114886008a4430045052002282900113a320089d190044cc4002266200112c320089619004494600224a280111e0a0088f0500445bf00222df801110300088818004424c80221260011026c00881360043ee10021f708010f49c0087a4d0043b5a8021dad4010e696008734b00437d60021beb0010d8220086c11004345d0021a2e4010ca9a008654d00430f8002187c0010bcea0085e740042d8000216c00010af0800857830042a1200215090010a1bc00850de004250e802128700108d040084682004218200210c0c0107f3a0083f9d0041e0a0020f050010715000838a80041a9d0020d4e8010636800831b400417218020b90c01055a20082ad100413b880209dc40104862008243100410658020832c0103aca0081d650040d06002068300102d4200816a100409a280204d14010201e008100f0040644002032200101228008091300402eb8020175c0100518008028b003ff90001ffc8000ff7ea007fbf4003fc3b001fe1d800fea74007f53a003f907001fc83800fddce007eee7003f5bc801fade400fd074007e83a003f285001f942400fc36a007e1b5003ed69001f6b4400faf18007d78b003ea13801f509c00fa1b2007d0d8003e6c4001f362000f9468007ca34003e378001f1bc000f8774007c3ba003e030001f017c00f79e0007bcf0003dcb7801ee5b800f6c48007b624003d968001ecb4000f5ec6007af63003d619001eb0c800f51fc007a8fe003d2de801e96f400f451a007a28d003cfaa001e7d5000f38140079c0a003cc74801e63a400f2b5800795ac003c928001e493c00f1de00078ef0003c5e1801e2f0c00f1138007889c003c2b8001e15bc00f04440078222003bf79001dfbc400ef7b00077bd8003bc49801de24c00eeabc007755e003b908801dc84400edd940076ec9003b5ca001dae4c00ed0c40076862003b292801d949400ec414007620a003af67001d7b3800eb7180075b8c003ac39801d61c400eaa58007552b003a8f5801d47ac00e9d500074ea8003a5c5001d2e2800e90cc0074866003a2ac001d156000e7db00073ed80039dcd001cee6800e710000738800039aba001cd5d000e64ac007325600397b0801cbd8400e58840072c42003948b001ca45800e4bf600725fa0039178801c8bc400e3f440071fa20038e38001c71c000e3238007191c0038b05801c582c00e25e000712f000387f4001c3fa000e19e00070cef00384d7001c26b800e0cc8007066400381a2001c0d1000e0096007004b0037e93801bf49800df456006fa2b0037b9e001bdcf000de872006f439003789f001bc4f800ddc2a006ee15003757c001babe000dcf9c006e7ce003726f801b937c00dc3c2006e1e10036f5d801b7aec00db752006dba90036c50801b628000daafc006d57d0036943801b4a1c00d9ee6006cf73003662d001b316800d92ae006c9570036335001b19a800d86b4006c35a0036017001b00b800d7ab6006bd5b0035d18001ae8c000d6e22006b71100359fb801acfd800d61ec006b0f300356fe001ab7ec00d55f2006aaf900353fb001a9fd800d49f4006a4f900350ff801a87fc00d3e0e0069f070034dfb001a6fd800d31f400698f90034b01801a580c00d260a00693050034801801a400c00d19d80068cec00344f4001a27a000d0de200686f100341ff801a0ffc00d022800681140033f110019f88800cf6260067b130033c000019e00000cea44006752200339170019c8b800cde7c0066f3e00336228019b11400cd2d4006696a003334880199a4400cc70a0066384003303e001981ec00cbb680065db40032d6980196b4c00caff600657f90032a848019541c00ca4420065221003279d00193ce000c98ae0064c5700324a98019254800c8cb8006465c00321b180190d8c00c80e000640700031ec70018f63800c75220063a900031be68018df3400c69d600634eb00319080018c84000c5e980062f4c003163a0018b1cc00c534200629a1003136580189b2c00c47f800623fc003108b8018845c00c3c640061e300030da580186d2c00c30f200618790030ad8001856c000c257c00612bd00307e500183f2800c19b60060cda00305030018281000c0e620060731003022b8018115c00c032e0060197002ff5e0017faf000bf7ca005fbe5002fc878017e43c00becd8005f66b002f9d30017ce9800be1b2005f0d9002f7050017b82800bd674005eb39002f42a0017a14c00bcac0005e560002efde80177ef400bb9ac005dcd4002ecff801767f400baeb2005d759002ea508017528400ba372005d1b9002e77900173bc400b9868005cc33002e4af8017257800b8d14005c68a002e1da00170ecc00b81a4005c0d1002df048016f82400b768a005bb45002dc3e0016e1f000b6b62005b5b0002d96c0016cb6000b6032005b019002d6990016b4c800b5512005aa89002d3df80169efc00b49e4005a4f2002d118001688bc00b3ee80059f74002ce60001672fc00b34480059a24002cbb800165dc000b298c00594c6002c8fc801647e000b1ea20058f51002c63f801631f800b13bc00589dd002c39780161cbc00b0876005843a002c0c18016060c00afd5a0057ead002be0e8015f07400af2ea0057975002bb6e0015db7000ae8500057427002b8c08015c60400addac0056ed6002b60b0015b05800ad2cc0056966002b36800159b4000ac86e0056437002b0c70015863800abd9a0055ecd002ae17801570bc00ab3260055993002ab7280155b9000aa83c005541e002a8c90015464800a9dc80054ee4002a619001530c800a933a005499d002a37980151bcc00a8876005443b002a0cb0015065800a7df60053efb0029e2d8014f16c00a737600539ba0029b8a0014dc5000a6908005348400298f40014c7a000a5e780052f3c00296540014b29c00a543c0052a1e00293c800149e4000a49f600524fb00291280014894000a3f620051fb00028e8b0014745800a34f60051a7b0028bea80145f5400a2ab40051559002895c80144ae000a20a6005105300286ef0014377800a165e0050b2f00284470014223800a0be800505f400281a780140d3c00a017800500bc0027f1d8013f8ec009f75c004fbae0027c9a8013e4d4009ed7a004f6bd0027a2a0013d150009e390004f1c800277a50013bd28009d952004eca900275118013a88c009cf16004e78b002727b001393d4009c508004e2820026fff80137ffc009bb14004dd8a0026d7c80136be4009b106004d8830026aed00135768009a6a8004d354002686b8013435c0099c72004ce3900265df80132ef8009925a004c92d002635380131a980098860004c43000260cd001306680097e28004bf140025e5b8012f2d80097436004ba190025bde0012dee40096a74004b53900259510012ca8800960a4004b05200256ec0012b76000956b4004ab5a00254760012a3b00094caa004a65300250a60012852c0093dac0049ed60024e3c001271dc009340000499fe0024bc880125e440092a620049530002496c00124b6000920ca004906500246e78012373c00916ba0048b5d0024477801223bc0090d240048692002420b00121058009035e00481af0023f9c0011fce0008f9520047ca90023d170011e8b8008ef9a00477cd0023aac8011d564008e5e800472f400238448011c224008dc4a0046e2500235db8011aed8008d2c40046962002337900119bc8008c8fa004647d00231118011888c008bf780045fbc0022eae80117574008b5d40045aea0022c4c80116260008ac14004560a00229c900114e48008a29a004514c002277d80113be800899440044ca2002251b001128d80088fc800447e400222bc801115e4008865000443280022070801103800087d280043e940021e1c8010f0e4008737e00439bf0021bb58010dda80086a3a004351d00219640010cb1c00860c6004306300216fe8010b7f4008571a0042b8d00214990010a4c80084d8e00426c7002123b801091dc008445200422290020fe600107f300083b0a0041d850020d8d00106c68008319c00418ce0020b4300105a14008284a004142500208ef8010477c0081f480040fa400206bb001035d400816600040b300020471801023880080d4c00406a6002022f8010117c00804260040212001ffdc000ffedc007faf8003fd7c001fd9e800fecf0007f1c8003f8e4001fb51800fda88007e8c0003f460001f915000fc8a8007dfbc003efdd001f6cd000fb664007d6de003eb6e001f48f000fa478007cde0003e6f0001f261800f9308007c4f6003e27b001f018800f80c4007bbb2003ddd9001edd4800f6ea4007b2fe003d97e001eb91800f5c8c007a9d6003d4eb001e956800f4ab4007a0ea003d075001e71d800f38e800797c4003cbe2001e4d2000f26900078ee0003c770001e2a1800f15080078612003c308001e061800f030c0077d46003bea3001de27000ef130007744e003ba27001dc05000ee0280076bac003b5d6001d9d1800ece8c00762c2003b160001d794000ebca000759ee003acf7001d56b000eab580075154003a8aa001d344000e9a200074878003a43b001d112000e88900073fd20039fe8001cee2800e771400737540039baa001ccb2000e65900072e900039748001ca85000e542400725de00392ef001c86a000e43500071d420038ea1001c648000e324000714ba0038a5c001c41d000e20e80070c100038608001c1e2000e0f10007036400381b2001bfdb800dfedc006fb620037db0001bdbe800dedf4006f2c60037963001bbba800dddd4006ea940037549001b99c000dccdc006e22e0037117001b778800dbbc4006d9c20036ce1001b562000dab10006d17c00368be001b352800d9a94006c9100036488001b136000d89b0006c0ce0036067001af1d800d78e4006b84a0035c25001ad14000d68a0006b0080035804001aaed000d5768006a7a200353d1001a8df000d46f80069f820034fc1001a6d7800d36bc00697300034b97001a4bc000d25e00068edc003476e001a2bc800d15e400686ba003435d001a0ac000d05600067e8e0033f470019e9e800cf4f400676840033b420019c90800ce4840066e1e003370f0019a7d800cd3e800665be00332df0019868800cc3400065d900032ec80019666000cb32c006557a0032abd001945b000ca2d80064d9400326ca001926b800c935c006459a00322cd0019066800c83300063da00031ed00018e67000c733800635920031ac90018c62000c63100062db400316da0018a7c000c53e000625f400312f90018875800c43ac0061df60030efb0018686800c343400616180030b0b001847f800c23fc0060e3a003071d0018294800c149c0060690003034700180b0000c057c005fef6002ff7b0017eb1800bf58c005f6c2002fb610017cc3000be618005ef36002f7990017ad7800bd6bc005e77e002f3bf00178f3000bc798005dfec002eff60017700800bb800005d824002ec120017517000ba8b8005d076002e83b0017322800b9910005c878002e439001712c800b8964005c0e8002e0740016f3a800b79d4005b90c002dc860016d4e000b6a70005b168002d8b40016b62800b5b14005a9d6002d4ea0016983000b4c18005a206002d1030016789800b3c4c0059a90002cd4800165af000b2d7800592e6002c97300163bf000b1df40058b42002c5a100161d6000b0eb000583a2002c1d10015ff7800affbc0057c4c002be260015e18800af0c40057492002ba490015c24800ae1240056cea002b6750015a4a800ad2500056558002b2ab001586a800ac3500055dea002aef40015693000ab4980055692002ab4900154bc800aa5e00054f18002a78b00152cc000a966000547b4002a3da0015107800a88380054066002a0330014f2b800a795c00538fa0029c7d0014d57000a6ab400531e400298f20014b8f800a5c7c0052a76002953b00149bf000a4df8005232a002919500147df000a3ef80051bc40028de10014614000a309c00514980028a4c001443d000a21e80050d6e00286b60014282000a14100050670002833700140b2000a0590004ff1e0027f8e0013ee28009f714004f7ee0027bf70013d170009e8b8004f0c800278640013b500009da80004e9da00274ed00139908009cc84004e2c6002716300137d80009bec0004dbd80026dec00136128009b094004d4e60026a7300134648009a324004ce60002673000132af8009957c004c74c00263a600130ee0009876c004c04600260220012f35000979a8004b9520025ca90012d7780096bbc004b24a00259250012bae00095d68004ab3c002559d00129ec80094f64004a45a002522c0012845000942280049da60024ed30012694800934a400496d60024b6b00124e4000927200048fe000247ef001232180091904004892a0024494001217800090bc0004825c002412e0011fbf8008fdfc0047b940023dca0011e078008f03c00474a40023a520011c658008e32c0046e2e00237170011aaf8008d57c00467a000233d000119158008c8ac00460f6002307a00117638008bb1c0045a4e0022d2600115c58008ae2c00453b200229d800114120008a0900044d1c002268e0011272000893900044676002233b00110d4800886a40044036002201a0010f4080087a0400439a40021cd20010d9d80086cec00432f8002197c0010bf180085f8c0042c8800216440010a5e800852f40042608002130400108b9000845c80041f860020fc30010720000838f800419420020ca1001059480082ca40041316002098b00103f100081f7c0040cb200206590010256800812b40040642002032100100c280080614003fff6001fffb000ff338007f998003f9d0001fce7000fda50007ed24003f38a001f9c5000fc110007e088003ed04001f681000fa808007d400003e6c8001f364000f8e58007c728003e06c001f035000f75d0007bae8003da60001ed2f000f5d30007ae98003d42e001ea17000f4448007a220003cdde001e6ef000f2ad8007956c003c7a6001e3d3000f1138007889c003c132001e098000ef8e80077c74003bb36001dd9b000ee0d00077068003b570001dab8000ec9d000764e4003af86001d7c3000eb0a80075854003a928001d494000e97f00074bf8003a316001d18b000e80c000740600039d36001ce9b000e6898007344c00396f8001cb7c000e4fd000727e80039128001c892000e38f80071c7c0038b5a001c5ad000e2210007110800385a2001c2d1000e0a3800705180037f90001bfc7000df200006f8fc0037980001bcc0000dda68006ed3400373b2001b9d9000dc2f8006e17c0036dc8001b6e4000dab30006d59000367c8001b3e4000d9460006ca30003624a001b125000d7d88006bec40035c6e001ae37000d6640006b31c003569a001ab4c000d4f20006a7900035104001a882000d38a80069c4c0034b40001a5a0000d21200069090003456c001a2b6000d0a2800685140033fa00019fd0000cf37800679bc0033a2a0019d15000cdda80066ed400334b60019a5b000cc7b800663dc0032ee20019771000cb0080065804003290a0019485000c99c00064ce000323bc00191de000c840000642000031e300018f18000c6d6800636b000318bc0018c5e000c57600062bb0003131a001898d000c416000620b00030d8800186c4000c2b20006158c003082e0018417000c15600060ab000302be001815f000bffb8005ffdc002fd560017eab000beab0005f558002f7d80017bec000bd530005ea98002f2920017949000bbfe8005dff4002ed2a0017695000ba9f0005d4f8002e7ac00173d6000b9370005c9b4002e2260017113000b7e10005bf08002dcf60016e7b000b6990005b4c8002d7960016bcb000b5428005aa14002d2420016921000b3e980059f4c002cd100016687000b29e000594f0002c7d400163ea000b14780058a3c002c2b8001615c000b00f8005807c002bd9e0015ecf000aebf800575fc002b8900015c48000ad7d80056bec002b36400159b1000ac2b8005615c002ae2c0015716000aaea80055754002a93e001549d000a9ae00054d68002a42e0015216000a86a800543500029f120014f89000a7238005391c0029a180014d0c000a5eb00052f5800295080014a84000a4a280052510002901e001480f000a36c80051b600028b16001458b000a22d0005116800286440014322000a0e00005070000280f8001407c0009f9e0004fcf00027c1a0013e0c0009e640004f31c00277040013b820009d270004e9340027234001391a0009bef0004df740026d2c00136960009aae0004d5700026834001341a00099820004cc0c002639e00131cf00098438004c21c0025ec60012f6200097190004b8c400259e60012cf300095e40004af2000255120012a8900094a58004a52800250360012819000937780049bbc0024b9600125cb00092460004923000246e2001237100091298004894c002422400121120008fed80047f6c0023d6c0011eb60008ebf000475f800238680011c340008d8600046c3000233dc00119ee0008c65000463280022f3000117980008b2f000459780022a7a001153d0008a15000450a8002261a001130d00088f9000447c8002218600110c300087c500043e280021ce40010e7200086a800043540002186c0010c36000858b80042c5c00213fc00109fe0008475000423a80020fd200107e9000835c00041ae00020b2a001059500082438004121c00206d00010368000812d000409680020280001014000080138004009c001fe1a000ff0c0007ef90003f7c8001f9b8000fcdc0007ddc0003eee0001f528000fa940007cb28003e594001f0a8000f8530007b978003dcbc001ec42000f6210007a880003d440001e806000f403000797b8003cbdc001e3a0000f1d000078608003c304001df7c000efbe00077640003bb1c001db7c000edbe00076580003b2c0001d744000eba200075528003aa94001d332000e99900074488003a244001cf02000e781000734580039a2c001cae0000e5700007239800391cc001c704000e3820007137000389b4001c2c0000e160000702f8003817c001bebe000df5f0006f2e00037970001bac0000dd600006e34000371a0001b6e0000db6f0006d2f8003697c001b2c2000d9600006c2900036144001ae94000d7490006b238003591c001aa8e000d5470006a1f000350f8001a66e000d336000692600034930001a28c000d1460006824800341240019ec2000cf6100067318003398c0019ac4000cd620006638800331c400196e0000cb6f000654080032a0400192fc000c97e000643e000321ec0018ef6000c779000634600031a2c0018b34000c59a000624c80031260001876a000c3b5000616680030b3400183b4000c1d9000606e800303740017fde000bfef0005f830002fc180017c32000be190005e908002f484001786c000bc360005dab8002ed5c00174dc000ba6c0005cc08002e604001713c000b89e0005bda8002ded40016d96000b6cb0005aed0002d76400169e2000b4f00005a040002d01c0016648000b32300059180002c8c0001628e000b14700058360002c1b00015f18000af8c00057508002ba800015b9c000adce00056670002b33800157c8000abe400055770002abb8001542c000aa1600054960002a4b0001508e000a84700053ab00029d580014cf0000a67800052d8800296c400149a6000a4d300051fe80028ff40014640000a3200005116800288b400142a0000a150000503e000281f00013f340009f990004f5a80027ad00013bb60009ddb0004e78000273c0001385a0009c2d0004dab80026d5c00134e00009a700004ccb80026658001316c00098b60004bef00025f780012e1200097090004b18800258c40012aac00095560004a4880025244001278400093c2000497700024bb80012446000922300048ab000245580012100000908000047df00023ef80011df80008efc0004714000238a00011aa20008d50000463f000231f800117660008bb3000457680022bb400114480008a2400044b000022580001110e000888700043e280021f100010e0200087000004322000219100010aea0008575000425e800212f400107f000083f8000419880020cc400104d6000826b00040cb8002065c001019c00080ce000400c80020060000feae0007f570003f400001fa00000fb840007dc10003e808001f400000f87a0007c3d0003dbb0001edd8000f56e0007ab70003cf88001e7c0000f26600079330003c478001e23c000efa400077d20003b8f0001dc78000ecb200076590003aca0001d650000e9ca00074e50003a148001d0a4000e6fa000737d00039618001cb0c000e416000720a00038ae0001c570000e14e00070a700037fc0001bfe0000de720006f3900037410001ba00000db9e0006dcf00036890001b448000d8b40006c5a00035d50001aea8000d5e80006af400035210001a908000d2f8000697c00034710001a388000d056000682b00033c200019e10000cd9e00066ce000330b8001985c000cae600065730003256800192b4000c7f800063fb00031a980018d4c000c55200062a9000310100018808000c2c800061630003055800182ac000c01e000600f0002fb480017da4000bdb40005eda0002f16800178b4000bb080005d840002e6f8001737c000b8760005c3b0002dce00016e70000b5e80005af40002d318001698c000b36e00059b70002c898001644c000b0d8000586c0002be400015f20000ae7000057370002b4280015a14000abc400055e20002aa18001550c000a96800054b30002a0a80015054000a6fa000537d000296d00014b68000a472000523900028d200014690000a22a00051140002837800141bc0009fcc0004fe600027a900013d480009d820004ec10002717800138bc0009b200004d90000267d000133e800098c20004c6000025e700012f3800096620004b2f000254e80012a7400094160004a0b00024bd000125e800091cc00048e600024278001213c0008f7e00047bf000239e00011cf00008d7200046b9000230f000118780008b4400045a2000229100011480000891a000448d00021fe80010ff400086e00004370000216f80010b7c00084b2000425900020e38001071c000827e000413f000205e000102f0000807e000403f0001fde0000fef00007e540003f290001f4d0000fa680007c500003e270001ed18000f68c0007a480003d240001e548000f2a4000784a0003c250001dd20000ee8c00076640003b320001d518000ea8c000744c0003a260001cd78000e6bc000726a00039350001c5e0000e2ec000706c00038340001bdd8000deec0006e9000037480001b6a8000db500006caa00036550001aee0000d7700006ac0000355f0001a740000d39c00068d6000346b00019fb8000cfdc00066ee0003377000197f8000cbfc0006518000328c00019070000c838000632a0003195000188f0000c478000614a00030a500018178000c0bc0005f680002fb400017a48000bd240005dba0002edd00017348000b9a40005c020002e0100016c90000b6440005a380002d1c00016568000b2b400058600002c2f00015dc8000aee4000568c0002b46000156e0000ab7000055000002a80000150e0000a870000537800029bb00014aa0000a55000051d400028ea00014418000a20c0005040000282000013d800009ec00004e900002748000137200009b900004cf4000267a000130c000098600004b6800025b300012a60000953000049dc00024ee00012478000923c000484e000242700011e600008f2c00046f00002377000118980008c4c000454a00022a400011208000890400043c200021e100010c40000862000042460002123000105d800082ec00040b000020570000ffb00007fd40003f420001fa10000fa100007d080003dcc0001ee50000f4500007a280003c640001e310000eee800077740003b0e0001d870000e95800074ac00039a00001cd00000e3a000071d0000384a0001c250000de680006f3400036f80001b7c0000d8e80006c7400035980001acc0000d38800069c0000343c0001a1d0000ce08000670400032d8000196c0000c8f8000647c000319200018c80000c3d800061ec000305a000182b0000bf180005f8c0002f2400017910000ba180005d0c0002df800016fc0000b5b00005ad80002cce00016650000b0d8000586c0002b9a00015cc0000ac0000056000002a6800015330000a6f00005378000293200014990000a2700005138000282a000141500009e580004f2c000271e000138e000099f80004cfc00025f800012fc000095b00004ad400024de000126f0000914800048a400023c400011e200008d18000468c00022bc000115e000088c8000446400021a600010d3000084200004210000208000010400000800800040040001f7e0000fbf00007be00003dec0001e7e0000f3f000078000003c000001d8c0000ec6000074700003a380001caa0000e55000070c800038640001bbc0000dde00006ce800036740001aca0000d650000699000034c800019de0000cef0000657800032bc00018ea0000c7500006210000310800018060000c0300005e880002f4400017360000b9b00005b580002da8000166c0000b36000058280002c1400015880000ac4000054880002a4000014c40000a620000519000028c800013fe00009fe00004e4800027240001330000099800004ae000025700001268000093400004840000242000011b400008d90000457800022bc000110e0000887000042c00002160000105200008290000402800020140000fae00007d700003d480001ea40000efa000077d00003a900001d480000e56000072b000037f00001bf80000dac00006d6000035780001abc0000cfe000067f00003318000198c0000c7000006370000309000018480000be200005f000002e4800017240000b4800005a400002c1000016040000ab000005580000299800014cc0000a1e000050e0000275800013ac000099800004cc0000253000012980000904000048200002328000119400008800000440000020e8000107000007f200003f800001f080000f80000077a00003bd00001d080000e840000708000038400001b380000d9c000068a0000345000019500000ca800006260000313000017b00000bd800005ba00002dd000016200000b10000055400002aa000014880000a4400004f4000027a00001318000098c0000494000024a000011a800008d40000432000021900001040000081c00003da00001ed00000ec80000760000038c00001c500000d8800006c4000033e000019f00000c60000063000002f6000017b00000b4800005a400002b8000015c00000a400000520000026800001330000092000004900000228000011400000808000040400001de00000ef000006f0000037800001a000000d0000006200000310000016e00000b70000052800002940000136000009b000004880000244000010a0000085000003d000001e800000e0000007000000330000019800000b8000005c000002b00000154000009a000004d000002080000104000006e00000360000017000000b8000004c0000026000001000000080000002e00000170000008000000400000012000000900000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+10)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf82d4403dca1c40f623b003d479f00f41aa303cc54e40f2108403c4316c0f0073d03bc0a500edfd0b03b3e64c0ebf53b03abc0b80e9ec3503a39c780e7e33a039b79a00e5d97f039356bc0e3d128038b2f940e1c79e03830dc80dfbf0b037aea4c0ddb5c20372c7f40dbad51036aa5e00d9a5b5036284fc0d79d07035a633c0d5940e03523dd40d38bc1034a1c4c0d182e80341f9e40cf7a470339d8ec0cd72460331ba140cb6a77032999280c962ec03217d200c75b4903195e000c553f20311438c0c34d2d030927f40c145eb030106d40bf3e6f02f8e8f40bd362302f0c7d40bb2e5f02e8abec0b9270f02e08c680b71fed02d86f040b517ea02d04fd40b30fd702c832a80b108be02c013600af021902b7f8bc0acfaa702afdc8c0aaf40102a7c1940a8ed5e029fa9380a6e6fb029790f40a4e0a3028f78180a2db0502875cc80a0d31d027f3e4009ecc7a027722b809cc5c2026f0ab409abf530266f33c098b9e4025edaa4096b44b0256c6b4094ae8a024eae70092a95102469d98090a3a0023e836808e9df002366cf408c9836022e553408a91bc02263c480888c3d021e283c0868791021614f008482ad020e04e00827eec0205f2400807adf01fde45c07e77d901f5d9e407c751001edcd0c07a703901e5b9340786c1701dda924076686501d598e407463ef01cd8aa007260db01c57e400705d8801bd6f7406e5a7001b5605006c56e601ad580c06a538901a54a7006851ee019d4148066501401953bd80644e08018d33b40624c2301852a34060496b017d250c05e481801751ac405c457c016d14fc05a454d0165149c0584595015d1510056452e01551470054448d014d10a4052449a014513e805045a4013d141c04e45a70135175804c4619012d175004a460c0125196c04846a2011d1c7004648300115229804449a1010d28d00424bb9010531900404d5700fd38ac03e4ef400f542dc03c524900ed543403a56ce00e563100385aba00dd74400365fa900d586ec034644d00cd9cb4032697f00c5b0000306f7c00bdcde402e764a00b5e82002c7dad00ae059002a852e00a627000288d3e009e46a80269510009667340249ec2008e8bf0022a7920086b21c020b16e007edc1401ebd1b00770e1801cca55006f42a001ad805006779d8018e674005fb978016f6cc0057f778015060900503a2c0131834004885e00112cbe0040de3000f428a003934c400d5a4e0031a19000b75f4002a127000994e90022988c007b7bc001b2b44005ddec0013c110003ff92000c30f8002141c000453180000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.table151]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
