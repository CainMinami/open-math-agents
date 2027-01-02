import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 43.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+43)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21043) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21043) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21043=21000+162*(a+i)+43 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf81d03dfc0e01d331120e9988906ad6748356b3a4168f51e0b47a8f059963e02ccb1ec15b3be20ad9df103f6a0c81fb50600f3216807990b3037e6d681bf36b40dc111e06e088f036cfc701b67e340d448fc06a247c032a01a019500cc0c98016064c00a03258cd0192c6600c15284060a94202f8443017c22180bc721805e390b02d6e50016b72800b33238059991c02cab3f016559f80b1bcee058de7602b7fc4015bfe200ad7abe056bd5f02b57f1815abf840ab380a0559c0402a5f010152f8080a8fa220547d11029e3cb014f1e580a626c20531360028dc708146e37c0a05ef20502f78027e5b8813f2dc009e9b0604f4d830275bce013ade6c09d3d5604e9ea7027490d813a486809d0abe04e855f026a11e013508ec09a6bce04d35e702694cc0134a660098c9a204c64d10260d8881306c44097735004bb9a7025b835012dc1a40961e1a04b0f0d0257b4b812bda58095a3fa04ad1fd02550bf012a85f0095120c04a89050253e518129f28c094e17604a70bb024ea38812751c4091f8ca048fc640243c558121e2ac090338404819c202400d8812006bc08fbc1c047de0e0235af1011ad78408d256804692b40233d890119ec4808cc76a04663b40232bef01195f7408c811e046408f022dfb48116fda408b39360459c9a0224880011243fc0873dc00439ede0218534010c29a0085e61c042f30e02151ad010a8d5c084d4860426a4202129c181094e0808435320421a9902107ac81083d64083f0fa041f87b020eb5481075aa40833c8c0419e45020b34a01059a4c082732c04139960206fe601037f280819326040c9900203d948101eca4080b32e04059960200b130100589407f7b5003fbda801fb26180fd930c07e5ad603f2d6a01f80ae00fc056c07dd6b803eeb5c01f654c00fb2a6007d3cb603e9e5b01f2e2f00f9717407c08c003e045f01ee14700f70a2c07b599c03dacce01ecb9180f65c8c07a552a03d2a9501e7a2600f3d130079a81e03cd40f01e5f5180f2fa88078fa5003c7d2801e292280f14914078791603c3c8901e18e500f0c724077f81003bfc0701dedd300ef6e98077a20a03bd10401dc88e80ee44740770c8203b864101da86b00ed43580764b8e03b25c701d82f880ec17b8075f6ae03afb5601d62fe00eb17f0074ce3a03a671c01d2e1500e9709c0740f9003a07c701cfead00e7f568073d0d0039e86601ce9ba00e74dd0073530e039a98601cc4f380e62798072e8ee039747501ca53b80e529d8072801e039400f01c5bf500e2dfa40715b2a038ad9501c2d5500e16aa8070a056038502901c1dab00e0ed5006fe650037f32801bf45900dfa2c806f0314037818801ba1f500dd0fa806e5ed40372f6a01b928280dc941006e21ac03710d401b73e780db9f3c06d038003681bf01b3be280d9df1406cc6b4036635901b2ca600d9653006c4cd2036266801aeaf100d7578806b9808035cc0301ae0ed80d7076806b6fda035b7ed01ab3a880d59d4006aba860355d4301a867b80d433dc069f1fe034f8ff01a689880d344c40697a9e034bd4f01a459380d22c9c068b262034593001a27a900d13d480683b420341da101a09d200d04e90067ffb8033ffdc019f11d80cf88e4067b0a2033d84e019d83f80cec1f806739d60339cea019c97780ce4bbc066fe620337f30019b5d880cdaec0066c3c803361e2019ac0600cd602c066616603330b2019937e80cc9bec065ffa0032ffce019675c80cb3ae40653b5e0329daf0194a1a00ca50d0064ed8a03276c3019319700c98cb40649ed80324f6a0190f8480c87c2006417a40320bd1019011600c808ac063f0c8031f864018e90180c7480c0636a08031b503018d59180c6ac8c062e39e03171cf018a58800c52c3c0624920031249001888b980c445c8061e98c030f4c6018673c80c339e4060de5c0306f2e0182e1a00c170cc0606c4a0303624018165380c0b29406046ca03023650180ce280c0671006020f00301077017fa1380bfd09c05faf4e02fd7a6017e25b00bf12d805f644002fb220017cfa500be7d2805f18f002f8c78017bcc100bde60805ecd5e02f66af017a52d00bd296405e81e602f40f3017925e00bc92f005dd83802eec1b01750ef00ba877405d1e3002e8f1801742cd80ba166805cc06002e6030017189200b8c48c05c3cd202e1e6901705db00b82ed805bdfe202deff1016f34a00b79a5005ba88602dd443016e0dc00b706d805b4bba02da5dc016c50980b6284c05aeedc02d776e016b27580b593ac05a6ea402d3752016971000b4b88005a49c002d24e00168dc880b46e40059ffc202cffe10165ffe00b2fff00595ba202cadd00163b6d00b1db60058db1e02c6d8e0162de380b16f1c0586efc02c377c016173880b0b9b8058380802c1c04016098300b04c18057964c02bcb25015e10d80af086c0574de402ba6f2015ca6a00ae5350057176402b8bb0015bcf280ade78c056cf7402b67b9015af4900ad7a48056997e02b4cbd015a1ec80ad0f600561cfc02b0e7e01582cc00ac1660055f8e002afc7001579b000abcd7c0559f8a02acfc40155a8900aad448055471202aa3890154d4a80aa6a50055236802a91b4015400280aa0010054ee2402a7712015372c80a9b964054cb3002a659801529e800a94f4005495c602a4ae3015211b80a908d8054725e02a392f015181800a8c0c00543d6c02a1eb60150b0000a857fc053f73e029fb9f014ec1a00a760d00539e9c029cf4e014da6680a6d33405324920299249014c4cf00a62678052eff602977fa014b79a80a5bccc052ccf6029667b014aa8200a5541005298d20294c69014a1c100a50e0805263f002931f8014903600a481b00521e360290f1a014832380a4191c051c700028e3800146d5d00a36ae8051a422028d211014605600a302b00517036028b81a01457e900a2bf440514e8a028a7450144f5b00a27ad80511ade0288d6f014426780a2133c050f8040287c0201439ab80a1cd5c050c3f602861f90142cb500a165a4050907402848390141b8280a0dc100504c0a02826040140eac00a0756005029cc02814e601401c600a00e3004ff61a027fb0c013e412809f208804f6e8e027b746013d760009ebb0004f4c92027a649013cac1809e560404f19d40278ce8013c24f009e127804ef86c0277c36013b9d3009dce9004e9256027492b013a063809d031c04e7140027389c0139805009cc02804e4efa027277d0138f94809c7ca004e2d2a02716950138721809c390c04dfab8026fd5b013653a009b29d004d8422026c2110135ccc809ae66404d4162026a0b10134c2b809a615804d0e9c026874e0133f5b0099fad804cdbca0266de501332d8009996c004cba380265d1c013199a0098ccd004c55b00262ad801311210098890404c33d402619e901308e98098474c04c02320260118012f8368097c1b404bd002025e801012efdf80977ef404b9e4e025cf27012e37080971b8004b4bc8025a5e3012cee48096772404b2b080259584012c6ac8096356404b09ca02584e5012be478095f23c04ae8400257420012b1d180958e8c04ab6da0255b6d012a9a100954d0004a859802542ca0129d3c0094e9e004a649e025324f01295260094a93004a4432025221901288a880944544049f1a0024f8cf01274288093a140049c08a024e04501263a780931d3c0497e36024bf1b0125b858092dc2c0494e58024a72c0124b5700925ab80490cc602486620123f240091f91c048ec8402476410122eda809176d00488a9202445490121e968090f4b404859e00242cf0012126e0090937004819120240c89011fe11808ff088047d7f8023ebfc011ea00008f500004797d0023cbe7011e1f4008f0f9c04777fa023bbfd011d9ff808ecffc047582e023ac17011d1ee008e8f70047277802393bb011c5d2008e2e8c047079802383ca011bdef008def78046e7aa02373d5011b5f9008dafc804698b00234c58011a22b008d115804678420233c210118a0b808c505c046186c0230c350118227008c1138045f8a0022fc500117633808bb19c045c8e4022e4720116e41808b7208045a99a022d4cd0116285008b14280456a12022b508011527c808a93e40452a68022953401136ec8089b760044cc38022661b0112b1b008958d80447d760223ebb0111b4f0088da780445df60222efa011136c00889b600443e500221f2801103d480881ea4043ffcc021ffe6010fc158087e0ac043e090021f048010f4568087a2b4043c124021e090010ec76008763b0043a29e021d14f010e4bf008725f004373f6021b9fb010d93c0086c9dc04355ae021aad7010d18900868c48043360c0219b05010c5bb00862dd8042d86c0216c36010a6a6008535300428ae6021456e0109b070084d8380425cca0212e65010936d00849b680423e420211f210108ba900845d480421f380210f9c01083fe00841ff0042008002100400107c540083e2a0041e1fa020f0fd01074b70083a5b8041c40c020e2060106d19008368c4041861e020c30f0105d850082ec2004166e0020b37001055fc8082afe0041392e0209c950103f460081fa2c040edf402076fa01037a88081bd44040cf8602067c30102c4280816214040a1f602050fb01024a280812514040839402041c80101d180080e8c00406516020328b01015750080aba80402882020143f0100680808034040400a74020053a00ffee1807ff70c03fec0001ff60000ff74a807fba5403fbece01fdf6700fe801007f400803f735001fb9a800fd903007ec81803f460e01fa30700fcdd6807e6eb003f285001f942800fc66d807e336c03f0af601f857800fbf0e807df87403eed4601f76a300fb78e807dbc7403ecf1c01f678e00f9996807cccb003e57b801f2bdb00f922e007c917003e39e001f1cf000f8aca807c564c03e1bf601f0dfa00f833f007c19f403dfe2601eff1300f70bc807b85e403da59e01ed2ce00f65c3007b2e1003d887401ec43800f5e69007af34803d6a9e01eb54e00f5703007ab81403d4d7a01ea6bd00f4498007a24c003d03be01e81df00f3d3b8079e9d803ce5e001e72f000f2a9f007954f803c9b6c01e4db400f23298079194803c7e4001e3f2000f1bee0078df6c03c525201e292900f10e0007886f803c34ec01e1a7600f099300784c9403c095a01e04aa00efeb48077f5a003bec4401df62200ef3a700779d3803bc03e01de01f00eec75007763a803ba32a01dd19500ee16c00770b5c03b771401dbb8a00eda320076d19003b5a4a01dad2200ecf5d80767ae803b2ede01d976f00ec8008076400403b112601d889300ebd130075e89803ae65001d732800eb5e70075af3803ac96001d64af00eab238075591803a9e2801d4f1400ea3b980751dc403a807601d403a00e9c830074e41403a643401d321a00e91dd00748ee803a399c01d1ccc00e8ad18074568c03a1d3601d0e9b00e83bd00741de4039f21801cf90900e75550073aaa8039c6fe01ce37f00e6e26007371300398d5601cc6ab00e554a0072aa4c039383a01c9c1d00e4a71807253880391bfe01c8dff00e437a00721bd0038e35201c71a900e35518071aa84038c6dc01c636d00e2e3c807171e4038aa9e01c554f00e239a80711cd4038730401c398200e19500070ca80038572201c2b9100e1234007091a00383ae401c1d7200e0b40007059fc038117601c08bb00e00ba807005d4037f4d601bfa6a00df651006fb288037bd5c01bdeae00debd0006f5e78037a1c601bd0e300de4f0806f2780037856601bc2b300dddde806eeef4037695201bb4a900dd6d2806eb6940374d8c01ba6c500dcc6a806e6354037239a01b91cd00dc1fc006e0fdc036fa1001b7d0800dbafd806dd7ec036ddfc01b6efe00db405806da028036c25601b612a00dad3b006d69d8036a68001b534000da2d7806d16bc0367d8001b3ec000d9c06806ce030036622e01b311700d952f806ca97403646ac01b235600d8e3e806c71f40361d6001b0eb000d83f2006c1f9003601d001b00e700d7d14006be8a0035e69601af34a00d7646006bb230035cb6e01ae5b600d6f7b806b7bdc035aff401ad7fa00d6883806b4414035942001aca1000d61a0806b0d04035787401abc3a00d5ab6806ad5b40355d6401aaeb200d53e5006a9f2803541b601aa0db00d4d08006a684003518cc01a8c6500d42e2806a1714034fd7c01a7ebe00d38858069c428034d4ac01a6a5600d31d000698e78034b97c01a5cbd00d2b0200695810034915801a48ac00d20f6806907b003476a001a3b5000d16ee8068b77403433a401a19d200d064b006832580340bd201a05e700cff768067fbb4033f070019f83800cf8cf8067c67c033d5ae019ead700cf21e806790f4033bb18019dd8b00ceb7700675bb4033a08c019d04600ce4d30067269403385c4019c2e200cde2f8066f17c0335e0e019af0700cd0dc006686e003335ea0199af500cca30806651840331b8c0198dc500cc38180661c0c03300c0019806000cbcee8065e774032d8f20196c7900cb2df006596f4032b0d2019586900ca8fa006547d003289ce01944e700c9f130064f89003261f201930f900c91ea00648f4c0321fee0190ff500c84c98064264c032062e019031600c7e380063f1b8031ebc8018f5e300c778f0063bc78031d11a018e88c00c710a0063884c031b70c018db8600c6a6f006353780319cc0018ce5f00c63dc80631ee40318248018c12400c59ef0062cf780315ac2018ad6100c536e00629b7003126fa018937d00c467b006233d80310ccc018866300c3ffa0061ffd0030f2e4018797200c39860061cc2c030d90a0186c8500c2fde80617ef4030a5b801852dc00c22fc006117e00307f1a0183f8d00c15fd0060afe80303e1e0181f0f00c0c640060632003024dc018126d00c0609006030440300b6401805b200bff9a005ffcd002ff142017f8a100bf917005fc8b402fd7ec017ebf500bf2c8005f964002fbea8017df5400be941005f4a0402f982c017cc1600be2b8805f15c402f7e2a017bf1400bdc4e005ee26c02f6462017b23100bd5d0805eae8402f4a96017a54b00bc933805e499c02f18340178c1900bbfc6005dfe3002ee5a801772d200bb646005db23002ecc3e017661f00bafe2805d7f1402eb34c01759a400ba9bd805d4de802e9a380174d1b00ba361805d1b0c02e80b8017405c00b9cf7805ce7bc02e66fe017337f00b9697005cb4b802e4dfc01726fe00b9051805c828c02e34bc0171a5d00b8a06005c503002e1bee0170df600b83c8805c1e4402e02b6017015b00b7d8b005bec5802de946016f4a300b7732805bb99402dd072016e83900b710b805b885c02db79a016dbcd00b6ad6005b56ac02d9e9a016cf4c00b5e54805af29c02d6cb4016b65a00b5814005ac0a002d5378016a9bc00b51cc005a8e6002d3b480169da400b4bb3805a5d9c02d2216016910b00b4564805a2b2402cfd060167e8300b39230059c91802cd8420166c2100b2fe800597f4002cb33e016599f00b29bc80594de402c9ad20164d6900b238d80591c6002c81de01640ef00b1a428058d21402c5d1e0162e8f00b14370058a1b802c44d0016226700b0e3a805871cc02c2020016101000b04ea0058275002c076c01603b600afedc8057f6e002be356015f1ab00af5c78057ae3c02bca86015e54200aef8580577c2402bb228015d91300ae98980574c4802b9a06015cd0200ae38400571c2002b8242015c12100add870056ec3802b69a4015b4d100ad7610056bb0802b516a015a8b500ad15580568aac02b39260159c9200acb3f005659f402b15760158abb00ac2698056134c02afd4c0157ea600abc5d8055e2ec02ae4d6015726b00ab63a8055b1d002ab52a0155a9500aaa650055532802a85a001542d000a9e638054f31802a6dae01536d500a98710054c38402a55ec0152af600a9278005493c002a3e040151f0100a8c840054641c02a263c015131d00a838c80541c6402a022c015011500a7d9a8053ecd4029def2014ef7800a74d50053a6a8029c744014e3a100a6ee0005376fc029af9a014d7cb00a68e98053474c0299788014cbc400a6304005318200298056014c02a00a5d160052e8ac0296898014b44c00a54548052a2a40294596014a2cb00a4e7c805273e40292dd801496ec00a488f8052447c02916360148b1b00a42b6005215ac028ff520147fa900a3ce98051e744028dcb00146e5800a34410051a200028c536014629b00a2e58005172bc028ad9a01456cd00a258a80512c500288a52014452900a1fb30050fd98028734401439a200a19fc8050cfe00285c0a0142e0500a14390050a1c8028455801422aa00a0e60805073040282e14014170900a08a0805045000280b9c01405ce009fd1f804fe8fc027e938013f49c009f75a004fbacc027d228013e913009f199804f8cc8027bae8013dd74009e8e6004f4730027983e013cc1f009e040004f0200027756c013bab6009da87004ed4340275e6e013af37009d4b5804ea5a80274742013a3a0009cf02804e780c02731100139887009c967004e4b380271a020138d00009c3a6804e1d34027037201381b9009bb2e804dd974026e17601370bb009b579804dabc8026bf3a0135f9d009acf6804d67b4026a900013547f009a74f004d3a70026864c01343260099ebd004cf5e40266fda01337ed0099933004cc99402659520132ca8009938e804c9c7402642f4013217a0098def804c6f7c0262c640131632009885e804c42f402616140130b0900982b6004c15b0025ffd8012ffeb0097d2d004be964025e90c012f4850097754004bbaa0025d1e0012e8ef00971bb004b8dd8025bbc6012dde30096c35804b61ac025a582012d2bf00966a4004b3520025848e012c2450095e48004af23c0256e2a012b71400958d2004ac6900254d38012a69c0095085004a842802536e40129b710094aff804a57f802521000129080009456b004a2b580250aac01285560093fda8049fed4024f4800127a40009378e8049bc74024d34801269a100931fe80498ff4024bcd80125e6a0092c8600496428024a722012539000926f10049378402490f00124878009217780490bb80247b3a0123d9c0091c090048e04402464f0012327800916920048b49002439d60121ce80090bd000485e80024242201212110090646004832300240e2e012071700900ce80480674023f86e011fc37008f6198047b0cc023cddc011e6ed008f0aa80478554023b768011dbb3008eb1080475884023a154011d0aa008e5a080472d000238124011c092008dd950046eca80236bcc011b5e6008d8338046c19402355e8011aaf3008d2c18046960c0234016011a00a008caae0046556c0231f720118fb7008c53c804629e40230a2c0118516008bfcb0045fe58022e9f201174f9008b5230045a918022ca3a011651d008afe180457f0c022b4c20115a61008aa7d004553e80229f340114f9a008a535804529ac0228a0c01145060089fce0044fe6c02274e80113a740089a8a0044d44c0225fa20112fd100895520044aa900224b18011258c00890250044812802235d20111ae70088ad7004456b8022214a01110a500885aa80442d540220c2401106120088077804403b4021f748010fba40087b398043d9cc021e212010f10900875e68043af34021ccf8010e67c008708880438444021b7f6010dbfa0086b5500435aa8021a2c0010d1600086621004331080218e08010c70400860f38043079c021792c010bc960085b9e0042dcf002163e2010b1f100856638042b31c0214f74010a7ba008515480428aa40213abe0109d5e0084c0d0042606802125ea01092f400846ee80423774021115801088ab00841bc80420de4020fd020107e800083ca90041e548020de240106f1100834f08041a784020bf3e0105f9f0082d2400416920020aad0010556800828338041419c02096380104b1b0082317804118bc02081b201040d90081de48040ef240206db601036db00818f50040c7a402059a80102cd200813dc80409ee40204514010228a0080eac004075600203060010182f008099c80404ce40201c240100e1200804838040241c02007a601003d3007ff64803ffb2001ff3ba00ff9dd007fa64803fd32401fdf8800fefc3007f555003faaa801fcaec00fe576007f02d003f816401fb6e800fdb73007eb32003f599001fa29000fd148007e618003f30c001f8e7a00fc73d007e118803f08c401f79fe00fbcff007dbe8803edf4001f657e00fb2bd007d6e2003eb70c01f517600fa8b8007d1e5003e8f2801f3d9000f9ec8007ccd9803e66cc01f297800f94ba007c7e7003e3f3801f158200f8ac1007c2cd803e166801f00f000f8077007bdbf803dedfc01eed1000f7688007b8ce803dc67401ed95c00f6cae007b3d8803d9ec401ec58200f62c0007aee2803d771401eb1be00f58df007aa01003d500801e9dda00f4eec007a515003d28a801e8a2400f4510007a018003d00c001e761400f3b0a0079892803cc49401e588a00f2c45007939c803c9ce401e44f200f22780078eb8003c75c001e310e00f188600789d4803c4ea401e1dc000f0edf0078505003c282801e0a5800f052c007803b803c01cc01df6d600efb6a0077b36003bd9b001de33200ef19900773ca803b9e5401dc53a00ee29d0076ef9003b77c801db22c00ed9150076a16803b50b401d9ed000ecf680076543803b2a1c01d8b0400ec580007605e803b02f401d77d400ebbea0075b96003adcac01d64c200eb26100756c0003ab60001d519000ea8c800751ec803a8f6401d3e3400e9f180074d2b803a695c01d2b3400e959a0074860003a430001d17d000e8be8007438e003a1c7001d047800e823b0073eaa8039f55401cf13c00e789d00739e58039cf2801cde0200e6f01007351c0039a8e001ccae000e6570007303d003981e401cb74000e5ba00072b6280395b1401ca44000e522000726b9803935cc01c911c00e488c0071f8d0038fc6801c747800e3a3c0071ad28038d69401c620600e310200716200038b0fc01c455200e22a90070ef28038779401c327c00e193e0070a438038521c01c1f6e00e0fb6007058400382c2001c0cc400e066200700d6003806b001bf9be00dfcdf006fc108037e08001be70600df383006f76e8037bb7401bd4a000dea4f006f2dd803796ec01bc21200de108006ee1a003770d001baf2000dd790006e96480374b1401b9cb200dce58006e4e18037270c01b89da00dc4ed006e01e003700f001b773c00dbb9e006db650036db2801b641c00db20e006d6b58036b5ac01b51ca00da8e5006d21d803690ec01b35de00d9aef006cb260036592c01b1a2a00d8d15006c43e003621ec01b07be00d83df006bfa40035fd1c01af56400d7ab2006bb060035d83001ae30800d7184006b6758035b3ac01ac73e00d639f006af9100357c8801ab53200d5a99006aaeb0035575801aa26800d5134006a6608035330401a905a00d482d006a1bf00350df801a7dd200d3ee80069d440034ea2001a6ba800d35d200698ab8034c55c01a597a00d2cbd00694220034a11001a478000d23c00068fa600347d3001a356e00d1ab70068b1d003458e401a238a00d11c50068695003434a801a119a00d08cd006821c003410dc019ff5600cffaa0067d868033ec34019ed3400cf699006790f8033c874019db3000ced98006749e0033a4f0019c95600ce4ab006701200338090019b76e00cdbb70066b9e80335cf4019a58000cd2c0006673b803339dc01993f600cc9fa00662bd003315e801981f800cc0fb0065e420032f20c019703a00cb81c00659d48032cea40195e7a00caf3d006556c8032ab640194c6400ca63200650e3803287180193aee00c9d770064c8600326430019207800c903c00645e600322f300190eb400c875a006417a00320bd0018fd5e00c7ead0063d238031e91c018ec2800c761400638d70031c6b8018da9e00c6d4e00634710031a388018c8fe00c647e006301a003180d0018b7e000c5bf00062bc580315e28018a65a00c532d006275d80313aec018946600c4a3100622fa803117d4018835c00c41ae0061e9f0030f4f801871e400c38f20061a440030d21c018608c00c304400613c780309e38018466e00c23370060f8300307c18018359600c1acb0060b3b803059d8018243e00c121f00606e680303734018133200c09990060298803014c0018018e00c00c5005fe4b002ff254017e80000bf3ff005f7e5802fbf28017d6e000beb6f005f38a002f9c4c017bd2400bde92005ed1c802f68e0017abf400bd5fa005e8d8002f46bc0179acc00bcd66005e49e802f24f40178a0600bc502005e071802f038c01778f600bbc7b005dc31802ee18c017683800bb41c005d7eb002ebf5801756fc00bab7d005d3bb002e9dd401746aa00ba355005cf8c002e7c60017359000b9ac8005cb4c802e5a6001724a800b9254005c70c002e385801713e200b89f1005c2f3802e179c017036e00b81b7005bed0002df67c016f2e000b7970005bab6002dd5b0016e27600b713b005b67f802db3fc016d1ce00b68e7005b251802d928c016c0ac00b6056005ae10002d7080016afcc00b57e5005a9e8002d4f400169f8600b4fc2005a5d4802d2ea40168ee000b4770005a1a9002d0d480167e8800b3f440059d9b802cecdc0166e3200b37180059986802ccc340165e0e00b2f070059570802cab800164d6400b26b1005913a802c89d00163ccc00b1e650058d1f802c68fc0162c6600b16330058914802c48a40161c3800b0e1c0058506002c28300160c0800b060400580f1002c0788015fbac00afdd60057ce6802be730015ebac00af5d500578d5002bc6a8015db7c00aedbe00574e4002ba720015cb3c00ae59e00570c4002b8620015bb0400add820056cc2002b6610015aae600ad57300568b2802b45900159a6c00acd36005648c802b24640158a2600ac5130056079802b03cc01579b200abcd90055c79802ae3cc015699200ab4c90055473802aa398015499e00aa4cf005505c002a82e0015395200a9ca90054c58802a62c0015298c00a94c60054878802a43c4015199a00a8ccc0054478802a23c401509de00a84ef0054070002a0380014f9d400a7ce90053c830029e418014e9da00a74ed005387f8029c3fc014da3a00a6d1c005348b8029a45c014ca7600a653b00530b4802985a4014ba9000a5d480052cbe802965f4014ab4400a55a100528ed002947640149bca00a4de5005250c002928580148c6000a46300052112802908940147ca400a3e520051d380028e9c00146d2c00a369500519600028cafc0145dae00a2ed700515870028ac380144e5600a272b00511b580288dac0143f1e00a1f8e0050dd980286ecc0142f9800a17cc00509ea00284f50014206e00a1036005062c00283160014112400a0891005025080281280014017e00a00bf004fe808027f404013f208009f904004fa9b0027d4d8013e2a4009f151004f6ce8027b670013d3d0009e9e7004f315002798a0013c43c009e21e004ef1e802778f4013b488009da44004eb4d00275a68013a592009d2c8004e76f80273b7c0139634009cb1a004e3b080271d840138726009c393004dfe48026ff2001377b8009bbdc004dc080026e0400136852009b429004d8338026c19c0135940009aca0004d46b0026a35801349e4009a4f2004d099002684c40133afe0099d7e004ccd8802666c40132bf600995fb004c91c002648e00131cfc0098e7e004c55c00262adc0130dec00986f6004c19980260cc4012fede0097f6f004bdcf0025ee78012efda00977ec004b8390025c1c4012d9ac0096cd6004b49f0025a4f8012cb2c0096595004b0dd002586e8012bc000095e00004ad2e00256970012add200956e9004a98700254c380129ed00094f67004a5d100252e8801290040094802004a23100251188012818a00940c50049e848024f42401272ce00939660049aeb0024d7580126438009321c004973e8024b9f401255d80092aeb00493a500249d28012475000923a70048ffe00247ff001238f40091c7a0048c7e002463f00122aa6009155300488cc002446600121bf80090dfc004852f002429780120da800906d300481a480240d24011ff20008ff900047dee0023ef64011f0ea008f8750047a6d8023d36c011e28e008f14700476d50023b6a8011d438008ea1c004732f00239978011c598008e2cc0046fa180237d0c011b75a008dbad0046c080023603c011a8ea008d4750046866802343340119a3a008cd1b00464b9002325c80118b76008c5bb0046114002308a00117d3a008be9d0045d8c0022ec5c0116f24008b79100459f08022cf8001160c4008b06200456730022b39401152c4008a96200452ee0022977001144c6008a2630044f6680227b34011367e0089b3f0044bf480225fa401128d20089469004487b802243dc0111aee0088d7700444ff802227fc0110cfe008867f004418800220c40010ff6e0087fb70043e1c0021f0e0010f1b200878d90043aa98021d54c010e3a200871d1004372f8021b97c010d58a0086ac500433a400219d1c010c7e200863f1004305100218288010ba500085d280042cd300216698010ac720085639004294c80214a600109ea60084f530042435802121ac01089e600844f300420b40021059c0107baa0083dd30041d318020e98c0106dd000836e800419b50020cda40105fe80082ff4004164a0020b2500105246008292300412e280209714010449000822480040f7700207bb801037120081b890040c0e0020606c01029b000814d700408b7002045b80101c240080e12004056f00202b780100ef8008077c004020300201018010015400800aa003fe99001ff4c400ff3ca007f9e5003fb42001fda0c00fe682007f341003f80a001fc05000fd986007ecc3003f4b8001fa5c000fcc78007e63c003f178001f8bbc00fbf36007df9b003ec69001f634400fab16007d58a003e914001f48a000f9d82007cec0003e5c3801f2e1c00f90c8007c864003e283001f141800f838c007c1c5003df47001efa3800f7642007bb21003dbf0001edf7400f692a007b495003d8a1001ec50800f5c02007ae00003d566801eab3400f4f56007a7ab003d23a801e91d400f4258007a12c003cefa001e77d000f353a0079a9d003cbb1001e5d8800f2856007942b003c879801e43c800f1ada0078d6d003c52f001e297800f0e4e0078727003c1ef001e0f7800f0118007808c003bea8001df54000ef43e0077a1f003bb7d801ddbec00ee7ea00773f5003b856001dc2b000edb040076d82003b519001da8c800ecdd600766ea003b1d3001d8e9800ec116007608b003ae99001d74c800eb4100075a08003ab73001d5b9000ea7cc00753e6003a84e001d426c00e9ab00074d58003a51e801d28f400e8e520074729003a1fe801d0ff400e7b520073da90039d44801cea2400e6ec600737620039a2a801cd15400e629000731480039719801cb8c800e561a0072b0b00393f7801c9fb800e49fe00724fe00390d9801c86cc00e3d4c0071ea60038dbf001c6df800e30d000718680038aae001c557000e2438007121c0038779801c3bcc00e17d60070beb003846e001c237000e0b6600705b30038141801c0a0800dfea6006ff530037e22801bf11000df2a6006f9530037b25801bd92c00de690006f3480037813801bc09400dd9f2006ecf80037506001ba83000dcde8006e6f400371f1001b8f8800dc1be006e0df0036edf801b76fc00db57c006dabe0036bd0801b5e8400da920006d49000368bf801b45fc00d9d0a006ce8500365b1001b2d8800d90d4006c86a00362bb001b15d800d84f8006c27c0035fb6001afdb000d78cc006bc660035caf801ae57c00d6cfc006b67e00359ae001acd7000d60c8006b06400356bf801ab5fc00d5506006aa8300353b0801a9d8400d48da006a46d00350c6801a863400d3d220069e910034ddd001a6ee800d315400698aa0034add801a56e800d258400692c200347ec001a3f5c00d19ac0068cd500344f6001a27ac00d0dbe00686df00341ed001a0f6800d01e200680f00033f050019f82800cf6440067b210033c258019e12800ceaa60067553003392e0019c97000cdede0066f6e00336490019b24800cd35200669a9003336e80199b7400cc7f200663f8003307d801983ec00cbc280065e140032d9880196cc400cb0a000658500032aaa0019554c00ca4ae006525700327bd00193de800c994c0064ca600324d9001926c800c8d6e00646b700321e000190f0000c81fa00640fd0031f0d8018f86c00c764e0063b260031c278018e13c00c6ab8006355c00319378018c9bc00c5f180062f8c00316578018b2b400c53b200629d9003138300189c1800c4856006242b00310a40018852000c3cd00061e670030dcd80186e6c00c318c00618c50030afb001857d800c25fc00612fd0030819801840cc00c1ac20060d61003054d00182a6800c0f6200607b10030278801813c400c042a0060214002ffa60017fd2c00bf904005fc81002fcce8017e67400beda8005f6d4002f9ed8017cf6c00be242005f120002f73f0017b9f800bd75e005ebae002f46a8017a35400bcc18005e60c002f02c0017815c00bbb06005dd83002ed5c80176ae400baff2005d7f9002ea9a801754d000ba4f2005d279002e7e900173f4800b9a0e005cd06002e5278017293400b8f2c005c796002e2650017132800b83be005c1df002df968016fcb400b78ea005bc75002dcd68016e6b400b6de6005b6f3002da030016d01800b62cc005b165002d7410016ba0800b5776005abbb002d4738016a39c00b4c62005a630002d1bf00168df800b4180005a0c0002ceef8016777800b36360059b1a002cc338016619c00b2b4a00595a5002c98000164c0000b20880059044002c6ce0016367000b15e20058af1002c41f801620f800b0b020058581002c15d00160ae400b000c0058005002bea88015f54000af54e0057aa7002bc050015e02800aeaca0057565002b9638015cb1c00ae04e0057026002b6b70015b5b800ad5860056ac2002b40b0015a05800aca9c005654e002b14d80158a6c00abfe40055ff2002aeb30015759400ab5860055ac2002ac18801560c400aaade005556f002a95c00154ae000aa0080055004002a6b30015359800a95a00054ad0002a40b0015205800a8a7a005453d002a16280150b1400a8054005402a0029ec18014f60c00a75e00053af00029c160014e0ac00a6b1c005358e002997c8014cbe000a6080005304000296b98014b5cc00a55c40052ae2002941d8014a0ec00a4b6000525b0002918e80148c7400a411a005208d0028ef7001477b800a36940051b4a0028c57001462b800a2c14005160900289c600144e3000a2224005111100287308014398000a17680050bb3002848c8014246400a0d12005068900282088014104000a02c400501620027f6c8013fb64009f8a0004fc500027ce30013e718009ee8a004f7450027a550013d2a8009e418004f20c00277d18013be8c009da16004ed0b00275448013aa24009cfb6004e7db00272aa00139550009c5c0004e2e0002702c0013815c009bb76004ddbb0026d9800136cc0009b15a004d8ad0026b1000135880009a736004d39b0026890001344800099d00004ce80002660800133040009935c004c9ae002638e00131c700098968004c4b400261240013091c0097fbc004bfde0025eb78012f5bc00975ca004bae50025c320012e1900096bde004b5ee00259bb0012cdd800961ea004b0f500257418012ba0c00957e8004abf400254be8012a5f00094dea004a6f400250ee801287740093ebc0049f5e0024e640012731c009349e0049a4f0024bf300125f980092aea0049575002497e00124bf0009213e004909f00247100012387800917740048bba00244a1801225080090daa00486d400242308012118400903d400481ea0023fca0011fe4c008fa740047d3a0023d718011eb84008f12000478900023b140011d8a0008e77200473b900238a30011c514008ddc40046ee2002363a8011b1d0008d4540046a2a00233eb00119f58008cab00046558002318400118c20008c15400460aa0022f14001178a0008b79a0045bcd0022caf8011657c008ae0600457030022a4e00115270008a470004523800227e980113f4c0089ae40044d72002257e00112be8008912c004489600223100011188000887b000443d800220bd001105e80087e400043f200021e658010f32c00874ce0043a670021c090010e0480086b6000435b0002199a0010ccd000861ba00430dd00217480010ba4000858a60042c53002150e0010a8700084f7a00427bd00212ab0010955000845ec00422f60021053001082980083c920041e480020e0080107004008336200419b00020bad00105d680082a020041501002095380104a9c00820b6004105a00206fa801037d400817060040b83002049a001024d00080dfc00406fd0020256801012b400804c80040264002000480100020007fb8e003fdc7001fdc6000fee28007f266003f933001fb7b000fdbd8007e9a4003f4d2001f934000fc9a0007e044003f022001f6f1000fb788007d764003ebb2001f4b5800fa5a8007ce44003e722001f271800f938c007c54c003e2a6001f043000f8218007bcb0003de58001ee1c000f70e0007b3ea003d9f5001ebdd800f5eec007ab1a003d58c001e9a0800f4d04007a214003d10a001e76a000f3b50007991e003cc8f001e52b800f295c0079030003c818001e2f4800f17a00078750003c3a5001e0bc800f05e00077e9a003bf4c001de77800ef3bc0077550003baa8001dc38800ee1c40076c72003b638001da0d800ed06c00763e2003b1f1001d7eb800ebf5c0075b34003ad99001d5c1800eae0c00752a2003a950001d391800e9c8c00749d0003a4e7001d145000e8a2800740bc003a05d001cf11800e788c00738000039c00001cced000e67680072f7200397b9001cad0800e568400726e20039371001c8a3800e451c0071e480038f24001c684800e342400715c20038ae1001c455800e22ac0070ce0003866d001c22a000e1150007046e0038237001c007000e0038006fbf60037dfb001bddd800deeec006f35800379ac001bbce000dde70006eaee0037576001b9ab800dcd5c006e258003712b001b78c000dbc60006d9fa0036cfd001b568800dab44006d18e00368c7001b348800d9a44006c90a0036485001b135000d89a8006c0b6003605b001af29800d794c006b86a0035c35001ad14800d68a0006b01a003580c001aaff000d57f4006a814003540a001a8ef000d47780069f960034fcb001a6d8000d36c0006973e0034b9f001a4bc800d25e40068ef6003477b001a2b2000d159000686a0003434f001a0a8800d05400067e860033f430019e9c000cf4e000676ba0033b5d0019ca5800ce52c0066eb6003375a0019aa2000cd510006668a00333450019890000cc4800065e3a0032f1d001968e000cb46c00656060032b020019482000ca40c0064dde00326ef001926a800c9354006459400322ca0019066000c83300063d8a0031ec50018e70800c738400635f00031af80018c78800c63c00062dfe00316ff0018a93800c549c006262400313120018886000c442c0061e7a0030f3d0018697000c34b8006164c0030b26001848d000c24640060e50003072800182a7000c1538006069a003034d00180b3800c0598005ff00002ff800017ec2800bf614005f728002fb930017cca800be654005ef4a002f7a40017ada800bd6d4005e78a002f3c500178e1800bc70c005dfd4002efea0017708800bb840005d854002ec290017515800ba8ac005d058002e82c0017325800b992c005c8d6002e46b001713b000b89d8005c104002e0820016f46000b7a30005b96e002dcb60016d6d000b6b68005b1e2002d8f10016b7c800b5be4005aa48002d52400169a8800b4d44005a290002d14800167c6800b3e340059b18002cd8b00165d2800b2e940059388002c9c400163f3000b1f980058bea002c5f50016202000b10100058452002c2290016020000b01000057cc2002be610015e3b000af1d8005755a002baad0015c61800ae30c0056dda002b6ed0015a91000ad4840056680002b33f00158b3800ac59c0055f2e002af9600156db800ab6d800557cc002abe60015501000aa8080055052002a8290015329800a994c005490c002a4860015159000a8ac80054182002a0c00014f73800a7b9c0053a300029d170014da6800a6d34005330c00299860014be5800a5f280052bf400295fa0014a0f800a507c00524a000292500014847800a423c0051d840028ec20014676000a33a800516120028b0900144a0800a25040050ee2002877100142d3000a169400507ce00283e6001410b000a0858005007a002803c0013f2c8009f964004f91c0027c8d0013d6a8009eb54004f23000279180013ba30009dd18004eae6002757300139d58009cea8004e39e00271cf00138138009c098004dcd60026e6b00136558009b2a8004d5e20026af000134990009a4c8004cef4002677a00132df800996f8004c7f400263fa001312000098900004c134002609a0012f6380097b1c004b9ee0025cf70012d9880096cc4004b2f8002597c0012bf480095fa4004ac58002562c0012a34000951a0004a59200252c90012893000944980049ef80024f7c00126f080093784004984a0024c25001253b000929d8004918800248c4001238d00091c5c0048ac6002456200121dd80090eec00484120024208001202b000901580047d560023eab0011e7d0008f3e800476c40023b620011cd80008e6c0004700600238030011b1d8008d8ec0046910002348800119770008cbb8004628a002314500117ce0008be700045bd00022de800116228008b114004554a0022aa500114740008a39c0044e76002273900112d28008969400447c200223e0001112880088944004417400220ba0010f8a80087c540043ac80021d630010de100086f0800434460021a230010c3c000861e00042daa00216d50010a99800854c8004274a00213a5001090a0008485000420ca0021065001075a00083ad00041a5c0020d2e00105c480082e2400413ee00209f7001042f0008216c0040daa00206d40010298800814c40040720002039000101030008081400400ea0020075000ff720007fb90003fad0001fd68000fdeb0007ef58003f474001fa3a000fc5c8007e2e4003ee42001f721000fac60007d62c003e81a001f40d000f9370007c9b8003e1da001f0ec000f7ae8007bd74003db84001edc1000f61a0007b0d0003d52c001ea96000f4868007a430003cef0001e778000f2fe000797f0003c8ee001e475000f17b00078bd8003c2dc001e16c000efed00077f68003bc98001de4b000ee6400077320003b684001db42000ecda000766d0003b062001d831000eb5680075ab4003aa4a001d525000e9e100074f04003a47a001d23b000e852000742900039e64001cf32000e6d5800736ac0039866001cc33000e54d00072a68003924c001c924000e3d300071e980038c36001c61a000e256000712b00038656001c32b000e0dd000706e40038070001c038000df658006fb2c0037a9c001bd4e000ddf20006ef9000374e0001ba70000dc7c0006e3e00036f04001b781000db050006d8280036920001b490000d9928006cc900036342001b1a0000d81d8006c0ec0035d9e001aecf000d6aa8006b55400357c2001abe1000d5330006a99800351e2001a8f1000d3c080069e040034c1e001a60f000d24c800692600034656001a32b000d0e40006871c00340b6001a05b000cf7400067ba00033b120019d89000ce14800670a400335980019acc000cca8800665440032fcc00197e6000cb36000659b00032a080019504000c9cd00064e68003249e001924e000c877000643b80031f120018f89000c7200006390000319de0018cef000c5c480062e2400314400018a20000c459800622cc0030e9a001874c000c2f7000617b400309200018490000c19700060cb400303c800181e4000c03f000601f8002fe460017f22000bee30005f718002f8be0017c5f000bd818005ec0c002f37600179bb000bc348005e1a0002ee2e0017717000badf8005d6f8002e8c20017461000b9880005cc40002e36600171b3000b8290005c148002dde60016ef1000b6d98005b6c8002d8ac0016c56000b5828005ac14002d35800169ac000b4378005a1bc002ce520016729000b2ef80059778002c95e00164af000b1aa80058d50002c438001621c000b06a00058350002bf0c0015f86000af1d000578e8002b9e80015cf4000addd00056ee8002b4e60015a73000ac9a000564d0002afce00157e7000ab4880055a44002aa720015538000a9f000054f7c002a55600152ab000a8bc800545e4002a076001503a000a77480053ba40029b700014db8000a639000531c800296500014b28000a4f380052798002916400148b2000a3b380051d9c0028c3c001461d000a26b00051358002874400143a2000a12b00050958002820a00141050009ff08004ff840027d300013e980009eae8004f57400278580013c2c0009d760004ebac002735600139ab0009c350004e1a40026e6800137330009afe8004d7f4002697e00134bf00099c50004ce280026494001324a000988a0004c4500025fd20012fe9000975e0004baec0025b160012d8a000962b8004b15c00256640012b3200094fa0004a7d0002515200128a900093c180049e0c0024cde001266f00092ac8004956400248640012432000917d80048bec00243a600121d3000904e800482740023ec80011f640008f17800478bc0023a140011d0a0008def80046f7c002355e0011aaf0008cce0004667000230d200118690008bab80045d5c0022c6800116340008a868004543400227d600113eb000896180044b08002236a00111b50008844800442240021ea80010f54000871b800438dc0021a2e0010d1700085fa00042fd000215b80010adb00084eb8004275c0021132001089900083bd00041de80020cce001066700082a100041508002087c001043e000819080040c840020424001021200080738004039c001ffb8000ffdc0007f5e0003faf0001fb38000fd9c0007e450003f228001f6c2000fb600007d1b8003e8dc001f248000f9240007c020003e010001edf4000f6fa0007af18003d78c001e9b0000f4d800079e48003cf24001e544000f2a200078c68003c630001e0f8000f07c00077b20003bd8c001dcba000ee5d00076a30003b518001d876000ec3b00075968003acb4001d438000ea1b00074850003a428001d012000e809000738280039c14001cc10000e608000727e800393f4001c7e4000e3f2000716e80038b70001c3be000e1df00070738003839c001bfc0000dfe00006f6e80037b74001bb9e000ddcf0006e6100037308001b77c000dbbd0006d5b80036adc001b354000d9aa0006c5e800362f4001af66000d7b30006b5c80035ae4001ab7c000d5be0006a5b000352d8001a770000d3b8000695e00034aec001a35a000d1ac0006859800342cc0019f4a000cfa5000675580033aac0019b4e000cda60006652000332880019756000cbaa000655d80032aec0019350000c9a8000645c000322dc0018f7e000c7bf000635e80031af40018b80000c5bf00062620003131000187b4000c3da000617080030b8400183ea000c1f5000607d800303ec0017ffe000bfff0005f900002fc7c0017c44000be220005e9d0002f4e8001788c000bc460005da70002ed3800174de000ba6f0005cc00002e6000017138000b89c0005be00002df000016d96000b6cb0005af38002d79c00169f4000b4f90005a0c0002d060001665e000b32f00059248002c92400162b4000b15a00058380002c1bc0015ef8000af7c000574c0002ba600015b66000adb300056640002b32000157c0000abe0000557d0002abe80015434000aa1a000549e8002a4f400150aa000a85500053b680029db40014d2c000a69500052d4000296a00014990000a4c800051f500028fa80014634000a31a0005115800288ac00142b0000a1580005037800281b80013f120009f890004f5800027ac00013bae0009dd70004e76800273b400138260009c130004da200026d1000134ea0009a750004cd6000266b0001318e00098c50004bf680025fb40012e4a00097250004b25000259240012afc000957e0004a520002529000127a400093d1000498100024c080012458000922b00048af00024578001213e000909f00047e080023f040011df40008efa0004715000238a40011a8e0008d47000464a8002325000117800008bc0000457f80022bfc00114760008a3b00044ae800225740011112000888900043e780021f340010df800086fc000431e000218f00010aec0008576000425f800212fc0010814000840a00041a280020d1000104f0000827800040df800206fc00101e800080f4000401b800200dc000fee80007f740003f5b0001fad8000fbf40007dfa0003e9b8001f4d4000f8f00007c780003dd78001eebc000f5ec0007af60003d1d8001e8ec000f30800079840003c678001e33c000f01000078080003ba98001dd48000ed2a00076950003aee0001d76c000ea56000752b0003a380001d1b8000e78000073c000039808001cc04000e49a000724c00038c38001c61c000e19800070cb000380f0001c074000ded40006f6a00037628001bb10000dc260006e1200036ae8001b574000d9600006caf00035ff8001affc000d6d80006b6c00035598001aac8000d3e400069f100034a08001a504000d11c000688c00033f480019fa4000ce880006744000334780019a38000cbd000065e80003299800194cc000c902000648100031ef80018f7c000c66e0006337000314700018a38000c3f600061fa00030ab80018558000c16400060b2000300700018038000beb80005f5b0002f5500017aa8000bc020005e010002ea680017534000b9500005ca80002e0200017010000b6c60005b630002d5c80016ae0000b4180005a0c0002cb9000165c8000b18800058c40002c0d8001606c000aef6000577b0002b6b00015b58000ac7000056380002ace80015674000aa0c00055050002a36800151b0000a7b200053d9000299e00014cf0000a54c00052a5000290680014830000a2fc000517e000287280014394000a0aa000505500027e080013f040009e480004f24000274b80013a5c0009bf00004df800026a88001354400099680004cb4000260b0001305800097100004b88000257a80012bd400094be0004a5e00024ed8001276c00092b0000495800024698001234c000908e000484600023d980011ec80008e38000471b000234500011a280008c0c000460500022bf800115f800089e200044f1000222d0001116800087ac00043d600021a580010d2c000858200042c1000212480010924000837400041ba000209a800104d4000815a00040ad0002010000100800007f3c0003f9e0001f898000fc4c0007d2a0003e950001f098000f84c0007b0a0003d850001e7f8000f3f800078f40003c790001dfc8000efe400077020003b810001d800000ec00000750a0003a840001d010000e80800072f4000397a0001c7f0000e3f800070fc000387d0001bfa0000dfd00006ee400037720001b7f8000dbf80006d0e00036860001b068000d8340006b0800035840001a898000d44c000692c00034960001a140000d0a0000674600033a3000199a8000ccd4000658a00032c5000192c8000c96400063a400031d200018ae0000c57000061ce00030e700018378000c1b8000600e000300700017c98000be4c0005e300002f1800017548000baa40005c5a0002e2d00016da8000b6d40005a840002d4200016658000b32c00058b80002c5b00015f88000afc400056fc0002b7d00015888000ac44000553c0002a9e00015158000a8a8000537c00029be00014b08000a58400051d600028eb000143f0000a1f80005022000281100013d580009eac0004e78000273c000136a80009b540004cdc000266e00013078000983c0004b4000025a000012a20000951000049ba00024dc00012418000920c0004832000241900011dd80008eec00046be000235f000117b00008bd4000451a000228c00011140000889c000439800021cc00010b38000859c000420a000210500010518000828c000408a00020450000ff600007fac0003f120001f890000f9480007ca40003da80001ed30000f3c800079e40003c380001e1c0000ee38000771c0003aea0001d750000e8c00007460000396a0001cb40000e2d00007168000380e0001c060000ddb80006ed800036a60001b530000d7c80006be400035460001aa30000d238000691c00033f600019fb0000cd20000669000032ac00019560000c8100006408000316800018b30000c2f8000617c0003016000180a0000be080005f000002ed8000176b0000b9200005c900002d9a00016cd0000b4180005a0c0002c8400016420000afa800057d40002b5000015a80000aad8000556c0002a2600015120000a6700005338000290600014830000a18800050c400027ce00013e700009d280004e9400026c00001360000098c80004c6400025a200012d1000094580004a2c0002494000124a00009038000481c000238a00011c500008be800045f400022860001143000087f800043fc000216e00010b7000083c800041e4000208800010440000803000040180001f860000fc200007c180003e0c0001e940000f4a000078600003c300001d9c0000ece000074500003a280001ca80000e54000070b800038580001ba60000dd200006ce0000366c0001abe0000d5e0000695000034a800019ea0000cf5000065d800032ec000190a0000c85000062800003140000182c0000c1600005f180002f8c00017520000ba900005bc00002de000016840000b42000058400002c2000015980000acc000054c00002a6000014d40000a6a000051d000028e8000140c0000a0600004ec80002764000134e00009a600004ba800025d400012860000943000048b0000245400011c800008e4000045d800022ec000111c000088e000042e80002174000105e000082f0000405000020280000fbe00007df00003db80001edc0000f08000078400003ad00001d680000e640000732000038200001c100000da600006d3000035600001ab00000d0c0000686000032f000019740000c66000063200003040000181c0000bba00005dd00002d9800016cc0000b1e000058f00002b4000015a00000a7e000053e000028e8000147400009f200004f8000026b00001358000096400004b200002450000122400008d200004690000222800011140000848000042400002018000100c00007c600003e300001e480000f20000074e00003a600001c480000e2400006d2000036900001a500000d2800006700000338000018900000c4800005f000002f8000016d00000b68000057e00002bf000015300000a9800005240000292000013a800009d400004c6000026300001238000091c000046c0000236000010f80000878000040e000020600000f7800007b800003b400001da00000e500000728000036e00001b700000d0000006800000316000018a00000be000005f000002c4000016200000aa0000055000002880000144000009a000004d00000240000011f00000868000043400001f400000fa0000076000003b000001be00000df00000678000033c000018c00000c6000005b800002dc000015c00000ae00000518000028c000012c000009600000430000021800000fa000007d0000038800001c000000d20000069000002e8000017400000a6000005300000258000012c00000840000042000001d000000e8000006800000340000015000000a800000400000020000000c0000006000000240000012000000600000030000000a000000500000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+118)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8384203dccca80f62e9503d4a7300f4252903cc7ef80f21b7603c45a240f0123803bc328c0ee07eb03b411040ebff3c03abe61c0e9f42d03a3bf380e7eb5a039b9d040e5e2860393791c0e3d96f038b54ec0e1cfba038329ac0dfc6e7037b09d40ddbe2d0372e3580dbb423036abdcc0d9ab2703629cdc0d7a286035a76180d5998b035254040d390c3034a30400d1881703420f2c0cf7fab0339efbc0cd772e0331c9380cb6e190329a7080c964f3032183180c75d29031964b00c554d6031141fc0c34b6703091d040c143470300fcdc0bf3b9502f8e0200bd340502f0c3980bb2d6502e8a2e80b924f702e086840b71e1002d867940b5168902d04b340b30f9202c8307c0b1080d02c00e9c0aefff002b7f2480acf99102afda7c0aaf29f02a7bb380a8eb0e029fa1900a6e4eb029781f80a4dd9e028f6a680a2d7aa028750f00a0d0ca027f384409ecb880277215409cc519026f08ec09abec30266eff8098b85f025ed5e8096b2a80256c054094ad95024ead14092a8350246930c090a2af023e801808e9d21023667b008c980c022e55d408a92ce022644b40888e1b021e322408689e602161a28084847b020e086c0827ec60205f5e00807aea01fde1a807e769101f5d0c007c720301edc1b807a6ee701e5b4f40786b1101dda76007667d001d5991007463b901cd88400725fea01c5755c0705bf201bd68e806e589501b55c2c06c564101ad54f406a53d001a54500068501a019d3b6c0664d08019532c40644c2b018d2bbc0624a19018525a00604943017d217405e47c601751d0805c46f9016d183005a4571016514180584403015d0ddc05643840155088c05441ca014d07ac052413b014503980504161013d06dc04e41700135079804c41f9012d0a1004a431b012512a80484509011d170804645a5011518dc04446ad010d20b004248b801052b140404c0c00fd350403e4f3900f541fc03c528a00ed518403a55ec00e55ed403859c100dd6d080365dbc00d5839c034630b00cd97e803268d800c5b1e80306f8f00bdcd1402e76bb00b5e19802c7b6500adf9fc02a826100a618600288a4f009e3c2402693b600965d580249bd1008e8338022a5e10086af88020b098007ed9d001ebc7d007706b401cc708006f392c01ad52f006770b0018e3e4005fad6c016f3440057ef1401504bb00503aa401317d2004887200112bf30040dddc00f429e0039386000d5a4400319cbc00b7561002a0d8000993a9002290bc007b630001b2788005de9c0013c260003ffe5000c31b40021488000456b40000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1.table43]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
