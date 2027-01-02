import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Anchor the sieve at the largest prime u in (y,x+y]. Every prime in (y,u] gives a distinct
offset i < x. For each small p, the nonzero class u mod p is forbidden:
u-i is too large to equal p. Branch over these classes, stopping as soon as
the surviving set is small enough. Neither endpoint needs to be prime. Only y ≥ 31 is required.

A mask stores one base-1024 digit per offset. Intersection is bitwise AND,
and reduction modulo 1023 counts the survivors exactly since 600 < 1023.
The first three moduli split each bound into eight independent checks.
The geometric series masks are checked against the digit-by-digit definition.
-/

namespace Translate
open Finset
def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (pack f n <<< 10) + (f n).toNat

def masks (p : ℕ) : List ℕ :=
  (List.range (p-1)).map fun j => pack (fun i => decide (i % p ≠ j+1)) 600

def search (bound : ℕ) : List (List ℕ) → ℕ → Bool
  | [], b => decide (b % 1023 ≤ bound)
  | ms :: rest, b => decide (b % 1023 ≤ bound) ||
    ms.all (fun a => search bound rest (b &&& a))

def ps : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]
def good (x bound : ℕ) := search bound (ps.map masks) (pack (fun i => decide (i < x)) 600)

lemma pack_and (f g : ℕ → Bool) (n : ℕ) :
    pack f n &&& pack g n = pack (fun i => f i && g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    have aux (b : Bool) : b.toNat < 2 ^ 10 := by cases b <;> decide
    rw [Nat.shiftLeft_add_eq_or_of_lt (aux _), Nat.shiftLeft_add_eq_or_of_lt (aux _),
      Nat.shiftLeft_add_eq_or_of_lt (aux _), ← ih]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : 10 ≤ i
    · have h0 (b : Bool) : b.toNat.testBit i = false := by
        exact Nat.testBit_lt_two_pow ((aux b).trans_le (Nat.pow_le_pow_right (by decide) h))
      simp only [Nat.testBit_and, Nat.testBit_or, h0, Bool.or_false, Nat.shiftLeft_and_distrib]
    · simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, h]
      cases f n <;> cases g n <;> simp

lemma count_pack (f : ℕ → Bool) (n : ℕ) (hn : n < 1023) :
    pack f n % 1023 = ((range n).filter (fun i => f i = true)).card := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    specialize ih (by omega)
    rw [pack, Nat.shiftLeft_eq, Nat.add_mod, Nat.mul_mod, ih]
    have hc := card_filter_le (range n) (fun i => f i = true)
    rw [card_range] at hc
    rw [range_add_one, filter_insert]
    cases he : f n <;> simp [he, Nat.mod_eq_of_lt (by omega : ((range n).filter (fun i => f i = true)).card < 1023)]
    all_goals omega

lemma sound (S : Finset ℕ) (u b : ℕ) (L : List ℕ)
    (hu : 31 < u)
    (hs : ∀ i ∈ S, i < 600 ∧ 31 < u-i ∧ (u-i).Prime)
    (h0 : u.Prime) (hl : ∀ p ∈ L, 1 < p ∧ p ≤ 31)
    (f : ℕ → Bool) (hf : ∀ i ∈ S, f i = true)
    (ok : search b (L.map masks) (pack f 600) = true) : S.card ≤ b := by
  induction L generalizing f with
  | nil =>
    simp only [List.map_nil,search,decide_eq_true_eq,count_pack f 600 (by decide)] at ok
    exact le_trans (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_range.mpr (hs i hi).1, hf i hi⟩) ok
  | cons p L ih =>
    rw [List.map_cons, search, Bool.or_eq_true] at ok
    rcases ok with ok | ok
    · rw [decide_eq_true_eq, count_pack f 600 (by decide)] at ok
      exact le_trans (card_le_card fun i hi => mem_filter.mpr
        ⟨mem_range.mpr (hs i hi).1, hf i hi⟩) ok
    obtain ⟨hp,hp'⟩ := hl p (by simp)
    have hne : u % p ≠ 0 := by
      intro h
      rcases h0.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
    let g (i : ℕ) := decide (i % p ≠ u % p)
    have mem : pack g 600 ∈ masks p := by
      have ht := Nat.mod_lt u (by omega : 0 < p)
      refine List.mem_map.mpr ⟨u % p - 1, List.mem_range.mpr (by omega), ?_⟩
      rw [Nat.sub_add_cancel (by omega : 1 ≤ u % p)]
    have hk := List.all_eq_true.mp ok _ mem
    simp only [pack_and] at hk
    refine ih (fun q hq => hl q (by simp [hq])) _ ?_ hk
    intro i hi
    obtain ⟨hi',hiu,hprime⟩ := hs i hi
    simp only [hf i hi, Bool.true_and, g, decide_eq_true_eq]
    intro he
    have hd := (Nat.modEq_iff_dvd' (by omega : i ≤ u)).mp he
    rcases hprime.eq_one_or_self_of_dvd p hd with h|h <;> omega

lemma interval {x y w b : ℕ} (h : 450 < x) (hxy : 31 ≤ y)
    (hx : x ≤ w) (hw : w ≤ 600) (hb : b ≤ x.primeCounting) (ok : good w b = true) :
    (x+y).primeCounting ≤ x.primeCounting + y.primeCounting := by
  let T := (x+y).primesLE \ y.primesLE
  have sub : y.primesLE ⊆ (x+y).primesLE := fun i hi => by
    rw [Nat.mem_primesLE] at hi ⊢
    exact ⟨by omega,hi.2⟩
  have ct : T.card = (x+y).primeCounting - y.primeCounting := by
    rw [show T = (x+y).primesLE \ y.primesLE from rfl, card_sdiff_of_subset sub,
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
  by_cases he : T = ∅
  · rw [he,card_empty] at ct
    omega
  have hn := nonempty_iff_ne_empty.mpr he
  let u := T.max' hn
  let S := T.image (fun z => u-z)
  have ht (z) (hz : z ∈ T) : y < z ∧ z ≤ x+y ∧ z.Prime := by
    simp only [T,mem_sdiff,Nat.mem_primesLE] at hz
    exact ⟨lt_of_not_ge fun h => hz.2 ⟨h,hz.1.2⟩,hz.1⟩
  obtain ⟨hu1,hu2,hu⟩ := ht u (T.max'_mem hn)
  have hs (i) (hi : i ∈ S) : i < x ∧ 31 < u-i ∧ (u-i).Prime := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hr,hp⟩ := ht z hz
    have hzu : z ≤ u := le_max' T z hz
    rw [Nat.sub_sub_self hzu]
    exact ⟨by omega, by omega,hp⟩
  have count := sound S u b ps (by omega)
    (fun i hi => ⟨by have := (hs i hi).1; omega, (hs i hi).2⟩)
    hu (by decide) (fun i => decide (i < w))
    (fun i hi => decide_eq_true ((hs i hi).1.trans_le hx)) ok
  have eq : S.card = T.card := by
    apply card_image_of_injOn
    intro i hi j hj e
    have hiu : i ≤ u := le_max' T i hi
    have hju : j ≤ u := le_max' T j hj
    dsimp at e
    omega
  rw [eq,ct] at count
  omega

def wipe (p j : ℕ) :=
  let k := (599 - (j+1)) % p
  let count := (599 - (j+1)) / p + 1
  (1024^600 - 1)/1023 - 1024^k * ((1024^(p*count)-1)/(1024^p-1))

def fast (p : ℕ) := (List.range (p-1)).map (wipe p)

def part (x bound i j : ℕ) :=
  search bound ([7,11,13,17,19,23,29,31].map fast)
    (pack (fun t => decide (t < x)) 600 &&& wipe 2 0 &&& wipe 3 i &&& wipe 5 j)

lemma extend (p b m : ℕ) (rest : List (List ℕ))
    (h : ∀ i < p-1, search b rest (m &&& wipe p i) = true) :
    search b (fast p :: rest) m = true := by
  rw [search, Bool.or_eq_true]
  right
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  exact h i (List.mem_range.mp hi)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma prepared : ps.map masks = ps.map fast := by decide +kernel

lemma of_parts {x b : ℕ} (h : ∀ (i : Fin 2) (j : Fin 4), part x b i.val j.val = true) :
    good x b = true := by
  unfold good
  rw [prepared]
  simp only [ps, List.map_cons]
  apply extend
  intro k hk
  have : k = 0 := by omega
  subst k
  apply extend
  intro i hi
  apply extend
  intro j hj
  exact h ⟨i,hi⟩ ⟨j,hj⟩

lemma increase {a b k : ℕ} (h : k ≤ a.primeCounting) (hab : a < b) (hb : b.Prime) :
    k + 1 ≤ b.primeCounting := by
  change k + 1 ≤ Nat.count Nat.Prime (b+1)
  rw [Nat.count_succ, if_pos hb]
  exact Nat.add_le_add_right (h.trans (Nat.monotone_primeCounting' hab)) _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 64000000 in
theorem bound (x y : ℕ) (h : 450 < x) (hi : x ≤ 600) (hxy : 31 ≤ y) :
    (x+y).primeCounting ≤ x.primeCounting + y.primeCounting := by
  have count0 : 87 ≤ Nat.primeCounting 451 := by decide +kernel
  have count1 : 88 ≤ Nat.primeCounting 457 := increase count0 (by decide) (by decide)
  have count2 : 89 ≤ Nat.primeCounting 461 := increase count1 (by decide) (by decide)
  have count3 : 90 ≤ Nat.primeCounting 463 := increase count2 (by decide) (by decide)
  have count4 : 91 ≤ Nat.primeCounting 467 := increase count3 (by decide) (by decide)
  have count5 : 92 ≤ Nat.primeCounting 479 := increase count4 (by decide) (by decide)
  have count6 : 93 ≤ Nat.primeCounting 487 := increase count5 (by decide) (by decide)
  have count7 : 94 ≤ Nat.primeCounting 491 := increase count6 (by decide) (by decide)
  have count8 : 95 ≤ Nat.primeCounting 499 := increase count7 (by decide) (by decide)
  have count9 : 96 ≤ Nat.primeCounting 503 := increase count8 (by decide) (by decide)
  have count10 : 97 ≤ Nat.primeCounting 509 := increase count9 (by decide) (by decide)
  have count11 : 98 ≤ Nat.primeCounting 521 := increase count10 (by decide) (by decide)
  have count12 : 99 ≤ Nat.primeCounting 523 := increase count11 (by decide) (by decide)
  have count13 : 100 ≤ Nat.primeCounting 541 := increase count12 (by decide) (by decide)
  have count14 : 101 ≤ Nat.primeCounting 547 := increase count13 (by decide) (by decide)
  have count15 : 102 ≤ Nat.primeCounting 557 := increase count14 (by decide) (by decide)
  have count16 : 103 ≤ Nat.primeCounting 563 := increase count15 (by decide) (by decide)
  have count17 : 104 ≤ Nat.primeCounting 569 := increase count16 (by decide) (by decide)
  have count18 : 105 ≤ Nat.primeCounting 571 := increase count17 (by decide) (by decide)
  have count19 : 106 ≤ Nat.primeCounting 577 := increase count18 (by decide) (by decide)
  have count20 : 107 ≤ Nat.primeCounting 587 := increase count19 (by decide) (by decide)
  have count21 : 108 ≤ Nat.primeCounting 593 := increase count20 (by decide) (by decide)
  by_cases h10 : x ≤ 520
  · by_cases h5 : x ≤ 486
    · by_cases h2 : x ≤ 462
      · by_cases h1 : x ≤ 460
        · by_cases h0 : x ≤ 456
          · exact interval h hxy h0 (by decide)
              (le_trans count0
                (Nat.monotone_primeCounting h)) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
          exact interval h hxy h1 (by decide)
            (le_trans count1
              (Nat.monotone_primeCounting (Nat.lt_of_not_ge h0))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
        exact interval h hxy h2 (by decide)
          (le_trans count2
            (Nat.monotone_primeCounting (Nat.lt_of_not_ge h1))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      by_cases h4 : x ≤ 478
      · by_cases h3 : x ≤ 466
        · exact interval h hxy h3 (by decide)
            (le_trans count3
              (Nat.monotone_primeCounting (Nat.lt_of_not_ge h2))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
        exact interval h hxy h4 (by decide)
          (le_trans count4
            (Nat.monotone_primeCounting (Nat.lt_of_not_ge h3))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      exact interval h hxy h5 (by decide)
        (le_trans count5
          (Nat.monotone_primeCounting (Nat.lt_of_not_ge h4))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    by_cases h8 : x ≤ 502
    · by_cases h7 : x ≤ 498
      · by_cases h6 : x ≤ 490
        · exact interval h hxy h6 (by decide)
            (le_trans count6
              (Nat.monotone_primeCounting (Nat.lt_of_not_ge h5))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
        exact interval h hxy h7 (by decide)
          (le_trans count7
            (Nat.monotone_primeCounting (Nat.lt_of_not_ge h6))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      exact interval h hxy h8 (by decide)
        (le_trans count8
          (Nat.monotone_primeCounting (Nat.lt_of_not_ge h7))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    by_cases h9 : x ≤ 508
    · exact interval h hxy h9 (by decide)
        (le_trans count9
          (Nat.monotone_primeCounting (Nat.lt_of_not_ge h8))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    exact interval h hxy h10 (by decide)
      (le_trans count10
        (Nat.monotone_primeCounting (Nat.lt_of_not_ge h9))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
  by_cases h16 : x ≤ 568
  · by_cases h13 : x ≤ 546
    · by_cases h12 : x ≤ 540
      · by_cases h11 : x ≤ 522
        · exact interval h hxy h11 (by decide)
            (le_trans count11
              (Nat.monotone_primeCounting (Nat.lt_of_not_ge h10))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
        exact interval h hxy h12 (by decide)
          (le_trans count12
            (Nat.monotone_primeCounting (Nat.lt_of_not_ge h11))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      exact interval h hxy h13 (by decide)
        (le_trans count13
          (Nat.monotone_primeCounting (Nat.lt_of_not_ge h12))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    by_cases h15 : x ≤ 562
    · by_cases h14 : x ≤ 556
      · exact interval h hxy h14 (by decide)
          (le_trans count14
            (Nat.monotone_primeCounting (Nat.lt_of_not_ge h13))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      exact interval h hxy h15 (by decide)
        (le_trans count15
          (Nat.monotone_primeCounting (Nat.lt_of_not_ge h14))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    exact interval h hxy h16 (by decide)
      (le_trans count16
        (Nat.monotone_primeCounting (Nat.lt_of_not_ge h15))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
  by_cases h19 : x ≤ 586
  · by_cases h18 : x ≤ 576
    · by_cases h17 : x ≤ 570
      · exact interval h hxy h17 (by decide)
          (le_trans count17
            (Nat.monotone_primeCounting (Nat.lt_of_not_ge h16))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
      exact interval h hxy h18 (by decide)
        (le_trans count18
          (Nat.monotone_primeCounting (Nat.lt_of_not_ge h17))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    exact interval h hxy h19 (by decide)
      (le_trans count19
        (Nat.monotone_primeCounting (Nat.lt_of_not_ge h18))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
  by_cases h20 : x ≤ 592
  · exact interval h hxy h20 (by decide)
      (le_trans count20
        (Nat.monotone_primeCounting (Nat.lt_of_not_ge h19))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
  exact interval h hxy hi (by decide)
    (le_trans count21
      (Nat.monotone_primeCounting (Nat.lt_of_not_ge h20))) (of_parts (by intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))

end Translate

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro x y h hi _ _ _ hxy _ _ _ _
  exact Translate.bound x y h hi (by nlinarith)

