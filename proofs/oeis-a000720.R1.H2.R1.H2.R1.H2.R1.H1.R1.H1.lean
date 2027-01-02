import OMAReductions.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Anchor the sieve at the largest prime u in (y,x+y]. Every prime in (y,u] gives a distinct
offset i < x. For each small p, the nonzero class u mod p is forbidden:
u-i is too large to equal p. Branch over these classes, stopping as soon as
the surviving set is small enough. Neither endpoint needs to be prime. Only y ≥ 19 is required.

A mask stores one base-512 digit per offset. Intersection is bitwise AND,
and reduction modulo 511 counts the survivors exactly since 450 < 511.
The geometric series masks are checked against the digit-by-digit definition.
-/

namespace Translate
open Finset
def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => (pack f n <<< 9) + (f n).toNat

def masks (p : ℕ) : List ℕ :=
  (List.range (p-1)).map fun j => pack (fun i => decide (i % p ≠ j+1)) 450

def search (bound : ℕ) : List (List ℕ) → ℕ → Bool
  | [], b => decide (b % 511 ≤ bound)
  | ms :: rest, b => decide (b % 511 ≤ bound) ||
    ms.all (fun a => search bound rest (b &&& a))

def ps : List ℕ := [2,3,5,7,11,13,17,19]
def good (x bound : ℕ) := search bound (ps.map masks) (pack (fun i => decide (i < x)) 450)

lemma pack_and (f g : ℕ → Bool) (n : ℕ) :
    pack f n &&& pack g n = pack (fun i => f i && g i) n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack]
    have aux (b : Bool) : b.toNat < 2 ^ 9 := by cases b <;> decide
    rw [Nat.shiftLeft_add_eq_or_of_lt (aux _), Nat.shiftLeft_add_eq_or_of_lt (aux _),
      Nat.shiftLeft_add_eq_or_of_lt (aux _), ← ih]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases h : 9 ≤ i
    · have h0 (b : Bool) : b.toNat.testBit i = false := by
        exact Nat.testBit_lt_two_pow ((aux b).trans_le (Nat.pow_le_pow_right (by decide) h))
      simp only [Nat.testBit_and, Nat.testBit_or, h0, Bool.or_false, Nat.shiftLeft_and_distrib]
    · simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, h]
      cases f n <;> cases g n <;> simp

lemma count_pack (f : ℕ → Bool) (n : ℕ) (hn : n < 511) :
    pack f n % 511 = ((range n).filter (fun i => f i = true)).card := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    specialize ih (by omega)
    rw [pack, Nat.shiftLeft_eq, Nat.add_mod, Nat.mul_mod, ih]
    have hc := card_filter_le (range n) (fun i => f i = true)
    rw [card_range] at hc
    rw [range_add_one, filter_insert]
    cases he : f n <;> simp [he, Nat.mod_eq_of_lt (by omega : ((range n).filter (fun i => f i = true)).card < 511)]
    all_goals omega

lemma sound (S : Finset ℕ) (u b : ℕ) (L : List ℕ)
    (hu : 19 < u)
    (hs : ∀ i ∈ S, i < 450 ∧ 19 < u-i ∧ (u-i).Prime)
    (h0 : u.Prime) (hl : ∀ p ∈ L, 1 < p ∧ p ≤ 19)
    (f : ℕ → Bool) (hf : ∀ i ∈ S, f i = true)
    (ok : search b (L.map masks) (pack f 450) = true) : S.card ≤ b := by
  induction L generalizing f with
  | nil =>
    simp only [List.map_nil,search,decide_eq_true_eq,count_pack f 450 (by decide)] at ok
    exact le_trans (card_le_card fun i hi => mem_filter.mpr
      ⟨mem_range.mpr (hs i hi).1, hf i hi⟩) ok
  | cons p L ih =>
    rw [List.map_cons, search, Bool.or_eq_true] at ok
    rcases ok with ok | ok
    · rw [decide_eq_true_eq, count_pack f 450 (by decide)] at ok
      exact le_trans (card_le_card fun i hi => mem_filter.mpr
        ⟨mem_range.mpr (hs i hi).1, hf i hi⟩) ok
    obtain ⟨hp,hp'⟩ := hl p (by simp)
    have hne : u % p ≠ 0 := by
      intro h
      rcases h0.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero h) with h|h <;> omega
    let g (i : ℕ) := decide (i % p ≠ u % p)
    have mem : pack g 450 ∈ masks p := by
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

lemma interval {x y w b : ℕ} (h : 300 < x) (hxy : 19 ≤ y)
    (hx : x ≤ w) (hw : w ≤ 450) (hb : b ≤ x.primeCounting) (ok : good w b = true) :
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
  have hs (i) (hi : i ∈ S) : i < x ∧ 19 < u-i ∧ (u-i).Prime := by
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

def fast (p : ℕ) : List ℕ :=
  (List.range (p-1)).map fun j =>
    let k := (449 - (j+1)) % p
    let count := (449 - (j+1)) / p + 1
    (512^450 - 1)/511 - 512^k * ((512^(p*count)-1)/(512^p-1))

def quick (x bound : ℕ) :=
  search bound (ps.map fast) (pack (fun i => decide (i < x)) 450)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma prepared : ps.map masks = ps.map fast := by decide +kernel

lemma of_quick {x b : ℕ} (h : quick x b = true) : good x b = true := by
  unfold good
  rw [prepared]
  exact h
set_option maxRecDepth 8192 in
set_option maxHeartbeats 64000000 in
theorem bound (x y : ℕ) (h : 300 < x) (hi : x ≤ 450) (hxy : 19 ≤ y) :
    (x+y).primeCounting ≤ x.primeCounting + y.primeCounting := by
  by_cases h12 : x ≤ 378
  · by_cases h6 : x ≤ 346
    · by_cases h3 : x ≤ 316
      · by_cases h1 : x ≤ 310
        · by_cases h0 : x ≤ 306
          · exact interval h hxy (by omega : x ≤ 306) (by decide)
              (le_trans (by decide +kernel : 62 ≤ Nat.primeCounting 301)
                (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
          exact interval h hxy (by omega : x ≤ 310) (by decide)
            (le_trans (by decide +kernel : 63 ≤ Nat.primeCounting 307)
              (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
        by_cases h2 : x ≤ 312
        · exact interval h hxy (by omega : x ≤ 312) (by decide)
            (le_trans (by decide +kernel : 64 ≤ Nat.primeCounting 311)
              (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
        exact interval h hxy (by omega : x ≤ 316) (by decide)
          (le_trans (by decide +kernel : 65 ≤ Nat.primeCounting 313)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      by_cases h5 : x ≤ 336
      · by_cases h4 : x ≤ 330
        · exact interval h hxy (by omega : x ≤ 330) (by decide)
            (le_trans (by decide +kernel : 66 ≤ Nat.primeCounting 317)
              (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
        exact interval h hxy (by omega : x ≤ 336) (by decide)
          (le_trans (by decide +kernel : 67 ≤ Nat.primeCounting 331)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      exact interval h hxy (by omega : x ≤ 346) (by decide)
        (le_trans (by decide +kernel : 68 ≤ Nat.primeCounting 337)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    by_cases h9 : x ≤ 358
    · by_cases h8 : x ≤ 352
      · by_cases h7 : x ≤ 348
        · exact interval h hxy (by omega : x ≤ 348) (by decide)
            (le_trans (by decide +kernel : 69 ≤ Nat.primeCounting 347)
              (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
        exact interval h hxy (by omega : x ≤ 352) (by decide)
          (le_trans (by decide +kernel : 70 ≤ Nat.primeCounting 349)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      exact interval h hxy (by omega : x ≤ 358) (by decide)
        (le_trans (by decide +kernel : 71 ≤ Nat.primeCounting 353)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    by_cases h11 : x ≤ 372
    · by_cases h10 : x ≤ 366
      · exact interval h hxy (by omega : x ≤ 366) (by decide)
          (le_trans (by decide +kernel : 72 ≤ Nat.primeCounting 359)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      exact interval h hxy (by omega : x ≤ 372) (by decide)
        (le_trans (by decide +kernel : 73 ≤ Nat.primeCounting 367)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    exact interval h hxy (by omega : x ≤ 378) (by decide)
      (le_trans (by decide +kernel : 74 ≤ Nat.primeCounting 373)
        (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
  by_cases h18 : x ≤ 418
  · by_cases h15 : x ≤ 396
    · by_cases h14 : x ≤ 388
      · by_cases h13 : x ≤ 382
        · exact interval h hxy (by omega : x ≤ 382) (by decide)
            (le_trans (by decide +kernel : 75 ≤ Nat.primeCounting 379)
              (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
        exact interval h hxy (by omega : x ≤ 388) (by decide)
          (le_trans (by decide +kernel : 76 ≤ Nat.primeCounting 383)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      exact interval h hxy (by omega : x ≤ 396) (by decide)
        (le_trans (by decide +kernel : 77 ≤ Nat.primeCounting 389)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    by_cases h17 : x ≤ 408
    · by_cases h16 : x ≤ 400
      · exact interval h hxy (by omega : x ≤ 400) (by decide)
          (le_trans (by decide +kernel : 78 ≤ Nat.primeCounting 397)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      exact interval h hxy (by omega : x ≤ 408) (by decide)
        (le_trans (by decide +kernel : 79 ≤ Nat.primeCounting 401)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    exact interval h hxy (by omega : x ≤ 418) (by decide)
      (le_trans (by decide +kernel : 80 ≤ Nat.primeCounting 409)
        (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
  by_cases h21 : x ≤ 432
  · by_cases h20 : x ≤ 430
    · by_cases h19 : x ≤ 420
      · exact interval h hxy (by omega : x ≤ 420) (by decide)
          (le_trans (by decide +kernel : 81 ≤ Nat.primeCounting 419)
            (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
      exact interval h hxy (by omega : x ≤ 430) (by decide)
        (le_trans (by decide +kernel : 82 ≤ Nat.primeCounting 421)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    exact interval h hxy (by omega : x ≤ 432) (by decide)
      (le_trans (by decide +kernel : 83 ≤ Nat.primeCounting 431)
        (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
  by_cases h23 : x ≤ 442
  · by_cases h22 : x ≤ 438
    · exact interval h hxy (by omega : x ≤ 438) (by decide)
        (le_trans (by decide +kernel : 84 ≤ Nat.primeCounting 433)
          (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
    exact interval h hxy (by omega : x ≤ 442) (by decide)
      (le_trans (by decide +kernel : 85 ≤ Nat.primeCounting 439)
        (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))
  exact interval h hxy (by omega : x ≤ 450) (by decide)
    (le_trans (by decide +kernel : 86 ≤ Nat.primeCounting 443)
      (Nat.monotone_primeCounting (by omega))) (of_quick (by decide +kernel))

end Translate

theorem OMA.solution : OMA.R_oeis_a000720_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro x y h hi _ _ _ hxy _ _ _ _
  exact Translate.bound x y h hi (by nlinarith)

