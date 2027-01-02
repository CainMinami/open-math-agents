import OMAStatements.S_oeis_a085928_c2
import Mathlib

namespace ConcatRev
open OMA.S_oeis_a085928_c2

lemma oc {R : Type*} [CommRing R] (b : R) (d : ℕ) (L : List ℕ) :
    Nat.ofDigits b (d :: L) = d + b * Nat.ofDigits b L := rfl

lemma app {R : Type*} [CommRing R] (b : R) (L : List ℕ) (d : ℕ) :
    Nat.ofDigits b (L ++ [d]) = Nat.ofDigits b L + b ^ L.length * d := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons e L ih =>
    rw [List.cons_append, oc, ih, oc, List.length_cons, pow_succ]
    ring

lemma rev_gen {R : Type*} [CommRing R] (b : R) (hb : b * b = 1) (L : List ℕ) :
    Nat.ofDigits b L.reverse * b = b ^ L.length * Nat.ofDigits b L := by
  induction L with
  | nil => simp [Nat.ofDigits]
  | cons d L ih =>
    rw [List.reverse_cons, app, List.length_reverse, add_mul, ih,
      oc, List.length_cons, pow_succ]
    linear_combination (-(b ^ L.length * Nat.ofDigits b L)) * hb

lemma of_dig (n : ℕ) : Nat.ofDigits 10 (digits10 n) = n := by
  unfold digits10
  split_ifs with h
  · simp [h]
  · exact Nat.ofDigits_digits 10 n

lemma rev9 (n : ℕ) : ((rev n : ℕ) : ZMod 9) = n := by
  have h := rev_gen (R := ZMod 9) 1 (by ring) (digits10 n)
  have e : ((10 : ℕ) : ZMod 9) = 1 := by decide
  conv_rhs => rw [← of_dig n]
  unfold rev
  rw [Nat.coe_ofDigits, Nat.coe_ofDigits, e]
  simpa using h

lemma rev11 (n : ℕ) (hn : ((n : ℕ) : ZMod 11) = 0) : ((rev n : ℕ) : ZMod 11) = 0 := by
  have h := rev_gen (R := ZMod 11) (-1) (by ring) (digits10 n)
  have e : ((10 : ℕ) : ZMod 11) = -1 := by decide
  rw [← of_dig n, Nat.coe_ofDigits, e] at hn
  unfold rev
  rw [Nat.coe_ofDigits, e]
  rw [hn] at h
  simpa using h

lemma concat11 (x y : ℕ) (hx : ((x : ℕ) : ZMod 11) = 0) (hy : ((y : ℕ) : ZMod 11) = 0) :
    ((concat x y : ℕ) : ZMod 11) = 0 := by
  unfold concat
  rw [Nat.ofDigits_append, of_dig, of_dig]
  push_cast
  rw [hx, hy]; ring

lemma step9 (n : ℕ) : 9 ∣ a (n + 3) := by
  rw [a, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [rev9]; ring

lemma step11 (n : ℕ) (h1 : 11 ∣ a (n + 1)) (h2 : 11 ∣ a (n + 2)) : 11 ∣ a (n + 3) := by
  rw [← ZMod.natCast_eq_zero_iff] at h1 h2
  have h := concat11 _ _ h1 h2
  rw [a, ← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [rev11 _ h, h]; ring

lemma vals : (List.range 12).map (fun i => a (i + 1)) =
      [1, 2, 9, 63, 594, 14058, 25627437, 5941439657604, 150482558208133815048,
        2463743660424402357955859435526447, 5941429767504259381561776919813218438160375943419757604,
        16038354830713282603922637536703240576965473072533033395669335536367159371668297243716038] := by
  decide +kernel

lemma all11 (k : ℕ) : 11 ∣ a (k + 5) ∧ 11 ∣ a (k + 6) := by
  induction k with
  | zero =>
    have h5 : a 5 = 594 := by decide +kernel
    have h6 : a 6 = 14058 := by decide +kernel
    rw [show 0 + 5 = 5 from rfl, show 0 + 6 = 6 from rfl, h5, h6]
    norm_num
  | succ k ih => exact ⟨ih.2, step11 (k + 4) ih.1 ih.2⟩

lemma all99 (n : ℕ) (hn : 4 < n) : 99 ∣ a n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  have h1 := (all11 k).1
  have h2 : 9 ∣ a (k + 5) := step9 (k + 2)
  omega

end ConcatRev

theorem OMA.solution : type_of% @OMA.S_oeis_a085928_c2.main :=
  ⟨ConcatRev.vals, ConcatRev.all99⟩
