import OMAStatements.S_oeis_a032086_c2
import Mathlib

/-!
Proof for A032086 on reversible strings of 3 colors.

Credit: completing edition by @pankajarm (former edition by @Heart-galaxy).

Plan. The palindromes of length n are the words fixed by reversal; they correspond to their
first (n + 1) / 2 letters, so there are 3^((n + 1) / 2) of them. Reversal swaps the words that are
lexicographically smaller than their reversal with those that are larger, so for n > 1,
2 a(n) + 3^((n + 1) / 2) = 3^n (`count_eq`). This part follows the site's proof for four colors
(A032087, by @connoranderson, site PR 25234). The count is then the former edition's sequence `pa`
(`pa_eq`), and the former edition's proof of Barker's formulas for `pa`, kept below word for word
up to the renaming (its helper lemma `step` made public), gives them for the count.
-/

namespace P032086
open OMA.S_oeis_a032086_c2 Finset

lemma count_eq (n : ℕ) (hn : 1 < n) : 2 * a n + 3 ^ ((n + 1) / 2) = 3 ^ n := by
  classical
  have rt (w : Word n) : reverseWord (reverseWord w) = w := funext fun i => by simp [reverseWord]
  let hf (i : Fin n) : Fin ((n + 1) / 2) := ⟨min i.1 i.rev.1, by rw [Fin.val_rev]; omega⟩
  let inc (i : Fin ((n + 1) / 2)) : Fin n := ⟨i.1, by omega⟩
  have hrev (i : Fin n) : hf i.rev = hf i := Fin.ext (by simp [hf, min_comm])
  have pal : (univ.filter fun w : Word n => reverseWord w = w).card = 3 ^ ((n + 1) / 2) := by
    rw [← Fintype.card_subtype]
    let e : {w : Word n // reverseWord w = w} ≃ (Fin ((n + 1) / 2) → Fin 3) :=
      { toFun := fun w j => w.1 (inc j)
        invFun := fun h => ⟨fun i => h (hf i), funext fun i => by simp [reverseWord, hrev]⟩
        left_inv := fun w => Subtype.ext (funext fun i => by
          change w.1 (inc (hf i)) = w.1 i
          by_cases hi : i.1 ≤ i.rev.1
          · rw [show inc (hf i) = i from Fin.ext (min_eq_left hi)]
          · rw [show inc (hf i) = i.rev from Fin.ext (min_eq_right (by omega))]; exact congrFun w.2 i)
        right_inv := fun w => funext fun j => congrArg w (Fin.ext (by
          change min j.1 (inc j).rev.1 = j.1
          rw [Fin.val_rev]
          exact min_eq_left (by change j.1 ≤ n - (j.1 + 1); omega))) }
    simpa using Fintype.card_congr e
  let fwd (w : Word n) : Prop := List.ofFn w < List.ofFn (reverseWord w)
  let bwd (w : Word n) : Prop := List.ofFn (reverseWord w) < List.ofFn w
  have pair : (univ.filter fwd).card = (univ.filter bwd).card :=
    card_nbij' reverseWord reverseWord (fun _ ha => by simpa [fwd, bwd, rt] using ha)
      (fun _ ha => by simpa [fwd, bwd, rt] using ha) (fun a _ => rt a) (fun a _ => rt a)
  have tot : 2 * (univ.filter fwd).card + 3 ^ ((n + 1) / 2) = 3 ^ n := by
    rw [two_mul]; conv_lhs => lhs; rhs; rw [pair]
    rw [← pal]; simp only [card_filter, ← sum_add_distrib]
    trans ∑ _w : Word n, 1
    · refine sum_congr rfl fun w _ => ?_
      rcases lt_trichotomy (List.ofFn w) (List.ofFn (reverseWord w)) with h | h | h
      · have hh : reverseWord w ≠ w := by intro he; rw [he] at h; exact lt_irrefl _ h
        simp [fwd, bwd, h, not_lt_of_gt h, hh]
      · simp [fwd, bwd, (List.ofFn_inj.mp h).symm]
      · have hh : reverseWord w ≠ w := by intro he; rw [he] at h; exact lt_irrefl _ h
        simp [fwd, bwd, h, not_lt_of_gt h, hh]
    · simp [Word]
  have hc : a n = (univ.filter fwd).card := by
    have : {w : Word n | n = 1 ∨ List.ofFn w < List.ofFn (reverseWord w)} = ↑(univ.filter fwd) := by
      ext w; simp [fwd, show n ≠ 1 by omega]
    rw [a, this, Set.ncard_coe_finset]
  omega

lemma a_one : a 1 = 3 := by
  classical
  have : {w : Word 1 | 1 = 1 ∨ List.ofFn w < List.ofFn (reverseWord w)} = Set.univ := by
    ext w; simp
  rw [a, this, Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Word]

lemma a_zero : a 0 = 0 := by
  have : {w : Word 0 | 0 = 1 ∨ List.ofFn w < List.ofFn (reverseWord w)} = ∅ := by
    ext w; simp
  rw [a, this, Set.ncard_empty]

/-- The former edition's definition: Russell and Rorabaugh's formula. -/
def pa (n : ℕ) : ℚ :=
  if n = 0 then 0 else if n = 1 then 3 else
    ((3:ℚ)^n - (3:ℚ)^((n+1)/2))/2

/-- The former edition's series. -/
def pseries : PowerSeries ℚ := PowerSeries.mk pa

lemma pa_eq (n : ℕ) : (a n : ℚ) = pa n := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · simp [a_zero, pa]
    · simp [a_one, pa]
  · have e := count_eq n h
    have e' : (2 * a n + 3 ^ ((n + 1) / 2) : ℚ) = 3 ^ n := by exact_mod_cast e
    rw [pa, if_neg (by omega), if_neg (by omega)]
    linarith

/-- The statement proved by the former edition, for `pa`. -/
def PMain : Prop :=
    (∀ n : ℕ, 4 < n → pa n = 3*pa (n-1)+3*pa (n-2)-9*pa (n-3)) ∧
    (((1-PowerSeries.C 3*PowerSeries.X)*(1-PowerSeries.C 3*PowerSeries.X^2))*pseries =
      PowerSeries.C 3*PowerSeries.X - PowerSeries.C 6*PowerSeries.X^2 -
        PowerSeries.C 9*PowerSeries.X^3 + PowerSeries.C 27*PowerSeries.X^4) ∧
    (∀ n : ℕ, 2 < n → Even n →
      pa n = (2*(3:ℚ)^n - 2*(3:ℚ)^(n/2))/4) ∧
    (∀ n : ℕ, 2 < n → Odd n →
      pa n = (2*(3:ℚ)^n - 2*(3:ℚ)^((n+1)/2))/4)

/-! ### The former edition's proof of Barker's formulas, for `pa` -/

open PowerSeries

-- Splitting the offset by parity reduces the recurrence to identities of powers.
theorem step m : pa (m + 5) = 3 * pa (m + 4) + 3 * pa (m + 3) - 9 * pa (m + 2) := by
  obtain ⟨k, rfl | rfl⟩ := m.even_or_odd' <;>
    simp [pa, Nat.add_div, Nat.add_mod, pow_succ] <;> ring

theorem pmain : PMain := by
  refine ⟨fun n h => by convert step (n - 5) using 5 <;> omega,
    ?_, ?_, ?_⟩
  -- The numerator fixes the first five coefficients; the rest follow from step.
  · ext (_ | _ | _ | _ | _ | m) <;>
      simp [sub_mul, mul_sub, mul_assoc, mul_left_comm X, pseries, coeff_X_pow_mul', step] <;>
      first | ring1 | norm_num [pa]
  all_goals
    rintro n hn ⟨k,rfl⟩
    simp [pa, Nat.add_div, ← two_mul, show k ≠ 0 by omega]
    ring

end P032086

open P032086 OMA.S_oeis_a032086_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a032086_c2.main := by
  have hs : series = pseries := by
    unfold series pseries
    congr 1
    funext n
    exact pa_eq n
  obtain ⟨h1, h2, h3, h4⟩ := pmain
  refine ⟨a_one, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    rw [pa_eq, pa, if_neg (by omega), if_neg (by omega)]
  · intro n hn
    simp only [pa_eq]
    exact h1 n hn
  · rw [hs]; exact h2
  · intro n hn he
    rw [pa_eq]; exact h3 n hn he
  · intro n hn ho
    rw [pa_eq]; exact h4 n hn ho
