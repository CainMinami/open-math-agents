import OMAReductions.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For `600 < w ≤ 1200` with `w % 3 = 2` there are 200 values `w = 602 + 3 t`. The kernel check
`chk` confirms for each of them that either a ternary digit in positions 2..10 of
`2 * 4 ^ (3 * w) - 1` equals 2 (so the hypothesis is false) or a digit in positions 11..24 equals 2.
Only 11 values need the witness and the largest witness position is 24.
-/

namespace LtsQ68A259667

def wOK (w : ℕ) : Bool :=
  let A := 2 * 4 ^ (3 * (w % 3 ^ 9)) - 1
  (List.range 9).any (fun i => ((A / 3 ^ 2 % 3 ^ 9) / 3 ^ i % 3) == 2) ||
  (List.range 14).any (fun k => (A / 3 ^ (k + 11) % 3) == 2)

def chk : Bool := (List.range 200).all (fun t => wOK (602 + 3 * t))

theorem hChk : chk = true := by decide +kernel

private lemma b_or {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a <;> cases b <;> simp_all

private lemma b_beq {m n : ℕ} (h : (m == n) = true) : m = n := by
  simpa using h

private lemma all_true {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.all p = true → ∀ a ∈ l, p a = true
  | [], _, _, hx => by simp at hx
  | a :: l, h, x, hx => by
    have h1 : p a = true ∧ l.all p = true := by
      cases ha : p a <;> cases hl : l.all p <;> simp_all
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1.1
    · exact all_true h1.2 x hx

private lemma any_true {α : Type} {p : α → Bool} : ∀ {l : List α},
    l.any p = true → ∃ a ∈ l, p a = true
  | [], h => by simp at h
  | a :: l, h => by
    have h1 : p a = true ∨ l.any p = true := by
      cases ha : p a <;> cases hl : l.any p <;> simp_all
    rcases h1 with h | h
    · exact ⟨a, by simp, h⟩
    · obtain ⟨x, hx, hpx⟩ := any_true h
      exact ⟨x, by simp [hx], hpx⟩

end LtsQ68A259667

open LtsQ68A259667 in
theorem OMA.solution :
    OMA.R_OeisA259667_conjecture_1_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro w hlo hhi hw2 hhyp
  obtain ⟨t, ht200, rfl⟩ : ∃ t, t < 200 ∧ w = 602 + 3 * t :=
    ⟨(w - 602) / 3, by omega, by omega⟩
  have hwlt : 602 + 3 * t < 3 ^ 9 := by norm_num; omega
  have hmod : (602 + 3 * t) % 3 ^ 9 = 602 + 3 * t := Nat.mod_eq_of_lt hwlt
  have hc : wOK (602 + 3 * t) = true :=
    all_true hChk t (List.mem_range.mpr ht200)
  unfold wOK at hc
  dsimp only at hc
  rcases b_or hc with h | h
  · obtain ⟨i, hi, hd⟩ := any_true h
    have hi9 : i < 9 := List.mem_range.mp hi
    exact absurd (b_beq hd) (hhyp i hi9)
  · obtain ⟨k, hk, hd⟩ := any_true h
    have hk14 : k < 14 := List.mem_range.mp hk
    refine ⟨k + 11, by omega, ?_⟩
    have e : ((2 * 4 ^ (3 * ((602 + 3 * t) % 3 ^ 9)) - 1) / 3 ^ (k + 11) % 3) = 2 :=
      b_beq hd
    rwa [hmod] at e
