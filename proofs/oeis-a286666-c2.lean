import OMAStatements.S_oeis_a286666_c2
import Mathlib

namespace OMA.P_oeis_a286666_c2
open OMA.S_oeis_a286666_c2

/-! The lemmas q0 to q12 are copied from proofs/oeis-a286666.lean
(by gabriellignelli, pull request 274618, after rickmanelius, pull request 13308). -/

lemma q0 (l : List ℕ) :
    (l.flatMap pellMorph).length = l.length + 2 * l.count 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp [List.flatMap_cons, pellMorph, ih] <;> ring

lemma q1 (l : List ℕ) :
    (l.flatMap pellMorph).count 0 = l.length + l.count 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp [List.flatMap_cons, pellMorph, ih] <;> ring

lemma q2 (l : List ℕ) :
    (l.flatMap psi).length = l.length + l.count 0 := by
  induction l with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp [List.flatMap_cons, psi, ih] <;> ring

lemma q5 {l₁ l₂ : List ℕ} (f : ℕ → List ℕ) (h : l₁ <+: l₂) :
    l₁.flatMap f <+: l₂.flatMap f := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨t.flatMap f, by rw [List.flatMap_append]⟩

lemma q6 (k : ℕ) : pellIter k <+: pellIter (k + 1) := by
  induction k with
  | zero => exact ⟨[0, 1], rfl⟩
  | succ k ih =>
    show (pellIter k).flatMap pellMorph <+: (pellIter (k + 1)).flatMap pellMorph
    exact q5 pellMorph ih

lemma q7 {j k : ℕ} (h : j ≤ k) : pellIter j <+: pellIter k := by
  induction k, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k _ ih => exact ih.trans (q6 k)

/-- `S(k)` has at least `k + 1` zeros and at least `k + 1` letters. -/
lemma q8 (k : ℕ) : k + 1 ≤ (pellIter k).count 0 ∧ k + 1 ≤ (pellIter k).length := by
  induction k with
  | zero => simp [pellIter]
  | succ k ih =>
    show k + 2 ≤ ((pellIter k).flatMap pellMorph).count 0 ∧
      k + 2 ≤ ((pellIter k).flatMap pellMorph).length
    rw [q1, q0]
    omega

lemma q9 {j k : ℕ} (h : j ≤ k) : wIter j <+: wIter k :=
  q5 psi (q7 h)

lemma q10 (k : ℕ) : k + 1 ≤ (wIter k).length := by
  unfold wIter
  rw [q2]
  have := (q8 k).2
  omega

lemma q11 {l₁ l₂ : List ℕ} (h : l₁ <+: l₂) {i : ℕ} (hi : i < l₁.length) :
    l₁.getD i 0 = l₂.getD i 0 := by
  have hi2 : i < l₂.length := lt_of_lt_of_le hi h.length_le
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi2]
  exact h.getElem hi

lemma q12 (k i : ℕ) (hi : i < (wIter k).length) : w i = (wIter k).getD i 0 := by
  unfold w
  rcases le_total (i + 1) k with h | h
  · exact q11 (q9 h) (by have := q10 (i + 1); omega)
  · exact (q11 (q9 h) hi).symm

/-- Two Pell steps then the transform: 0 ↦ 01011, other letters ↦ 01. -/
def blk : ℕ → List ℕ
  | 0 => [0, 1, 0, 1, 1]
  | _ => [0, 1]

lemma wIter_succ (K : ℕ) : wIter (K + 1) = (pellIter K).flatMap blk := by
  unfold wIter
  show ((pellIter K).flatMap pellMorph).flatMap psi = _
  induction pellIter K with
  | nil => simp
  | cons b t ih =>
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons]
    cases b <;> simp [pellMorph, psi, blk]

lemma head_zero (t : List ℕ) : (t.flatMap blk).getD 0 0 = 0 := by
  cases t with
  | nil => simp
  | cons b t => cases b <;> simp [blk]

/-- In a word made of the blocks 01011 and 01, every 0 is followed by 10 or by 110. -/
lemma good (l : List ℕ) : ∀ i, i < (l.flatMap blk).length → (l.flatMap blk).getD i 0 = 0 →
    (l.flatMap blk).getD (i + 1) 0 = 1 ∧
      ((l.flatMap blk).getD (i + 2) 0 = 0 ∨
        ((l.flatMap blk).getD (i + 2) 0 = 1 ∧ (l.flatMap blk).getD (i + 3) 0 = 0)) := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi h0
    have hR := head_zero t
    rw [List.flatMap_cons] at hi h0 ⊢
    have hb : (blk b).length = 5 ∨ (blk b).length = 2 := by cases b <;> simp [blk]
    by_cases hlt : i < (blk b).length
    · cases b with
      | zero =>
        simp only [blk, List.length_cons, List.length_nil] at hlt
        interval_cases i <;> simp_all [blk]
      | succ m =>
        simp only [blk, List.length_cons, List.length_nil] at hlt
        interval_cases i <;> simp_all [blk]
    · push Not at hlt
      obtain ⟨j, rfl⟩ : ∃ j, i = (blk b).length + j := ⟨i - (blk b).length, by omega⟩
      simp only [List.length_append] at hi
      have key (m : ℕ) : (blk b ++ t.flatMap blk).getD ((blk b).length + j + m) 0 =
          (t.flatMap blk).getD (j + m) 0 := by
        rw [List.getD_append_right _ _ _ _ (by omega)]
        congr 1
        omega
      have k0 := key 0
      simp only [Nat.add_zero] at k0
      rw [k0] at h0
      rw [key 1, key 2, key 3]
      exact ih j (by omega) h0

lemma pattern (x : ℕ) (hx : w x = 0) : w (x + 1) = 1 ∧
    (w (x + 2) = 0 ∨ (w (x + 2) = 1 ∧ w (x + 3) = 0)) := by
  have hlen : x + 4 < (wIter (x + 3 + 1)).length := by have := q10 (x + 3 + 1); omega
  have e (m : ℕ) (hm : m ≤ 3) : w (x + m) = (wIter (x + 3 + 1)).getD (x + m) 0 :=
    q12 _ _ (by omega)
  have e0 := e 0 (by omega)
  simp only [Nat.add_zero] at e0
  rw [e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  rw [e0] at hx
  rw [wIter_succ] at hx ⊢
  rw [wIter_succ] at hlen
  exact good _ x (by omega) hx

lemma w_zero : w 0 = 0 := by decide

lemma zero_ge (m : ℕ) : ∃ z, m ≤ z ∧ w z = 0 := by
  induction m with
  | zero => exact ⟨0, le_rfl, w_zero⟩
  | succ m ih =>
    obtain ⟨z, hz, hw⟩ := ih
    rcases (pattern z hw).2 with h | h
    · exact ⟨z + 2, by omega, h⟩
    · exact ⟨z + 3, by omega, h.2⟩

lemma zeros_infinite : {i | w i = 0}.Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  obtain ⟨z, hz, hw⟩ := zero_ge (B + 1)
  have := hB hw
  omega

lemma gap (k : ℕ) : Nat.nth (fun i => w i = 0) (k + 1) = Nat.nth (fun i => w i = 0) k + 2 ∨
    Nat.nth (fun i => w i = 0) (k + 1) = Nat.nth (fun i => w i = 0) k + 3 := by
  set x := Nat.nth (fun i => w i = 0) k with hxdef
  set y := Nat.nth (fun i => w i = 0) (k + 1) with hydef
  have hx : w x = 0 := Nat.nth_mem_of_infinite zeros_infinite k
  have hy : w y = 0 := Nat.nth_mem_of_infinite zeros_infinite (k + 1)
  have hxy : x < y := Nat.nth_strictMono zeros_infinite (Nat.lt_succ_self k)
  have hmin (z : ℕ) (hz : w z = 0) (hzx : x < z) : y ≤ z := by
    by_contra hc
    push Not at hc
    have := Nat.le_nth_of_lt_nth_succ hc hz
    omega
  obtain ⟨h1, h2⟩ := pattern x hx
  have hy1 : y ≠ x + 1 := by
    intro h
    rw [h, h1] at hy
    exact one_ne_zero hy
  rcases h2 with h2 | ⟨h2, h3⟩
  · have := hmin (x + 2) h2 (by omega)
    left; omega
  · have := hmin (x + 3) h3 (by omega)
    have hy2 : y ≠ x + 2 := by
      intro h
      rw [h, h2] at hy
      exact one_ne_zero hy
    right; omega

end OMA.P_oeis_a286666_c2

open OMA.S_oeis_a286666_c2 OMA.P_oeis_a286666_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a286666_c2.main := by
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [a, show k + 2 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega]
  rcases gap k with h | h
  all_goals (rw [h]; push_cast; simp)
