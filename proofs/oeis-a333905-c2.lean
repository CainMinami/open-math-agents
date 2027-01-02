import OMAStatements.S_oeis_a333905_c2

/-! Issue #184240 gives an earlier public proof of the same correction, by the same idea:
the last two terms `a, b` satisfy `a ∣ 10 * b`, so the next term is `2 * a`. -/

namespace OMA.P_oeis_a333905_c2

open OMA.S_oeis_a333905_c2

lemma least {h : List ℕ} {y : ℕ} (hy : eligible h y = true)
    (hz : ∀ z < y, eligible h z = false) : leastNext h = y := by
  refine le_antisymm (Nat.sInf_le hy) (le_csInf ⟨y, hy⟩ ?_)
  intro z h1
  by_contra h2
  have := hz z (not_le.mp h2)
  simp_all

lemma h8 : history 8 = [8, 10, 6, 5, 4, 3, 2, 1] := by
  have e1 : history 1 = [1] := by
    change leastNext [] :: [] = _
    rw [least (y := 1) (by decide +kernel) (by decide +kernel)]
  have e2 : history 2 = [2, 1] := by
    change leastNext (history 1) :: history 1 = _
    rw [e1, least (y := 2) (by decide +kernel) (by decide +kernel)]
  have e3 : history 3 = [3, 2, 1] := by
    change leastNext (history 2) :: history 2 = _
    rw [e2, least (y := 3) (by decide +kernel) (by decide +kernel)]
  have e4 : history 4 = [4, 3, 2, 1] := by
    change leastNext (history 3) :: history 3 = _
    rw [e3, least (y := 4) (by decide +kernel) (by decide +kernel)]
  have e5 : history 5 = [5, 4, 3, 2, 1] := by
    change leastNext (history 4) :: history 4 = _
    rw [e4, least (y := 5) (by decide +kernel) (by decide +kernel)]
  have e6 : history 6 = [6, 5, 4, 3, 2, 1] := by
    change leastNext (history 5) :: history 5 = _
    rw [e5, least (y := 6) (by decide +kernel) (by decide +kernel)]
  have e7 : history 7 = [10, 6, 5, 4, 3, 2, 1] := by
    change leastNext (history 6) :: history 6 = _
    rw [e6, least (y := 10) (by decide +kernel) (by decide +kernel)]
  change leastNext (history 7) :: history 7 = _
  rw [e7, least (y := 8) (by decide +kernel) (by decide +kernel)]

/-- If `a ∣ 10 * b`, the next term is the least unused multiple of `a`; here that is `2 * a`. -/
lemma step {a b : ℕ} {t : List ℕ} (ha : 0 < a) (hab : a ∣ b * 10)
    (hn : 2 * a ∉ b :: a :: t) : leastNext (b :: a :: t) = 2 * a := by
  have key : ∀ y, a ∣ joinDecimal b y ↔ a ∣ y := fun y => by
    unfold joinDecimal
    exact Nat.dvd_add_right (by rw [mul_right_comm]; exact hab.mul_right _)
  apply least
  · simp only [eligible, key]
    simp only [List.contains_eq_mem, hn]
    simp [ha]
  · intro z hz
    by_contra hc
    rw [Bool.not_eq_false] at hc
    simp only [eligible, key, List.contains_eq_mem, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', decide_eq_false_iff_not] at hc
    obtain ⟨⟨h0, hm⟩, c, rfl⟩ := hc
    have : c = 1 := by
      have h1 : c < 2 := by nlinarith
      have h2 : c ≠ 0 := by rintro rfl; simp at h0
      omega
    subst this
    simp at hm

lemma shape (k : ℕ) : ∃ t, history (2 * k + 8) = 8 * 2 ^ k :: 10 * 2 ^ k :: t ∧
    (∀ x ∈ t, x ≤ 8 * 2 ^ k) ∧
    history (2 * k + 9) = 20 * 2 ^ k :: 8 * 2 ^ k :: 10 * 2 ^ k :: t := by
  have nine : ∀ (k : ℕ) (t : List ℕ), history (2 * k + 8) = 8 * 2 ^ k :: 10 * 2 ^ k :: t →
      (∀ x ∈ t, x ≤ 8 * 2 ^ k) →
      history (2 * k + 9) = 20 * 2 ^ k :: 8 * 2 ^ k :: 10 * 2 ^ k :: t := by
    intro k t h ht
    have p : 0 < 2 ^ k := by positivity
    change leastNext (history (2 * k + 8)) :: history (2 * k + 8) = _
    rw [h, step (by omega) ⟨8, by ring⟩]
    · congr 1; ring
    · simp only [List.mem_cons, not_or]
      exact ⟨by omega, by omega, fun hx => by have := ht _ hx; omega⟩
  induction k with
  | zero =>
    have h : history (2 * 0 + 8) = 8 * 2 ^ 0 :: 10 * 2 ^ 0 :: [6, 5, 4, 3, 2, 1] := h8
    have ht : ∀ x ∈ [6, 5, 4, 3, 2, 1], x ≤ 8 * 2 ^ 0 := by decide
    exact ⟨_, h, ht, nine 0 _ h ht⟩
  | succ k ih =>
    obtain ⟨t, h, ht, h9⟩ := ih
    have p : 0 < 2 ^ k := by positivity
    have q : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h' : history (2 * (k + 1) + 8) =
        8 * 2 ^ (k + 1) :: 10 * 2 ^ (k + 1) :: 8 * 2 ^ k :: 10 * 2 ^ k :: t := by
      change leastNext (history (2 * k + 9)) :: history (2 * k + 9) = _
      rw [h9, step (by omega) ⟨25, by ring⟩]
      · rw [q]; congr 1
        · ring
        · congr 1; ring
      · simp only [List.mem_cons, not_or]
        exact ⟨by omega, by omega, by omega, fun hx => by have := ht _ hx; omega⟩
    have ht' : ∀ x ∈ 8 * 2 ^ k :: 10 * 2 ^ k :: t, x ≤ 8 * 2 ^ (k + 1) := by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · omega
      · omega
      · have := ht _ hx; omega
    exact ⟨_, h', ht', nine (k + 1) _ h' ht'⟩

lemma small : seqA 0 = 0 ∧ seqA 1 = 1 ∧ seqA 2 = 2 ∧ seqA 3 = 3 ∧
    seqA 4 = 4 ∧ seqA 5 = 5 ∧ seqA 6 = 6 ∧ seqA 7 = 10 := by
  have t : ∀ n, history n = (history (n + 1)).tail := fun _ => rfl
  have e7 := t 7
  rw [h8] at e7
  have e6 := t 6
  rw [e7] at e6
  have e5 := t 5
  rw [e6] at e5
  have e4 := t 4
  rw [e5] at e4
  have e3 := t 3
  rw [e4] at e3
  have e2 := t 2
  rw [e3] at e2
  have e1 := t 1
  rw [e2] at e1
  have e0 := t 0
  rw [e1] at e0
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [seqA, e0, e1, e2, e3, e4, e5, e6, e7]

lemma even8 (k : ℕ) : seqA (2 * k + 8) = 8 * (2:ℤ) ^ k := by
  obtain ⟨t, h, -, -⟩ := shape k
  simp [seqA, h]

lemma odd7 (k : ℕ) : seqA (2 * k + 7) = 10 * (2:ℤ) ^ k := by
  cases k with
  | zero => simpa using small.2.2.2.2.2.2.2
  | succ k =>
    obtain ⟨t, -, -, h⟩ := shape k
    rw [show 2 * (k + 1) + 7 = 2 * k + 9 by ring]
    simp only [seqA, h, List.headD_cons]
    push_cast; ring

lemma recur (n : ℕ) (hn : 8 < n) : seqA n = 2 * seqA (n - 2) := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * (k + 1) + 7 ∨ n = 2 * (k + 1) + 8 :=
    ⟨(n - 9) / 2, by omega⟩
  · rw [odd7, show 2 * (k + 1) + 7 - 2 = 2 * k + 7 by omega, odd7]; ring
  · rw [even8, show 2 * (k + 1) + 8 - 2 = 2 * k + 8 by omega, even8]; ring

end OMA.P_oeis_a333905_c2

open OMA.S_oeis_a333905_c2 OMA.P_oeis_a333905_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a333905_c2.main := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := small
  have s8 : seqA 8 = 8 := by simpa using even8 0
  refine ⟨fun n => ?_, ⟨by rw [s7, s5]; norm_num, recur⟩, fun k => ⟨odd7 k, even8 k⟩⟩
  rcases Nat.lt_or_ge 8 n with hn | hn
  · have := recur n hn
    simp only [lag, numerator, Nat.zero_le, if_true, Nat.sub_zero, show 2 ≤ n by omega]
    rw [this]
    simp [show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega, show n ≠ 5 by omega,
      show n ≠ 6 by omega, show n ≠ 8 by omega]
  · interval_cases n <;> simp [lag, numerator, s0, s1, s2, s3, s4, s5, s6, s7, s8]
