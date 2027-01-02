import OMAStatements.S_oeis_a068130_c2

open OMA.S_oeis_a068130_c2

private def tri (n : ℕ) := n * (n + 1) / 2

private lemma splitSum {a b k : ℕ} (ha : a < 10 ^ k) (hb : 0 < b) :
    digitSum (a + 10 ^ k * b) = digitSum a + digitSum b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le
    ((Nat.digits_length_le_iff (by decide : 1 < 10) a).mpr ha)
  unfold digitSum
  rw [← Nat.digits_append_zeroes_append_digits (by decide : 1 < 10) hb]
  simp

private def good (m n : ℕ) : Prop :=
  digitSum (tri n) = tri m ∧ digitSum (2*n+1) = 2*m+1

private lemma grow {m n : ℕ} (h : good m n) (B : ℕ) :
    ∃ u, good (m+2) u ∧ B < tri u := by
  let k := B + tri n + (2*n+1)
  have hk : B + tri n + (2*n+1) < 10^k :=
    (Nat.lt_two_pow_self : k < 2^k).trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 10) k)
  have ha : tri n < 10^k := by omega
  have hb : 2*n+1 < 10^k := by omega
  have e : tri (n + 2*10^k) = tri n + 10^k * (2*n+1 + 10^k * 2) := by
    unfold tri
    rw [show (n + 2*10^k)*(n + 2*10^k + 1) =
      n*(n+1) + 2*(10^k * (2*n+1 + 10^k * 2)) by ring]
    omega
  refine ⟨n + 2*10^k, ⟨?_, ?_⟩, ?_⟩
  · rw [e, splitSum ha (by positivity), splitSum hb (by decide), h.1, h.2,
      show digitSum 2 = 2 by decide]
    unfold tri
    rw [show (m+2)*(m+2+1) = m*(m+1) + 4*m + 6 by ring]
    omega
  · rw [show 2*(n + 2*10^k)+1 = 2*n+1 + 10^k * 4 by ring,
      splitSum hb (by decide), h.2, show digitSum 4 = 4 by decide]
    omega
  · rw [e]
    have : 10^k ≤ 10^k * (2*n+1 + 10^k * 2) := Nat.le_mul_of_pos_right _ (by positivity)
    omega

private lemma seed (m : ℕ) : ∃ n, good m n := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨0, by constructor <;> decide⟩
  | one => exact ⟨1, by constructor <;> decide⟩
  | more m ih _ =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨u, hu, _⟩ := grow hn 0
    exact ⟨u, hu⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a068130_c2.main := by
  rintro _ ht ⟨m, rfl⟩
  match m with
  | 0 | 1 => norm_num at ht
  | m+2 =>
    obtain ⟨n, hn⟩ := seed m
    intro hf
    obtain ⟨B, hB⟩ := hf.bddAbove
    obtain ⟨u, hu, hgt⟩ := grow hn B
    exact hgt.not_ge (hB (show IsTriangular (tri u) ∧ digitSum (tri u) = tri (m+2)
      from ⟨⟨u, rfl⟩, hu.1⟩))
