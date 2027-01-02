import OMAStatements.S_mo_302661_c2
import Mathlib

namespace W2_302661

open OMA.S_mo_302661_c2

/-- Whatever a trial value returns is a proper nontrivial divisor. -/
lemma cand_sound {n t d : ℕ} (h : cand n t = some d) : 1 < d ∧ d < n ∧ d ∣ n := by
  unfold cand at h
  split_ifs at h with hc
  · obtain ⟨-, h1, h2, h3⟩ := hc
    have hd : d = half n t := by simpa [eq_comm] using h
    subst hd
    exact ⟨h1, h2, h3⟩

/-- Extraction: the search only ever returns a value accepted by some trial. -/
lemma factor_sound {n d : ℕ} (h : factor n = some d) : 1 < d ∧ d < n ∧ d ∣ n := by
  unfold factor at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨l₁, t, l₂, -, ht, -⟩ := h
  exact cand_sound ht

/-- If `n = p q` with `1 < p ≤ q` and `p + q = t^2 + 1`, the trial value `t` returns `p`. -/
lemma cand_of_sum {p q n t : ℕ} (hpq : p ≤ q) (hp : 1 < p) (hn : n = p * q)
    (hs : p + q = t ^ 2 + 1) : cand n t = some p := by
  obtain ⟨u, hu⟩ : ∃ u, q = p + u := ⟨q - p, by omega⟩
  have hkey : (t ^ 2 + 1) ^ 2 = 4 * n + u ^ 2 := by rw [← hs, hn, hu]; ring
  have hdisc : (t ^ 2 + 1) ^ 2 - 4 * n = u ^ 2 := by rw [hkey]; simp
  have hroot : root n t = u := by
    unfold root
    rw [hdisc]
    exact Nat.sqrt_eq' u
  have hhalf : half n t = p := by
    unfold half
    rw [hroot, ← hs, hu]
    omega
  have hq1 : 1 < q := by omega
  have hlt : p < n := by rw [hn]; nlinarith
  unfold cand
  rw [if_pos]
  · rw [hhalf]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hroot, hdisc]
    · rw [hhalf]; exact hp
    · rw [hhalf]; exact hlt
    · rw [hhalf, hn]; exact dvd_mul_right p q

end W2_302661

open W2_302661 OMA.S_mo_302661_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_302661_c2.main := by
  intro a b ha hb
  set p := a ^ 2 + b ^ 2 with hpdef
  set q := 2 * a * b + 1 with hqdef
  set n := p * q with hndef
  have hsum : p + q = (a + b) ^ 2 + 1 := by rw [hpdef, hqdef]; ring
  have hp2 : 2 ≤ p := by rw [hpdef]; nlinarith
  have hq3 : 3 ≤ q := by rw [hqdef]; nlinarith
  have hAM : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
    rcases le_total a b with h | h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h; nlinarith
  have hcube : (a + b) ^ 3 ≤ 2 * n := by
    have h1 : (a + b) ^ 2 ≤ 2 * p := by rw [hpdef]; nlinarith [hAM]
    have h2 : a + b ≤ q := by rw [hqdef]; nlinarith
    calc (a + b) ^ 3 = (a + b) ^ 2 * (a + b) := by ring
      _ ≤ (2 * p) * q := Nat.mul_le_mul h1 h2
      _ = 2 * n := by rw [hndef]; ring
  have hex : ∃ d : ℕ, factor n = some d := by
    have hle : (a + b) ^ 2 ≤ n := by
      rw [hndef, hpdef, hqdef]
      nlinarith [ha, hb, Nat.mul_pos ha hb]
    have hmem : (a + b) ∈ List.range (Nat.sqrt n + 1) := by
      refine List.mem_range.mpr ?_
      have : a + b ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hle
      omega
    have hcand : (cand n (a + b)).isSome := by
      rcases le_total p q with h | h
      · rw [cand_of_sum h (by omega) hndef hsum]; rfl
      · rw [cand_of_sum h (by omega) (by rw [hndef]; ring) (by omega)]; rfl
    have hsome : (factor n).isSome := by
      unfold factor
      exact List.findSome?_isSome_iff.mpr ⟨a + b, hmem, hcand⟩
    exact Option.isSome_iff_exists.mp hsome
  exact ⟨hsum, hcube, hex, fun _ _ h => factor_sound h⟩
