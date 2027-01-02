import OMAStatements.S_mo_156595_c2
-- Problem: mo-156595-c2
-- Upstream: open-math-agents statements/mo-156595-c2.lean (declaration OMA.S_mo_156595_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! With `t = u + 1` and `2 C(t,2) + t = t²`, `8m + 1 = 4u² + 4u + 8s + 1` lies in
`[(2u+1)², (2u+3)²)`, so `⌊√(8m+1)⌋ ∈ {2u+1, 2u+2}` and `t = (⌊√(8m+1)⌋ + 1) / 2`; this gives
uniqueness, and existence is by induction on `m`. For `8m` the same bounds give `rnd m = t` when
`s > 0`, and `rnd m = t - 1` with remainder `t - 1` when `s = 0` (Pascal for `C(t,3)`). -/

namespace OMA.P156
open OMA.S_mo_156595_c2

lemma c2 (t : ℕ) : 2 * t.choose 2 + t = t * t := by
  induction t with
  | zero => simp
  | succ u ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

lemma cs (t : ℕ) : (t + 1).choose 2 = t + t.choose 2 := by
  simpa using Nat.choose_succ_succ t 1

lemma sqrt_eq (n q : ℕ) (h1 : q * q ≤ n) (h2 : n < (q + 1) * (q + 1)) : Nat.sqrt n = q :=
  (Nat.eq_sqrt.mpr ⟨h1, h2⟩).symm

lemma sqrt_between (n a b : ℕ) (h1 : a * a ≤ n) (h2 : n < b * b) :
    a ≤ Nat.sqrt n ∧ Nat.sqrt n < b := by
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  constructor
  · by_contra h
    push Not at h
    have : Nat.sqrt n + 1 ≤ a := h
    have := Nat.mul_le_mul this this
    omega
  · by_contra h
    push Not at h
    have := Nat.mul_le_mul h h
    omega

lemma part2 (m t s : ℕ) (h : TriRep m t s) : t = (Nat.sqrt (8 * m + 1) + 1) / 2 := by
  obtain ⟨hm, hs⟩ := h
  have hc := c2 t
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have key : 8 * m + 1 = 4 * (u * u) + 4 * u + 8 * s + 1 := by nlinarith
  obtain ⟨hl, hr⟩ := sqrt_between (8 * m + 1) (2 * u + 1) (2 * u + 3) (by nlinarith) (by nlinarith)
  omega

lemma part1 (m : ℕ) : ∃! p : ℕ × ℕ, TriRep m p.1 p.2 := by
  have ex : ∀ m : ℕ, ∃ t s, TriRep m t s := by
    intro m
    induction m with
    | zero => exact ⟨1, 0, by simp [TriRep]⟩
    | succ k ih =>
      obtain ⟨t, s, hk, hs⟩ := ih
      by_cases h : s + 1 < t
      · exact ⟨t, s + 1, by omega, h⟩
      · refine ⟨t + 1, 0, ?_, by omega⟩
        rw [cs]; omega
  obtain ⟨t, s, h⟩ := ex m
  refine ⟨(t, s), h, ?_⟩
  rintro ⟨t', s'⟩ h'
  dsimp only at h'
  have e1 := part2 m t s h
  have e2 := part2 m t' s' h'
  have ht : t' = t := by rw [e1, e2]
  obtain ⟨hm, _⟩ := h
  obtain ⟨hm', _⟩ := h'
  simp only [Prod.mk.injEq]
  rw [ht] at hm'
  exact ⟨ht, by omega⟩

lemma part3 (m t s : ℕ) (hm0 : 0 < m) (h : TriRep m t s) :
    TriCount t s = (rnd m).choose 3 + (m - (rnd m).choose 2).choose 2 := by
  obtain ⟨hm, hs⟩ := h
  have hc := c2 t
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  have key : 8 * m = 4 * (u * u) + 4 * u + 8 * s := by nlinarith
  rcases Nat.eq_zero_or_pos s with hs0 | hs0
  · subst hs0
    have hu : 1 ≤ u := by
      by_contra hu
      have : u = 0 := by omega
      subst this; simp at hm; omega
    obtain ⟨hl, hr⟩ := sqrt_between (8 * m) (2 * u) (2 * u + 1) (by nlinarith) (by nlinarith)
    have hr' : rnd m = u := by unfold rnd; omega
    rw [hr']
    have hcu : (u + 1).choose 2 = u + u.choose 2 := cs u
    have : m - u.choose 2 = u := by omega
    rw [this]
    unfold TriCount
    rw [Nat.choose_succ_succ u 2]
    simp; ring
  · obtain ⟨hl, hr⟩ := sqrt_between (8 * m) (2 * u + 1) (2 * u + 3) (by nlinarith) (by nlinarith)
    have hr' : rnd m = u + 1 := by unfold rnd; omega
    rw [hr']
    have : m - (u + 1).choose 2 = s := by omega
    rw [this]; rfl

theorem sol_aux : type_of% @OMA.S_mo_156595_c2.main := ⟨part1, part2, part3⟩

end OMA.P156

theorem OMA.solution : type_of% @OMA.S_mo_156595_c2.main := OMA.P156.sol_aux
