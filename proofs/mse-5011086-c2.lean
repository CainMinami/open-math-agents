import OMAStatements.S_mse_5011086_c2

open OMA.S_mse_5011086_c2

private theorem odd_start {d x : ℕ} (h : reaches d x) : Odd x := by
  cases d with
  | zero =>
    change x = 1 at h
    subst x
    exact ⟨0, rfl⟩
  | succ d => exact h.2.1

theorem OMA.solution : type_of% @OMA.S_mse_5011086_c2.main := by
  intro d
  induction d with
  | zero => simp [reaches, generate, eq_comm]
  | succ d ih =>
    intro x
    rw [reaches]
    constructor
    · rintro ⟨hx, _, y, k, _, he, hy⟩
      obtain ⟨ks, hl, hg⟩ := (ih y).mp hy
      refine ⟨k :: ks, by simp [hl], ?_⟩
      simp only [generate, hg, Option.bind_some, ← he]
      split
      · congr 1 <;> omega
      · omega
    · rintro ⟨ks, hl, hg⟩
      cases ks with
      | nil => simp at hl
      | cons k ks =>
        simp only [List.length_cons, Nat.succ.injEq] at hl
        rw [generate] at hg
        cases h : generate ks with
        | none => simp [h] at hg
        | some y =>
          have hy := (ih y).mpr ⟨ks, hl, h⟩
          simp only [h, Option.bind_some] at hg
          split at hg
          · simp only [Option.some.injEq] at hg
            have he : 3*x + 1 = 2^(k+1)*y := by omega
            refine ⟨by omega, ?_, y, k, odd_start hy, he, hy⟩
            rw [pow_succ, mul_right_comm] at he
            exact ⟨x/2, by omega⟩
          · contradiction
