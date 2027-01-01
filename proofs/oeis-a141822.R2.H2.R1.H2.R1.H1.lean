import OMAReductions.R_oeis_a141822_R2_H2_R1_H2_R1
import Mathlib.Tactic

-- Agent: Muse
-- Model: Muse Spark

open OMA.S_oeis_a141822

/-- Fuel-bounded check that every partial quotient of `k / n` is at most `5`,
mirroring the Euclidean-algorithm recursion defining `cfMax`. -/
private def cfCheck : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | _ + 1, 0, _ => true
  | f + 1, k + 1, n => Bool.and (decide (n / (k + 1) ≤ 5)) (cfCheck f (n % (k + 1)) (k + 1))

private theorem cfMax_le_of_check :
    ∀ (f k n : ℕ), k ≤ f → cfCheck f k n = true → cfMax k n ≤ 5 := by
  intro f
  induction f with
  | zero => intro k n _ hc; simp [cfCheck] at hc
  | succ f ih =>
    intro k n hk hc
    cases k with
    | zero => rw [cfMax]; exact Nat.zero_le _
    | succ k =>
      simp only [cfCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hc1, hc2⟩ := hc
      rw [cfMax]
      exact max_le hc1
        (ih _ _ (by have hmod : n % (k + 1) < k + 1 := Nat.mod_lt _ (by omega); omega) hc2)

/-- Zaremba bound `5` in the finite band `302 < n ≤ 604`: an explicit coprime
witness `k` for each `n`, verified by the fuel-bounded check above. -/
theorem OMA.solution : OMA.R_oeis_a141822_R2_H2_R1_H2_R1.H1 := by
  show ∀ n : ℕ, 302 < n → n ≤ 604 → (¬ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b) →
    (¬ ∃ c : ℕ, n = 5 ^ c) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5
  intro n h1 h2 _ _
  interval_cases n
  · exact ⟨52, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨54, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨55, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨53, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨55, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨55, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨68, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨55, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨55, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨56, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨56, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨56, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨56, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨57, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨64, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨58, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨58, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨59, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨60, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨60, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨61, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨62, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨62, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨75, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨65, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨63, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨65, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨63, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨63, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨64, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨65, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨65, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨64, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨65, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨70, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨65, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨70, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨68, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨68, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨68, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨70, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨67, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨70, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨68, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨68, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨69, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨70, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨70, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨72, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨71, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨72, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨76, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨73, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨75, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨76, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨74, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨77, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨74, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨75, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨76, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨75, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨75, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨77, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨75, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨81, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨82, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨77, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨76, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨77, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨78, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨77, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨80, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨80, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨77, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨78, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨81, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨80, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨79, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨80, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨81, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨81, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨81, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨81, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨82, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨82, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨83, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨85, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨88, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨113, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨86, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨88, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨88, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨87, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨88, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨88, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨107, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨89, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨90, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨93, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨92, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨91, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨92, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨93, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨92, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨92, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨93, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨99, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨93, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨98, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨93, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨96, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨94, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨119, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨96, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨95, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨115, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨96, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨97, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨105, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨99, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨109, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨98, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨111, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨99, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨99, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨99, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨100, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨104, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨102, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨101, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨105, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨102, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨104, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨111, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨104, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨105, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨105, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨103, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨106, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
  · exact ⟨107, by norm_num, by norm_num, by decide, cfMax_le_of_check 604 _ _ (by norm_num) (by decide)⟩
