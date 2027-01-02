import OMAStatements.S_mo_481445_c2

open OMA.S_mo_481445_c2

namespace Unexpected

private abbrev s := play dictionary

/-- Any available match forces a match at least as long for the predicted bit. -/
private theorem match_bound (n m L : ℕ) (hm : m < n) (hl : L ≤ m)
    (h : ∀ j : Fin L, s (n - 1 - j.val) = s (m - 1 - j.val)) :
    ∃ i ≥ L, s i = !(s n) ∧
      ∀ j : Fin L, s (n - 1 - j.val) = s (i - 1 - j.val) := by
  let x : Fin n → Bool := fun i => s i.val
  let a : Fin n × Fin n := (⟨m, hm⟩, ⟨L, by omega⟩)
  have ha : copies x (s m) a := ⟨rfl, hl, h⟩
  have low : (L + 1) * n - 1 < copyScore x (s m) := by
    unfold copyScore
    apply Finset.lt_sup_iff.mpr
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, ?_⟩
    change (L + 1) * n - 1 < (L + 1) * n + m
    rw [Nat.add_mul, one_mul]
    omega
  have high : copyScore x (s m) ≤ copyScore x (dictionary n x) := by
    unfold dictionary
    by_cases hc : copyScore x false ≤ copyScore x true
    · rw [decide_eq_true hc]
      cases s m
      · exact hc
      · exact le_rfl
    · rw [decide_eq_false hc]
      cases s m
      · exact le_rfl
      · exact le_of_not_ge hc
  have win := low.trans_le high
  unfold copyScore at win
  obtain ⟨⟨i, k⟩, mem, big⟩ := Finset.lt_sup_iff.mp win
  obtain ⟨bit, len, eq⟩ := (Finset.mem_filter.mp mem).2
  change (L + 1) * n - 1 < (k.val + 1) * n + i.val at big
  change k.val ≤ i.val at len
  have lk : L ≤ k.val := by
    by_contra! bad
    have le := Nat.mul_le_mul_right n bad
    change (k.val + 1) * n ≤ L * n at le
    have pos : 0 < (L + 1) * n := Nat.mul_pos (by omega) (by omega)
    rw [Nat.add_mul L 1, one_mul] at pos big
    omega
  refine ⟨i.val, lk.trans len, ?_, fun j => eq ⟨j.val, j.isLt.trans_le lk⟩⟩
  have step : s n = !(dictionary n x) := by
    unfold s
    rw [play]
  rw [step, Bool.not_not]
  exact bit

private theorem recurrent (k : ℕ) (w : Fin k → Bool) (N : ℕ) :
    ∃ i ≥ N, ∀ j : Fin k, s (i + j.val) = w j := by
  induction k generalizing N with
  | zero => exact ⟨N, le_rfl, fun j => Fin.elim0 j⟩
  | succ k ih =>
    let A : Set ℕ := {i | N ≤ i ∧ ∀ j : Fin k, s (i + j.val) = w j.castSucc}
    have : Infinite A := by
      apply Set.infinite_coe_iff.mpr
      apply Set.infinite_of_not_bddAbove
      rintro ⟨b, hb⟩
      obtain ⟨i, hi, hw⟩ := ih (fun j => w j.castSucc) (N + b + 1)
      have := hb (show i ∈ A from ⟨by omega, hw⟩)
      change i ≤ b at this
      omega
    -- Two occurrences with identical preceding history of length N+k.
    let hist := fun (i : A) (j : Fin (N + k)) => s (i.val + k - 1 - j.val)
    obtain ⟨a, b, ne, same⟩ := Finite.exists_ne_map_eq_of_infinite hist
    have pair : ∃ u v : A, u.val < v.val ∧ hist u = hist v := by
      rcases lt_or_gt_of_ne (show a.val ≠ b.val from fun e => ne (Subtype.ext e)) with h | h
      · exact ⟨a, b, h, same⟩
      · exact ⟨b, a, h, same.symm⟩
    obtain ⟨u, v, huv, he⟩ := pair
    obtain ⟨i, hi, opp, eq⟩ := match_bound (v.val + k) (u.val + k) (N + k)
      (by omega) (Nat.add_le_add_right u.property.1 k) (congrFun he.symm)
    have finish : ∀ t ≥ N, (∀ j : Fin k, s (t + j.val) = w j.castSucc) →
        s (t + k) = w (Fin.last k) →
        ∀ j : Fin (k + 1), s (t + j.val) = w j := by
      intro t _ hw ht j
      exact Fin.lastCases (motive := fun j => s (t + j.val) = w j) ht hw j
    by_cases hv : s (v.val + k) = w (Fin.last k)
    · exact ⟨v.val, v.property.1, finish _ v.property.1 v.property.2 hv⟩
    refine ⟨i - k, by omega, finish _ (by omega) ?_ ?_⟩
    · intro j
      have e := eq ⟨k - 1 - j.val, by omega⟩
      dsimp only at e
      rw [show v.val + k - 1 - (k - 1 - j.val) = v.val + j.val by omega,
          show i - 1 - (k - 1 - j.val) = i - k + j.val by omega] at e
      exact e.symm.trans (v.property.2 j)
    · rw [Nat.sub_add_cancel (by omega : k ≤ i), opp]
      revert hv
      cases s (v.val + k) <;> cases w (Fin.last k) <;> decide

private theorem bound (M : List Bool → ℝ) (h : semimeasure M) (n : ℕ) :
    M (headWord (play (prior M)) n) * 2 ^ n ≤ 1 := by
  induction n with
  | zero => simpa [headWord] using h.1
  | succ n ih =>
    let x : Fin n → Bool := fun i => play (prior M) i.val
    let w := List.ofFn x
    have step : headWord (play (prior M)) (n + 1) = w ++ [!(prior M n x)] := by
      unfold headWord
      rw [List.ofFn_succ', List.concat_eq_append]
      change w ++ [play (prior M) n] = _
      rw [play]
    have child : M (w ++ [!(prior M n x)]) * 2 ≤ M w := by
      have hs := h.2.2 w
      unfold prior
      change M (w ++ [!decide (M (w ++ [false]) ≤ M (w ++ [true]))]) * 2 ≤ M w
      by_cases hc : M (w ++ [false]) ≤ M (w ++ [true])
      · rw [decide_eq_true hc]
        simp only [Bool.not_true]
        linarith
      · rw [decide_eq_false hc]
        simp only [Bool.not_false]
        linarith
    rw [step, pow_succ', ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right child (by positivity : (0 : ℝ) ≤ 2 ^ n)).trans ih

end Unexpected

theorem OMA.solution : type_of% @OMA.S_mo_481445_c2.main := by
  refine ⟨Unexpected.recurrent, ?_⟩
  intro M h
  refine ⟨Unexpected.bound M h.1, ?_⟩
  intro Q hQ eQ
  obtain ⟨C, hc, dom⟩ := h.2.2 Q hQ eQ
  refine ⟨C, fun n => ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_right (dom _) (by positivity))
  rw [mul_assoc]
  exact mul_le_of_le_one_right hc.le (Unexpected.bound M h.1 n)
