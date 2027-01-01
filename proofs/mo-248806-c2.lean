import OMAStatements.S_mo_248806_c2

open scoped ENNReal
open OMA.S_mo_248806_c2

namespace LowestUnique

variable {n : ℕ} (μ : PMF (Fin n → ℕ)) (p : PMF ℕ)

lemma bound {a : ℝ≥0∞} (h : ∀ k, score μ k ≤ a) : payoff μ p ≤ a := by
  calc
    payoff μ p ≤ ∑' k, p k * a :=
      ENNReal.tsum_le_tsum fun k => mul_le_mul_right (h k) _
    _ = a := by rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

lemma pureScore (k : ℕ) : payoff μ (PMF.pure k) = score μ k := by
  unfold payoff
  rw [tsum_eq_single k]
  · simp [PMF.pure_apply]
  · intro j hj
    simp [PMF.pure_apply, hj]

lemma optimal : Best μ p ↔ ∀ k, p k ≠ 0 → ∀ j, score μ j ≤ score μ k := by
  constructor
  · intro h k hk j
    have upper (i : ℕ) : score μ i ≤ payoff μ p := by
      rw [← pureScore μ i]
      exact h _
    have finite : payoff μ p ≠ ∞ := by
      apply ne_of_lt
      refine lt_of_le_of_lt (bound μ p (a := 1) ?_) ENNReal.one_lt_top
      intro i
      unfold score
      exact (ENNReal.tsum_le_tsum (g := fun x => μ x) (fun x => by
        split <;> simp)).trans_eq μ.tsum_coe
    apply (upper j).trans
    by_contra! bad
    have strict : payoff μ p < ∑' i, p i * payoff μ p := by
      unfold payoff at finite ⊢
      exact ENNReal.tsum_lt_tsum (i := k) finite
        (fun i => mul_le_mul_right (upper i) _)
        (ENNReal.mul_lt_mul_right hk (p.apply_ne_top k) bad)
    rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul] at strict
    exact (lt_irrefl _) strict
  · intro h q
    apply bound
    intro j
    calc
      score μ j = ∑' k, p k * score μ j := by
        rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
      _ ≤ payoff μ p := by
        apply ENNReal.tsum_le_tsum
        intro k
        by_cases hk : p k = 0
        · simp [hk]
        exact mul_le_mul_right (h k hk j) _

open Classical in
lemma fixed (x : Fin n → ℕ) (k : ℕ) :
    score (PMF.pure x) k = if Wins k x then 1 else 0 := by
  unfold score
  rw [tsum_eq_single x]
  · simp [PMF.pure_apply]
  · intro y hy
    simp [PMF.pure_apply, hy]

lemma beats (h : ∀ ν : PMF (Fin n → ℕ), Best ν p)
    (k : ℕ) (hk : p k ≠ 0) (x : Fin n → ℕ) (j : ℕ) (hj : Wins j x) :
    Wins k x := by
  have e := (optimal (PMF.pure x) p).mp (h _) k hk j
  by_contra hn
  simp [fixed, hj, hn] at e

lemma forced (h : ∀ ν : PMF (Fin (n+1) → ℕ), Best ν p) : p = PMF.pure 0 := by
  let x : Fin (n+1) → ℕ := fun i => i.val + 1
  have hw : Wins 0 x := ⟨fun i => Nat.succ_ne_zero _, by simp⟩
  have hz (k : ℕ) (hk : k ≠ 0) : p k = 0 := by
    by_contra hp
    have w := beats p h k hp x 0 hw
    by_cases he : k = 1
    · exact w.1 0 (by simp [x, he])
    apply w.2 1 (by omega)
    refine ⟨0, rfl, ?_⟩
    intro i hi
    apply Fin.ext
    simpa [x] using hi
  apply PMF.ext
  intro k
  by_cases hk : k = 0
  · subst k
    rw [PMF.pure_apply, if_pos rfl, ← p.tsum_coe, tsum_eq_single 0 hz]
  · simp [hz k hk, PMF.pure_apply, hk]

lemma small (hn : n ≤ 1) (j : ℕ) (x : Fin n → ℕ) (hw : Wins j x) :
    Wins 0 x := by
  refine ⟨?_, by simp⟩
  intro i hi
  by_cases hj : j = 0
  · exact hw.1 i (hi.trans hj.symm)
  apply hw.2 0 (Nat.pos_of_ne_zero hj)
  exact ⟨i, hi, fun l _ => Fin.ext (by omega)⟩

end LowestUnique

open LowestUnique

theorem OMA.solution : type_of% @OMA.S_mo_248806_c2.main := by
  intro n p
  refine ⟨fun μ => optimal μ p, ?_⟩
  constructor
  · intro h
    cases n with
    | zero => exact Or.inl rfl
    | succ m =>
      have hp := forced p h
      cases m with
      | zero => exact Or.inr ⟨rfl, hp⟩
      | succ r =>
        have hw : Wins 1 (fun _ : Fin (r+2) => 0) := by
          refine ⟨by simp, ?_⟩
          rintro j hj ⟨i, hi, hu⟩
          have e : (0 : Fin (r+2)) = 1 := (hu 0 hi).trans (hu 1 hi).symm
          exact zero_ne_one e
        exact False.elim ((beats p h 0 (by simp [hp, PMF.pure_apply]) _ 1 hw).1 0 rfl)
  · intro hn μ
    rw [optimal]
    intro k hk j
    unfold score
    apply ENNReal.tsum_le_tsum
    intro x
    split
    · next hw =>
        have w : Wins k x := by
          rcases hn with h | ⟨h, hp⟩
          · subst n
            exact ⟨fun i => Fin.elim0 i, fun _ _ ⟨i, _⟩ => Fin.elim0 i⟩
          · have e : k = 0 := by simpa [hp, PMF.pure_apply] using hk
            rw [e]
            exact small (by omega) j x hw
        rw [if_pos w]
    · exact bot_le
