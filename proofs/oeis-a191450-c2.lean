import OMAStatements.S_oeis_a191450_c2

namespace OMA.S_oeis_a191450_c2

private lemma roots (x : ℕ) : root x ↔ 0 < x ∧ (x % 3 = 0 ∨ x % 3 = 1) := by
  unfold root s
  constructor
  · rintro ⟨hx,h⟩
    specialize h (x / 3 + 1) (by omega)
    omega
  · rintro ⟨hx,h⟩
    exact ⟨hx, fun m hm => by omega⟩

private lemma start (n : ℕ) :
    Nat.nth root n = n + 1 + (n + 1) / 2 ∧
    A032766 (n+1) = n + 1 + (n + 1) / 2 := by
  classical
  let P : ℕ → Prop := fun x => x % 3 = 0 ∨ x % 3 = 1
  have cnt (x : ℕ) : Nat.count root x = x - x / 3 - 1 ∧
      Nat.count P x = x - x / 3 := by
    induction x with
    | zero => simp
    | succ x ih =>
      rw [Nat.count_succ, Nat.count_succ]
      simp only [roots, P] at *
      split_ifs <;> omega
  let y := n + 1 + (n + 1) / 2
  have hr : root y := (roots y).mpr (by unfold y; omega)
  have hp : P y := ((roots y).mp hr).2
  have c := cnt y
  have a : Nat.count root y = n := by unfold y at *; omega
  have b : Nat.count P y = n+1 := by unfold y at *; omega
  have h := Nat.nth_count hr
  have g := Nat.nth_count hp
  rw [a] at h
  rw [b] at g
  exact ⟨h,g⟩

private def cell (i j : ℕ) := s^[j] (i + 1 + (i + 1) / 2)

private lemma step (i j : ℕ) : cell i (j+1) = 3 * cell i j - 1 := by
  unfold cell
  rw [Function.iterate_succ_apply']
  rfl

private lemma pos (i j : ℕ) : 0 < cell i j := by
  induction j with
  | zero => simp [cell]
  | succ j ih => rw [step]; omega

private lemma unique (i j u v : ℕ) (h : cell i j = cell u v) : i = u ∧ j = v := by
  induction j generalizing v with
  | zero =>
    cases v with
    | zero => simp [cell] at h; omega
    | succ v =>
      rw [step] at h
      change i + 1 + (i+1)/2 = _ at h
      omega
  | succ j ih =>
    rw [step] at h
    cases v with
    | zero =>
      change _ = u + 1 + (u+1)/2 at h
      omega
    | succ v =>
      rw [step] at h
      have := ih v (by omega)
      omega

private lemma cover (x : ℕ) (hx : 0 < x) : ∃ i j, cell i j = x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases e : x % 3 = 2
    · obtain ⟨i,j,h⟩ := ih (x/3+1) (by omega) (by omega)
      exact ⟨i,j+1,by rw [step,h]; omega⟩
    · refine ⟨x - x/3 - 1,0,?_⟩
      simp only [cell, Function.iterate_zero_apply]
      omega

private lemma entry (i j : ℕ) : D (i+1) (j+1) = cell i j := by
  simp [D, (start i).1, cell]

end OMA.S_oeis_a191450_c2

open OMA.S_oeis_a191450_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a191450_c2.main := by
  constructor
  · rintro (_|i) (_|j) hi hj <;> try omega
    rw [entry, (start i).2]
    clear hj
    induction j with
    | zero => simp [cell]; ring
    | succ j ih =>
      have hp := pos i j
      rw [step, Nat.cast_sub (by omega : 1 ≤ 3 * cell i j), pow_succ]
      push_cast at *
      linarith
  · intro x hx
    obtain ⟨i,j,h⟩ := cover x hx
    refine ⟨(i+1,j+1), ⟨by simp,by simp,by simpa only [entry] using h⟩,?_⟩
    rintro ⟨_|u,_|v⟩ ⟨hu,hv,he⟩ <;> simp only at * <;> try omega
    rw [entry] at he
    obtain ⟨rfl,rfl⟩ := unique u v i j (he.trans h.symm)
    rfl
