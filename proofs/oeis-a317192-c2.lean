import OMAStatements.S_oeis_a317192_c2
open OMA.S_oeis_a317192_c2

variable {w : ℕ → Fin 3}

private lemma block (h : trib w) (i : ℕ) :
    count w 0 (pos w i) = i ∧ count w 1 (pos w i) = count w 0 i := by
  induction i with
  | zero => simp [pos, count]
  | succ i ih =>
    have e : pos w (i+1) = pos w i + 1 + (if w i = 0 then 1 else 0) +
        (if w i = 1 then 1 else 0) := by unfold pos; rw [count, count]; omega
    obtain ⟨a,b,c⟩ := h i
    rcases show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega with t|t|t
    · simp [e, t, count, a, b t, ih]
    · simp [e, t, count, a, c t, ih]
    · simp [e, t, count, a, ih]

private lemma locate (h : trib w) (n : ℕ) :
    (w n = 0 → ∃ k, n = pos w k) ∧
    (w n = 1 → ∃ k, n = pos w (pos w k) + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let i := Nat.findGreatest (fun j => pos w j ≤ n) n
    have lo : pos w i ≤ n := Nat.findGreatest_spec (P := fun j => pos w j ≤ n)
      (Nat.zero_le n) (by simp [pos, count])
    have hi : n < pos w (i+1) := by
      by_contra! hn
      have le : i+1 ≤ n := by unfold pos at hn; omega
      have : i+1 ≤ i := Nat.le_findGreatest le hn
      omega
    obtain ⟨a,b,c⟩ := h i
    by_cases eq : n = pos w i
    · exact ⟨fun _ => ⟨i, eq⟩, by rw [eq,a]; simp⟩
    have lt : i < n := by unfold pos at lo eq; omega
    unfold pos at hi
    rw [count, count] at hi
    rcases show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega with t|t|t
    · have en : n = pos w i + 1 := by simp [t] at hi; unfold pos at *; omega
      obtain ⟨k,hk⟩ := (ih i lt).1 t
      exact ⟨by rw [en,b t]; simp, fun _ => ⟨k, by rw [en, ← hk]⟩⟩
    · have en : n = pos w i + 1 := by simp [t] at hi; unfold pos at *; omega
      simp [en,c t]
    · simp [t] at hi; unfold pos at lo eq; omega

private lemma mex (a b p : ℕ → ℕ) (start : a 0 = 1)
    (step : ∀ i, a i < a (i+1) ∧ a (i+1) ≤ a i + 2)
    (gap : ∀ k, a (p k) + 1 = b k ∧ a (p k + 1) = b k + 1)
    (cover : ∀ i, a (i+1) = a i + 2 → ∃ k ≤ i, i = p k)
    (i : ℕ) : IsLeast {v | free a b i v} (a i) := by
  have m : StrictMono a := strictMono_nat_of_lt_succ fun j => (step j).1
  constructor
  · refine ⟨by have := m.monotone (Nat.zero_le i); omega, fun j hj =>
      ⟨(m hj).ne', ?_⟩⟩
    obtain ⟨u,v⟩ := gap j
    by_cases t : i ≤ p j
    · have := m.monotone t; omega
    · have := m.monotone (show p j + 1 ≤ i by omega); omega
  · intro v hv
    change free a b i v at hv
    induction i with
    | zero => have := hv.1; omega
    | succ i ih =>
      have le := ih ⟨hv.1, fun j hj => hv.2 j (by omega)⟩
      have ne := (hv.2 i (by omega)).1
      have := step i
      by_contra! bad
      obtain ⟨k,hk,eq⟩ := cover i (by omega)
      have nk := (hv.2 k (by omega)).2
      have g := (gap k).1
      rw [← eq] at g
      omega

private def X (w : ℕ → Fin 3) (i : ℕ) := i + 1 + count w 0 i
private def D (w : ℕ → Fin 3) (i : ℕ) := i + 1 + count w 1 i

private lemma candidates (h : trib w) (i : ℕ) :
    IsLeast {v | free (X w) (X w+D w) i v} (X w i) ∧
    IsLeast {v | free (D w) (X w+X w+D w) i v} (D w i) := by
  constructor
  · apply mex _ _ (pos w) rfl
    · intro j; unfold X; rw [count]; split <;> omega
    · intro k
      simp only [Pi.add_apply, X, D, count, (h k).1, if_true, (block h k).1]
      unfold pos; omega
    · intro j hj
      unfold X at hj; rw [count] at hj
      obtain ⟨k,e⟩ := (locate h j).1 (by split at hj <;> omega)
      exact ⟨k, by unfold pos at e; omega, e⟩
  · apply mex _ _ (fun k => pos w (pos w k) + 1) rfl
    · intro j; unfold D; rw [count]; split <;> omega
    · intro k
      have t := (h (pos w k)).2.1 (h k).1
      simp only [Pi.add_apply, X, D, count, t, (h (pos w k)).1,
        (block h (pos w k)).2, (block h k).1]
      have u := block h k
      simp only [pos] at *
      norm_num
      omega
    · intro j hj
      unfold D at hj; rw [count] at hj
      obtain ⟨k,e⟩ := (locate h j).2 (by split at hj <;> omega)
      exact ⟨k, by unfold pos at e; omega, e⟩

private lemma agree {x d : ℕ → ℕ} (g : greedy x d) (h : trib w) (i : ℕ) :
    x i = X w i ∧ d i = D w i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have fx (v) : free x (x+d) i v ↔ free (X w) (X w+D w) i v := by
      unfold free
      simp only [Pi.add_apply]
      exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj =>
        by rw [(ih j hj).1, (ih j hj).2]
    have fd (v) : free d (x+x+d) i v ↔ free (D w) (X w+X w+D w) i v := by
      unfold free
      simp only [Pi.add_apply]
      exact and_congr_right fun _ => forall_congr' fun j => forall_congr' fun hj =>
        by rw [(ih j hj).1, (ih j hj).2]
    obtain ⟨gx,gd⟩ := g i
    obtain ⟨cx,cd⟩ := candidates h i
    have ex := le_antisymm (gx.2 ((fx _).mpr cx.1)) (cx.2 ((fx _).mp gx.1))
    refine ⟨ex, le_antisymm (gd.2 ⟨(fd _).mpr cd.1, (fx _).mpr ?_⟩)
      (cd.2 ((fd _).mp gd.1.1))⟩
    rw [ex]
    refine ⟨by unfold X; omega, fun j hj => ?_⟩
    simp only [Pi.add_apply, X, D]
    have m (c : Fin 3) : count w c j ≤ count w c i :=
      monotone_nat_of_le_succ (f := count w c) (fun k => by rw [count]; omega) hj.le
    have := m 0
    have := m 1
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a317192_c2.main := by
  intro x d w g h
  have z : w 0 = 0 := (h 0).1
  dsimp only
  constructor
  · rw [(agree g h 0).1, (agree g h 0).2]
    norm_num [X, D, count, z]
  intro i
  rw [(agree g h i).1, (agree g h i).2, (agree g h (i+1)).1, (agree g h (i+1)).2]
  simp only [X, D, count]
  split_ifs <;> omega
