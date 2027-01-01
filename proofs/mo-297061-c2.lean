import OMAStatements.S_mo_297061_c2

namespace OMA.S_mo_297061_c2

private theorem transfer (f t : ℕ → ℕ) (ht : Monotone t) (h : Computes f t) :
    DecidesGraph f (fun n => t n + 2) := by
  obtain ⟨p, hp⟩ := h
  refine ⟨.seq (.call p) (.set 2 (.eq 2 1)), fun x y => ?_⟩
  obtain ⟨s, n, hr, hs, hn⟩ := hp x
  have hc := Run.call (s := start x y) hr
  refine ⟨_, _, Run.seq hc (Run.set _ 2 (.eq 2 1)), ?_, ?_⟩
  · simp [Op.eval, start, hs]
  · have := ht (Nat.le_add_right x.size y.size)
    dsimp; omega

private def scan : Prog :=
  .loop 2 1 (.seq (.set 2 (.twice 2)) (.set 3 (.inc 3)))

private def frame (x y i : ℕ) : Store := ![x, y, 2^i, i]

private theorem advance (x y i : ℕ) :
    Run (.seq (.set 2 (.twice 2)) (.set 3 (.inc 3)))
      (frame x y i) (frame x y (i+1)) 2 := by
  have h := Run.seq (Run.set (frame x y i) 2 (.twice 2)) (Run.set _ 3 (.inc 3))
  convert h using 1
  funext r
  fin_cases r <;> simp [frame, Op.eval, pow_succ]

private theorem scan_spec (x y i d : ℕ) (bound : y ≤ 2^(i+d))
    (low : 2^x = y → i ≤ x) :
    ∃ j n, Run scan (frame x y i) (frame x y j) n ∧ n ≤ 3*d+1 ∧
      (2^x = y → x = j) := by
  induction d generalizing i with
  | zero =>
    simp only [Nat.add_zero] at bound
    refine ⟨i, 1, Run.stop bound, by omega, fun e => le_antisymm ?_ (low e)⟩
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (e ▸ bound : 2^x ≤ 2^i)
  | succ d ih =>
    by_cases h : 2^i < y
    · obtain ⟨j,n,r,b,e⟩ := ih (i+1) (by rwa [show i+1+d = i+d.succ by omega]) (by
        intro eq
        by_contra! bad
        exact h.not_ge (eq ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (show x ≤ i by omega) :
          y ≤ 2^i))
      exact ⟨j, _, Run.step h (advance x y i) r, by omega, e⟩
    · refine ⟨i, 1, Run.stop (le_of_not_gt h), by omega, fun e => le_antisymm ?_ (low e)⟩
      by_contra! bad
      exact h (e ▸ Nat.pow_lt_pow_right (by decide : 1 < 2) bad)

private def finish : Prog :=
  .seq (.set 3 (.eq 3 0)) (.seq (.set 2 (.eq 2 1)) (.set 2 (.minimum 2 3)))

private theorem graph : DecidesGraph (fun x => 2 ^ x) (fun n => 4*n+6) := by
  refine ⟨.seq (.set 2 (.inc 2)) (.seq scan finish), fun x y => ?_⟩
  have init : Run (.set 2 (.inc 2)) (start x y) (frame x y 0) 1 := by
    convert Run.set (start x y) 2 (.inc 2) using 1
    funext r
    fin_cases r <;> simp [frame, start, Op.eval]
  obtain ⟨j,n,r,b,e⟩ := scan_spec x y 0 y.size
    (by simpa using (Nat.size_le.mp (le_refl y.size)).le) (by simp)
  have last := Run.seq (Run.set (frame x y j) 3 (.eq 3 0))
    (Run.seq (Run.set _ 2 (.eq 2 1)) (Run.set _ 2 (.minimum 2 3)))
  refine ⟨_, _, Run.seq init (Run.seq r last), ?_, by dsimp; omega⟩
  by_cases h : j = x
  · subst j
    simp [Op.eval, frame]
    split <;> decide
  · have ne : 2^x ≠ y := fun he => h (e he).symm
    simp [Op.eval, frame, h, ne]

private def Small (s : Store) (k : ℕ) : Prop := ∀ i, s i < 2^k

private theorem initial {x k : ℕ} (h : x < 2^k) : Small (start x 0) k := by
  intro i
  fin_cases i <;> simp [start, h]

private theorem growth {p s u n} (r : Run p s u n) :
    ∀ k, Small s k → Small u (k+n) := by
  induction r with
  | set s i op =>
    intro k h j
    rw [pow_succ]
    by_cases e : j = i
    · subst j
      rw [Function.update_self]
      have pos : 0 < 2^k := by positivity
      cases op with
      | zero => simp [Op.eval, pos]
      | eq a b => simp only [Op.eval]; split <;> omega
      | minimum a b => exact lt_of_le_of_lt (min_le_left _ _) (by have := h a; omega)
      | copy a | inc a | pred a | twice a | half a =>
        have := h a
        simp only [Op.eval]
        omega
    · rw [Function.update_of_ne e]
      have := h j
      omega
  | seq _ _ ih₁ ih₂ =>
    intro k h
    rw [← Nat.add_assoc]
    exact ih₂ _ (ih₁ k h)
  | stop _ =>
    intro k h i
    rw [pow_succ]
    have := h i
    omega
  | step _ _ _ ih₁ ih₂ =>
    intro k h i
    exact lt_of_lt_of_le (ih₂ _ (ih₁ k h) i) (Nat.pow_le_pow_right (by decide) (by omega))
  | call _ ih =>
    intro k h i
    have a := ih k (initial (h 0)) 2
    by_cases e : i = 2
    · subst i
      rw [Function.update_self]
      exact lt_of_lt_of_le a (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Function.update_of_ne e]
      exact lt_of_lt_of_le (h i) (Nat.pow_le_pow_right (by decide) (by omega))

private theorem square_le (m : ℕ) (h : 4 ≤ m) : m*m ≤ 2^m := by
  induction m, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    nlinarith

private theorem gap (c k : ℕ) :
    ∃ x : ℕ, x.size + c * (x.size+1)^k ≤ x := by
  let m := c+k+5
  let x : ℕ := 2^(2^m)
  refine ⟨x, ?_⟩
  have hm : 4 ≤ m := by unfold m; omega
  have hs : x.size + 1 ≤ 2^(m+1) := by
    unfold x
    rw [Nat.size_pow, pow_succ (2 : ℕ) m]
    have := square_le m hm
    nlinarith
  have ha : m+1 ≤ m*m-1 := by
    have : m+2 ≤ m*m := by nlinarith
    omega
  have hb : c+(m+1)*k ≤ m*m-1 := by
    have : c+(m+1)*k+1 ≤ m*m := by unfold m; nlinarith
    omega
  calc
    _ ≤ 2^(m*m-1) + 2^(m*m-1) := by
      apply Nat.add_le_add
      · exact le_trans (by omega : x.size ≤ 2^(m+1)) (Nat.pow_le_pow_right (by decide) ha)
      · calc
          _ ≤ 2^c * (2^(m+1))^k :=
            Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hs k)
          _ = 2^(c+(m+1)*k) := by rw [pow_add (2 : ℕ) c, pow_mul]
          _ ≤ _ := Nat.pow_le_pow_right (by decide) hb
    _ = 2^(m*m) := by
      rw [← Nat.mul_two, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m*m)]
    _ ≤ x := Nat.pow_le_pow_right (by decide) (square_le m hm)

private theorem lower (c k : ℕ) :
    ¬ Computes (fun x => 2 ^ x) (fun n => c * (n+1)^k) := by
  rintro ⟨p, hp⟩
  obtain ⟨x, hx⟩ := gap c k
  obtain ⟨s,n,r,e,b⟩ := hp x
  have h := Nat.size_le.mpr (growth r x.size (initial (Nat.size_le.mp le_rfl)) 2)
  dsimp at b e
  rw [e, Nat.size_pow] at h
  omega

end OMA.S_mo_297061_c2

open OMA.S_mo_297061_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_297061_c2.main :=
  ⟨transfer, graph, lower⟩
