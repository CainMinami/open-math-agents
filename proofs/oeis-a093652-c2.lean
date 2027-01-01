import OMAStatements.S_oeis_a093652_c2

-- Upstream: lefttosolve statements/oeis-a093652-c2.lean (declaration OMA.S_oeis_a093652_c2.main)
-- Credit: @TataSatyaPratheek
-- Proof: call a row prefix closed when none of its adjacent pairs x, y has 7y <= 11x; one round of
-- `ins` leaves a closed prefix in place, so it is a prefix of every later row. Frontier: if the row
-- is P ++ X :: Y :: r with P ++ [X] closed, 0 < Y <= X and 4X < 7Y, then three rounds give the row
-- P ++ [X, X+Y] ++ (2X+3Y) :: (X+2Y) :: r' with P ++ [X, X+Y, 2X+3Y] closed, and the new pair
-- (2X+3Y, X+2Y) satisfies the same inequalities. From (1, 1) the frontier values X_k and X_k + Y_k
-- satisfy b's recurrence, so S(3k) has the closed prefix b(1), ..., b(2k+1).

namespace OMA.P_oeis_a093652_c2
open OMA.S_oeis_a093652_c2

/-- No adjacent pair of the row is insertable. -/
def Cl : List ℤ → Prop
  | x :: y :: l => ¬ (7 * y ≤ 11 * x) ∧ Cl (y :: l)
  | _ => True

theorem ins_head (x : ℤ) (r : List ℤ) : ∃ r', ins (x :: r) = x :: r' := by
  cases r with
  | nil => exact ⟨[], rfl⟩
  | cons y l =>
    unfold ins
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

theorem ins_pre : ∀ (p : List ℤ) (x : ℤ) (r : List ℤ), Cl (p ++ [x]) →
    ins (p ++ x :: r) = p ++ ins (x :: r)
  | [], _, _, _ => rfl
  | [a], x, r, h => by
    have h' : ¬ (7 * x ≤ 11 * a) := h.1
    show ins (a :: x :: r) = a :: ins (x :: r)
    rw [ins, if_neg h']
  | a :: c :: p, x, r, h => by
    have h1 : ¬ (7 * c ≤ 11 * a) := h.1
    have h2 : Cl (c :: p ++ [x]) := h.2
    have ih := ins_pre (c :: p) x r h2
    show ins (a :: c :: (p ++ x :: r)) = a :: (c :: p ++ ins (x :: r))
    rw [ins, if_neg h1]
    exact congrArg (a :: ·) ih

theorem cl_snoc : ∀ (p : List ℤ) (x y : ℤ), Cl (p ++ [x]) → ¬ (7 * y ≤ 11 * x) →
    Cl (p ++ [x, y])
  | [], _, _, _, hy => ⟨hy, trivial⟩
  | [_], _, _, h, hy => ⟨h.1, hy, trivial⟩
  | _ :: c :: p, x, y, h, hy => ⟨h.1, cl_snoc (c :: p) x y h.2 hy⟩

theorem persist (Q : List ℤ) (hQ : Cl Q) (hne : Q ≠ []) (t : ℕ) (r : List ℤ)
    (ht : S t = Q ++ r) : ∀ m, t ≤ m → ∃ r', S m = Q ++ r' := by
  obtain ⟨p, x, rfl⟩ : ∃ p x, Q = p ++ [x] := ⟨Q.dropLast, Q.getLast hne,
    (List.dropLast_append_getLast hne).symm⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ⟨r, ht⟩
  | succ m _ ih =>
    obtain ⟨r', hr'⟩ := ih
    obtain ⟨r'', hr''⟩ := ins_head x r'
    refine ⟨r'', ?_⟩
    show ins (S m) = _
    rw [hr', List.append_assoc, List.singleton_append, ins_pre p x r' hQ, hr'']
    simp

/-- The frontier pair `(X_k, Y_k)`: `(1, 1)`, then `(2X + 3Y, X + 2Y)`. -/
def XY : ℕ → ℤ × ℤ
  | 0 => (1, 1)
  | k + 1 => (2 * (XY k).1 + 3 * (XY k).2, (XY k).1 + 2 * (XY k).2)

theorem XY_b : ∀ k, bZero (2 * k) = (XY k).1 ∧ bZero (2 * k + 1) = (XY k).1 + (XY k).2
  | 0 => ⟨rfl, rfl⟩
  | 1 => ⟨rfl, rfl⟩
  | k + 2 => by
    obtain ⟨h1, h2⟩ := XY_b k
    obtain ⟨h3, h4⟩ := XY_b (k + 1)
    have e1 : bZero (2 * (k + 2)) = 4 * bZero (2 * (k + 1)) - bZero (2 * k) := by
      rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring, bZero]
    have e2 : bZero (2 * (k + 2) + 1) = 4 * bZero (2 * (k + 1) + 1) - bZero (2 * k + 1) := by
      rw [show 2 * (k + 2) + 1 = (2 * k + 1) + 4 by ring,
        show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, bZero]
    rw [e1, e2, h1, h2, h3, h4]
    simp only [XY]
    constructor <;> ring

theorem XY_pos : ∀ k, 0 < (XY k).2 ∧ (XY k).2 ≤ (XY k).1 ∧ 4 * (XY k).1 < 7 * (XY k).2
  | 0 => by simp [XY]
  | k + 1 => by
    obtain ⟨h1, h2, h3⟩ := XY_pos k
    simp only [XY]
    refine ⟨by omega, by omega, by omega⟩

/-- Three rounds move the frontier from `(X, Y)` to `(2X + 3Y, X + 2Y)` and fix `X + Y` and
`2X + 3Y` after `X`. -/
theorem three_rounds (t : ℕ) (P : List ℤ) (X Y : ℤ) (r : List ℤ)
    (ht : S t = P ++ X :: Y :: r) (hc : Cl (P ++ [X])) (h0 : 0 < Y) (h1 : Y ≤ X)
    (h2 : 4 * X < 7 * Y) :
    ∃ r', S (t + 3) = (P ++ [X, X + Y]) ++ (2 * X + 3 * Y) :: (X + 2 * Y) :: r' ∧
      Cl ((P ++ [X, X + Y]) ++ [2 * X + 3 * Y]) := by
  have c1 : Cl (P ++ [X, X + Y]) := cl_snoc P X (X + Y) hc (by omega)
  have c1' : Cl ((P ++ [X]) ++ [X + Y]) := by simpa using c1
  have c2 : Cl ((P ++ [X, X + Y]) ++ [2 * X + 3 * Y]) := by
    have := cl_snoc (P ++ [X]) (X + Y) (2 * X + 3 * Y) c1' (by omega)
    simpa using this
  -- round 1
  obtain ⟨r1, hr1⟩ := ins_head Y r
  have s1 : S (t + 1) = (P ++ [X]) ++ (X + Y) :: Y :: r1 := by
    show ins (S t) = _
    rw [ht, ins_pre P X _ hc, ins, if_pos (by omega), hr1]
    simp
  -- round 2
  obtain ⟨r2, hr2⟩ := ins_head Y r1
  have s2 : S (t + 2) = (P ++ [X]) ++ (X + Y) :: (X + 2 * Y) :: Y :: r2 := by
    show ins (S (t + 1)) = _
    rw [s1, ins_pre (P ++ [X]) (X + Y) _ c1', ins, if_pos (by omega), hr2]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    ring_nf
  -- round 3
  obtain ⟨r3, hr3⟩ := ins_head (X + 2 * Y) (Y :: r2)
  refine ⟨r3, ?_, c2⟩
  show ins (S (t + 2)) = _
  rw [s2, ins_pre (P ++ [X]) (X + Y) _ c1', ins, if_pos (by omega), hr3]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  ring_nf

theorem inv (k : ℕ) : ∃ r, S (3 * k) =
    (List.range (2 * k)).map bZero ++ (XY k).1 :: (XY k).2 :: r ∧
    Cl ((List.range (2 * k)).map bZero ++ [(XY k).1]) := by
  induction k with
  | zero => exact ⟨[], rfl, trivial⟩
  | succ k ih =>
    obtain ⟨r, hr, hc⟩ := ih
    obtain ⟨h0, h1, h2⟩ := XY_pos k
    obtain ⟨r', hr', hc'⟩ := three_rounds (3 * k) _ _ _ r hr hc h0 h1 h2
    obtain ⟨e1, e2⟩ := XY_b k
    have hP : (List.range (2 * k)).map bZero ++ [(XY k).1, (XY k).1 + (XY k).2] =
        (List.range (2 * (k + 1))).map bZero := by
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, List.range_succ, List.range_succ]
      simp [e1, e2]
    refine ⟨r', ?_, ?_⟩
    · rw [show 3 * (k + 1) = 3 * k + 3 by ring, hr', hP]
      simp [XY]
    · rw [← hP]
      simpa [XY] using hc'

end OMA.P_oeis_a093652_c2

open OMA.P_oeis_a093652_c2 OMA.S_oeis_a093652_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a093652_c2.main := by
  intro n hn
  refine ⟨3 * n, fun m hm => ?_⟩
  obtain ⟨r, hr, hc⟩ := inv n
  have hQ : (List.range (2 * n)).map bZero ++ [(XY n).1] = (List.range (2 * n + 1)).map bZero := by
    rw [List.range_succ]
    simp [(XY_b n).1]
  rw [hQ] at hc
  have ht : S (3 * n) = (List.range (2 * n + 1)).map bZero ++ (XY n).2 :: r := by
    rw [hr, ← hQ]
    simp
  obtain ⟨r', hr'⟩ := persist _ hc (by simp) (3 * n) _ ht m hm
  rw [hr', List.getElem?_append_left (by simp; omega)]
  simp [List.getElem?_range (show n - 1 < 2 * n + 1 by omega), b]
