import OMAStatements.S_oeis_a289077

open OMA.S_oeis_a289077

def Z (w : List Bool) := false :: w
def I (w : List Bool) := true :: w

-- Each block starts in 1. Move this 1 to the previous block, so every
-- cut now has the same scanner state. The last four cases are the tails.
inductive Good : List Bool → Prop
  | a {w} : Good w → Good (I w)
  | b {w} : Good w → Good (Z (I (I w)))
  | c {w} : Good w → Good (Z (Z (I (I w))))
  | d {w} : Good w → Good (Z (Z (Z (I (I w)))))
  | e {w} : Good w → Good (Z (Z (I (Z (I (I w))))))
  | f {w} : Good w → Good (Z (Z (Z (Z (I (Z (I (I w))))))))
  | g {w} : Good w → Good (Z (Z (Z (Z (I (Z (Z (I (I w)))))))))
  | h : Good (Z [])
  | i : Good (Z (Z []))
  | j : Good (Z (Z (Z [])))
  | k : Good (Z (Z (Z (Z (I (Z []))))))

def rest : List Bool → List Bool
  | [] => []
  | true :: w => true :: rest w
  | false :: w => false :: false :: rewrite w

theorem lead (w) : rewrite (true :: w) = true :: rest w := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [rewrite, rest, ih]

theorem step {w} (path : Good w) : Good (rest w) := by
  induction path <;> simp only [Z, I, rest, rewrite, lead, List.cons_append, List.nil_append] at *
  all_goals repeat first | assumption | constructor

def head : List Bool :=
  [false, false, true, false, true, false, false, true, false, false,
   false, true, true, false, false, true, false, false, true]

theorem form (k) : ∃ w, word (k+6) = head ++ true :: w ∧ Good w := by
  induction k with
  | zero => exact ⟨_, rfl, .a (.d (.e (.a (.f (.d .h)))))⟩
  | succ k ih =>
    obtain ⟨w, eq, hw⟩ := ih
    change ∃ u, rewrite (word (k+6)) = head ++ true :: u ∧ Good u
    rw [eq]
    refine ⟨_, ?_, .a (.d (.e (step hw)))⟩
    simp only [head, Z, I, rewrite, lead, List.cons_append, List.nil_append]

def L (w : List Bool) : ℕ → ℤ
  | 0 => w.length
  | i+1 => L (rewrite w) i

def P (w) := L w 7 = 2*L w 6 + L w 5 - 4*L w 4 + 2*L w 3 + L w 2 - 2*L w 1 + L w 0

set_option maxRecDepth 2048 in
theorem lengths {w} (path : Good w) : P (true :: w) := by
  induction path <;>
    simp only [P, L, Z, I, rest, rewrite, lead, List.cons_append, List.nil_append,
      List.length_nil, List.length_cons] at * <;> omega

set_option maxRecDepth 4096 in
theorem recLen (k) : P (word (k+6)) := by
  obtain ⟨w, eq, hw⟩ := form k
  rw [eq]
  have h := lengths hw
  simp only [P, L, head, rewrite, lead, List.cons_append, List.nil_append,
    List.length_cons] at h ⊢
  omega

-- The statement follows the table and starts the recurrence at index 10.
-- Starting it at 7 would give 75 in place of the actual length 74.
theorem OMA.solution : type_of% @OMA.S_oeis_a289077.main := by
  intro n
  induction n using reference.induct <;> try decide +kernel
  rename_i n a b c d e f g
  rw [reference, ← a, ← b, ← c, ← d, ← e, ← f, ← g]
  match n with
  | 0 | 1 | 2 => decide +kernel
  | k+3 => exact recLen k
