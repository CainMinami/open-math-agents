import OMAStatements.S_mo_344378_c2
import Mathlib

/-!
Proof for `mo-344378-c2`: expand `M * a ^ k` by the identity after writing `a` as four squares,
apply this to each term of a representation of `n / M`, and add `n % M` ones.
-/

namespace Mo344378C2

open OMA.S_mo_344378_c2

/-- A weighted sum of even powers of integers is a sum of even powers of naturals, with the
number of terms equal to the total weight. -/
lemma expand (k : ℕ) (f : ℕ × ℤ × ℤ × ℤ × ℤ → ℤ) (T : List (ℕ × ℤ × ℤ × ℤ × ℤ)) :
    ∃ l : List ℕ, l.length = (T.map fun t => t.1).sum ∧
      (((l.map (· ^ (2 * k))).sum : ℕ) : ℤ) =
        (T.map fun t => (t.1 : ℤ) * f t ^ (2 * k)).sum := by
  induction T with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons t T ih =>
    obtain ⟨l, h1, h2⟩ := ih
    refine ⟨List.replicate t.1 (f t).natAbs ++ l, by simp [h1], ?_⟩
    rw [List.map_append, List.sum_append, Nat.cast_add, h2, List.map_cons, List.sum_cons,
      List.map_replicate, List.sum_replicate, smul_eq_mul]
    push_cast
    rw [pow_mul, pow_mul, sq_abs]

lemma one_term {k M : ℕ} {T : List (ℕ × ℤ × ℤ × ℤ × ℤ)} (h : ∀ x y z w : ℤ,
    (M : ℤ) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) ^ k =
      (T.map fun t => (t.1 : ℤ) *
        (t.2.1 * x + t.2.2.1 * y + t.2.2.2.1 * z + t.2.2.2.2 * w) ^ (2 * k)).sum) (a : ℕ) :
    ∃ l : List ℕ, l.length = (T.map fun t => t.1).sum ∧
      (l.map (· ^ (2 * k))).sum = M * a ^ k := by
  obtain ⟨x, y, z, w, hx⟩ := Nat.sum_four_squares a
  obtain ⟨l, h1, h2⟩ := expand k
    (fun t => t.2.1 * x + t.2.2.1 * y + t.2.2.2.1 * z + t.2.2.2.2 * w) T
  refine ⟨l, h1, ?_⟩
  have h3 := h x y z w
  rw [← h2] at h3
  have h4 : ((x : ℤ) ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) = (a : ℤ) := by exact_mod_cast hx
  rw [h4] at h3
  exact_mod_cast h3.symm

lemma all_terms {k M S : ℕ} (h : ∀ a : ℕ, ∃ l : List ℕ, l.length = S ∧
    (l.map (· ^ (2 * k))).sum = M * a ^ k) (L : List ℕ) :
    ∃ l : List ℕ, l.length = L.length * S ∧
      (l.map (· ^ (2 * k))).sum = M * (L.map (· ^ k)).sum := by
  induction L with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a L ih =>
    obtain ⟨l, h1, h2⟩ := ih
    obtain ⟨m, h3, h4⟩ := h a
    refine ⟨m ++ l, by rw [List.length_append, h1, h3, List.length_cons]; ring, ?_⟩
    rw [List.map_append, List.sum_append, h2, h4, List.map_cons, List.sum_cons]
    ring

lemma step (k : ℕ) (hI : HilbertIdentity k) (hW : Waring k) : Waring (2 * k) := by
  obtain ⟨M, T, hM, h⟩ := hI
  obtain ⟨g, hg⟩ := hW
  refine ⟨g * (T.map fun t => t.1).sum + M, fun n => ?_⟩
  obtain ⟨L, hL, hLs⟩ := hg (n / M)
  obtain ⟨l, h1, h2⟩ := all_terms (one_term h) L
  refine ⟨l ++ List.replicate (n % M) 1, ?_, ?_⟩
  · rw [List.length_append, List.length_replicate, h1]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hL) (Nat.mod_lt _ hM).le
  · rw [List.map_append, List.sum_append, h2, hLs]
    simp [Nat.div_add_mod]

lemma waring_two : Waring 2 := by
  refine ⟨4, fun n => ?_⟩
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  exact ⟨[a, b, c, d], by simp, by simp [← h]; ring⟩

lemma id2 : HilbertIdentity 2 := by
  refine ⟨6, [(1, 1, 1, 0, 0), (1, 1, -1, 0, 0), (1, 1, 0, 1, 0), (1, 1, 0, -1, 0),
      (1, 1, 0, 0, 1), (1, 1, 0, 0, -1), (1, 0, 1, 1, 0), (1, 0, 1, -1, 0),
      (1, 0, 1, 0, 1), (1, 0, 1, 0, -1), (1, 0, 0, 1, 1), (1, 0, 0, 1, -1)], by norm_num, ?_⟩
  intro x y z w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

lemma id3 : HilbertIdentity 3 := by
  refine ⟨120, [(1, 1, 1, 1, 1), (1, 1, 1, 1, -1), (1, 1, 1, -1, 1), (1, 1, 1, -1, -1),
      (1, 1, -1, 1, 1), (1, 1, -1, 1, -1), (1, 1, -1, -1, 1), (1, 1, -1, -1, -1),
      (8, 1, 1, 0, 0), (8, 1, -1, 0, 0), (8, 1, 0, 1, 0), (8, 1, 0, -1, 0),
      (8, 1, 0, 0, 1), (8, 1, 0, 0, -1), (8, 0, 1, 1, 0), (8, 0, 1, -1, 0),
      (8, 0, 1, 0, 1), (8, 0, 1, 0, -1), (8, 0, 0, 1, 1), (8, 0, 0, 1, -1),
      (64, 1, 0, 0, 0), (64, 0, 1, 0, 0), (64, 0, 0, 1, 0), (64, 0, 0, 0, 1)], by norm_num, ?_⟩
  intro x y z w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

lemma id4 : HilbertIdentity 4 := by
  refine ⟨5040, [(6, 2, 0, 0, 0), (6, 0, 2, 0, 0), (6, 0, 0, 2, 0), (6, 0, 0, 0, 2),
      (60, 1, 1, 0, 0), (60, 1, -1, 0, 0), (60, 1, 0, 1, 0), (60, 1, 0, -1, 0),
      (60, 1, 0, 0, 1), (60, 1, 0, 0, -1), (60, 0, 1, 1, 0), (60, 0, 1, -1, 0),
      (60, 0, 1, 0, 1), (60, 0, 1, 0, -1), (60, 0, 0, 1, 1), (60, 0, 0, 1, -1),
      (1, 2, 1, 1, 0), (1, 2, 1, -1, 0), (1, 2, -1, 1, 0), (1, 2, -1, -1, 0),
      (1, 2, 1, 0, 1), (1, 2, 1, 0, -1), (1, 2, -1, 0, 1), (1, 2, -1, 0, -1),
      (1, 2, 0, 1, 1), (1, 2, 0, 1, -1), (1, 2, 0, -1, 1), (1, 2, 0, -1, -1),
      (1, 1, 2, 1, 0), (1, 1, 2, -1, 0), (1, 1, -2, 1, 0), (1, 1, -2, -1, 0),
      (1, 1, 2, 0, 1), (1, 1, 2, 0, -1), (1, 1, -2, 0, 1), (1, 1, -2, 0, -1),
      (1, 0, 2, 1, 1), (1, 0, 2, 1, -1), (1, 0, 2, -1, 1), (1, 0, 2, -1, -1),
      (1, 1, 1, 2, 0), (1, 1, 1, -2, 0), (1, 1, -1, 2, 0), (1, 1, -1, -2, 0),
      (1, 1, 0, 2, 1), (1, 1, 0, 2, -1), (1, 1, 0, -2, 1), (1, 1, 0, -2, -1),
      (1, 0, 1, 2, 1), (1, 0, 1, 2, -1), (1, 0, 1, -2, 1), (1, 0, 1, -2, -1),
      (1, 1, 1, 0, 2), (1, 1, 1, 0, -2), (1, 1, -1, 0, 2), (1, 1, -1, 0, -2),
      (1, 1, 0, 1, 2), (1, 1, 0, 1, -2), (1, 1, 0, -1, 2), (1, 1, 0, -1, -2),
      (1, 0, 1, 1, 2), (1, 0, 1, 1, -2), (1, 0, 1, -1, 2), (1, 0, 1, -1, -2),
      (6, 1, 1, 1, 1), (6, 1, 1, 1, -1), (6, 1, 1, -1, 1), (6, 1, 1, -1, -1),
      (6, 1, -1, 1, 1), (6, 1, -1, 1, -1), (6, 1, -1, -1, 1), (6, 1, -1, -1, -1)], by norm_num, ?_⟩
  intro x y z w
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  push_cast
  ring

end Mo344378C2

open Mo344378C2 in
theorem OMA.solution : type_of% @OMA.S_mo_344378_c2.main :=
  ⟨step, ⟨id2, id3, id4⟩, step 2 id2 waring_two, step 4 id4 (step 2 id2 waring_two)⟩
