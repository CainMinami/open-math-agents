import OMAStatements.S_mo_228740_c2

open OMA.S_mo_228740_c2 Finset

namespace ChainProof
variable {m n : ℕ} {T : Table m} {p q : Potential m}

lemma latticePart (a : feasible n T p) (b : feasible n T q) :
    feasible n T (p ⊓ q) ∧ feasible n T (p ⊔ q) ∧
    objective n (p ⊓ q) + objective n (p ⊔ q) ≤ objective n p + objective n q := by
  refine ⟨⟨fun i => ?_, fun k h i => ?_, fun k h i j => ?_⟩,
    ⟨fun i => ?_, fun k h i => ?_, fun k h i j => ?_⟩, ?_⟩
  · simp [a.1, b.1]
  · simp [a.2.1 k h, b.2.1 k h]
  · exact (min_le_min (a.2.2 k h i j) (b.2.2 k h i j)).trans_eq
      (min_add_add_right _ _ _)
  · simp [a.1, b.1]
  · simp [a.2.1 k h, b.2.1 k h]
  · exact (max_le_max (a.2.2 k h i j) (b.2.2 k h i j)).trans_eq
      (max_add_add_right _ _ _)
  · unfold objective
    rw [← neg_add, ← neg_add, ← sum_add_distrib, ← sum_add_distrib]
    apply le_of_eq
    congr 1
    apply sum_congr rfl
    intro k _
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => min_add_max (p k i) (q k i)

def links (n : ℕ) (T : Table m) (p : Potential m) :=
  ∀ k, k < n → ∀ j, ∃ i, p (k+1) j = p k i + T k i j

noncomputable def dist [NeZero m] (T : Table m) : Potential m
  | 0 => fun _ => 0
  | k+1 => fun j => univ.inf' univ_nonempty (fun i => dist T k i + T k i j)

lemma construct [NeZero m] (n : ℕ) (T : Table m) :
    ∃ p, feasible n T p ∧ links n T p := by
  refine ⟨fun k i => if k ≤ n then dist T k i else 0, ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [dist]
  · intro k h i
    simp [not_le.mpr h]
  · intro k h i j
    simp only [if_pos (Nat.succ_le_of_lt h), if_pos h.le, dist]
    exact inf'_le _ (mem_univ i)
  · intro k h j
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := Fin m))
      (fun i => dist T k i + T k i j)
    exact ⟨i, by simp only [if_pos (Nat.succ_le_of_lt h), if_pos h.le, dist]; exact hi⟩

lemma greatest (a : feasible n T p) (l : links n T p) (b : feasible n T q) :
    ∀ k, k ≤ n → ∀ i, q k i ≤ p k i := by
  intro k
  induction k with
  | zero => intro _ i; simp [a.1, b.1]
  | succ k ih =>
    intro h j
    obtain ⟨i, e⟩ := l k h j
    rw [e]
    exact (b.2.2 k h i j).trans (add_le_add_left (ih (by omega) i) _)

lemma optimal (a : feasible n T p) (l : links n T p) : minimizes n T p := by
  refine ⟨a, fun q b => neg_le_neg (sum_le_sum fun k hk => sum_le_sum fun i _ => ?_)⟩
  exact greatest a l b k (Nat.le_of_lt_succ (mem_range.mp hk)) i

lemma uniqueOpt (a : feasible n T p) (l : links n T p) (b : minimizes n T q) :
    q = p := by
  funext k i
  by_cases h : k ≤ n
  · have g := greatest a l b.1
    apply (g k h i).eq_or_lt.resolve_right
    intro lt
    apply (b.2 p a).not_gt
    unfold objective
    apply neg_lt_neg
    refine sum_lt_sum (fun r hr => sum_le_sum fun j _ =>
      g r (Nat.le_of_lt_succ (mem_range.mp hr)) j) ?_
    exact ⟨k, mem_range.mpr (Nat.lt_succ_of_le h),
      sum_lt_sum (fun j _ => g k h j) ⟨i, mem_univ _, lt⟩⟩
  · rw [a.2.1 k (by omega), b.1.2.1 k (by omega)]

lemma tracePath (l : links n T p) : ∀ r, r ≤ n → ∀ j, ∃ x, tight r T p x ∧ x r = j := by
  intro r
  induction r with
  | zero => exact fun _ j => ⟨fun _ => j, fun k h => by omega, rfl⟩
  | succ r ih =>
    intro h j
    obtain ⟨i, e⟩ := l r h j
    obtain ⟨x, hx, xi⟩ := ih (by omega) i
    refine ⟨Function.update x (r+1) j, ?_, by simp⟩
    intro k hk
    by_cases kr : k = r
    · subst k
      simpa [Function.update_of_ne (show r ≠ r+1 by omega), xi] using e
    · rw [Function.update_of_ne (show k+1 ≠ r+1 by omega),
          Function.update_of_ne (show k ≠ r+1 by omega)]
      exact hx k (by omega)

lemma bound (a : feasible n T p) (x : Path m) :
    ∀ r, r ≤ n → p r (x r) ≤ cost r T x ∧
      (tight r T p x ↔ p r (x r) = cost r T x) := by
  intro r
  induction r with
  | zero => simp [tight, cost, a.1]
  | succ r ih =>
    intro h
    obtain ⟨u, v⟩ := ih (by omega)
    have w := a.2.2 r h (x r) (x (r+1))
    rw [show cost (r+1) T x = cost r T x + T r (x r) (x (r+1)) from sum_range_succ _ _]
    refine ⟨by linarith, ?_, ?_⟩
    · intro t
      rw [t r (by omega), v.mp (fun k hk => t k (by omega))]
    · intro e k hk
      by_cases kr : k = r
      · subst k; linarith
      · exact v.mpr (by linarith) k (by omega)

end ChainProof
open ChainProof

theorem OMA.solution : type_of% @OMA.S_mo_228740_c2.main := by
  intro m n inst T _
  obtain ⟨d, a, l⟩ := construct n T
  refine ⟨fun _ _ => latticePart, ⟨d, optimal a l⟩, ?_⟩
  intro p b
  have eq := uniqueOpt a l b
  subst p
  obtain ⟨j, _, hj⟩ := exists_min_image univ (d n) univ_nonempty
  obtain ⟨z, tz, ez⟩ := tracePath l n le_rfl j
  have hz := (bound a z n le_rfl).2.mp tz
  rw [ez] at hz
  refine ⟨l, ⟨z, tz, fun i => by rw [ez]; exact hj i (mem_univ _)⟩, ?_⟩
  intro x
  obtain ⟨u, v⟩ := bound a x n le_rfl
  constructor
  · rintro ⟨t, f⟩ y
    rw [← v.mp t]
    exact (f _).trans (bound a y n le_rfl).1
  · intro h
    have g : ∀ i, cost n T x ≤ d n i := fun i =>
      (h z).trans (hz.ge.trans (hj i (mem_univ _)))
    exact ⟨v.mpr (le_antisymm u (g _)), fun i => u.trans (g i)⟩
