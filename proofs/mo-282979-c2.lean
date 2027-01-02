import OMAStatements.S_mo_282979_c2

open OMA.S_mo_282979_c2

namespace SupportSearch

variable {m n : ℕ} {A : Fin m → Fin n → Bool} {P Z : Finset (Fin n)}
  {c : Fin m → ℝ}

private def fits (A : Fin m → Fin n → Bool) (P Z : Finset (Fin n)) (c : Fin m → ℝ) :=
  (∀ j, 0 ≤ rowCombo A c j) ∧ (∀ j ∈ P, j ∈ supp A c) ∧
    (∀ j ∈ Z, j ∉ supp A c)

private theorem sound (h : feasible A P Z c) : fits A P Z c :=
  ⟨h.1, fun j hj => ne_of_gt (lt_of_lt_of_le zero_lt_one (h.2.1 j hj)),
    fun j hj hn => hn (h.2.2 j hj)⟩

private theorem scale (h : fits A P Z c) : ∃ d, feasible A P Z d := by
  by_cases hp : P.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image P (rowCombo A c) hp
    have pos : 0 < rowCombo A c i := lt_of_le_of_ne (h.1 i) (Ne.symm (h.2.1 i hi))
    let d := fun r => (rowCombo A c i)⁻¹ * c r
    have e (j) : rowCombo A d j = (rowCombo A c i)⁻¹ * rowCombo A c j := by
      simp only [rowCombo, d, Finset.mul_sum, mul_assoc]
    refine ⟨d, ?_, ?_, ?_⟩
    · intro j
      rw [e]
      exact mul_nonneg (inv_nonneg.mpr pos.le) (h.1 j)
    · intro j hj
      rw [e, le_inv_mul_iff₀ pos, mul_one]
      exact hmin j hj
    · intro j hj
      have hz : rowCombo A c j = 0 := Classical.byContradiction fun hh => h.2.2 j hj hh
      rw [e, hz, mul_zero]
  · refine ⟨c, h.1, fun j hj => (hp ⟨j, hj⟩).elim, ?_⟩
    exact fun j hj => Classical.byContradiction fun hh => h.2.2 j hj hh

private structure Spec (A : Fin m → Fin n → Bool) (P Z : Finset (Fin n))
    (k depth : ℕ) (o : List (Fin m → ℝ) × ℕ) : Prop where
  size : o.1.length ≤ k
  valid : ∀ d ∈ o.1, fits A P Z d
  distinct : (o.1.map (supp A)).Nodup
  full : o.1.length < k → ∀ d, fits A P Z d → supp A d ∈ o.1.map (supp A)
  cost : o.2 ≤ 1 + 2 * depth * o.1.length

private theorem combine {j : Fin n} {k t : ℕ} {a b : List (Fin m → ℝ) × ℕ}
    (hk : k ≠ 0) (hc : fits A P Z c)
    (u : Spec A (insert j P) Z k t a)
    (v : Spec A P (insert j Z) (k - a.1.length) t b) :
    Spec A P Z k (t + 1) (a.1 ++ b.1, 1 + a.2 + b.2) := by
  have cover : a.1.length + b.1.length < k → ∀ d, fits A P Z d →
      supp A d ∈ (a.1 ++ b.1).map (supp A) := by
    intro hl d hd
    rw [List.map_append, List.mem_append]
    by_cases h : j ∈ supp A d
    · left
      apply u.full (by omega) d
      exact ⟨hd.1, by simpa using And.intro h hd.2.1, hd.2.2⟩
    · right
      apply v.full (by omega) d
      exact ⟨hd.1, hd.2.1, by simpa using And.intro h hd.2.2⟩
  constructor
  · simp only [List.length_append]
    have := u.size
    have := v.size
    omega
  · intro d hd
    rcases List.mem_append.mp hd with h | h
    · have w := u.valid d h
      exact ⟨w.1, fun i hi => w.2.1 i (Finset.mem_insert_of_mem hi), w.2.2⟩
    · have w := v.valid d h
      exact ⟨w.1, w.2.1, fun i hi => w.2.2 i (Finset.mem_insert_of_mem hi)⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨u.distinct, v.distinct, ?_⟩
    intro x hx y hy he
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he', rfl⟩ := List.mem_map.mp hy
    apply (v.valid e he').2.2 j (by simp)
    rw [← he]
    exact (u.valid d hd).2.1 j (by simp)
  · simpa only [List.length_append] using cover
  · have pos : 0 < a.1.length + b.1.length := by
      by_contra! h
      have w := cover (by omega) c hc
      have ha : a.1 = [] := List.length_eq_zero_iff.mp (by omega)
      have hb : b.1 = [] := List.length_eq_zero_iff.mp (by omega)
      simp [ha, hb] at w
    simp only [List.length_append]
    nlinarith [u.cost, v.cost]

private theorem checkSearch (lp : Solver m n) (ok : correct A lp)
    (js : List (Fin n)) (k : ℕ) (all : ∀ i, i ∈ P ∨ i ∈ Z ∨ i ∈ js) :
    Spec A P Z k js.length (search lp P Z k js) := by
  induction js generalizing P Z k with
  | _ =>
    rw [search.eq_1]
    split
    · subst k
      constructor <;> simp
    have h := ok P Z
    split
    · rename_i he
      rw [he] at h
      constructor
      · simp
      · simp
      · simp
      · intro _ d hd
        exact (h (scale hd)).elim
      · simp
    rename_i c he
    rw [he] at h
    have hc := sound (A := A) (P := P) (Z := Z) (c := c) h
    first
    | apply combine (by assumption) hc
      all_goals
        apply_assumption
        intro i
        specialize all i
        simp only [List.mem_cons] at all
        simp only [Finset.mem_insert]
        tauto
    | constructor
      · simp only [List.length_singleton]
        omega
      · simpa using hc
      · simp
      · intro _ d hd
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        ext i
        rcases all i with hp | hz | hn
        · exact iff_of_true (hd.2.1 i hp) (hc.2.1 i hp)
        · exact iff_of_false (hd.2.2 i hz) (hc.2.2 i hz)
        · simp at hn
      · simp

theorem existsSolver (A : Fin m → Fin n → Bool) : ∃ lp, correct A lp := by
  classical
  refine ⟨fun P Z => if h : ∃ c, feasible A P Z c then some h.choose else none, ?_⟩
  intro P Z
  dsimp only
  by_cases h : ∃ c, feasible A P Z c
  · rw [dif_pos h]
    exact h.choose_spec
  · rw [dif_neg h]
    exact h

end SupportSearch

open SupportSearch

theorem OMA.solution : type_of% @OMA.S_mo_282979_c2.main := by
  intro m n A
  refine ⟨existsSolver A, ?_⟩
  intro lp ok k
  have w := checkSearch (P := ∅) (Z := ∅) lp ok (List.finRange n) k
    (fun i => Or.inr (Or.inr (List.mem_finRange i)))
  refine ⟨?_, w.size, fun d hd => (w.valid d hd).1, w.distinct, ?_⟩
  · have h := w.cost
    rw [List.length_finRange] at h
    exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ w.size) _)
  · intro hl d hd
    exact w.full hl d ⟨hd, by simp, by simp⟩
