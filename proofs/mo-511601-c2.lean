import OMAStatements.S_mo_511601_c2
import Mathlib

namespace W2_511601

open OMA.S_mo_511601_c2

variable {V : Type} {E : V → V → Prop}

/-- A well-founded relation has no cycles. -/
lemma no_cycle (hwf : WellFounded E) (v : V) : ¬ Relation.TransGen E v v := by
  intro h
  exact (hwf.transGen).asymmetric v v h h

/-- Along a selected path, later vertices are reachable from earlier ones. -/
lemma transGen_iterate {s : V → V} (hs : ∀ v, E v (s v)) (v₀ : V) :
    ∀ {m n : ℕ}, m < n → Relation.TransGen E (s^[m] v₀) (s^[n] v₀) := by
  intro m n hmn
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep : E (s^[n] v₀) (s^[n + 1] v₀) := by
      rw [Function.iterate_succ_apply']
      exact hs _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | h
    · exact (ih h).tail hstep
    · subst h
      exact Relation.TransGen.single hstep
/-- One step along the selected path. -/
lemma step_iter {s : V → V} (hs : ∀ v, E v (s v)) (v₀ : V) (n : ℕ) :
    E (s^[n] v₀) (s^[n + 1] v₀) := by
  rw [Function.iterate_succ_apply']
  exact hs _

/-- On a cycle-free graph the selected path never repeats a vertex. -/
lemma iterate_injective {s : V → V} (hs : ∀ v, E v (s v))
    (hacyc : ∀ v : V, ¬ Relation.TransGen E v v) (v₀ : V) {m n : ℕ} (hmn : m ≠ n) :
    s^[m] v₀ ≠ s^[n] v₀ := by
  intro heq
  rcases Nat.lt_or_ge m n with h | h
  · have ht := transGen_iterate hs v₀ h
    rw [heq] at ht
    exact hacyc _ ht
  · have hlt : n < m := by omega
    have ht := transGen_iterate hs v₀ hlt
    rw [heq] at ht
    exact hacyc _ ht

end W2_511601

open W2_511601 OMA.S_mo_511601_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_511601_c2.main := by
  intro V E
  refine ⟨fun hwf v => no_cycle hwf v, ?_⟩
  intro s v₀ hs hacyc
  constructor
  · exact ⟨v₀, 0, by simp⟩
  · rintro v ⟨k, rfl⟩
    refine ⟨s^[2 * k + 1] v₀, step_iter hs v₀ (2 * k), ?_,
      s^[2 * k + 1 + 1] v₀, step_iter hs v₀ (2 * k + 1), ?_⟩
    · rintro ⟨j, hj⟩
      exact iterate_injective hs hacyc v₀ (by omega : 2 * k + 1 ≠ 2 * j) hj
    · exact ⟨k + 1, by rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]⟩
