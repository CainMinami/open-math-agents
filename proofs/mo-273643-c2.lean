import OMAStatements.S_mo_273643_c2

open OMA.S_mo_273643_c2 Finset

namespace SparseRows

variable {M N d n m : ℕ}

private def counts (A : Fin M → Fin N → Bool) (C : Columns N n) : ℕ :=
  ∑ i, if ∀ j ∈ C.val, A i j = false then 1 else 0

private theorem reachable (v : Columns N n → ℕ) :
    v ∈ profiles N d n M ↔ ∃ A : Fin M → Fin N → Bool,
      (∀ i, sparse d (A i)) ∧ counts A = v := by
  induction M generalizing v with
  | zero =>
    simp only [profiles, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i => Fin.elim0 i, by funext C; simp [counts]⟩
    · rintro ⟨A, _, rfl⟩
      funext C
      simp [counts]
  | succ k ih =>
    rw [profiles, mem_biUnion]
    constructor
    · rintro ⟨r, hr, hv⟩
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      obtain ⟨A, hA, rfl⟩ := (ih w).mp hw
      refine ⟨Fin.cons r A, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using (mem_filter.mp hr).2
        | succ i => simpa using hA i
      · funext C
        simp only [counts, Fin.sum_univ_succ, stepCount, Fin.cons_zero, Fin.cons_succ]
    · rintro ⟨A, hA, rfl⟩
      refine ⟨A 0, mem_filter.mpr ⟨mem_univ _, hA 0⟩, mem_image.mpr ?_⟩
      refine ⟨counts (fun i : Fin k => A i.succ), (ih _).mpr
        ⟨_, fun i => hA i.succ, rfl⟩, ?_⟩
      funext C
      simp only [counts, Fin.sum_univ_succ, stepCount, Fin.cons_zero, Fin.cons_succ]

private theorem chooseSet {α : Type} (s : Finset α) (h : m ≤ s.card) :
    ∃ t ⊆ s, t.card = m := by
  obtain ⟨t, ht⟩ := powersetCard_nonempty.mpr h
  exact ⟨t, mem_powersetCard.mp ht⟩

private theorem rect_iff (A : Fin M → Fin N → Bool) (hn : n ≤ N) :
    rectangle A m n ↔ m ≤ univ.sup (counts (n := n) A) := by
  constructor
  · rintro ⟨R, C, hR, hC, h⟩
    apply le_trans _ (le_sup (f := counts A) (mem_univ (⟨C, hC⟩ : Columns N n)))
    rw [counts, sum_boole, Nat.cast_id, ← hR]
    exact card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h i hi⟩
  · intro hm
    obtain ⟨S, _, hS⟩ := chooseSet (univ : Finset (Fin N)) (m := n) (by simpa using hn)
    obtain ⟨C, _, he⟩ := exists_mem_eq_sup univ
      ⟨(⟨S, hS⟩ : Columns N n), mem_univ _⟩ (counts A)
    rw [he, counts, sum_boole, Nat.cast_id] at hm
    obtain ⟨R, hR, heq⟩ := chooseSet _ hm
    exact ⟨R, C.val, heq, C.property, fun i hi => (mem_filter.mp (hR hi)).2⟩

end SparseRows

open SparseRows

theorem OMA.solution : type_of% @OMA.S_mo_273643_c2.main := by
  intro M N d a b _ _ _ _ _ n hn
  constructor
  · intro A hA
    apply (rect_iff A hn).mpr
    unfold rowCount
    exact min'_le _ _ (mem_insert_of_mem (mem_image.mpr
      ⟨counts A, reachable _ |>.mpr ⟨A, hA, rfl⟩, rfl⟩))
  · intro m hm
    change ∀ A : Fin M → Fin N → Bool, (∀ i, sparse d (A i)) → rectangle A m n at hm
    unfold rowCount
    apply le_min'
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · obtain ⟨R, _, hR, _⟩ := hm (fun _ _ => false) (by simp [sparse])
      simpa [hR] using card_le_univ R
    · obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨A, hA, rfl⟩ := (reachable v).mp hv
      exact (rect_iff A hn).mp (hm A hA)
