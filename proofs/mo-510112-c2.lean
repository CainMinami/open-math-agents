import OMAStatements.S_mo_510112_c2

open OMA.S_mo_510112_c2

theorem OMA.solution : type_of% @OMA.S_mo_510112_c2.main := by
  intro K _ d _
  have cut (A : Matrix (Fin d) (Fin d) K) (n : ℕ) :
      fiber A (n+1) = plane K d ⊓ (fiber A n).comap A.mulVecLin := by
    ext x
    change (∀ i < n+1, (A ^ i).mulVec x 0 = 0) ↔
      x 0 = 0 ∧ ∀ i < n, (A ^ i).mulVec (A.mulVec x) 0 = 0
    constructor
    · intro h
      exact ⟨by simpa using h 0 (by omega), fun i hi => by
        rw [Matrix.mulVec_mulVec, ← pow_succ]
        exact h _ (by omega)⟩
    · rintro ⟨hx,h⟩ (_|i) hi
      · simpa using hx
      · rw [pow_succ, ← Matrix.mulVec_mulVec]
        exact h i (by omega)
  have step (A : Matrix (Fin d) (Fin d) K) (n : ℕ) :
      Module.finrank K (fiber A (n+1)) < Module.finrank K (fiber A n) ∨
        ∀ m ≥ n, fiber A m = fiber A n := by
    by_cases he : fiber A (n+1) = fiber A n
    · right
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => rfl
      | succ m _ ih => rw [cut A m, ih, ← cut A n, he]
    · left
      apply Submodule.finrank_lt_finrank_of_lt
      exact lt_of_le_of_ne (fun x hx i hi => hx i (by omega)) he
  refine ⟨fun A n => ⟨cut A n, step A n⟩, ?_⟩
  intro n hn
  ext ⟨A,x⟩
  simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · intro hx
    have eq : fiber A (n+1) = fiber A n := by
      by_contra h
      have bound (k : ℕ) (hk : k ≤ n+1) :
          Module.finrank K (fiber A k) + k ≤ d := by
        induction k with
        | zero =>
          have ht := (fiber A 0).finrank_le
          simpa [Point] using ht
        | succ k ih =>
          rcases step A k with hd | hs
          · specialize ih (by omega)
            omega
          · exact (h ((hs (n+1) (by omega)).trans (hs n (by omega)).symm)).elim
      have := bound (n+1) le_rfl
      omega
    have inc : fiber A n ≤ plane K d ⊓ (fiber A n).comap A.mulVecLin :=
      le_of_eq (eq.symm.trans (cut A n))
    exact ⟨fiber A n, fun y hy => (inc hy).1, fun y hy => (inc hy).2, hx⟩
  · rintro ⟨W,hW,ha,hx⟩
    have inside (k : ℕ) : W ≤ fiber A k := by
      induction k with
      | zero => exact fun y _ i hi => (Nat.not_lt_zero i hi).elim
      | succ k ih =>
        rw [cut]
        exact fun y hy => ⟨hW hy, ih (ha y hy)⟩
    exact inside n hx
