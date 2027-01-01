import OMAStatements.S_mo_406469_c2

open Finset OMA.S_mo_406469_c2
namespace MarbleProof

variable {n : ℕ}

open Classical in
private theorem expandTransfer (N : ℕ) (S M : Finset (Vertex n))
    (r t : ℕ) (p : Vertex n) :
    transfer N S M r t p =
    ∑ w : Fin r → Vertex n,
      if marks N t w ⊆ M then
        if univ.image w ⊆ S then
          (if legal r t p w then (1 : ℤ) else 0)
        else 0
      else 0 := by
  classical
  induction r generalizing t p with
  | zero => simp [transfer, marks, legal]
  | succ r ih =>
    rw [transfer, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => Vertex n)),
        Fintype.sum_prod_type (α₁ := Vertex n)]
    apply sum_congr rfl
    intro q _
    rw [ih, ite_sum_zero]
    apply sum_congr rfl
    intro w _
    change _ = if marks N t (Fin.cons q w) ⊆ M then
      if univ.image (Fin.cons q w : Fin (r+1) → Vertex n) ⊆ S then
        (if legal (r+1) t p (Fin.cons q w) then (1 : ℤ) else 0)
      else 0 else 0
    simp only [marks, image_subset_iff, mem_filter, mem_univ, true_and,
      forall_const, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.val_zero, Fin.val_succ, Nat.add_zero, legal, Fin.tail_cons,
      Nat.add_assoc, Nat.add_comm 1]
    simp only [← ite_and]
    apply if_congr _ rfl rfl
    tauto

private theorem sieve {α : Type} [DecidableEq α] (S X : Finset α) (c : ℤ) :
    (∑ A ∈ S.powerset, (-1 : ℤ)^A.card * (if X ⊆ S \ A then c else 0)) =
      if X = S then c else 0 := by
  by_cases h : X ⊆ S
  · have hf : (S.powerset.filter fun A => X ⊆ S \ A) = (S \ X).powerset := by
      ext A
      simp only [mem_filter, mem_powerset]
      constructor
      · rintro ⟨ha, hx⟩ x hxa
        exact mem_sdiff.mpr ⟨ha hxa, fun hxX => (mem_sdiff.mp (hx hxX)).2 hxa⟩
      · intro ha
        exact ⟨fun _ hx => (mem_sdiff.mp (ha hx)).1,
          fun _ hx => mem_sdiff.mpr ⟨h hx, fun hy => (mem_sdiff.mp (ha hy)).2 hx⟩⟩
    simp only [mul_ite, mul_zero]
    rw [← sum_filter, hf, ← sum_mul, sum_powerset_neg_one_pow_card]
    by_cases he : X = S
    · simp [he]
    · have hs : S \ X ≠ ∅ := fun hh => he (Subset.antisymm h (sdiff_eq_empty_iff_subset.mp hh))
      simp [he, hs]
  · have he : X ≠ S := fun e => h (e ▸ Subset.rfl)
    have no : ∀ A : Finset α, ¬ X ⊆ S \ A := fun _ ha => h (ha.trans sdiff_subset)
    simp [no, he]


private theorem interchange {α β : Type} [Fintype β] (s : Finset α)
    (g : α → ℤ) (f : α → β → ℤ) :
    (∑ a ∈ s, g a * ∑ b, f a b) = ∑ b, ∑ a ∈ s, g a * f a b := by
  simp_rw [mul_sum]
  rw [sum_comm]

open Classical in
private theorem coeff (N : ℕ) (S M : Finset (Vertex n)) :
    coefficient N S M =
      ∑ w : Fin (n+1) → Vertex n,
        if univ.image w = S then
          if marks N 0 w = M then
            (if legal (n+1) 0 (centre n) w then (1 : ℤ) else 0)
          else 0
        else 0 := by
  unfold coefficient
  simp_rw [expandTransfer, interchange, sieve]
  apply sum_congr rfl
  intro w _
  by_cases h : marks N 0 w = M
  · simp only [h, ↓reduceIte, sieve]
  · simp [h]

theorem evaluate (N n : ℕ) (f : Finset (Vertex n) → ℤ) :
    moment N n f = ∑ w ∈ walks n, f (marks N 0 w) := by
  classical
  unfold moment walks
  simp_rw [coeff, interchange]
  rw [sum_comm, sum_filter]
  apply sum_congr rfl
  intro w _
  have hm : marks N 0 w ∈ (univ.image w).powerset := by
    exact mem_powerset.mpr (image_mono w (filter_subset _ _))
  have hi : univ.image w ∈ powersetCard (n+1) (univ : Finset (Vertex n)) ↔
      Function.Injective w := by
    rw [mem_powersetCard, and_iff_right (subset_univ _)]
    have hcard : (univ : Finset (Fin (n+1))).card = n+1 := by simp
    exact (show (univ.image w).card = n+1 ↔ (univ.image w).card = univ.card by rw [hcard]).trans
      (card_image_iff.trans (by simp [Set.injOn_univ]))
  simp only [mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  rw [sum_ite_eq, sum_ite_eq, if_pos hm]
  simp only [hi]
  split_ifs <;> simp_all

private theorem straight (r t : ℕ) (p : Vertex n) (w : Fin r → Vertex n)
    (hp : t = 0 ∨ (p.1.val + 1 = n+t ∧ p.2.val = n))
    (hw : ∀ i, (w i).1.val = n+t+i.val ∧ (w i).2.val = n) :
    legal r t p w := by
  induction r generalizing t p with
  | zero => trivial
  | succ r ih =>
    rw [legal]
    have h := hw 0
    simp only [Fin.val_zero, add_zero] at h
    constructor
    · unfold step
      split
      · apply Prod.ext <;> apply Fin.ext <;> simp [centre] <;> omega
      · unfold Nat.dist
        omega
    · apply ih
      · right
        omega
      · intro i
        change (w i.succ).1.val = _ ∧ (w i.succ).2.val = _
        have hh := hw i.succ
        simp only [Fin.val_succ] at hh
        omega

theorem existsWalk (n : ℕ) : (walks n).Nonempty := by
  classical
  let w : Fin (n+1) → Vertex n := fun i => (⟨n+i.val, by omega⟩, ⟨n, by omega⟩)
  refine ⟨w, mem_filter.mpr ⟨mem_univ _, straight _ _ _ _ (Or.inl rfl) ?_, ?_⟩⟩
  · intro i
    simp [w]
  · intro i j he
    have h := congrArg (fun v : Vertex n => v.1.val) he
    simp [w] at h
    exact Fin.ext h

end MarbleProof

open MarbleProof

theorem OMA.solution : type_of% @OMA.S_mo_406469_c2.main := by
  intro N K _ _
  rw [evaluate, evaluate]
  constructor
  · simpa using existsWalk (N*K)
  · unfold mean
    simp
