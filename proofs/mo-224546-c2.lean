import OMAStatements.S_mo_224546_c2
open Matrix OMA.S_mo_224546_c2
variable {m n : ℕ} (a : Fin m → ℝ) (d : Fin n → ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
private theorem block_eq (t : ℝ) (v : Fin m ⊕ Fin n → ℝ) :
    (fromBlocks (diagonal a) B (-B.transpose) (diagonal d)).mulVec v = t • v ↔
    (∀ i, (a i - t) * v (.inl i) + (∑ j, B i j * v (.inr j)) = 0) ∧
    ∀ j, (∑ i, B i j * v (.inl i)) = v (.inr j) * (d j - t) := by
  rw [funext_iff, Sum.forall]
  simp [mulVec, dotProduct, Fintype.sum_sum_type, diagonal_apply, ite_mul, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨fun i => by linarith [p i], fun j => by linarith [q j]⟩
  · rintro ⟨p,q⟩
    exact ⟨fun i => by linarith [p i], fun j => by linarith [q j]⟩

theorem OMA.solution : type_of% @OMA.S_mo_224546_c2.main := by
  intro m n a d B
  unfold Diagonalizable
  apply iff_of_eq
  congr 2
  ext v
  simp only [Set.mem_ofPred_eq, block_eq]
  constructor
  · rintro ⟨t, p, q⟩
    let x := fun i : Fin m => v (.inl i)
    let z := fun j : {j // d j = t} => v (.inr j.val)
    have hy (j : Fin n) : liftSecond d B t x z j = v (.inr j) := by
      unfold liftSecond
      split
      · rfl
      · rename_i h
        exact (div_eq_iff (sub_ne_zero.mpr h)).2 (q j)
    refine ⟨t, x, z, ⟨?_, ?_⟩, ?_⟩
    · intro j h
      simpa only [h, sub_self, mul_zero] using q j
    · intro i
      simp only [hy]
      exact p i
    · funext k
      cases k with
      | inl i => rfl
      | inr j => exact (hy j).symm
  · rintro ⟨t, x, z, ⟨p, q⟩, rfl⟩
    refine ⟨t, q, ?_⟩
    intro j
    change (∑ i, B i j * x i) = liftSecond d B t x z j * (d j - t)
    by_cases h : d j = t
    · rw [p j h, h, sub_self, mul_zero]
    · rw [liftSecond, dif_neg h, div_mul_cancel₀ _ (sub_ne_zero.mpr h)]
