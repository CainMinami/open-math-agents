import OMAStatements.S_mo_302718_c2

namespace OMA.S_mo_302718_c2
open Matrix

private theorem specialize {I J : Type} (E : Sq I → Sq J)
    (hE : ∀ i j, Inputs (fun X => E X i j))
    {k : ℕ} {S : Set (Sq J → ℝ)} (p : Program k S) :
    ∃ T : Set (Sq I → ℝ), Program k T ∧ ∀ f ∈ S, (fun X => f (E X)) ∈ T := by
  induction p with
  | start =>
    refine ⟨_, Program.start, ?_⟩
    intro f hf
    change Inputs f at hf
    rcases hf with ⟨c, rfl⟩ | ⟨i, j, rfl⟩
    · exact Or.inl ⟨c, rfl⟩
    · exact hE i j
  | @step k S f g op _ hf hg hop ih =>
    obtain ⟨T, p, ht⟩ := ih
    refine ⟨_, Program.step p (ht f hf) (ht g hg) hop, ?_⟩
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hw
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (ht w hw)

private theorem reduceCost {I : Type} [Fintype I] [DecidableEq I] (A : Sq I) (k : ℕ)
    (h : Direct (fromBlocks (0 : Sq I) (1 : Sq I) A (0 : Sq I)) k) :
    TwoProducts A (k+k) := by
  let E : Sq I → Sq (I ⊕ I) := fun X => fromBlocks 0 X X 0
  let B : Sq (I ⊕ I) := fromBlocks 0 1 A 0
  have he : ∀ i j, Inputs (fun X => E X i j) := by
    rintro (i | i) (j | j)
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inr ⟨i,j,rfl⟩
    · exact Or.inr ⟨i,j,rfl⟩
    · exact Or.inl ⟨0, rfl⟩
  have idB (X : Sq I) : B * E X * B.transpose =
      fromBlocks 0 (X * A.transpose) (A * X) 0 := by
    have bt : B.transpose = fromBlocks (0 : Sq I) A.transpose (1 : Sq I) (0 : Sq I) := by
      ext (i | i) (j | j) <;> simp [B, Matrix.one_apply, eq_comm]
    rw [bt]
    simp [B, E, fromBlocks_multiply]
  obtain ⟨S, p, out⟩ := h
  obtain ⟨T, q, ht⟩ := specialize E he p
  have wires (i j : I ⊕ I) : (fun X => (B * E X * B.transpose) i j) ∈ T :=
    ht _ (out i j)
  simp_rw [idB] at wires
  exact ⟨k,k,rfl,⟨T,q,fun i j => wires (.inr i) (.inl j)⟩,
    ⟨T,q,fun i j => wires (.inl i) (.inr j)⟩⟩

end OMA.S_mo_302718_c2

open OMA.S_mo_302718_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_302718_c2.main) := by
  classical
  rintro ⟨α, _, ⟨C, hc, h⟩, hn⟩
  apply hn
  refine ⟨2 * C * (2 : ℝ) ^ α, by positivity, ?_⟩
  intro I inst A
  obtain ⟨k, hk, le⟩ := h (I ⊕ I)
    (Matrix.fromBlocks (0 : Sq I) (1 : Sq I) A (0 : Sq I))
  refine ⟨k+k, reduceCost A k hk, ?_⟩
  rw [Fintype.card_sum, Nat.cast_add, ← two_mul, Real.mul_rpow (by norm_num)
    (by positivity)] at le
  push_cast
  linarith
