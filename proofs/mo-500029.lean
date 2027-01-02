import OMAStatements.S_mo_500029

namespace OMA.S_mo_500029

variable {R : Type*} [DivisionRing R]

private theorem coll_trans {A B : Equiv.Perm (R × R)} (hA : IsCollineation A)
    (hB : IsCollineation B) : IsCollineation (A.trans B) := fun L hL => by
  simp only [Equiv.symm_trans, Equiv.coe_trans, Set.image_comp]
  exact ⟨(hB _ (hA L hL).1).1, (hA _ (hB L hL).2).2⟩

private def H (a : R) : Equiv.Perm (R × R) where
  toFun p := (p.1, p.2 + p.1 * a)
  invFun p := (p.1, p.2 + p.1 * -a)
  left_inv p := by simp
  right_inv p := by simp

private theorem H_maps (a : R) (L) (hL : IsLine L) : IsLine (H a '' L) := by
  rw [Equiv.image_eq_preimage_symm]
  rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
  · exact Or.inl ⟨c, rfl⟩
  · refine Or.inr ⟨m + a, b, Set.ext fun p => ?_⟩
    change p.2 + p.1 * -a = p.1 * m + b ↔ p.2 = p.1 * (m + a) + b
    rw [mul_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add, mul_add, add_right_comm]

private theorem H_shear (a : R) : IsShear (H a) := by
  refine ⟨fun L hL => ⟨H_maps a L hL, H_maps (-a) L hL⟩, vertical 0, Or.inl ⟨0, rfl⟩,
    fun p (hp : p.1 = 0) => Prod.ext rfl (by simp [H, hp]), fun L hL hd => ?_⟩
  rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
  · exact (H a).image_eq_preimage_symm _
  · exact (hd.ne_of_mem (a := (0, b)) rfl (by simp [graph]) rfl).elim

private def swap : Equiv.Perm (R × R) := Equiv.prodComm R R

private theorem swap_coll : IsCollineation (swap : Equiv.Perm (R × R)) := by
  have h (L : Set (R × R)) (hL : IsLine L) : IsLine (swap '' L) := by
    rw [Equiv.image_eq_preimage_symm]
    rcases hL with ⟨c, rfl⟩ | ⟨m, b, rfl⟩
    · exact Or.inr ⟨0, c, by ext; simp [swap, vertical, graph]⟩
    · by_cases hm : m = 0
      · exact Or.inl ⟨b, by ext; simp [swap, vertical, graph, hm]⟩
      · refine Or.inr ⟨m⁻¹, -b * m⁻¹, Set.ext fun p => ?_⟩
        change p.1 = p.2 * m + b ↔ p.2 = p.1 * m⁻¹ + -b * m⁻¹
        rw [← add_mul, eq_mul_inv_iff_mul_eq₀ hm, ← sub_eq_add_neg, eq_sub_iff_add_eq,
          eq_comm]
  exact fun L hL => ⟨h L hL, h L hL⟩

private def V (b : R) : Equiv.Perm (R × R) := swap.trans ((H b).trans swap)

private theorem V_shear (b : R) : IsShear (V b) := by
  refine ⟨coll_trans swap_coll (coll_trans (H_shear b).1 swap_coll),
    graph 0 0, Or.inr ⟨0, 0, rfl⟩, fun p hp => ?_, fun L hL hd => ?_⟩
  · simp [graph] at hp
    exact Prod.ext (by simp [V, H, swap, hp]) rfl
  · rw [Equiv.image_eq_preimage_symm]
    rcases hL with ⟨c, rfl⟩ | ⟨m, d, rfl⟩
    · exact (hd.ne_of_mem (a := (c, 0)) (by simp [graph]) rfl rfl).elim
    · by_cases hm : m = 0
      · ext p
        simp [V, H, swap, graph, hm]
      · exact (hd.ne_of_mem (a := (-d * m⁻¹, 0)) (by simp [graph])
          (by simp [graph, hm]) rfl).elim

private def q (a b c d : ℚ) : Quaternion ℚ := ⟨a, b, c, d⟩

private def W : List (Equiv.Perm (ULift (Quaternion ℚ) × ULift (Quaternion ℚ))) :=
  [H ⟨q 0 0 1 (-1)⟩, V ⟨q 0 0 1 0⟩, H ⟨q 0 1 1 1⟩, V ⟨q (-1) 1 0 0⟩, H 1]

private theorem W_apply (p) : compose W p = (p.1 + p.2 * ⟨q (-1) (-1) 0 1⟩, -p.2) := by
  ext <;> simp [W, compose, H, V, swap] <;> simp [q] <;> ring

private instance : CharZero (ULift (Quaternion ℚ)) := algebraRat.charZero _

private theorem W_fix (p) (h : compose W p = p) : p.2 = 0 :=
  CharZero.neg_eq_self_iff.1 <| congrArg Prod.snd <| (W_apply p).symm.trans h

end OMA.S_mo_500029

open OMA.S_mo_500029 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500029.main) :=
  fun h => by
    have hcol : IsCollineation (compose W) :=
      coll_trans (H_shear _).1 <| coll_trans (V_shear _).1 <| coll_trans (H_shear _).1 <|
        coll_trans (V_shear _).1 <| coll_trans (H_shear _).1 fun L hL => by simp [compose, hL]
    obtain ⟨-, L, -, hL, hd⟩ := (h.2 _ _ hcol ⟨W, by simp [W, H_shear, V_shear], rfl⟩).2
      ⟨graph 0 0, Or.inr ⟨0, 0, rfl⟩, fun p hp => by
        simp_all [graph, W_apply, Prod.ext_iff]⟩
    have hmem : compose W (0, 1) ∈ graph 0 1 := by
      rw [← hd _ (Or.inr ⟨0, 1, rfl⟩) (Set.disjoint_left.2 fun p hp hq => by
        simp [graph, W_fix p (hL p hp)] at hq)]
      exact Set.mem_image_of_mem _ (by simp [graph])
    exact one_ne_zero (CharZero.neg_eq_self_iff.1 (by simpa [graph, W_apply] using hmem))
