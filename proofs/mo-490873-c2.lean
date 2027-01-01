import OMAStatements.S_mo_490873_c2

open OMA.S_mo_490873_c2

namespace PartitionProof

variable {G : Type} [Group G] [Fintype G]

theorem skew {R : G → G → Prop} (h : SkewOrbits R) : Algebraic R := by
  obtain ⟨A, instG, instA, hs, hr⟩ := h
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun x => (hr x x).mpr ⟨1, one_smul A x⟩
  · intro x y hxy
    obtain ⟨a, rfl⟩ := (hr x y).mp hxy
    exact (hr _ _).mpr ⟨a⁻¹, inv_smul_smul a x⟩
  · intro x y z hxy hyz
    obtain ⟨a, rfl⟩ := (hr x y).mp hxy
    obtain ⟨b, rfl⟩ := (hr _ z).mp hyz
    exact (hr _ _).mpr ⟨b * a, mul_smul b a x⟩
  · intro f g hf hg z w hzw
    obtain ⟨a, rfl⟩ := (hr z w).mp hzw
    obtain ⟨b, c, hbc⟩ := hs a
    refine Fintype.sum_equiv (MulAction.toPerm b : Equiv.Perm G) _ _ ?_
    intro x
    change f x * g (x⁻¹ * z) = f (b • x) * g ((b • x)⁻¹ * (a • z))
    have he := hbc x (x⁻¹ * z)
    rw [mul_inv_cancel_left] at he
    rw [he, inv_mul_cancel_left]
    exact congrArg₂ (· * ·) (hf _ _ ((hr _ _).mpr ⟨b, rfl⟩))
      (hg _ _ ((hr _ _).mpr ⟨c, rfl⟩))

theorem family (H : Subgroup G) : Algebraic (subgroupPartition H) := by
  refine ⟨⟨fun _ => Or.inl rfl, ?_, ?_⟩, ?_⟩
  · intro x y h
    rcases h with rfl | ⟨hx, hy⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hy, hx⟩
  · intro x y z hxy hyz
    rcases hxy with rfl | ⟨hx, hy⟩
    · exact hyz
    rcases hyz with rfl | ⟨_, hz⟩
    · exact Or.inr ⟨hx, hy⟩
    · exact Or.inr ⟨hx, hz⟩
  intro f g hf hg z w hzw
  rcases hzw with rfl | ⟨hz, hw⟩
  · rfl
  -- Subtract a constant function from f so the remainder is supported on H.
  have total (t : G) :
      (∑ x : G, f z * g (x⁻¹ * t)) = ∑ x : G, f z * g x :=
    ((Equiv.inv G).trans (Equiv.mulRight t)).sum_comp (fun x => f z * g x)
  suffices h :
      (∑ x : G, f x * g (x⁻¹ * z)) - (∑ x : G, f z * g (x⁻¹ * z)) =
      (∑ x : G, f x * g (x⁻¹ * w)) - (∑ x : G, f z * g (x⁻¹ * w)) by
    rw [total z, total w] at h
    exact sub_left_inj.mp h
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro x _
  by_cases hx : x ∈ H
  · have outside (t : G) (ht : t ∉ H) : x⁻¹ * t ∉ H := by
      intro h
      exact ht (by simpa using H.mul_mem hx h)
    rw [hg (x⁻¹ * z) (x⁻¹ * w) (Or.inr ⟨outside z hz, outside w hw⟩)]
  · rw [hf x z (Or.inr ⟨hx, hz⟩), sub_self, sub_self]

theorem beyond : ¬ SkewOrbits
    (subgroupPartition (⊥ : Subgroup (Multiplicative (ZMod 4)))) := by
  intro h
  obtain ⟨A, instG, instA, hs, hr⟩ := h
  let x := Multiplicative.ofAdd (2 : ZMod 4)
  let y := Multiplicative.ofAdd (1 : ZMod 4)
  have hx : x ≠ 1 := by decide
  have hy : y ≠ 1 := by decide
  have hxx : x * x = 1 := by decide
  have hyy : y * y ≠ 1 := by decide
  have fixed (a : A) : a • (1 : Multiplicative (ZMod 4)) = 1 := by
    rcases (hr 1 _).mpr ⟨a, rfl⟩ with e | ⟨hn, _⟩
    · exact e.symm
    · exact (hn (Subgroup.one_mem _)).elim
  obtain ⟨a, ha⟩ := (hr x y).mp (Or.inr
    ⟨fun h => hx (Subgroup.mem_bot.mp h), fun h => hy (Subgroup.mem_bot.mp h)⟩)
  obtain ⟨b, c, hbc⟩ := hs a
  have hb := hbc x 1
  have hc := hbc 1 x
  rw [mul_one, fixed c, mul_one, ha] at hb
  rw [one_mul, fixed b, one_mul, ha] at hc
  have he := hbc x x
  rw [hxx, fixed a, ← hb, ← hc] at he
  exact hyy he.symm

end PartitionProof

theorem OMA.solution : type_of% @OMA.S_mo_490873_c2.main := by
  exact ⟨fun _ _ _ _ => PartitionProof.skew, fun _ _ _ => PartitionProof.family,
    PartitionProof.family ⊥, PartitionProof.beyond⟩
