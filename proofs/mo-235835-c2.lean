import OMAStatements.S_mo_235835_c2

namespace OMA.S_mo_235835_c2

noncomputable section

variable {R S : Type} [Ring R] [Ring S]

private def radicalTest (x : R) : Prop := ∀ y : R, IsUnit (1 - y * x)

private theorem pushTest (p : R →+* S) (hp : Function.Surjective p)
    {x : R} (hx : radicalTest x) : radicalTest (p x) := by
  intro y
  obtain ⟨z, rfl⟩ := hp y
  simpa only [map_sub, map_one, map_mul] using (hx z).map p

private theorem invariant (A : Set R) (h : ∀ x, x ∈ A ↔ radicalTest x)
    (f : R ≃+* R) (x : R) : f x ∈ A ↔ x ∈ A := by
  rw [h, h]
  constructor
  · intro hx
    have ht : radicalTest (f.symm (f x)) := pushTest f.symm.toRingHom f.symm.surjective hx
    rwa [f.symm_apply_apply] at ht
  · exact fun hx => pushTest f.toRingHom f.surjective hx

variable (G : Type) [Group G]

private theorem stageTest (n : ℕ) (x : Stage G n) :
    x ∈ stageIdeal G n ↔ radicalTest x := by
  constructor
  · intro hx y
    have hy := (stageIdeal G n).mul_mem_left y hx
    obtain ⟨a, ha, he⟩ := (Ideal.mem_map_iff_of_surjective _
      Ideal.Quotient.mk_surjective).mp hy
    apply IsNilpotent.isUnit_one_sub
    refine ⟨n, ?_⟩
    rw [← he, ← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow ha n)
  · intro hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    cases n with
    | zero =>
      have hz : Ideal.Quotient.mk (augIdeal G ^ 0) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (by
          rw [Submodule.pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
      rw [hz]
      exact Ideal.zero_mem _
    | succ m =>
      let p : Stage G (m+1) →+* ℚ :=
        Ideal.Quotient.lift _ (aug G).toRingHom (by
          intro b hb
          have h : augIdeal G ^ (m+1) ≤ augIdeal G := by
            simpa only [Submodule.pow_one] using
              (Ideal.pow_le_pow_right (I := augIdeal G) (show 1 ≤ m + 1 from Nat.succ_pos m))
          exact RingHom.mem_ker.mp (h hb))
      have hp : Function.Surjective p := by
        intro q
        refine ⟨Ideal.Quotient.mk _ (algebraMap ℚ (MonoidAlgebra ℚ G) q), ?_⟩
        change aug G (algebraMap ℚ (MonoidAlgebra ℚ G) q) = q
        exact (aug G).commutes q
      apply Ideal.mem_map_of_mem
      apply RingHom.mem_ker.mpr
      have ht : radicalTest (aug G a) := pushTest p hp hx
      by_contra hn
      exact (ht (aug G a)⁻¹).ne_zero (by rw [inv_mul_cancel₀ hn, sub_self])

private def proj (n : ℕ) : completion G →+* Stage G n :=
  (Pi.evalRingHom (fun i => Stage G i) n).comp (completion G).subtype

private theorem projSurj (n : ℕ) : Function.Surjective (proj G n) := by
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨⟨fun i => Ideal.Quotient.mk (augIdeal G ^ i) a,
    fun _ _ h => Ideal.Quotient.factor_mk (Ideal.pow_le_pow_right h) a⟩, rfl⟩

private theorem limitUnit (x : completion G) (hx : ∀ i, IsUnit (x.val i)) : IsUnit x := by
  let y : ∀ i, Stage G i := fun i => ↑((hx i).unit⁻¹)
  have xy (i : ℕ) : x.val i * y i = 1 := (hx i).unit.mul_inv
  have yx (i : ℕ) : y i * x.val i = 1 := (hx i).unit.inv_mul
  have hy : y ∈ completion G := by
    intro i j h
    apply Eq.symm
    apply Units.inv_eq_of_mul_eq_one_right (u := (hx i).unit)
    change x.val i * transition G h (y j) = 1
    rw [← x.property i j h, ← map_mul, xy, map_one]
  exact ⟨⟨x, ⟨y, hy⟩, Subtype.ext (funext xy), Subtype.ext (funext yx)⟩, rfl⟩

private theorem limitTest (x : completion G) :
    x ∈ completedIdeal G ↔ radicalTest x := by
  constructor
  · intro hx y
    apply limitUnit
    intro i
    exact (stageTest G i (x.val i)).mp (hx i) (y.val i)
  · intro hx i
    exact (stageTest G i _).mpr (pushTest (proj G i) (projSurj G i) hx)

end
end OMA.S_mo_235835_c2

open OMA.S_mo_235835_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_235835_c2.main := by
  intro G inst
  exact ⟨fun n => invariant _ (stageTest G n), invariant _ (limitTest G)⟩
