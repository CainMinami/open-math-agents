import OMAStatements.S_mo_335201_c2

open OMA.S_mo_335201_c2

variable {R U V : Type} [CommRing R] [LieRing U] [LieRing V]
    [LieAlgebra R U] [LieAlgebra R V]

private def stabilizerOfGraph (s : U →ₗ[R] V) : LieSubalgebra R (U × V) where
  carrier := {p | ∀ x : U, s ⁅p.1, x⁆ = ⁅p.2, s x⁆}
  zero_mem' := by
    intro x
    change s ⁅(0 : U), x⁆ = ⁅(0 : V), s x⁆
    simp
  add_mem' := by
    intro p q hp hq x
    change s ⁅p.1 + q.1, x⁆ = ⁅p.2 + q.2, s x⁆
    rw [add_lie, map_add, hp x, hq x, add_lie]
  smul_mem' := by
    intro r p hp x
    change s ⁅r • p.1, x⁆ = ⁅r • p.2, s x⁆
    rw [smul_lie, map_smul, hp x, smul_lie]
  lie_mem' := by
    intro p q hp hq x
    change s ⁅⁅p.1, q.1⁆, x⁆ = ⁅⁅p.2, q.2⁆, s x⁆
    rw [lie_lie, map_sub, hp _, hq _, hq _, hp _, lie_lie]

private theorem characterize (s : U →ₗ[R] V) (a b : V →ₗ[R] U) :
    (∀ x y, ⁅s x, y⁆ = s ⁅x, a y⁆ + s ⁅x, b y⁆) ↔ EquivariantSpan s (a+b) := by
  have gen (x : U) (y : V) :
      s ⁅(a+b) y, x⁆ = ⁅y, s x⁆ ↔ ⁅s x, y⁆ = s ⁅x, a y⁆ + s ⁅x, b y⁆ := by
    rw [← lie_skew ((a+b) y) x, ← lie_skew y (s x), map_neg, neg_inj,
      LinearMap.add_apply, lie_add, map_add, eq_comm]
  constructor
  · intro h
    change LieSubalgebra.lieSpan R (U × V) (Set.range fun y => ((a+b) y, y)) ≤
      stabilizerOfGraph s
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ ⟨y, rfl⟩
    exact fun x => (gen x y).mpr (h x y)
  · intro h x y
    exact (gen x y).mp (h ((a+b) y, y) (LieSubalgebra.subset_lieSpan ⟨y, rfl⟩) x)

theorem OMA.solution : type_of% @OMA.S_mo_335201_c2.main := by
  intro R _ A L _ _ e s d
  constructor
  · intro h n i
    exact (characterize (s n i) (d n i.castSucc) (d n i.succ)).mp (h n i)
  · intro h n i
    exact (characterize (s n i) (d n i.castSucc) (d n i.succ)).mpr (h n i)
