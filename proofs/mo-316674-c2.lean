import OMAStatements.S_mo_316674_c2

namespace OMA.S_mo_316674_c2

variable {R : Type} [Ring R]

private theorem transfer {X Y : Type} [PartialOrder X] [PartialOrder Y]
    (e : X ≃o Y) (h : ∀ x y : X, x ≤ y ∨ y ≤ x) (a b : Y) : a ≤ b ∨ b ≤ a := by
  simpa only [e.symm.le_iff_le] using h (e.symm a) (e.symm b)

private theorem model (h : IsFiniteLength R R) (I : Param R) :
    Uniserial R (R ⧸ I.val) :=
  ⟨h.of_surjective I.val.mkQ_surjective, transfer I.val.comapMkQRelIso.symm I.property⟩

-- A maximal cyclic submodule contains every cyclic submodule.
private theorem classify (M : SerialModule R) :
    ∃ I : Param R, Nonempty (M.carrier ≃ₗ[R] (R ⧸ I.val)) := by
  let f := LinearMap.toSpanSingleton R M.carrier
  have hw := isNoetherian_iff.mp (isFiniteLength_iff_isNoetherian_isArtinian.mp M.serial.1).1
  obtain ⟨_, ⟨x, rfl⟩, hmax⟩ := hw.has_min (Set.range fun y => LinearMap.range (f y))
    ⟨_, 0, rfl⟩
  have hs : Function.Surjective (f x) := by
    intro y
    have hle : LinearMap.range (f y) ≤ LinearMap.range (f x) := by
      rcases M.serial.2 (LinearMap.range (f y)) (LinearMap.range (f x)) with h | h
      · exact h
      · exact of_not_not fun hn => hmax _ ⟨y, rfl⟩ (lt_of_le_not_ge h hn)
    apply hle
    exact ⟨1, one_smul R y⟩
  let e := ((f x).quotKerEquivOfSurjective hs).symm
  let c := (Submodule.orderIsoMapComap e).trans (LinearMap.ker (f x)).comapMkQRelIso
  exact ⟨⟨_, transfer c M.serial.2⟩, ⟨e⟩⟩

private theorem test (I J : Param R) :
    Nonempty ((R ⧸ I.val) ≃ₗ[R] (R ⧸ J.val)) ↔ Matches I J := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨a, ha⟩ := J.val.mkQ_surjective (e (I.val.mkQ 1))
    have he (r : R) : e (I.val.mkQ r) = J.val.mkQ (r * a) := by
      calc
        _ = e (r • I.val.mkQ 1) := by rw [← map_smul, smul_eq_mul, mul_one]
        _ = _ := by rw [map_smul, ← ha, ← map_smul, smul_eq_mul]
    obtain ⟨b, hb⟩ := I.val.mkQ_surjective (e.symm (J.val.mkQ 1))
    refine ⟨a, b, (Submodule.Quotient.eq J.val).mp ?_, fun r => ?_⟩
    · change J.val.mkQ (b * a) = J.val.mkQ 1
      rw [← he, hb, e.apply_symm_apply]
    · have hz : ∀ (P : Submodule R R) (s : R), P.mkQ s = 0 ↔ s ∈ P :=
        fun _ _ => Submodule.Quotient.mk_eq_zero _
      rw [← hz, ← hz, ← he, map_eq_zero_iff e e.injective]
  · rintro ⟨a, b, hb, ha⟩
    let f := LinearMap.toSpanSingleton R (R ⧸ J.val) (J.val.mkQ a)
    have hf (r : R) : f r = J.val.mkQ (r * a) := (map_smul J.val.mkQ r a).symm
    have hk : I.val = LinearMap.ker f := by
      ext r
      rw [ha, LinearMap.mem_ker, hf]
      exact (Submodule.Quotient.mk_eq_zero _).symm
    have hs : Function.Surjective f := by
      intro y
      obtain ⟨s, rfl⟩ := J.val.mkQ_surjective y
      have h : f b = J.val.mkQ 1 := by
        rw [hf]
        exact (Submodule.Quotient.eq J.val).mpr hb
      exact ⟨s • b, by rw [map_smul, h, ← map_smul, smul_eq_mul, mul_one]⟩
    exact ⟨(Submodule.quotEquivOfEq _ _ hk).trans (f.quotKerEquivOfSurjective hs)⟩

private theorem criterion (h : IsFiniteLength R R) :
    FiniteType R ↔ ∃ S : Set (Param R), S.Finite ∧ ∀ I, ∃ J ∈ S, Matches I J := by
  let Q : Param R → SerialModule R := fun I => { carrier := R ⧸ I.val, serial := model h I }
  constructor
  · rintro ⟨S, hS, hc⟩
    choose p hp using (classify (R := R))
    refine ⟨p '' S, hS.image p, fun I => ?_⟩
    obtain ⟨N, hn, ⟨e⟩⟩ := hc (Q I)
    exact ⟨p N, ⟨N, hn, rfl⟩, (test I (p N)).mp ⟨e.trans (hp N).some⟩⟩
  · rintro ⟨S, hS, hc⟩
    refine ⟨Q '' S, hS.image Q, fun M => ?_⟩
    obtain ⟨I, ⟨e⟩⟩ := classify M
    obtain ⟨J, hj, hm⟩ := hc I
    exact ⟨Q J, ⟨J, hj, rfl⟩, ⟨e.trans ((test I J).mpr hm).some⟩⟩

end OMA.S_mo_316674_c2

open OMA.S_mo_316674_c2

theorem OMA.solution : type_of% @OMA.S_mo_316674_c2.main := by
  intro k G _ _ _ A _
  have h : IsFiniteLength A A := isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_tower k inferInstance, isArtinian_of_tower k inferInstance⟩
  refine ⟨model h, classify, test, criterion h, fun hk => ?_⟩
  have : Finite A := Module.finite_of_finite k
  have : Finite (Submodule A A) :=
    Finite.of_injective (fun U : Submodule A A => (U : Set A)) SetLike.coe_injective
  exact (criterion h).mpr ⟨Set.univ, Set.finite_univ, fun I =>
    ⟨I, Set.mem_univ _, (test I I).mp ⟨LinearEquiv.refl A _⟩⟩⟩
