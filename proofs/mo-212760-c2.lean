import OMAStatements.S_mo_212760_c2

open OMA.S_mo_212760_c2

namespace BooleanChecks

variable {n m : ℕ}

def test (w : Table n) : Module.Dual Bit (Table n) where
  toFun f := ∑ x, w x * f x
  map_add' f g := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a f := by
    simp [Finset.mul_sum, mul_left_comm]

def point (y : Cube n) : Table n := fun x => if x = y then 1 else 0

lemma at_point (w : Table n) (y : Cube n) : test w (point y) = w y := by
  change (∑ x, w x * point y x) = _
  simp [point]

lemma representation (L : Module.Dual Bit (Table n)) :
    test (fun y => L (point y)) = L := by
  apply LinearMap.ext
  intro f
  have h : (∑ y, f y • point y) = f := by
    funext x
    simp [Finset.sum_apply, point]
  change (∑ y, L (point y) * f y) = L f
  conv => rhs; rw [← h, map_sum]
  simp [mul_comm]

lemma balance (d : ℕ) (w : Table n) :
    test w ∈ (low n d).dualAnnihilator ↔ balanced d w := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h I hi
    exact h _ (Submodule.subset_span ⟨I, hi, rfl⟩)
  · intro h
    change low n d ≤ LinearMap.ker (test w)
    apply Submodule.span_le.mpr
    rintro _ ⟨I, hi, rfl⟩
    exact h I hi

def pull (p : Cube n → Cube m) : Table m →ₗ[Bit] Table n where
  toFun s := s ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def checks (p : Cube n → Cube m) (d : ℕ) :=
  (low n d).dualAnnihilator.map (pull p).dualMap

lemma lift_iff (p : Cube n → Cube m) (d : ℕ) (v : Table m) :
    test v ∈ checks p d ↔ liftable p d v := by
  constructor
  · rintro ⟨L, hL, he⟩
    refine ⟨fun x => L (point x), (balance _ _).mp (by rwa [representation]), ?_⟩
    intro y
    have h := DFunLike.congr_fun he (point y)
    change L (point y ∘ p) = test v (point y) at h
    rw [at_point, ← representation L] at h
    change (∑ x, L (point x) * point y (p x)) = v y at h
    simpa [point] using h
  · rintro ⟨w, hw, he⟩
    refine ⟨test w, (balance _ _).mpr hw, ?_⟩
    rw [← representation ((pull p).dualMap (test w))]
    apply congrArg test
    funext y
    change (∑ x, w x * point y (p x)) = v y
    simpa [point] using he y

lemma orth (p : Cube n → Cube m) (d : ℕ) (s : Table m) :
    s ∘ p ∈ low n d ↔ s ∈ (checks p d).dualCoannihilator := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff,
    Submodule.mem_dualCoannihilator]
  constructor
  · rintro h _ ⟨L, hL, rfl⟩
    exact h L hL
  · intro h L hL
    exact h _ ⟨L, hL, rfl⟩

end BooleanChecks

open BooleanChecks

theorem OMA.solution : type_of% @OMA.S_mo_212760_c2.main := by
  intro n m d k p
  constructor
  · intro s
    rw [orth, Submodule.mem_dualCoannihilator]
    constructor
    · intro h v hv
      exact h (test v) ((lift_iff _ _ _).mpr hv)
    · intro h L hL
      rw [← representation L] at hL ⊢
      exact h _ ((lift_iff _ _ _).mp hL)
  · have duality : (checks p d).dualCoannihilator ≤ low m k ↔
        (low m k).dualAnnihilator ≤ checks p d := by
      rw [← Subspace.dualAnnihilator_le_dualAnnihilator_iff,
        Subspace.dualCoannihilator_dualAnnihilator_eq]
    constructor
    · rintro ⟨s, hs, hp⟩
      by_contra! h
      apply hs
      apply duality.mpr _ ((orth p d s).mp hp)
      intro L hL
      rw [← representation L] at hL ⊢
      exact (lift_iff _ _ _).mpr (h _ ((balance _ _).mp hL))
    · rintro ⟨v, hv, hn⟩
      by_contra! h
      apply hn
      apply (lift_iff _ _ _).mp
      apply duality.mp _ ((balance _ _).mpr hv)
      intro s hs
      by_contra hns
      exact h s hns ((orth p d s).mpr hs)
