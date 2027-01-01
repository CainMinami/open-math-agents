import OMAStatements.S_mo_190710_c2

open OMA.S_mo_190710_c2
namespace BidualIdeal
variable {R : Type} [CommRing R] {J : Ideal R}

theorem extensive (J : Ideal R) : J ≤ hull J := by
  intro x hx
  exact ⟨{ toFun := fun f => f ⟨x, hx⟩
           map_add' := fun _ _ => rfl
           map_smul' := fun _ _ => rfl }, rfl⟩

variable [IsDomain R]

theorem divide {M : Type} [AddCommMonoid M] [Module R M] (a : R) (ha : a ≠ 0)
    (g : M →ₗ[R] R) (h : ∀ m, a ∣ g m) :
    ∃ f : M →ₗ[R] R, ∀ m, g m = a * f m := by
  choose f hf using h
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro x y
    apply mul_left_cancel₀ ha
    rw [mul_add, ← hf, ← hf, ← hf, map_add]
  · intro c x
    apply mul_left_cancel₀ ha
    change a * f (c • x) = a * (c * f x)
    rw [← hf, map_smul, smul_eq_mul, hf x, mul_left_comm]

omit [IsDomain R] in
theorem scale (u : J) (f : J →ₗ[R] R) :
    (u : R) • f = f u • J.subtype := by
  ext v
  change (u : R) • f v = f u * (v : R)
  rw [mul_comm, ← map_smul]
  change f ((u : R) • v) = (v : R) • f u
  rw [← map_smul]
  congr 1
  exact Subtype.ext (mul_comm (u : R) (v : R))

theorem inj (J : Ideal R) : Function.Injective (atInclusion J) := by
  intro F G h
  change F J.subtype = G J.subtype at h
  ext f
  by_cases e : ∃ u : J, (u : R) ≠ 0
  · obtain ⟨u, hu⟩ := e
    apply mul_left_cancel₀ hu
    change (u : R) • F f = (u : R) • G f
    rw [← map_smul, ← map_smul, scale, map_smul, map_smul, h]
  · have hf : f = 0 := by
      ext u
      have hu : u = 0 := Subtype.ext (by exact not_ne_iff.mp (fun hn => e ⟨u, hn⟩))
      rw [hu, map_zero, map_zero]
    rw [hf, map_zero, map_zero]

theorem test {x : R} (hx : x ∈ hull J) (a b : R)
    (h : ∀ y ∈ J, a ∣ b * y) : a ∣ b * x := by
  obtain ⟨F, rfl⟩ := hx
  by_cases ha : a = 0
  · subst a
    have he : b • J.subtype = 0 := by
      ext y
      exact zero_dvd_iff.mp (h y y.property)
    change 0 ∣ b • F J.subtype
    rw [← map_smul, he, map_zero]
  obtain ⟨f, hf⟩ := divide a ha (b • J.subtype) (fun y => h y y.property)
  have he : b • J.subtype = a • f := LinearMap.ext hf
  refine ⟨F f, ?_⟩
  change b • F J.subtype = a • F f
  rw [← map_smul, he, map_smul]

theorem formula (a : R) (ha : a ∈ J) (hn : a ≠ 0) :
    let P := Ideal.span ({a} : Set R)
    hull J = P.colon (P.colon (J : Set R) : Set R) := by
  intro P
  ext x
  constructor
  · intro hx
    apply Submodule.mem_colon.mpr
    intro b hb
    apply Ideal.mem_span_singleton.mpr
    rw [smul_eq_mul, mul_comm]
    exact test hx a b fun y hy => Ideal.mem_span_singleton.mp
      (Submodule.mem_colon.mp hb y hy)
  · intro hx
    let u : J := ⟨a, ha⟩
    let g : (J →ₗ[R] R) →ₗ[R] R :=
      { toFun := fun f => x * f u
        map_add' := fun f f' => mul_add x (f u) (f' u)
        map_smul' := fun c f => mul_left_comm x c (f u) }
    have hg : ∀ f, a ∣ g f := by
      intro f
      apply Ideal.mem_span_singleton.mp
      apply Submodule.mem_colon.mp hx (f u)
      apply Submodule.mem_colon.mpr
      intro y hy
      apply Ideal.mem_span_singleton.mpr
      exact ⟨f ⟨y, hy⟩, (LinearMap.congr_fun (scale u f) ⟨y, hy⟩).symm⟩
    obtain ⟨F, hF⟩ := divide a hn g hg
    refine ⟨F, mul_left_cancel₀ hn ?_⟩
    change a * F J.subtype = a * x
    rw [← hF]
    exact mul_comm x a

theorem finiteHull [NormalizedGCDMonoid R] (s : Finset R) :
    hull (Ideal.span (s : Set R)) = Ideal.span ({s.gcd id} : Set R) := by
  let J := Ideal.span (s : Set R)
  let d := s.gcd id
  have hJ : J ≤ Ideal.span ({d} : Set R) :=
    Ideal.span_le.mpr fun _ hy => Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hy)
  ext x
  constructor
  · intro hx
    apply Ideal.mem_span_singleton.mpr
    simpa using test hx d 1 (fun y hy => by
      rw [one_mul]
      exact Ideal.mem_span_singleton.mp (hJ hy))
  · intro hx
    by_cases e : ∃ a ∈ J, a ≠ 0
    · obtain ⟨a, ha, hn⟩ := e
      change x ∈ hull J
      rw [formula a ha hn]
      apply Submodule.mem_colon.mpr
      intro b hb
      apply Ideal.mem_span_singleton.mpr
      rw [smul_eq_mul, mul_comm]
      by_cases h : b = 0
      · simp [h]
      obtain ⟨c, hc⟩ := dvd_lcm_left b a
      have hcd : c ∣ d := by
        apply Finset.dvd_gcd
        intro y hy
        have hl : lcm b a ∣ b * y :=
          lcm_dvd (dvd_mul_right _ _) (Ideal.mem_span_singleton.mp
            (Submodule.mem_colon.mp hb y (Ideal.subset_span hy)))
        rw [hc] at hl
        obtain ⟨t, ht⟩ := hl
        rw [mul_assoc] at ht
        exact ⟨t, mul_left_cancel₀ h ht⟩
      apply dvd_trans (dvd_lcm_right b a)
      rw [hc]
      exact mul_dvd_mul_left b (hcd.trans (Ideal.mem_span_singleton.mp hx))
    · have hd : (0 : R) ∣ d := by
        apply Finset.dvd_gcd
        intro y hy
        exact zero_dvd_iff.mpr (not_ne_iff.mp fun h => e ⟨y, Ideal.subset_span hy, h⟩)
      have hz := zero_dvd_iff.mp (hd.trans (Ideal.mem_span_singleton.mp hx))
      rw [hz]
      exact Submodule.zero_mem _

open Matrix in
theorem cokernel (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (ha : A.det ≠ 0) :
    let I := Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin)
    hull I = I := by
  dsimp only
  rw [Submodule.annihilator_quotient]
  refine le_antisymm ?_ (extensive _)
  intro x hx
  apply Submodule.mem_colon.mpr
  intro v _
  have hd : ∀ i, A.det ∣ x * (A.adjugate *ᵥ v) i := by
    intro i
    rw [mul_comm]
    apply test hx
    intro y hy
    obtain ⟨w, hw⟩ := Submodule.mem_colon.mp hy v (Set.mem_univ v)
    change A *ᵥ w = y • v at hw
    have h := congrArg (fun z => A.adjugate *ᵥ z) hw
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at h
    exact ⟨w i, (mul_comm _ _).trans (congrFun h.symm i)⟩
  choose w hw using hd
  have he : x • (A.adjugate *ᵥ v) = A.det • w := funext hw
  refine ⟨w, ?_⟩
  change A *ᵥ w = x • v
  have h := congrArg (fun z => A *ᵥ z) he
  rw [mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec,
    mulVec_smul, smul_comm x A.det] at h
  exact funext fun i => mul_left_cancel₀ ha (congrFun h.symm i)

end BidualIdeal

open BidualIdeal in
theorem OMA.solution : type_of% @OMA.S_mo_190710_c2.main := by
  intro k R _ _ _ _ _
  constructor
  · exact extensive
  intro inst
  refine ⟨fun J => ⟨inj J, fun a ha hn => formula a ha hn⟩, ?_, cokernel⟩
  intro gcdInst
  exact finiteHull
