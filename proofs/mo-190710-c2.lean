import OMAStatements.S_mo_190710_c2

namespace BidualIdeal
open OMA.S_mo_190710_c2 Matrix
variable {R : Type} [CommRing R] {J : Ideal R}

theorem extensive (J : Ideal R) : J ≤ hull J := fun x hx =>
  ⟨LinearMap.applyₗ ⟨x, hx⟩, rfl⟩

theorem scale (F : (J →ₗ[R] R) →ₗ[R] R) (u : J) (f : J →ₗ[R] R) :
    u * F f = f u * F J.subtype := by
  simp only [← smul_eq_mul, ← map_smul]
  congr 1
  ext v
  exact (f.map_smul _ v).symm.trans ((congrArg f (Subtype.ext (mul_comm _ _))).trans
    ((f.map_smul _ u).trans (mul_comm _ _)))

variable [IsDomain R]

theorem divide {M : Type} [AddCommMonoid M] [Module R M] (a : R)
    (g : M →ₗ[R] R) (h : ∀ m, a ∣ g m) : ∃ f : M →ₗ[R] R, g = a • f := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, by ext; simpa using h _⟩
  exact ⟨g.codRestrictOfInjective (.mulLeft R a) (mul_right_injective₀ ha) fun m =>
    (h m).imp fun _ => Eq.symm, (LinearMap.codRestrictOfInjective_comp g (.mulLeft R a) _ _).symm⟩

theorem inj (J : Ideal R) : Function.Injective (atInclusion J) := by
  intro F G h
  ext f
  rcases eq_or_ne J ⊥ with rfl | e
  · simp [Subsingleton.elim f 0]
  obtain ⟨u, hu, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  exact mul_left_cancel₀ hn
    ((scale F ⟨u, hu⟩ f).trans ((congrArg _ h).trans (scale G ⟨u, hu⟩ f).symm))

theorem test {x : R} (hx : x ∈ hull J) (a b : R)
    (h : ∀ y ∈ J, a ∣ b * y) : a ∣ x * b := by
  obtain ⟨F, rfl⟩ := hx
  obtain ⟨f, hf⟩ := divide a (b • J.subtype) fun y => h y y.2
  have := congrArg F hf
  simp only [map_smul] at this
  exact ⟨F f, (mul_comm _ _).trans this⟩

theorem formula (a : R) (ha : a ∈ J) (hn : a ≠ 0) (x : R) :
    x ∈ hull J ↔ ∀ b, (∀ y ∈ J, a ∣ b * y) → a ∣ x * b := by
  refine ⟨fun hx => test hx a, fun hx => ?_⟩
  obtain ⟨F, hF⟩ := divide a (x • LinearMap.applyₗ ⟨a, ha⟩) fun f => hx (f ⟨a, ha⟩) fun y hy =>
    ⟨f ⟨y, hy⟩, (scale (.applyₗ ⟨y, hy⟩) ⟨a, ha⟩ f).symm⟩
  exact ⟨F, mul_left_cancel₀ hn ((LinearMap.congr_fun hF J.subtype).symm.trans (mul_comm x a))⟩

theorem finiteHull [NormalizedGCDMonoid R] (s : Finset R) :
    hull (Ideal.span (s : Set R)) = Ideal.span {s.gcd id} := by
  ext x
  rw [Ideal.mem_span_singleton]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · simpa using test hx (s.gcd id) 1 fun y hy => by
      rw [one_mul, ← Ideal.mem_span_singleton]
      exact Ideal.span_le.mpr (fun _ hz => Ideal.mem_span_singleton.mpr (Finset.gcd_dvd hz)) hy
  by_cases e : ∃ a ∈ s, a ≠ 0
  · obtain ⟨a, ha, hn⟩ := e
    refine (formula a (Ideal.subset_span ha) hn x).2 fun b hb => ?_
    rw [mul_comm]
    exact dvd_trans (dvd_trans (Finset.dvd_gcd fun y hy => hb y (Ideal.subset_span hy))
      (Finset.gcd_mul_left' s id b).dvd) (mul_dvd_mul_left b hx)
  · push Not at e
    rw [(Finset.gcd_eq_zero_iff (f := id)).mpr e, zero_dvd_iff] at hx
    exact hx ▸ zero_mem _

theorem cokernel (n : ℕ) (A : Matrix (Fin n) (Fin n) R) (ha : A.det ≠ 0) :
    let I := Module.annihilator R ((Fin n → R) ⧸ LinearMap.range A.mulVecLin)
    hull I = I := by
  rw [Submodule.annihilator_quotient]
  refine le_antisymm (fun x hx => Submodule.mem_colon.mpr fun v _ => ?_) (extensive _)
  have hd : ∀ i, A.det ∣ x * (A.adjugate *ᵥ v) i := fun i => by
    refine test hx _ _ fun y hy => ?_
    obtain ⟨w, hw⟩ := Submodule.mem_colon.mp hy v trivial
    have h := congrArg (A.adjugate *ᵥ ·) hw
    simp [adjugate_mul, smul_mulVec, mulVec_smul] at h
    exact ⟨w i, (mul_comm _ _).trans (congrFun h.symm i)⟩
  choose w hw using hd
  refine ⟨w, smul_right_injective _ ha ?_⟩
  show A.det • A *ᵥ w = A.det • x • v
  rw [← mulVec_smul, ← show x • _ = A.det • w from funext hw, mulVec_smul, mulVec_mulVec,
    mul_adjugate, smul_mulVec, one_mulVec, smul_comm]

end BidualIdeal

open BidualIdeal in
theorem OMA.solution : type_of% @OMA.S_mo_190710_c2.main := by
  intro k R _ _ _ _ _
  exact ⟨extensive, ⟨fun J => ⟨inj J, fun a ha hn => by
    intro P
    ext x
    simp [P, Submodule.mem_colon, Ideal.mem_span_singleton, formula a ha hn]⟩, finiteHull, cokernel⟩⟩
