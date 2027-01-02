import OMAStatements.S_mo_393757

namespace OMA.P_mo_393757

open OMA.S_mo_393757 TensorProduct

variable {k X G G' V W U : Type} [Field k] [Group G] [Group G'] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U] [Module k U]

lemma tr (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) (p : P.total)
    (hp : P.proj p = x) : ∃ f : V ≃ₗ[k] AssocFiber P x ρ, ∀ v, f v = assocMk P x ρ p hp v :=
  ⟨.ofBijective _ (ρ.apply_bijective (P.fiber_trans _ p
      ((P.proj_surj x).choose_spec.trans hp.symm)).choose) ≪≫ₗ
      ((assocFiberEquivBase P x ρ).linearEquiv k).symm,
    fun v => (assocFiberEquivBase P x ρ).symm_apply_apply (assocMk P x ρ p hp v)⟩

lemma act (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) (p : P.total)
    (hp : P.proj p = x) (g : G) (v : V) (h : P.proj (P.act p g) = x) :
    assocMk P x ρ (P.act p g) h v = assocMk P x ρ p hp (ρ g v) :=
  Quotient.sound ⟨g⁻¹, by simp [P.act_mul, P.act_one], ρ.inv_self_apply g v⟩

lemma fr (P : PrincipalBundle X G) (x : X) (ρ : Representation k G V) :
    Module.finrank k (AssocFiber P x ρ) = Module.finrank k V :=
  ((assocFiberEquivBase P x ρ).linearEquiv k).finrank_eq

lemma key (P : PrincipalBundle X G) (P' : PrincipalBundle X G')
    (ρ : Representation k G V) (ρ' : Representation k G' W) (τ : Representation k (G × G') U)
    (m : V ⊗[k] W ≃ₗ[k] U)
    (hm : ∀ g g' v w, m (ρ g v ⊗ₜ ρ' g' w) = τ (g, g') (m (v ⊗ₜ w))) :
    ∃ ψ : ∀ x : X, AssocFiber P x ρ ⊗[k] AssocFiber P' x ρ' ≃ₗ[k] AssocFiber (fiberProduct P P') x τ,
      ∀ (x : X) (p : P.total) (hp : P.proj p = x) (p' : P'.total) (hp' : P'.proj p' = x) v w,
        ψ x (assocMk P x ρ p hp v ⊗ₜ assocMk P' x ρ' p' hp' w) =
          assocMk (fiberProduct P P') x τ ⟨(p, p'), hp.trans hp'.symm⟩ hp (m (v ⊗ₜ w)) := by
  choose p h using P.proj_surj
  choose p' h' using P'.proj_surj
  choose a ha using fun x => tr P x ρ _ (h x)
  choose b hb using fun x => tr P' x ρ' _ (h' x)
  choose c hc using fun x => tr (fiberProduct P P') x τ ⟨(p x, p' x), (h x).trans (h' x).symm⟩ (h x)
  refine ⟨fun x => (congr (a x) (b x)).symm ≪≫ₗ m ≪≫ₗ c x, fun x q hq q' hq' v w => ?_⟩
  obtain ⟨g, rfl⟩ := P.fiber_trans _ q ((h x).trans hq.symm)
  obtain ⟨g', rfl⟩ := P'.fiber_trans _ q' ((h' x).trans hq'.symm)
  rw [act P x ρ _ (h x), act P' x ρ' _ (h' x), ← ha, ← hb, ← congr_tmul]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hm, hc]
  exact (act (fiberProduct P P') x τ ⟨(_, _), (h x).trans (h' x).symm⟩ (h x) (g, g') _ _).symm

end OMA.P_mo_393757

theorem OMA.solution : type_of% @OMA.S_mo_393757.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k X G G' V W _ _ _ _ _ _ _ P P' ρ ρ'
    exact OMA.P_mo_393757.key P P' ρ ρ' _ (.refl k _) fun _ _ _ _ => rfl
  · intro k X G G' V _ _ _ _ _ _ P P' ρ ρ' hcomm hdim x
    refine ⟨fun f => ?_⟩
    have := f.finrank_eq
    simp only [Module.finrank_tensorProduct, OMA.P_mo_393757.fr] at this
    nlinarith
  · intro k X G G' V _ _ _ _ _ P P' ρ ρ' hcomm hdim e he
    let c := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k V e)
      ⟨smul_left_injective k he, exists_smul_eq_of_finrank_eq_one hdim he⟩
    refine (OMA.P_mo_393757.key P P' ρ ρ' _
      (TensorProduct.congr c.symm (.refl k V) ≪≫ₗ TensorProduct.lid k V)
      fun g g' v w => ?_).imp fun ψ hψ x p hp p' hp' a b =>
        (hψ x p hp p' hp' _ _).trans (congrArg _ ?_)
    · show _ = ρ g (ρ' g' _)
      obtain ⟨α, hα, -⟩ := (ρ g).existsUnique_eq_smul_id_of_finrank_eq_one hdim
      obtain ⟨a, rfl⟩ := c.surjective v
      simp [hα, smul_smul, mul_comm]
    · show c.symm (c a) • b • e = _
      rw [c.symm_apply_apply, smul_smul]
