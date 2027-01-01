import OMAStatements.S_arxiv_2609_34307_c2
import Mathlib

namespace P2609
open OMA.S_arxiv_2609_34307_c2 Module

section gen
variable {D V : Type} [DivisionRing D] [AddCommGroup V] [Module D V]

lemma functional {W : Submodule D V} {v w : V} (hv : v ∉ W) (hw : w ∉ W) :
    ∃ f : V →ₗ[D] D, f v = 1 ∧ f w ≠ 0 ∧ ∀ x ∈ W, f x = 0 := by
  obtain ⟨f, hf, hfW⟩ := Submodule.exists_le_ker_of_notMem hv
  obtain ⟨g, hg, hgW⟩ := Submodule.exists_le_ker_of_notMem hw
  have hz : ∃ h : V →ₗ[D] D, h v ≠ 0 ∧ h w ≠ 0 ∧ ∀ x ∈ W, h x = 0 := by
    by_cases a : f w = 0
    · by_cases b : g v = 0
      · exact ⟨f + g, by simp [b, hf], by simp [a, hg], fun x hx => by
          simp [LinearMap.mem_ker.1 (hfW hx), LinearMap.mem_ker.1 (hgW hx)]⟩
      · exact ⟨g, b, hg, fun x hx => hgW hx⟩
    · exact ⟨f, hf, a, fun x hx => hfW hx⟩
  obtain ⟨h, h1, h2, h3⟩ := hz
  refine ⟨(LinearMap.toSpanSingleton D D (h v)⁻¹).comp h, ?_, ?_, ?_⟩
  · simp [h1]
  · simp [h1, h2]
  · intro x hx; simp [h3 x hx]

/-- The dilatransvection `x ↦ x + f x • u` as an automorphism. -/
def dil (f : V →ₗ[D] D) (u : V) (h : 1 + f u ≠ 0) : V ≃ₗ[D] V :=
  { (LinearMap.id + (LinearMap.toSpanSingleton D V u).comp f) with
    invFun := fun x => x - (f x * (1 + f u)⁻¹) • u
    left_inv := fun x => by
      have : f x + f x * f u = f x * (1 + f u) := by rw [mul_add, mul_one]
      simp [this, mul_assoc, h]
    right_inv := fun x => by
      have e : f x - f x * (1 + f u)⁻¹ * f u = f x * (1 + f u)⁻¹ := by
        have : f x = f x * (1 + f u)⁻¹ * (1 + f u) := by rw [mul_assoc, inv_mul_cancel₀ h, mul_one]
        nth_rewrite 1 [this]
        rw [mul_add, mul_one, add_sub_cancel_right]
      simp [e] }

lemma dil_apply (f : V →ₗ[D] D) (u : V) (h : 1 + f u ≠ 0) (x : V) : dil f u h x = x + f x • u := by
  simp [dil]

lemma gen [FiniteDimensional D V] (N : Subgroup (V ≃ₗ[D] V)) (hN : ∀ f u h, dil f u h ∈ N) (e : V ≃ₗ[D] V) : e ∈ N := by
  have key : ∀ W : Submodule D V, ∀ e : V ≃ₗ[D] V, LinearMap.fixedSubmodule (e : V →ₗ[D] V) = W → e ∈ N := by
    intro W
    induction W using WellFoundedGT.induction with
    | ind W ih =>
      intro e he
      by_cases ht : W = ⊤
      · rw [ht] at he
        have : e = 1 := by
          ext x
          have : x ∈ LinearMap.fixedSubmodule (e : V →ₗ[D] V) := by rw [he]; trivial
          simpa using LinearMap.mem_fixedSubmodule_iff.1 this
        rw [this]; exact N.one_mem
      · obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ht)
        have hev : e v ∉ W := by
          intro h
          rw [← he] at h hv
          have h' := LinearMap.mem_fixedSubmodule_iff.1 h
          exact hv (LinearMap.mem_fixedSubmodule_iff.2 (e.injective (by simpa using h')))
        obtain ⟨f, f1, f2, f3⟩ := functional hv hev
        have hu : 1 + f (e v - v) ≠ 0 := by simpa [f1] using f2
        set t := dil f (e v - v) hu with htdef
        have tv : t v = e v := by rw [htdef, dil_apply, f1]; simp
        have hmem : t⁻¹ * e ∈ N := by
          refine ih _ ?_ (t⁻¹ * e) rfl
          refine lt_of_le_of_ne ?_ ?_
          · intro x hx
            have ex : e x = x := by rw [← he] at hx; simpa using LinearMap.mem_fixedSubmodule_iff.1 hx
            have tx : t x = x := by rw [htdef, dil_apply, f3 x hx]; simp
            refine LinearMap.mem_fixedSubmodule_iff.2 ?_
            change t.symm (e x) = x
            rw [ex, LinearEquiv.symm_apply_eq, tx]
          · intro h
            apply hv
            rw [h]
            refine LinearMap.mem_fixedSubmodule_iff.2 ?_
            change t.symm (e v) = v
            rw [LinearEquiv.symm_apply_eq, tv]
        have := N.mul_mem (hN f (e v - v) hu) hmem
        rwa [← htdef, mul_inv_cancel_left] at this
  exact key _ e rfl

end gen

section blocks
variable {D : Type} [DivisionRing D] {m : ℕ}

lemma isBlock (h : G D m) (h1 : (h (1, 0)).2 = 0) (h2 : ∀ w, (h (0, w)).1 = 0) :
    ∃ g₁ : D ≃ₗ[D] D, ∃ g₂ : GLn D m, h = g₁.prodCongr g₂ := by
  have h1' : ∀ a : D, (h (a, 0)).2 = 0 := by
    intro a
    have : ((a, 0) : D × (Fin m → D)) = a • (1, 0) := by simp
    rw [this, map_smul, Prod.smul_snd, h1, smul_zero]
  let a₁ : D →ₗ[D] D := (LinearMap.fst D D (Fin m → D)).comp ((h : _ →ₗ[D] _).comp (LinearMap.inl D D (Fin m → D)))
  let a₂ : (Fin m → D) →ₗ[D] (Fin m → D) :=
    (LinearMap.snd D D (Fin m → D)).comp ((h : _ →ₗ[D] _).comp (LinearMap.inr D D (Fin m → D)))
  have i₁ : Function.Injective a₁ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : h (a, 0) = 0 := Prod.ext ha (h1' a)
    have := (map_eq_zero_iff h h.injective).1 this
    exact (Prod.ext_iff.1 this).1
  have i₂ : Function.Injective a₂ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have : h (0, a) = 0 := Prod.ext (h2 a) ha
    have := (map_eq_zero_iff h h.injective).1 this
    exact (Prod.ext_iff.1 this).2
  refine ⟨LinearEquiv.ofInjectiveEndo a₁ i₁, LinearEquiv.ofInjectiveEndo a₂ i₂, ?_⟩
  refine LinearEquiv.ext fun x => ?_
  obtain ⟨a, w⟩ := x
  have : ((a, w) : D × (Fin m → D)) = (a, 0) + (0, w) := by simp
  have e : h (a, w) = h (a, 0) + h (0, w) := by rw [← map_add, ← this]
  refine Prod.ext ?_ ?_
  · rw [e, Prod.fst_add, h2 w, add_zero]; rfl
  · rw [e, Prod.snd_add, h1' a, zero_add]; rfl

lemma frame (y : D × (Fin m → D)) (φ : (D × (Fin m → D)) →ₗ[D] D) (hy : φ y = 1) :
    ∃ g : G D m, g (1, 0) = y ∧ ∀ w, φ (g (0, w)) = 0 := by
  have hr : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro a
    exact ⟨a • y, by simp [hy]⟩
  have hk : finrank D (LinearMap.ker φ) = m := by
    have := LinearMap.finrank_range_add_finrank_ker φ
    rw [hr, finrank_top, finrank_prod, finrank_self, finrank_fin_fun] at this
    omega
  let κ : (Fin m → D) ≃ₗ[D] LinearMap.ker φ := LinearEquiv.ofFinrankEq _ _ (by rw [hk, finrank_fin_fun])
  let g₀ : (D × (Fin m → D)) →ₗ[D] (D × (Fin m → D)) :=
    (LinearMap.toSpanSingleton D _ y).coprod ((LinearMap.ker φ).subtype.comp (κ : _ →ₗ[D] _))
  have ha : ∀ a w, g₀ (a, w) = a • y + (κ w : D × (Fin m → D)) := fun a w => by simp [g₀]
  have hi : Function.Injective g₀ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, w⟩ h
    rw [ha] at h
    have h0 : a = 0 := by simpa [hy] using congrArg φ h
    subst h0
    have : κ w = 0 := by simpa using h
    simpa using this
  refine ⟨LinearEquiv.ofInjectiveEndo g₀ hi, ?_, fun w => ?_⟩
  · change g₀ (1, 0) = y
    rw [ha]; simp
  · change φ (g₀ (0, w)) = 0
    rw [ha]; simp

lemma normal_top (hm : 2 ≤ m) (N : Subgroup (G D m)) [N.Normal]
    (hN : ∀ (g₁ : D ≃ₗ[D] D) (g₂ : GLn D m), g₁.prodCongr g₂ ∈ N) (e : G D m) : e ∈ N := by
  have conj : ∀ (t : G D m) (y : D × (Fin m → D)) (φ : (D × (Fin m → D)) →ₗ[D] D) (c : D), φ y = 1 → t y = c • y →
      (∀ x, φ x = 0 → φ (t x) = 0) → t ∈ N := by
    intro t y φ c hy ht hφ
    obtain ⟨g, g1, g2⟩ := frame y φ hy
    have hφg : ∀ x, φ x = (g.symm x).1 := by
      intro x
      obtain ⟨⟨a, w⟩, rfl⟩ := g.surjective x
      have : ((a, w) : D × (Fin m → D)) = a • (1, 0) + (0, w) := by simp
      rw [LinearEquiv.symm_apply_apply, this, map_add, map_smul, g1, map_add, map_smul, hy, g2 w]
      simp
    obtain ⟨k₁, k₂, hk⟩ := isBlock (g⁻¹ * t * g)
      (by change (g.symm (t (g (1, 0)))).2 = 0
          rw [g1, ht, map_smul, ← g1, LinearEquiv.symm_apply_apply]; simp)
      (fun w => by
        change (g.symm (t (g (0, w)))).1 = 0
        rw [← hφg]; exact hφ _ (g2 w))
    have := Subgroup.Normal.conj_mem ‹N.Normal› _ (hN k₁ k₂) g
    rw [← hk] at this
    convert this using 1
    group
  apply gen N _ e
  intro f u h
  by_cases hu : f u = 0
  · have : ∃ y, f y = 0 ∧ y ∉ Submodule.span D {u} := by
      by_contra! hc
      have hle : LinearMap.ker f ≤ Submodule.span D {u} := fun y hy => hc y hy
      have a := Submodule.finrank_mono hle
      have b : finrank D (Submodule.span D {u}) ≤ 1 := by simpa using finrank_span_le_card (R := D) ({u} : Set (D × (Fin m → D)))
      have c := LinearMap.finrank_range_add_finrank_ker f
      have d := (LinearMap.range f).finrank_le
      rw [finrank_prod, finrank_self, finrank_fin_fun] at c
      rw [finrank_self] at d
      omega
    obtain ⟨y, hy, hyu⟩ := this
    obtain ⟨φ, p1, -, p3⟩ := functional hyu hyu
    refine conj _ y φ 1 p1 (by rw [dil_apply, hy]; simp) fun x hx => ?_
    rw [dil_apply, map_add, hx, map_smul, p3 u (Submodule.mem_span_singleton_self u)]; simp
  · refine conj _ u ((LinearMap.toSpanSingleton D D (f u)⁻¹).comp f) (1 + f u) (by simp [hu])
      (by rw [dil_apply, add_smul, one_smul]) fun x hx => ?_
    have : f x = 0 := by simpa [hu] using hx
    rw [dil_apply, this]; simpa using hx

end blocks
end P2609

open OMA.S_arxiv_2609_34307_c2 P2609 Module in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_34307_c2.main := by
  intro D _ m hm ν₁ ν' hν hne E _ _ hE π s
  constructor
  · rintro ⟨f, hf, hper⟩
    haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
    have finj : Function.Injective f := by
      have hr : LinearMap.range f = ⊤ := by
        rw [LinearMap.range_eq_top]; exact LinearMap.surjective hf
      have := LinearMap.finrank_range_add_finrank_ker f
      rw [hr, finrank_top, finrank_self, hE] at this
      exact LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 (by omega))
    obtain ⟨v0, hv0⟩ : ∃ v, f v ≠ 0 := by
      by_contra! h; exact hf (LinearMap.ext h)
    -- every endomorphism is a scalar
    have scal : ∀ T : E →ₗ[ℂ] E, ∀ v, T v = (f (T v0) / f v0) • v := by
      intro T v
      obtain ⟨c, rfl⟩ : ∃ c : ℂ, c • v0 = v := ⟨f v / f v0, finj (by simp [hv0])⟩
      apply finj; simp; field_simp
    have comm : ∀ g h : G D m, π (g * h * g⁻¹) = π h := by
      intro g h
      have : π g * π h = π h * π g := by
        ext v
        change π g (π h v) = π h (π g v)
        rw [scal (π g) (π h v), scal (π g) v, map_smul]
      rw [map_mul, map_mul, this, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    obtain ⟨d, hd⟩ := hne
    have i0 : 0 < m := by omega
    let σ : G D m :=
      { toFun := fun x => (x.2 ⟨0, i0⟩, Function.update x.2 ⟨0, i0⟩ x.1)
        invFun := fun x => (x.2 ⟨0, i0⟩, Function.update x.2 ⟨0, i0⟩ x.1)
        map_add' := fun x y => by
          refine Prod.ext rfl ?_
          change Function.update (x.2 + y.2) _ (x.1 + y.1) = _
          rw [Function.update_add]; rfl
        map_smul' := fun c x => by
          refine Prod.ext rfl ?_
          change Function.update (c • x.2) _ (c • x.1) = _
          rw [Function.update_smul]; rfl
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
    have hσ : σ * (d.prodCongr (LinearEquiv.refl D (Fin m → D))) * σ⁻¹ =
        (LinearEquiv.refl D D).prodCongr (firstCoord d) := by
      rw [mul_inv_eq_iff_eq_mul]
      refine LinearEquiv.ext fun x => ?_
      refine Prod.ext rfl (funext fun i => ?_)
      change Function.update x.2 ⟨0, i0⟩ (d x.1) i =
        (if i.val = 0 then d else LinearEquiv.refl D D) (Function.update x.2 ⟨0, i0⟩ x.1 i)
      by_cases hi : i = ⟨0, i0⟩
      · subst hi; simp
      · have : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hi, this]
    have e1 := hper d (LinearEquiv.refl D _) v0
    have e2 := hper (LinearEquiv.refl D D) (firstCoord d) v0
    rw [← hσ, comm, e1, hν] at e2
    have o1 : ν₁ (LinearEquiv.refl D D) = 1 := map_one ν₁
    have o2 : ν' (LinearEquiv.refl D (Fin m → D)) = 1 := map_one ν'
    rw [o1, o2] at e2
    have e3 := mul_right_cancel₀ hv0 e2
    rw [Complex.ofReal_inj] at e3
    simp only [Positive.val_one, Real.one_rpow, mul_one, one_mul] at e3
    have hs : s = 0 := by
      by_contra hs
      have h1 : (ν₁ d : ℝ) ≠ 1 := fun h => hd (Subtype.ext h)
      rcases (Real.rpow_right_inj (ν₁ d).2 h1).1 e3 with h
      exact hs (by linarith)
    refine ⟨fun g => ?_, hs⟩
    subst hs
    have := normal_top hm (MonoidHom.ker π) (fun g₁ g₂ => by
      rw [MonoidHom.mem_ker]
      ext v
      apply finj
      simpa using hper g₁ g₂ v) g
    exact MonoidHom.mem_ker.1 this
  · rintro ⟨h, rfl⟩
    haveI : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ hE
    haveI : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hE
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
    exact ⟨f, fun h0 => hf (by simp [h0]), fun g₁ g₂ w => by simp [h]⟩
