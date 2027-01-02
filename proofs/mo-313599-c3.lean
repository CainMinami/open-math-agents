import OMAStatements.S_mo_313599_c3

/-!
Proof of the modular analogue of Mednykh's formula

This file proves `OMA.S_mo_313599_c3.main`. The definitions `IsFullList`, `brauer`,
`IsDecompositionMatrix`, `degree`, and `word` in the statement were reused from `mo-313599-c2`.
The proof combines:
1. Complex character orthogonality and completeness to evaluate the central handle element
   `H = ∑_{a ∈ G_{p'}} ∑_{b ∈ G} [a, b]` on each complex irreducible representation `ρ i`,
   obtaining the genus-`g` formula in terms of the diagonal entries of the projection matrix
   `Q_{i₁, i₂} = |G|⁻¹ ∑_{a ∈ G_{p'}} χ_{i₁}(a) χ_{i₂}(a⁻¹)`.
2. Elementary cyclotomic reduction (`Algebra.adjoin ℤ {ω} →+* k`), `p`-part/`p'`-part trace
   invariance, and the Jacobson density theorem to prove `ℂ`-linear independence of the
   irreducible Brauer characters on `p`-regular elements.
3. Linear algebra on `Q = D M D^t` and `Q² = Q` to prove `pRegClassCount G p = |J|`,
   invertibility of the Cartan matrix `C = D^t D`, `M = C⁻¹`, and `Q = D C⁻¹ D^t`.
-/

namespace OMA.P_mo_313599_c3

noncomputable section
open Classical
open Representation
open OMA.S_mo_313599_c3
open scoped MonoidAlgebra

private lemma orderOf_conj_eq {G : Type} [Group G] (g h : G) :
    orderOf (h * g * h⁻¹) = orderOf g := by
  exact orderOf_injective (MulAut.conj h).toMonoidHom (MulAut.conj h).injective g

private lemma coeff_mul_of {G : Type} [Group G] (f : ℂ[G]) (c x : G) :
    (f * MonoidAlgebra.of ℂ G c).coeff x = f.coeff (x * c⁻¹) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_eq_coeff_mul (x * c⁻¹)
    (fun y _ => eq_mul_inv_iff_mul_eq.symm), mul_one]

private lemma coeff_of_mul {G : Type} [Group G] (f : ℂ[G]) (c x : G) :
    (MonoidAlgebra.of ℂ G c * f).coeff x = f.coeff (c⁻¹ * x) := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_eq_mul_coeff (c⁻¹ * x)
    (fun y _ => ⟨fun h => by rw [← h]; group, fun h => by rw [h]; group⟩), one_mul]

private lemma coeff_finset_sum {G ι : Type} [Group G] (s : Finset ι) (f : ι → ℂ[G]) (x : G) :
    (∑ i ∈ s, f i).coeff x = ∑ i ∈ s, (f i).coeff x := by
  let φ : ℂ[G] →+ ℂ :=
    { toFun := fun w => w.coeff x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum φ f s

private lemma irred_dim_pos {K G : Type} [Field K] [Group G] {m : ℕ}
    (ρ : Representation K G (Fin m → K)) (h : ρ.IsIrreducible) : 0 < m := by
  by_contra h0
  have hm : m = 0 := by omega
  subst hm
  have htop : (⊤ : Subrepresentation ρ) = ⊥ := by
    apply Subrepresentation.toSubmodule_injective
    ext v
    change v ∈ (⊤ : Submodule K (Fin 0 → K)) ↔ v ∈ (⊥ : Submodule K (Fin 0 → K))
    simp [Subsingleton.elim v 0]
  have : ρ.IsIrreducible := h
  exact bot_ne_top htop.symm

private lemma brauer_one {k G : Type} [Field k] [Group G] {m : ℕ}
    (L : k →*₀ ℂ) (σ : Representation k G (Fin m → k)) :
    brauer L σ 1 = (m : ℂ) := by
  unfold brauer
  have h1 : σ 1 = LinearMap.id := map_one σ
  rw [h1]
  have hcp : (LinearMap.id : Module.End k (Fin m → k)).charpoly = (Polynomial.X - 1) ^ m := by
    rw [← LinearMap.charpoly_toMatrix (f := LinearMap.id) (Pi.basisFun k (Fin m))]
    simp [Matrix.charpoly_one]
  rw [hcp]
  have hroots : ((Polynomial.X - 1 : Polynomial k) ^ m).roots = Multiset.replicate m (1 : k) := by
    rw [Polynomial.roots_pow, show (1 : Polynomial k) = Polynomial.C 1 from rfl,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  rw [hroots, Multiset.map_replicate, map_one, Multiset.sum_replicate, nsmul_eq_mul, mul_one]

private lemma char_one_fin {G : Type} [Group G] {m : ℕ}
    (ρ : Representation ℂ G (Fin m → ℂ)) :
    ρ.character 1 = (m : ℂ) := by
  simp [Representation.character]

private lemma degree_eq_dim {k G I J : Type} [Field k] [Group G] [Fintype J]
    {n : I → ℕ} {x : J → ℕ} {p : ℕ} {L : k →*₀ ℂ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)}
    {σ : ∀ j, Representation k G (Fin (x j) → k)} {D : Matrix I J ℕ}
    (hD : IsDecompositionMatrix p L ρ σ D) (i : I) :
    degree D x i = (n i : ℂ) := by
  have h1 : Nat.Coprime (orderOf (1 : G)) p := by simp
  have h := hD i 1 h1
  rw [char_one_fin] at h
  unfold degree
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [brauer_one]

private lemma pRegSolutions_zero (G : Type) [Group G] [Fintype G] (p : ℕ) :
    pRegSolutions G p 0 = 1 := by
  unfold pRegSolutions
  have hfilt : Finset.univ.filter (fun t : Fin 0 → G × G =>
      (∀ m : Fin 0, Nat.Coprime (orderOf (t m).1) p) ∧ word t = 1) = Finset.univ := by
    ext t
    simp [word]
  rw [hfilt, Finset.card_univ, Fintype.card_unique]

private lemma pRegSolutions_one (G : Type) [Group G] [Fintype G] (p : ℕ) :
    pRegSolutions G p 1 = Fintype.card G * pRegClassCount G p := by
  unfold pRegSolutions pRegClassCount
  let S := Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p)
  have h1 : (Finset.univ.filter (fun t : Fin 1 → G × G =>
      (∀ m : Fin 1, Nat.Coprime (orderOf (t m).1) p) ∧ word t = 1)).card =
      (Finset.univ.filter (fun ab : G × G =>
        Nat.Coprime (orderOf ab.1) p ∧ ab.1 * ab.2 * ab.1⁻¹ * ab.2⁻¹ = 1)).card := by
    refine Finset.card_bij (fun t _ => t 0) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      refine ⟨ht.1 0, ?_⟩
      simpa [word] using ht.2
    · intro t₁ _ t₂ _ h
      funext m
      have hm : m = 0 := Subsingleton.elim m 0
      subst hm; exact h
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      refine ⟨fun _ => ab, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun _ => hab.1, ?_⟩
      simpa [word] using hab.2
  rw [h1]
  have h2 : (Finset.univ.filter (fun ab : G × G =>
      Nat.Coprime (orderOf ab.1) p ∧ ab.1 * ab.2 * ab.1⁻¹ * ab.2⁻¹ = 1)).card =
      ∑ a ∈ S, (Finset.univ.filter (fun b : G => b * a * b⁻¹ = a)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun ab _ => ⟨ab.1, ab.2⟩) ?_ ?_ ?_
    · intro ab hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma, S] at hab ⊢
      refine ⟨hab.1, ?_⟩
      have hcomm : ab.1 * ab.2 = ab.2 * ab.1 := by
        calc ab.1 * ab.2 = (ab.1 * ab.2 * ab.1⁻¹ * ab.2⁻¹) * ab.2 * ab.1 := by group
          _ = 1 * ab.2 * ab.1 := by rw [hab.2]
          _ = ab.2 * ab.1 := by group
      calc ab.2 * ab.1 * ab.2⁻¹ = ab.1 * ab.2 * ab.2⁻¹ := by rw [← hcomm]
        _ = ab.1 := by group
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      simpa using h
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, S] at hab
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hab.1, ?_⟩
      have hcomm : b * a = a * b := by
        calc b * a = (b * a * b⁻¹) * b := by group
          _ = a * b := by rw [hab.2]
      calc a * b * a⁻¹ * b⁻¹ = b * a * a⁻¹ * b⁻¹ := by rw [← hcomm]
        _ = 1 := by group
  rw [h2]
  have hstab : ∀ a : G, (Finset.univ.filter (fun b : G => b * a * b⁻¹ = a)).card *
      (Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card =
      Fintype.card G := by
    intro a
    have hstab_eq : (Finset.univ.filter (fun b : G => b * a * b⁻¹ = a)).card =
        Fintype.card (MulAction.stabilizer (ConjAct G) a) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨b, hb⟩ => ⟨ConjAct.toConjAct b, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            change ConjAct.toConjAct b • a = a
            rw [ConjAct.smul_def]
            simpa using hb⟩
          invFun := fun ⟨b, hb⟩ => ⟨ConjAct.ofConjAct b, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            change ConjAct.toConjAct (ConjAct.ofConjAct b) • a = a at hb
            rw [ConjAct.smul_def] at hb
            simpa using hb⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hcls_eq : (Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card =
        Fintype.card (ConjClasses.mk a).carrier := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact ConjClasses.mem_carrier_iff_mk_eq.mpr hx⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ConjClasses.mem_carrier_iff_mk_eq.mp hx⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hstab_eq, hcls_eq]
    have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) a
    have horb : Fintype.card (MulAction.orbit (ConjAct G) a) =
        Fintype.card (ConjClasses.mk a).carrier := by
      refine Fintype.card_congr
        { toFun := fun ⟨x, hx⟩ => ⟨x, by
            rcases hx with ⟨g, rfl⟩
            rw [ConjClasses.mem_carrier_iff_mk_eq]
            dsimp only
            rw [ConjAct.smul_def]
            exact ConjClasses.mk_eq_mk_iff_isConj.mpr
              (isConj_iff.mpr ⟨ConjAct.ofConjAct g, rfl⟩).symm⟩
          invFun := fun ⟨x, hx⟩ => ⟨x, by
            rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj] at hx
            rcases isConj_iff.mp hx with ⟨g, hg⟩
            refine ⟨ConjAct.toConjAct g⁻¹, ?_⟩
            change ConjAct.toConjAct g⁻¹ • a = x
            rw [ConjAct.smul_def, ConjAct.ofConjAct_toConjAct, ← hg]
            group⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_conj : Fintype.card (ConjAct G) = Fintype.card G :=
      Fintype.card_congr ConjAct.ofConjAct.toEquiv
    rw [← horb, mul_comm, hmul, hcard_conj]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk)
    (t := S.image ConjClasses.mk) (fun a ha => Finset.mem_image_of_mem _ ha)]
  rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun c hc => ?_
  rcases Finset.mem_image.mp hc with ⟨a0, ha0, rfl⟩
  have hfib : S.filter (fun a => ConjClasses.mk a = ConjClasses.mk a0) =
      Finset.univ.filter (fun a => ConjClasses.mk a = ConjClasses.mk a0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, and_iff_right_iff_imp]
    intro hmk
    have hconj : IsConj a0 a := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
    rcases isConj_iff.mp hconj with ⟨g, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha0
    rwa [orderOf_conj_eq]
  rw [hfib]
  have hconst : ∀ a ∈ Finset.univ.filter (fun a => ConjClasses.mk a = ConjClasses.mk a0),
      (Finset.univ.filter (fun b : G => b * a * b⁻¹ = a)).card =
      (Finset.univ.filter (fun b : G => b * a0 * b⁻¹ = a0)).card := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have h1 := hstab a
    have h2 := hstab a0
    rw [ha] at h1
    have hpos : 0 < (Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a0)).card :=
      Finset.card_pos.mpr ⟨a0, by simp⟩
    exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hstab a0

private lemma char_orthonormal_full {G I : Type} [Group G] [Fintype G] {n : I → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)} (hρ : IsFullList ρ) (i₁ i₂ : I) :
    (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρ i₁).character g * (ρ i₂).character g⁻¹ =
      if i₁ = i₂ then 1 else 0 := by
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let avg : ((Fin (n i₂) → ℂ) →ₗ[ℂ] (Fin (n i₁) → ℂ)) →
      Representation.IntertwiningMap (ρ i₂) (ρ i₁) := fun L =>
    { toLinearMap := (Fintype.card G : ℂ)⁻¹ • ∑ g : G, ρ i₁ g ∘ₗ L ∘ₗ ρ i₂ g⁻¹
      isIntertwining' := fun h => by
        apply LinearMap.ext
        intro v
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_smul,
          map_sum]
        congr 1
        let e : G ≃ G :=
          { toFun := fun g => h * g
            invFun := fun g => h⁻¹ * g
            left_inv := fun g => by group
            right_inv := fun g => by group }
        rw [← Fintype.sum_equiv e _ _ (fun g => by
          simp only [e, Equiv.coe_fn_mk]
          have h1 : (h * g)⁻¹ * h = g⁻¹ := by group
          have h2 : ρ i₂ (h * g)⁻¹ (ρ i₂ h v) = ρ i₂ g⁻¹ v := by
            rw [← Module.End.mul_apply, ← map_mul, h1]
          rw [h2, map_mul, Module.End.mul_apply])] }
  let E : Fin (n i₁) → Fin (n i₂) → ((Fin (n i₂) → ℂ) →ₗ[ℂ] (Fin (n i₁) → ℂ)) := fun a b =>
    { toFun := fun v => v b • Pi.single a (1 : ℂ)
      map_add' := fun u v => by simp [add_smul]
      map_smul' := fun c v => by simp [smul_smul] }
  have havg_entry : ∀ (a : Fin (n i₁)) (b : Fin (n i₂)),
      (avg (E a b)).toLinearMap (Pi.single b (1 : ℂ)) a =
      (Fintype.card G : ℂ)⁻¹ *
        ∑ g : G, (ρ i₁ g (Pi.single a (1 : ℂ)) a) * (ρ i₂ g⁻¹ (Pi.single b (1 : ℂ)) b) := by
    intro a b
    simp only [avg, E, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Finset.sum_apply, map_smul, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun g _ => by ring
  have htr_eq : ∀ (m : ℕ) (τ : Representation ℂ G (Fin m → ℂ)) (g : G),
      τ.character g = ∑ a : Fin m, τ g (Pi.single a (1 : ℂ)) a := by
    intro m τ g
    unfold Representation.character
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m))]
    simp [Matrix.trace, Matrix.diag]
  have hsum_entry : (Fintype.card G : ℂ)⁻¹ * ∑ g : G, (ρ i₁).character g * (ρ i₂).character g⁻¹ =
      ∑ a : Fin (n i₁), ∑ b : Fin (n i₂), (avg (E a b)).toLinearMap (Pi.single b (1 : ℂ)) a := by
    simp_rw [havg_entry, ← Finset.mul_sum]
    congr 1
    simp_rw [htr_eq]
    calc ∑ g : G, (∑ a : Fin (n i₁), ρ i₁ g (Pi.single a 1) a) *
            (∑ b : Fin (n i₂), ρ i₂ g⁻¹ (Pi.single b 1) b)
        = ∑ g : G, ∑ a : Fin (n i₁), ∑ b : Fin (n i₂),
            ρ i₁ g (Pi.single a 1) a * ρ i₂ g⁻¹ (Pi.single b 1) b := by
          refine Finset.sum_congr rfl fun g _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ a : Fin (n i₁), ∑ b : Fin (n i₂), ∑ g : G,
            ρ i₁ g (Pi.single a 1) a * ρ i₂ g⁻¹ (Pi.single b 1) b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hsum_entry]
  by_cases h12 : i₁ = i₂
  · subst h12
    simp only [ite_true]
    have : (ρ i₁).IsIrreducible := hρ.1 i₁
    have hni : (n i₁ : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (irred_dim_pos (ρ i₁) (hρ.1 i₁)))
    have hval : ∀ a b : Fin (n i₁),
        (avg (E a b)).toLinearMap (Pi.single b (1 : ℂ)) a = if a = b then (n i₁ : ℂ)⁻¹ else 0 := by
      intro a b
      obtain ⟨c, hc⟩ :=
        (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
          (ρ := ρ i₁)).2 (avg (E a b))
      have hTeq : (avg (E a b)).toLinearMap = c • LinearMap.id := by
        have h := congr_arg Representation.IntertwiningMap.toLinearMap hc
        apply LinearMap.ext; intro v
        simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm v
      have htr1 : LinearMap.trace ℂ (Fin (n i₁) → ℂ) (avg (E a b)).toLinearMap = c * (n i₁ : ℂ) := by
        rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul, Module.finrank_fin_fun]
      have htr2 : LinearMap.trace ℂ (Fin (n i₁) → ℂ) (avg (E a b)).toLinearMap =
          if a = b then 1 else 0 := by
        simp only [avg, map_smul, map_sum, smul_eq_mul]
        have hconj : ∀ g : G, LinearMap.trace ℂ (Fin (n i₁) → ℂ) (ρ i₁ g ∘ₗ E a b ∘ₗ ρ i₁ g⁻¹) =
            LinearMap.trace ℂ (Fin (n i₁) → ℂ) (E a b) := by
          intro g
          change LinearMap.trace ℂ (Fin (n i₁) → ℂ) (ρ i₁ g * (E a b * ρ i₁ g⁻¹)) = _
          rw [LinearMap.trace_mul_comm]
          have hcomp : (E a b * ρ i₁ g⁻¹) * ρ i₁ g = E a b := by
            apply LinearMap.ext; intro v
            simp only [Module.End.mul_apply]
            have : ρ i₁ g⁻¹ (ρ i₁ g v) = v := by
              rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
            rw [this]
          exact congr_arg (LinearMap.trace ℂ (Fin (n i₁) → ℂ)) hcomp
        rw [Finset.sum_congr rfl (fun g _ => hconj g), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hGne, one_mul]
        rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (n i₁)))]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basisFun_apply,
          Pi.basisFun_repr, E, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        by_cases hab : a = b
        · subst hab
          simp only [ite_true]
          rw [Finset.sum_eq_single a]
          · simp
          · intro x _ hxa; simp [Ne.symm hxa]
          · intro h; exact absurd (Finset.mem_univ a) h
        · simp only [hab, ite_false]
          refine Finset.sum_eq_zero fun x _ => ?_
          by_cases hxa : x = a
          · subst hxa; simp [Ne.symm hab]
          · simp [hxa]
      have hc_eq : c = if a = b then (n i₁ : ℂ)⁻¹ else 0 := by
        rw [htr2] at htr1
        by_cases hab : a = b
        · simp only [hab, ite_true] at htr1 ⊢
          exact eq_inv_of_mul_eq_one_left htr1.symm
        · simp only [hab, ite_false] at htr1 ⊢
          exact (mul_eq_zero.mp htr1.symm).resolve_right hni
      rw [hTeq, hc_eq]
      by_cases hab : a = b
      · subst hab; simp [Pi.single_eq_same]
      · simp [hab]
    simp_rw [hval]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hni
  · simp only [h12, ite_false]
    have hzero : ∀ (T : Representation.IntertwiningMap (ρ i₂) (ρ i₁)), T.toLinearMap = 0 := by
      intro T
      by_contra hTne
      have hT_mod : (Representation.asModuleEquiv (ρ i₁)).symm.toLinearMap ∘ₗ
          T.toLinearMap ∘ₗ (Representation.asModuleEquiv (ρ i₂)).toLinearMap ≠ 0 := by
        intro h0
        apply hTne
        apply LinearMap.ext; intro v
        have hv := LinearMap.congr_fun h0 ((Representation.asModuleEquiv (ρ i₂)).symm v)
        have hv' := congr_arg (Representation.asModuleEquiv (ρ i₁)) hv
        simpa using hv'
      let ψ : (ρ i₂).asModule →ₗ[ℂ[G]] (ρ i₁).asModule :=
        { toFun := fun w => (Representation.asModuleEquiv (ρ i₁)).symm
            (T.toLinearMap (Representation.asModuleEquiv (ρ i₂) w))
          map_add' := fun u w => by simp
          map_smul' := fun r w => by
            apply (Representation.asModuleEquiv (ρ i₁)).injective
            change (Representation.asModuleEquiv (ρ i₁)) ((Representation.asModuleEquiv (ρ i₁)).symm
              (T.toLinearMap (Representation.asModuleEquiv (ρ i₂) (r • w)))) =
              (Representation.asModuleEquiv (ρ i₁)) (r • (Representation.asModuleEquiv (ρ i₁)).symm
                (T.toLinearMap (Representation.asModuleEquiv (ρ i₂) w)))
            rw [LinearEquiv.apply_symm_apply, Representation.asModuleEquiv_map_smul,
              Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply]
            induction r using MonoidAlgebra.induction_on with
            | of g =>
              simp only [MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
              exact LinearMap.congr_fun (T.isIntertwining' g) _
            | add r₁ r₂ hr₁ hr₂ => simp [map_add, hr₁, hr₂]
            | smul c r hr => simp [map_smul, hr] }
      have hψne : ψ ≠ 0 := fun h => hT_mod (by
        apply LinearMap.ext; intro w
        exact LinearMap.congr_fun h w)
      have : IsSimpleModule ℂ[G] (ρ i₁).asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule (ρ i₁)).mp (hρ.1 i₁)
      have : IsSimpleModule ℂ[G] (ρ i₂).asModule :=
        (Representation.irreducible_iff_isSimpleModule_asModule (ρ i₂)).mp (hρ.1 i₂)
      have hbij : Function.Bijective ψ := (LinearMap.bijective_or_eq_zero ψ).resolve_right hψne
      have hTbij : Function.Bijective T.toLinearMap := by
        have hfun : (T.toLinearMap : (Fin (n i₂) → ℂ) → (Fin (n i₁) → ℂ)) =
            (Representation.asModuleEquiv (ρ i₁)) ∘ ψ ∘ (Representation.asModuleEquiv (ρ i₂)).symm := by
          funext v; simp [ψ]
        rw [hfun]
        exact (Representation.asModuleEquiv (ρ i₁)).bijective.comp
          (hbij.comp (Representation.asModuleEquiv (ρ i₂)).symm.bijective)
      let e_rep : (ρ i₂).Equiv (ρ i₁) :=
        { toLinearEquiv := LinearEquiv.ofBijective T.toLinearMap hTbij
          isIntertwining' := T.isIntertwining' }
      obtain ⟨j, _, huniq⟩ := hρ.2 (Fin (n i₂) → ℂ) (ρ i₂) (hρ.1 i₂)
      exact h12 ((huniq i₁ ⟨e_rep⟩).trans (huniq i₂ ⟨Representation.Equiv.refl _⟩).symm)
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    rw [hzero (avg (E a b))]
    simp

private lemma detects {G : Type} [Group G] [Fintype G] (f : G → ℂ)
    (hclass : ∀ g h : G, f (h * g * h⁻¹) = f g)
    (horth : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) [ρ.IsIrreducible], ∑ g, f g * ρ.character g⁻¹ = 0) :
    ∀ x, f x = 0 := by
  have irred : ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W) [σ.IsIrreducible],
      ∑ g : G, f g • σ g⁻¹ = 0 := by
    intro W _ _ _ σ _
    let T : Representation.IntertwiningMap σ σ :=
      { toLinearMap := ∑ g : G, f g • σ g⁻¹
        isIntertwining' := fun h => by
          ext w
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
            map_sum, map_smul]
          let e : G ≃ G :=
            { toFun := fun g => h * g * h⁻¹
              invFun := fun g => h⁻¹ * g * h
              left_inv := fun g => by group
              right_inv := fun g => by group }
          rw [← Fintype.sum_equiv e _ _ (fun g => by
            simp only [e, Equiv.coe_fn_mk, hclass g h]
            have hmul : (h * g * h⁻¹)⁻¹ * h = h * g⁻¹ := by group
            rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])] }
    obtain ⟨c, hc⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 T
    have hTeq : T.toLinearMap = c • LinearMap.id := by
      have h := congr_arg Representation.IntertwiningMap.toLinearMap hc
      ext w
      simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm w
    have htr : LinearMap.trace ℂ W T.toLinearMap = 0 := by
      simp only [T, map_sum, map_smul, smul_eq_mul]
      exact horth W σ
    rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
    have hneW : Nontrivial W := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have htop : (⊤ : Subrepresentation σ) = ⊥ := by
        apply Subrepresentation.toSubmodule_injective
        ext v; simp [Subsingleton.elim v 0]
      exact bot_ne_top htop.symm
    have hc0 : c = 0 := (mul_eq_zero.mp htr).resolve_right
      (Nat.cast_ne_zero.mpr (Nat.ne_of_gt Module.finrank_pos))
    rw [hc0, zero_smul] at hTeq
    exact hTeq
  let z : ℂ[G] := ∑ g : G, f g • MonoidAlgebra.of ℂ G g⁻¹
  let S := {M : Submodule ℂ[G] ℂ[G] | IsSimpleModule ℂ[G] M}
  have top : (⨆ i : S, i.val) = ⊤ := by
    rw [← sSup_eq_iSup']
    exact IsSemisimpleModule.sSup_simples_eq_top _ _
  have van : ∀ w : ℂ[G], z * w = 0 := by
    intro w
    have hw : w ∈ ⨆ i : S, i.val := by rw [top]; exact Submodule.mem_top
    refine Submodule.iSup_induction (fun i : S => i.val) (motive := fun v => z * v = 0)
      hw ?_ (mul_zero _) (fun a b ha hb => by rw [mul_add, ha, hb, add_zero])
    intro i v hv
    let M := i.val
    let V := ↥M
    have hs : IsSimpleModule ℂ[G] V := i.property
    let ρ := Representation.ofModule' (k := ℂ) (G := G) V
    have hir : ρ.IsIrreducible := by
      have hv : Nontrivial V := IsSimpleModule.nontrivial ℂ[G] V
      have hnt : Nontrivial (Subrepresentation ρ) := by
        refine ⟨⊥, ⊤, fun h => ?_⟩
        exact bot_ne_top (congrArg Subrepresentation.toSubmodule h)
      refine ⟨fun U => ?_⟩
      let U' : Submodule ℂ[G] V :=
        { U.toSubmodule.toAddSubmonoid with
          smul_mem' := fun r u hu => by
            change r • u ∈ U.toSubmodule
            induction r using MonoidAlgebra.induction_on with
            | of g => exact U.apply_mem_toSubmodule g hu
            | add r s hr hs => rw [add_smul]; exact U.toSubmodule.add_mem hr hs
            | smul c r hr => rw [smul_assoc]; exact U.toSubmodule.smul_mem c hr }
      have he := (isSimpleModule_iff ℂ[G] V).mp hs
      rcases eq_bot_or_eq_top U' with h | h
      · left
        apply Subrepresentation.toSubmodule_injective
        exact SetLike.coe_injective (congrArg (fun P : Submodule ℂ[G] V => (P : Set V)) h)
      · right
        apply Subrepresentation.toSubmodule_injective
        exact SetLike.coe_injective (congrArg (fun P : Submodule ℂ[G] V => (P : Set V)) h)
    have h := LinearMap.congr_fun (irred V ρ) (show V from ⟨v, hv⟩)
    have h' := congr_arg (fun u : V => (u : ℂ[G])) h
    simpa [z, Finset.sum_mul, ← smul_mul_assoc, LinearMap.sum_apply, LinearMap.smul_apply,
      V, ρ, ofModule'] using h'
  have hz : z = 0 := by simpa using van 1
  intro x
  have h := congrArg (fun w : ℂ[G] => w.coeff x⁻¹) hz
  simpa [z, MonoidAlgebra.of_apply, Finsupp.single_apply] using h

private lemma classFun_expand {G I : Type} [Group G] [Fintype G] [Fintype I] {n : I → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)} (hρ : IsFullList ρ)
    (f : G → ℂ) (hclass : ∀ g h : G, f (h * g * h⁻¹) = f g) (x : G) :
    f x = ∑ i : I, ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * (ρ i).character g⁻¹) *
      (ρ i).character x := by
  let c : I → ℂ := fun i => (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f g * (ρ i).character g⁻¹
  let f' : G → ℂ := fun y => f y - ∑ i : I, c i * (ρ i).character y
  have hf'_class : ∀ g h : G, f' (h * g * h⁻¹) = f' g := by
    intro g h
    simp only [f', hclass g h, Representation.char_conj]
  have hf'_orth : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (τ : Representation ℂ G V) [τ.IsIrreducible], ∑ g, f' g * τ.character g⁻¹ = 0 := by
    intro V _ _ _ τ hτ
    obtain ⟨j, ⟨⟨e⟩, _⟩⟩ := hρ.2 V τ hτ
    have hch : τ.character = (ρ j).character := Representation.char_iso e
    rw [hch]
    have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ g : G, (∑ i : I, c i * (ρ i).character g) * (ρ j).character g⁻¹ =
        (Fintype.card G : ℂ) * c j := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hterm : ∀ i : I, ∑ g : G, c i * ((ρ i).character g * (ρ j).character g⁻¹) =
          c i * ((Fintype.card G : ℂ) * (if i = j then 1 else 0)) := by
        intro i
        rw [← Finset.mul_sum, ← char_orthonormal_full hρ i j]
        field_simp [hGne]
      simp_rw [hterm]
      simp [mul_comm]
    simp only [f', sub_mul, Finset.sum_sub_distrib, hsum]
    simp only [c]
    field_simp [hGne]
    ring
  have h0 := detects f' hf'_class hf'_orth x
  exact sub_eq_zero.mp h0

private def Qmat {G I : Type} [Group G] [Fintype G] {n : I → ℕ}
    (ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)) (p : ℕ) : Matrix I I ℂ :=
  fun i₁ i₂ => (Fintype.card G : ℂ)⁻¹ *
    ∑ a ∈ Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p),
      (ρ i₁).character a * (ρ i₂).character a⁻¹

private lemma Qmat_mul_Qmat {G I : Type} [Group G] [Fintype G] [Fintype I] {n : I → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)} (hρ : IsFullList ρ) (p : ℕ) :
    Qmat ρ p * Qmat ρ p = Qmat ρ p := by
  ext i₁ i₂
  let S := Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p)
  let f : G → ℂ := fun x => if x ∈ S then (ρ i₁).character x else 0
  have hf_class : ∀ g h : G, f (h * g * h⁻¹) = f g := by
    intro g h
    have hmem : h * g * h⁻¹ ∈ S ↔ g ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, orderOf_conj_eq]
    simp only [f, hmem, Representation.char_conj]
  have hf_exp : ∀ x : G, f x = ∑ k : I, Qmat ρ p i₁ k * (ρ k).character x := by
    intro x
    rw [classFun_expand hρ f hf_class x]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [Qmat, f, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, S]
  have h1 : Qmat ρ p i₁ i₂ = (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S, f a * (ρ i₂).character a⁻¹ := by
    unfold Qmat
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    simp [f, ha]
  rw [h1]
  simp_rw [hf_exp, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.mul_sum]
  simp only [Matrix.mul_apply, Qmat, S]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  ring

private lemma Qmat_trace {G I : Type} [Group G] [Fintype G] [Fintype I] {n : I → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)} (hρ : IsFullList ρ) (p : ℕ) :
    ∑ i : I, Qmat ρ p i i = (pRegClassCount G p : ℂ) := by
  let S := Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p)
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcol : ∀ a : G, ∑ i : I, (ρ i).character a * (ρ i).character a⁻¹ =
      (Fintype.card G : ℂ) /
        ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card : ℂ) := by
    intro a
    let C := Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)
    let δ : G → ℂ := fun x => if x ∈ C then 1 else 0
    have hδ_class : ∀ g h : G, δ (h * g * h⁻¹) = δ g := by
      intro g h
      have hmem : h * g * h⁻¹ ∈ C ↔ g ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        have hc : ConjClasses.mk (h * g * h⁻¹) = ConjClasses.mk g :=
          ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨h, rfl⟩).symm
        rw [hc]
      simp [δ, hmem]
    have ha : δ a = 1 := by simp [δ, C]
    have hexp := classFun_expand hρ δ hδ_class a
    rw [ha] at hexp
    have hsum_δ : ∀ i : I, ∑ g : G, δ g * (ρ i).character g⁻¹ =
        (C.card : ℂ) * (ρ i).character a⁻¹ := by
      intro i
      simp only [δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      have hconst : ∀ g ∈ C, (ρ i).character g⁻¹ = (ρ i).character a⁻¹ := by
        intro g hg
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        have hconj : IsConj a g := ConjClasses.mk_eq_mk_iff_isConj.mp hg.symm
        rcases isConj_iff.mp hconj with ⟨h, rfl⟩
        have hinv : (h * a * h⁻¹)⁻¹ = h * a⁻¹ * h⁻¹ := by group
        rw [hinv, Representation.char_conj]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    simp_rw [hsum_δ] at hexp
    have hCpos : (C.card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨a, by simp [C]⟩)
    have hmul : (Fintype.card G : ℂ)⁻¹ * (C.card : ℂ) *
        ∑ i : I, (ρ i).character a * (ρ i).character a⁻¹ = 1 := by
      rw [Finset.mul_sum]
      calc ∑ i : I, (Fintype.card G : ℂ)⁻¹ * (C.card : ℂ) *
              ((ρ i).character a * (ρ i).character a⁻¹)
          = ∑ i : I, (Fintype.card G : ℂ)⁻¹ * ((C.card : ℂ) * (ρ i).character a⁻¹) *
              (ρ i).character a := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 := hexp.symm
    rw [eq_div_iff hCpos]
    calc (∑ i : I, (ρ i).character a * (ρ i).character a⁻¹) * (C.card : ℂ)
        = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * (C.card : ℂ) *
            ∑ i : I, (ρ i).character a * (ρ i).character a⁻¹) := by field_simp [hGne]
      _ = (Fintype.card G : ℂ) * 1 := by rw [hmul]
      _ = (Fintype.card G : ℂ) := mul_one _
  simp only [Qmat, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hcol]
  rw [Finset.mul_sum]
  have hsimp : ∀ a ∈ S, (Fintype.card G : ℂ)⁻¹ * ((Fintype.card G : ℂ) /
      ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card : ℂ)) =
      ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card : ℂ)⁻¹ := by
    intro a _
    field_simp [hGne]
  rw [Finset.sum_congr rfl hsimp]
  rw [← Finset.sum_fiberwise_of_maps_to (g := ConjClasses.mk)
    (t := S.image ConjClasses.mk) (fun a ha => Finset.mem_image_of_mem _ ha)]
  unfold pRegClassCount
  have hone : ∀ c ∈ S.image ConjClasses.mk,
      ∑ a ∈ S.filter (fun a => ConjClasses.mk a = c),
        ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card : ℂ)⁻¹ = 1 := by
    intro c hc
    rcases Finset.mem_image.mp hc with ⟨a0, ha0, rfl⟩
    have hfib : S.filter (fun a => ConjClasses.mk a = ConjClasses.mk a0) =
        Finset.univ.filter (fun a => ConjClasses.mk a = ConjClasses.mk a0) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, and_iff_right_iff_imp]
      intro hmk
      have hconj : IsConj a0 a := ConjClasses.mk_eq_mk_iff_isConj.mp hmk.symm
      rcases isConj_iff.mp hconj with ⟨g, rfl⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha0
      rwa [orderOf_conj_eq]
    rw [hfib]
    have hconst : ∀ a ∈ Finset.univ.filter (fun a => ConjClasses.mk a = ConjClasses.mk a0),
        ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a)).card : ℂ)⁻¹ =
        ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a0)).card : ℂ)⁻¹ := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rw [ha]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hpos : ((Finset.univ.filter (fun x : G => ConjClasses.mk x = ConjClasses.mk a0)).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨a0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
    exact mul_inv_cancel₀ hpos
  rw [Finset.sum_congr rfl hone, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma Qmat_eq_one_of_coprime {G I : Type} [Group G] [Fintype G] {n : I → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)} (hρ : IsFullList ρ) (p : ℕ)
    (hcop : Nat.Coprime (Fintype.card G) p) (i₁ i₂ : I) :
    Qmat ρ p i₁ i₂ = if i₁ = i₂ then 1 else 0 := by
  unfold Qmat
  have hfilt : Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p) = Finset.univ := by
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_true_intro (Nat.Coprime.coprime_dvd_left orderOf_dvd_card hcop)
  rw [hfilt]
  exact char_orthonormal_full hρ i₁ i₂

private lemma handle_formula {G I : Type} [Group G] [Fintype G] [Fintype I] {n : I → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)} (hρ : IsFullList ρ) (p g : ℕ) :
    (pRegSolutions G p g : ℂ) / (Fintype.card G : ℂ) =
      (Fintype.card G : ℂ) ^ (-(2 - 2 * (g : ℤ))) *
        ∑ i : I, (n i : ℂ) ^ (2 - 2 * (g : ℤ)) * (Qmat ρ p i i) ^ g := by
  let S := Finset.univ.filter (fun a : G => Nat.Coprime (orderOf a) p)
  let H : ℂ[G] := ∑ a ∈ S, ∑ b : G, MonoidAlgebra.of ℂ G (a * b * a⁻¹ * b⁻¹)
  have hH_pow_coeff : ∀ k : ℕ, ∀ x : G, (H ^ k).coeff x =
      ((Finset.univ.filter (fun t : Fin k → G × G =>
        (∀ m : Fin k, Nat.Coprime (orderOf (t m).1) p) ∧ word t = x)).card : ℂ) := by
    intro k
    induction k with
    | zero =>
      intro x
      simp only [pow_zero, MonoidAlgebra.one_def, word, List.ofFn_zero, List.prod_nil]
      by_cases hx : (1 : G) = x
      · subst hx
        have : Finset.univ.filter (fun t : Fin 0 → G × G =>
            (∀ m : Fin 0, Nat.Coprime (orderOf (t m).1) p) ∧ (1 : G) = 1) = Finset.univ := by
          ext t; simp
        rw [this, Finset.card_univ, Fintype.card_unique]
        simp
      · have : Finset.univ.filter (fun t : Fin 0 → G × G =>
            (∀ m : Fin 0, Nat.Coprime (orderOf (t m).1) p) ∧ (1 : G) = x) = ∅ := by
          ext t; simp [hx]
        rw [this, Finset.card_empty]
        simp [hx]
    | succ k ih =>
      intro x
      rw [pow_succ]
      have hmul : (H ^ k * H).coeff x =
          ∑ a ∈ S, ∑ b : G, (H ^ k).coeff (x * (a * b * a⁻¹ * b⁻¹)⁻¹) := by
        simp only [H, Finset.mul_sum]
        rw [coeff_finset_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [coeff_finset_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        exact coeff_mul_of (H ^ k) (a * b * a⁻¹ * b⁻¹) x
      rw [hmul]
      simp_rw [ih]
      norm_cast
      have hbij : (∑ a ∈ S, ∑ b : G, (Finset.univ.filter (fun t : Fin k → G × G =>
          (∀ m : Fin k, Nat.Coprime (orderOf (t m).1) p) ∧
            word t = x * (a * b * a⁻¹ * b⁻¹)⁻¹)).card) =
          (Finset.univ.filter (fun t : Fin (k + 1) → G × G =>
            (∀ m : Fin (k + 1), Nat.Coprime (orderOf (t m).1) p) ∧ word t = x)).card := by
        rw [← Finset.sum_product']
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => Fin.snoc p.2 p.1) ?_ ?_ ?_
        · intro ⟨⟨a, b⟩, t⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true,
            Finset.mem_filter, true_and, S] at hp ⊢
          refine ⟨fun m => ?_, ?_⟩
          · refine Fin.lastCases ?_ ?_ m
            · simpa using hp.1
            · intro i; simpa using hp.2.1 i
          · unfold word
            rw [List.ofFn_succ', List.prod_concat]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            change word t * (a * b * a⁻¹ * b⁻¹) = x
            rw [hp.2.2]; group
        · intro ⟨ab₁, t₁⟩ _ ⟨ab₂, t₂⟩ _ h
          have hlast := congr_fun h (Fin.last k)
          simp only [Fin.snoc_last] at hlast
          have hinit : t₁ = t₂ := by
            funext i
            have hi := congr_fun h i.castSucc
            simpa using hi
          subst hlast hinit; rfl
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨⟨t (Fin.last k), Fin.init t⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_product, Finset.mem_univ, and_true,
              Finset.mem_filter, true_and, S]
            refine ⟨ht.1 (Fin.last k), fun i => ht.1 i.castSucc, ?_⟩
            have hw := ht.2
            unfold word at hw
            rw [List.ofFn_succ', List.prod_concat] at hw
            change word (Fin.init t) * ((t (Fin.last k)).1 * (t (Fin.last k)).2 *
              (t (Fin.last k)).1⁻¹ * (t (Fin.last k)).2⁻¹) = x at hw
            rw [← hw]; group
          · exact Fin.snoc_init_self t
      exact hbij
  have hH_central : ∀ h : G, MonoidAlgebra.of ℂ G h * H = H * MonoidAlgebra.of ℂ G h := by
    intro h
    simp only [H, Finset.mul_sum, Finset.sum_mul, ← map_mul]
    let eG : G ≃ G :=
      { toFun := fun y => h * y * h⁻¹
        invFun := fun y => h⁻¹ * y * h
        left_inv := fun y => by group
        right_inv := fun y => by group }
    have hS : ∀ a : G, h * a * h⁻¹ ∈ S ↔ a ∈ S := by
      intro a; simp [S, orderOf_conj_eq]
    calc ∑ a ∈ S, ∑ b : G, MonoidAlgebra.of ℂ G (h * (a * b * a⁻¹ * b⁻¹))
        = ∑ a ∈ S, ∑ b : G, MonoidAlgebra.of ℂ G ((h * a * h⁻¹) * (h * b * h⁻¹) *
            (h * a * h⁻¹)⁻¹ * (h * b * h⁻¹)⁻¹ * h) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          congr 1; group
      _ = ∑ a ∈ S, ∑ b : G, MonoidAlgebra.of ℂ G ((h * a * h⁻¹) * b *
            (h * a * h⁻¹)⁻¹ * b⁻¹ * h) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          exact Fintype.sum_equiv eG _ _ (fun b => rfl)
      _ = ∑ a ∈ S, ∑ b : G, MonoidAlgebra.of ℂ G (a * b * a⁻¹ * b⁻¹ * h) := by
          refine Finset.sum_bij (fun a _ => h * a * h⁻¹) (fun a ha => (hS a).mpr ha)
            (fun a₁ _ a₂ _ heq => eG.injective heq)
            (fun a ha => ⟨h⁻¹ * a * h, by
              have : h * (h⁻¹ * a * h) * h⁻¹ = a := by group
              exact (hS _).mp (by rwa [this]), by group⟩)
            (fun _ _ => rfl)
  have hHg_central : ∀ h : G, MonoidAlgebra.of ℂ G h * H ^ g = H ^ g * MonoidAlgebra.of ℂ G h := by
    intro h
    exact (Commute.pow_right (hH_central h) g)
  have hHg_class : ∀ y h : G, (H ^ g).coeff (h * y * h⁻¹) = (H ^ g).coeff y := by
    intro y h
    have hc := congr_arg (fun w : ℂ[G] => w.coeff (h * y)) (hHg_central h)
    rw [coeff_of_mul, coeff_mul_of] at hc
    have h1 : h⁻¹ * (h * y) = y := by group
    rw [h1] at hc
    exact hc.symm
  have hAction : ∀ i : I,
      Representation.asAlgebraHom (ρ i) H =
        (((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i) • LinearMap.id := by
    intro i
    have : (ρ i).IsIrreducible := hρ.1 i
    have hni : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (irred_dim_pos (ρ i) (hρ.1 i)))
    let T : Representation.IntertwiningMap (ρ i) (ρ i) :=
      { toLinearMap := Representation.asAlgebraHom (ρ i) H
        isIntertwining' := fun h => by
          have hc := congr_arg (Representation.asAlgebraHom (ρ i)) (hH_central h)
          rw [map_mul, map_mul, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single,
            one_smul] at hc
          exact hc.symm }
    obtain ⟨lam, hlam⟩ :=
      (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ i)).2 T
    have hTeq : Representation.asAlgebraHom (ρ i) H = lam • LinearMap.id := by
      have h := congr_arg Representation.IntertwiningMap.toLinearMap hlam
      apply LinearMap.ext; intro v
      simpa [T, Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm v
    have htr1 : LinearMap.trace ℂ (Fin (n i) → ℂ) (Representation.asAlgebraHom (ρ i) H) =
        lam * (n i : ℂ) := by
      rw [hTeq, map_smul, LinearMap.trace_id, smul_eq_mul, Module.finrank_fin_fun]
    have hSa : ∀ a : G, ∑ b : G, ρ i (b * a⁻¹ * b⁻¹) =
        ((Fintype.card G : ℂ) / (n i : ℂ) * (ρ i).character a⁻¹) • LinearMap.id := by
      intro a
      let Sa : Representation.IntertwiningMap (ρ i) (ρ i) :=
        { toLinearMap := ∑ b : G, ρ i (b * a⁻¹ * b⁻¹)
          isIntertwining' := fun h => by
            apply LinearMap.ext; intro v
            simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
            let e : G ≃ G :=
              { toFun := fun b => h * b
                invFun := fun b => h⁻¹ * b
                left_inv := fun b => by group
                right_inv := fun b => by group }
            rw [← Fintype.sum_equiv e _ _ (fun b => by
              simp only [e, Equiv.coe_fn_mk]
              have hmul : (h * b) * a⁻¹ * (h * b)⁻¹ * h = h * (b * a⁻¹ * b⁻¹) := by group
              rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply])] }
      obtain ⟨mu, hmu⟩ :=
        (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := ρ i)).2 Sa
      have hSeq : ∑ b : G, ρ i (b * a⁻¹ * b⁻¹) = mu • LinearMap.id := by
        have h := congr_arg Representation.IntertwiningMap.toLinearMap hmu
        apply LinearMap.ext; intro v
        simpa [Sa, Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun h.symm v
      have htrS : LinearMap.trace ℂ (Fin (n i) → ℂ) (∑ b : G, ρ i (b * a⁻¹ * b⁻¹)) =
          mu * (n i : ℂ) := by
        rw [hSeq, map_smul, LinearMap.trace_id, smul_eq_mul, Module.finrank_fin_fun]
      have htrS2 : LinearMap.trace ℂ (Fin (n i) → ℂ) (∑ b : G, ρ i (b * a⁻¹ * b⁻¹)) =
          (Fintype.card G : ℂ) * (ρ i).character a⁻¹ := by
        rw [map_sum]
        have hconst : ∀ b : G, LinearMap.trace ℂ (Fin (n i) → ℂ) (ρ i (b * a⁻¹ * b⁻¹)) =
            (ρ i).character a⁻¹ := fun b => Representation.char_conj (ρ i) a⁻¹ b
        rw [Finset.sum_congr rfl (fun b _ => hconst b), Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul]
      have hmu_eq : mu = (Fintype.card G : ℂ) / (n i : ℂ) * (ρ i).character a⁻¹ := by
        rw [htrS2] at htrS
        calc mu = mu * (n i : ℂ) / (n i : ℂ) := (mul_div_cancel_right₀ mu hni).symm
          _ = (Fintype.card G : ℂ) * (ρ i).character a⁻¹ / (n i : ℂ) := by rw [← htrS]
          _ = (Fintype.card G : ℂ) / (n i : ℂ) * (ρ i).character a⁻¹ := by ring
      rw [hSeq, hmu_eq]
    have htr2 : LinearMap.trace ℂ (Fin (n i) → ℂ) (Representation.asAlgebraHom (ρ i) H) =
        (Fintype.card G : ℂ) ^ 2 / (n i : ℂ) * Qmat ρ p i i := by
      simp only [H, map_sum, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul]
      have hinner : ∀ a ∈ S, ∑ b : G, LinearMap.trace ℂ (Fin (n i) → ℂ) (ρ i (a * b * a⁻¹ * b⁻¹)) =
          (Fintype.card G : ℂ) / (n i : ℂ) * ((ρ i).character a * (ρ i).character a⁻¹) := by
        intro a _
        have hfact : ∑ b : G, ρ i (a * b * a⁻¹ * b⁻¹) =
            ρ i a * ∑ b : G, ρ i (b * a⁻¹ * b⁻¹) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← map_mul]; congr 1; group
        rw [← map_sum, hfact, hSa a]
        have hsmul : ρ i a * (((Fintype.card G : ℂ) / (n i : ℂ) * (ρ i).character a⁻¹) •
            (LinearMap.id : Module.End ℂ (Fin (n i) → ℂ))) =
            ((Fintype.card G : ℂ) / (n i : ℂ) * (ρ i).character a⁻¹) • ρ i a := by
          apply LinearMap.ext; intro v; simp
        rw [hsmul, map_smul, smul_eq_mul]
        change (Fintype.card G : ℂ) / (n i : ℂ) * (ρ i).character a⁻¹ * (ρ i).character a = _
        ring
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
      unfold Qmat
      have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hGne, hni]
      rfl
    have hlam_eq : lam = ((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i := by
      rw [htr2] at htr1
      calc lam = lam * (n i : ℂ) / (n i : ℂ) := (mul_div_cancel_right₀ lam hni).symm
        _ = (Fintype.card G : ℂ) ^ 2 / (n i : ℂ) * Qmat ρ p i i / (n i : ℂ) := by rw [← htr1]
        _ = ((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i := by
          rw [div_pow]; field_simp [hni]
    rw [hTeq, hlam_eq]
  let f' : G → ℂ := fun y => (H ^ g).coeff y⁻¹
  have hf'_class : ∀ y h : G, f' (h * y * h⁻¹) = f' y := by
    intro y h
    simp only [f']
    have hinv : (h * y * h⁻¹)⁻¹ = h * y⁻¹ * h⁻¹ := by group
    rw [hinv, hHg_class]
  have h1 := classFun_expand hρ f' hf'_class 1
  have hf'1 : f' 1 = (pRegSolutions G p g : ℂ) := by
    simpa [f', pRegSolutions] using hH_pow_coeff g 1
  rw [hf'1] at h1
  have hterm : ∀ i : I, ∑ y : G, f' y * (ρ i).character y⁻¹ =
      (n i : ℂ) * (((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i) ^ g := by
    intro i
    let eInv : G ≃ G := Equiv.inv G
    have hsw : ∑ y : G, (H ^ g).coeff y⁻¹ * (ρ i).character y⁻¹ =
        ∑ y : G, (H ^ g).coeff y * (ρ i).character y :=
      Fintype.sum_equiv eInv _ _ (fun _ => rfl)
    simp only [f']
    rw [hsw]
    have hsum_alg : Representation.asAlgebraHom (ρ i) (H ^ g) =
        ∑ y : G, (H ^ g).coeff y • ρ i y := by
      have hdecomp : H ^ g = ∑ y : G, (H ^ g).coeff y • MonoidAlgebra.of ℂ G y := by
        ext z
        simp [MonoidAlgebra.of_apply]
      conv_lhs => rw [hdecomp]
      simp [map_sum, Representation.asAlgebraHom_single]
    have htr_alg : LinearMap.trace ℂ (Fin (n i) → ℂ) (Representation.asAlgebraHom (ρ i) (H ^ g)) =
        ∑ y : G, (H ^ g).coeff y * (ρ i).character y := by
      rw [hsum_alg, map_sum]
      simp [map_smul, smul_eq_mul, Representation.character]
    rw [← htr_alg, map_pow, hAction i]
    have hpow : ((((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i) •
        (LinearMap.id : Module.End ℂ (Fin (n i) → ℂ))) ^ g =
        ((((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i) ^ g) • LinearMap.id := by
      change ((((Fintype.card G : ℂ) / (n i : ℂ)) ^ 2 * Qmat ρ p i i) •
        (1 : Module.End ℂ (Fin (n i) → ℂ))) ^ g = _
      rw [smul_pow, one_pow]
      rfl
    rw [hpow, map_smul, LinearMap.trace_id, smul_eq_mul, Module.finrank_fin_fun]
    ring
  simp_rw [hterm] at h1
  have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [h1, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hni : (n i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (irred_dim_pos (ρ i) (hρ.1 i)))
  have hch1 : (ρ i).character 1 = (n i : ℂ) := by simp [Representation.character]
  rw [hch1]
  have hzG : (Fintype.card G : ℂ) ^ (-(2 - 2 * (g : ℤ))) =
      ((Fintype.card G : ℂ) ^ 2)⁻¹ * ((Fintype.card G : ℂ) ^ 2) ^ g := by
    have hexp : -(2 - 2 * (g : ℤ)) = (2 * (g : ℤ)) + (-2 : ℤ) := by ring
    rw [hexp, zpow_add₀ hGne, zpow_mul, zpow_neg, zpow_two, zpow_natCast, ← sq]
    ring
  have hzn : (n i : ℂ) ^ (2 - 2 * (g : ℤ)) = (n i : ℂ) ^ 2 * (((n i : ℂ) ^ 2) ^ g)⁻¹ := by
    have hexp : 2 - 2 * (g : ℤ) = (2 : ℤ) + -(2 * (g : ℤ)) := by ring
    rw [hexp, zpow_add₀ hni, zpow_neg, zpow_mul, zpow_two, zpow_natCast, ← sq]
  rw [hzG, hzn, mul_pow, div_pow, div_pow]
  field_simp [hGne, hni]

private lemma brauer_conj {k G : Type} [Field k] [Group G] {m : ℕ}
    (L : k →*₀ ℂ) (σ : Representation k G (Fin m → k)) (z h : G) :
    brauer L σ (h * z * h⁻¹) = brauer L σ z := by
  unfold brauer
  congr 2
  let e : (Fin m → k) ≃ₗ[k] (Fin m → k) :=
    LinearEquiv.ofLinearMap (σ h) (σ h⁻¹)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
      (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)
  have hconj : σ (h * z * h⁻¹) = e.conj (σ z) := by
    ext v
    simp [e, LinearEquiv.conj_apply, map_mul]
  rw [hconj, LinearEquiv.charpoly_conj]

private lemma root_charpoly_pow_eq_one {k G : Type} [Field k] [Group G] [Fintype G] {m : ℕ}
    (σ : Representation k G (Fin m → k)) (z : G) (r : k)
    (hr : r ∈ (σ z).charpoly.roots) :
    r ^ orderOf z = 1 ∧ r ^ Fintype.card G = 1 := by
  have hroot : (σ z).charpoly.IsRoot r := Polynomial.isRoot_of_mem_roots hr
  have heig : Module.End.HasEigenvalue (σ z) r :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (σ z) r).mpr hroot
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hpow : ∀ t : ℕ, ((σ z) ^ t) v = r ^ t • v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul, smul_smul,
        mul_comm, pow_succ']
  have h1 : r ^ orderOf z = 1 := by
    have hord : (σ z) ^ orderOf z = 1 := by
      rw [← map_pow, pow_orderOf_eq_one, map_one]
    have hv1 : r ^ orderOf z • v = (1 : k) • v := by
      rw [← hpow (orderOf z), hord]; simp
    exact smul_left_injective k hv.2 hv1
  have h2 : r ^ Fintype.card G = 1 := by
    have hord : (σ z) ^ Fintype.card G = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have hv1 : r ^ Fintype.card G • v = (1 : k) • v := by
      rw [← hpow (Fintype.card G), hord]; simp
    exact smul_left_injective k hv.2 hv1
  exact ⟨h1, h2⟩

private lemma charpoly_roots_inv {k : Type} [Field k] [IsAlgClosed k] {m : ℕ}
    (f g : Module.End k (Fin m → k)) (hfg : f * g = 1) (hgf : g * f = 1) :
    g.charpoly.roots = f.charpoly.roots.map (·⁻¹) := by
  let b := Pi.basisFun k (Fin m)
  let A : Matrix (Fin m) (Fin m) k := LinearMap.toMatrix b b f
  let B : Matrix (Fin m) (Fin m) k := LinearMap.toMatrix b b g
  have hAB : A * B = 1 := by
    rw [← LinearMap.toMatrix_mul, hfg, LinearMap.toMatrix_one]
  have hBA : B * A = 1 := by
    rw [← LinearMap.toMatrix_mul, hgf, LinearMap.toMatrix_one]
  have hfcp : f.charpoly = A.charpoly := (LinearMap.charpoly_toMatrix (f := f) b).symm
  have hgcp : g.charpoly = B.charpoly := (LinearMap.charpoly_toMatrix (f := g) b).symm
  rw [hfcp, hgcp]
  have hAdet : A.det ≠ 0 := by
    intro h0
    have := congr_arg Matrix.det hAB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hBdet : B.det = A.det⁻¹ := by
    have := congr_arg Matrix.det hAB
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact eq_inv_of_mul_eq_one_right this
  have hAsplits : A.charpoly.Splits := IsAlgClosed.splits A.charpoly
  have hAprod : A.charpoly = (A.charpoly.roots.map (fun r => Polynomial.X - Polynomial.C r)).prod := by
    have h := hAsplits.eq_prod_roots
    rw [A.charpoly_monic.leadingCoeff, map_one, one_mul] at h
    exact h
  have hAcard : A.charpoly.roots.card = m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hAsplits, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  have hBeval : ∀ c : k, B.charpoly.eval c = (c • (1 : Matrix (Fin m) (Fin m) k) - B).det := by
    intro c
    unfold Matrix.charpoly Matrix.charmatrix
    change (Polynomial.evalRingHom c) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  have hAeval : ∀ c : k, A.charpoly.eval c = (c • (1 : Matrix (Fin m) (Fin m) k) - A).det := by
    intro c
    unfold Matrix.charpoly Matrix.charmatrix
    change (Polynomial.evalRingHom c) _ = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.scalar_apply]
    · simp [Matrix.scalar_apply, hij]
  have hAeval0 : A.charpoly.eval 0 = (-1 : k) ^ m * A.det := by
    rw [hAeval 0, zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin]
  have hAroots_prod : A.charpoly.roots.prod = A.det := by
    have hev : A.charpoly.eval 0 = (-1 : k) ^ m * A.charpoly.roots.prod := by
      conv_lhs => rw [hAprod]
      rw [Polynomial.eval_multiset_prod, Multiset.map_map]
      simp only [Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        zero_sub]
      have hneg : ∀ s : Multiset k, (s.map (fun r => -r)).prod = (-1 : k) ^ s.card * s.prod := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]
          ring
      rw [hneg, hAcard]
    rw [hAeval0] at hev
    exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : k) ≠ 0)) hev.symm
  have hAroots_ne0 : ∀ r ∈ A.charpoly.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have := Multiset.prod_eq_zero hr
    rw [hAroots_prod] at this
    exact hAdet this
  let Q : Polynomial k := (A.charpoly.roots.map (fun r => Polynomial.X - Polynomial.C r⁻¹)).prod
  have hQroots : Q.roots = A.charpoly.roots.map (·⁻¹) := by
    have hne : (0 : Polynomial k) ∉ A.charpoly.roots.map (fun r => Polynomial.X - Polynomial.C r⁻¹) := by
      intro h0
      rcases Multiset.mem_map.mp h0 with ⟨r, _, hr⟩
      exact Polynomial.X_sub_C_ne_zero r⁻¹ hr
    rw [Polynomial.roots_multiset_prod _ hne, Multiset.bind_map]
    simp [Polynomial.roots_X_sub_C]
  have hagree : ∀ c : k, c ≠ 0 → B.charpoly.eval c = Q.eval c := by
    intro c hc
    rw [hBeval c]
    have hmat : c • (1 : Matrix (Fin m) (Fin m) k) - B =
        B * ((-c) • (c⁻¹ • (1 : Matrix (Fin m) (Fin m) k) - A)) := by
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hBA, smul_sub,
        smul_smul, neg_mul, mul_inv_cancel₀ hc, neg_smul, one_smul, neg_smul]
      abel
    rw [hmat, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hBdet, ← hAeval c⁻¹]
    rw [hAprod, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp only [Q, Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hprod_eq : (A.charpoly.roots.map (fun r => c - r⁻¹)).prod =
        (A.charpoly.roots.prod)⁻¹ * (-c) ^ m * (A.charpoly.roots.map (fun r => c⁻¹ - r)).prod := by
      have hgen : ∀ s : Multiset k, (∀ r ∈ s, r ≠ 0) →
          (s.map (fun r => c - r⁻¹)).prod =
          (s.prod)⁻¹ * (-c) ^ s.card * (s.map (fun r => c⁻¹ - r)).prod := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
          have hs' : ∀ r ∈ s, r ≠ 0 := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
          simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih hs', pow_succ,
            mul_inv]
          have hfac : c - a⁻¹ = a⁻¹ * (-c) * (c⁻¹ - a) := by
            field_simp [hc, ha]; ring
          rw [hfac]; ring
      rw [hgen A.charpoly.roots hAroots_ne0, hAcard]
    rw [hprod_eq, hAroots_prod]
    ring
  have hpoly_eq : B.charpoly = Q := by
    by_contra hne
    have hsub : B.charpoly - Q ≠ 0 := sub_ne_zero.mpr hne
    have hinf : Set.Infinite {c : k | c ≠ 0} := by
      have hset : ({c : k | c ≠ 0} : Set k) = Set.univ \ {0} := by ext c; simp
      rw [hset]
      exact (Set.infinite_univ_iff.mpr inferInstance).sdiff (Set.finite_singleton 0)
    have hsub_roots : {c : k | c ≠ 0} ⊆ ((B.charpoly - Q).roots.toFinset : Set k) := by
      intro c hc
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub,
        Polynomial.IsRoot, Polynomial.eval_sub, hagree c hc, sub_self]
    exact hinf (((B.charpoly - Q).roots.toFinset.finite_toSet).subset hsub_roots)
  rw [hpoly_eq, hQroots]

private lemma brauer_inv {k G : Type} [Field k] [IsAlgClosed k] [Group G] [Fintype G] {m : ℕ}
    (L : k →*₀ ℂ) (σ : Representation k G (Fin m → k)) (z : G) :
    brauer L σ z⁻¹ = starRingEnd ℂ (brauer L σ z) := by
  unfold brauer
  have hfg : σ z * σ z⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hgf : σ z⁻¹ * σ z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  rw [charpoly_roots_inv (σ z) (σ z⁻¹) hfg hgf, Multiset.map_map, map_multiset_sum,
    Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  have hrpow : r ^ Fintype.card G = 1 := (root_charpoly_pow_eq_one σ z r hr).2
  have hLpow : (L r) ^ Fintype.card G = 1 := by
    rw [← map_pow, hrpow, map_one]
  have hLmul : L r * L r⁻¹ = 1 := by
    rw [← map_mul]
    have hr0 : r ≠ 0 := by
      intro h0
      rw [h0, zero_pow Fintype.card_ne_zero] at hrpow
      exact zero_ne_one hrpow
    rw [mul_inv_cancel₀ hr0, map_one]
  have hnorm : ‖L r‖ = 1 := by
    have h1 : ‖L r‖ ^ Fintype.card G = 1 := by
      rw [← norm_pow, hLpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).mp h1
  have hstar : L r * starRingEnd ℂ (L r) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
  have hLne : L r ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hLmul; exact zero_ne_one hLmul
  exact mul_left_cancel₀ hLne (hLmul.trans hstar.symm)

private lemma trace_eq_trace_pReg {k G : Type} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] [CharP k p] (z : G) :
    ∃ z_reg : G, Nat.Coprime (orderOf z_reg) p ∧
      ∀ (m : ℕ) (σ : Representation k G (Fin m → k)),
        LinearMap.trace k (Fin m → k) (σ z) = LinearMap.trace k (Fin m → k) (σ z_reg) := by
  let a := (orderOf z).factorization p
  let b := ordCompl[p] (orderOf z)
  have hord_pos : 0 < orderOf z := orderOf_pos z
  have hab : p ^ a * b = orderOf z := Nat.ordProj_mul_ordCompl_eq_self (orderOf z) p
  have hcop_bp : Nat.Coprime b p := (Nat.coprime_ordCompl (Fact.out : p.Prime) hord_pos.ne').symm
  have hcop_pa_b : Nat.Coprime (p ^ a) b := hcop_bp.symm.pow_left a
  let u : ℤ := Nat.gcdA (p ^ a) b
  let v : ℤ := Nat.gcdB (p ^ a) b
  have hbez : (p ^ a : ℤ) * u + (b : ℤ) * v = 1 := by
    have h := Nat.gcd_eq_gcd_ab (p ^ a) b
    rw [hcop_pa_b.gcd_eq_one] at h
    simpa [u, v] using h.symm
  let z_reg : G := z ^ ((p ^ a : ℤ) * u)
  let z_p : G := z ^ ((b : ℤ) * v)
  have hz_eq : z = z_reg * z_p := by
    simp only [z_reg, z_p, ← zpow_add, hbez, zpow_one]
  have hz_comm : Commute z_reg z_p := by
    simp only [Commute, SemiconjBy, z_reg, z_p, ← zpow_add, add_comm]
  have hz_reg_pow : z_reg ^ b = 1 := by
    simp only [z_reg, ← zpow_natCast, ← zpow_mul]
    have hmul : (p ^ a : ℤ) * u * (b : ℤ) = (orderOf z : ℤ) * u := by
      rw [← hab]; push_cast; ring
    rw [hmul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  have hz_reg_cop : Nat.Coprime (orderOf z_reg) p :=
    Nat.Coprime.coprime_dvd_left (orderOf_dvd_of_pow_eq_one hz_reg_pow) hcop_bp
  have hz_p_pow : z_p ^ (p ^ a) = 1 := by
    simp only [z_p, ← zpow_natCast, ← zpow_mul]
    have hmul : (b : ℤ) * v * ((p : ℤ) ^ a) = (orderOf z : ℤ) * v := by
      rw [← hab]; push_cast; ring
    rw [Nat.cast_pow, hmul, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
  refine ⟨z_reg, hz_reg_cop, fun m σ => ?_⟩
  by_cases hm0 : m = 0
  · subst hm0
    have : σ z = σ z_reg := Subsingleton.elim _ _
    rw [this]
  have : Nontrivial (Module.End k (Fin m → k)) := by
    have hpos : 0 < m := Nat.pos_of_ne_zero hm0
    refine ⟨0, 1, fun h01 => ?_⟩
    have h := congr_fun (LinearMap.congr_fun h01 (fun _ => (1 : k))) ⟨0, hpos⟩
    exact zero_ne_one h
  have : CharP (Module.End k (Fin m → k)) p :=
    charP_of_injective_algebraMap (algebraMap k (Module.End k (Fin m → k))).injective p
  let N : Module.End k (Fin m → k) := σ z - σ z_reg
  have hN_eq : N = σ z_reg * (σ z_p - 1) := by
    simp only [N, hz_eq, map_mul, mul_sub, mul_one]
  have hcomm_end : Commute (σ z_reg) (σ z_p - 1) := by
    have hc : Commute (σ z_reg) (σ z_p) := hz_comm.map σ
    exact hc.sub_right (Commute.one_right _)
  have hzp_nil : (σ z_p - 1) ^ (p ^ a) = 0 := by
    have hcomm1 : Commute (σ z_p) (1 : Module.End k (Fin m → k)) := Commute.one_right _
    rw [sub_pow_char_pow_of_commute (p := p) (n := a) hcomm1, one_pow, ← map_pow, hz_p_pow,
      map_one, sub_self]
  have hN_nil : N ^ (p ^ a) = 0 := by
    rw [hN_eq, hcomm_end.mul_pow, hzp_nil, mul_zero]
  have htrN : LinearMap.trace k (Fin m → k) N = 0 := by
    rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits N.charpoly)]
    have hall0 : ∀ r ∈ N.charpoly.roots, r = 0 := by
      intro r hr
      have hroot : N.charpoly.IsRoot r := Polynomial.isRoot_of_mem_roots hr
      obtain ⟨v, hv⟩ :=
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly N r).mpr hroot).exists_hasEigenvector
      have hpow : ∀ t : ℕ, (N ^ t) v = r ^ t • v := by
        intro t
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', Module.End.mul_apply, ih, map_smul, hv.apply_eq_smul, smul_smul,
            mul_comm, pow_succ']
      have h0 : r ^ (p ^ a) • v = (0 : k) • v := by
        rw [← hpow (p ^ a), hN_nil]; simp
      have hr0 : r ^ (p ^ a) = 0 := smul_left_injective k hv.2 h0
      exact eq_zero_of_pow_eq_zero hr0
    exact Multiset.sum_eq_zero hall0
  have hsub : LinearMap.trace k (Fin m → k) (σ z) - LinearMap.trace k (Fin m → k) (σ z_reg) = 0 := by
    rw [← map_sub]; exact htrN
  exact sub_eq_zero.mp hsub

private lemma trace_linearIndependent {k G J : Type} [Field k] [IsAlgClosed k] [Group G] [Fintype G]
    [Fintype J] {x : J → ℕ} {σ : ∀ j, Representation k G (Fin (x j) → k)}
    (hσ : IsFullList σ) (d : J → k)
    (hd : ∀ z : G, ∑ j : J, d j * LinearMap.trace k (Fin (x j) → k) (σ j z) = 0) :
    ∀ j : J, d j = 0 := by
  have hd_alg : ∀ r : k[G],
      ∑ j : J, d j * LinearMap.trace k (Fin (x j) → k) (Representation.asAlgebraHom (σ j) r) = 0 := by
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of g =>
      simpa [Representation.asAlgebraHom_single] using hd g
    | add r₁ r₂ h₁ h₂ =>
      simp only [map_add, mul_add, Finset.sum_add_distrib, h₁, h₂, add_zero]
    | smul c r hr =>
      simp only [map_smul, smul_eq_mul]
      have : ∑ j : J, d j * (c * LinearMap.trace k (Fin (x j) → k)
          (Representation.asAlgebraHom (σ j) r)) =
          c * ∑ j : J, d j * LinearMap.trace k (Fin (x j) → k)
          (Representation.asAlgebraHom (σ j) r) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hr, mul_zero]
  let V : J → Type := fun j => (σ j).asModule
  have hsimple : ∀ j : J, IsSimpleModule k[G] (V j) := by
    intro j
    exact (Representation.irreducible_iff_isSimpleModule_asModule (σ j)).mp (hσ.1 j)
  let M := ∀ j : J, V j
  have hsemisimple : IsSemisimpleModule k[G] M := by
    let p_sub : J → Submodule k[G] M := fun j =>
      LinearMap.range (LinearMap.single k[G] V j)
    have hp_simple : ∀ j : J, IsSemisimpleModule k[G] (p_sub j) := by
      intro j
      have : IsSimpleModule k[G] (V j) := hsimple j
      let e : V j ≃ₗ[k[G]] p_sub j :=
        LinearEquiv.ofInjective (LinearMap.single k[G] V j) (Pi.single_injective j)
      let iso := Submodule.orderIsoMapComap e
      have : Nontrivial (Submodule k[G] (p_sub j)) := iso.symm.toEquiv.nontrivial
      have hso : IsSimpleOrder (Submodule k[G] (p_sub j)) := ⟨fun U => by
        rcases eq_bot_or_eq_top (iso.symm U) with h | h
        · left
          have h' := congr_arg iso h
          simpa using h'
        · right
          have h' := congr_arg iso h
          simpa using h'⟩
      have : IsSimpleModule k[G] (p_sub j) := (isSimpleModule_iff k[G] (p_sub j)).mpr hso
      exact inferInstance
    have hp_top : (⨆ j : J, p_sub j) = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv : v = ∑ j : J, LinearMap.single k[G] V j (v j) := by
        ext j; simp
      rw [hv]
      exact Submodule.sum_mem _ fun j _ =>
        Submodule.mem_iSup_of_mem j ⟨v j, rfl⟩
    exact isSemisimpleModule_of_isSemisimpleModule_submodule' hp_simple hp_top
  have hsmul_k : ∀ (j : J) (c : k) (w : V j), (c • (1 : k[G])) • w = c • w := by
    intro j c w
    apply (Representation.asModuleEquiv (σ j)).injective
    rw [Representation.asModuleEquiv_map_smul, map_smul, map_one, map_smul]
    rfl
  have hend : ∀ φ : Module.End k[G] M, ∃ c : J → k, ∀ v : M, ∀ j : J, φ v j = c j • v j := by
    intro φ
    have hcomp : ∀ j₁ j₂ : J, ∀ w : V j₁,
        j₁ ≠ j₂ → (φ (LinearMap.single k[G] V j₁ w)) j₂ = 0 := by
      intro j₁ j₂ w hne
      let ψ : V j₁ →ₗ[k[G]] V j₂ := (LinearMap.proj j₂).comp (φ.comp (LinearMap.single k[G] V j₁))
      have : IsSimpleModule k[G] (V j₁) := hsimple j₁
      have : IsSimpleModule k[G] (V j₂) := hsimple j₂
      by_contra h0
      have hψne : ψ ≠ 0 := fun h => h0 (by
        have h1 : ψ w = 0 := LinearMap.congr_fun h w
        exact h1)
      have hbij : Function.Bijective ψ :=
        (LinearMap.bijective_or_eq_zero ψ).resolve_right hψne
      let e_mod : V j₁ ≃ₗ[k[G]] V j₂ := LinearEquiv.ofBijective ψ hbij
      have he_smul : ∀ (c : k) (u : V j₁), e_mod (c • u) = c • e_mod u := by
        intro c u
        rw [← hsmul_k j₁ c u, map_smul, hsmul_k j₂ c (e_mod u)]
      let e_lin : (Fin (x j₁) → k) ≃ₗ[k] (Fin (x j₂) → k) :=
        { toFun := fun v => (Representation.asModuleEquiv (σ j₂))
            (e_mod ((Representation.asModuleEquiv (σ j₁)).symm v))
          invFun := fun v => (Representation.asModuleEquiv (σ j₁))
            (e_mod.symm ((Representation.asModuleEquiv (σ j₂)).symm v))
          left_inv := fun v => by simp
          right_inv := fun v => by simp
          map_add' := fun a b => by simp
          map_smul' := fun c a => by simp [he_smul] }
      let e_rep : (σ j₁).Equiv (σ j₂) :=
        { toLinearEquiv := e_lin
          isIntertwining' := fun g => by
            apply LinearMap.ext
            intro v
            have h1 := e_mod.map_smul (MonoidAlgebra.of k G g)
              ((Representation.asModuleEquiv (σ j₁)).symm v)
            have h2 := congr_arg (Representation.asModuleEquiv (σ j₂)) h1
            rw [Representation.asModuleEquiv_map_smul] at h2
            have h3 : (MonoidAlgebra.of k G g) • (Representation.asModuleEquiv (σ j₁)).symm v =
                (Representation.asModuleEquiv (σ j₁)).symm (σ j₁ g v) := by
              apply (Representation.asModuleEquiv (σ j₁)).injective
              rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
                LinearEquiv.apply_symm_apply, MonoidAlgebra.of_apply,
                Representation.asAlgebraHom_single, one_smul]
            rw [h3, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul] at h2
            exact h2 }
      obtain ⟨u, _, huniq⟩ := hσ.2 (Fin (x j₁) → k) (σ j₁) (hσ.1 j₁)
      exact hne ((huniq j₁ ⟨Representation.Equiv.refl _⟩).trans (huniq j₂ ⟨e_rep⟩).symm)
    have hdiag : ∀ j : J, ∃ c : k, ∀ w : V j, (φ (LinearMap.single k[G] V j w)) j = c • w := by
      intro j
      let ψ : V j →ₗ[k[G]] V j := (LinearMap.proj j).comp (φ.comp (LinearMap.single k[G] V j))
      let T : Representation.IntertwiningMap (σ j) (σ j) :=
        { toLinearMap :=
            { toFun := fun v => (Representation.asModuleEquiv (σ j))
                (ψ ((Representation.asModuleEquiv (σ j)).symm v))
              map_add' := fun a b => by simp
              map_smul' := fun c a => by
                have hc : ∀ w : V j, ψ (c • w) = c • ψ w := fun w => by
                  rw [← hsmul_k j c w, map_smul, hsmul_k j c (ψ w)]
                simp [hc] }
          isIntertwining' := fun g => by
            apply LinearMap.ext
            intro v
            have h1 := ψ.map_smul (MonoidAlgebra.of k G g)
              ((Representation.asModuleEquiv (σ j)).symm v)
            have h2 := congr_arg (Representation.asModuleEquiv (σ j)) h1
            rw [Representation.asModuleEquiv_map_smul] at h2
            have h3 : (MonoidAlgebra.of k G g) • (Representation.asModuleEquiv (σ j)).symm v =
                (Representation.asModuleEquiv (σ j)).symm (σ j g v) := by
              apply (Representation.asModuleEquiv (σ j)).injective
              rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
                LinearEquiv.apply_symm_apply, MonoidAlgebra.of_apply,
                Representation.asAlgebraHom_single, one_smul]
            rw [h3, MonoidAlgebra.of_apply, Representation.asAlgebraHom_single, one_smul] at h2
            exact h2 }
      have : (σ j).IsIrreducible := hσ.1 j
      obtain ⟨c, hc⟩ :=
        (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ j)).2 T
      refine ⟨c, fun w => ?_⟩
      have h := LinearMap.congr_fun (congr_arg Representation.IntertwiningMap.toLinearMap hc)
        (Representation.asModuleEquiv (σ j) w)
      have h' := congr_arg (Representation.asModuleEquiv (σ j)).symm h
      change ψ w = c • w
      simpa [T, ψ, Algebra.algebraMap_eq_smul_one] using h'.symm
    choose c hc using hdiag
    refine ⟨c, fun v j => ?_⟩
    have hv : v = ∑ i : J, LinearMap.single k[G] V i (v i) := by
      ext i; simp
    conv_lhs => rw [hv]
    rw [map_sum, Finset.sum_apply]
    rw [Finset.sum_eq_single j]
    · exact hc j (v j)
    · intro i _ hij; exact hcomp i j (v i) hij
    · intro hj; exact absurd (Finset.mem_univ j) hj
  intro j₀
  have hpos : 0 < x j₀ := irred_dim_pos (σ j₀) (hσ.1 j₀)
  let zeroFin : Fin (x j₀) := ⟨0, hpos⟩
  let E00 : Module.End k (Fin (x j₀) → k) :=
    { toFun := fun w a => if a = zeroFin then w zeroFin else 0
      map_add' := fun u w => by ext a; by_cases h : a = zeroFin <;> simp [h]
      map_smul' := fun c w => by ext a; by_cases h : a = zeroFin <;> simp [h] }
  let T : Module.End (Module.End k[G] M) M :=
    { toFun := fun v j =>
        if hj : j = j₀ then
          hj ▸ (Representation.asModuleEquiv (σ j₀)).symm
            (E00 (Representation.asModuleEquiv (σ j₀) (v j₀)))
        else 0
      map_add' := fun u w => by
        ext j
        conv_rhs => rw [Pi.add_apply]
        by_cases hj : j = j₀
        · subst hj
          simp only [dite_true]
          rw [Pi.add_apply, map_add, map_add, map_add]
        · simp [hj]
      map_smul' := fun φ v => by
        obtain ⟨c, hc⟩ := hend φ
        ext j
        change (if hj : j = j₀ then _ else _) = φ _ j
        rw [hc]
        by_cases hj : j = j₀
        · subst hj
          simp only [dite_true]
          have hφv : (φ • v) j = c j • v j := hc v j
          rw [hφv]
          simp [map_smul]
        · simp [hj] }
  let s : Finset M :=
    Finset.univ.biUnion fun j : J =>
      Finset.univ.image fun a : Fin (x j) =>
        LinearMap.single k[G] V j
          ((Representation.asModuleEquiv (σ j)).symm (Pi.single a (1 : k)))
  have : IsSemisimpleModule k[G] M := hsemisimple
  obtain ⟨r, hr⟩ := jacobson_density T s
  have hact : ∀ j : J, ∀ a : Fin (x j),
      Representation.asAlgebraHom (σ j) r (Pi.single a (1 : k)) =
      if hj : j = j₀ then hj ▸ E00 (Pi.single (hj ▸ a) (1 : k)) else 0 := by
    intro j a
    let m : M := LinearMap.single k[G] V j
      ((Representation.asModuleEquiv (σ j)).symm (Pi.single a (1 : k)))
    have hm : m ∈ s := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩
    have hrm := congr_fun (hr m hm) j
    have hL : (r • m) j = (Representation.asModuleEquiv (σ j)).symm
        (Representation.asAlgebraHom (σ j) r (Pi.single a (1 : k))) := by
      change r • (m j) = _
      have hm_j : m j = (Representation.asModuleEquiv (σ j)).symm (Pi.single a (1 : k)) := by
        simp [m, Pi.single_eq_same]
      rw [hm_j]
      apply (Representation.asModuleEquiv (σ j)).injective
      rw [Representation.asModuleEquiv_map_smul, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
    rw [hL] at hrm
    have hrm' := congr_arg (Representation.asModuleEquiv (σ j)) hrm.symm
    by_cases hj : j = j₀
    · subst hj
      simpa [T, m, Pi.single_eq_same] using hrm'
    · simpa [T, m, hj] using hrm'
  have htr_j : ∀ j : J, LinearMap.trace k (Fin (x j) → k) (Representation.asAlgebraHom (σ j) r) =
      if j = j₀ then 1 else 0 := by
    intro j
    have hmat : LinearMap.trace k (Fin (x j) → k) (Representation.asAlgebraHom (σ j) r) =
        ∑ a : Fin (x j), Representation.asAlgebraHom (σ j) r (Pi.single a (1 : k)) a := by
      rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k (Fin (x j)))]
      simp [Matrix.trace, Matrix.diag]
    rw [hmat]
    by_cases hj : j = j₀
    · subst hj
      simp only [ite_true]
      have hterm : ∀ a : Fin (x j),
          Representation.asAlgebraHom (σ j) r (Pi.single a (1 : k)) a =
          if a = zeroFin then 1 else 0 := by
        intro a
        rw [hact j a]
        simp only [dite_true, E00, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases ha : a = zeroFin
        · subst ha; simp [Pi.single_eq_same]
        · simp [ha]
      simp_rw [hterm]
      simp
    · simp only [hj, ite_false]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [hact j a]
      simp [hj]
  have h0 := hd_alg r
  simp_rw [htr_j] at h0
  simpa using h0

private lemma exists_isPrimitiveRoot_of_isAlgClosed {k : Type} [Field k] [IsAlgClosed k]
    {m : ℕ} (hm : 0 < m) (hm_ne : (m : k) ≠ 0) :
    ∃ ζ : k, IsPrimitiveRoot ζ m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hsep : (Polynomial.X ^ m - Polynomial.C (1 : k)).Separable :=
    Polynomial.separable_X_pow_sub_C_unit (1 : kˣ) (isUnit_iff_ne_zero.mpr hm_ne)
  have hsplits : (Polynomial.X ^ m - Polynomial.C (1 : k)).Splits :=
    IsAlgClosed.splits _
  have hnodup : (Polynomial.X ^ m - Polynomial.C (1 : k)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hdeg : (Polynomial.X ^ m - Polynomial.C (1 : k)).natDegree = m := by
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hcard_roots : (Polynomial.X ^ m - Polynomial.C (1 : k)).roots.card = m := by
    rw [← Polynomial.Splits.natDegree_eq_card_roots hsplits, hdeg]
  let e_roots : rootsOfUnity m k ≃ (Polynomial.X ^ m - Polynomial.C (1 : k)).roots.toFinset :=
    { toFun := fun u => ⟨(u.1 : k), by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm 1)]
        simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        have hu := (mem_rootsOfUnity m u.1).mp u.2
        have h1 := congr_arg Units.val hu
        simpa using h1⟩
      invFun := fun r =>
        let hr := (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm 1)).mp
          (Multiset.mem_toFinset.mp r.2)
        have hrpow : r.1 ^ m = 1 := by
          simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr
          exact hr
        have hrne : r.1 ≠ 0 := by
          intro h0; rw [h0, zero_pow hm.ne'] at hrpow; exact zero_ne_one hrpow
        ⟨Units.mk0 r.1 hrne, (mem_rootsOfUnity m _).mpr (Units.ext (by simpa using hrpow))⟩
      left_inv := fun ⟨u, hu⟩ => by ext; rfl
      right_inv := fun ⟨r, hr⟩ => by ext; rfl }
  let _ : Fintype (rootsOfUnity m k) := Fintype.ofEquiv _ e_roots.symm
  have hcard_u : Fintype.card (rootsOfUnity m k) = m := by
    rw [Fintype.card_congr e_roots, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup,
      hcard_roots]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity m k)
  refine ⟨(g.1 : k), ?_⟩
  have hord_g : orderOf g = m := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_u]
  have hord_val : orderOf (g.1 : k) = m := by
    have h1 : orderOf g.1 = orderOf g := Subgroup.orderOf_coe (H := rootsOfUnity m k) g
    have h2 : orderOf (g.1 : k) = orderOf g.1 :=
      orderOf_injective (Units.coeHom k) Units.val_injective g.1
    rw [h2, h1, hord_g]
  exact IsPrimitiveRoot.iff_orderOf.mpr hord_val

private lemma pow_eq_one_eq_pow_primitive {k : Type} [Field k] {m : ℕ} {ζ : k}
    (hζ : IsPrimitiveRoot ζ m) (hm : 0 < m) (a : k) (ha : a ^ m = 1) :
    ∃ r < m, a = ζ ^ r := by
  let S : Finset k := (Finset.range m).image (fun r => ζ ^ r)
  have hcardS : S.card = m := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro r₁ hr₁ r₂ hr₂ heq
    exact hζ.injOn_pow hr₁ hr₂ heq
  have hsub : S ⊆ (Polynomial.X ^ m - Polynomial.C (1 : k)).roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm 1)]
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero]
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  have hle : (Polynomial.X ^ m - Polynomial.C (1 : k)).roots.toFinset.card ≤ m :=
    le_trans (Multiset.toFinset_card_le _)
      (le_trans (Polynomial.card_roots' _) (le_of_eq Polynomial.natDegree_X_pow_sub_C))
  have heq : S = (Polynomial.X ^ m - Polynomial.C (1 : k)).roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have ha_mem : a ∈ S := by
    rw [heq, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm 1)]
    simp [Polynomial.IsRoot, ha]
  rcases Finset.mem_image.mp ha_mem with ⟨r, hr, rfl⟩
  exact ⟨r, Finset.mem_range.mp hr, rfl⟩

private lemma cyclotomic_reduction_step {k J : Type} [Field k] [Fintype J]
    {p m : ℕ} [Fact p.Prime] [CharP k p] (hm : 0 < m) (hcop : Nat.Coprime m p)
    {ζ : k} (hζ : IsPrimitiveRoot ζ m) {ω : ℂ} (hω : IsPrimitiveRoot ω m) :
    ∃ π : Algebra.adjoin ℤ ({ω} : Set ℂ) →+* k,
      (∀ r : ℕ, π ((⟨ω, Algebra.subset_adjoin rfl⟩ : Algebra.adjoin ℤ ({ω} : Set ℂ)) ^ r) = ζ ^ r) ∧
      ∀ (c : J → Algebra.adjoin ℤ ({ω} : Set ℂ)), (∃ j, c j ≠ 0) →
        ∃ (q : ℂ) (c' : J → Algebra.adjoin ℤ ({ω} : Set ℂ)),
          (∀ j, (c' j : ℂ) = q * (c j : ℂ)) ∧ ∃ j, π (c' j) ≠ 0 := by
  let R := Algebra.adjoin ℤ ({ω} : Set ℂ)
  have hmin_ω : Polynomial.cyclotomic m ℤ = minpoly ℤ ω :=
    Polynomial.cyclotomic_eq_minpoly hω hm
  have hζ_cyc : Polynomial.aeval ζ (Polynomial.cyclotomic m ℤ) = 0 := by
    have : NeZero (m : k) := ⟨by
      intro h0
      have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp h0
      have h1 : p ∣ Nat.gcd m p := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop.gcd_eq_one] at h1
      exact (Fact.out : p.Prime).not_dvd_one h1⟩
    have h : Polynomial.IsRoot (Polynomial.cyclotomic m k) ζ := hζ.isRoot_cyclotomic hm
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    have hmap : Polynomial.map (algebraMap ℤ k) (Polynomial.cyclotomic m ℤ) =
        Polynomial.cyclotomic m k := Polynomial.map_cyclotomic m (algebraMap ℤ k)
    rw [hmap]
    exact h
  have hsurj : Function.Surjective (Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R)) := by
    intro x
    have hx := Algebra.adjoin_singleton_eq_range_aeval ℤ ω
    have hx' : (x : ℂ) ∈ (Polynomial.aeval (R := ℤ) ω).range := by
      rw [← hx]; exact x.2
    rcases hx' with ⟨P, hP⟩
    refine ⟨P, Subtype.ext ?_⟩
    have hcomp : ((Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) P : R) : ℂ) =
        Polynomial.aeval (R := ℤ) ω P := by
      change R.val (Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) P) = _
      rw [← Polynomial.aeval_algHom_apply]
      rfl
    exact hcomp.trans hP
  have hker_le : ∀ P : Polynomial ℤ,
      Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) P = 0 →
      Polynomial.aeval (R := ℤ) ζ P = 0 := by
    intro P hP
    have hPℂ : Polynomial.aeval (R := ℤ) ω P = 0 := by
      have h := congr_arg Subtype.val hP
      change R.val (Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) P) = 0 at h
      rw [← Polynomial.aeval_algHom_apply] at h
      simpa using h
    have hdvd : Polynomial.cyclotomic m ℤ ∣ P := by
      rw [hmin_ω]
      exact minpoly.isIntegrallyClosed_dvd (hω.isIntegral hm) hPℂ
    rcases hdvd with ⟨Q, rfl⟩
    rw [map_mul, hζ_cyc, zero_mul]
  let φ : Polynomial ℤ →+* R :=
    (Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R)).toRingHom
  let ψ : Polynomial ℤ →+* k := (Polynomial.aeval (R := ℤ) ζ).toRingHom
  have hlift : RingHom.ker φ ≤ RingHom.ker ψ := fun P hP => hker_le P hP
  let π_quot : (Polynomial ℤ ⧸ RingHom.ker φ) →+* k := Ideal.Quotient.lift (RingHom.ker φ) ψ hlift
  let e_quot : (Polynomial ℤ ⧸ RingHom.ker φ) ≃+* R := RingHom.quotientKerEquivOfSurjective hsurj
  let π : R →+* k := π_quot.comp e_quot.symm.toRingHom
  have hπ_aeval : ∀ P : Polynomial ℤ,
      π (Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) P) =
      Polynomial.aeval (R := ℤ) ζ P := by
    intro P
    have h1 : e_quot.symm (φ P) = Ideal.Quotient.mk (RingHom.ker φ) P := by
      apply e_quot.injective
      rw [e_quot.apply_symm_apply]
      rfl
    change π_quot (e_quot.symm (φ P)) = ψ P
    rw [h1]
    rfl
  have hπ_pow : ∀ r : ℕ, π ((⟨ω, Algebra.subset_adjoin rfl⟩ : R) ^ r) = ζ ^ r := by
    intro r
    have h1 : (⟨ω, Algebra.subset_adjoin rfl⟩ : R) ^ r =
        Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) (Polynomial.X ^ r) := by
      ext; simp
    rw [h1, hπ_aeval]
    simp
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  have hζ_int : IsIntegral (ZMod p) ζ := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', ?_⟩
    simp [hζ.pow_eq_one]
  let f₁ : Polynomial (ZMod p) := minpoly (ZMod p) ζ
  have haeval_zp : ∀ P : Polynomial ℤ,
      Polynomial.aeval ζ (P.map (Int.castRingHom (ZMod p))) = Polynomial.aeval (R := ℤ) ζ P := by
    intro P
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, Polynomial.aeval_def]
    congr 1
    exact Subsingleton.elim _ _
  have hcyc_zp : Polynomial.aeval ζ (Polynomial.cyclotomic m (ZMod p)) = 0 := by
    have h1 : Polynomial.cyclotomic m (ZMod p) =
        (Polynomial.cyclotomic m ℤ).map (Int.castRingHom (ZMod p)) := by
      rw [Polynomial.map_cyclotomic]
    rw [h1, haeval_zp]
    exact hζ_cyc
  have hf₁_dvd : f₁ ∣ Polynomial.cyclotomic m (ZMod p) := minpoly.dvd (ZMod p) ζ hcyc_zp
  rcases hf₁_dvd with ⟨g₁, hg₁⟩
  have hsep_Xm : (Polynomial.X ^ m - Polynomial.C (1 : ZMod p)).Separable := by
    have hm_unit : IsUnit (m : ZMod p) := by
      rw [isUnit_iff_ne_zero]
      intro h0
      have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
      have h1 : p ∣ Nat.gcd m p := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop.gcd_eq_one] at h1
      exact (Fact.out : p.Prime).not_dvd_one h1
    exact Polynomial.separable_X_pow_sub_C_unit (1 : (ZMod p)ˣ) hm_unit
  have hsep_cyc : (Polynomial.cyclotomic m (ZMod p)).Separable :=
    hsep_Xm.of_dvd (Polynomial.cyclotomic.dvd_X_pow_sub_one m (ZMod p))
  have hcop_fg : IsCoprime f₁ g₁ := by
    rw [hg₁] at hsep_cyc
    have hgcd : IsUnit (EuclideanDomain.gcd f₁ g₁) := by
      by_contra hnu
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu
        (fun h0 => by
          have hcyc0 : Polynomial.cyclotomic m (ZMod p) = 0 := by
            rw [hg₁, (EuclideanDomain.gcd_eq_zero_iff.mp h0).1, zero_mul]
          exact (Polynomial.cyclotomic.monic m (ZMod p)).ne_zero hcyc0)
      have hq1 : q ∣ f₁ := hq_dvd.trans (EuclideanDomain.gcd_dvd_left f₁ g₁)
      have hq2 : q ∣ g₁ := hq_dvd.trans (EuclideanDomain.gcd_dvd_right f₁ g₁)
      have hqsq : q * q ∣ f₁ * g₁ := mul_dvd_mul hq1 hq2
      exact hq_irr.not_isUnit (Polynomial.isUnit_of_self_mul_dvd_separable hsep_cyc hqsq)
    rcases hgcd with ⟨u, hu⟩
    refine ⟨(u⁻¹ : (Polynomial (ZMod p))ˣ) * EuclideanDomain.gcdA f₁ g₁,
      (u⁻¹ : (Polynomial (ZMod p))ˣ) * EuclideanDomain.gcdB f₁ g₁, ?_⟩
    have h := EuclideanDomain.gcd_eq_gcd_ab f₁ g₁
    rw [← hu] at h
    calc (↑u⁻¹ * EuclideanDomain.gcdA f₁ g₁) * f₁ + (↑u⁻¹ * EuclideanDomain.gcdB f₁ g₁) * g₁
        = ↑u⁻¹ * (f₁ * EuclideanDomain.gcdA f₁ g₁ + g₁ * EuclideanDomain.gcdB f₁ g₁) := by ring
      _ = ↑u⁻¹ * ↑u := by rw [← h]
      _ = 1 := Units.inv_mul u
  rcases hcop_fg with ⟨u₁, v₁, huv⟩
  have hmap_surj : Function.Surjective (Polynomial.mapRingHom (Int.castRingHom (ZMod p))) :=
    Polynomial.map_surjective _ ZMod.intCast_surjective
  obtain ⟨F₁, hF₁⟩ := hmap_surj f₁
  obtain ⟨G₁, hG₁⟩ := hmap_surj g₁
  obtain ⟨U₁, hU₁⟩ := hmap_surj u₁
  obtain ⟨V₁, hV₁⟩ := hmap_surj v₁
  have hker_int : ∀ P : Polynomial ℤ, P.map (Int.castRingHom (ZMod p)) = 0 →
      ∃ A : Polynomial ℤ, P = Polynomial.C (p : ℤ) * A := by
    intro P hP
    have hcoeff : ∀ n, (p : ℤ) ∣ P.coeff n := by
      intro n
      have h0 := congr_arg (fun Q => Q.coeff n) hP
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at h0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (P.coeff n) p).mp h0
    choose a ha using hcoeff
    refine ⟨∑ n ∈ P.support, Polynomial.monomial n (a n), ?_⟩
    ext n
    rw [Polynomial.coeff_C_mul]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hn : n ∈ P.support
    · rw [Finset.sum_eq_single n]
      · simp [ha n]
      · intro b _ hbn; simp [hbn]
      · intro h; exact absurd hn h
    · rw [Polynomial.notMem_support_iff.mp hn]
      symm
      rw [Finset.sum_eq_zero]
      · simp
      · intro b hb; simp [ne_of_mem_of_not_mem hb hn]
  have hFG_diff : (F₁ * G₁ - Polynomial.cyclotomic m ℤ).map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_cyclotomic]
    change (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) F₁) *
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) G₁) - Polynomial.cyclotomic m (ZMod p) = 0
    rw [hF₁, hG₁, ← hg₁, sub_self]
  obtain ⟨A, hA⟩ := hker_int _ hFG_diff
  have hUV_diff : (U₁ * F₁ + V₁ * G₁ - 1).map (Int.castRingHom (ZMod p)) = 0 := by
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one]
    change (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) U₁) *
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) F₁) +
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) V₁) *
      (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) G₁) - 1 = 0
    rw [hU₁, hF₁, hV₁, hG₁, huv, sub_self]
  obtain ⟨B, hB⟩ := hker_int _ hUV_diff
  let e : R := Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) (V₁ * G₁)
  have hπ_e : π e = 1 := by
    rw [hπ_aeval]
    have heq : V₁ * G₁ = 1 - U₁ * F₁ + Polynomial.C (p : ℤ) * B := by
      rw [← hB]; ring
    rw [heq, map_add, map_sub, map_one, map_mul, map_mul]
    have hF₁_ζ : Polynomial.aeval (R := ℤ) ζ F₁ = 0 := by
      have h1 : Polynomial.aeval (R := ℤ) ζ F₁ = Polynomial.aeval ζ f₁ := by
        rw [← hF₁]
        exact (haeval_zp F₁).symm
      rw [h1]
      exact minpoly.aeval (ZMod p) ζ
    have hp_k : Polynomial.aeval (R := ℤ) ζ (Polynomial.C (p : ℤ)) = 0 := by
      simp
    rw [hF₁_ζ, mul_zero, sub_zero, hp_k, zero_mul, add_zero]
  have he_ker : ∀ x : R, π x = 0 → ∃ y : R, e * x = (p : R) * y := by
    intro x hx
    obtain ⟨H, rfl⟩ := hsurj x
    rw [hπ_aeval] at hx
    have hH_zp : Polynomial.aeval ζ (H.map (Int.castRingHom (ZMod p))) = 0 := by
      rw [haeval_zp]
      exact hx
    have hdvd_f₁ : f₁ ∣ H.map (Int.castRingHom (ZMod p)) := minpoly.dvd (ZMod p) ζ hH_zp
    rcases hdvd_f₁ with ⟨q, hq⟩
    obtain ⟨Q, hQ⟩ := hmap_surj q
    have hH_diff : (H - F₁ * Q).map (Int.castRingHom (ZMod p)) = 0 := by
      simp only [Polynomial.map_sub, Polynomial.map_mul]
      change H.map (Int.castRingHom (ZMod p)) -
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) F₁) *
        (Polynomial.mapRingHom (Int.castRingHom (ZMod p)) Q) = 0
      rw [hF₁, hQ, hq, sub_self]
    obtain ⟨T, hT⟩ := hker_int _ hH_diff
    have hH_eq : H = F₁ * Q + Polynomial.C (p : ℤ) * T := by rw [← hT]; ring
    have hFG_eq : F₁ * G₁ = Polynomial.cyclotomic m ℤ + Polynomial.C (p : ℤ) * A := by
      rw [← hA]; ring
    refine ⟨Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R)
      (V₁ * A * Q + V₁ * G₁ * T), ?_⟩
    have hcyc_R : Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R)
        (Polynomial.cyclotomic m ℤ) = 0 := by
      ext
      change R.val _ = 0
      rw [← Polynomial.aeval_algHom_apply]
      change Polynomial.aeval (R := ℤ) ω (Polynomial.cyclotomic m ℤ) = 0
      rw [hmin_ω]
      exact minpoly.aeval ℤ ω
    have hprod : (V₁ * G₁) * H = V₁ * (Polynomial.cyclotomic m ℤ) * Q +
        Polynomial.C (p : ℤ) * (V₁ * A * Q + V₁ * G₁ * T) := by
      rw [hH_eq]
      calc (V₁ * G₁) * (F₁ * Q + Polynomial.C (p : ℤ) * T)
          = V₁ * (F₁ * G₁) * Q + Polynomial.C (p : ℤ) * (V₁ * G₁ * T) := by ring
        _ = V₁ * (Polynomial.cyclotomic m ℤ + Polynomial.C (p : ℤ) * A) * Q +
            Polynomial.C (p : ℤ) * (V₁ * G₁ * T) := by rw [hFG_eq]
        _ = V₁ * Polynomial.cyclotomic m ℤ * Q +
            Polynomial.C (p : ℤ) * (V₁ * A * Q + V₁ * G₁ * T) := by ring
    change Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) (V₁ * G₁) *
      Polynomial.aeval (R := ℤ) (⟨ω, Algebra.subset_adjoin rfl⟩ : R) H = _
    rw [← map_mul, hprod, map_add, map_mul, map_mul, hcyc_R, mul_zero, zero_mul, zero_add,
      map_mul]
    congr 1
    simp
  have hbound : ∀ x : R, x ≠ 0 → ∃ N : ℕ, ((e : ℂ) / (p : ℂ)) ^ N * (x : ℂ) ∉ R := by
    intro x hx
    by_contra hall
    push Not at hall
    let z : ℂ := (e : ℂ) / (p : ℂ)
    let M : Submodule ℤ ℂ := Submodule.span ℤ (Set.range (fun N : ℕ => z ^ N * (x : ℂ)))
    have hM_le : M ≤ R.toSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨N, rfl⟩
      exact hall N
    have hR_fg : Module.Finite ℤ R := by
      have : Algebra.FiniteType ℤ R := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ω)
      have hint : Algebra.IsIntegral ℤ R := by
        rw [Algebra.isIntegral_def]
        intro y
        have hy := y.2
        have h1 : IsIntegral ℤ (y : ℂ) := by
          have : R ≤ integralClosure ℤ ℂ := by
            rw [Algebra.adjoin_le_iff]
            intro a ha
            rcases Set.mem_singleton_iff.mp ha with rfl
            exact hω.isIntegral hm
          exact this hy
        rcases h1 with ⟨P, hPmon, hPeval⟩
        refine ⟨P, hPmon, ?_⟩
        apply Subtype.ext
        have hcomp : ((Polynomial.eval₂ (algebraMap ℤ R) y P : R) : ℂ) =
            Polynomial.eval₂ (algebraMap ℤ ℂ) (y : ℂ) P := by
          change R.val (Polynomial.aeval (R := ℤ) y P) = Polynomial.aeval (R := ℤ) (y : ℂ) P
          rw [← Polynomial.aeval_algHom_apply]
          rfl
        exact hcomp.trans hPeval
      exact Algebra.IsIntegral.finite
    have : IsNoetherian ℤ R := isNoetherian_of_isNoetherianRing_of_finite ℤ R
    have hM_fg : M.FG := by
      let M' : Submodule ℤ R := M.comap R.toSubmodule.subtype
      have hM'_fg : M'.FG := IsNoetherian.noetherian M'
      have hM_le' : M ≤ LinearMap.range R.toSubmodule.subtype := by
        rwa [Submodule.range_subtype]
      have hmap : M'.map R.toSubmodule.subtype = M := Submodule.map_comap_eq_of_le hM_le'
      rw [← hmap]
      exact hM'_fg.map _
    have hM_ne : M ≠ ⊥ := by
      intro hbot
      have hxM : (x : ℂ) ∈ M := Submodule.subset_span ⟨0, by simp⟩
      rw [hbot] at hxM
      exact hx (Subtype.ext hxM)
    have hz_mem : ∀ n ∈ M, z • n ∈ M := by
      intro n hn
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by
        rw [smul_add]; exact M.add_mem ha hb) (fun r a _ ha => by
        rw [smul_comm]; exact M.smul_mem r ha) hn
      rintro _ ⟨N, rfl⟩
      have : z • (z ^ N * (x : ℂ)) = z ^ (N + 1) * (x : ℂ) := by
        simp only [smul_eq_mul, pow_succ']; ring
      rw [this]
      exact Submodule.subset_span ⟨N + 1, rfl⟩
    have hz_int : IsIntegral ℤ z := isIntegral_of_smul_mem_submodule M hM_ne hM_fg z hz_mem
    rcases hz_int with ⟨P, hPmon, hPeval⟩
    let d := P.natDegree
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hmul_p : (p : ℂ) ^ d * Polynomial.aeval z P = 0 := by
      rw [Polynomial.aeval_def, hPeval, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul_p
    have hsum_R : ((e ^ d + ∑ i ∈ Finset.range d, (P.coeff i : R) * (p : R) ^ (d - i) * e ^ i : R) : ℂ) = 0 := by
      rw [← hmul_p]
      rw [Finset.sum_range_succ]
      have hlead : (p : ℂ) ^ d * (P.coeff d • z ^ d) = (e : ℂ) ^ d := by
        have hlc : P.coeff d = 1 := hPmon.leadingCoeff
        rw [hlc]
        simp only [one_zsmul, z, div_pow]
        field_simp [hp_ne]
      have hrest : ∀ i ∈ Finset.range d,
          (p : ℂ) ^ d * (P.coeff i • z ^ i) =
          (P.coeff i : ℂ) * (p : ℂ) ^ (d - i) * (e : ℂ) ^ i := by
        intro i hi
        have hid : i ≤ d := le_of_lt (Finset.mem_range.mp hi)
        simp only [zsmul_eq_mul, z, div_pow]
        have hp_split : (p : ℂ) ^ d = (p : ℂ) ^ (d - i) * (p : ℂ) ^ i := by
          rw [← pow_add, Nat.sub_add_cancel hid]
        rw [hp_split]
        field_simp [hp_ne]
      change ((e ^ d + ∑ i ∈ Finset.range d, (P.coeff i : R) * (p : R) ^ (d - i) * e ^ i : R) : ℂ) =
        ∑ i ∈ Finset.range d, (p : ℂ) ^ d * (P.coeff i • z ^ i) + (p : ℂ) ^ d * (P.coeff d • z ^ d)
      rw [hlead, Finset.sum_congr rfl hrest]
      push_cast
      ring
    have heq0 : e ^ d + ∑ i ∈ Finset.range d, (P.coeff i : R) * (p : R) ^ (d - i) * e ^ i = 0 :=
      Subtype.ext hsum_R
    have hπ0 := congr_arg π heq0
    rw [map_zero, map_add, map_pow, hπ_e, one_pow, map_sum] at hπ0
    have hsum0 : ∑ i ∈ Finset.range d, π ((P.coeff i : R) * (p : R) ^ (d - i) * e ^ i) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hpos : 0 < d - i := Nat.sub_pos_of_lt (Finset.mem_range.mp hi)
      rw [map_mul, map_mul, map_pow, map_natCast, CharP.cast_eq_zero k p, zero_pow hpos.ne',
        mul_zero, zero_mul]
    rw [hsum0, add_zero] at hπ0
    exact one_ne_zero hπ0
  refine ⟨π, hπ_pow, fun c ⟨j₀, hj₀⟩ => ?_⟩
  obtain ⟨N₀, hN₀⟩ := hbound (c j₀) hj₀
  let P_nat : ℕ → Prop := fun N => ∀ j : J, ((e : ℂ) / (p : ℂ)) ^ N * (c j : ℂ) ∈ R
  have hP0 : P_nat 0 := fun j => by simp
  have hnot_all : ∃ N, ¬ P_nat N := ⟨N₀, fun h => hN₀ (h j₀)⟩
  let N_min := Nat.find hnot_all
  have hN_min_pos : 0 < N_min := by
    by_contra h0
    have hzero : N_min = 0 := by omega
    have hspec : ¬ P_nat N_min := Nat.find_spec hnot_all
    rw [hzero] at hspec
    exact hspec hP0
  let N := N_min - 1
  have hN_lt : N < N_min := Nat.sub_lt hN_min_pos Nat.one_pos
  have hPN : P_nat N := of_not_not (Nat.find_min hnot_all hN_lt)
  have hPN1 : ¬ P_nat (N + 1) := by
    have : N + 1 = N_min := Nat.sub_add_cancel hN_min_pos
    rw [this]
    exact Nat.find_spec hnot_all
  let q : ℂ := ((e : ℂ) / (p : ℂ)) ^ N
  let c' : J → R := fun j => ⟨q * (c j : ℂ), hPN j⟩
  refine ⟨q, c', fun j => rfl, ?_⟩
  by_contra hall0
  push Not at hall0
  apply hPN1
  intro j
  obtain ⟨y, hy⟩ := he_ker (c' j) (hall0 j)
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hyℂ : (e : ℂ) * (c' j : ℂ) = (p : ℂ) * (y : ℂ) := by
    exact_mod_cast congr_arg Subtype.val hy
  have hnext : ((e : ℂ) / (p : ℂ)) ^ (N + 1) * (c j : ℂ) = (y : ℂ) := by
    rw [pow_succ', mul_assoc]
    change ((e : ℂ) / (p : ℂ)) * (c' j : ℂ) = (y : ℂ)
    rw [div_mul_eq_mul_div, hyℂ, mul_div_cancel_left₀ _ hp_ne]
  rw [hnext]
  exact y.2

private lemma descent_to_adjoin_int {α J : Type} [Fintype α] [Fintype J]
    {m : ℕ} (hm : 0 < m) {ω : ℂ} (hω : IsPrimitiveRoot ω m)
    (A : Matrix α J ℂ) (hA : ∀ a j, A a j ∈ Algebra.adjoin ℤ ({ω} : Set ℂ))
    (c : J → ℂ) (hc : ∃ j, c j ≠ 0) (hAc : ∀ a, ∑ j, A a j * c j = 0) :
    ∃ cR : J → Algebra.adjoin ℤ ({ω} : Set ℂ),
      (∃ j, cR j ≠ 0) ∧ ∀ a, ∑ j, A a j * (cR j : ℂ) = 0 := by
  let R := Algebra.adjoin ℤ ({ω} : Set ℂ)
  let K := IntermediateField.adjoin ℚ ({ω} : Set ℂ)
  have hR_le_K : ∀ x : ℂ, x ∈ R → x ∈ K := by
    intro x hx
    have hle : R ≤ (K.toSubalgebra.restrictScalars ℤ) := by
      rw [Algebra.adjoin_le_iff]
      intro y hy
      rw [Set.mem_singleton_iff.mp hy]
      exact IntermediateField.mem_adjoin_simple_self ℚ ω
    exact hle hx
  let AK : Matrix α J K := fun a j => ⟨A a j, hR_le_K _ (hA a j)⟩
  have hnotinj : ¬ Function.Injective AK.mulVec := by
    intro hinj
    have hlin_inj : Function.Injective AK.toLin' := hinj
    have hker : LinearMap.ker AK.toLin' = ⊥ := LinearMap.ker_eq_bot.mpr hlin_inj
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective AK.toLin' hker
    let BK : Matrix J α K := LinearMap.toMatrix' g
    have hBA : BK * AK = 1 := by
      apply Matrix.toLin'.injective
      rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
      exact hg
    have hBA_C : BK.map (algebraMap K ℂ) * A = 1 := by
      have h1 := congr_arg (Matrix.map · (algebraMap K ℂ)) hBA
      rw [Matrix.map_mul, Matrix.map_one (algebraMap K ℂ) (map_zero _) (map_one _)] at h1
      have hAK_map : AK.map (algebraMap K ℂ) = A := by ext a j; rfl
      rwa [hAK_map] at h1
    have hc0 : c = 0 := by
      have hmul : A.mulVec c = 0 := by ext a; exact hAc a
      calc c = (1 : Matrix J J ℂ).mulVec c := by simp
        _ = (BK.map (algebraMap K ℂ) * A).mulVec c := by rw [hBA_C]
        _ = (BK.map (algebraMap K ℂ)).mulVec (A.mulVec c) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    rcases hc with ⟨j, hj⟩
    exact hj (congr_fun hc0 j)
  have hker_ne : LinearMap.ker AK.toLin' ≠ ⊥ := by
    intro hbot
    exact hnotinj (LinearMap.ker_eq_bot.mp hbot)
  obtain ⟨q, hq_ker, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hq_nz : ∃ j, q j ≠ 0 := by
    by_contra h
    push Not at h
    exact hq_ne (funext h)
  have hω_int_rat : IsIntegral ℚ ω := by
    refine ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hm.ne', ?_⟩
    simp [hω.pow_eq_one]
  have hclear : ∀ y : K, ∃ d : ℕ, 0 < d ∧ (d : ℂ) * (y : ℂ) ∈ R := by
    intro y
    have hy_alg : (y : ℂ) ∈ Algebra.adjoin ℚ ({ω} : Set ℂ) := by
      have halg : ∀ x ∈ ({ω} : Set ℂ), IsAlgebraic ℚ x := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        exact hω_int_rat.isAlgebraic
      have h := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
      have hy2 : (y : ℂ) ∈ K.toSubalgebra := y.2
      rwa [h] at hy2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy_alg
    rcases hy_alg with ⟨P, hP⟩
    let d : ℕ := ∏ i ∈ P.support, (P.coeff i).den
    have hd_pos : 0 < d := Finset.prod_pos fun i _ => (P.coeff i).pos
    refine ⟨d, hd_pos, ?_⟩
    rw [← hP]
    change (d : ℂ) * Polynomial.aeval ω P ∈ R
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
    refine Subalgebra.sum_mem R fun i _ => ?_
    by_cases hi : i ∈ P.support
    · have hdvd : (P.coeff i).den ∣ d := Finset.dvd_prod_of_mem _ hi
      rcases hdvd with ⟨t, ht⟩
      have hmul : (d : ℂ) * ((P.coeff i : ℚ) : ℂ) = ((P.coeff i).num * (t : ℤ) : ℤ) := by
        have hq : (P.coeff i : ℚ) = ((P.coeff i).num : ℚ) / ((P.coeff i).den : ℚ) :=
          (Rat.num_div_den (P.coeff i)).symm
        have hden_ne : ((P.coeff i).den : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (P.coeff i).den_nz
        conv_lhs => rw [hq, ht]
        push_cast
        field_simp [hden_ne]
      have hmem_z : (((P.coeff i).num * (t : ℤ) : ℤ) : ℂ) ∈ R := Subalgebra.intCast_mem R _
      have hmem_pow : ω ^ i ∈ R := Subalgebra.pow_mem R (Algebra.subset_adjoin rfl) i
      change (d : ℂ) * (((P.coeff i : ℚ) : ℂ) * ω ^ i) ∈ R
      rw [← mul_assoc, hmul]
      exact Subalgebra.mul_mem R hmem_z hmem_pow
    · have h0 : P.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      change (d : ℂ) * (((P.coeff i : ℚ) : ℂ) * ω ^ i) ∈ R
      rw [h0]
      simp
  choose d hd_pos hd_mem using fun j => hclear (q j)
  let D : ℕ := ∏ j : J, d j
  have hD_pos : 0 < D := Finset.prod_pos fun j _ => hd_pos j
  have hD_mem : ∀ j : J, (D : ℂ) * (q j : ℂ) ∈ R := by
    intro j
    have hdvd : d j ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    rcases hdvd with ⟨t, ht⟩
    rw [ht]
    push_cast
    rw [mul_comm (d j : ℂ) (t : ℂ), mul_assoc]
    exact Subalgebra.mul_mem R (Subalgebra.natCast_mem R t) (hd_mem j)
  let cR : J → R := fun j => ⟨(D : ℂ) * (q j : ℂ), hD_mem j⟩
  refine ⟨cR, ?_, ?_⟩
  · rcases hq_nz with ⟨j, hj⟩
    refine ⟨j, fun h0 => hj ?_⟩
    have h1 : (D : ℂ) * (q j : ℂ) = 0 := congr_arg Subtype.val h0
    have hD_ne : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
    exact Subtype.ext ((mul_eq_zero.mp h1).resolve_left hD_ne)
  · intro a
    have hq_a : ∑ j : J, AK a j * q j = 0 := congr_fun (LinearMap.mem_ker.mp hq_ker) a
    have hq_aC : ∑ j : J, A a j * (q j : ℂ) = 0 := by
      have h := congr_arg (algebraMap K ℂ) hq_a
      simpa [AK] using h
    calc ∑ j : J, A a j * (cR j : ℂ)
        = (D : ℂ) * ∑ j : J, A a j * (q j : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by simp only [cR]; ring
      _ = 0 := by rw [hq_aC, mul_zero]

private lemma finrank_range_eq_trace_of_idempotent {I : Type} [Fintype I]
    (Q : Matrix I I ℂ) (hQ : Q * Q = Q) :
    (Module.finrank ℂ (LinearMap.range Q.toLin') : ℂ) = Matrix.trace Q := by
  let f : Module.End ℂ (I → ℂ) := Q.toLin'
  have hf2 : f ∘ₗ f = f := by
    rw [← Matrix.toLin'_mul, hQ]
  let W := LinearMap.range f
  let K := LinearMap.ker f
  have hcompl : IsCompl W K := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hxW hxK
      rcases hxW with ⟨v, rfl⟩
      have h1 : f (f v) = 0 := LinearMap.mem_ker.mp hxK
      have h2 : f (f v) = f v := LinearMap.congr_fun hf2 v
      exact h2.symm.trans h1
    · rw [codisjoint_iff, eq_top_iff]
      intro v _
      have hv : v = f v + (v - f v) := by abel
      rw [hv]
      refine Submodule.add_mem_sup ⟨v, rfl⟩ ?_
      rw [LinearMap.mem_ker, map_sub]
      have hff : f (f v) = f v := LinearMap.congr_fun hf2 v
      rw [hff, sub_self]
  let e : (W × K) ≃ₗ[ℂ] (I → ℂ) := Submodule.prodEquivOfIsCompl W K hcompl
  have hconj : (e.symm.conj f) = LinearMap.prodMap LinearMap.id 0 := by
    apply LinearMap.ext
    rintro ⟨⟨w, hw⟩, ⟨k, hk⟩⟩
    apply e.injective
    simp only [LinearEquiv.conj_apply, LinearEquiv.symm_symm, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prodMap_apply,
      LinearMap.id_apply, LinearMap.zero_apply]
    change f (w + k) = w + 0
    rw [map_add, LinearMap.mem_ker.mp hk, add_zero, add_zero]
    rcases hw with ⟨v, rfl⟩
    exact LinearMap.congr_fun hf2 v
  have htr : LinearMap.trace ℂ (I → ℂ) f = LinearMap.trace ℂ (W × K) (e.symm.conj f) :=
    (LinearMap.trace_conj' f e.symm).symm
  rw [← Matrix.trace_toLin'_eq Q]
  change (Module.finrank ℂ W : ℂ) = LinearMap.trace ℂ (I → ℂ) f
  rw [htr, hconj, LinearMap.trace_prodMap', LinearMap.trace_id, map_zero, add_zero]

private lemma brauer_linearIndependent {G J k : Type} [Group G] [Fintype G] [Fintype J]
    {p : ℕ} [Fact p.Prime] [Field k] [CharP k p] [IsAlgClosed k]
    {L : k →*₀ ℂ} (hL : Set.InjOn L {a : k | a ^ Fintype.card G = 1})
    {x : J → ℕ} {σ : ∀ j, Representation k G (Fin (x j) → k)} (hσ : IsFullList σ)
    (c : J → ℂ)
    (hc : ∀ z : G, Nat.Coprime (orderOf z) p → ∑ j : J, brauer L (σ j) z * c j = 0) :
    ∀ j : J, c j = 0 := by
  by_contra hne
  push Not at hne
  let m : ℕ := ordCompl[p] (Fintype.card G)
  have hm_pos : 0 < m := Nat.ordCompl_pos p Fintype.card_ne_zero
  have hm_dvd : m ∣ Fintype.card G := Nat.ordCompl_dvd (Fintype.card G) p
  have hcop_mp : Nat.Coprime m p :=
    (Nat.coprime_ordCompl (Fact.out : p.Prime) Fintype.card_ne_zero).symm
  have hm_ne_k : (m : k) ≠ 0 := by
    intro h0
    have hdvd : p ∣ m := (CharP.cast_eq_zero_iff k p m).mp h0
    have h1 : p ∣ Nat.gcd m p := Nat.dvd_gcd hdvd dvd_rfl
    rw [hcop_mp.gcd_eq_one] at h1
    exact (Fact.out : p.Prime).not_dvd_one h1
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed hm_pos hm_ne_k
  let ω : ℂ := L ζ
  have hω : IsPrimitiveRoot ω m := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by rw [← map_pow, hζ.pow_eq_one, map_one], fun l hl => ?_⟩
    have hζ_mem : ζ ^ l ∈ {a : k | a ^ Fintype.card G = 1} := by
      rcases hm_dvd with ⟨t, ht⟩
      change (ζ ^ l) ^ Fintype.card G = 1
      rw [ht, ← pow_mul, show l * (m * t) = m * (l * t) by ring, pow_mul, hζ.pow_eq_one, one_pow]
    have h1_mem : (1 : k) ∈ {a : k | a ^ Fintype.card G = 1} := by simp
    have hL_eq : L (ζ ^ l) = L 1 := by rw [map_pow, map_one]; exact hl
    have hζl : ζ ^ l = 1 := hL hζ_mem h1_mem hL_eq
    exact hζ.dvd_of_pow_eq_one l hζl
  let R := Algebra.adjoin ℤ ({ω} : Set ℂ)
  let α := {z : G // Nat.Coprime (orderOf z) p}
  let A : Matrix α J ℂ := fun a j => brauer L (σ j) a.1
  have hroot_pow_m : ∀ (a : α) (j : J) (r : k), r ∈ (σ j a.1).charpoly.roots → r ^ m = 1 := by
    intro a j r hr
    have hord_dvd : orderOf a.1 ∣ Fintype.card G := orderOf_dvd_card
    have hord_m : orderOf a.1 ∣ m := by
      have hab : ordProj[p] (Fintype.card G) * m = Fintype.card G :=
        Nat.ordProj_mul_ordCompl_eq_self (Fintype.card G) p
      rw [← hab] at hord_dvd
      have hcop_proj : Nat.Coprime (orderOf a.1) (ordProj[p] (Fintype.card G)) :=
        a.2.pow_right _
      exact hcop_proj.dvd_of_dvd_mul_left hord_dvd
    rcases hord_m with ⟨t, ht⟩
    rw [ht, pow_mul, (root_charpoly_pow_eq_one (σ j) a.1 r hr).1, one_pow]
  have hmem_ms : ∀ s : Multiset k, (∀ r ∈ s, r ^ m = 1) → (s.map L).sum ∈ R := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => simp
    | cons r s ih =>
      rw [Multiset.map_cons, Multiset.sum_cons]
      refine Subalgebra.add_mem R ?_ (ih fun y hy => hs y (Multiset.mem_cons_of_mem hy))
      obtain ⟨t, _, rfl⟩ := pow_eq_one_eq_pow_primitive hζ hm_pos r (hs r (Multiset.mem_cons_self r s))
      rw [map_pow]
      exact Subalgebra.pow_mem R (Algebra.subset_adjoin rfl) t
  have hA_mem : ∀ a j, A a j ∈ R := fun a j =>
    hmem_ms _ (fun r hr => hroot_pow_m a j r hr)
  obtain ⟨cR, hcR_nz, hcR_zero⟩ :=
    descent_to_adjoin_int hm_pos hω A hA_mem c hne (fun a => hc a.1 a.2)
  obtain ⟨π, hπ_pow, hscale⟩ := cyclotomic_reduction_step (J := J) hm_pos hcop_mp hζ hω
  obtain ⟨q, c', hc'_eq, ⟨j₁, hj₁⟩⟩ := hscale cR hcR_nz
  have hπ_brauer : ∀ (a : α) (j : J),
      π ⟨A a j, hA_mem a j⟩ = LinearMap.trace k (Fin (x j) → k) (σ j a.1) := by
    intro a j
    rw [Module.End.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits (σ j a.1).charpoly)]
    have hms : ∀ (s : Multiset k) (hs : ∀ r ∈ s, r ^ m = 1) (hmem : (s.map L).sum ∈ R),
        π ⟨(s.map L).sum, hmem⟩ = s.sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty =>
        intro _ hmem
        have : (⟨((0 : Multiset k).map L).sum, hmem⟩ : R) = 0 := Subtype.ext (by simp)
        rw [this, map_zero, Multiset.sum_zero]
      | cons r s ih =>
        intro hs hmem
        have hr_pow : r ^ m = 1 := hs r (Multiset.mem_cons_self r s)
        obtain ⟨t, _, rfl⟩ := pow_eq_one_eq_pow_primitive hζ hm_pos r hr_pow
        have hs' : ∀ y ∈ s, y ^ m = 1 := fun y hy => hs y (Multiset.mem_cons_of_mem hy)
        have hmem_s : (s.map L).sum ∈ R := hmem_ms s hs'
        have heq_R : (⟨(((ζ ^ t ::ₘ s).map L).sum), hmem⟩ : R) =
            (⟨ω, Algebra.subset_adjoin rfl⟩ : R) ^ t + ⟨(s.map L).sum, hmem_s⟩ := by
          apply Subtype.ext
          simp [ω, map_pow]
        rw [heq_R, map_add, hπ_pow t, ih hs' hmem_s, Multiset.sum_cons]
    exact hms (σ j a.1).charpoly.roots (fun r hr => hroot_pow_m a j r hr) (hA_mem a j)
  have hsum_preg : ∀ z : G, Nat.Coprime (orderOf z) p →
      ∑ j : J, π (c' j) * LinearMap.trace k (Fin (x j) → k) (σ j z) = 0 := by
    intro z hz
    let a : α := ⟨z, hz⟩
    have hR0 : ∑ j : J, c' j * (⟨A a j, hA_mem a j⟩ : R) = 0 := by
      apply Subtype.ext
      change R.val (∑ j : J, c' j * (⟨A a j, hA_mem a j⟩ : R)) = 0
      rw [map_sum]
      calc ∑ j : J, R.val (c' j * ⟨A a j, hA_mem a j⟩)
          = ∑ j : J, (c' j : ℂ) * A a j := by
            refine Finset.sum_congr rfl fun j _ => rfl
        _ = q * ∑ j : J, A a j * (cR j : ℂ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by rw [hc'_eq j]; ring
        _ = 0 := by rw [hcR_zero a, mul_zero]
    have hπ0 := congr_arg π hR0
    rw [map_sum, map_zero] at hπ0
    rw [← hπ0]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hπ_brauer a j]
  have hsum_all : ∀ z : G, ∑ j : J, π (c' j) * LinearMap.trace k (Fin (x j) → k) (σ j z) = 0 := by
    intro z
    obtain ⟨z_reg, hz_reg, htr⟩ := trace_eq_trace_pReg (k := k) p z
    rw [← hsum_preg z_reg hz_reg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [htr (x j) (σ j)]
  exact hj₁ (trace_linearIndependent hσ (fun j => π (c' j)) hsum_all j₁)

private lemma isUnit_det_of_mulVec_injective {J : Type} [Fintype J]
    (M : Matrix J J ℂ) (hinj : Function.Injective M.mulVec) : IsUnit M.det := by
  have hbij : Function.Bijective M.toLin' :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (J → ℂ) ≃ₗ[ℂ] (J → ℂ) := LinearEquiv.ofBijective M.toLin' hbij
  let B : Matrix J J ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hBM : B * M = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    apply LinearMap.ext; intro v
    exact e.symm_apply_apply v
  have hdet : B.det * M.det = 1 := by
    rw [← Matrix.det_mul, hBM, Matrix.det_one]
  exact isUnit_iff_exists_inv'.mpr ⟨B.det, hdet⟩

private lemma modular_bridge {G k I J : Type} [Group G] [Fintype G] [Fintype I] [Fintype J]
    {p : ℕ} [Fact p.Prime] [Field k] [CharP k p] [IsAlgClosed k]
    {L : k →*₀ ℂ} (hL : Set.InjOn L {a : k | a ^ Fintype.card G = 1})
    {n : I → ℕ} {x : J → ℕ}
    {ρ : ∀ i, Representation ℂ G (Fin (n i) → ℂ)}
    {σ : ∀ j, Representation k G (Fin (x j) → k)}
    {D : Matrix I J ℕ}
    (hρ : IsFullList ρ) (hσ : IsFullList σ) (hD : IsDecompositionMatrix p L ρ σ D) :
    IsUnit (cartan D).det ∧
    pRegClassCount G p = Fintype.card J ∧
    ∀ i : I, Qmat ρ p i i = projDiag D i := by
  let S := Finset.univ.filter (fun g : G => Nat.Coprime (orderOf g) p)
  let DC : Matrix I J ℂ := D.map (Nat.cast : ℕ → ℂ)
  let C : Matrix J J ℂ := cartan D
  let M : Matrix J J ℂ := fun u v =>
    (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S, brauer L (σ u) a * brauer L (σ v) a⁻¹
  have hQ_eq : Qmat ρ p = DC * M * DC.transpose := by
    ext i₁ i₂
    have hterm : ∀ a ∈ S, (ρ i₁).character a * (ρ i₂).character a⁻¹ =
        (∑ u : J, (D i₁ u : ℂ) * brauer L (σ u) a) *
        (∑ v : J, (D i₂ v : ℂ) * brauer L (σ v) a⁻¹) := by
      intro a ha
      have ha_cop : Nat.Coprime (orderOf a) p := (Finset.mem_filter.mp ha).2
      have ha_inv_cop : Nat.Coprime (orderOf a⁻¹) p := by rwa [orderOf_inv]
      rw [hD i₁ a ha_cop, hD i₂ a⁻¹ ha_inv_cop]
    calc Qmat ρ p i₁ i₂
        = (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S, (ρ i₁).character a * (ρ i₂).character a⁻¹ := rfl
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S,
            (∑ u : J, (D i₁ u : ℂ) * brauer L (σ u) a) *
            (∑ v : J, (D i₂ v : ℂ) * brauer L (σ v) a⁻¹) := by
          congr 1; exact Finset.sum_congr rfl hterm
      _ = ∑ a ∈ S, ∑ u : J, ∑ v : J,
            (Fintype.card G : ℂ)⁻¹ * ((D i₁ u : ℂ) * brauer L (σ u) a *
              ((D i₂ v : ℂ) * brauer L (σ v) a⁻¹)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
      _ = ∑ v : J, ∑ u : J, ∑ a ∈ S,
            (Fintype.card G : ℂ)⁻¹ * ((D i₁ u : ℂ) * brauer L (σ u) a *
              ((D i₂ v : ℂ) * brauer L (σ v) a⁻¹)) := by
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = (DC * M * DC.transpose) i₁ i₂ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [DC, M, Matrix.map_apply, Matrix.transpose_apply]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
  have hM_inj : Function.Injective M.mulVec := by
    intro w₁ w₂ h
    have h0 : M.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    let w := w₁ - w₂
    have hquad : ∑ u : J, starRingEnd ℂ (w u) * (M.mulVec w) u = 0 := by
      simp [w, h0]
    have hquad2 : ∑ u : J, starRingEnd ℂ (w u) * (M.mulVec w) u =
        (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S,
          (Complex.normSq (∑ v : J, brauer L (σ v) a * starRingEnd ℂ (w v)) : ℂ) := by
      calc ∑ u : J, starRingEnd ℂ (w u) * (M.mulVec w) u
          = ∑ u : J, ∑ v : J, ∑ a ∈ S,
              (Fintype.card G : ℂ)⁻¹ * (starRingEnd ℂ (w u) *
                (brauer L (σ u) a * brauer L (σ v) a⁻¹) * w v) := by
            refine Finset.sum_congr rfl fun u _ => ?_
            simp only [Matrix.mulVec, dotProduct, M]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => by ring
        _ = (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S,
              (∑ u : J, brauer L (σ u) a * starRingEnd ℂ (w u)) *
              (∑ v : J, brauer L (σ v) a⁻¹ * w v) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext v; rw [Finset.sum_comm]
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
        _ = (Fintype.card G : ℂ)⁻¹ * ∑ a ∈ S,
              (Complex.normSq (∑ v : J, brauer L (σ v) a * starRingEnd ℂ (w v)) : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun a _ => ?_
            have hconj : ∑ v : J, brauer L (σ v) a⁻¹ * w v =
                starRingEnd ℂ (∑ v : J, brauer L (σ v) a * starRingEnd ℂ (w v)) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [map_mul, RingHomCompTriple.comp_apply, brauer_inv]
              simp
            rw [hconj, Complex.mul_conj]
    rw [hquad2] at hquad
    have hGne : (Fintype.card G : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hsum0 : ∑ a ∈ S,
        (Complex.normSq (∑ v : J, brauer L (σ v) a * starRingEnd ℂ (w v)) : ℂ) = 0 :=
      (mul_eq_zero.mp hquad).resolve_left hGne
    have hsum_real : ∑ a ∈ S, Complex.normSq (∑ v : J, brauer L (σ v) a * starRingEnd ℂ (w v)) = 0 := by
      have hre := congr_arg Complex.re hsum0
      simpa using hre
    have hall_zero : ∀ z : G, Nat.Coprime (orderOf z) p →
        ∑ v : J, brauer L (σ v) z * starRingEnd ℂ (w v) = 0 := by
      intro z hz
      have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
      have hns0 := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Complex.normSq_nonneg _)).mp
        hsum_real z hzS
      exact Complex.normSq_eq_zero.mp hns0
    have hstar0 : ∀ v : J, starRingEnd ℂ (w v) = 0 :=
      brauer_linearIndependent hL hσ (fun v => starRingEnd ℂ (w v)) hall_zero
    ext v
    have hwv : w v = 0 := by
      have := congr_arg (starRingEnd ℂ) (hstar0 v)
      simpa using this
    exact sub_eq_zero.mp hwv
  have hM_unit : IsUnit M.det := isUnit_det_of_mulVec_injective M hM_inj
  -- Bound |J| ≤ pRegClassCount G p
  let Cls : Finset (ConjClasses G) := S.image ConjClasses.mk
  have hCls_card : Fintype.card Cls = pRegClassCount G p := by
    rw [Fintype.card_coe]; rfl
  have hrep_ex : ∀ c : Cls, ∃ g : G, g ∈ S ∧ ConjClasses.mk g = c.1 := fun c =>
    Finset.mem_image.mp c.2
  choose rep hrep_mem hrep_mk using hrep_ex
  let F : J → (Cls → ℂ) := fun j c => brauer L (σ j) (rep c)
  have hF_li : LinearIndependent ℂ F := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine brauer_linearIndependent hL hσ c fun z hz => ?_
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ z, hz⟩
    let cls_z : Cls := ⟨ConjClasses.mk z, Finset.mem_image_of_mem _ hzS⟩
    have hmk : ConjClasses.mk (rep cls_z) = ConjClasses.mk z := hrep_mk cls_z
    have hconj : IsConj (rep cls_z) z := ConjClasses.mk_eq_mk_iff_isConj.mp hmk
    rcases isConj_iff.mp hconj with ⟨h, hh⟩
    have hval := congr_fun hc cls_z
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, F] at hval
    rw [← hval]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hh, brauer_conj, mul_comm]
  have hJ_le : Fintype.card J ≤ pRegClassCount G p := by
    have h1 := hF_li.fintype_card_le_finrank
    simpa [Module.finrank_pi, hCls_card] using h1
  -- Bound pRegClassCount G p ≤ finrank (range DC) ≤ |J|
  have hrange_le : LinearMap.range (Qmat ρ p).toLin' ≤ LinearMap.range DC.toLin' := by
    rintro _ ⟨v, rfl⟩
    rw [hQ_eq, Matrix.toLin'_mul, Matrix.toLin'_mul]
    exact ⟨(M.toLin' (DC.transpose.toLin' v)), rfl⟩
  have hfin_Q : Module.finrank ℂ (LinearMap.range (Qmat ρ p).toLin') = pRegClassCount G p := by
    have h1 := finrank_range_eq_trace_of_idempotent (Qmat ρ p) (Qmat_mul_Qmat hρ p)
    have h2 : Matrix.trace (Qmat ρ p) = (pRegClassCount G p : ℂ) := Qmat_trace hρ p
    rw [h2] at h1
    exact_mod_cast h1
  have hfin_le1 : pRegClassCount G p ≤ Module.finrank ℂ (LinearMap.range DC.toLin') := by
    rw [← hfin_Q]
    exact Submodule.finrank_mono hrange_le
  have hfin_le2 : Module.finrank ℂ (LinearMap.range DC.toLin') ≤ Fintype.card J := by
    have h1 := LinearMap.finrank_range_le DC.toLin'
    simpa [Module.finrank_pi] using h1
  have hcount_eq : pRegClassCount G p = Fintype.card J := by omega
  have hfin_DC : Module.finrank ℂ (LinearMap.range DC.toLin') = Fintype.card J := by omega
  have hDC_inj : Function.Injective DC.mulVec := by
    have hker0 : Module.finrank ℂ (LinearMap.ker DC.toLin') = 0 := by
      have h := LinearMap.finrank_range_add_finrank_ker DC.toLin'
      rw [hfin_DC, Module.finrank_pi] at h
      omega
    have hker_bot : LinearMap.ker DC.toLin' = ⊥ :=
      Submodule.finrank_eq_zero.mp hker0
    exact LinearMap.ker_eq_bot.mp hker_bot
  have hC_inj : Function.Injective C.mulVec := by
    intro w₁ w₂ h
    have h0 : C.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    let w := w₁ - w₂
    have hquad : ∑ j : J, starRingEnd ℂ (w j) * (C.mulVec w) j = 0 := by
      simp [w, h0]
    have hquad2 : ∑ j : J, starRingEnd ℂ (w j) * (C.mulVec w) j =
        ∑ i : I, (Complex.normSq ((DC.mulVec w) i) : ℂ) := by
      have hDC_star : ∀ i j, starRingEnd ℂ (DC i j) = DC i j := by
        intro i j; simp [DC]
      calc ∑ j : J, starRingEnd ℂ (w j) * (C.mulVec w) j
          = ∑ j : J, starRingEnd ℂ (w j) * ∑ i : I, DC i j * (DC.mulVec w) i := by
            refine Finset.sum_congr rfl fun j _ => ?_
            congr 1
            change ((DC.transpose * DC).mulVec w) j = _
            rw [← Matrix.mulVec_mulVec]
            simp [Matrix.mulVec, dotProduct]
        _ = ∑ i : I, (∑ j : J, DC i j * starRingEnd ℂ (w j)) * (DC.mulVec w) i := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : I, (Complex.normSq ((DC.mulVec w) i) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hconj : ∑ j : J, DC i j * starRingEnd ℂ (w j) =
                starRingEnd ℂ ((DC.mulVec w) i) := by
              simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, hDC_star]
            rw [hconj, Complex.conj_mul', Complex.normSq_eq_norm_sq]
            push_cast; rfl
    rw [hquad2] at hquad
    have hsum_real : ∑ i : I, Complex.normSq ((DC.mulVec w) i) = 0 := by
      have hre := congr_arg Complex.re hquad
      simpa using hre
    have hDCw : DC.mulVec w = 0 := by
      ext i
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Complex.normSq_nonneg _)).mp
          hsum_real i (Finset.mem_univ i))
    have hw0 : w = 0 := hDC_inj (hDCw.trans (Matrix.mulVec_zero DC).symm)
    exact sub_eq_zero.mp hw0
  have hC_unit : IsUnit C.det := isUnit_det_of_mulVec_injective C hC_inj
  -- Derive M = C⁻¹ and Qmat = DC * C⁻¹ * DCᵀ
  have hC_inv_mul : C⁻¹ * C = 1 := Matrix.nonsing_inv_mul C hC_unit
  have hC_mul_inv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_unit
  have hM_inv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_unit
  have hQ2 : DC * M * DC.transpose = DC * M * C * M * DC.transpose := by
    have h := (Qmat_mul_Qmat hρ p).symm
    rw [hQ_eq] at h
    calc DC * M * DC.transpose
        = (DC * M * DC.transpose) * (DC * M * DC.transpose) := h
      _ = DC * M * (DC.transpose * DC) * M * DC.transpose := by simp only [Matrix.mul_assoc]
      _ = DC * M * C * M * DC.transpose := rfl
  have hMCM : M = M * C * M := by
    have h1 := congr_arg (fun X => (C⁻¹ * DC.transpose) * X * (DC * C⁻¹)) hQ2
    have hL : (C⁻¹ * DC.transpose) * (DC * M * DC.transpose) * (DC * C⁻¹) = M := by
      calc (C⁻¹ * DC.transpose) * (DC * M * DC.transpose) * (DC * C⁻¹)
          = (C⁻¹ * (DC.transpose * DC)) * M * ((DC.transpose * DC) * C⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = (C⁻¹ * C) * M * (C * C⁻¹) := rfl
        _ = 1 * M * 1 := by rw [hC_inv_mul, hC_mul_inv]
        _ = M := by simp
    have hR : (C⁻¹ * DC.transpose) * (DC * M * C * M * DC.transpose) * (DC * C⁻¹) = M * C * M := by
      calc (C⁻¹ * DC.transpose) * (DC * M * C * M * DC.transpose) * (DC * C⁻¹)
          = (C⁻¹ * (DC.transpose * DC)) * (M * C * M) * ((DC.transpose * DC) * C⁻¹) := by
            simp only [Matrix.mul_assoc]
        _ = (C⁻¹ * C) * (M * C * M) * (C * C⁻¹) := rfl
        _ = 1 * (M * C * M) * 1 := by rw [hC_inv_mul, hC_mul_inv]
        _ = M * C * M := by simp
    rw [hL, hR] at h1
    exact h1
  have hM_eq : M = C⁻¹ := by
    have h1 : M⁻¹ * M = M⁻¹ * (M * C * M) := congr_arg (M⁻¹ * ·) hMCM
    rw [hM_inv_mul] at h1
    have hCM : 1 = C * M := by
      calc (1 : Matrix J J ℂ) = M⁻¹ * (M * C * M) := h1
        _ = (M⁻¹ * M) * (C * M) := by simp only [Matrix.mul_assoc]
        _ = 1 * (C * M) := by rw [hM_inv_mul]
        _ = C * M := Matrix.one_mul _
    calc M = 1 * M := (Matrix.one_mul M).symm
      _ = (C⁻¹ * C) * M := by rw [hC_inv_mul]
      _ = C⁻¹ * (C * M) := Matrix.mul_assoc C⁻¹ C M
      _ = C⁻¹ * 1 := by rw [← hCM]
      _ = C⁻¹ := Matrix.mul_one C⁻¹
  refine ⟨hC_unit, hcount_eq, fun i => ?_⟩
  rw [hQ_eq, hM_eq]
  rfl

end
end OMA.P_mo_313599_c3

open OMA.S_mo_313599_c3 OMA.P_mo_313599_c3 in
theorem OMA.solution : type_of% @OMA.S_mo_313599_c3.main := by
  intro G _ _ p _ k _ _ _ L hL I J _ _ n x ρ σ D hρ hσ hD
  obtain ⟨hC_unit, hcount_eq, hQ_proj⟩ := modular_bridge hL hρ hσ hD
  have hform : ∀ g : ℕ,
      (pRegSolutions G p g : ℂ) / (Fintype.card G : ℂ) =
        (Fintype.card G : ℂ) ^ (-(2 - 2 * (g : ℤ))) *
          ∑ i : I, (degree D x i) ^ (2 - 2 * (g : ℤ)) * (projDiag D i) ^ g := by
    intro g
    rw [handle_formula hρ p g]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [degree_eq_dim hD i, hQ_proj i]
  have h0_sol : pRegSolutions G p 0 = 1 := pRegSolutions_zero G p
  have h0_cartan : ∑ j₁ : J, ∑ j₂ : J, (x j₁ : ℂ) * cartan D j₁ j₂ * (x j₂ : ℂ) =
      (Fintype.card G : ℂ) := by
    have hg0 := hform 0
    rw [h0_sol] at hg0
    simp only [Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, pow_zero, mul_one] at hg0
    have hGne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_deg : ∑ i : I, degree D x i ^ 2 = (Fintype.card G : ℂ) := by
      have hz : (Fintype.card G : ℂ) ^ (-(2 : ℤ)) = ((Fintype.card G : ℂ) ^ 2)⁻¹ := by
        rw [zpow_neg, zpow_two, sq]
      have hz2 : ∀ i : I, degree D x i ^ (2 : ℤ) = degree D x i ^ 2 := fun i => by
        rw [zpow_two, sq]
      simp_rw [hz2] at hg0
      rw [hz] at hg0
      field_simp [hGne] at hg0
      exact hg0.symm
    rw [← hsum_deg]
    calc ∑ j₁ : J, ∑ j₂ : J, (x j₁ : ℂ) * cartan D j₁ j₂ * (x j₂ : ℂ)
        = ∑ j₁ : J, ∑ j₂ : J, ∑ i : I,
            (D i j₁ : ℂ) * (x j₁ : ℂ) * ((D i j₂ : ℂ) * (x j₂ : ℂ)) := by
          refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
          simp only [cartan, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : I, ∑ j₁ : J, ∑ j₂ : J,
            (D i j₁ : ℂ) * (x j₁ : ℂ) * ((D i j₂ : ℂ) * (x j₂ : ℂ)) := by
          conv_lhs =>
            arg 2; ext j₁
            rw [Finset.sum_comm]
          rw [Finset.sum_comm]
      _ = ∑ i : I, degree D x i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [degree, sq, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
  have h1_sol : pRegSolutions G p 1 = Fintype.card G * pRegClassCount G p :=
    pRegSolutions_one G p
  have h1_trace : ∑ i : I, projDiag D i = (Fintype.card J : ℂ) := by
    have htr := Qmat_trace hρ p
    simp_rw [hQ_proj] at htr
    rw [htr, hcount_eq]
  have hcop_proj : Nat.Coprime (Fintype.card G) p → ∀ i : I, projDiag D i = 1 := by
    intro hcop i
    rw [← hQ_proj i, Qmat_eq_one_of_coprime hρ p hcop i i]
    simp
  exact ⟨hC_unit, hform, ⟨h0_sol, h0_cartan⟩, ⟨h1_sol, h1_trace, hcount_eq⟩, hcop_proj⟩
