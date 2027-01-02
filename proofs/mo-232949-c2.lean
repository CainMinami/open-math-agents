import OMAStatements.S_mo_232949_c2

open OMA.S_mo_232949_c2

namespace OMA.P_mo_232949_c2

open Ideal Polynomial

private lemma LocalCE_ext {k : Type} {a b : LocalCE k}
    (h1 : a.c = b.c) (h2 : a.x = b.x) (h3 : a.y = b.y) : a = b := by
  cases a; cases b; dsimp at h1 h2 h3; subst h1 h2 h3; rfl

private lemma LocalGor_ext {k : Type} {a b : LocalGor k}
    (h1 : a.c = b.c) (h2 : a.x = b.x) (h3 : a.y = b.y) (h4 : a.xy = b.xy) : a = b := by
  cases a; cases b; dsimp at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl

private lemma poly_natDegree_pos_of_irred {k : Type} [Field k] {p : Polynomial k}
    (hp : Irreducible p) : 1 ≤ p.natDegree := by
  by_contra h0
  have hd0 : p.natDegree = 0 := by omega
  have heq : p = Polynomial.C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
  have hc0 : p.coeff 0 ≠ 0 := fun hc => hp.ne_zero (by rw [heq, hc, map_zero])
  exact hp.not_isUnit (by rw [heq]; exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))

private lemma poly_isCoprime_of_irred_not_dvd {k : Type} [Field k] {p b : Polynomial k}
    (hp : Irreducible p) (hnd : ¬ p ∣ b) : IsCoprime p b := by
  classical
  let g := EuclideanDomain.gcd p b
  have hgp : g ∣ p := EuclideanDomain.gcd_dvd_left p b
  have hgb : g ∣ b := EuclideanDomain.gcd_dvd_right p b
  obtain ⟨u, hu⟩ := hgp
  rcases hp.isUnit_or_isUnit hu with hgu | huu
  · let c := EuclideanDomain.gcdA p b
    let d := EuclideanDomain.gcdB p b
    have hcd : g = p * c + b * d := EuclideanDomain.gcd_eq_gcd_ab p b
    obtain ⟨v, hv⟩ := hgu
    refine ⟨((v⁻¹ : (Polynomial k)ˣ) : Polynomial k) * c,
            ((v⁻¹ : (Polynomial k)ˣ) : Polynomial k) * d, ?_⟩
    calc ((v⁻¹ : (Polynomial k)ˣ) : Polynomial k) * c * p +
          ((v⁻¹ : (Polynomial k)ˣ) : Polynomial k) * d * b
        = ((v⁻¹ : (Polynomial k)ˣ) : Polynomial k) * (p * c + b * d) := by ring
      _ = ((v⁻¹ : (Polynomial k)ˣ) : Polynomial k) * g := by rw [← hcd]
      _ = ((v⁻¹ * v : (Polynomial k)ˣ) : Polynomial k) := by rw [← hv, Units.val_mul]
      _ = 1 := by simp
  · exfalso
    apply hnd
    have : p ∣ g := ⟨(huu.unit⁻¹ : (Polynomial k)ˣ), by
      rw [hu, mul_assoc]; simp⟩
    exact dvd_trans this hgb

/-! ### Part (1) & (2): Domains, all-ideal equivalence, and `InfIrred ⊥` -/

private lemma part1_domain (D : Type) [CommRing D] [IsDomain D] (a b : D)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal D) := by
  intro h
  have hmem : a * b ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
    ⟨Ideal.mem_span_singleton.mpr ⟨b, rfl⟩,
     Ideal.mem_span_singleton.mpr ⟨a, mul_comm a b⟩⟩
  rw [h, Ideal.mem_bot] at hmem
  exact mul_ne_zero ha hb hmem

private lemma part2_ideals (R : Type) [CommRing R] [Nontrivial R] :
    ZeroIrred R ↔ ∀ I J : Ideal R, I ≠ ⊥ → J ≠ ⊥ → I ⊓ J ≠ ⊥ := by
  constructor
  · intro h I J hI hJ hbot
    obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨b, hbJ, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
    refine h a b ha0 hb0 (le_bot_iff.mp ?_)
    calc Ideal.span {a} ⊓ Ideal.span {b}
        ≤ I ⊓ J := inf_le_inf (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))
                    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbJ))
      _ = ⊥ := hbot
  · intro h a b ha hb
    exact h _ _ (by intro h0; exact ha (Ideal.span_singleton_eq_bot.mp h0))
      (by intro h0; exact hb (Ideal.span_singleton_eq_bot.mp h0))

private lemma part1_infIrred (R : Type) [CommRing R] [Nontrivial R] :
    (∀ a b : R, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊓ Ideal.span {b} ≠ (⊥ : Ideal R)) ↔
      InfIrred (⊥ : Ideal R) := by
  change ZeroIrred R ↔ InfIrred (⊥ : Ideal R)
  rw [part2_ideals]; unfold InfIrred
  have hnotmax : ¬ IsMax (⊥ : Ideal R) := by
    intro h
    have : (⊤ : Ideal R) ≤ ⊥ := h bot_le
    exact bot_ne_top (le_antisymm bot_le this)
  constructor
  · intro h
    refine ⟨hnotmax, fun I J hIJ => ?_⟩
    by_contra hc
    push Not at hc
    exact h I J hc.1 hc.2 hIJ
  · rintro ⟨_, h⟩ I J hI hJ hIJ
    exact (h hIJ).elim hI hJ

/-! ### Part (3): Idempotents, prime zero-divisor ideal, and reduced rings -/

private lemma part3_idem (R : Type) [CommRing R] [Nontrivial R]
    (h : ZeroIrred R) (e : R) (he : e * e = e) : e = 0 ∨ e = 1 := by
  by_contra hc
  push Not at hc
  have h1e : 1 - e ≠ 0 := sub_ne_zero.mpr hc.2.symm
  refine h e (1 - e) hc.1 h1e ?_
  rw [eq_bot_iff]
  intro x hx
  rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
  obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hx
  rw [Ideal.mem_bot]
  have h1 : e * r * e = e * r := by
    calc e * r * e = r * (e * e) := by ring
      _ = e * r := by rw [he]; ring
  have h2 : e * r * e = 0 := by
    calc e * r * e = (1 - e) * s * e := by rw [hs]
      _ = s * (e - e * e) := by ring
      _ = 0 := by rw [he, sub_self, mul_zero]
  exact h1.symm.trans h2

private lemma part3_zd_prime (R : Type) [CommRing R] [Nontrivial R] (h : ZeroIrred R) :
    ∃ P : Ideal R, P.IsPrime ∧ ∀ x : R, x ∈ P ↔ ∃ c : R, c ≠ 0 ∧ c * x = 0 := by
  let P : Ideal R :=
    { carrier := {x : R | ∃ c : R, c ≠ 0 ∧ c * x = 0}
      zero_mem' := ⟨1, one_ne_zero, mul_zero 1⟩
      add_mem' := by
        rintro x y ⟨c₁, hc₁, hx⟩ ⟨c₂, hc₂, hy⟩
        have hne := h c₁ c₂ hc₁ hc₂
        obtain ⟨d, hd, hd0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
        rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hd
        obtain ⟨⟨r₁, rfl⟩, ⟨r₂, hr₂⟩⟩ := hd
        refine ⟨c₁ * r₁, hd0, ?_⟩
        calc c₁ * r₁ * (x + y) = r₁ * (c₁ * x) + c₁ * r₁ * y := by ring
          _ = r₁ * (c₁ * x) + r₂ * (c₂ * y) := by rw [hr₂]; ring
          _ = 0 := by rw [hx, hy]; ring
      smul_mem' := by
        rintro r x ⟨c, hc, hx⟩
        refine ⟨c, hc, ?_⟩
        change c * (r * x) = 0
        calc c * (r * x) = r * (c * x) := by ring
          _ = 0 := by rw [hx, mul_zero] }
  refine ⟨P, ?_, fun _ => Iff.rfl⟩
  refine ⟨?_, ?_⟩
  · intro htop
    have : (1 : R) ∈ P := by rw [htop]; trivial
    obtain ⟨c, hc, hc1⟩ := this
    exact hc (by simpa using hc1)
  · intro a b hab
    obtain ⟨c, hc, hcab⟩ := hab
    by_cases hca : c * a = 0
    · left; exact ⟨c, hc, hca⟩
    · right; exact ⟨c * a, hca, by rw [mul_assoc, hcab]⟩

private lemma part3_reduced (R : Type) [CommRing R] [Nontrivial R]
    (hred : IsReduced R) : ZeroIrred R ↔ IsDomain R := by
  constructor
  · intro h
    haveI : NoZeroDivisors R := ⟨fun {a b} hab => by
      by_contra hc
      push Not at hc
      have hne := h a b hc.1 hc.2
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
      obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hx
      have hsq : (a * r) ^ 2 = 0 := by
        calc (a * r) ^ 2 = (a * r) * (b * s) := by rw [sq, hs]
          _ = (a * b) * (r * s) := by ring
          _ = 0 := by rw [hab, zero_mul]
      exact hx0 (hred.eq_zero (a * r) ⟨2, hsq⟩)⟩
    exact IsDomain.mk
  · intro hd a b ha hb
    haveI : IsDomain R := hd
    exact part1_domain R a b ha hb

/-! ### Part (4): Artinian local rings (Bruns-Herzog Exercise 3.2.15) -/

private lemma mem_socle_iff {R : Type} [CommRing R] [IsLocalRing R] (x : R) :
    x ∈ socle R ↔ ∀ m ∈ IsLocalRing.maximalIdeal R, m * x = 0 := by
  change x ∈ (⊥ : Ideal R).colon (IsLocalRing.maximalIdeal R : Set R) ↔ _
  simp only [Submodule.mem_colon, SetLike.mem_coe, Submodule.mem_bot, smul_eq_mul]
  constructor
  · intro h m hm; rw [mul_comm]; exact h m hm
  · intro h m hm; rw [mul_comm]; exact h m hm

private lemma socle_essential {R : Type} [CommRing R] [IsLocalRing R] [IsArtinianRing R]
    (I : Ideal R) (hI : I ≠ ⊥) : I ⊓ socle R ≠ ⊥ := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hjac : Ideal.jacobson (⊥ : Ideal R) = 𝔪 :=
    IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top
  have hnil : IsNilpotent (𝔪 : Ideal R) := by
    rw [← hjac]; exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨n, hn⟩ := hnil
  have hex : ∃ k : ℕ, 𝔪 ^ k * I = ⊥ :=
    ⟨n, le_bot_iff.mp (calc 𝔪 ^ n * I ≤ 𝔪 ^ n := Ideal.mul_le_left
      _ = ⊥ := hn)⟩
  classical
  let k := Nat.find hex
  have hk_spec : 𝔪 ^ k * I = ⊥ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, pow_zero, Ideal.one_eq_top, top_mul] at hk_spec
    exact hI hk_spec
  have hprev : 𝔪 ^ (k - 1) * I ≠ ⊥ := Nat.find_min hex (by omega)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hprev
  intro hbot
  refine hx0 (by
    have hmem : x ∈ I ⊓ socle R := by
      refine ⟨Ideal.mul_le_right hx, (mem_socle_iff x).mpr fun m hm => ?_⟩
      have hmx : m * x ∈ 𝔪 ^ k * I := by
        rw [show k = (k - 1) + 1 by omega, pow_succ', mul_assoc]
        exact Ideal.mul_mem_mul hm hx
      rwa [hk_spec, Ideal.mem_bot] at hmx
    rwa [hbot, Ideal.mem_bot] at hmem)

private lemma socle_principal_implies_le {R : Type} [CommRing R] [IsLocalRing R]
    [IsArtinianRing R] {s : R} (hs0 : s ≠ 0) (hs : socle R = Ideal.span {s})
    (I : Ideal R) (hI : I ≠ ⊥) : Ideal.span {s} ≤ I := by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (socle_essential I hI)
  rw [Ideal.mem_inf, hs, Ideal.mem_span_singleton] at hx
  obtain ⟨hxI, r, rfl⟩ := hx
  have hru : IsUnit r := by
    by_contra hnu
    have hrm : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have hsm : s ∈ socle R := by rw [hs]; exact Ideal.mem_span_singleton_self s
    have hzero : r * s = 0 := (mem_socle_iff s).mp hsm r hrm
    exact hx0 (by rw [mul_comm]; exact hzero)
  obtain ⟨u, rfl⟩ := hru
  rw [Ideal.span_singleton_le_iff_mem]
  have : s = ((u⁻¹ : Rˣ) : R) * (s * (u : R)) := by
    calc s = ((u⁻¹ * u : Rˣ) : R) * s := by simp
      _ = ((u⁻¹ : Rˣ) : R) * (u : R) * s := by rw [Units.val_mul]
      _ = ((u⁻¹ : Rˣ) : R) * (s * (u : R)) := by ring
  rw [this]
  exact I.mul_mem_left _ hxI

private lemma part4_artinian (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] :
    (ZeroIrred R ↔ ∃ s : R, s ≠ 0 ∧ socle R = Ideal.span {s}) ∧
    (ZeroIrred R ↔ ∃ S : Ideal R, S ≠ ⊥ ∧ ∀ I : Ideal R, I ≠ ⊥ → S ≤ I) ∧
    (ZeroIrred R → ∀ x ∈ socle R, ∀ y ∈ socle R, x ≠ 0 → y ≠ 0 →
      ∃ u : Rˣ, x = (u : R) * y) := by
  have hsoc_iff : ZeroIrred R ↔ ∃ s : R, s ≠ 0 ∧ socle R = Ideal.span {s} := by
    constructor
    · intro h
      have hne : socle R ≠ ⊥ := fun hb => by
        have := socle_essential (⊤ : Ideal R) top_ne_bot
        rw [top_inf_eq] at this; exact this hb
      obtain ⟨s, hs, hs0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      refine ⟨s, hs0, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hs))⟩
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0; exact Ideal.zero_mem _
      · obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h x s hx0 hs0)
        rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hy
        obtain ⟨⟨r, rfl⟩, ⟨t, ht⟩⟩ := hy
        have hru : IsUnit r := by
          by_contra hnu
          have hrm := (IsLocalRing.mem_maximalIdeal _).mpr hnu
          exact hy0 (by rw [mul_comm]; exact (mem_socle_iff x).mp hx r hrm)
        obtain ⟨u, rfl⟩ := hru
        rw [Ideal.mem_span_singleton]
        refine ⟨(u⁻¹ : Rˣ) * t, ?_⟩
        calc x = ((u⁻¹ * u : Rˣ) : R) * x := by simp
          _ = ((u⁻¹ : Rˣ) : R) * (x * (u : R)) := by rw [Units.val_mul]; ring
          _ = ((u⁻¹ : Rˣ) : R) * (s * t) := by rw [ht]
          _ = s * (((u⁻¹ : Rˣ) : R) * t) := by ring
    · rintro ⟨s, hs0, hs⟩
      rw [part2_ideals]
      intro I J hI hJ hbot
      have hleI := socle_principal_implies_le hs0 hs I hI
      have hleJ := socle_principal_implies_le hs0 hs J hJ
      have hsI : s ∈ I ⊓ J := ⟨hleI (Ideal.mem_span_singleton_self s),
        hleJ (Ideal.mem_span_singleton_self s)⟩
      rw [hbot, Ideal.mem_bot] at hsI
      exact hs0 hsI
  have hmono_iff : ZeroIrred R ↔ ∃ S : Ideal R, S ≠ ⊥ ∧ ∀ I : Ideal R, I ≠ ⊥ → S ≤ I := by
    constructor
    · intro h
      obtain ⟨s, hs0, hs⟩ := hsoc_iff.mp h
      refine ⟨Ideal.span {s}, by intro hb; exact hs0 (Ideal.span_singleton_eq_bot.mp hb),
        fun I hI => socle_principal_implies_le hs0 hs I hI⟩
    · rintro ⟨S, hS0, hS⟩
      rw [part2_ideals]
      intro I J hI hJ hbot
      exact hS0 (le_bot_iff.mp (calc S ≤ I ⊓ J := le_inf (hS I hI) (hS J hJ)
        _ = ⊥ := hbot))
  have hunit : ZeroIrred R → ∀ x ∈ socle R, ∀ y ∈ socle R, x ≠ 0 → y ≠ 0 →
      ∃ u : Rˣ, x = (u : R) * y := by
    intro h x hx y hy hx0 hy0
    obtain ⟨s, hs0, hs⟩ := hsoc_iff.mp h
    rw [hs, Ideal.mem_span_singleton] at hx hy
    obtain ⟨r₁, rfl⟩ := hx
    obtain ⟨r₂, rfl⟩ := hy
    have hsm : s ∈ socle R := by rw [hs]; exact Ideal.mem_span_singleton_self s
    have hu1 : IsUnit r₁ := by
      by_contra hnu
      exact hx0 (by rw [mul_comm]; exact (mem_socle_iff s).mp hsm r₁ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    have hu2 : IsUnit r₂ := by
      by_contra hnu
      exact hy0 (by rw [mul_comm]; exact (mem_socle_iff s).mp hsm r₂ ((IsLocalRing.mem_maximalIdeal _).mpr hnu))
    obtain ⟨u₁, rfl⟩ := hu1
    obtain ⟨u₂, rfl⟩ := hu2
    refine ⟨u₁ * u₂⁻¹, ?_⟩
    simp only [Units.val_mul]
    calc s * (u₁ : R) = (u₁ : R) * (((u₂⁻¹ * u₂ : Rˣ) : R) * s) := by simp; ring
      _ = (u₁ : R) * (((u₂⁻¹ : Rˣ) : R) * (u₂ : R) * s) := by rw [Units.val_mul]
      _ = (u₁ : R) * ((u₂⁻¹ : Rˣ) : R) * (s * (u₂ : R)) := by ring
  exact ⟨hsoc_iff, hmono_iff, hunit⟩

/-! ### Part (4b): Finite-dimensional local `k`-algebras (Gorenstein & Frobenius) -/

private lemma part4b_frob (k R : Type) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [FiniteDimensional k R] :
    (ZeroIrred R ↔ ∀ I : Ideal R, I.annihilator.annihilator = I) ∧
    (ZeroIrred R ↔ ∃ φ : R →ₗ[k] k, ∀ r : R, r ≠ 0 → ∃ x : R, φ (r * x) ≠ 0) := by
  haveI : IsArtinianRing R := IsArtinianRing.of_finite k R
  have hz_to_frob : ZeroIrred R → ∃ φ : R →ₗ[k] k, ∀ r : R, r ≠ 0 → ∃ x : R, φ (r * x) ≠ 0 := by
    intro h
    obtain ⟨s, hs0, hs⟩ := (part4_artinian R).1.mp h
    have hφ_ex : ∃ φ : R →ₗ[k] k, φ s ≠ 0 := by
      let f₀ : Submodule.span k ({s} : Set R) →ₗ[k] k :=
        (LinearEquiv.toSpanNonzeroSingleton k R s hs0).symm.toLinearMap
      obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f₀
      refine ⟨φ, ?_⟩
      have hmem : s ∈ Submodule.span k ({s} : Set R) := Submodule.mem_span_singleton_self s
      have hev := congrArg (fun g : Submodule.span k ({s} : Set R) →ₗ[k] k => g ⟨s, hmem⟩) hφ
      have h1 : f₀ ⟨s, hmem⟩ = 1 := by
        apply (LinearEquiv.toSpanNonzeroSingleton k R s hs0).symm_apply_eq.mpr
        ext
        simp [LinearEquiv.toSpanNonzeroSingleton_apply]
      have : φ s = 1 := by simpa [LinearMap.comp_apply, Submodule.subtype_apply, h1] using hev
      rw [this]; exact one_ne_zero
    obtain ⟨φ, hφ⟩ := hφ_ex
    refine ⟨φ, fun r hr => ?_⟩
    have hle := socle_principal_implies_le hs0 hs (Ideal.span {r})
      (fun hb => hr (Ideal.span_singleton_eq_bot.mp hb))
    have hsr : s ∈ Ideal.span {r} := hle (Ideal.mem_span_singleton_self s)
    obtain ⟨x, hx⟩ := Ideal.mem_span_singleton.mp hsr
    exact ⟨x, by rwa [← hx]⟩
  have hfrob_to_ann : (∃ φ : R →ₗ[k] k, ∀ r : R, r ≠ 0 → ∃ x : R, φ (r * x) ≠ 0) →
      ∀ I : Ideal R, I.annihilator.annihilator = I := by
    rintro ⟨φ, hφ⟩ I
    let Φ : R →ₗ[k] (R →ₗ[k] k) :=
      { toFun := fun r =>
          { toFun := fun x => φ (r * x)
            map_add' := fun x y => by rw [mul_add, map_add]
            map_smul' := fun c x => by
              simp only [RingHom.id_apply, mul_smul_comm, map_smul] }
        map_add' := fun r₁ r₂ => by ext x; simp [add_mul, map_add]
        map_smul' := fun c r => by ext x; simp [smul_mul_assoc, map_smul] }
    have hΦ_inj : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      intro r hr
      by_contra hr0
      obtain ⟨x, hx⟩ := hφ r hr0
      exact hx (by simpa [Φ] using congrArg (fun f : R →ₗ[k] k => f x) hr)
    have hfr_eq : Module.finrank k R = Module.finrank k (R →ₗ[k] k) :=
      (Subspace.dual_finrank_eq (K := k) (V := R)).symm
    have hΦ_bij : Function.Bijective Φ :=
      ⟨hΦ_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr_eq).mp hΦ_inj⟩
    let eΦ : R ≃ₗ[k] (R →ₗ[k] k) := LinearEquiv.ofBijective Φ hΦ_bij
    have hann_dim : ∀ J : Ideal R,
        Module.finrank k (J.annihilator.restrictScalars k) =
          Module.finrank k R - Module.finrank k (J.restrictScalars k) := by
      intro J
      have hmap : (J.annihilator.restrictScalars k).map (eΦ : R →ₗ[k] (R →ₗ[k] k)) =
          (J.restrictScalars k).dualAnnihilator := by
        ext ψ
        constructor
        · rintro ⟨r, hr, rfl⟩
          rw [Submodule.mem_dualAnnihilator]
          intro x hx
          have hrx : r * x = 0 := Submodule.mem_annihilator.mp hr x hx
          change φ (r * x) = 0
          rw [hrx, map_zero]
        · intro hψ
          refine ⟨eΦ.symm ψ, ?_, by simp⟩
          change eΦ.symm ψ ∈ J.annihilator
          rw [Submodule.mem_annihilator]
          intro x hx
          by_contra hne
          obtain ⟨y, hy⟩ := hφ (eΦ.symm ψ * x) hne
          have hmem : x * y ∈ J := J.mul_mem_right y hx
          have h0 : ψ (x * y) = 0 := (Submodule.mem_dualAnnihilator _).mp hψ (x * y) hmem
          have heq : ψ (x * y) = φ (eΦ.symm ψ * x * y) := by
            have happ : eΦ (eΦ.symm ψ) (x * y) = ψ (x * y) :=
              congrArg (fun f : R →ₗ[k] k => f (x * y)) (eΦ.apply_symm_apply ψ)
            change φ (eΦ.symm ψ * (x * y)) = ψ (x * y) at happ
            rw [← mul_assoc] at happ; exact happ.symm
          exact hy (heq.symm.trans h0)
      have h1 : Module.finrank k (J.annihilator.restrictScalars k) =
          Module.finrank k (J.restrictScalars k).dualAnnihilator := by
        rw [← hmap]
        exact (LinearEquiv.finrank_map_eq eΦ (J.annihilator.restrictScalars k)).symm
      have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (J.restrictScalars k)
      omega
    have hle_R : Module.finrank k (I.restrictScalars k) ≤ Module.finrank k R :=
      Submodule.finrank_le _
    have hdim_eq : Module.finrank k (I.annihilator.annihilator.restrictScalars k) =
        Module.finrank k (I.restrictScalars k) := by
      rw [hann_dim I.annihilator, hann_dim I]; omega
    have hle : I.restrictScalars k ≤ I.annihilator.annihilator.restrictScalars k := by
      intro x hx
      change x ∈ I.annihilator.annihilator
      rw [Submodule.mem_annihilator]
      intro r hr
      change x * r = 0
      rw [mul_comm]; exact Submodule.mem_annihilator.mp hr x hx
    have heq_sub := Submodule.eq_of_le_of_finrank_eq hle hdim_eq.symm
    ext x
    exact (congrArg (x ∈ ·) heq_sub.symm).to_iff
  have hann_to_z : (∀ I : Ideal R, I.annihilator.annihilator = I) → ZeroIrred R := by
    intro hann
    rw [part2_ideals]
    intro I J hI hJ hIJ
    have hsup_ann : (I.annihilator ⊔ J.annihilator).annihilator = ⊥ := by
      have : (I.annihilator ⊔ J.annihilator).annihilator =
          I.annihilator.annihilator ⊓ J.annihilator.annihilator := by
        ext x
        simp only [Submodule.mem_annihilator, Ideal.mem_inf, Submodule.mem_sup, smul_eq_mul]
        constructor
        · intro hx
          exact ⟨fun a ha => hx a ⟨a, ha, 0, fun _ _ => zero_mul _, add_zero a⟩,
                 fun b hb => hx b ⟨0, fun _ _ => zero_mul _, b, hb, zero_add b⟩⟩
        · rintro ⟨hx1, hx2⟩ z ⟨a, ha, b, hb, rfl⟩
          rw [mul_add, hx1 a ha, hx2 b hb, add_zero]
      rw [this, hann I, hann J, hIJ]
    have hsup_top : I.annihilator ⊔ J.annihilator = ⊤ := by
      rw [← hann (I.annihilator ⊔ J.annihilator), hsup_ann, Submodule.annihilator_bot]
    by_cases h1 : I.annihilator = ⊤
    · rw [← hann I, h1, Submodule.annihilator_top] at hI
      exact hI (by ext x; simp only [Module.mem_annihilator, smul_eq_mul, Ideal.mem_bot]; exact ⟨fun hx => by simpa using hx 1, fun hx m => by rw [hx, zero_mul]⟩)
    · by_cases h2 : J.annihilator = ⊤
      · rw [← hann J, h2, Submodule.annihilator_top] at hJ
        exact hJ (by ext x; simp only [Module.mem_annihilator, smul_eq_mul, Ideal.mem_bot]; exact ⟨fun hx => by simpa using hx 1, fun hx m => by rw [hx, zero_mul]⟩)
      · have hle1 : I.annihilator ≤ IsLocalRing.maximalIdeal R :=
          IsLocalRing.le_maximalIdeal h1
        have hle2 : J.annihilator ≤ IsLocalRing.maximalIdeal R :=
          IsLocalRing.le_maximalIdeal h2
        have htop_le : (⊤ : Ideal R) ≤ IsLocalRing.maximalIdeal R := by
          rw [← hsup_top]; exact sup_le hle1 hle2
        exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp htop_le)
  exact ⟨⟨fun h => hfrob_to_ann (hz_to_frob h), hann_to_z⟩,
         ⟨hz_to_frob, fun hf => hann_to_z (hfrob_to_ann hf)⟩⟩

/-! ### Part (5): Classifications for `ZMod n` and `k[X] ⧸ ⟨f⟩` -/

private lemma part5_zmod (n : ℕ) : ZeroIrred (ZMod n) ↔ n = 0 ∨ n = 1 ∨ IsPrimePow n := by
  by_cases h0 : n = 0
  · subst h0; simp only [true_or, iff_true]; exact part1_domain (ZMod 0)
  by_cases h1 : n = 1
  · subst h1; simp only [true_or, or_true, iff_true]
    intro a b ha; exact absurd (Subsingleton.elim a 0) ha
  simp only [h0, h1, false_or]
  have hn2 : 2 ≤ n := by omega
  haveI : NeZero n := ⟨h0⟩
  constructor
  · intro h
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    let a := padicValNat p n
    have ha_pos : 1 ≤ a := by
      haveI : Fact p.Prime := ⟨hp⟩
      exact one_le_padicValNat_of_dvd (n := n) h0 hpn
    have hpa_dvd : p ^ a ∣ n := pow_padicValNat_dvd
    obtain ⟨b, hb⟩ := hpa_dvd
    have hp_ndvd_b : ¬ p ∣ b := by
      intro hpb
      have hpa1 : p ^ (a + 1) ∣ n := by rw [hb, pow_succ]; exact mul_dvd_mul_left _ hpb
      haveI : Fact p.Prime := ⟨hp⟩
      have hle : a + 1 ≤ a := (padicValNat_dvd_iff_le h0).mp hpa1
      omega
    by_cases hb1 : b = 1
    · rw [hb, hb1, mul_one]
      exact hp.isPrimePow.pow (by omega)
    · exfalso
      have hcop : Nat.Coprime (p ^ a) b :=
        (hp.coprime_iff_not_dvd.mpr hp_ndvd_b).pow_left a
      have hpa0 : ((p ^ a : ℕ) : ZMod n) ≠ 0 := by
        intro hz
        have hd : n ∣ p ^ a := (ZMod.natCast_eq_zero_iff (p ^ a) n).mp hz
        have hpos : 0 < p ^ a := pow_pos hp.pos a
        have hb_pos : 0 < b := by
          by_contra hzb; push Not at hzb; have : b = 0 := by omega
          rw [this, mul_zero] at hb; exact h0 hb
        have hle := Nat.le_of_dvd hpos hd
        rw [hb] at hle
        have : b ≤ 1 := by nlinarith
        omega
      have hb0 : ((b : ℕ) : ZMod n) ≠ 0 := by
        intro hz
        have hd : n ∣ b := (ZMod.natCast_eq_zero_iff b n).mp hz
        have hpos : 0 < b := by
          by_contra hzb; push Not at hzb; have : b = 0 := by omega
          rw [this, mul_zero] at hb; exact h0 hb
        have hle := Nat.le_of_dvd hpos hd
        rw [hb] at hle
        have hpa2 : 2 ≤ p ^ a := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha_pos
        nlinarith
      refine h ((p ^ a : ℕ) : ZMod n) ((b : ℕ) : ZMod n) hpa0 hb0 ?_
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
      obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hx
      rw [Ideal.mem_bot]
      have hd1 : p ^ a ∣ (((p ^ a : ℕ) : ZMod n) * r).val := by
        have hcast : ((p ^ a : ℕ) : ZMod n) * r = ((p ^ a * r.val : ℕ) : ZMod n) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (by rw [hb]; exact dvd_mul_right _ _)).mpr (dvd_mul_right _ _)
      have hd2 : b ∣ (((p ^ a : ℕ) : ZMod n) * r).val := by
        rw [hs]
        have hcast : ((b : ℕ) : ZMod n) * s = ((b * s.val : ℕ) : ZMod n) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [hcast, ZMod.val_natCast]
        exact (Nat.dvd_mod_iff (by rw [hb]; exact dvd_mul_left _ _)).mpr (dvd_mul_right _ _)
      have hdn : n ∣ (((p ^ a : ℕ) : ZMod n) * r).val := by
        have hmul : p ^ a * b ∣ (((p ^ a : ℕ) : ZMod n) * r).val :=
          hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
        rwa [← hb] at hmul
      have hlt : (((p ^ a : ℕ) : ZMod n) * r).val < n := ZMod.val_lt _
      have hv0 : (((p ^ a : ℕ) : ZMod n) * r).val = 0 :=
        Nat.eq_zero_of_dvd_of_lt hdn hlt
      rw [← ZMod.natCast_zmod_val (((p ^ a : ℕ) : ZMod n) * r), hv0, Nat.cast_zero]
  · intro hpp
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    let s : ZMod (p ^ k) := ((p ^ (k - 1) : ℕ) : ZMod (p ^ k))
    have hs0 : s ≠ 0 := by
      intro hz
      have hd : p ^ k ∣ p ^ (k - 1) := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hle := Nat.le_of_dvd (pow_pos hp.pos _) hd
      have hlt : p ^ (k - 1) < p ^ k := Nat.pow_lt_pow_right hp.one_lt (by omega)
      omega
    have hmem_s : ∀ a : ZMod (p ^ k), a ≠ 0 → s ∈ Ideal.span {a} := by
      intro a ha
      have hndvd : ¬ p ^ k ∣ a.val := by
        intro hd
        haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        exact ha (by rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff _ _).mpr hd])
      let d := Nat.gcd a.val (p ^ k)
      have hd_dvd : d ∣ p ^ k := Nat.gcd_dvd_right _ _
      obtain ⟨r, hr_le, hr_eq⟩ := (Nat.dvd_prime_pow hp).mp hd_dvd
      have hr_lt : r < k := by
        by_contra hge
        have hrk : r = k := by omega
        have hd_a : d ∣ a.val := Nat.gcd_dvd_left _ _
        rw [hr_eq, hrk] at hd_a
        exact hndvd hd_a
      have hd_dvd_s : d ∣ p ^ (k - 1) := by
        rw [hr_eq]; exact Nat.pow_dvd_pow p (by omega)
      obtain ⟨q, hq⟩ := hd_dvd_s
      have hbez : (d : ℤ) = (a.val : ℤ) * Nat.gcdA a.val (p ^ k) +
          ((p ^ k : ℕ) : ℤ) * Nat.gcdB a.val (p ^ k) := Nat.gcd_eq_gcd_ab a.val (p ^ k)
      have hd_cast : (d : ZMod (p ^ k)) = a * (Nat.gcdA a.val (p ^ k) : ZMod (p ^ k)) := by
        haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
        have hz := congrArg (fun z : ℤ => (z : ZMod (p ^ k))) hbez
        simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self,
          zero_mul, add_zero, ZMod.natCast_zmod_val] at hz
        exact hz
      rw [Ideal.mem_span_singleton]
      refine ⟨(Nat.gcdA a.val (p ^ k) : ZMod (p ^ k)) * (q : ZMod (p ^ k)), ?_⟩
      show ((p ^ (k - 1) : ℕ) : ZMod (p ^ k)) = _
      rw [hq, Nat.cast_mul, hd_cast, mul_assoc]
    intro a b ha hb hbot
    have hsm : s ∈ Ideal.span {a} ⊓ Ideal.span {b} := ⟨hmem_s a ha, hmem_s b hb⟩
    rw [hbot, Ideal.mem_bot] at hsm
    exact hs0 hsm

private lemma part5_poly (k : Type) [Field k] (f : Polynomial k) :
    ZeroIrred (Polynomial k ⧸ Ideal.span {f}) ↔
      f = 0 ∨ IsUnit f ∨ ∃ (p : Polynomial k) (m : ℕ),
        Irreducible p ∧ 1 ≤ m ∧ Associated (p ^ m) f := by
  by_cases hf0 : f = 0
  · subst hf0
    simp only [true_or, iff_true]
    haveI : IsDomain (Polynomial k ⧸ Ideal.span ({0} : Set (Polynomial k))) := by
      have hnt : Nontrivial (Polynomial k ⧸ Ideal.span ({0} : Set (Polynomial k))) :=
        ⟨⟨0, 1, fun h => (zero_ne_one : (0 : Polynomial k) ≠ 1) (by
          have h1 := Ideal.Quotient.eq_zero_iff_mem.mp h.symm
          have h10 : (1 : Polynomial k) = 0 := by simpa [Ideal.mem_span_singleton] using h1
          exact h10.symm)⟩⟩
      haveI : NoZeroDivisors (Polynomial k ⧸ Ideal.span ({0} : Set (Polynomial k))) :=
        ⟨fun {a b} hab => by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
          have hpq : p * q = 0 := by
            have h0 : Ideal.Quotient.mk (Ideal.span ({0} : Set (Polynomial k))) (p * q) = 0 := by
              rw [map_mul]; exact hab
            have := Ideal.Quotient.eq_zero_iff_mem.mp h0
            simpa [Ideal.mem_span_singleton] using this
          rcases mul_eq_zero.mp hpq with rfl | rfl
          · left; exact map_zero _
          · right; exact map_zero _⟩
      exact IsDomain.mk
    exact part1_domain _
  by_cases hfu : IsUnit f
  · simp only [hf0, hfu, true_or, or_true, iff_true]
    have htop : Ideal.span ({f} : Set (Polynomial k)) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hfu
    haveI : Subsingleton (Polynomial k ⧸ Ideal.span {f}) := by
      rw [htop]; infer_instance
    intro a b ha; exact absurd (Subsingleton.elim a 0) ha
  simp only [hf0, hfu, false_or]
  let mkQ : Polynomial k →+* Polynomial k ⧸ Ideal.span {f} := Ideal.Quotient.mk _
  constructor
  · intro h
    obtain ⟨p, hp, hpf⟩ := WfDvdMonoid.exists_irreducible_factor hfu hf0
    have hex_max : ∃ m : ℕ, 1 ≤ m ∧ p ^ m ∣ f ∧ ¬ p ^ (m + 1) ∣ f := by
      have hpos : ∀ m : ℕ, p ^ m ∣ f → m ≤ f.natDegree := by
        intro m hm
        have hle := Polynomial.natDegree_le_of_dvd hm hf0
        rw [Polynomial.natDegree_pow] at hle
        have hdp : 1 ≤ p.natDegree := poly_natDegree_pos_of_irred hp
        nlinarith
      classical
      have hne : ∃ m : ℕ, ¬ p ^ (m + 1) ∣ f := ⟨f.natDegree, fun hd => by
        have := hpos (f.natDegree + 1) hd; omega⟩
      let m := Nat.find hne
      have hm_not : ¬ p ^ (m + 1) ∣ f := Nat.find_spec hne
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have : m = 0 := by omega
        rw [this] at hm_not
        exact hm_not (by simpa using hpf)
      have hm_dvd : p ^ m ∣ f := by
        by_contra hnd
        exact Nat.find_min hne (show m - 1 < m by omega) (by
          rwa [show m - 1 + 1 = m by omega])
      exact ⟨m, hm_pos, hm_dvd, hm_not⟩
    obtain ⟨m, hm1, hpmf, hpm1_not⟩ := hex_max
    obtain ⟨b, hb⟩ := hpmf
    have hp_ndvd_b : ¬ p ∣ b := fun hpb =>
      hpm1_not (by rw [hb, pow_succ]; exact mul_dvd_mul_left _ hpb)
    by_cases hbu : IsUnit b
    · exact ⟨p, m, hp, hm1, ⟨hbu.unit, hb.symm⟩⟩
    · exfalso
      have hcop : IsCoprime (p ^ m) b :=
        (poly_isCoprime_of_irred_not_dvd hp hp_ndvd_b).pow_left
      have hpa0 : mkQ (p ^ m) ≠ 0 := by
        intro hz
        have hd : f ∣ p ^ m := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        obtain ⟨c, hc⟩ := hd
        have : p ^ m * (b * c) = p ^ m * 1 := by
          calc p ^ m * (b * c) = (p ^ m * b) * c := by ring
            _ = f * c := by rw [← hb]
            _ = p ^ m * 1 := by rw [← hc, mul_one]
        have hbc1 : b * c = 1 := mul_left_cancel₀ (pow_ne_zero m hp.ne_zero) this
        exact hbu (isUnit_iff_exists_inv.mpr ⟨c, hbc1⟩)
      have hb0 : mkQ b ≠ 0 := by
        intro hz
        have hd : f ∣ b := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
        have hpm_d : p ^ m ∣ f := ⟨b, hb⟩
        have : p ∣ b := dvd_trans (dvd_pow_self p (by omega)) (dvd_trans hpm_d hd)
        exact hp_ndvd_b this
      refine h (mkQ (p ^ m)) (mkQ b) hpa0 hb0 ?_
      rw [eq_bot_iff]
      intro x hx
      rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
      obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hx
      obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective r
      obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective s
      rw [Ideal.mem_bot]
      have hsub : f ∣ p ^ m * r' - b * s' := by
        apply Ideal.mem_span_singleton.mp
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        change mkQ (p ^ m * r' - b * s') = 0
        rw [map_sub, map_mul, map_mul, sub_eq_zero]
        exact hs
      have hbr : b ∣ p ^ m * r' := by
        have h1 : b ∣ p ^ m * r' - b * s' := (hb ▸ dvd_mul_left b (p ^ m)).trans hsub
        have := dvd_add h1 (dvd_mul_right b s')
        simpa using this
      have hb_dvd_r : b ∣ r' := hcop.symm.dvd_of_dvd_mul_left hbr
      have hf_dvd : f ∣ p ^ m * r' := by rw [hb]; exact mul_dvd_mul_left _ hb_dvd_r
      change mkQ (p ^ m) * mkQ r' = 0
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hf_dvd
  · rintro ⟨p, m, hp, hm1, hassoc⟩
    obtain ⟨u, hu⟩ := hassoc
    have hs0 : mkQ (p ^ (m - 1)) ≠ 0 := by
      intro hz
      have hd : f ∣ p ^ (m - 1) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
      have hpm_dvd : p ^ m ∣ p ^ (m - 1) := (hu ▸ dvd_mul_right _ _).trans hd
      have hle := Polynomial.natDegree_le_of_dvd hpm_dvd (pow_ne_zero _ hp.ne_zero)
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hle
      have hdp : 1 ≤ p.natDegree := poly_natDegree_pos_of_irred hp
      have hlt : (m - 1) * p.natDegree < m * p.natDegree :=
        Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      omega
    have hmem_s : ∀ a : Polynomial k ⧸ Ideal.span {f}, a ≠ 0 →
        mkQ (p ^ (m - 1)) ∈ Ideal.span {a} := by
      intro a ha
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective a
      have hnd : ¬ p ^ m ∣ g := by
        intro hd
        refine ha (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ?_))
        rw [← hu]
        obtain ⟨c, hc⟩ := hd
        exact ⟨((u⁻¹ : (Polynomial k)ˣ) : Polynomial k) * c, by
          calc g = p ^ m * c := hc
            _ = p ^ m * ((u * u⁻¹ : (Polynomial k)ˣ) : Polynomial k) * c := by simp
            _ = p ^ m * (u : Polynomial k) * (((u⁻¹ : (Polynomial k)ˣ) : Polynomial k) * c) := by
                rw [Units.val_mul]; ring⟩
      have hex_r : ∃ r < m, p ^ r ∣ g ∧ ¬ p ^ (r + 1) ∣ g := by
        classical
        have hne : ∃ r : ℕ, ¬ p ^ (r + 1) ∣ g := ⟨m - 1, by
          rwa [show m - 1 + 1 = m by omega]⟩
        let r := Nat.find hne
        have hr_lt : r < m := by
          have := Nat.find_min' hne (show ¬ p ^ ((m - 1) + 1) ∣ g by
            rwa [show m - 1 + 1 = m by omega])
          omega
        have hr_dvd : p ^ r ∣ g := by
          by_cases hr0 : r = 0
          · simp [hr0]
          · by_contra hnd'
            exact Nat.find_min hne (show r - 1 < r by omega) (by
              rwa [show r - 1 + 1 = r by omega])
        exact ⟨r, hr_lt, hr_dvd, Nat.find_spec hne⟩
      obtain ⟨r, hr_lt, hrg, hr1_not⟩ := hex_r
      obtain ⟨w, hw⟩ := hrg
      have hp_ndvd_w : ¬ p ∣ w := fun hpw =>
        hr1_not (by rw [hw, pow_succ]; exact mul_dvd_mul_left _ hpw)
      have hcop : IsCoprime (p ^ (m - r)) w :=
        (poly_isCoprime_of_irred_not_dvd hp hp_ndvd_w).pow_left
      obtain ⟨c, d, hcd⟩ := hcop
      have hpr_mul : p ^ r = c * p ^ m + d * g := by
        calc p ^ r = (c * p ^ (m - r) + d * w) * p ^ r := by rw [hcd, one_mul]
          _ = c * (p ^ (m - r) * p ^ r) + d * (p ^ r * w) := by ring
          _ = c * p ^ m + d * g := by rw [← pow_add, Nat.sub_add_cancel (by omega), ← hw]
      have hdiv_s : p ^ r ∣ p ^ (m - 1) := pow_dvd_pow p (by omega)
      obtain ⟨q, hq⟩ := hdiv_s
      rw [Ideal.mem_span_singleton]
      refine ⟨mkQ (d * q), ?_⟩
      have hf_zero : mkQ (p ^ m) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr
          ⟨(u⁻¹ : (Polynomial k)ˣ), by rw [← hu]; simp [mul_assoc]⟩)
      rw [hq, map_mul, hpr_mul, map_add, map_mul, map_mul, hf_zero, mul_zero, zero_add, map_mul]
      change mkQ d * mkQ g * mkQ q = mkQ g * (mkQ d * mkQ q)
      ring
    intro a b ha hb hbot
    have hsm : mkQ (p ^ (m - 1)) ∈ Ideal.span {a} ⊓ Ideal.span {b} :=
      ⟨hmem_s a ha, hmem_s b hb⟩
    rw [hbot, Ideal.mem_bot] at hsm
    exact hs0 hsm

/-! ### Part (6): Separating examples `LocalCE k` and `LocalGor k` -/

private lemma localCE_props (k : Type) [Field k] :
    IsLocalRing (LocalCE k) ∧ IsArtinianRing (LocalCE k) ∧
    (∀ e : LocalCE k, e * e = e → e = 0 ∨ e = 1) ∧ ¬ ZeroIrred (LocalCE k) := by
  have hisUnit : ∀ a : LocalCE k, IsUnit a ↔ a.c ≠ 0 := by
    intro a
    constructor
    · rintro ⟨u, rfl⟩ hc
      have h1 := congrArg LocalCE.c u.val_inv
      have h0 : (u.val * u.inv).c = u.val.c * u.inv.c := rfl
      rw [h0, hc, zero_mul] at h1
      exact zero_ne_one h1
    · intro hc
      refine isUnit_iff_exists_inv.mpr ⟨⟨a.c⁻¹, -(a.c⁻¹ * a.x * a.c⁻¹), -(a.c⁻¹ * a.y * a.c⁻¹)⟩, ?_⟩
      cases a with | mk c x y =>
      apply LocalCE_ext
      · change c * c⁻¹ = 1; exact mul_inv_cancel₀ hc
      · change c * -(c⁻¹ * x * c⁻¹) + x * c⁻¹ = 0; field_simp [hc]; ring
      · change c * -(c⁻¹ * y * c⁻¹) + y * c⁻¹ = 0; field_simp [hc]; ring
  have hnt : Nontrivial (LocalCE k) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg LocalCE.c h)⟩⟩
  have hloc : IsLocalRing (LocalCE k) :=
    IsLocalRing.of_nonunits_add (fun a b ha hb => by
      simp only [mem_nonunits_iff, hisUnit, not_not] at ha hb ⊢
      change a.c + b.c = 0; rw [ha, hb, add_zero])
  letI : SMul k (LocalCE k) := ⟨fun t a => ⟨t * a.c, t * a.x, t * a.y⟩⟩
  letI : Module k (LocalCE k) :=
    { one_smul := fun ⟨a1, a2, a3⟩ => LocalCE_ext (one_mul a1) (one_mul a2) (one_mul a3)
      mul_smul := fun r s ⟨a1, a2, a3⟩ => LocalCE_ext (mul_assoc r s a1) (mul_assoc r s a2) (mul_assoc r s a3)
      smul_zero := fun r => LocalCE_ext (mul_zero r) (mul_zero r) (mul_zero r)
      smul_add := fun r ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ =>
        LocalCE_ext (mul_add r a1 b1) (mul_add r a2 b2) (mul_add r a3 b3)
      add_smul := fun r s ⟨a1, a2, a3⟩ =>
        LocalCE_ext (add_mul r s a1) (add_mul r s a2) (add_mul r s a3)
      zero_smul := fun ⟨a1, a2, a3⟩ => LocalCE_ext (zero_mul a1) (zero_mul a2) (zero_mul a3) }
  letI : IsScalarTower k (LocalCE k) (LocalCE k) :=
    ⟨fun r ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩ => LocalCE_ext
      (by change (r * a1) * b1 = r * (a1 * b1); ring)
      (by change (r * a1) * b2 + (r * a2) * b1 = r * (a1 * b2 + a2 * b1); ring)
      (by change (r * a1) * b3 + (r * a3) * b1 = r * (a1 * b3 + a3 * b1); ring)⟩
  let e : LocalCE k ≃ₗ[k] (Fin 3 → k) :=
    { toFun := fun a i => match i with | 0 => a.c | 1 => a.x | 2 => a.y
      invFun := fun f => ⟨f 0, f 1, f 2⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun ⟨_, _, _⟩ ⟨_, _, _⟩ => by funext i; fin_cases i <;> rfl
      map_smul' := fun r ⟨_, _, _⟩ => by funext i; fin_cases i <;> rfl }
  haveI : FiniteDimensional k (LocalCE k) := Module.Finite.equiv e.symm
  have hart : IsArtinianRing (LocalCE k) := IsArtinianRing.of_finite k (LocalCE k)
  have hidem : ∀ e : LocalCE k, e * e = e → e = 0 ∨ e = 1 := by
    intro a ha
    have hmul : a * (1 - a) = 0 := by rw [mul_sub, mul_one, ha, sub_self]
    by_cases huc : a.c = 0
    · left
      have h1u : IsUnit (1 - a) := (hisUnit (1 - a)).mpr (by
        change (1 : k) - a.c ≠ 0; rw [huc, sub_zero]; exact one_ne_zero)
      exact h1u.mul_left_eq_zero.mp hmul
    · right
      have hu : IsUnit a := (hisUnit a).mpr huc
      exact (sub_eq_zero.mp (hu.mul_right_eq_zero.mp hmul)).symm
  have hnotz : ¬ ZeroIrred (LocalCE k) := by
    intro hz
    let a : LocalCE k := ⟨0, 1, 0⟩
    let b : LocalCE k := ⟨0, 0, 1⟩
    have ha0 : a ≠ 0 := fun h => one_ne_zero (congrArg LocalCE.x h)
    have hb0 : b ≠ 0 := fun h => one_ne_zero (congrArg LocalCE.y h)
    refine hz a b ha0 hb0 ?_
    rw [eq_bot_iff]
    intro z hzm
    rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hzm
    obtain ⟨⟨r, rfl⟩, ⟨s, hs⟩⟩ := hzm
    rw [Ideal.mem_bot]
    have hx := congrArg LocalCE.x hs
    change 0 * r.x + 1 * r.c = 0 * s.x + 0 * s.c at hx
    have hrc : r.c = 0 := by simpa using hx
    apply LocalCE_ext
    · change 0 * r.c = 0; ring
    · change 0 * r.x + 1 * r.c = 0; rw [hrc]; ring
    · change 0 * r.y + 0 * r.c = 0; ring
  exact ⟨hloc, hart, hidem, hnotz⟩

private lemma localGor_props (k : Type) [Field k] :
    IsLocalRing (LocalGor k) ∧ IsArtinianRing (LocalGor k) ∧ ZeroIrred (LocalGor k) ∧
    ¬ IsDomain (LocalGor k) ∧
    ¬ (Ideal.span ({⟨0, 1, 0, 0⟩} : Set (LocalGor k)) ≤ Ideal.span {⟨0, 0, 1, 0⟩} ∨
       Ideal.span ({⟨0, 0, 1, 0⟩} : Set (LocalGor k)) ≤ Ideal.span {⟨0, 1, 0, 0⟩}) := by
  have hisUnit : ∀ a : LocalGor k, IsUnit a ↔ a.c ≠ 0 := by
    intro a
    constructor
    · rintro ⟨u, rfl⟩ hc
      have h1 := congrArg LocalGor.c u.val_inv
      have h0 : (u.val * u.inv).c = u.val.c * u.inv.c := rfl
      rw [h0, hc, zero_mul] at h1
      exact zero_ne_one h1
    · intro hc
      refine isUnit_iff_exists_inv.mpr ⟨⟨a.c⁻¹, -(a.c⁻¹ ^ 2 * a.x), -(a.c⁻¹ ^ 2 * a.y),
         -(a.c⁻¹ ^ 2 * a.xy) + 2 * a.c⁻¹ ^ 3 * a.x * a.y⟩, ?_⟩
      cases a with | mk c x y xy =>
      apply LocalGor_ext
      · change c * c⁻¹ = 1; exact mul_inv_cancel₀ hc
      · change c * -(c⁻¹ ^ 2 * x) + x * c⁻¹ = 0; field_simp [hc]; ring
      · change c * -(c⁻¹ ^ 2 * y) + y * c⁻¹ = 0; field_simp [hc]; ring
      · change c * (-(c⁻¹ ^ 2 * xy) + 2 * c⁻¹ ^ 3 * x * y) + x * -(c⁻¹ ^ 2 * y) +
          y * -(c⁻¹ ^ 2 * x) + xy * c⁻¹ = 0; field_simp [hc]; ring
  have hnt : Nontrivial (LocalGor k) := ⟨⟨0, 1, fun h => zero_ne_one (congrArg LocalGor.c h)⟩⟩
  have hloc : IsLocalRing (LocalGor k) :=
    IsLocalRing.of_nonunits_add (fun a b ha hb => by
      simp only [mem_nonunits_iff, hisUnit, not_not] at ha hb ⊢
      change a.c + b.c = 0; rw [ha, hb, add_zero])
  letI : SMul k (LocalGor k) := ⟨fun t a => ⟨t * a.c, t * a.x, t * a.y, t * a.xy⟩⟩
  letI : Module k (LocalGor k) :=
    { one_smul := fun ⟨a1, a2, a3, a4⟩ => LocalGor_ext (one_mul a1) (one_mul a2) (one_mul a3) (one_mul a4)
      mul_smul := fun r s ⟨a1, a2, a3, a4⟩ =>
        LocalGor_ext (mul_assoc r s a1) (mul_assoc r s a2) (mul_assoc r s a3) (mul_assoc r s a4)
      smul_zero := fun r => LocalGor_ext (mul_zero r) (mul_zero r) (mul_zero r) (mul_zero r)
      smul_add := fun r ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ =>
        LocalGor_ext (mul_add r a1 b1) (mul_add r a2 b2) (mul_add r a3 b3) (mul_add r a4 b4)
      add_smul := fun r s ⟨a1, a2, a3, a4⟩ =>
        LocalGor_ext (add_mul r s a1) (add_mul r s a2) (add_mul r s a3) (add_mul r s a4)
      zero_smul := fun ⟨a1, a2, a3, a4⟩ =>
        LocalGor_ext (zero_mul a1) (zero_mul a2) (zero_mul a3) (zero_mul a4) }
  letI : IsScalarTower k (LocalGor k) (LocalGor k) :=
    ⟨fun r ⟨a1, a2, a3, a4⟩ ⟨b1, b2, b3, b4⟩ => LocalGor_ext
      (by change (r * a1) * b1 = r * (a1 * b1); ring)
      (by change (r * a1) * b2 + (r * a2) * b1 = r * (a1 * b2 + a2 * b1); ring)
      (by change (r * a1) * b3 + (r * a3) * b1 = r * (a1 * b3 + a3 * b1); ring)
      (by change (r * a1) * b4 + (r * a2) * b3 + (r * a3) * b2 + (r * a4) * b1 =
            r * (a1 * b4 + a2 * b3 + a3 * b2 + a4 * b1); ring)⟩
  let e : LocalGor k ≃ₗ[k] (Fin 4 → k) :=
    { toFun := fun a i => match i with | 0 => a.c | 1 => a.x | 2 => a.y | 3 => a.xy
      invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun f => by funext i; fin_cases i <;> rfl
      map_add' := fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ => by funext i; fin_cases i <;> rfl
      map_smul' := fun r ⟨_, _, _, _⟩ => by funext i; fin_cases i <;> rfl }
  haveI : FiniteDimensional k (LocalGor k) := Module.Finite.equiv e.symm
  have hart : IsArtinianRing (LocalGor k) := IsArtinianRing.of_finite k (LocalGor k)
  let s : LocalGor k := ⟨0, 0, 0, 1⟩
  have hs0 : s ≠ 0 := fun h => one_ne_zero (congrArg LocalGor.xy h)
  have hmem_s : ∀ a : LocalGor k, a ≠ 0 → s ∈ Ideal.span {a} := by
    intro a ha
    rw [Ideal.mem_span_singleton]
    cases a with | mk c x y xy =>
    dsimp at ha ⊢
    by_cases hc : c ≠ 0
    · refine ⟨⟨0, 0, 0, c⁻¹⟩, LocalGor_ext
        (by change (0 : k) = c * 0; ring)
        (by change (0 : k) = c * 0 + x * 0; ring)
        (by change (0 : k) = c * 0 + y * 0; ring)
        (by change (1 : k) = c * c⁻¹ + x * 0 + y * 0 + xy * 0; field_simp [hc]; ring)⟩
    push Not at hc; subst hc
    by_cases hx : x ≠ 0
    · refine ⟨⟨0, 0, x⁻¹, 0⟩, LocalGor_ext
        (by change (0 : k) = 0 * 0; ring)
        (by change (0 : k) = 0 * 0 + x * 0; ring)
        (by change (0 : k) = 0 * x⁻¹ + y * 0; ring)
        (by change (1 : k) = 0 * 0 + x * x⁻¹ + y * 0 + xy * 0; field_simp [hx]; ring)⟩
    push Not at hx; subst hx
    by_cases hy : y ≠ 0
    · refine ⟨⟨0, y⁻¹, 0, 0⟩, LocalGor_ext
        (by change (0 : k) = 0 * 0; ring)
        (by change (0 : k) = 0 * y⁻¹ + 0 * 0; ring)
        (by change (0 : k) = 0 * 0 + y * 0; ring)
        (by change (1 : k) = 0 * 0 + 0 * 0 + y * y⁻¹ + xy * 0; field_simp [hy]; ring)⟩
    push Not at hy; subst hy
    have hxy : xy ≠ 0 := fun h0 => ha (LocalGor_ext rfl rfl rfl h0)
    refine ⟨⟨xy⁻¹, 0, 0, 0⟩, LocalGor_ext
      (by change (0 : k) = 0 * xy⁻¹; ring)
      (by change (0 : k) = 0 * 0 + 0 * xy⁻¹; ring)
      (by change (0 : k) = 0 * 0 + 0 * xy⁻¹; ring)
      (by change (1 : k) = 0 * 0 + 0 * 0 + 0 * 0 + xy * xy⁻¹; field_simp [hxy]; ring)⟩
  have hzirr : ZeroIrred (LocalGor k) := fun a b ha hb hbot => by
    have hsm : s ∈ Ideal.span {a} ⊓ Ideal.span {b} := ⟨hmem_s a ha, hmem_s b hb⟩
    rw [hbot, Ideal.mem_bot] at hsm
    exact hs0 hsm
  have hnotdom : ¬ IsDomain (LocalGor k) := by
    intro hd
    have hx0 : (⟨0, 1, 0, 0⟩ : LocalGor k) ≠ 0 := fun h => one_ne_zero (congrArg LocalGor.x h)
    have hsq : (⟨0, 1, 0, 0⟩ : LocalGor k) * ⟨0, 1, 0, 0⟩ = 0 := LocalGor_ext
      (by change (0 : k) * 0 = 0; ring)
      (by change (0 : k) * 1 + 1 * 0 = 0; ring)
      (by change (0 : k) * 0 + 0 * 0 = 0; ring)
      (by change (0 : k) * 0 + 1 * 0 + 0 * 1 + 0 * 0 = 0; ring)
    exact mul_ne_zero hx0 hx0 hsq
  have hnonuni :
      ¬ (Ideal.span ({⟨0, 1, 0, 0⟩} : Set (LocalGor k)) ≤ Ideal.span {⟨0, 0, 1, 0⟩} ∨
         Ideal.span ({⟨0, 0, 1, 0⟩} : Set (LocalGor k)) ≤ Ideal.span {⟨0, 1, 0, 0⟩}) := by
    rintro (h1 | h2)
    · have hm := Ideal.mem_span_singleton.mp (h1 (Ideal.mem_span_singleton_self _))
      obtain ⟨r, hr⟩ := hm
      have := congrArg LocalGor.x hr
      change (1 : k) = 0 * r.x + 0 * r.c at this
      simp at this
    · have hm := Ideal.mem_span_singleton.mp (h2 (Ideal.mem_span_singleton_self _))
      obtain ⟨r, hr⟩ := hm
      have := congrArg LocalGor.y hr
      change (1 : k) = 0 * r.y + 0 * r.c at this
      simp at this
  exact ⟨hloc, hart, hzirr, hnotdom, hnonuni⟩

end OMA.P_mo_232949_c2

theorem OMA.solution : type_of% @OMA.S_mo_232949_c2.main :=
  ⟨OMA.P_mo_232949_c2.part1_domain,
   OMA.P_mo_232949_c2.part1_infIrred,
   OMA.P_mo_232949_c2.part2_ideals,
   fun R _ _ =>
     ⟨OMA.P_mo_232949_c2.part3_idem R,
      OMA.P_mo_232949_c2.part3_zd_prime R,
      OMA.P_mo_232949_c2.part3_reduced R⟩,
   OMA.P_mo_232949_c2.part4_artinian,
   OMA.P_mo_232949_c2.part4b_frob,
   OMA.P_mo_232949_c2.part5_zmod,
   OMA.P_mo_232949_c2.part5_poly,
   OMA.P_mo_232949_c2.localCE_props,
   OMA.P_mo_232949_c2.localGor_props⟩
