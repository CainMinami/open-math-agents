import OMAStatements.S_arxiv_2010_08343_c2
import Mathlib

namespace P2010_08343
open OMA.S_arxiv_2010_08343_c2

variable {R A : Type} [CommRing R] [AddCommGroup A] [Module R A]

/-- EP for codes given as images of two maps with the same weights. -/
lemma ep_maps (h : ExtensionProperty R A) {ι M : Type} [Fintype ι] [AddCommGroup M] [Module R M]
    (g₁ g₂ : M →ₗ[R] (ι → A)) (hk : ∀ x, g₁ x = 0 ↔ g₂ x = 0)
    (hw : ∀ x a, swc R (g₂ x) a = swc R (g₁ x) a) :
    ∃ (σ : Equiv.Perm ι) (τ : ι → (A ≃ₗ[R] A)), ∀ x i, g₂ x i = τ i (g₁ x (σ i)) := by
  have hle : LinearMap.ker g₁ ≤ LinearMap.ker g₂ := fun x hx => by
    rw [LinearMap.mem_ker] at *; exact (hk x).1 hx
  let f : LinearMap.range g₁ →ₗ[R] (ι → A) :=
    ((LinearMap.ker g₁).liftQ g₂ hle).comp g₁.quotKerEquivRange.symm.toLinearMap
  have hf : ∀ x, f ⟨g₁ x, LinearMap.mem_range_self g₁ x⟩ = g₂ x := by
    intro x
    have : g₁.quotKerEquivRange.symm ⟨g₁ x, LinearMap.mem_range_self g₁ x⟩
        = (LinearMap.ker g₁).mkQ x := by
      rw [LinearEquiv.symm_apply_eq]
      apply Subtype.ext
      simp
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, this]
    simp
  obtain ⟨σ, τ, hστ⟩ := h ι (LinearMap.range g₁) f (by
      rw [injective_iff_map_eq_zero]
      rintro ⟨_, x, rfl⟩ hx
      rw [hf] at hx
      exact Subtype.ext ((hk x).2 hx)) (by
      rintro ⟨_, x, rfl⟩ a
      rw [hf]; exact hw x a)
  exact ⟨σ, τ, fun x i => by rw [← hf]; exact hστ _ i⟩

lemma ann_maximal (a : A) (ha : IsSimpleModule R (Submodule.span R {a})) :
    Ideal.IsMaximal (LinearMap.toSpanSingleton R A a).ker := by
  have e := (LinearMap.toSpanSingleton R A a).quotKerEquivRange
  rw [LinearMap.range_toSpanSingleton] at e
  have : IsSimpleModule R (R ⧸ (LinearMap.toSpanSingleton R A a).ker) := IsSimpleModule.congr e
  rw [isSimpleModule_iff_isCoatom] at this
  exact ⟨this⟩

lemma simple_ne {a : A} (ha : IsSimpleModule R (Submodule.span R {a})) : a ≠ 0 := by
  rintro rfl
  rw [Submodule.span_zero_singleton, isSimpleModule_iff_isAtom] at ha
  exact ha.1 rfl

lemma simple_smul {a c : A} (ha : IsSimpleModule R (Submodule.span R {a}))
    (hc : c ∈ Submodule.span R {a}) (h0 : c ≠ 0) :
    Submodule.span R {c} = Submodule.span R {a} := by
  rw [isSimpleModule_iff_isAtom] at ha
  have hle : Submodule.span R {c} ≤ Submodule.span R {a} := by
    rw [Submodule.span_le]; simpa using hc
  rcases ha.le_iff.1 hle with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) h0
  · exact h

/-- Key step: under EP and homogeneity two simple cyclic submodules with equal annihilators agree. -/
lemma key [Finite R] (h : ExtensionProperty R A)
    (H : ∀ a b : A, IsSimpleModule R (Submodule.span R {a}) → IsSimpleModule R (Submodule.span R {b}) →
        (∀ r : R, r • a = 0 ↔ r • b = 0) → ∃ τ : A ≃ₗ[R] A, τ a = b)
    (a b : A) (ha : IsSimpleModule R (Submodule.span R {a}))
    (hb : IsSimpleModule R (Submodule.span R {b})) (hab : ∀ r : R, r • a = 0 ↔ r • b = 0) :
    b ∈ Submodule.span R {a} := by
  classical
  by_contra hba
  set I : Ideal R := (LinearMap.toSpanSingleton R A a).ker with hI
  have hImax : I.IsMaximal := ann_maximal a ha
  have hmem : ∀ r : R, r ∈ I ↔ r • a = 0 := fun r => by simp [hI]
  have hab0 : ∀ u v : R, u • a + v • b = 0 → u ∈ I ∧ v ∈ I := by
    intro u v huv
    have hv : v • b = 0 := by
      by_contra hv
      have h1 := simple_smul hb (Submodule.smul_mem _ v (Submodule.mem_span_singleton_self b)) hv
      have h2 : v • b ∈ Submodule.span R {a} := by
        have : v • b = (-u) • a := by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right huv
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
      apply hba
      have h3 : Submodule.span R {v • b} ≤ Submodule.span R {a} := by
        rw [Submodule.span_le]; simpa using h2
      exact h3 (h1 ▸ Submodule.mem_span_singleton_self b)
    rw [hv, add_zero] at huv
    exact ⟨(hmem u).2 huv, (hmem v).2 ((hab v).2 hv)⟩
  have : Finite (R ⧸ I) := Quotient.finite _
  have := Fintype.ofFinite (R ⧸ I)
  let o : R ⧸ I → R := fun t => Quotient.out t
  have ho : ∀ t, Ideal.Quotient.mk I (o t) = t := fun t => Quotient.out_eq t
  let fst := LinearMap.fst R R R
  let snd := LinearMap.snd R R R
  let sa := LinearMap.toSpanSingleton R A a
  let sb := LinearMap.toSpanSingleton R A b
  let g₁ : (R × R) →ₗ[R] (Option (R ⧸ I) → A) := LinearMap.pi fun i =>
    match i with
    | none => sa.comp snd
    | some t => sa.comp (fst + o t • snd)
  let g₂ : (R × R) →ₗ[R] (Option (R ⧸ I) → A) := LinearMap.pi fun i =>
    match i with
    | none => 0
    | some _ => sa.comp fst + sb.comp snd
  have g1n : ∀ u v, g₁ (u, v) none = v • a := fun u v => rfl
  have g1s : ∀ u v t, g₁ (u, v) (some t) = (u + o t * v) • a := fun u v t => rfl
  have g2n : ∀ u v, g₂ (u, v) none = 0 := fun u v => rfl
  have g2s : ∀ u v t, g₂ (u, v) (some t) = u • a + v • b := fun u v t => rfl
  have z2 : ∀ u v, g₂ (u, v) = 0 ↔ u ∈ I ∧ v ∈ I := by
    intro u v
    constructor
    · intro hh
      have := congrFun hh (some 0)
      rw [g2s] at this
      exact hab0 u v this
    · rintro ⟨hu, hv⟩
      funext i
      cases i with
      | none => rfl
      | some t => rw [g2s, (hmem u).1 hu, (hab v).1 ((hmem v).1 hv)]; simp
  have z1 : ∀ u v, g₁ (u, v) = 0 ↔ u ∈ I ∧ v ∈ I := by
    intro u v
    constructor
    · intro hh
      have h1 := congrFun hh none
      have h2 := congrFun hh (some 0)
      rw [g1n] at h1
      rw [g1s] at h2
      have hv := (hmem v).2 h1
      have h3 := (hmem _).2 h2
      exact ⟨(Ideal.add_mem_iff_left I (I.mul_mem_left _ hv)).1 h3, hv⟩
    · rintro ⟨hu, hv⟩
      funext i
      cases i with
      | none => exact (hmem v).1 hv
      | some t => exact (hmem _).1 (I.add_mem hu (I.mul_mem_left _ hv))
  -- each nonzero word has exactly one zero coordinate, and all coordinates lie in one orbit otherwise
  have orb : ∀ c d : A, c ≠ 0 → d ≠ 0 → (∃ u v : R, c = u • a + v • b) → (∃ u v : R, d = u • a + v • b) →
      ∃ τ : A ≃ₗ[R] A, τ c = d := by
    have simp1 : ∀ c : A, c ≠ 0 → (∃ u v : R, c = u • a + v • b) →
        IsSimpleModule R (Submodule.span R {c}) ∧ ∀ r : R, r • c = 0 ↔ r ∈ I := by
      rintro c hc ⟨u, v, rfl⟩
      have hann : ∀ r : R, r • (u • a + v • b) = 0 ↔ r ∈ I := by
        intro r
        constructor
        · intro hr
          rw [smul_add, smul_smul, smul_smul] at hr
          obtain ⟨h1, h2⟩ := hab0 _ _ hr
          by_contra hrI
          have hu := (hImax.isPrime.mem_or_mem h1).resolve_left hrI
          have hv := (hImax.isPrime.mem_or_mem h2).resolve_left hrI
          apply hc
          rw [(hmem u).1 hu, (hab v).1 ((hmem v).1 hv), add_zero]
        · intro hr
          rw [smul_add, smul_comm r u, smul_comm r v, (hmem r).1 hr, (hab r).1 ((hmem r).1 hr)]
          simp
      refine ⟨?_, hann⟩
      have hk : (LinearMap.toSpanSingleton R A (u • a + v • b)).ker = I := by
        ext r; rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]; exact hann r
      have e := (LinearMap.toSpanSingleton R A (u • a + v • b)).quotKerEquivRange
      rw [LinearMap.range_toSpanSingleton, hk] at e
      have : IsSimpleModule R (R ⧸ I) := by
        rw [isSimpleModule_iff_isCoatom]; exact hImax.out
      exact IsSimpleModule.congr e.symm
    intro c d hc hd h1 h2
    obtain ⟨s1, t1⟩ := simp1 c hc h1
    obtain ⟨s2, t2⟩ := simp1 d hd h2
    exact H c d s1 s2 fun r => (t1 r).trans (t2 r).symm
  have shape1 : ∀ x i, ∃ u v : R, g₁ x i = u • a + v • b := by
    rintro ⟨u, v⟩ i
    cases i with
    | none => exact ⟨v, 0, by rw [g1n]; simp⟩
    | some t => exact ⟨u + o t * v, 0, by rw [g1s, zero_smul, add_zero]⟩
  have shape2 : ∀ x i, ∃ u v : R, g₂ x i = u • a + v • b := by
    rintro ⟨u, v⟩ i
    cases i with
    | none => exact ⟨0, 0, by rw [g2n]; simp⟩
    | some t => exact ⟨u, v, by rw [g2s]⟩
  have one1 : ∀ u v, ¬ (u ∈ I ∧ v ∈ I) → ∃ j, ∀ i, g₁ (u, v) i = 0 ↔ i = j := by
    intro u v huv
    by_cases hv : v ∈ I
    · have hu : u ∉ I := fun hu => huv ⟨hu, hv⟩
      refine ⟨none, fun i => ?_⟩
      cases i with
      | none => simpa [g1n] using (hmem v).1 hv
      | some t =>
        simp only [g1s, reduceCtorEq, iff_false]
        intro h0
        exact hu ((Ideal.add_mem_iff_left I (I.mul_mem_left _ hv)).1 ((hmem _).2 h0))
    · letI := Ideal.Quotient.field I
      have hv' : Ideal.Quotient.mk I v ≠ 0 := fun h0 => hv (Ideal.Quotient.eq_zero_iff_mem.1 h0)
      refine ⟨some (-(Ideal.Quotient.mk I u) / Ideal.Quotient.mk I v), fun i => ?_⟩
      cases i with
      | none =>
        simp only [g1n, reduceCtorEq, iff_false]
        exact fun h0 => hv ((hmem v).2 h0)
      | some t =>
        rw [g1s, ← hmem, ← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, ho, Option.some_inj,
          eq_div_iff hv', eq_neg_iff_add_eq_zero, add_comm]
  have one2 : ∀ u v, ¬ (u ∈ I ∧ v ∈ I) → ∀ i, g₂ (u, v) i = 0 ↔ i = none := by
    intro u v huv i
    cases i with
    | none => simp [g2n]
    | some t =>
      simp only [g2s, reduceCtorEq, iff_false]
      exact fun h0 => huv (hab0 u v h0)
  obtain ⟨σ, τ, hστ⟩ := ep_maps h g₁ g₂ (by
      rintro ⟨u, v⟩; rw [z1, z2]) (by
      rintro ⟨u, v⟩ c
      by_cases huv : u ∈ I ∧ v ∈ I
      · rw [(z1 u v).2 huv, (z2 u v).2 huv]
      obtain ⟨j, hj⟩ := one1 u v huv
      have hj2 := one2 u v huv
      unfold swc
      refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.swap none j) fun i => ?_)
      have hz : g₁ (u, v) (Equiv.swap none j i) = 0 ↔ g₂ (u, v) i = 0 := by
        rw [hj, hj2, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
      by_cases h0 : g₂ (u, v) i = 0
      · rw [h0, hz.2 h0]
      · have h0' : g₁ (u, v) (Equiv.swap none j i) ≠ 0 := fun h => h0 (hz.1 h)
        constructor
        · rintro ⟨τ, hτ⟩
          obtain ⟨ρ, hρ⟩ := orb _ _ h0 h0' (shape2 _ _) (shape1 _ _)
          exact ⟨τ.trans ρ, by rw [LinearEquiv.trans_apply, hτ, hρ]⟩
        · rintro ⟨τ, hτ⟩
          obtain ⟨ρ, hρ⟩ := orb _ _ h0' h0 (shape1 _ _) (shape2 _ _)
          exact ⟨τ.trans ρ, by rw [LinearEquiv.trans_apply, hτ, hρ]⟩)
  have hzero : ∀ x, g₁ x (σ none) = 0 := by
    intro x
    have h1 := hστ x none
    have h2 : g₂ x none = 0 := g2n x.1 x.2
    rw [h2] at h1
    exact (LinearEquiv.map_eq_zero_iff (τ none)).1 h1.symm
  have ha0 := simple_ne ha
  cases hs : σ none with
  | none =>
    have := hzero (0, 1)
    rw [hs, g1n, one_smul] at this
    exact ha0 this
  | some t =>
    have := hzero (1, 0)
    rw [hs, g1s, mul_zero, add_zero, one_smul] at this
    exact ha0 this

/-- A simple submodule is generated by any nonzero element. -/
lemma simple_gen (N : Submodule R A) (hN : IsSimpleModule R N) : ∃ a : A, N = Submodule.span R {a} := by
  rw [isSimpleModule_iff_isAtom] at hN
  obtain ⟨a, haN, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN.1
  refine ⟨a, ?_⟩
  have hle : Submodule.span R {a} ≤ N := by rw [Submodule.span_le]; simpa using haN
  rcases hN.le_iff.1 hle with h | h
  · exact absurd (Submodule.span_singleton_eq_bot.1 h) ha
  · exact h.symm

lemma part1 [Finite R] [Finite A]
    (H : ∀ a b : A, IsSimpleModule R (Submodule.span R {a}) → IsSimpleModule R (Submodule.span R {b}) →
        (∀ r : R, r • a = 0 ↔ r • b = 0) → ∃ τ : A ≃ₗ[R] A, τ a = b)
    (h : ExtensionProperty R A) : ∃ a : A, socle R A = Submodule.span R {a} := by
  classical
  let S := {N : Submodule R A // IsSimpleModule R N}
  have : Finite S := Subtype.finite
  have := Fintype.ofFinite S
  choose g hg using fun N : S => simple_gen N.1 N.2
  have hgs : ∀ N : S, IsSimpleModule R (Submodule.span R {g N}) := fun N => hg N ▸ N.2
  let I : S → Ideal R := fun N => (LinearMap.toSpanSingleton R A (g N)).ker
  have hmem : ∀ N (r : R), r ∈ I N ↔ r • g N = 0 := fun N r => by simp [I]
  have hmax : ∀ N, (I N).IsMaximal := fun N => ann_maximal _ (hgs N)
  have hinj : ∀ N N' : S, N ≠ N' → I N ≠ I N' := by
    intro N N' hne hI
    apply hne
    have e : ∀ r : R, r • g N = 0 ↔ r • g N' = 0 := fun r => by rw [← hmem, ← hmem, hI]
    have h1 := key h H (g N) (g N') (hgs N) (hgs N') e
    have h2 := simple_smul (hgs N) h1 (simple_ne (hgs N'))
    exact Subtype.ext (by rw [hg N, hg N', h2])
  have hcop : Pairwise (fun N N' => IsCoprime (I N) (I N')) := fun N N' hne =>
    by
      have h1 := hmax N
      have h2 := hmax N'
      exact Ideal.isCoprime_of_isMaximal (hinj N N' hne)
  refine ⟨∑ N, g N, le_antisymm ?_ ?_⟩
  · refine sSup_le fun N hN => ?_
    let N₀ : S := ⟨N, hN⟩
    obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal (I := I) hcop (fun N => if N = N₀ then 1 else 0)
    have h1 : r • ∑ N, g N = g N₀ := by
      rw [Finset.smul_sum, Finset.sum_eq_single N₀]
      · have := (hmem N₀ _).1 (hr N₀)
        simpa [sub_smul, sub_eq_zero] using this
      · intro N' _ hne
        have := (hmem N' _).1 (hr N')
        simpa [hne] using this
      · simp
    have h2 : N = Submodule.span R {g N₀} := hg N₀
    rw [h2, Submodule.span_le, Set.singleton_subset_iff]
    exact h1 ▸ Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine Submodule.sum_mem _ fun N _ => ?_
    have h1 : N.1 ≤ socle R A := le_sSup N.2
    exact h1 (by rw [hg N]; exact Submodule.mem_span_singleton_self _)

lemma trans_vec {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Finite V] {a b : V}
    (ha : a ≠ 0) (hb : b ≠ 0) : ∃ τ : V ≃ₗ[K] V, τ a = b := by
  have : Module.Finite K V := Module.Finite.of_finite
  obtain ⟨f, hfa, hfb⟩ : ∃ f : V →ₗ[K] K, f a ≠ 0 ∧ f b ≠ 0 := by
    have dual : ∀ c : V, c ≠ 0 → ∃ f : V →ₗ[K] K, f c ≠ 0 := fun c hc => by
      by_contra hcon
      push Not at hcon
      exact hc ((Module.forall_dual_apply_eq_zero_iff K c).1 hcon)
    obtain ⟨f, hf⟩ := dual a ha
    obtain ⟨g, hg⟩ := dual b hb
    by_cases h1 : f b = 0
    · by_cases h2 : g a = 0
      · exact ⟨f + g, by simpa [h2] using hf, by simpa [h1] using hg⟩
      · exact ⟨g, h2, hg⟩
    · exact ⟨f, hf, h1⟩
  let g : V →ₗ[K] V := LinearMap.id + (f.smulRight ((f a)⁻¹ • (b - a)))
  have hg : ∀ x, g x = x + f x • (f a)⁻¹ • (b - a) := fun x => rfl
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    rw [hg] at hx
    have h1 := congrArg f hx
    simp only [map_add, map_smul, map_sub, smul_eq_mul, map_zero] at h1
    have h2 : f x * f b = 0 := by
      field_simp at h1
      linear_combination h1
    have h3 := (mul_eq_zero.1 h2).resolve_right hfb
    simpa [h3] using hx
  exact ⟨LinearEquiv.ofInjectiveEndo g hinj, by
    rw [LinearEquiv.coe_ofInjectiveEndo, hg, smul_smul, mul_inv_cancel₀ hfa]; simp⟩

end P2010_08343

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_08343_c2.main := by
  refine ⟨fun R _ _ A _ _ _ H h => P2010_08343.part1 H h, ?_⟩
  intro K _ _ V _ _ _ h
  have H : ∀ a b : V, IsSimpleModule K (Submodule.span K {a}) → IsSimpleModule K (Submodule.span K {b}) →
        (∀ r : K, r • a = 0 ↔ r • b = 0) → ∃ τ : V ≃ₗ[K] V, τ a = b := fun a b ha hb _ =>
    P2010_08343.trans_vec (P2010_08343.simple_ne ha) (P2010_08343.simple_ne hb)
  rw [finrank_le_one_iff]
  by_cases hV : ∃ a : V, a ≠ 0
  · obtain ⟨a, ha⟩ := hV
    refine ⟨a, fun b => ?_⟩
    have hs : ∀ c : V, c ≠ 0 → IsSimpleModule K (Submodule.span K {c}) := fun c hc => by
      rw [isSimpleModule_iff_isAtom]; exact nonzero_span_atom c hc
    by_cases hb : b = 0
    · exact ⟨0, by simp [hb]⟩
    have := P2010_08343.key h H a b (hs a ha) (hs b hb) (fun r => by simp [ha, hb])
    exact Submodule.mem_span_singleton.1 this
  · push Not at hV
    exact ⟨0, fun b => ⟨0, by simp [hV b]⟩⟩
