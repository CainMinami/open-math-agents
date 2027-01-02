import OMAStatements.S_mo_235586_c2

open Filter Topology OMA.S_mo_235586_c2
open scoped Manifold ContDiff

namespace AffineDescent
variable {n : ℕ} {M : Type} [TopologicalSpace M] {p : V n → M} {H : Subgroup (Aff n)}
variable (cov : IsCoveringMap p) (fib : ∀ x y, p x = p y ↔ ∃ h ∈ H, h x = y)

include fib in
omit [TopologicalSpace M] in
lemma deck {h : Aff n} (hh : h ∈ H) (x : V n) : p (h x) = p x :=
  ((fib x _).mpr ⟨h, hh, rfl⟩).symm

include cov fib in
lemma rigidity (A B : Aff n) (x : V n) (he : ∀ᶠ y in 𝓝 x, p (A y) = p (B y)) :
    ∃ h ∈ H, h * A = B := by
  obtain ⟨h, hh, hx⟩ := (fib _ _).mp he.self_of_nhds
  obtain ⟨e, he₀, hp⟩ := cov.isLocalHomeomorph (B x)
  have cont (C : Aff n) : Continuous C := C.toAffineMap.continuous_of_finiteDimensional
  have hm : (h * A) x ∈ e.source := hx.symm ▸ he₀
  have hev : ∀ᶠ y in 𝓝 x, (h * A) y = B y := by
    filter_upwards [he, (cont (h * A)).continuousAt (e.open_source.mem_nhds hm),
      (cont B).continuousAt (e.open_source.mem_nhds he₀)] with y hy h₁ h₂
    apply e.injOn h₁ h₂
    change (e : V n → M) (h (A y)) = (e : V n → M) (B y)
    rw [← hp, deck fib hh, hy]
  obtain ⟨s, hs, ho, hxs⟩ := mem_nhds_iff.mp hev
  exact ⟨h, hh, AffineEquiv.toAffineMap_injective
    (AffineMap.ext_on (ho.affineSpan_eq_top ⟨x, hxs⟩) (fun _ hy => hs hy))⟩

include cov fib in
lemma globalize {f : M → M} (hf : LocallyAffine p f) :
    ∃ A : Aff n, ∀ x, f (p x) = p (A x) := by
  obtain ⟨A, hA⟩ := hf 0
  let S := {x | ∀ᶠ y in 𝓝 x, f (p y) = p (A y)}
  have hopen : IsOpen S := isOpen_setOfPred_eventually_nhds
  have hc : IsClosed S := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨B, hB⟩ := hf x
    filter_upwards [eventually_eventually_nhds.mpr hB] with y hy
    intro h
    have ha : ∀ᶠ z in 𝓝 y, f (p z) = p (A z) := h
    obtain ⟨k, hk, rfl⟩ := rigidity cov fib A B y
      ((ha.and hy).mono fun _ hz => hz.1.symm.trans hz.2)
    apply hx
    exact hB.mono fun z hz => hz.trans (deck fib hk (A z))
  have cl : IsClopen S := ⟨hc, hopen⟩
  refine ⟨A, fun x => ?_⟩
  have hx : x ∈ S := (cl.eq_univ ⟨0, hA⟩).symm ▸ Set.mem_univ x
  change ∀ᶠ y in 𝓝 x, f (p y) = p (A y) at hx
  exact hx.self_of_nhds


include cov fib in
lemma coset (A B : Aff n) : (∀ x, p (A x) = p (B x)) ↔ B * A⁻¹ ∈ H := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := rigidity cov fib A B 0 (Eventually.of_forall h)
    simpa using hk
  · intro h x
    have he := deck fib h (A x)
    change p (B (A.symm (A x))) = p (A x) at he
    rw [A.symm_apply_apply] at he
    exact he.symm

include cov fib in
lemma normal (A : Aff n) (f : Equiv.Perm M) (hf : ∀ x, f (p x) = p (A x)) :
    A ∈ Subgroup.normalizer (H : Set (Aff n)) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro k
  rw [← coset cov fib A (A * k)]
  constructor
  · intro hk x
    change p (A x) = p (A (k x))
    rw [← hf, ← hf, deck fib hk]
  · intro h
    have he : ∀ x, p ((1 : Aff n) x) = p (k x) := by
      intro x
      apply f.injective
      change f (p x) = f (p (k x))
      rw [hf, hf]
      exact h x
    simpa using (coset cov fib 1 k).mp he

variable {G : Type} [Group G]
include fib in
omit [TopologicalSpace M] in
lemma descend (sur : Function.Surjective p) (ρ : G →* Aff n)
    (hn : ∀ g, ρ g ∈ Subgroup.normalizer (H : Set (Aff n))) :
    ∃ a : G →* Equiv.Perm M, ∀ g x, a g (p x) = p (ρ g x) := by
  obtain ⟨s, hs⟩ := sur.hasRightInverse
  let b (g : G) (m : M) := p (ρ g (s m))
  have lift (g : G) (x : V n) : b g (p x) = p (ρ g x) := by
    obtain ⟨k, hk, he⟩ := (fib x (s (p x))).mp (hs _).symm
    have h := deck fib ((Subgroup.mem_normalizer_iff.mp (hn g) k).mp hk) (ρ g x)
    change p (ρ g (k ((ρ g).symm (ρ g x)))) = _ at h
    rw [(ρ g).symm_apply_apply, he] at h
    exact h
  have unit (m : M) : b 1 m = m := by
    obtain ⟨x, rfl⟩ := sur m
    rw [lift, map_one]
    rfl
  have mul (g h : G) (m : M) : b (g*h) m = b g (b h m) := by
    obtain ⟨x, rfl⟩ := sur m
    rw [lift (g*h) x, lift h x, lift g (ρ h x), map_mul]
    rfl
  let e (g : G) : Equiv.Perm M :=
    { toFun := b g
      invFun := b g⁻¹
      left_inv := fun x => by rw [← mul, inv_mul_cancel, unit]
      right_inv := fun x => by rw [← mul, mul_inv_cancel, unit] }
  exact ⟨{ toFun := e
           map_one' := Equiv.ext unit
           map_mul' := fun g h => Equiv.ext (mul g h) }, lift⟩

end AffineDescent
open AffineDescent

theorem OMA.solution : type_of% @OMA.S_mo_235586_c2.main := by
  intro n d M G _ _ _ _ _ _ _ _ _ p H sur cov dif fib
  constructor
  · intro a _
    constructor
    · intro ha g
      obtain ⟨A, hA⟩ := globalize cov fib (ha g)
      refine ⟨A, normal cov fib A (a g) hA, hA, fun B => ?_⟩
      simp only [hA]
      exact coset cov fib A B
    · intro h g x
      obtain ⟨A, _, ha, _⟩ := h g
      exact ⟨A, Eventually.of_forall ha⟩
  · intro ρ smooth
    constructor
    · intro hn
      obtain ⟨a, ha⟩ := descend fib sur ρ hn
      refine ⟨a, ?_, fun g _ => ⟨ρ g, Eventually.of_forall (ha g)⟩, ha⟩
      rintro ⟨g, m⟩
      obtain ⟨x, rfl⟩ := sur m
      let L := dif x
      have hs : ContMDiffAt (𝓘(ℝ, V d).prod 𝓘(ℝ, V n)) (𝓘(ℝ, V d).prod 𝓘(ℝ, V n)) ∞
          (fun z : G × M => (z.1, L.localInverse z.2)) (g, p x) :=
        contMDiffAt_fst.prodMk (L.localInverse_contMDiffAt.comp (f := Prod.snd) (g, p x) contMDiffAt_snd)
      apply ((dif.contMDiff.comp smooth).contMDiffAt.comp _ hs).congr_of_eventuallyEq
      have ht : Tendsto (@Prod.snd G M) (𝓝 (g, p x)) (𝓝 (p x)) := continuous_snd.continuousAt
      filter_upwards [ht.eventually L.localInverse_eventuallyEq_right] with z hz
      change p (L.localInverse z.2) = z.2 at hz
      exact (congrArg (a z.1) hz.symm).trans (ha z.1 _)
    · rintro ⟨a, _, _, ha⟩ g
      exact normal cov fib (ρ g) (a g) (ha g)
