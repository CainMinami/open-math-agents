import OMAStatements.S_mo_80134_c2
import Mathlib

namespace W80134
open OMA.S_mo_80134_c2

private def tv {K V : Type} [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] K) (a : V)
    (h : f a = 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (LinearMap.id + f.smulRight a) (LinearMap.id - f.smulRight a)
    (by ext x; simp [h]) (by ext x; simp [h])

private lemma tv_apply {K V : Type} [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] K) (a : V)
    (h : f a = 0) (x : V) : tv f a h x = x + f x • a := by simp [tv]

private lemma exF {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (hV : ¬ FiniteDimensional K V) (E : Finset V) :
    ∃ (f : V →ₗ[K] K) (x : V), f x = 1 ∧ ∀ e ∈ E, f e = 0 := by
  have hlt : Submodule.span K (E : Set V) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    exact hV ⟨⟨E, h⟩⟩
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hf (LinearMap.ext hc)
  refine ⟨f, (f y)⁻¹ • y, by simp [hy], fun e he => ?_⟩
  exact hle (Submodule.subset_span he)

private lemma part1 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (hV : ¬ FiniteDimensional K V) (l : V →ₗ[K] K) (E : Finset V)
    (h : ∀ g : V ≃ₗ[K] V, FixesPointwise E g → ∀ v, l (g v) = l v) : l = 0 := by
  classical
  ext a
  obtain ⟨f, x, hx, hf⟩ := exF hV (insert a E)
  have ha : f a = 0 := hf a (by simp)
  have := h (tv f a ha) (fun e he => by rw [tv_apply, hf e (by simp [he])]; simp) x
  rw [tv_apply, hx] at this
  simpa using this

private lemma part2 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (hV : ¬ FiniteDimensional K V) (T : V →ₗ[K] V) (E : Finset V)
    (h : ∀ g : V ≃ₗ[K] V, FixesPointwise E g → ∀ v, T (g v) = g (T v)) :
    ∃ c : K, ∀ v, T v = c • v := by
  classical
  have key : ∀ a b : V, ∃ d : K, T a = d • a ∧ T b = d • b := by
    intro a b
    obtain ⟨f, x, hx, hf⟩ := exF hV (insert a (insert b E))
    have aux : ∀ c : V, f c = 0 → T c = f (T x) • c := by
      intro c hc
      have := h (tv f c hc) (fun e he => by rw [tv_apply, hf e (by simp [he])]; simp) x
      rw [tv_apply, tv_apply, hx] at this
      simpa using this
    exact ⟨f (T x), aux a (hf a (by simp)), aux b (hf b (by simp))⟩
  obtain ⟨f, x, hx, -⟩ := exF hV ∅
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨c, hc, -⟩ := key x x
  refine ⟨c, fun v => ?_⟩
  obtain ⟨d, h1, h2⟩ := key x v
  have : c = d := smul_left_injective K hx0 (by simpa using hc.symm.trans h1)
  rw [this, h2]

private lemma part3 (G : Type) [Group G] (hG : Infinite G) (h2 : ∀ g : G, g * g = 1)
    (φ : G ≃* G) (E : Finset G)
    (h : ∀ ψ : G ≃* G, FixesPointwise E ψ → ∀ x, φ (ψ x) = ψ (φ x)) : φ = MulEquiv.refl G := by
  classical
  have inv : ∀ g : G, g⁻¹ = g := fun g => inv_eq_of_mul_eq_one_left (h2 g)
  let _ : CommGroup G := { ‹Group G› with
    mul_comm := fun a b => by
      have := inv (a * b)
      rw [mul_inv_rev, inv, inv] at this
      exact this.symm }
  let _ : Module (ZMod 2) (Additive G) := AddCommGroup.zmodModule (n := 2) (fun g => by
    rw [two_nsmul]; exact h2 g)
  have hV : ¬ FiniteDimensional (ZMod 2) (Additive G) := by
    intro hfd
    have : Finite (Additive G) := Module.finite_of_finite (ZMod 2)
    exact not_finite (Additive G)
  let T : Additive G →ₗ[ZMod 2] Additive G :=
    AddMonoidHom.toZModLinearMap 2 (MonoidHom.toAdditive φ.toMonoidHom)
  have hT : ∀ v : G, T (Additive.ofMul v) = Additive.ofMul (φ v) := fun v => rfl
  obtain ⟨c, hc⟩ := part2 hV T (E.map Additive.ofMul.toEmbedding) (by
    intro g hg v
    exact h (MulEquiv.toAdditive.symm g.toAddEquiv) (fun x hx => hg (Additive.ofMul x) (by simpa using hx)) v)
  ext v
  have hv := hc (Additive.ofMul v)
  rw [hT] at hv
  have hc2 : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
  rcases hc2 with rfl | rfl
  · rw [zero_smul] at hv
    have h1 : φ v = 1 := hv
    have : v = 1 := by simpa using h1
    simp [this]
  · rw [one_smul] at hv
    exact hv

end W80134

theorem OMA.solution : type_of% @OMA.S_mo_80134_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K V _ _ _ hV
    refine ⟨fun f ⟨E, h⟩ => W80134.part1 hV f E h, fun T => ⟨fun ⟨E, h⟩ => W80134.part2 hV T E h, ?_⟩⟩
    rintro ⟨c, hc⟩
    exact ⟨∅, fun g _ v => by simp [hc]⟩
  · intro G _ hG h2 φ ⟨E, h⟩
    exact W80134.part3 G hG h2 φ E h
