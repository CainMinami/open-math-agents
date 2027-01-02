-- corrects: mo-471751
import Mathlib

/-!
Picard group of almost module category, https://mathoverflow.net/questions/471751
Credit: @Harry-Jing

What the source asks. Let R = F_p[t^(1/p^infinity)] and let I be the ideal of R spanned as a vector space by
all positive powers of t. What is the Picard group (the group of tensor invertible objects up to isomorphism)
of the almost module category Mod^a(R, I)? The source also asks for the Picard group of the unbounded derived
category D(Mod^a(R, I)), and, as a subquestion, for the versions graded by Z[1/p].

What this edition states: a partial answer, namely the complete answer to the first of these questions. The
Picard group of the ungraded almost module category Mod^a(R, I) is isomorphic to the real numbers modulo
Z[1/p]. The isomorphism is explicit: the class of a real number r which is at least 0 goes to the almost module
given by the ideal of R spanned by the powers t^a with a > r. So these ideals exhaust the invertible almost
modules, and two of them are almost isomorphic exactly when the two real numbers differ by an element of Z[1/p].

Whose result. The thread has no posted answer. The computation, and the proof that goes with this statement,
were written for this edition; they use only standard facts of almost mathematics.

What the earlier statement got wrong. It determined only the graded Picard group; for the ungraded category it
compared the modules given by cuts with one another (a lower bound), and never showed that every invertible
almost module is one of them, so that the question asked was left unanswered.

What is NOT covered: the Picard group of the derived category D(Mod^a(R, I)), the two versions graded by Z[1/p],
and general almost setups (R, I).

Conventions. Z[1/p] is the subgroup of the real numbers formed by the x with x p^n an integer for some n. R is the
monoid algebra over Z/p of the monoid of elements of Z[1/p] that are at least 0. An almost isomorphism is a map of
R-modules whose kernel and cokernel are killed by I. Mod^a(R, I) is the localization of the category of R-modules at
the almost isomorphisms, which is the Serre quotient by the modules killed by I, with the tensor product
induced from that of R-modules (Mathlib's `LocalizedMonoidal`). The Picard group is the group of units of the
monoid of isomorphism classes of objects under the tensor product, as in Mathlib's `CommRing.Pic`. It is
written multiplicatively, hence the `Multiplicative` in the statement.
-/

namespace OMA.S_mo_471751_c2

open CategoryTheory MonoidalCategory

/-- The group `ℤ[1/p]`, as a subgroup of the real numbers. -/
def expGroup (p : ℕ) : AddSubgroup ℝ where
  carrier := {x | ∃ (n : ℕ) (m : ℤ), x * (p : ℝ) ^ n = m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, m, h⟩ ⟨n', m', h'⟩
    refine ⟨n + n', m * p ^ n' + m' * p ^ n, ?_⟩
    push_cast
    rw [← h, ← h', pow_add]
    ring
  neg_mem' := by
    rintro x ⟨n, m, h⟩
    exact ⟨n, -m, by push_cast; rw [← h]; ring⟩

/-- The monoid of the elements of `ℤ[1/p]` that are at least `0`: the exponents of `t` in `R`. -/
def expMonoid (p : ℕ) : AddSubmonoid ℝ where
  carrier := {x | x ∈ expGroup p ∧ 0 ≤ x}
  zero_mem' := ⟨(expGroup p).zero_mem, le_refl 0⟩
  add_mem' := fun h h' => ⟨(expGroup p).add_mem h.1 h'.1, add_nonneg h.2 h'.2⟩

/-- The ring `R = F_p[t^(1/p^∞)]`, as the monoid algebra of the monoid of exponents. -/
abbrev PerfPoly (p : ℕ) : Type := AddMonoidAlgebra (ZMod p) (expMonoid p)

/-- The power `t^a` in `R`. -/
noncomputable def tpow (p : ℕ) (a : expMonoid p) : PerfPoly p := AddMonoidAlgebra.single a 1

/-- The ideal of `R` spanned by the powers `t^a` with `a > r`. -/
noncomputable def idealAbove (p : ℕ) (r : ℝ) : Ideal (PerfPoly p) :=
  Ideal.span {x | ∃ a : expMonoid p, r < (a : ℝ) ∧ x = tpow p a}

/-- The ideal `I` of `R` spanned by all positive powers of `t`. -/
noncomputable def almostIdeal (p : ℕ) : Ideal (PerfPoly p) := idealAbove p 0

/-- The almost isomorphisms: the maps of `R`-modules whose kernel and cokernel are killed by `I`. -/
def almostIso (p : ℕ) : MorphismProperty (ModuleCat.{0} (PerfPoly p)) := fun M N f =>
  (∀ a ∈ almostIdeal p, ∀ x : M, f.hom x = 0 → a • x = 0) ∧
  (∀ a ∈ almostIdeal p, ∀ y : N, ∃ x : M, f.hom x = a • y)

/-- If `c` kills the kernel of `f` and `b` kills its cokernel, then there is a map `h` in the other
direction such that `h ∘ f` is the multiplication by `b * c`. -/
noncomputable def almostInverse {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (b c : R) (h₁ : ∀ x, f x = 0 → c • x = 0)
    (h₂ : ∀ y, ∃ x, f x = b • y) : {h : N →ₗ[R] M // ∀ x, h (f x) = (b * c) • x} :=
  have key : ∀ u v, f u = f v → c • u = c • v := fun u v h => by
    rw [← sub_eq_zero, ← smul_sub]
    exact h₁ _ (by rw [map_sub, h, sub_self])
  ⟨{ toFun := fun y => c • (h₂ y).choose
     map_add' := fun y z => by
      rw [← smul_add]
      refine key _ _ ?_
      rw [map_add, (h₂ _).choose_spec, (h₂ _).choose_spec, (h₂ _).choose_spec, smul_add]
     map_smul' := fun r y => by
      rw [RingHom.id_apply, smul_comm r c]
      refine key _ _ ?_
      rw [map_smul, (h₂ _).choose_spec, (h₂ _).choose_spec, smul_comm] },
    fun x => by
      change c • (h₂ (f x)).choose = _
      rw [mul_comm, mul_smul]
      refine key _ _ ?_
      rw [(h₂ _).choose_spec, map_smul]⟩

/-- The almost isomorphisms contain the identities, are stable under composition, and are stable under
tensoring with a module. Hence the localization has an induced tensor product. -/
instance (p : ℕ) [Fact p.Prime] : (almostIso p).IsMonoidal :=
  have hdiv : ∀ J : Ideal (PerfPoly p), (∀ b ∈ almostIdeal p, ∀ c ∈ almostIdeal p, b * c ∈ J) →
      almostIdeal p ≤ J := by
    intro J hJ
    refine Ideal.span_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    obtain ⟨n, m, hm⟩ := a.2.1
    have hb : (a : ℝ) / p ∈ expGroup p := ⟨n + 1, m, by rw [← hm, pow_succ]; field_simp⟩
    have hb0 : 0 < (a : ℝ) / p := div_pos ha hp
    have hc0 : 0 < (a : ℝ) - a / p := by
      rw [sub_pos, div_lt_iff₀ hp]
      nlinarith
    let b : expMonoid p := ⟨_, hb, hb0.le⟩
    let c : expMonoid p := ⟨_, (expGroup p).sub_mem a.2.1 hb, hc0.le⟩
    have hbc : tpow p a = tpow p b * tpow p c := by
      rw [tpow, tpow, tpow, AddMonoidAlgebra.single_mul_single, one_mul]
      congr 1
      exact Subtype.ext (by change (a : ℝ) = a / p + (a - a / p); ring)
    rw [SetLike.mem_coe, hbc]
    exact hJ _ (Ideal.subset_span ⟨b, hb0, rfl⟩) _ (Ideal.subset_span ⟨c, hc0, rfl⟩)
  { id_mem := fun M => ⟨fun a _ x hx => by
        change x = 0 at hx
        rw [hx, smul_zero], fun a _ y => ⟨a • y, rfl⟩⟩
    comp_mem := fun {M N K} f g hf hg => ⟨fun a ha x hx => by
        have h := hdiv (LinearMap.ker (LinearMap.toSpanSingleton (PerfPoly p) M x)) (fun b hb c hc => by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, mul_smul]
          refine hf.1 b hb _ ?_
          rw [map_smul]
          exact hg.1 c hc _ hx) ha
        exact h, fun a ha y => by
        have h := hdiv (Submodule.comap (LinearMap.toSpanSingleton (PerfPoly p) K y)
          (LinearMap.range (f ≫ g).hom)) (fun b hb c hc => by
            rw [Submodule.mem_comap, LinearMap.toSpanSingleton_apply]
            obtain ⟨z, hz⟩ := hg.2 c hc y
            obtain ⟨x, hx⟩ := hf.2 b hb z
            refine ⟨x, ?_⟩
            change g.hom (f.hom x) = _
            rw [hx, map_smul, hz, mul_smul]) ha
        exact h⟩
    whiskerLeft := fun X {M N} f hf => ⟨fun a ha z hz => by
        have h := hdiv (LinearMap.ker (LinearMap.toSpanSingleton (PerfPoly p)
            (TensorProduct (PerfPoly p) X M) z)) (fun b hb c hc => by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          let g := almostInverse f.hom b c (hf.1 c hc) (hf.2 b hb)
          have hg : g.1 ∘ₗ f.hom = (b * c) • LinearMap.id := LinearMap.ext g.2
          change (LinearMap.lTensor X f.hom) z = 0 at hz
          have h2 := congrArg (LinearMap.lTensor X g.1) hz
          rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hg, LinearMap.lTensor_smul,
            LinearMap.lTensor_id] at h2
          exact h2) ha
        exact h, fun a ha z => by
        change ∃ x, (LinearMap.lTensor X f.hom) x = a • z
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul x y =>
          obtain ⟨y', hy⟩ := hf.2 a ha y
          exact ⟨TensorProduct.tmul _ x y', by
            rw [LinearMap.lTensor_tmul, hy, TensorProduct.tmul_smul]⟩
        | add x y hx hy =>
          obtain ⟨u, hu⟩ := hx
          obtain ⟨v, hv⟩ := hy
          exact ⟨u + v, by rw [map_add, hu, hv, smul_add]⟩⟩
    whiskerRight := fun {M N} f hf X => ⟨fun a ha z hz => by
        have h := hdiv (LinearMap.ker (LinearMap.toSpanSingleton (PerfPoly p)
            (TensorProduct (PerfPoly p) M X) z)) (fun b hb c hc => by
          rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
          let g := almostInverse f.hom b c (hf.1 c hc) (hf.2 b hb)
          have hg : g.1 ∘ₗ f.hom = (b * c) • LinearMap.id := LinearMap.ext g.2
          change (LinearMap.rTensor X f.hom) z = 0 at hz
          have h2 := congrArg (LinearMap.rTensor X g.1) hz
          rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hg, LinearMap.rTensor_smul,
            LinearMap.rTensor_id] at h2
          exact h2) ha
        exact h, fun a ha z => by
        change ∃ x, (LinearMap.rTensor X f.hom) x = a • z
        induction z using TensorProduct.induction_on with
        | zero => exact ⟨0, by simp⟩
        | tmul x y =>
          obtain ⟨x', hx⟩ := hf.2 a ha x
          exact ⟨TensorProduct.tmul _ x' y, by
            rw [LinearMap.rTensor_tmul, hx, TensorProduct.smul_tmul']⟩
        | add x y hx hy =>
          obtain ⟨u, hu⟩ := hx
          obtain ⟨v, hv⟩ := hy
          exact ⟨u + v, by rw [map_add, hu, hv, smul_add]⟩⟩ }

/-- The almost module category `Mod^a(R, I)`: the localization of the category of `R`-modules at the almost
isomorphisms, with the tensor product induced from that of `R`-modules. -/
abbrev AlmostMod (p : ℕ) [Fact p.Prime] :=
  LocalizedMonoidal (almostIso p).Q (almostIso p) (Iso.refl ((almostIso p).Q.obj (𝟙_ _)))

/-- The functor `M ↦ M^a` from `R`-modules to almost modules. -/
noncomputable def almostify (p : ℕ) [Fact p.Prime] : ModuleCat.{0} (PerfPoly p) ⥤ AlmostMod p :=
  Localization.Monoidal.toMonoidalCategory (almostIso p).Q (almostIso p) (Iso.refl _)

/-- The Picard group of `Mod^a(R, I)`: the group of invertible elements of the monoid of isomorphism classes of
almost modules under the tensor product. -/
abbrev AlmostPic (p : ℕ) [Fact p.Prime] := (Skeleton (AlmostMod p))ˣ

/-- The Picard group of `Mod^a(R, I)` is `ℝ / ℤ[1/p]`, where the class of a real number `r ≥ 0` corresponds to
the almost module given by the ideal of `R` spanned by the powers `t^a` with `a > r`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime],
    ∃ e : Multiplicative (ℝ ⧸ expGroup p) ≃* AlmostPic p, ∀ r : ℝ, 0 ≤ r →
      (e (Multiplicative.ofAdd (r : ℝ ⧸ expGroup p)) : Skeleton (AlmostMod p)) =
        toSkeleton ((almostify p).obj (ModuleCat.of (PerfPoly p) (idealAbove p r))) := by sorry

end OMA.S_mo_471751_c2
