import OMAStatements.S_mo_286708
import Mathlib

-- Reduction mo-286708.R1 of Representation dimension of Auslander algebras
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_286708_R1

open CategoryTheory OMA.S_mo_286708
universe u
variable {R : Type u} [Ring R]

-- A size gap for finite modules with local endomorphism ring.
-- An approach is Corollary 2.4 of C. M. Ringel, Gabriel-Roiter inclusions
-- and Auslander-Reiten theory, https://www.math.uni-bielefeld.de/~ringel/opus/gr-ar3.pdf
-- Composition lengths of indecomposable projectives and injectives over a finite
-- ring are at most log base two of its order, by the regular module and its dual.
def H1 : Prop :=
  ∀ (A : Type) (_ : Ring A) (_ : Finite A) (m : ℕ), 0 < m →
    ∀ X : ModuleCat.{0} A, Finite X →
      (∀ f g : X →ₗ[A] X, Function.Injective (f + g) → Function.Injective f ∨ Function.Injective g) →
      Nat.card X ≤ Nat.card A ^ ((Nat.log 2 (Nat.card A)) ^ 2 * (Nat.log 2 m + 1)) ∨
      ∃ Y : ModuleCat.{0} A, Finite Y ∧ m < Nat.card Y ∧ Nat.card Y < Nat.card X ∧
        (∀ f g : Y →ₗ[A] Y, Function.Injective (f + g) → Function.Injective f ∨ Function.Injective g)

-- For a fixed order b, seek arbitrarily late stages of finite tests.
-- The field, the algebra and the module G may all change between stages.
-- At a stage one X works against every N of the specified size that passes
-- the two tests for generation and cogeneration. The remaining conditions
-- are linear map lifting and membership in sums of factorizations.
def H2 : Prop :=
  ∃ b : ℕ, ∀ d : ℕ, ∃ n : ℕ, d ≤ n ∧
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (A : Type) (_ : Ring A) (_ : Algebra K A)
      (_ : Finite A) (G : ModuleCat.{0} A), Finite G ∧ Nontrivial G ∧
      Nat.card K ≤ b ∧ Nat.card A ≤ b ∧ Nat.card G ≤ b ∧
      (∀ X : ModuleCat.{0} A, Finite X →
        Nat.card X ≤ Nat.card A ^ ((Nat.log 2 (Nat.card A)) ^ 2 * (Nat.log 2 (Nat.card G) + 1)) →
        LinearMap.id ∈ AddSubmonoid.closure
          {a : X →ₗ[A] X | ∃ (f : X →ₗ[A] G) (g : G →ₗ[A] X), g.comp f = a}) ∧
      let B := (Module.End A G)ᵐᵒᵖ
      Nat.card B = b ∧ ∃ X : ModuleCat.{0} B, Finite X ∧
        Nat.card X ≤ Nat.card K ^ (n.factorial ^ 3 * b ^ (n.factorial ^ 2)) ∧
        ∀ N : ModuleCat.{0} B, Finite N →
          Nat.card N = Nat.card K ^ n.factorial →
          (1 : B) ∈ AddSubmonoid.closure {b | ∃ (f : N →ₗ[B] B) (x : N), f x = b} →
          (∀ Y : ModuleCat.{0} B, Finite Y → Nat.card Y ≤ Nat.card B →
            ∀ y : Y, y ≠ 0 → ∃ f : Y →ₗ[B] N, f y ≠ 0) →
          ∃ (a c : ℕ) (p : (Fin a → N) →ₗ[B] X) (q : (Fin c → N) →ₗ[B] p.ker),
              a ≤ Nat.card (N →ₗ[B] X) ∧ c ≤ Nat.card (N →ₗ[B] p.ker) ∧
              (∀ f : N →ₗ[B] X, ∃ g : N →ₗ[B] (Fin a → N), p.comp g = f) ∧
              (∀ f : N →ₗ[B] p.ker, ∃ g : N →ₗ[B] (Fin c → N), q.comp g = f) ∧
              LinearMap.id ∉ AddSubmonoid.closure
                {h : q.ker →ₗ[B] q.ker | ∃ (f : q.ker →ₗ[B] N) (g : N →ₗ[B] q.ker), g.comp f = h}

-- Two shifts come from a copresentation. Two more come from approximations.
-- Compare the Auslander lemma in C. M. Ringel, On the representation dimension
-- of artin algebras, 4.3, https://arxiv.org/abs/1107.1861.
lemma shift {X P Y : Type u} [AddCommGroup X] [AddCommGroup P] [AddCommGroup Y]
    [Module R X] [Module R P] [Module R Y] (i : X →ₗ[R] P) (p : P →ₗ[R] Y)
    (hi : Function.Injective i) (he : Function.Exact i p) (hp : Function.Surjective p)
    (hP : Module.Projective R P) (n : ℕ)
    (h : HasProjectiveDimensionLE (ModuleCat.of R Y) (n+1)) :
    HasProjectiveDimensionLE (ModuleCat.of R X) n := by
  let S := ShortComplex.mk (ModuleCat.ofHom i) (ModuleCat.ofHom p)
    (by ext x; exact he.apply_apply_eq_zero x)
  have hs : S.ShortExact := by
    have : Mono S.f := (ModuleCat.mono_iff_injective S.f).mpr hi
    have : Epi S.g := (ModuleCat.epi_iff_surjective S.g).mpr hp
    exact ⟨(ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 he⟩
  have hP' : Projective (ModuleCat.of R P) := inferInstance
  exact (hs.hasProjectiveDimensionLT_X₃_iff n hP').mp h

lemma shiftTwo {X P Q : Type u} [AddCommGroup X] [AddCommGroup P] [AddCommGroup Q]
    [Module R X] [Module R P] [Module R Q] (i : X →ₗ[R] P) (p : P →ₗ[R] Q)
    (hi : Function.Injective i) (he : Function.Exact i p)
    (hP : Module.Projective R P) (hQ : Module.Projective R Q)
    (h : ∀ Z : ModuleCat.{u} R, HasProjectiveDimensionLE Z 4) :
    HasProjectiveDimensionLE (ModuleCat.of R X) 2 := by
  have ha : Function.Exact p.range.subtype p.range.mkQ := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ, Submodule.range_subtype]
  have hb : Function.Exact i p.rangeRestrict := by
    intro x
    exact (show p.rangeRestrict x = 0 ↔ p x = 0 from
      ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩).trans (he x)
  exact shift i p.rangeRestrict hi hb p.surjective_rangeRestrict hP 2
    (shift p.range.subtype p.range.mkQ p.range.subtype_injective ha
      p.range.mkQ_surjective hQ 3 (h _))

-- Precomposition makes Hom a left module over the opposite endomorphism ring.
lemma actHom (M X : Type u) [AddCommGroup M] [AddCommGroup X] [Module R M] [Module R X] :
    ∃ _ : Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X),
      ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] X), a • f = f.comp a.unop := by
  let act : Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X) :=
    { smul := fun a f => f.comp a.unop
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl
      add_smul := fun a b f => by ext x; exact f.map_add _ _
      zero_smul := fun f => by ext x; exact f.map_zero }
  exact ⟨act, fun _ _ => rfl⟩

lemma homPow (M : Type u) [AddCommGroup M] [Module R M] (n : ℕ)
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] (Fin n → M))]
    (hs : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] (Fin n → M)), a • f = f.comp a.unop) :
    Module.Projective (Module.End R M)ᵐᵒᵖ (M →ₗ[R] (Fin n → M)) := by
  let e : (M →ₗ[R] (Fin n → M)) ≃ₗ[(Module.End R M)ᵐᵒᵖ] (Fin n → (Module.End R M)ᵐᵒᵖ) :=
    { toFun := fun f j => MulOpposite.op ((LinearMap.proj j).comp f)
      invFun := fun g => LinearMap.pi fun j => (g j).unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a f => by rw [hs]; rfl }
  exact Module.Projective.of_equiv e.symm

lemma homGrid (M : Type u) [AddCommGroup M] [Module R M] (n t : ℕ)
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] (Fin n → Fin t → M))]
    (hs : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] (Fin n → Fin t → M)), a • f = f.comp a.unop) :
    Module.Projective (Module.End R M)ᵐᵒᵖ (M →ₗ[R] (Fin n → Fin t → M)) := by
  let e : (M →ₗ[R] (Fin n → Fin t → M)) ≃ₗ[(Module.End R M)ᵐᵒᵖ] (Fin n × Fin t → (Module.End R M)ᵐᵒᵖ) :=
    { toFun := fun f j => MulOpposite.op ((LinearMap.proj j.2).comp ((LinearMap.proj j.1).comp f))
      invFun := fun g => LinearMap.pi fun j => LinearMap.pi fun k => (g (j,k)).unop
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun a f => by rw [hs]; rfl }
  exact Module.Projective.of_equiv e.symm

lemma postHom (M : Type u) [AddCommGroup M] [Module R M]
    {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)] [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] Y)]
    (hx : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] X), a • f = f.comp a.unop)
    (hy : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] Y), a • f = f.comp a.unop)
    (i : X →ₗ[R] Y) :
    ∃ j : (M →ₗ[R] X) →ₗ[(Module.End R M)ᵐᵒᵖ] (M →ₗ[R] Y), ∀ f, j f = i.comp f := by
  refine ⟨{ toFun := fun f => i.comp f
            map_add' := fun f g => by ext y; exact i.map_add _ _
            map_smul' := fun a f => by rw [hx, RingHom.id_apply, hy]; rfl }, fun _ => rfl⟩

lemma exactHom {M X P Q : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup X] [AddCommGroup P] [AddCommGroup Q] [Module R X] [Module R P] [Module R Q]
    (i : X →ₗ[R] P) (p : P →ₗ[R] Q) (hi : Function.Injective i) (he : Function.Exact i p)
    {j : (M →ₗ[R] X) → (M →ₗ[R] P)} {q : (M →ₗ[R] P) → (M →ₗ[R] Q)}
    (hj : ∀ f, j f = i.comp f) (hq : ∀ f, q f = p.comp f) :
    Function.Injective j ∧ Function.Exact j q := by
  constructor
  · intro a b hab
    rw [hj, hj] at hab
    ext x
    exact hi (LinearMap.congr_fun hab x)
  · intro f
    rw [hq]
    constructor
    · intro hf
      let g : M →ₗ[R] i.range := f.codRestrict i.range fun x =>
        (he (f x)).mp (LinearMap.congr_fun hf x)
      refine ⟨(LinearEquiv.ofInjective i hi).symm.toLinearMap.comp g, ?_⟩
      rw [hj]
      ext x
      exact congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply (g x))
    · rintro ⟨a, rfl⟩
      rw [hj]
      ext x
      exact he.apply_apply_eq_zero (a x)

variable (M : Type u) [AddCommGroup M] [Module R M]

lemma homBound {X : Type u} [AddCommGroup X] [Module R X]
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)]
    (hx : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] X), a • f = f.comp a.unop)
    {n m : ℕ} (i : X →ₗ[R] (Fin n → M)) (p : (Fin n → M) →ₗ[R] (Fin m → M))
    (hi : Function.Injective i) (he : Function.Exact i p)
    (h : ∀ Z : ModuleCat.{u} (Module.End R M)ᵐᵒᵖ, HasProjectiveDimensionLE Z 4) :
    HasProjectiveDimensionLE (ModuleCat.of (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)) 2 := by
  obtain ⟨ap, hp⟩ := actHom (R := R) M (Fin n → M)
  obtain ⟨aq, hq⟩ := actHom (R := R) M (Fin m → M)
  obtain ⟨j, hj⟩ := postHom M hx hp i
  obtain ⟨q, hk⟩ := postHom M hp hq p
  have hh := exactHom i p hi he (j := j) (q := q) hj hk
  exact shiftTwo j q hh.1 hh.2 (homPow M n hp) (homPow M m hq) h

lemma appGrid {X : Type u} [AddCommGroup X] [Module R X]
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)]
    (hx : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] X), a • f = f.comp a.unop)
    {n t : ℕ} (p : (Fin n → Fin t → M) →ₗ[R] X)
    (lift : ∀ f : M →ₗ[R] X, ∃ g : M →ₗ[R] (Fin n → Fin t → M), p.comp g = f)
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] p.ker)]
    (hk : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] p.ker), a • f = f.comp a.unop)
    (d : ℕ) (h : HasProjectiveDimensionLE (ModuleCat.of (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)) (d+1)) :
    HasProjectiveDimensionLE (ModuleCat.of (Module.End R M)ᵐᵒᵖ (M →ₗ[R] p.ker)) d := by
  obtain ⟨ap, hp⟩ := actHom (R := R) M (Fin n → Fin t → M)
  obtain ⟨j, hj⟩ := postHom M hk hp p.ker.subtype
  obtain ⟨q, hq⟩ := postHom M hp hx p
  have hh := exactHom p.ker.subtype p p.ker.subtype_injective p.exact_subtype_ker_map
    (j := j) (q := q) hj hq
  refine shift j q hh.1 hh.2 ?_ (homGrid M n t hp) d h
  intro f
  obtain ⟨g, hg⟩ := lift f
  exact ⟨g, (hq g).trans hg⟩

-- A finite expression for 1 using maps out of M recovers a module map
-- from any morphism of the corresponding Hom modules.
lemma fullHom {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)] [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] Y)]
    (hx : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] X), a • f = f.comp a.unop)
    (hy : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] Y), a • f = f.comp a.unop)
    {k : ℕ} (b : Fin k → M →ₗ[R] R) (z : Fin k → M) (hb : ∑ i, b i (z i) = 1)
    (s : (M →ₗ[R] X) →ₗ[(Module.End R M)ᵐᵒᵖ] (M →ₗ[R] Y)) :
    ∃ t : X →ₗ[R] Y, ∀ (f : M →ₗ[R] X) y, t (f y) = s f y := by
  let t : X →+ Y :=
    { toFun := fun x => ∑ i, s ((b i).smulRight x) (z i)
      map_zero' := by
        have h0 (i : Fin k) : (b i).smulRight (0 : X) = 0 := by ext; simp
        simp [h0]
      map_add' := by
        intro x y
        have h1 (i : Fin k) : (b i).smulRight (x + y) =
            (b i).smulRight x + (b i).smulRight y := by ext; simp [smul_add]
        simp only [h1, map_add, LinearMap.add_apply, Finset.sum_add_distrib] }
  have ht (f : M →ₗ[R] X) (y : M) : t (f y) = s f y := by
    change ∑ i, s ((b i).smulRight (f y)) (z i) = _
    calc
      _ = ∑ i, s f (b i (z i) • y) := by
        apply Finset.sum_congr rfl
        intro i _
        let a := MulOpposite.op ((b i).smulRight y)
        have ha : (b i).smulRight (f y) = a • f := by
          rw [hx]
          ext w
          exact (f.map_smul (b i w) y).symm
        rw [ha, map_smul, hy]
        rfl
      _ = _ := by rw [← map_sum, ← Finset.sum_smul, hb, one_smul]
  refine ⟨{ toAddHom := t, map_smul' := ?_ }, ht⟩
  intro r x
  have decomp : x = ∑ i, (b i).smulRight x (z i) := by
    simp only [LinearMap.smulRight_apply, ← Finset.sum_smul, hb, one_smul]
  change t (r • x) = r • t x
  rw [decomp, Finset.smul_sum, map_sum, map_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_smul, ht, ht, map_smul]

lemma splitApp {X : Type u} [AddCommGroup X] [Module R X]
    [Module (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)]
    (hx : ∀ (a : (Module.End R M)ᵐᵒᵖ) (f : M →ₗ[R] X), a • f = f.comp a.unop)
    {k : ℕ} (q : (Fin k → M) →ₗ[R] R) (hq : Function.Surjective q)
    {Y : Type u} [AddCommGroup Y] [Module R Y] (p : Y →ₗ[R] X)
    (lift : ∀ f : M →ₗ[R] X, ∃ g : M →ₗ[R] Y, p.comp g = f)
    (h : HasProjectiveDimensionLE (ModuleCat.of (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X)) 0) :
    ∃ t : X →ₗ[R] Y, p.comp t = LinearMap.id := by
  have hp : Module.Projective (Module.End R M)ᵐᵒᵖ (M →ₗ[R] X) :=
    (IsProjective.iff_projective _).mpr ((projective_iff_hasProjectiveDimensionLE_zero _).mpr h)
  obtain ⟨ap, ha⟩ := actHom (R := R) M Y
  obtain ⟨w, hw⟩ := postHom M ha hx p
  have ws : Function.Surjective w := by
    intro f
    obtain ⟨g, hg⟩ := lift f
    exact ⟨g, (hw g).trans hg⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property w LinearMap.id ws
  obtain ⟨z, hz⟩ := hq 1
  let b : Fin k → M →ₗ[R] R := fun i => q.comp (LinearMap.single R (fun _ => M) i)
  have hb : ∑ i, b i (z i) = 1 := by
    simp only [b, LinearMap.comp_apply, ← map_sum]
    rw [show (∑ i, (LinearMap.single R (fun _ : Fin k => M) i) (z i)) = z by
      funext j
      simp [Finset.sum_apply, Pi.single_apply], hz]
  obtain ⟨t, ht⟩ := fullHom M hx ha b z hb s
  refine ⟨t, ?_⟩
  ext x
  change p (t x) = x
  have decomp : x = ∑ i, (b i).smulRight x (z i) := by
    simp only [LinearMap.smulRight_apply, ← Finset.sum_smul, hb, one_smul]
  conv_lhs => rw [decomp, map_sum, map_sum]
  refine Eq.trans ?_ decomp.symm
  apply Finset.sum_congr rfl
  intro i _
  rw [ht]
  have he : w (s ((b i).smulRight x)) = (b i).smulRight x :=
    LinearMap.congr_fun hs ((b i).smulRight x)
  rw [hw] at he
  exact LinearMap.congr_fun he (z i)

-- The first two maps have sources that are powers of a power of M.
-- Projective dimension at most four would split every third approximation.
lemma obstruction {X : Type u} [AddCommGroup X] [Module R X] [Module.Finite R X]
    (hM : Module.Finite R M)
    (hg : ∃ k : ℕ, ∃ q : (Fin k → M) →ₗ[R] R, Function.Surjective q)
    (hc : ∀ Y : ModuleCat.{u} R, Module.Finite R Y →
      ∃ k : ℕ, ∃ i : Y →ₗ[R] (Fin k → M), Function.Injective i)
    {t n : ℕ} (p : (Fin n → Fin t → M) →ₗ[R] X)
    (hp : ∀ f : M →ₗ[R] X, ∃ g : M →ₗ[R] (Fin n → Fin t → M), p.comp g = f)
    {m : ℕ} (q : (Fin m → Fin t → M) →ₗ[R] p.ker)
    (hq : ∀ f : M →ₗ[R] p.ker, ∃ g : M →ₗ[R] (Fin m → Fin t → M), q.comp g = f)
    {Y : Type u} [AddCommGroup Y] [Module R Y] (r : Y →ₗ[R] q.ker)
    (hr : ∀ f : M →ₗ[R] q.ker, ∃ g : M →ₗ[R] Y, r.comp g = f)
    (ns : ¬ ∃ t : q.ker →ₗ[R] Y, r.comp t = LinearMap.id) :
    ∃ Z : ModuleCat.{u} (Module.End R M)ᵐᵒᵖ, ¬ HasProjectiveDimensionLE Z 4 := by
  by_contra! h
  obtain ⟨a, i, hi⟩ := hc (ModuleCat.of R X) (by change Module.Finite R X; infer_instance)
  obtain ⟨b, j, hj⟩ := hc (ModuleCat.of R ((Fin a → M) ⧸ i.range))
    (by change Module.Finite R ((Fin a → M) ⧸ i.range); infer_instance)
  let u : (Fin a → M) →ₗ[R] (Fin b → M) := j.comp i.range.mkQ
  have hu : Function.Exact i u := by
    rw [LinearMap.exact_iff, show u = j.comp i.range.mkQ from rfl,
        LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hj), Submodule.ker_mkQ]
  obtain ⟨ax, hx⟩ := actHom (R := R) M X
  obtain ⟨ay, hy⟩ := actHom (R := R) M p.ker
  obtain ⟨az, hz⟩ := actHom (R := R) M q.ker
  have h₂ := homBound M hx i u hi hu h
  have h₁ := appGrid M hx p hp hy 1 h₂
  have h₀ := appGrid M hy q hq hz 0 h₁
  obtain ⟨k, e, he⟩ := hg
  exact ns (splitApp M hz e he r hr h₀)

lemma liftsFromSummand {X Y N : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (p : N →ₗ[R] M) (h : ∀ x, p (i x) = x) (q : Y →ₗ[R] X)
    (hq : ∀ f : N →ₗ[R] X, ∃ g : N →ₗ[R] Y, q.comp g = f) :
    ∀ f : M →ₗ[R] X, ∃ g : M →ₗ[R] Y, q.comp g = f := by
  intro f
  obtain ⟨g, hg⟩ := hq (f.comp p)
  refine ⟨g.comp i, ?_⟩
  ext x
  exact (LinearMap.congr_fun hg (i x)).trans (congrArg f (h x))

-- Evaluation uses one summand for each map. It splits exactly when the
-- identity is an additive combination of composites through M.
lemma evaluation {X : Type u} [AddCommGroup X] [Module R X] [Finite X] [Finite M] :
    ∃ (n : ℕ) (p : (Fin n → M) →ₗ[R] X),
      (∀ f : M →ₗ[R] X, ∃ g : M →ₗ[R] (Fin n → M), p.comp g = f) ∧
      ((∃ t : X →ₗ[R] (Fin n → M), p.comp t = LinearMap.id) ↔
        LinearMap.id ∈ AddSubmonoid.closure
          {a : X →ₗ[R] X | ∃ (f : X →ₗ[R] M) (g : M →ₗ[R] X), g.comp f = a}) := by
  classical
  have hf : Finite (M →ₗ[R] X) := Finite.of_injective (fun f : M →ₗ[R] X => (⇑f : M → X))
    (fun _ _ hfg => LinearMap.ext (congrFun hfg))
  let _ := Fintype.ofFinite (M →ₗ[R] X)
  let e := Fintype.equivFin (M →ₗ[R] X)
  let n := Fintype.card (M →ₗ[R] X)
  let p : (Fin n → M) →ₗ[R] X := ∑ j, (e.symm j).comp (LinearMap.proj j)
  have lift (f : M →ₗ[R] X) : ∃ g : M →ₗ[R] (Fin n → M), p.comp g = f := by
    refine ⟨LinearMap.single R (fun _ => M) (e f), ?_⟩
    ext x
    simp only [p, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.proj_apply,
      LinearMap.single_apply]
    rw [Finset.sum_eq_single (e f)]
    · simp
    · intro b _ hne
      simp [hne]
    · simp
  refine ⟨n, p, lift, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    rw [← ht]
    have hp : p.comp t = ∑ j, (e.symm j).comp ((LinearMap.proj j).comp t) := by
      ext x
      simp only [p, LinearMap.comp_apply, LinearMap.sum_apply]
    rw [hp]
    exact AddSubmonoid.sum_mem _ fun j _ => AddSubmonoid.subset_closure
      ⟨(LinearMap.proj j).comp t, e.symm j, rfl⟩
  · intro h
    refine AddSubmonoid.closure_induction
      (motive := fun x _ => ∃ t : X →ₗ[R] (Fin n → M), p.comp t = x)
      ?_ ⟨0, by ext; simp⟩ ?_ h
    · rintro _ ⟨f, g, rfl⟩
      obtain ⟨w, rfl⟩ := lift g
      exact ⟨w.comp f, rfl⟩
    · rintro _ _ _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
      exact ⟨f + g, by ext; simp⟩

lemma traceUnit {N : Type u} [AddCommGroup N] [Module R N]
    (p : N →ₗ[R] M) (hp : Function.Surjective p)
    {k : ℕ} (q : (Fin k → M) →ₗ[R] R) (hq : Function.Surjective q) :
    (1 : R) ∈ AddSubmonoid.closure {b | ∃ (f : N →ₗ[R] R) (x : N), f x = b} := by
  obtain ⟨z, hz⟩ := hq 1
  have hsum : ∑ i, q ((LinearMap.single R (fun _ : Fin k => M) i) (z i)) = 1 := by
    rw [← map_sum]
    change q (∑ i, Pi.single i (z i)) = 1
    rw [LinearMap.sum_single_apply, hz]
  rw [← hsum]
  refine AddSubmonoid.sum_mem _ ?_
  intro j _
  obtain ⟨x, hx⟩ := hp (z j)
  exact AddSubmonoid.subset_closure
    ⟨q.comp ((LinearMap.single R (fun _ : Fin k => M) j).comp p), x, by simp [hx]⟩

lemma pointSep {N : Type u} [AddCommGroup N] [Module R N]
    (i : M →ₗ[R] N) (hi : Function.Injective i) {X : Type u} [AddCommGroup X] [Module R X]
    {k : ℕ} (j : X →ₗ[R] (Fin k → M)) (hj : Function.Injective j)
    (x : X) (hx : x ≠ 0) : ∃ f : X →ₗ[R] N, f x ≠ 0 := by
  by_contra! h
  apply hx
  apply hj
  ext b
  apply hi
  have hh := h (i.comp ((LinearMap.proj b).comp j))
  simpa using hh

-- Every positive dimension up to n divides n factorial. Repeat U to fit
-- that single dimension and restrict each lifting property to a summand.
lemma stageObstruction {K B : Type} [Field K] [Finite K] [Ring B] [Finite B] [Nontrivial B]
    [Algebra K B] (n : ℕ) (X : ModuleCat.{0} B) (fx : Finite X)
    (test : ∀ N : ModuleCat.{0} B, Finite N →
      Nat.card N = Nat.card K ^ n.factorial →
      (1 : B) ∈ AddSubmonoid.closure {b | ∃ (f : N →ₗ[B] B) (x : N), f x = b} →
      (∀ Y : ModuleCat.{0} B, Finite Y → Nat.card Y ≤ Nat.card B →
        ∀ y : Y, y ≠ 0 → ∃ f : Y →ₗ[B] N, f y ≠ 0) →
        ∃ (a c : ℕ) (p : (Fin a → N) →ₗ[B] X) (q : (Fin c → N) →ₗ[B] p.ker),
          a ≤ Nat.card (N →ₗ[B] X) ∧ c ≤ Nat.card (N →ₗ[B] p.ker) ∧
          (∀ f : N →ₗ[B] X, ∃ g : N →ₗ[B] (Fin a → N), p.comp g = f) ∧
          (∀ f : N →ₗ[B] p.ker, ∃ g : N →ₗ[B] (Fin c → N), q.comp g = f) ∧
          LinearMap.id ∉ AddSubmonoid.closure
            {h : q.ker →ₗ[B] q.ker | ∃ (f : q.ker →ₗ[B] N) (g : N →ₗ[B] q.ker), g.comp f = h})
    (U : ModuleCat.{0} B) (hU : IsGeneratorCogenerator U) (hsize : Nat.card U ≤ n) :
    ∃ Z : ModuleCat.{0} (Module.End B U)ᵐᵒᵖ, ¬ HasProjectiveDimensionLE Z 4 := by
  have hfin := hU.1
  have hf : Finite U := Module.finite_of_finite B
  have hB : Module.Finite B (ModuleCat.of B B) := by
    change Module.Finite B B
    infer_instance
  obtain ⟨c, w, hw⟩ := (hU.2 (ModuleCat.of B B) hB).1
  have hn : Nontrivial U := by
    by_contra! hn
    have : Nontrivial (Fin c → U) := hw.nontrivial
    exact not_nontrivial_iff_subsingleton.mpr (by infer_instance) this
  let s : Module K U := Module.compHom U (algebraMap K B)
  have hu : Module.Finite K U := Module.Finite.of_finite
  have hp : 0 < Module.finrank K U := Module.finrank_pos
  have hk : 1 < Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hn : Module.finrank K U ≤ n := by
    have hc : Nat.card U = Nat.card K ^ Module.finrank K U := Module.natCard_eq_pow_finrank
    rw [hc] at hsize
    exact le_trans (Nat.lt_pow_self hk).le hsize
  obtain ⟨t, he⟩ := Nat.dvd_factorial hp hn
  have ht0 : 0 < t := by
    by_contra! ht0
    exact Nat.factorial_ne_zero n (by rw [he, Nat.eq_zero_of_le_zero ht0, mul_zero])
  let N := ModuleCat.of B (Fin t → U)
  let i : U →ₗ[B] (Fin t → U) := LinearMap.single B (fun _ => U) ⟨0, ht0⟩
  let p : (Fin t → U) →ₗ[B] U := LinearMap.proj ⟨0, ht0⟩
  have hip (x : U) : p (i x) = x := by simp [p, i]
  have hi : Function.Injective i := Function.LeftInverse.injective hip
  have hcard : Nat.card N = Nat.card K ^ n.factorial := by
    change Nat.card (Fin t → U) = _
    rw [Nat.card_fun, Nat.card_fin, Module.natCard_eq_pow_finrank (K := K) (V := U), he, pow_mul]
  have hfn : Finite N := by change Finite (Fin t → U); infer_instance
  specialize test N hfn hcard (traceUnit U p (Function.RightInverse.surjective hip) w hw)
  have sep : ∀ Y : ModuleCat.{0} B, Finite Y → Nat.card Y ≤ Nat.card B →
      ∀ y : Y, y ≠ 0 → ∃ f : Y →ₗ[B] N, f y ≠ 0 := by
    intro Y hY _ y hy
    obtain ⟨k, j, hj⟩ := (hU.2 Y Module.Finite.of_finite).2
    exact pointSep U i hi j hj y hy
  obtain ⟨a, c', v, z, _, _, lv, lz, bad⟩ := test sep
  have fX : Module.Finite B X := Module.Finite.of_finite
  obtain ⟨l, r, lr, hr⟩ := evaluation (R := B) N (X := z.ker)
  exact obstruction U hfin ⟨c, w, hw⟩ (fun Y hY => (hU.2 Y hY).2)
    v (liftsFromSummand U i p hip v lv) z (liftsFromSummand U i p hip z lz)
    r (liftsFromSummand U i p hip r lr) (fun hs => bad (hr.mp hs))

-- Transport finite modules, additive generators and lower bounds between
-- universes. The witness to high projective dimension need not be finite.
section Transfer
variable {B : Type} {C : Type u} [Ring B] [Ring C]

lemma upModule (e : B ≃+* C)
    [RingHomInvPair e.toRingHom e.symm.toRingHom] [RingHomInvPair e.symm.toRingHom e.toRingHom]
    (X : ModuleCat.{0} B) :
    ∃ Y : ModuleCat.{u} C, Nonempty (X ≃ₛₗ[e.toRingHom] Y) := by
  let a : Module C X := Module.compHom X e.symm.toRingHom
  let v : X ≃ₛₗ[e.toRingHom] ULift.{u} X :=
    { toFun := ULift.up
      invFun := ULift.down
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change ULift.up (r • x) = ULift.up (e.symm (e r) • x)
        rw [e.symm_apply_apply] }
  exact ⟨ModuleCat.of C (ULift.{u} X), ⟨v⟩⟩

lemma downModule (e : B ≃+* C)
    [RingHomInvPair e.toRingHom e.symm.toRingHom] [RingHomInvPair e.symm.toRingHom e.toRingHom]
    (X : ModuleCat.{u} C) (h : Module.Finite C X) :
    ∃ Y : ModuleCat.{0} B, Module.Finite B Y ∧ Nonempty (Y ≃ₛₗ[e.toRingHom] X) := by
  let a : Module B X := Module.compHom X e.toRingHom
  let p : X →ₛₗ[e.symm.toRingHom] X :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change r • x = e (e.symm r) • x
        rw [e.apply_symm_apply] }
  have hb : Module.Finite B X := Module.Finite.of_surjective p Function.surjective_id
  have hsmall : Small.{0} X := Module.Finite.small.{0} B X
  let t := Shrink.linearEquiv.{0} B X
  let v : Shrink.{0} X ≃ₛₗ[e.toRingHom] X :=
    { t.toAddEquiv with map_smul' := fun r x => t.map_smul r x }
  exact ⟨ModuleCat.of B (Shrink.{0} X), Module.Finite.equiv t.symm, ⟨v⟩⟩

lemma powModel (e : B ≃+* C)
    [RingHomInvPair e.toRingHom e.symm.toRingHom] [RingHomInvPair e.symm.toRingHom e.toRingHom]
    {X : ModuleCat.{0} B} {Y : ModuleCat.{u} C}
    (v : X ≃ₛₗ[e.toRingHom] Y) (n : ℕ) :
    Nonempty ((Fin n → X) ≃ₛₗ[e.toRingHom] (Fin n → Y)) := by
  exact ⟨{ toFun := fun f j => v (f j)
           invFun := fun g j => v.symm (g j)
           left_inv := fun f => funext fun j => v.symm_apply_apply (f j)
           right_inv := fun g => funext fun j => v.apply_symm_apply (g j)
           map_add' := fun f g => funext fun j => v.map_add (f j) (g j)
           map_smul' := fun r f => funext fun j => v.map_smulₛₗ r (f j) }⟩

lemma downGC (e : B ≃+* C)
    [RingHomInvPair e.toRingHom e.symm.toRingHom] [RingHomInvPair e.symm.toRingHom e.toRingHom]
    {X : ModuleCat.{0} B} {Y : ModuleCat.{u} C}
    (v : X ≃ₛₗ[e.toRingHom] Y) (hX : Module.Finite B X) (h : IsGeneratorCogenerator Y) :
    IsGeneratorCogenerator X := by
  refine ⟨hX, ?_⟩
  intro U hu
  obtain ⟨V, ⟨w⟩⟩ := upModule e U
  have hv : Module.Finite C V := Module.Finite.of_surjective w.toLinearMap w.surjective
  obtain ⟨⟨n, q, hq⟩, m, i, hi⟩ := h.2 V hv
  obtain ⟨a⟩ := powModel e v n
  obtain ⟨b⟩ := powModel e v m
  refine ⟨⟨n, w.symm.toLinearMap.comp (q.comp a.toLinearMap), ?_⟩,
    ⟨m, b.symm.toLinearMap.comp (i.comp w.toLinearMap), ?_⟩⟩
  · exact w.symm.surjective.comp (hq.comp a.surjective)
  · exact b.symm.injective.comp (hi.comp w.injective)

lemma upAdd (e : B ≃+* C)
    [RingHomInvPair e.toRingHom e.symm.toRingHom] [RingHomInvPair e.symm.toRingHom e.toRingHom]
    {X : ModuleCat.{0} B} {Y : ModuleCat.{u} C}
    (v : X ≃ₛₗ[e.toRingHom] Y) (h : IsAdditiveGenerator X) : IsAdditiveGenerator Y := by
  have hf := h.1
  refine ⟨Module.Finite.of_surjective v.toLinearMap v.surjective, ?_⟩
  intro V hv
  obtain ⟨U, _, ⟨w⟩⟩ := downModule e V hv
  obtain ⟨n, i, p, hp⟩ := h.2 U (by assumption)
  obtain ⟨a⟩ := powModel e v n
  refine ⟨n, a.toLinearMap.comp (i.comp w.symm.toLinearMap),
    w.toLinearMap.comp (p.comp a.symm.toLinearMap), ?_⟩
  intro y
  change w (p (a.symm (a (i (w.symm y))))) = y
  rw [a.symm_apply_apply, hp, w.apply_symm_apply]

lemma upRep (e : B ≃+* C) (h : RepresentationDimensionGT4 B) :
    RepresentationDimensionGT4 C := by
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  intro Y hy
  obtain ⟨X, hx, ⟨v⟩⟩ := downModule e Y hy.1
  obtain ⟨U, hu⟩ := h X (downGC e v hx hy)
  let d := RingEquiv.op (LinearEquiv.conjRingEquiv v)
  have : RingHomInvPair d.toRingHom d.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  have : RingHomInvPair d.symm.toRingHom d.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  obtain ⟨V, ⟨w⟩⟩ := upModule d U
  refine ⟨V, fun hv => hu ?_⟩
  rw [← projectiveDimension_le_iff,
    ModuleCat.projectiveDimension_eq_of_semiLinearEquiv d (M := U) (N := V) w,
    projectiveDimension_le_iff]
  exact hv

end Transfer

lemma raiseExample (K A : Type) [CommRing K] [IsArtinianRing K]
    [Ring A] [Algebra K A] [Module.Finite K A] (G : ModuleCat.{0} A)
    (hG : IsAdditiveGenerator G) (hd : RepresentationDimensionGT4 (Module.End A G)ᵐᵒᵖ) :
    ∃ (k : Type u) (_ : CommRing k) (_ : IsArtinianRing k)
      (B : Type u) (_ : Ring B) (_ : Algebra k B) (_ : Module.Finite k B)
      (H : ModuleCat.{u} B), IsAdditiveGenerator H ∧
        RepresentationDimensionGT4 (Module.End B H)ᵐᵒᵖ := by
  let e : A ≃+* ULift.{u} A := ULift.ringEquiv.symm
  let d : K ≃+* ULift.{u} K := ULift.ringEquiv.symm
  let r := (e.toRingHom.comp (algebraMap K A)).comp d.symm.toRingHom
  let alg : Algebra (ULift.{u} K) (ULift.{u} A) := r.toAlgebra' (by
    intro a b
    exact ULift.ext _ _ (Algebra.commutes a.down b.down))
  have ha : IsArtinianRing (ULift.{u} K) := IsArtinianRing.of_finite K _
  let ma : Module (ULift.{u} K) (ULift.{u} A) := Algebra.toModule
  let vA : A →ₛₗ[d.toRingHom] (ULift.{u} A) :=
    { e.toAddEquiv.toAddMonoidHom with
      map_smul' := fun a b => ULift.ext _ _ (Algebra.smul_def a b) }
  have hf : Module.Finite (ULift.{u} K) (ULift.{u} A) :=
    Module.Finite.of_surjective vA e.surjective
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  obtain ⟨H, ⟨v⟩⟩ := upModule e G
  exact ⟨ULift.{u} K, inferInstance, ha, ULift.{u} A, inferInstance, alg, hf, H,
    upAdd e v hG, upRep (RingEquiv.op (LinearEquiv.conjRingEquiv v)) hd⟩

-- Transport a generator that attains the upper bound without changing its size.
lemma moveBound {B C : Type} [Ring B] [Ring C] (e : B ≃+* C)
    (X : ModuleCat.{0} B) (hx : IsGeneratorCogenerator X)
    (h : ∀ Z : ModuleCat.{0} (Module.End B X)ᵐᵒᵖ, HasProjectiveDimensionLE Z 4) :
    ∃ Y : ModuleCat.{0} C, IsGeneratorCogenerator Y ∧ Nat.card Y = Nat.card X ∧
      ∀ Z : ModuleCat.{0} (Module.End C Y)ᵐᵒᵖ, HasProjectiveDimensionLE Z 4 := by
  have : RingHomInvPair e.toRingHom e.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  have : RingHomInvPair e.symm.toRingHom e.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  obtain ⟨Y, ⟨v⟩⟩ := upModule e X
  have hX := hx.1
  have hY : Module.Finite C Y := Module.Finite.of_surjective v.toLinearMap v.surjective
  have : RingHomInvPair e.symm.toRingHom e.symm.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  have : RingHomInvPair e.symm.symm.toRingHom e.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  refine ⟨Y, downGC e.symm v.symm hY hx, Nat.card_congr v.toEquiv.symm, ?_⟩
  let d := RingEquiv.op (LinearEquiv.conjRingEquiv v.symm)
  have : RingHomInvPair d.toRingHom d.symm.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  have : RingHomInvPair d.symm.toRingHom d.toRingHom :=
    ⟨by ext; simp, by ext; simp⟩
  intro W
  obtain ⟨V, ⟨w⟩⟩ := upModule d W
  rw [← projectiveDimension_le_iff,
    ModuleCat.projectiveDimension_eq_of_semiLinearEquiv d (M := W) (N := V) w,
    projectiveDimension_le_iff]
  exact h V

-- Only finitely many pairs of addition and multiplication tables have
-- order b. For each table admitting a good generator choose one size.
lemma tableBound (b : ℕ) :
    ∃ D : ℕ, ∀ (B : Type) (_ : Ring B), Finite B → Nat.card B = b →
      ¬ RepresentationDimensionGT4 B →
      ∃ U : ModuleCat.{0} B, IsGeneratorCogenerator U ∧ Nat.card U ≤ D ∧
        ∀ Z : ModuleCat.{0} (Module.End B U)ᵐᵒᵖ, HasProjectiveDimensionLE Z 4 := by
  classical
  let P := fun (f : Fin b → Fin b → Fin b × Fin b) (d : ℕ) =>
    ∃ (C : Type) (_ : Ring C) (i : C ≃ Fin b),
      (∀ x y, f (i x) (i y) = (i (x + y), i (x * y))) ∧
      ∃ V : ModuleCat.{0} C, IsGeneratorCogenerator V ∧ Nat.card V = d ∧
        ∀ Z : ModuleCat.{0} (Module.End C V)ᵐᵒᵖ, HasProjectiveDimensionLE Z 4
  have sel (f) : ∃ d, (∃ m, P f m) → P f d := by
    by_cases h : ∃ m, P f m
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun a => (h a).elim⟩
  choose d hd using sel
  obtain ⟨D, hD⟩ := Finite.exists_le d
  refine ⟨D, ?_⟩
  intro B rB fB hB hbad
  unfold RepresentationDimensionGT4 at hbad
  push Not at hbad
  obtain ⟨X, hx, hx'⟩ := hbad
  let j : B ≃ Fin b := (Finite.equivFin B).trans (finCongr hB)
  let f : Fin b → Fin b → Fin b × Fin b :=
    fun x y => (j (j.symm x + j.symm y), j (j.symm x * j.symm y))
  obtain ⟨C, rC, i, hi, V, hv, hvd, hv'⟩ := hd f
    ⟨Nat.card X, B, rB, j, by intros; simp [f], X, hx, rfl, hx'⟩
  let e : C ≃+* B :=
    { i.trans j.symm with
      map_add' := fun x y => by
        apply j.injective
        simpa [f] using (congrArg Prod.fst (hi x y)).symm
      map_mul' := fun x y => by
        apply j.injective
        simpa [f] using (congrArg Prod.snd (hi x y)).symm }
  obtain ⟨U, hu, heq, hu'⟩ := moveBound e V hv hv'
  exact ⟨U, hu, le_trans (heq.trans hvd).le (hD f), hu'⟩

-- In a minimal failure of generation, every singular endomorphism
-- factors through a smaller module. This forces the local ring test.
section Detection
variable {A : Type} [Ring A] (G : ModuleCat.{0} A)

lemma localTraceSize {X : ModuleCat.{0} A} [Finite G]
    (h : (∀ f g : X →ₗ[A] X, Function.Injective (f + g) → Function.Injective f ∨ Function.Injective g))
    (tr : LinearMap.id ∈ AddSubmonoid.closure
        {a : X →ₗ[A] X | ∃ (f : X →ₗ[A] G) (g : G →ₗ[A] X), g.comp f = a}) :
    Nat.card X ≤ Nat.card G := by
  refine AddSubmonoid.closure_induction
    (motive := fun (f : X →ₗ[A] X) _ => Function.Injective f → Nat.card X ≤ Nat.card G)
    ?_ ?_ ?_ tr (fun _ _ e => e)
  · rintro _ ⟨f, g, rfl⟩ hi
    exact Nat.card_le_card_of_injective f (fun _ _ hxy => hi (congrArg g hxy))
  · intro hi
    exact Nat.card_le_card_of_injective (0 : X →ₗ[A] G) (fun _ _ _ => hi rfl)
  · intro f g _ _ hf hg hi
    exact (h f g hi).elim hf hg

lemma composeTrace {X Y : Type} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    {a : X →ₗ[A] X} (tr : a ∈ AddSubmonoid.closure
        {b : X →ₗ[A] X | ∃ (f : X →ₗ[A] G) (g : G →ₗ[A] X), g.comp f = b})
    (i : Y →ₗ[A] X) (p : X →ₗ[A] Y) :
    p.comp (a.comp i) ∈ AddSubmonoid.closure
        {b : Y →ₗ[A] Y | ∃ (f : Y →ₗ[A] G) (g : G →ₗ[A] Y), g.comp f = b} := by
  induction tr using AddSubmonoid.closure_induction with
  | mem a ha =>
    obtain ⟨f, g, rfl⟩ := ha
    exact AddSubmonoid.subset_closure ⟨f.comp i, p.comp g, rfl⟩
  | zero => simp
  | add a b _ _ ha hb =>
    rw [LinearMap.add_comp, LinearMap.comp_add]
    exact add_mem ha hb

lemma smallerRange {X : Type} [AddCommGroup X] [Module A X] [Finite X] (f : X →ₗ[A] X)
    (h : ¬ Function.Injective f) : Nat.card f.range < Nat.card X := by
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite f.range
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective f.rangeRestrict f.surjective_rangeRestrict
    (fun hi => h fun _ _ e => hi (Subtype.ext e))

lemma detect [Finite A] [Finite G] (gap : H1)
    (tr : (∀ X : ModuleCat.{0} A, Finite X →
      Nat.card X ≤ Nat.card A ^ ((Nat.log 2 (Nat.card A)) ^ 2 * (Nat.log 2 (Nat.card G) + 1)) →
      LinearMap.id ∈ AddSubmonoid.closure
        {a : X →ₗ[A] X | ∃ (f : X →ₗ[A] G) (g : G →ₗ[A] X), g.comp f = a})) :
    IsAdditiveGenerator G := by
  classical
  suffices hall : ∀ X : ModuleCat.{0} A, Finite X → LinearMap.id ∈ AddSubmonoid.closure
      {a : X →ₗ[A] X | ∃ (f : X →ₗ[A] G) (g : G →ₗ[A] X), g.comp f = a} by
    refine ⟨Module.Finite.of_finite, ?_⟩
    intro X hx
    have hf : Finite X := Module.finite_of_finite A
    obtain ⟨n, p, _, eq⟩ := evaluation (R := A) G (X := X)
    obtain ⟨t, ht⟩ := eq.mpr (hall X hf)
    exact ⟨n, t, p, fun x => LinearMap.congr_fun ht x⟩
  intro X hx
  induction hn : Nat.card X using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases hs : Nat.card X ≤ Nat.card A ^ ((Nat.log 2 (Nat.card A)) ^ 2 * (Nat.log 2 (Nat.card G) + 1))
    · exact tr X hx hs
    by_contra bad
    have sing (f : X →ₗ[A] X) (hf : ¬ Function.Injective f) :
        f ∈ AddSubmonoid.closure
          {a : X →ₗ[A] X | ∃ (j : X →ₗ[A] G) (p : G →ₗ[A] X), p.comp j = a} := by
      have hlt : Nat.card f.range < n := hn ▸ smallerRange f hf
      have hsmall := ih _ hlt (ModuleCat.of A f.range) (by change Finite f.range; infer_instance) rfl
      exact composeTrace G hsmall f.rangeRestrict f.range.subtype
    have hloc : (∀ f g : X →ₗ[A] X, Function.Injective (f + g) → Function.Injective f ∨ Function.Injective g) := by
      intro f g hi
      by_contra! hfg
      let e := LinearEquiv.ofBijective (f + g) ⟨hi, Finite.injective_iff_surjective.mp hi⟩
      have hsum := add_mem (sing f hfg.1) (sing g hfg.2)
      have hcomp := composeTrace G hsum LinearMap.id e.symm.toLinearMap
      apply bad
      convert hcomp using 1
      ext x
      exact (e.symm_apply_apply x).symm
    obtain hle | ⟨Y, hy, hgt, hlt, hly⟩ := gap A inferInstance inferInstance (Nat.card G) Nat.card_pos X hx hloc
    · exact hs hle
    · exact hgt.not_ge (localTraceSize G hly (ih _ (hlt.trans_eq hn) Y hy rfl))

end Detection

lemma smallWitness (p1 : H1) (p2 : H2) :
    ∃ (K : Type) (_ : Field K) (A : Type) (_ : Ring A) (_ : Algebra K A)
      (_ : Module.Finite K A) (G : ModuleCat.{0} A), IsAdditiveGenerator G ∧
        RepresentationDimensionGT4 (Module.End A G)ᵐᵒᵖ := by
  obtain ⟨b, stages⟩ := p2
  obtain ⟨D, bound⟩ := tableBound b
  obtain ⟨n, hn, K, k, fk, A, a, ka, fa, G, fg, ng, _, _, _, tr, stage⟩ := stages D
  obtain ⟨hb, X, fx, _, test⟩ := stage
  have hg := detect G p1 tr
  let s : Module K G := Module.compHom G (algebraMap K A)
  have t : IsScalarTower K A G := IsScalarTower.of_compHom K A G
  have fe : Finite (Module.End A G) := Finite.of_injective
    (fun f : Module.End A G => (⇑f : G → G)) (fun _ _ hfg => LinearMap.ext (congrFun hfg))
  have fo : Finite (Module.End A G)ᵐᵒᵖ :=
    Finite.of_injective MulOpposite.unop MulOpposite.unop_injective
  refine ⟨K, k, A, a, ka, Module.Finite.of_finite, G, hg, ?_⟩
  by_contra h
  obtain ⟨U, hu, hd, hgood⟩ := bound _ _ fo hb h
  obtain ⟨Z, hz⟩ := stageObstruction (K := K) n X fx test U hu (hd.trans hn)
  exact hz (hgood Z)

theorem main : H1 → H2 → type_of% @OMA.S_mo_286708.main := by
  intro p1 p2
  obtain ⟨K, _, A, _, _, _, G, hg, hd⟩ := smallWitness p1 p2
  exact raiseExample K A G hg hd

end OMA.R_mo_286708_R1
