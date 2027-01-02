-- corrects: mo-335730
import Mathlib

/-!
Equivalence from a tilting module, https://mathoverflow.net/questions/335730
Credit: @Harry-Jing

What the source asks: for a finite dimensional algebra `A`, a tilting module `T` and `B = End_A(T)`, is the functor
`D Hom_A(-, T)` from the modules with a finite coresolution `0 → X → T_0 → ... → T_n → 0` by objects of `add T` to the
`B`-modules with a finite resolution `0 → C_n → ... → C_0 → Z → 0` by objects of `add D(T)` always an equivalence?
Reiten's survey records this for finite global dimension and calls the general case unknown; the post asks whether it is
known in general, or at least for finite finitistic dimension or for representation-finite algebras.

What this edition states (the question itself, answered positively): for every field `k`, every finite dimensional
`k`-algebra `A` and every tilting module `T`, the functor `D Hom_A(-, T)` does map the first subcategory into the second
and the restricted functor is an equivalence of categories. No hypothesis on global dimension, finitistic dimension or
representation type is made, so both special cases named in the post are included.

Whose result: the thread has no answer; the argument is our own elementary one (see the proof file). No priority is
claimed: the result is close to Miyashita's duality for tilting modules of finite projective dimension (Math. Z. 193,
1986; recalled in https://arxiv.org/abs/2209.11627) and may be known to specialists. Not covered: whether and when this
was settled in the literature, which the post also asks.

What the earlier statement got wrong: it defined neither tilting modules, nor the two subcategories as categories, nor an
equivalence, and only proved that a dual Hom functor preserves one exact sequence, with one example.

Conventions. `A`-modules are left modules (right modules over `A` are left modules over the opposite algebra, so nothing
is lost). `B = Module.End A T` acts on the left of `T` and of `Hom_A(X, T)`, hence on the right of the `k`-duals
`D(T)` and `D Hom_A(X, T)`; right `B`-modules are written as left modules over the opposite ring `Bᵐᵒᵖ`, with the usual
action `(op b • φ) v = φ (b • v)` on a dual space (the instance `dualModule` below). Tilting is meant in the general
(Miyashita) sense: finite projective dimension, no self-extensions in positive degrees, and a finite coresolution of `A`
by `add T`. Finite exact sequences are spliced from short exact ones. Membership in the two subcategories forces finite
generation because `T` and `D(T)` are finitely generated, so it is not listed separately.
-/

namespace OMA.S_mo_335730_c2

open CategoryTheory

universe u

/-- `X` lies in `add M`: it is a direct summand (a retract) of a finite power `M^n`. -/
def InAdd (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M]
    (X : Type u) [AddCommGroup X] [Module R X] : Prop :=
  ∃ (n : ℕ) (i : X →ₗ[R] (Fin n → M)) (p : (Fin n → M) →ₗ[R] X), p ∘ₗ i = LinearMap.id

/-- There is an exact sequence `0 → X → C_0 → C_1 → ... → C_n → 0` with all `C_i` in `add M`. It is given by splicing:
for `n + 1`, a short exact sequence `0 → X → C_0 → Y → 0` and such a sequence of length `n` for `Y`. -/
def HasCoresolution (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ℕ → ModuleCat.{u} R → Prop
  | 0, X => InAdd R M X
  | n + 1, X => ∃ (C Y : ModuleCat.{u} R) (f : X →ₗ[R] C) (g : C →ₗ[R] Y),
      InAdd R M C ∧ Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g ∧
        HasCoresolution R M n Y

/-- There is an exact sequence `0 → C_n → ... → C_1 → C_0 → Z → 0` with all `C_i` in `add M`. It is given by splicing:
for `n + 1`, a short exact sequence `0 → Y → C_0 → Z → 0` and such a sequence of length `n` for `Y`. -/
def HasResolution (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ℕ → ModuleCat.{u} R → Prop
  | 0, Z => InAdd R M Z
  | n + 1, Z => ∃ (C Y : ModuleCat.{u} R) (f : Y →ₗ[R] C) (g : C →ₗ[R] Z),
      InAdd R M C ∧ Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g ∧
        HasResolution R M n Y

/-- The modules with a finite coresolution by `add M` (written with an underline in the source). -/
def coresolved (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ObjectProperty (ModuleCat.{u} R) :=
  fun X => ∃ n, HasCoresolution R M n X

/-- The modules with a finite resolution by `add M` (written with an overline in the source). -/
def resolved (R : Type u) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    ObjectProperty (ModuleCat.{u} R) :=
  fun Z => ∃ n, HasResolution R M n Z

/-- `T` is a tilting `A`-module: finitely generated, of finite projective dimension, with `Ext^i_A(T, T) = 0` for all
`i > 0`, and such that `A` has a finite coresolution by `add T`. -/
structure IsTilting (A : Type u) [Ring A] (T : Type u) [AddCommGroup T] [Module A T] : Prop where
  /-- `T` is finitely generated. -/
  finite : Module.Finite A T
  /-- `T` has finite projective dimension. -/
  projDim : ∃ n : ℕ, HasProjectiveDimensionLE (ModuleCat.of A T) n
  /-- `T` has no self-extensions in positive degrees. -/
  rigid : ∀ i : ℕ, 0 < i → Subsingleton (Abelian.Ext.{u} (ModuleCat.of A T) (ModuleCat.of A T) i)
  /-- The regular module has a finite coresolution by `add T`. -/
  coresolution : coresolved A T (ModuleCat.of A A)

/-- The `k`-dual `D(V) = Hom_k(V, k)` of a left `B`-module `V` is a right `B`-module, that is, a left module over the
opposite ring: `(op b • φ) v = φ (b • v)`. -/
instance dualModule (k B V : Type u) [Field k] [Ring B] [AddCommGroup V] [Module k V] [Module B V]
    [SMulCommClass k B V] : Module Bᵐᵒᵖ (Module.Dual k V) where
  smul b φ :=
    { toFun := fun v => φ (b.unop • v)
      map_add' := fun v w => by rw [smul_add, map_add]
      map_smul' := fun c v => by rw [← smul_comm, map_smul, RingHom.id_apply] }
  one_smul φ := LinearMap.ext fun v => congrArg φ (one_smul B v)
  mul_smul b c φ := LinearMap.ext fun v => congrArg φ (mul_smul c.unop b.unop v)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  add_smul b c φ := LinearMap.ext fun v => (congrArg φ (add_smul b.unop c.unop v)).trans (map_add φ _ _)
  zero_smul φ := LinearMap.ext fun v => (congrArg φ (zero_smul B v)).trans (map_zero φ)

section Functor

variable (k A : Type u) [Field k] [Ring A] [Algebra k A]
variable (T : Type u) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T]

/-- The functor `D Hom_A(-, T)` from `A`-modules to right modules over `B = End_A(T)`, where `D` is the `k`-dual: it
sends `X` to `Hom_k(Hom_A(X, T), k)` and `f : X → Y` to the map `φ ↦ (h ↦ φ (h ∘ f))`. -/
def dualHom : ModuleCat.{u} A ⥤ ModuleCat.{u} (Module.End A T)ᵐᵒᵖ where
  obj X := ModuleCat.of (Module.End A T)ᵐᵒᵖ (Module.Dual k (X →ₗ[A] T))
  map {X Y} f := ModuleCat.ofHom
    { toFun := fun φ =>
        { toFun := fun h => φ (h ∘ₗ f.hom)
          map_add' := fun h h' => by rw [LinearMap.add_comp, map_add]
          map_smul' := fun c h => by rw [LinearMap.smul_comp, map_smul, RingHom.id_apply] }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

end Functor

/-- For every tilting module `T` over a finite dimensional algebra `A`, the functor `D Hom_A(-, T)` maps the modules with
a finite coresolution by `add T` to the right `End_A(T)`-modules with a finite resolution by `add D(T)`, and it is an
equivalence between these two full subcategories. -/
theorem main : ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
    (T : Type u) [AddCommGroup T] [Module A T] [Module k T] [IsScalarTower k A T], IsTilting A T →
    ∃ h : ∀ X : (coresolved A T).FullSubcategory,
        resolved (Module.End A T)ᵐᵒᵖ (Module.Dual k T) (((coresolved A T).ι ⋙ dualHom k A T).obj X),
      ((resolved (Module.End A T)ᵐᵒᵖ (Module.Dual k T)).lift
        ((coresolved A T).ι ⋙ dualHom k A T) h).IsEquivalence := by sorry

end OMA.S_mo_335730_c2
