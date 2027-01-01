import OMAStatements.S_mo_332743_c2
open CategoryTheory CategoryTheory.Limits OMA.S_mo_332743_c2
noncomputable section
namespace LocalModules
open scoped Classical

/- u n 在 n 左侧为一，在 n+1 右侧为零。
part M 由能被某个 u n 固定的元素组成，D 取满足 part M = M 的模。
其中 G = part R 是由所有向右最终为零的连续函数组成的理想。 -/

def u (n : ℕ) : R := ⟨fun x => min 1 (max 0 (n + 1 - x)), by fun_prop⟩

lemma absorb {n m : ℕ} (h : n < m) : u m * u n = u n := by
  ext x
  change min 1 (max 0 ((m : ℝ) + 1 - x)) * min 1 (max 0 ((n : ℝ) + 1 - x)) = _
  have : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
  by_cases hx : x ≤ m
  · rw [min_eq_left (le_max_of_le_right (by linarith)), one_mul]
    rfl
  · change _ = min 1 (max 0 ((n : ℝ) + 1 - x))
    rw [max_eq_left (show (n : ℝ) + 1 - x ≤ 0 by linarith), min_eq_right (show (0 : ℝ) ≤ 1 by norm_num), mul_zero]

def part (M : Type) [AddCommGroup M] [Module R M] : Submodule R M where
  carrier := {x | ∃ n, u n • x = x}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro x y ⟨i, hi⟩ ⟨j, hj⟩
    refine ⟨max i j + 1, ?_⟩
    rw [smul_add]
    congr 1
    · conv_lhs => rhs; rw [← hi]
      rw [← mul_smul, absorb (by omega), hi]
    · conv_lhs => rhs; rw [← hj]
      rw [← mul_smul, absorb (by omega), hj]
  smul_mem' := by
    rintro r x ⟨n, hn⟩
    exact ⟨n, by rw [smul_comm, hn]⟩

def L : ObjectProperty (ModuleCat.{0} R) := fun M => ∀ x : M, x ∈ part M
abbrev D := L.FullSubcategory

instance : L.IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ h x := by
    obtain ⟨n, hn⟩ := h (f x)
    exact ⟨n, (ModuleCat.mono_iff_injective f).mp inferInstance (by rw [map_smul]; exact hn)⟩

instance : L.IsClosedUnderQuotients where
  prop_of_epi {X Y} f _ h y := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).mp inferInstance y
    obtain ⟨n, hn⟩ := h x
    exact ⟨n, by rw [← map_smul, hn]⟩

instance : L.ContainsZero where
  exists_zero := ⟨ModuleCat.of R (Fin 0 → R), ModuleCat.isZero_of_subsingleton _, fun _ =>
    ⟨0, Subsingleton.elim _ _⟩⟩

instance (J : Type) [Category.{0} J] : L.IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro M ⟨p⟩ x
    let q : M ⟶ ModuleCat.of R (M ⧸ part M) := ModuleCat.ofHom (part M).mkQ
    have eq : q = 0 := by
      apply p.isColimit.hom_ext
      intro j
      ext y
      change (part M).mkQ ((p.ι.app j) y) = 0
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      obtain ⟨n, hn⟩ := p.prop_diag_obj j y
      exact ⟨n, (map_smul (p.ι.app j).hom (u n) y).symm.trans (congrArg _ hn)⟩
    apply (Submodule.Quotient.mk_eq_zero _).mp
    exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) x

lemma uniform {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (x : ∀ i, M i) (h : ∀ i, x i ∈ part (M i)) :
    ∃ n, ∀ i, u n • x i = x i := by
  choose k hk using (show ∀ i, ∃ n, u n • x i = x i from h)
  obtain ⟨b, hb⟩ := (Set.finite_range k).bddAbove
  refine ⟨b + 1, fun i => ?_⟩
  have lt : k i < b+1 := Nat.lt_succ_of_le (hb (Set.mem_range_self i))
  conv_lhs => rhs; rw [← hk i]
  rw [← mul_smul, absorb lt, hk]

instance : L.IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    constructor
    rintro M ⟨p⟩ x
    obtain ⟨n, hn⟩ := uniform (M := fun j => p.diag.obj j) (fun j => p.π.app j x)
      (fun j => p.prop_diag_obj j _)
    let v (y : M) : ModuleCat.of R R ⟶ M := ModuleCat.ofHom (LinearMap.toSpanSingleton R M y)
    have eq : v (u n • x) = v x := by
      apply p.isLimit.hom_ext
      intro j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change (p.π.app j).hom (r • u n • x) = (p.π.app j).hom (r • x)
      rw [map_smul, map_smul, map_smul, hn]
    refine ⟨n, ?_⟩
    have e : (1 : R) • u n • x = (1 : R) • x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom eq) 1
    simpa only [one_smul] using e

instance : HasColimits D := ⟨fun _ => inferInstance⟩
instance : PreservesFiniteLimits L.ι := by
  have := L.preservesKernels_ι
  exact Functor.preservesFiniteLimits_of_preservesKernels L.ι

instance : AB5 D where
  ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J L.ι

def obj (M : Type) [AddCommGroup M] [Module R M] : D :=
  ⟨ModuleCat.of R (part M), fun x => by
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, Subtype.ext hn⟩⟩

abbrev G := obj R

def e (n : ℕ) : part R := ⟨u n, n+1, absorb (Nat.lt_succ_self n)⟩

lemma sep : IsSeparator G := by
  rw [isSeparator_def]
  intro X Y f g h
  apply L.ι.map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨n, hn⟩ := X.property x
  let a : G ⟶ X := L.homMk (ModuleCat.ofHom
    ((LinearMap.toSpanSingleton R X.obj x).comp (part R).subtype))
  have eq : f.hom.hom (u n • x) = g.hom.hom (u n • x) :=
    DFunLike.congr_fun (congrArg (fun b : G ⟶ Y => b.hom.hom) (h a)) (e n)
  rw [hn] at eq
  exact eq

instance : IsGrothendieckAbelian.{0} D where
  hasSeparator := ⟨G, sep⟩

lemma fg : generates L (fun A => Module.Finite R A.obj) := by
  intro X Y f g h
  apply L.ι.map_injective
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let S := Submodule.span R ({x} : Set X.obj)
  let i : ModuleCat.of R S ⟶ X.obj := ModuleCat.ofHom S.subtype
  have : Mono i := (ModuleCat.mono_iff_injective i).mpr (Subtype.val_injective)
  let A : D := ⟨_, L.prop_of_mono i X.property⟩
  have fin : Module.Finite R S := Module.Finite.iff_fg.mpr (Submodule.fg_span_singleton x)
  exact DFunLike.congr_fun (congrArg (fun b : A ⟶ Y => b.hom.hom)
    (h A fin (L.homMk i))) (⟨x, Submodule.subset_span (Set.mem_singleton x)⟩ : S)

/- 构造相容的提升。第 n 步的改动被 u n 消去，故在每个固定元素上最终稳定。 -/
set_option maxHeartbeats 800000 in
lemma liftIdeal {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (g : part R →ₗ[R] N) (hf : Function.Surjective f) :
    ∃ a : part R →ₗ[R] M, f.comp a = g := by
  choose y hy using fun n => hf (g (e n))
  let z : ℕ → M := Nat.rec (y 1) (fun n w => w + (1 - u n) • (y (n+2) - w))
  have step (n : ℕ) : z (n+1) = z n + (1 - u n) • (y (n+2) - z n) := rfl
  have proj (n : ℕ) : f (z n) = g (e (n+1)) := by
    induction n with
    | zero => exact hy 1
    | succ n ih =>
      have eq : u n • (e (n+2) - e (n+1)) = 0 := by
        apply Subtype.ext
        change u n * (u (n+2) - u (n+1)) = 0
        rw [mul_sub, mul_comm (u n), absorb (by omega), mul_comm, absorb (by omega), sub_self]
      rw [step, map_add, map_smul, map_sub, hy, ih, ← map_sub, sub_smul, one_smul,
        ← map_smul, eq, map_zero, sub_zero, map_sub, add_sub_cancel]
  have fixed (x : part R) : ∃ n, u n * x.val = x.val := x.property
  choose k hk using fixed
  have stable (x : part R) (m : ℕ) (hm : k x ≤ m) :
      x.val • z m = x.val • z (k x) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      have hx : x.val * u n = x.val := by
        rw [mul_comm]
        rcases h.eq_or_lt with he|hl
        · exact he ▸ hk x
        · conv_lhs => rhs; rw [← hk x]
          rw [← mul_assoc, absorb hl, hk]
      rw [step, smul_add, ← mul_smul, mul_sub, mul_one, hx, sub_self, zero_smul, add_zero, ih]
  let a : part R →ₗ[R] M :=
    { toFun := fun x => x.val • z (k x)
      map_add' := by
        intro x y
        let m := max (k (x+y)) (max (k x) (k y))
        rw [← stable (x+y) m (by unfold m; omega), ← stable x m (by unfold m; omega),
          ← stable y m (by unfold m; omega)]
        exact add_smul x.val y.val _
      map_smul' := by
        intro r x
        let m := max (k (r • x)) (k x)
        rw [← stable (r • x) m (le_max_left _ _), ← stable x m (le_max_right _ _)]
        exact mul_smul r x.val _ }
  refine ⟨a, ?_⟩
  apply LinearMap.ext
  intro x
  change f (x.val • z (k x)) = g x
  rw [map_smul, proj, ← map_smul]
  congr 1
  apply Subtype.ext
  change x.val * u (k x + 1) = x.val
  rw [mul_comm]
  conv_lhs => rhs; rw [← hk x]
  rw [← mul_assoc, absorb (by omega), hk]

instance : Projective G where
  factors {E X} g f _ := by
    have := L.preservesEpimorphisms_ι_of_isNormalMonoCategory
    have epi : Epi f.hom := inferInstanceAs (Epi (L.ι.map f))
    obtain ⟨a, ha⟩ := liftIdeal f.hom.hom g.hom.hom ((ModuleCat.epi_iff_surjective _).mp epi)
    exact ⟨L.homMk (ModuleCat.ofHom a), L.ι.map_injective (ModuleCat.hom_ext ha)⟩

instance : EnoughProjectives D where
  presentation X := by
    have := (isSeparator_iff_epi G).mp sep X
    exact ⟨⟨_, Limits.Sigma.desc fun f : G ⟶ X => f⟩⟩

/- 将任意满射限制到由截断函数固定的元素上，仍然得到满射。
故子范畴中的投射对象也是通常的投射模。 -/
lemma ambient (A : D) [Projective A] : Module.Projective R A.obj := by
  apply Module.Projective.of_lifting_property
  intro M N _ _ _ _ f g hf
  let a : A ⟶ obj N := L.homMk (ModuleCat.ofHom (g.codRestrict (part N) (by
    intro x
    obtain ⟨n, hn⟩ := A.property x
    exact ⟨n, by rw [← map_smul, hn]⟩)))
  let b : obj M ⟶ obj N := L.homMk (ModuleCat.ofHom (f.restrict
    (p := part M) (q := part N) (by
      rintro x ⟨n, hn⟩
      exact ⟨n, by rw [← map_smul, hn]⟩)))
  have epi : Epi b := by
    apply L.ι.epi_of_epi_map
    apply (ModuleCat.epi_iff_surjective _).mpr
    intro y
    change part N at y
    obtain ⟨x, hx⟩ := hf y.val
    obtain ⟨n, hn⟩ := y.property
    refine ⟨(⟨u n • x, n+1, by rw [← mul_smul, absorb (by omega)]⟩ : part M), ?_⟩
    apply Subtype.ext
    change f (u n • x) = y.val
    rw [map_smul, hx, hn]
  obtain ⟨t, ht⟩ := Projective.factors a b
  refine ⟨(part M).subtype.comp t.hom.hom, ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg (fun z : part N => z.val)
    (DFunLike.congr_fun (congrArg (fun d : A ⟶ obj N => d.hom.hom) ht) x)

lemma idempotent (v : R) (hv : IsIdempotentElem v) : v = 0 ∨ v = 1 := by
  have point (x : ℝ) : v x = 0 ∨ v x = 1 :=
    IsIdempotentElem.iff_eq_zero_or_one.mp (show IsIdempotentElem (v x) from
      congrArg (fun a : R => a x) hv.eq)
  by_cases h : ∃ x, v x = 0
  · obtain ⟨x, hx⟩ := h
    left
    ext y
    rcases point y with hy|hy
    · exact hy
    obtain ⟨z, hz⟩ := intermediate_value_univ x y v.continuous
      (show (1/2 : ℝ) ∈ Set.Icc (v x) (v y) by rw [hx, hy]; constructor <;> norm_num)
    rcases point z with h|h <;> linarith
  · right
    ext x
    exact (point x).resolve_left (fun hx => h ⟨x, hx⟩)

/- 有限生成元有共同的截断函数，故在右侧某点评价得到的素理想处秩为零。
有限生成投射模的秩局部常值，零秩集合对应一个幂等元，只能是整个素谱。 -/
set_option maxHeartbeats 800000 in
lemma vanishing (A : D) [Module.Finite R A.obj] [Projective A] : Subsingleton A.obj := by
  have := ambient A
  have := Module.finitePresentation_of_projective R A.obj
  obtain ⟨d, s, hs⟩ := Module.Finite.exists_fin (R := R) (M := A.obj)
  obtain ⟨n, hn⟩ := uniform (M := fun _ : Fin d => A.obj) s (fun i => A.property (s i))
  have ann : 1 - u n ∈ Module.annihilator R A.obj := by
    rw [Module.mem_annihilator]
    intro x
    have hx : x ∈ Submodule.span R (Set.range s) := by rw [hs]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [sub_smul, one_smul, hn, sub_self]
    | zero => rw [smul_zero]
    | add x y _ _ ih jh => rw [smul_add, ih, jh, add_zero]
    | smul r x _ ih => rw [smul_comm, ih, smul_zero]
  let ev : R →+* ℝ :=
    { toFun := fun a => a (n + 1)
      map_one' := rfl
      map_zero' := rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let p : PrimeSpectrum R := ⟨RingHom.ker ev, RingHom.ker_isPrime ev⟩
  have hp : Module.rankAtStalk A.obj p = 0 := by
    rw [Module.rankAtStalk_eq_zero_iff_notMem_support, Module.support_eq_zeroLocus,
      PrimeSpectrum.mem_zeroLocus]
    intro h
    have bad := h ann
    change (1 : ℝ) - min 1 (max 0 ((n : ℝ) + 1 - (n + 1))) = 0 at bad
    norm_num at bad
  obtain ⟨v, hv, eq⟩ := PrimeSpectrum.isClopen_iff.mp
    ((Module.isLocallyConstant_rankAtStalk (R := R) (M := A.obj)).isClopen_fiber 0)
  apply Module.rankAtStalk_eq_zero_iff_subsingleton (R := R) |>.mp
  funext q
  change q ∈ {t | Module.rankAtStalk (R := R) A.obj t = 0}
  rw [eq]
  rcases idempotent v hv with h|h
  · have bad : p ∈ (PrimeSpectrum.basicOpen v : Set (PrimeSpectrum R)) := by rw [← eq]; exact hp
    rw [h, PrimeSpectrum.basicOpen_zero] at bad
    exact False.elim bad
  · rw [h, PrimeSpectrum.basicOpen_one]
    trivial

lemma failure : ¬ generates L (fun A => Module.Finite R A.obj ∧ Projective A) := by
  intro gen
  have eq : 𝟙 G = (0 : G ⟶ G) := by
    apply gen
    rintro A ⟨h₁, h₂⟩ f
    apply L.ι.map_injective
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [(vanishing A).elim x 0, map_zero, map_zero]
  have bad : u 0 = 0 := congrArg (fun z : part R => z.val)
    (DFunLike.congr_fun (congrArg (fun b : G ⟶ G => b.hom.hom) eq) (e 0))
  have := congrArg (fun a : R => a 0) bad
  change min 1 (max 0 (((0 : ℕ) : ℝ) + 1 - 0)) = 0 at this
  norm_num at this

end LocalModules

open LocalModules in
theorem OMA.solution : type_of% @OMA.S_mo_332743_c2.main :=
  ⟨L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, fg, failure⟩

