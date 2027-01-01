import OMAStatements.S_mo_108937_c2

/-!
正则模的等型投影、轨道张成和平均的基本性质沿用 mo-108937 的证明。
下文用有界行列式的剩余类表代替任意群元和任意平均层，
再证明这些表足以同时生成向量并分离 Whittaker 函数。
-/

open scoped MonoidAlgebra BigOperators
open OMA.S_mo_108937_c2

namespace OMA.S_mo_108937_c2

private theorem sum_regularIdempotents {Q : Type} [Group Q] [Finite Q] :
    ∑ a ∈ typeTable Q, regularIdempotent a = 1 := by
  classical
  let := regularDecomposition (Q := Q)
  exact DirectSum.sum_support_decompose
    (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) 1

private theorem regularIdempotent_mem {Q : Type} [Group Q] [Finite Q]
    (a : isotypicComponents ℂ[Q] ℂ[Q]) : regularIdempotent a ∈ a.val := by
  classical
  let := regularDecomposition (Q := Q)
  exact (DirectSum.decompose
    (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) 1 a).property

private theorem action_mem_isotypic {R W S : Type} [Ring R] [AddCommGroup W] [Module R W]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] (x : W) {a : R} (ha : a ∈ isotypicComponent R R S) :
    a • x ∈ isotypicComponent R W S := by
  let f := LinearMap.toSpanSingleton R W x
  suffices isotypicComponent R R S ≤ (isotypicComponent R W S).comap f from this ha
  exact LinearMap.le_comap_isotypicComponent S f

private theorem orbit_span {G W : Type} [Group G] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G W) (hρ : ρ.IsIrreducible) {v : W} (hv : v ≠ 0) :
    Submodule.span ℂ (Set.range fun g : G => ρ g v) = ⊤ := by
  let orbit := Set.range fun g : G => ρ g v
  let σ : Subrepresentation ρ :=
    ⟨Submodule.span ℂ orbit, fun g => by
      change Submodule.span ℂ orbit ≤ (Submodule.span ℂ orbit).comap (ρ g)
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨g * k, by simp⟩⟩
  have htop := (hρ.eq_bot_or_eq_top σ).resolve_left fun h => hv <| by
    have hm : v ∈ σ.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
    rw [h] at hm
    exact hm
  exact congrArg Subrepresentation.toSubmodule htop

section

variable {O : Type} [CommRing O] [IsLocalRing O]
  [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
variable {F : Type} [Field F] [Algebra O F]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (GL₂ F) V)

omit [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] in
private theorem congruence_antitone : Antitone (congruence O) := by
  intro m l h g hg
  let f := Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := IsLocalRing.maximalIdeal O) h)
  have hf : (reduction O m) g = Matrix.GeneralLinearGroup.map f ((reduction O l) g) := rfl
  change (reduction O m) g = 1
  rw [hf, show (reduction O l) g = 1 from hg, map_one]

omit [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] in
private theorem fixedAt_mono : Monotone (fixedAt O ρ) := by
  intro m l h v hv g
  exact hv ⟨g.val, congruence_antitone h g.property⟩

private theorem finiteAverage_eq_self (m l : ℕ) (x : fixedAt O ρ l)
    (hx : (x : V) ∈ fixedAt O ρ m) : finiteAverage O ρ m l x = x := by
  let : Fintype (averagingGroup O m l) := Fintype.ofFinite _
  let : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  apply Representation.averageMap_id
  rintro ⟨q, hq⟩
  obtain ⟨g, hg, rfl⟩ := hq
  exact Subtype.ext (hx ⟨g, hg⟩)

end

section Precision
open IsLocalRing Matrix
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hp : Irreducible ϖ)
    {F : Type} [Field F] [Algebra O F] [IsFractionRing O F]
    {V : Type} [AddCommGroup V] [Module ℂ V]

private abbrev red (O : Type) [CommRing O] [IsLocalRing O] (s : ℕ) :
    Mat O →+* Residues O s := (Ideal.Quotient.mk (maximalIdeal O ^ s)).mapMatrix

include hp in
private theorem precision {A B : Mat O} {s : ℕ} :
    red O s B = red O s A ↔ ∃ C : Mat O, B = A + (ϖ ^ s) • C := by
  have entry (x y : O) :
      Ideal.Quotient.mk (maximalIdeal O ^ s) x = Ideal.Quotient.mk _ y ↔
        ∃ c, x - y = ϖ ^ s * c := by
    rw [Ideal.Quotient.eq, hp.maximalIdeal_eq, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    rfl
  constructor
  · intro h
    have he (i j : Fin 2) := (entry (B i j) (A i j)).mp
      (congrArg (fun T : Residues O s => T i j) h)
    choose c hc using he
    refine ⟨Matrix.of c, ?_⟩
    ext i j
    exact (sub_eq_iff_eq_add'.mp (hc i j))
  · rintro ⟨C, rfl⟩
    ext i j
    apply (entry _ _).mpr
    exact ⟨C i j, add_sub_cancel_left _ _⟩

private theorem unit_of_red {U : Mat O} {n : ℕ} (h : red O (n+1) U = 1) :
    IsUnit U.det := by
  let f := Ideal.Quotient.mk (maximalIdeal O ^ (n + 1))
  have hu : f U.det = 1 := by
    rw [RingHom.map_det]
    change (red O (n+1) U).det = 1
    rw [h, det_one]
  have hx : U.det - 1 ∈ maximalIdeal O ^ (n + 1) :=
    Ideal.Quotient.eq.mp (hu.trans (map_one f).symm)
  have hy : U.det - 1 ∈ maximalIdeal O := Ideal.pow_le_self (by omega) hx
  apply IsLocalRing.notMem_maximalIdeal.mp
  intro hz
  have h1 := (maximalIdeal O).sub_mem hz hy
  rw [sub_sub_cancel] at h1
  exact IsLocalRing.notMem_maximalIdeal.mpr isUnit_one h1

/- 若 B - A = ϖ^(d+n+1) C 且 ϖ^d = det(A) r，则
   B = A (1 + ϖ^(n+1) r adj(A) C)。括号内矩阵模极大理想等于恒等矩阵。 -/
include hp in
private theorem right_error {A B : Mat O} {d n : ℕ} (ha : A.det ∣ ϖ ^ d)
    (he : red O (d + (n+1)) B = red O (d + (n+1)) A) :
    ∃ u : GL₂ O, u ∈ congruence O (n+1) ∧ B = A * (u : Mat O) := by
  obtain ⟨C, hc⟩ := (precision hp).mp he
  obtain ⟨r, hr⟩ := ha
  let U := 1 + (ϖ ^ (n+1)) • (r • (adjugate A * C))
  have hu : red O (n+1) U = 1 := by
    rw [← map_one (red O (n+1))]
    exact (precision hp).mpr ⟨_, rfl⟩
  refine ⟨GeneralLinearGroup.mk'' U (unit_of_red hu), Units.ext hu, ?_⟩
  change B = A * U
  rw [hc, pow_add, hr, mul_comm (A.det * r)]
  simp only [U, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, mul_adjugate,
    Matrix.smul_mul, one_mul, mul_smul, smul_comm r A.det]

private theorem entry_congruent {l : ℕ} {u : GL₂ O} (hu : u ∈ congruence O l) :
    red O l (u : Mat O) = 1 :=
  congrArg Units.val (show reduction O l u = 1 from hu)

/- 上、下两个幺幂矩阵分别固定 v，乘积左上角为 1+c。
   因此新向量变换律中的 ω(1+c) 在 v 上的作用平凡。 -/
omit [IsFractionRing O F] in
private theorem new_fixed {ρ : Representation ℂ (GL₂ F) V} {ω : Fˣ →* ℂˣ}
    {n : ℕ} {v : V} (hv : newLevelCondition O ρ ω n v) :
    v ∈ fixedAt O ρ n := by
  unfold newLevelCondition at hv
  split at hv
  · subst n
    exact hv
  intro g
  let k := g.val
  let c := k 0 0 - 1
  have hk := entry_congruent g.property
  have he (i j : Fin 2) : k i j - (1 : Mat O) i j ∈ maximalIdeal O ^ n := by
    apply Ideal.Quotient.eq.mp
    exact congrArg (fun T : Residues O n => T i j)
      (hk.trans (map_one (red O n)).symm)
  have hc : c ∈ maximalIdeal O ^ n := by simpa [c] using he 0 0
  have hk10 : k 1 0 ∈ maximalIdeal O ^ n := by simpa using he 1 0
  let A : GL₂ O := GeneralLinearGroup.mk'' !![1, 1; 0, 1] (by simp [det_fin_two])
  let B : GL₂ O := GeneralLinearGroup.mk'' !![1, 0; c, 1] (by simp [det_fin_two])
  have fixes (t : GL₂ O) (ht : t 1 0 ∈ maximalIdeal O ^ n) (h : t 0 0 = 1) :
      ρ (integralMap O F t) v = v := by
    obtain ⟨a, ha, ht'⟩ := hv t ht
    have ha' : a = 1 := Units.ext (ha.trans (h ▸ map_one (algebraMap O F)))
    simpa [ha'] using ht'
  have hA := fixes A (show (0 : O) ∈ maximalIdeal O ^ n from Ideal.zero_mem _) rfl
  have hB := fixes B hc rfl
  have hp10 : (A * B) 1 0 = c := by
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hp00 : (A * B) 0 0 = k 0 0 := by
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two, c]
  obtain ⟨a, ha, hab⟩ := hv (A * B) (hp10.symm ▸ hc)
  obtain ⟨b, hb, hkb⟩ := hv k hk10
  have hab' : a = b := Units.ext (ha.trans ((congrArg (algebraMap O F) hp00).trans hb.symm))
  change ρ (integralMap O F k) v = v
  rw [hkb, ← hab', ← hab, map_mul, map_mul, Module.End.mul_apply, hB, hA]

private theorem bound_of_fixed {ρ : Representation ℂ (GL₂ F) V} {n : ℕ} {v : V}
    (hv : v ∈ fixedAt O ρ n) : LevelBound O hp ρ v n := by
  intro d a g
  let A := liftEntries O a.val
  have hc : red O (d + (n+1)) ((g.val : Mat O) * A) = red O (d + (n+1)) A := by
    rw [map_mul, entry_congruent g.property, one_mul]
  obtain ⟨u, hu, he⟩ := right_error hp a.property hc
  have he' : integralMap O F g.val * translate O F hp a =
      translate O F hp a * integralMap O F u := by
    apply Units.ext
    have heF := congrArg (algebraMap O F).mapMatrix he
    rw [map_mul, map_mul] at heF
    exact heF
  have hvu : ρ (integralMap O F u) v = v :=
    hv ⟨u, congruence_antitone (Nat.le_succ n) hu⟩
  change ρ (integralMap O F g.val) (ρ (translate O F hp a) v) = _
  rw [← Module.End.mul_apply, ← map_mul, he', map_mul, Module.End.mul_apply, hvu]

private theorem clear_entries (O : Type) [CommRing O] [IsDomain O]
    (F : Type) [Field F] [Algebra O F] [IsFractionRing O F] (g : GL₂ F) :
    ∃ (z : Fˣ) (A : Mat O), A.det ≠ 0 ∧
      (algebraMap O F).mapMatrix A = ((GeneralLinearGroup.scalar (Fin 2) z * g : GL₂ F) : Mat F) := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    (fun ij : Fin 2 × Fin 2 => g ij.1 ij.2)
  have hh (i j : Fin 2) : ∃ x : O, algebraMap O F x = (b : O) • g i j := hb (i,j)
  choose c hc using hh
  let z := Units.mk0 (algebraMap O F (b : O))
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property)
  let A : Mat O := Matrix.of c
  have he : (algebraMap O F).mapMatrix A =
      ((GeneralLinearGroup.scalar (Fin 2) z * g : GL₂ F) : Mat F) := by
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← smul_eq_diagonal_mul]
    ext i j
    change algebraMap O F (c i j) = algebraMap O F (b : O) * g i j
    rw [hc, Algebra.smul_def]
  refine ⟨z, A, ?_, he⟩
  intro hz
  have hd := (Matrix.isUnits_det_units (GeneralLinearGroup.scalar (Fin 2) z * g)).ne_zero
  rw [← he, ← RingHom.map_det, hz, map_zero] at hd
  exact hd rfl

/- 清分母只用中心元。每个充分大的 d 都适用，因而可以给任一有限线性组合
   选一个共同的 d，在同一个商群上平均。 -/
include hp in
private theorem cover (g : GL₂ F) (n : ℕ) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (a : Rows O ϖ n d) (z : Fˣ) (u : GL₂ O),
      u ∈ congruence O (n+1) ∧
      translate O F hp a = GeneralLinearGroup.scalar (Fin 2) z * g * integralMap O F u := by
  obtain ⟨z, A, ha, he⟩ := clear_entries O F g
  obtain ⟨D, hD⟩ := IsDiscreteValuationRing.associated_pow_irreducible ha hp
  refine ⟨D, fun d hd => ?_⟩
  let q := red O (d + (n+1)) A
  have hq : red O (d + (n+1)) (liftEntries O q) = red O (d + (n+1)) A := by
    ext i j
    exact Ideal.Quotient.mk_out (q i j)
  have hdv : A.det ∣ ϖ ^ d := hD.dvd.trans (pow_dvd_pow _ hd)
  obtain ⟨u, hu, heq⟩ := right_error hp hdv hq
  have hdet : (liftEntries O q).det ∣ ϖ ^ d := by
    rw [heq, Matrix.det_mul]
    apply dvd_trans _ hdv
    simpa only [mul_one] using mul_dvd_mul (dvd_refl A.det)
      (isUnit_iff_dvd_one.mp (Matrix.isUnits_det_units u))
  refine ⟨⟨q, hdet⟩, z, u, hu, ?_⟩
  apply Units.ext
  change (algebraMap O F).mapMatrix (liftEntries O q) =
    ((GeneralLinearGroup.scalar (Fin 2) z * g : GL₂ F) : Mat F) *
      (algebraMap O F).mapMatrix (u : Mat O)
  rw [heq, map_mul, he]

variable (ρ : Representation ℂ (GL₂ F) V) (ω : Fˣ →* ℂˣ)
    (hω : ∀ (a : Fˣ) (x : V), ρ (GeneralLinearGroup.scalar (Fin 2) a) x = (ω a : ℂ) • x)

include hω in
private theorem cover_action {v : V} {n : ℕ} (hv : v ∈ fixedAt O ρ n) (g : GL₂ F) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (a : Rows O ϖ n d) (z : ℂ),
      z • ρ (translate O F hp a) v = ρ g v := by
  obtain ⟨D, hD⟩ := cover hp g n
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨a, z, u, hu, he⟩ := hD d hd
  have hvu : ρ (integralMap O F u) v = v :=
    hv ⟨u, congruence_antitone (Nat.le_succ n) hu⟩
  refine ⟨a, (ω z : ℂ)⁻¹, ?_⟩
  rw [he, map_mul, Module.End.mul_apply, hvu, map_mul, Module.End.mul_apply, hω,
    inv_smul_smul₀ (ω z).ne_zero]

end Precision

section Elimination

private theorem serial_injective {B : ℕ → Type}
    (order : ∀ d, B d ≃ Fin (Nat.card (B d))) : Function.Injective (serial order) := by
  rintro ⟨d, a⟩ ⟨e, b⟩ h
  obtain ⟨rfl, hb⟩ := Nat.pair_eq_pair.mp h
  have he : a = b := (order d).injective (Fin.ext hb)
  rw [he]

variable {I W : Type} [AddCommGroup W] [Module ℂ W] (code : I → ℕ) (f : I → W)

private theorem pivot_independent (hc : Function.Injective code) :
    LinearIndepOn ℂ f (pivots code f) := by
  let := LinearOrder.lift' code hc
  rw [linearIndepOn_iff_linearIndepOn_finset]
  intro t
  induction t using Finset.induction_on_max with
  | empty => simp
  | insert i t hmax ih =>
    intro h
    have hi : f i ∉ Submodule.span ℂ (f '' {j | code j < code i}) :=
      h (Finset.mem_insert_self i t)
    have ht : (t : Set I) ⊆ pivots code f := fun j hj => h (Finset.mem_insert_of_mem hj)
    rw [Finset.coe_insert]
    refine (ih ht).insert ?_
    have sub : (t : Set I) ⊆ {j | code j < code i} := fun j hj => hmax j hj
    exact fun hm => hi (Submodule.span_mono (Set.image_mono sub) hm)

private theorem pivot_span :
    Submodule.span ℂ (Set.range f) ≤
      Submodule.span ℂ (Set.range fun i : pivots code f => f i.val) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  induction i using (measure code).wf.induction with
  | h i ih =>
    by_cases h : i ∈ pivots code f
    · exact Submodule.subset_span ⟨⟨i,h⟩, rfl⟩
    · have hm : f i ∈ Submodule.span ℂ (f '' {j | code j < code i}) :=
        of_not_not h
      refine Submodule.span_le.mpr ?_ hm
      rintro _ ⟨j, hj, rfl⟩
      exact ih j hj

end Elimination

section Generation
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Finite (O ⧸ IsLocalRing.maximalIdeal O)] {ϖ : O} (hp : Irreducible ϖ)
    {F : Type} [Field F] [Algebra O F] [IsFractionRing O F]
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GL₂ F) V) (ω : Fˣ →* ℂˣ)
    (hirr : ρ.IsIrreducible)
    (hω : ∀ (a : Fˣ) (x : V), ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) a) x = (ω a : ℂ) • x)
    {n : ℕ} {v : V} (m : ℕ)

private theorem projected_mem (h : LevelBound O hp ρ v n) (d : ℕ) (a : Rows O ϖ n d) :
    (quotientAction O ρ m).asModuleEquiv.symm
      (projectLevel O ρ m (d + (n+1)) ⟨ρ (translate O F hp a) v, h d a⟩) ∈
        Submodule.span ℂ (Set.range (column O hp ρ v n m h)) := by
  let y := (quotientAction O ρ m).asModuleEquiv.symm
    (projectLevel O ρ m (d + (n+1)) ⟨ρ (translate O F hp a) v, h d a⟩)
  have hy : (∑ c ∈ typeTable (LevelQuotient O m), regularIdempotent c • y) = y := by
    rw [← Finset.sum_smul, sum_regularIdempotents, one_smul]
  change y ∈ _
  rw [← hy]
  apply Submodule.sum_mem
  intro c hc
  exact Submodule.subset_span ⟨⟨d, a, ⟨c, hc⟩⟩, rfl⟩

include hirr hω in
set_option maxHeartbeats 1000000 in
private theorem columns_span (hv : v ∈ fixedAt O ρ n) (hne : v ≠ 0)
    (h : LevelBound O hp ρ v n) :
    Submodule.span ℂ (Set.range (column O hp ρ v n m h)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  let e := (quotientAction O ρ m).asModuleEquiv
  have hx : (e x : V) ∈ Submodule.span ℂ (Set.range fun g : GL₂ F => ρ g v) := by
    rw [orbit_span ρ hirr hne]
    trivial
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  choose D hD using cover_action hp ρ ω hω hv
  let d := max m (c.support.sup D)
  let l := d + (n+1)
  have hm : m ≤ l := (le_max_left _ _).trans (Nat.le_add_right _ _)
  let xl : fixedAt O ρ l := ⟨e x, fixedAt_mono ρ hm (e x).property⟩
  have cov (g : c.support) := hD g.val d ((Finset.le_sup g.property).trans (le_max_right _ _))
  choose a z hz using cov
  let w (g : c.support) : fixedAt O ρ l := ⟨ρ (translate O F hp (a g)) v, h _ _⟩
  have hsum : (∑ g ∈ c.support.attach, c g.val • z g • w g) = xl := by
    apply Subtype.ext
    change (fixedAt O ρ l).subtype (∑ g ∈ c.support.attach, c g.val • z g • w g) = (e x : V)
    simp only [map_sum, map_smul]
    refine Eq.trans ?_ ((Finset.sum_attach c.support (fun g => c g • ρ g v)).trans hc)
    apply Finset.sum_congr rfl
    intro g _
    exact congrArg (c g.val • ·) (hz g)
  have hfx : e.symm (projectLevel O ρ m l xl) = x := by
    apply e.symm_apply_eq.mpr
    apply Subtype.ext
    change (finiteAverage O ρ m l xl : V) = (e x : V)
    rw [finiteAverage_eq_self ρ m l xl (e x).property]
  rw [← hfx, ← hsum, map_sum, map_sum]
  apply Submodule.sum_mem
  intro g _
  simp only [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (projected_mem hp ρ m h d (a g)))

private noncomputable def sampleMap (Λ : V →ₗ[ℂ] ℂ) :
    (quotientAction O ρ m).asModule →ₗ[ℂ] ((Σ d, Rows O ϖ m d) → ℂ) :=
  LinearMap.pi fun a =>
    (Λ.comp (ρ (translate O F hp a.2))).comp
      ((fixedAt O ρ m).subtype.comp (quotientAction O ρ m).asModuleEquiv.toLinearMap)

omit [Finite (O ⧸ IsLocalRing.maximalIdeal O)] in
include hirr hω in
private theorem sampleMap_ker (Λ : V →ₗ[ℂ] ℂ) (hnorm : Λ v = 1) :
    LinearMap.ker (sampleMap hp ρ m Λ) = ⊥ := by
  let e := (quotientAction O ρ m).asModuleEquiv
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  by_contra hne
  have hn : (e x : V) ≠ 0 := fun hz =>
    hne (e.injective (show e x = e 0 by rw [map_zero]; exact Subtype.ext hz))
  have hker : Submodule.span ℂ (Set.range fun g : GL₂ F => ρ g (e x : V)) ≤
      LinearMap.ker Λ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g, rfl⟩
    obtain ⟨D, hD⟩ := cover_action hp ρ ω hω (e x).property g
    obtain ⟨a, z, ha⟩ := hD D le_rfl
    have hz : Λ (ρ (translate O F hp a) (e x : V)) = 0 := congrFun hx ⟨D, a⟩
    change Λ (ρ g (e x : V)) = 0
    rw [← ha, map_smul, hz, smul_zero]
  rw [orbit_span ρ hirr hn] at hker
  have hv : Λ v = 0 := hker (Submodule.mem_top)
  exact one_ne_zero (hnorm.symm.trans hv)

private theorem weighted_action {Q U : Type} [Group Q] [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ Q U) (a : ℂ[Q]) (L : U →ₗ[ℂ] ℂ) (x : U) :
    L (σ.asAlgebraHom a x) = weighted a (fun q => L (σ q x)) := by
  simp only [Representation.asAlgebraHom_def, MonoidAlgebra.lift_apply, weighted,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]

omit [IsFractionRing O F] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] in
private theorem quotient_out_action (q : LevelQuotient O m) (x : fixedAt O ρ m) :
    (quotientAction O ρ m q x : V) = ρ (integralMap O F (Quotient.out q)) (x : V) := by
  have hq : QuotientGroup.mk' (congruence O m) (Quotient.out q) = q := Quotient.out_eq q
  exact congrArg (fun u => (quotientAction O ρ m u x : V)) hq.symm

omit [IsFractionRing O F] in
private theorem mean_expansion (l : ℕ) (L : V →ₗ[ℂ] ℂ) (x : fixedAt O ρ l) :
    L (projectLevel O ρ m l x : V) =
      weighted (meanElement O m l)
        (fun a => L (ρ (integralMap O F (Quotient.out a.val)) (x : V))) := by
  let σ : Representation ℂ (averagingGroup O m l) (fixedAt O ρ l) :=
    (quotientAction O ρ l).comp (averagingGroup O m l).subtype
  change (L.comp (fixedAt O ρ l).subtype) (σ.asAlgebraHom (meanElement O m l) x) = _
  rw [weighted_action]
  apply congrArg (weighted _)
  funext a
  exact congrArg L (quotient_out_action ρ l a.val x)

set_option maxHeartbeats 800000 in
private theorem eval_column (h : LevelBound O hp ρ v n) (Λ : V →ₗ[ℂ] ℂ)
    (i : Σ d, Batch O ϖ n m d) (g : GL₂ F) :
    Λ (ρ g ((quotientAction O ρ m).asModuleEquiv (column O hp ρ v n m h i) : V)) =
      expansion O hp n m (fun s => Λ (ρ s v)) i g := by
  let L := Λ.comp (ρ g)
  let σ := quotientAction O ρ m
  let x : fixedAt O ρ (i.1 + (n+1)) := ⟨ρ (translate O F hp i.2.1) v, h _ _⟩
  let y := projectLevel O ρ m (i.1 + (n+1)) x
  change (L.comp (fixedAt O ρ m).subtype) (σ.asAlgebraHom (regularIdempotent i.2.2.val) y) = _
  rw [weighted_action]
  unfold expansion
  apply congrArg (weighted _)
  funext q
  change L (quotientAction O ρ m q y : V) = _
  rw [quotient_out_action]
  let M := L.comp (ρ (integralMap O F (Quotient.out q)))
  change M (projectLevel O ρ m (i.1 + (n+1)) x : V) = _
  rw [mean_expansion]
  apply congrArg (weighted _)
  funext a
  simp only [M, L, LinearMap.comp_apply, map_mul, Module.End.mul_apply]
  rfl

end Generation

section RankCriterion

variable {I W : Type} [AddCommGroup W] [Module ℂ W] {J : ℕ → Type}
    (L : W →ₗ[ℂ] ((Σ d, J d) → ℂ))

private noncomputable def window (k : ℕ) : W →ₗ[ℂ] ((Σ d : Fin k, J d.val) → ℂ) :=
  LinearMap.pi fun a => (LinearMap.proj (⟨a.1.val, a.2⟩ : Σ d, J d)).comp L

private theorem ker_window : Antitone (fun k => LinearMap.ker (window L k)) := by
  intro k l h x hx
  have he : window L l x = 0 := hx
  apply LinearMap.mem_ker.mpr
  funext a
  exact congrFun he ⟨⟨a.1.val, a.1.isLt.trans_le h⟩, a.2⟩

variable [FiniteDimensional ℂ W]

/- 有限维时，取样映射的核按包含关系递减。维数最小时已经稳定，
   而所有核的交由 Whittaker 取样的单射性知为零。 -/
private theorem finite_separation (hL : LinearMap.ker L = ⊥) :
    ∃ k, ∀ l ≥ k, Function.Injective (window L l) := by
  classical
  let K := fun k => LinearMap.ker (window L k)
  have hex : ∃ r, ∃ k, Module.finrank ℂ (K k) = r := ⟨_, 0, rfl⟩
  obtain ⟨k, hk⟩ := Nat.find_spec hex
  have he (l : ℕ) (hl : k ≤ l) : K l = K k := by
    apply Submodule.eq_of_le_of_finrank_le (ker_window L hl)
    rw [hk]
    exact Nat.find_min' hex ⟨l, rfl⟩
  refine ⟨k, fun l hl => LinearMap.ker_eq_bot.mp ?_⟩
  change K l = ⊥
  rw [he l hl]
  apply bot_unique
  intro x hx
  rw [← hL]
  apply LinearMap.mem_ker.mpr
  funext a
  let t := max k (a.1 + 1)
  have ht : window L t x = 0 := by
    apply LinearMap.mem_ker.mp
    change x ∈ K t
    rw [he t (le_max_left _ _)]
    exact hx
  exact congrFun ht ⟨⟨a.1, (Nat.lt_succ_self _).trans_le (le_max_right _ _)⟩, a.2⟩

private theorem finite_columns (code : I → ℕ) (f : I → W)
    (b : Module.Basis (pivots code f) ℂ W) (hb : ∀ i, b i = f i.val) :
    ∃ k, ∀ l ≥ k, Submodule.span ℂ (f '' {i | code i < l}) = ⊤ := by
  classical
  let : Finite (pivots code f) := Module.Finite.finite_basis b
  let : Fintype (pivots code f) := Fintype.ofFinite _
  let t := Finset.univ.sup (fun i : pivots code f => code i.val)
  refine ⟨t + 1, fun l hl => top_unique ?_⟩
  rw [← b.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i, rfl⟩
  have hi : code i.val ≤ t := Finset.le_sup (f := fun j : pivots code f => code j.val)
    (Finset.mem_univ i)
  exact ⟨i.val, lt_of_le_of_lt hi hl, (hb i).symm⟩

private theorem full_iff {U : Type} [AddCommGroup U] [Module ℂ U] (A : W →ₗ[ℂ] U)
    (s : Set W) :
    Module.finrank ℂ (Submodule.span ℂ (A '' s)) = Module.finrank ℂ W ↔
      (Submodule.span ℂ s = ⊤ ∧ Function.Injective A) := by
  rw [Submodule.span_image]
  constructor
  · intro he
    have hs := Submodule.finrank_map_le A (Submodule.span ℂ s)
    have htop := Submodule.eq_top_of_finrank_eq
      ((Submodule.span ℂ s).finrank_le.antisymm (he.ge.trans hs))
    rw [htop, Submodule.map_top] at he
    have hk := A.finrank_range_add_finrank_ker
    rw [he] at hk
    exact ⟨htop, LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega))⟩
  · rintro ⟨hs, hi⟩
    rw [hs, Submodule.map_top]
    exact LinearMap.finrank_range_of_inj hi

private theorem rank_criterion (hL : LinearMap.ker L = ⊥) (code : I → ℕ) (f : I → W)
    (b : Module.Basis (pivots code f) ℂ W) (hb : ∀ i, b i = f i.val) :
    rankTest code (pivots code f) (fun k => window L k ∘ f) (Module.finrank ℂ W) := by
  have hiff (k : ℕ) :
      Module.finrank ℂ (Submodule.span ℂ ((window L k ∘ f) '' {i | code i < k})) =
        Module.finrank ℂ W ↔
      Submodule.span ℂ (f '' {i | code i < k}) = ⊤ ∧ Function.Injective (window L k) := by
    rw [Set.image_comp, full_iff]
  constructor
  · obtain ⟨k, hk⟩ := finite_separation L hL
    obtain ⟨l, hl⟩ := finite_columns code f b hb
    exact ⟨max k l, (hiff _).mpr ⟨hl _ (le_max_right _ _), hk _ (le_max_left _ _)⟩⟩
  · intro k hk
    obtain ⟨hs, hi⟩ := (hiff k).mp hk
    ext i
    have iff_i : i ∈ pivots code (window L k ∘ f) ↔ i ∈ pivots code f := by
      change window L k (f i) ∉ Submodule.span ℂ ((window L k ∘ f) '' {j | code j < code i}) ↔
        f i ∉ Submodule.span ℂ (f '' {j | code j < code i})
      rw [Set.image_comp, Submodule.apply_mem_span_image_iff_mem_span hi]
    constructor
    · intro ha
      refine ⟨lt_of_not_ge ?_, iff_i.mpr ha⟩
      intro hki
      apply ha
      have he : f i ∈ Submodule.span ℂ (f '' {j | code j < k}) := by rw [hs]; trivial
      exact Submodule.span_mono (Set.image_mono
        (show {j | code j < k} ⊆ {j | code j < code i} from fun _ hj =>
          lt_of_lt_of_le hj hki)) he
    · intro ha
      exact iff_i.mp ha.2

end RankCriterion

end OMA.S_mo_108937_c2

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_mo_108937_c2.main := by
  intro O _ _ _ _ _ F _ _ _ _ V _ _ ρ ω ψ Λ n v₀ hirr hsm hω hψ hψne hΛ hn hnew hnorm ϖ hp
  have hv : v₀ ≠ 0 := by
    intro h
    simp [h] at hnorm
  have hfix := new_fixed hnew
  have h := bound_of_fixed hp hfix
  refine ⟨h, ?_⟩
  intro m perm
  let order := fun d => (perm d).trans (Finite.equivFin _)
  let f := column O hp ρ v₀ n m h
  let P := pivots (serial order) f
  have hi : LinearIndependent ℂ (fun i : P => f i.val) :=
    (pivot_independent _ f (serial_injective order)).linearIndependent
  have hs : ⊤ ≤ Submodule.span ℂ (Set.range fun i : P => f i.val) :=
    (columns_span hp ρ ω hirr hω m hfix hv h).ge.trans (pivot_span _ f)
  let b : Module.Basis P ℂ (quotientAction O ρ m).asModule := Module.Basis.mk hi hs
  have hb (i : P) : b i = f i.val := Module.Basis.mk_apply _ _ i
  have hL := sampleMap_ker hp ρ ω hirr hω m Λ hnorm
  refine ⟨b, hb, ?_, b.linearIndependent.map' (sampleMap hp ρ m Λ) hL, ?_, ?_⟩
  · intro i
    rw [hb]
    let c := i.val.2.2.val
    obtain ⟨S, hS, hc⟩ := c.property
    have he := regularIdempotent_mem c
    rw [hc] at he
    exact ⟨S, hS, hc, action_mem_isotypic _ he⟩
  · intro i t g
    rw [hb, map_mul, Module.End.mul_apply, hΛ]
    exact congrArg (ψ t * ·) (eval_column hp ρ m h Λ i.val g)
  · intro hfin
    have ht : scalarTable O hp n m (fun g => Λ (ρ g v₀)) =
        fun k => window (sampleMap hp ρ m Λ) k ∘ f := by
      funext k i a
      exact (eval_column hp ρ m h Λ i (translate O F hp a.2)).symm
    rw [ht]
    exact rank_criterion _ hL (serial order) f b hb
