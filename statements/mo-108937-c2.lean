-- corrects: mo-108937
import Mathlib

/-!
MathOverflow 108937，按主同余层从新向量构造基。
https://mathoverflow.net/questions/108937

沿用原版的局部域、表示和有限商等型投影的定义。n 为导子指数，
m 为目标主同余层。n = 0 时新向量由整个 GL₂(𝒪) 固定。

取任一素元 ϖ。第 d 批枚举模 𝔭^(d+n+1) 的四个矩阵元，逐项提升，
保留行列式整除 ϖ^d 的矩阵 A。该精度保证右乘的误差落在 K(n+1)，
并保证 π(A)v₀ 已被 K(d+n+1) 固定。先在有限商上平均，再用正则表示
中恒等元的等型分量投影。每批只涉及有限多个指标。

有限表内使用任意编号，批号与表内编号用 Nat.pair 配对。保留不能由
编号更小的列线性表示的列。这个判据在给定表示中只涉及有限个向量。
Whittaker 模型中的基函数由 W₀ 的两重有限和给出。已知不变空间的
有限维数 r 时，同时扩大列和取样范围，所得标量表首次达到秩 r 时
即可停止。此时表中的主元列恰好是上述基的全部指标，包括 r = 0 的情形。
一般的基公式和取样独立性均不预设维数。
-/

namespace OMA.S_mo_108937_c2

open scoped MonoidAlgebra

abbrev GL₂ (R : Type) [CommRing R] := Matrix.GeneralLinearGroup (Fin 2) R

section LocalField

variable (O : Type) [CommRing O] [IsLocalRing O]

abbrev integralMap (F : Type) [Field F] [Algebra O F] : GL₂ O →* GL₂ F :=
  Matrix.GeneralLinearGroup.map (algebraMap O F)

abbrev reduction (m : ℕ) : GL₂ O →* GL₂ (O ⧸ IsLocalRing.maximalIdeal O ^ m) :=
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal O ^ m))

abbrev congruence (m : ℕ) : Subgroup (GL₂ O) := (reduction O m).ker

abbrev LevelQuotient (m : ℕ) := GL₂ O ⧸ congruence O m

instance [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] (m : ℕ) :
    Finite (LevelQuotient O m) := by
  let : Finite (O ⧸ IsLocalRing.maximalIdeal O ^ m) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)) m
  let : Finite (GL₂ (O ⧸ IsLocalRing.maximalIdeal O ^ m)) :=
    Finite.of_injective _ Units.val_injective
  exact Finite.of_injective _ (QuotientGroup.kerLift_injective (reduction O m))

end LocalField

section Representation

variable (O : Type) [CommRing O] [IsLocalRing O]
variable {F : Type} [Field F] [Algebra O F]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

noncomputable abbrev fixedAt (ρ : Representation ℂ (GL₂ F) V) (m : ℕ) : Submodule ℂ V :=
  Representation.invariants ((ρ.comp (integralMap O F)).comp (congruence O m).subtype)

noncomputable abbrev quotientAction (ρ : Representation ℂ (GL₂ F) V) (m : ℕ) :
    Representation ℂ (LevelQuotient O m) (fixedAt O ρ m) :=
  Representation.quotientToInvariants (ρ.comp (integralMap O F)) (congruence O m)

variable {O} in
def unipotent (t : F) : GL₂ F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, t; 0, 1] (by simp [Matrix.det_fin_two])

def newLevelCondition (ρ : Representation ℂ (GL₂ F) V) (ω : Fˣ →* ℂˣ)
    (n : ℕ) (v : V) : Prop :=
  if n = 0 then v ∈ fixedAt O ρ 0 else
    ∀ k : GL₂ O, k 1 0 ∈ IsLocalRing.maximalIdeal O ^ n →
      ∃ a : Fˣ, (a : F) = algebraMap O F (k 0 0) ∧
        ρ (integralMap O F k) v = (ω a : ℂ) • v

abbrev averagingGroup (m l : ℕ) :=
  (congruence O m).map (QuotientGroup.mk' (congruence O l))

/-- 在第 `l` 层上对第 `m` 层主同余子群的像取平均。 -/
noncomputable def finiteAverage [IsNoetherianRing O]
    [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
    (ρ : Representation ℂ (GL₂ F) V) (m l : ℕ) : fixedAt O ρ l →ₗ[ℂ] fixedAt O ρ l := by
  letI := Fintype.ofFinite (averagingGroup O m l)
  letI : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  exact Representation.averageMap ((quotientAction O ρ l).comp (averagingGroup O m l).subtype)

/-- 有限群正则模的等型分解。 -/
noncomputable abbrev regularDecomposition {Q : Type} [Group Q] [Finite Q]
    [DecidableEq (isotypicComponents ℂ[Q] ℂ[Q])] :
    DirectSum.Decomposition (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) := by
  letI : NeZero (Nat.card Q : ℂ) := ⟨by exact_mod_cast (Nat.card_pos (α := Q)).ne'⟩
  exact (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    ((sSupIndep_iff _).mp (sSupIndep_isotypicComponents ℂ[Q] ℂ[Q]))
    ((sSup_eq_iSup' _).symm.trans (sSup_isotypicComponents ℂ[Q] ℂ[Q]))).chooseDecomposition

/-- 正则模中恒等元的指定等型分量。 -/
noncomputable def regularIdempotent {Q : Type} [Group Q] [Finite Q]
    (c : isotypicComponents ℂ[Q] ℂ[Q]) : ℂ[Q] := by
  classical
  letI := regularDecomposition (Q := Q)
  exact DirectSum.idempotent Subtype.val c

noncomputable def typeTable (Q : Type) [Group Q] [Finite Q] :
    Finset (isotypicComponents ℂ[Q] ℂ[Q]) := by
  classical
  letI := regularDecomposition (Q := Q)
  exact (DirectSum.decompose
    (fun c : isotypicComponents ℂ[Q] ℂ[Q] => (c.val : Ideal ℂ[Q])) 1).support

variable [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]

noncomputable def projectLevel (ρ : Representation ℂ (GL₂ F) V) (m l : ℕ) :
    fixedAt O ρ l →ₗ[ℂ] fixedAt O ρ m := by
  refine ((fixedAt O ρ l).subtype.comp (finiteAverage O ρ m l)).codRestrict _ ?_
  intro x
  let : Fintype (averagingGroup O m l) := Fintype.ofFinite _
  let : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have hinv : finiteAverage O ρ m l x ∈
      Representation.invariants ((quotientAction O ρ l).comp (averagingGroup O m l).subtype) :=
    Representation.averageMap_invariant _ _
  intro g
  let q : averagingGroup O m l :=
    ⟨QuotientGroup.mk' (congruence O l) g.val, ⟨g.val, g.property, rfl⟩⟩
  exact congrArg Subtype.val (hinv q)

end Representation

abbrev Mat (R : Type) := Matrix (Fin 2) (Fin 2) R

section Tables

variable (O : Type) [CommRing O] [IsLocalRing O]

abbrev Residues (l : ℕ) := Mat (O ⧸ IsLocalRing.maximalIdeal O ^ l)

noncomputable def liftEntries {l : ℕ} (q : Residues O l) : Mat O :=
  Matrix.of fun i j => Quotient.out (q i j)

abbrev Rows (ϖ : O) (n d : ℕ) :=
  {q : Residues O (d + (n + 1)) // (liftEntries O q).det ∣ ϖ ^ d}

instance [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
    (ϖ : O) (n d : ℕ) : Finite (Rows O ϖ n d) := by
  let : Finite (O ⧸ IsLocalRing.maximalIdeal O ^ (d + (n + 1))) :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian (IsLocalRing.maximalIdeal O)) _
  unfold Rows Residues Mat
  infer_instance

variable [IsDomain O] (F : Type) [Field F] [Algebra O F] [IsFractionRing O F]
  {ϖ : O}

noncomputable def translate (hp : Irreducible ϖ) {n d : ℕ} (a : Rows O ϖ n d) : GL₂ F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero ((algebraMap O F).mapMatrix (liftEntries O a.val)) (by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff (algebraMap O F) (IsFractionRing.injective O F)).mpr
      (ne_zero_of_dvd_ne_zero (pow_ne_zero d hp.ne_zero) a.property))

variable (hp : Irreducible ϖ) {F} {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GL₂ F) V) (v₀ : V) (n : ℕ)

def LevelBound : Prop :=
  ∀ (d : ℕ) (a : Rows O ϖ n d), ρ (translate O F hp a) v₀ ∈ fixedAt O ρ (d + (n + 1))

variable [IsNoetherianRing O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)] (m : ℕ)

abbrev Batch (ϖ : O) (n m d : ℕ) := Rows O ϖ n d × ↥(typeTable (LevelQuotient O m))

noncomputable def column (h : LevelBound O hp ρ v₀ n) (i : Σ d, Batch O ϖ n m d) :
    (quotientAction O ρ m).asModule :=
  regularIdempotent i.2.2.val • (quotientAction O ρ m).asModuleEquiv.symm
    (projectLevel O ρ m (i.1 + (n + 1)) ⟨ρ (translate O F hp i.2.1) v₀, h _ _⟩)

noncomputable def samples (x : (quotientAction O ρ m).asModule) (Λ : V →ₗ[ℂ] ℂ)
    (a : Σ d, Rows O ϖ m d) : ℂ :=
  Λ (ρ (translate O F hp a.2) ((quotientAction O ρ m).asModuleEquiv x : V))

noncomputable def weighted {Q : Type} [Group Q] (a : ℂ[Q]) (w : Q → ℂ) : ℂ :=
  a.coeff.sum fun q c => c * w q

noncomputable def meanElement (m l : ℕ) : ℂ[averagingGroup O m l] := by
  letI := Fintype.ofFinite (averagingGroup O m l)
  letI : Invertible (Fintype.card (averagingGroup O m l) : ℂ) :=
    invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  exact GroupAlgebra.average ℂ (averagingGroup O m l)

/-- 对 W₀ 依次作有限平均和等型投影。每个求和指标只用一个商类代表元。 -/
noncomputable def expansion (W₀ : GL₂ F → ℂ) (i : Σ d, Batch O ϖ n m d) (g : GL₂ F) : ℂ :=
  weighted (regularIdempotent i.2.2.val) fun q =>
    weighted (meanElement O m (i.1 + (n+1))) fun a =>
      W₀ (g * integralMap O F (Quotient.out q) *
        integralMap O F (Quotient.out a.val) * translate O F hp i.2.1)

noncomputable def scalarTable (W₀ : GL₂ F → ℂ) (k : ℕ) (i : Σ d, Batch O ϖ n m d)
    (a : Σ d : Fin k, Rows O ϖ m d.val) : ℂ :=
  expansion O hp n m W₀ i (translate O F hp a.2)

end Tables

noncomputable def serial {B : ℕ → Type} (order : ∀ d, B d ≃ Fin (Nat.card (B d)))
    (i : Σ d, B d) : ℕ :=
  Nat.pair i.1 (order i.1 i.2).val

def pivots {I W : Type} [AddCommGroup W] [Module ℂ W] (code : I → ℕ) (f : I → W) : Set I :=
  {i | f i ∉ Submodule.span ℂ (f '' {j | code j < code i})}

/-- 第 k 步只用编号小于 k 的列和前 k 批取样点。达到目标秩时恢复全体主元。 -/
def rankTest {I : Type} {J : ℕ → Type} (code : I → ℕ) (P : Set I)
    (T : (k : ℕ) → I → J k → ℂ) (r : ℕ) : Prop :=
  let full := fun k => Module.finrank ℂ (Submodule.span ℂ (T k '' {i | code i < k})) = r
  (∃ k, full k) ∧ ∀ k, full k → P = {i | code i < k ∧ i ∈ pivots code (T k)}

set_option maxHeartbeats 1600000 in
theorem main :
    ∀ (O : Type) [CommRing O] [IsDomain O] (hDVR : IsDiscreteValuationRing O),
      letI := hDVR
      ∀ [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (O ⧸ IsLocalRing.maximalIdeal O)]
      (F : Type) [Field F] [CharZero F] [Algebra O F] [IsFractionRing O F]
      (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GL₂ F) V) (ω : Fˣ →* ℂˣ)
      (ψ : AddChar F ℂ) (Λ : V →ₗ[ℂ] ℂ) (n : ℕ) (v₀ : V),
      ρ.IsIrreducible →
      (∀ v : V, ∃ l : ℕ, v ∈ fixedAt O ρ l) →
      (∀ (a : Fˣ) (v : V), ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) a) v = (ω a : ℂ) • v) →
      (∃ j : ℕ, ∀ x : O, x ∈ IsLocalRing.maximalIdeal O ^ j → ψ (algebraMap O F x) = 1) →
      ψ ≠ 1 →
      (∀ (t : F) (v : V), Λ (ρ (unipotent t) v) = ψ t * Λ v) →
      IsLeast {j : ℕ | ∃ v : V, v ≠ 0 ∧ newLevelCondition O ρ ω j v} n →
      newLevelCondition O ρ ω n v₀ → Λ v₀ = 1 →
      ∀ (ϖ : O) (hp : Irreducible ϖ),
        ∃ h : LevelBound O hp ρ v₀ n, ∀ (m : ℕ)
          (perm : ∀ d, Equiv.Perm (Batch O ϖ n m d)),
          let order := fun d => (perm d).trans (Finite.equivFin _)
          let W₀ := fun g => Λ (ρ g v₀)
          let f := column O hp ρ v₀ n m h
          let P := pivots (serial order) f
          let Q := LevelQuotient O m
          let W := (quotientAction O ρ m).asModule
          ∃ b : Module.Basis P ℂ W,
            (∀ i, b i = f i.val) ∧
            (∀ i, ∃ S : Submodule ℂ[Q] ℂ[Q], IsSimpleModule ℂ[Q] S ∧
              i.val.2.2.val.val = isotypicComponent ℂ[Q] ℂ[Q] S ∧
              b i ∈ isotypicComponent ℂ[Q] W S) ∧
            LinearIndependent ℂ (fun i : P => samples O hp ρ m (b i) Λ) ∧
            (∀ (i : P) (t : F) (g : GL₂ F),
              Λ (ρ (unipotent t * g) ((quotientAction O ρ m).asModuleEquiv (b i) : V)) =
                ψ t * expansion O hp n m W₀ i.val g) ∧
            (FiniteDimensional ℂ W →
              rankTest (serial order) P (scalarTable O hp n m W₀) (Module.finrank ℂ W)) := by sorry

end OMA.S_mo_108937_c2
