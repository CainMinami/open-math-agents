-- corrects: mo-392844
import Mathlib

/-!
MathOverflow 392844. 采用原帖末段提出的到 Sets 的遗忘函子。自由对象是点质量
在所有子集上的取值向量所张成的闭子模。这里允许生成集上的任意函数，
与要求生成元趋于零的泛性质有区别。消失问题的系数取 P，例外次数取 d。
-/

namespace OMA.S_mo_392844_c2

noncomputable section

structure PF (R : Type) [Ring R] [TopologicalSpace R] where
  space : Type
  [add : AddCommGroup space]
  [mod : Module R space]
  [top : TopologicalSpace space]
  [compact : CompactSpace space]
  [haus : T2Space space]
  [td : TotallyDisconnectedSpace space]
  [group : IsTopologicalAddGroup space]
  [act : ContinuousSMul R space]

variable {R : Type} [Ring R] [TopologicalSpace R]

instance : CoeSort (PF R) Type := ⟨PF.space⟩
instance (M : PF R) : AddCommGroup M := M.add
instance (M : PF R) : Module R M := M.mod
instance (M : PF R) : TopologicalSpace M := M.top
instance (M : PF R) : CompactSpace M := M.compact
instance (M : PF R) : T2Space M := M.haus
instance (M : PF R) : TotallyDisconnectedSpace M := M.td
instance (M : PF R) : IsTopologicalAddGroup M := M.group
instance (M : PF R) : ContinuousSMul R M := M.act

def Projective (P : PF R) : Prop :=
  ∀ (X Y : PF R) (q : X →L[R] Y), Function.Surjective q →
    ∀ f : P →L[R] Y, ∃ g : P →L[R] X, ∀ x, q (g x) = f x

def FreeOn {I : Type} (F : PF R) (e : I → F) : Prop :=
  ∀ (M : PF R) (f : I → M), ∃! g : F →L[R] M, ∀ i, g (e i) = f i

def mass (R : Type) [Ring R] {I : Type} (i : I) (A : Set I) : R := by
  classical
  exact if i ∈ A then 1 else 0

variable [IsTopologicalRing R] [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]

def hull (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R] (I : Type) :=
  (Submodule.span R (Set.range (mass R (I := I)))).topologicalClosure

def free (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] (I : Type) : PF R :=
  letI : CompactSpace (hull R I) :=
    isCompact_iff_compactSpace.mp (Submodule.isClosed_topologicalClosure _).isCompact
  { space := hull R I }

def gen (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R] {I : Type} (i : I) :
    free R I :=
  (⟨mass R i, Submodule.le_topologicalClosure _ (Submodule.subset_span
    (Set.mem_range_self i))⟩ : hull R I)

def Retract (P F : PF R) : Prop :=
  ∃ (a : P →L[R] F) (b : F →L[R] P), ∀ x, b (a x) = x

/-- 有限对偶基给出有限秩自由模的连续直和因子，即有限生成投射模。
Q 0 是零模，Q (s+1) 对应分解的第 s 项。 -/
structure Resolution (R : Type) [Ring R] [TopologicalSpace R] (p : ℕ) [Fact p.Prime]
    (ε : R →+* ℤ_[p]) (d : ℕ) where
  Q : ℕ → PF R
  D : ∀ n, Q (n+1) →L[R] Q n
  start : Subsingleton (Q 0)
  stop : ∀ n, d + 1 < n → Subsingleton (Q n)
  last : Nontrivial (Q (d+1))
  dual : ∀ n, ∃ (k : ℕ) (a : Q n →L[R] (Fin k → R)) (v : Fin k → Q n),
    ∀ x, ∑ i, (a x i) • v i = x
  aug : Q 1 →+ ℤ_[p]
  cont : Continuous aug
  lin : ∀ r x, aug (r • x) = ε r * aug x
  onto : Function.Surjective aug
  exactAug : ∀ x, aug x = 0 ↔ ∃ y, D 1 y = x
  exactD : ∀ n x, D (n+1) x = 0 ↔ ∃ y, D (n+2) y = x

variable {p : ℕ} [Fact p.Prime] {ε : R →+* ℤ_[p]} {d : ℕ}

/-- 用分解上的连续 Hom 计算上同调。 -/
def Vanishes (C : Resolution R p ε d) (M : PF R) (s : ℕ) : Prop :=
  ∀ f : C.Q (s+1) →L[R] M, (∀ x, f (C.D (s+1) x) = 0) →
    ∃ b : C.Q s →L[R] M, ∀ x, b (C.D s x) = f x

def cycles (C : Resolution R p ε d) (M : PF R) (s : ℕ) :
    AddSubgroup (C.Q (s+1) →L[R] M) where
  carrier := {f | ∀ x, f (C.D (s+1) x) = 0}
  zero_mem' := fun _ => rfl
  add_mem' := by intro f g hf hg x; simp [hf x, hg x]
  neg_mem' := by intro f hf x; simp [hf x]

/-- 顶次上同调同构于 p 进整数，以满同态及其核表示。 -/
def TopPD (C : Resolution R p ε d) (M : PF R) : Prop :=
  ∃ h : cycles C M d →+ ℤ_[p], Function.Surjective h ∧
    ∀ f, h f = 0 ↔ ∃ b : C.Q d →L[R] M, ∀ x, b (C.D d x) = f.val x

/-- 由对所有 profinite 代数的泛性质指定完备群代数。 -/
def Completed (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
    (R : Type) [Ring R] [TopologicalSpace R] [Algebra ℤ_[p] R] (ι : G →* R) : Prop :=
  Continuous ι ∧ ∀ (S : Type) [Ring S] [TopologicalSpace S] [IsTopologicalRing S]
    [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S] [Algebra ℤ_[p] S]
    [ContinuousSMul ℤ_[p] S] (u : G →* S), Continuous u →
    ∃! φ : R →ₐ[ℤ_[p]] S, Continuous φ ∧ ∀ g, φ (ι g) = u g

theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G],
    (∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup)) →
    ∀ (R : Type) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
      [CompactSpace R] [T2Space R] [TotallyDisconnectedSpace R]
      [Algebra ℤ_[p] R] [ContinuousSMul ℤ_[p] R] (ι : G →* R),
    Completed p G R ι →
    (∀ I : Type, FreeOn (free R I) (gen R) ∧ Projective (free R I)) ∧
    (∀ P : PF R, Projective P ↔ ∃ I : Type, Retract P (free R I)) ∧
    ∀ (ε : R →ₐ[ℤ_[p]] ℤ_[p]), Continuous ε → (∀ g, ε (ι g) = 1) →
    ∀ (d : ℕ) (C : Resolution R p ε.toRingHom d),
    let reg : PF R := { space := R }
    TopPD C reg → (∀ s, s ≠ d → Vanishes C reg s) →
    ∀ P : PF R, Projective P → ∀ s, s ≠ d → Vanishes C P s := by
  sorry

end
end OMA.S_mo_392844_c2
