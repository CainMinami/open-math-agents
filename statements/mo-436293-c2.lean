-- corrects: mo-436293
import Mathlib

/-!
MathOverflow 436293，eti902 的 Jucys–Murphy elements and permutation modules。
https://mathoverflow.net/questions/436293

给 Young 图的格子任选一个编号，行、列和编号均从 0 开始。一个 tabloid 记录每个数所在的行。
半标准表 T 的 James 同态在 tabloid 基上的系数由一个对角轨道给出，
即在源表每行内重排 T 的条目，所得不同的目标 tabloid 各计一次。
将这个映射限制到列交错和生成的 Specht 模上就得到半标准同态。

用联合正交投影分离权。对任意选取的半标准同态族 F，先从投影后的
polytabloid 的像中选出像之和的基 C，再以投影后的 tabloid 补成基 B。
取空族即给出纯 tabloid 构造。取全族时，题中所述 James 分解意味着
C 已张成整个置换模。此处的构造不依赖该分解定理。另给出每个同态在每个联合权上的精确像公式。
-/

namespace OMA.S_mo_436293_c2

noncomputable section
open Equiv

abbrev Sn (n : ℕ) := Equiv.Perm (Fin n)

structure Shape (n : ℕ) where
  cell : Fin n ↪ Fin n × Fin n
  lower : ∀ k r c, r ≤ (cell k).1 → c ≤ (cell k).2 → ∃ j, cell j = (r, c)

variable {n : ℕ}

def row (μ : Shape n) (i : Fin n) := (μ.cell i).1
def col (μ : Shape n) (i : Fin n) := (μ.cell i).2

abbrev Tabloid (μ : Shape n) :=
  {x : Fin n → Fin n // ∃ g : Sn n, ∀ i, x i = row μ (g i)}

def base (μ : Shape n) : Tabloid μ := ⟨row μ, 1, fun _ => rfl⟩

def relabel (μ : Shape n) (g : Sn n) : Perm (Tabloid μ) where
  toFun x := ⟨fun i => x.val ((g⁻¹ : Sn n) i), by
    obtain ⟨h, hh⟩ := x.property
    exact ⟨h * g⁻¹, fun i => hh _⟩⟩
  invFun x := ⟨x.val ∘ g, by
    obtain ⟨h, hh⟩ := x.property
    exact ⟨h * g, fun i => hh _⟩⟩
  left_inv x := by apply Subtype.ext; funext i; simp
  right_inv x := by apply Subtype.ext; funext i; simp

abbrev M (μ : Shape n) := EuclideanSpace ℂ (Tabloid μ)

def tab (μ : Shape n) := (EuclideanSpace.basisFun (Tabloid μ) ℂ).toBasis

def act (μ : Shape n) (g : Sn n) : M μ ≃ₗᵢ[ℂ] M μ :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (relabel μ g)

def X (μ : Shape n) (i : Fin n) : Module.End ℂ (M μ) :=
  ∑ k ∈ Finset.Iio i, (act μ (swap k i)).toLinearEquiv.toLinearMap

def weight (μ : Shape n) (χ : Fin n → ℂ) : Submodule ℂ (M μ) :=
  ⨅ i, Module.End.eigenspace (X μ i) (χ i)

def proj (μ : Shape n) (χ : Fin n → ℂ) : M μ →ₗ[ℂ] M μ :=
  (weight μ χ).starProjection.toLinearMap

def poly (μ : Shape n) (g : Sn n) : M μ :=
  act μ g (∑ h : Sn n, if ∀ i, col μ (h i) = col μ i then
    ((Perm.sign h : ℤˣ) : ℤ) • tab μ (relabel μ h (base μ)) else 0)

def specht (μ : Shape n) := Submodule.span ℂ (Set.range (poly μ))

abbrev SSYT (μ ν : Shape n) :=
  {T : Tabloid ν //
    (∀ i j, row μ i = row μ j → col μ i < col μ j → T.val i ≤ T.val j) ∧
    (∀ i j, col μ i = col μ j → row μ i < row μ j → T.val i < T.val j)}

def incident {μ ν : Shape n} (T : SSYT μ ν) (x : Tabloid μ) (y : Tabloid ν) : Prop :=
  ∃ g : Sn n, relabel μ g (base μ) = x ∧ relabel ν g T.val = y

open Classical in
def james {μ ν : Shape n} (T : SSYT μ ν) : M μ →ₗ[ℂ] M ν :=
  (tab μ).constr ℂ fun x => ∑ y : Tabloid ν, if incident T x y then tab ν y else 0

def tabCandidates (ν : Shape n) : Set (M ν) :=
  {v | ∃ χ x, proj ν χ (tab ν x) = v}

def jamesCandidates (ν : Shape n) (F : ∀ μ : Shape n, SSYT μ ν → Prop) : Set (M ν) :=
  {v | ∃ (μ : Shape n) (T : SSYT μ ν), F μ T ∧
    ∃ χ g, james T (proj μ χ (poly μ g)) = v}

def jamesSum (ν : Shape n) (F : ∀ μ : Shape n, SSYT μ ν → Prop) : Submodule ℂ (M ν) :=
  ⨆ (μ : Shape n) (T : SSYT μ ν) (_ : F μ T), (specht μ).map (james T)

theorem main :
    ∀ (n : ℕ) (ν : Shape n),
    (∀ F : ∀ μ : Shape n, SSYT μ ν → Prop,
      ∃ B C : Set (M ν), LinearIndepOn ℂ id B ∧ Submodule.span ℂ B = ⊤ ∧
        (∀ v ∈ B, ∃ χ : Fin n → ℂ, ∀ i, X ν i v = χ i • v) ∧
        C ⊆ B ∧ C ⊆ jamesCandidates ν F ∧ Submodule.span ℂ C = jamesSum ν F ∧
        B \ C ⊆ tabCandidates ν) ∧
    (∀ (μ : Shape n) (T : SSYT μ ν) (χ : Fin n → ℂ),
      (∀ v, proj ν χ (james T v) = james T (proj μ χ v)) ∧
      (∀ g, proj μ χ (poly μ g) ∈ specht μ) ∧
      weight ν χ ⊓ (specht μ).map (james T) =
        Submodule.span ℂ (Set.range fun g => james T (proj μ χ (poly μ g)))) := by
  sorry

end
end OMA.S_mo_436293_c2
