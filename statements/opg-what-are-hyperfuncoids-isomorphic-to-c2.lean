-- corrects: opg-what-are-hyperfuncoids-isomorphic-to
import Mathlib

/-!
# Hyperfuncoid 的像、双射条件与逆映射

原题 https://openproblemgarden.org/op/what_are_hyperfuncoids_isomorphic_to/
沿用 Porton 的幂集版本。关系按图的包含排序，集合 S 生成的主 staroid
由所有与 S 相交的积组成。up 取指定格中生成上界的所有 S。

Γ 的像恰为能用有限个坐标见证不属于关系的 staroid。Γ* 的像为全部 staroid。
下面还对每个指标族分别判定三个目标类的双射性，并在双射成立时给出双侧逆。
-/

namespace OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2

abbrev Point {ι : Type} (A : ι → Type) := ∀ i, A i
abbrev Sides {ι : Type} (A : ι → Type) := ∀ i, Set (A i)
abbrev Graph {ι : Type} (A : ι → Type) := Set (Sides A)

variable {ι : Type} {A : ι → Type}

def box (L : Sides A) : Set (Point A) := {x | ∀ i, x i ∈ L i}

/-- 从空并开始，每次添一个任意积，恰好生成所有有限并。 -/
inductive FiniteUnion (A : ι → Type) : Set (Point A) → Prop where
  | empty : FiniteUnion A ∅
  | cons (L : Sides A) {S} : FiniteUnion A S → FiniteUnion A (box L ∪ S)

def Gamma (A : ι → Type) : Set (Set (Point A)) := {S | FiniteUnion A S}

def GammaStar (A : ι → Type) : Set (Set (Point A)) := {S | Sᶜ ∈ Gamma A}

/-- D 为 Γ 或 Γ*。允许包含空集的滤子。 -/
structure Hyperfuncoid (D : Set (Set (Point A))) where
  sets : Set (Set (Point A))
  inside : sets ⊆ D
  top_mem : Set.univ ∈ sets
  inter_mem : ∀ {S T}, S ∈ sets → T ∈ sets → S ∩ T ∈ sets
  upward : ∀ {S T}, S ∈ sets → T ∈ D → S ⊆ T → T ∈ sets

def principal (S : Set (Point A)) : Graph A := {L | (box L ∩ S).Nonempty}

def meetFCD (D : Set (Set (Point A))) (H : Hyperfuncoid D) : Graph A :=
  {L | ∀ S ∈ H.sets, L ∈ principal S}

def up (D : Set (Set (Point A))) (R : Graph A) : Set (Set (Point A)) :=
  {S | S ∈ D ∧ R ⊆ principal S}

def IsPrestaroid [DecidableEq ι] (R : Graph A) : Prop :=
  ∀ (k : ι) (L : Sides A),
    Function.update L k ∅ ∉ R ∧
    ∀ X Y : Set (A k), Function.update L k (X ∪ Y) ∈ R ↔
      Function.update L k X ∈ R ∨ Function.update L k Y ∈ R

def IsStaroid [DecidableEq ι] (R : Graph A) : Prop :=
  IsPrestaroid R ∧ ∀ L M : Sides A, L ∈ R → (∀ i, L i ⊆ M i) → M ∈ R

def IsCompletaryStaroid (R : Graph A) : Prop :=
  (∀ L M : Sides A, (fun i => L i ∪ M i) ∈ R ↔
    ∃ c : ι → Bool, (fun i => if c i then L i else M i) ∈ R) ∧
  (∀ L : Sides A, (∃ i, L i = ∅) → L ∉ R)

def relax [DecidableEq ι] (s : Finset ι) (L : Sides A) : Sides A :=
  fun i => if i ∈ s then L i else Set.univ

def FiniteDetection [DecidableEq ι] (R : Graph A) : Prop :=
  ∀ L : Sides A, L ∉ R → ∃ s : Finset ι, relax s L ∉ R

/-- 积为空，或至多有限个因子有两个不同的元素。 -/
def FiniteVariation (A : ι → Type) : Prop :=
  ∀ x : Point A, ∃ s : Finset ι, ∀ i ∉ s, ∀ a : A i, a = x i

def BijectiveOnto (D : Set (Set (Point A))) (C : Graph A → Prop) : Prop :=
  Function.Injective (meetFCD D) ∧ Set.range (meetFCD D) = {R | C R}

/-- 左逆等式以及右逆等式，后者同时断言 up R 确实是格上的滤子。 -/
def UpIsInverse (D : Set (Set (Point A))) (C : Graph A → Prop) : Prop :=
  (∀ H : Hyperfuncoid D, up D (meetFCD D H) = H.sets) ∧
  (∀ R, C R → ∃ H : Hyperfuncoid D, H.sets = up D R ∧ meetFCD D H = R)

theorem main :
    ∀ (I : Type) [DecidableEq I] (B : I → Type),
      Set.range (meetFCD (Gamma B)) = {R | IsStaroid R ∧ FiniteDetection R} ∧
      (Function.Injective (meetFCD (Gamma B)) ↔ FiniteVariation B) ∧
      (BijectiveOnto (Gamma B) IsPrestaroid ↔ FiniteVariation B) ∧
      (BijectiveOnto (Gamma B) IsStaroid ↔ FiniteVariation B) ∧
      (BijectiveOnto (Gamma B) IsCompletaryStaroid ↔ FiniteVariation B) ∧
      (∀ C, BijectiveOnto (Gamma B) C → UpIsInverse (Gamma B) C) ∧
      BijectiveOnto (GammaStar B) IsStaroid ∧
      (BijectiveOnto (GammaStar B) IsPrestaroid ↔ FiniteVariation B) ∧
      (BijectiveOnto (GammaStar B) IsCompletaryStaroid ↔ FiniteVariation B) ∧
      (∀ C, BijectiveOnto (GammaStar B) C → UpIsInverse (GammaStar B) C) := by
  sorry

end OMA.S_opg_what_are_hyperfuncoids_isomorphic_to_c2
