-- corrects: opg-direct-proof-of-a-theorem-about-compact-funcoids
import Mathlib

/-!
# 紧 funcoid 的直接证明
来源 https://www.openproblemgarden.org/op/direct_proof_of_a_theorem_about_compact_funcoids

保留两条猜想，并把直接证明具体化为三个可独立检验的构造及其充分性。
提升只用自反性。关系缩小只用复合不等式。核心点只依赖第一个超滤子，
对所有与它相关的超滤子同时生效。最后的充分性仅从这些见证推出等式，
不要求分离性、紧性或一致空间结构。这里采用子原子积。
-/

namespace OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids_c2

/-- `δ` is (the relation `X [f]* Y` of) a funcoid from `A` to `B`. -/
def IsFuncoid {A B : Type} (δ : Set A → Set B → Prop) : Prop :=
  (∀ Y, ¬ δ ∅ Y) ∧ (∀ X, ¬ δ X ∅) ∧
    (∀ X X' Y, δ (X ∪ X') Y ↔ δ X Y ∨ δ X' Y) ∧
    (∀ X Y Y', δ X (Y ∪ Y') ↔ δ X Y ∨ δ X Y')

/-- `⟨f⟩ F`: the image of the filter `F` under the funcoid with relation `δ`. -/
def fcdApp {A B : Type} (δ : Set A → Set B → Prop) (F : Filter A) : Filter B :=
  Filter.generate {T | ∃ X ∈ F, ¬ δ X Tᶜ}

/-- The core part `Cor G` of a filter: the principal filter of the intersection of its members. -/
def cor {B : Type} (G : Filter B) : Filter B := Filter.principal G.ker

/-- Directly compact: `⟨f⟩ F ≠ ⊥` implies `Cor ⟨f⟩ F ≠ ⊥`, for every filter `F`. -/
def DirectlyCompact {A B : Type} (δ : Set A → Set B → Prop) : Prop :=
  ∀ F : Filter A, fcdApp δ F ≠ ⊥ → cor (fcdApp δ F) ≠ ⊥

/-- Compact: `f` and `f⁻¹` are directly compact. -/
def Compact {A B : Type} (δ : Set A → Set B → Prop) : Prop :=
  DirectlyCompact δ ∧ DirectlyCompact (fun Y X => δ X Y)

/-- `T1`-separable endofuncoid: distinct points are not related. -/
def T1Separable {A : Type} (δ : Set A → Set A → Prop) : Prop :=
  ∀ x y : A, δ {x} {y} → x = y

/-- Reflexive endofuncoid: the identity funcoid is below `f`. -/
def FcdReflexive {A : Type} (δ : Set A → Set A → Prop) : Prop :=
  ∀ X Y : Set A, (X ∩ Y).Nonempty → δ X Y

/-- Symmetric endofuncoid: `f = f⁻¹`. -/
def FcdSymmetric {A : Type} (δ : Set A → Set A → Prop) : Prop :=
  ∀ X Y : Set A, δ X Y ↔ δ Y X

/-- The relation of the funcoid `(FCD) g` of a reloid `g`. -/
def fcdOfRld {A : Type} (g : Filter (A × A)) : Set A → Set A → Prop :=
  fun X Y => ∀ V ∈ g, (X ×ˢ Y ∩ V).Nonempty

/-- The diagonal relation `Δ`. -/
def diag (A : Type) : Set (A × A) := {p | p.1 = p.2}

/-- Composition of relations (`F` first, then `G`). -/
def relComp {A : Type} (G F : Set (A × A)) : Set (A × A) :=
  {p | ∃ b, (p.1, b) ∈ F ∧ (b, p.2) ∈ G}

/-- Composition `g ∘ f` of endoreloids. -/
def rldComp {A : Type} (g f : Filter (A × A)) : Filter (A × A) :=
  Filter.generate {K | ∃ F ∈ f, ∃ G ∈ g, K = relComp G F}

/-- The reverse reloid `g⁻¹`. -/
def rldInv {A : Type} (g : Filter (A × A)) : Filter (A × A) := Filter.map Prod.swap g

/-- `𝒳 [f] 𝒴` for filters. -/
def FilterRel {A : Type} (δ : Set A → Set A → Prop) (𝒳 𝒴 : Filter A) : Prop :=
  ∀ X ∈ 𝒳, ∀ Y ∈ 𝒴, δ X Y

/-- The relation `S [f × f]* T` of the (subatomic) product funcoid on `A × A`. -/
def prodRel {A : Type} (δ : Set A → Set A → Prop) (S T : Set (A × A)) : Prop :=
  ∃ a b : Ultrafilter (A × A), S ∈ a ∧ T ∈ b ∧
    FilterRel δ (Filter.map Prod.fst (a : Filter (A × A)))
      (Filter.map Prod.fst (b : Filter (A × A))) ∧
    FilterRel δ (Filter.map Prod.snd (a : Filter (A × A)))
      (Filter.map Prod.snd (b : Filter (A × A)))

/-- `⟨f × f⟩* Δ`, a filter on `A × A` read as a reloid on `A`. -/
def diagImage {A : Type} (δ : Set A → Set A → Prop) : Filter (A × A) :=
  Filter.generate {T | ¬ prodRel δ (diag A) Tᶜ}

/-- 把细于 g 的超滤子沿第一坐标提升到对角线。 -/
def DiagonalLift {A : Type} (δ : Set A → Set A → Prop) (g : Filter (A × A)) : Prop :=
  ∀ b : Ultrafilter (A × A), (b : Filter (A × A)) ≤ g →
    let a := b.map (fun p => (p.1, p.1))
    diag A ∈ a ∧ ∀ i ∈ ({Prod.fst, Prod.snd} : Set (A × A → A)),
      FilterRel δ (Filter.map i (a : Filter (A × A))) (Filter.map i (b : Filter (A × A)))

/-- 每个关系都有一个可沿公共起点复合的细化。 -/
def Shrinks {A : Type} (g : Filter (A × A)) : Prop :=
  ∀ U ∈ g, ∃ V ∈ g, ∀ x y z : A, (x,y) ∈ V → (x,z) ∈ V → (y,z) ∈ U

/-- 同一个核心点控制所有相关超滤子，特别是积的两个投影。 -/
def CoreTransfer {A : Type} (δ : Set A → Set A → Prop) (g : Filter (A × A)) : Prop :=
  ∀ u : Ultrafilter A, ∃ x ∈ (fcdApp δ (u : Filter A)).ker,
    ∀ v : Ultrafilter A, FilterRel δ u v → ∀ U ∈ g, {y | (x,y) ∈ U} ∈ v

theorem main :
    (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      fcdOfRld g = δ → FcdReflexive δ → DiagonalLift δ g) ∧
    (∀ (A : Type) (g : Filter (A × A)), rldComp g (rldInv g) ≤ g → Shrinks g) ∧
    (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      fcdOfRld g = δ → FcdReflexive δ → DirectlyCompact δ → Shrinks g → CoreTransfer δ g) ∧
    (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      DiagonalLift δ g → Shrinks g → CoreTransfer δ g → g = diagImage δ) ∧
    (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      IsFuncoid δ → T1Separable δ → Compact δ →
      Filter.principal (diag A) ≤ g → rldInv g = g → rldComp g g ≤ g →
      fcdOfRld g = δ → g = diagImage δ) ∧
    (∀ (A : Type) (δ : Set A → Set A → Prop) (g : Filter (A × A)),
      IsFuncoid δ → T1Separable δ → Compact δ → FcdReflexive δ → FcdSymmetric δ →
      fcdOfRld g = δ → rldComp g (rldInv g) ≤ g → g = diagImage δ) := by
  sorry

end OMA.S_opg_direct_proof_of_a_theorem_about_compact_funcoids_c2
