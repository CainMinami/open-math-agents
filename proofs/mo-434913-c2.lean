import OMAStatements.S_mo_434913_c2

namespace Direct
open OMA.S_mo_434913_c2

variable {α : Type} (f : Set α → α)

/- 从空并开始，反复加入指定点或取任意并。Cut 表示每个阶段
要么包含当前阶段，要么连同它的后继一起被当前阶段包含。
这使所有阶段按包含关系可比，故任意并仍是链。 -/
inductive Stage : Set α → Prop
  | next (s) : Stage s → Stage (insert (f s) s)
  | join (C : Set (Set α)) : (∀ s ∈ C, Stage s) → Stage (⋃₀ C)

def Cut (s : Set α) : Prop :=
  ∀ t, Stage f t → insert (f t) t ⊆ s ∨ s ⊆ t

variable (em : ∀ p : Prop, p ∨ ¬ p)
include em

lemma advance {s : Set α} (hs : Cut f s) (t) (ht : Stage f t) :
    t ⊆ s ∨ insert (f s) s ⊆ t := by
  induction ht with
  | next u hu ih =>
    rcases ih with h | h
    · rcases hs u hu with a | a
      · exact Or.inl a
      · have e : u = s := Set.Subset.antisymm h a
        subst u
        exact Or.inr (fun _ hx => hx)
    · exact Or.inr (fun _ hx => Or.inr (h hx))
  | join C _ ih =>
    rcases em (∃ u ∈ C, insert (f s) s ⊆ u) with ⟨u, hu, h⟩ | hn
    · exact Or.inr (fun _ hx => ⟨u, hu, h hx⟩)
    · left
      rintro x ⟨u, hu, hx⟩
      rcases ih u hu with h | h
      · exact h hx
      · exact False.elim (hn ⟨u, hu, h⟩)

lemma cut (s) (hs : Stage f s) : Cut f s := by
  induction hs with
  | next u _ ih =>
    intro t ht
    rcases advance f em ih t ht with h | h
    · left
      rcases ih t ht with a | a
      · exact fun _ hx => Or.inr (a hx)
      · have e : t = u := Set.Subset.antisymm h a
        subst t
        exact fun _ hx => hx
    · exact Or.inr h
  | join C _ ih =>
    intro t ht
    rcases em (∃ u ∈ C, insert (f t) t ⊆ u) with ⟨u, hu, h⟩ | hn
    · exact Or.inl (fun _ hx => ⟨u, hu, h hx⟩)
    · right
      rintro x ⟨u, hu, hx⟩
      rcases ih u hu t ht with h | h
      · exact False.elim (hn ⟨u, hu, h⟩)
      · exact h hx

variable [PartialOrder α]

/- 若没有极大元，每条链都有严格上界。非链坐标不受限制。 -/
def Good (s : Set α) (x : α) : Prop :=
  IsChain (· ≤ ·) s → ∀ y ∈ s, y < x

lemma impossible (hf : ∀ s, Good s (f s)) : False := by
  have chain : ∀ s, Stage f s → IsChain (· ≤ ·) s := by
    intro s hs
    induction hs with
    | next u _ ih =>
      intro x hx y hy ne
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact False.elim (ne rfl)
      · exact Or.inr (hf u ih y hy).le
      · exact Or.inl (hf u ih x hx).le
      · exact ih hx hy ne
    | join C h ih =>
      rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩ ne
      rcases cut f em u (h u hu) v (h v hv) with a | a
      · exact ih u hu hx (a (Or.inr hy)) ne
      · exact ih v hv (a hx) hy ne
  let S : Set α := ⋃₀ {s | Stage f s}
  have hs : Stage f S := .join _ (fun _ h => h)
  have hm : f S ∈ S := ⟨_, Stage.next S hs, Or.inl rfl⟩
  exact lt_irrefl _ (hf S (chain S hs) _ hm)

/- 含有合格点的开集只能是全空间，故每个因子紧。
若每个乘积点都有不合格坐标，相应开柱集覆盖乘积。
有限个坐标可以逐一修正，故此覆盖没有有限子覆盖。 -/
def factor (s : Set α) : TopologicalSpace α where
  IsOpen U := ∀ x ∈ U, Good s x → ∀ y, y ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter := fun _ _ h k x hx g y => ⟨h x hx.1 g y, k x hx.2 g y⟩
  isOpen_sUnion := by
    rintro C h x ⟨U, hu, hx⟩ g y
    exact ⟨U, hu, h U hu x hx g y⟩

/- 将经典逻辑和有限次更新所需的相等判定显式传入，
使核心推导可独立检查其公理依赖。 -/
lemma reduction (dec : DecidableEq (Set α)) (ty : Tychonoff)
    (hb : ∀ c : Set α, IsChain (· ≤ ·) c → BddAbove c) :
    ∃ m : α, IsMax m := by
  rcases em (∃ m : α, IsMax m) with done | hn
  · exact done
  exfalso
  have good : ∀ s : Set α, ∃ x, Good s x := by
    intro s
    rcases em (IsChain (· ≤ ·) s) with hc | hc
    · obtain ⟨b, h⟩ := hb s hc
      rcases em (∃ x, b < x) with ⟨x, hx⟩ | no
      · exact ⟨x, fun _ y hy => lt_of_le_of_lt (h hy) hx⟩
      · apply False.elim
        apply hn
        refine ⟨b, ?_⟩
        intro x hbx
        rcases em (x ≤ b) with a | a
        · exact a
        · exact False.elim (no ⟨x, lt_of_le_not_ge hbx a⟩)
    · obtain ⟨b, _⟩ := hb ∅ (by intro x hx; exact False.elim hx)
      exact ⟨b, fun h => False.elim (hc h)⟩
  have compact : ∀ s : Set α, @CoverCompact α (factor s) := by
    intro s J U ho cover
    obtain ⟨x, hx⟩ := good s
    obtain ⟨j, hj⟩ := cover x
    exact ⟨[j], fun y => ⟨j, .head _, ho j x hj hx y⟩⟩
  have prod := @ty (Set α) (fun _ => α) factor compact
  let U := fun s : Set α => {g : Set α → α | ¬ Good s (g s)}
  have cover : ∀ g, ∃ s, g ∈ U s := by
    intro g
    rcases em (∃ s, g ∈ U s) with h | h
    · exact h
    · apply False.elim
      apply impossible g em
      intro s
      rcases em (Good s (g s)) with a | a
      · exact a
      · exact False.elim (h ⟨s, a⟩)
  obtain ⟨L, hL⟩ := prod (Set α) U (by
    intro s
    apply TopologicalSpace.GenerateOpen.basic
    refine ⟨s, {x | ¬ Good s x}, ?_, rfl⟩
    exact fun _ bad hg => False.elim (bad hg)) cover
  have finite : ∀ l : List (Set α), ∃ g : Set α → α, ∀ s ∈ l, Good s (g s) := by
    intro l
    induction l with
    | nil =>
      obtain ⟨x, _⟩ := good ∅
      exact ⟨fun _ => x, by intro s h; cases h⟩
    | cons t l ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨x, hx⟩ := good t
      let _ := dec
      refine ⟨fun s => if s = t then x else g s, ?_⟩
      intro s hs
      dsimp only
      split
      next e => subst s; exact hx
      next e =>
        cases hs with
        | head => exact False.elim (e rfl)
        | tail _ h => exact hg s h
  obtain ⟨g, hg⟩ := finite L
  obtain ⟨s, hs, bad⟩ := hL g
  exact bad (hg s hs)

end Direct

theorem OMA.solution : type_of% @OMA.S_mo_434913_c2.main := by
  intro ty α ord hb
  classical
  exact Direct.reduction Classical.em inferInstance ty hb
