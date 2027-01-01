-- corrects: mo-275186
import Mathlib

namespace OMA.S_mo_275186_c2

/-!
原图是矩形网格的线图。H 从第 n 行第 i 列向右，V 从该点向下。
有效性条件保证两个端点都在网格内。冲突按同向边和异向边分别列出。
-/
inductive Edge (w : ℕ)
  | H (n : ℕ) (i : Fin w)
  | V (n : ℕ) (i : Fin w)

variable {w : ℕ}

def valid (h : ℕ) : Edge w → Prop
  | .H n i => n < h ∧ i.val + 1 < w
  | .V n _ => n + 1 < h

abbrev Vertex (w h : ℕ) := {e : Edge w // valid h e}

def conflict : Edge w → Edge w → Prop
  | .H n i, .H m j => n = m ∧ j.val = i.val + 1
  | .V n i, .V m j => m = n + 1 ∧ i = j
  | .H n i, .V m j => n = m ∧ (i = j ∨ j.val = i.val + 1)
  | .V n j, .H m i => m = n + 1 ∧ (i = j ∨ j.val = i.val + 1)

def gridLine (w h : ℕ) : SimpleGraph (Vertex w h) where
  Adj x y := conflict x.val y.val ∨ conflict y.val x.val
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := by
    constructor
    rintro ⟨e, _⟩
    cases e <;> simp [conflict]

noncomputable def number (w h : ℕ) : ℕ :=
  Nat.card {s : Set (Vertex w h) // (gridLine w h).IsIndepSet s}

abbrev Mask (w : ℕ) := Finset (Fin w)

def rowOK (above horizontal below : Mask w) : Prop :=
  Disjoint above below ∧ ∀ i ∈ horizontal, i ∉ above ∧ i ∉ below ∧
    ∃ j : Fin w, j.val = i.val + 1 ∧ j ∉ above ∧ j ∉ below ∧ j ∉ horizontal

noncomputable def transfer (w : ℕ) : Matrix (Mask w) (Mask w) ℕ :=
  fun a b => Nat.card {s : Mask w // rowOK a s b}

theorem main : (∀ w h : ℕ, number w h = (transfer w ^ h) ∅ ∅) ∧
    number 4 6 = 1453535 := by sorry

end OMA.S_mo_275186_c2
