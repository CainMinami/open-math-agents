-- corrects: mo-392387
import Mathlib

/-!
https://mathoverflow.net/questions/392387

取有限全序字母表的标准骨架。在 n 个字母上放一个词，从位置 n+1
开始编号。其位置集须属于第 n 级 Schreier 族。零级至多含一个位置，
下一级把词切成至多首位置那么多的低一级连续块，允许用空块补齐。
Blocks 使用左闭右开区间。词本身不记录切法。

态射为严格保序的字母替换，要求替换后的词是目标词的子序列。
同一个字母在词中出现多次时必须作同样的替换。
-/
namespace OMA.S_mo_392387_c2
open CategoryTheory

inductive Blocks (R : ℕ → ℕ → Prop) : ℕ → ℕ → ℕ → Prop
  | nil (a) : Blocks R 0 a a
  | cons {t a b c} : R a b → Blocks R t b c → Blocks R (t+1) a c

def admiss : ℕ → ℕ → ℕ → Prop
  | 0, a, b => a ≤ b ∧ b ≤ a+1
  | k+1, a, b => Blocks (admiss k) a a b

structure Word where
  size : ℕ
  letters : List (Fin size)
  valid : admiss size (size+1) (size+1+letters.length)

def Arrow (X Y : Word) :=
  {f : Fin X.size → Fin Y.size // StrictMono f ∧ (X.letters.map f).Sublist Y.letters}

instance : Category Word where
  Hom := Arrow
  id X := ⟨id, strictMono_id, by simp⟩
  comp f g := ⟨g.val ∘ f.val, g.property.1.comp f.property.1, by
    rw [← List.map_map]
    exact (f.property.2.map g.val).trans g.property.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def carrier : Word ⥤ FintypeCat where
  obj X := FintypeCat.of (Fin X.size)
  map f := FintypeCat.homMk f.val
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev Fiber (n : ℕ) := {X : Word // Nat.card (carrier.obj X) = n}

theorem main : carrier.Faithful ∧
    (∀ X Y : Word, Nonempty (X ≅ Y) ↔ X = Y) ∧
    (∃ X Y : Word, X.size < Y.size ∧ ∃ f g : X ⟶ Y, f ≠ g) ∧
    (∀ n, Finite (Fiber n)) ∧
    Computable (fun n => Nat.card (Fiber n)) ∧
    ∀ f : ℕ → ℕ, Nat.Primrec f → ∃ N, ∀ n ≥ N, f n < Nat.card (Fiber n) := by sorry

end OMA.S_mo_392387_c2
