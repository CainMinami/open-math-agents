-- corrects: mo-474082
import Mathlib

/-!
https://mathoverflow.net/questions/474082

Kripke–Joyal semantics in sheaves on any space X. Dedekind reals are continuous
real sections. Representatives outside the current open are ignored. A map must
commute with every restriction. We only need the restriction operations of the
target, so the result applies in particular to every sheaf. Internal disjunction
means local choice of a side, and double negation means density of agreement.
Truth values (subobjects of the singleton) are represented by open subsets.
-/
namespace OMA.S_mo_474082_c2

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X]

structure Interval (X : Type) [TopologicalSpace X] where
  a : C(X, ℝ)
  b : C(X, ℝ)
  c : C(X, ℝ)
  ab : ∀ t, a t ≤ b t
  bc : ∀ t, b t ≤ c t

def Point (I : Interval X) (U : Opens X) (x : X → ℝ) : Prop :=
  ContinuousOn x U ∧ ∀ t ∈ U, I.a t ≤ x t ∧ x t ≤ I.c t

def Region (I : Interval X) (U : Opens X) (x : X → ℝ) : Set X :=
  interior ((U : Set X) ∩ {t | x t ≤ I.b t}) ∪
  interior ((U : Set X) ∩ {t | I.b t ≤ x t})

def Cover (I : Interval X) : Prop :=
  ∀ U x, Point I U x → (U : Set X) ⊆ Region I U x

structure Target (X : Type) [TopologicalSpace X] where
  obj : Opens X → Type
  res : ∀ {U V}, V ≤ U → obj U → obj V
  ident : ∀ {U} (s : obj U), res le_rfl s = s
  comp : ∀ {U V W} (h : V ≤ U) (k : W ≤ V) (s : obj U),
    res k (res h s) = res (k.trans h) s

def Stable (S : Target X) : Prop :=
  ∀ U (s t : S.obj U), (∀ V, V ≤ U → (V : Set X).Nonempty →
    ∃ W, ∃ h : W ≤ U, W ≤ V ∧ (W : Set X).Nonempty ∧ S.res h s = S.res h t) → s = t

structure Map (I : Interval X) (S : Target X) (D : Opens X) where
  val : ∀ U, U ≤ D → ∀ x, Point I U x → S.obj U
  natural : ∀ U (d : U ≤ D) x (p : Point I U x) V (h : V ≤ U) y
    (q : Point I V y), EqOn x y V → S.res h (val U d x p) = val V (h.trans d) y q

def Agreement (I : Interval X) (S : Target X) : Prop :=
  ∀ D (f g : Map I S D), (∀ (U : Opens X) d x p, (U : Set X) ⊆ Region I U x →
    f.val U d x p = g.val U d x p) → ∀ U d x p, f.val U d x p = g.val U d x p

def Truth (X : Type) [TopologicalSpace X] : Target X where
  obj U := {A : Set X // IsOpen A ∧ A ⊆ (U : Set X)}
  res {U V} _ A := ⟨A.val ∩ (V : Set X), A.property.1.inter V.isOpen, inter_subset_right⟩
  ident s := Subtype.ext (inter_eq_self_of_subset_left s.property.2)
  comp h k s := Subtype.ext (by exact Set.ext fun _ => ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, k e.2⟩, e.2⟩⟩)

def crossing : Interval ℝ where
  a := ⟨fun t => min t 0, continuous_id.min continuous_const⟩
  b := ⟨fun _ => 0, continuous_const⟩
  c := ⟨fun t => max t 0, continuous_id.max continuous_const⟩
  ab t := min_le_right t 0
  bc t := le_max_right t 0

theorem main :
    (∀ (X : Type) [TopologicalSpace X] (I : Interval X),
      (∀ S : Target X, Stable S → Agreement I S) ∧
      (Agreement I (Truth X) ↔ Cover I) ∧
      ((∀ S : Target X, Agreement I S) ↔ Cover I)) ∧
    ¬ Agreement crossing (Truth ℝ) := by sorry

end OMA.S_mo_474082_c2
