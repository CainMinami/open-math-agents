import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-
Two-way split of hypothesis H4 (3, 4) of Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1 (word 0x3569807,
star pair (0, 2)) into individual representative cases H1 and H2.
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x3569807 : ℕ).testBit (e.1.1.val * (15 - e.1.1.val) / 2 + e.1.2.val - e.1.1.val - 1) = false)).image
    (fun e : Q => (Sum.inl (Sum.inl e) : P))
private def A : Fin 8 → P → Bool := fun a => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false)
private def star (a : Fin 8) : Finset P := S.filter (fun p => A a p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star (fun b => b.1)

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private def repA : Finset (Finset P) :=
  {{pt 1 3, pt 5 7}, {pt 1 4, pt 6 7}, {pt 1 5, pt 3 7}, {pt 3 5, pt 4 6}}

private def repB : Finset (Finset P) :=
  {{pt 1 3, pt 6 7}, {pt 1 4, pt 5 7}, {pt 1 5, pt 3 7}, {pt 3 5, pt 4 6}}

/-- Representative 3 at star pair (0, 2). -/
def H1 : Prop := ¬ ∃ F : Finset Block, Cover F ∧ At F 0 2 repA

/-- Representative 4 at star pair (0, 2). -/
def H2 : Prop := ¬ ∃ F : Finset Block, Cover F ∧ At F 0 2 repB

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H4 := by
  intro h1 h2
  rintro ⟨F, ⟨h95, hu, hi, he, hc6, hc7, hc8⟩, k, hk, hat⟩
  have hcov : Cover F := ⟨h95, hu, hi, he, hc6, hc7, hc8⟩
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl
  · exact h1 ⟨F, hcov, hat⟩
  · exact h2 ⟨F, hcov, hat⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
