import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# Output-Truncation Reduction: `3`-Bit Stretch PRG → `2`-Bit Stretch PRG (`R1.H2.R1.H2.R2.H1.R2.H1.R3`)

Reduces existence of a `2`-bit-stretch polynomial-time PRG (`|G s| = |s| + 2`) (`R1.H2.R1.H2.R2.H1.R2.H1`)
to existence of a `3`-bit-stretch polynomial-time PRG (`|G₃ s| = |s| + 3`) (`H1`) by dropping the first
output bit `G(s) := (G₃ s).tail`. Since `w ↦ w.tail` is a 2-to-1 surjection from `Fin (n + 3) → Bool`
onto `Fin (n + 2) → Bool`, any distinguisher `D` on `n + 2` bits lifts to `D' w = D w.tail` with the
exact same distinguishing advantage.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2_H1_R3

open ComplexityTheory Finset

private lemma card_fin_succ_tail (k : ℕ) (P : List Bool → Bool) :
    (univ.filter fun u : Fin (k + 1) → Bool => P (List.ofFn u).tail = true).card =
      2 * (univ.filter fun t : Fin k → Bool => P (List.ofFn t) = true).card := by
  have h1 :
      (univ.filter fun u : Fin (k + 1) → Bool => P (List.ofFn u).tail = true).card =
      (univ.filter fun p : Bool × (Fin k → Bool) => P (List.ofFn p.2) = true).card := by
    refine Finset.card_bij (fun u _ => (u 0, fun j : Fin k => u j.succ)) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have htail : (List.ofFn u).tail = List.ofFn (fun j : Fin k => u j.succ) := by
        rw [List.ofFn_succ, List.tail_cons]
      rwa [htail] at hu
    · intro u₁ _ u₂ _ h
      ext i
      refine Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨Fin.cons p.1 p.2, ?_, Prod.ext rfl (funext fun _ => rfl)⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [List.ofFn_succ, List.tail_cons]; simpa using hp
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.card_filter, two_mul]

/-- Existence of a `3`-bit-stretch polynomial-time PRG fooling all polytime distinguishers with
advantage `< 1 / 2`. -/
def H1 : Prop :=
  ∃ G₃ : List Bool → List Bool, IsPolyTime G₃ ∧
    (∀ s : List Bool, (G₃ s).length = s.length + 3) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∀ m : ℕ, ∃ n ≥ m,
      2 * 8 * (univ.filter fun s : Fin n → Bool => D (G₃ (List.ofFn s)) = true).card <
        2 * (univ.filter fun y : Fin (n + 3) → Bool => D (List.ofFn y) = true).card + 2 ^ (n + 3)

/-- Polynomial-time closure of dropping the leading bit (`List.tail`) on generator outputs and
distinguisher inputs. -/
def H2 : Prop :=
  (∀ G₃ : List Bool → List Bool, IsPolyTime G₃ → IsPolyTime (fun s : List Bool => (G₃ s).tail)) ∧
  (∀ D : List Bool → Bool, IsPolyTime D → IsPolyTime (fun y : List Bool => D y.tail))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2.H1 := by
  rintro ⟨G₃, hG₃, hlen₃, hsec₃⟩ ⟨hTailG, hTailD⟩
  refine ⟨fun s => (G₃ s).tail, hTailG G₃ hG₃, fun s => by rw [List.length_tail, hlen₃ s]; omega,
    fun D hD m => ?_⟩
  obtain ⟨n, hn, hlt⟩ := hsec₃ (fun y => D y.tail) (hTailD D hD) m
  refine ⟨n, hn, ?_⟩
  dsimp only at hlt ⊢
  rw [card_fin_succ_tail (n + 2) D, pow_succ] at hlt
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2_H1_R3
