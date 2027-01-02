import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2.H1.R1 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R2.H1.R2.H1
-- Credit: @Zauberio

/-!
# 2-Step Blum-Micali Composition: `1`-Bit Stretch PRG → `2`-Bit Stretch PRG (`R1.H2.R1.H2.R2.H1.R2.H1.R1`)

Reduces existence of a `2`-bit-stretch polynomial-time PRG (`|G s| = |s| + 2`, advantage `< 1 / 2`)
(`R1.H2.R1.H2.R2.H1.R2.H1`) to existence of a `1`-bit-stretch polynomial-time PRG (`|g s| = |s| + 1`,
all-large-`n` advantage `< 1 / 4`, i.e., `8 * card(D(g(U_n))) < 4 * card(D(U_{n+1})) + 2^(n+1)`) (`H1`).

Setting `G(s) := g(g(s).tail) ++ [(g s).headD false]` gives `|G s| = |s| + 2`. For any polytime
distinguisher `D`, the two-step hybrid `g(g(U_n).tail) ++ [(g U_n).headD false] ≈ g(U_n) ++ U_1 ≈ U_{n+2}`
uses three polytime distinguishers (`D₁(y) = D(g(y.tail) ++ [y.headD false])`, `D₂_false(z) = D(z ++ [false])`,
and `D₂_true(z) = D(z ++ [true])`), summing two `< 1 / 4` bounds to total advantage `< 1 / 2`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2_H1_R1

open ComplexityTheory Finset

private lemma card_fin_succ_head_tail (k : ℕ) (P : List Bool → Bool) :
    (univ.filter fun u : Fin (k + 1) → Bool => P (List.ofFn u) = true).card =
      (univ.filter fun t : Fin k → Bool => P (false :: List.ofFn t) = true).card +
      (univ.filter fun t : Fin k → Bool => P (true :: List.ofFn t) = true).card := by
  have h1 :
      (univ.filter fun u : Fin (k + 1) → Bool => P (List.ofFn u) = true).card =
      (univ.filter fun p : Bool × (Fin k → Bool) => P (p.1 :: List.ofFn p.2) = true).card := by
    refine Finset.card_bij (fun u _ => (u 0, fun j : Fin k => u j.succ)) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      rwa [← List.ofFn_succ (f := u)]
    · intro u₁ _ u₂ _ h
      ext i
      refine Fin.cases (congrArg Prod.fst h) (fun j => congrFun (congrArg Prod.snd h) j) i
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨Fin.cons p.1 p.2, ?_, Prod.ext rfl (funext fun _ => rfl)⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [List.ofFn_succ]; simpa using hp
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.card_filter, add_comm]

private lemma card_fin_succ_snoc (k : ℕ) (P : List Bool → Bool) :
    (univ.filter fun u : Fin (k + 1) → Bool => P (List.ofFn u) = true).card =
      (univ.filter fun z : Fin k → Bool => P (List.ofFn z ++ [false]) = true).card +
      (univ.filter fun z : Fin k → Bool => P (List.ofFn z ++ [true]) = true).card := by
  have h1 :
      (univ.filter fun u : Fin (k + 1) → Bool => P (List.ofFn u) = true).card =
      (univ.filter fun p : (Fin k → Bool) × Bool => P (List.ofFn p.1 ++ [p.2]) = true).card := by
    refine Finset.card_bij (fun u _ => (fun j : Fin k => u j.castSucc, u (Fin.last k))) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and] at hu ⊢
      have hof : List.ofFn (fun j : Fin k => u j.castSucc) ++ [u (Fin.last k)] = List.ofFn u := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]; rfl
          · have hi_eq : i = k := by simp at hi1; omega
            rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_ofFn, hi_eq, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
            rfl
      rw [hof]; exact hu
    · intro u₁ _ u₂ _ h
      ext i
      by_cases hi : i.val < k
      · have h' := congrFun (congrArg Prod.fst h) ⟨i.val, hi⟩
        simpa [Fin.castSucc] using h'
      · have hi_lt := i.isLt
        have hi_eq : i = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        subst hi_eq; exact congrArg Prod.snd h
    · intro p hp
      simp only [mem_filter, mem_univ, true_and] at hp
      refine ⟨Fin.snoc p.1 p.2, ?_, ?_⟩
      · simp only [mem_filter, mem_univ, true_and]
        have hof : List.ofFn (Fin.snoc p.1 p.2) = List.ofFn p.1 ++ [p.2] := by
          apply List.ext_getElem
          · simp
          · intro i hi1 _
            by_cases hik : i < k
            · rw [List.getElem_append_left (by simp [hik]), List.getElem_ofFn, List.getElem_ofFn]
              simpa [Fin.snoc, hik]
            · have hi_eq : i = k := by simp at hi1; omega
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.length_ofFn, hi_eq, Nat.sub_self, List.getElem_cons_zero, List.getElem_ofFn]
              simp [Fin.snoc]
        rw [hof]; exact hp
      · exact Prod.ext (funext fun j => by simp [Fin.snoc]) (by simp [Fin.snoc])
  rw [h1, Finset.card_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, Finset.sum_add_distrib, Finset.card_filter, add_comm]

/-- Existence of a `1`-bit-stretch polynomial-time PRG with all-large-`n` advantage `< 1 / 4`. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool, IsPolyTime g ∧
    (∀ s : List Bool, (g s).length = s.length + 1) ∧
    ∀ D : List Bool → Bool, IsPolyTime D → ∃ N : ℕ, ∀ n ≥ N,
      8 * (univ.filter fun s : Fin n → Bool => D (g (List.ofFn s)) = true).card <
        4 * (univ.filter fun y : Fin (n + 1) → Bool => D (List.ofFn y) = true).card + 2 ^ (n + 1)

/-- Polynomial-time closure for 2-step Blum-Micali composition `G(s) = g(g(s).tail) ++ [(g s).headD false]`
and the three hybrid distinguishers. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g →
    IsPolyTime (fun s : List Bool => g (g s).tail ++ [(g s).headD false])) ∧
  (∀ (g : List Bool → List Bool) (D : List Bool → Bool), IsPolyTime g → IsPolyTime D →
    IsPolyTime (fun y : List Bool => D (g y.tail ++ [y.headD false])) ∧
    IsPolyTime (fun z : List Bool => D (z ++ [false])) ∧
    IsPolyTime (fun z : List Bool => D (z ++ [true])))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2.H1 := by
  rintro ⟨g, hg, hglen, hgsec⟩ ⟨hGpoly, hDpoly⟩
  let G : List Bool → List Bool := fun s => g (g s).tail ++ [(g s).headD false]
  have hGlen : ∀ s : List Bool, (G s).length = s.length + 2 := by
    intro s
    simp only [G, List.length_append, List.length_singleton, hglen, List.length_tail]
    omega
  refine ⟨G, hGpoly g hg, hGlen, fun D hD m => ?_⟩
  obtain ⟨hD1, hD2f, hD2t⟩ := hDpoly g D hg hD
  obtain ⟨N₁, hN₁⟩ := hgsec (fun y => D (g y.tail ++ [y.headD false])) hD1
  obtain ⟨N₂, hN₂⟩ := hgsec (fun z => D (z ++ [false])) hD2f
  obtain ⟨N₃, hN₃⟩ := hgsec (fun z => D (z ++ [true])) hD2t
  let n := max m (max N₁ (max N₂ N₃))
  refine ⟨n, le_max_left _ _, ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_max_right _ _)
  have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hn3 : N₃ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hb1 := hN₁ n hn1
  have hb2f := hN₂ n hn2
  have hb2t := hN₃ n hn3
  have hmid :
      (univ.filter fun y : Fin (n + 1) → Bool => D (g (List.ofFn y).tail ++ [(List.ofFn y).headD false]) = true).card =
      (univ.filter fun s : Fin n → Bool => D (g (List.ofFn s) ++ [false]) = true).card +
      (univ.filter fun s : Fin n → Bool => D (g (List.ofFn s) ++ [true]) = true).card := by
    have h := card_fin_succ_head_tail n (fun y => D (g y.tail ++ [y.headD false]))
    simp only [List.tail_cons, List.headD_cons] at h
    exact h
  have htop :
      (univ.filter fun y : Fin (n + 2) → Bool => D (List.ofFn y) = true).card =
      (univ.filter fun z : Fin (n + 1) → Bool => D (List.ofFn z ++ [false]) = true).card +
      (univ.filter fun z : Fin (n + 1) → Bool => D (List.ofFn z ++ [true]) = true).card :=
    card_fin_succ_snoc (n + 1) D
  dsimp only [G] at hb1 hb2f hb2t ⊢
  rw [hmid] at hb1
  rw [htop, pow_succ]
  omega

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R2_H1_R2_H1_R1
