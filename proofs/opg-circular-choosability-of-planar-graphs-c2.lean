import OMAStatements.S_opg_circular_choosability_of_planar_graphs_c2
import Mathlib

namespace CircChoosAux

def good (p q : ℕ) (x y : Fin p) : Prop :=
  (q : ℤ) ≤ |((x : ℕ) : ℤ) - (y : ℕ)| ∧ |((x : ℕ) : ℤ) - (y : ℕ)| ≤ (p : ℤ) - q

lemma good_symm {p q : ℕ} {x y : Fin p} (h : good p q x y) : good p q y x := by
  unfold good at *; rwa [abs_sub_comm]

noncomputable def bad (p q : ℕ) (x : Fin p) : Finset (Fin p) := by
  classical exact Finset.univ.filter (fun y => ¬ good p q x y)

lemma bad_card (p q : ℕ) (x : Fin p) : (bad p q x).card ≤ 2 * q - 1 := by
  classical
  let f : Fin p → ℤ := fun y =>
    if ((y : ℕ) : ℤ) - (x : ℕ) > (p : ℤ) - q then ((y : ℕ) : ℤ) - (x : ℕ) - p
    else if ((y : ℕ) : ℤ) - (x : ℕ) < -((p : ℤ) - q) then ((y : ℕ) : ℤ) - (x : ℕ) + p
    else ((y : ℕ) : ℤ) - (x : ℕ)
  have h1 : (bad p q x).card ≤ (Finset.Ioo (-(q : ℤ)) q).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro y hy
      simp only [bad, good, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        not_and_or, not_le] at hy
      have hx := x.isLt; have hy' := y.isLt
      simp only [Finset.coe_Ioo, Set.mem_Ioo, f]
      rcases hy with h | h
      · rw [abs_lt] at h; obtain ⟨_, _⟩ := h; split_ifs <;> constructor <;> omega
      · rw [lt_abs] at h; split_ifs <;> constructor <;> omega
    · intro a _ b _ hab
      have ha := a.isLt; have hb := b.isLt
      simp only [f] at hab
      apply Fin.ext
      split_ifs at hab <;> omega
  rw [Int.card_Ioo] at h1
  omega

variable {n d p q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma greedy (hd : ∀ v : Fin n, (Finset.univ.filter (fun u => u < v ∧ G.Adj u v)).card ≤ d)
    (L : Fin n → Finset (Fin p)) (hL : ∀ v, d * (2 * q - 1) + 1 ≤ (L v).card) :
    ∀ k, k ≤ n → ∃ c : Fin n → Fin p, (∀ v : Fin n, v.val < k → c v ∈ L v) ∧
      ∀ u v : Fin n, u.val < k → v.val < k → G.Adj u v → good p q (c u) (c v) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    have hne : ∀ v, (L v).Nonempty := fun v => Finset.card_pos.mp (by have := hL v; omega)
    exact ⟨fun v => (hne v).choose, fun v h => absurd h (Nat.not_lt_zero _),
      fun u _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    intro hk
    obtain ⟨c, hcL, hcG⟩ := ih (by omega)
    let w : Fin n := ⟨k, by omega⟩
    let N := Finset.univ.filter (fun u => u < w ∧ G.Adj u w)
    let B := N.biUnion (fun u => bad p q (c u))
    have hB : B.card ≤ d * (2 * q - 1) :=
      (Finset.card_biUnion_le_card_mul _ _ _ (fun u _ => bad_card p q (c u))).trans
        (Nat.mul_le_mul_right _ (hd w))
    have hpos : 0 < (L w \ B).card := by
      have := Finset.le_card_sdiff B (L w)
      have := hL w
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_sdiff] at hy
    have hgood : ∀ u : Fin n, u.val < k → G.Adj u w → good p q (c u) y := by
      intro u hu ha
      by_contra hg
      apply hy.2
      rw [Finset.mem_biUnion]
      refine ⟨u, ?_, ?_⟩
      · simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.lt_def.mpr hu, ha⟩
      · simp [bad, hg]
    refine ⟨Function.update c w y, ?_, ?_⟩
    · intro v hv
      by_cases hvw : v = w
      · subst hvw; simpa using hy.1
      · rw [Function.update_of_ne hvw]
        apply hcL
        have : v.val ≠ k := fun h => hvw (Fin.ext h)
        omega
    · intro u v hu hv ha
      by_cases huw : u = w
      · by_cases hvw : v = w
        · subst huw; subst hvw; exact absurd ha (G.irrefl)
        · subst huw
          rw [Function.update_self, Function.update_of_ne hvw]
          have : v.val ≠ k := fun h => hvw (Fin.ext h)
          exact good_symm (hgood v (by omega) ha.symm)
      · have hu' : u.val ≠ k := fun h => huw (Fin.ext h)
        by_cases hvw : v = w
        · subst hvw
          rw [Function.update_self, Function.update_of_ne huw]
          exact hgood u (by omega) ha
        · have : v.val ≠ k := fun h => hvw (Fin.ext h)
          rw [Function.update_of_ne huw, Function.update_of_ne hvw]
          exact hcG u v (by omega) (by omega) ha

end CircChoosAux

theorem OMA.solution :
    type_of% @OMA.S_opg_circular_choosability_of_planar_graphs_c2.main := by
  intro n d p q G _ hd L hL
  obtain ⟨c, h1, h2⟩ := CircChoosAux.greedy G hd L hL n le_rfl
  exact ⟨c, fun v => h1 v v.isLt, fun u v h => h2 u v u.isLt v.isLt h⟩
