import OMAStatements.S_mo_466844_c2
import Mathlib

namespace X2_466844
open OMA.S_mo_466844_c2 Finset

lemma sp_bounds (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ (m : ℕ) (E : (Fin m → Bool) → Bool),
      0 ≤ successProbability p m E ∧ successProbability p m E ≤ 1 ∧
      successProbability p m (fun f => !E f) = 1 - successProbability p m E := by
  intro m
  induction m with
  | zero =>
    intro E
    simp only [successProbability]
    by_cases h : E Fin.elim0 = true <;> simp [h]
  | succ m ih =>
    intro E
    simp only [successProbability]
    obtain ⟨a0, a1, a2⟩ := ih (fun flips => E (Fin.cons false flips))
    obtain ⟨b0, b1, b2⟩ := ih (fun flips => E (Fin.cons true flips))
    refine ⟨by nlinarith, by nlinarith, ?_⟩
    rw [a2, b2]; ring

lemma sp_true (p : ℝ) : ∀ m : ℕ, successProbability p m (fun _ => true) = 1 := by
  intro m
  induction m with
  | zero => simp [successProbability]
  | succ m ih => simp only [successProbability]; rw [ih]; ring

lemma one_val {m : ℕ} {Simulator Input : Type} (core : Simulator → Input → (Fin m → Bool) → Bool)
    (t : Bool) (b : Simulator) (x : Input) (p : ℝ) :
    successProbability p (m + 1) (fun flips => decide (t = lastNoisy core b x flips)) =
      (1 - p) * successProbability p m (fun f => decide (t = core b x f)) +
        p * successProbability p m (fun f => !decide (t = core b x f)) := by
  simp only [successProbability, lastNoisy, Fin.cons_zero, Fin.tail_cons]
  congr 3 <;> funext f <;> cases t <;> cases core b x f <;> rfl

lemma val_le {m : ℕ} {Simulator Input : Type} (core : Simulator → Input → (Fin m → Bool) → Bool)
    (t : Bool) (b : Simulator) (x : Input) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    successProbability p (m + 1) (fun flips => decide (t = lastNoisy core b x flips)) ≤ max p (1 - p) := by
  rw [one_val]
  obtain ⟨h0, h1, h2⟩ := sp_bounds p hp0 hp1 m (fun f => decide (t = core b x f))
  rw [h2]
  set s := successProbability p m (fun f => decide (t = core b x f))
  rcases le_total p (1 - p) with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

end X2_466844

open OMA.S_mo_466844_c2 X2_466844 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_466844_c2.main := by
  intro m Target Simulator Input _ _ _ _ _ _ target core p hp
  obtain ⟨hp0, hp1⟩ := hp
  have hup : minimaxValue target (lastNoisy core) p ≤ max p (1 - p) := by
    unfold minimaxValue
    obtain ⟨a⟩ := (inferInstance : Nonempty Target)
    obtain ⟨x⟩ := (inferInstance : Nonempty Input)
    refine (inf'_le _ (mem_univ a)).trans ?_
    refine sup'_le _ _ fun b _ => ?_
    exact (inf'_le _ (mem_univ x)).trans (val_le core _ b x p hp0 hp1)
  refine ⟨hup, fun hhalf hex => le_antisymm ?_ ?_⟩
  · rw [max_eq_right (by linarith)] at hup; exact hup
  · unfold minimaxValue
    refine le_inf' _ _ fun a _ => ?_
    obtain ⟨b, hb⟩ := hex a
    refine le_trans ?_ (le_sup' _ (mem_univ b))
    refine le_inf' _ _ fun x _ => ?_
    rw [one_val]
    have e1 : (fun f => decide (target a x = core b x f)) = fun _ => true := by
      funext f; rw [hb]; simp
    have e2 : (fun f => !decide (target a x = core b x f)) = fun f => !((fun _ => true) f) := by
      funext f; simp [hb]
    rw [e2, (sp_bounds p hp0 hp1 m _).2.2, e1, sp_true]
    linarith
