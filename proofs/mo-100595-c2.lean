import OMAStatements.S_mo_100595_c2
import Mathlib

namespace MO100595D

open OMA.S_mo_100595_c2 Set Topology

/-- Prepend a digit. -/
def cons (t : ℕ) (y : Baire) : Baire := fun m => match m with
  | 0 => t
  | k + 1 => y k

lemma cons_cont (t : ℕ) (j : ℕ) {f : Baire → Baire} (hf : Continuous f) :
    Continuous fun x => cons t (f x) j := by
  cases j with
  | zero => exact continuous_const
  | succ k => exact (continuous_apply k).comp hf

lemma cons_mem (R : Set Baire) (f : Baire → Baire) (A : Set Baire)
    (h : f ⁻¹' R = A ∨ f ⁻¹' Rᶜ = A) (x : Baire) :
    cons (if f ⁻¹' R = A then 0 else 1) (f x) ∈ tagged R ↔ x ∈ A := by
  by_cases hA : f ⁻¹' R = A
  · simp only [hA, if_true, tagged, cons, mem_ofPred_eq, ne_eq, not_true_eq_false, false_and,
      or_false, true_and]
    rw [← hA]; rfl
  · have h2 : f ⁻¹' Rᶜ = A := h.resolve_left hA
    simp only [hA, if_false, tagged, cons, mem_ofPred_eq, one_ne_zero, false_and, false_or,
      ne_eq, not_false_eq_true, true_and]
    rw [← h2]; rfl

lemma countable_part (R : Set Baire) (A : ℕ → Set Baire) (h : ∀ n, WRed (A n) R) :
    WRed (⋃ n, A n) (bigU R) := by
  classical
  choose f hf hor using h
  let t : ℕ → ℕ := fun n => if f n ⁻¹' R = A n then 0 else 1
  let Φ : Baire → Baire := fun x m => cons (t (Nat.unpair m).1) (f (Nat.unpair m).1 x)
    (Nat.unpair m).2
  refine ⟨Φ, ?_, Or.inl ?_⟩
  · exact continuous_pi fun m => cons_cont _ _ (hf _)
  · ext x
    simp only [mem_preimage, bigU, mem_ofPred_eq, mem_iUnion]
    have hcol : ∀ n, (fun k => Φ x (Nat.pair n k)) = cons (t n) (f n x) := by
      intro n; funext k; simp only [Φ, Nat.unpair_pair]
    simp only [hcol]
    exact exists_congr fun n => cons_mem R (f n) (A n) (hor n) x

lemma drop (R : Set Baire) (h0 : R ≠ ∅) (h1 : R ≠ univ) :
    WEq R Rᶜ ∧ R ∪ Rᶜ = univ ∧ ¬ WRed R (R ∪ Rᶜ) := by
  refine ⟨⟨⟨id, continuous_id, Or.inr ?_⟩, ⟨id, continuous_id, Or.inr ?_⟩⟩,
    union_compl_self R, ?_⟩
  · simp
  · simp
  · rintro ⟨f, -, hf⟩
    rw [union_compl_self] at hf
    rcases hf with hf | hf
    · exact h1 (by rw [← hf]; rfl)
    · exact h0 (by rw [← hf]; simp)

end MO100595D

open Set in
theorem OMA.solution : type_of% @OMA.S_mo_100595_c2.main := by
  refine ⟨MO100595D.countable_part, fun R A B hA hB => ?_, MO100595D.drop⟩
  have := MO100595D.countable_part R (fun n => if n = 0 then A else B)
    (fun n => by by_cases h : n = 0 <;> simp [h, hA, hB])
  have e : (⋃ n, (fun n => if n = 0 then A else B) n) = A ∪ B := by
    ext x
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨n, hn⟩
      by_cases h : n = 0
      · simp [h] at hn; exact Or.inl hn
      · simp [h] at hn; exact Or.inr hn
    · rintro (hx | hx)
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [hx]⟩
  rw [e] at this
  exact this
