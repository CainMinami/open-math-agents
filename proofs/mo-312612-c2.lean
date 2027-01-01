import OMAStatements.S_mo_312612_c2

namespace OMA.S_mo_312612_c2
open Finset
open scoped Classical

private noncomputable def missed {n : ℕ} (T : Finset (Point n)) :=
  univ.filter (fun x => ¬ ∃ t ∈ T, Hits t x)

private theorem count (n k : ℕ) :
    avoidanceSum n k =
      (((univ : Finset (Point n)).powersetCard k).filter Covers).card := by
  let U := (univ : Finset (Point n))
  let F := U.powersetCard k
  unfold avoidanceSum
  calc
    _ = ∑ A ∈ U.powerset, ∑ T ∈ F,
        if A ⊆ missed T then (-1 : ℤ) ^ A.card else 0 := by
      apply sum_congr rfl
      intro A _
      have e : F.filter (fun T => A ⊆ missed T) =
          (U.filter (fun t => ∀ x ∈ A, ¬ Hits t x)).powersetCard k := by
        ext T
        simp only [F, U, mem_filter, mem_powersetCard, true_and,
          subset_iff, missed, mem_univ]
        constructor
        · rintro ⟨h, g⟩
          exact ⟨fun t ht x hx hit => g hx ⟨t, ht, hit⟩, h.2⟩
        · rintro ⟨g, h⟩
          exact ⟨⟨fun _ _ => trivial, h⟩, fun x hx ⟨t, ht, hit⟩ => g ht x hx hit⟩
      rw [← sum_filter, e, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]
    _ = ∑ T ∈ F, if Covers T then (1 : ℤ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro T _
      have e : U.powerset.filter (fun A => A ⊆ missed T) = (missed T).powerset := by
        ext A
        simp [U]
      have c : missed T = ∅ ↔ Covers T := by
        simp [missed, filter_eq_empty_iff, Covers]
      rw [← sum_filter, e, sum_powerset_neg_one_pow_card]
      simp only [c]
    _ = _ := sum_boole Covers F

private theorem positive (n k : ℕ) :
    0 < avoidanceSum n k ↔ ∃ T : Finset (Point n), Covers T ∧ T.card = k := by
  rw [count, Nat.cast_pos, card_pos]
  simp [Finset.Nonempty, and_comm]

private theorem bound {n : ℕ} (T : Finset (Point n)) (h : Covers T) :
    lower n ≤ T.card := by
  induction n with
  | zero =>
    obtain ⟨t, ht, _⟩ := h 0
    exact card_pos.mpr ⟨t, ht⟩
  | succ n ih =>
    let P := fun (a : ZMod 3) (t : Point (n+1)) => a - t 0 = 0 ∨ a - t 0 = 1
    have slice (a : ZMod 3) : lower n ≤ (T.filter (P a)).card := by
      let tail : Point (n+1) → Point n := fun t i => t i.succ
      apply le_trans (ih ((T.filter (P a)).image tail) _) card_image_le
      intro x
      obtain ⟨t, ht, g⟩ := h (Fin.cons a x)
      refine ⟨tail t, mem_image_of_mem _ (mem_filter.mpr ⟨ht, ?_⟩), ?_⟩
      · simpa [P] using g 0
      · intro i
        simpa [tail] using g i.succ
    have twice (b : ZMod 3) :
        (∑ a : ZMod 3, if a - b = 0 ∨ a - b = 1 then 1 else 0 : ℕ) = 2 := by
      revert b
      decide
    have key : 3 * lower n ≤ 2 * T.card := by
      calc
        _ = ∑ _a : ZMod 3, lower n := by simp [ZMod.card]
        _ ≤ ∑ a : ZMod 3, (T.filter (P a)).card := sum_le_sum fun a _ => slice a
        _ = ∑ a : ZMod 3, ∑ t ∈ T, if P a t then 1 else 0 := by
          apply sum_congr rfl
          intro a _
          simpa using (sum_boole (R := ℕ) (P a) T).symm
        _ = ∑ _t ∈ T, 2 := by
          rw [sum_comm]
          exact sum_congr rfl fun t _ => twice (t 0)
        _ = _ := by simp [mul_comm]
    rw [lower]
    omega

private theorem density (n : ℕ) (hn : 1 ≤ n) :
    4 * 3 ^ n ≤ 3 * 2 ^ n * lower n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    have step : 3 * lower n ≤ 2 * lower (n+1) := by
      rw [lower]
      omega
    calc
      _ = 4 * 3 ^ n * 3 := by ring
      _ ≤ 3 * 2 ^ n * lower n * 3 := Nat.mul_le_mul_right _ ih
      _ = 3 * 2 ^ n * (3 * lower n) := by ring
      _ ≤ 3 * 2 ^ n * (2 * lower (n+1)) := Nat.mul_le_mul_left _ step
      _ = _ := by ring

end OMA.S_mo_312612_c2

open OMA.S_mo_312612_c2

theorem OMA.solution : type_of% @OMA.S_mo_312612_c2.main := by
  classical
  intro n
  have ex : ∃ k, ∃ T : Finset (Point n), Covers T ∧ T.card = k := by
    refine ⟨_, Finset.univ, ?_, rfl⟩
    intro x
    exact ⟨x, Finset.mem_univ _, fun i => Or.inl (sub_self _)⟩
  have h := Nat.isLeast_find ex
  obtain ⟨T, ht, eq⟩ := h.1
  have b := bound T ht
  rw [eq] at b
  refine ⟨Nat.find ex, h, ?_, b, fun hn => (density n hn).trans (Nat.mul_le_mul_left _ b)⟩
  simpa only [positive] using h
