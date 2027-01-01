import OMAStatements.S_oeis_a097724_c2
import Mathlib

/-
Proof of the completing edition oeis-a097724-c2. Part (2) is the parent's proof (from the upstream
default branch; the open-PR list names PR 45830 by VestigeClub for this id), copied with credit
into the namespace Parent below; only its namespace and the stated type of its last theorem are
changed. Part (1) is new: `Good h b k s` says that the word s, started at height h right after an
up step when b is true, stays at height at least 0, has no peak (also none across the start when
b is true) and ends at height k. Splitting off the first step (good_U, good_H, good_D) gives the
same three-way recursion as `ends`, so the number of such words is the count of k in `ends n h b`.
-/


namespace OMA.P_oeis_a097724_c2.Parent

open OMA.S_oeis_a097724_c2 Polynomial

/-- The sum of `u k X` over the end heights of the paths counted by `ends n h b`. -/
noncomputable def P (n h : ℕ) (b : Bool) : ℤ[X] := ((ends n h b).map (fun k => u k X)).sum

noncomputable def V (n : ℕ) : ℤ[X] := if n = 0 then 0 else u (n - 1) (X + 1)

noncomputable def W (h : ℕ) : ℤ[X] := if h = 0 then 0 else u (h - 1) X

lemma u_ss (n : ℕ) (x : ℤ[X]) : u (n + 1 + 1) x = x * u (n + 1) x - u n x := by rw [u]

lemma u0 (x : ℤ[X]) : u 0 x = 1 := by rw [u]

lemma u1 (x : ℤ[X]) : u 1 x = x := by rw [u]

lemma W0 : W 0 = 0 := by simp [W]

lemma Ws (j : ℕ) : W (j + 1) = u j X := by simp [W]

lemma Vs (n : ℕ) : V (n + 1) = u n (X + 1) := by simp [V]

lemma U_step (n : ℕ) : u (n + 1) (X + 1) = (X + 1) * u n (X + 1) - V n := by
  rcases n with _ | n
  · simp [u, V]
  · rw [u_ss]; simp [V]

lemma P_form (n : ℕ) : ∀ h, P n h false = u h X * u n (X + 1) ∧
    P n h true = u h X * u n (X + 1) - W h * V n := by
  induction n with
  | zero => intro h; simp [P, ends, u, V]
  | succ n ih =>
    intro h
    have U := U_step n
    rcases h with _ | j
    · obtain ⟨h0F, -⟩ := ih 0
      obtain ⟨-, h1T⟩ := ih 1
      have e0 : P (n + 1) 0 false = P n 0 false + P n 1 true := by
        simp [P, ends, List.map_append, List.sum_append]
      have e1 : P (n + 1) 0 true = P n 0 false + P n 1 true := by
        simp [P, ends, List.map_append, List.sum_append]
      rw [e0, e1, h0F, h1T, U, Ws, W0, u0, u1]
      constructor <;> ring
    · obtain ⟨hjF, -⟩ := ih j
      obtain ⟨hj1F, -⟩ := ih (j + 1)
      obtain ⟨-, hj2T⟩ := ih (j + 1 + 1)
      have e0 : P (n + 1) (j + 1) false = P n (j + 1) false + P n (j + 1 + 1) true + P n j false := by
        simp only [P, ends, List.map_append, List.sum_append]
      have e1 : P (n + 1) (j + 1) true = P n (j + 1) false + P n (j + 1 + 1) true := by
        simp [P, ends, List.map_append, List.sum_append]
      rw [e0, e1, hjF, hj1F, hj2T, U, u_ss, Ws, Ws, Vs]
      constructor <;> ring

lemma ends_le (n : ℕ) : ∀ h b, ∀ x ∈ ends n h b, x ≤ n + h := by
  induction n with
  | zero => intro h b x hx; simp [ends] at hx; omega
  | succ n ih =>
    intro h b x hx
    rcases h with _ | j <;> cases b <;> simp only [ends, List.mem_append] at hx <;>
      first
      | (rcases hx with (hx | hx) | hx
         · have := ih _ _ x hx; omega
         · have := ih _ _ x hx; omega
         · first | simp at hx | (have := ih _ _ x hx; omega))

lemma list_sum_eq (L : List ℕ) (f : ℕ → ℤ[X]) (N : ℕ) (hL : ∀ x ∈ L, x < N) :
    (L.map f).sum = ∑ k ∈ Finset.range N, (L.count k : ℤ[X]) * f k := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.map_cons, List.sum_cons, ih (fun y hy => hL y (List.mem_cons_of_mem _ hy))]
    have hx : x ∈ Finset.range N := Finset.mem_range.mpr (hL x List.mem_cons_self)
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq, if_pos hx]
    ring

theorem a097724 : ∀ n : ℕ, u n (X+1) = ∑ k ∈ Finset.range (n+1), (T n k : ℤ[X]) * u k X := by
  intro n
  have h := (P_form n 0).1
  simp only [u, one_mul] at h
  rw [← h, P, list_sum_eq _ _ (n + 1) (fun x hx => by have := ends_le n 0 false x hx; omega)]
  rfl

end OMA.P_oeis_a097724_c2.Parent

namespace OMA.P_oeis_a097724_c2
open Finset OMA.S_oeis_a097724_c2 Classical

instance : Fintype Step := ⟨{Step.U, Step.H, Step.D}, fun x => by cases x <;> simp⟩

lemma sum_step {M : Type*} [AddCommMonoid M] (f : Step → M) :
    ∑ a, f a = f Step.U + f Step.H + f Step.D := by
  have : (univ : Finset Step) = {Step.U, Step.H, Step.D} := rfl
  rw [this, sum_insert (by simp), sum_insert (by simp), sum_singleton, add_assoc]

variable {n : ℕ}

/-- Words started at height `h`, right after an up step when `b` is true, ending at height `k`. -/
def Good (h : ℕ) (b : Bool) (k : ℕ) (s : Fin n → Step) : Prop :=
  (∀ m ≤ n, 0 ≤ (h : ℤ) + height s m) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → ¬ (s i = Step.U ∧ s j = Step.D)) ∧
    (b = true → ∀ i : Fin n, i.val = 0 → s i ≠ Step.D) ∧ (h : ℤ) + height s n = k

noncomputable def C (n h : ℕ) (b : Bool) (k : ℕ) : ℕ :=
  ∑ s : Fin n → Step, if Good h b k s then 1 else 0

lemma height_zero (s : Fin n → Step) : height s 0 = 0 := by simp [height]

lemma height_cons (a : Step) (t : Fin n → Step) (m : ℕ) :
    height (Fin.cons a t : Fin (n + 1) → Step) (m + 1) = a.rise + height t m := by
  simp [height, Fin.sum_univ_succ]

lemma bound_cons (h : ℕ) (a : Step) (t : Fin n → Step) :
    (∀ m ≤ n + 1, 0 ≤ (h : ℤ) + height (Fin.cons a t : Fin (n + 1) → Step) m) ↔
      ∀ m ≤ n, 0 ≤ (h : ℤ) + a.rise + height t m := by
  constructor
  · intro H m hm
    have := H (m + 1) (by omega)
    rw [height_cons] at this
    linarith
  · intro H m hm
    rcases m with _ | m
    · rw [height_zero]; simp
    · rw [height_cons]
      have := H m (by omega)
      linarith

lemma peak_cons (a : Step) (t : Fin n → Step) :
    (∀ i j : Fin (n + 1), j.val = i.val + 1 →
        ¬ ((Fin.cons a t : Fin (n + 1) → Step) i = Step.U ∧
          (Fin.cons a t : Fin (n + 1) → Step) j = Step.D)) ↔
      (a = Step.U → ∀ i : Fin n, i.val = 0 → t i ≠ Step.D) ∧
        ∀ i j : Fin n, j.val = i.val + 1 → ¬ (t i = Step.U ∧ t j = Step.D) := by
  constructor
  · intro H
    refine ⟨fun ha i hi hD => H 0 i.succ (by simp [hi]) ⟨by simpa using ha, by simpa using hD⟩,
      fun i j hij hUD => H i.succ j.succ (by simp [hij]) ⟨by simpa using hUD.1, by simpa using hUD.2⟩⟩
  · rintro ⟨H1, H2⟩ i j hij hUD
    induction j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ] at hUD
        exact H1 hUD.1 j (by simpa using hij) hUD.2
      | succ i =>
        simp only [Fin.cons_succ] at hUD
        exact H2 i j (by simpa using hij) hUD

lemma first_cons (b : Bool) (a : Step) (t : Fin n → Step) :
    (b = true → ∀ i : Fin (n + 1), i.val = 0 → (Fin.cons a t : Fin (n + 1) → Step) i ≠ Step.D) ↔
      (b = true → a ≠ Step.D) := by
  constructor
  · intro H hb
    simpa using H hb 0 rfl
  · intro H hb i hi
    have : i = 0 := Fin.ext hi
    subst this
    simpa using H hb

lemma good_cons (h : ℕ) (b : Bool) (k : ℕ) (a : Step) (t : Fin n → Step) :
    Good h b k (Fin.cons a t : Fin (n + 1) → Step) ↔
      (∀ m ≤ n, 0 ≤ (h : ℤ) + a.rise + height t m) ∧
      ((a = Step.U → ∀ i : Fin n, i.val = 0 → t i ≠ Step.D) ∧
        ∀ i j : Fin n, j.val = i.val + 1 → ¬ (t i = Step.U ∧ t j = Step.D)) ∧
      (b = true → a ≠ Step.D) ∧ (h : ℤ) + a.rise + height t n = k := by
  unfold Good
  rw [bound_cons, peak_cons, first_cons, height_cons, add_assoc]

lemma good_U (h : ℕ) (b : Bool) (k : ℕ) (t : Fin n → Step) :
    Good h b k (Fin.cons Step.U t : Fin (n + 1) → Step) ↔ Good (h + 1) true k t := by
  rw [good_cons]
  unfold Good
  simp only [Step.rise, Nat.cast_add, Nat.cast_one]
  constructor
  · rintro ⟨h1, ⟨h2, h3⟩, -, h5⟩
    exact ⟨h1, h3, by simpa using h2, h5⟩
  · rintro ⟨h1, h3, h2, h5⟩
    exact ⟨h1, ⟨by simpa using h2, h3⟩, by simp, h5⟩

lemma good_H (h : ℕ) (b : Bool) (k : ℕ) (t : Fin n → Step) :
    Good h b k (Fin.cons Step.H t : Fin (n + 1) → Step) ↔ Good h false k t := by
  rw [good_cons]
  unfold Good
  simp only [Step.rise, add_zero]
  constructor
  · rintro ⟨h1, ⟨-, h3⟩, -, h5⟩
    exact ⟨h1, h3, fun hb => by simp at hb, h5⟩
  · rintro ⟨h1, h3, -, h5⟩
    exact ⟨h1, ⟨fun hU => by simp at hU, h3⟩, fun _ => by simp, h5⟩

lemma good_D (h : ℕ) (b : Bool) (k : ℕ) (t : Fin n → Step) :
    Good h b k (Fin.cons Step.D t : Fin (n + 1) → Step) ↔
      (b = false ∧ 1 ≤ h) ∧ Good (h - 1) false k t := by
  rw [good_cons]
  unfold Good
  simp only [Step.rise]
  constructor
  · rintro ⟨h1, ⟨-, h3⟩, h4, h5⟩
    have hb : b = false := by
      cases b
      · rfl
      · exact absurd rfl (h4 rfl)
    have h0 := h1 0 (Nat.zero_le _)
    rw [height_zero] at h0
    have hh : 1 ≤ h := by omega
    have hc : ((h - 1 : ℕ) : ℤ) = (h : ℤ) + -1 := by omega
    refine ⟨⟨hb, hh⟩, fun m hm => ?_, h3, fun hb' => by simp at hb', ?_⟩
    · rw [hc]; exact h1 m hm
    · rw [hc]; exact h5
  · rintro ⟨⟨hb, hh⟩, h1, h3, -, h5⟩
    have hc : ((h - 1 : ℕ) : ℤ) = (h : ℤ) + -1 := by omega
    rw [hc] at h1 h5
    exact ⟨h1, ⟨fun hU => by simp at hU, h3⟩, fun hb' => by simp [hb] at hb', h5⟩

lemma C_succ (n h : ℕ) (b : Bool) (k : ℕ) :
    C (n + 1) h b k = C n h false k + C n (h + 1) true k +
      (if b = false ∧ 1 ≤ h then C n (h - 1) false k else 0) := by
  unfold C
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Step).sum_comp, Fintype.sum_prod_type, sum_step]
  have e : ∀ (a : Step) (t : Fin n → Step),
      (Fin.consEquiv fun _ : Fin (n + 1) => Step) (a, t) = Fin.cons a t := fun _ _ => rfl
  simp only [e, good_U, good_H, good_D]
  split_ifs with hc
  · simp only [hc, and_self, true_and]; ring
  · simp only [hc, false_and, if_false, sum_const_zero, add_zero]; ring

lemma C_eq (n : ℕ) : ∀ (h : ℕ) (b : Bool) (k : ℕ), C n h b k = (ends n h b).count k := by
  induction n with
  | zero =>
    intro h b k
    unfold C Good
    simp only [height, univ_eq_empty, sum_empty, add_zero, Nat.le_zero,
      Nat.cast_nonneg, IsEmpty.forall_iff, implies_true, true_and, Nat.cast_inj]
    rw [Fintype.sum_unique]
    by_cases hk : h = k
    · subst hk; simp [ends]
    · simp [ends, hk]
  | succ n ih =>
    intro h b k
    rw [C_succ, ih, ih]
    rcases h with _ | j
    · simp [ends, List.count_append]
    · cases b
      · simp [ends, List.count_append, add_assoc, ih]
      · simp [ends, List.count_append]

theorem count_eq (n k : ℕ) : count n k = T n k := by
  rw [T, ← C_eq, count, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, C]
  refine sum_congr rfl fun s _ => ?_
  unfold Good
  simp
end OMA.P_oeis_a097724_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a097724_c2.main :=
  ⟨OMA.P_oeis_a097724_c2.count_eq, OMA.P_oeis_a097724_c2.Parent.a097724⟩
