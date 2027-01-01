import OMAStatements.S_mo_121972_c2
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_121972_c2

variable {m k d : ℕ}

lemma iid_mono (pop : Fin d → Session m) (p : Fin d → ℚ) (hp : ∀ i, 0 ≤ p i) (n : ℕ) :
    ∀ F G : List (Session m) → ℚ, (∀ xs, xs.length = n → F xs ≤ G xs) →
      iid pop p n F ≤ iid pop p n G := by
  induction n with
  | zero => intro F G h; exact h [] rfl
  | succ n ih =>
    intro F G h
    simp only [iid]
    apply ih
    intro xs hxs
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (h _ (by simp [hxs])) (hp i)

lemma iid_sum {ι : Type} (s : Finset ι) (c : ℚ) (pop : Fin d → Session m) (p : Fin d → ℚ)
    (n : ℕ) : ∀ F : ι → List (Session m) → ℚ,
      iid pop p n (fun xs => ∑ a ∈ s, c * F a xs) = ∑ a ∈ s, c * iid pop p n (F a) := by
  induction n with
  | zero => intro F; rfl
  | succ n ih =>
    intro F
    simp only [iid]
    rw [← ih]
    congr 1
    funext xs
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => ?_
    ring

lemma iid_sq (pop : Fin d → Session m) (p : Fin d → ℚ) (hp : ∀ i, 0 ≤ p i)
    (h1 : ∑ i, p i = 1) (g : Session m → ℚ) (h0 : ∑ i, p i * g (pop i) = 0)
    (h2 : ∑ i, p i * g (pop i) ^ 2 ≤ 1) (n : ℕ) :
    ∀ a : ℚ, iid pop p n (fun xs => (xs.map g).sum ^ 2 + a) ≤ n + a := by
  induction n with
  | zero => intro a; simp [iid]
  | succ n ih =>
    intro a
    simp only [iid]
    refine le_trans (iid_mono pop p hp n _ (fun xs => (xs.map g).sum ^ 2 + (a + 1)) ?_) ?_
    · intro xs _
      have e : ∑ i, p i * (((pop i :: xs).map g).sum ^ 2 + a)
          = ∑ i, p i * g (pop i) ^ 2 + 2 * (xs.map g).sum * ∑ i, p i * g (pop i)
            + ((xs.map g).sum ^ 2 + a) * ∑ i, p i := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [List.map_cons, List.sum_cons]
        ring
      rw [e, h0, h1]
      linarith
    · have := ih (a + 1)
      push_cast
      linarith

lemma loss_nonneg (h : Predictor m) (s : Session m) : 0 ≤ loss h s := by
  unfold loss
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro i _
  unfold miss
  split_ifs <;> norm_num

lemma loss_le_one (h : Predictor m) (s : Session m) : loss h s ≤ 1 := by
  unfold loss
  rw [div_le_one (by positivity)]
  calc _ ≤ ∑ _i : Fin (m+1), (1:ℚ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold miss
        split_ifs <;> norm_num
    _ = _ := by simp

lemma train_spec (H : Fin (k+1) → Predictor m) (xs : List (Session m)) :
    ∃ i, train H xs = H i ∧ ∀ j, score (H i) xs ≤ score (H j) xs :=
  ⟨_, rfl, fun j => (Finset.exists_min_image Finset.univ (fun i => score (H i) xs)
    Finset.univ_nonempty).choose_spec.2 j (Finset.mem_univ j)⟩

lemma sum_g (h h' : Predictor m) (μ : ℚ) (xs : List (Session m)) :
    (xs.map (fun s => μ - (loss h s - loss h' s))).sum
      = xs.length * μ - (score h xs - score h' xs) := by
  induction xs with
  | nil => simp [score]
  | cons x xs ih =>
    simp only [score, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    rw [ih]; push_cast; ring

end OMA_Helpers

open OMA.S_mo_121972_c2 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_121972_c2.main := by
  intro m k d n hn pop p hp h1 H j
  have hn' : (0:ℚ) < n := by exact_mod_cast hn
  let μ : Fin (k+1) → ℚ := fun i => risk pop p (H i) - risk pop p (H j)
  let g : Fin (k+1) → Session m → ℚ := fun i s => μ i - (loss (H i) s - loss (H j) s)
  have hμ : ∀ i, μ i = ∑ a, p a * (loss (H i) (pop a) - loss (H j) (pop a)) := by
    intro i
    simp only [μ, risk, mul_sub, Finset.sum_sub_distrib]
  have key : ∀ i, iid pop p n (fun xs => (xs.map (g i)).sum ^ 2) ≤ n := by
    intro i
    have h0 : ∑ a, p a * g i (pop a) = 0 := by
      have : ∑ a, p a * g i (pop a) = (∑ a, p a) * μ i
          - ∑ a, p a * (loss (H i) (pop a) - loss (H j) (pop a)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [g]; ring
      rw [this, h1, ← hμ]; ring
    have h2 : ∑ a, p a * g i (pop a) ^ 2 ≤ 1 := by
      have e : ∑ a, p a * g i (pop a) ^ 2
          = ∑ a, p a * (loss (H i) (pop a) - loss (H j) (pop a)) ^ 2
            - 2 * μ i * ∑ a, p a * (loss (H i) (pop a) - loss (H j) (pop a))
            + μ i ^ 2 * ∑ a, p a := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [g]; ring
      have b : ∑ a, p a * (loss (H i) (pop a) - loss (H j) (pop a)) ^ 2 ≤ ∑ a, p a := by
        apply Finset.sum_le_sum
        intro a _
        have := loss_nonneg (H i) (pop a)
        have := loss_nonneg (H j) (pop a)
        have := loss_le_one (H i) (pop a)
        have := loss_le_one (H j) (pop a)
        have : (loss (H i) (pop a) - loss (H j) (pop a)) ^ 2 ≤ 1 := by
          rw [sq_le_one_iff_abs_le_one, abs_le]
          constructor <;> linarith
        nlinarith [hp a]
      rw [e, ← hμ, h1]
      rw [h1] at b
      nlinarith [sq_nonneg (μ i)]
    simpa using iid_sq pop p hp h1 (g i) h0 h2 n 0
  calc _ ≤ iid pop p n (fun xs => ∑ i, (1 / (n:ℚ) ^ 2) * (xs.map (g i)).sum ^ 2) := by
        apply iid_mono pop p hp
        intro xs hxs
        obtain ⟨i, hi, hmin⟩ := train_spec H xs
        rw [hi]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun i => (1 / (n:ℚ) ^ 2) * (xs.map (g i)).sum ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i))
        have hs : (xs.map (g i)).sum = n * μ i - (score (H i) xs - score (H j) xs) := by
          rw [← hxs]; exact sum_g _ _ _ _
        have hj := hmin j
        have e : (1 / (n:ℚ) ^ 2) * (xs.map (g i)).sum ^ 2 = ((xs.map (g i)).sum / n) ^ 2 := by
          field_simp
        show (max 0 (μ i)) ^ 2 ≤ (1 / (n:ℚ) ^ 2) * (xs.map (g i)).sum ^ 2
        rw [e]
        rcases le_total (μ i) 0 with h | h
        · rw [max_eq_left h]; positivity
        · rw [max_eq_right h]
          apply pow_le_pow_left₀ h
          rw [le_div_iff₀ hn', hs]
          linarith
    _ = ∑ i, (1 / (n:ℚ) ^ 2) * iid pop p n (fun xs => (xs.map (g i)).sum ^ 2) :=
        iid_sum _ _ _ _ _ _
    _ ≤ ∑ _i : Fin (k+1), (1 / (n:ℚ) ^ 2) * n := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left (key i) (by positivity)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        field_simp
