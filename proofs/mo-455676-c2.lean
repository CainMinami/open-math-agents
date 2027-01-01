import OMAStatements.S_mo_455676_c2

open OMA.S_mo_455676_c2

namespace MajorityProof

noncomputable section

private theorem representation (p q : ℝ) :
    majority p q = controlled p q majorityControl := by
  funext f a b
  simp only [majority, controlled, majorityControl, brood]

/- 对总数的函数，独立抛币的结果不影响取值。 -/
private theorem fixed_total (r : ℝ) (g : ℕ → ℝ) (n a b : ℕ) :
    brood r (fun i j => g (i + j)) n a b = g (a + b + n) := by
  induction n generalizing a b with
  | zero => simp [brood]
  | succ n ih =>
    simp only [brood, ih]
    rw [show a + 1 + b + n = a + b + (n + 1) by omega,
      show a + (b + 1) + n = a + b + (n + 1) by omega]
    ring

private theorem next_total (p q : ℝ) (g : ℕ → ℝ) (a b : ℕ) :
    majority p q (fun i j => g (i + j)) a b = g (max a b) := by
  simp only [majority, fixed_total, Nat.zero_add]
  split
  · rename_i h
    rw [max_eq_left h.le]
  · split
    · rename_i h
      rw [max_eq_right h.le]
    · have e : a = b := by omega
      rw [e, max_self]
      ring

private theorem survival (p q : ℝ) (t : ℕ) :
    (majority p q)^[t] (fun i j => if i + j = 0 then 1 else 0) =
      (fun i j => if i + j = 0 then 1 else 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    funext a b
    rw [next_total p q (fun k => if k = 0 then 1 else 0)]
    simp

private def pairs (n : ℕ) : ℝ := (Nat.choose n 2 : ℝ)

private theorem pairs_add (n : ℕ) : pairs (n + 1) = pairs n + n := by
  unfold pairs
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]

private theorem pairs_nonneg (n : ℕ) : 0 ≤ pairs n := by
  unfold pairs
  positivity

/- 无序同型对子数的期望。中间一项计数新旧个体组成的对子。 -/
private theorem pair_moment (r c : ℝ) (n a b : ℕ) :
    brood r (fun i j => (pairs i + pairs j) * c) n a b =
      (pairs a + pairs b + n * (a * r + b * (1 - r)) +
        pairs n * (r ^ 2 + (1 - r) ^ 2)) * c := by
  induction n generalizing a b with
  | zero => simp [brood, pairs]
  | succ n ih =>
    simp only [brood, ih]
    rw [pairs_add a, pairs_add b, pairs_add n]
    push_cast
    ring

private theorem brood_mono {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    {f g : Observable} (h : ∀ i j, f i j ≤ g i j) (n a b : ℕ) :
    brood r f n a b ≤ brood r g n a b := by
  induction n generalizing a b with
  | zero => exact h a b
  | succ n ih =>
    rw [brood, brood]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) hr.1)
      (mul_le_mul_of_nonneg_left (ih _ _) (sub_nonneg.mpr hr.2))

private theorem max_pairs (a b : ℕ) :
    pairs (max a b) ≤ pairs a + pairs b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (pairs_nonneg a)
  · rw [max_eq_left h]
    exact le_add_of_nonneg_right (pairs_nonneg b)

private theorem brood_bound {f : Observable} {r c d : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (hc : 0 ≤ c)
    (hd : r ^ 2 + (1 - r) ^ 2 ≤ d)
    (hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ pairs (max i j) * c) (n : ℕ) :
    0 ≤ brood r f n 0 0 ∧ brood r f n 0 0 ≤ pairs n * (d * c) := by
  constructor
  · have h := brood_mono hr (f := fun _ _ => 0) (g := f)
      (fun i j => (hf i j).1) n 0 0
    rw [fixed_total r (fun _ => 0)] at h
    exact h
  · calc
      _ ≤ brood r (fun i j => (pairs i + pairs j) * c) n 0 0 :=
        brood_mono hr (fun i j => (hf i j).2.trans
          (mul_le_mul_of_nonneg_right (max_pairs i j) hc)) n 0 0
      _ = pairs n * ((r ^ 2 + (1 - r) ^ 2) * c) := by
        rw [pair_moment]
        simp [pairs, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hc) (pairs_nonneg n)

private theorem rate_nonneg (p q : ℝ) : 0 ≤ rate p q := by
  unfold rate
  exact le_max_of_le_left (by positivity)

private theorem tail_bound {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (t a b : ℕ) :
    0 ≤ moreThanOne p q a b (t + 1) ∧
    moreThanOne p q a b (t + 1) ≤ pairs (max a b) * rate p q ^ t := by
  induction t generalizing a b with
  | zero =>
    unfold moreThanOne
    rw [Function.iterate_one, next_total p q (fun k => if 1 < k then 1 else 0),
      pow_zero, mul_one]
    split
    · rename_i h
      refine ⟨zero_le_one, ?_⟩
      have hnat : 1 ≤ Nat.choose (max a b) 2 := Nat.choose_pos (by omega)
      unfold pairs
      exact_mod_cast hnat
    · exact ⟨le_rfl, pairs_nonneg _⟩
  | succ t ih =>
    let f : Observable := fun i j => moreThanOne p q i j (t + 1)
    have hf : ∀ i j, 0 ≤ f i j ∧ f i j ≤ pairs (max i j) * rate p q ^ t := ih
    have hc := pow_nonneg (rate_nonneg p q) t
    have h₁ := brood_bound hp hc (show p ^ 2 + (1 - p) ^ 2 ≤ rate p q from le_max_left _ _) hf a
    have hq' : 1 - q ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
    have h₂ := brood_bound hq' hc (show (1 - q) ^ 2 + (1 - (1 - q)) ^ 2 ≤ rate p q by
      rw [sub_sub_cancel, add_comm]
      exact le_max_right _ _) hf b
    have e : moreThanOne p q a b (t + 1 + 1) = majority p q f a b := by
      unfold moreThanOne
      rw [Function.iterate_succ_apply']
      rfl
    rw [e, pow_succ', majority]
    split
    · rename_i h
      rw [max_eq_left h.le]
      exact h₁
    · split
      · rename_i h
        rw [max_eq_right h.le]
        exact h₂
      · have hab : a = b := by omega
        subst b
        rw [max_self]
        constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem strict_rate {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) : rate p q < 1 := by
  apply max_lt
  · nlinarith [mul_pos hp.1 (sub_pos.mpr hp.2)]
  · nlinarith [mul_pos hq.1 (sub_pos.mpr hq.2)]

end

end MajorityProof

open MajorityProof

theorem OMA.solution : type_of% @OMA.S_mo_455676_c2.main := by
  intro p q hp hq
  refine ⟨representation p q, ?_⟩
  intro a b hab
  refine ⟨?_, fun t => tail_bound hp hq t a b, ?_⟩
  · intro t
    unfold extinctBy
    rw [survival]
    exact if_neg (ne_of_gt hab)
  · intro hp' hq'
    have geom := summable_geometric_of_lt_one (rate_nonneg p q) (strict_rate hp' hq')
    apply (summable_nat_add_iff 1).mp
    exact Summable.of_nonneg_of_le (fun t => (tail_bound hp hq t a b).1)
      (fun t => (tail_bound hp hq t a b).2) (geom.mul_left (pairs (max a b)))
