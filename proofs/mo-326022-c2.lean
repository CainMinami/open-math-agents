import OMAStatements.S_mo_326022_c2

open OMA.S_mo_326022_c2

namespace OMA.P_mo_326022_c2

lemma binomConv_succ (f h : ℕ → ℝ) (n : ℕ) :
    binomConv f h (n + 1) =
      binomConv (fun k => f (k + 1)) h n + binomConv f (fun k => h (k + 1)) n := by
  unfold binomConv
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
    Nat.sub_zero]
  have hsplit :
      ∑ k ∈ Finset.range n, (Nat.choose (n + 1) (k + 1) : ℝ) * f (k + 1) * h (n - k) =
      ∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * f (k + 1) * h (n - k) +
      ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * f (k + 1) * h (n - k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.choose_succ_succ, Nat.cast_add]
    ring
  simp only [Nat.add_sub_add_right]
  rw [hsplit]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * f (k + 1) * h (n - k) =
      ∑ k ∈ Finset.range n, (Nat.choose n k : ℝ) * f (k + 1) * h (n - k) +
        f (n + 1) * h 0 := by
    rw [Finset.sum_range_succ]
    simp
  have h2 :
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * f k * h (n - k + 1) =
      f 0 * h (n + 1) +
        ∑ k ∈ Finset.range n, (Nat.choose n (k + 1) : ℝ) * f (k + 1) * h (n - k) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < n := Finset.mem_range.mp hk
    have : n - (k + 1) + 1 = n - k := by omega
    rw [this]
  rw [h1, h2]
  ring

lemma binomConv_gaussMoment_left_succ (C : ℝ) (h : ℕ → ℝ) (n : ℕ) :
    binomConv (fun k => gaussMoment C (k + 1)) h (n + 1) =
      ((n + 1 : ℕ) : ℝ) * C * binomConv (gaussMoment C) h n := by
  unfold binomConv
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, gaussMoment, zero_mul, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Nat.add_sub_add_right]
  have hch : ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    have hnat : (n + 1).choose (k + 1) * (k + 1) = (n + 1) * n.choose k := by
      have := Nat.add_one_mul_choose_eq n k
      linarith
    exact_mod_cast hnat
  change ((n + 1).choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * C * gaussMoment C k) * h (n - k) =
    ((n + 1 : ℕ) : ℝ) * C * ((n.choose k : ℝ) * gaussMoment C k * h (n - k))
  calc ((n + 1).choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * C * gaussMoment C k) * h (n - k)
      = (((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (C * gaussMoment C k * h (n - k)) := by ring
    _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) * (C * gaussMoment C k * h (n - k)) := by rw [hch]
    _ = ((n + 1 : ℕ) : ℝ) * C * ((n.choose k : ℝ) * gaussMoment C k * h (n - k)) := by ring

lemma binomConv_gaussMoment_right_succ (C : ℝ) (f : ℕ → ℝ) (n : ℕ) :
    binomConv f (fun k => gaussMoment C (k + 1)) (n + 1) =
      ((n + 1 : ℕ) : ℝ) * C * binomConv f (gaussMoment C) n := by
  unfold binomConv
  rw [Finset.sum_range_succ]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, gaussMoment, mul_zero, add_zero]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < n + 1 := Finset.mem_range.mp hk
  have hsub : n + 1 - k = (n - k) + 1 := by omega
  rw [hsub]
  have hch : ((n + 1).choose k : ℝ) * ((n - k + 1 : ℕ) : ℝ) =
      ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) := by
    have hnat : (n + 1).choose k * (n - k + 1) = (n + 1) * n.choose k := by
      have h1 : n + 1 - k = n - k + 1 := by omega
      rw [← h1]
      have h2 := Nat.choose_succ_right_eq (n + 1) k
      have h3 := Nat.add_one_mul_choose_eq n k
      linarith
    exact_mod_cast hnat
  change ((n + 1).choose k : ℝ) * f k * (((n - k + 1 : ℕ) : ℝ) * C * gaussMoment C (n - k)) =
    ((n + 1 : ℕ) : ℝ) * C * ((n.choose k : ℝ) * f k * gaussMoment C (n - k))
  calc ((n + 1).choose k : ℝ) * f k * (((n - k + 1 : ℕ) : ℝ) * C * gaussMoment C (n - k))
      = (((n + 1).choose k : ℝ) * ((n - k + 1 : ℕ) : ℝ)) * (C * f k * gaussMoment C (n - k)) := by ring
    _ = (((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ)) * (C * f k * gaussMoment C (n - k)) := by rw [hch]
    _ = ((n + 1 : ℕ) : ℝ) * C * ((n.choose k : ℝ) * f k * gaussMoment C (n - k)) := by ring

lemma binomConv_inv (C : ℝ) :
    ∀ n : ℕ, 1 ≤ n → binomConv (gaussMoment (-C)) (gaussMoment C) n = 0
  | 0, h => by omega
  | 1, _ => by
      simp [binomConv, Finset.sum_range_succ, gaussMoment]
  | n + 2, _ => by
      rw [binomConv_succ, binomConv_gaussMoment_left_succ, binomConv_gaussMoment_right_succ]
      ring

lemma binomConv_unique (C : ℝ) (g₁ g₂ : ℕ → ℝ)
    (h0₁ : g₁ 0 = 1) (h0₂ : g₂ 0 = 1)
    (h₁ : ∀ n : ℕ, 1 ≤ n → binomConv g₁ (gaussMoment C) n = 0)
    (h₂ : ∀ n : ℕ, 1 ≤ n → binomConv g₂ (gaussMoment C) n = 0) :
    g₁ = g₂ := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [h0₁, h0₂]
    | succ m =>
      have e1 := h₁ (m + 1) (Nat.succ_pos m)
      have e2 := h₂ (m + 1) (Nat.succ_pos m)
      unfold binomConv at e1 e2
      rw [Finset.sum_range_succ] at e1 e2
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, gaussMoment, mul_one] at e1 e2
      have hsum :
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) k : ℝ) * g₁ k * gaussMoment C (m + 1 - k) =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.choose (m + 1) k : ℝ) * g₂ k * gaussMoment C (m + 1 - k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [ih k (Finset.mem_range.mp hk)]
      linarith

lemma wickPoly_recurrence (C : ℝ) (n : ℕ) (x : ℝ) :
    wickPoly (gaussMoment (-C)) (n + 2) x =
      x * wickPoly (gaussMoment (-C)) (n + 1) x -
        ((n + 1 : ℕ) : ℝ) * C * wickPoly (gaussMoment (-C)) n x := by
  have hw : ∀ m, wickPoly (gaussMoment (-C)) m x = binomConv (gaussMoment (-C)) (fun k => x ^ k) m :=
    fun _ => rfl
  rw [hw, hw, hw, binomConv_succ, binomConv_gaussMoment_left_succ]
  have hpow : binomConv (gaussMoment (-C)) (fun k => x ^ (k + 1)) (n + 1) =
      x * binomConv (gaussMoment (-C)) (fun k => x ^ k) (n + 1) := by
    unfold binomConv
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    rw [pow_succ]
    ring
  rw [hpow]
  ring

end OMA.P_mo_326022_c2

theorem OMA.solution : type_of% @OMA.S_mo_326022_c2.main := by
  intro C
  refine ⟨⟨gaussMoment (-C), ⟨rfl, OMA.P_mo_326022_c2.binomConv_inv C⟩, ?_⟩,
    ⟨rfl, OMA.P_mo_326022_c2.binomConv_inv C⟩, OMA.P_mo_326022_c2.wickPoly_recurrence C⟩
  rintro g ⟨hg0, hgn⟩
  exact OMA.P_mo_326022_c2.binomConv_unique C g (gaussMoment (-C)) hg0 rfl hgn
    (OMA.P_mo_326022_c2.binomConv_inv C)
