import OMAStatements.S_mo_266237_c2

open Finset OMA.S_mo_266237_c2
noncomputable section
namespace Spectrum
variable {N K m : ℕ}

lemma expansion (u : ℕ → ℚ) {n : ℕ} (hn : n ≤ N) :
    u n = ∑ r : Fin (N+1), (kernel N u).coeff r.val * ((2 : ℚ)^n)^r.val := by
  have hi : Set.InjOn (fun k : ℕ => (2 : ℚ)^k) (range (N+1)) :=
    (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective.injOn
  have hd : (kernel N u).natDegree ≤ N := by
    apply Polynomial.natDegree_le_of_degree_le
    simpa only [kernel, card_range, Nat.add_sub_cancel] using Lagrange.degree_interpolate_le u hi
  calc
    _ = (kernel N u).eval ((2 : ℚ)^n) :=
      (Lagrange.eval_interpolate_at_node u hi (mem_range.mpr (Nat.lt_succ_of_le hn))).symm
    _ = _ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
      exact (Fin.sum_univ_eq_sum_range (fun k => (kernel N u).coeff k * ((2 : ℚ)^n)^k)
        (N+1)).symm

def score (f τ : Fin N → Fin K) (t : Test K) := ∑ i, hit (τ i) (f i) t

lemma left (f τ : Fin N → Fin K) (j : Fin K) :
    score f τ (.inl j) = (univ.filter fun i => f i = j).card := by
  simp only [score, hit, sum_boole, Nat.cast_id]

lemma right (f τ : Fin N → Fin K) (p : Equiv.Perm (Fin K)) :
    score f τ (.inr p) = (univ.filter fun i => f i ≠ p (τ i)).card := by
  simp only [score, hit, sum_boole, Nat.cast_id]

lemma bound (f τ : Fin N → Fin K) (t : Test K) : score f τ t ≤ N := by
  cases t with
  | inl j => rw [left]; exact (card_filter_le _ _).trans (by simp)
  | inr p => rw [right]; exact (card_filter_le _ _).trans (by simp)

lemma indicator (f τ : Fin N → Fin K) (m d : ℕ) :
    (∏ t, mask m d t (score f τ t)) =
      if f ∈ balanced N K m ∧ d ≤ distance f τ then 1 else 0 := by
  simp only [balanced, mem_filter, mem_univ, true_and, distance, le_inf'_iff, forall_const]
  split
  next h =>
    apply prod_eq_one
    intro t _
    cases t with
    | inl j => simp only [left, mask, if_pos (h.1 j)]
    | inr p => simp only [right, mask, if_pos (h.2 p)]
  next h =>
    rcases not_and_or.mp h with h | h
    · obtain ⟨j,hj⟩ := not_forall.mp h
      apply prod_eq_zero (mem_univ (Sum.inl j))
      rw [left, mask, if_neg hj]
    · obtain ⟨p,hp⟩ := not_forall.mp h
      apply prod_eq_zero (mem_univ (Sum.inr p))
      rw [right, mask, if_neg hp]

lemma transform (f τ : Fin N → Fin K) (m d : ℕ) :
    (∏ t, mask m d t (score f τ t)) =
    ∑ r : Test K → Fin (N+1),
      (∏ t, (kernel N (mask m d t)).coeff (r t).val) *
      ∏ i, wave r (τ i) (f i) := by
  calc
    _ = ∏ t : Test K, ∑ k : Fin (N+1),
        (kernel N (mask m d t)).coeff k.val * ((2 : ℚ)^score f τ t)^k.val :=
      prod_congr rfl fun t _ => expansion _ (bound f τ t)
    _ = _ := by
      rw [Fintype.prod_sum]
      apply sum_congr rfl
      intro r _
      rw [prod_mul_distrib]
      congr 1
      unfold wave
      rw [prod_comm (s := (univ : Finset (Fin N)))]
      apply prod_congr rfl
      intro t _
      rw [prod_pow, prod_pow_eq_pow_sum]
      rfl

lemma factor {τ : Fin N → Fin K} (hτ : τ ∈ balanced N K m)
    (r : Test K → Fin (N+1)) :
    (∑ f : Fin N → Fin K, ∏ i, wave r (τ i) (f i)) =
      ∏ a : Fin K, (∑ b, wave r a b)^m := by
  have h := (mem_filter.mp hτ).2
  rw [← Fintype.prod_sum (fun (i : Fin N) (b : Fin K) => wave r (τ i) b)]
  rw [← prod_fiberwise_of_maps_to' (g := τ) (fun i _ => mem_univ (τ i))
    (fun a => ∑ b, wave r a b)]
  simp only [prod_const, h]

lemma tail {τ : Fin N → Fin K} (hτ : τ ∈ balanced N K m) (d : ℕ) :
    tailSum N K m d =
      ∑ f ∈ balanced N K m, if d ≤ distance f τ then (1 : ℚ) else 0 := by
  calc
    _ = ∑ f : Fin N → Fin K, ∏ t, mask m d t (score f τ t) := by
      simp_rw [transform]
      rw [sum_comm (s := (univ : Finset (Fin N → Fin K)))]
      unfold tailSum
      apply sum_congr rfl
      intro r _
      rw [← mul_sum, factor hτ]
    _ = _ := by
      simp_rw [indicator]
      rw [sum_boole, sum_boole]
      congr 2
      ext f
      simp

end Spectrum

theorem OMA.solution : type_of% @OMA.S_mo_266237_c2.main := by
  intro N K m _ _ τ hτ d
  rw [Spectrum.tail hτ d, Spectrum.tail hτ (d+1), Spectrum.tail hτ 0]
  simp only [Nat.zero_le, if_true, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← sum_sub_distrib, ← sum_boole]
  apply sum_congr rfl
  intro f _
  split_ifs <;> first | norm_num; done | omega
