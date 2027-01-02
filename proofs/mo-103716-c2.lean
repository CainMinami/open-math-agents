import OMAStatements.S_mo_103716_c2

open OMA.S_mo_103716_c2 Filter Topology Finset Equiv

namespace Necklace

variable {n : ℕ}

/-- Place p first and relabel the remaining values in increasing order. -/
noncomputable def prepend (p : Fin (n+1)) (σ : Perm (Fin n)) : Perm (Fin (n+1)) :=
  Equiv.ofBijective (Fin.cons p (fun i => p.succAbove (σ i)) : Fin (n+1) → Fin (n+1))
    (Finite.injective_iff_bijective.mp (Fin.cons_injective_of_injective
      (by rintro ⟨i, hi⟩; exact Fin.succAbove_ne p (σ i) hi)
      ((Fin.succAbove_right_injective (p := p)).comp σ.injective)))

@[simp] lemma headVal (p : Fin (n+1)) (σ : Perm (Fin n)) :
    prepend p σ 0 = p := rfl

@[simp] lemma tailVal (p : Fin (n+1)) (σ : Perm (Fin n)) (i : Fin n) :
    prepend p σ i.succ = p.succAbove (σ i) := rfl

noncomputable def splitPerm (n : ℕ) : Fin (n+1) × Perm (Fin n) ≃ Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun x => prepend x.1 x.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).2
    refine ⟨?_, (Fintype.card_congr Perm.decomposeFin).symm⟩
    rintro ⟨p, σ⟩ ⟨q, τ⟩ h
    change prepend p σ = prepend q τ at h
    have e : p = q := congrArg (fun f : Perm (Fin (n+1)) => f 0) h
    subst q
    have : σ = τ := by
      apply Equiv.ext; intro i
      apply Fin.succAbove_right_injective (p := p)
      exact congrArg (fun f : Perm (Fin (n+1)) => f i.succ) h
    rw [this])

/-- The first entry adds one inversion for each of the p smaller values. -/
lemma invStep (p : Fin (n+1)) (σ : Perm (Fin n)) :
    inversions (prepend p σ) = p.val + inversions σ := by
  unfold inversions
  rw [Fin.sum_univ_succ]
  congr 1
  · have h := Equiv.sum_comp (prepend p σ) (fun j => if j < p then (1 : ℕ) else 0)
    rw [Fin.sum_univ_succ] at h
    simp only [headVal, lt_self_iff_false, if_false, zero_add] at h
    rw [Fin.sum_univ_succ]
    simp only [headVal, lt_self_iff_false, false_and, if_false, zero_add,
      Fin.succ_pos, true_and]
    rw [h]
    simp
    rw [show univ.filter (fun j => j < p) = Iio p by ext; simp, Fin.card_Iio]
  · apply sum_congr rfl
    intro i _
    rw [Fin.sum_univ_succ]
    simp [Fin.succAbove_lt_succAbove_iff]

lemma gen (n : ℕ) (q : ℝ) : invGen n q =
    ∏ i ∈ range n, ∑ k ∈ range (i + 1), q ^ k := by
  induction n with
  | zero => simp [invGen, inversions]
  | succ n ih =>
    rw [prod_range_succ, ← ih, mul_comm, ← Fin.sum_univ_eq_sum_range]
    unfold invGen
    rw [← (splitPerm n).sum_comp, Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    exact sum_congr rfl fun σ _ => by
      change q ^ inversions (prepend p σ) = _
      rw [invStep, pow_add]

/-- Burnside numerator after removing the identity rotation. -/
noncomputable def rest (a p : ℕ) : ℝ :=
  ∑ d ∈ p.divisors.erase 1, (Nat.totient d : ℝ) * (a : ℝ) ^ (p / d)

/-- Replacing a^p by a^p - 1 adds one to the discarded numerator. -/
noncomputable def err (a p : ℕ) : ℝ :=
  (1 + rest a p) / ((a : ℝ)^p - 1)

variable {a p : ℕ}

lemma large (ha : 2 ≤ a) (hp : 0 < p) : 2 ≤ (a : ℝ)^p := by
  have h : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  exact h.trans (le_self_pow₀ (by linarith) hp.ne')

lemma errPos (ha : 2 ≤ a) (hp : 0 < p) : 0 ≤ err a p := by
  have hd : 0 < (a : ℝ)^p - 1 := by linarith [large ha hp]
  unfold err rest
  positivity

lemma restBound (ha : 2 ≤ a) :
    rest a p ≤ (p : ℝ) * (a : ℝ)^(p/2) := by
  have h : 1 ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
  have ht : (∑ d ∈ p.divisors, (Nat.totient d : ℝ)) = p := by
    exact_mod_cast Nat.sum_totient p
  calc
    _ ≤ ∑ d ∈ p.divisors.erase 1, (Nat.totient d : ℝ) * (a : ℝ)^(p/2) := by
      refine sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ h (Nat.div_le_div_left ?_ (by decide))) (by positivity)
      obtain ⟨hne, hm⟩ := mem_erase.mp hd
      have := Nat.pos_of_mem_divisors hm
      omega
    _ ≤ ∑ d ∈ p.divisors, (Nat.totient d : ℝ) * (a : ℝ)^(p/2) :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
    _ = _ := by rw [← sum_mul, ht]

lemma errBound (ha : 2 ≤ a) (hp : 0 < p) :
    err a p ≤ 4 * ((p : ℝ)^1 * (3/4 : ℝ)^p) := by
  have h : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  have h1 : 1 ≤ (a : ℝ) := by linarith
  have hp' : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have H := large ha hp
  have hr : (a : ℝ)^(p/2) ≤ (3/4 : ℝ)^p * (a : ℝ)^p := by
    have hs : ((a : ℝ)^(p/2))^2 ≤ (a : ℝ)^p := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ h1 (by omega)
    have ht : (a : ℝ)^p ≤ ((3/4 : ℝ)^p * (a : ℝ)^p)^2 := by
      rw [← mul_pow, ← pow_mul, mul_comm p, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    exact le_of_sq_le_sq (hs.trans ht) (by positivity)
  unfold err
  rw [pow_one, div_le_iff₀ (by linarith : 0 < (a : ℝ)^p - 1)]
  calc
    _ ≤ 2 * (p : ℝ) * (a : ℝ)^(p/2) := by
      have h2 := one_le_pow₀ (n := p/2) h1
      nlinarith [restBound (p := p) ha]
    _ ≤ 2 * (p : ℝ) * ((3/4 : ℝ)^p * (a : ℝ)^p) := by gcongr
    _ ≤ _ := by
      nlinarith only [mul_nonneg (show 0 ≤ (p : ℝ) * (3/4 : ℝ)^p by positivity)
        (sub_nonneg.mpr H)]

/-- The geometric sum for the new permutation entry absorbs a^p - 1. -/
lemma factor (ha : 2 ≤ a) (hp : 0 < p) :
    N p a / ((((a : ℝ) - 1) / p) * ∑ k ∈ range p, (a : ℝ)^k) = 1 + err a p := by
  have hd : 0 < (a : ℝ)^p - 1 := by linarith [large ha hp]
  have hs : N p a = (rest a p + (a : ℝ)^p) / p := by
    unfold N rest
    rw [← sum_erase_add _ _ (Nat.one_mem_divisors.mpr hp.ne')]
    simp
  rw [hs, div_mul_eq_mul_div, mul_comm ((a : ℝ) - 1), geom_sum_mul]
  unfold err
  field_simp
  ring

lemma ratio (ha : 2 ≤ a) (n : ℕ) :
    (∏ i ∈ range n, N (i + 1) a) /
        (((a : ℝ) - 1) ^ n / n.factorial * invGen n a) =
      ∏ i ∈ range n, (1 + err a (i+1)) := by
  have hf : (∏ i ∈ range n, ((i+1 : ℕ) : ℝ)) = n.factorial := by
    exact_mod_cast prod_range_add_one_eq_factorial n
  have step := fun i => (factor ha (Nat.succ_pos i)).symm
  simp_rw [step]
  rw [prod_div_distrib, prod_mul_distrib, prod_div_distrib, prod_const,
    card_range, hf, gen]

end Necklace

open Necklace

theorem OMA.solution : type_of% @OMA.S_mo_103716_c2.main := by
  refine ⟨gen, ?_⟩
  intro a ha
  have hs : Summable (fun i : ℕ => err a (i+1)) := by
    have h := (summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖(3/4 : ℝ)‖ < 1 by norm_num)).mul_left (4 : ℝ)
    exact Summable.of_nonneg_of_le (fun i => errPos ha (Nat.succ_pos i))
      (fun i => errBound ha (Nat.succ_pos i)) ((summable_nat_add_iff 1).mpr h)
  have ht := (Real.multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat
  refine ⟨_, lt_of_lt_of_le zero_lt_one (ge_of_tendsto ht ?_), ?_⟩
  · exact Eventually.of_forall fun n => Finset.one_le_prod fun i _ =>
      le_add_of_nonneg_right (errPos ha (Nat.succ_pos i))
  · simp_rw [ratio ha]
    exact ht

