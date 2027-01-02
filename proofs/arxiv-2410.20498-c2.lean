import OMAStatements.S_arxiv_2410_20498_c2
import Mathlib

/-
Route (first-moment method). Weight each `x : Fin n → Bool` (the set `A_x = {v | x v}`) by
`W x = ∏_v (p if x v else 1 - p)`, `p = 2^(-d)`, so `∑ W = 1`. For a subcube `C` with `|C| = N = 2^d`
and `u ∈ C`, the event `A_x ∩ C = {u}` is a product condition, and `∑_x W x [A_x ∩ C = {u}] =
p (1-p)^(N-1)` by expanding `∏_v ∑_b`. Summing over `u ∈ C` gives `N p (1-p)^(N-1) = (1-p)^(N-1)`, so the
`W`-average of `λ(n,d,1,A_x)` is `(1-p)^(N-1)` and some `x` reaches it. Finally
`(1 - 1/N)^(N-1) = (1 + 1/(N-1))^(-(N-1)) ≥ e^(-1)` from `1 + t ≤ e^t`.
-/

namespace K2_arxiv_2410_20498

open OMA.S_arxiv_2410_20498_c2 Finset

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

noncomputable def W (p : ℝ) (x : V → Bool) : ℝ := ∏ v, wt p (x v)

theorem W_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (x : V → Bool) : 0 < W p x := by
  unfold W; apply Finset.prod_pos; intro v _; unfold wt; split_ifs <;> linarith

theorem sum_W (p : ℝ) : ∑ x : V → Bool, W p x = 1 := by
  unfold W
  have h := Finset.sum_prod_piFinset (ι := V) (Finset.univ : Finset Bool) (fun _ b => wt p b)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  simp [wt]

theorem one_point (p : ℝ) (C : Finset V) (u : V) (hu : u ∈ C) :
    ∑ x : V → Bool, W p x * (if C.filter (fun v => x v = true) = {u} then 1 else 0) =
      p * (1 - p) ^ (C.card - 1) := by
  have hcond : ∀ x : V → Bool, (C.filter (fun v => x v = true) = {u}) ↔
      ∀ v, (v ∈ C → (x v = true ↔ v = u)) := by
    intro x
    constructor
    · intro h v hv
      have := congrArg (fun s => v ∈ s) h
      simp only [Finset.mem_filter, Finset.mem_singleton, eq_iff_iff] at this
      constructor
      · intro hx; exact this.1 ⟨hv, hx⟩
      · intro hvu; exact (this.2 hvu).2
    · intro h
      ext v
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hv, hx⟩; exact (h v hv).1 hx
      · rintro rfl; exact ⟨hu, (h v hu).2 rfl⟩
  have hterm : ∀ x : V → Bool, W p x * (if C.filter (fun v => x v = true) = {u} then 1 else 0) =
      ∏ v, (wt p (x v) * (if (v ∈ C → (x v = true ↔ v = u)) then 1 else 0)) := by
    intro x
    rw [Finset.prod_mul_distrib, Fintype.prod_boole]
    unfold W
    congr 1
    exact if_congr (hcond x) rfl rfl
  simp_rw [hterm]
  have h := Finset.sum_prod_piFinset (ι := V) (Finset.univ : Finset Bool)
    (fun v b => wt p b * (if (v ∈ C → (b = true ↔ v = u)) then 1 else 0))
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have hv : ∀ v, (∑ b ∈ (Finset.univ : Finset Bool),
      wt p b * (if (v ∈ C → (b = true ↔ v = u)) then 1 else 0)) =
      if v ∈ C then (if v = u then p else 1 - p) else 1 := by
    intro v
    rw [Fintype.sum_bool]
    by_cases hvC : v ∈ C
    · by_cases hvu : v = u
      · subst hvu; simp [wt, hu]
      · simp [wt, hvC, hvu]
    · simp [wt, hvC]
  simp_rw [hv]
  rw [Finset.prod_ite_mem, Finset.univ_inter, ← Finset.mul_prod_erase C _ hu]
  congr 1
  · exact if_pos rfl
  rw [Finset.prod_congr rfl (g := fun _ => 1 - p), Finset.prod_const, Finset.card_erase_of_mem hu]
  intro v hv
  rw [if_neg (Finset.ne_of_mem_erase hv)]

theorem exactly_one (p : ℝ) (C : Finset V) :
    ∑ x : V → Bool, W p x * (if (C.filter (fun v => x v = true)).card = 1 then 1 else 0) =
      C.card * (p * (1 - p) ^ (C.card - 1)) := by
  have hind : ∀ x : V → Bool, (if (C.filter (fun v => x v = true)).card = 1 then (1 : ℝ) else 0) =
      ∑ u ∈ C, (if C.filter (fun v => x v = true) = {u} then 1 else 0) := by
    intro x
    split_ifs with h
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 h
      have haC : a ∈ C := by
        have : a ∈ C.filter (fun v => x v = true) := by rw [ha]; exact Finset.mem_singleton_self a
        exact (Finset.mem_filter.1 this).1
      rw [Finset.sum_eq_single a]
      · simp [ha]
      · intro b _ hb
        rw [if_neg]
        rw [ha]; intro h'; exact hb (Finset.singleton_injective h').symm
      · intro h'; exact absurd haC h'
    · symm
      apply Finset.sum_eq_zero
      intro u _
      rw [if_neg]
      intro h'; apply h; rw [h']; rfl
  simp_rw [hind, Finset.mul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl (fun u hu => one_point p C u hu)]
  simp

end K2_arxiv_2410_20498

namespace K2_arxiv_2410_20498

open OMA.S_arxiv_2410_20498_c2 Finset

theorem card_cube {n : ℕ} (F : Finset (Fin n)) (z : Fin n → Bool) : (cube F z).card = 2 ^ F.card := by
  have : cube F z = Fintype.piFinset (fun i => if i ∈ F then (Finset.univ : Finset Bool) else {z i}) := by
    ext y
    simp only [cube, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      split_ifs with hi
      · exact Finset.mem_univ _
      · rw [Finset.mem_singleton]; exact h i hi
    · intro h i hi
      have := h i
      rw [if_neg hi, Finset.mem_singleton] at this
      exact this
  rw [this, Fintype.card_piFinset]
  have : ∀ i, ((if i ∈ F then (Finset.univ : Finset Bool) else {z i}).card) =
      if i ∈ F then 2 else 1 := by
    intro i; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem exp_bound (k : ℕ) (hk : 1 ≤ k) :
    Real.exp (-1) ≤ (1 - 1 / ((k : ℝ) + 1)) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 / (k : ℝ))
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith) k
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have heq : (1 - 1 / ((k : ℝ) + 1)) ^ k = 1 / (1 + 1 / (k : ℝ)) ^ k := by
    have e : 1 - 1 / ((k : ℝ) + 1) = 1 / (1 + 1 / (k : ℝ)) := by field_simp; ring
    rw [e, div_pow, one_pow]
  rw [heq, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h1

end K2_arxiv_2410_20498

open K2_arxiv_2410_20498 OMA.S_arxiv_2410_20498_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2410_20498_c2.main := by
  intro n d hd hdn
  set N : ℕ := 2 ^ d with hN
  have hN2 : 2 ≤ N := by
    rw [hN]; calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  set p : ℝ := 1 / (2 : ℝ) ^ d with hp
  have hNr : ((N : ℕ) : ℝ) = (2 : ℝ) ^ d := by rw [hN]; push_cast; ring
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by
    rw [hp, div_lt_one (by positivity)]
    have : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) hd
    linarith
  set μ : ℝ := (1 - p) ^ (N - 1) with hμ
  -- the set A_x
  let A : ((Fin n → Bool) → Bool) → Finset (Fin n → Bool) := fun x => Finset.univ.filter (fun v => x v = true)
  have hinter : ∀ x (P : Finset (Fin n) × (Fin n → Bool)), A x ∩ cube P.1 P.2 = (cube P.1 P.2).filter (fun v => x v = true) := by
    intro x P; ext v; simp [A, and_comm]
  have hpairs_pos : (0 : ℝ) < (pairs n d).card := by
    have : (pairs n d).Nonempty := by
      unfold pairs
      refine Finset.Nonempty.product ?_ Finset.univ_nonempty
      exact Finset.powersetCard_nonempty.2 (by simpa using hdn)
    exact_mod_cast this.card_pos
  have havg : ∑ x : (Fin n → Bool) → Bool, W p x * frac n d 1 (A x) = μ := by
    have hfrac : ∀ x, frac n d 1 (A x) =
        (∑ P ∈ pairs n d, (if ((cube P.1 P.2).filter (fun v => x v = true)).card = 1 then (1 : ℝ) else 0))
          / (pairs n d).card := by
      intro x
      unfold frac
      congr 1
      rw [Finset.sum_boole]
      congr 2
      apply Finset.filter_congr
      intro P _
      rw [hinter]
    simp_rw [hfrac, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hP : ∀ P ∈ pairs n d, (∑ x : (Fin n → Bool) → Bool, W p x *
        (if ((cube P.1 P.2).filter (fun v => x v = true)).card = 1 then (1 : ℝ) else 0)) = μ := by
      intro P hPm
      rw [exactly_one p (cube P.1 P.2), card_cube]
      have hF : P.1.card = d := by
        unfold pairs at hPm
        exact (Finset.mem_powersetCard.1 (Finset.mem_product.1 hPm).1).2
      rw [hF, hμ]
      rw [← hN]
      have : ((N : ℕ) : ℝ) * p = 1 := by rw [hNr, hp]; field_simp
      rw [← mul_assoc, this, one_mul]
    rw [Finset.sum_congr rfl hP, Finset.sum_const, nsmul_eq_mul]
    field_simp
  -- some x reaches the average
  have hex : ∃ x ∈ (Finset.univ : Finset ((Fin n → Bool) → Bool)), W p x * μ ≤ W p x * frac n d 1 (A x) := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    rw [havg, ← Finset.sum_mul, sum_W, one_mul]
  obtain ⟨x, _, hx⟩ := hex
  have hμx : μ ≤ frac n d 1 (A x) := le_of_mul_le_mul_left hx (W_pos p hp0 hp1 x)
  refine ⟨A x, ?_, ?_⟩
  · calc (1 - 1 / (2 : ℝ) ^ d) ^ (2 ^ d - 1) = μ := by rw [hμ, hp]
      _ ≤ _ := hμx
  · have hk : 1 ≤ N - 1 := by omega
    have := exp_bound (N - 1) hk
    have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ d := by
      rw [← hNr]; have : 1 ≤ N := by omega
      push_cast [this]; ring
    rw [hcast] at this
    calc Real.exp (-1) ≤ (1 - 1 / (2 : ℝ) ^ d) ^ (N - 1) := this
      _ = μ := by rw [hμ, hp]
      _ ≤ _ := hμx
