import OMAStatements.S_mo_254332_c2

open Polynomial Filter OMA.S_mo_254332_c2 Finset Nat
open scoped Topology

private theorem moments {n : ℕ} (r : Fin n → ℝ) (e : ℕ → ℝ)
    (he : ∀ j, j ≤ n → e j = (univ.val.map r).esymm j)
    (d k : ℕ) (hk : 0 < k) (hd : k ≤ d) (hn : k ≤ n) :
    newton e d k = ∑ i, r i ^ k := by
  induction d generalizing k with
  | zero => omega
  | succ d ih =>
    have H := congrArg (MvPolynomial.aeval r)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) ℝ k hk)
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
      MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
      MvPolynomial.aeval_X] at H
    rw [newton, H, he k hn]
    congr 1
    apply Finset.sum_congr rfl
    intro a ha
    obtain ⟨ha, hj⟩ := Finset.mem_filter.mp ha
    have hs := mem_antidiagonal.mp ha
    obtain ⟨h1, h2⟩ := Set.mem_Ioo.mp hj
    rw [he a.1 (by omega), ih a.2 (by omega) (by omega) (by omega)]

private theorem bound {n : ℕ} (hn : 0 < n) (r : Fin n → ℝ) (L : ℝ)
    (hr : ∀ i, 0 < r i) (hm : ∃ i, r i = L) (hu : ∀ i, r i ≤ L) :
    1 ≤ (∑ i, r i ^ n) ^ ((1 : ℝ) / n) / L ∧
    (∑ i, r i ^ n) ^ ((1 : ℝ) / n) / L ≤ (n : ℝ) ^ ((1 : ℝ) / n) := by
  obtain ⟨i, hi⟩ := hm
  have hL : 0 < L := hi ▸ hr i
  have hlo : L ^ n ≤ ∑ j, r j ^ n := by
    rw [← hi]
    exact Finset.single_le_sum (f := fun j => r j ^ n)
      (fun j _ => pow_nonneg (hr j).le _) (mem_univ i)
  have hhi : (∑ j, r j ^ n) ≤ (n : ℝ) * L ^ n := by
    calc
      _ ≤ ∑ _j : Fin n, L ^ n :=
        Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (hr j).le (hu j) n
      _ = _ := by simp
  have hroot : (L ^ n) ^ ((1 : ℝ) / n) = L := by
    rw [one_div, Real.pow_rpow_inv_natCast hL.le hn.ne']
  constructor
  · rw [le_div_iff₀ hL, one_mul]
    exact hroot ▸ Real.rpow_le_rpow (pow_nonneg hL.le n) hlo
      (show 0 ≤ (1 : ℝ) / n by positivity)
  · rw [div_le_iff₀ hL]
    have h := Real.rpow_le_rpow ((pow_nonneg hL.le n).trans hlo) hhi
      (show 0 ≤ (1 : ℝ) / n by positivity)
    rwa [Real.mul_rpow (by positivity) (pow_nonneg hL.le n), hroot] at h

theorem OMA.solution : type_of% @OMA.S_mo_254332_c2.main := by
  intro f g a P L recA coeffA deg rootsA
  have rows : ∀ n k, row f g (fun m => a m 0) n k = a n k := by
    intro n
    induction n with
    | zero =>
      intro k
      cases k with
      | zero => rfl
      | succ k =>
        have h := coeff_eq_zero_of_natDegree_lt
          (show (P 0).natDegree < k + 1 by rw [deg]; omega)
        rw [coeffA] at h
        rw [row, (mul_eq_zero.mp h).resolve_left (by simp)]
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k => rw [row, ih, ih, recA n k]
  have bounds (n : ℕ) (hn : 0 < n) :
      1 ≤ estimate f g (fun m => a m 0) n / L n ∧
      estimate f g (fun m => a m 0) n / L n ≤ (n : ℝ) ^ ((1 : ℝ) / n) := by
    obtain ⟨r, _, hr, hroots, hm, hu⟩ := rootsA n hn
    have hc : (P n).roots.card = (P n).natDegree := by simp [hroots, deg]
    have hl : (P n).leadingCoeff ≠ 0 := by
      apply leadingCoeff_ne_zero.mpr
      intro hz
      have := deg n
      rw [hz, natDegree_zero] at this
      omega
    have he : ∀ j, j ≤ n → elementary (P n).coeff n j = (univ.val.map r).esymm j := by
      intro j hj
      have hv := coeff_eq_esymm_roots_of_card hc
        (show n - j ≤ (P n).natDegree by rw [deg]; omega)
      rw [deg, Nat.sub_sub_self hj, hroots] at hv
      unfold elementary
      have top : (P n).coeff n = (P n).leadingCoeff :=
        congrArg (P n).coeff (deg n).symm
      rw [hv, top, mul_div_cancel_left₀ _ (mul_ne_zero hl (by simp))]
    have hcoeff : (fun k => (-1 : ℝ) ^ k * row f g (fun m => a m 0) n k) =
        (P n).coeff := by
      funext k
      rw [rows, coeffA]
    unfold estimate
    simp only [hcoeff, moments r _ he n n hn le_rfl le_rfl]
    exact bound hn r (L n) hr hm hu
  refine ⟨bounds, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_rpow_div.comp tendsto_natCast_atTop_atTop) ?_ ?_⟩
  · exact (eventually_gt_atTop 0).mono fun n hn => (bounds n hn).1
  · exact (eventually_gt_atTop 0).mono fun n hn => (bounds n hn).2
