import OMAStatements.S_mo_220938_c2

open OMA.S_mo_220938_c2 Finset
open scoped Ring

noncomputable section
namespace ElimGF
variable {R : Type} [CommRing R] (K : Kernel R) (t z : R)

private lemma cutoff {a : R} {n i : ℕ} (ha : a^n = 0) (hi : n ≤ i) : a^i = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [pow_add, ha, zero_mul]

private lemma layer_step {n : ℕ} (ht : t^n = 0) (k i : ℕ) :
    layer K t (k+1) i =
      ∑ j ∈ range n, t^(j+1) * jump K i j * layer K t k j := by
  rw [layer, finsum_eq_sum_of_support_subset]
  intro j hj
  by_contra hn
  have h : n ≤ j := le_of_not_gt (fun h => hn (mem_range.mpr h))
  exact hj (by dsimp only; rw [cutoff ht (show n ≤ j+1 by omega), zero_mul, zero_mul])

private lemma layer_dvd {n : ℕ} (ht : t^n = 0) (k i : ℕ) : t^k ∣ layer K t k i := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [layer_step K t ht]
    apply Finset.dvd_sum
    intro j _
    obtain ⟨b, hb⟩ := ih j
    refine ⟨t^j * jump K i j * b, ?_⟩
    rw [hb, pow_succ, pow_succ]
    ring

private def total (i : ℕ) := ∑ᶠ k : ℕ, layer K t k i

private lemma layer_zero {n : ℕ} (ht : t^n = 0) (i k : ℕ) (hk : n ≤ k) :
    layer K t k i = 0 := by
  have h := layer_dvd K t ht k i
  rwa [cutoff ht hk, zero_dvd_iff] at h

private lemma total_eq {n : ℕ} (ht : t^n = 0) (i : ℕ) :
    total K t i = ∑ k ∈ range n, layer K t k i := by
  apply finsum_eq_sum_of_support_subset
  intro k hk
  exact mem_range.mpr (lt_of_not_ge fun h => hk (layer_zero K t ht i k h))

private lemma split_sum {n : ℕ} (f : ℕ → R) (hf : f n = 0) :
    ∑ i ∈ range n, f i = f 0 + ∑ i ∈ range n, f (i+1) := by
  have h := Finset.sum_range_succ' f n
  rwa [sum_range_succ, hf, add_zero, add_comm _ (f 0)] at h

private lemma total_rec {n : ℕ} (ht : t^n = 0) (i : ℕ) :
    total K t i = 1 + ∑ j ∈ range n, t^(j+1) * jump K i j * total K t j := by
  simp only [total_eq K t ht]
  rw [split_sum (fun k => layer K t k i) (layer_zero K t ht i n le_rfl)]
  simp only [layer_step K t ht, show layer K t 0 i = 1 by rfl, Finset.mul_sum]
  rw [sum_comm]

variable (S : Stage R)

private def base (i : ℕ) := S.s + S.h * K.q^i

private def mat (i j : ℕ) :=
  S.x * t^j * (jump K i j + S.a + S.b * (K.q^i + K.q^j) + S.c * K.q^i * K.q^j)

private def output (j : ℕ) := S.e * z^j + S.x * t^j * (S.u + S.v * K.q^j)

private def System (n : ℕ) (y : ℕ → R) : Prop :=
  ∀ i, y i = base K S i + ∑ j ∈ range n, mat K t S i j * y j

private def value (n : ℕ) (y : ℕ → R) :=
  S.o + ∑ j ∈ range n, output K t z S j * y j

private lemma initial_system {n : ℕ} (ht : t^n = 0) :
    System K t (start t) n (total K t) := by
  intro i
  simpa [base, mat, start, pow_succ'] using total_rec K t ht i

private lemma initial_value {n : ℕ} (hz : z^n = 0) :
    FF t z = z * value (original t) t z (start t) n (total (original t) t) := by
  simp only [FF, value, start, output, zero_mul, mul_zero, add_zero, zero_add, one_mul]
  congr 1
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact mem_range.mpr (lt_of_not_ge fun h => hi (by dsimp only; rw [cutoff hz h, zero_mul]))

private def edge (i : ℕ) :=
  (K.A + S.a + S.b) + (K.B + K.q * (S.b + S.c)) * K.q^i

private lemma mat_down (i : ℕ) : mat K t S (i+1) 0 = S.x * edge K S i := by
  simp [mat, edge, jump, Nat.dist]
  ring

private lemma mat_up (j : ℕ) : mat K t S 0 (j+1) = S.x * t^(j+1) * edge K S j := by
  simp [mat, edge, jump, Nat.dist]
  ring

private lemma next_base (i : ℕ) :
    base K (advance K t z S) i =
      base K S (i+1) + mat K t S (i+1) 0 * pivot S * (S.s + S.h) := by
  rw [mat_down]
  simp only [base, advance, edge, pow_succ]
  ring

private lemma next_mat (i j : ℕ) :
    mat K t (advance K t z S) i j =
      mat K t S (i+1) (j+1) + mat K t S (i+1) 0 * pivot S * mat K t S 0 (j+1) := by
  have h : jump K (i+1) (j+1) = jump K i j := by
    simp [jump, Nat.dist]
  rw [mat_down, mat_up]
  simp only [mat, advance, edge, h, pow_succ]
  ring

private lemma next_output (hf : IsUnit (factor S)) (j : ℕ) :
    factor S * output K t z (advance K t z S) j =
      output K t z S (j+1) + weight S * pivot S * mat K t S 0 (j+1) := by
  rw [mat_up]
  calc
    _ = (factor S * (factor S)⁻¹ʳ) *
        (output K t z S (j+1) + weight S * pivot S * (S.x * t^(j+1) * edge K S j)) := by
      simp only [output, advance, edge, pow_succ]
      ring
    _ = _ := by rw [Ring.mul_inverse_cancel _ hf, one_mul]

private lemma nil_mul {a : R} (ha : IsNilpotent a) (b : R) : IsNilpotent (a*b) := by
  obtain ⟨m, hm⟩ := ha
  exact ⟨m, by rw [mul_pow, hm, zero_mul]⟩

private lemma denom_unit (hx : IsNilpotent S.x) :
    IsUnit (1 - S.x * (1 + S.a + 2*S.b + S.c)) :=
  (nil_mul hx _).isUnit_one_sub

private lemma factor_unit (hx : IsNilpotent S.x) (he : IsNilpotent S.e) (ho : S.o = 1) :
    IsUnit (factor S) := by
  have hw : IsNilpotent (weight S) :=
    (Commute.all _ _).isNilpotent_add he (nil_mul hx _)
  rw [factor, ho]
  exact (nil_mul (nil_mul hw _) _).isUnit_one_add

variable {n : ℕ} {y : ℕ → R}

private lemma split_row (ht : t^n = 0) (hy : System K t S n y) (i : ℕ) :
    y i = base K S i + (mat K t S i 0 * y 0 +
      ∑ j ∈ range n, mat K t S i (j+1) * y (j+1)) := by
  have h := hy i
  rw [split_sum (fun j => mat K t S i j * y j) (by simp [mat, ht])] at h
  exact h

private lemma solve_first (ht : t^n = 0) (hx : IsNilpotent S.x) (hy : System K t S n y) :
    y 0 = pivot S * (S.s + S.h + ∑ j ∈ range n, mat K t S 0 (j+1) * y (j+1)) := by
  have h := split_row K t S ht hy 0
  have hd : mat K t S 0 0 = S.x * (1 + S.a + 2*S.b + S.c) := by
    simp [mat, jump]
    ring
  rw [hd, show base K S 0 = S.s + S.h by simp [base]] at h
  rw [pivot, ← Ring.inverse_mul_cancel_left _ (y 0) (denom_unit S hx)]
  congr 1
  linear_combination h

private lemma remaining (ht : t^n = 0) (hx : IsNilpotent S.x) (hy : System K t S n y) :
    System K t (advance K t z S) n (fun i => y (i+1)) := by
  intro i
  dsimp only
  rw [split_row K t S ht hy (i+1), solve_first K t S ht hx hy, next_base]
  simp only [next_mat, add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private lemma extract_factor (ht : t^n = 0) (hz : z^n = 0) (hx : IsNilpotent S.x)
    (hf : IsUnit (factor S)) (hy : System K t S n y) :
    value K t z S n y =
      factor S * value K t z (advance K t z S) n (fun i => y (i+1)) := by
  unfold value
  rw [split_sum (fun j => output K t z S j * y j) (by simp [output, ht, hz]),
      solve_first K t S ht hx hy, show output K t z S 0 = weight S by simp [output, weight],
      mul_add (factor S), show (advance K t z S).o = 1 by rfl, mul_one, Finset.mul_sum _ _ (factor S)]
  simp only [← mul_assoc (factor S), next_output K t z S hf]
  rw [factor]
  simp only [add_mul, sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

private lemma product_formula (ht : t^n = 0) (hz : z^n = 0) (m : ℕ)
    (hx : IsNilpotent S.x) (hf : IsUnit (factor S)) (hy : System K t S n y)
    (tx : S.x * t^m = 0) (ze : S.e * z^m = 0) (ho : m = 0 → S.o = 1) :
    value K t z S n y =
      ∏ i ∈ range m, factor ((advance K t z)^[i] S) := by
  induction m generalizing S y with
  | zero =>
    simp only [pow_zero, mul_one] at tx ze
    simp [value, output, tx, ze, ho rfl]
  | succ m ih =>
    have hx' : IsNilpotent (advance K t z S).x := nil_mul hx t
    have he' : IsNilpotent (advance K t z S).e := by
      change IsNilpotent (S.e * z * (factor S)⁻¹ʳ)
      rw [mul_comm S.e z]
      exact nil_mul (nil_mul ⟨n, hz⟩ _) _
    have hf' := factor_unit (advance K t z S) hx' he' rfl
    have tx' : (advance K t z S).x * t^m = 0 := by
      change S.x * t * t^m = 0
      rwa [mul_assoc, ← pow_succ']
    have ze' : (advance K t z S).e * z^m = 0 := by
      change S.e * z * (factor S)⁻¹ʳ * z^m = 0
      rw [mul_right_comm, mul_assoc S.e, ← pow_succ', ze, zero_mul]
    rw [extract_factor K t z S ht hz hx hf hy,
      ih _ hx' hf' (remaining K t z S ht hx hy) tx' ze' (fun _ => rfl),
      Finset.prod_range_succ', mul_comm]
    simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

private lemma initial_factor (ht : IsNilpotent t) : IsUnit (factor (start t)) := by
  have h := (denom_unit (start t) ht).ringInverse
  simpa [factor, weight, pivot, start] using h

end ElimGF

open ElimGF

theorem OMA.solution : type_of% @OMA.S_mo_220938_c2.main := by
  intro R inst t z N ht hz
  rw [initial_value t z hz]
  congr 1
  exact product_formula (original t) t z (start t) ht hz (N+1)
    ⟨N+1, ht⟩ (initial_factor t ⟨N+1, ht⟩) (initial_system (original t) t ht)
    (by rw [ht, mul_zero]) (by rw [hz, mul_zero]) (by omega)

end

