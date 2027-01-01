import OMAStatements.S_arxiv_2609_09917_c2
import Mathlib

namespace XZ

open Filter Topology Finset OMA.S_arxiv_2609_09917_c2

/-- rational multiples of a fixed power of pi -/
def QP (w : ℕ) (x : ℝ) : Prop := ∃ q : ℚ, x = q * Real.pi ^ w

lemma QP.mul {a b : ℕ} {x y : ℝ} (hx : QP a x) (hy : QP b y) : QP (a + b) (x * y) := by
  obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy
  exact ⟨p * q, by push_cast; ring⟩

lemma QP.smul {a : ℕ} {x : ℝ} (c : ℚ) (hx : QP a x) : QP a (c * x) := by
  obtain ⟨p, rfl⟩ := hx
  exact ⟨c * p, by push_cast; ring⟩

lemma QP.sum {ι : Type} (s : Finset ι) {a : ℕ} (f : ι → ℝ) (h : ∀ i ∈ s, QP a (f i)) :
    QP a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨p, hp⟩ := h i (by simp)
    obtain ⟨q, hq⟩ := ih fun j hj => h j (by simp [hj])
    exact ⟨p + q, by rw [Finset.sum_insert hi, hp, hq]; push_cast; ring⟩

lemma nested_eq (N : ℕ) (F : List (ℕ → ℝ)) (g : ℕ → ℝ) (h : ∀ j, F.get j = g) :
    nested N F = MvPolynomial.aeval (fun i : Fin N => g ((i : ℕ) + 1))
      (MvPolynomial.esymm (Fin N) ℚ F.length) := by
  rw [MvPolynomial.esymm, map_sum, nested]
  simp only [map_prod, MvPolynomial.aeval_X, h]
  refine Finset.sum_bij' (fun m _ => Finset.univ.map m.toEmbedding)
    (fun s hs => s.orderEmbOfFin (Finset.mem_powersetCard.1 hs).2) ?_ ?_ ?_ ?_ ?_
  · intro m _; simp [Finset.mem_powersetCard]
  · intro s _; simp
  · intro m _
    symm
    apply Finset.orderEmbOfFin_unique'
    intro x; simp
  · intro s hs
    apply Finset.coe_injective
    simp
  · intro m _
    rw [Finset.prod_map]; rfl

/-- Newton: limits of elementary symmetric functions from limits of power sums. -/
lemma esymm_lim (g : ℕ → ℝ) (k : ℕ)
    (hp : ∀ j, 1 ≤ j → ∃ L, QP (k * j) L ∧
      Tendsto (fun N => ∑ i : Fin N, g ((i : ℕ) + 1) ^ j) atTop (𝓝 L)) (d : ℕ) :
    ∃ L, QP (k * d) L ∧ Tendsto (fun N => MvPolynomial.aeval (fun i : Fin N => g ((i : ℕ) + 1))
      (MvPolynomial.esymm (Fin N) ℚ d)) atTop (𝓝 L) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, ⟨1, by simp⟩, by simp⟩
  have hE : ∀ a : ℕ × ℕ, ∃ L, a ∈ (antidiagonal d).filter (fun a => a.1 < d) →
      QP (k * a.1) L ∧ Tendsto (fun N => MvPolynomial.aeval (fun i : Fin N => g ((i : ℕ) + 1))
      (MvPolynomial.esymm (Fin N) ℚ a.1)) atTop (𝓝 L) := by
    intro a
    by_cases ha : a.1 < d
    · obtain ⟨L, h⟩ := ih a.1 ha; exact ⟨L, fun _ => h⟩
    · exact ⟨0, fun h => absurd (Finset.mem_filter.1 h).2 ha⟩
  have hP : ∀ a : ℕ × ℕ, ∃ L, a ∈ (antidiagonal d).filter (fun a => a.1 < d) →
      QP (k * a.2) L ∧ Tendsto (fun N => ∑ i : Fin N, g ((i : ℕ) + 1) ^ a.2) atTop (𝓝 L) := by
    intro a
    by_cases ha : 1 ≤ a.2
    · obtain ⟨L, h⟩ := hp a.2 ha; exact ⟨L, fun _ => h⟩
    · refine ⟨0, fun h => absurd (Finset.mem_filter.1 h) ?_⟩
      rw [HasAntidiagonal.mem_antidiagonal]; omega
  choose E hE using hE
  choose P hP using hP
  refine ⟨(((d : ℚ)⁻¹ * (-1) ^ (d + 1) : ℚ) : ℝ) *
    ∑ a ∈ (antidiagonal d).filter (fun a => a.1 < d), (((-1) ^ a.1 : ℚ) : ℝ) * (E a * P a), ?_, ?_⟩
  · refine QP.smul _ (QP.sum _ _ fun a ha => QP.smul _ ?_)
    have h1 := (hE a ha).1.mul (hP a ha).1
    rwa [← mul_add, HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_filter.1 ha).1] at h1
  · have key : ∀ N, MvPolynomial.aeval (fun i : Fin N => g ((i : ℕ) + 1))
        (MvPolynomial.esymm (Fin N) ℚ d) = (((d : ℚ)⁻¹ * (-1) ^ (d + 1) : ℚ) : ℝ) *
        ∑ a ∈ (antidiagonal d).filter (fun a => a.1 < d), (((-1) ^ a.1 : ℚ) : ℝ) *
          (MvPolynomial.aeval (fun i : Fin N => g ((i : ℕ) + 1)) (MvPolynomial.esymm (Fin N) ℚ a.1)
            * ∑ i : Fin N, g ((i : ℕ) + 1) ^ a.2) := by
      intro N
      have h := congrArg (MvPolynomial.aeval (fun i : Fin N => g ((i : ℕ) + 1)))
        (MvPolynomial.mul_esymm_eq_sum (Fin N) ℚ d)
      simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, MvPolynomial.psum,
        MvPolynomial.aeval_X] at h
      have hd' : (d : ℝ) ≠ 0 := by positivity
      rw [← mul_right_inj' hd', h]
      push_cast
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hd', one_mul]
      simp only [mul_assoc]
    simp only [key]
    exact (tendsto_finsetSum _ fun a ha =>
      ((hE a ha).2.mul (hP a ha).2).const_mul _).const_mul _

/-- sums of a function vanishing at even integers -/
lemma sum_odd (F : ℕ → ℝ) (h : ∀ i, F (2 * i) = 0) (M : ℕ) :
    ∑ n ∈ range M, F n = ∑ i ∈ range (M / 2), F (2 * i + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' M with ⟨c, rfl | rfl⟩
    · rw [h, show (2 * c + 1) / 2 = c by omega, show 2 * c / 2 = c by omega, add_zero]
    · rw [show (2 * c + 1 + 1) / 2 = c + 1 by omega, show (2 * c + 1) / 2 = c by omega,
        Finset.sum_range_succ]

lemma odd_even_sum (s : ℕ) (hs : 1 ≤ s) :
    ∃ L, QP (2 * s) L ∧ Tendsto (fun M => ∑ i ∈ range M, 1 / (2 * (i : ℝ) + 1) ^ (2 * s)) atTop (𝓝 L) := by
  have h := hasSum_zeta_nat (k := s) (by omega)
  set Z := ((-1 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (2 * s - 1) * Real.pi ^ (2 * s) *
        bernoulli (2 * s) / (2 * s).factorial) with hZ
  have hZq : QP (2 * s) Z := ⟨(-1) ^ (s + 1) * 2 ^ (2 * s - 1) * bernoulli (2 * s) / (2 * s).factorial, by
    rw [hZ]; push_cast; ring⟩
  have h2 : Tendsto (fun M => ∑ n ∈ range (2 * M), 1 / (n : ℝ) ^ (2 * s)) atTop (𝓝 Z) :=
    h.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have h3 := h.tendsto_sum_nat.const_mul ((1 / 2 : ℝ) ^ (2 * s))
  refine ⟨Z - (1 / 2 : ℝ) ^ (2 * s) * Z, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := hZq
    exact ⟨q - (1 / 2) ^ (2 * s) * q, by rw [hq]; push_cast; ring⟩
  · refine (h2.sub h3).congr fun M => ?_
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ _ M, Finset.sum_range_succ _ M, ← ih]
      push_cast
      rw [mul_add, show (1 / 2 : ℝ) ^ (2 * s) * (1 / (M : ℝ) ^ (2 * s)) = 1 / (2 * (M : ℝ)) ^ (2 * s) by
        rw [mul_pow, one_div_pow]; field_simp]
      ring

lemma odd_odd_sum (w : ℕ) (hw : Odd w) :
    ∃ L, QP w L ∧ Tendsto (fun M => ∑ i ∈ range M, (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) ^ w) atTop (𝓝 L) := by
  obtain ⟨s, rfl⟩ := hw
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · refine ⟨Real.pi / 4, ⟨1 / 4, by push_cast; ring⟩, ?_⟩
    simpa using Real.tendsto_sum_pi_div_four
  have h := hasSum_one_div_nat_pow_mul_sin (k := s) (by omega) (x := 1 / 4) (by norm_num)
  refine ⟨_, ?_, (h.tendsto_sum_nat.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))).congr
    fun M => ?_⟩
  · refine ⟨(-1) ^ (s + 1) * 2 ^ (2 * s + 1) / 2 / (2 * s + 1).factorial *
      (Polynomial.bernoulli (2 * s + 1)).eval (1 / 4), ?_⟩
    have : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * s + 1))).eval (1 / 4 : ℝ) =
        (((Polynomial.bernoulli (2 * s + 1)).eval (1 / 4) : ℚ) : ℝ) := by
      rw [show (1 / 4 : ℝ) = algebraMap ℚ ℝ (1 / 4) by simp, Polynomial.eval_map_algebraMap,
        Polynomial.aeval_algebraMap_apply]
      simp
    rw [this]; push_cast; ring
  · simp only [Function.comp, id]
    rw [sum_odd _ (fun i => ?_), Nat.mul_div_cancel_left _ (by norm_num)]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have : Real.sin (2 * Real.pi * ((2 * i + 1 : ℕ) : ℝ) * (1 / 4)) = (-1) ^ i := by
        rw [show 2 * Real.pi * ((2 * i + 1 : ℕ) : ℝ) * (1 / 4) = Real.pi / 2 + i * Real.pi by
          push_cast; ring, Real.sin_add_nat_mul_pi]; simp
      rw [this]; push_cast; ring
    · have : Real.sin (2 * Real.pi * ((2 * i : ℕ) : ℝ) * (1 / 4)) = 0 := by
        rw [show 2 * Real.pi * ((2 * i : ℕ) : ℝ) * (1 / 4) = i * Real.pi by push_cast; ring,
          Real.sin_nat_mul_pi]
      rw [this, mul_zero]

lemma factor_even (k i : ℕ) : factor (k, -1, -1) (2 * i) = 0 := by
  simp [factor, pow_mul]

lemma factor_odd (k i : ℕ) : factor (k, -1, -1) (2 * i + 1) =
    -2 * ((-1) ^ i / (2 * (i : ℝ) + 1) ^ k) := by
  have : ((2 * ((2 * i + 1 : ℕ) : ℤ) + 1 - (-1)) / 4).toNat = i + 1 := by omega
  simp only [factor, this]
  push_cast
  rw [pow_succ, pow_mul, pow_succ]; norm_num; ring

lemma psum_lim (k : ℕ) (hk : Odd k) (j : ℕ) (hj : 1 ≤ j) : ∃ L, QP (k * j) L ∧
    Tendsto (fun N => ∑ i : Fin N, factor (k, -1, -1) ((i : ℕ) + 1) ^ j) atTop (𝓝 L) := by
  have h1 : ∀ N, ∑ i : Fin N, factor (k, -1, -1) ((i : ℕ) + 1) ^ j =
      ∑ i ∈ range ((N + 1) / 2), (-2 * ((-1) ^ i / (2 * (i : ℝ) + 1) ^ k)) ^ j := by
    intro N
    rw [Fin.sum_univ_eq_sum_range (fun n => factor (k, -1, -1) (n + 1) ^ j)]
    have h0 := Finset.sum_range_succ' (fun n => factor (k, -1, -1) n ^ j) N
    have hz : factor (k, -1, -1) 0 ^ j = 0 := by
      rw [show (0 : ℕ) = 2 * 0 by rfl, factor_even, zero_pow (by omega)]
    rw [hz, add_zero] at h0
    rw [← h0, sum_odd _ (fun i => by rw [factor_even, zero_pow (by omega)])]
    simp only [factor_odd]
  have hT : Tendsto (fun N => (N + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun a ha => by omega⟩
  simp only [h1]
  rcases Nat.even_or_odd j with hj' | hj'
  · obtain ⟨s, rfl⟩ := hj'
    obtain ⟨L, hL, h⟩ := odd_even_sum (k * s) (Nat.mul_pos hk.pos (by omega))
    refine ⟨((4 ^ s : ℚ) : ℝ) * L, ?_, ?_⟩
    · have := hL.smul (4 ^ s)
      rwa [show 2 * (k * s) = k * (s + s) by ring] at this
    · refine ((h.const_mul _).comp hT).congr fun N => ?_
      simp only [Function.comp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← two_mul, mul_pow, div_pow, ← pow_mul, ← pow_mul, pow_mul (-2 : ℝ),
        show i * (2 * s) = 2 * (i * s) by ring, pow_mul (-1 : ℝ), show k * (2 * s) = 2 * (k * s) by ring]
      norm_num
  · obtain ⟨L, hL, h⟩ := odd_odd_sum (k * j) (hk.mul hj')
    refine ⟨(((-2) ^ j : ℚ) : ℝ) * L, hL.smul _, ?_⟩
    refine ((h.const_mul _).comp hT).congr fun N => ?_
    simp only [Function.comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm i j, pow_mul (-1 : ℝ), hj'.neg_one_pow]
    push_cast; ring

lemma zeta_shift (s : ℕ) (hs : 1 ≤ s) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ (2 * s)) ((-1 : ℝ) ^ (s + 1) * (2 : ℝ) ^ (2 * s - 1) *
      Real.pi ^ (2 * s) * bernoulli (2 * s) / (2 * s).factorial) := by
  have h := hasSum_zeta_nat (k := s) (by omega)
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [show s ≠ 0 by omega] using h

lemma part1 (k r : ℕ) (hk : Odd k) (hr : 1 ≤ r) : ∃ q : ℚ,
    IsMMV (List.replicate (2 * r) (k, -1, -1)) (q * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * r * k)) := by
  obtain ⟨L, ⟨q, hq⟩, h⟩ := esymm_lim (factor (k, -1, -1)) k (psum_lim k hk) (2 * r)
  have hs : 1 ≤ r * k := Nat.mul_pos hr hk.pos
  have hz := zeta_shift (r * k) hs
  have hpos : 0 < ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * (r * k)) :=
    hz.summable.tsum_pos (fun n => by positivity) 0 (by positivity)
  set c : ℚ := (-1) ^ (r * k + 1) * 2 ^ (2 * (r * k) - 1) * bernoulli (2 * (r * k)) /
    (2 * (r * k)).factorial with hc
  have hz' : ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * (r * k)) = c * Real.pi ^ (2 * (r * k)) := by
    rw [hz.tsum_eq, hc]; push_cast; ring
  have hc0 : (c : ℝ) ≠ 0 := by
    intro h0; rw [hz', h0, zero_mul] at hpos; exact lt_irrefl _ hpos
  refine ⟨q / c, ?_⟩
  have hv : ((q / c : ℚ) : ℝ) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ (2 * r * k) = L := by
    rw [mul_assoc 2 r k, hz', hq, show k * (2 * r) = 2 * (r * k) by ring]
    push_cast; field_simp
  rw [hv, IsMMV]
  refine h.congr fun N => ?_
  rw [nested_eq N _ (factor (k, -1, -1)) (fun j => by simp)]
  simp

lemma part2 (k r : ℕ) (hr : 2 ≤ r) : ¬ Listed (List.replicate (2 * r) (k, -1, -1)) := by
  have hm : ∀ e ∈ List.replicate (2 * r) ((k, -1, -1) : ℕ × ℤ × ℤ), e.2.1 = -1 ∧ e.2.2 = -1 := by
    intro e he; rw [List.eq_of_mem_replicate he]; simp
  have hl : (List.replicate (2 * r) ((k, -1, -1) : ℕ × ℤ × ℤ)).length = 2 * r := by simp
  rintro (⟨a, b, -, -, h⟩ | ⟨a, b, -, -, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨n, h⟩ | ⟨m, n, h⟩) <;> rw [h] at hm hl
  · simp at hl; omega
  · have := (hm (3, -1, 1) (by simp)).2; norm_num at this
  · have := (hm (1, 1, -1) (by simp)).1; norm_num at this
  · rcases n with _ | n
    · simp [blocks] at hl; omega
    · have := (hm (1, 1, 1) (by simp [blocks])).1; norm_num at this
  · have := (hm (1, 1, -1) (by simp)).1; norm_num at this
  · have := (hm (1, 1, 1) (by simp)).1; norm_num at this

lemma zeta_isMZV (w : ℕ) (hw : 2 ≤ w) : IsMZV (∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ w) := by
  refine ⟨[w], by simp; omega, ⟨w, by simp, hw⟩, ?_⟩
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ w) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < w by omega))
    simpa using this
  refine hs.hasSum.tendsto_sum_nat.congr fun N => ?_
  rw [nested_eq N _ (fun m => 1 / (m : ℝ) ^ w) (fun j => by simp)]
  simp [Finset.sum_range]

end XZ

open XZ OMA.S_arxiv_2609_09917_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_09917_c2.main := by
  refine ⟨part1, part2, fun H => ?_⟩
  obtain ⟨q, hq⟩ := part1 1 2 odd_one (by norm_num)
  refine part2 1 2 le_rfl (H _ ⟨?_, (1, -1, -1), by decide, by norm_num⟩ ⟨(1, -1, -1), by decide, rfl⟩ _ hq ?_)
  · intro e he; rw [List.eq_of_mem_replicate he]; simp
  · have := Submodule.smul_mem (Submodule.span ℚ {z : ℝ | IsMZV z}) q
      (Submodule.subset_span (zeta_isMZV (2 * 2 * 1) (by norm_num)))
    rwa [Rat.smul_def] at this
