import OMAStatements.S_mo_308367

namespace OMA.R_mo_308367_R1

open OMA.S_mo_308367 Set Filter
open scoped Matrix.Norms.L2Operator

/-- Bounded principal graph realization. The root has eccentricity three and
the sum of each row of the adjacency matrix is bounded by the squared
operator norm. Pad the at most 1 + N + N² + N³ vertices by isolated vertices. -/
def H1 : Prop :=
  ∀ (N : ℕ) (x : ℝ), x ∈ indices 3 → x ≤ N →
    ∃ A : Fin ((N + 1)^3) → Fin ((N + 1)^3) → Fin (N + 1),
      x = ‖(Matrix.of fun i j => ((A i j).val : ℝ))‖ ^ 2

/-- The counting estimate needs to be checked only at actual indices. -/
def H2 : Prop :=
  ∃ R : ℝ, ∀ a ∈ indices 3, R ≤ a →
    ((indices 3 ∩ Icc (a - 1) a).ncard : ℝ) ≤ a

/-- Realize the index of the end-rooted A₄ and its square, each multiplied
by any positive integer. The proposed constructions tensor one or two
copies with a cyclic group subfactor. -/
def H3 : Prop :=
  ∀ m : ℤ, 0 < m →
    (m : ℝ) * ((3 + Real.sqrt 5) / 2) ∈ indices 3 ∧
    (m : ℝ) * ((3 + Real.sqrt 5) / 2) ^ 2 ∈ indices 3

lemma boundedFinite (h : H1) (x : ℝ) : (Iic x ∩ indices 3).Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt x
  let f := fun A : Fin ((N + 1)^3) → Fin ((N + 1)^3) → Fin (N + 1) =>
    ‖(Matrix.of fun i j => ((A i j).val : ℝ))‖ ^ 2
  apply (Set.finite_range f).subset
  rintro a ⟨ha, hi⟩
  obtain ⟨A, hA⟩ := h N a hi ((mem_Iic.mp ha).trans hN.le)
  exact ⟨A, hA.symm⟩

lemma windowFinite (h : H1) (x : ℝ) : (indices 3 ∩ Icc (x - 1) x).Finite :=
  (boundedFinite h x).subset fun _ hy => ⟨hy.2.2, hy.1⟩

lemma countAtMax (h : H1) (hc : H2) : Q2 3 := by
  obtain ⟨R, hR⟩ := hc
  filter_upwards [eventually_ge_atTop (max 0 (R + 1))] with x hx
  refine ⟨windowFinite h x, ?_⟩
  rcases (indices 3 ∩ Icc (x - 1) x).eq_empty_or_nonempty with hem | hn
  · rw [hem, ncard_empty, Nat.cast_zero]
    exact (le_max_left _ _).trans hx
  obtain ⟨a, ha, hmax⟩ := Set.exists_max_image _ id (windowFinite h x) hn
  have ha₁ : x - 1 ≤ a := ha.2.1
  have ha₂ : a ≤ x := ha.2.2
  have hs : indices 3 ∩ Icc (x - 1) x ⊆ indices 3 ∩ Icc (a - 1) a := by
    intro b hb
    exact ⟨hb.1, (sub_le_sub ha₂ (le_refl (1 : ℝ))).trans hb.2.1, hmax b hb⟩
  have hr : R + 1 ≤ x := (le_max_right _ _).trans hx
  have hh := Set.ncard_le_ncard hs (windowFinite h a)
  exact le_trans (Nat.cast_le.mpr hh) ((hR a ha.1 (by linarith)).trans ha₂)

lemma tinyGap (t : ℝ) (ht : 1 ≤ t) (hirr : Irrational t)
    (h : ∀ m : ℤ, 0 < m → (m : ℝ) * t ∈ indices 3 ∧ (m : ℝ) * t ^ 2 ∈ indices 3)
    (ε : ℝ) (hε : 0 < ε) : ∃ d ∈ gaps 3, d < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (t / ε)
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < (n : ℝ) := lt_trans (div_pos ht0 hε) hn
  obtain ⟨j, k, hk, _, happrox⟩ :=
    Real.exists_int_int_abs_mul_sub_le t (n := n) (by exact_mod_cast hn0)
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
  have hj : 0 < j := by
    have hu := (abs_le.mp happrox).2
    have hu' : 1 / ((n : ℝ) + 1) < 1 := by
      rw [div_lt_iff₀ (by linarith : 0 < (n : ℝ) + 1)]
      linarith
    have hjr : (0 : ℝ) < j := by nlinarith
    exact_mod_cast hjr
  have hne : (k : ℝ) * t ^ 2 ≠ (j : ℝ) * t := by
    intro eq
    apply hirr.ne_rational j k
    rw [eq_div_iff (by positivity : (k : ℝ) ≠ 0)]
    apply mul_right_cancel₀ ht0.ne'
    convert eq using 1
    ring
  refine ⟨_, ⟨_, (h k hk).2, _, (h j hj).1, hne, rfl⟩, ?_⟩
  rw [show (k : ℝ) * t ^ 2 - (j : ℝ) * t = (k * t - j) * t by ring, abs_mul, abs_of_pos ht0]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right happrox ht0.le)
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  have := (div_lt_iff₀ hε).mp hn
  nlinarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_308367.main := by
  intro hgraph hcount htensor
  refine ⟨?_, countAtMax hgraph hcount, ?_⟩
  · intro x hx
    exact Set.Infinite.of_accPt (hx.nhds_inter (Iic_mem_nhds (lt_add_one x)))
      (boundedFinite hgraph (x + 1))
  · intro hp
    have hirr : Irrational ((3 + Real.sqrt 5) / 2) := by
      have h := (Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)).natCast_add 3
      simpa using h.div_natCast (by decide : (2 : ℕ) ≠ 0)
    obtain ⟨d, hd, he⟩ := tinyGap _ (by linarith [Real.sqrt_nonneg 5]) hirr htensor (epsilon 3) hp
    have hb : BddBelow (gaps 3) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨a, _, b, _, _, rfl⟩
      exact abs_nonneg _
    exact (not_lt_of_ge (csInf_le hb hd)) he

end OMA.R_mo_308367_R1
