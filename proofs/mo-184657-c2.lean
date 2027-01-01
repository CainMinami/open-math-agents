import OMAStatements.S_mo_184657_c2

open Filter Topology
namespace OMA.S_mo_184657_c2
variable {p : ℕ} [Fact p.Prime]

private theorem monoStage (p : ℕ) [Fact p.Prime] (k : ℤ) :
    Stage (1/2) (monomial p k) := by
  refine ⟨by norm_num, by norm_num, fun ρ _ _ => ⟨?_, ?_⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop k] with i hi
    simp [monomial, hi.ne']
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_lt_atBot k] with i hi
    simp [monomial, hi.ne]

private theorem monoInt (p : ℕ) [Fact p.Prime] (k : ℤ) :
    IsIntegralSeries (monomial p k) := by
  refine ⟨⟨_, monoStage p k⟩, fun i => ?_⟩
  by_cases h : i = k <;> simp [monomial, h]

private theorem monoProd (p : ℕ) [Fact p.Prime] (k l : ℤ) :
    Product (monomial p k) (monomial p l) (monomial p (k+l)) := by
  intro i
  have h := hasSum_single (f := fun j : ℤ => monomial p k j * monomial p l (i-j))
    k (by intro j hj; simp [monomial, hj])
  have e : i - k = l ↔ i = k + l := by omega
  simpa [monomial, e] using h

private theorem variableNil (p : ℕ) [Fact p.Prime] :
    NilpotentInTopology (monomial p 1) := by
  refine ⟨fun n => monomial p n, by simp, fun n => (monoInt p n).1, ?_, ?_⟩
  · intro n
    simpa [add_comm] using monoProd p 1 n
  · let _ : TopologicalSpace (ℤ → ℚ_[p]) := robbaTopology p
    have hz : Stage (1/2) (0 : ℤ → ℚ_[p]) := by
      refine ⟨by norm_num, by norm_num, fun ρ _ _ => ?_⟩
      simp
    apply tendsto_nhds.mpr
    intro U hU h0
    obtain ⟨S, hS, ε, he, H⟩ := hU (1/2) 0 hz h0
    have small : ∀ᶠ n : ℕ in atTop, ∀ ρ ∈ S, ρ ^ n < ε := by
      apply (eventually_all_finset S).mpr
      intro ρ hr
      obtain ⟨hl, hu⟩ := hS ρ hr
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ ρ) hu).eventually
        (gt_mem_nhds he)
    filter_upwards [small] with n hn
    apply H _ (monoStage p n)
    intro ρ hr i
    by_cases hi : i = (n : ℤ)
    · simpa [monomial, hi] using hn ρ hr
    · simpa [monomial, hi] using he

private theorem oneNotNil (p : ℕ) [Fact p.Prime] :
    ¬ NilpotentInTopology (monomial p 0) := by
  rintro ⟨u, hu, _, hp, ht⟩
  have eq : ∀ n, u n = monomial p 0 := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      funext i
      have h := hp n i
      rw [ih] at h
      exact h.unique (by simpa using monoProd p 0 0 i)
  let _ : TopologicalSpace (ℤ → ℚ_[p]) := robbaTopology p
  let U : Set (ℤ → ℚ_[p]) := {f | ‖f 0‖ < 1}
  have ho : IsOpen U := by
    intro b f hb hf
    change ‖f 0‖ < 1 at hf
    refine ⟨{b}, by simp [hb.2.1], 1 - ‖f 0‖, sub_pos.mpr hf, ?_⟩
    intro g _ h
    have hh := h b (by simp) 0
    rw [zpow_zero, mul_one] at hh
    change ‖g 0‖ < 1
    linarith [norm_sub_norm_le (g 0) (f 0)]
  obtain ⟨n, hn⟩ := Filter.Eventually.exists
    (show ∀ᶠ n in atTop, u n ∈ U from tendsto_nhds.mp ht U ho (by simp [U]))
  simp [U, eq, monomial] at hn

end OMA.S_mo_184657_c2
open OMA.S_mo_184657_c2

theorem OMA.solution : type_of% @OMA.S_mo_184657_c2.main := by
  intro p inst
  have h : Product (monomial p 1) (monomial p (-1)) (monomial p 0) := by
    simpa using monoProd p 1 (-1)
  exact ⟨monoInt p 1, monoInt p (-1), h, variableNil p, oneNotNil p,
    fun H => oneNotNil p (H _ _ _ (monoInt p 1) (monoInt p (-1)) (monoInt p 0)
      h (variableNil p))⟩
