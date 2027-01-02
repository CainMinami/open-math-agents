import OMAStatements.S_mo_134081_c2
import Mathlib

namespace Twin134081

open OMA.S_mo_134081_c2

lemma even_not_prime (p : ℕ) (hp3 : 3 ≤ p) (hp : p.Prime) : ¬ (p + 1).Prime := by
  intro h
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have heven : Even (p + 1) := hodd.add_one
  have := h.even_iff.mp heven
  omega

lemma r0_twin (p : ℕ) (hp3 : 3 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) : r₀ (p + 1) = 1 := by
  unfold r₀
  have h1 : (1 : ℕ) ∈ {r : ℕ | r ≤ p + 1 - 2 ∧ (p + 1 - r).Prime ∧ (p + 1 + r).Prime} := by
    refine ⟨by omega, ?_, ?_⟩
    · simpa using hp
    · simpa [add_assoc] using hq
  apply le_antisymm (Nat.sInf_le h1)
  refine Nat.one_le_iff_ne_zero.mpr fun hz => ?_
  have hmem := Nat.sInf_mem ⟨1, h1⟩
  rw [hz] at hmem
  exact even_not_prime p hp3 hp (by simpa using hmem.2.1)

lemma k0_twin (p : ℕ) (hp3 : 3 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) : k₀ (p + 1) = 1 := by
  unfold k₀
  rw [r0_twin p hp3 hp hq]
  have e1 : p + 1 + 1 = p + 2 := by ring
  have e2 : p + 1 - 1 = p := by omega
  rw [e1, e2]
  have hs : ∀ m, Nat.primeCounting (m + 1) = Nat.primeCounting m + if (m + 1).Prime then 1 else 0 := by
    intro m
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
  rw [show p + 2 = (p + 1) + 1 by ring, hs (p + 1), hs p, if_pos hq, if_neg (even_not_prime p hp3 hp)]
  omega

lemma rho_twin (p : ℕ) (hp3 : 3 ≤ p) (hp : p.Prime) (hq : (p + 2).Prime) : ρ (p + 1) = 2 := by
  unfold ρ
  rw [k0_twin p hp3 hp hq, r0_twin p hp3 hp hq]
  norm_num

end Twin134081

open OMA.S_mo_134081_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_134081_c2.main := by
  refine ⟨fun p hp3 hp hq => ⟨Twin134081.r0_twin p hp3 hp hq, Twin134081.k0_twin p hp3 hp hq,
    Twin134081.rho_twin p hp3 hp hq⟩, ?_⟩
  intro htwin ε hε
  rw [Filter.frequently_atTop]
  intro a
  set c : ℝ := Real.log 2 / ε with hc
  obtain ⟨p, ⟨hp, hq⟩, hpN⟩ := htwin.exists_gt (⌈Real.exp (Real.exp c)⌉₊ + a + 3)
  have hp3 : 3 ≤ p := by omega
  refine ⟨p + 1, by omega, Twin134081.even_not_prime p hp3 hp, ?_⟩
  have hbig : Real.exp (Real.exp c) < ((p + 1 : ℕ) : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp (Real.exp c))
    have h2 : ((⌈Real.exp (Real.exp c)⌉₊ : ℕ) : ℝ) < ((p + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : ⌈Real.exp (Real.exp c)⌉₊ < p + 1)
    linarith
  have hpos : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
  have hlog1 : Real.exp c < Real.log ((p + 1 : ℕ) : ℝ) := by
    rw [Real.lt_log_iff_exp_lt hpos]; exact hbig
  have hlogpos : 0 < Real.log ((p + 1 : ℕ) : ℝ) := lt_trans (Real.exp_pos c) hlog1
  have hlog2 : c < Real.log (Real.log ((p + 1 : ℕ) : ℝ)) := by
    rw [Real.lt_log_iff_exp_lt hlogpos]; exact hlog1
  have hcpos : 0 < c := div_pos (Real.log_pos (by norm_num)) hε
  have hL : 0 < Real.log (Real.log ((p + 1 : ℕ) : ℝ)) := lt_trans hcpos hlog2
  have hσ : σ (p + 1) = Real.log 2 / Real.log (Real.log ((p + 1 : ℕ) : ℝ)) := by
    unfold σ; rw [Twin134081.rho_twin p hp3 hp hq]
  rw [hσ]
  refine ⟨div_pos (Real.log_pos (by norm_num)) hL, ?_⟩
  rw [div_lt_iff₀ hL]
  have : Real.log 2 = c * ε := by rw [hc]; field_simp
  rw [this, mul_comm]
  exact mul_lt_mul_of_pos_left hlog2 hε
