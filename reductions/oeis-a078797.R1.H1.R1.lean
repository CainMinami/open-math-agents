import OMAReductions.R_oeis_a078797_R1

/-!
# Truncated displacement and the fourth moment

Normalize each squared distance separately, preserving the multiplicity
of every endpoint. Convergence of bounded truncations then suffices if
the mean of the squared normalized quantities is eventually bounded.
The last two steps are the model-dependent estimates.
-/

namespace OMA.R_oeis_a078797_R1_H1_R1
open Filter OMA.S_oeis_a078797

/-- Normalize before averaging. -/
def H1 : Prop := ∀ n : ℕ,
  let W := fun n : ℕ => (endpoints n).map fun p =>
    ((p.1.natAbs^2 + p.2.natAbs^2 : ℕ) : ℝ) / (n : ℝ)^(3/2 : ℝ)
  (W n).sum / (W n).length =
    (total n : ℝ) / ((endpoints n).length * (n : ℝ)^(3/2 : ℝ))

/-- Loss at a positive cutoff for a finite sample with multiplicity. -/
def H2 : Prop := ∀ (L : List ℝ) (m : ℝ), 0 < m →
  |L.sum / L.length - (L.map (fun x => min x m)).sum / L.length| ≤
    ((L.map (fun x => x^2)).sum / L.length) / m

/-- Uniform bound on the normalized fourth moment. -/
def H3 : Prop :=
  let W := fun n : ℕ => (endpoints n).map fun p =>
    ((p.1.natAbs^2 + p.2.natAbs^2 : ℕ) : ℝ) / (n : ℝ)^(3/2 : ℝ)
  ∃ B : ℝ, ∀ᶠ n in atTop, ((W n).map (fun x => x^2)).sum / ((W n).length : ℝ) ≤ B

/-- Bounded cutoff observables with a positive limiting mean at most one. -/
def H4 : Prop :=
  let W := fun n : ℕ => (endpoints n).map fun p =>
    ((p.1.natAbs^2 + p.2.natAbs^2 : ℕ) : ℝ) / (n : ℝ)^(3/2 : ℝ)
  ∃ (A : ℝ) (F : ℕ → ℝ), 0 < A ∧ A ≤ 1 ∧ Tendsto F atTop (nhds A) ∧
    ∀ m : ℕ, Tendsto (fun n => ((W n).map (fun x => min x (m : ℝ))).sum /
      ((W n).length : ℝ)) atTop (nhds (F m))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a078797_R1.H1 := by
  intro h₁ h₂ h₃ h₄
  obtain ⟨B,hB⟩ := h₃
  obtain ⟨A,F,hA,hu,hF,hf⟩ := h₄
  let W := fun n : ℕ => (endpoints n).map fun p =>
    ((p.1.natAbs^2 + p.2.natAbs^2 : ℕ) : ℝ) / (n : ℝ)^(3/2 : ℝ)
  refine ⟨A,hu,hA,?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  have hp : 0 < ε/3 := by linarith
  obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp hF _ hp)
  obtain ⟨u,hu'⟩ := exists_nat_gt (B/(ε/3))
  let m := u+k+1
  have hm : (0 : ℝ) < m := by positivity
  have hs : B/(m:ℝ) < ε/3 := by
    rw [div_lt_iff₀ hm,mul_comm,← div_lt_iff₀ hp]
    exact hu'.trans_le (by exact_mod_cast (show u ≤ m by unfold m; omega))
  have hlim := hk m (by unfold m; omega)
  filter_upwards [hB, Metric.tendsto_nhds.mp (hf m) _ hp] with n hn ht
  have htr := (h₂ (W n) m hm).trans_lt ((div_le_div_of_nonneg_right hn hm.le).trans_lt hs)
  have h0 : (W n).sum / (W n).length =
      (total n : ℝ) / ((endpoints n).length * (n : ℝ)^(3/2 : ℝ)) := h₁ n
  change dist ((total n : ℝ) / ((endpoints n).length * (n : ℝ)^(3/2 : ℝ))) A < ε
  rw [← h0]
  let T := ((W n).map (fun x => min x (m : ℝ))).sum / ((W n).length : ℝ)
  change dist T (F m) < ε/3 at ht
  rw [← Real.dist_eq] at htr
  change dist ((W n).sum / (W n).length) T < ε/3 at htr
  have ha := dist_triangle ((W n).sum / (W n).length) T (F m)
  have hb := dist_triangle ((W n).sum / (W n).length) (F m) A
  linarith

end OMA.R_oeis_a078797_R1_H1_R1
