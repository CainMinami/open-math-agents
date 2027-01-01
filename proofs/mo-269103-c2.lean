import OMAStatements.S_mo_269103_c2

open Filter Topology OMA.S_mo_269103_c2
namespace Perturbation
noncomputable section
variable {n : ℕ} (A : Fin n → Fin n → ℝ)

def Q (x : Fin n → ℝ) : ℝ := ∑ j, x j * (∑ i, A i j * x i)

def R (u : ℝ → Fin n → ℝ) (c t : ℝ) : ℝ :=
  c - t*c*(2+t^2*c) + (1+t^2*c) *
    ∑ j, u t j * (∑ i, A i j * u t i) / (1+t*(∑ i, A i j * u t i))

lemma limR (u : ℝ → Fin n → ℝ) (c : ℝ) (hu : ∀ i, Continuous (fun t => u t i)) :
    Tendsto (R A u c) (𝓝[>] 0) (𝓝 (c + Q A (u 0))) := by
  have h : ContinuousAt (R A u c) 0 := by
    unfold R
    fun_prop (disch := simp)
  simpa [R, Q] using h.continuousWithinAt (s := Set.Ioi 0) |>.tendsto

lemma expansion (ha : ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1)
    (u : ℝ → Fin n → ℝ) (c t : ℝ) (ht : 0 < t) (hu : ∀ i, 0 ≤ u t i)
    (hs : ∑ i, u t i = 1+t^2*c) :
    objective A (t • u t) = t-t^2+t^3*R A u c t := by
  have he (j : Fin n) :
      t * u t j / (1 + ∑ i, A i j * (t * u t i)) =
      t * u t j - t^2 * (u t j * (∑ i, A i j * u t i) / (1+t*(∑ i, A i j * u t i))) := by
    have h : 0 ≤ ∑ i, A i j * u t i :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha i j).1 (hu i)
    have hd : 0 < 1+t*(∑ i, A i j * u t i) := by positivity
    rw [show (∑ i, A i j * (t * u t i)) = t*(∑ i, A i j * u t i) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring]
    field_simp
    ring
  simp only [objective, factor, Pi.smul_apply, smul_eq_mul, he, Finset.sum_sub_distrib,
    ← Finset.mul_sum, hs, R]
  ring

def ray (x : Fin n → ℝ) (c t : ℝ) : Fin n → ℝ := (1+t^2*c) • x

lemma feasible (x : Fin n → ℝ) (c : ℝ) (hx : ∀ i, 0 ≤ x i) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (∀ i, 0 ≤ ray x c t i) ∧ 0 < factor A (t • ray x c t) := by
  have h : ContinuousAt (fun t : ℝ => factor A (t • ray x c t)) 0 := by
    simp only [factor, ray, Pi.smul_apply, smul_eq_mul]
    fun_prop (disch := simp)
  have g : ContinuousAt (fun t : ℝ => 1+t^2*c) 0 := by fun_prop
  apply Eventually.filter_mono nhdsWithin_le_nhds
  filter_upwards [
    h.tendsto.eventually (Ioi_mem_nhds (by simp [factor] : 0 < factor A ((0:ℝ) • ray x c 0))),
    g.tendsto.eventually (Ioi_mem_nhds (by simp : (0:ℝ) < 1+(0:ℝ)^2*c))] with t hf hg
  exact ⟨fun i => mul_nonneg (le_of_lt hg) (hx i), hf⟩

end
end Perturbation

open Perturbation
theorem OMA.solution : type_of% @OMA.S_mo_269103_c2.main := by
  intro n A ha hq x y hx hy sx sy
  let c := -Q A x
  let d := -Q A y
  let m := (c+d)/2
  let u := ray x c
  let v := ray y d
  let w := fun t => (1/2 : ℝ) • u t + (1/2 : ℝ) • v t
  have su (t : ℝ) : ∑ i, u t i = 1+t^2*c := by
    simp [u, ray, ← Finset.mul_sum, sx]
  have sv (t : ℝ) : ∑ i, v t i = 1+t^2*d := by
    simp [v, ray, ← Finset.mul_sum, sy]
  have sw (t : ℝ) : ∑ i, w t i = 1+t^2*m := by
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, su, sv, m]
    ring
  have hu : Tendsto (R A u c) (𝓝[>] 0) (𝓝 0) := by
    have h := limR A u c (by intro i; simp only [u, ray, Pi.smul_apply, smul_eq_mul]; fun_prop)
    simpa [u, ray, c] using h
  have hv : Tendsto (R A v d) (𝓝[>] 0) (𝓝 0) := by
    have h := limR A v d (by intro i; simp only [v, ray, Pi.smul_apply, smul_eq_mul]; fun_prop)
    simpa [v, ray, d] using h
  have hw := limR A w m (by
    intro i
    simp only [w, u, v, ray, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    fun_prop)
  have bound : min (0:ℝ) 0 ≤ m + Q A (w 0) := by
    apply le_of_tendsto_of_tendsto (hu.min hv) hw
    filter_upwards [self_mem_nhdsWithin, feasible A x c hx, feasible A y d hy] with t ht h₁ h₂
    change 0 < t at ht
    let r := min (objective A (t • u t)) (objective A (t • v t))
    have hm := hq r (x := t • u t) (y := t • v t)
      ⟨⟨fun i => mul_nonneg ht.le (h₁.1 i), h₁.2⟩, min_le_left _ _⟩
      ⟨⟨fun i => mul_nonneg ht.le (h₂.1 i), h₂.2⟩, min_le_right _ _⟩
      (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    have hmid : r ≤ objective A (t • w t) := by
      unfold w
      rw [smul_add, smul_comm t (1/2:ℝ), smul_comm t (1/2:ℝ) (v t)]
      exact hm.2
    have hwpos (i : Fin n) : 0 ≤ w t i :=
      add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (h₁.1 i))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (h₂.1 i))
    unfold r at hmid
    rw [expansion A ha u c t ht h₁.1 (su t), expansion A ha v d t ht h₂.1 (sv t),
      expansion A ha w m t ht hwpos (sw t)] at hmid
    change min (R A u c t) (R A v d t) ≤ R A w m t
    rcases min_le_iff.mp hmid with h | h
    · exact min_le_of_left_le (le_of_mul_le_mul_left (le_of_add_le_add_left h) (by positivity))
    · exact min_le_of_right_le (le_of_mul_le_mul_left (le_of_add_le_add_left h) (by positivity))
  rw [min_self] at bound
  have ident : Q A (x-y) = -4 * (m + Q A (w 0)) := by
    have w0 (i : Fin n) : w 0 i = (1/2:ℝ) * x i + (1/2:ℝ) * y i := by
      simp [w, u, v, ray]
    simp only [m, c, d, Q, Pi.sub_apply, w0, ← Finset.sum_neg_distrib,
      ← Finset.sum_add_distrib, Finset.sum_div]
    conv_rhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [mul_sub, mul_add, mul_left_comm (A _ _) (1/2:ℝ), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  change Q A (x-y) ≤ 0
  rw [ident]
  linarith
