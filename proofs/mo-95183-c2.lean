import OMAStatements.S_mo_95183_c2
import Mathlib

open Polynomial OMA.S_mo_95183_c2

namespace Mo95183c2

variable {n : ℕ}

/-- Coordinate form of the equation. -/
lemma isSolution_iff (a : Fin n → ℂ) (p : Fin (n + 1) → ℂ[X]) :
    IsSolution a p ↔ ∀ z : ℂ, (∀ i, z ≠ a i) → ∀ k, (derivative (p k)).eval z =
      ∑ i : Fin n, (z - a i)⁻¹ * ((p k).eval z + (p (Equiv.swap 0 i.succ k)).eval z) := by
  unfold IsSolution
  refine forall_congr' fun z => forall_congr' fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun k => ?_
  simp [act, Finset.sum_apply, mul_add]

lemma primitive_exists (f : ℂ[X]) : ∃ g : ℂ[X], derivative g = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨g, rfl⟩ := hp
    obtain ⟨h, rfl⟩ := hq
    exact ⟨g + h, by simp⟩
  | monomial k c =>
    refine ⟨monomial (k + 1) (c / (k + 1)), ?_⟩
    have : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k
    rw [derivative_monomial]
    simp [this]

lemma eval_P (a : Fin n → ℂ) (z : ℂ) : (P a).eval z = ∏ i, (z - a i) := by
  simp [P, eval_prod]

lemma P_ne (a : Fin n → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) : (P a).eval z ≠ 0 := by
  rw [eval_P]
  exact Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (hz i)

lemma P_eq (a : Fin n → ℂ) (i : Fin n) : P a = (X - C (a i)) * Pd a i :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

lemma der_P (a : Fin n → ℂ) : derivative (P a) = ∑ i, Pd a i := by
  rw [P, derivative_prod_finset]
  simp [Pd]

lemma eval_Pd (a : Fin n → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) (i : Fin n) :
    (Pd a i).eval z = (P a).eval z * (z - a i)⁻¹ := by
  have h : z - a i ≠ 0 := sub_ne_zero.2 (hz i)
  rw [P_eq a i]
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  field_simp

lemma eval_dP (a : Fin n → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) :
    (derivative (P a)).eval z = (P a).eval z * ∑ i, (z - a i)⁻¹ := by
  rw [der_P, eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => eval_Pd a hz i

lemma eval_dPd (a : Fin n → ℂ) {z : ℂ} (hz : ∀ i, z ≠ a i) (i : Fin n) :
    (derivative (Pd a i)).eval z =
      (P a).eval z * ((z - a i)⁻¹ * ∑ j, (z - a j)⁻¹ - (z - a i)⁻¹ ^ 2) := by
  have h : z - a i ≠ 0 := sub_ne_zero.2 (hz i)
  have h1 := congrArg (fun q => (derivative q).eval z) (P_eq a i)
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    eval_add, eval_mul, eval_sub, eval_X, eval_C] at h1
  rw [eval_dP a hz, eval_Pd a hz] at h1
  have h2 : (derivative (Pd a i)).eval z = (z - a i)⁻¹ * ((z - a i) * (derivative (Pd a i)).eval z) := by
    field_simp
  rw [h2, show (z - a i) * (derivative (Pd a i)).eval z =
    (P a).eval z * ∑ j, (z - a j)⁻¹ - (P a).eval z * (z - a i)⁻¹ by rw [h1]; ring]
  ring

lemma sol_isSolution (a : Fin n → ℂ) (c₀ : ℂ) (c : Fin n → ℂ) (G : ℂ[X])
    (hG : IsPotential a c₀ c G) : IsSolution a (sol a c G) := by
  rw [isSolution_iff]
  intro z hz k
  unfold IsPotential at hG
  have e1 : (derivative G).eval z = (P a).eval z * (c₀ - ∑ i, c i * (z - a i)⁻¹) := by
    rw [hG]
    simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, eval_Pd a hz]
    rw [mul_sub, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : (derivative (derivative G)).eval z = (P a).eval z *
      (c₀ * ∑ i, (z - a i)⁻¹ - (∑ i, c i * (z - a i)⁻¹) * ∑ i, (z - a i)⁻¹
        + ∑ i, c i * (z - a i)⁻¹ ^ 2) := by
    rw [hG]
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sum,
      eval_sub, eval_mul, eval_C, eval_finsetSum, eval_dPd a hz, eval_dP a hz]
    have : ∑ i, c i * ((P a).eval z * ((z - a i)⁻¹ * ∑ j, (z - a j)⁻¹ - (z - a i)⁻¹ ^ 2))
        = (P a).eval z * ((∑ i, c i * (z - a i)⁻¹) * ∑ j, (z - a j)⁻¹)
          - (P a).eval z * ∑ i, c i * (z - a i)⁻¹ ^ 2 := by
      rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    ring
  have e3 : (derivative (derivative (P a))).eval z = (P a).eval z *
      ((∑ i, (z - a i)⁻¹) * (∑ i, (z - a i)⁻¹) - ∑ i, (z - a i)⁻¹ ^ 2) := by
    rw [der_P, derivative_sum, eval_finsetSum]
    simp only [eval_dPd a hz]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_mul]
  have s0 : (sol a c G) 0 = P a * derivative G - derivative (P a) * G := rfl
  have ss : ∀ i : Fin n, (sol a c G) i.succ = Pd a i * (G + C (c i) * P a) := fun i => rfl
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [Equiv.swap_apply_left, s0, ss]
    have hr : ∀ i : Fin n, (z - a i)⁻¹ *
        ((P a * derivative G - derivative (P a) * G).eval z
          + (Pd a i * (G + C (c i) * P a)).eval z)
        = (P a * derivative G - derivative (P a) * G).eval z * (z - a i)⁻¹
          + (P a).eval z * G.eval z * (z - a i)⁻¹ ^ 2
          + (P a).eval z * (P a).eval z * (c i * (z - a i)⁻¹ ^ 2) := by
      intro i
      rw [eval_mul (p := Pd a i), eval_Pd a hz]
      simp only [eval_add, eval_mul, eval_C]
      ring
    simp only [hr, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [derivative_sub, derivative_mul, eval_sub, eval_add, eval_mul, e1, e2, e3,
      eval_dP a hz]
    ring
  · have hr : ∀ j : Fin n, (z - a j)⁻¹ * (((sol a c G) i.succ).eval z
          + ((sol a c G) (Equiv.swap 0 j.succ i.succ)).eval z)
        = 2 * ((sol a c G) i.succ).eval z * (z - a j)⁻¹
          + if j = i then (z - a i)⁻¹ *
              (((sol a c G) 0).eval z - ((sol a c G) i.succ).eval z) else 0 := by
      intro j
      by_cases h : j = i
      · subst h
        rw [Equiv.swap_apply_right, if_pos rfl]
        ring
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i)
          (fun h' => h (Fin.succ_injective _ h').symm), if_neg h]
        ring
    rw [Finset.sum_congr rfl fun j _ => hr j, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i), s0, ss]
    simp only [derivative_mul, derivative_add, derivative_C, zero_mul, zero_add, eval_sub,
      eval_add, eval_mul, eval_C, e1, eval_dP a hz, eval_Pd a hz, eval_dPd a hz]
    ring

lemma infinite_good (a : Fin n → ℂ) : {z : ℂ | ∀ i, z ≠ a i}.Infinite := by
  have : {z : ℂ | ∀ i, z ≠ a i} = (Set.range a)ᶜ := by
    ext z
    simp [eq_comm]
  rw [this]
  exact (Set.finite_range a).infinite_compl

lemma poly_eq (a : Fin n → ℂ) (p : Fin (n + 1) → ℂ[X]) (hp : IsSolution a p) (k) :
    P a * derivative (p k) = ∑ i, Pd a i * (p k + p (Equiv.swap 0 i.succ k)) := by
  rw [isSolution_iff] at hp
  refine eq_of_infinite_eval_eq _ _ ((infinite_good a).mono fun z hz => ?_)
  change eval z _ = eval z _
  rw [eval_mul, hp z hz k, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_mul, eval_Pd a hz, eval_add]
  ring

lemma zero_of_init (a : Fin n → ℂ) (p : Fin (n + 1) → ℂ[X]) (hp : IsSolution a p) {z₀ : ℂ}
    (hz : ∀ i, z₀ ≠ a i) (h0 : ∀ k, (p k).eval z₀ = 0) : ∀ k, p k = 0 := by
  have hcop : IsCoprime (X - C z₀) (P a) := by
    refine IsCoprime.prod_right fun i _ => ?_
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 (hz i)).isUnit
  have hall : ∀ m : ℕ, ∀ k, (X - C z₀) ^ m ∣ p k := by
    intro m
    induction m with
    | zero => intro k; simp
    | succ m ih =>
      intro k
      by_cases hk : p k = 0
      · simp [hk]
      have h1 : (X - C z₀) ^ m ∣ P a * derivative (p k) := by
        rw [poly_eq a p hp k]
        exact Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (dvd_add (ih _) (ih _)) _
      have h2 : (X - C z₀) ^ m ∣ derivative (p k) := (hcop.pow_left).dvd_of_dvd_mul_left h1
      have h3 : derivative (p k) ≠ 0 := by
        intro h
        have h4 := eq_C_of_derivative_eq_zero h
        have h5 := h0 k
        rw [h4, eval_C] at h5
        rw [h5, C_0] at h4
        exact hk h4
      have h6 := (le_rootMultiplicity_iff h3).2 h2
      rw [derivative_rootMultiplicity_of_root (h0 k)] at h6
      have h7 : 0 < rootMultiplicity z₀ (p k) := (rootMultiplicity_pos hk).2 (h0 k)
      exact (le_rootMultiplicity_iff hk).1 (by omega)
  intro k
  by_contra hk
  have := (le_rootMultiplicity_iff hk).2 (hall (rootMultiplicity z₀ (p k) + 1) k)
  omega

lemma uniq (a : Fin n → ℂ) (p q : Fin (n + 1) → ℂ[X]) (hp : IsSolution a p) (hq : IsSolution a q)
    {z₀ : ℂ} (hz : ∀ i, z₀ ≠ a i) (h0 : ∀ k, (p k).eval z₀ = (q k).eval z₀) : p = q := by
  have hd : IsSolution a (fun k => p k - q k) := by
    rw [isSolution_iff] at hp hq ⊢
    intro z h k
    simp only [derivative_sub, eval_sub]
    rw [hp z h k, hq z h k, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  funext k
  exact sub_eq_zero.1 (zero_of_init a _ hd hz (fun k => by simp [h0 k]) k)

lemma exists_init (a : Fin n → ℂ) (v : Fin (n + 1) → ℂ) {z₀ : ℂ} (hz : ∀ i, z₀ ≠ a i) :
    ∃ c₀ c G, IsPotential a c₀ c G ∧ ∀ k, ((sol a c G) k).eval z₀ = v k := by
  have hP := P_ne a hz
  let c : Fin n → ℂ := fun i => v i.succ * (z₀ - a i) / ((P a).eval z₀) ^ 2
  let c₀ : ℂ := v 0 / ((P a).eval z₀) ^ 2 + ∑ i, c i * (z₀ - a i)⁻¹
  obtain ⟨g, hg⟩ := primitive_exists (C c₀ * P a - ∑ i, C (c i) * Pd a i)
  have hG : IsPotential a c₀ c (g - C (g.eval z₀)) := by
    unfold IsPotential
    rw [derivative_sub, derivative_C, sub_zero, hg]
  refine ⟨c₀, c, g - C (g.eval z₀), hG, fun k => ?_⟩
  refine Fin.cases ?_ (fun i => ?_) k
  · change eval z₀ (P a * derivative (g - C (g.eval z₀))
      - derivative (P a) * (g - C (g.eval z₀))) = _
    unfold IsPotential at hG
    rw [hG]
    simp only [eval_sub, eval_mul, eval_C, eval_finsetSum, eval_Pd a hz, sub_self, mul_zero,
      sub_zero]
    have : ∑ i, c i * ((P a).eval z₀ * (z₀ - a i)⁻¹)
        = (P a).eval z₀ * ∑ i, c i * (z₀ - a i)⁻¹ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    simp only [c₀]
    field_simp
    ring
  · change eval z₀ (Pd a i * (g - C (g.eval z₀) + C (c i) * P a)) = _
    have h : z₀ - a i ≠ 0 := sub_ne_zero.2 (hz i)
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_Pd a hz, sub_self, zero_add, c]
    field_simp

end Mo95183c2

open Mo95183c2 in
theorem OMA.solution : type_of% @OMA.S_mo_95183_c2.main := by
  intro n a
  refine ⟨sol_isSolution a, ?_, ?_⟩
  · intro p hp
    obtain ⟨z₀, hz⟩ := (infinite_good a).nonempty
    obtain ⟨c₀, c, G, hG, hv⟩ := exists_init a (fun k => (p k).eval z₀) hz
    exact ⟨c₀, c, G, hG, uniq a _ _ hp (sol_isSolution a c₀ c G hG) hz fun k => (hv k).symm⟩
  · intro z₀ v hz
    obtain ⟨c₀, c, G, hG, hv⟩ := exists_init a v hz
    refine ⟨sol a c G, ⟨sol_isSolution a c₀ c G hG, hv⟩, ?_⟩
    rintro q ⟨hq, hq0⟩
    exact uniq a _ _ hq (sol_isSolution a c₀ c G hG) hz fun k => by rw [hq0, hv]
