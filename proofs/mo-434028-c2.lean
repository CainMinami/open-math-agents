import OMAStatements.S_mo_434028_c2
import Mathlib

open OMA.S_mo_434028_c2

namespace W434028

lemma spec (z : GaussianInt) : z = b * step z + (digit z : GaussianInt) := by
  apply Zsqrtd.ext <;> simp [b, step, digit] <;> omega

lemma mem_units (z : GaussianInt) :
    z ∈ units ↔ (z.re = 1 ∧ z.im = 0) ∨ (z.re = -1 ∧ z.im = 0) ∨ (z.re = 0 ∧ z.im = 1) ∨
      (z.re = 0 ∧ z.im = -1) := by
  simp only [units, Set.mem_insert_iff, Set.mem_singleton_iff, Zsqrtd.ext_iff]
  simp

lemma step_b (z : GaussianInt) : step (b * z) = z := by
  apply Zsqrtd.ext <;> simp [b, step, digit] <;> omega

lemma b_not (z : GaussianInt) : b * z ∉ units := by
  rw [mem_units]; simp [b]; omega

lemma b_ne (z : GaussianInt) (h : z ≠ 0) : b * z ≠ 0 := by
  intro h'
  apply h
  have := step_b z
  rw [h'] at this
  rw [← this]; decide

lemma zero_not (u : GaussianInt) : ¬ Reaches 0 u := by
  intro h; cases h with
  | stop _ hu => rw [mem_units] at hu; simp at hu
  | next _ _ _ hz _ => exact hz rfl

lemma unit_of (z u : GaussianInt) (h : Reaches z u) : u ∈ units := by
  induction h with
  | stop u hu => exact hu
  | next z u _ _ _ ih => exact ih

lemma uniq (z u v : GaussianInt) (h : Reaches z u) (h' : Reaches z v) : u = v := by
  induction h generalizing v with
  | stop u hu =>
    cases h' with
    | stop _ _ => rfl
    | next _ _ hn _ _ => exact absurd hu hn
  | next z u hn hz _ ih =>
    cases h' with
    | stop _ hv => exact absurd hv hn
    | next _ _ _ _ h2 => exact ih v h2

lemma exists_reach : ∀ n : ℕ, ∀ z : GaussianInt, (z.re ^ 2 + z.im ^ 2).toNat = n → z ≠ 0 →
    ∃ u, Reaches z u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro z hn hz
  by_cases hu : z ∈ units
  · exact ⟨z, Reaches.stop z hu⟩
  have hz' : ¬ (z.re = 0 ∧ z.im = 0) := fun h => hz (Zsqrtd.ext h.1 h.2)
  have hsz : step z ≠ 0 := by
    intro h0
    have := spec z
    rw [h0, mul_zero, zero_add] at this
    have h1 := congrArg Zsqrtd.re this
    have h2 := congrArg Zsqrtd.im this
    simp [digit] at h1 h2
    rw [mem_units] at hu
    omega
  obtain ⟨x, y⟩ := z
  simp only at hz' hn
  rw [mem_units] at hu
  simp only at hu
  by_cases hex : (x = -2 ∧ y = 1) ∨ (x = -2 ∧ y = -1)
  · rcases hex with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨-⟨0, 1⟩, Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_⟩
      have e1 : step ⟨-2, 1⟩ = ⟨2, 1⟩ := by decide
      rw [e1]
      refine Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_
      have e2 : step ⟨2, 1⟩ = -⟨0, 1⟩ := by decide
      rw [e2]
      exact Reaches.stop _ (by rw [mem_units]; decide)
    · refine ⟨-1, Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_⟩
      have e1 : step ⟨-2, -1⟩ = ⟨1, 2⟩ := by decide
      rw [e1]
      refine Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_
      have e2 : step ⟨1, 2⟩ = ⟨1, -1⟩ := by decide
      rw [e2]
      refine Reaches.next _ _ (by rw [mem_units]; simp) (by decide) ?_
      have e3 : step ⟨1, -1⟩ = -1 := by decide
      rw [e3]
      exact Reaches.stop _ (by rw [mem_units]; decide)
  have hlt : ((step ⟨x, y⟩).re ^ 2 + (step ⟨x, y⟩).im ^ 2) < x ^ 2 + y ^ 2 := by
    obtain ⟨p, hp⟩ : ∃ p, (step ⟨x, y⟩).re = p := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, (step ⟨x, y⟩).im = q := ⟨_, rfl⟩
    rw [hp, hq]
    simp only [step, digit] at hp hq
    rcases Int.emod_two_eq_zero_or_one (x + y) with ht | ht <;> rw [ht] at hp hq
    · have e1 : 2 * p = -x + y := by omega
      have e2 : 2 * q = -x - y := by omega
      have : 0 < x ^ 2 + y ^ 2 := by
        by_contra hc; apply hz'; constructor <;> nlinarith [sq_nonneg x, sq_nonneg y]
      have h4 : 4 * (p ^ 2 + q ^ 2) = (-x + y) ^ 2 + (-x - y) ^ 2 := by rw [← e1, ← e2]; ring
      nlinarith
    · have e1 : 2 * p = -(x - 1) + y := by omega
      have e2 : 2 * q = -(x - 1) - y := by omega
      have key : 3 ≤ (x + 1) ^ 2 + y ^ 2 := by
        by_cases hb : 2 ≤ |x + 1| ∨ 2 ≤ |y|
        · rcases hb with hb | hb
          · have := sq_abs (x + 1); nlinarith [sq_nonneg y]
          · have := sq_abs y; nlinarith [sq_nonneg (x + 1)]
        · push Not at hb
          rw [abs_lt, abs_lt] at *
          have h1 : -3 < x := by omega
          have h2 : x < 1 := by omega
          have h3 : -2 < y := by omega
          have h4 : y < 2 := by omega
          interval_cases x <;> interval_cases y <;> simp_all <;> omega
      have h4 : 4 * (p ^ 2 + q ^ 2) = (-(x - 1) + y) ^ 2 + (-(x - 1) - y) ^ 2 := by
        rw [← e1, ← e2]; ring
      nlinarith
  have hnn : 0 ≤ (step ⟨x, y⟩).re ^ 2 + (step ⟨x, y⟩).im ^ 2 := by positivity
  obtain ⟨u, hr⟩ := ih _ (by rw [← hn]; omega) (step ⟨x, y⟩) rfl hsz
  exact ⟨u, Reaches.next _ _ (by rw [mem_units]; simpa using hu) hz hr⟩

end W434028

open W434028 in
theorem OMA.solution : type_of% @OMA.S_mo_434028_c2.main := by
  refine ⟨spec, unit_of, fun z hz => ?_, fun z u => ?_⟩
  · obtain ⟨u, hu⟩ := exists_reach _ z rfl hz
    exact ⟨u, hu, fun v hv => uniq z v u hv hu⟩
  · constructor
    · intro h
      cases h with
      | stop _ hu => exact absurd hu (b_not z)
      | next _ _ _ _ h2 => rwa [step_b] at h2
    · intro h
      by_cases hz : z = 0
      · subst hz; exact absurd h (zero_not u)
      · exact Reaches.next _ _ (b_not z) (b_ne z hz) (by rwa [step_b])
