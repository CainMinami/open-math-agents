import OMAStatements.S_mo_355861_c2
import Mathlib

namespace W4_355861

open OMA.S_mo_355861_c2

/-- Which of `{0}` and the four quadrants a lattice point lies in. -/
def q (p : ℤ × ℤ) : Fin 5 :=
  if p.1 = 0 ∧ p.2 = 0 then 0
  else if 0 < p.1 ∧ 0 ≤ p.2 then 1
  else if p.1 ≤ 0 ∧ 0 < p.2 then 2
  else if p.1 < 0 ∧ p.2 ≤ 0 then 3 else 4

/-- Multiplication by `i`. -/
def rot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

/-- Multiplication by `-i`. -/
def rotInv (p : ℤ × ℤ) : ℤ × ℤ := (p.2, -p.1)

lemma mem_pts {X : ℕ} {p : ℤ × ℤ} :
    p ∈ pts X ↔ (-(X : ℤ) ≤ p.1 ∧ p.1 ≤ X) ∧ (-(X : ℤ) ≤ p.2 ∧ p.2 ≤ X) ∧
      p.1 ^ 2 + p.2 ^ 2 ≤ X := by
  simp [pts, Finset.mem_Icc, and_assoc]

lemma rot_mem {X : ℕ} {p : ℤ × ℤ} (h : p ∈ pts X) : rot p ∈ pts X := by
  rw [mem_pts] at h ⊢
  simp only [rot]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by nlinarith [h.2.2]⟩

lemma rotInv_mem {X : ℕ} {p : ℤ × ℤ} (h : p ∈ pts X) : rotInv p ∈ pts X := by
  rw [mem_pts] at h ⊢
  simp only [rotInv]
  refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by nlinarith [h.2.2]⟩

lemma q0 (p : ℤ × ℤ) : q p = 0 ↔ p.1 = 0 ∧ p.2 = 0 := by
  unfold q; split_ifs <;> simp_all <;> omega

lemma q1 (p : ℤ × ℤ) : q p = 1 ↔ 0 < p.1 ∧ 0 ≤ p.2 := by
  unfold q; split_ifs <;> simp_all <;> omega

lemma q2 (p : ℤ × ℤ) : q p = 2 ↔ p.1 ≤ 0 ∧ 0 < p.2 := by
  unfold q; split_ifs <;> simp_all <;> omega

lemma q3 (p : ℤ × ℤ) : q p = 3 ↔ p.1 < 0 ∧ p.2 ≤ 0 := by
  unfold q; split_ifs <;> simp_all <;> omega

lemma q4 (p : ℤ × ℤ) : q p = 4 ↔ 0 ≤ p.1 ∧ p.2 < 0 := by
  unfold q; split_ifs <;> simp_all <;> omega

lemma q_rot (p : ℤ × ℤ) (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) (h : q p = k) :
    q (rot p) = k + 1 := by
  rcases hk with rfl | rfl | rfl
  · rw [q1] at h; rw [show (1 : Fin 5) + 1 = 2 from rfl, q2]; simp only [rot]; omega
  · rw [q2] at h; rw [show (2 : Fin 5) + 1 = 3 from rfl, q3]; simp only [rot]; omega
  · rw [q3] at h; rw [show (3 : Fin 5) + 1 = 4 from rfl, q4]; simp only [rot]; omega

lemma q_rotInv (p : ℤ × ℤ) (k : Fin 5) (hk : k = 2 ∨ k = 3 ∨ k = 4) (h : q p = k) :
    q (rotInv p) = k - 1 := by
  rcases hk with rfl | rfl | rfl
  · rw [q2] at h; rw [show (2 : Fin 5) - 1 = 1 from rfl, q1]; simp only [rotInv]; omega
  · rw [q3] at h; rw [show (3 : Fin 5) - 1 = 2 from rfl, q2]; simp only [rotInv]; omega
  · rw [q4] at h; rw [show (4 : Fin 5) - 1 = 3 from rfl, q3]; simp only [rotInv]; omega

lemma fiber_step (X : ℕ) (k : Fin 5) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ((pts X).filter (fun p => q p = k)).card = ((pts X).filter (fun p => q p = k + 1)).card := by
  apply Finset.card_nbij' rot rotInv
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨rot_mem hp.1, q_rot p k hk hp.2⟩
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp ⊢
    refine ⟨rotInv_mem hp.1, ?_⟩
    have hk' : k + 1 = 2 ∨ k + 1 = 3 ∨ k + 1 = 4 := by
      rcases hk with rfl | rfl | rfl <;> decide
    rw [q_rotInv p (k + 1) hk' hp.2]
    simp
  · intro p _
    simp [rot, rotInv]
  · intro p _
    simp [rot, rotInv]

lemma fiber_zero (X : ℕ) : ((pts X).filter (fun p => q p = 0)).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(0, 0), ?_⟩
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_singleton, Prod.mk.injEq, mem_pts, q0]
  constructor
  · intro h
    exact h.2
  · rintro ⟨rfl, rfl⟩
    simp

lemma fiber_one (X : ℕ) : (pts X).filter (fun p => q p = 1) = quad X := by
  unfold quad
  apply Finset.filter_congr
  intro p _
  exact q1 p

end W4_355861

open OMA.S_mo_355861_c2 W4_355861 in
theorem OMA.solution : type_of% @OMA.S_mo_355861_c2.main := by
  intro X
  rw [Finset.card_eq_sum_card_fiberwise (f := q) (t := Finset.univ) (fun _ _ => Finset.mem_univ _),
    Fin.sum_univ_five]
  have h1 := fiber_step X 1 (Or.inl rfl)
  have h2 := fiber_step X 2 (Or.inr (Or.inl rfl))
  have h3 := fiber_step X 3 (Or.inr (Or.inr rfl))
  have e12 : (1 : Fin 5) + 1 = 2 := rfl
  have e23 : (2 : Fin 5) + 1 = 3 := rfl
  have e34 : (3 : Fin 5) + 1 = 4 := rfl
  rw [e12] at h1
  rw [e23] at h2
  rw [e34] at h3
  rw [fiber_zero, ← h3, ← h2, ← h1, fiber_one]
  ring
