import OMAStatements.S_arxiv_1910_03305_c2
import Mathlib

namespace OMA.P_arxiv_1910_03305_c2

open OMA.S_arxiv_1910_03305_c2

/-- The evaluation map sending a coefficient vector to its values at the points. -/
noncomputable def evalMap {m n : ℕ} (x : Fin m → Fin n → ℂ) :
    (ℂ × (Fin n → ℂ) × ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun v := fun i => v.1 * ∑ j, x i j ^ 2 + ∑ j, v.2.1 j * x i j + v.2.2
  map_add' v w := by
    funext i
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r v := by
    funext i
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← Finset.mul_sum]
    ring

lemma fits_of_le {m n : ℕ} (h : m ≤ n + 1) (x : Fin m → Fin n → ℂ) : FitsSphere x := by
  have hk : LinearMap.ker (evalMap x) ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  refine ⟨v.1, v.2.1, v.2.2, ?_, ?_⟩
  · by_contra hc
    push_neg at hc
    exact hv0 (Prod.ext hc.1 (Prod.ext hc.2.1 hc.2.2))
  · intro i
    have := congrFun (LinearMap.mem_ker.mp hv) i
    exact this

/-- The configuration `0, e₁, …, eₙ, 2e₁, 0, 0, …`. -/
noncomputable def bad (m n : ℕ) (hn : 1 ≤ n) : Fin m → Fin n → ℂ := fun i =>
  if h : 1 ≤ i.val ∧ i.val ≤ n then Pi.single (⟨i.val - 1, by omega⟩ : Fin n) 1
  else if i.val = n + 1 then Pi.single (⟨0, by omega⟩ : Fin n) 2 else 0

lemma sum_single_sq {n : ℕ} (k : Fin n) (v : ℂ) :
    ∑ j, (Pi.single k v : Fin n → ℂ) j ^ 2 = v ^ 2 := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

lemma sum_single_mul {n : ℕ} (k : Fin n) (v : ℂ) (b : Fin n → ℂ) :
    ∑ j, b j * (Pi.single k v : Fin n → ℂ) j = b k * v := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    simp [Pi.single_apply, hj]
  · simp

lemma not_fits {m n : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) : ¬ FitsSphere (bad m n hn) := by
  rintro ⟨a, b, c, hne, hfit⟩
  have h0 := hfit ⟨0, by omega⟩
  have hc : c = 0 := by
    simp only [bad] at h0
    simpa using h0
  have hb : ∀ k : Fin n, b k = -a := by
    intro k
    have hk := hfit ⟨k.val + 1, by omega⟩
    have hcond : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ n := ⟨by omega, by omega⟩
    simp only [bad, dif_pos hcond] at hk
    have e : (⟨k.val + 1 - 1, by omega⟩ : Fin n) = k := Fin.ext (by simp)
    rw [e, sum_single_sq, sum_single_mul, hc] at hk
    linear_combination hk
  have hlast := hfit ⟨n + 1, by omega⟩
  have hcond : ¬ (1 ≤ n + 1 ∧ n + 1 ≤ n) := by omega
  simp only [bad, dif_neg hcond, if_true] at hlast
  rw [sum_single_sq, sum_single_mul, hc, hb] at hlast
  have ha : a = 0 := by linear_combination hlast / 2
  rcases hne with h | h | h
  · exact h ha
  · apply h
    funext k
    rw [hb k, ha]
    simp
  · exact h hc

end OMA.P_arxiv_1910_03305_c2

open OMA.S_arxiv_1910_03305_c2 OMA.P_arxiv_1910_03305_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03305_c2.main := by
  intro m n hn
  constructor
  · intro h
    by_contra hlt
    exact not_fits hn (by omega) (h (bad m n hn))
  · intro h x
    exact fits_of_le h x
