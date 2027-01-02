import OMAReductions.R_wpc_generalized_ramanujan_R3_H1_R1
import Mathlib

/-!
# Sparse blocks of local Frobenius traces suffice

Credit: @qtyan0721, with OpenAI Codex (GPT-6). Parent normalization:
@mjkang-estrella. See also OpenAI, The arithmetic tensor curve VII, and
OAI.NumberTheory.Langlands.Challenges.GeneralizedRamanujan (Hecke.eigen).
No external theorem or identification of the automorphic models is assumed.

The arithmetic input uses only the spherical eigenvalues. It suffices to
control n consecutive logarithmic Euler coefficients on arbitrarily late
blocks, whose starts may depend on the exponential slack. The matrix need
not be normal or diagonalizable. The second input is finite linear algebra.
The proof below removes cancellation even for repeated or non-real roots
by shifting and subtracting one distinct frequency at a time.
-/

namespace OMA.R_wpc_generalized_ramanujan_R3_H1_R1_H1_R1
open NumberField IsDedekindDomain OMA.S_wpc_generalized_ramanujan
open Polynomial
open scoped Classical

def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 2 ≤ n →
    ∀ (ω : (Adeles K)ˣ → ℂ) (φ : GLA K n → ℂ), IsUnitaryCuspForm φ ω →
    ∀ (v : HeightOneSpectrum (𝓞 K)) (c : ℕ → ℂ), IsSphericalHeckeEigenformAt φ v c →
      ∃ M : Matrix (Fin n) (Fin n) ℂ,
        M.charpoly = ∑ i ∈ Finset.range (n+1),
          (-1 : ℂ[X])^i * C (c i / (Real.sqrt v.asIdeal.absNorm : ℂ)^(i*(n-i))) *
            X^(n-i) ∧
        ∀ R : ℝ, 1 < R → ∀ N : ℕ, ∃ m ≥ N,
          ∀ j : ℕ, j < n → ‖(M^(m+j)).trace‖ ≤ R^m

def H2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (a : Multiset ℂ),
    M.charpoly = (a.map (fun z => X - C z)).prod →
    ∀ k : ℕ, (M^k).trace = ∑ z ∈ a.toFinset, (a.count z : ℂ) * z^k

theorem isolate (z : ℂ) (s : Finset ℂ) (hz : z ∉ s)
    (w : ℂ → ℂ) (hw : w z ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (m : ℕ) (B : ℝ),
      (∀ j : ℕ, j ≤ s.card →
        ‖w z * z^(m+j) + ∑ x ∈ s, w x * x^(m+j)‖ ≤ B) →
      ‖z‖^m ≤ D * B := by
  induction s using Finset.induction_on generalizing w with
  | empty =>
    refine ⟨‖w z‖⁻¹, inv_pos.mpr (norm_pos_iff.mpr hw), ?_⟩
    intro m B h
    have h0 := h 0 (Nat.zero_le _)
    simp only [Finset.sum_empty, add_zero, norm_mul, norm_pow] at h0
    exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hw)).mpr h0
  | @insert y s hy ih =>
    have ne : z ≠ y := fun e => hz (by simp [e])
    have hs : z ∉ s := fun h => hz (Finset.mem_insert_of_mem h)
    let u : ℂ → ℂ := fun x => w x * (x-y)
    obtain ⟨D,hD,hrec⟩ := ih hs u (mul_ne_zero hw (sub_ne_zero.mpr ne))
    refine ⟨D * (1 + ‖y‖), by positivity, ?_⟩
    intro m B h
    rw [mul_assoc]
    apply hrec m
    intro j hj
    let t : ℕ → ℂ := fun l =>
      w z * z^(m+l) + ∑ x ∈ insert y s, w x * x^(m+l)
    have step (x : ℂ) :
        u x * x^(m+j) = w x * x^(m+(j+1)) - y * (w x * x^(m+j)) := by
      dsimp [u]
      rw [← Nat.add_assoc, pow_succ]
      ring
    have eq : u z * z^(m+j) + ∑ x ∈ s, u x * x^(m+j) =
        t (j+1) - y * t j := by
      dsimp [t]
      rw [step z, Finset.sum_congr rfl (fun x _ => step x),
        Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_insert hy, Finset.sum_insert hy, ← Nat.add_assoc, pow_succ y]
      ring
    have b0 : ‖t j‖ ≤ B := h j (by rw [Finset.card_insert_of_notMem hy]; omega)
    have b1 : ‖t (j+1)‖ ≤ B :=
      h (j+1) (by rw [Finset.card_insert_of_notMem hy]; omega)
    rw [eq, add_mul, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add b1 (by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left b0 (norm_nonneg _)))

theorem sparse (s : Finset ℂ) (w : ℂ → ℂ)
    (blocks : ∀ R : ℝ, 1 < R → ∀ N : ℕ, ∃ m ≥ N,
      ∀ j : ℕ, j < s.card → ‖∑ x ∈ s, w x * x^(m+j)‖ ≤ R^m)
    (z : ℂ) (hz : z ∈ s) (hw : w z ≠ 0) : ‖z‖ ≤ 1 := by
  by_contra! bad
  obtain ⟨R,hR,hzR⟩ := exists_between bad
  have pos : 0 < R := by linarith
  obtain ⟨D,_,hd⟩ := isolate z (s.erase z) (Finset.notMem_erase _ _) w hw
  have hr : 1 < ‖z‖ / R := (one_lt_div pos).mpr hzR
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt D hr
  obtain ⟨m,hm,b⟩ := blocks R hR N
  have hlt := hN.trans_le (pow_le_pow_right₀ hr.le hm)
  rw [div_pow, lt_div_iff₀ (pow_pos pos m)] at hlt
  apply hlt.not_ge
  apply hd m
  intro j hj
  rw [add_comm, Finset.sum_erase_add _ _ hz]
  exact b j (lt_of_le_of_lt hj (Finset.card_erase_lt_of_mem hz))

theorem main : H1 → H2 → OMA.R_wpc_generalized_ramanujan_R3_H1_R1.H1 := by
  intro growth traces K _ _ n hn ω φ hf v c hc a ha normed z hz
  obtain ⟨M,cp,b⟩ := growth K n hn ω φ hf v c hc
  have pos := (NumberField.HeightOneSpectrum.one_lt_absNorm v).pos
  have rt : (Real.sqrt v.asIdeal.absNorm : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by exact_mod_cast pos)).ne'
  have char : M.charpoly = (a.map fun t => X - C t).prod := by
    rw [cp, Multiset.prod_X_sub_X_eq_sum_esymm, ha]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [normed i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)),
      mul_div_cancel_left₀ _ (pow_ne_zero _ rt), mul_assoc]
  have w : (a.count z : ℂ) ≠ 0 := by
    exact_mod_cast (Multiset.count_pos.mpr hz).ne'
  refine sparse a.toFinset (fun x => (a.count x : ℂ)) ?_ z
    (Multiset.mem_toFinset.mpr hz) w
  intro R hR N
  obtain ⟨m,hm,h⟩ := b R hR N
  refine ⟨m,hm,?_⟩
  intro j hj
  rw [← traces n M a char (m+j)]
  exact h j (lt_of_lt_of_le hj (a.toFinset_card_le.trans ha.le))

end OMA.R_wpc_generalized_ramanujan_R3_H1_R1_H1_R1
