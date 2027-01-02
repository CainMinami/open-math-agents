import OMAStatements.S_mo_325756_c2
import Mathlib

open OMA.S_mo_325756_c2

namespace Closures

lemma transport (G K : Type) [Group G] [Field K] (L : Type) [Field L] [Algebra K L]
    (M : Type) [Field M] [Algebra K M] (e : L ≃ₐ[K] M) (ρ : G →* (L ≃ₐ[K] L)) :
    ∃ τ : G →* (M ≃ₐ[K] M), (∀ g, τ g = (e.symm.trans (ρ g)).trans e) ∧ EquivariantIso ρ τ := by
  refine ⟨{ toFun := fun g => (e.symm.trans (ρ g)).trans e, map_one' := ?_, map_mul' := ?_ },
    fun g => rfl, e, fun g x => ?_⟩
  · ext x; simp
  · intro g h; ext x; simp
  · simp

lemma conj_iff (G K : Type) [Group G] [Field K]
    (τ τ' : G →* (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K)) :
    EquivariantIso τ τ' ↔ ∃ c : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ∀ g, τ' g = c * τ g * c⁻¹ := by
  refine exists_congr fun c => forall_congr' fun g => ⟨fun h => ?_, fun h x => ?_⟩
  · rw [eq_mul_inv_iff_mul_eq]
    ext x; exact (h x).symm
  · rw [eq_mul_inv_iff_mul_eq] at h
    exact (DFunLike.congr_fun h x).symm

lemma not_iso : ¬ EquivariantIso (1 : ℤˣ →* (ℂ ≃ₐ[ℝ] ℂ)) conjAction := by
  rintro ⟨e, he⟩
  have h1 := he (-1) (e.symm Complex.I)
  have h2 : conjAction (-1) = Complex.conjAe := by simp [conjAction]
  rw [h2] at h1
  simp at h1
  have h3 := congrArg Complex.im h1
  simp at h3
  norm_num at h3

lemma two (L : Type) [Field L] [Algebra ℝ L] [IsAlgClosure ℝ L] (ρ : ℤˣ →* (L ≃ₐ[ℝ] L)) :
    EquivariantIso ρ (1 : ℤˣ →* (ℂ ≃ₐ[ℝ] ℂ)) ∨ EquivariantIso ρ conjAction := by
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  let e : L ≃ₐ[ℝ] ℂ := IsAlgClosure.equiv ℝ L ℂ
  let s : ℂ →ₐ[ℝ] ℂ := ((e.symm.trans (ρ (-1))).trans e : ℂ ≃ₐ[ℝ] ℂ)
  have hs : ∀ x, s (e x) = e (ρ (-1) x) := fun x => by simp [s]
  have h1 : ∀ x, ρ 1 x = x := fun x => by rw [map_one]; rfl
  rcases Complex.real_algHom_eq_id_or_conj s with h | h
  · left
    refine ⟨e, fun g x => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [h1]; rfl
    · rw [← hs, h]; rfl
  · right
    refine ⟨e, fun g x => ?_⟩
    rcases Int.units_eq_one_or g with rfl | rfl
    · rw [h1, map_one]; rfl
    · rw [← hs, h]; simp [conjAction]

section frob
variable (p : ℕ) [Fact p.Prime]

abbrev Om := AlgebraicClosure (ZMod p)

noncomputable def fr : Om p ≃ₐ[ZMod p] Om p := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (Om p)

lemma fr_pow (n : ℕ) (x : Om p) : (fr p ^ n) x = x ^ p ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, AlgEquiv.mul_apply, ih]
    have : fr p x = x ^ p := by
      unfold fr
      rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
    rw [this, ← pow_mul, pow_succ']

lemma card_fix (n : ℕ) : Nat.card {x : Om p // (fr p ^ (n + 1)) x = x} = p ^ (n + 1) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hp1 : 1 < p ^ (n + 1) := Nat.one_lt_pow (Nat.succ_ne_zero n) hp
  let f : Polynomial (Om p) := Polynomial.X ^ p ^ (n + 1) - Polynomial.X
  have hdeg : f.natDegree = p ^ (n + 1) := FiniteField.X_pow_card_sub_X_natDegree_eq _ hp1
  have hsep : f.Separable := galois_poly_separable p _ (dvd_pow_self p (Nat.succ_ne_zero n))
  have h1 := Polynomial.card_rootSet_eq_natDegree (K := Om p) hsep (IsAlgClosed.splits _)
  rw [hdeg] at h1
  rw [← h1, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have hf0 : f ≠ 0 := by
    intro h; rw [h] at hdeg; simp at hdeg; omega
  rw [Polynomial.mem_rootSet, fr_pow]
  simp [hf0, f, sub_eq_zero]

lemma many : ∃ τ : ℕ → (Multiplicative ℤ →* (Om p ≃ₐ[ZMod p] Om p)),
    ∀ m n, m ≠ n → ¬ EquivariantIso (τ m) (τ n) := by
  refine ⟨fun n => zpowersHom _ (fr p ^ (n + 1)), ?_⟩
  rintro m n hmn ⟨e, he⟩
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : ∀ x, e ((fr p ^ (m + 1)) x) = (fr p ^ (n + 1)) (e x) := by
    intro x
    have := he (Multiplicative.ofAdd 1) x
    simpa using this
  have h2 : Nat.card {x : Om p // (fr p ^ (m + 1)) x = x} = Nat.card {x : Om p // (fr p ^ (n + 1)) x = x} := by
    refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
    change _ ↔ (fr p ^ (n + 1)) (e x) = e x
    rw [← h1]; exact e.injective.eq_iff.symm
  rw [card_fix, card_fix] at h2
  have := Nat.pow_right_injective hp h2
  omega

end frob

end Closures

theorem OMA.solution : type_of% @OMA.S_mo_325756_c2.main := by
  refine ⟨fun G K _ _ => ⟨?_, Closures.conj_iff G K⟩, ⟨Closures.not_iso, fun L => Closures.two L⟩,
    fun p _ => Closures.many p⟩
  intro L _ _ _ ρ
  obtain ⟨τ, -, h⟩ := Closures.transport G K L (AlgebraicClosure K)
    (IsAlgClosure.equiv K L (AlgebraicClosure K)) ρ
  exact ⟨τ, h⟩
