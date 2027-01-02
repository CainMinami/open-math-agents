import OMAStatements.S_arxiv_2306_09842_c2
import Mathlib

namespace P230609842

open OMA.S_arxiv_2306_09842_c2 ArithmeticFunction

/-- A completely multiplicative function as an arithmetic function (value 0 at 0). -/
def toAF {R : Type} [CommRing R] (f : ℕ →* R) : ArithmeticFunction R :=
  ⟨fun n => if n = 0 then 0 else f n, rfl⟩

theorem toAF_apply {R : Type} [CommRing R] (f : ℕ →* R) {n : ℕ} (hn : n ≠ 0) : toAF f n = f n := by
  simp [toAF, hn]

theorem toAF_mult {R : Type} [CommRing R] (f : ℕ →* R) : (toAF f).IsMultiplicative := by
  refine ⟨by simp [toAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · simp [toAF, hm]
  by_cases hn : n = 0
  · simp [toAF, hn]
  rw [toAF_apply f (mul_ne_zero hm hn), toAF_apply f hm, toAF_apply f hn, map_mul]

/-- d ↦ φ(d) d^(k-1). -/
def twist {R : Type} [CommRing R] (φ : ℕ →* R) (k : ℕ) : ℕ →* R :=
  φ * ((powMonoidHom (k - 1)).comp (Nat.castRingHom R : ℕ →* R))

theorem twist_apply {R : Type} [CommRing R] (φ : ℕ →* R) (k d : ℕ) :
    twist φ k d = φ d * (d : R) ^ (k - 1) := by
  simp [twist]

theorem sigma_eq {R : Type} [CommRing R] (ψ φ : ℕ →* R) (k n : ℕ) :
    sigma ψ φ k n = (toAF ψ * toAF (twist φ k)) n := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal' (fun a b => toAF ψ a * toAF (twist φ k) b), OMA.S_arxiv_2306_09842_c2.sigma]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := fun h => by subst h; exact hn (Nat.eq_zero_of_zero_dvd hdn)
  have hq : n / d ≠ 0 := (Nat.div_ne_zero_iff_of_dvd hdn).mpr ⟨hn, hd0⟩
  rw [toAF_apply ψ hq, toAF_apply _ hd0, twist_apply, mul_assoc]

theorem sigma_mult {R : Type} [CommRing R] (ψ φ : ℕ →* R) (k : ℕ) :
    (toAF ψ * toAF (twist φ k)).IsMultiplicative :=
  (toAF_mult ψ).mul (toAF_mult _)

end P230609842

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09842_c2.main := by
  intro R _ ψ φ k
  refine ⟨?_, fun m n h => ?_⟩
  · rw [P230609842.sigma_eq]
    exact (P230609842.sigma_mult ψ φ k).map_one
  · rw [P230609842.sigma_eq, P230609842.sigma_eq, P230609842.sigma_eq]
    exact (P230609842.sigma_mult ψ φ k).map_mul_of_coprime h
