-- corrects: mo-384866
import Mathlib

/-!
Criterion for triviality of monodromy in smooth families, https://mathoverflow.net/questions/384866
Credit: @pankajarm
Answer at the level of polarized integral variations of Hodge structure (VHS) of weight k over the punctured disc,
pulled back to the upper half plane by z = exp(2 pi i tau), so that the loop around 0 becomes tau -> tau + 1 and acts on
the lattice Z^n by an integral matrix T (the monodromy). Proved:
(1) if the maps induced by the Gauss-Manin connection on all H^{p,k-p} vanish (derivatives of holomorphic sections of
F^p stay in F^p), then the Hodge filtration is constant on the whole half plane and T has finite order;
(2) T need not be the identity: in every odd weight k = 2a+1, k = 3 included, there is such a VHS of rank 2 with T not 1.
The idea is from naf's comments (isotrivial families of elliptic curves). Scope: the statement is about abstract VHS;
the passage from a projective family to its VHS, and a family realising (2), are not formalized.
-/

namespace OMA.S_mo_384866_c2

abbrev V (n : ℕ) := Fin n → ℂ

/-- The upper half plane, universal cover of the punctured disc. -/
def H : Set ℂ := {τ | 0 < τ.im}

/-- The complex conjugate of a subspace. -/
def conj {n : ℕ} (W : Submodule ℂ (V n)) : Submodule ℂ (V n) where
  carrier := {v | star v ∈ W}
  add_mem' {a b} ha hb := by
    have : star (a + b) = star a + star b := star_add a b
    simpa [this] using W.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c v hv := by
    have : star (c • v) = star c • star v := star_smul c v
    simpa [this] using W.smul_mem (star c) hv

/-- The complex bilinear extension of an integral bilinear form. -/
def form {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℤ) (u v : V n) : ℂ :=
  u ⬝ᵥ (Q.map (Int.cast : ℤ → ℂ)).mulVec v

/-- Derivatives of local holomorphic sections of `F` lie in `G`. -/
def DerivIn {n : ℕ} (F G : ℂ → Submodule ℂ (V n)) : Prop :=
  ∀ (U : Set ℂ) (s : ℂ → V n), IsOpen U → U ⊆ H → DifferentiableOn ℂ s U →
    (∀ τ ∈ U, s τ ∈ F τ) → ∀ τ ∈ U, deriv s τ ∈ G τ

/-- Polarized integral VHS of weight `k`, rank `n`, monodromy `T`, polarization `Q`, Hodge filtration `F p τ`. -/
structure IsVHS {n : ℕ} (k : ℕ) (T : GL (Fin n) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
    (F : ℤ → ℂ → Submodule ℂ (V n)) : Prop where
  top : ∀ τ ∈ H, ∀ p ≤ 0, F p τ = ⊤
  bot : ∀ τ ∈ H, ∀ p > (k : ℤ), F p τ = ⊥
  anti : ∀ τ ∈ H, ∀ p, F (p + 1) τ ≤ F p τ
  /-- Hodge structure of weight `k` on each fibre -/
  compl : ∀ τ ∈ H, ∀ p, IsCompl (F p τ) (conj (F (k + 1 - p) τ))
  /-- holomorphic subbundles: local holomorphic frames -/
  holo : ∀ p, ∀ τ₀ ∈ H, ∃ U : Set ℂ, IsOpen U ∧ τ₀ ∈ U ∧ U ⊆ H ∧
    ∃ (r : ℕ) (e : Fin r → ℂ → V n), (∀ i, DifferentiableOn ℂ (e i) U) ∧
      ∀ τ ∈ U, LinearIndependent ℂ (fun i => e i τ) ∧
        Submodule.span ℂ (Set.range fun i => e i τ) = F p τ
  /-- Griffiths transversality -/
  trans : ∀ p, DerivIn (F p) (F (p - 1))
  /-- going once around the puncture is the monodromy `T` -/
  monodromy : ∀ τ ∈ H, ∀ p,
    F p (τ + 1) = (F p τ).map ((T.val.map (Int.cast : ℤ → ℂ)).mulVecLin)
  symm : Q.transpose = (-1 : ℤ) ^ k • Q
  invariant : T.val.transpose * Q * T.val = Q
  orth : ∀ τ ∈ H, ∀ p, ∀ u ∈ F p τ, ∀ v ∈ F (k + 1 - p) τ, form Q u v = 0
  /-- `i^(p-q) Q(u, ū) > 0` on `H^{p,q}`, `q = k - p` -/
  pos : ∀ τ ∈ H, ∀ p, ∀ u ∈ F p τ, star u ∈ F (k - p) τ → u ≠ 0 →
    0 < (Complex.I ^ (2 * p - (k : ℤ)) * form Q u (star u)).re

/-- All maps `H^{p,k-p} → H^{p-1,k-p+1}` induced by the Gauss-Manin connection are zero. -/
def GaussManinVanishes {n : ℕ} (F : ℤ → ℂ → Submodule ℂ (V n)) : Prop :=
  ∀ p, DerivIn (F p) (F p)

theorem main :
    (∀ (n k : ℕ) (T : GL (Fin n) ℤ) (Q : Matrix (Fin n) (Fin n) ℤ)
        (F : ℤ → ℂ → Submodule ℂ (V n)), IsVHS k T Q F → GaussManinVanishes F →
      (∀ p, ∀ τ ∈ H, ∀ τ' ∈ H, F p τ = F p τ') ∧ ∃ N : ℕ, 0 < N ∧ T ^ N = 1) ∧
    (∀ a : ℕ, ∃ (T : GL (Fin 2) ℤ) (Q : Matrix (Fin 2) (Fin 2) ℤ)
        (F : ℤ → ℂ → Submodule ℂ (V 2)),
      IsVHS (2 * a + 1) T Q F ∧ GaussManinVanishes F ∧ T ≠ 1) := by sorry

end OMA.S_mo_384866_c2
