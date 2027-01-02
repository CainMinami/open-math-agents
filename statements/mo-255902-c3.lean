-- corrects: mo-255902-c2
import Mathlib

/-!
Induction step for subgroups of `GL₂(ℤ_p)` containing `SL₂(𝔽_p)` mod `p`

Original source: https://mathoverflow.net/questions/255902

The source cites Lemma 1 on closed subgroups of `GL₂(ℤ_p)` (`p > 3`) as a known
result and asks specifically for the induction step in its proof: given the
mod-`p^n` image `G_n ≤ GL₂(ℤ/p^n ℤ)` of `G ≤ GL₂(ℤ_p)` and the congruence kernel
`H_n = ker(SL₂(ℤ/p^n ℤ) → SL₂(ℤ/p^(n-1) ℤ))`, why does assuming `H_n ≤ G_n` for
all `n > 1` yield `SL₂(ℤ/p^n ℤ) ≤ G_n` for all `n ≥ 1` by induction, and in
particular why is the restricted reduction map
`G_n ∩ SL₂(ℤ/p^n ℤ) → G_{n-1} ∩ SL₂(ℤ/p^(n-1) ℤ)` surjective?

In `mo-255902-c2`, this induction step was omitted and replaced by the full
Lemma 1 (`SL₂(ℤ_p) ≤ G` for closed `G` with `SL₂(𝔽_p) ≤ G_1`), without stating
the finite-level subgroups `G_n`, the kernels `H_n`, or the surjectivity of the
restricted reduction map.

Here `main` states both:
1. The induction step at level `n ≥ 2` for any subgroup `G_n ≤ GL₂(ℤ/p^n ℤ)`
   whose reduction `G_{n-1}` contains `SL₂(ℤ/p^(n-1) ℤ)`: the reduction map
   `G_n ∩ SL₂(ℤ/p^n ℤ) → G_{n-1} ∩ SL₂(ℤ/p^(n-1) ℤ)` is surjective (the image
   of the intersection equals the intersection of the images), and if `H_n ≤ G_n`
   then `SL₂(ℤ/p^n ℤ) ≤ G_n`.
2. The resulting induction for any subgroup `G ≤ GL₂(ℤ_p)`: if
   `SL₂(ℤ/p ℤ) ≤ G_1` and `H_n ≤ G_n` for every `n ≥ 2`, then
   `SL₂(ℤ/p^n ℤ) ≤ G_n` for every `n ≥ 1` and the restricted reduction
   `G_n ∩ SL₂(ℤ/p^n ℤ) → G_{n-1} ∩ SL₂(ℤ/p^(n-1) ℤ)` is surjective for every
   `n ≥ 2`.
-/

namespace OMA.S_mo_255902_c3

open Matrix MatrixGroups

/-- The image of `SL₂(R)` inside `GL₂(R)`. -/
def slSubgroup (R : Type*) [CommRing R] : Subgroup (GL (Fin 2) R) :=
  (SpecialLinearGroup.toGL (n := Fin 2) (R := R)).range

/-- Reduction homomorphism `GL₂(ℤ/p^n ℤ) →* GL₂(ℤ/p^(n-1) ℤ)`. -/
def reduceGL (p n : ℕ) : GL (Fin 2) (ZMod (p ^ n)) →* GL (Fin 2) (ZMod (p ^ (n - 1))) :=
  GeneralLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) _)

/-- Reduction homomorphism `SL₂(ℤ/p^n ℤ) →* SL₂(ℤ/p^(n-1) ℤ)`. -/
def reduceSL (p n : ℕ) :
    SpecialLinearGroup (Fin 2) (ZMod (p ^ n)) →*
      SpecialLinearGroup (Fin 2) (ZMod (p ^ (n - 1))) :=
  SpecialLinearGroup.map (ZMod.castHom (pow_dvd_pow p (Nat.sub_le n 1)) _)

/-- The congruence kernel `H_n = ker(SL₂(ℤ/p^n ℤ) → SL₂(ℤ/p^(n-1) ℤ))`,
embedded in `GL₂(ℤ/p^n ℤ)`. -/
def congruenceKernel (p n : ℕ) : Subgroup (GL (Fin 2) (ZMod (p ^ n))) :=
  (reduceSL p n).ker.map SpecialLinearGroup.toGL

/-- The image `G_n` of `G ≤ GL₂(ℤ_p)` under reduction modulo `p^n`. -/
noncomputable def modPowImage (p : ℕ) [Fact p.Prime] (G : Subgroup (GL (Fin 2) ℤ_[p])) (n : ℕ) :
    Subgroup (GL (Fin 2) (ZMod (p ^ n))) :=
  G.map (GeneralLinearGroup.map (PadicInt.toZModPow n))

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
      (∀ (n : ℕ), 2 ≤ n →
        ∀ G_n : Subgroup (GL (Fin 2) (ZMod (p ^ n))),
          slSubgroup (ZMod (p ^ (n - 1))) ≤ G_n.map (reduceGL p n) →
          (G_n ⊓ slSubgroup (ZMod (p ^ n))).map (reduceGL p n) =
            G_n.map (reduceGL p n) ⊓ slSubgroup (ZMod (p ^ (n - 1))) ∧
          (congruenceKernel p n ≤ G_n → slSubgroup (ZMod (p ^ n)) ≤ G_n)) ∧
      (∀ G : Subgroup (GL (Fin 2) ℤ_[p]),
        slSubgroup (ZMod (p ^ 1)) ≤ modPowImage p G 1 →
        (∀ n : ℕ, 2 ≤ n → congruenceKernel p n ≤ modPowImage p G n) →
        (∀ n : ℕ, 1 ≤ n → slSubgroup (ZMod (p ^ n)) ≤ modPowImage p G n) ∧
        (∀ n : ℕ, 2 ≤ n →
          (modPowImage p G n ⊓ slSubgroup (ZMod (p ^ n))).map (reduceGL p n) =
            modPowImage p G (n - 1) ⊓ slSubgroup (ZMod (p ^ (n - 1))))) := by
  sorry

end OMA.S_mo_255902_c3
