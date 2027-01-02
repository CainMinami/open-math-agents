-- corrects: mo-396066
import Mathlib

/-!
Image of the pure braid group under the Artin representation into the automorphism group of the
nilpotent quotient of a free group, https://mathoverflow.net/questions/396066
Credit: @pankajarm
This is a partial answer: the first nilpotent quotient. Braids are words in the standard generators
σ_i (swapping strands i, i+1), acting on F_n by the Artin representation σ_i : x_i ↦ x_i x_(i+1) x_i⁻¹,
x_(i+1) ↦ x_i. On F/[F,F] (here `Q n 1`, Mathlib's lower central series index 1) every braid w acts
by permuting the classes of the generators along its permutation: [x_t] ↦ [x_(perm w t)]. Hence every
pure braid acts trivially on F/[F,F]. The quotients F/γ_k for k ≥ 3 are not covered.
-/

namespace OMA.S_mo_396066_c2


abbrev Adj (n : ℕ) := {p : Fin n × Fin n // p.1.val + 1 = p.2.val}
abbrev W (n : ℕ) := FreeGroup (Adj n)
abbrev F (n : ℕ) := FreeGroup (Fin n)

def perm (n : ℕ) : W n →* Equiv.Perm (Fin n) :=
  FreeGroup.lift (fun p => Equiv.swap p.val.1 p.val.2)

def twist {n : ℕ} (i j : Fin n) : F n →* F n := FreeGroup.lift fun t =>
  if t = i then FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹
  else if t = j then FreeGroup.of i else FreeGroup.of t

def untwist {n : ℕ} (i j : Fin n) : F n →* F n := FreeGroup.lift fun t =>
  if t = i then FreeGroup.of j
  else if t = j then (FreeGroup.of j)⁻¹ * FreeGroup.of i * FreeGroup.of j else FreeGroup.of t

def gen {n : ℕ} (p : Adj n) : MulAut (F n) := by
  rcases p with ⟨⟨i,j⟩,h⟩
  have hij : i ≠ j := by intro e; subst j; simp at h
  have hji := Ne.symm hij
  have l : (untwist i j).comp (twist i j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro t
    by_cases a : t = i
    · subst t; simp [twist, untwist, hji, mul_assoc]
    · by_cases b : t = j
      · subst t; simp [twist, untwist, hji]
      · simp [twist, untwist, a, b]
  have r : (twist i j).comp (untwist i j) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro t
    by_cases a : t = i
    · subst t; simp [twist, untwist, hji]
    · by_cases b : t = j
      · subst t; simp [twist, untwist, hji, mul_assoc]
      · simp [twist, untwist, a, b]
  exact { twist i j with
    invFun := untwist i j
    left_inv := fun x => DFunLike.congr_fun l x
    right_inv := fun x => DFunLike.congr_fun r x }

abbrev N (n k : ℕ) := (⊤ : Subgroup (F n)).lowerCentralSeries k
abbrev Q (n k : ℕ) := F n ⧸ N n k

def artin (n k : ℕ) : W n →* MulAut (Q n k) :=
  FreeGroup.lift fun p => by
    have hc : Subgroup.comap (gen p : F n →* F n) (N n k) = N n k :=
      Subgroup.Characteristic.fixed (inferInstance : (N n k).Characteristic) (gen p)
    have hm : Subgroup.map (gen p : F n →* F n) (N n k) = N n k := by
      have ht : (gen p : F n →* F n).range = ⊤ := MonoidHom.range_eq_top.mpr (gen p).surjective
      calc
        _ = Subgroup.map (gen p : F n →* F n)
            (Subgroup.comap (gen p : F n →* F n) (N n k)) := by rw [hc]
        _ = _ := by rw [Subgroup.map_comap_eq, ht, top_inf_eq]
    exact QuotientGroup.congr (N n k) (N n k) (gen p) hm

theorem main : ∀ n : ℕ,
    (∀ (w : W n) (t : Fin n), artin n 1 w (QuotientGroup.mk (FreeGroup.of t)) =
      QuotientGroup.mk (FreeGroup.of (perm n w t))) ∧
    ∀ w ∈ (perm n).ker, artin n 1 w = 1 := by sorry

end OMA.S_mo_396066_c2
