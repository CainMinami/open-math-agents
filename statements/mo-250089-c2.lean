-- corrects: mo-250089
import Mathlib

/-! Computation of the Galois cohomology of algebraic number field
https://mathoverflow.net/questions/250089 -/
namespace OMA.S_mo_250089_c2
noncomputable section
open NumberField NumberField.Units
abbrev G := Equiv.Perm (Fin 3)
abbrev U (L : Type*) [Field L] := (NumberField.RingOfIntegers L)ˣ
variable {L : Type} [Field L] [NumberField L]
def onIntegers (e : L ≃ₐ[ℚ] L) : NumberField.RingOfIntegers L →+* NumberField.RingOfIntegers L where
  toFun x := ⟨e x, IsIntegral.map (e.restrictScalars ℤ) x.property⟩
  map_one' := Subtype.ext (map_one e)
  map_zero' := Subtype.ext (map_zero e)
  map_mul' x y := Subtype.ext (map_mul e (x : L) (y : L))
  map_add' x y := Subtype.ext (map_add e (x : L) (y : L))
variable (ε : G ≃* (L ≃ₐ[ℚ] L))
def act (g : G) : U L →* U L := Units.map (onIntegers (ε g)).toMonoidHom
def cocycles : Subgroup (G → U L) where
  carrier := {f | ∀ g h, f (g*h) = f g * act ε g (f h)}
  one_mem' := by simp
  mul_mem' := by
    intro f k hf hk
    change ∀ g h, f (g*h) = f g * act ε g (f h) at hf
    change ∀ g h, k (g*h) = k g * act ε g (k h) at hk
    intro g h
    simp only [Pi.mul_apply, hf, hk, map_mul]
    ac_rfl
  inv_mem' := by
    intro f hf
    change ∀ g h, f (g*h) = f g * act ε g (f h) at hf
    intro g h
    simp [hf, mul_comm]

def delta : U L →* cocycles ε where
  toFun u := ⟨fun g => act ε g u / u, by
    intro g h
    have a : act ε (g*h) u = act ε g (act ε h u) := by
      unfold act
      rw [map_mul]
      rfl
    change act ε (g*h) u / u = act ε g u / u * act ε g (act ε h u / u)
    rw [a, map_div]
    rw [mul_comm (act ε g u / u), div_mul_div_cancel]⟩
  map_one' := by
    apply Subtype.ext
    funext g
    change act ε g 1 / 1 = 1
    simp
  map_mul' u v := by
    apply Subtype.ext
    funext g
    exact (congrArg (· / (u*v)) (map_mul (act ε g) u v)).trans (by
      change _ = act ε g u / u * (act ε g v / v)
      rw [div_mul_div_comm])

abbrev H1 := cocycles ε ⧸ (delta ε).range

abbrev I (K : Type) [Field K] [NumberField K] := Fin (rank K)

def coord (u : U L) (i : I L) : ℤ :=
  (exist_unique_eq_mul_prod L u).exists.choose.2 i

def build (z : torsion L) (v : I L → ℤ) : U L :=
  z.val * ∏ i, fundSystem L i ^ v i

def total (f : G → U L) := ∏ g, f g

def reduced (f : G → U L) : Prop :=
  ∀ i, 0 ≤ coord (total f) i ∧ coord (total f) i < 6

/-! Enumerate possible products P and recover the free exponents of each f(g)
from f(g)^6 = P / g(P). Test the six-by-six cocycle identities and the box
condition, removing duplicates. Only the action on fundamental units and
roots of unity is needed once the unit group is given in Dirichlet coordinates. -/
def candidate (p : torsion L × (I L → Fin 6) × (G → torsion L)) (g : G) : U L :=
  let P := build p.1 (fun i => (p.2.1 i).val)
  build (p.2.2 g) (fun i => coord (P / act ε g P) i / 6)

open scoped Classical in
def table : Finset (G → U L) :=
  letI := Fintype.ofFinite (torsion L)
  (Finset.univ.image (candidate ε)).filter fun f => f ∈ cocycles ε ∧ reduced f

open scoped Classical in
def shifts : Finset (cocycles ε) :=
  letI := Fintype.ofFinite (torsion L)
  Finset.univ.image fun z : torsion L => delta ε z.val

theorem main : ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (_ : Module.finrank ℚ L = 6) (ε : G ≃* (L ≃ₐ[ℚ] L)),
    (∀ f : G → U L, f ∈ table ε ↔ f ∈ cocycles ε ∧ reduced f) ∧
    (∀ f : cocycles ε, ∃ u : U L, (f * delta ε u).val ∈ table ε) ∧
    (∀ f k : cocycles ε, f.val ∈ table ε → k.val ∈ table ε →
      ((QuotientGroup.mk f : H1 ε) = QuotientGroup.mk k ↔ f⁻¹ * k ∈ shifts ε)) ∧
    Finite (H1 ε) ∧ Nat.card (H1 ε) = (table ε).card / (shifts ε).card := by sorry

end
end OMA.S_mo_250089_c2
