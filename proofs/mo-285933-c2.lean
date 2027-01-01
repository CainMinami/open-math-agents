import OMAStatements.S_mo_285933_c2
import Mathlib

namespace P285933
open OMA.S_mo_285933_c2
open scoped commutatorElement

def sh (n : ℕ) : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (p.1 + 1, p.2)
  invFun p := (p.1 - 1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def tw (n : ℕ) : Equiv.Perm (ZMod n × ZMod n) where
  toFun p := (p.1, p.2 + p.1)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

lemma comm_apply (n : ℕ) (p : ZMod n × ZMod n) : ⁅sh n, tw n⁆ p = (p.1, p.2 - 1) := by
  have h1 : (sh n)⁻¹ = (sh n).symm := rfl
  have h2 : (tw n)⁻¹ = (tw n).symm := rfl
  rw [commutatorElement_def, h1, h2]
  ext <;> simp [sh, tw, Equiv.symm] 

def gens (g n : ℕ) : Fin g × Bool → Equiv.Perm (ZMod n × ZMod n) := fun p =>
  if p.1.val = 0 then (if p.2 then tw n else sh n) else 1

lemma loop_map {g : ℕ} {Q : Type} [Group Q] (φ : PuncturedGroup g →* Q) :
    φ (loop g) = (List.ofFn fun i : Fin g =>
      ⁅φ (FreeGroup.of (i, false)), φ (FreeGroup.of (i, true))⁆).prod := by
  rw [loop, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp [map_commutatorElement]

lemma loop_gens (g n : ℕ) (hg : 0 < g) :
    FreeGroup.lift (gens g n) (loop g) = ⁅sh n, tw n⁆ := by
  obtain ⟨g, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  rw [loop_map, List.ofFn_succ, List.prod_cons]
  have : (List.ofFn fun i : Fin g =>
      ⁅FreeGroup.lift (gens (g+1) n) (FreeGroup.of (i.succ, false)),
        FreeGroup.lift (gens (g+1) n) (FreeGroup.of (i.succ, true))⁆).prod = 1 := by
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [gens]
  rw [this]
  simp [gens]

lemma iter (n k : ℕ) (p : ZMod n × ZMod n) :
    (⇑⁅sh n, tw n⁆)^[k] p = (p.1, p.2 - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, comm_apply]
    ext <;> simp; ring

lemma sh_pow (n k : ℕ) (p : ZMod n × ZMod n) : (sh n ^ k) p = (p.1 + k, p.2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih]
    ext <;> simp [sh]; ring

lemma co_pow (n k : ℕ) (p : ZMod n × ZMod n) : (⁅sh n, tw n⁆ ^ k) p = (p.1, p.2 - k) := by
  rw [← iter]; rfl

end P285933

open scoped commutatorElement in
open P285933 OMA.S_mo_285933_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_285933_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro g n hg hn
    haveI : NeZero n := ⟨hn.ne'⟩
    refine ⟨ZMod n × ZMod n, inferInstance, FreeGroup.lift (gens g n), ?_, ?_, ?_⟩
    · simp [ZMod.card, sq]
    · intro x y
      refine ⟨loop g ^ (x.2 - y.2).val * FreeGroup.of (⟨0, hg⟩, false) ^ (y.1 - x.1).val, ?_⟩
      have h0 : FreeGroup.lift (gens g n) (FreeGroup.of (⟨0, hg⟩, false)) = sh n := by simp [gens]
      rw [map_mul, map_pow, map_pow, loop_gens g n hg, h0, Equiv.Perm.mul_apply, sh_pow, co_pow]
      ext <;> simp
    · intro x
      rw [loop_gens g n hg]
      apply Nat.dvd_antisymm
      · apply Function.IsPeriodicPt.minimalPeriod_dvd
        rw [Function.IsPeriodicPt, Function.IsFixedPt, iter]
        simp
      · have h := Function.iterate_minimalPeriod (f := ⇑⁅sh n, tw n⁆) (x := x)
        rw [iter] at h
        have h2 := congrArg Prod.snd h
        simp only [sub_eq_self] at h2
        exact (ZMod.natCast_eq_zero_iff _ _).1 h2
  · intro g Q _ φ
    constructor
    · intro h
      refine ⟨QuotientGroup.lift _ φ ?_, ?_⟩
      · change Subgroup.normalClosure {loop g} ≤ φ.ker
        apply Subgroup.normalClosure_le_normal
        simpa using h
      · ext x; simp
    · rintro ⟨ψ, rfl⟩
      have : (QuotientGroup.mk' (Subgroup.normalClosure {loop g})) (loop g) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure rfl)
      rw [MonoidHom.comp_apply, this, map_one]
  · intro g Q _ φ
    rw [loop_map]
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    simp [commutatorElement_def]
