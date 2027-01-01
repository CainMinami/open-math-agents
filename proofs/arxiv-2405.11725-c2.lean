import OMAStatements.S_arxiv_2405_11725_c2
import Mathlib

namespace PfGT
open OMA.S_arxiv_2405_11725_c2

lemma act_apply (n : ℕ) (u : (ZMod (4 * n))ˣ) (x : Multiplicative (ZMod n)) :
    Multiplicative.toAdd (act n u x) =
      ((ZMod.unitsMap (Dvd.intro_left 4 rfl : n ∣ 4 * n) u : (ZMod n)ˣ) : ZMod n) * Multiplicative.toAdd x := rfl

lemma left_mul {n : ℕ} (x y : GTn n) : Multiplicative.toAdd (x * y).left = Multiplicative.toAdd x.left +
      ((ZMod.unitsMap (Dvd.intro_left 4 rfl : n ∣ 4 * n) x.right : (ZMod n)ˣ) : ZMod n) *
        Multiplicative.toAdd y.left := rfl

/-- The translations contained in the image. -/
def T {n : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* GTn n) : AddSubgroup ℤ where
  carrier := {z | (SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod n)) : GTn n) ∈ ρ.range}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Int.cast_add, ofAdd_add, map_mul] at ha hb ⊢
    exact ρ.range.mul_mem ha hb
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, Int.cast_neg, ofAdd_neg, map_inv] at ha ⊢
    exact ρ.range.inv_mem ha

lemma mem_T {n : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* GTn n) (z : ℤ) :
    z ∈ T ρ ↔ (SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod n)) : GTn n) ∈ ρ.range := Iff.rfl

/-- Two elements of the image with the same unit part differ by a translation in the image. -/
lemma diff_mem {n : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* GTn n) (x y : GTn n) (hx : x ∈ ρ.range) (hy : y ∈ ρ.range)
    (h : x.right = y.right) (z : ℤ)
    (hz : (z : ZMod n) = Multiplicative.toAdd x.left - Multiplicative.toAdd y.left) : z ∈ T ρ := by
  rw [mem_T]
  have : (SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod n)) : GTn n) = x * y⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      rw [left_mul, SemidirectProduct.left_inl, SemidirectProduct.right_inl, toAdd_ofAdd, map_one, Units.val_one,
        one_mul, hz, sub_add_cancel]
    · simp [h]
  rw [this]
  exact ρ.range.mul_mem hx (ρ.range.inv_mem hy)

lemma surj_of_T {n : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* GTn n)
    (hs : Function.Surjective (fun g => (ρ g).right)) (hT : (1 : ℤ) ∈ T ρ) : Function.Surjective ρ := by
  intro x
  obtain ⟨g, hg⟩ := hs x.right
  simp only at hg
  obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x.left - Multiplicative.toAdd (ρ g).left)
  have h1 : z ∈ T ρ := by
    have := (T ρ).zsmul_mem hT z
    simpa using this
  rw [mem_T] at h1
  have : x = SemidirectProduct.inl (Multiplicative.ofAdd (z : ZMod n)) * ρ g := by
    apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      rw [left_mul, SemidirectProduct.left_inl, SemidirectProduct.right_inl, toAdd_ofAdd, map_one, Units.val_one,
        one_mul, hz, sub_add_cancel]
    · simp [hg]
  rw [this]
  exact ρ.range.mul_mem h1 ⟨g, rfl⟩

lemma exists_prime {n : ℕ} {Γ : Type} [Group Γ] (ρ : Γ →* GTn n) (h1 : (1 : ℤ) ∉ T ρ) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ∀ z ∈ T ρ, (p : ℤ) ∣ z := by
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic (T ρ)
  have hm : ∀ z, z ∈ T ρ ↔ d ∣ z := by
    intro z
    rw [hd, ← AddSubgroup.zmultiples_eq_closure, Int.mem_zmultiples_iff]
  have hd1 : d.natAbs ≠ 1 := by
    intro h
    exact h1 ((hm 1).2 (Int.natAbs_dvd.1 (by rw [h]; simp)))
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
  have hpd' : (p : ℤ) ∣ d := Int.natCast_dvd.2 hpd
  refine ⟨p, hp, ?_, fun z hz => hpd'.trans ((hm z).1 hz)⟩
  have hn : ((n : ℕ) : ℤ) ∈ T ρ := by rw [mem_T]; simp
  exact Int.natCast_dvd_natCast.1 (hpd'.trans ((hm _).1 hn))

end PfGT

open OMA.S_arxiv_2405_11725_c2 PfGT in
theorem OMA.solution : type_of% @OMA.S_arxiv_2405_11725_c2.main := by
  intro n hn hodd
  constructor
  · intro Γ _ ρ hs
    constructor
    · intro hsurj p hpn hp
      obtain ⟨g, hg⟩ := hsurj (SemidirectProduct.inl (Multiplicative.ofAdd 1))
      obtain ⟨h, hh⟩ := hsurj (SemidirectProduct.inr (-1))
      refine ⟨g, h, ?_⟩
      have h2 : p ≠ 2 := by
        rintro rfl
        have := hodd.of_dvd_nat hpn
        exact absurd this (by decide)
      have e1 : transl hpn (ρ (g * h)) = 1 := by
        rw [transl, map_mul, left_mul, hg, hh]; simp [ZMod.unitsMap, -ZMod.castHom_apply]
      have e2 : transl hpn (ρ (h * g)) = -1 := by
        rw [transl, map_mul, left_mul, hg, hh]; simp [ZMod.unitsMap, -ZMod.castHom_apply]
      rw [e1, e2]
      haveI := Fact.mk hp
      haveI : Fact (2 < p) := ⟨lt_of_le_of_ne hp.two_le (Ne.symm h2)⟩
      exact (ZMod.neg_one_ne_one).symm
    · intro h
      apply surj_of_T ρ hs
      by_contra h1
      obtain ⟨p, hp, hpn, hT⟩ := exists_prime ρ h1
      obtain ⟨g, k, hgk⟩ := h p hpn hp
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective
        (Multiplicative.toAdd (ρ (g * k)).left - Multiplicative.toAdd (ρ (k * g)).left)
      have hz1 := diff_mem ρ (ρ (g * k)) (ρ (k * g)) ⟨_, rfl⟩ ⟨_, rfl⟩ (by simp [mul_comm]) z hz
      have hz2 : ((z : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z p).2 (hT z hz1)
      apply hgk
      rw [← sub_eq_zero, transl, transl, ← map_sub, ← hz, map_intCast, hz2]
  · refine ⟨SemidirectProduct.inr, fun u => ⟨u, by simp⟩, by simp, ?_⟩
    intro h
    obtain ⟨u, hu⟩ := h (SemidirectProduct.inl (Multiplicative.ofAdd 1))
    have : Fact (1 < n) := ⟨by omega⟩
    have h1 : Multiplicative.toAdd (SemidirectProduct.inr u : GTn n).left =
        Multiplicative.toAdd (SemidirectProduct.inl (Multiplicative.ofAdd 1) : GTn n).left := by rw [hu]
    rw [SemidirectProduct.left_inr, SemidirectProduct.left_inl, toAdd_one, toAdd_ofAdd] at h1
    exact zero_ne_one h1
