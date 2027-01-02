import OMAStatements.S_mo_145183_c2
import Mathlib

namespace Pf145183
open IsDedekindDomain OMA.S_mo_145183_c2

section
variable {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B] [Module.Finite A B]

lemma push_single (P : HeightOneSpectrum B) (n : ℤ) :
    push A B (Finsupp.single P n) = Finsupp.single (im A B P) (n * deg A B P) := by
  simp [push]

open Classical in
lemma push_apply (z : Cyc B) (p : HeightOneSpectrum A) :
    push A B z p = (z.filter fun P => im A B P = p).sum fun P n => n * (deg A B P : ℤ) := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.filter_zero (fun P => im A B P = p)]; rfl
  | add f g hf hg =>
    rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.filter_add, Finsupp.sum_add_index']
    · simp
    · intros; ring
  | single P n =>
    rw [push_single]
    by_cases h : im A B P = p
    · rw [Finsupp.filter_single_of_pos (fun P => im A B P = p) h]; simp [h]
    · rw [Finsupp.filter_single_of_neg (fun P => im A B P = p) h]; simp [h]

lemma push_fibre {z : Cyc B} (hz : z ∈ fibreZero A B) : push A B z = 0 := by
  classical
  obtain ⟨⟨p, hp⟩, h0⟩ := hz
  ext q
  rw [push_apply]
  by_cases hq : p = q
  · subst hq
    rw [(Finsupp.filter_eq_self_iff _ _).2 fun P hP => hp P (by simpa using hP)]
    simpa using h0
  · rw [(Finsupp.filter_eq_zero_iff _ _).2]
    · simp
    · intro P hP
      by_contra hne
      exact hq ((hp P (by simpa using hne)).symm.trans hP)

lemma ker_push {z : Cyc B} (hz : push A B z = 0) : z ∈ AddSubgroup.closure (fibreZero A B) := by
  classical
  have h1 : z = ∑ p ∈ z.support.image (im A B), z.filter fun P => im A B P = p := by
    ext P
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.filter_apply]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (Finset.mem_image_of_mem _ (by simpa using hne))
  rw [h1]
  refine sum_mem fun p _ => AddSubgroup.subset_closure ⟨⟨p, fun P hP => ?_⟩, ?_⟩
  · simp at hP; first | exact hP.1 | exact hP.2
  · rw [← push_apply, hz]; rfl

lemma fibre_diff (h1 : ∀ P, deg A B P = 1) {z : Cyc B} (hz : z ∈ fibreZero A B) :
    z ∈ AddSubgroup.closure (differences A B) := by
  obtain ⟨⟨p, hp⟩, h0⟩ := hz
  simp only [h1, Nat.cast_one, mul_one] at h0
  rcases z.support.eq_empty_or_nonempty with he | ⟨P0, hP0⟩
  · rw [Finsupp.support_eq_empty.1 he]; exact zero_mem _
  · have h2 : z = ∑ P ∈ z.support, z P • (Finsupp.single P (1:ℤ) - Finsupp.single P0 1) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have h0' : ∑ P ∈ z.support, z P = 0 := h0
      rw [h0', zero_smul, sub_zero]
      conv_lhs => rw [← Finsupp.sum_single z]
      simp [Finsupp.sum]
    rw [h2]
    refine sum_mem fun P hP => zsmul_mem (AddSubgroup.subset_closure ?_) _
    exact ⟨P, P0, by rw [hp P hP, hp P0 hP0], rfl⟩

lemma diff_push (h1 : ∀ P, deg A B P = 1) {z : Cyc B} (hz : z ∈ differences A B) :
    push A B z = 0 := by
  obtain ⟨P, Q, h, rfl⟩ := hz
  rw [map_sub, push_single, push_single, h, h1, h1, sub_self]

variable [IsDedekindDomain B]

lemma exists_div {b : B} (hb : b ≠ 0) : ∃ D : Cyc B, IsDiv b D := by
  have hI : Ideal.span {b} ≠ 0 := by simpa using hb
  refine ⟨Finsupp.ofSupportFinite (fun P => (multiplicity P.asIdeal (Ideal.span {b}) : ℤ)) ?_,
    fun P => rfl⟩
  refine (Ideal.finite_factors hI).subset fun P hP => ?_
  by_contra hnd
  apply hP
  simpa using multiplicity_eq_zero.2 hnd

lemma div_mul {b c : B} (hb : b ≠ 0) (hc : c ≠ 0) {D E F : Cyc B} (hD : IsDiv b D)
    (hE : IsDiv c E) (hF : IsDiv (b * c) F) : F = D + E := by
  ext P
  rw [Finsupp.add_apply, hD P, hE P, hF P, ← Ideal.span_singleton_mul_span_singleton]
  have hp : Prime P.asIdeal := P.prime
  rw [multiplicity_mul hp]
  · push_cast; rfl
  · apply FiniteMultiplicity.of_prime_left hp
    exact mul_ne_zero (by simpa using hb) (by simpa using hc)

lemma up_eq (hinj : Function.Injective (algebraMap A B))
    (hf : ∀ b : B, ∃ s a : A, s ≠ 0 ∧ algebraMap A B s * b = algebraMap A B a) :
    relUp B = AddSubgroup.closure {D | ∃ a : A, a ≠ 0 ∧ IsDiv (algebraMap A B a) D} := by
  have hne : ∀ {a : A}, a ≠ 0 → algebraMap A B a ≠ 0 := fun h => by
    rwa [Ne, map_eq_zero_iff _ hinj]
  apply le_antisymm
  · rw [relUp, AddSubgroup.closure_le]
    rintro D ⟨b, hb, hD⟩
    obtain ⟨s, a, hs, hsa⟩ := hf b
    have ha : a ≠ 0 := by
      rintro rfl
      rw [map_zero] at hsa
      exact mul_ne_zero (hne hs) hb hsa
    obtain ⟨E, hE⟩ := exists_div (hne hs)
    obtain ⟨F, hF⟩ := exists_div (hne ha)
    have h := div_mul (hne hs) hb hE hD (hsa ▸ hF)
    have : D = F - E := by rw [h]; abel
    rw [this]
    exact sub_mem (AddSubgroup.subset_closure ⟨a, ha, hF⟩) (AddSubgroup.subset_closure ⟨s, hs, hE⟩)
  · exact AddSubgroup.closure_mono fun D ⟨a, ha, hD⟩ => ⟨_, hne ha, hD⟩

lemma down_eq (hinj : Function.Injective (algebraMap A B))
    (hf : ∀ b : B, ∃ s a : A, s ≠ 0 ∧ algebraMap A B s * b = algebraMap A B a) :
    relDown A B = (relUp B).map (push A B) := by
  rw [up_eq hinj hf, AddMonoidHom.map_closure, relDown]
  congr 1
  ext E
  constructor
  · rintro ⟨a, D, ha, hD, rfl⟩; exact ⟨D, ⟨a, ha, hD⟩, rfl⟩
  · rintro ⟨D, ⟨a, ha, hD⟩, rfl⟩; exact ⟨a, D, ha, hD, rfl⟩

lemma deg_one (k : Type) [Field k] [IsAlgClosed k] [Algebra k A] [Algebra.FiniteType k A]
    (P : HeightOneSpectrum B) : deg A B P = 1 := by
  letI : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType A B := inferInstance
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  haveI := P.isMaximal
  letI : Field (B ⧸ P.asIdeal) := Ideal.Quotient.field _
  haveI : Module.Finite k (B ⧸ P.asIdeal) := finite_of_finite_type_of_isJacobsonRing k _
  have hs : Function.Surjective (algebraMap k (B ⧸ P.asIdeal)) :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral).2
  haveI : (P.asIdeal.under A).IsMaximal := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P.asIdeal
  letI : Field (A ⧸ P.asIdeal.under A) := Ideal.Quotient.field _
  have hs' : Function.Surjective (algebraMap (A ⧸ P.asIdeal.under A) (B ⧸ P.asIdeal)) := by
    intro y
    obtain ⟨c, hc⟩ := hs y
    exact ⟨Ideal.Quotient.mk _ (algebraMap k A c), hc⟩
  refine finrank_eq_one_iff'.2 ⟨1, one_ne_zero, fun w => ?_⟩
  obtain ⟨c, hc⟩ := hs' w
  exact ⟨c, by rw [Algebra.smul_def, mul_one, hc]⟩

lemma kerlem {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (U : AddSubgroup G)
    (D : AddSubgroup H) (hD : D = U.map f) (h : U ≤ D.comap f) (S : Set G)
    (h1 : ∀ z ∈ S, f z = 0) (h2 : ∀ z, f z = 0 → z ∈ AddSubgroup.closure S) :
    (QuotientAddGroup.map U D f h).ker = AddSubgroup.closure (QuotientAddGroup.mk' U '' S) := by
  rw [← AddMonoidHom.map_closure]
  ext x
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective U x
  constructor
  · intro hx
    have hx' : f z ∈ D := (QuotientAddGroup.eq_zero_iff _).1 hx
    rw [hD] at hx'
    obtain ⟨u, hu, huz⟩ := hx'
    refine ⟨z - u, h2 _ (by rw [map_sub, huz, sub_self]), ?_⟩
    rw [map_sub, sub_eq_self]
    exact (QuotientAddGroup.eq_zero_iff _).2 hu
  · rintro ⟨w, hw, hwz⟩
    rw [← hwz]
    have : f w = 0 := (AddSubgroup.closure_le (K := f.ker)).2 h1 hw
    change QuotientAddGroup.mk' D (f w) = 0
    rw [this, map_zero]

end
end Pf145183

open Pf145183 OMA.S_mo_145183_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_145183_c2.main := by
  intro A B _ _ _ _ _ _ hinj hf
  have hd := down_eq hinj hf
  refine ⟨⟨?_, ?_, fun h1 => ?_⟩, fun k _ _ _ _ P => deg_one k P⟩
  · rw [hd]; exact AddSubgroup.le_comap_map _ _
  · exact kerlem _ _ _ hd _ _ (fun z hz => push_fibre hz) fun z hz => ker_push hz
  · refine kerlem _ _ _ hd _ _ (fun z hz => diff_push h1 hz) fun z hz => ?_
    exact (AddSubgroup.closure_le _).2 (fun w hw => fibre_diff h1 hw) (ker_push hz)
