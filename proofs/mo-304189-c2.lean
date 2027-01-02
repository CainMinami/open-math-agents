import OMAStatements.S_mo_304189_c2

open Polynomial OMA.S_mo_304189_c2

namespace Reduction304189

variable {k : Type} [Field k]

private noncomputable abbrev A (f g : k[X]) := Algebra.adjoin k ({f, g} : Set k[X])

private lemma const_mem (S : Subalgebra k k[X]) (a : k) : C a ∈ S :=
  S.algebraMap_mem a

private lemma pair_le {f g : k[X]} {S : Subalgebra k k[X]} (hf : f ∈ S) (hg : g ∈ S) :
    A f g ≤ S := by
  apply Algebra.adjoin_le
  rintro x (rfl | hx)
  · exact hf
  · simp only [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ hg

private lemma shear (f g : k[X]) (c : k) (n : ℕ) :
    A (f - C c * g ^ n) g = A f g := by
  apply le_antisymm
  · have hf : f ∈ A f g := Algebra.subset_adjoin (by simp)
    have hg : g ∈ A f g := Algebra.subset_adjoin (by simp)
    exact pair_le (sub_mem hf (mul_mem (const_mem _ _) (pow_mem hg n))) hg
  · let S := A (f - C c * g ^ n) g
    have hf : f - C c * g ^ n ∈ S := Algebra.subset_adjoin (by simp)
    have hg : g ∈ S := Algebra.subset_adjoin (by simp)
    apply pair_le _ hg
    simpa using add_mem hf (mul_mem (const_mem S c) (pow_mem hg n))

private lemma cancel {f g : k[X]} (hf : 0 < f.natDegree) (hg : 0 < g.natDegree)
    (hd : g.natDegree ∣ f.natDegree) :
    ∃ (c : k) (n : ℕ), (f - C c * g ^ n).natDegree < f.natDegree := by
  obtain ⟨n, hn⟩ := hd
  have hf' := ne_zero_of_natDegree_gt hf
  have hg' := pow_ne_zero n (ne_zero_of_natDegree_gt hg)
  have hl : (g ^ n).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hg'
  let c := f.leadingCoeff / (g ^ n).leadingCoeff
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hf') hl
  refine ⟨c, n, ?_⟩
  by_cases he : f - C c * g ^ n = 0
  · simpa [he] using hf
  apply natDegree_lt_natDegree he
  apply degree_sub_lt_left _ hf'
  · rw [leadingCoeff_mul, leadingCoeff_C, div_mul_cancel₀ _ hl]
  · rw [degree_eq_natDegree hf', degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hc) hg'),
        natDegree_C_mul hc, natDegree_pow, hn, mul_comm]

private lemma endpoint {f g : k[X]} (hg : g.natDegree = 0)
    {p q : k[X]} (hp : p ∈ A f g) (hq : q ∈ A f g) (hne : q ≠ 0)
    (he : X * q = p) : A f g = ⊤ := by
  have hf : f ∈ A f g := Algebra.subset_adjoin (by simp)
  have hle : A f g ≤ Algebra.adjoin k ({f} : Set k[X]) := by
    apply pair_le (Algebra.subset_adjoin (by simp))
    rw [eq_C_of_natDegree_eq_zero hg]
    exact const_mem _ _
  have dvd : ∀ r ∈ A f g, f.natDegree ∣ r.natDegree := by
    intro r hr
    have h := hle hr
    rw [Algebra.adjoin_singleton_eq_range_aeval] at h
    obtain ⟨s, rfl⟩ := h
    change f.natDegree ∣ (s.comp f).natDegree
    rw [natDegree_comp]
    exact dvd_mul_left _ _
  have dp := dvd p hp
  rw [← he, natDegree_mul X_ne_zero hne, natDegree_X] at dp
  have hone := Nat.eq_one_of_dvd_one ((Nat.dvd_add_iff_left (dvd q hq)).mpr dp)
  obtain ⟨a, ha, b, hb⟩ := natDegree_eq_one.mp hone
  apply top_unique
  rw [← Polynomial.adjoin_X]
  apply Algebra.adjoin_le
  apply Set.singleton_subset_iff.mpr
  have hm := mul_mem (const_mem (A f g) a⁻¹) (sub_mem hf (const_mem (A f g) b))
  have hx : C a⁻¹ * (f - C b) = X := by
    rw [← hb, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  rw [hx] at hm
  exact hm

private lemma swap (f g : k[X]) : A f g = A g f := by
  unfold A
  rw [Set.pair_comm]

private lemma descend (N : ℕ) (f g : k[X])
    (bound : f.natDegree + g.natDegree ≤ N)
    (hd : comparable (f, g)) (h : P f g) : A f g = ⊤ := by
  induction N using Nat.strong_induction_on generalizing f g with
  | h N ih =>
    obtain ⟨⟨p, hp, q, hq, hn, he⟩, stable⟩ := h
    by_cases hg : g.natDegree = 0
    · exact endpoint hg hp hq hn he
    by_cases hf : f.natDegree = 0
    · rw [swap] at ⊢
      change p ∈ A f g at hp
      change q ∈ A f g at hq
      rw [swap] at hp hq
      exact endpoint hf hp hq hn he
    have posf := Nat.pos_of_ne_zero hf
    have posg := Nat.pos_of_ne_zero hg
    have step : ∀ a b : k[X], reduces (f, g) (a, b) →
        a.natDegree + b.natDegree < N → A a b = A f g → A f g = ⊤ := by
      intro a b hr lt hab
      rw [← hab]
      apply ih _ lt a b le_rfl (stable _ (.single hr))
      refine ⟨⟨p, ?_, q, ?_, hn, he⟩, fun v hv => stable v (.head hr hv)⟩
      · change p ∈ A a b
        rwa [hab]
      · change q ∈ A a b
        rwa [hab]
    rcases hd with hfg | hgf
    · obtain ⟨c, n, hl⟩ := cancel posg posf hfg
      apply step f (g - C c * f ^ n) ⟨posf, posg, c, n, Or.inr ⟨rfl, hl⟩⟩
      · omega
      · rw [swap, shear, swap]
    · obtain ⟨c, n, hl⟩ := cancel posf posg hgf
      apply step (f - C c * g ^ n) g ⟨posf, posg, c, n, Or.inl ⟨rfl, hl⟩⟩
      · omega
      · exact shear f g c n

end Reduction304189

theorem OMA.solution : type_of% @OMA.S_mo_304189_c2.main := by
  intro k _ _ f g hd h
  exact Reduction304189.descend _ f g le_rfl hd h
