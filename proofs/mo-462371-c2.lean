import OMAStatements.S_mo_462371_c2
import Mathlib

namespace T6H462371

open OMA.S_mo_462371_c2

def Surj {K : Type} [Semiring K] {n : ℕ} (S : Submodule K (Fin n → K)) (I : Finset (Fin n)) :
    Prop := ∀ x : Fin n → K, ∃ s ∈ S, ∀ i ∈ I, s i = x i

def Inj {K : Type} [Semiring K] {n : ℕ} (S : Submodule K (Fin n → K)) (I : Finset (Fin n)) :
    Prop := ∀ s ∈ S, (∀ i ∈ I, s i = 0) → s = 0

section coord

variable {K : Type} [Field K] {n : ℕ} (S : Submodule K (Fin n → K))

lemma exists_coord : ∃ I : Finset (Fin n), Surj S I ∧ Inj S I := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter (fun I : Finset (Fin n) => Surj S I)) Finset.card
    ⟨∅, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x
      exact ⟨0, S.zero_mem, by simp⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI hmax
  refine ⟨I, hI, ?_⟩
  intro s hs hsI
  by_contra hne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hj' : s j ≠ 0 := hj
  have hjI : j ∉ I := fun h => hj' (hsI j h)
  have hsurj : Surj S (insert j I) := by
    intro x
    obtain ⟨t, ht, htI⟩ := hI x
    refine ⟨t + ((x j - t j) / s j) • s, S.add_mem ht (S.smul_mem _ hs), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · simp [htI i hi, hsI i hi]
  have := hmax _ hsurj
  rw [Finset.card_insert_of_notMem hjI] at this
  omega

lemma finrank_eq (I : Finset (Fin n)) (h1 : Surj S I) (h2 : Inj S I) :
    I.card = Module.finrank K S := by
  classical
  let f : S →ₗ[K] (I → K) :=
    { toFun := fun s i => s.1 i, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  have hb : Function.Bijective f := by
    constructor
    · intro a b hab
      have : a.1 - b.1 = 0 := h2 _ (S.sub_mem a.2 b.2) (fun i hi => by
        have := congrFun hab ⟨i, hi⟩
        simp only [f, LinearMap.coe_mk, AddHom.coe_mk] at this
        simp [this])
      exact Subtype.ext (sub_eq_zero.1 this)
    · intro x
      obtain ⟨s, hs, hsI⟩ := h1 (fun a => if h : a ∈ I then x ⟨a, h⟩ else 0)
      exact ⟨⟨s, hs⟩, funext fun i => by simp [f, hsI i.1 i.2]⟩
  have := (LinearEquiv.ofBijective f hb).finrank_eq
  rw [this, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

end coord

section lat

variable {R : Type} [CommRing R] (P : Ideal R) [P.IsMaximal] {n : ℕ}
  (S : Submodule (R ⧸ P) (Fin n → R ⧸ P)) (I : Finset (Fin n))

lemma decomp (h1 : Surj S I) (h2 : Inj S I) :
    ∃ b : I → (Fin n → R ⧸ P), (∀ i, b i ∈ S) ∧ (∀ i : I, ∀ a ∈ I, b i a = (Pi.single i.1 (1 : R ⧸ P) : Fin n → R ⧸ P) a) ∧
      ∀ s ∈ S, s = ∑ i : I, s i • b i := by
  classical
  choose b hbS hbI using fun i : I => h1 (Pi.single i.1 1)
  refine ⟨b, hbS, hbI, fun s hs => ?_⟩
  have hsum : (∑ i : I, s i • b i) ∈ S := S.sum_mem fun i _ => S.smul_mem _ (hbS i)
  have h := h2 _ (S.sub_mem hs hsum) (fun a ha => by
    rw [Pi.sub_apply, Finset.sum_apply, Finset.sum_eq_single ⟨a, ha⟩]
    · simp [hbI ⟨a, ha⟩ a ha]
    · intro i _ hi
      rw [Pi.smul_apply, hbI i a ha, Pi.single_apply, if_neg, smul_zero]
      intro h; exact hi (Subtype.ext h.symm)
    · simp)
  exact (sub_eq_zero.1 h)

lemma sum_single (c : I → R ⧸ P) (b : I → (Fin n → R ⧸ P))
    (hbI : ∀ i : I, ∀ a ∈ I, b i a = (Pi.single i.1 (1 : R ⧸ P) : Fin n → R ⧸ P) a) (a : Fin n) (ha : a ∈ I) :
    ∑ i : I, c i * b i a = c ⟨a, ha⟩ := by
  classical
  rw [Finset.sum_eq_single ⟨a, ha⟩]
  · rw [hbI _ a ha]; simp
  · intro i _ hi
    rw [hbI i a ha, Pi.single_apply, if_neg, mul_zero]
    intro h; exact hi (Subtype.ext h.symm)
  · simp

theorem iso (h1 : Surj S I) (h2 : Inj S I) :
    Nonempty (Lam P S ≃ₗ[R] ((I → R) × ((Iᶜ : Finset (Fin n)) → P))) := by
  classical
  obtain ⟨b, hbS, hbI, hdec⟩ := decomp P S I h1 h2
  choose A hA using fun (a : Fin n) (i : I) => Ideal.Quotient.mk_surjective (I := P) (b i a)
  have key : ∀ v : Fin n → R, red P n v ∈ S → ∀ a,
      Ideal.Quotient.mk P (v a) =
        ∑ i : I, Ideal.Quotient.mk P (A a i) * Ideal.Quotient.mk P (v i) := by
    intro v hv a
    have := congrFun (hdec _ hv) a
    rw [Finset.sum_apply] at this
    change Ideal.Quotient.mk P (v a) = _ at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hA a i, Pi.smul_apply, smul_eq_mul, mul_comm]
    rfl
  have memP : ∀ v : Lam P S, ∀ j : (Iᶜ : Finset (Fin n)),
      v.1 j.1 - ∑ i : I, A j.1 i * v.1 i.1 ∈ P := by
    intro v j
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, key v.1 v.2 j.1]
    simp
  let G : (I → R) × ((Iᶜ : Finset (Fin n)) → P) → (Fin n → R) := fun xp a =>
    if h : a ∈ I then xp.1 ⟨a, h⟩
    else (xp.2 ⟨a, Finset.mem_compl.2 h⟩ : R) + ∑ i : I, A a i * xp.1 i
  have Gi : ∀ xp (i : I), G xp i.1 = xp.1 i := fun xp i => by simp [G]
  have Gj : ∀ xp (j : (Iᶜ : Finset (Fin n))),
      G xp j.1 = (xp.2 j : R) + ∑ i : I, A j.1 i * xp.1 i := fun xp j => by
    have : j.1 ∉ I := Finset.mem_compl.1 j.2
    simp [G, this]
  have Gmem : ∀ xp, G xp ∈ Lam P S := by
    intro xp
    have : red P n (G xp) = ∑ i : I, Ideal.Quotient.mk P (xp.1 i) • b i := by
      funext a
      rw [Finset.sum_apply]
      change Ideal.Quotient.mk P (G xp a) = _
      simp only [Pi.smul_apply, smul_eq_mul]
      by_cases ha : a ∈ I
      · rw [Gi xp ⟨a, ha⟩, sum_single P I _ b hbI a ha]
      · have hj := Gj xp ⟨a, Finset.mem_compl.2 ha⟩
        simp only at hj
        rw [hj, map_add, Ideal.Quotient.eq_zero_iff_mem.2 (xp.2 _).2, zero_add, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, hA a i, mul_comm]
    change red P n (G xp) ∈ S
    rw [this]
    exact S.sum_mem fun i _ => S.smul_mem _ (hbS i)
  refine ⟨{
    toFun := fun v => (fun i => v.1 i.1, fun j => ⟨v.1 j.1 - ∑ i : I, A j.1 i * v.1 i.1, memP v j⟩)
    map_add' := fun v w => by
      refine Prod.ext (funext fun i => rfl) (funext fun j => Subtype.ext ?_)
      simp only [Submodule.coe_add, Pi.add_apply, Prod.snd_add, Submodule.coe_add,
        mul_add, Finset.sum_add_distrib]
      ring
    map_smul' := fun r v => by
      refine Prod.ext (funext fun i => rfl) (funext fun j => Subtype.ext ?_)
      change r * v.1 j.1 - ∑ i : I, A j.1 i * (r * v.1 i.1) =
        r * (v.1 j.1 - ∑ i : I, A j.1 i * v.1 i.1)
      rw [mul_sub, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    invFun := fun xp => ⟨G xp, Gmem xp⟩
    left_inv := fun v => by
      apply Subtype.ext
      funext a
      change G _ a = v.1 a
      by_cases ha : a ∈ I
      · exact Gi _ ⟨a, ha⟩
      · have hj := Gj (fun i => v.1 i.1, fun j => ⟨v.1 j.1 - ∑ i : I, A j.1 i * v.1 i.1, memP v j⟩)
          ⟨a, Finset.mem_compl.2 ha⟩
        simp only at hj
        rw [hj]
        ring
    right_inv := fun xp => by
      refine Prod.ext (funext fun i => Gi xp i) (funext fun j => Subtype.ext ?_)
      simp only
      rw [Gj xp j]
      simp only [Gi]
      ring }⟩

end lat

end T6H462371

theorem OMA.solution : type_of% @OMA.S_mo_462371_c2.main := by
  intro R _ P _ n S
  let _ := Ideal.Quotient.field P
  obtain ⟨I, h1, h2⟩ := T6H462371.exists_coord (K := R ⧸ P) S
  exact ⟨I, T6H462371.finrank_eq (K := R ⧸ P) S I h1 h2, T6H462371.iso P S I h1 h2⟩
