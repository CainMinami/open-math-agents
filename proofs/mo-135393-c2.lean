import OMAStatements.S_mo_135393_c2
import Mathlib

namespace Pf135393
open OMA.S_mo_135393_c2 Set unitInterval Polynomial

/-- The curve `t ↦ (t, t², t², …)`. -/
private def z (t : I) : Q := fun n => if n = 0 then t else t * t

/-- The segment from `p` to `q` in the cube. -/
private noncomputable def seg (p q : Q) (r : I) : Q := fun n =>
  ⟨(1 - r.1) * (p n).1 + r.1 * (q n).1, by
    have h := r.2; have hp := (p n).2; have hq := (q n).2
    constructor
    · have := mul_nonneg (sub_nonneg.2 h.2) hp.1
      have := mul_nonneg h.1 hq.1
      linarith
    · nlinarith [mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.2 h.2),
        mul_le_mul_of_nonneg_left hq.2 h.1]⟩

private lemma seg_cont (p q : Q) : Continuous (seg p q) := by
  refine continuous_pi fun n => Continuous.subtype_mk ?_ _
  fun_prop

private lemma fin (p s : Q) (h : s ≠ p) : {t : I | ∃ r : I, seg p (z t) r = s}.Finite := by
  set d0 : ℝ := (s 0).1 - (p 0).1
  set d1 : ℝ := (s 1).1 - (p 1).1
  have key : ∀ t : I, (∃ r : I, seg p (z t) r = s) →
      ∃ r : ℝ, r ≠ 0 ∧ d0 = r * (t.1 - (p 0).1) ∧ d1 = r * (t.1 ^ 2 - (p 1).1) := by
    rintro t ⟨r, hr⟩
    refine ⟨r.1, ?_, ?_, ?_⟩
    · intro h0
      apply h
      rw [← hr]
      funext n
      apply Subtype.ext
      simp [seg, h0]
    · have := congrArg Subtype.val (congrFun hr 0)
      simp only [seg, z, if_true] at this
      simp only [d0]; linarith
    · have := congrArg Subtype.val (congrFun hr 1)
      simp only [seg, z, one_ne_zero, if_false, Set.Icc.coe_mul] at this
      simp only [d1]; linarith
  let P : ℝ[X] := C d0 * X ^ 2 + C (-d1) * X + C (d1 * (p 0).1 - d0 * (p 1).1)
  by_cases h0 : d0 = 0
  · refine (finite_singleton (p 0)).subset fun t ht => ?_
    obtain ⟨r, hr, e, -⟩ := key t ht
    rw [h0] at e
    have := (mul_eq_zero.1 e.symm).resolve_left hr
    exact Subtype.ext (sub_eq_zero.1 this)
  · have hP : P ≠ 0 := fun hc => h0 (by
      have := congrArg (fun q => Polynomial.coeff q 2) hc
      simpa [P, coeff_X, coeff_C] using this)
    refine Set.Finite.of_finite_image ((P.roots.toFinset.finite_toSet).subset ?_)
      (Subtype.val_injective.injOn)
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨r, hr, e0, e1⟩ := key t ht
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def, P, eval_add,
      eval_mul, eval_C, eval_pow, eval_X]
    rw [e0, e1]; ring

private lemma small (S : Set Q) (hS : Cardinal.mk S < Cardinal.continuum) (p : Q) (hp : p ∉ S) :
    Cardinal.mk {t : I | ∃ r : I, seg p (z t) r ∈ S} < Cardinal.continuum := by
  have hsub : {t : I | ∃ r : I, seg p (z t) r ∈ S} ⊆
      ⋃ s : S, {t : I | ∃ r : I, seg p (z t) r = s.1} := by
    rintro t ⟨r, hr⟩
    exact mem_iUnion.2 ⟨⟨_, hr⟩, r, rfl⟩
  refine (Cardinal.mk_le_mk_of_subset hsub).trans_lt ?_
  refine (Cardinal.mk_iUnion_le _).trans_lt ?_
  refine Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hS ?_
  refine lt_of_le_of_lt (ciSup_le' fun s => ?_) Cardinal.aleph0_lt_continuum
  have hne : s.1 ≠ p := fun h => hp (h ▸ s.2)
  exact (Cardinal.lt_aleph0_iff_set_finite.2 (fin p s.1 hne)).le

private lemma joined (S : Set Q) (p t : Q) (h : ∀ r, seg p t r ∈ Sᶜ) : JoinedIn Sᶜ p t := by
  refine ⟨⟨⟨seg p t, seg_cont p t⟩, ?_, ?_⟩, h⟩
  · funext n; apply Subtype.ext; simp [seg]
  · funext n; apply Subtype.ext; simp [seg]

private lemma exists_good (S : Set Q) (hS : Cardinal.mk S < Cardinal.continuum) (p q : Q)
    (hp : p ∉ S) (hq : q ∉ S) : ∃ t : I, (∀ r, seg p (z t) r ∈ Sᶜ) ∧ ∀ r, seg q (z t) r ∈ Sᶜ := by
  by_contra hc
  push Not at hc
  have hu : (univ : Set I) ⊆ {t : I | ∃ r : I, seg p (z t) r ∈ S} ∪
      {t : I | ∃ r : I, seg q (z t) r ∈ S} := by
    intro t _
    by_cases h : ∀ r, seg p (z t) r ∈ Sᶜ
    · obtain ⟨r, hr⟩ := hc t h
      exact Or.inr ⟨r, by simpa using hr⟩
    · push Not at h
      obtain ⟨r, hr⟩ := h
      exact Or.inl ⟨r, by simpa using hr⟩
  have h1 := (Cardinal.mk_le_mk_of_subset hu).trans (Cardinal.mk_union_le _ _)
  have h2 := Cardinal.add_lt_of_lt Cardinal.aleph0_le_continuum (small S hS p hp) (small S hS q hq)
  have h3 : Cardinal.mk (univ : Set I) = Cardinal.continuum := by
    rw [Cardinal.mk_univ]
    exact Cardinal.mk_Icc_real zero_lt_one
  rw [h3] at h1
  exact absurd h1 (not_le.2 h2)

private lemma cardQ : Cardinal.mk Q = Cardinal.continuum := by
  have : Cardinal.mk I = Cardinal.continuum := Cardinal.mk_Icc_real zero_lt_one
  simp [Q, this]

private lemma compl (S : Set Q) (hS : Cardinal.mk S < Cardinal.continuum) : IsPathConnected Sᶜ := by
  have hne : (Sᶜ).Nonempty := by
    by_contra hc
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hc
    rw [hc, Cardinal.mk_univ, cardQ] at hS
    exact lt_irrefl _ hS
  obtain ⟨p, hp⟩ := hne
  refine ⟨p, hp, fun {q} hq => ?_⟩
  obtain ⟨t, h1, h2⟩ := exists_good S hS p q hp hq
  exact (joined S p _ h1).trans (joined S q _ h2).symm

private noncomputable def half : I := ⟨1 / 2, by norm_num, by norm_num⟩

private noncomputable def slice (x : Q) : Q := fun n => Nat.casesOn n half x

private lemma slice_emb : Topology.IsEmbedding slice := by
  refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
  · refine continuous_pi fun n => ?_
    cases n with
    | zero => exact continuous_const
    | succ n => exact continuous_apply n
  · intro x y h
    funext n
    exact congrFun h (n + 1)

private lemma slice_range (x : Q) : x ∈ (range slice)ᶜ ↔ x 0 ≠ half := by
  rw [mem_compl_iff, not_iff_not]
  constructor
  · rintro ⟨y, rfl⟩; rfl
  · intro h
    refine ⟨fun n => x (n + 1), ?_⟩
    funext n
    cases n with
    | zero => exact h.symm
    | succ n => rfl

private lemma slice_sep : ¬ IsConnected (range slice)ᶜ := by
  intro h
  have h1 := h.isPreconnected.image (fun x : Q => x 0) (continuous_apply 0).continuousOn
  have h0 : (0 : I) ∈ (fun x : Q => x 0) '' (range slice)ᶜ := by
    refine ⟨fun _ => 0, (slice_range _).2 fun h => ?_, rfl⟩
    have := congrArg Subtype.val h; norm_num [half] at this
  have h1' : (1 : I) ∈ (fun x : Q => x 0) '' (range slice)ᶜ := by
    refine ⟨fun _ => 1, (slice_range _).2 fun h => ?_, rfl⟩
    have := congrArg Subtype.val h; norm_num [half] at this
  obtain ⟨x, hx, hx'⟩ := h1.Icc_subset h0 h1' ⟨unitInterval.nonneg' (t := half), unitInterval.le_one' (t := half)⟩
  exact (slice_range x).1 hx hx'

end Pf135393

theorem OMA.solution : type_of% @OMA.S_mo_135393_c2.main :=
  ⟨fun _ _ hX e _ => Pf135393.compl (Set.range e) (Cardinal.mk_range_le.trans_lt hX),
    Pf135393.cardQ, Pf135393.slice, Pf135393.slice_emb, Pf135393.slice_sep⟩
