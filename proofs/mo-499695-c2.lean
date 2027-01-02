import OMAStatements.S_mo_499695_c2
import Mathlib

namespace P499695
open Cardinal OMA.S_mo_499695_c2

private lemma le_trans' {f g h : ℕ → ℕ} (h1 : Le f g) (h2 : Le g h) : Le f h := by
  refine (h1.union h2).subset fun n hn => ?_
  by_contra hc
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hn
  omega

private lemma not_self (f : ℕ → ℕ) : ¬ Le (fun n => f n + 1) f := by
  intro h
  refine Set.infinite_univ (h.subset fun n _ => ?_)
  simp

private lemma b_spec : ∃ X : Set (ℕ → ℕ), (¬ ∃ f, ∀ g ∈ X, Le g f) ∧ #X = b :=
  csInf_mem (s := {k | ∃ X : Set (ℕ → ℕ), (¬ ∃ f, ∀ g ∈ X, Le g f) ∧ #X = k})
    ⟨_, Set.univ, fun ⟨f, hf⟩ => not_self f (hf _ trivial), rfl⟩

private lemma d_spec : ∃ D : Set (ℕ → ℕ), (∀ g, ∃ f ∈ D, Le g f) ∧ #D = d :=
  csInf_mem (s := {k | ∃ D : Set (ℕ → ℕ), (∀ g, ∃ f ∈ D, Le g f) ∧ #D = k})
    ⟨_, Set.univ, fun g => ⟨g, trivial, by simp [Le]⟩, rfl⟩

private lemma bounded {X : Set (ℕ → ℕ)} (h : #X < b) : ∃ f, ∀ g ∈ X, Le g f := by
  by_contra hc
  exact (csInf_le' (s := {k | ∃ X : Set (ℕ → ℕ), (¬ ∃ f, ∀ g ∈ X, Le g f) ∧ #X = k})
    ⟨X, hc, rfl⟩).not_gt h

private lemma not_dom {D : Set (ℕ → ℕ)} (h : #D < d) : ∃ g, ∀ f ∈ D, ¬ Le g f := by
  by_contra hc
  push Not at hc
  exact (csInf_le' (s := {k | ∃ D : Set (ℕ → ℕ), (∀ g, ∃ f ∈ D, Le g f) ∧ #D = k})
    ⟨D, hc, rfl⟩).not_gt h

private lemma aleph0_lt_b : ℵ₀ < b := by
  by_contra hc
  obtain ⟨X, hX, hXb⟩ := b_spec
  have hcount : X.Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, hXb]; exact not_lt.1 hc
  rcases X.eq_empty_or_nonempty with rfl | hne
  · exact hX ⟨0, by simp⟩
  obtain ⟨e, rfl⟩ := hcount.exists_eq_range hne
  refine hX ⟨fun n => ∑ k ∈ Finset.range (n + 1), e k n, ?_⟩
  rintro _ ⟨k, rfl⟩
  refine (Set.finite_lt_nat k).subset fun n hn => ?_
  by_contra hkn
  simp only [Set.mem_ofPred_eq, not_lt] at hkn hn
  exact (Finset.single_le_sum (f := fun k => e k n) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hkn))).not_gt hn

/-- A set of infinite size κ is a union of cf(κ) many smaller sets. -/
private lemma split {S : Set (ℕ → ℕ)} (hS : ℵ₀ ≤ #S) : ∃ (ι : Type) (P : ι → Set (ℕ → ℕ)),
    #ι = (#S).ord.cof ∧ (∀ i, #(P i) < #S) ∧ ∀ s ∈ S, ∃ i, s ∈ P i := by
  obtain ⟨e⟩ : Nonempty ((#S).ord.ToType ≃ S) := Cardinal.eq.1 (by simp)
  obtain ⟨t, ht, ht'⟩ := Order.exists_cof_eq (#S).ord.ToType
  refine ⟨t, fun i => (fun z => (e z : ℕ → ℕ)) '' Set.Iic i.1, ?_, fun i => ?_, fun s hs => ?_⟩
  · rw [ht', Ordinal.cof_toType]
  · refine Cardinal.mk_image_le.trans_lt ?_
    have h := Cardinal.mk_Iic_lt i.1 (by simp) (by simpa using hS)
    simpa using h
  · obtain ⟨i, hi, hle⟩ := ht (e.symm ⟨s, hs⟩)
    exact ⟨⟨i, hi⟩, e.symm ⟨s, hs⟩, hle, by simp⟩

private lemma b_le_d : b ≤ d := by
  by_contra hc
  obtain ⟨D, hD, hDd⟩ := d_spec
  obtain ⟨f, hf⟩ := bounded (hDd.trans_lt (not_le.1 hc))
  obtain ⟨h, hh, hle⟩ := hD fun n => f n + 1
  exact not_self f (le_trans' hle (hf h hh))

private lemma bounded_fam {ι : Type} (g : ι → ℕ → ℕ) (h : #ι < b) : ∃ f, ∀ i, Le (g i) f := by
  obtain ⟨f, hf⟩ := bounded (X := Set.range g) (Cardinal.mk_range_le.trans_lt h)
  exact ⟨f, fun i => hf _ ⟨i, rfl⟩⟩

private lemma b_le_cof_d : b ≤ d.ord.cof := by
  by_contra hc
  obtain ⟨D, hD, hDd⟩ := d_spec
  obtain ⟨ι, P, hι, hP, hU⟩ := split (S := D) (by rw [hDd]; exact aleph0_lt_b.le.trans b_le_d)
  rw [hDd] at hι hP
  choose g hg using fun i => not_dom (hP i)
  obtain ⟨f, hf⟩ := bounded_fam g (by rw [hι]; exact not_le.1 hc)
  obtain ⟨h, hh, hle⟩ := hD f
  obtain ⟨i, hi⟩ := hU h hh
  exact hg i h hi (le_trans' (hf i) hle)

private lemma b_regular : b.IsRegular := by
  refine ⟨aleph0_lt_b.le, ?_⟩
  by_contra hc
  obtain ⟨X, hX, hXb⟩ := b_spec
  obtain ⟨ι, P, hι, hP, hU⟩ := split (S := X) (by rw [hXb]; exact aleph0_lt_b.le)
  rw [hXb] at hι hP
  choose g hg using fun i => bounded (hP i)
  obtain ⟨f, hf⟩ := bounded_fam g (by rw [hι]; exact not_le.1 hc)
  refine hX ⟨f, fun h hh => ?_⟩
  obtain ⟨i, hi⟩ := hU h hh
  exact le_trans' (hg i h hi) (hf i)

private lemma d_le : d ≤ continuum := by
  obtain ⟨D, -, hDd⟩ := d_spec
  rw [← hDd]
  refine (Cardinal.mk_set_le D).trans ?_
  simp

end P499695

theorem OMA.solution : type_of% @OMA.S_mo_499695_c2.main := by
  have h1 := P499695.b_regular
  have h2 := P499695.b_le_d
  have h3 := P499695.b_le_cof_d
  have h4 := P499695.d_le
  refine ⟨h1, P499695.aleph0_lt_b, h3, h2, h4, fun h => by rw [← h]; exact h1.cof_ord, fun h => by rw [← h]; exact h3, fun h => ?_,
    ?_, ?_, ?_⟩
  · refine lt_of_le_of_ne h4 fun he => ?_
    rw [he] at h3
    exact h3.not_gt h
  all_goals
    unfold OMA.S_mo_499695_c2.x
    split_ifs with hd
  · exact ⟨fun h => absurd (h ▸ h2) hd.not_ge, fun h => absurd h hd.ne⟩
  · exact Iff.rfl
  · exact h2
  · exact le_rfl
  · exact ⟨fun h => ⟨h, hd⟩, fun h => h.1⟩
  · exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h.2 hd⟩
