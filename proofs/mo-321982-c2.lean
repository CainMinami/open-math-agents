import OMAStatements.S_mo_321982_c2
import Mathlib

namespace W11Psi

open OMA.S_mo_321982_c2

variable {A : Set (Set ℕ)}

/-- The basic neighbourhood `{a} ∪ (a \ s)` of `a`. -/
def nb (a : A) (s : Set ℕ) : Set (ℕ ⊕ A) := {Sum.inr a} ∪ Sum.inl '' (a.1 \ s)

lemma nb_open (a : A) (s : Set ℕ) (hs : (a.1 ∩ s).Finite) : (psiTop A).IsOpen (nb a s) := by
  intro b hb
  simp only [nb, Set.mem_union, Set.mem_singleton_iff, Set.mem_image, reduceCtorEq, and_false,
    exists_false, or_false, Sum.inr.injEq] at hb
  subst hb
  refine hs.subset ?_
  rintro n ⟨hn, hns⟩
  by_contra h
  exact hns (Or.inr ⟨n, ⟨hn, fun h' => h ⟨hn, h'⟩⟩, rfl⟩)

lemma inl_open (s : Set ℕ) : (psiTop A).IsOpen (Sum.inl '' s) := by
  intro b hb
  simp at hb

lemma nb_inr {a b : A} {s : Set ℕ} (h : (Sum.inr b : ℕ ⊕ A) ∈ nb a s) : b = a := by
  rcases h with h | ⟨k, _, hk⟩
  · exact Sum.inr_injective h
  · simp at hk

end W11Psi

open W11Psi OMA.S_mo_321982_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_321982_c2.main := by
  intro A hinf hAD
  letI := psiTop A
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · intro x y hxy
    rcases x with n | a <;> rcases y with m | b
    · refine ⟨Sum.inl '' {n}, Sum.inl '' {m}, inl_open _, inl_open _, ⟨n, rfl, rfl⟩, ⟨m, rfl, rfl⟩, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨_, rfl, rfl⟩ ⟨_, h, h'⟩
      simp only [Set.mem_singleton_iff] at h
      subst h
      first | exact hxy h' | exact hxy h'.symm
    · refine ⟨Sum.inl '' {n}, nb b {n}, inl_open _,
        nb_open b _ ((Set.finite_singleton n).subset Set.inter_subset_right),
        ⟨n, rfl, rfl⟩, Or.inl rfl, ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨_, rfl, rfl⟩ h
      rcases h with h | ⟨k, ⟨_, hk⟩, hk'⟩
      · simp at h
      · simp only [Set.mem_singleton_iff] at hk
        exact hk (Sum.inl_injective hk')
    · refine ⟨nb a {m}, Sum.inl '' {m},
        nb_open a _ ((Set.finite_singleton m).subset Set.inter_subset_right), inl_open _,
        Or.inl rfl, ⟨m, rfl, rfl⟩, ?_⟩
      rw [Set.disjoint_right]
      rintro _ ⟨_, rfl, rfl⟩ h
      rcases h with h | ⟨k, ⟨_, hk⟩, hk'⟩
      · simp at h
      · simp only [Set.mem_singleton_iff] at hk
        exact hk (Sum.inl_injective hk')
    · have hab : a.1 ≠ b.1 := fun h => hxy (congrArg Sum.inr (Subtype.ext h))
      refine ⟨nb a ∅, nb b a.1, nb_open a _ (by simp),
        nb_open b _ (Set.inter_comm a.1 b.1 ▸ hAD a.1 a.2 b.1 b.2 hab), Or.inl rfl, Or.inl rfl, ?_⟩
      rw [Set.disjoint_left]
      intro z hz1 hz2
      rcases z with k | c
      · rcases hz1 with h | ⟨k1, ⟨hk1, _⟩, e1⟩
        · simp at h
        rcases hz2 with h | ⟨k2, ⟨_, hk2⟩, e2⟩
        · simp at h
        have := Sum.inl_injective e1
        have := Sum.inl_injective e2
        subst_vars
        exact hk2 hk1
      · exact hxy (by rw [← nb_inr hz1, ← nb_inr hz2])
  · rw [dense_iff_inter_open]
    intro U hU ⟨x, hx⟩
    rcases x with n | a
    · exact ⟨_, hx, n, rfl⟩
    · obtain ⟨n, hn, hn'⟩ := ((hinf a.1 a.2).sdiff (hU a hx)).nonempty
      refine ⟨Sum.inl n, ?_, n, rfl⟩
      by_contra h
      exact hn' ⟨hn, h⟩
  · refine isOpen_compl_iff.1 ?_
    intro a ha
    exact (ha ⟨a, rfl⟩).elim
  · rw [discreteTopology_iff_isOpen_singleton]
    rintro ⟨_, a, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨nb a ∅, nb_open a _ (by simp), ?_⟩
    ext ⟨_, b, rfl⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      have := nb_inr h
      subst this
      rfl
    · intro h
      have : b = a := by
        have := congrArg Subtype.val h
        exact Sum.inr_injective this
      subst this
      exact Or.inl rfl
