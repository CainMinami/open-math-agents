import OMAStatements.S_mo_242004_c2

open OMA.S_mo_242004_c2 Set
open scoped ENat

namespace OMA.S_mo_242004_c2

private lemma profile_unique {g : ℕ} {P : Differential g} {i j : Profile g}
    (hi : HasProfile P i) (hj : HasProfile P j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some q => exact (hj.1 hi).elim
  | some p =>
    cases j with
    | none => exact (hi.1 hj).elim
    | some q =>
      obtain ⟨_, S, hS, hp⟩ := hi
      obtain ⟨_, T, hT, hq⟩ := hj
      have h : S = T := Finset.ext fun x => (hS x).trans (hT x).symm
      subst T
      exact congrArg some (Nat.Partition.ext (hp.symm.trans hq))

private lemma dense_member {X I : Type*} [TopologicalSpace X] [IrreducibleSpace X]
    [Fintype I] (S : I → Set X) (cover : ∀ x, ∃ i, x ∈ S i) :
    ∃ i, closure (S i) = univ := by
  classical
  let t := Finset.univ.image (fun i => closure (S i))
  have hc : ∀ Z ∈ t, IsClosed Z := by
    intro Z hZ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
    exact isClosed_closure
  have hu : univ ⊆ ⋃₀ (t : Set (Set X)) := by
    intro x _
    obtain ⟨i, hi⟩ := cover x
    exact mem_sUnion.mpr ⟨closure (S i), Finset.mem_image.mpr
      ⟨i, Finset.mem_univ _, rfl⟩, subset_closure hi⟩
  obtain ⟨Z, hZ, hz⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ X) t hc hu
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hZ
  exact ⟨i, Set.univ_subset_iff.mp hz⟩

private lemma fewer_zeros {g : ℕ} {p : Nat.Partition (2*g-2)}
    (hp : p ≠ principal g) : p.parts.card < 2*g-2 := by
  have hle : p.parts.card ≤ 2*g-2 := by
    simpa [p.parts_sum] using
      (Multiset.card_nsmul_le_sum (s := p.parts) (a := 1) fun _ hi => p.parts_pos hi)
  by_contra! h
  have he := le_antisymm hle h
  apply hp
  apply Nat.Partition.ext
  change p.parts = Multiset.replicate (2*g-2) 1
  refine Multiset.eq_replicate.mpr ⟨he, ?_⟩
  intro b hb
  by_contra hn
  have hlt : (p.parts.map (fun _ => (1 : ℕ))).sum < (p.parts.map id).sum :=
    Multiset.sum_lt_sum (fun _ hi => p.parts_pos hi)
      ⟨b, hb, lt_of_le_of_ne (p.parts_pos hb) (Ne.symm hn)⟩
  simp [Multiset.map_const, p.parts_sum, he] at hlt

private lemma cast_lt {m n : ℕ} (h : m < n) : (m : WithBot ℕ∞) < n :=
  WithBot.coe_lt_coe.mpr (ENat.natCast_lt_natCast.mpr h)

private lemma nonempty_of_dim {g n : ℕ} [TopologicalSpace (H g)]
    {S : Set (H g)} (h : dim S = ↑n) : S.Nonempty := by
  have hne : dim S ≠ ⊥ := h ▸ WithBot.natCast_ne_bot n
  obtain ⟨Z⟩ := Order.krullDim_ne_bot_iff.mp hne
  obtain ⟨x, _⟩ := Z.isIrreducible.nonempty
  exact Set.Nonempty.of_closure ⟨x.val, x.property⟩

end OMA.S_mo_242004_c2

theorem OMA.solution : type_of% @OMA.S_mo_242004_c2.main := by
  classical
  intro g hg top irr profile hprofile hlc hzero hd
  have fiber : ∀ i, stratum g i = {q | profile q = i} := by
    intro i
    ext q
    constructor
    · rintro ⟨P, rfl, hP⟩
      exact profile_unique (hprofile P) hP
    · intro hq
      obtain ⟨P, rfl⟩ := Quot.exists_rep q
      exact ⟨P, rfl, (show profile (point P) = i from hq) ▸ hprofile P⟩
  have hpr : dim (stratum g (some (principal g))) = ↑(4*g-3 : ℕ) := by
    rw [hd, show (principal g).parts.card = 2*g-2 by simp [principal]]
    congr 1
    omega
  have hle : dim (stratum g (some (principal g))) ≤ dim (univ : Set (H g)) := by
    unfold dim
    rw [closure_univ, IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ (H g)).isHomeomorph]
    exact topologicalKrullDim_subspace_le _ _
  have hlt : ∀ i, i ≠ some (principal g) →
      dim (stratum g i) < dim (univ : Set (H g)) := by
    intro i hi
    apply lt_of_lt_of_le _ hle
    rw [hpr]
    cases i with
    | none =>
      rw [hzero]
      apply cast_lt
      omega
    | some p =>
      have hf := fewer_zeros (p := p) (fun h => hi (congrArg some h))
      rw [hd]
      apply cast_lt
      omega
  have only : ∀ i, closure (stratum g i) = univ → i = some (principal g) := by
    intro i hi
    by_contra h
    have hh := hlt i h
    unfold dim at hh
    rw [hi, closure_univ] at hh
    exact lt_irrefl _ hh
  obtain ⟨i, hi⟩ := dense_member (stratum g) (by
    intro q
    exact ⟨profile q, by rw [fiber]; exact rfl⟩)
  have hclosure : closure (stratum g (some (principal g))) = univ := by
    rwa [only i hi] at hi
  have hopen : IsOpen (stratum g (some (principal g))) := by
    obtain ⟨U, Z, hu, hz, he⟩ := hlc (some (principal g))
    have hs : closure (stratum g (some (principal g))) ⊆ Z :=
      closure_minimal (he ▸ inter_subset_right) hz
    rw [hclosure] at hs
    rwa [he, Set.univ_subset_iff.mp hs, inter_univ]
  have heq : dim (stratum g (some (principal g))) = dim (univ : Set (H g)) := by
    unfold dim
    rw [hclosure, closure_univ]
  refine ⟨fiber, ?_, dense_iff_closure_eq.mpr hclosure, heq, heq.symm.trans hpr, hlt, ?_⟩
  · intro j
    constructor
    · intro hj
      have hn : (stratum g j).Nonempty := by
        cases j with
        | none => exact nonempty_of_dim hzero
        | some p => exact nonempty_of_dim (hd p)
      exact only j (hj.dense hn).closure_eq
    · rintro rfl
      exact hopen
  · rw [← heq]
    simp_rw [hd]
    rw [← Nat.cast_sum]
    apply cast_lt
    let q := Nat.Partition.indiscrete (2*g-2)
    have hq : q ≠ principal g := by
      intro h
      have he := congrArg (fun p : Nat.Partition (2*g-2) => p.parts.card) h
      simp [q, Nat.Partition.indiscrete_parts (show 2*g-2 ≠ 0 by omega), principal] at he
      omega
    refine Finset.single_lt_sum (f := fun p : Nat.Partition (2*g-2) => 2*g+p.parts.card-1)
      hq (Finset.mem_univ _) (Finset.mem_univ _) ?_ (fun _ _ _ => Nat.zero_le _)
    omega
