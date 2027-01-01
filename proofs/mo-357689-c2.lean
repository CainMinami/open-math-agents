import OMAStatements.S_mo_357689_c2

open OMA.S_mo_357689_c2 MvPolynomial Module
namespace Interpolation
noncomputable section
variable {K : Type} [Field K] {n m : ℕ}

private theorem mul_congr_jet (x : Fin n → K) (k : Fin n) (l : List (Fin n))
    (P Q : MvPolynomial (Fin n) K)
    (h : ∀ s : List (Fin n), s.Sublist l →
      aeval x (partialJet s P) = aeval x (partialJet s Q)) :
    aeval x (partialJet l (P * X k)) = aeval x (partialJet l (Q * X k)) := by
  induction l generalizing P Q with
  | nil =>
    have e : aeval x P = aeval x Q := h [] (.refl _)
    change aeval x (P * X k) = aeval x (Q * X k)
    rw [map_mul, map_mul, e]
  | cons j l ih =>
    have e := ih (pderiv j P) (pderiv j Q) fun s hs => h (j :: s) (hs.cons_cons j)
    change aeval x (partialJet l (pderiv j (P * X k))) =
      aeval x (partialJet l (pderiv j (Q * X k)))
    rw [pderiv_mul, pderiv_mul, map_add, map_add, map_add, map_add, e]
    by_cases hj : k = j
    · subst k
      simp only [pderiv_X_self, mul_one, h l ((List.Sublist.refl l).cons j)]
    · simp [pderiv_X_of_ne hj]

private abbrev Idx (a : Fin m → Fin n → ℕ) :=
  Σ i : Fin m, ↥(word (a i)).sublists.toFinset

private def recordJet (a : Fin m → Fin n → ℕ) (x : Fin m → Fin n → K) :
    MvPolynomial (Fin n) K →ₗ[K] (Idx a → K) :=
  LinearMap.pi fun i => (aeval (x i.1)).toLinearMap.comp (partialJet i.2.val)

variable (a : Fin m → Fin n → ℕ) (x : Fin m → Fin n → K)

private theorem component {P Q : MvPolynomial (Fin n) K} (h : recordJet a x P = recordJet a x Q)
    (i : Fin m) (s : List (Fin n)) (hs : s.Sublist (word (a i))) :
    aeval (x i) (partialJet s P) = aeval (x i) (partialJet s Q) :=
  congrFun h ⟨i, s, List.mem_toFinset.mpr (List.mem_sublists.mpr hs)⟩

private theorem plateau {ι : Type} [Fintype ι] (F : MvPolynomial (Fin n) K →ₗ[K] (ι → K)) :
    ∃ d ≤ Fintype.card ι, (restrictTotalDegree (Fin n) K d).map F =
      (restrictTotalDegree (Fin n) K (d+1)).map F := by
  let S := fun d => (restrictTotalDegree (Fin n) K d).map F
  by_contra! bad
  have grow : ∀ d ≤ Fintype.card ι + 1, d ≤ finrank K (S d) := by
    intro d
    induction d with
    | zero => exact fun _ => Nat.zero_le _
    | succ d ih =>
      intro hd
      have inc : S d ≤ S (d+1) := by
        apply Submodule.map_mono
        intro P hp
        exact (mem_restrictTotalDegree _ _ _).mpr
          (Nat.le_succ_of_le ((mem_restrictTotalDegree _ _ _).mp hp))
      exact (ih (by omega)).trans_lt
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inc (bad d (by omega))))
  have h := (grow _ le_rfl).trans (S _).finrank_le
  rw [finrank_pi] at h
  omega

private theorem compress (P : MvPolynomial (Fin n) K) :
    ∃ Q : MvPolynomial (Fin n) K, Q.totalDegree ≤ bound a ∧ jet a x Q = jet a x P := by
  let F := recordJet a x
  obtain ⟨d, hd, stable⟩ := plateau F
  let S := (restrictTotalDegree (Fin n) K d).map F
  have allP : F P ∈ S := by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨C c, (mem_restrictTotalDegree _ _ _).mpr (by simp), rfl⟩
    | add P Q hp hq => rw [map_add]; exact S.add_mem hp hq
    | mul_X P k hp =>
      obtain ⟨Q, hQ, he⟩ := Submodule.mem_map.mp hp
      change F (P * X k) ∈ (restrictTotalDegree (Fin n) K d).map F
      rw [stable]
      refine ⟨Q * X k, (mem_restrictTotalDegree _ _ _).mpr ?_, ?_⟩
      · exact (totalDegree_mul _ _).trans
          (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).mp hQ) (by simp))
      · funext i
        have hi := List.mem_sublists.mp (List.mem_toFinset.mp i.2.property)
        exact mul_congr_jet (x i.1) k i.2.val Q P fun s hs =>
          component a x he i.1 s (hs.trans hi)
  obtain ⟨Q, hQ, he⟩ := Submodule.mem_map.mp allP
  refine ⟨Q, ((mem_restrictTotalDegree _ _ _).mp hQ).trans hd, ?_⟩
  funext i
  exact component a x he i _ (.refl _)

private theorem rank_iff (d : ℕ) :
    finrank K (Submodule.span K
      ((fun b : Fin n →₀ ℕ => jet a x (monomial b 1)) ''
        {b | b.sum (fun _ e => e) ≤ d})) = m ↔
    ∀ v : Fin m → K, ∃ P : MvPolynomial (Fin n) K, P.totalDegree ≤ d ∧ jet a x P = v := by
  let S := (restrictTotalDegree (Fin n) K d).map (jet a x)
  have desc : S = Submodule.span K
      ((fun b : Fin n →₀ ℕ => jet a x (monomial b 1)) ''
        {b | b.sum (fun _ e => e) ≤ d}) := by
    unfold S restrictTotalDegree
    rw [restrictSupport_eq_span, Submodule.map_span, Set.image_image]
  rw [← desc]
  have mem (v : Fin m → K) : v ∈ S ↔ ∃ P : MvPolynomial (Fin n) K, P.totalDegree ≤ d ∧ jet a x P = v := by
    simp only [S, Submodule.mem_map, mem_restrictTotalDegree]
  constructor
  · intro h v
    apply (mem v).mp
    have ht : S = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h, finrank_pi, Fintype.card_fin])
    rw [ht]
    trivial
  · intro h
    have ht : S = ⊤ := top_unique fun v _ => (mem v).mpr (h v)
    rw [ht, finrank_top, finrank_pi, Fintype.card_fin]

private theorem min_spec (s : Finset ℕ) (d : ℕ) :
    s.min ≤ (d : WithTop ℕ) ↔ ∃ k ∈ s, k ≤ d := by
  constructor
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp at h
    rw [← Finset.coe_min' hs] at h
    exact ⟨_, s.min'_mem hs, WithTop.coe_le_coe.mp h⟩
  · rintro ⟨k,hk,hle⟩
    exact (Finset.min_le hk).trans (WithTop.coe_le_coe.mpr hle)

end
end Interpolation

open Interpolation in
theorem OMA.solution : type_of% @OMA.S_mo_357689_c2.main := by
  intro K _ n m a x _hdistinct
  refine ⟨compress a x, fun d => ?_⟩
  unfold minimumDegree
  rw [min_spec]
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, rank_iff]
  constructor
  · rintro ⟨k, ⟨_, hk⟩, hkd⟩ v
    obtain ⟨P, hp, he⟩ := hk v
    exact ⟨P, hp.trans hkd, he⟩
  · intro h
    refine ⟨min d (bound a), ⟨min_le_right _ _, ?_⟩, min_le_left _ _⟩
    intro v
    obtain ⟨P, hp, he⟩ := h v
    rcases le_total d (bound a) with hd | hd
    · exact ⟨P, le_min hp (hp.trans hd), he⟩
    · obtain ⟨Q, hq, eq⟩ := compress a x P
      exact ⟨Q, le_min (hq.trans hd) hq, eq.trans he⟩
