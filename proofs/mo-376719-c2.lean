import OMAStatements.S_mo_376719_c2

namespace OMA.S_mo_376719_c2_Proof

open OMA.S_mo_376719_c2

section BasicHelpers

private lemma proj_bracket_neg_zero {k 𝔤 : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    (T : TriangularDecomposition k 𝔤) (x y : 𝔤) :
    T.proj 0 ⁅T.proj 0 x, T.proj 1 y⁆ = ⁅T.proj 0 x, T.proj 1 y⁆ := by
  rw [← lie_skew, map_neg, T.bracket_zero_neg]

private lemma proj_bracket_pos_zero {k 𝔤 : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    (T : TriangularDecomposition k 𝔤) (x y : 𝔤) :
    T.proj 2 ⁅T.proj 2 x, T.proj 1 y⁆ = ⁅T.proj 2 x, T.proj 1 y⁆ := by
  rw [← lie_skew, map_neg, T.bracket_zero_pos]

private lemma proj_orth_of_eq {k 𝔤 : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    (T : TriangularDecomposition k 𝔤) {c₁ c₂ : Fin 3} (h : c₁ ≠ c₂)
    {x : 𝔤} (hx : T.proj c₂ x = x) : T.proj c₁ x = 0 := by
  rw [← hx, T.proj_orth c₁ c₂ h]

private lemma triProjFun_add {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (f g : (Fin n → 𝔤) → A) :
    triProjFun T p q r (f + g) = triProjFun T p q r f + triProjFun T p q r g := by
  funext v
  simp only [triProjFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> simp

private lemma triProjFun_zero {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [AddCommGroup A] [Module k A]
    (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ} :
    triProjFun T p q r (0 : (Fin n → 𝔤) → A) = 0 := by
  funext v
  simp [triProjFun]

private lemma ceDiffFun_add {𝔤 A : Type} [LieRing 𝔤] [AddCommGroup A] [LieRingModule 𝔤 A]
    {n : ℕ} (f g : (Fin n → 𝔤) → A) :
    ceDiffFun (f + g) = ceDiffFun f + ceDiffFun g := by
  cases n with
  | zero =>
    funext v
    simp [ceDiffFun, lie_add]
  | succ m =>
    funext v
    simp only [ceDiffFun, Pi.add_apply, lie_add, smul_add, Finset.sum_add_distrib]
    have h2 : ∀ i j : Fin (m + 2),
        (if h : i < j then
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            f (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v))) +
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            g (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v)))
        else 0) =
        (if h : i < j then
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            f (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v)))
        else 0) +
        (if h : i < j then
          ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
            g (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v)))
        else 0) := by
      intro i j; split_ifs
      · rfl
      · exact (add_zero 0).symm
    have hsum2 :
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if h : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              f (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v))) +
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              g (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v)))
          else 0) =
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if h : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              f (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v)))
          else 0) +
        (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if h : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              g (Fin.cons ⁅v i, v j⁆ ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth (j.removeNth v)))
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => h2 i j
    rw [hsum2]
    abel

private lemma ceDiffFun_zero {𝔤 A : Type} [LieRing 𝔤] [AddCommGroup A] [LieRingModule 𝔤 A]
    {n : ℕ} :
    ceDiffFun (0 : (Fin n → 𝔤) → A) = 0 := by
  cases n with
  | zero =>
    funext v
    simp [ceDiffFun]
  | succ m =>
    funext v
    simp only [ceDiffFun, Pi.zero_apply, lie_zero, smul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs <;> rfl

end BasicHelpers

section TriProj

variable {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  [AddCommGroup A] [Module k A]

private lemma card_filter_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (s : Fin n → Fin 3) (c : Fin 3) :
    (Finset.univ.filter (fun i => s (e i) = c)).card =
      (Finset.univ.filter (fun i => s i = c)).card := by
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa using hj

private def triProjAlt (T : TriangularDecomposition k 𝔤) (p q r : ℕ) {n : ℕ}
    (ω : AlternatingMap k 𝔤 A (Fin n)) : AlternatingMap k 𝔤 A (Fin n) where
  toFun := triProjFun T p q r ⇑ω
  map_update_add' v i x y := by
    simp only [triProjFun, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · have h1 : (fun j => T.proj (s j) (Function.update v i (x + y) j)) =
          Function.update (fun j => T.proj (s j) (v j)) i (T.proj (s i) x + T.proj (s i) y) := by
        funext j; by_cases hj : j = i <;> simp [hj, map_add]
      have h2 : (fun j => T.proj (s j) (Function.update v i x j)) =
          Function.update (fun j => T.proj (s j) (v j)) i (T.proj (s i) x) := by
        funext j; by_cases hj : j = i <;> simp [hj]
      have h3 : (fun j => T.proj (s j) (Function.update v i y j)) =
          Function.update (fun j => T.proj (s j) (v j)) i (T.proj (s i) y) := by
        funext j; by_cases hj : j = i <;> simp [hj]
      rw [h1, h2, h3, ω.map_update_add]
    · simp
  map_update_smul' v i c x := by
    simp only [triProjFun, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs
    · have h1 : (fun j => T.proj (s j) (Function.update v i (c • x) j)) =
          Function.update (fun j => T.proj (s j) (v j)) i (c • T.proj (s i) x) := by
        funext j; by_cases hj : j = i <;> simp [hj, map_smul]
      have h2 : (fun j => T.proj (s j) (Function.update v i x j)) =
          Function.update (fun j => T.proj (s j) (v j)) i (T.proj (s i) x) := by
        funext j; by_cases hj : j = i <;> simp [hj]
      rw [h1, h2, ω.map_update_smul]
    · simp
  map_eq_zero_of_eq' v {a b} hab hne := by
    classical
    let P : (Fin n → Fin 3) → Prop := fun s =>
      (Finset.univ.filter (fun i => s i = 0)).card = p ∧
      (Finset.univ.filter (fun i => s i = 1)).card = q ∧
      (Finset.univ.filter (fun i => s i = 2)).card = r
    let f : (Fin n → Fin 3) → A := fun s =>
      if P s then ω (fun i => T.proj (s i) (v i)) else 0
    change ∑ s : Fin n → Fin 3, f s = 0
    let S_eq := Finset.univ.filter (fun s : Fin n → Fin 3 => s a = s b)
    let S_lt := Finset.univ.filter (fun s : Fin n → Fin 3 => s a < s b)
    let S_gt := Finset.univ.filter (fun s : Fin n → Fin 3 => s b < s a)
    have hpart : (Finset.univ : Finset (Fin n → Fin 3)) = S_eq ∪ (S_lt ∪ S_gt) := by
      ext s
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, S_eq, S_lt, S_gt]
      rcases lt_trichotomy (s a) (s b) with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hdisj1 : Disjoint S_eq (S_lt ∪ S_gt) := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and, S_eq, S_lt, S_gt] at hs1 hs2
      rcases hs2 with h | h <;> exact ne_of_lt h (by simp [hs1])
    have hdisj2 : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at hs1 hs2
      exact lt_asymm hs1 hs2
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h_eq : ∑ s ∈ S_eq, f s = 0 := by
      refine Finset.sum_eq_zero fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_eq] at hs
      simp only [f]
      split_ifs
      · exact ω.map_eq_zero_of_eq (fun i => T.proj (s i) (v i)) (by simp [hs, hab]) hne
      · rfl
    have h_pair : ∑ s ∈ S_gt, f s = ∑ s ∈ S_lt, (-f s) := by
      refine Finset.sum_bij (fun s _ => fun i => s (Equiv.swap a b i)) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt, S_lt] at hs ⊢
        simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hs
      · intro s₁ _ s₂ _ h
        funext i
        have hi := congr_fun h (Equiv.swap a b i)
        simpa using hi
      · intro s hs
        refine ⟨fun i => s (Equiv.swap a b i), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_lt, S_gt] at hs ⊢
          simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using hs
        · funext i; simp
      · intro s _
        simp only [f]
        have hP : P (fun i => s (Equiv.swap a b i)) ↔ P s := by
          simp only [P, card_filter_comp_equiv (Equiv.swap a b) s]
        by_cases hsP : P s
        · rw [if_pos hsP, if_pos (hP.mpr hsP)]
          have hw : (fun i => T.proj (s (Equiv.swap a b i)) (v i)) =
              (fun i => T.proj (s i) (v i)) ∘ Equiv.swap a b := by
            funext i
            by_cases hia : i = a
            · subst hia; simp [Equiv.swap_apply_left, hab]
            · by_cases hib : i = b
              · subst hib; simp [Equiv.swap_apply_right, hab]
              · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
          rw [hw, ω.map_swap (fun i => T.proj (s i) (v i)) hne, neg_neg]
        · rw [if_neg hsP, if_neg (mt hP.mp hsP), neg_zero]
    rw [h_eq, zero_add, h_pair, ← Finset.sum_add_distrib]
    simp

private lemma triProjFun_sum (T : TriangularDecomposition k 𝔤) {n : ℕ}
    (ω : AlternatingMap k 𝔤 A (Fin n)) (v : Fin n → 𝔤) :
    ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
      triProjFun T p q r ⇑ω v = ω v := by
  have hv : v = fun i => ∑ c : Fin 3, T.proj c (v i) := by
    funext i
    rw [Fin.sum_univ_three]
    exact (T.sum_proj (v i)).symm
  have hω : ω v = ∑ s : Fin n → Fin 3, ω (fun i => T.proj (s i) (v i)) := by
    conv_lhs => rw [hv]
    exact ω.toMultilinearMap.map_sum_finset (fun i c => T.proj c (v i)) (fun _ => Finset.univ)
  rw [hω]
  simp only [triProjFun]
  have hswap :
      (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
        ∑ s : Fin n → Fin 3,
          if (Finset.univ.filter (fun i => s i = 0)).card = p ∧
             (Finset.univ.filter (fun i => s i = 1)).card = q ∧
             (Finset.univ.filter (fun i => s i = 2)).card = r
          then ω (fun i => T.proj (s i) (v i)) else 0) =
      ∑ s : Fin n → Fin 3,
        ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ r ∈ Finset.range (n + 1),
          if (Finset.univ.filter (fun i => s i = 0)).card = p ∧
             (Finset.univ.filter (fun i => s i = 1)).card = q ∧
             (Finset.univ.filter (fun i => s i = 2)).card = r
          then ω (fun i => T.proj (s i) (v i)) else 0 := by
    trans (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1), ∑ s : Fin n → Fin 3,
      ∑ r ∈ Finset.range (n + 1),
        if (Finset.univ.filter (fun i => s i = 0)).card = p ∧
           (Finset.univ.filter (fun i => s i = 1)).card = q ∧
           (Finset.univ.filter (fun i => s i = 2)).card = r
        then ω (fun i => T.proj (s i) (v i)) else 0)
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
    trans (∑ p ∈ Finset.range (n + 1), ∑ s : Fin n → Fin 3, ∑ q ∈ Finset.range (n + 1),
      ∑ r ∈ Finset.range (n + 1),
        if (Finset.univ.filter (fun i => s i = 0)).card = p ∧
           (Finset.univ.filter (fun i => s i = 1)).card = q ∧
           (Finset.univ.filter (fun i => s i = 2)).card = r
        then ω (fun i => T.proj (s i) (v i)) else 0)
    · exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc0 : (Finset.univ.filter (fun i => s i = 0)).card ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (Finset.univ.filter (fun i => s i = 0)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hc1 : (Finset.univ.filter (fun i => s i = 1)).card ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (Finset.univ.filter (fun i => s i = 1)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  have hc2 : (Finset.univ.filter (fun i => s i = 2)).card ∈ Finset.range (n + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    calc (Finset.univ.filter (fun i => s i = 2)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := by simp
  rw [Finset.sum_eq_single (Finset.univ.filter (fun i => s i = 0)).card]
  · rw [Finset.sum_eq_single (Finset.univ.filter (fun i => s i = 1)).card]
    · rw [Finset.sum_eq_single (Finset.univ.filter (fun i => s i = 2)).card]
      · simp
      · intro r _ hr; simp [Ne.symm hr]
      · intro h; exact absurd hc2 h
    · intro q _ hq
      refine Finset.sum_eq_zero fun r _ => ?_
      simp [Ne.symm hq]
    · intro h; exact absurd hc1 h
  · intro p _ hp
    refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun r _ => ?_
    simp [Ne.symm hp]
  · intro h; exact absurd hc0 h

private lemma triProjFun_idem_orth (T : TriangularDecomposition k 𝔤) {n : ℕ}
    (ω : AlternatingMap k 𝔤 A (Fin n)) (p q r p' q' r' : ℕ) :
    triProjFun T p' q' r' (triProjFun T p q r ⇑ω) =
      if p' = p ∧ q' = q ∧ r' = r then triProjFun T p q r ⇑ω else 0 := by
  funext v
  simp only [triProjFun]
  have hinner : ∀ s' : Fin n → Fin 3,
      (∑ s : Fin n → Fin 3,
        if (Finset.univ.filter (fun i => s i = 0)).card = p ∧
           (Finset.univ.filter (fun i => s i = 1)).card = q ∧
           (Finset.univ.filter (fun i => s i = 2)).card = r
        then ω (fun i => T.proj (s i) (T.proj (s' i) (v i))) else 0) =
      (if (Finset.univ.filter (fun i => s' i = 0)).card = p ∧
          (Finset.univ.filter (fun i => s' i = 1)).card = q ∧
          (Finset.univ.filter (fun i => s' i = 2)).card = r
       then ω (fun i => T.proj (s' i) (v i)) else 0) := by
    intro s'
    rw [Finset.sum_eq_single s']
    · split_ifs
      · congr 1; funext i; exact T.proj_idem (s' i) (v i)
      · rfl
    · intro s _ hne
      split_ifs
      · have hex : ∃ i, s i ≠ s' i := by
          by_contra h
          push Not at h
          exact hne (funext h)
        rcases hex with ⟨i, hi⟩
        exact ω.map_coord_zero i (T.proj_orth (s i) (s' i) hi (v i))
      · rfl
    · intro h; exact absurd (Finset.mem_univ s') h
  split_ifs with heq
  · rcases heq with ⟨rfl, rfl, rfl⟩
    refine Finset.sum_congr rfl fun s' _ => ?_
    split_ifs with h
    · rw [hinner, if_pos h]
    · rfl
  · simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun s' _ => ?_
    split_ifs with h
    · rw [hinner]
      split_ifs with h2
      · exfalso
        exact heq ⟨h.1.symm.trans h2.1, h.2.1.symm.trans h2.2.1, h.2.2.symm.trans h2.2.2⟩
      · rfl
    · rfl

private lemma pure_eval_eq_zero (T : TriangularDecomposition k 𝔤) {n p q r : ℕ}
    {ω : AlternatingMap k 𝔤 A (Fin n)} (hω : triProjFun T p q r ⇑ω = ⇑ω)
    (s : Fin n → Fin 3) (w : Fin n → 𝔤) (hw : ∀ i, T.proj (s i) (w i) = w i)
    (hne : ¬ ((Finset.univ.filter (fun i => s i = 0)).card = p ∧
              (Finset.univ.filter (fun i => s i = 1)).card = q ∧
              (Finset.univ.filter (fun i => s i = 2)).card = r)) :
    ω w = 0 := by
  have h0 : ω w = triProjFun T p q r ⇑ω w := by rw [hω]
  rw [h0, triProjFun]
  refine Finset.sum_eq_zero fun t _ => ?_
  split_ifs with ht
  · have hts : t ≠ s := by
      intro h; subst h; exact hne ht
    have hex : ∃ i, t i ≠ s i := by
      by_contra h; push Not at h; exact hts (funext h)
    rcases hex with ⟨i, hi⟩
    exact ω.map_coord_zero i (by rw [← hw i, T.proj_orth (t i) (s i) hi])
  · rfl

end TriProj

section CartanCalculus

variable {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A] [LieModule k 𝔤 A]

private def interior (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1))) :
    AlternatingMap k 𝔤 A (Fin n) :=
  ω.curryLeft x

omit [LieRingModule 𝔤 A] [LieModule k 𝔤 A] in
private lemma interior_apply (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1)))
    (v : Fin n → 𝔤) : interior x ω v = ω (Fin.cons x v) := rfl

omit [LieRingModule 𝔤 A] [LieModule k 𝔤 A] in
private lemma interior_add (x y : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1))) :
    interior (x + y) ω = interior x ω + interior y ω := by
  ext v
  have h := ω.map_update_add (Fin.cons 0 v) 0 x y
  simpa [interior_apply, Fin.update_cons_zero] using h

omit [LieRingModule 𝔤 A] [LieModule k 𝔤 A] in
private lemma interior_smul (c : k) (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1))) :
    interior (c • x) ω = c • interior x ω := by
  ext v
  have h := ω.map_update_smul (Fin.cons 0 v) 0 c x
  simpa [interior_apply, Fin.update_cons_zero] using h

omit [LieRingModule 𝔤 A] [LieModule k 𝔤 A] in
private lemma interior_self (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 2))) :
    interior x (interior x ω) = 0 := by
  ext v
  simp only [interior_apply, AlternatingMap.zero_apply]
  exact ω.map_eq_zero_of_eq (Fin.cons x (Fin.cons x v)) (by simp) Fin.zero_ne_one

private def lieDeriv (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) :
    AlternatingMap k 𝔤 A (Fin n) where
  toFun v := ⁅x, ω v⁆ - ∑ i : Fin n, ω (Function.update v i ⁅x, v i⁆)
  map_update_add' := by
    intro instDec v j y z
    have hdec : instDec = instDecidableEqFin n := Subsingleton.elim _ _
    subst hdec
    rw [ω.map_update_add, lie_add]
    have hupd : ∀ (i : Fin n) (a b : 𝔤),
        Function.update (Function.update v i a) i b = Function.update v i b := by
      intro i a b; funext r; by_cases hr : r = i <;> simp [hr]
    have hsum : (∑ i : Fin n, ω (Function.update (Function.update v j (y + z)) i ⁅x, Function.update v j (y + z) i⁆)) =
        (∑ i : Fin n, ω (Function.update (Function.update v j y) i ⁅x, Function.update v j y i⁆)) +
        (∑ i : Fin n, ω (Function.update (Function.update v j z) i ⁅x, Function.update v j z i⁆)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, hupd, lie_add]
        exact ω.map_update_add v i ⁅x, y⁆ ⁅x, z⁆
      · simp only [Function.update_of_ne hij]
        have hcomm : ∀ u : 𝔤,
            Function.update (Function.update v j u) i ⁅x, v i⁆ =
            Function.update (Function.update v i ⁅x, v i⁆) j u := fun u => by
          funext r
          by_cases hri : r = i
          · subst hri; simp [hij]
          · by_cases hrj : r = j
            · subst hrj; simp [Ne.symm hij]
            · simp [hri, hrj]
        rw [hcomm (y + z), hcomm y, hcomm z]
        exact ω.map_update_add (Function.update v i ⁅x, v i⁆) j y z
    rw [hsum]
    abel
  map_update_smul' := by
    intro instDec v j c y
    have hdec : instDec = instDecidableEqFin n := Subsingleton.elim _ _
    subst hdec
    rw [ω.map_update_smul, lie_smul, smul_sub, Finset.smul_sum]
    have hupd : ∀ (i : Fin n) (a b : 𝔤),
        Function.update (Function.update v i a) i b = Function.update v i b := by
      intro i a b; funext r; by_cases hr : r = i <;> simp [hr]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, hupd, lie_smul]
      exact ω.map_update_smul v i c ⁅x, y⁆
    · simp only [Function.update_of_ne hij]
      have hcomm : ∀ u : 𝔤,
          Function.update (Function.update v j u) i ⁅x, v i⁆ =
          Function.update (Function.update v i ⁅x, v i⁆) j u := fun u => by
        funext r
        by_cases hri : r = i
        · subst hri; simp [hij]
        · by_cases hrj : r = j
          · subst hrj; simp [Ne.symm hij]
          · simp [hri, hrj]
      rw [hcomm (c • y), hcomm y]
      exact ω.map_update_smul (Function.update v i ⁅x, v i⁆) j c y
  map_eq_zero_of_eq' v {a b} hab hne := by
    have h0 : ω v = 0 := ω.map_eq_zero_of_eq v hab hne
    rw [h0, lie_zero, zero_sub, neg_eq_zero]
    have hsum : (∑ i : Fin n, ω (Function.update v i ⁅x, v i⁆)) =
        ω (Function.update v a ⁅x, v a⁆) + ω (Function.update v b ⁅x, v b⁆) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase a).erase b, ω (Function.update v i ⁅x, v i⁆) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hib : i ≠ b := (Finset.mem_erase.mp hi).1
        have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        exact ω.map_eq_zero_of_eq _ (by simp [hia.symm, hib.symm, hab]) hne
      rw [hrest, add_zero]
    rw [hsum]
    have hswap : Function.update v b ⁅x, v b⁆ = Function.update v a ⁅x, v a⁆ ∘ Equiv.swap a b := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [hne, hne.symm, Equiv.swap_apply_left, hab]
      · by_cases hib : i = b
        · subst hib; simp [Equiv.swap_apply_right, hab]
        · simp [hia, hib, Equiv.swap_apply_of_ne_of_ne hia hib]
    rw [hswap, ω.map_swap _ hne, add_neg_cancel]

private lemma lieDeriv_apply (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) (v : Fin n → 𝔤) :
    lieDeriv x ω v = ⁅x, ω v⁆ - ∑ i : Fin n, ω (Function.update v i ⁅x, v i⁆) := rfl

private lemma lieDeriv_add_left (x y : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) :
    lieDeriv (x + y) ω = lieDeriv x ω + lieDeriv y ω := by
  ext v
  simp only [AlternatingMap.add_apply, lieDeriv_apply, add_lie]
  have hsum : (∑ i : Fin n, ω (Function.update v i (⁅x, v i⁆ + ⁅y, v i⁆))) =
      (∑ i : Fin n, ω (Function.update v i ⁅x, v i⁆)) +
      (∑ i : Fin n, ω (Function.update v i ⁅y, v i⁆)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => ω.map_update_add v i ⁅x, v i⁆ ⁅y, v i⁆
  rw [hsum]
  abel

private lemma lieDeriv_smul_left (c : k) (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) :
    lieDeriv (c • x) ω = c • lieDeriv x ω := by
  ext v
  simp only [AlternatingMap.smul_apply, lieDeriv_apply, smul_lie, smul_sub, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => ω.map_update_smul v i c ⁅x, v i⁆

private lemma lieDeriv_interior_comm (x y : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1))) :
    lieDeriv x (interior y ω) - interior y (lieDeriv x ω) = interior ⁅x, y⁆ ω := by
  ext v
  simp only [AlternatingMap.sub_apply, interior_apply, lieDeriv_apply]
  rw [Fin.sum_univ_succ]
  have h0 : Function.update (Fin.cons (α := fun _ => 𝔤) y v) 0 ⁅x, y⁆ =
      Fin.cons (α := fun _ => 𝔤) ⁅x, y⁆ v := by
    funext i; refine Fin.cases ?_ ?_ i <;> simp
  have hsucc : ∀ i : Fin n,
      Function.update (Fin.cons (α := fun _ => 𝔤) y v) i.succ ⁅x, v i⁆ =
        Fin.cons (α := fun _ => 𝔤) y (Function.update v i ⁅x, v i⁆) := by
    intro i; funext j; refine Fin.cases ?_ ?_ j
    · simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
    · intro j'; by_cases h : j' = i <;> simp [h]
  simp only [Fin.cons_zero, Fin.cons_succ, h0, hsucc]
  abel

private lemma lieDeriv_comm (x y : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) :
    lieDeriv x (lieDeriv y ω) - lieDeriv y (lieDeriv x ω) = lieDeriv ⁅x, y⁆ ω := by
  ext v
  simp only [AlternatingMap.sub_apply, lieDeriv_apply, lie_sub, Finset.sum_sub_distrib,
    lie_sum]
  have hlie : ⁅x, ⁅y, ω v⁆⁆ - ⁅y, ⁅x, ω v⁆⁆ = ⁅⁅x, y⁆, ω v⁆ :=
    (lie_lie x y (ω v)).symm
  have hupd : ∀ (i : Fin n) (a b : 𝔤),
      Function.update (Function.update v i a) i b = Function.update v i b := by
    intro i a b; funext r; by_cases hr : r = i <;> simp [hr]
  have hdbl : ∀ (a b : 𝔤),
      (∑ i : Fin n, ∑ j : Fin n,
        ω (Function.update (Function.update v i ⁅a, v i⁆) j ⁅b, Function.update v i ⁅a, v i⁆ j⁆)) =
      (∑ i : Fin n, ω (Function.update v i ⁅b, ⁅a, v i⁆⁆)) +
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ω (Function.update (Function.update v i ⁅a, v i⁆) j ⁅b, v j⁆)) := by
    intro a b
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [Function.update_self, hupd]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [Function.update_of_ne hji]
  have hsym :
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ω (Function.update (Function.update v i ⁅x, v i⁆) j ⁅y, v j⁆)) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        ω (Function.update (Function.update v i ⁅y, v i⁆) j ⁅x, v j⁆)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp ⊢
      exact hp.symm
    · intro p₁ _ p₂ _ h
      rcases p₁ with ⟨i₁, j₁⟩; rcases p₂ with ⟨i₂, j₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      exact Sigma.ext h.2 (heq_of_eq h.1)
    · intro q hq
      refine ⟨⟨q.2, q.1⟩, ?_, by rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hq ⊢
      exact hq.symm
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_erase, true_and, and_true] at hp
      rw [Function.update_comm hp.symm]
  have hjac :
      (∑ i : Fin n, ω (Function.update v i ⁅x, ⁅y, v i⁆⁆)) -
      (∑ i : Fin n, ω (Function.update v i ⁅y, ⁅x, v i⁆⁆)) =
      ∑ i : Fin n, ω (Function.update v i ⁅⁅x, y⁆, v i⁆) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lie_lie x y (v i), ω.map_update_sub]
  rw [hdbl x y, hdbl y x, hsym, ← hlie, ← hjac]
  abel

omit [LieRingModule 𝔤 A] [LieModule k 𝔤 A] in
private lemma alt_cons_removeNth : ∀ {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1)))
    (y : 𝔤) (v : Fin (n + 1) → 𝔤) (i : Fin (n + 1)),
    ((-1 : ℤ) ^ (i : ℕ)) • ω (Fin.cons y (i.removeNth v)) = ω (Function.update v i y)
  | 0, ω, y, v, i => by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    simp only [Fin.val_zero, pow_zero, one_zsmul]
    congr 1; funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp
  | m + 1, ω, y, v, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.val_zero, pow_zero, one_zsmul]
      congr 1; funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
    · intro j
      have h1 : j.succ.removeNth v = Fin.cons (v 0) (j.removeNth (Fin.tail v)) := by
        funext r
        refine Fin.cases ?_ ?_ r
        · simp [Fin.removeNth, Fin.succAbove]
        · intro r'
          simp only [Fin.removeNth, Fin.succAbove, Fin.tail, Fin.cons_succ]
          by_cases hlt : r'.castSucc < j
          · have hlt' : r'.succ.castSucc < j.succ := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
            rw [if_pos hlt', if_pos hlt]
            congr 1
          · have hlt' : ¬ (r'.succ.castSucc < j.succ) := by
              simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
            rw [if_neg hlt', if_neg hlt]
      rw [h1]
      have hswap : Fin.cons y (Fin.cons (v 0) (j.removeNth (Fin.tail v))) =
          (Fin.cons (v 0) (Fin.cons y (j.removeNth (Fin.tail v)))) ∘ Equiv.swap 0 1 := by
        funext r
        refine Fin.cases ?_ ?_ r
        · simp [Equiv.swap_apply_left]
        · intro r'
          refine Fin.cases ?_ ?_ r'
          · simp [Equiv.swap_apply_right]
          · intro r''
            have hne0 : r''.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
            have hne1 : r''.succ.succ ≠ (1 : Fin (m + 2)) := by
              intro h
              have := congr_arg Fin.val h
              simp at this
            simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
      rw [hswap, ω.map_swap _ Fin.zero_ne_one]
      have hpow : ((-1 : ℤ) ^ (j.succ : ℕ)) • (-ω (Fin.cons (v 0) (Fin.cons y (j.removeNth (Fin.tail v))))) =
          ((-1 : ℤ) ^ (j : ℕ)) • (interior (v 0) ω) (Fin.cons y (j.removeNth (Fin.tail v))) := by
        simp only [Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, smul_neg, neg_neg,
          interior_apply]
      rw [hpow, alt_cons_removeNth (interior (v 0) ω) y (Fin.tail v) j]
      simp only [interior_apply]
      congr 1
      funext r
      refine Fin.cases ?_ ?_ r
      · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
      · intro r'; by_cases hr : r' = j <;> simp [hr, Fin.tail]

private lemma ceDiffFun_cons : ∀ (n : ℕ) (ω : AlternatingMap k 𝔤 A (Fin (n + 1)))
    (x : 𝔤) (v : Fin (n + 1) → 𝔤),
    ceDiffFun ⇑ω (Fin.cons x v) = (lieDeriv x ω) v - ceDiffFun ⇑(interior x ω) v
  | 0, ω, x, v => by
    simp only [ceDiffFun, lieDeriv_apply, interior_apply]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    have h01 : (0 : Fin 2) < 1 := by decide
    have h00 : ¬ ((0 : Fin 2) < 0) := by decide
    have h10 : ¬ ((1 : Fin 2) < 0) := by decide
    have h11 : ¬ ((1 : Fin 2) < 1) := by decide
    have hc1 : Fin.cons (α := fun _ => 𝔤) x v 1 = v 0 := rfl
    simp only [h01, h00, h10, h11, dite_true, dite_false, Fin.val_zero, Fin.val_one,
      pow_zero, pow_one, one_zsmul, neg_smul, add_zero, zero_add, Fin.cons_zero, hc1]
    have hr0 : (0 : Fin 2).removeNth (Fin.cons (α := fun _ => 𝔤) x v) = v := by
      funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [Fin.removeNth, Fin.succAbove]
    have hr1 : (1 : Fin 2).removeNth (Fin.cons (α := fun _ => 𝔤) x v) = Fin.cons x Fin.elim0 := by
      funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp [Fin.removeNth, Fin.succAbove]
    have hc : Fin.cons ⁅x, v 0⁆ ((⟨0, by omega⟩ : Fin 1).removeNth (Fin.cons (α := fun _ => 𝔤) x Fin.elim0)) =
        Function.update v 0 ⁅x, v 0⁆ := by
      funext j; have hj : j = 0 := Fin.eq_zero j; subst hj; simp
    rw [hr0, hr1, hc, Fin.sum_univ_one]
    abel
  | m + 1, ω, x, v => by
    simp only [ceDiffFun, lieDeriv_apply]
    conv_lhs => arg 1; rw [Fin.sum_univ_succ]
    have hr0 : (0 : Fin (m + 3)).removeNth (Fin.cons (α := fun _ => 𝔤) x v) = v := by
      funext j; simp [Fin.removeNth, Fin.succAbove]
    have hrsucc : ∀ i : Fin (m + 2),
        i.succ.removeNth (Fin.cons (α := fun _ => 𝔤) x v) = Fin.cons x (i.removeNth v) := by
      intro i; funext j; refine Fin.cases ?_ ?_ j
      · simp [Fin.removeNth, Fin.succAbove]
      · intro j'
        simp only [Fin.removeNth, Fin.succAbove, Fin.cons_succ]
        by_cases hlt : j'.castSucc < i
        · have hlt' : j'.succ.castSucc < i.succ := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
          rw [if_pos hlt', if_pos hlt]
          have heq : j'.succ.castSucc = j'.castSucc.succ := by ext; simp
          rw [heq, Fin.cons_succ]
        · have hlt' : ¬ (j'.succ.castSucc < i.succ) := by
            simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega
          rw [if_neg hlt', if_neg hlt, Fin.cons_succ]
    simp only [Fin.val_zero, pow_zero, one_zsmul, Fin.cons_zero, hr0, Fin.cons_succ, hrsucc,
      Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    conv_lhs => arg 2; rw [Fin.sum_univ_succ]; arg 1; rw [Fin.sum_univ_succ]
    have h00 : ¬ ((0 : Fin (m + 3)) < 0) := lt_irrefl _
    simp only [h00, dite_false, zero_add]
    have hi0 : (∑ j : Fin (m + 2),
        if h : (0 : Fin (m + 3)) < j.succ then
          ((-1 : ℤ) ^ ((0 : Fin (m + 3)).val + (j.succ : ℕ))) •
            ω (Fin.cons ⁅Fin.cons (α := fun _ => 𝔤) x v 0, Fin.cons (α := fun _ => 𝔤) x v j.succ⁆
              ((⟨(0 : Fin (m + 3)).val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.succ.isLt)⟩ : Fin (m + 2)).removeNth
                (j.succ.removeNth (Fin.cons (α := fun _ => 𝔤) x v))))
        else 0) =
        -(∑ j : Fin (m + 2), ω (Function.update v j ⁅x, v j⁆)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hpos : (0 : Fin (m + 3)) < j.succ := Fin.succ_pos j
      rw [dif_pos hpos]
      simp only [Fin.val_zero, zero_add, Fin.val_succ, pow_succ, mul_neg, mul_one, neg_smul,
        Fin.cons_zero, Fin.cons_succ]
      congr 1
      have hrem : (⟨0, lt_of_lt_of_le hpos (Nat.le_of_lt_succ j.succ.isLt)⟩ : Fin (m + 2)).removeNth
          (j.succ.removeNth (Fin.cons (α := fun _ => 𝔤) x v)) = j.removeNth v := by
        rw [hrsucc]
        funext r; simp [Fin.removeNth, Fin.succAbove]
      rw [hrem]
      exact alt_cons_removeNth ω ⁅x, v j⁆ v j
    rw [hi0]
    have hisucc : (∑ a : Fin (m + 2), ∑ j : Fin (m + 3),
        if h : a.succ < j then
          ((-1 : ℤ) ^ ((a.succ : ℕ) + (j : ℕ))) •
            ω (Fin.cons ⁅Fin.cons (α := fun _ => 𝔤) x v a.succ, Fin.cons (α := fun _ => 𝔤) x v j⁆
              ((⟨(a.succ : ℕ), lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 2)).removeNth
                (j.removeNth (Fin.cons (α := fun _ => 𝔤) x v))))
        else 0) =
        -(∑ a : Fin (m + 2), ∑ b : Fin (m + 2),
          if h : a < b then
            ((-1 : ℤ) ^ ((a : ℕ) + (b : ℕ))) •
              (interior x ω) (Fin.cons ⁅v a, v b⁆
                ((⟨a.val, lt_of_lt_of_le h (Nat.le_of_lt_succ b.isLt)⟩ : Fin (m + 1)).removeNth
                  (b.removeNth v)))
          else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_succ, ← Finset.sum_neg_distrib]
      have hnot0 : ¬ (a.succ < (0 : Fin (m + 3))) := not_lt.mpr (Fin.zero_le _)
      rw [dif_neg hnot0, zero_add]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a < b
      · have hab' : a.succ < b.succ := Fin.succ_lt_succ_iff.mpr hab
        rw [dif_pos hab', dif_pos hab]
        simp only [Fin.cons_succ, interior_apply]
        have hrem : (⟨(a.succ : ℕ), lt_of_lt_of_le hab' (Nat.le_of_lt_succ b.succ.isLt)⟩ : Fin (m + 2)).removeNth
            (b.succ.removeNth (Fin.cons (α := fun _ => 𝔤) x v)) =
            Fin.cons x ((⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ : Fin (m + 1)).removeNth (b.removeNth v)) := by
          rw [hrsucc]
          let a' : Fin (m + 1) := ⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
          have ha_eq : (⟨(a.succ : ℕ), lt_of_lt_of_le hab' (Nat.le_of_lt_succ b.succ.isLt)⟩ : Fin (m + 2)) = a'.succ := by
            ext; simp [a']
          rw [ha_eq]
          funext r
          refine Fin.cases ?_ ?_ r
          · simp [Fin.removeNth, Fin.succAbove]
          · intro r'
            have hbv := b.removeNth v
            change Fin.cons (α := fun _ => 𝔤) x (b.removeNth v) (a'.succ.succAbove r'.succ) =
              b.removeNth v (a'.succAbove r')
            by_cases hlt : r'.castSucc < a'
            · have h1 : a'.succ.succAbove r'.succ = (r'.castSucc).succ := by
                simp only [Fin.succAbove]
                rw [if_pos (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega)]
                ext; simp
              have h2 : a'.succAbove r' = r'.castSucc := by
                simp only [Fin.succAbove, if_pos hlt]
              rw [h1, h2, Fin.cons_succ]
            · have h1 : a'.succ.succAbove r'.succ = r'.succ.succ := by
                simp only [Fin.succAbove]
                rw [if_neg (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt ⊢; omega)]
              have h2 : a'.succAbove r' = r'.succ := by
                simp only [Fin.succAbove, if_neg hlt]
              rw [h1, h2, Fin.cons_succ]
        rw [hrem]
        let u := (⟨a.val, lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩ : Fin (m + 1)).removeNth (b.removeNth v)
        have hswap : Fin.cons ⁅v a, v b⁆ (Fin.cons x u) =
            (Fin.cons x (Fin.cons ⁅v a, v b⁆ u)) ∘ Equiv.swap 0 1 := by
          funext r
          refine Fin.cases ?_ ?_ r
          · simp [Equiv.swap_apply_left]
          · intro r'
            refine Fin.cases ?_ ?_ r'
            · simp [Equiv.swap_apply_right]
            · intro r''
              have hne0 : r''.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
              have hne1 : r''.succ.succ ≠ (1 : Fin (m + 2)) := by
                intro h; have := congr_arg Fin.val h; simp at this
              simp [Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [hswap, ω.map_swap _ Fin.zero_ne_one]
        have hpow : ((a.succ : ℕ) + (b.succ : ℕ)) = ((a : ℕ) + (b : ℕ)) + 2 := by
          simp; omega
        rw [hpow, pow_add]
        simp [smul_neg, u]
      · have hab' : ¬ (a.succ < b.succ) := fun h => hab (Fin.succ_lt_succ_iff.mp h)
        rw [dif_neg hab', dif_neg hab, neg_zero]
    rw [hisucc]
    simp only [interior_apply]
    abel

private lemma ceDiffFun_alternating :
    ∀ (n : ℕ) (ω : AlternatingMap k 𝔤 A (Fin n)),
      ∃ η : AlternatingMap k 𝔤 A (Fin (n + 1)), ⇑η = ceDiffFun ⇑ω
  | 0, ω => by
    refine ⟨{
      toFun := ceDiffFun ⇑ω
      map_update_add' := fun v i x y => by
        have hi : i = 0 := Fin.eq_zero i; subst hi
        simp [ceDiffFun, add_lie]
      map_update_smul' := fun v i c x => by
        have hi : i = 0 := Fin.eq_zero i; subst hi
        simp [ceDiffFun, smul_lie]
      map_eq_zero_of_eq' := fun v {a b} _ hne => absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) hne
    }, rfl⟩
  | m + 1, ω => by
    have hslice : ∀ x : 𝔤, ∃ η : AlternatingMap k 𝔤 A (Fin (m + 1)),
        ∀ v : Fin (m + 1) → 𝔤, η v = ceDiffFun ⇑ω (Fin.cons x v) := by
      intro x
      rcases ceDiffFun_alternating m (interior x ω) with ⟨dι, hdι⟩
      refine ⟨lieDeriv x ω - dι, fun v => ?_⟩
      rw [ceDiffFun_cons, AlternatingMap.sub_apply, hdι]
    have hcons_zero : ∀ (x : 𝔤) (w : Fin m → 𝔤),
        ceDiffFun ⇑ω (Fin.cons x (Fin.cons x w)) = 0 := by
      intro x w
      cases m with
      | zero =>
        rw [ceDiffFun_cons]
        simp only [lieDeriv_apply, ceDiffFun, interior_apply]
        rw [Fin.sum_univ_one]
        have hupd : Function.update (Fin.cons (α := fun _ => 𝔤) x w) 0 ⁅x, Fin.cons (α := fun _ => 𝔤) x w 0⁆ =
            Function.update (Fin.cons (α := fun _ => 𝔤) x w) 0 0 := by
          simp
        have hzero0 : ω (Function.update (Fin.cons (α := fun _ => 𝔤) x w) 0 0) = 0 :=
          ω.map_coord_zero (m := Function.update (Fin.cons (α := fun _ => 𝔤) x w) 0 0) 0 (by simp)
        rw [hupd, hzero0, sub_zero]
        have hw : w = Fin.elim0 := Subsingleton.elim _ _
        subst hw
        exact sub_self _
      | succ m' =>
        rw [ceDiffFun_cons, ceDiffFun_cons]
        have h1 : (lieDeriv x ω) (Fin.cons x w) = (interior x (lieDeriv x ω)) w := rfl
        have hcoe0 : ⇑(0 : AlternatingMap k 𝔤 A (Fin m')) = 0 := rfl
        rw [h1, interior_self, hcoe0, ceDiffFun_zero, Pi.zero_apply, sub_zero]
        have hcomm := congr_arg (fun f => f w) (lieDeriv_interior_comm x x ω)
        simp only [AlternatingMap.sub_apply, lie_self, interior_apply] at hcomm
        have hzero : ω (Fin.cons 0 w) = 0 := ω.map_coord_zero 0 (by simp)
        rw [hzero] at hcomm
        exact sub_eq_zero.mpr (sub_eq_zero.mp hcomm).symm
    refine ⟨{
      toFun := ceDiffFun ⇑ω
      map_update_add' := fun v i x y => by
        refine Fin.cases ?_ ?_ i
        · have hxy : Function.update v 0 (x + y) = Fin.cons (x + y) (Fin.tail v) := by
            funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
          have hx : Function.update v 0 x = Fin.cons x (Fin.tail v) := by
            funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
          have hy : Function.update v 0 y = Fin.cons y (Fin.tail v) := by
            funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
          have hcoe_add : ⇑(interior x ω + interior y ω) = ⇑(interior x ω) + ⇑(interior y ω) := rfl
          rw [hxy, hx, hy, ceDiffFun_cons, ceDiffFun_cons, ceDiffFun_cons,
            lieDeriv_add_left, interior_add, AlternatingMap.add_apply, hcoe_add,
            ceDiffFun_add, Pi.add_apply]
          abel
        · intro j
          rcases hslice (v 0) with ⟨η, hη⟩
          have h1 : Function.update v j.succ (x + y) = Fin.cons (v 0) (Function.update (Fin.tail v) j (x + y)) := by
            funext r; refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro r'; by_cases hr : r' = j <;> simp [hr, Fin.tail]
          have h2 : Function.update v j.succ x = Fin.cons (v 0) (Function.update (Fin.tail v) j x) := by
            funext r; refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro r'; by_cases hr : r' = j <;> simp [hr, Fin.tail]
          have h3 : Function.update v j.succ y = Fin.cons (v 0) (Function.update (Fin.tail v) j y) := by
            funext r; refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro r'; by_cases hr : r' = j <;> simp [hr, Fin.tail]
          rw [h1, h2, h3, ← hη, ← hη, ← hη, η.map_update_add]
      map_update_smul' := fun v i c x => by
        refine Fin.cases ?_ ?_ i
        · have hcx : Function.update v 0 (c • x) = Fin.cons (c • x) (Fin.tail v) := by
            funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
          have hx : Function.update v 0 x = Fin.cons x (Fin.tail v) := by
            funext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
          have hcoe_smul : ⇑(c • interior x ω) = c • ⇑(interior x ω) := rfl
          rw [hcx, hx, ceDiffFun_cons, ceDiffFun_cons, lieDeriv_smul_left, interior_smul,
            AlternatingMap.smul_apply]
          have hsmul_ce : ∀ {r : ℕ} (f : (Fin r → 𝔤) → A),
              ceDiffFun (c • f) = c • ceDiffFun f := by
            intro r f
            cases r with
            | zero => funext u; simp [ceDiffFun, lie_smul]
            | succ r' =>
              funext u
              simp only [ceDiffFun, Pi.smul_apply, lie_smul, smul_add, Finset.smul_sum]
              congr 1
              · refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_comm]
              · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
                split_ifs
                · rw [smul_comm]
                · simp
          rw [hcoe_smul, hsmul_ce, Pi.smul_apply, smul_sub]
        · intro j
          rcases hslice (v 0) with ⟨η, hη⟩
          have h1 : Function.update v j.succ (c • x) = Fin.cons (v 0) (Function.update (Fin.tail v) j (c • x)) := by
            funext r; refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro r'; by_cases hr : r' = j <;> simp [hr, Fin.tail]
          have h2 : Function.update v j.succ x = Fin.cons (v 0) (Function.update (Fin.tail v) j x) := by
            funext r; refine Fin.cases ?_ ?_ r
            · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
            · intro r'; by_cases hr : r' = j <;> simp [hr, Fin.tail]
          rw [h1, h2, ← hη, ← hη, η.map_update_smul]
      map_eq_zero_of_eq' := fun v {a b} hab hne => by
        rcases hslice (v 0) with ⟨η, hη⟩
        have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        rw [hv, ← hη]
        revert hab hne
        refine Fin.cases ?_ ?_ a
        · refine Fin.cases ?_ ?_ b
          · intro _ h; exact absurd rfl h
          · intro j hab _
            have htail : Fin.tail v j = v 0 := hab.symm
            by_cases hj0 : j = 0
            · subst hj0
              have ht2 : Fin.tail v = Fin.cons (v 0) (Fin.tail (Fin.tail v)) := by
                rw [← htail]; exact (Fin.cons_self_tail (Fin.tail v)).symm
              rw [ht2, hη]
              exact hcons_zero (v 0) (Fin.tail (Fin.tail v))
            · have hsw := η.map_swap (Fin.tail v) (Ne.symm hj0)
              have ht2 : (Fin.tail v ∘ Equiv.swap 0 j) =
                  Fin.cons (v 0) (Fin.tail (Fin.tail v ∘ Equiv.swap 0 j)) := by
                have h0 : (Fin.tail v ∘ Equiv.swap 0 j) 0 = v 0 := by
                  simp [Equiv.swap_apply_left, htail]
                rw [← h0]; exact (Fin.cons_self_tail _).symm
              have hz : η (Fin.tail v ∘ Equiv.swap 0 j) = 0 := by
                rw [ht2, hη]; exact hcons_zero (v 0) _
              rw [hz] at hsw
              exact neg_eq_zero.mp hsw.symm
        · intro i
          refine Fin.cases ?_ ?_ b
          · intro hab _
            have htail : Fin.tail v i = v 0 := hab
            by_cases hi0 : i = 0
            · subst hi0
              have ht2 : Fin.tail v = Fin.cons (v 0) (Fin.tail (Fin.tail v)) := by
                rw [← htail]; exact (Fin.cons_self_tail (Fin.tail v)).symm
              rw [ht2, hη]
              exact hcons_zero (v 0) (Fin.tail (Fin.tail v))
            · have hsw := η.map_swap (Fin.tail v) (Ne.symm hi0)
              have ht2 : (Fin.tail v ∘ Equiv.swap 0 i) =
                  Fin.cons (v 0) (Fin.tail (Fin.tail v ∘ Equiv.swap 0 i)) := by
                have h0 : (Fin.tail v ∘ Equiv.swap 0 i) 0 = v 0 := by
                  simp [Equiv.swap_apply_left, htail]
                rw [← h0]; exact (Fin.cons_self_tail _).symm
              have hz : η (Fin.tail v ∘ Equiv.swap 0 i) = 0 := by
                rw [ht2, hη]; exact hcons_zero (v 0) _
              rw [hz] at hsw
              exact neg_eq_zero.mp hsw.symm
          · intro j hab hne
            have hij : i ≠ j := fun h => hne (congr_arg Fin.succ h)
            exact η.map_eq_zero_of_eq (Fin.tail v) hab hij
    }, rfl⟩

private noncomputable def ceDiff {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) :
    AlternatingMap k 𝔤 A (Fin (n + 1)) :=
  Classical.choose (ceDiffFun_alternating n ω)

private lemma ceDiff_coe {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)) :
    ⇑(ceDiff ω) = ceDiffFun ⇑ω :=
  Classical.choose_spec (ceDiffFun_alternating n ω)

private lemma ceDiff_sub {r : ℕ} (α β : AlternatingMap k 𝔤 A (Fin r)) :
    ceDiff (α - β) = ceDiff α - ceDiff β := by
  ext u
  have hsub : ⇑(α - β) + ⇑β = ⇑α := by funext w; simp
  have hadd := congr_fun (ceDiffFun_add ⇑(α - β) ⇑β) u
  rw [hsub] at hadd
  simp only [AlternatingMap.sub_apply, ceDiff_coe]
  rw [hadd]
  simp only [Pi.add_apply]
  abel

private lemma ceDiff_cartan (x : 𝔤) {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin (n + 1))) :
    interior x (ceDiff ω) + ceDiff (interior x ω) = lieDeriv x ω := by
  ext v
  simp only [AlternatingMap.add_apply, interior_apply, ceDiff_coe]
  rw [ceDiffFun_cons]
  abel

private lemma ceDiff_cartan_zero (x : 𝔤) (ω : AlternatingMap k 𝔤 A (Fin 0)) :
    interior x (ceDiff ω) = lieDeriv x ω := by
  ext v
  simp only [interior_apply, ceDiff_coe, ceDiffFun, lieDeriv_apply]
  have hv : v = Fin.elim0 := Subsingleton.elim _ _
  subst hv
  simp

private lemma lieDeriv_ceDiff_comm (x : 𝔤) :
    ∀ {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)),
      lieDeriv x (ceDiff ω) = ceDiff (lieDeriv x ω)
  | 0, ω => by
    ext v
    have hv : v = Fin.cons (v 0) Fin.elim0 := by
      funext i; have hi : i = 0 := Fin.eq_zero i; subst hi; simp
    rw [hv]
    change interior (v 0) (lieDeriv x (ceDiff ω)) Fin.elim0 =
      interior (v 0) (ceDiff (lieDeriv x ω)) Fin.elim0
    congr 1
    have h1 := lieDeriv_interior_comm x (v 0) (ceDiff ω)
    have h2 : interior (v 0) (lieDeriv x (ceDiff ω)) =
        lieDeriv x (interior (v 0) (ceDiff ω)) - interior ⁅x, v 0⁆ (ceDiff ω) := by
      rw [← h1]; abel
    rw [h2, ceDiff_cartan_zero, ceDiff_cartan_zero, ceDiff_cartan_zero, ← lieDeriv_comm]
    abel
  | m + 1, ω => by
    ext v
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv]
    change interior (v 0) (lieDeriv x (ceDiff ω)) (Fin.tail v) =
      interior (v 0) (ceDiff (lieDeriv x ω)) (Fin.tail v)
    congr 1
    let y := v 0
    have h1 : interior y (lieDeriv x (ceDiff ω)) =
        lieDeriv x (interior y (ceDiff ω)) - interior ⁅x, y⁆ (ceDiff ω) := by
      have hc := lieDeriv_interior_comm x y (ceDiff ω)
      rw [← hc]; abel
    have h2 : interior y (ceDiff ω) = lieDeriv y ω - ceDiff (interior y ω) := by
      have hc := ceDiff_cartan y ω
      rw [← hc]; abel
    have h3 : interior ⁅x, y⁆ (ceDiff ω) = lieDeriv ⁅x, y⁆ ω - ceDiff (interior ⁅x, y⁆ ω) := by
      have hc := ceDiff_cartan ⁅x, y⁆ ω
      rw [← hc]; abel
    have h4 : interior y (ceDiff (lieDeriv x ω)) =
        lieDeriv y (lieDeriv x ω) - ceDiff (interior y (lieDeriv x ω)) := by
      have hc := ceDiff_cartan y (lieDeriv x ω)
      rw [← hc]; abel
    have hld_sub : ∀ {r : ℕ} (α β : AlternatingMap k 𝔤 A (Fin r)),
        lieDeriv x (α - β) = lieDeriv x α - lieDeriv x β := by
      intro r α β; ext u
      change ⁅x, α u - β u⁆ - ∑ i : Fin r, (α (Function.update u i ⁅x, u i⁆) - β (Function.update u i ⁅x, u i⁆)) =
        (⁅x, α u⁆ - ∑ i : Fin r, α (Function.update u i ⁅x, u i⁆)) -
        (⁅x, β u⁆ - ∑ i : Fin r, β (Function.update u i ⁅x, u i⁆))
      rw [lie_sub, Finset.sum_sub_distrib]
      abel
    rw [h1, h2, h3, h4, hld_sub, lieDeriv_ceDiff_comm x (interior y ω),
      ← lieDeriv_interior_comm x y ω, ceDiff_sub, ← lieDeriv_comm x y ω]
    abel

private lemma ceDiff_comp_ceDiff :
    ∀ {n : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n)),
      ceDiff (ceDiff ω) = 0
  | 0, ω => by
    ext v
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv, AlternatingMap.zero_apply]
    change interior (v 0) (ceDiff (ceDiff ω)) (Fin.tail v) = 0
    have h1 : interior (v 0) (ceDiff (ceDiff ω)) =
        lieDeriv (v 0) (ceDiff ω) - ceDiff (interior (v 0) (ceDiff ω)) := by
      have hc := ceDiff_cartan (v 0) (ceDiff ω)
      rw [← hc]; abel
    rw [h1, ceDiff_cartan_zero, lieDeriv_ceDiff_comm, sub_self, AlternatingMap.zero_apply]
  | m + 1, ω => by
    ext v
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv, AlternatingMap.zero_apply]
    change interior (v 0) (ceDiff (ceDiff ω)) (Fin.tail v) = 0
    have h1 : interior (v 0) (ceDiff (ceDiff ω)) =
        lieDeriv (v 0) (ceDiff ω) - ceDiff (interior (v 0) (ceDiff ω)) := by
      have hc := ceDiff_cartan (v 0) (ceDiff ω)
      rw [← hc]; abel
    have h2 : interior (v 0) (ceDiff ω) = lieDeriv (v 0) ω - ceDiff (interior (v 0) ω) := by
      have hc := ceDiff_cartan (v 0) ω
      rw [← hc]; abel
    rw [h1, h2, ceDiff_sub, lieDeriv_ceDiff_comm, ceDiff_comp_ceDiff (interior (v 0) ω),
      sub_zero, sub_self, AlternatingMap.zero_apply]

end CartanCalculus

section FourTermDecomp

variable {k 𝔤 A : Type} [CommRing k] [LieRing 𝔤] [LieAlgebra k 𝔤]
  [AddCommGroup A] [Module k A] [LieRingModule 𝔤 A] [LieModule k 𝔤 A]

private lemma card_filter_removeNth {n : ℕ} (s : Fin (n + 1) → Fin 3) (i : Fin (n + 1)) (c : Fin 3) :
    (Finset.univ.filter (fun r : Fin n => i.removeNth s r = c)).card + (if s i = c then 1 else 0) =
      (Finset.univ.filter (fun r : Fin (n + 1) => s r = c)).card := by
  have hbij : (Finset.univ.filter (fun r : Fin n => i.removeNth s r = c)).card =
      ((Finset.univ.erase i).filter (fun r : Fin (n + 1) => s r = c)).card := by
    refine Finset.card_bij (fun r _ => i.succAbove r) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and] at hr ⊢
      exact ⟨i.succAbove_ne r, hr⟩
    · intro r₁ _ r₂ _ h
      exact i.succAbove_right_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hj
      rcases Fin.exists_succAbove_eq hj.1 with ⟨r, hr⟩
      refine ⟨r, ?_, hr⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [Fin.removeNth, hr] using hj.2
  rw [hbij]
  have hpart : Finset.univ.filter (fun r : Fin (n + 1) => s r = c) =
      (Finset.univ.erase i).filter (fun r => s r = c) ∪
      (if s i = c then {i} else ∅) := by
    ext j
    by_cases hji : j = i
    · subst hji; split_ifs with h <;> simp [h]
    · split_ifs <;> simp [hji]
  rw [hpart, Finset.card_union_of_disjoint]
  · split_ifs <;> simp
  · rw [Finset.disjoint_left]
    intro j hj1 hj2
    simp only [Finset.mem_filter, Finset.mem_erase] at hj1
    split_ifs at hj2
    · exact hj1.1.1 (Finset.mem_singleton.mp hj2)
    · exact absurd hj2 (Finset.notMem_empty j)

private lemma card_filter_cons {n : ℕ} (c₀ : Fin 3) (s : Fin n → Fin 3) (c : Fin 3) :
    (Finset.univ.filter (fun r : Fin (n + 1) => Fin.cons (α := fun _ => Fin 3) c₀ s r = c)).card =
      (Finset.univ.filter (fun r : Fin n => s r = c)).card + (if c₀ = c then 1 else 0) := by
  have h := card_filter_removeNth (Fin.cons (α := fun _ => Fin 3) c₀ s) 0 c
  have hr : (0 : Fin (n + 1)).removeNth (Fin.cons (α := fun _ => Fin 3) c₀ s) = s := by
    funext r; simp [Fin.removeNth, Fin.succAbove]
  rw [hr, Fin.cons_zero] at h
  exact h.symm

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private lemma triProj_ceDiff_eq_zero_core (T : TriangularDecomposition k 𝔤)
    {n p q r p' q' r' : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n))
    (hω : triProjFun T p q r ⇑ω = ⇑ω)
    (hnot : ¬ ((p' = p + 1 ∧ q' = q ∧ r' = r) ∨
               (p' = p ∧ q' = q + 1 ∧ r' = r) ∨
               (p' = p ∧ q' = q ∧ r' = r + 1) ∨
               (1 ≤ q ∧ p' = p + 1 ∧ q' = q - 1 ∧ r' = r + 1))) :
    triProjFun T p' q' r' (ceDiffFun ⇑ω) = 0 := by
  funext v
  simp only [triProjFun, Pi.zero_apply]
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs with hs
  · let w : Fin (n + 1) → 𝔤 := fun i => T.proj (s i) (v i)
    have hw : ∀ i, T.proj (s i) (w i) = w i := fun i => T.proj_idem (s i) (v i)
    cases n with
    | zero =>
      simp only [ceDiffFun]
      have h0 : ω Fin.elim0 = 0 := by
        refine pure_eval_eq_zero T hω Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) ?_
        intro hpqr
        simp only [Finset.eq_empty_of_isEmpty, Finset.card_empty] at hpqr
        have heq : Fin.cons (α := fun _ => Fin 3) (s 0) Fin.elim0 = s := by
          funext i; have hi : i = 0 := Fin.eq_zero i; subst hi; simp
        have htot0 : (Finset.univ.filter (fun i : Fin 1 => s i = 0)).card = (if s 0 = 0 then 1 else 0) := by
          have := card_filter_cons (s 0) Fin.elim0 0
          rw [heq] at this; simpa [Finset.eq_empty_of_isEmpty] using this
        have htot1 : (Finset.univ.filter (fun i : Fin 1 => s i = 1)).card = (if s 0 = 1 then 1 else 0) := by
          have := card_filter_cons (s 0) Fin.elim0 1
          rw [heq] at this; simpa [Finset.eq_empty_of_isEmpty] using this
        have htot2 : (Finset.univ.filter (fun i : Fin 1 => s i = 2)).card = (if s 0 = 2 then 1 else 0) := by
          have := card_filter_cons (s 0) Fin.elim0 2
          rw [heq] at this; simpa [Finset.eq_empty_of_isEmpty] using this
        rw [htot0, htot1, htot2] at hs
        rcases fin3_cases (s 0) with h | h | h <;>
          simp [h] at hs hpqr <;> exact hnot (by omega)
      rw [h0, lie_zero]
    | succ m =>
      simp only [ceDiffFun]
      have hterm1 : ∀ i : Fin (m + 2), ω (i.removeNth w) = 0 := by
        intro i
        refine pure_eval_eq_zero T hω (i.removeNth s) (i.removeNth w) (fun j => hw _) ?_
        intro hpqr
        have c0 := card_filter_removeNth s i 0
        have c1 := card_filter_removeNth s i 1
        have c2 := card_filter_removeNth s i 2
        rw [hpqr.1, hs.1] at c0
        rw [hpqr.2.1, hs.2.1] at c1
        rw [hpqr.2.2, hs.2.2] at c2
        rcases fin3_cases (s i) with h | h | h <;> simp [h] at c0 c1 c2 <;> exact hnot (by omega)
      have hsum1 : (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • ⁅w i, ω (i.removeNth w)⁆) = 0 := by
        refine Finset.sum_eq_zero fun i _ => by rw [hterm1 i, lie_zero, smul_zero]
      have hsum2 : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
          if h : i < j then
            ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
              ω (Fin.cons ⁅w i, w j⁆
                ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth
                  (j.removeNth w)))
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · let i' : Fin (m + 1) := ⟨i.val, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
          let rest_w := i'.removeNth (j.removeNth w)
          let rest_s := i'.removeNth (j.removeNth s)
          have hsi_eq : j.removeNth s i' = s i := by
            simp only [Fin.removeNth, Fin.succAbove]
            have hlt : i'.castSucc < j := hij
            rw [if_pos hlt]
            rfl
          have hbr : ⁅w i, w j⁆ =
              T.proj 0 ⁅w i, w j⁆ + T.proj 1 ⁅w i, w j⁆ + T.proj 2 ⁅w i, w j⁆ :=
            (T.sum_proj _).symm
          have hsplit : ω (Fin.cons ⁅w i, w j⁆ rest_w) =
              ω (Fin.cons (T.proj 0 ⁅w i, w j⁆) rest_w) +
              ω (Fin.cons (T.proj 1 ⁅w i, w j⁆) rest_w) +
              ω (Fin.cons (T.proj 2 ⁅w i, w j⁆) rest_w) := by
            conv_lhs => rw [hbr]
            have h1 : ∀ a b : 𝔤,
                ω (Fin.cons (a + b) rest_w) = ω (Fin.cons a rest_w) + ω (Fin.cons b rest_w) := by
              intro a b
              have ha := ω.map_update_add (Fin.cons 0 rest_w) 0 a b
              simpa [Fin.update_cons_zero] using ha
            rw [h1, h1]
          have hpart_zero : ∀ c : Fin 3, ω (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) = 0 := by
            intro c
            have hcount : ∀ c₀ : Fin 3,
                (Finset.univ.filter (fun r : Fin (m + 1) => Fin.cons (α := fun _ => Fin 3) c rest_s r = c₀)).card +
                  (if s i = c₀ then 1 else 0) + (if s j = c₀ then 1 else 0) =
                (Finset.univ.filter (fun r : Fin (m + 2) => s r = c₀)).card +
                  (if c = c₀ then 1 else 0) := by
              intro c₀
              have h1 := card_filter_cons c rest_s c₀
              have h2 := card_filter_removeNth (j.removeNth s) i' c₀
              have h3 := card_filter_removeNth s j c₀
              rw [hsi_eq] at h2
              dsimp only [rest_s] at h1 ⊢
              rw [h1, ← h3, ← h2]
              omega
            have hvanish : T.proj c ⁅w i, w j⁆ = 0 → ω (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) = 0 := by
              intro h0; rw [h0]; exact ω.map_coord_zero 0 rfl
            have hdeg : ¬ ((Finset.univ.filter (fun t => Fin.cons (α := fun _ => Fin 3) c rest_s t = 0)).card = p ∧
                           (Finset.univ.filter (fun t => Fin.cons (α := fun _ => Fin 3) c rest_s t = 1)).card = q ∧
                           (Finset.univ.filter (fun t => Fin.cons (α := fun _ => Fin 3) c rest_s t = 2)).card = r) →
                ω (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) = 0 := by
              intro hne
              refine pure_eval_eq_zero T hω (Fin.cons (α := fun _ => Fin 3) c rest_s)
                (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) ?_ hne
              intro t
              refine Fin.cases ?_ ?_ t
              · exact T.proj_idem c _
              · intro t'; exact hw _
            have h0 := hcount 0; rw [hs.1] at h0
            have h1 := hcount 1; rw [hs.2.1] at h1
            have h2 := hcount 2; rw [hs.2.2] at h2
            rcases fin3_cases (s i) with hsi | hsi | hsi <;>
            rcases fin3_cases (s j) with hsj | hsj | hsj <;>
            rcases fin3_cases c with hc | hc | hc
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (1 : Fin 3) ≠ 0) (by simp only [w, hsi, hsj]; exact T.bracket_neg_neg _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (2 : Fin 3) ≠ 0) (by simp only [w, hsi, hsj]; exact T.bracket_neg_neg _ _))
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (1 : Fin 3) ≠ 0) (by simp only [w, hsi, hsj]; exact proj_bracket_neg_zero T _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (2 : Fin 3) ≠ 0) (by simp only [w, hsi, hsj]; exact proj_bracket_neg_zero T _ _))
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (1 : Fin 3) ≠ 0) (by simp only [w, hsi, hsj]; exact T.bracket_zero_neg _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (2 : Fin 3) ≠ 0) (by simp only [w, hsi, hsj]; exact T.bracket_zero_neg _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (0 : Fin 3) ≠ 1) (by simp only [w, hsi, hsj]; exact T.bracket_zero_zero _ _))
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (2 : Fin 3) ≠ 1) (by simp only [w, hsi, hsj]; exact T.bracket_zero_zero _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (0 : Fin 3) ≠ 2) (by simp only [w, hsi, hsj]; exact T.bracket_zero_pos _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (1 : Fin 3) ≠ 2) (by simp only [w, hsi, hsj]; exact T.bracket_zero_pos _ _))
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (0 : Fin 3) ≠ 2) (by simp only [w, hsi, hsj]; exact proj_bracket_pos_zero T _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (1 : Fin 3) ≠ 2) (by simp only [w, hsi, hsj]; exact proj_bracket_pos_zero T _ _))
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (0 : Fin 3) ≠ 2) (by simp only [w, hsi, hsj]; exact T.bracket_pos_pos _ _))
            · exact hvanish (by rw [hc]; exact proj_orth_of_eq T (by decide : (1 : Fin 3) ≠ 2) (by simp only [w, hsi, hsj]; exact T.bracket_pos_pos _ _))
            · exact hdeg fun hpqr => hnot (by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; omega)
          rw [hsplit, hpart_zero 0, hpart_zero 1, hpart_zero 2, add_zero, add_zero, smul_zero]
        · rfl
      rw [hsum1, hsum2, add_zero]
  · rfl

private lemma ceDiff_four_term (T : TriangularDecomposition k 𝔤)
    {n p q r : ℕ} (hpqr : p + q + r = n) (ω : AlternatingMap k 𝔤 A (Fin n))
    (hω : triProjFun T p q r ⇑ω = ⇑ω) (v : Fin (n + 1) → 𝔤) :
    ceDiffFun ⇑ω v =
      dMinus T p q r ⇑ω v + dZero T p q r ⇑ω v +
      dPlus T p q r ⇑ω v + dMixed T p q r ⇑ω v := by
  have hsum := triProjFun_sum T (ceDiff ω) v
  rw [ceDiff_coe] at hsum
  rw [← hsum]
  let f : ℕ → ℕ → ℕ → A := fun p' q' r' => triProjFun T p' q' r' (ceDiffFun ⇑ω) v
  change ∑ p' ∈ Finset.range (n + 2), ∑ q' ∈ Finset.range (n + 2), ∑ r' ∈ Finset.range (n + 2), f p' q' r' = _
  have hzero : ∀ p' q' r',
      ¬ ((p' = p + 1 ∧ q' = q ∧ r' = r) ∨
         (p' = p ∧ q' = q + 1 ∧ r' = r) ∨
         (p' = p ∧ q' = q ∧ r' = r + 1) ∨
         (1 ≤ q ∧ p' = p + 1 ∧ q' = q - 1 ∧ r' = r + 1)) →
      f p' q' r' = 0 := fun p' q' r' h => congr_fun (triProj_ceDiff_eq_zero_core T ω hω h) v
  have hp_mem : p ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hp1_mem : p + 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hq_mem : q ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hq1_mem : q + 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hr_mem : r ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have hr1_mem : r + 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
  have houter : ∀ p' ∈ Finset.range (n + 2), p' ≠ p → p' ≠ p + 1 →
      (∑ q' ∈ Finset.range (n + 2), ∑ r' ∈ Finset.range (n + 2), f p' q' r') = 0 := by
    intro p' _ h1 h2
    refine Finset.sum_eq_zero fun q' _ => Finset.sum_eq_zero fun r' _ => hzero p' q' r' (by omega)
  rw [← Finset.add_sum_erase _ _ hp_mem]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hp1_mem⟩)]
  have hrest_p : ∑ p' ∈ (Finset.range (n + 2)).erase p |>.erase (p + 1),
      ∑ q' ∈ Finset.range (n + 2), ∑ r' ∈ Finset.range (n + 2), f p' q' r' = 0 := by
    refine Finset.sum_eq_zero fun p' hp' => ?_
    have h1 := (Finset.mem_erase.mp hp').1
    have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp').2).1
    have h3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp').2).2
    exact houter p' h3 h2 h1
  rw [hrest_p, add_zero]
  have hp_eq : (∑ q' ∈ Finset.range (n + 2), ∑ r' ∈ Finset.range (n + 2), f p q' r') =
      f p (q + 1) r + f p q (r + 1) := by
    rw [← Finset.add_sum_erase _ _ hq1_mem]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hq_mem⟩)]
    have hrest_q : ∑ q' ∈ ((Finset.range (n + 2)).erase (q + 1)).erase q,
        ∑ r' ∈ Finset.range (n + 2), f p q' r' = 0 := by
      refine Finset.sum_eq_zero fun q' hq' => Finset.sum_eq_zero fun r' _ => ?_
      have h1 := (Finset.mem_erase.mp hq').1
      have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq').2).1
      exact hzero p q' r' (by omega)
    rw [hrest_q, add_zero]
    have hr_a : ∑ r' ∈ Finset.range (n + 2), f p (q + 1) r' = f p (q + 1) r := by
      rw [Finset.sum_eq_single r]
      · intro r' _ hne; exact hzero p (q + 1) r' (by omega)
      · intro h; exact absurd hr_mem h
    have hr_b : ∑ r' ∈ Finset.range (n + 2), f p q r' = f p q (r + 1) := by
      rw [Finset.sum_eq_single (r + 1)]
      · intro r' _ hne; exact hzero p q r' (by omega)
      · intro h; exact absurd hr1_mem h
    rw [hr_a, hr_b]
  have hp1_eq : (∑ q' ∈ Finset.range (n + 2), ∑ r' ∈ Finset.range (n + 2), f (p + 1) q' r') =
      f (p + 1) q r + dMixed T p q r ⇑ω v := by
    by_cases hqpos : 1 ≤ q
    · have hqm1_mem : q - 1 ∈ Finset.range (n + 2) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hq_mem]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by omega, hqm1_mem⟩)]
      have hrest_q : ∑ q' ∈ ((Finset.range (n + 2)).erase q).erase (q - 1),
          ∑ r' ∈ Finset.range (n + 2), f (p + 1) q' r' = 0 := by
        refine Finset.sum_eq_zero fun q' hq' => Finset.sum_eq_zero fun r' _ => ?_
        have h1 := (Finset.mem_erase.mp hq').1
        have h2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq').2).1
        exact hzero (p + 1) q' r' (by omega)
      rw [hrest_q, add_zero]
      have hr_a : ∑ r' ∈ Finset.range (n + 2), f (p + 1) q r' = f (p + 1) q r := by
        rw [Finset.sum_eq_single r]
        · intro r' _ hne; exact hzero (p + 1) q r' (by omega)
        · intro h; exact absurd hr_mem h
      have hr_b : ∑ r' ∈ Finset.range (n + 2), f (p + 1) (q - 1) r' = f (p + 1) (q - 1) (r + 1) := by
        rw [Finset.sum_eq_single (r + 1)]
        · intro r' _ hne; exact hzero (p + 1) (q - 1) r' (by omega)
        · intro h; exact absurd hr1_mem h
      rw [hr_a, hr_b]
      simp [dMixed, hqpos, f]
    · rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single r]
        · simp [dMixed, hqpos, f]
        · intro r' _ hne; exact hzero (p + 1) q r' (by omega)
        · intro h; exact absurd hr_mem h
      · intro q' _ hne; refine Finset.sum_eq_zero fun r' _ => hzero (p + 1) q' r' (by omega)
      · intro h; exact absurd hq_mem h
  rw [hp_eq, hp1_eq]
  simp only [dMinus, dZero, dPlus, f]
  abel

private lemma dMixed_zero_of_proj_zero (T : TriangularDecomposition k 𝔤)
    (hbr0 : ∀ x y : 𝔤, T.proj 1 ⁅T.proj 0 x, T.proj 2 y⁆ = 0)
    {n p q r : ℕ} (ω : AlternatingMap k 𝔤 A (Fin n))
    (hω : triProjFun T p q r ⇑ω = ⇑ω) :
    dMixed T p q r ⇑ω = 0 := by
  by_cases hq : 1 ≤ q
  · simp only [dMixed, if_pos hq]
    funext v
    simp only [triProjFun, Pi.zero_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hs
    · let w : Fin (n + 1) → 𝔤 := fun i => T.proj (s i) (v i)
      have hw : ∀ i, T.proj (s i) (w i) = w i := fun i => T.proj_idem (s i) (v i)
      cases n with
      | zero =>
        simp only [ceDiffFun]
        have h0 : ω Fin.elim0 = 0 := by
          refine pure_eval_eq_zero T hω Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) ?_
          intro hpqr
          simp only [Finset.eq_empty_of_isEmpty, Finset.card_empty] at hpqr
          omega
        rw [h0, lie_zero]
      | succ m =>
        simp only [ceDiffFun]
        have hterm1 : ∀ i : Fin (m + 2), ω (i.removeNth w) = 0 := by
          intro i
          refine pure_eval_eq_zero T hω (i.removeNth s) (i.removeNth w) (fun j => hw _) ?_
          intro hpqr
          have c0 := card_filter_removeNth s i 0
          have c1 := card_filter_removeNth s i 1
          have c2 := card_filter_removeNth s i 2
          rw [hpqr.1, hs.1] at c0
          rw [hpqr.2.1, hs.2.1] at c1
          rw [hpqr.2.2, hs.2.2] at c2
          rcases fin3_cases (s i) with h | h | h <;> simp [h] at c0 c1 c2 <;> omega
        have hsum1 : (∑ i : Fin (m + 2), ((-1 : ℤ) ^ (i : ℕ)) • ⁅w i, ω (i.removeNth w)⁆) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hterm1 i, lie_zero, smul_zero]
        have hsum2 : (∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
            if h : i < j then
              ((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) •
                ω (Fin.cons ⁅w i, w j⁆
                  ((⟨i.val, lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩ : Fin (m + 1)).removeNth
                    (j.removeNth w)))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
          split_ifs with hij
          · let i' : Fin (m + 1) := ⟨i.val, lt_of_lt_of_le hij (Nat.le_of_lt_succ j.isLt)⟩
            let rest_w := i'.removeNth (j.removeNth w)
            let rest_s := i'.removeNth (j.removeNth s)
            have hsi_eq : j.removeNth s i' = s i := by
              simp only [Fin.removeNth, Fin.succAbove]
              rw [if_pos (show i'.castSucc < j from hij)]; rfl
            have hbr : ⁅w i, w j⁆ =
                T.proj 0 ⁅w i, w j⁆ + T.proj 1 ⁅w i, w j⁆ + T.proj 2 ⁅w i, w j⁆ :=
              (T.sum_proj _).symm
            have hsplit : ω (Fin.cons ⁅w i, w j⁆ rest_w) =
                ω (Fin.cons (T.proj 0 ⁅w i, w j⁆) rest_w) +
                ω (Fin.cons (T.proj 1 ⁅w i, w j⁆) rest_w) +
                ω (Fin.cons (T.proj 2 ⁅w i, w j⁆) rest_w) := by
              conv_lhs => rw [hbr]
              have h1 : ∀ a b : 𝔤,
                  ω (Fin.cons (a + b) rest_w) = ω (Fin.cons a rest_w) + ω (Fin.cons b rest_w) := by
                intro a b
                have ha := ω.map_update_add (Fin.cons 0 rest_w) 0 a b
                simpa [Fin.update_cons_zero] using ha
              rw [h1, h1]
            have hpart_zero : ∀ c : Fin 3, ω (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) = 0 := by
              intro c
              have hcount : ∀ c₀ : Fin 3,
                  (Finset.univ.filter (fun r : Fin (m + 1) => Fin.cons (α := fun _ => Fin 3) c rest_s r = c₀)).card +
                    (if s i = c₀ then 1 else 0) + (if s j = c₀ then 1 else 0) =
                  (Finset.univ.filter (fun r : Fin (m + 2) => s r = c₀)).card +
                    (if c = c₀ then 1 else 0) := by
                intro c₀
                have h1 := card_filter_cons c rest_s c₀
                have h2 := card_filter_removeNth (j.removeNth s) i' c₀
                have h3 := card_filter_removeNth s j c₀
                rw [hsi_eq] at h2
                dsimp only [rest_s] at h1 ⊢
                rw [h1, ← h3, ← h2]
                omega
              have hvanish : T.proj c ⁅w i, w j⁆ = 0 → ω (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) = 0 := by
                intro h0; rw [h0]; exact ω.map_coord_zero 0 rfl
              have hdeg : ¬ ((Finset.univ.filter (fun t => Fin.cons (α := fun _ => Fin 3) c rest_s t = 0)).card = p ∧
                             (Finset.univ.filter (fun t => Fin.cons (α := fun _ => Fin 3) c rest_s t = 1)).card = q ∧
                             (Finset.univ.filter (fun t => Fin.cons (α := fun _ => Fin 3) c rest_s t = 2)).card = r) →
                  ω (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) = 0 := by
                intro hne
                refine pure_eval_eq_zero T hω (Fin.cons (α := fun _ => Fin 3) c rest_s)
                  (Fin.cons (T.proj c ⁅w i, w j⁆) rest_w) ?_ hne
                intro t; refine Fin.cases ?_ ?_ t
                · exact T.proj_idem c _
                · intro t'; exact hw _
              have h0 := hcount 0; rw [hs.1] at h0
              have h1 := hcount 1; rw [hs.2.1] at h1
              have h2 := hcount 2; rw [hs.2.2] at h2
              rcases fin3_cases (s i) with hsi | hsi | hsi <;>
              rcases fin3_cases (s j) with hsj | hsj | hsj <;>
              rcases fin3_cases c with hc | hc | hc
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hvanish (by simp only [w, hsi, hsj, hc]; exact hbr0 _ _)
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hvanish (by simp only [w, hsi, hsj, hc]; rw [← lie_skew, map_neg, hbr0, neg_zero])
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
              · exact hdeg fun hpqr => by rw [hpqr.1] at h0; rw [hpqr.2.1] at h1; rw [hpqr.2.2] at h2; simp [hsi, hsj, hc] at h0 h1 h2; try omega
            rw [hsplit, hpart_zero 0, hpart_zero 1, hpart_zero 2, add_zero, add_zero, smul_zero]
          · rfl
        rw [hsum1, hsum2, add_zero]
    · rfl
  · simp [dMixed, hq]

private lemma twisted_tricomplex_relations (T : TriangularDecomposition k 𝔤)
    {n p q r : ℕ} (hpqr : p + q + r = n) (ω : AlternatingMap k 𝔤 A (Fin n))
    (hω : triProjFun T p q r ⇑ω = ⇑ω) :
    dMinus T (p + 1) q r (dMinus T p q r ⇑ω) = 0 ∧
    dZero T p (q + 1) r (dZero T p q r ⇑ω) = 0 ∧
    dPlus T p q (r + 1) (dPlus T p q r ⇑ω) = 0 ∧
    dMixed T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) = 0 ∧
    dMinus T p (q + 1) r (dZero T p q r ⇑ω) +
      dZero T (p + 1) q r (dMinus T p q r ⇑ω) = 0 ∧
    dZero T p q (r + 1) (dPlus T p q r ⇑ω) +
      dPlus T p (q + 1) r (dZero T p q r ⇑ω) = 0 ∧
    dMinus T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) +
      dMixed T (p + 1) q r (dMinus T p q r ⇑ω) = 0 ∧
    dPlus T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) +
      dMixed T p q (r + 1) (dPlus T p q r ⇑ω) = 0 ∧
    dMinus T p q (r + 1) (dPlus T p q r ⇑ω) +
      dPlus T (p + 1) q r (dMinus T p q r ⇑ω) +
      dZero T (p + 1) (q - 1) (r + 1) (dMixed T p q r ⇑ω) +
      dMixed T p (q + 1) r (dZero T p q r ⇑ω) = 0 := by
  let ηM := triProjAlt T (p + 1) q r (ceDiff ω)
  let ηZ := triProjAlt T p (q + 1) r (ceDiff ω)
  let ηP := triProjAlt T p q (r + 1) (ceDiff ω)
  let ηX : AlternatingMap k 𝔤 A (Fin (n + 1)) :=
    if 1 ≤ q then triProjAlt T (p + 1) (q - 1) (r + 1) (ceDiff ω) else 0
  have hM_coe : ⇑ηM = dMinus T p q r ⇑ω := by simp [ηM, triProjAlt, dMinus, ceDiff_coe]
  have hZ_coe : ⇑ηZ = dZero T p q r ⇑ω := by simp [ηZ, triProjAlt, dZero, ceDiff_coe]
  have hP_coe : ⇑ηP = dPlus T p q r ⇑ω := by simp [ηP, triProjAlt, dPlus, ceDiff_coe]
  have hcoe0_n1 : ⇑(0 : AlternatingMap k 𝔤 A (Fin (n + 1))) = 0 := rfl
  have hX_coe : ⇑ηX = dMixed T p q r ⇑ω := by
    by_cases hq : 1 ≤ q
    · simp [ηX, hq, triProjAlt, dMixed, ceDiff_coe]
    · simp only [ηX, dMixed, if_neg hq, hcoe0_n1]
  have hM_pure : triProjFun T (p + 1) q r ⇑ηM = ⇑ηM := by
    have := triProjFun_idem_orth T (ceDiff ω) (p + 1) q r (p + 1) q r
    simpa [ηM, triProjAlt] using this
  have hZ_pure : triProjFun T p (q + 1) r ⇑ηZ = ⇑ηZ := by
    have := triProjFun_idem_orth T (ceDiff ω) p (q + 1) r p (q + 1) r
    simpa [ηZ, triProjAlt] using this
  have hP_pure : triProjFun T p q (r + 1) ⇑ηP = ⇑ηP := by
    have := triProjFun_idem_orth T (ceDiff ω) p q (r + 1) p q (r + 1)
    simpa [ηP, triProjAlt] using this
  have hX_pure : 1 ≤ q → triProjFun T (p + 1) (q - 1) (r + 1) ⇑ηX = ⇑ηX := by
    intro hq
    have := triProjFun_idem_orth T (ceDiff ω) (p + 1) (q - 1) (r + 1) (p + 1) (q - 1) (r + 1)
    simpa [ηX, hq, triProjAlt] using this
  have hd2_proj : ∀ a b c : ℕ,
      triProjFun T a b c (ceDiffFun ⇑ηM) +
      triProjFun T a b c (ceDiffFun ⇑ηZ) +
      triProjFun T a b c (ceDiffFun ⇑ηP) +
      triProjFun T a b c (ceDiffFun ⇑ηX) = 0 := by
    intro a b c
    have h4 : ceDiffFun ⇑ω = ⇑ηM + ⇑ηZ + ⇑ηP + ⇑ηX := by
      funext v
      simp only [Pi.add_apply, hM_coe, hZ_coe, hP_coe, hX_coe]
      exact ceDiff_four_term T hpqr ω hω v
    have hd2 : ceDiffFun (ceDiffFun ⇑ω) = 0 := by
      have hcoe0_n2 : ⇑(0 : AlternatingMap k 𝔤 A (Fin (n + 2))) = 0 := rfl
      have h0 := congr_arg DFunLike.coe (ceDiff_comp_ceDiff ω)
      rw [ceDiff_coe, ceDiff_coe, hcoe0_n2] at h0
      exact h0
    rw [h4, ceDiffFun_add, ceDiffFun_add, ceDiffFun_add] at hd2
    have hp := congr_arg (triProjFun T a b c) hd2
    rw [triProjFun_add, triProjFun_add, triProjFun_add, triProjFun_zero] at hp
    exact hp
  have hX_zero : ¬ (1 ≤ q) → ∀ a b c, triProjFun T a b c (ceDiffFun ⇑ηX) = 0 := by
    intro hq a b c
    have h0 : ⇑ηX = (0 : (Fin (n + 1) → 𝔤) → A) := by
      simp only [ηX, if_neg hq, hcoe0_n1]
    rw [h0, ceDiffFun_zero, triProjFun_zero]
  have hX_proj : ∀ a b c,
      ¬ ((1 ≤ q) ∧
         ((a = p + 2 ∧ b = q - 1 ∧ c = r + 1) ∨
          (a = p + 1 ∧ b = q ∧ c = r + 1) ∨
          (a = p + 1 ∧ b = q - 1 ∧ c = r + 2) ∨
          (2 ≤ q ∧ a = p + 2 ∧ b = q - 2 ∧ c = r + 2))) →
      triProjFun T a b c (ceDiffFun ⇑ηX) = 0 := by
    intro a b c hnot
    by_cases hq : 1 ≤ q
    · exact triProj_ceDiff_eq_zero_core T ηX (hX_pure hq) (by omega)
    · exact hX_zero hq a b c
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := hd2_proj (p + 2) q r
    rw [triProj_ceDiff_eq_zero_core T ηZ hZ_pure (by omega),
        triProj_ceDiff_eq_zero_core T ηP hP_pure (by omega),
        hX_proj (p + 2) q r (by omega)] at h
    simpa [dMinus, hM_coe] using h
  · have h := hd2_proj p (q + 2) r
    rw [triProj_ceDiff_eq_zero_core T ηM hM_pure (by omega),
        triProj_ceDiff_eq_zero_core T ηP hP_pure (by omega),
        hX_proj p (q + 2) r (by omega)] at h
    simpa [dZero, hZ_coe] using h
  · have h := hd2_proj p q (r + 2)
    rw [triProj_ceDiff_eq_zero_core T ηM hM_pure (by omega),
        triProj_ceDiff_eq_zero_core T ηZ hZ_pure (by omega),
        hX_proj p q (r + 2) (by omega)] at h
    simpa [dPlus, hP_coe] using h
  · by_cases hq2 : 2 ≤ q
    · have h := hd2_proj (p + 2) (q - 2) (r + 2)
      rw [triProj_ceDiff_eq_zero_core T ηM hM_pure (by omega),
          triProj_ceDiff_eq_zero_core T ηZ hZ_pure (by omega),
          triProj_ceDiff_eq_zero_core T ηP hP_pure (by omega)] at h
      have hq1 : 1 ≤ q - 1 := by omega
      have hqsub : q - 1 - 1 = q - 2 := by omega
      simpa [dMixed, hq1, hqsub, hX_coe] using h
    · have hq1 : ¬ (1 ≤ q - 1) := by omega
      simp [dMixed, hq1]
  · have h := hd2_proj (p + 1) (q + 1) r
    rw [triProj_ceDiff_eq_zero_core T ηP hP_pure (by omega),
        hX_proj (p + 1) (q + 1) r (by omega)] at h
    simp only [add_zero] at h
    rw [← hM_coe, ← hZ_coe, dMinus, dZero, ← h]; abel
  · have h := hd2_proj p (q + 1) (r + 1)
    rw [triProj_ceDiff_eq_zero_core T ηM hM_pure (by omega),
        hX_proj p (q + 1) (r + 1) (by omega)] at h
    simp only [zero_add, add_zero] at h
    rw [← hZ_coe, ← hP_coe, dZero, dPlus, ← h]; abel
  · by_cases hq : 1 ≤ q
    · have h := hd2_proj (p + 2) (q - 1) (r + 1)
      rw [triProj_ceDiff_eq_zero_core T ηZ hZ_pure (by omega),
          triProj_ceDiff_eq_zero_core T ηP hP_pure (by omega)] at h
      simp only [add_zero] at h
      rw [← hM_coe, ← hX_coe, dMinus, dMixed, if_pos hq, ← h]; abel
    · simp only [dMixed, if_neg hq, dMinus, ceDiffFun_zero, triProjFun_zero, add_zero]
  · by_cases hq : 1 ≤ q
    · have h := hd2_proj (p + 1) (q - 1) (r + 2)
      rw [triProj_ceDiff_eq_zero_core T ηM hM_pure (by omega),
          triProj_ceDiff_eq_zero_core T ηZ hZ_pure (by omega)] at h
      simp only [zero_add] at h
      rw [← hP_coe, ← hX_coe, dPlus, dMixed, if_pos hq, ← h]; abel
    · simp only [dMixed, if_neg hq, dPlus, ceDiffFun_zero, triProjFun_zero, add_zero]
  · have h := hd2_proj (p + 1) q (r + 1)
    have hq1 : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
    have hq1s : q + 1 - 1 = q := Nat.add_sub_cancel q 1
    by_cases hq : 1 ≤ q
    · have hq0 : q - 1 + 1 = q := Nat.sub_add_cancel hq
      rw [← hM_coe, ← hZ_coe, ← hP_coe, ← hX_coe]
      simp only [dMinus, dPlus, dZero, dMixed, if_pos hq1, hq1s, hq0]
      rw [← h]; abel
    · have hXz := hX_zero hq (p + 1) q (r + 1)
      have hX0 : dMixed T p q r ⇑ω = 0 := by simp [dMixed, hq]
      rw [hXz, add_zero] at h
      rw [hX0, dZero, ceDiffFun_zero, triProjFun_zero, add_zero, ← hM_coe, ← hZ_coe, ← hP_coe]
      simp only [dMinus, dPlus, dMixed, if_pos hq1, hq1s]
      rw [← h]; abel

end FourTermDecomp

end OMA.S_mo_376719_c2_Proof

open OMA.S_mo_376719_c2 OMA.S_mo_376719_c2_Proof in
theorem OMA.solution : type_of% @OMA.S_mo_376719_c2.main := by
  intro k 𝔤 A _ _ _ _ _ _ _ T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1)
    intro n ω
    refine ⟨ceDiffFun_alternating n ω, ?_, ?_, ?_, ?_⟩
    · have hcoe0 : ⇑(0 : AlternatingMap k 𝔤 A (Fin (n + 2))) = 0 := rfl
      have h0 := congr_arg DFunLike.coe (ceDiff_comp_ceDiff ω)
      rw [ceDiff_coe, ceDiff_coe, hcoe0] at h0
      exact h0
    · intro p q r
      exact ⟨triProjAlt T p q r ω, rfl⟩
    · exact triProjFun_sum T ω
    · exact triProjFun_idem_orth T ω
  · -- (2)
    intro n p q r hpqr ω hω
    exact ⟨fun p' q' r' hnot => triProj_ceDiff_eq_zero_core T ω hω hnot,
      ceDiff_four_term T hpqr ω hω⟩
  · -- (3)
    intro n p q r hpqr ω hω
    exact twisted_tricomplex_relations T hpqr ω hω
  · -- (4)
    intro hnt
    constructor
    · intro hmixed x y
      by_contra hne
      rcases exists_ne (0 : A) with ⟨a₀, ha₀⟩
      let b := Module.Basis.ofVectorSpace k 𝔤
      have hrepr_ne : b.repr (T.proj 1 ⁅T.proj 0 x, T.proj 2 y⁆) ≠ 0 := by
        intro h0
        apply hne
        exact b.repr.injective (by simpa using h0)
      have hex_i : ∃ i, b.repr (T.proj 1 ⁅T.proj 0 x, T.proj 2 y⁆) i ≠ 0 := by
        by_contra h
        push Not at h
        apply hrepr_ne
        ext i
        exact h i
      rcases hex_i with ⟨idx, hidx⟩
      let φ : 𝔤 →ₗ[k] k := (b.repr (T.proj 1 ⁅T.proj 0 x, T.proj 2 y⁆) idx)⁻¹ • b.coord idx
      have hφ : φ (T.proj 1 ⁅T.proj 0 x, T.proj 2 y⁆) = 1 := by
        simp only [φ, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul]
        exact inv_mul_cancel₀ hidx
      let ω : AlternatingMap k 𝔤 A (Fin 1) :=
        { toFun := fun v => φ (T.proj 1 (v 0)) • a₀
          map_update_add' := fun v i u₁ u₂ => by
            have hi : i = 0 := Fin.eq_zero i; subst hi
            simp [map_add, add_smul]
          map_update_smul' := fun v i c u => by
            have hi : i = 0 := Fin.eq_zero i; subst hi
            simp [map_smul, mul_smul]
          map_eq_zero_of_eq' := fun v {a b} _ hab =>
            absurd ((Fin.eq_zero a).trans (Fin.eq_zero b).symm) hab }
      have hω_pure : triProjFun T 0 1 0 ⇑ω = ⇑ω := by
        funext v
        simp only [triProjFun]
        have hsing : ∀ s : Fin 1 → Fin 3,
            ((Finset.univ.filter (fun i => s i = 0)).card = 0 ∧
             (Finset.univ.filter (fun i => s i = 1)).card = 1 ∧
             (Finset.univ.filter (fun i => s i = 2)).card = 0) ↔ s = fun _ => 1 := by
          intro s
          constructor
          · intro h
            funext i
            have hi : i = 0 := Fin.eq_zero i; subst hi
            have hc : (Finset.univ.filter (fun j : Fin 1 => s j = 1)).Nonempty :=
              Finset.card_pos.mp (by omega)
            rcases hc with ⟨j, hj⟩
            have hj0 : j = 0 := Fin.eq_zero j; subst hj0
            exact (Finset.mem_filter.mp hj).2
          · intro h; subst h; decide
        rw [Finset.sum_eq_single (fun _ : Fin 1 => (1 : Fin 3))]
        · rw [if_pos ((hsing _).mpr rfl)]
          simp [ω, T.proj_idem]
        · intro s _ hsne
          rw [if_neg (mt (hsing s).mp hsne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hzero := hmixed 1 0 1 0 (by omega) ω hω_pure
      let v : Fin 2 → 𝔤 := ![T.proj 0 x, T.proj 2 y]
      have hv0 := congr_fun hzero v
      simp only [dMixed, Nat.le_refl, ↓reduceIte, Nat.sub_self, zero_add, Pi.zero_apply,
        triProjFun] at hv0
      have hterm_other : ∀ s : Fin 2 → Fin 3, s ≠ ![0, 2] →
          (if (Finset.univ.filter (fun i => s i = 0)).card = 1 ∧
              (Finset.univ.filter (fun i => s i = 1)).card = 0 ∧
              (Finset.univ.filter (fun i => s i = 2)).card = 1
           then ceDiffFun ⇑ω (fun i => T.proj (s i) (v i)) else 0) = 0 := by
        intro s hsne
        split_ifs with hs
        · have hs0_ne : s 0 ≠ 0 ∨ s 1 ≠ 2 := by
            by_contra h; push Not at h
            apply hsne; funext i; fin_cases i <;> simp [h]
          have h0 : T.proj (s 0) (v 0) = 0 ∨ T.proj (s 1) (v 1) = 0 := by
            rcases hs0_ne with h | h
            · exact Or.inl (T.proj_orth (s 0) 0 h x)
            · exact Or.inr (T.proj_orth (s 1) 2 h y)
          rcases h0 with h | h
          · have hz := (ceDiff ω).map_coord_zero (m := fun i => T.proj (s i) (v i)) 0 h
            simpa [ceDiff_coe] using hz
          · have hz := (ceDiff ω).map_coord_zero (m := fun i => T.proj (s i) (v i)) 1 h
            simpa [ceDiff_coe] using hz
        · rfl
      rw [Finset.sum_eq_single (![0, 2] : Fin 2 → Fin 3)] at hv0
      · have hcond : (Finset.univ.filter (fun i : Fin 2 => (![0, 2] : Fin 2 → Fin 3) i = 0)).card = 1 ∧
            (Finset.univ.filter (fun i : Fin 2 => (![0, 2] : Fin 2 → Fin 3) i = 1)).card = 0 ∧
            (Finset.univ.filter (fun i : Fin 2 => (![0, 2] : Fin 2 → Fin 3) i = 2)).card = 1 := by
          decide
        rw [if_pos hcond] at hv0
        have hv_eq : (fun i : Fin 2 => T.proj ((![0, 2] : Fin 2 → Fin 3) i) (v i)) =
            Fin.cons (T.proj 0 x) (fun _ : Fin 1 => T.proj 2 y) := by
          funext i; fin_cases i <;> simp [v, T.proj_idem]
        rw [hv_eq, ceDiffFun_cons] at hv0
        have h1 : (lieDeriv (T.proj 0 x) ω) (fun _ : Fin 1 => T.proj 2 y) = -a₀ := by
          rw [lieDeriv_apply, Fin.sum_univ_one]
          have hω2 : ω (fun _ : Fin 1 => T.proj 2 y) = 0 := by
            change φ (T.proj 1 (T.proj 2 y)) • a₀ = 0
            simp [T.proj_orth 1 2 (by decide : (1 : Fin 3) ≠ 2)]
          have hωbr : ω (Function.update (fun _ : Fin 1 => T.proj 2 y) 0 ⁅T.proj 0 x, T.proj 2 y⁆) = a₀ := by
            change φ (T.proj 1 (Function.update (fun _ : Fin 1 => T.proj 2 y) 0 ⁅T.proj 0 x, T.proj 2 y⁆ 0)) • a₀ = a₀
            simp [hφ]
          rw [hω2, lie_zero, hωbr, zero_sub]
        have h2 : ceDiffFun ⇑(interior (T.proj 0 x) ω) (fun _ : Fin 1 => T.proj 2 y) = 0 := by
          simp only [ceDiffFun, interior_apply]
          have hω0 : ω (Fin.cons (T.proj 0 x) Fin.elim0) = 0 := by
            change φ (T.proj 1 (T.proj 0 x)) • a₀ = 0
            simp [T.proj_orth 1 0 (by decide : (1 : Fin 3) ≠ 0)]
          rw [hω0, lie_zero]
        rw [h1, h2, sub_zero, neg_eq_zero] at hv0
        exact ha₀ hv0
      · intro s _ hsne; exact hterm_other s hsne
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro hbr0 n p q r _ ω hω
      exact dMixed_zero_of_proj_zero T hbr0 ω hω
  · -- (5)
    intro B hBinv hB0 hB2 ⟨h, x, y, α, hα, hh, hx, hy, hhx, hBxy⟩ hall
    have hbr0 : T.proj 1 ⁅x, y⁆ = 0 := by
      rw [← hx, ← hy]
      exact hall x y
    have hB1 : B h ⁅x, y⁆ = 0 := by
      conv_lhs => rw [← T.sum_proj ⁅x, y⁆, ← hh]
      rw [map_add, map_add, hB0, hB2, hbr0, map_zero, add_zero, zero_add]
    have hB2' : B h ⁅x, y⁆ = α * B x y := by
      rw [← hBinv, hhx, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hB2'] at hB1
    exact mul_ne_zero hα hBxy hB1
