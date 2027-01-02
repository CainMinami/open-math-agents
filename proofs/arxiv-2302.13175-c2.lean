import OMAStatements.S_arxiv_2302_13175_c2
import Mathlib

namespace RankTwo
open OMA.S_arxiv_2302_13175_c2
open MvPolynomial

/-! ### The ring -/

private theorem exists_hom : ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = 4 ∧
    Nonempty (R2 →+* F) := by
  classical
  let F := GaloisField 2 2
  have : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x : F, x ∉ ({0, 1} : Finset F) := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset F) ⊆ _)
    have h2 := Finset.card_le_two (a := (0 : F)) (b := 1)
    rw [Finset.card_univ, hc] at this; omega
  obtain ⟨y, hy⟩ : ∃ y : F, y ∉ ({0, 1, x} : Finset F) := by
    by_contra h
    push Not at h
    have := Finset.card_le_card (fun x _ => h x : (Finset.univ : Finset F) ⊆ _)
    have h2 := Finset.card_le_three (a := (0 : F)) (b := 1) (c := x)
    rw [Finset.card_univ, hc] at this; omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  let g : MvPolynomial (Fin 2) ℤ →+* F := eval₂Hom (Int.castRingHom F) ![x, y]
  have hg : IsUnit (g disc) := by
    have : g disc = x * y * (1 - x) * (1 - y) * (x - y) := by
      simp [g, disc]
    rw [this, isUnit_iff_ne_zero]
    have h1 : 1 - x ≠ 0 := sub_ne_zero.2 (Ne.symm hx.2)
    have h2 : 1 - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy.2.1)
    have h3 : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy.2.2)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hx.1 hy.1) h1) h2) h3
  exact ⟨F, inferInstance, this, hc, ⟨IsLocalization.Away.lift disc hg⟩⟩

private def InG (x : R2) : Prop := ∃ u ∈ G2, (u : R2) = x

private theorem InG.ne {x : R2} (h : InG x) : x ≠ 0 := by
  obtain ⟨F, _, _, _, ⟨φ⟩⟩ := exists_hom
  have : Nontrivial R2 := φ.domain_nontrivial
  obtain ⟨u, _, rfl⟩ := h
  exact u.ne_zero

private theorem InG.neg {x : R2} (h : InG x) : InG (-x) := by
  obtain ⟨u, hu, rfl⟩ := h
  refine ⟨-1 * u, mul_mem (Subgroup.subset_closure ?_) hu, by simp⟩
  simp

private theorem inG_one : InG 1 := ⟨1, one_mem _, rfl⟩

private theorem inG_gen (p : MvPolynomial (Fin 2) ℤ) (hp : p ∣ disc)
    (h : algebraMap _ R2 p ∈ ({-1, al, be, 1 - al, 1 - be, al - be} : Set R2)) :
    InG (algebraMap _ R2 p) := by
  have hu : IsUnit (algebraMap (MvPolynomial (Fin 2) ℤ) R2 p) :=
    isUnit_of_dvd_unit (map_dvd _ hp) (IsLocalization.Away.algebraMap_isUnit disc)
  obtain ⟨u, hu⟩ := hu
  exact ⟨u, Subgroup.subset_closure (by rw [Set.mem_ofPred_eq, hu]; exact h), hu⟩

private theorem inG_al : InG al := inG_gen (X 0) ⟨X 1 * (1 - X 0) * (1 - X 1) * (X 0 - X 1), by
  unfold disc; ring⟩ (by simp [al])
private theorem inG_be : InG be := inG_gen (X 1) ⟨X 0 * (1 - X 0) * (1 - X 1) * (X 0 - X 1), by
  unfold disc; ring⟩ (by simp [be])
private theorem inG_al' : InG (1 - al) := by
  have := inG_gen (1 - X 0) ⟨X 0 * X 1 * (1 - X 1) * (X 0 - X 1), by unfold disc; ring⟩ (by simp [al])
  simpa [al] using this
private theorem inG_be' : InG (1 - be) := by
  have := inG_gen (1 - X 1) ⟨X 0 * X 1 * (1 - X 0) * (X 0 - X 1), by unfold disc; ring⟩ (by simp [be])
  simpa [be] using this
private theorem inG_albe : InG (al - be) := by
  have := inG_gen (X 0 - X 1) ⟨X 0 * X 1 * (1 - X 0) * (1 - X 1), by unfold disc; ring⟩
    (by simp [al, be])
  simpa [al, be] using this

/-- Five pairwise independent columns. -/
private noncomputable def w : Fin 5 → Fin 2 → R2 := ![![0, 1], ![1, 0], ![1, 1], ![1, al], ![1, be]]

private theorem w_det (i j : Fin 5) (h : i ≠ j) : InG (w i 0 * w j 1 - w j 0 * w i 1) := by
  have key : ∀ i j : Fin 5, i < j → InG (w i 0 * w j 1 - w j 0 * w i 1) := by
    intro i j hij
    have a1 := inG_al'.neg
    have b1 := inG_be'.neg
    have c1 := inG_albe.neg
    rw [neg_sub] at a1 b1 c1
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | (simp [w]; first
          | exact inG_one.neg | exact inG_one | exact inG_al | exact inG_be | exact a1 | exact b1 | exact c1)
  rcases lt_or_gt_of_ne h with h | h
  · exact key i j h
  · have := (key j i h).neg
    rwa [neg_sub] at this

/-! ### Matroids -/

variable {α : Type}

/-- six pairwise independent elements -/
private def Six (M : Matroid α) : Prop :=
  ∃ S ⊆ M.E, S.encard = 6 ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → M.Indep {x, y}

private theorem base_iff {M : Matroid α} {r : ℕ} (hr : M.eRank = r) {B : Set α} (hB : B.encard = r) :
    M.IsBase B ↔ M.Indep B := by
  refine ⟨fun h => h.indep, fun h => ?_⟩
  obtain ⟨B', hB', hs⟩ := h.exists_isBase_superset
  have h1 : B'.encard = r := by rw [hB'.encard_eq_eRank, hr]
  have hf : B'.Finite := Set.finite_of_encard_eq_coe h1
  have he : B = B' := Set.Finite.eq_of_subset_of_encard_le (hf.subset hs) hs (by rw [h1, hB])
  rwa [he]

private theorem not_reg {M : Matroid α} (h2 : M.eRank ≤ 2) (h : Six M) : ¬ TwoRegular M := by
  classical
  rintro ⟨r, A, hr, hA⟩
  obtain ⟨S, hS, hc, hp⟩ := h
  have hSf : S.Finite := Set.finite_of_encard_eq_coe (k := 6) hc
  have r2 : r = 2 := by
    obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y, x ∈ S ∧ y ∈ S ∧ x ≠ y := by
      have : 1 < S.encard := by rw [hc]; norm_num
      obtain ⟨x, y, hx, hy, h⟩ := Set.one_lt_encard_iff.1 this
      exact ⟨x, y, hx, hy, h⟩
    have h1 := (hp x hx y hy hxy).encard_le_eRank
    rw [Set.encard_pair hxy, hr] at h1
    rw [hr] at h2
    have h1' : 2 ≤ r := by exact_mod_cast h1
    have h2' : r ≤ 2 := by exact_mod_cast h2
    omega
  subst r2
  obtain ⟨F, _, _, hF, ⟨φ⟩⟩ := exists_hom
  have hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → φ (A 0 x) * φ (A 1 y) - φ (A 0 y) * φ (A 1 x) ≠ 0 := by
    intro x hx y hy hxy
    obtain ⟨h1, h3⟩ := hA ![x, y] (by intro i; fin_cases i; exacts [hS hx, hS hy])
    have h4 := h3.2 ⟨by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all, by
      rw [show Set.range ![x, y] = {x, y} by simp [Matrix.range_cons, Set.pair_comm], base_iff hr]
      · exact hp x hx y hy hxy
      · rw [Set.encard_pair hxy]; rfl⟩
    obtain ⟨u, _, hu⟩ := h1.resolve_left h4
    rw [Matrix.det_fin_two] at hu
    have h5 : φ u ≠ 0 := (u.isUnit.map φ).ne_zero
    rw [hu] at h5
    simpa using h5
  let c : α → Option F := fun x => if φ (A 0 x) = 0 then none else some (φ (A 1 x) / φ (A 0 x))
  have hc' : Set.InjOn c S := by
    intro x hx y hy hxy
    by_contra hne
    refine hd x hx y hy hne ?_
    simp only [c] at hxy
    split_ifs at hxy with h1 h3 h3
    · rw [h1, h3]; ring
    · have := Option.some.inj hxy
      rw [div_eq_div_iff h1 h3] at this
      linear_combination -this
  have h6 : S.encard ≤ (Set.univ : Set (Option F)).encard :=
    Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) hc'
  rw [hc, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_option, hF] at h6
  exact absurd h6 (by decide)

private theorem reg {M : Matroid α} (h2 : M.eRank ≤ 2) (h : ¬ Six M) : TwoRegular M := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ℕ, M.eRank = r :=
    ⟨M.eRank.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (by decide) h2)).symm⟩
  have hr2 : r ≤ 2 := by rw [hr] at h2; exact_mod_cast h2
  refine ⟨r, ?_⟩
  interval_cases r
  · refine ⟨fun i => i.elim0, hr, fun e _ => ?_⟩
    have hi : InG (1 : R2) := inG_one
    rw [Matrix.det_fin_zero]
    refine ⟨Or.inr hi, fun _ => ⟨fun i => i.elim0, ?_⟩, fun _ => hi.ne⟩
    rw [base_iff hr (by simp)]
    simp
  · refine ⟨fun _ x => if M.IsNonloop x then 1 else 0, hr, fun e _ => ?_⟩
    have hb : M.IsBase (Set.range e) ↔ M.IsNonloop (e 0) := by
      rw [show Set.range e = {e 0} by ext; simp [eq_comm], base_iff hr (by simp), Matroid.indep_singleton]
    rw [hb, Matrix.det_fin_one]
    change ((if M.IsNonloop (e 0) then (1 : R2) else 0) = 0 ∨
      InG (if M.IsNonloop (e 0) then (1 : R2) else 0)) ∧
      ((if M.IsNonloop (e 0) then (1 : R2) else 0) ≠ 0 ↔ _)
    by_cases hn : M.IsNonloop (e 0)
    · simp only [if_pos hn]
      exact ⟨Or.inr inG_one, fun _ => ⟨Function.injective_of_subsingleton _, hn⟩, fun _ => inG_one.ne⟩
    · simp only [if_neg hn]
      exact ⟨Or.inl trivial, fun h => absurd rfl h, fun h => absurd h.2 hn⟩
  · -- at most five parallel classes
    let P : Set (Set α) := (fun x => M.closure {x}) '' {x | M.IsNonloop x}
    have hP : P.encard ≤ 5 := by
      by_contra hlt
      push Not at hlt
      obtain ⟨T, hTP, hT⟩ := Set.exists_subset_encard_eq (k := 6) (s := P) (Order.add_one_le_of_lt hlt)
      have hTP' : ∀ t ∈ T, ∃ x, M.IsNonloop x ∧ M.closure {x} = t := fun t ht => hTP ht
      obtain ⟨t0, ht0⟩ : T.Nonempty := Set.encard_pos.1 (by rw [hT]; norm_num)
      have : Nonempty α := ⟨(hTP' t0 ht0).choose⟩
      choose! p hp hp' using hTP'
      have hi : Set.InjOn p T := fun a ha b hb hab => by
        rw [← hp' a ha, ← hp' b hb, hab]
      refine h ⟨p '' T, ?_, by rw [hi.encard_image, hT], ?_⟩
      · rintro _ ⟨t, ht, rfl⟩; exact (hp t ht).mem_ground
      · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hne
        by_contra hcon
        have := ((hp s hs).closure_eq_closure_iff_eq_or_dep (hp t ht)).2 (Or.inr hcon)
        apply hne
        have e1 := hp' s hs
        have e2 := hp' t ht
        have e3 : s = t := by rw [← e1, ← e2, this]
        rw [e3]
    have hPf : P.Finite := Set.finite_of_encard_le_coe (k := 5) hP
    obtain ⟨ι, hι⟩ : ∃ ι : Set α → Fin 5, Set.InjOn ι P := by
      have : Fintype P := hPf.fintype
      obtain ⟨f⟩ : Nonempty (P ↪ Fin 5) := Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_fin]
        have := hP
        rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card] at this
        exact_mod_cast this)
      refine ⟨fun s => if hs : s ∈ P then f ⟨s, hs⟩ else 0, fun a ha b hb hab => ?_⟩
      simp only [dif_pos ha, dif_pos hb] at hab
      exact congrArg Subtype.val (f.injective hab)
    refine ⟨fun i x => if M.IsNonloop x then w (ι (M.closure {x})) i else 0, hr, fun e _ => ?_⟩
    have hd : ((Matrix.submatrix (fun (i : Fin 2) x =>
        if M.IsNonloop x then w (ι (M.closure {x})) i else 0) id e).det) =
        (if M.IsNonloop (e 0) then w (ι (M.closure {e 0})) 0 else 0) *
          (if M.IsNonloop (e 1) then w (ι (M.closure {e 1})) 1 else 0) -
        (if M.IsNonloop (e 1) then w (ι (M.closure {e 1})) 0 else 0) *
          (if M.IsNonloop (e 0) then w (ι (M.closure {e 0})) 1 else 0) := by
      rw [Matrix.det_fin_two]; rfl
    have hinj : Function.Injective e ↔ e 0 ≠ e 1 := by
      refine ⟨fun h h' => absurd (h h') (by decide), fun h i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h | exact absurd hij.symm h
    have hb : Function.Injective e ∧ M.IsBase (Set.range e) ↔
        (M.IsNonloop (e 0) ∧ M.IsNonloop (e 1)) ∧ M.closure {e 0} ≠ M.closure {e 1} := by
      have hrg : Set.range e = {e 0, e 1} := by ext; simp [Fin.exists_fin_two, eq_comm]
      rw [hinj, hrg]
      constructor
      · rintro ⟨hne, hB⟩
        have n0 : M.IsNonloop (e 0) := hB.indep.isNonloop_of_mem (by simp)
        have n1 : M.IsNonloop (e 1) := hB.indep.isNonloop_of_mem (by simp)
        refine ⟨⟨n0, n1⟩, fun hc => ?_⟩
        rcases (n0.closure_eq_closure_iff_eq_or_dep n1).1 hc with h | h
        · exact hne h
        · exact h hB.indep
      · rintro ⟨⟨n0, n1⟩, hc⟩
        rw [Ne, n0.closure_eq_closure_iff_eq_or_dep n1, not_or, not_not] at hc
        exact ⟨hc.1, (base_iff hr (by rw [Set.encard_pair hc.1]; rfl)).2 hc.2⟩
    rw [hb, hd]
    by_cases n0 : M.IsNonloop (e 0)
    swap
    · simp [n0]
    by_cases n1 : M.IsNonloop (e 1)
    swap
    · simp [n1]
    simp only [if_pos n0, if_pos n1]
    by_cases hc : M.closure {e 0} = M.closure {e 1}
    · have hz : ∀ i, w i 0 * w i 1 - w i 0 * w i 1 = 0 := fun i => sub_self _
      rw [hc, hz]
      exact ⟨Or.inl rfl, fun h => absurd rfl h, fun h => absurd rfl h.2⟩
    · have hG := w_det (ι (M.closure {e 0})) (ι (M.closure {e 1}))
        (fun h => hc (hι ⟨_, n0, rfl⟩ ⟨_, n1, rfl⟩ h))
      exact ⟨Or.inr hG, fun _ => ⟨⟨n0, n1⟩, hc⟩, fun _ => hG.ne⟩

private theorem u_six {M : Matroid α} (h : IsU26 M) : Six M :=
  ⟨M.E, subset_rfl, h.1, fun x hx y hy hxy =>
    (h.2 _ (Set.insert_subset hx (Set.singleton_subset_iff.2 hy))).2 (Set.encard_pair hxy).le⟩

private theorem six_u {M : Matroid α} (h2 : M.eRank ≤ 2) {S : Set α} (hc : S.encard = 6)
    (hp : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → M.Indep {x, y}) : IsU26 (M.restrict S) := by
  refine ⟨hc, fun I hI => ?_⟩
  have hI' : I ⊆ S := hI
  rw [Matroid.restrict_indep_iff]
  refine ⟨fun h => h.1.encard_le_eRank.trans h2, fun h => ⟨?_, hI'⟩⟩
  obtain ⟨T, hIT, hTS, hT⟩ := Set.exists_superset_subset_encard_eq hI' h (by rw [hc]; norm_num)
  obtain ⟨x, y, hxy, rfl⟩ := Set.encard_eq_two.1 hT
  exact (hp x (hTS (by simp)) y (hTS (by simp)) hxy).subset hIT

private theorem restr_minor {M : Matroid α} {S : Set α} (hS : S ⊆ M.E) : M.restrict S ≤m M := by
  refine ⟨∅, M.E \ S, ?_⟩
  rw [Matroid.contract_empty, Matroid.delete_compl hS]

private theorem rank_minor {M N : Matroid α} (h : N ≤m M) (h2 : M.eRank ≤ 2) : N.eRank ≤ 2 := by
  obtain ⟨B, hB⟩ := N.exists_isBase
  rw [← hB.encard_eq_eRank]
  exact (hB.indep.of_isMinor h).encard_le_eRank.trans h2

private theorem six_minor {M N : Matroid α} (h : N ≤m M) (hs : Six N) : Six M := by
  obtain ⟨S, hS, hc, hp⟩ := hs
  exact ⟨S, hS.trans h.subset, hc, fun x hx y hy hxy => (hp x hx y hy hxy).of_isMinor h⟩

end RankTwo

open RankTwo OMA.S_arxiv_2302_13175_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_13175_c2.main := by
  intro α M hfin h2
  refine ⟨⟨fun h => ?_, fun h => ⟨not_reg h2 (u_six h), fun N hN => ?_⟩⟩, fun h => ?_, fun h => ?_⟩
  · have hs : Six M := by_contra fun hn => h.1 (reg h2 hn)
    obtain ⟨S, hS, hc, hp⟩ := hs
    have hU := six_u h2 hc hp
    rcases hS.eq_or_ssubset with rfl | hss
    · rwa [Matroid.restrict_ground_eq_self] at hU
    · have hm : M.restrict S <m M := Matroid.isStrictMinor_iff_isMinor_ssubset.2
        ⟨restr_minor hS, hss⟩
      exact absurd (h.2 _ hm) (not_reg (rank_minor hm.isMinor h2) (u_six hU))
  · refine reg (rank_minor hN.isMinor h2) ?_
    rintro ⟨S, hS, hc, _⟩
    have h1 := Set.encard_le_encard hS
    have h3 := (hfin.subset hN.ssubset.subset).encard_lt_encard hN.ssubset
    rw [h.1] at h3
    rw [hc] at h1
    exact absurd h3 (not_lt.2 h1)
  · rintro ⟨N, hN, hU⟩
    exact not_reg h2 (six_minor hN (u_six hU)) h
  · refine reg h2 ?_
    rintro ⟨S, hS, hc, hp⟩
    exact h ⟨M.restrict S, restr_minor hS, six_u h2 hc hp⟩
