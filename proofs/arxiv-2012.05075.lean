import OMAStatements.S_arxiv_2012_05075

-- Problem: Quasi-ordinarization transform of a numerical semigroup (arXiv:2012.05075),
-- Lemmas 1, 4 and 5.
-- Credit: @marcusbuffett
--
-- Write m, g, F, f for the multiplicity, genus, Frobenius and sub-Frobenius numbers.
-- Every gap is at most F and F + 1 <= 2 g (x and F - x are never both in S). If S is neither
-- ordinary nor quasi-ordinary then 1 <= m < g, f >= g (the g - 1 gaps other than F lie in
-- [1, f] minus m) and F - m is a gap other than F, so F <= f + m. Hence f + s > F for every
-- non-zero s in S other than m and 2 f > F, which makes S u {f} \ {m} closed under addition;
-- its gaps are those of S with f replaced by m. The transform removes exactly the element m
-- from the non-zero non-gaps at most g - 1, keeps the gap F > g (so the result is not
-- ordinary), and a non-ordinary semigroup is quasi-ordinary exactly when no non-zero non-gap is
-- at most g - 1. Iterating gives Lemma 4. For Lemma 5, if L is the largest non-zero non-gap at
-- most g - 1, the q elements L + a are new non-gaps in [1, 2 g - 1], which holds only g - 1
-- non-gaps, so 2 q <= g - 1; the complement of {1, 3, ..., 2 g - 1} attains the bound.

namespace OMA.P_arxiv_2012_05075
open OMA.S_arxiv_2012_05075

/-- Non-zero non-gaps that are at most `g - 1`. -/
def small (S : Set ℕ) : Set ℕ := {s | s ∈ S ∧ 0 < s ∧ s ≤ genus S - 1}

lemma small_fin (S : Set ℕ) : (small S).Finite :=
  (Set.finite_Iic (genus S - 1)).subset fun _ h => h.2.2

section basic
variable {S : Set ℕ} (hS : IsNumericalSemigroup S)
include hS

lemma mult_mem : multiplicity S ∈ S ∧ 0 < multiplicity S :=
  Nat.sInf_mem (compl_compl S ▸ hS.2.2.infinite_compl.exists_gt 0 : ∃ s, s ∈ S ∧ 0 < s)

lemma mult_le {s : ℕ} (hs : s ∈ S) (hpos : 0 < s) : multiplicity S ≤ s :=
  Nat.sInf_le ⟨hs, hpos⟩

lemma Icc_subset_gaps : Set.Icc 1 (multiplicity S - 1) ⊆ Sᶜ := fun _ ⟨h1, _⟩ h => by
  have := mult_le hS h h1
  omega

lemma mult_le_genus_succ : multiplicity S ≤ genus S + 1 := by
  have h := Set.ncard_le_ncard (Icc_subset_gaps hS) hS.2.2
  simp [genus] at h ⊢
  omega

lemma frob_mem (hg : 1 ≤ genus S) : frobenius S ∉ S :=
  Nat.sSup_mem (Set.nonempty_of_ncard_ne_zero (show genus S ≠ 0 by omega)) hS.2.2.bddAbove

lemma gaps_subset_Icc : Sᶜ ⊆ Set.Icc 1 (frobenius S) := fun x hx =>
  ⟨Nat.pos_of_ne_zero fun h => hx (h ▸ hS.1), le_csSup hS.2.2.bddAbove hx⟩

lemma not_ordinary_of_gap {x : ℕ} (hx : x ∉ S) (hlt : genus S < x) : ¬ IsOrdinary S :=
  fun ho : _ = _ => by
    have h := Set.eq_of_subset_of_ncard_le (Icc_subset_gaps hS) (by simp [ho, genus]) hS.2.2
    have := (h.symm.subset hx).2
    omega

lemma qo_iff (hno : ¬ IsOrdinary S) : IsQuasiOrdinary S ↔ (small S).ncard = 0 := by
  have h1 := mult_le_genus_succ hS
  have h2 := mult_mem hS
  unfold IsOrdinary IsQuasiOrdinary at *
  rw [Set.ncard_eq_zero (small_fin S), Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hq x ⟨hx, h0, _⟩ => ?_, fun h => of_not_not fun _ => h _ ⟨h2.1, h2.2, by omega⟩⟩
  have := mult_le hS hx h0
  omega

end basic

lemma step {S : Set ℕ} (hS : IsNumericalSemigroup S) (hno : ¬ IsOrdinary S)
    (hnq : ¬ IsQuasiOrdinary S) (T : Set ℕ)
    (hT : T = insert (subFrobenius S) (S \ {multiplicity S})) :
    IsNumericalSemigroup T ∧ genus T = genus S ∧ ¬ IsOrdinary T ∧
      (small T).ncard + 1 = (small S).ncard := by
  have hm : multiplicity S < genus S := by
    have := mult_le_genus_succ hS
    unfold IsOrdinary IsQuasiOrdinary at *
    omega
  have ⟨hmS, hm0⟩ := mult_mem hS
  have hFS := frob_mem hS (show 1 ≤ genus S by omega)
  have hf : IsGreatest (Sᶜ \ {frobenius S}) (subFrobenius S) := by
    rw [show subFrobenius S = sSup (Sᶜ \ {frobenius S}) from
      congrArg sSup (by ext; simp [and_comm])]
    exact ⟨Nat.sSup_mem (Set.exists_ne_of_one_lt_ncard (show 1 < genus S by omega) _)
      hS.2.2.sdiff.bddAbove, fun x => le_csSup hS.2.2.sdiff.bddAbove⟩
  set m := multiplicity S
  set F := frobenius S
  set f := subFrobenius S
  obtain ⟨⟨hf1, hf2⟩, hf3⟩ := hf
  have hsub : Sᶜ \ {F} ⊆ Set.Icc 1 f := fun x hx => ⟨(gaps_subset_Icc hS hx.1).1, hf3 hx⟩
  have h1 := Set.ncard_le_ncard hsub
  simp [hFS] at h1
  have h2 := Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset hsub).2
    ⟨m, ⟨hm0, show m ≤ f by unfold genus at hm; omega⟩, fun h => h.1 hmS⟩)
  simp [hFS] at h2
  have hfg : genus S ≤ f := by unfold genus; omega
  have hfF : f < F := (gaps_subset_Icc hS hf1).2.lt_of_ne hf2
  have hFm : F - m ≤ f := hf3 ⟨fun h => hFS (by
    have := hS.2.1 _ h _ hmS
    rwa [Nat.sub_add_cancel (by omega)] at this), by simp; omega⟩
  have hbig : ∀ x, F < x → x ∈ S := fun x hx =>
    of_not_not fun h => (gaps_subset_Icc hS h).2.not_gt hx
  have hlt : ∀ x ∈ T, x ≠ 0 → m < x := by
    rw [hT]
    rintro x (rfl | ⟨hx, hxm⟩) h0
    · omega
    · exact (mult_le hS hx (Nat.pos_of_ne_zero h0)).lt_of_ne' hxm
  have hc : Tᶜ = insert m (Sᶜ \ {f}) := by
    ext; simp [hT]; grind
  have hgen : genus T = genus S := by
    rw [genus, hc]; exact Set.ncard_exchange (not_not_intro hmS) hf1
  have hnum : IsNumericalSemigroup T := by
    refine ⟨hT ▸ .inr ⟨hS.1, hm0.ne⟩, fun a ha b hb => ?_, hc ▸ hS.2.2.sdiff.insert _⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · rwa [zero_add]
    rcases eq_or_ne b 0 with rfl | hb0
    · rwa [add_zero]
    have := hlt a ha ha0
    have := hlt b hb hb0
    rw [hT] at ha hb ⊢
    refine .inr ⟨?_, by simp; omega⟩
    rcases ha with rfl | ha
    · exact hbig _ (by omega)
    rcases hb with rfl | hb
    · exact hbig _ (by omega)
    exact hS.2.1 _ ha.1 _ hb.1
  refine ⟨hnum, hgen, not_ordinary_of_gap hnum (x := F)
    (hT ▸ fun h => h.elim hfF.ne' fun h => hFS h.1) (by omega), ?_⟩
  have h : small T = small S \ {m} := by
    rw [small, hgen, hT]; ext; simp [small]; grind
  rw [h]
  exact Set.ncard_sdiff_singleton_add_one ⟨hmS, hm0, by omega⟩ (small_fin S)

lemma qnum_eq {S : Set ℕ} (hS : IsNumericalSemigroup S) (hno : ¬ IsOrdinary S) :
    quasiOrdinarizationNumber S = (small S).ncard := by
  refine IsLeast.csInf_eq ?_
  generalize h : (small S).ncard = n
  induction n generalizing S with
  | zero => exact ⟨(qo_iff hS hno).2 h, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    have hnq : ¬ IsQuasiOrdinary S := by rw [qo_iff hS hno]; omega
    obtain ⟨h1, -, h2, h3⟩ := step hS hno hnq (quasiOrdinarization S) (if_pos ⟨hno, hnq⟩)
    have := ih h1 h2 (by omega)
    refine ⟨this.1, fun k hk => ?_⟩
    rcases k with _ | k
    exacts [absurd hk hnq, Nat.succ_le_succ (this.2 hk)]

lemma small_le {S : Set ℕ} (hS : IsNumericalSemigroup S) :
    (small S).ncard ≤ (genus S - 1) / 2 := by
  rcases (small S).eq_empty_or_nonempty with h0 | hne
  · simp [h0]
  obtain ⟨L, ⟨hL, _, _⟩, hmax⟩ := Set.exists_max_image _ id (small_fin S) hne
  have hg : 1 ≤ genus S := by omega
  have hFS := frob_mem hS hg
  have hF : frobenius S < 2 * genus S := by
    have h1 : (Set.Iic (frobenius S) ∩ S).ncard ≤ Sᶜ.ncard :=
      Set.ncard_le_ncard_of_injOn (frobenius S - ·) (fun x hx h => hFS (by
          have := hS.2.1 x hx.2 _ h
          rwa [Nat.add_sub_cancel' (show x ≤ _ from hx.1)] at this))
        (fun a ha b hb => (tsub_right_inj ha.1 hb.1).1) hS.2.2
    have h2 := Set.ncard_le_ncard_sdiff_add_ncard (Set.Iic (frobenius S)) Sᶜ hS.2.2
    simp at h2
    unfold genus
    omega
  have hsub : Sᶜ ⊆ Set.Icc 1 (2 * genus S - 1) :=
    (gaps_subset_Icc hS).trans (Set.Icc_subset_Icc_right (by omega))
  have h : small S ∪ (L + ·) '' small S ⊆ Set.Icc 1 (2 * genus S - 1) \ Sᶜ := by
    rintro x (⟨h1, h2, _⟩ | ⟨a, ⟨h1, _, _⟩, rfl⟩)
    · exact ⟨⟨h2, by omega⟩, not_not_intro h1⟩
    · dsimp only
      exact ⟨⟨by omega, by omega⟩, not_not_intro (hS.2.1 _ hL _ h1)⟩
  have h1 := Set.ncard_le_ncard h
  rw [Set.ncard_union_eq ?_ (small_fin S) ((small_fin S).image (L + ·)),
    Set.ncard_image_of_injective _ (add_right_injective L), Set.ncard_sdiff hsub hS.2.2] at h1
  · simp [genus] at h1 ⊢
    omega
  rw [Set.disjoint_right]
  rintro _ ⟨a, ha, rfl⟩ hx
  exact (Nat.lt_add_of_pos_right ha.2.1).not_ge (hmax _ hx)

theorem main_proof : type_of% @OMA.S_arxiv_2012_05075.main :=
  ⟨fun _ hS hno hnq => have h := step hS hno hnq _ rfl; ⟨h.1, h.2.1⟩, fun _ => qnum_eq,
    fun _ hS hno => (qnum_eq hS hno).trans_le (small_le hS), fun g hg => by
      let S : Set ℕ := ((2 * · + 1) '' Set.Iio g)ᶜ
      have hg' : genus S = g := by
        rw [genus, compl_compl, Set.ncard_image_of_injective _ fun a b h => by simpa using h,
          Set.ncard_Iio_nat]
      have hS : IsNumericalSemigroup S := by
        refine ⟨fun ⟨k, _, h⟩ => by simp at h, fun a ha b hb ⟨k, (hk : k < g), h⟩ => ?_,
          by simpa [S] using (Set.finite_Iio g).image _⟩
        dsimp at h
        rcases Nat.even_or_odd' a with ⟨i, rfl | rfl⟩
        · exact hb ⟨k - i, show _ < g by omega, by dsimp; omega⟩
        · exact ha ⟨i, show _ < g by omega, rfl⟩
      have h : ¬ IsOrdinary S := not_ordinary_of_gap hS (x := 2 * g - 1)
        (not_not_intro ⟨g - 1, show _ < g by omega, by dsimp; omega⟩) (by omega)
      refine ⟨S, hS, h, hg', (qnum_eq hS h).trans (le_antisymm (hg' ▸ small_le hS) ?_)⟩
      have := Set.ncard_le_ncard_of_injOn (s := Set.Iio ((g - 1) / 2)) (t := small S) (2 * · + 2)
        (fun k (hk : k < _) => ⟨fun ⟨j, _, h⟩ => by simp at h; omega, by omega, by omega⟩)
        (fun a _ b _ h => by simpa using h) (small_fin S)
      simpa using this⟩

end OMA.P_arxiv_2012_05075

theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05075.main :=
  OMA.P_arxiv_2012_05075.main_proof
