import OMAStatements.S_mo_421897_c2

namespace OMA.S_mo_421897_c2

open Finset

variable {n : ℕ}

private def Hits (k : ℕ) (R : Finset (Fin n × Fin n)) (S : Finset (Equiv.Perm (Fin n))) :=
  ∀ e ∈ R, ∃ p ∈ S, gap p e.1 e.2 ≤ k

private theorem singletonStep (k : ℕ) (a b : Fin n) (hab : a < b) :
    ∃ p : Equiv.Perm (Fin n), gap p a b ≤ k := by
  let c : Fin n := ⟨a.val + 1, by omega⟩
  have hac : a ≠ c := by simp [c, Fin.ext_iff]
  refine ⟨Equiv.swap b c, ?_⟩
  simp only [gap, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hab.ne hac,
    Equiv.swap_apply_left]
  dsimp [c]
  omega

private theorem attainable (k t : ℕ) (R : Finset (Fin n × Fin n))
    (hr : ∀ e ∈ R, e.1 < e.2) :
    ∃ S, S.card ≤ cost k t R ∧ Hits k R S := by
  induction t generalizing R with
  | zero =>
    rw [cost]
    induction R using Finset.induction_on with
    | empty => exact ⟨∅, le_rfl, by simp [Hits]⟩
    | @insert e R he ih =>
      obtain ⟨S, hs, hS⟩ := ih fun x hx => hr x (mem_insert_of_mem hx)
      obtain ⟨p, hp⟩ := singletonStep k e.1 e.2 (hr e (mem_insert_self ..))
      refine ⟨insert p S, ?_, ?_⟩
      · rw [card_insert_of_notMem he]
        exact (card_insert_le p S).trans (Nat.add_le_add_right hs 1)
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact ⟨p, mem_insert_self .., hp⟩
        obtain ⟨q, hq, h⟩ := hS x hx
        exact ⟨q, mem_insert_of_mem hq, h⟩
  | succ t ih =>
    rw [cost]
    split
    · subst R
      exact ⟨∅, le_rfl, by simp [Hits]⟩
    obtain ⟨p, _, hp⟩ := exists_mem_eq_inf' univ_nonempty
      (fun p => cost k t (remaining k R p))
    obtain ⟨S, hs, hS⟩ := ih (remaining k R p) fun x hx => hr x (mem_filter.mp hx).1
    refine ⟨insert p S, ?_, ?_⟩
    · rw [hp, Nat.add_comm]
      exact (card_insert_le p S).trans (Nat.add_le_add_right hs 1)
    · intro x hx
      by_cases h : gap p x.1 x.2 ≤ k
      · exact ⟨p, mem_insert_self .., h⟩
      obtain ⟨q, hq, h'⟩ := hS x (mem_filter.mpr ⟨hx, lt_of_not_ge h⟩)
      exact ⟨q, mem_insert_of_mem hq, h'⟩

private theorem optimal (k t : ℕ) (R : Finset (Fin n × Fin n))
    (S : Finset (Equiv.Perm (Fin n))) (ht : R.card ≤ t) (hs : Hits k R S) :
    cost k t R ≤ S.card := by
  induction t generalizing R S with
  | zero => rw [cost]; omega
  | succ t ih =>
    rw [cost]
    split
    · exact Nat.zero_le _
    next h =>
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr h
      obtain ⟨p, hp, hpx⟩ := hs x hx
      have hlt : (remaining k R p).card < R.card := by
        apply card_lt_card
        exact ⟨filter_subset _ _, fun sub => (mem_filter.mp (sub hx)).2.not_ge hpx⟩
      have hres : Hits k (remaining k R p) (S.erase p) := by
        intro y hy
        obtain ⟨hyR, hy'⟩ := mem_filter.mp hy
        obtain ⟨q, hq, hqy⟩ := hs y hyR
        have hne : q ≠ p := by
          rintro rfl
          exact hy'.not_ge hqy
        exact ⟨q, mem_erase.mpr ⟨hne, hq⟩, hqy⟩
      have hb := ih _ _ (by omega : (remaining k R p).card ≤ t) hres
      have hc := inf'_le (fun q => cost k t (remaining k R q)) (mem_univ p)
      rw [card_erase_of_mem hp] at hb
      have := card_pos.mpr (show S.Nonempty from ⟨p, hp⟩)
      omega

private theorem least (n k : ℕ) :
    IsLeast {r : ℕ | ∃ S : Finset (Equiv.Perm (Fin n)), S.card = r ∧ covers k S} (M n k) := by
  let R := (univ : Finset (Fin n × Fin n)).filter fun e => e.1 < e.2
  obtain ⟨S, hs, hS⟩ := attainable k R.card R fun e he => (mem_filter.mp he).2
  constructor
  · refine ⟨S, le_antisymm hs (optimal k _ R S le_rfl hS), ?_⟩
    intro a b hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact hS (a,b) (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨p, hp, hg⟩ := hS (b,a) (mem_filter.mpr ⟨mem_univ _, h⟩)
    exact ⟨p, hp, by simpa only [gap, max_comm, min_comm] using hg⟩
  · rintro _ ⟨T, rfl, hT⟩
    apply optimal k R.card R T le_rfl
    exact fun e he => hT _ _ (mem_filter.mp he).2.ne

end OMA.S_mo_421897_c2

namespace OMA.S_mo_421897_c2

open Finset

private theorem lower (n k : ℕ) (hn : 2 < n) (hk : k ≤ n - 3) : 2 ≤ M n k := by
  obtain ⟨S, hS, hc⟩ := (least n k).1
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n - 1, by omega⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]; omega
  obtain ⟨p, hp, _⟩ := hc a b hab
  obtain ⟨q, hq, hg⟩ := hc (p a) (p b) (p.injective.ne hab)
  by_contra! h
  have he := card_le_one.mp (by omega : S.card ≤ 1) p hp q hq
  subst q
  simp only [gap, Equiv.symm_apply_apply, a, b] at hg
  omega

private def rotate (n : ℕ) : Equiv.Perm (Fin n) where
  toFun x := ⟨if x.val < n / 2 then x.val + (n - n / 2) else x.val - n / 2,
    by split <;> omega⟩
  invFun x := ⟨if x.val < n - n / 2 then x.val + n / 2 else x.val - (n - n / 2),
    by split <;> omega⟩
  left_inv x := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv x := by apply Fin.ext; dsimp; split_ifs <;> omega

private theorem upper (n k : ℕ) (hk : n - 2 ≤ 2 * k) : M n k ≤ 2 := by
  let S : Finset (Equiv.Perm (Fin n)) := {Equiv.refl _, (rotate n).symm}
  have hs : S.card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  refine le_trans ((least n k).2 (show S.card ∈ _ from ⟨S, rfl, ?_⟩)) hs
  intro a b _
  by_cases h : gap (Equiv.refl _) a b ≤ k
  · exact ⟨Equiv.refl _, by simp [S], h⟩
  refine ⟨(rotate n).symm, by simp [S], ?_⟩
  simp only [gap, Equiv.refl_symm, Equiv.refl_apply] at h
  simp only [gap, Equiv.symm_symm]
  dsimp [rotate]
  split_ifs <;> omega

end OMA.S_mo_421897_c2

open OMA.S_mo_421897_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_421897_c2.main := by
  intro n k hn hk
  have hl := lower n k hn hk
  exact ⟨least n k, hl, fun h => le_antisymm (upper n k h) hl⟩
