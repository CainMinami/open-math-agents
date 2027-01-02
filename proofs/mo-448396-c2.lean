import OMAStatements.S_mo_448396_c2
import Mathlib

namespace PfMO448396
open OMA.S_mo_448396_c2 DyckStep List

def ht (l : List DyckStep) : ℤ := l.count U - l.count D

/-- `p` is the part of `p ++ q` up to the first visit of the maximal height. -/
def FM (p q : List DyckStep) : Prop :=
  (∀ r, r <+: p → r ≠ p → ht r < ht p) ∧ ∀ r, r <+: q → ht r ≤ 0

lemma FM_le {p q r} (h : FM p q) (hr : r <+: p ++ q) : ht r ≤ ht p := by
  rcases prefix_or_prefix_of_prefix hr (p.prefix_append q) with c | ⟨t, rfl⟩
  · rcases eq_or_ne r p with rfl | e
    exacts [le_rfl, (h.1 r c e).le]
  · have := h.2 t (by simpa using hr)
    simp [ht] at this ⊢; omega

lemma FM_exists (l : List DyckStep) : ∃ p q, l = p ++ q ∧ FM p q := by
  induction l with
  | nil => exact ⟨[], [], rfl, by simp [FM, ht]⟩
  | cons x l ih =>
    obtain ⟨p, q, rfl, h⟩ := ih
    by_cases c : 0 < ht (x :: p)
    · refine ⟨x :: p, q, rfl, fun r hr d => ?_, h.2⟩
      rcases prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
      · exact c
      · have := h.1 t ht' (by simpa using d)
        cases x <;> simp [ht] at this ⊢ <;> omega
    · refine ⟨[], x :: (p ++ q), rfl, by simp, fun r hr => ?_⟩
      rcases prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
      · exact le_rfl
      · have := FM_le h ht'
        cases x <;> simp [ht] at this c ⊢ <;> omega

lemma FM_unique {p q p' q'} (h : FM p q) (h' : FM p' q') (e : p ++ q = p' ++ q') :
    p = p' ∧ q = q' := by
  have a : p <+: p' ++ q' := ⟨q, e⟩
  have := FM_le h' a
  have := FM_le h ⟨q', e.symm⟩
  obtain rfl : p = p' := by
    by_contra c
    rcases prefix_or_prefix_of_prefix a (p'.prefix_append q') with d | d
    · have := h'.1 p d c; omega
    · have := h.1 p' d (Ne.symm c); omega
  simpa using e

lemma FM_up {p q} (h : FM p q) : FM (p ++ [U]) (D :: q) := by
  refine ⟨fun r hr c => ?_, fun r hr => ?_⟩
  · have := FM_le h (((prefix_concat_iff.1 hr).resolve_left c).trans (p.prefix_append q))
    simp [ht] at this ⊢; omega
  · rcases prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
    · exact le_rfl
    · have := h.2 t ht'
      simp [ht] at this ⊢; omega

lemma FM_side {p q} (h : FM p q) : FM p (D :: U :: q) :=
  ⟨h.1, by simpa [← mem_inits, inits_cons, ht] using h.2⟩

lemma height_eq (w : DyckWord) {p q} (h : FM p q) (e : w.toList = p ++ q) :
    (height w : ℤ) = ht p := by
  have h0 : 0 ≤ ht p := FM_le h nil_prefix
  have h1 : height w ≤ (ht p).toNat := Finset.sup_le fun i _ => by
    have := FM_le h ((p ++ q).take_prefix i)
    simp only [e]; unfold ht at *; omega
  have h2 : p.count U - p.count D ≤ height w :=
    Finset.le_sup_of_le (b := p.length) (by simp [e]) (by simp [e])
  unfold ht at *; omega

lemma ht_pre (w : DyckWord) {r} (h : r <+: w.toList) : 0 ≤ ht r := by
  have := w.count_D_le_count_U r.length
  rw [← prefix_iff_eq_take.1 h] at this
  unfold ht; omega

/-- `v` arises from `w` by inserting `UD` or `DU` at the first visit of the maximum. -/
def R (w v : DyckWord) : Prop :=
  ∃ p q, FM p q ∧ w.toList = p ++ q ∧ (v.toList = p ++ U :: D :: q ∨ v.toList = p ++ D :: U :: q)

lemma R_inj {w w' v} (h : R w v) (h' : R w' v) : w = w' := by
  obtain ⟨p, q, hF, hw, hv⟩ := h
  obtain ⟨p', q', hF', hw', hv'⟩ := h'
  have cross : ∀ {p q p' q'}, FM p q → FM p' q' → p ++ U :: D :: q ≠ p' ++ D :: U :: q' := by
    intro p q p' q' hF hF' e
    obtain ⟨-, e⟩ := FM_unique (FM_up hF) (FM_side hF') (by simpa using e)
    obtain rfl : q = U :: q' := by simpa using e
    exact absurd (hF.2 [U] (by simp)) (by decide)
  ext1
  rcases hv with hv | hv <;> rcases hv' with hv' | hv' <;> rw [hv] at hv'
  · have := FM_unique (FM_up hF) (FM_up hF') (by simpa using hv'); simp_all
  · cases cross hF hF' hv'
  · cases cross hF' hF hv'.symm
  · have := FM_unique (FM_side hF) (FM_side hF') hv'; simp_all

lemma card_all (m : ℕ) : Nat.card {p : DyckWord // p.semilength = m} = catalan m := by
  rw [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]

lemma lower (m : ℕ) (hm : m ≠ 0) (Q : ℕ → Prop) (hQ : ∀ h, Q h ∨ Q (h + 1)) :
    catalan m ≤ Nat.card {p : DyckWord // p.semilength = m + 1 ∧ Q (height p)} := by
  have hex : ∀ w : {p : DyckWord // p.semilength = m},
      ∃ v : {p : DyckWord // p.semilength = m + 1 ∧ Q (height p)}, R w.1 v.1 := by
    rintro ⟨w, rfl⟩
    obtain ⟨p, q, e, hF⟩ := FM_exists w.toList
    have hh := height_eq w hF e
    have h0 : w ≠ 0 := by rintro rfl; exact hm rfl
    have hpos : 1 ≤ ht p := FM_le (r := [U]) hF (by
      rw [← e, ← w.cons_tail_dropLast_concat h0]; exact ⟨_, rfl⟩)
    have ins : ∀ x y, x ≠ y →
        ∃ v : DyckWord, v.toList = p ++ x :: y :: q ∧ v.semilength = w.semilength + 1 := by
      intro x y hxy
      have hz := w.count_U_eq_count_D
      have key : ∀ r, r <+: p ++ x :: y :: q → 0 ≤ ht r := fun r hr => by
        rcases prefix_or_prefix_of_prefix hr (p.prefix_append _) with c | ⟨t, rfl⟩
        · exact ht_pre w (e ▸ c.trans (p.prefix_append q))
        · rw [prefix_append_right_inj] at hr
          have := ht_pre w (r := p ++ t.drop 2) (e ▸ (prefix_append_right_inj p).2 (hr.drop 2))
          rcases t with _ | ⟨a, _ | ⟨b, u⟩⟩
          · simpa using this
          · cases a <;> simp [ht] at hpos ⊢ <;> omega
          · simp [cons_prefix_cons] at hr this
            rw [hr.1, hr.2.1]
            cases x <;> cases y <;> simp [ht] at hxy this ⊢ <;> omega
      refine ⟨⟨p ++ x :: y :: q, ?_, fun i => by
        have := key _ (take_prefix i _); simp [ht] at this; omega⟩, rfl, ?_⟩
      all_goals cases x <;> cases y <;> simp [DyckWord.semilength, e] at hxy hz ⊢ <;> omega
    rcases hQ (height w) with h | h
    · obtain ⟨v, hv, hs⟩ := ins D U nofun
      have := height_eq v (FM_side hF) hv
      exact ⟨⟨v, hs, by convert h using 1; omega⟩, p, q, hF, e, .inr hv⟩
    · obtain ⟨v, hv, hs⟩ := ins U D nofun
      have := height_eq v (FM_up hF) (by simpa using hv)
      simp [ht] at this hh
      exact ⟨⟨v, hs, by convert h; omega⟩, p, q, hF, e, .inl hv⟩
  choose f hf using hex
  have : Finite {p : DyckWord // p.semilength = m + 1 ∧ Q (height p)} :=
    .of_equiv _ (Equiv.subtypeSubtypeEquivSubtypeInter _ _)
  rw [← card_all]
  exact Nat.card_le_card_of_injective f fun w w' h => Subtype.ext (R_inj (hf w) (h ▸ hf w'))

lemma total (n : ℕ) : E n + O n = catalan (n - 1) := by
  rw [← card_all, O]
  simp only [← Nat.not_even_iff_odd]
  exact Set.ncard_inter_add_ncard_sdiff_eq_ncard {p : DyckWord | p.semilength = n - 1}
    {p | Even (height p)} (inferInstanceAs (Finite {p : DyckWord // p.semilength = n - 1}))

lemma cat_odd (k : ℕ) : (catalan (2 ^ k - 1) : ZMod 2) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 by
      rw [pow_succ]; have := k.two_pow_pos; omega]
    generalize 2 ^ k - 1 = m at ih ⊢
    rw [catalan_succ', Nat.cast_sum, ← Finset.add_sum_erase _ _
        (show (m, m) ∈ Finset.HasAntidiagonal.antidiagonal (2 * m) by simp [two_mul]),
      Finset.sum_involution (fun p _ => p.swap)]
    · simp [ih]
    · intro p _; simp [mul_comm, CharTwo.add_self_eq_zero]
    · intro p hp _ h; simp [Prod.ext_iff] at hp h; omega
    · intro p hp; simp [Prod.ext_iff] at hp ⊢; omega
    · simp

end PfMO448396

open OMA.S_mo_448396_c2 PfMO448396 in
theorem OMA.solution : type_of% @OMA.S_mo_448396_c2.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have h1 : catalan m ≤ E (m + 2) :=
      lower m (by omega) Even fun _ => (em _).imp_right Nat.even_add_one.2
    have h2 : catalan m ≤ O (m + 2) :=
      lower m (by omega) Odd fun _ => (em _).imp_right Nat.odd_add_one.2
    have h3 : E (m + 2) + O (m + 2) = catalan (m + 1) := total _
    exact ⟨h1, h2, by simp [a, abs_le]; omega⟩
  · intro k h
    have h1 := cat_odd k
    rw [← total, show E (2 ^ k) = O (2 ^ k) by unfold a at h; omega, Nat.cast_add,
      CharTwo.add_self_eq_zero] at h1
    exact zero_ne_one h1
