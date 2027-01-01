import OMAStatements.S_mo_448396_c2
import Mathlib

namespace PfMO448396
open OMA.S_mo_448396_c2 DyckStep

def ht (l : List DyckStep) : ℤ := (l.count U : ℤ) - (l.count D : ℤ)

@[simp] lemma ht_nil : ht [] = 0 := by simp [ht]
@[simp] lemma ht_U (l : List DyckStep) : ht (U :: l) = ht l + 1 := by
  simp [ht, List.count_cons]; ring
@[simp] lemma ht_D (l : List DyckStep) : ht (D :: l) = ht l - 1 := by
  simp [ht, List.count_cons]; ring
@[simp] lemma ht_app (l m : List DyckStep) : ht (l ++ m) = ht l + ht m := by
  simp [ht, List.count_append]; ring

lemma pre_app {r a b : List DyckStep} (h : r <+: a ++ b) :
    (r <+: a ∧ r ≠ a) ∨ ∃ t, t <+: b ∧ r = a ++ t := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append a b) with h1 | h1
  · by_cases e : r = a
    · exact Or.inr ⟨[], List.nil_prefix, by simp [e]⟩
    · exact Or.inl ⟨h1, e⟩
  · obtain ⟨t, rfl⟩ := h1
    exact Or.inr ⟨t, (List.prefix_append_right_inj a).1 h, rfl⟩

/-- `p` is the part of `p ++ q` up to the first visit of the maximal height. -/
def FM (p q : List DyckStep) : Prop :=
  (∀ r, r <+: p → r ≠ p → ht r < ht p) ∧ ∀ r, r <+: q → ht r ≤ 0

lemma FM_nonneg {p q} (h : FM p q) : 0 ≤ ht p := by
  by_cases e : p = []
  · simp [e]
  · have := h.1 [] List.nil_prefix (Ne.symm e)
    simp at this; exact this.le

lemma FM_le {p q r} (h : FM p q) (hr : r <+: p ++ q) : ht r ≤ ht p := by
  rcases pre_app hr with ⟨h1, h2⟩ | ⟨t, ht', rfl⟩
  · exact (h.1 r h1 h2).le
  · have := h.2 t ht'
    simp; exact this

lemma FM_exists (l : List DyckStep) : ∃ p q, l = p ++ q ∧ FM p q := by
  induction l with
  | nil => exact ⟨[], [], rfl, by
      constructor <;> intro r hr <;> simp_all⟩
  | cons x l ih =>
    obtain ⟨p, q, rfl, h⟩ := ih
    have h0 := FM_nonneg h
    have key : ∀ c : ℤ, (∀ m, ht (x :: m) = ht m + c) → 0 < ht p + c → FM (x :: p) q := by
      intro c hc hpos
      refine ⟨?_, h.2⟩
      intro r hr hne
      rcases List.prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
      · rw [hc]; simpa using hpos
      · rw [hc, hc]
        have := h.1 t ht' (fun e => hne (by rw [e]))
        omega
    cases x with
    | U => exact ⟨U :: p, q, rfl, key 1 (fun m => ht_U m) (by omega)⟩
    | D =>
      by_cases h2 : 0 < ht p + (-1)
      · exact ⟨D :: p, q, rfl, key (-1) (fun m => by rw [ht_D]; ring) h2⟩
      · refine ⟨[], D :: (p ++ q), rfl, ?_, ?_⟩
        · intro r hr hne
          exact absurd (List.prefix_nil.1 hr) hne
        · intro r hr
          rcases List.prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
          · simp
          · have := FM_le h ht'
            rw [ht_D]; omega

lemma FM_unique {p q p' q'} (h : FM p q) (h' : FM p' q') (e : p ++ q = p' ++ q') :
    p = p' ∧ q = q' := by
  have hp : p = p' := by
    by_contra hne
    have a1 : p <+: p' ++ q' := e ▸ List.prefix_append p q
    have a2 : p' <+: p ++ q := e ▸ List.prefix_append p' q'
    have b1 := FM_le h' a1
    have b2 := FM_le h a2
    rcases List.prefix_or_prefix_of_prefix a1 (List.prefix_append p' q') with c | c
    · have := h'.1 p c hne; omega
    · have := h.1 p' c (Ne.symm hne); omega
  subst hp
  exact ⟨rfl, List.append_cancel_left e⟩

lemma FM_up {p q} (h : FM p q) : FM (p ++ [U]) (D :: q) := by
  constructor
  · intro r hr hne
    have e : ht (p ++ [U]) = ht p + 1 := by simp
    rw [e]
    rcases pre_app hr with ⟨h1, h2⟩ | ⟨t, ht', rfl⟩
    · have := h.1 r h1 h2; omega
    · rcases List.prefix_cons_iff.1 ht' with rfl | ⟨s, rfl, hs⟩
      · simp
      · rw [List.prefix_nil.1 hs] at hne
        exact absurd rfl hne
  · intro r hr
    rcases List.prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
    · simp
    · have := h.2 t ht'
      rw [ht_D]; omega

lemma FM_side {p q} (h : FM p q) : FM p (D :: U :: q) := by
  refine ⟨h.1, ?_⟩
  intro r hr
  rcases List.prefix_cons_iff.1 hr with rfl | ⟨t, rfl, ht'⟩
  · simp
  · rcases List.prefix_cons_iff.1 ht' with rfl | ⟨s, rfl, hs⟩
    · simp
    · have := h.2 s hs
      simp; exact this

lemma ht_take (w : DyckWord) (i : ℕ) :
    (((w.toList.take i).count U - (w.toList.take i).count D : ℕ) : ℤ) = ht (w.toList.take i) := by
  rw [Nat.cast_sub (w.count_D_le_count_U i), ht]

lemma height_eq (w : DyckWord) {p q} (h : FM p q) (e : w.toList = p ++ q) :
    (height w : ℤ) = ht p := by
  apply le_antisymm
  · have : height w ≤ (ht p).toNat := by
      apply Finset.sup_le
      intro i _
      have h1 := ht_take w i
      have h2 : ht (w.toList.take i) ≤ ht p := FM_le h (by rw [← e]; exact List.take_prefix i w.toList)
      omega
    have := FM_nonneg h
    omega
  · have h1 := ht_take w p.length
    have h2 : w.toList.take p.length = p := by rw [e]; simp
    have h3 : (w.toList.take p.length).count U - (w.toList.take p.length).count D ≤ height w :=
      Finset.le_sup (f := fun i => (w.toList.take i).count U - (w.toList.take i).count D)
        (Finset.mem_range.2 (by rw [e]; simp))
    rw [h2] at h1 h3
    omega

lemma mkDyck (l : List DyckStep) (h0 : ht l = 0) (h : ∀ r, r <+: l → 0 ≤ ht r) :
    ∃ w : DyckWord, w.toList = l :=
  ⟨⟨l, by unfold ht at h0; omega, fun i => by
    have := h _ (List.take_prefix i l)
    unfold ht at this; omega⟩, rfl⟩

lemma ht_dyck (w : DyckWord) : ht w.toList = 0 := by
  have := w.count_U_eq_count_D
  unfold ht; omega

lemma ht_pre (w : DyckWord) {r} (h : r <+: w.toList) : 0 ≤ ht r := by
  rw [List.prefix_iff_eq_take.1 h, ← ht_take]
  positivity

/-- `v` arises from `w` by inserting `UD` or `DU` at the first visit of the maximum. -/
def R (w v : DyckWord) : Prop :=
  ∃ p q, FM p q ∧ w.toList = p ++ q ∧
    (v.toList = (p ++ [U]) ++ (D :: q) ∨ v.toList = p ++ (D :: U :: q))

lemma R_inj {w w' v} (h : R w v) (h' : R w' v) : w = w' := by
  obtain ⟨p, q, hF, hw, hv⟩ := h
  obtain ⟨p', q', hF', hw', hv'⟩ := h'
  have cross : ∀ {p q p' q'}, FM p q → FM p' q' →
      (p ++ [U]) ++ (D :: q) = p' ++ (D :: U :: q') → False := by
    intro p q p' q' hF hF' e
    obtain ⟨-, e2⟩ := FM_unique (FM_up hF) (FM_side hF') e
    have : q = U :: q' := by simpa using e2
    have := hF.2 [U] (by rw [this]; exact ⟨q', rfl⟩)
    simp at this
  apply DyckWord.ext
  rw [hw, hw']
  rcases hv with hv | hv <;> rcases hv' with hv' | hv'
  · obtain ⟨e1, e2⟩ := FM_unique (FM_up hF) (FM_up hF') (hv.symm.trans hv')
    have e1 : p = p' := by simpa using e1
    have e2 : q = q' := by simpa using e2
    rw [e1, e2]
  · exact (cross hF hF' (hv.symm.trans hv')).elim
  · exact (cross hF' hF (hv'.symm.trans hv)).elim
  · obtain ⟨e1, e2⟩ := FM_unique (FM_side hF) (FM_side hF') (hv.symm.trans hv')
    have e2 : q = q' := by simpa using e2
    rw [e1, e2]

lemma semilength_of {w v : DyckWord} (h : v.toList.length = w.toList.length + 2) :
    v.semilength = w.semilength + 1 := by
  have h1 := w.two_mul_semilength_eq_length
  have h2 := v.two_mul_semilength_eq_length
  omega

lemma R_exists (w : DyckWord) (hw : w.semilength ≠ 0) :
    (∃ v, R w v ∧ v.semilength = w.semilength + 1 ∧ height v = height w) ∧
    (∃ v, R w v ∧ v.semilength = w.semilength + 1 ∧ height v = height w + 1) := by
  obtain ⟨p, q, e, hF⟩ := FM_exists w.toList
  have hh := height_eq w hF e
  have hz := ht_dyck w
  have hpre : ∀ r, r <+: p → 0 ≤ ht r := fun r hr =>
    ht_pre w (e ▸ hr.trans (List.prefix_append p q))
  have hpre2 : ∀ r, r <+: q → 0 ≤ ht p + ht r := fun r hr => by
    have := ht_pre w (r := p ++ r) (e ▸ (List.prefix_append_right_inj p).2 hr)
    simpa using this
  have hpos : 1 ≤ ht p := by
    by_contra hc
    have hp0 := FM_nonneg hF
    have hne : w.toList ≠ [] := by
      intro h
      have := w.two_mul_semilength_eq_length
      rw [h, List.length_nil] at this; omega
    obtain ⟨t, ht'⟩ : ∃ t, w.toList = U :: t := by
      have := w.head_eq_U hne
      exact ⟨w.toList.tail, by rw [← this, List.cons_head_tail]⟩
    have := FM_le hF (r := [U]) (by rw [← e, ht']; exact ⟨t, rfl⟩)
    simp at this; omega
  rw [e, ht_app] at hz
  constructor
  · obtain ⟨v, hv⟩ := mkDyck (p ++ (D :: U :: q)) (by simp; omega) (by
      intro r hr
      rcases pre_app hr with ⟨h1, -⟩ | ⟨t, ht', rfl⟩
      · exact hpre r h1
      · rcases List.prefix_cons_iff.1 ht' with rfl | ⟨s, rfl, hs⟩
        · simp; omega
        · rcases List.prefix_cons_iff.1 hs with rfl | ⟨u, rfl, hu⟩
          · simp; omega
          · have := hpre2 u hu
            simp; omega)
    refine ⟨v, ⟨p, q, hF, e, Or.inr hv⟩, semilength_of (by rw [hv, e]; simp; omega), ?_⟩
    have := height_eq v (FM_side hF) hv
    omega
  · obtain ⟨v, hv⟩ := mkDyck ((p ++ [U]) ++ (D :: q)) (by simp; omega) (by
      intro r hr
      rw [List.append_assoc] at hr
      rcases pre_app hr with ⟨h1, -⟩ | ⟨t, ht', rfl⟩
      · exact hpre r h1
      · rcases List.prefix_cons_iff.1 (show t <+: U :: D :: q from ht') with rfl | ⟨s, rfl, hs⟩
        · simp; omega
        · rcases List.prefix_cons_iff.1 hs with rfl | ⟨u, rfl, hu⟩
          · simp; omega
          · have := hpre2 u hu
            simp; omega)
    refine ⟨v, ⟨p, q, hF, e, Or.inl hv⟩, semilength_of (by rw [hv, e]; simp; omega), ?_⟩
    have := height_eq v (FM_up hF) hv
    simp at this
    omega

lemma card_all (m : ℕ) : Nat.card {p : DyckWord // p.semilength = m} = catalan m := by
  rw [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]

lemma fin_sub (m : ℕ) (Q : DyckWord → Prop) : Finite {p : DyckWord // p.semilength = m ∧ Q p} :=
  Finite.of_injective (β := {p : DyckWord // p.semilength = m}) (fun p => ⟨p.1, p.2.1⟩)
    (fun p q h => Subtype.ext (congrArg (fun x => x.1) h))

lemma lower (m : ℕ) (hm : m ≠ 0) (Q : ℕ → Prop) (hQ : ∀ h, Q h ∨ Q (h + 1)) :
    catalan m ≤ Nat.card {p : DyckWord // p.semilength = m + 1 ∧ Q (height p)} := by
  have hex : ∀ w : {p : DyckWord // p.semilength = m},
      ∃ v : {p : DyckWord // p.semilength = m + 1 ∧ Q (height p)}, R w.1 v.1 := by
    rintro ⟨w, rfl⟩
    obtain ⟨⟨v, h1, h2, h3⟩, v', h1', h2', h3'⟩ := R_exists w hm
    rcases hQ (height w) with h | h
    · exact ⟨⟨v, h2, h3 ▸ h⟩, h1⟩
    · exact ⟨⟨v', h2', h3' ▸ h⟩, h1'⟩
  choose f hf using hex
  haveI := fin_sub (m + 1) (fun p => Q (height p))
  rw [← card_all]
  apply Nat.card_le_card_of_injective f
  intro w w' h
  exact Subtype.ext (R_inj (hf w) (h ▸ hf w'))

lemma total (n : ℕ) : E n + O n = catalan (n - 1) := by
  rw [← card_all, E, O]
  haveI := fin_sub (n - 1) (fun p => Even (height p))
  haveI := fin_sub (n - 1) (fun p => Odd (height p))
  rw [← Nat.card_sum]
  refine Nat.card_congr (Equiv.ofBijective
    (Sum.elim (fun p => ⟨p.1, p.2.1⟩) (fun p => ⟨p.1, p.2.1⟩)) ⟨?_, ?_⟩)
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩) (⟨q, hq⟩ | ⟨q, hq⟩) h <;>
      obtain rfl : p = q := congrArg (fun x => x.1) h
    · rfl
    · exact absurd hp.2 (Nat.not_even_iff_odd.2 hq.2)
    · exact absurd hq.2 (Nat.not_even_iff_odd.2 hp.2)
    · rfl
  · rintro ⟨p, hp⟩
    rcases Nat.even_or_odd (height p) with h | h
    · exact ⟨Sum.inl ⟨p, hp, h⟩, rfl⟩
    · exact ⟨Sum.inr ⟨p, hp, h⟩, rfl⟩

lemma cat_step (m : ℕ) : (catalan (2 * m + 1) : ZMod 2) = catalan m := by
  rw [catalan_succ', Nat.cast_sum,
    ← Finset.add_sum_erase _ _ (show (m, m) ∈ Finset.HasAntidiagonal.antidiagonal (2 * m) by simp; ring)]
  have h2 : ∀ x : ZMod 2, x * x = x := by decide
  have h3 : ∀ x : ZMod 2, x + x = 0 := by decide
  rw [Finset.sum_involution (fun p _ => p.swap)]
  · push_cast; rw [h2, add_zero]
  · intro p _
    push_cast [Prod.fst_swap, Prod.snd_swap]
    rw [mul_comm ((catalan p.2 : ℕ) : ZMod 2), h3]
  · rintro ⟨x, y⟩ hp _ h
    simp at hp h
    apply hp.1 <;> omega
  · rintro ⟨x, y⟩ hp
    simp at hp ⊢
    omega
  · rintro ⟨x, y⟩ _
    rfl

lemma cat_odd (k : ℕ) : (catalan (2 ^ k - 1) : ZMod 2) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Nat.one_le_two_pow (n := k)
    have e : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by rw [pow_succ]; omega
    rw [e, cat_step, ih]

end PfMO448396

open OMA.S_mo_448396_c2 PfMO448396 in
theorem OMA.solution : type_of% @OMA.S_mo_448396_c2.main := by
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hm : m ≠ 0 := by omega
    have h1 := lower m hm Even (fun h => by
      rcases Nat.even_or_odd h with h | h
      · exact Or.inl h
      · exact Or.inr h.add_one)
    have h2 := lower m hm Odd (fun h => by
      rcases Nat.even_or_odd h with h | h
      · exact Or.inr h.add_one
      · exact Or.inl h)
    have h3 := total (m + 2)
    change catalan m ≤ E (m + 2) at h1
    change catalan m ≤ O (m + 2) at h2
    change E (m + 2) + O (m + 2) = catalan (m + 1) at h3
    change catalan m ≤ E (m + 2) ∧ catalan m ≤ O (m + 2) ∧
      |a (m + 2)| ≤ (catalan (m + 1) : ℤ) - 2 * (catalan m : ℤ)
    refine ⟨h1, h2, ?_⟩
    unfold a
    rw [abs_le]
    constructor <;> omega
  · intro k h
    have h1 := cat_odd k
    have h2 := total (2 ^ k)
    have h3 : E (2 ^ k) = O (2 ^ k) := by unfold a at h; omega
    rw [← h2, h3] at h1
    push_cast at h1
    have h4 : ∀ x : ZMod 2, x + x ≠ 1 := by decide
    exact h4 _ h1
