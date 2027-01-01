import OMAStatements.S_mo_139922_c2

open OMA.S_mo_139922_c2
namespace TreePicture
variable {a : Ordinal.{0}} {p q : PathAt a}

theorem descend (h : below a q p) :
    node a p ∧ label a q < label a p := by
  induction q with
  | nil => simp [below] at h
  | cons b t ih =>
    obtain ⟨⟨ht, hb⟩, hs, hl⟩ := h
    simp only [List.length_cons] at hl
    rcases List.suffix_cons_iff.mp hs with e | s
    · subst p
      simp at hl
    by_cases e : p = t
    · subst p
      exact ⟨ht, hb⟩
    have lt : p.length < t.length := by
      by_contra hn
      apply e
      have eq : t.length - p.length = 0 := by omega
      simpa [eq] using List.suffix_iff_eq_append.mp s
    obtain ⟨hp, hlt⟩ := ih ⟨ht, s, lt⟩
    exact ⟨hp, hb.trans hlt⟩

theorem cover : edge a q p ↔ node a q ∧ ∃ b, q = b :: p := by
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h.1, ?_⟩
    cases q with
    | nil => simp [below] at h
    | cons b t =>
      obtain ⟨hv, hs, hl⟩ := h
      simp only [List.length_cons] at hl
      rcases List.suffix_cons_iff.mp hs with e | s
      · subst p
        simp at hl
      by_cases lt : p.length < t.length
      · exact (hn ⟨t, ⟨hv, List.suffix_cons_iff.mpr (.inr (by simp)), by simp⟩,
          hv.1, s, lt⟩).elim
      have eq : t.length - p.length = 0 := by omega
      have e : p = t := by simpa [eq] using List.suffix_iff_eq_append.mp s
      subst p
      exact ⟨b, rfl⟩
  · rintro ⟨hv, b, rfl⟩
    refine ⟨⟨hv, List.suffix_cons_iff.mpr (.inr (by simp)), by simp⟩, ?_⟩
    rintro ⟨r, ⟨_, _, h⟩, _, _, k⟩
    simp only [List.length_cons] at h
    omega

theorem child (hp : node a p) {b : Ordinal.{0}} (hb : b < label a p) :
    ∃! q, edge a q p ∧ label a q = b := by
  have le : label a p ≤ a := by
    cases p with
    | nil => exact le_rfl
    | cons x t => exact x.property.le
  let x : Set.Iio a := ⟨b, hb.trans_le le⟩
  refine ⟨x :: p, ⟨cover.mpr ⟨⟨hp, hb⟩, x, rfl⟩, rfl⟩, ?_⟩
  rintro q ⟨he, eq⟩
  obtain ⟨_, y, rfl⟩ := cover.mp he
  have e : y = x := Subtype.ext eq
  rw [e]

def cut (s : ℚ × ℚ) (n : ℕ) : ℚ :=
  s.1 + (s.2 - s.1) * (1 / ((n : ℚ) + 1))

theorem decreasing {s : ℚ × ℚ} (h : s.1 < s.2) : StrictAnti (cut s) := by
  intro m n hmn
  unfold cut
  exact add_lt_add_right (mul_lt_mul_of_pos_left
    (one_div_lt_one_div_of_lt (by positivity)
      (by exact_mod_cast Nat.add_lt_add_right hmn 1)) (sub_pos.mpr h)) _

variable (f : Set.Iio a → ℕ)

def box : PathAt a → ℚ × ℚ
  | [] => (0, 1)
  | b :: t => (cut (box t) (2 * f b + 2), cut (box t) (2 * f b + 1))

theorem width (t : PathAt a) : (box f t).1 < (box f t).2 := by
  induction t with
  | nil => norm_num [box]
  | cons b t ih => exact decreasing ih (Nat.lt_succ_self (2 * f b + 1))

theorem inside (b : Set.Iio a) (t : PathAt a) :
    (box f t).1 < (box f (b :: t)).1 ∧ (box f (b :: t)).2 < (box f t).2 := by
  have w := width f t
  constructor
  · simp only [box, cut]
    have hw := sub_pos.mpr w
    exact lt_add_of_pos_right _ (by positivity)
  · have e : cut (box f t) 0 = (box f t).2 := by simp [cut]
    exact (decreasing w (show 0 < 2 * f b + 1 by omega)).trans_eq e

theorem nested (h : below a q p) :
    (box f p).1 < (box f q).1 ∧ (box f q).2 < (box f p).2 := by
  induction q with
  | nil => simp [below] at h
  | cons b t ih =>
    obtain ⟨hv, hs, hl⟩ := h
    simp only [List.length_cons] at hl
    rcases List.suffix_cons_iff.mp hs with e | s
    · subst p
      simp at hl
    obtain ⟨l, r⟩ := inside f b t
    by_cases lt : p.length < t.length
    · obtain ⟨u, v⟩ := ih ⟨hv.1, s, lt⟩
      exact ⟨u.trans l, r.trans v⟩
    have eq : t.length - p.length = 0 := by omega
    have e : p = t := by simpa [eq] using List.suffix_iff_eq_append.mp s
    subst p
    exact ⟨l, r⟩

theorem separate (hf : Function.Injective f) (len : p.length = q.length) (ne : p ≠ q) :
    (box f p).2 < (box f q).1 ∨ (box f q).2 < (box f p).1 := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons b t ih =>
    cases q with
    | nil => simp at len
    | cons c u =>
      simp only [List.length_cons, Nat.succ.injEq] at len
      by_cases e : t = u
      · subst u
        have h : f b ≠ f c := fun he => ne (by rw [hf he])
        simp only [box]
        rcases lt_or_gt_of_ne h with hlt | hgt
        · right
          apply decreasing (width f t)
          omega
        · left
          apply decreasing (width f t)
          omega
      obtain ⟨l, r⟩ := inside f b t
      obtain ⟨m, n⟩ := inside f c u
      rcases ih len e with h | h
      · exact .inl (r.trans (h.trans m))
      · exact .inr (n.trans (h.trans l))

end TreePicture

open TreePicture

theorem OMA.solution : type_of% @OMA.S_mo_139922_c2.main := by
  intro a ha
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set.Iio a)
  refine ⟨inferInstanceAs (Countable (List (Set.Iio a))), trivial, rfl,
    (InvImage.wf (label a) wellFounded_lt).mono (fun _ _ h => (descend h).2),
    fun _ _ => cover, fun _ hp _ hb => child hp hb, ?_, ?_⟩
  · intro p hp c
    constructor
    · intro le q he
      exact (descend he.1).2.trans_le le
    · intro h
      by_contra! lt
      obtain ⟨q, ⟨he, eq⟩, _⟩ := child hp lt
      exact (ne_of_lt (h q he)) eq
  · exact ⟨fun p => (box f p).1, fun p => (box f p).2, rfl, rfl,
      width f, fun _ _ h => nested f h, fun _ _ => separate f hf⟩
