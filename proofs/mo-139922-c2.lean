import OMAStatements.S_mo_139922_c2

section
open OMA.S_mo_139922_c2
namespace TreePicture
variable {a : Ordinal.{0}} {p q : PathAt a}

theorem peel {b} {t : PathAt a} (h : below a (b :: t) p) : p = t ∨ below a t p := by
  obtain ⟨hv, hs, hl⟩ := h
  rcases List.suffix_cons_iff.1 hs with rfl | s
  · simp at hl
  exact s.length_le.eq_or_lt.imp s.eq_of_length fun l => ⟨hv.1, s, l⟩

theorem descend (h : below a q p) : label a q < label a p := by
  induction q with
  | nil => simp [below] at h
  | cons b t ih =>
    rcases peel h with rfl | s
    exacts [h.1.2, h.1.2.trans (ih s)]

theorem cover : edge a q p ↔ node a q ∧ ∃ b, q = b :: p := by
  obtain _ | ⟨b, t⟩ := q
  · simp [edge, below]
  refine ⟨fun ⟨h, hn⟩ => ⟨h.1, b, ?_⟩, fun ⟨hv, c, e⟩ => ?_⟩
  · rw [(peel h).resolve_right fun s => hn ⟨t, by simp [below, h.1], s⟩]
  · cases e
    refine ⟨by simp [below, hv], fun ⟨r, ⟨_, _, h⟩, _, _, k⟩ => ?_⟩
    simp at h
    omega

theorem child (hp : node a p) {b : Ordinal.{0}} (hb : b < label a p) :
    ∃! q, edge a q p ∧ label a q = b := by
  have le : label a p ≤ a := by
    obtain _ | ⟨x, _⟩ := p
    exacts [le_rfl, x.2.le]
  let x : Set.Iio a := ⟨b, hb.trans_le le⟩
  refine ⟨x :: p, ⟨cover.2 ⟨⟨hp, hb⟩, x, rfl⟩, rfl⟩, fun q ⟨he, eq⟩ => ?_⟩
  obtain ⟨_, y, rfl⟩ := cover.1 he
  exact congrArg (· :: p) (Subtype.ext eq)

def cut (s : ℚ × ℚ) (n : ℕ) : ℚ := s.1 + (s.2 - s.1) / (n + 1)

theorem decreasing {s : ℚ × ℚ} (h : s.1 < s.2) : StrictAnti (cut s) := fun m n _ => by
  have := sub_pos.2 h
  unfold cut
  gcongr

variable (f : Set.Iio a → ℕ)

def box : PathAt a → ℚ × ℚ
  | [] => (0, 1)
  | b :: t => (cut (box t) (2 * f b + 2), cut (box t) (2 * f b + 1))

theorem width : ∀ t : PathAt a, (box f t).1 < (box f t).2
  | [] => zero_lt_one
  | _ :: t => decreasing (width t) (Nat.lt_succ_self _)

theorem inside (b : Set.Iio a) (t : PathAt a) :
    (box f t).1 < (box f (b :: t)).1 ∧ (box f (b :: t)).2 < (box f t).2 := by
  have w := width f t
  exact ⟨lt_add_of_pos_right _ (div_pos (sub_pos.2 w) (by positivity)),
    (decreasing w (Nat.succ_pos _)).trans_eq (by simp [cut])⟩

theorem nested (h : below a q p) :
    (box f p).1 < (box f q).1 ∧ (box f q).2 < (box f p).2 := by
  induction q with
  | nil => simp [below] at h
  | cons b t ih =>
    have l := inside f b t
    rcases peel h with rfl | s
    exacts [l, ⟨(ih s).1.trans l.1, l.2.trans (ih s).2⟩]

theorem separate (hf : Function.Injective f) (len : p.length = q.length) (ne : p ≠ q) :
    (box f p).2 < (box f q).1 ∨ (box f q).2 < (box f p).1 := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons b t ih =>
    obtain _ | ⟨c, u⟩ := q
    · simp at len
    rcases eq_or_ne t u with rfl | e
    · have : f b ≠ f c := hf.ne fun h => ne (h ▸ rfl)
      simp only [box, (decreasing (width f t)).lt_iff_gt]
      omega
    have l := inside f b t
    have m := inside f c u
    exact (ih (Nat.succ.inj len) e).imp (fun h => l.2.trans (h.trans m.1)) fun h => m.2.trans (h.trans l.1)

end TreePicture

open TreePicture

theorem OMA.solution : type_of% @OMA.S_mo_139922_c2.main := by
  intro a _
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Set.Iio a)
  refine ⟨inferInstance, trivial, rfl,
    Subrelation.wf descend (InvImage.wf (label a) wellFounded_lt),
    fun _ _ => cover, fun _ hp _ hb => child hp hb,
    fun p hp c => forall_lt_iff_le.symm.trans ⟨fun h q he => h (descend he.1), fun h d lt => ?_⟩,
    Prod.fst ∘ box f, Prod.snd ∘ box f, rfl, rfl,
    width f, fun _ _ => nested f, fun _ _ => separate f hf⟩
  obtain ⟨q, ⟨he, rfl⟩, -⟩ := child hp lt
  exact h q he

end
