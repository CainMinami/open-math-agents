import OMAStatements.S_oeis_a058048_c2

open OMA.S_oeis_a058048_c2

namespace Cycle89

-- Jeff Heleen's witness from Prime Puzzle 114. The second entry is
-- the least divisor above 1, capped at 90.
private def orbit : List (ℕ × ℕ) :=
  [(335272373, 90),
   (29839241198, 2),
   (14919620599, 13),
   (1147663123, 90),
   (102142017948, 2),
   (51071008974, 2),
   (25535504487, 3),
   (8511834829, 90),
   (757553299782, 2),
   (378776649891, 3),
   (126258883297, 90),
   (11237040613434, 2),
   (5618520306717, 3),
   (1872840102239, 71),
   (26378029609, 90),
   (2347644635202, 2),
   (1173822317601, 3),
   (391274105867, 19),
   (20593373993, 90),
   (1832810285378, 2),
   (916405142689, 90),
   (81560057699322, 2),
   (40780028849661, 3),
   (13593342949887, 3),
   (4531114316629, 90),
   (403269174179982, 2),
   (201634587089991, 3),
   (67211529029997, 3),
   (22403843009999, 11),
   (2036713000909, 90),
   (181267457080902, 2),
   (90633728540451, 3),
   (30211242846817, 37),
   (816520076941, 90),
   (72670286847750, 2),
   (36335143423875, 3),
   (12111714474625, 5),
   (2422342894925, 5),
   (484468578985, 5),
   (96893715797, 17),
   (5699630341, 17)]

private def states := orbit.map Prod.fst

private def check (x d : ℕ) : Prop :=
  x ≠ 1 ∧ 2 ≤ d ∧ (∀ i ∈ List.range d, 2 ≤ i → ¬ i ∣ x) ∧
    (if 89 < d then x * 89 + 1 ∈ states else d ∣ x ∧ x / d ∈ states)

set_option maxHeartbeats 2000000 in
private theorem certificate : ∀ a ∈ orbit, check a.1 a.2 := by
  unfold check
  decide +kernel

private theorem closed {x : ℕ} (hx : x ∈ states) :
    x ≠ 1 ∧ generalizedCollatzStep 89 x ∈ states := by
  obtain ⟨⟨y,d⟩, ha, rfl⟩ := List.mem_map.mp hx
  have h : check y d := certificate _ ha
  obtain ⟨hne, hd, lower, next⟩ := h
  have hle : d ≤ y.minFac := by
    by_contra! hlt
    exact lower _ (List.mem_range.mpr hlt) (Nat.minFac_prime hne).two_le (Nat.minFac_dvd y)
  refine ⟨hne, ?_⟩
  change generalizedCollatzStep 89 y ∈ states
  unfold generalizedCollatzStep
  split_ifs at next with hbig
  · rwa [if_pos (lt_of_lt_of_le hbig hle)]
  · have heq := le_antisymm (Nat.minFac_le_of_dvd hd next.1) hle
    rw [heq, if_neg hbig]
    exact next.2

theorem avoids (k : ℕ) : (generalizedCollatzStep 89)^[k] 335272373 ≠ 1 := by
  refine (closed (x := (generalizedCollatzStep 89)^[k] 335272373) ?_).1
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (closed ih).2

end Cycle89

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a058048_c2.main) := by
  intro h
  obtain ⟨k, hk⟩ := h 89 (by decide) 335272373 (by decide)
  exact Cycle89.avoids k hk
