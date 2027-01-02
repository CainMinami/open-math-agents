import OMAStatements.S_oeis_a297741_c2

namespace Oeisa297741Proof

open OMA.S_oeis_a297741_c2
open PowerSeries

def stepSet (s : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  s.biUnion fun p => moves.image fun d => p + d

def layer : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0)}
  | n + 1 => stepSet (layer n)

lemma ball_succ_def (n : ℕ) : ball (n + 1) = ball n ∪ stepSet (ball n) := rfl

lemma stepSet_union (s t : Finset (ℤ × ℤ)) :
    stepSet (s ∪ t) = stepSet s ∪ stepSet t := by
  ext z
  simp only [stepSet, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨p, hp | hp, h⟩
    · exact Or.inl ⟨p, hp, h⟩
    · exact Or.inr ⟨p, hp, h⟩
  · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
    · exact ⟨p, Or.inl hp, h⟩
    · exact ⟨p, Or.inr hp, h⟩

lemma stepSet_mono {s t : Finset (ℤ × ℤ)} (h : s ⊆ t) :
    stepSet s ⊆ stepSet t := by
  intro x hx
  simp only [stepSet, Finset.mem_biUnion, Finset.mem_image] at hx ⊢
  rcases hx with ⟨p, hp, d, hd, rfl⟩
  exact ⟨p, h hp, d, hd, rfl⟩

lemma zero_mem_layer_two : ((0 : ℤ), (0 : ℤ)) ∈ layer 2 := by
  have h1 : ((3 : ℤ), (4 : ℤ)) ∈ layer 1 := by
    change ((3 : ℤ), (4 : ℤ)) ∈ stepSet {(0, 0)}
    rw [stepSet, Finset.mem_biUnion]
    refine ⟨(0, 0), Finset.mem_singleton_self _, ?_⟩
    rw [Finset.mem_image]
    exact ⟨(3, 4), by simp [moves], by ext <;> simp⟩
  change ((0 : ℤ), (0 : ℤ)) ∈ stepSet (layer 1)
  rw [stepSet, Finset.mem_biUnion]
  refine ⟨(3, 4), h1, ?_⟩
  rw [Finset.mem_image]
  exact ⟨(-3, -4), by simp [moves], by ext <;> simp⟩

lemma layer_sub_add_two (n : ℕ) : layer n ⊆ layer (n + 2) := by
  induction n with
  | zero =>
    intro p hp
    simp only [layer, Finset.mem_singleton] at hp
    rw [hp]
    exact zero_mem_layer_two
  | succ n ih =>
    exact stepSet_mono ih

lemma ball_succ_eq_union (n : ℕ) : ball (n + 1) = layer (n + 1) ∪ layer n := by
  induction n with
  | zero =>
    simp [ball, layer, stepSet, Finset.union_comm]
  | succ n ih =>
    rw [ball_succ_def, ih, stepSet_union]
    change (layer (n + 1) ∪ layer n) ∪ (layer (n + 2) ∪ layer (n + 1)) =
      layer (n + 2) ∪ layer (n + 1)
    have hsub := layer_sub_add_two n
    ext p
    simp only [Finset.mem_union]
    constructor
    · rintro ((h1 | h0) | (h2 | h1))
      · exact Or.inr h1
      · exact Or.inl (hsub h0)
      · exact Or.inl h2
      · exact Or.inr h1
    · rintro (h2 | h1)
      · exact Or.inr (Or.inl h2)
      · exact Or.inl (Or.inl h1)

lemma layer_parity (n : ℕ) : ∀ p ∈ layer n, (p.1 + p.2 - (n : ℤ)) % 2 = 0 := by
  induction n with
  | zero =>
    intro p hp
    simp only [layer, Finset.mem_singleton] at hp
    rw [hp]
    omega
  | succ n ih =>
    intro p hp
    simp only [layer, stepSet, Finset.mem_biUnion, Finset.mem_image] at hp
    rcases hp with ⟨q, hq, d, hd, rfl⟩
    have hqp := ih q hq
    simp only [moves, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add, Nat.cast_one] <;> omega

lemma layer_disjoint (n : ℕ) : Disjoint (layer (n + 1)) (layer n) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp0
  have h1 := layer_parity (n + 1) p hp1
  have h0 := layer_parity n p hp0
  push_cast at h1
  omega

lemma ball_succ_card (n : ℕ) :
    (ball (n + 1)).card = (layer (n + 1)).card + (layer n).card := by
  rw [ball_succ_eq_union, Finset.card_union_of_disjoint (layer_disjoint n)]

def kmoves : Finset (ℕ × ℕ) :=
  {(0, 3), (0, 4), (7, 3), (7, 4), (3, 0), (3, 7), (4, 0), (4, 7)}

def kstep (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  s.biUnion fun p => kmoves.image fun d => (p.1 + d.1, p.2 + d.2)

def klayer : ℕ → Finset (ℕ × ℕ)
  | 0 => {(0, 0)}
  | n + 1 => kstep (klayer n)

def phi (n : ℕ) (p : ℕ × ℕ) : ℤ × ℤ :=
  (7 * (n : ℤ) - (p.1 : ℤ) - (p.2 : ℤ), (p.2 : ℤ) - (p.1 : ℤ))

lemma phi_injective (n : ℕ) : Function.Injective (phi n) := by
  intro p q hpq
  simp only [phi, Prod.mk.injEq] at hpq
  ext <;> omega

lemma phi_step_point (n : ℕ) (q : ℕ × ℕ) :
    moves.image (fun d => phi n q + d) =
      kmoves.image (fun d => phi (n + 1) (q.1 + d.1, q.2 + d.2)) := by
  ext z
  simp only [Finset.mem_image, moves, kmoves, Finset.mem_insert, Finset.mem_singleton, phi]
  constructor
  · rintro ⟨d, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · refine ⟨(0, 4), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(4, 0), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(3, 7), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(7, 3), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(0, 3), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(3, 0), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(4, 7), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(7, 4), by simp, ?_⟩; ext <;> simp <;> ring
  · rintro ⟨d, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
    · refine ⟨(4, 3), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(3, 4), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(-3, -4), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(-4, -3), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(4, -3), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(-3, 4), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(3, -4), by simp, ?_⟩; ext <;> simp <;> ring
    · refine ⟨(-4, 3), by simp, ?_⟩; ext <;> simp <;> ring

lemma layer_eq_image_phi (n : ℕ) : layer n = (klayer n).image (phi n) := by
  induction n with
  | zero =>
    ext z
    simp [layer, klayer, phi]
  | succ n ih =>
    simp only [layer, klayer, stepSet, kstep, ih, Finset.biUnion_image, Finset.image_biUnion]
    refine Finset.biUnion_congr rfl ?_
    intro q _
    rw [Finset.image_image]
    exact phi_step_point n q

lemma layer_card_eq_klayer (n : ℕ) : (layer n).card = (klayer n).card := by
  rw [layer_eq_image_phi, Finset.card_image_of_injective _ (phi_injective n)]

def Gset (a b : ℕ) : Finset ℕ :=
  ((Finset.range (a + 1)) ×ˢ (Finset.range (b + 1))).image fun ij => 3 * b + 7 * ij.1 + ij.2

lemma klayer_eq_biUnion (n : ℕ) :
    klayer n = (Finset.range (n + 1)).biUnion fun a => Gset a (n - a) ×ˢ Gset (n - a) a := by
  induction n with
  | zero =>
    ext p
    simp [klayer, Gset]
  | succ n ih =>
    ext ⟨k, l⟩
    simp only [klayer, kstep, ih, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
      Finset.mem_image, Gset, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨k0, l0⟩, ⟨a, ha, ⟨⟨i1, j1⟩, ⟨hi1, hj1⟩, hk0⟩, ⟨⟨j2, i2⟩, ⟨hj2, hi2⟩, hl0⟩⟩,
        d, hd, hkl1, hkl2⟩
      subst hk0; subst hl0; subst hkl1; subst hkl2
      simp only [kmoves, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · refine ⟨a + 1, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a + 1, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2, i2 + 1), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a + 1, by omega, ⟨(i1 + 1, j1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a + 1, by omega, ⟨(i1 + 1, j1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2, i2 + 1), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2 + 1, i2), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a, by omega, ⟨(i1, j1 + 1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩
      · refine ⟨a, by omega, ⟨(i1, j1 + 1), ⟨by omega, by omega⟩, by omega⟩,
          ⟨(j2 + 1, i2), ⟨by omega, by omega⟩, by omega⟩⟩
    · rintro ⟨a', ha', ⟨⟨i1, j1⟩, ⟨hi1, hj1⟩, hk⟩, ⟨⟨j2, i2⟩, ⟨hj2, hi2⟩, hl⟩⟩
      subst hk; subst hl
      rcases Nat.eq_zero_or_pos a' with rfl | ha'pos
      · -- a' = 0, so step in b (subtract 3 or 4 from k, 0 or 7 from l)
        by_cases hj1' : j1 ≤ n
        · by_cases hj2' : j2 ≤ n
          · refine ⟨(3 * n + 7 * i1 + j1, 7 * j2 + i2),
              ⟨0, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩,
              (3, 0), by simp [kmoves], by omega, by omega⟩
          · refine ⟨(3 * n + 7 * i1 + j1, 7 * (j2 - 1) + i2),
              ⟨0, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2 - 1, i2), ⟨by omega, by omega⟩, by omega⟩⟩,
              (3, 7), by simp [kmoves], by omega, by omega⟩
        · by_cases hj2' : j2 ≤ n
          · refine ⟨(3 * n + 7 * i1 + (j1 - 1), 7 * j2 + i2),
              ⟨0, by omega, ⟨(i1, j1 - 1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩,
              (4, 0), by simp [kmoves], by omega, by omega⟩
          · refine ⟨(3 * n + 7 * i1 + (j1 - 1), 7 * (j2 - 1) + i2),
              ⟨0, by omega, ⟨(i1, j1 - 1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2 - 1, i2), ⟨by omega, by omega⟩, by omega⟩⟩,
              (4, 7), by simp [kmoves], by omega, by omega⟩
      · -- a' >= 1, let a = a' - 1
        let a := a' - 1
        by_cases hi1' : i1 ≤ a
        · by_cases hi2' : i2 ≤ a
          · refine ⟨(3 * (n - a) + 7 * i1 + j1, 3 * a + 7 * j2 + i2),
              ⟨a, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩,
              (0, 3), by simp [kmoves], by omega, by omega⟩
          · refine ⟨(3 * (n - a) + 7 * i1 + j1, 3 * a + 7 * j2 + (i2 - 1)),
              ⟨a, by omega, ⟨(i1, j1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2, i2 - 1), ⟨by omega, by omega⟩, by omega⟩⟩,
              (0, 4), by simp [kmoves], by omega, by omega⟩
        · by_cases hi2' : i2 ≤ a
          · refine ⟨(3 * (n - a) + 7 * (i1 - 1) + j1, 3 * a + 7 * j2 + i2),
              ⟨a, by omega, ⟨(i1 - 1, j1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2, i2), ⟨by omega, by omega⟩, by omega⟩⟩,
              (7, 3), by simp [kmoves], by omega, by omega⟩
          · refine ⟨(3 * (n - a) + 7 * (i1 - 1) + j1, 3 * a + 7 * j2 + (i2 - 1)),
              ⟨a, by omega, ⟨(i1 - 1, j1), ⟨by omega, by omega⟩, by omega⟩,
                ⟨(j2, i2 - 1), ⟨by omega, by omega⟩, by omega⟩⟩,
              (7, 4), by simp [kmoves], by omega, by omega⟩

def inGProp (a b k : ℕ) : Prop :=
  3 * b ≤ k ∧ k ≤ 7 * a + 4 * b ∧ (6 ≤ b ∨ (k - 3 * b) % 7 ≤ b)

def inGBool (a b k : ℕ) : Bool :=
  decide (3 * b ≤ k) && decide (k ≤ 7 * a + 4 * b) &&
    (decide (6 ≤ b) || decide ((k - 3 * b) % 7 ≤ b))

lemma inGBool_eq_true_iff (a b k : ℕ) : inGBool a b k = true ↔ inGProp a b k := by
  simp [inGBool, inGProp, and_assoc]

lemma mem_Gset_iff (a b k : ℕ) : k ∈ Gset a b ↔ inGProp a b k := by
  simp only [Gset, Finset.mem_image, Finset.mem_product, Finset.mem_range, inGProp]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi, hj⟩, rfl⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    by_cases hb : 6 ≤ b
    · let m := k - 3 * b
      refine ⟨(min a (m / 7), m - 7 * min a (m / 7)), ⟨by omega, by omega⟩, by omega⟩
    · let m := k - 3 * b
      refine ⟨(m / 7, m % 7), ⟨by omega, by omega⟩, by omega⟩

def inKLayerBool (n k l : ℕ) : Bool :=
  (List.range (n + 1)).any fun a => inGBool a (n - a) k && inGBool (n - a) a l

lemma mem_klayer_iff_bool (n k l : ℕ) :
    (k, l) ∈ klayer n ↔ k < 7 * n + 1 ∧ l < 7 * n + 1 ∧ inKLayerBool n k l = true := by
  rw [klayer_eq_biUnion]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_product, mem_Gset_iff,
    inKLayerBool, List.any_eq_true, List.mem_range, Bool.and_eq_true, inGBool_eq_true_iff]
  constructor
  · rintro ⟨a, ha, hk, hl⟩
    unfold inGProp at hk hl
    refine ⟨by omega, by omega, a, ha, hk, hl⟩
  · rintro ⟨_, _, a, ha, hk, hl⟩
    exact ⟨a, ha, hk, hl⟩

lemma klayer_eq_biUnion_rows (n : ℕ) :
    klayer n = (Finset.range (7 * n + 1)).biUnion fun k =>
      ((Finset.range (7 * n + 1)).filter (fun l => inKLayerBool n k l = true)).image
        (fun l => (k, l)) := by
  ext ⟨k, l⟩
  rw [mem_klayer_iff_bool]
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_filter,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hk, hl, h⟩
    exact ⟨k, hk, l, ⟨hl, h⟩, rfl, rfl⟩
  · rintro ⟨k', hk', l', ⟨hl', h⟩, rfl, rfl⟩
    exact ⟨hk', hl', h⟩

lemma klayer_card_eq_sum_rows (n : ℕ) :
    (klayer n).card = ∑ k ∈ Finset.range (7 * n + 1),
      ((Finset.range (7 * n + 1)).filter (fun l => inKLayerBool n k l = true)).card := by
  rw [klayer_eq_biUnion_rows, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ => ?_
    exact Finset.card_image_of_injective _ fun a b h => by simpa using h
  · intro k1 _ k2 _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨l1, _, rfl⟩
    rcases hp2 with ⟨l2, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

def countRowAux (m n : ℕ) (validA : List ℕ) : ℕ :=
  (List.range m).countP fun l => validA.any fun a => inGBool (n - a) a l

def countRow (n k : ℕ) : ℕ :=
  countRowAux (7 * n + 1) n ((List.range (n + 1)).filter fun a => inGBool a (n - a) k)

def countKLayer (n : ℕ) : ℕ :=
  ((List.range (7 * n + 1)).map (countRow n)).sum

lemma list_any_filter (xs : List ℕ) (p q : ℕ → Bool) :
    (xs.filter p).any q = xs.any (fun a => p a && q a) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.any_cons]
    cases hp : p x <;> simp [ih]

lemma card_filter_range_eq_countP (m : ℕ) (p : ℕ → Bool) :
    ((Finset.range m).filter (fun x => p x = true)).card = (List.range m).countP p := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert, List.range_succ, List.countP_append]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem, ih]
      · simp [h]
      · simp
    · rw [ih]
      have hf : p m = false := Bool.eq_false_iff.mpr h
      simp [hf]

lemma sum_range_eq_list_sum (m : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range m, f k = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]
    simp

lemma klayer_card_eq_countKLayer (n : ℕ) : (klayer n).card = countKLayer n := by
  rw [klayer_card_eq_sum_rows, sum_range_eq_list_sum]
  unfold countKLayer
  congr 1
  apply List.map_congr_left
  intro k _
  rw [card_filter_range_eq_countP]
  unfold countRow countRowAux inKLayerBool
  congr 1
  funext l
  exact (list_any_filter (List.range (n + 1))
    (fun a => inGBool a (n - a) k) (fun a => inGBool (n - a) a l)).symm

lemma layer_card_0 : (layer 0).card = 1 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_1 : (layer 1).card = 8 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_2 : (layer 2).card = 33 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_3 : (layer 3).card = 96 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_4 : (layer 4).card = 225 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_5 : (layer 5).card = 456 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_6 : (layer 6).card = 833 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_7 : (layer 7).card = 1288 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_8 : (layer 8).card = 1793 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_9 : (layer 9).card = 2328 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_10 : (layer 10).card = 2905 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl
lemma layer_card_11 : (layer 11).card = 3540 := by
  rw [layer_card_eq_klayer, klayer_card_eq_countKLayer]; rfl

def isGap (n x : ℕ) : Prop :=
  x = 1 ∨ x = 2 ∨ x = 5 ∨ x + 5 = 7 * n ∨ x + 2 = 7 * n ∨ x + 1 = 7 * n

def cMax (n m : ℕ) : ℕ :=
  min n (min (m / 3) ((7 * n - m) / 3))

lemma not_isGap_of_inG {n a b m : ℕ} (hn : 12 ≤ n) (hab : a + b = n) (h : inGProp a b m) :
    ¬ isGap n m := by
  rcases h with ⟨h1, h2, h3⟩
  unfold isGap
  by_cases hb : 6 ≤ b
  · omega
  · have hrem : (m - 3 * b) % 7 ≤ b := h3.resolve_left hb
    have hbn : b < 6 := by omega
    subst hab
    interval_cases b <;> omega

lemma cMax_bound_of_inG {n a b m : ℕ} (hab : a + b = n) (h : inGProp a b m) :
    b ≤ cMax n m := by
  rcases h with ⟨h1, h2, _⟩
  unfold cMax
  omega

lemma mod7_cMax {n m : ℕ} (hn : 12 ≤ n) (hm : m ≤ 7 * n) (hgap : ¬ isGap n m)
    (hc : cMax n m < 6) :
    (m - 3 * cMax n m) % 7 ≤ cMax n m := by
  unfold isGap at hgap
  unfold cMax at hc ⊢
  omega

lemma inKLayerBool_iff_target {n k l : ℕ} (hn : 12 ≤ n) (hk : k ≤ 7 * n) (hl : l ≤ 7 * n) :
    inKLayerBool n k l = true ↔
      ¬ isGap n k ∧ ¬ isGap n l ∧ n ≤ cMax n k + cMax n l := by
  simp only [inKLayerBool, List.any_eq_true, List.mem_range, Bool.and_eq_true, inGBool_eq_true_iff]
  constructor
  · rintro ⟨a, ha, hgk, hgl⟩
    have hnk : ¬ isGap n k := not_isGap_of_inG hn (by omega) hgk
    have hnl : ¬ isGap n l := not_isGap_of_inG hn (by omega) hgl
    have hbk : n - a ≤ cMax n k := cMax_bound_of_inG (by omega) hgk
    have hal : a ≤ cMax n l := cMax_bound_of_inG (by omega) hgl
    exact ⟨hnk, hnl, by omega⟩
  · rintro ⟨hnk, hnl, hsum⟩
    by_cases hcl : cMax n l < 6
    · let a := cMax n l
      have hmod : (l - 3 * a) % 7 ≤ a := mod7_cMax hn hl hnl hcl
      refine ⟨a, ?_, ?_, ?_⟩
      · unfold a cMax; omega
      · unfold inGProp a
        refine ⟨?_, ?_, Or.inl ?_⟩ <;> (unfold cMax at hcl hsum ⊢; omega)
      · unfold inGProp a
        refine ⟨?_, ?_, Or.inr hmod⟩ <;> (unfold cMax at hcl hsum ⊢; omega)
    · by_cases hck : cMax n k < 6
      · let a := n - cMax n k
        have hmod : (k - 3 * cMax n k) % 7 ≤ cMax n k := mod7_cMax hn hk hnk hck
        refine ⟨a, ?_, ?_, ?_⟩
        · unfold a cMax; omega
        · unfold inGProp a
          have hsub : n - (n - cMax n k) = cMax n k := by unfold cMax; omega
          rw [hsub]
          refine ⟨?_, ?_, Or.inr hmod⟩ <;> (unfold cMax at hck hsum ⊢; omega)
        · unfold inGProp a
          refine ⟨?_, ?_, Or.inl ?_⟩ <;> (unfold cMax at hck hsum ⊢; omega)
      · let a := max (n - cMax n k) 6
        refine ⟨a, ?_, ?_, ?_⟩
        · unfold a cMax at *; omega
        · unfold inGProp a
          refine ⟨?_, ?_, Or.inl ?_⟩ <;> (unfold cMax at hcl hck hsum ⊢; omega)
        · unfold inGProp a
          refine ⟨?_, ?_, Or.inl ?_⟩ <;> (unfold cMax at hcl hck hsum ⊢; omega)

def gapSet (n : ℕ) : Finset ℕ :=
  {1, 2, 5, 7 * n - 5, 7 * n - 2, 7 * n - 1}

lemma mem_gapSet_iff {n x : ℕ} (hn : 12 ≤ n) : x ∈ gapSet n ↔ isGap n x := by
  simp only [gapSet, Finset.mem_insert, Finset.mem_singleton, isGap]
  omega

lemma gapSet_card {n : ℕ} (hn : 12 ≤ n) : (gapSet n).card = 6 := by
  unfold gapSet
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  rw [Finset.card_insert_of_notMem (by simp; omega)]
  simp

lemma filter_row_eq {n k : ℕ} (hn : 12 ≤ n) (hk : k ≤ 7 * n) :
    (Finset.range (7 * n + 1)).filter (fun l => inKLayerBool n k l = true) =
      if k ∈ gapSet n then ∅
      else Finset.Icc (3 * (n - cMax n k)) (7 * n - 3 * (n - cMax n k)) \ gapSet n := by
  ext l
  by_cases hkg : k ∈ gapSet n
  · rw [if_pos hkg]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
    intro hl hbool
    rw [inKLayerBool_iff_target hn hk (by omega)] at hbool
    rw [mem_gapSet_iff hn] at hkg
    exact hbool.1 hkg
  · rw [if_neg hkg]
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_sdiff, Finset.mem_Icc]
    rw [mem_gapSet_iff hn] at hkg
    constructor
    · rintro ⟨hl, hbool⟩
      rw [inKLayerBool_iff_target hn hk (by omega)] at hbool
      rw [mem_gapSet_iff hn]
      refine ⟨⟨?_, ?_⟩, hbool.2.1⟩ <;> (rcases hbool with ⟨_, _, hs⟩; unfold cMax at hs ⊢; omega)
    · rintro ⟨⟨hL, hR⟩, hlg⟩
      rw [mem_gapSet_iff hn] at hlg
      have hl : l < 7 * n + 1 := by omega
      refine ⟨hl, ?_⟩
      rw [inKLayerBool_iff_target hn hk (by omega)]
      refine ⟨hkg, hlg, ?_⟩
      unfold cMax at hL hR ⊢
      omega

def rowCard (n k : ℕ) : ℕ :=
  ((Finset.range (7 * n + 1)).filter (fun l => inKLayerBool n k l = true)).card

lemma rowCard_symm {n k : ℕ} (hn : 12 ≤ n) (hk : k ≤ 7 * n) :
    rowCard n (7 * n - k) = rowCard n k := by
  unfold rowCard
  rw [filter_row_eq hn (by omega), filter_row_eq hn hk]
  have hg : (7 * n - k ∈ gapSet n) ↔ (k ∈ gapSet n) := by
    rw [mem_gapSet_iff hn, mem_gapSet_iff hn]
    unfold isGap
    omega
  have hc : cMax n (7 * n - k) = cMax n k := by
    unfold cMax
    have hsub : 7 * n - (7 * n - k) = k := by omega
    rw [hsub, min_comm ((7 * n - k) / 3) (k / 3)]
  by_cases h : k ∈ gapSet n
  · rw [if_pos (hg.mpr h), if_pos h]
  · rw [if_neg (mt hg.mp h), if_neg h, hc]

lemma rowCard_mid {n k : ℕ} (hn : 12 ≤ n) (hk1 : 3 * n ≤ k) (hk2 : k ≤ 4 * n) :
    rowCard n k = 7 * n - 5 := by
  unfold rowCard
  rw [filter_row_eq hn (by omega)]
  have hkg : k ∉ gapSet n := by
    rw [mem_gapSet_iff hn]; unfold isGap; omega
  rw [if_neg hkg]
  have hc : cMax n k = n := by unfold cMax; omega
  rw [hc, Nat.sub_self, Nat.mul_zero, Nat.sub_zero]
  have hsub : gapSet n ⊆ Finset.Icc 0 (7 * n) := by
    intro x hx
    rw [Finset.mem_Icc]
    rw [mem_gapSet_iff hn] at hx
    unfold isGap at hx
    omega
  rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, gapSet_card hn]
  omega

lemma rowCard_near {n k : ℕ} (hn : 12 ≤ n) (hk1 : 3 * n - 3 ≤ k) (hk2 : k < 3 * n) :
    rowCard n k = 7 * n - 7 := by
  unfold rowCard
  rw [filter_row_eq hn (by omega)]
  have hkg : k ∉ gapSet n := by
    rw [mem_gapSet_iff hn]; unfold isGap; omega
  rw [if_neg hkg]
  have hc : cMax n k = n - 1 := by unfold cMax; omega
  have hL : 3 * (n - cMax n k) = 3 := by rw [hc]; omega
  rw [hL]
  have hinter : gapSet n ∩ Finset.Icc 3 (7 * n - 3) = {5, 7 * n - 5} := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
    rw [mem_gapSet_iff hn]
    unfold isGap
    omega
  rw [Finset.card_sdiff, hinter, Nat.card_Icc]
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  omega

lemma rowCard_outer {n k : ℕ} (hn : 12 ≤ n) (hk : k < 3 * n - 3) (hkg : ¬ isGap n k) :
    rowCard n k = n + 1 + 6 * (k / 3) := by
  unfold rowCard
  rw [filter_row_eq hn (by omega)]
  have hkg' : k ∉ gapSet n := by rwa [mem_gapSet_iff hn]
  rw [if_neg hkg']
  have hc : cMax n k = k / 3 := by unfold cMax; omega
  rw [hc]
  by_cases hk6 : 6 ≤ k
  · have hdisj : Disjoint (Finset.Icc (3 * (n - k / 3)) (7 * n - 3 * (n - k / 3))) (gapSet n) := by
      rw [Finset.disjoint_left]
      intro x hx hxg
      rw [Finset.mem_Icc] at hx
      rw [mem_gapSet_iff hn] at hxg
      unfold isGap at hxg
      omega
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Nat.card_Icc]
    omega
  · -- k in {0, 3, 4} since k < 6 and not isGap n k
    have hdisj : Disjoint (Finset.Icc (3 * (n - k / 3)) (7 * n - 3 * (n - k / 3))) (gapSet n) := by
      rw [Finset.disjoint_left]
      intro x hx hxg
      rw [Finset.mem_Icc] at hx
      rw [mem_gapSet_iff hn] at hxg
      unfold isGap at hkg hxg
      omega
    rw [Finset.sdiff_eq_self_of_disjoint hdisj, Nat.card_Icc]
    omega

lemma rowCard_gap {n k : ℕ} (hn : 12 ≤ n) (hk : k ≤ 7 * n) (hkg : isGap n k) :
    rowCard n k = 0 := by
  unfold rowCard
  rw [filter_row_eq hn hk, if_pos ((mem_gapSet_iff hn).mpr hkg), Finset.card_empty]

lemma sum_blocks_three (c : ℕ) : ∀ m : ℕ,
    ∑ i ∈ Finset.range (3 * m), (c + 6 * (i / 3)) = 3 * m * c + 9 * m * (m - 1) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have h3 : 3 * (m + 1) = 3 * m + 1 + 1 + 1 := by omega
    rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    have d0 : (3 * m) / 3 = m := by omega
    have d1 : (3 * m + 1) / 3 = m := by omega
    have d2 : (3 * m + 2) / 3 = m := by omega
    rw [d0, d1, d2]
    rcases m with _ | m
    · simp; omega
    · simp only [Nat.add_sub_cancel]
      ring

lemma sum_first_3n {n : ℕ} (hn : 12 ≤ n) :
    (∑ k ∈ Finset.range (3 * n), rowCard n k) + 9 * n + 15 = 12 * n ^ 2 := by
  have hsplit : 3 * n = 6 + 3 * (n - 3) + 3 := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have h6 : ∑ k ∈ Finset.range 6, rowCard n k = 3 * n + 15 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [rowCard_outer hn (by omega) (by unfold isGap; omega)]
    rw [rowCard_gap hn (by omega) (by unfold isGap; omega)]
    rw [rowCard_gap hn (by omega) (by unfold isGap; omega)]
    rw [rowCard_outer hn (by omega) (by unfold isGap; omega)]
    rw [rowCard_outer hn (by omega) (by unfold isGap; omega)]
    rw [rowCard_gap hn (by omega) (by unfold isGap; omega)]
    omega
  have hmid : ∑ i ∈ Finset.range (3 * (n - 3)), rowCard n (6 + i) =
      3 * (n - 3) * (n + 13) + 9 * (n - 3) * (n - 4) := by
    have hcongr : ∑ i ∈ Finset.range (3 * (n - 3)), rowCard n (6 + i) =
        ∑ i ∈ Finset.range (3 * (n - 3)), ((n + 13) + 6 * (i / 3)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [rowCard_outer hn (by omega) (by unfold isGap; omega)]
      omega
    rw [hcongr, sum_blocks_three (n + 13) (n - 3)]
    have hsub : n - 3 - 1 = n - 4 := by omega
    rw [hsub]
  have hlast : ∑ i ∈ Finset.range 3, rowCard n (6 + 3 * (n - 3) + i) = 3 * (7 * n - 7) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    rw [rowCard_near hn (by omega) (by omega)]
    rw [rowCard_near hn (by omega) (by omega)]
    rw [rowCard_near hn (by omega) (by omega)]
    omega
  rw [h6, hmid, hlast]
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 12 := ⟨n - 12, by omega⟩
  have h1 : d + 12 - 3 = d + 9 := by omega
  have h2 : d + 12 - 4 = d + 8 := by omega
  have h3 : 7 * (d + 12) - 7 = 7 * d + 77 := by omega
  rw [h1, h2, h3]
  ring

lemma sum_reflect_aux (m : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range m, f (m - 1 - i) := by
  simpa using (Finset.sum_range_reflect f m).symm

lemma layer_card_ge_12 {n : ℕ} (hn : 12 ≤ n) :
    (layer n).card + 16 * n + 35 = 31 * n ^ 2 := by
  rw [layer_card_eq_klayer, klayer_card_eq_sum_rows]
  change (∑ k ∈ Finset.range (7 * n + 1), rowCard n k) + 16 * n + 35 = 31 * n ^ 2
  have hsplit : 7 * n + 1 = 3 * n + (n + 1) + 3 * n := by omega
  rw [hsplit, Finset.sum_range_add, Finset.sum_range_add]
  have hmid : ∑ i ∈ Finset.range (n + 1), rowCard n (3 * n + i) = (n + 1) * (7 * n - 5) := by
    have hc : ∑ i ∈ Finset.range (n + 1), rowCard n (3 * n + i) =
        ∑ _i ∈ Finset.range (n + 1), (7 * n - 5) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact rowCard_mid hn (by omega) (by omega)
    rw [hc, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have htail : ∑ i ∈ Finset.range (3 * n), rowCard n (3 * n + (n + 1) + i) =
      ∑ k ∈ Finset.range (3 * n), rowCard n k := by
    rw [sum_reflect_aux (3 * n) (fun i => rowCard n (3 * n + (n + 1) + i))]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hidx : 3 * n + (n + 1) + (3 * n - 1 - k) = 7 * n - k := by omega
    rw [hidx, rowCard_symm hn (by omega)]
  rw [hmid, htail]
  have hfirst := sum_first_3n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 12 := ⟨n - 12, by omega⟩
  have h7 : 7 * (d + 12) - 5 = 7 * d + 79 := by omega
  rw [h7]
  zify at hfirst ⊢
  linarith

lemma layer_card_ge_10 {n : ℕ} (hn : 10 ≤ n) :
    ((layer n).card : ℤ) = 31 * (n : ℤ) ^ 2 - 16 * (n : ℤ) - 35 := by
  by_cases h12 : 12 ≤ n
  · have h := layer_card_ge_12 h12
    have hZ : ((layer n).card : ℤ) + 16 * (n : ℤ) + 35 = 31 * (n : ℤ) ^ 2 := by
      exact_mod_cast h
    linarith
  · have h1011 : n = 10 ∨ n = 11 := by omega
    rcases h1011 with rfl | rfl
    · rw [layer_card_10]; norm_num
    · rw [layer_card_11]; norm_num

lemma a_succ_card (n : ℕ) :
    a (n + 1) = ((layer (n + 1)).card : ℤ) + ((layer n).card : ℤ) := by
  unfold a
  rw [ball_succ_card, Nat.cast_add]

lemma a_quad {n : ℕ} (hn : 10 ≤ n) :
    a (n + 1) = 62 * (n : ℤ) ^ 2 + 30 * (n : ℤ) - 55 := by
  rw [a_succ_card, layer_card_ge_10 (by omega), layer_card_ge_10 hn]
  push_cast
  ring

lemma a_val_0 : a 0 = 1 := by simp [a, ball]
lemma a_val_1 : a 1 = 9 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, a_succ_card, layer_card_1, layer_card_0]; norm_num
lemma a_val_2 : a 2 = 41 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, a_succ_card, layer_card_2, layer_card_1]; norm_num
lemma a_val_3 : a 3 = 129 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, a_succ_card, layer_card_3, layer_card_2]; norm_num
lemma a_val_4 : a 4 = 321 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, a_succ_card, layer_card_4, layer_card_3]; norm_num
lemma a_val_5 : a 5 = 681 := by
  rw [show (5 : ℕ) = 4 + 1 from rfl, a_succ_card, layer_card_5, layer_card_4]; norm_num
lemma a_val_6 : a 6 = 1289 := by
  rw [show (6 : ℕ) = 5 + 1 from rfl, a_succ_card, layer_card_6, layer_card_5]; norm_num
lemma a_val_7 : a 7 = 2121 := by
  rw [show (7 : ℕ) = 6 + 1 from rfl, a_succ_card, layer_card_7, layer_card_6]; norm_num
lemma a_val_8 : a 8 = 3081 := by
  rw [show (8 : ℕ) = 7 + 1 from rfl, a_succ_card, layer_card_8, layer_card_7]; norm_num
lemma a_val_9 : a 9 = 4121 := by
  rw [show (9 : ℕ) = 8 + 1 from rfl, a_succ_card, layer_card_9, layer_card_8]; norm_num
lemma a_val_10 : a 10 = 5233 := by
  rw [show (10 : ℕ) = 9 + 1 from rfl, a_succ_card, layer_card_10, layer_card_9]; norm_num
lemma a_val_11 : a 11 = 6445 := by
  have h := a_quad (n := 10) (by omega); norm_num at h; exact h
lemma a_val_12 : a 12 = 7777 := by
  have h := a_quad (n := 11) (by omega); norm_num at h; exact h
lemma a_val_13 : a 13 = 9233 := by
  have h := a_quad (n := 12) (by omega); norm_num at h; exact h

lemma a_rec {n : ℕ} (hn : 13 < n) :
    a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
  have e0 : m + 14 = (m + 13) + 1 := by omega
  have e1 : m + 14 - 1 = (m + 12) + 1 := by omega
  have e2 : m + 14 - 2 = (m + 11) + 1 := by omega
  have e3 : m + 14 - 3 = (m + 10) + 1 := by omega
  rw [e0, e1, e2, e3, a_quad (by omega), a_quad (by omega), a_quad (by omega), a_quad (by omega)]
  push_cast
  ring

lemma a_gf :
    (PowerSeries.mk a : PowerSeries ℤ) * (1 - X) ^ 3 =
      1 + 6 * X + 17 * X ^ 2 + 32 * X ^ 3 + 48 * X ^ 4 + 64 * X ^ 5 + 80 * X ^ 6 - 24 * X ^ 7
        - 96 * X ^ 8 - 48 * X ^ 9 - 8 * X ^ 10 + 28 * X ^ 11 + 20 * X ^ 12 + 4 * X ^ 13 := by
  have hlhs : (PowerSeries.mk a : PowerSeries ℤ) * (1 - X) ^ 3 =
      PowerSeries.mk a - PowerSeries.C 3 * (PowerSeries.mk a * X ^ 1) +
        PowerSeries.C 3 * (PowerSeries.mk a * X ^ 2) - PowerSeries.mk a * X ^ 3 := by
    simp only [map_ofNat]
    ring
  have hrhs : (1 + 6 * X + 17 * X ^ 2 + 32 * X ^ 3 + 48 * X ^ 4 + 64 * X ^ 5 + 80 * X ^ 6 -
      24 * X ^ 7 - 96 * X ^ 8 - 48 * X ^ 9 - 8 * X ^ 10 + 28 * X ^ 11 + 20 * X ^ 12 +
      4 * X ^ 13 : PowerSeries ℤ) =
      1 + PowerSeries.C 6 * X ^ 1 + PowerSeries.C 17 * X ^ 2 + PowerSeries.C 32 * X ^ 3 +
      PowerSeries.C 48 * X ^ 4 + PowerSeries.C 64 * X ^ 5 + PowerSeries.C 80 * X ^ 6 -
      PowerSeries.C 24 * X ^ 7 - PowerSeries.C 96 * X ^ 8 - PowerSeries.C 48 * X ^ 9 -
      PowerSeries.C 8 * X ^ 10 + PowerSeries.C 28 * X ^ 11 + PowerSeries.C 20 * X ^ 12 +
      PowerSeries.C 4 * X ^ 13 := by
    simp only [map_ofNat, pow_one]
  rw [hlhs, hrhs]
  ext k
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  by_cases hk : 13 < k
  · have h1 : 1 ≤ k := by omega
    have h2 : 2 ≤ k := by omega
    have h3 : 3 ≤ k := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    have n0 : k ≠ 0 := by omega
    have n1 : k ≠ 1 := by omega
    have n2 : k ≠ 2 := by omega
    have n3 : k ≠ 3 := by omega
    have n4 : k ≠ 4 := by omega
    have n5 : k ≠ 5 := by omega
    have n6 : k ≠ 6 := by omega
    have n7 : k ≠ 7 := by omega
    have n8 : k ≠ 8 := by omega
    have n9 : k ≠ 9 := by omega
    have n10 : k ≠ 10 := by omega
    have n11 : k ≠ 11 := by omega
    have n12 : k ≠ 12 := by omega
    have n13 : k ≠ 13 := by omega
    simp only [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, ↓reduceIte]
    have hrec := a_rec hk
    linarith
  · have hk' : k ≤ 13 := by omega
    interval_cases k <;>
      simp [a_val_0, a_val_1, a_val_2, a_val_3, a_val_4, a_val_5, a_val_6, a_val_7,
        a_val_8, a_val_9, a_val_10, a_val_11, a_val_12, a_val_13]

theorem prove_all :
    (∀ n : ℕ, 10 ≤ n → a (n + 1) = 62 * (n : ℤ) ^ 2 + 30 * n - 55) ∧
    (PowerSeries.mk a : PowerSeries ℤ) * (1 - X) ^ 3 =
      1 + 6 * X + 17 * X ^ 2 + 32 * X ^ 3 + 48 * X ^ 4 + 64 * X ^ 5 + 80 * X ^ 6 - 24 * X ^ 7
        - 96 * X ^ 8 - 48 * X ^ 9 - 8 * X ^ 10 + 28 * X ^ 11 + 20 * X ^ 12 + 4 * X ^ 13 ∧
    ∀ n : ℕ, 13 < n → a n = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) :=
  ⟨fun _ hn => a_quad hn, a_gf, fun _ hn => a_rec hn⟩

end Oeisa297741Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a297741_c2.main :=
  Oeisa297741Proof.prove_all
