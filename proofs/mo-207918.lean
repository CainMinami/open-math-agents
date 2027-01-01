import OMAStatements.S_mo_207918

-- Problem: mo-207918 (statement written in this run, statements/mo-207918.lean)
-- Credit: @julianibarz

namespace OMA.Disproof_mo_207918

open Pointwise OMA.S_mo_207918 List

variable {G : Type} [AddCommGroup G] (k : ℕ)

abbrev skel (w : List (Option G)) : List Bool := w.map Option.isSome

def tot (w : List (Option G)) (p : ℕ) : G := (w.take p).reduceOption.sum

def Cut (s : List Bool) (p : ℕ) : Prop :=
  ∀ i j, i < p → p ≤ j → j ≤ i + k → s[i]? = some true → s[j]? ≠ some true

def R (u v : List (Option G)) : Prop :=
  skel u = skel v ∧ ∀ p, Cut k (skel u) p → tot u p = tot v p

lemma tot_append (u v : List (Option G)) (p : ℕ) :
    tot (u ++ v) p = tot u p + tot v (p - u.length) := by
  simp [tot, take_append, reduceOption_append]

lemma tot_zero (w : List (Option G)) (p : ℕ) (h : ∀ i, i < p → (skel w)[i]? ≠ some true) :
    tot w p = 0 := by
  have : (w.take p).reduceOption = [] := filterMap_eq_nil_iff.2 fun a ha => by
    obtain ⟨i, hi⟩ := getElem?_of_mem ha
    rw [getElem?_take] at hi
    split_ifs at hi with hp
    have := h i hp
    cases a <;> simp_all
  simp [tot, this]

lemma tot_full (w : List (Option G)) (p : ℕ) (h : ∀ j, p ≤ j → (skel w)[j]? ≠ some true) :
    tot w p = w.reduceOption.sum := by
  have h0 := tot_zero (w.drop p) (w.drop p).length fun i _ => by
    simpa using h (p + i) (by omega)
  rw [tot, take_length] at h0
  conv_rhs => rw [← take_append_drop p w, reduceOption_append, sum_append, h0, add_zero]
  rfl

lemma cut_length (s : List Bool) : Cut k s s.length := fun _ _ _ h _ _ y => by
  simp [getElem?_eq_none h] at y

lemma cut_mono {s t : List Bool} {p n : ℕ} (h : Cut k s p)
    (H : ∀ i, t[i]? = some true → s[n + i]? = some true) : Cut k t (p - n) :=
  fun i j _ _ _ x y => h (n + i) (n + j) (by omega) (by omega) (by omega) (H i x) (H j y)

lemma R_append {a b c d : List (Option G)} (h : R k a b) (h' : R k c d) : R k (a ++ c) (b ++ d) := by
  have hl : a.length = b.length := by simpa using congrArg length h.1
  refine ⟨by simp [h.1, h'.1], fun p hp => ?_⟩
  rw [tot_append, tot_append, ← hl, h.2 p, h'.2 (p - a.length)]
  · exact cut_mono k hp fun i x => by simp [getElem?_append_right, x]
  · exact cut_mono k (n := 0) hp fun i x => by
      rw [zero_add, skel, map_append, getElem?_append_left (List.getElem?_eq_some_iff.1 x).1]
      exact x

lemma left {a b c : List (Option G)} (h : R k (a ++ b) (a ++ c)) : R k b c := by
  have hs : skel b = skel c := by simpa using h.1
  refine ⟨hs, fun q hq => ?_⟩
  by_cases hc : Cut k (skel (a ++ b)) (a.length + q)
  · simpa [tot_append] using h.2 _ hc
  have h0 : ∀ i, i < q → (skel b)[i]? ≠ some true := fun i hi x => hc fun i' j' _ _ _ x' y' => by
    replace y' : (skel b)[j' - a.length]? = some true := by
      simpa [getElem?_append_right, show a.length ≤ j' by omega] using y'
    rcases le_total a.length i' with h4 | h4
    · exact hq (i' - a.length) _ (by omega) (by omega) (by omega)
        (by simpa [getElem?_append_right, h4] using x') y'
    · exact hq i _ hi (by omega) (by omega) x y'
  rw [tot_zero b q h0, tot_zero c q (hs ▸ h0)]

lemma right {a b c : List (Option G)} (h : R k (b ++ a) (c ++ a)) : R k b c := by
  have hs : skel b = skel c := by simpa using h.1
  have hl : b.length = c.length := by simpa using congrArg length hs
  have ht : b.reduceOption.sum = c.reduceOption.sum := by
    have := h.2 _ (cut_length k (skel (b ++ a)))
    rw [tot, tot, length_map, take_length, show (b ++ a).length = (c ++ a).length by simp [hl],
      take_length, reduceOption_append, reduceOption_append, sum_append, sum_append] at this
    exact add_right_cancel this
  refine ⟨hs, fun q hq => ?_⟩
  by_cases hc : Cut k (skel (b ++ a)) q
  · simpa [tot_append, hl] using h.2 _ hc
  have h0 : ∀ j, q ≤ j → (skel b)[j]? ≠ some true := fun j hj y => hc fun i' j' _ _ _ x' y' => by
    have hj' : j < b.length := by simpa using (List.getElem?_eq_some_iff.1 y).1
    replace x' : (skel b)[i']? = some true := by
      simpa [getElem?_append_left, show i' < b.length by omega] using x'
    rcases le_total j j' with h4 | h4
    · exact hq i' j (by omega) hj (by omega) x' y
    · exact hq i' j' (by omega) (by omega) (by omega) x'
        (by simpa [getElem?_append_left, show j' < b.length by omega] using y')
  rw [tot_full b q h0, tot_full c q (hs ▸ h0), ht]

def con : Con (FreeMonoid (Option G)) where
  r := R k
  iseqv := ⟨fun _ => ⟨rfl, fun _ _ => rfl⟩,
    fun h => ⟨h.1.symm, fun p hp => (h.2 p (h.1 ▸ hp)).symm⟩,
    fun h h' => ⟨h.1.trans h'.1, fun p hp => (h.2 p hp).trans (h'.2 p (h.1 ▸ hp))⟩⟩
  mul' := R_append k

instance : IsCancelMul (con k (G := G)).Quotient where
  mul_left_cancel x y z :=
    Quotient.inductionOn₃ x y z fun _ _ _ h => (Con.eq _).2 (left k ((Con.eq _).1 h))
  mul_right_cancel x y z :=
    Quotient.inductionOn₃ x y z fun _ _ _ h => (Con.eq _).2 (right k ((Con.eq _).1 h))

def q (w : List (Option G)) : (con k (G := G)).Quotient := (FreeMonoid.ofList w : FreeMonoid (Option G))

def A : Set (con k (G := G)).Quotient := Set.range fun a => q k [a]

lemma q_eq {u v : List (Option G)} : q k u = q k v ↔ R k u v := Con.eq _

lemma sub (m : ℕ) : prodSet (A k (G := G)) m ⊆ q k '' {w | w.length = m + 1} := by
  induction m with
  | zero => rintro _ ⟨a, rfl⟩; exact ⟨[a], rfl, rfl⟩
  | succ m ih =>
    rintro _ ⟨_, hu, _, ⟨a, rfl⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := ih hu
    exact ⟨w ++ [a], by simp_all, rfl⟩

lemma mem (a : Option G) (w : List (Option G)) : q k (a :: w) ∈ prodSet (A k) w.length := by
  induction w using reverseRecOn with
  | nil => exact Set.mem_range_self a
  | append_singleton w b ih =>
    rw [length_append]
    exact Set.mul_mem_mul ih (show q k [b] ∈ A k from ⟨b, rfl⟩)

end OMA.Disproof_mo_207918

section
open OMA.Disproof_mo_207918 OMA.S_mo_207918 List

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_207918.main) := by
  rintro ⟨k, c, hk, hmain⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ (k * (c * (k + 2))) := ⟨_, rfl⟩
  have : 0 < B := by rw [hB]; positivity
  have : NeZero (2 * B) := ⟨by omega⟩
  have hfin (m) : (prodSet (A k (G := ZMod (2 * B))) m).Finite :=
    ((finite_length_eq _ _).image _).subset (sub k m)
  have hA : (A k (G := ZMod (2 * B))).ncard = 2 * B + 1 := by
    rw [A, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_option, ZMod.card]
    intro a b h
    have h := (q_eq k).1 h
    have := h.2 _ (cut_length k (skel [a]))
    rcases a with _ | a <;> rcases b with _ | b <;> simp_all [R, tot]
  have upper : (prodSet (A k (G := ZMod (2 * B))) (k - 1)).ncard ≤ 2 ^ k * (2 * B) := by
    choose w hw using fun x : prodSet (A k (G := ZMod (2 * B))) (k - 1) => sub k _ x.2
    have hl (x) : (w x).length = k := (hw x).1.trans (by omega)
    let g : _ → List.Vector Bool k × ZMod (2 * B) :=
      fun x => (⟨skel (w x), by simp [hl]⟩, (w x).reduceOption.sum)
    have hf : g.Injective := by
      intro x y h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      replace h1 : skel (w x) = skel (w y) := congrArg Subtype.val h1
      apply Subtype.ext
      rw [← (hw x).2, ← (hw y).2]
      refine (q_eq k).2 ⟨h1, fun p hp => ?_⟩
      by_cases h0 : ∀ i, i < p → (skel (w x))[i]? ≠ some true
      · rw [tot_zero _ p h0, tot_zero _ p (h1 ▸ h0)]
      have h3 : ∀ j, p ≤ j → (skel (w x))[j]? ≠ some true := by
        push Not at h0
        obtain ⟨i, hi, z⟩ := h0
        intro j hj y
        have : j < k := by simpa [hl] using (List.getElem?_eq_some_iff.1 y).1
        exact hp i j hi hj (by omega) z y
      rw [tot_full _ p h3, tot_full _ p (h1 ▸ h3), h2]
    simpa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g hf
  have lower : (2 * B) ^ 2 ≤ (prodSet (A k (G := ZMod (2 * B))) (k + 1)).ncard := by
    let f (p : ZMod (2 * B) × ZMod (2 * B)) := q k (some p.1 :: (replicate k none ++ [some p.2]))
    have hf : f.Injective := by
      intro p p' h
      have h := (q_eq k).1 h
      have h1 := h.2 1 fun i j hi hj _ _ y => by
        obtain ⟨j, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
        simp [getElem?_append, show j < k by omega] at y
      have h2 := h.2 _ (cut_length k _)
      simp [tot] at h1
      simp [tot, h1, take_of_length_le, reduceOption_append, reduceOption_replicate_none] at h2
      exact Prod.ext h1 h2
    have := Set.ncard_le_ncard (s := Set.range f) (by
      rintro _ ⟨p, rfl⟩
      have := mem k (some p.1) (replicate k none ++ [some p.2])
      rwa [length_append, length_replicate] at this) (hfin (k + 1))
    rwa [Set.ncard_range_of_injective hf, Nat.card_prod, Nat.card_zmod, ← sq] at this
  have := calc (2 * B) ^ 2 * (2 * B + 1) ^ (c * (k + 2))
      ≤ (prodSet (A k (G := ZMod (2 * B))) (k + 1)).ncard * (2 * B + 1) ^ (c * (k + 2)) :=
        Nat.mul_le_mul_right _ lower
    _ ≤ (prodSet (A k (G := ZMod (2 * B))) (k - 1)).ncard ^ (c * (k + 2)) * (2 * B + 1) :=
        hA ▸ hmain _ (A k) (Set.finite_range _) (Set.range_nonempty _) (k + 2) (by omega)
    _ ≤ (2 ^ k * (2 * B + 1)) ^ (c * (k + 2)) * (2 * B + 1) := by
        gcongr; exact upper.trans (Nat.mul_le_mul_left _ (by omega))
    _ = B * (2 * B + 1) * (2 * B + 1) ^ (c * (k + 2)) := by rw [mul_pow, ← pow_mul, ← hB]; ring
  have := Nat.le_of_mul_le_mul_right this (by positivity)
  nlinarith

end
