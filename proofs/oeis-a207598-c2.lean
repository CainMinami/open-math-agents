import OMAStatements.S_oeis_a207598_c2
import Mathlib

-- The former edition's proof of its theorem (from the site), copied with credit; only the
-- namespace openings and the name of its final theorem are adapted.

namespace A207598Aux

def RS : List ℕ := [25, 27, 28, 29, 30, 31, 51, 54, 55, 57, 59, 60, 61, 62, 63, 76, 77, 78, 79, 89, 91, 92, 93, 94, 95, 102, 103, 108, 109, 110, 111, 115, 118, 119, 121, 123, 124, 125, 126, 127]

open OMA.S_oeis_a207598_c2 in
lemma rows_eq : rows 7 0 2 = RS := by decide +kernel

open OMA.S_oeis_a207598_c2 in
def cnt (rs : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | h + 1, r => ((below rs r).map (cnt rs h)).sum

open OMA.S_oeis_a207598_c2 in
lemma cnt_succ (rs : List ℕ) (h r : ℕ) :
    cnt rs (h + 1) r = ((below rs r).map (cnt rs h)).sum := rfl

open OMA.S_oeis_a207598_c2 in
lemma len_tails (rs : List ℕ) (h : ℕ) : ∀ r : ℕ, (tails rs h r).length = cnt rs h r := by
  induction h with
  | zero =>
    intro r
    simp [tails, cnt]
  | succ h ih =>
    intro r
    rw [cnt_succ, tails, List.length_flatMap]
    congr 1
    refine List.map_congr_left (fun s _ => ?_)
    simp only [List.length_map, ih]

lemma flat_len (rs : List ℕ) (T : List (List ℕ)) :
    (rs.flatMap fun r => T.map (r :: ·)).length = rs.length * T.length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons]
    ring

open OMA.S_oeis_a207598_c2 in
lemma sum_lin (rs : List ℕ) (h : ℕ)
    (hP : ∀ s ∈ rs, cnt rs (h + 5) s + 10 * cnt rs (h + 3) s + 5 * cnt rs (h + 1) s
      = 5 * cnt rs (h + 4) s + 10 * cnt rs (h + 2) s + cnt rs h s) :
    ∀ l : List ℕ, (∀ s ∈ l, s ∈ rs) →
      (l.map (cnt rs (h + 5))).sum + 10 * (l.map (cnt rs (h + 3))).sum
          + 5 * (l.map (cnt rs (h + 1))).sum
        = 5 * (l.map (cnt rs (h + 4))).sum + 10 * (l.map (cnt rs (h + 2))).sum
          + (l.map (cnt rs h)).sum := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons s l ih =>
    intro hl
    have h1 := hP s (hl s List.mem_cons_self)
    have h2 := ih (fun t ht => hl t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons]
    omega

open OMA.S_oeis_a207598_c2 in
lemma allP (rs : List ℕ)
    (hb : ∀ s ∈ rs, cnt rs 5 s + 10 * cnt rs 3 s + 5 * cnt rs 1 s
      = 5 * cnt rs 4 s + 10 * cnt rs 2 s + cnt rs 0 s) :
    ∀ h : ℕ, ∀ s ∈ rs, cnt rs (h + 5) s + 10 * cnt rs (h + 3) s + 5 * cnt rs (h + 1) s
      = 5 * cnt rs (h + 4) s + 10 * cnt rs (h + 2) s + cnt rs h s := by
  intro h
  induction h with
  | zero => exact hb
  | succ h ih =>
    intro r _
    have key := sum_lin rs h ih (below rs r) (fun s hs => (List.mem_filter.mp hs).1)
    rw [← cnt_succ, ← cnt_succ, ← cnt_succ, ← cnt_succ, ← cnt_succ, ← cnt_succ] at key
    exact key

lemma base : ∀ s ∈ RS, cnt RS 5 s + 10 * cnt RS 3 s + 5 * cnt RS 1 s
      = 5 * cnt RS 4 s + 10 * cnt RS 2 s + cnt RS 0 s := by decide +kernel

lemma mem_full : (2 ^ 7 - 1) ∈ RS := by decide +kernel

open OMA.S_oeis_a207598_c2 in
lemma a_succ (n : ℕ) : a (n + 1) = ((RS.length * cnt RS n (2 ^ 7 - 1) : ℕ) : ℤ) := by
  have h : a (n + 1) = (((rows 7 0 2).flatMap fun r =>
      (tails (rows 7 0 2) n (2 ^ 7 - 1)).map (r :: ·)).length : ℤ) := rfl
  rw [h, flat_len, len_tails, rows_eq]

open OMA.S_oeis_a207598_c2 in
lemma vals : a 0 = 0 ∧ a 1 = 40 ∧ a 2 = 1600 ∧ a 3 = 9240 ∧ a 4 = 30400 ∧ a 5 = 75400 :=
  ⟨rfl, (a_succ 0).trans (by decide +kernel), (a_succ 1).trans (by decide +kernel),
    (a_succ 2).trans (by decide +kernel), (a_succ 3).trans (by decide +kernel),
    (a_succ 4).trans (by decide +kernel)⟩

open OMA.S_oeis_a207598_c2 in
lemma a_rec (n : ℕ) : a (n + 6) = 5 * a (n + 5) - 10 * a (n + 4) + 10 * a (n + 3)
    - 5 * a (n + 2) + a (n + 1) := by
  have hP := allP RS base n (2 ^ 7 - 1) mem_full
  have h2 : a (n + 2) = ((RS.length * cnt RS (n + 1) (2 ^ 7 - 1) : ℕ) : ℤ) := a_succ (n + 1)
  have h1 : a (n + 1) = ((RS.length * cnt RS n (2 ^ 7 - 1) : ℕ) : ℤ) := a_succ n
  rw [(a_succ (n + 5)), (a_succ (n + 4)), (a_succ (n + 3)), (a_succ (n + 2)), h2, h1]
  have hZ : ((cnt RS (n + 5) (2 ^ 7 - 1) : ℕ) : ℤ) + 10 * ((cnt RS (n + 3) (2 ^ 7 - 1) : ℕ) : ℤ)
      + 5 * ((cnt RS (n + 1) (2 ^ 7 - 1) : ℕ) : ℤ)
      = 5 * ((cnt RS (n + 4) (2 ^ 7 - 1) : ℕ) : ℤ) + 10 * ((cnt RS (n + 2) (2 ^ 7 - 1) : ℕ) : ℤ)
        + ((cnt RS n (2 ^ 7 - 1) : ℕ) : ℤ) := by
    exact_mod_cast hP
  push_cast
  linear_combination ((RS.length : ℕ) : ℤ) * hZ

end A207598Aux

open OMA.S_oeis_a207598_c2 PowerSeries in
theorem A207598Aux.parent_thm :
    (PowerSeries.mk a * (1-PowerSeries.X)^5 =
      40 * PowerSeries.X * (1 + 35*PowerSeries.X + 41*PowerSeries.X^2 - 5*PowerSeries.X^3)) ∧
    (∀ n : Nat, a (n+6) = 5*a (n+5) - 10*a (n+4) + 10*a (n+3) - 5*a (n+2) + a (n+1)) := by
  refine ⟨?_, A207598Aux.a_rec⟩
  obtain ⟨v0, v1, v2, v3, v4, v5⟩ := A207598Aux.vals
  have hD : ((1 : PowerSeries ℤ) - X) ^ 5
      = C 1 * X ^ 0 + C (-5) * X ^ 1 + C 10 * X ^ 2 + C (-10) * X ^ 3 + C 5 * X ^ 4
        + C (-1) * X ^ 5 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  have hN : (40 * X * (1 + 35 * X + 41 * X ^ 2 - 5 * X ^ 3) : PowerSeries ℤ)
      = C (40) * X ^ 1 + C (1400) * X ^ 2 + C (1640) * X ^ 3 + C (-200) * X ^ 4 := by
    simp only [map_neg, map_ofNat, map_one]; ring
  rw [hD, hN]
  ext n
  simp only [mul_add, map_add, ← mul_assoc, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_C,
    PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [v0]
  · simp [v0, v1]
  · simp [v0, v1, v2]
  · simp [v0, v1, v2, v3]
  · simp [v0, v1, v2, v3, v4]
  · simp [v0, v1, v2, v3, v4, v5]
  · have h := A207598Aux.a_rec n
    simp
    linarith

/-! Own part (@pankajarm): the arrays of the entry are counted by the former edition's program.
A row `r : Fin 7 → Fin 2` is the mask `enc r`; the masks of `rows 7 0 2` are exactly the rows
without the horizontal triples, a mask is in `below rs (enc r)` exactly when its row is a subset
of `r`, and the vertical rule says that from the third row on each row is a subset of the row
above. -/

namespace OMA.P207598

open OMA.S_oeis_a207598_c2 A207598Aux Finset

abbrev V := Fin 7 → Fin 2

def enc (r : V) : ℕ :=
  64 * (r 0 : ℕ) + 32 * (r 1 : ℕ) + 16 * (r 2 : ℕ) + 8 * (r 3 : ℕ) + 4 * (r 4 : ℕ) +
    2 * (r 5 : ℕ) + (r 6 : ℕ)

/-- A row without the horizontal triples 0 0 0 and 0 1 0. -/
def HOk (r : V) : Prop :=
  ∀ (j j' j'' : Fin 7), (j' : Nat) = j + 1 → (j'' : Nat) = j' + 1 →
    (r j, r j', r j'') ≠ (0, 0, 0) ∧ (r j, r j', r j'') ≠ (0, 1, 0)

/-- The ones of `s` are ones of `r`. -/
def Sub (s r : V) : Prop := ∀ j, s j = 1 → r j = 1

theorem enc_inj : Function.Injective enc := by
  intro r s h
  revert r s
  decide +kernel

theorem enc_image : (univ : Finset V).image enc = range 128 := by decide +kernel

theorem RS_lt : ∀ u ∈ RS, u < 128 := by decide +kernel

theorem RS_nodup : RS.Nodup := by decide +kernel

theorem mem_RS' : ∀ r : V, enc r ∈ RS ↔
    ∀ (j j' j'' : Fin 7), (j' : Nat) = j + 1 → (j'' : Nat) = j' + 1 →
      (r j, r j', r j'') ≠ (0, 0, 0) ∧ (r j, r j', r j'') ≠ (0, 1, 0) := by
  decide +kernel

theorem mem_RS (r : V) : enc r ∈ RS ↔ HOk r := mem_RS' r

theorem sub_iff' : ∀ r s : V, ((enc s &&& enc r) == enc s) = true ↔ ∀ j, s j = 1 → r j = 1 := by
  decide +kernel

theorem sub_iff (r s : V) : ((enc s &&& enc r) == enc s) = true ↔ Sub s r := sub_iff' r s

theorem ones_enc : enc (fun _ => 1) = 2 ^ 7 - 1 := rfl

open scoped Classical

theorem exists_enc {u : ℕ} (hu : u ∈ RS) : ∃ r : V, enc r = u := by
  have : u ∈ (univ : Finset V).image enc := by rw [enc_image]; exact mem_range.mpr (RS_lt u hu)
  obtain ⟨r, -, rfl⟩ := mem_image.mp this
  exact ⟨r, rfl⟩

theorem below_image (r : V) :
    (below RS (enc r)).toFinset = (univ.filter fun s => HOk s ∧ Sub s r).image enc := by
  ext u
  simp only [below, List.mem_toFinset, List.mem_filter, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hu, h⟩
    obtain ⟨s, rfl⟩ := exists_enc hu
    exact ⟨s, ⟨(mem_RS s).mp hu, (sub_iff r s).mp h⟩, rfl⟩
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    exact ⟨(mem_RS s).mpr h1, (sub_iff r s).mpr h2⟩

theorem RS_image : RS.toFinset = (univ.filter HOk).image enc := by
  ext u
  simp only [List.mem_toFinset, mem_image, mem_filter, mem_univ, true_and]
  constructor
  · intro hu
    obtain ⟨s, rfl⟩ := exists_enc hu
    exact ⟨s, (mem_RS s).mp hu, rfl⟩
  · rintro ⟨s, h, rfl⟩
    exact (mem_RS s).mpr h

/-- A continuation of h rows below the row `r`. -/
def Chain {h : ℕ} (r : V) (B : Fin h → V) : Prop :=
  (∀ i, HOk (B i)) ∧ (∀ h0 : 0 < h, Sub (B ⟨0, h0⟩) r) ∧
    ∀ i i' : Fin h, (i' : ℕ) = i + 1 → Sub (B i') (B i)

theorem chain_cons {h : ℕ} (r s : V) (B : Fin h → V) :
    Chain r (Fin.cons s B : Fin (h + 1) → V) ↔ HOk s ∧ Sub s r ∧ Chain s B := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1 0, h2 (Nat.succ_pos h), fun i => by simpa using h1 i.succ, fun h0 => ?_,
      fun i i' hi => by simpa using h3 i.succ i'.succ (by simp [hi])⟩
    have := h3 0 ⟨1, by omega⟩ rfl
    have e : (⟨1, by omega⟩ : Fin (h + 1)) = (⟨0, h0⟩ : Fin h).succ := rfl
    rw [e, Fin.cons_succ, Fin.cons_zero] at this
    exact this
  · rintro ⟨hs, hsr, h1, h2, h3⟩
    refine ⟨fun i => ?_, fun _ => by simpa using hsr, fun i i' hi => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using hs
      | succ k => simpa using h1 k
    · induction i using Fin.cases with
      | zero =>
        induction i' using Fin.cases with
        | zero => simp at hi
        | succ k =>
          have hk : (k : ℕ) = 0 := by simpa using hi
          have hpos : 0 < h := by have := k.isLt; omega
          have e : (Fin.cons s B : Fin (h + 1) → V) k.succ = B ⟨0, hpos⟩ := by
            rw [Fin.cons_succ]; exact congrArg B (Fin.ext hk)
          rw [Fin.cons_zero, e]
          exact h2 hpos
      | succ k =>
        induction i' using Fin.cases with
        | zero => simp at hi
        | succ k' => simpa using h3 k k' (by simpa using hi)

/-- The number of continuations of h rows below `r`. -/
noncomputable def M (h : ℕ) (r : V) : ℕ := (univ.filter fun B : Fin h → V => Chain r B).card

theorem M_zero (r : V) : M 0 r = 1 := by
  unfold M
  rw [Finset.card_eq_one]
  refine ⟨Fin.elim0, ?_⟩
  ext B
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro _; funext i; exact i.elim0
  · rintro rfl
    exact ⟨fun i => i.elim0, fun h => absurd h (lt_irrefl 0), fun i => i.elim0⟩

theorem M_succ (h : ℕ) (r : V) :
    M (h + 1) r = ∑ s ∈ univ.filter (fun s => HOk s ∧ Sub s r), M h s := by
  have h1 : (univ.filter fun B : Fin (h + 1) → V => Chain r B) =
      (univ.filter fun p : V × (Fin h → V) => (HOk p.1 ∧ Sub p.1 r) ∧ Chain p.1 p.2).map
        ⟨fun p => Fin.cons p.1 p.2, fun p q hpq => by
          have h0 := congrFun hpq 0
          have h1 := congrArg Fin.tail hpq
          simp only [Fin.cons_zero, Fin.tail_cons] at h0 h1
          exact Prod.ext h0 h1⟩ := by
    ext B
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hB
      refine ⟨(B 0, Fin.tail B), ?_, Fin.cons_self_tail B⟩
      rw [← Fin.cons_self_tail B, chain_cons] at hB
      exact ⟨⟨hB.1, hB.2.1⟩, hB.2.2⟩
    · rintro ⟨⟨s, A⟩, ⟨⟨hs, hsr⟩, hA⟩, rfl⟩
      exact (chain_cons r s A).mpr ⟨hs, hsr, hA⟩
  unfold M
  rw [h1, card_map, Finset.card_eq_sum_card_fiberwise (t := univ.filter (fun s => HOk s ∧ Sub s r))
    (f := fun p : V × (Fin h → V) => p.1) (by
      intro p hp
      simp only [coe_filter, mem_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hp ⊢
      exact hp.1)]
  refine sum_congr rfl fun s hs => ?_
  simp only [mem_filter, mem_univ, true_and] at hs
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    obtain ⟨⟨-, h⟩, rfl⟩ := hp
    exact h
  · intro p hp q hq hpq
    simp only [mem_filter, mem_univ, true_and] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  · intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA ⊢
    exact ⟨(s, A), ⟨⟨hs, hA⟩, rfl⟩, rfl⟩

theorem cnt_eq (h : ℕ) : ∀ r : V, cnt RS h (enc r) = M h r := by
  induction h with
  | zero => intro r; rw [M_zero]; rfl
  | succ h ih =>
    intro r
    rw [cnt_succ, M_succ, ← List.sum_toFinset _ (show (below RS (enc r)).Nodup from
      List.Nodup.filter _ RS_nodup), below_image, sum_image (fun x _ y _ hxy => enc_inj hxy)]
    exact sum_congr rfl fun s _ => ih s

/-- The rules of the entry on an array of h + 1 rows: a first row, then a continuation below
the all-ones row. -/
theorem valid_iff {h : ℕ} (A : Fin (h + 1) → V) :
    (HorizontalOk A ∧ VerticalOk A) ↔ HOk (A 0) ∧ Chain (fun _ => 1) (Fin.tail A) := by
  have hv : ∀ x y z : Fin 2, ((x, y, z) ≠ (0, 0, 1) ∧ (x, y, z) ≠ (1, 0, 1)) ↔ (z = 1 → y = 1) := by
    decide
  constructor
  · rintro ⟨hH, hV⟩
    refine ⟨fun j j' j'' h1 h2 => hH 0 j j' j'' h1 h2, fun i j j' j'' h1 h2 => hH i.succ j j' j'' h1 h2,
      fun _ j _ => rfl, fun i i' hi j => ?_⟩
    have := hV i.castSucc i.succ i'.succ j (by simp) (by simp [hi])
    rw [hv] at this
    simpa [Fin.tail] using this
  · rintro ⟨h0, h1, -, h3⟩
    refine ⟨fun i => ?_, fun i i' i'' j hi hi' => ?_⟩
    · induction i using Fin.cases with
      | zero => exact h0
      | succ k => exact h1 k
    · rw [hv]
      have hi1 : 0 < (i' : ℕ) := by omega
      have hi2 : 0 < (i'' : ℕ) := by omega
      have := h3 (i'.pred (Fin.pos_iff_ne_zero.mp hi1)) (i''.pred (Fin.pos_iff_ne_zero.mp hi2))
        (by simp; omega) j
      simpa [Fin.tail] using this

theorem count_eq (n : ℕ) (hn : 1 ≤ n) : (count n : ℤ) = a n := by
  obtain ⟨h, rfl⟩ : ∃ h, n = h + 1 := ⟨n - 1, by omega⟩
  have h1 : count (h + 1) = (univ.filter fun A : Fin (h + 1) → V =>
      HorizontalOk A ∧ VerticalOk A).card := by
    unfold count
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]
  have h2 : (univ.filter fun A : Fin (h + 1) → V => HorizontalOk A ∧ VerticalOk A) =
      ((univ.filter HOk) ×ˢ (univ.filter fun B : Fin h → V => Chain (fun _ => 1) B)).map
        ⟨fun p => Fin.cons p.1 p.2, fun p q hpq => by
          have h0 := congrFun hpq 0
          have h1 := congrArg Fin.tail hpq
          simp only [Fin.cons_zero, Fin.tail_cons] at h0 h1
          exact Prod.ext h0 h1⟩ := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_map, mem_product, Function.Embedding.coeFn_mk]
    rw [valid_iff]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨(A 0, Fin.tail A), ⟨ha, hb⟩, Fin.cons_self_tail A⟩
    · rintro ⟨⟨r, B⟩, ⟨hr, hB⟩, rfl⟩
      change HOk ((Fin.cons r B : Fin (h + 1) → V) 0) ∧
        Chain (fun _ => 1) (Fin.tail (Fin.cons r B : Fin (h + 1) → V))
      rw [Fin.cons_zero, Fin.tail_cons]
      exact ⟨hr, hB⟩
  have h3 : (univ.filter HOk).card = RS.length := by
    rw [← List.toFinset_card_of_nodup RS_nodup, RS_image,
      card_image_of_injective _ enc_inj]
  rw [h1, h2, card_map, card_product, h3, a_succ, ← ones_enc, cnt_eq]
  rfl

end OMA.P207598

theorem OMA.solution : type_of% @OMA.S_oeis_a207598_c2.main :=
  ⟨OMA.P207598.count_eq, A207598Aux.parent_thm⟩
