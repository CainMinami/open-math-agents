import OMAStatements.S_mo_107830_c2
import Mathlib

/-!
Route. MathOverflow 107830 (Martin): Problem CDU is decided by a polynomial-time Turing machine.

Credits. The sections CDU2Certificate (the first one), the structured-program layer over Mathlib's
TM2 model (Store, Prog, Run, Bounded, realize, foldLoop), the stack operations (probe, pop, set,
fan, transfer, clear, copy), the row loops (skipRow, eachRow, eachRow_accumulate, the universal
row loop), the preparation of the input and clearAll are copied from the proof of the earlier
edition mo-107830 by @pankajarm, adapted to 20 registers, a raw input stack and a new control
record; the comparator follows its comparator. The atom algorithm, the machine that runs it and
the correctness argument are new here (Lean text by lane2-R2C for @pankajarm).

The algorithm, on the rows r of an incidence matrix of width w (CDU2Atoms).
* Split rows k X: for all rows s and t some row c agrees with s on X and with t off X, on the
  first k columns. Such sets are closed under complement, intersection and union.
* atomsB rows k lists the atoms of the first k columns. Step k: extend every atom by a zero in
  column k; the extended atoms that still split stay, and the others are merged with column k.
  The invariant Inv (disjoint, covering, nonempty, splitting, and every splitting set is a union
  of atoms) passes from k to k + 1 (inv_step).
* char: a cut of the columns whose sides both meet every row and that splits the rows exists
  exactly when at least two atoms of all w columns meet every row.
* cut_iff translates cuts of bit masks into the Cut of the earlier edition's certificate
  section, whose cdu_of_cut and cut_of_cdu link Cut to CDU; decide_spec follows.

The machine (CDU2Machine). Registers hold lists of tagged symbols; a row list is stored as its
bits, each row ending in a delimiter. After checking the last delimiter, a nonempty list of rows
and equal widths, the machine runs one stage per column of the first row. A stage copies the
atom list, tests each atom by three nested row loops with a four-register comparator, pushes
the splitting ones to a new list and ORs the others into an accumulator that starts as the unit
row of the new column. A last loop counts, up to two, the atoms that meet every row. Every
register stays within N = (n + 3)^2 symbols for an input of length n (Work.Fits), and each
program piece has an explicit step bound in N; verifierPolynomial collects them.
-/

namespace CDU2Certificate

open OMA.S_mo_107830_c2

def rowSet (row : List Bool) : Finset Nat :=
  ((List.range row.length).filter fun i => row[i]?.getD false).toFinset

theorem mem_rowSet {row : List Bool} {i : Nat} :
    i ∈ rowSet row ↔ i < row.length ∧ row[i]?.getD false = true := by
  simp [rowSet]

def side (mask : List Bool) (b : Bool) (s : Finset Nat) : Finset Nat :=
  s.filter fun i => mask[i]?.getD false = b

theorem side_union (mask : List Bool) (s : Finset Nat) :
    side mask true s ∪ side mask false s = s := by
  ext i
  cases h : mask[i]?.getD false <;> simp [side, h]

def Cut (C : Finset (Finset Nat)) (mask : List Bool) : Prop :=
  (∀ s ∈ C, (side mask true s).Nonempty ∧ (side mask false s).Nonempty) ∧
  ∀ s ∈ C, ∀ t ∈ C, side mask true s ∪ side mask false t ∈ C

theorem cdu_of_cut {C : Finset (Finset Nat)} (hn : C.Nonempty)
    {mask : List Bool} (h : Cut C mask) : CDU C := by
  let A := C.image (side mask true)
  let B := C.image (side mask false)
  refine ⟨A, B, hn.image _, hn.image _, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact (h.1 s hs).1
  · intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact (h.1 s hs).2
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    have hl := (Finset.mem_filter.mp hia).2
    have hr := (Finset.mem_filter.mp hib).2
    rw [hl] at hr
    contradiction
  · ext u
    constructor
    · intro hu
      apply Finset.mem_image.mpr
      refine ⟨(side mask true u, side mask false u), ?_, side_union mask u⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
    · intro hu
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      exact h.2 s hs t ht

theorem cut_of_cdu {C : Finset (Finset Nat)} {n : Nat}
    (h : CDU C) (hbound : ∀ s ∈ C, ∀ i ∈ s, i < n) :
    ∃ mask : List Bool, mask.length = n ∧ Cut C mask := by
  rcases h with ⟨A, B, hA, hB, hAn, hBn, hDj, rfl⟩
  let mask := List.ofFn fun i : Fin n => decide (i.val ∈ A.biUnion id)
  have mask_len : mask.length = n := by simp [mask]
  have mask_at {i : Nat} (hi : i < n) :
      mask[i]?.getD false = decide (i ∈ A.biUnion id) := by
    rw [getElem?_pos _ _ (mask_len ▸ hi)]
    simp [mask]
  have mem_product {a b : Finset Nat} (ha : a ∈ A) (hb : b ∈ B) :
      a ∪ b ∈ cartesianUnion A B :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have recover {a b : Finset Nat} (ha : a ∈ A) (hb : b ∈ B) :
      side mask true (a ∪ b) = a ∧ side mask false (a ∪ b) = b := by
    have ain {i : Nat} (hi : i ∈ a) : i ∈ A.biUnion id := Finset.mem_biUnion.mpr ⟨a, ha, hi⟩
    have bout {i : Nat} (hi : i ∈ b) : i ∉ A.biUnion id := fun bad =>
      Finset.disjoint_left.mp hDj bad (Finset.mem_biUnion.mpr ⟨b, hb, hi⟩)
    have small {i : Nat} (hi : i ∈ a ∪ b) := hbound _ (mem_product ha hb) i hi
    constructor
    · ext i
      simp only [side, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hi
        · simp [mask_at (small (Finset.mem_union_right _ hi)), bout hi] at hm
      · intro hi
        have hu : i ∈ a ∪ b := Finset.mem_union_left _ hi
        exact ⟨hu, by simp [mask_at (small hu), ain hi]⟩
    · ext i
      simp only [side, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_union.mp hi with hi | hi
        · simp [mask_at (small (Finset.mem_union_left _ hi)), ain hi] at hm
        · exact hi
      · intro hi
        have hu : i ∈ a ∪ b := Finset.mem_union_right _ hi
        exact ⟨hu, by simp [mask_at (small hu), bout hi]⟩
  refine ⟨mask, mask_len, ?_, ?_⟩
  · intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hl, hr⟩ := recover ha hb
    change (side mask true (a ∪ b)).Nonempty ∧ (side mask false (a ∪ b)).Nonempty
    rw [hl, hr]
    exact ⟨hAn a ha, hBn b hb⟩
  · intro s hs t ht
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    rw [(recover ha hb).1, (recover hc hd).2]
    exact mem_product ha hd

def encodeRows (rows : List (List Bool)) : List (Option Bool) :=
  rows.flatMap fun row => row.map some ++ [none]

theorem encodeRows_cons (row : List Bool) (rows : List (List Bool)) :
    encodeRows (row :: rows) = row.map some ++ none :: encodeRows rows := by
  simp [encodeRows, List.append_assoc]

theorem split_encodeRows (rows : List (List Bool)) :
    (encodeRows rows).splitOn none = (rows.map (List.map some)) ++ [[]] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      rw [encodeRows_cons, List.splitOn_append_cons_self_of_not_mem (by simp), ih]
      rfl

theorem rows_encodeRows (rows : List (List Bool)) : incidenceRows (encodeRows rows) = rows := by
  simp [incidenceRows, split_encodeRows, List.filterMap_map, Function.comp_def]

theorem encode_incidenceRows {word : List (Option Bool)}
    (hlast : word.getLast? = some none) : word = encodeRows (incidenceRows word) := by
  suffices ∃ rows, word = encodeRows rows by
    obtain ⟨rows, rfl⟩ := this
    rw [rows_encodeRows]
  induction word with
  | nil => simp at hlast
  | cons b w ih =>
      cases w with
      | nil =>
          have : b = none := by simpa using hlast
          subst b
          exact ⟨[[]], rfl⟩
      | cons d w =>
          have h : (d :: w).getLast? = some none := by simpa using hlast
          obtain ⟨rows, he⟩ := ih h
          cases rows with
          | nil => contradiction
          | cons row rows =>
              cases b with
              | none =>
                  refine ⟨[] :: row :: rows, ?_⟩
                  simpa [encodeRows_cons] using congrArg (none :: ·) he
              | some b =>
                  refine ⟨(b :: row) :: rows, ?_⟩
                  simpa [encodeRows_cons] using congrArg (some b :: ·) he

theorem row_length_bound {rows : List (List Bool)} {row : List Bool} (h : row ∈ rows) :
    row.length ≤ (encodeRows rows).length := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
      simp only [List.mem_cons] at h
      rw [encodeRows_cons]
      simp only [List.length_append, List.length_map, List.length_cons]
      rcases h with rfl | h
      · omega
      · have := ih h
        omega

def matchRow (mask a b c : List Bool) : Bool :=
  decide (a.length = mask.length ∧ b.length = mask.length ∧ c.length = mask.length ∧
    (side mask true (rowSet a)).Nonempty ∧ (side mask false (rowSet a)).Nonempty ∧
    rowSet c = side mask true (rowSet a) ∪ side mask false (rowSet b))

def verify (input : List (Option Bool) × List Bool) : Bool := Id.run do
  let rows := incidenceRows input.1
  return (input.1.getLast? == some none) && !rows.isEmpty &&
    rows.all (fun a => rows.all (fun b => rows.any (matchRow input.2 a b)))

theorem verify_spec (word : List (Option Bool)) :
    cduLanguage word ↔
      ∃ cert : List Bool, cert.length ≤ word.length ∧ verify (word, cert) = true := by
  let rows := incidenceRows word
  let C := rows.toFinset.image rowSet
  have memC {s : Finset Nat} : s ∈ C ↔ ∃ a ∈ rows, rowSet a = s := by
    simp [C]
  have valid (mask : List Bool) :
      verify (word, mask) = true ↔ word.getLast? = some none ∧ rows ≠ [] ∧
        ∀ a ∈ rows, ∀ b ∈ rows, ∃ c ∈ rows,
          a.length = mask.length ∧ b.length = mask.length ∧ c.length = mask.length ∧
          (side mask true (rowSet a)).Nonempty ∧ (side mask false (rowSet a)).Nonempty ∧
          rowSet c = side mask true (rowSet a) ∪ side mask false (rowSet b) := by
    change (_ && !_ && rows.all _) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.any_eq_true, matchRow, decide_eq_true_eq]
    tauto
  change (word.getLast? = some none ∧ (∀ a ∈ rows, a.length = (rows.headD []).length) ∧
    C.Nonempty ∧ CDU C) ↔ _
  constructor
  · rintro ⟨hlast, hw, hn, h⟩
    obtain ⟨a, ha⟩ := hn
    obtain ⟨r, hr, _⟩ := memC.mp ha
    have hrows := List.ne_nil_of_mem hr
    obtain ⟨mask, hm, hc⟩ := cut_of_cdu h (n := (rows.headD []).length) (by
      intro s hs i hi
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      rw [← hw a ha]
      exact (mem_rowSet.mp hi).1)
    refine ⟨mask, ?_, (valid mask).mpr ⟨hlast, hrows, ?_⟩⟩
    · rw [hm, ← hw r hr]
      have hlen := row_length_bound hr
      rwa [← show word = encodeRows rows from encode_incidenceRows hlast] at hlen
    · intro x hx y hy
      have hX := memC.mpr ⟨x, hx, rfl⟩
      have hY := memC.mpr ⟨y, hy, rfl⟩
      obtain ⟨z, hz, he⟩ := memC.mp (hc.2 _ hX _ hY)
      exact ⟨z, hz, (hw x hx).trans hm.symm, (hw y hy).trans hm.symm,
        (hw z hz).trans hm.symm, (hc.1 _ hX).1, (hc.1 _ hX).2, he⟩
  · rintro ⟨mask, _, hv⟩
    obtain ⟨hlast, hn, hv⟩ := (valid mask).mp hv
    have hwidth : ∀ r ∈ rows, r.length = mask.length := by
      intro r hr
      obtain ⟨_, _, h, _⟩ := hv r hr r hr
      exact h
    have hhead : rows.headD [] ∈ rows := by
      obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil hn
      simp [he]
    have hC : C.Nonempty := ⟨_, memC.mpr ⟨_, hhead, rfl⟩⟩
    refine ⟨hlast, fun r hr => (hwidth r hr).trans (hwidth _ hhead).symm, hC,
      cdu_of_cut hC (mask := mask) ⟨?_, ?_⟩⟩
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      obtain ⟨_, _, _, _, _, hl, hr, _⟩ := hv a ha a ha
      exact ⟨hl, hr⟩
    · intro s hs t ht
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      obtain ⟨b, hb, rfl⟩ := memC.mp ht
      obtain ⟨c, hc, _, _, _, _, _, he⟩ := hv a ha b hb
      exact memC.mpr ⟨c, hc, he⟩

end CDU2Certificate

namespace CDU2Certificate

theorem mem_rowSet_bit {row : List Bool} {i : Nat} :
    i ∈ rowSet row ↔ row[i]?.getD false = true := by
  rw [mem_rowSet]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    by_contra! hi
    have hnone : row[i]? = none := getElem?_neg row i (Nat.not_lt.mpr hi)
    simp [hnone] at h

theorem side_nonempty_cons (b a m : Bool) (as mask : List Bool) :
    (side (m :: mask) b (rowSet (a :: as))).Nonempty ↔
      (a = true ∧ m = b) ∨ (side mask b (rowSet as)).Nonempty := by
  simp only [Finset.Nonempty, side, Finset.mem_filter, mem_rowSet_bit]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨i, hi⟩
  · rintro (h | ⟨i, h⟩)
    · exact ⟨0, h⟩
    · exact ⟨i + 1, h⟩

theorem mix_cons (a b c m : Bool) (as bs cs mask : List Bool) :
    (rowSet (c :: cs) =
      side (m :: mask) true (rowSet (a :: as)) ∪ side (m :: mask) false (rowSet (b :: bs))) ↔
      c = (if m then a else b) ∧ rowSet cs = side mask true (rowSet as) ∪ side mask false (rowSet bs) := by
  simp only [Finset.ext_iff, Finset.mem_union, side, Finset.mem_filter, mem_rowSet_bit]
  have hzero :
      ((c :: cs)[0]?.getD false = true ↔
        ((a :: as)[0]?.getD false = true ∧ (m :: mask)[0]?.getD false = true) ∨
        ((b :: bs)[0]?.getD false = true ∧ (m :: mask)[0]?.getD false = false)) ↔
          c = (if m then a else b) := by
    cases m <;> cases c <;> cases a <;> cases b <;> simp
  constructor
  · intro h
    exact ⟨hzero.mp (h 0), fun i => h (i + 1)⟩
  · rintro ⟨h, ht⟩ i
    cases i with
    | zero => exact hzero.mpr h
    | succ i => exact ht i

def compareBits : List Bool → List Bool → List Bool → List Bool → Bool → Bool → Bool → Bool
  | [], [], [], [], ok, l, r => ok && l && r
  | a :: as, b :: bs, c :: cs, m :: ms, ok, l, r =>
      compareBits as bs cs ms (ok && (c == (if m then a else b)))
        (l || (a && m)) (r || (a && !m))
  | _, _, _, _, _, _, _ => false

theorem compareBits_spec (a b c mask : List Bool) (ok l r : Bool) :
    compareBits a b c mask ok l r = true ↔
      ok = true ∧ a.length = mask.length ∧ b.length = mask.length ∧ c.length = mask.length ∧
      (l = true ∨ (side mask true (rowSet a)).Nonempty) ∧
      (r = true ∨ (side mask false (rowSet a)).Nonempty) ∧
      rowSet c = side mask true (rowSet a) ∪ side mask false (rowSet b) := by
  induction mask generalizing a b c ok l r with
  | nil =>
      cases a <;> cases b <;> cases c <;>
        simp [compareBits, side, rowSet, and_assoc]
  | cons m ms ih =>
      cases a <;> cases b <;> cases c <;>
        simp [compareBits]
      rw [ih, side_nonempty_cons, side_nonempty_cons, mix_cons]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      tauto

theorem compareBits_matchRow (a b c mask : List Bool) :
    compareBits a b c mask true false false = matchRow mask a b c := by
  apply Bool.eq_iff_iff.mpr
  rw [compareBits_spec]
  simp [matchRow]

end CDU2Certificate


namespace CDU2Atoms

def bit (r : List Bool) (i : Nat) : Bool := r[i]?.getD false

/-- `X` splits the projection of `rows` to the first `k` columns. -/
def Split (rows : List (List Bool)) (k : Nat) (X : Nat → Bool) : Prop :=
  ∀ s ∈ rows, ∀ t ∈ rows, ∃ c ∈ rows, ∀ i < k, bit c i = cond (X i) (bit s i) (bit t i)

variable {rows : List (List Bool)}

theorem Split.congr {k : Nat} {X Y : Nat → Bool} (h : Split rows k X)
    (he : ∀ i < k, X i = Y i) : Split rows k Y := by
  intro s hs t ht
  obtain ⟨c, hc, h⟩ := h s hs t ht
  exact ⟨c, hc, fun i hi => by rw [h i hi, he i hi]⟩

theorem Split.compl {k : Nat} {X : Nat → Bool} (h : Split rows k X) :
    Split rows k (fun i => !X i) := by
  intro s hs t ht
  obtain ⟨c, hc, h⟩ := h t ht s hs
  exact ⟨c, hc, fun i hi => by rw [h i hi]; cases hx : X i <;> simp [hx]⟩

theorem Split.inter {k : Nat} {X Y : Nat → Bool} (hX : Split rows k X) (hY : Split rows k Y) :
    Split rows k (fun i => X i && Y i) := by
  intro s hs t ht
  obtain ⟨u, hu, h1⟩ := hX s hs t ht
  obtain ⟨c, hc, h2⟩ := hY u hu t ht
  refine ⟨c, hc, fun i hi => ?_⟩
  rw [h2 i hi, h1 i hi]
  cases hx : X i <;> cases hy : Y i <;> simp [hx, hy]

theorem Split.union {k : Nat} {X Y : Nat → Bool} (hX : Split rows k X) (hY : Split rows k Y) :
    Split rows k (fun i => X i || Y i) :=
  (hX.compl.inter hY.compl).compl.congr fun i _ => by cases hx : X i <;> cases hy : Y i <;> simp [hx, hy]

theorem split_false (k : Nat) : Split rows k (fun _ => false) :=
  fun s _ t ht => ⟨t, ht, fun i _ => rfl⟩

theorem Split.mono {k k' : Nat} {X : Nat → Bool} (h : Split rows k' X) (hk : k ≤ k') :
    Split rows k X := by
  intro s hs t ht
  obtain ⟨c, hc, h⟩ := h s hs t ht
  exact ⟨c, hc, fun i hi => h i (by omega)⟩

/-- Lifting: an old splitting set inside a new splitting set that avoids column `k`. -/
theorem Split.lift {k : Nat} {Z P : Nat → Bool} (hZ : Split rows (k + 1) Z) (hZk : Z k = false)
    (hP : Split rows k P) (hPZ : ∀ i < k, P i = true → Z i = true) (hPk : P k = false) :
    Split rows (k + 1) P := by
  intro s hs t ht
  obtain ⟨u, hu, h1⟩ := hP s hs t ht
  obtain ⟨c, hc, h2⟩ := hZ u hu t ht
  refine ⟨c, hc, fun i hi => ?_⟩
  rw [h2 i hi]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
  · rw [h1 i hi]
    cases hz : Z i
    · have : P i = false := by
        cases hp : P i
        · rfl
        · exact absurd (hPZ i hi hp) (by simp [hz])
      simp [this]
    · rfl
  · simp [hZk, hPk]

/-- Several splitting sets: a row agreeing with given rows on each of them. -/
theorem Split.glue {k : Nat} (Ms : List (Nat → Bool)) (hM : ∀ M ∈ Ms, Split rows k M)
    (f : (Nat → Bool) → List Bool) (hf : ∀ M ∈ Ms, f M ∈ rows) (t : List Bool) (ht : t ∈ rows) :
    ∃ c ∈ rows, ∀ i < k, ∀ M ∈ Ms, M i = true →
      (∀ M' ∈ Ms, M' i = true → M' = M) → bit c i = bit (f M) i := by
  induction Ms with
  | nil => exact ⟨t, ht, fun i _ M hM => absurd hM (by simp)⟩
  | cons M Ms ih =>
      obtain ⟨u, hu, hu'⟩ := ih (fun M' h => hM M' (List.mem_cons_of_mem _ h))
        (fun M' h => hf M' (List.mem_cons_of_mem _ h))
      obtain ⟨c, hc, h⟩ := hM M (by simp) (f M) (hf M (by simp)) u hu
      refine ⟨c, hc, fun i hi N hN hNi huniq => ?_⟩
      rw [h i hi]
      rcases List.mem_cons.mp hN with rfl | hN
      · simp [hNi]
      · by_cases hMi : M i = true
        · have := huniq M (by simp) hMi
          subst this
          simp [hMi]
        · simp only [Bool.not_eq_true] at hMi
          rw [hMi]
          exact hu' i hi N hN hNi fun M' hM' => huniq M' (List.mem_cons_of_mem _ hM')


/-- Gluing along a list of masks (as bit sets). -/
theorem Split.glueL {k : Nat} (Ms : List (List Bool)) (hM : ∀ M ∈ Ms, Split rows k (bit M))
    (f : List Bool → List Bool) (hf : ∀ M ∈ Ms, f M ∈ rows) (t : List Bool) (ht : t ∈ rows) :
    ∃ c ∈ rows, ∀ i < k, ∀ M ∈ Ms, bit M i = true →
      (∀ M' ∈ Ms, bit M' i = true → M' = M) → bit c i = bit (f M) i := by
  induction Ms with
  | nil => exact ⟨t, ht, fun i _ M hM => absurd hM (by simp)⟩
  | cons M Ms ih =>
      obtain ⟨u, hu, hu'⟩ := ih (fun M' h => hM M' (List.mem_cons_of_mem _ h))
        (fun M' h => hf M' (List.mem_cons_of_mem _ h))
      obtain ⟨c, hc, h⟩ := hM M (by simp) (f M) (hf M (by simp)) u hu
      refine ⟨c, hc, fun i hi N hN hNi huniq => ?_⟩
      rw [h i hi]
      rcases List.mem_cons.mp hN with rfl | hN
      · simp [hNi]
      · by_cases hMi : bit M i = true
        · have := huniq M (by simp) hMi
          subst this
          simp [hMi]
        · simp only [Bool.not_eq_true] at hMi
          rw [hMi]
          exact hu' i hi N hN hNi fun M' hM' => huniq M' (List.mem_cons_of_mem _ hM')

theorem Split.any {k : Nat} (Ms : List (List Bool)) (hM : ∀ M ∈ Ms, Split rows k (bit M)) :
    Split rows k (fun i => Ms.any fun M => bit M i) := by
  induction Ms with
  | nil => simpa using split_false (rows := rows) k
  | cons M Ms ih =>
      refine ((hM M (by simp)).union (ih fun M' h => hM M' (List.mem_cons_of_mem _ h))).congr ?_
      intro i _
      simp

/-! The algorithm on lists. -/

/-- Comparison of a mask with three rows, column by column, as the machine does it.
With `ex` set, the first row must also end with the mask. -/
def cmpE (ex : Bool) : List Bool → List Bool → List Bool → List Bool → Bool
  | m :: ms, s :: ss, t :: ts, c :: cs => (c == cond m s t) && cmpE ex ms ss ts cs
  | [], s, _, _ => !ex || s.isEmpty
  | _ :: _, _, _, _ => false

def cmpB (m s t c : List Bool) : Bool := cmpE false m s t c

theorem cmpB_iff (m s t c : List Bool) (hs : m.length ≤ s.length) (ht : m.length ≤ t.length)
    (hc : m.length ≤ c.length) :
    cmpB m s t c = true ↔ ∀ i < m.length, bit c i = cond (bit m i) (bit s i) (bit t i) := by
  induction m generalizing s t c with
  | nil => simp [cmpB, cmpE]
  | cons x ms ih =>
      obtain ⟨y, ss, rfl⟩ := List.exists_cons_of_length_pos (by simp at hs; omega : 0 < s.length)
      obtain ⟨z, ts, rfl⟩ := List.exists_cons_of_length_pos (by simp at ht; omega : 0 < t.length)
      obtain ⟨u, cs, rfl⟩ := List.exists_cons_of_length_pos (by simp at hc; omega : 0 < c.length)
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hs ht hc
      simp only [cmpB, cmpE] at ih ⊢
      simp only [Bool.and_eq_true, beq_iff_eq, ih ss ts cs hs ht hc, List.length_cons]
      constructor
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa [bit] using h0
        | succ i => simpa only [bit, List.getElem?_cons_succ] using h i (by omega)
      · intro h
        refine ⟨by simpa [bit] using h 0 (by omega), fun i hi => by
          simpa only [bit, List.getElem?_cons_succ] using h (i + 1) (by omega)⟩

def splitB (rows : List (List Bool)) (m : List Bool) : Bool :=
  rows.all fun s => rows.all fun t => rows.any fun c => cmpB m s t c

theorem splitB_iff (m : List Bool) (hw : ∀ r ∈ rows, m.length ≤ r.length) :
    splitB rows m = true ↔ Split rows m.length (bit m) := by
  simp only [splitB, List.all_eq_true, List.any_eq_true, Split]
  constructor
  · intro h s hs t ht
    obtain ⟨c, hc, h⟩ := h s hs t ht
    exact ⟨c, hc, (cmpB_iff m s t c (hw s hs) (hw t ht) (hw c hc)).mp h⟩
  · intro h s hs t ht
    obtain ⟨c, hc, h⟩ := h s hs t ht
    exact ⟨c, hc, (cmpB_iff m s t c (hw s hs) (hw t ht) (hw c hc)).mpr h⟩

def orB (a b : List Bool) : List Bool := List.zipWith (· || ·) a b

theorem bit_orB (a b : List Bool) (h : a.length = b.length) (i : Nat) :
    bit (orB a b) i = (bit a i || bit b i) := by
  unfold bit orB
  rw [List.getElem?_zipWith]
  by_cases hi : i < a.length
  · rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (h ▸ hi)]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

theorem length_orB (a b : List Bool) (h : a.length = b.length) : (orB a b).length = a.length := by
  simp [orB, h]

theorem foldl_orB (k : Nat) (es : List (List Bool)) (he : ∀ e ∈ es, e.length = k)
    (acc : List Bool) (ha : acc.length = k) :
    (es.foldl orB acc).length = k ∧
      ∀ i, bit (es.foldl orB acc) i = (bit acc i || es.any fun e => bit e i) := by
  induction es generalizing acc with
  | nil => simp [ha]
  | cons e es ih =>
      have hel := he e (by simp)
      obtain ⟨h1, h2⟩ := ih (fun e' h => he e' (List.mem_cons_of_mem _ h)) (orB acc e)
        ((length_orB acc e (ha.trans hel.symm)).trans ha)
      refine ⟨h1, fun i => ?_⟩
      rw [List.foldl_cons, h2, bit_orB acc e (ha.trans hel.symm)]
      simp [Bool.or_assoc]

def stepB (rows : List (List Bool)) (k : Nat) (L : List (List Bool)) : List (List Bool) :=
  ((L.map (· ++ [false])).filter (fun m => !splitB rows m)).foldl orB
      (List.replicate k false ++ [true]) :: ((L.map (· ++ [false])).filter (splitB rows)).reverse

def atomsB (rows : List (List Bool)) : Nat → List (List Bool)
  | 0 => []
  | k + 1 => stepB rows k (atomsB rows k)

structure Inv (rows : List (List Bool)) (k : Nat) (L : List (List Bool)) : Prop where
  len : ∀ m ∈ L, m.length = k
  ne : ∀ m ∈ L, ∃ i < k, bit m i = true
  disj : ∀ i < k, ∀ a ∈ L, ∀ b ∈ L, bit a i = true → bit b i = true → a = b
  cover : ∀ i < k, ∃ m ∈ L, bit m i = true
  split : ∀ m ∈ L, Split rows k (bit m)
  atom : ∀ X, Split rows k X → ∀ m ∈ L,
    (∀ i < k, bit m i = true → X i = true) ∨ (∀ i < k, bit m i = true → X i = false)
  nodup : L.Nodup

theorem inv_zero : Inv rows 0 [] :=
  ⟨by simp, by simp, by simp, by simp, by simp, by simp, List.nodup_nil⟩

theorem bit_ext (m : List Bool) (i : Nat) :
    bit (m ++ [false]) i = if i < m.length then bit m i else false := by
  unfold bit
  split_ifs with h
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega)]
    cases h' : i - m.length with
    | zero => simp
    | succ j => simp

theorem bit_replicate (k i : Nat) :
    bit (List.replicate k false ++ [true]) i = decide (i = k) := by
  unfold bit
  by_cases h : i < k
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [List.getElem?_replicate, h, show i ≠ k by omega]
  · rw [List.getElem?_append_right (by simpa using h)]
    simp only [List.length_replicate]
    by_cases h' : i = k
    · subst h'; simp
    · rw [List.getElem?_eq_none (by simp; omega)]; simp [h']


theorem inv_step {k : Nat} {L : List (List Bool)} (hI : Inv rows k L)
    (hw : ∀ r ∈ rows, k + 1 ≤ r.length) : Inv rows (k + 1) (stepB rows k L) := by
  classical
  have lenE : ∀ m ∈ L, (m ++ [false]).length = k + 1 := fun m hm => by
    simp [hI.len m hm]
  have bitE : ∀ m ∈ L, ∀ i, bit (m ++ [false]) i = if i < k then bit m i else false :=
    fun m hm i => by rw [bit_ext, hI.len m hm]
  have SE : ∀ m ∈ L, splitB rows (m ++ [false]) = true ↔
      Split rows (k + 1) (bit (m ++ [false])) := fun m hm => by
    rw [splitB_iff _ (fun r hr => by rw [lenE m hm]; exact hw r hr), lenE m hm]
  have bitEk : ∀ m ∈ L, bit (m ++ [false]) k = false := fun m hm => by
    rw [bitE m hm]; simp
  have bitElt : ∀ m ∈ L, ∀ i < k, bit (m ++ [false]) i = bit m i := fun m hm i hi => by
    rw [bitE m hm, if_pos hi]
  set bad := (L.map (· ++ [false])).filter (fun m => !splitB rows m) with hbad
  set Mg := bad.foldl orB (List.replicate k false ++ [true]) with hMgdef
  have memBad : ∀ e, e ∈ bad ↔ ∃ m ∈ L, splitB rows (m ++ [false]) = false ∧ m ++ [false] = e := by
    intro e
    simp only [hbad, List.mem_filter, List.mem_map, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨m, hm, rfl⟩, h⟩
      exact ⟨m, hm, h, rfl⟩
    · rintro ⟨m, hm, h, rfl⟩
      exact ⟨⟨m, hm, rfl⟩, h⟩
  have hMg := foldl_orB (k + 1) bad (fun e he => by
      obtain ⟨m, hm, _, rfl⟩ := (memBad e).mp he
      exact lenE m hm) (List.replicate k false ++ [true]) (by simp)
  have bitMg : ∀ i, bit Mg i = (decide (i = k) || bad.any fun e => bit e i) := fun i => by
    rw [hMg.2, bit_replicate]
  have bitMgk : bit Mg k = true := by rw [bitMg]; simp
  have bitMg_lt : ∀ i < k, bit Mg i = true ↔
      ∃ m ∈ L, splitB rows (m ++ [false]) = false ∧ bit m i = true := by
    intro i hi
    rw [bitMg]
    simp only [show decide (i = k) = false by simp; omega, Bool.false_or, List.any_eq_true]
    constructor
    · rintro ⟨e, he, hb⟩
      obtain ⟨m, hm, hs, rfl⟩ := (memBad e).mp he
      exact ⟨m, hm, hs, by rwa [bitElt m hm i hi] at hb⟩
    · rintro ⟨m, hm, hs, hb⟩
      exact ⟨m ++ [false], (memBad _).mpr ⟨m, hm, hs, rfl⟩, by rwa [bitElt m hm i hi]⟩
  have mem_step : ∀ x, x ∈ stepB rows k L ↔
      (∃ m ∈ L, splitB rows (m ++ [false]) = true ∧ x = m ++ [false]) ∨ x = Mg := by
    intro x
    simp only [stepB, List.mem_cons, List.mem_reverse, List.mem_filter, List.mem_map]
    constructor
    · rintro (h | ⟨⟨m, hm, rfl⟩, h⟩)
      · exact Or.inr h
      · exact Or.inl ⟨m, hm, h, rfl⟩
    · rintro (⟨m, hm, h, rfl⟩ | h)
      · exact Or.inr ⟨⟨m, hm, rfl⟩, h⟩
      · exact Or.inl h
  have bad_split : ∀ m ∈ L, splitB rows (m ++ [false]) = false → ∀ Z, Split rows (k + 1) Z →
      Z k = false → ¬ (∀ i < k, bit m i = true → Z i = true) := by
    intro m hm hb Z hZ hZk hsub
    have h := Split.lift hZ hZk ((hI.split m hm).congr (fun i hi => (bitElt m hm i hi).symm))
      (fun i hi h => hsub i hi (by rwa [bitElt m hm i hi] at h)) (bitEk m hm)
    rw [← SE m hm, hb] at h
    exact absurd h (by simp)
  -- bits of kept masks live below `k`
  have kept_bit : ∀ m ∈ L, ∀ i < k + 1, bit (m ++ [false]) i = true → i < k ∧ bit m i = true := by
    intro m hm i hi h
    by_cases hik : i < k
    · exact ⟨hik, by rwa [bitElt m hm i hik] at h⟩
    · have : i = k := by omega
      subst this
      rw [bitEk m hm] at h
      exact absurd h (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (mem_step x).mp hx with ⟨m, hm, _, rfl⟩ | rfl
    · exact lenE m hm
    · exact hMg.1
  · intro x hx
    rcases (mem_step x).mp hx with ⟨m, hm, _, rfl⟩ | rfl
    · obtain ⟨i, hi, h⟩ := hI.ne m hm
      exact ⟨i, by omega, by rwa [bitElt m hm i hi]⟩
    · exact ⟨k, by omega, bitMgk⟩
  · intro i hi a ha b hb hai hbi
    rcases (mem_step a).mp ha with ⟨m, hm, hs, rfl⟩ | rfl <;>
      rcases (mem_step b).mp hb with ⟨m', hm', hs', rfl⟩ | rfl
    · obtain ⟨hik, h1⟩ := kept_bit m hm i hi hai
      obtain ⟨_, h2⟩ := kept_bit m' hm' i hi hbi
      rw [hI.disj i hik m hm m' hm' h1 h2]
    · obtain ⟨hik, h1⟩ := kept_bit m hm i hi hai
      obtain ⟨m', hm', hs', h2⟩ := (bitMg_lt i hik).mp hbi
      rw [hI.disj i hik m hm m' hm' h1 h2, hs'] at hs
      exact absurd hs (by simp)
    · obtain ⟨hik, h1⟩ := kept_bit m' hm' i hi hbi
      obtain ⟨m, hm, hs, h2⟩ := (bitMg_lt i hik).mp hai
      rw [hI.disj i hik m' hm' m hm h1 h2, hs] at hs'
      exact absurd hs' (by simp)
    · rfl
  · intro i hi
    by_cases hik : i < k
    · obtain ⟨m, hm, h⟩ := hI.cover i hik
      cases hs : splitB rows (m ++ [false])
      · exact ⟨Mg, (mem_step _).mpr (Or.inr rfl), (bitMg_lt i hik).mpr ⟨m, hm, hs, h⟩⟩
      · exact ⟨m ++ [false], (mem_step _).mpr (Or.inl ⟨m, hm, hs, rfl⟩), by rwa [bitElt m hm i hik]⟩
    · have : i = k := by omega
      subst this
      exact ⟨Mg, (mem_step _).mpr (Or.inr rfl), bitMgk⟩
  · intro x hx
    rcases (mem_step x).mp hx with ⟨m, hm, hs, rfl⟩ | rfl
    · exact (SE m hm).mp hs
    · set kept := (L.map (· ++ [false])).filter (splitB rows) with hkept
      have memKept : ∀ e, e ∈ kept ↔ ∃ m ∈ L, splitB rows (m ++ [false]) = true ∧ m ++ [false] = e := by
        intro e
        simp only [hkept, List.mem_filter, List.mem_map]
        constructor
        · rintro ⟨⟨m, hm, rfl⟩, h⟩
          exact ⟨m, hm, h, rfl⟩
        · rintro ⟨m, hm, h, rfl⟩
          exact ⟨⟨m, hm, rfl⟩, h⟩
      have hU := Split.any (rows := rows) (k := k + 1) kept (fun e he => by
        obtain ⟨m, hm, hs, rfl⟩ := (memKept e).mp he
        exact (SE m hm).mp hs)
      refine hU.compl.congr fun i hi => ?_
      by_cases hik : i < k
      · obtain ⟨m0, hm0, h0⟩ := hI.cover i hik
        cases hs0 : splitB rows (m0 ++ [false])
        · have hMi : bit Mg i = true := (bitMg_lt i hik).mpr ⟨m0, hm0, hs0, h0⟩
          rw [hMi]
          simp only [Bool.not_eq_true', List.any_eq_false]
          intro e he hbe
          obtain ⟨m, hm, hs, rfl⟩ := (memKept e).mp he
          rw [bitElt m hm i hik] at hbe
          rw [hI.disj i hik m hm m0 hm0 hbe h0, hs0] at hs
          exact absurd hs (by simp)
        · have hU1 : (kept.any fun e => bit e i) = true :=
            List.any_eq_true.mpr ⟨m0 ++ [false], (memKept _).mpr ⟨m0, hm0, hs0, rfl⟩,
              by rwa [bitElt m0 hm0 i hik]⟩
          rw [hU1]
          symm
          cases hM : bit Mg i
          · rfl
          · obtain ⟨m, hm, hs, hb⟩ := (bitMg_lt i hik).mp hM
            rw [hI.disj i hik m hm m0 hm0 hb h0, hs0] at hs
            exact absurd hs (by simp)
      · have : i = k := by omega
        subst this
        rw [bitMgk]
        simp only [Bool.not_eq_true', List.any_eq_false]
        intro e he hbe
        obtain ⟨m, hm, _, rfl⟩ := (memKept e).mp he
        rw [bitEk m hm] at hbe
        exact absurd hbe (by simp)
  · intro X hX x hx
    rcases (mem_step x).mp hx with ⟨m, hm, _, rfl⟩ | rfl
    · rcases hI.atom X (hX.mono (by omega)) m hm with h | h
      · exact Or.inl fun i hi hb => by
          obtain ⟨hik, hb⟩ := kept_bit m hm i hi hb
          exact h i hik hb
      · exact Or.inr fun i hi hb => by
          obtain ⟨hik, hb⟩ := kept_bit m hm i hi hb
          exact h i hik hb
    · cases hXk : X k
      · refine Or.inr fun i hi hb => ?_
        by_cases hik : i < k
        · obtain ⟨m, hm, hs, hbm⟩ := (bitMg_lt i hik).mp hb
          rcases hI.atom X (hX.mono (by omega)) m hm with h | h
          · exact absurd h (bad_split m hm hs X hX hXk)
          · exact h i hik hbm
        · have : i = k := by omega
          subst this
          exact hXk
      · refine Or.inl fun i hi hb => ?_
        by_cases hik : i < k
        · obtain ⟨m, hm, hs, hbm⟩ := (bitMg_lt i hik).mp hb
          rcases hI.atom X (hX.mono (by omega)) m hm with h | h
          · exact h i hik hbm
          · exact absurd (fun j hj hbj => by simpa using h j hj hbj)
              (bad_split m hm hs (fun i => !X i) hX.compl (by simp [hXk]))
        · have : i = k := by omega
          subst this
          exact hXk
  · have h1 : ((L.map (· ++ [false])).filter (splitB rows)).Nodup :=
      (hI.nodup.map fun a b h => List.append_cancel_right h).filter _
    refine List.nodup_cons.mpr ⟨fun ha => ?_, List.nodup_reverse.mpr h1⟩
    obtain ⟨hmem, _⟩ := List.mem_filter.mp (List.mem_reverse.mp ha)
    obtain ⟨m, hm, he⟩ := List.mem_map.mp hmem
    have h2 := bitEk m hm
    rw [he, bitMgk] at h2
    exact absurd h2 (by simp)

theorem inv_atoms (k : Nat) (hw : ∀ r ∈ rows, k ≤ r.length) : Inv rows k (atomsB rows k) := by
  induction k with
  | zero => exact inv_zero
  | succ k ih => exact inv_step (ih fun r hr => by have := hw r hr; omega) hw


def hitB (rows : List (List Bool)) (z m : List Bool) : Bool :=
  rows.all fun r => !cmpB m z r r

theorem cmpB_zero {w : Nat} (m r : List Bool) (hm : m.length = w) (hr : r.length = w) :
    cmpB m (List.replicate w false) r r = true ↔ ∀ i < w, bit m i = true → bit r i = false := by
  rw [cmpB_iff m _ r r (by simp [hm]) (by omega) (by omega), hm]
  have hz : ∀ i, bit (List.replicate w false) i = false := fun i => by
    unfold bit; rw [List.getElem?_replicate]; split <;> rfl
  constructor
  · intro h i hi hb
    have := h i hi
    rw [hb, hz] at this
    exact this
  · intro h i hi
    cases hb : bit m i
    · rfl
    · rw [hz]; exact h i hi hb

theorem two_of_mem {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    2 ≤ l.length := by
  match l, ha, hb with
  | [x], ha, hb =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

theorem exists_two {α : Type*} {l : List α} (hl : l.Nodup) (h : 2 ≤ l.length) :
    ∃ a ∈ l, ∃ b ∈ l, a ≠ b := by
  match l, hl, h with
  | a :: b :: _, hl, _ =>
      refine ⟨a, by simp, b, by simp, fun he => ?_⟩
      subst he
      simp at hl

theorem char {w : Nat} (hne : rows ≠ []) (hw : ∀ r ∈ rows, r.length = w) :
    (∃ m : List Bool, m.length = w ∧ Split rows w (bit m) ∧
        (∀ r ∈ rows, ∃ i < w, bit m i = true ∧ bit r i = true) ∧
        (∀ r ∈ rows, ∃ i < w, bit m i = false ∧ bit r i = true)) ↔
      2 ≤ ((atomsB rows w).filter (hitB rows (List.replicate w false))).length := by
  classical
  have hI := inv_atoms (rows := rows) w (fun r hr => (hw r hr).ge)
  set L := atomsB rows w
  have hit_iff : ∀ m ∈ L, hitB rows (List.replicate w false) m = true ↔
      ∀ r ∈ rows, ∃ i < w, bit m i = true ∧ bit r i = true := by
    intro m hm
    simp only [hitB, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    apply forall₂_congr
    intro r hr
    rw [Ne, cmpB_zero m r (hI.len m hm) (hw r hr)]
    constructor
    · intro h
      by_contra h'
      exact h fun i hi hb => by
        cases hr' : bit r i
        · rfl
        · exact absurd ⟨i, hi, hb, hr'⟩ h'
    · rintro ⟨i, hi, hb, hr'⟩ h
      rw [h i hi hb] at hr'
      exact absurd hr' (by simp)
  obtain ⟨t0, ht0⟩ := List.exists_mem_of_ne_nil rows hne
  -- every splitting set met by all rows contains a hit atom
  have key : ∀ X, Split rows w X → (∀ r ∈ rows, ∃ i < w, X i = true ∧ bit r i = true) →
      ∃ A ∈ L, hitB rows (List.replicate w false) A = true ∧ ∀ i < w, bit A i = true → X i = true := by
    intro X hX hmeet
    by_contra hno
    push_neg at hno
    let Ms := L.filter fun A => decide (∀ i < w, bit A i = true → X i = true)
    have memMs : ∀ A, A ∈ Ms ↔ A ∈ L ∧ ∀ i < w, bit A i = true → X i = true := by
      intro A; simp [Ms]
    have miss : ∀ A ∈ Ms, ∃ r ∈ rows, ∀ i < w, bit A i = true → bit r i = false := by
      intro A hA
      obtain ⟨hAL, hAX⟩ := (memMs A).mp hA
      have hh : hitB rows (List.replicate w false) A = false := by
        cases h : hitB rows (List.replicate w false) A
        · rfl
        · obtain ⟨i, hi, hb, hx⟩ := hno A hAL h
          exact absurd (hAX i hi hb) hx
      have : ¬ ∀ r ∈ rows, ∃ i < w, bit A i = true ∧ bit r i = true := by
        rw [← hit_iff A hAL, hh]; simp
      push_neg at this
      obtain ⟨r, hr, h⟩ := this
      exact ⟨r, hr, fun i hi hb => by simpa using h i hi hb⟩
    let f : List Bool → List Bool := fun A =>
      if h : ∃ r ∈ rows, ∀ i < w, bit A i = true → bit r i = false then h.choose else t0
    have hf : ∀ A ∈ Ms, f A ∈ rows ∧ ∀ i < w, bit A i = true → bit (f A) i = false := by
      intro A hA
      have h := miss A hA
      simp only [f, dif_pos h]
      exact h.choose_spec
    obtain ⟨c, hc, hglue⟩ := Split.glueL (k := w) Ms
      (fun A hA => hI.split A ((memMs A).mp hA).1) f (fun A hA => (hf A hA).1) t0 ht0
    obtain ⟨i, hi, hXi, hci⟩ := hmeet c hc
    obtain ⟨A, hA, hAi⟩ := hI.cover i hi
    have hAMs : A ∈ Ms := by
      refine (memMs A).mpr ⟨hA, ?_⟩
      rcases hI.atom X hX A hA with h | h
      · exact h
      · exact absurd (h i hi hAi) (by simp [hXi])
    have := hglue i hi A hAMs hAi (fun M' hM' hM'i =>
      hI.disj i hi M' ((memMs M').mp hM').1 A hA hM'i hAi)
    rw [(hf A hAMs).2 i hi hAi] at this
    rw [this] at hci
    exact absurd hci (by simp)
  constructor
  · rintro ⟨m, hml, hs, h1, h2⟩
    obtain ⟨A, hA, hAh, hAX⟩ := key (bit m) hs h1
    obtain ⟨B, hB, hBh, hBX⟩ := key (fun i => !bit m i) hs.compl
      (fun r hr => by obtain ⟨i, hi, h, h'⟩ := h2 r hr; exact ⟨i, hi, by simp [h], h'⟩)
    refine two_of_mem (List.mem_filter.mpr ⟨hA, hAh⟩) (List.mem_filter.mpr ⟨hB, hBh⟩) ?_
    rintro rfl
    obtain ⟨i, hi, hb⟩ := hI.ne A hA
    have := hBX i hi hb
    rw [hAX i hi hb] at this
    exact absurd this (by simp)
  · intro h
    obtain ⟨a, ha, b, hb, hab⟩ := exists_two (hI.nodup.filter _) h
    obtain ⟨haL, hah⟩ := List.mem_filter.mp ha
    obtain ⟨hbL, hbh⟩ := List.mem_filter.mp hb
    refine ⟨a, hI.len a haL, hI.split a haL, (hit_iff a haL).mp hah, fun r hr => ?_⟩
    obtain ⟨i, hi, hbi, hri⟩ := (hit_iff b hbL).mp hbh r hr
    refine ⟨i, hi, ?_, hri⟩
    cases hai : bit a i
    · rfl
    · exact absurd (hI.disj i hi a haL b hbL hai hbi) hab

end CDU2Atoms


namespace CDU2Machine

open Turing Turing.TM2 StateTransition

section Stack

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

abbrev Store (Γ : K → Type) (σ : Type) := σ × ((k : K) → List (Γ k))

def jump {Λ : Type} : Option Λ → Stmt Γ Λ σ
  | none => .halt
  | some l => .goto fun _ => l

def next {Λ : Type} (l : Option Λ) (s : Store Γ σ) : Cfg Γ Λ σ :=
  ⟨l, s.1, s.2⟩

def graft {Λ : Type} (q : Stmt Γ Unit σ) (l : Option Λ) : Stmt Γ Λ σ :=
  match q with
  | .push k f r => .push k f (graft r l)
  | .peek k f r => .peek k f (graft r l)
  | .pop k f r => .pop k f (graft r l)
  | .load f r => .load f (graft r l)
  | .branch f r t => .branch f (graft r l) (graft t l)
  | .goto _ => jump l
  | .halt => jump l

def effect (q : Stmt Γ Unit σ) (s : Store Γ σ) : Store Γ σ :=
  let c := stepAux q s.1 s.2
  (c.var, c.stk)

theorem stepAux_jump {Λ : Type} (l : Option Λ) (s : Store Γ σ) :
    stepAux (jump l) s.1 s.2 = next l s := by
  cases l <;> rfl

theorem stepAux_graft {Λ : Type} (q : Stmt Γ Unit σ) (l : Option Λ) (s : Store Γ σ) :
    stepAux (graft q l) s.1 s.2 = next l (effect q s) := by
  induction q generalizing s with
  | push k f r ih => exact ih (s.1, Function.update s.2 k (f s.1 :: s.2 k))
  | peek k f r ih => exact ih (f s.1 (s.2 k).head?, s.2)
  | pop k f r ih => exact ih (f s.1 (s.2 k).head?, Function.update s.2 k (s.2 k).tail)
  | load f r ih => exact ih (f s.1, s.2)
  | branch f r t ihr iht =>
      cases h : f s.1
      · simpa [graft, effect, h] using iht s
      · simpa [graft, effect, h] using ihr s
  | goto => exact stepAux_jump l s
  | halt => exact stepAux_jump l s

/- Structured programs with a verified translation to Mathlib's TM2 labels.
Each atom, branch test, and loop test costs one machine step. -/
inductive Prog (Γ : K → Type) (σ : Type)
  | atom : Stmt Γ Unit σ → Prog Γ σ
  | seq : Prog Γ σ → Prog Γ σ → Prog Γ σ
  | branch : (σ → Bool) → Prog Γ σ → Prog Γ σ → Prog Γ σ
  | loop : (σ → Bool) → Prog Γ σ → Prog Γ σ

namespace Prog

def Label : Prog Γ σ → Type
  | .atom _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .branch _ p q => Unit ⊕ (p.Label ⊕ q.Label)
  | .loop _ p => Unit ⊕ p.Label

noncomputable instance (p : Prog Γ σ) : Fintype p.Label := by
  induction p with
  | atom => exact inferInstanceAs (Fintype Unit)
  | seq p q hp hq => exact inferInstanceAs (Fintype (p.Label ⊕ q.Label))
  | branch _ p q hp hq => exact inferInstanceAs (Fintype (Unit ⊕ (p.Label ⊕ q.Label)))
  | loop _ p hp => exact inferInstanceAs (Fintype (Unit ⊕ p.Label))

def entry : (p : Prog Γ σ) → p.Label
  | .atom _ => ()
  | .seq p _ => .inl p.entry
  | .branch .. => .inl ()
  | .loop .. => .inl ()

def layout {Λ : Type} : (p : Prog Γ σ) → (p.Label → Λ) → Option Λ →
    p.Label → Stmt Γ Λ σ
  | .atom a, _, e, _ => graft a e
  | .seq p q, f, e, .inl l =>
      p.layout (f ∘ Sum.inl) (some (f (.inr q.entry))) l
  | .seq _ q, f, e, .inr l => q.layout (f ∘ Sum.inr) e l
  | .branch b p q, f, e, .inl _ =>
      .branch b (jump (some (f (.inr (.inl p.entry)))))
        (jump (some (f (.inr (.inr q.entry)))))
  | .branch _ p _, f, e, .inr (.inl l) => p.layout (f ∘ Sum.inr ∘ Sum.inl) e l
  | .branch _ _ q, f, e, .inr (.inr l) => q.layout (f ∘ Sum.inr ∘ Sum.inr) e l
  | .loop b p, f, e, .inl _ => .branch b (jump (some (f (.inr p.entry)))) (jump e)
  | .loop _ p, f, _, .inr l => p.layout (f ∘ Sum.inr) (some (f (.inl ()))) l

inductive Run : Prog Γ σ → Store Γ σ → Store Γ σ → Nat → Prop
  | atom (a) (s) : Run (.atom a) s (effect a s) 1
  | seq : Run p s t m → Run q t u n → Run (.seq p q) s u (m + n)
  | left : b s.1 = true → Run p s t n → Run (.branch b p q) s t (1 + n)
  | right : b s.1 = false → Run q s t n → Run (.branch b p q) s t (1 + n)
  | done : b s.1 = false → Run (.loop b p) s s 1
  | more : b s.1 = true → Run p s t m → Run (.loop b p) t u n →
      Run (.loop b p) s u (1 + m + n)

def Steps {α : Type} (step : α → Option α) (n : Nat) (a c : α) : Prop :=
  (fun x : Option α => x.bind step)^[n] (some a) = some c

theorem Steps.single {α : Type} {step : α → Option α} {a c : α}
    (h : step a = some c) : Steps step 1 a c := h

theorem Steps.append {α : Type} {step : α → Option α} {a b c : α} {m n : Nat}
    (h₁ : Steps step m a b) (h₂ : Steps step n b c) :
    Steps step (m + n) a c := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Run.realize {p : Prog Γ σ} {s t : Store Γ σ} {n : Nat} {Λ : Type}
    (h : Run p s t n) (M : Λ → Stmt Γ Λ σ)
    (f : p.Label → Λ) (e : Option Λ)
    (hM : ∀ l, M (f l) = p.layout f e l) :
    Steps (step M) n (next (some (f p.entry)) s) (next e t) := by
  induction h generalizing e with
  | atom a s =>
      apply Steps.single
      simp only [next, step, Option.some.injEq]
      rw [hM, layout, stepAux_graft]
      rfl
  | seq h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ (f ∘ Sum.inl) _ (fun l => hM (.inl l))).append
        (ih₂ (f ∘ Sum.inr) e (fun l => hM (.inr l)))
  | @left b s p t n q hb h ih =>
      refine Steps.append (Steps.single ?_) (ih (f ∘ Sum.inr ∘ Sum.inl) e
        (fun l => hM (.inr (.inl l))))
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, jump] <;> rfl
  | @right b s q t n p hb h ih =>
      refine Steps.append (Steps.single ?_) (ih (f ∘ Sum.inr ∘ Sum.inr) e
        (fun l => hM (.inr (.inr l))))
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, jump] <;> rfl
  | done hb =>
      apply Steps.single
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, stepAux_jump, next]
  | @more b s p t m u n hb h₁ h₂ ih₁ ih₂ =>
      refine Steps.append (Steps.append (Steps.single ?_)
        (ih₁ (f ∘ Sum.inr) (some (f (.inl ()))) (fun l => hM (.inr l))))
        (ih₂ f e hM)
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, jump] <;> rfl

noncomputable def machine [Fintype K] [Fintype σ] (p : Prog Γ σ) (ki ko : K)
    [Fintype (Γ ki)] (init : σ) : FinTM2 :=
  ⟨ki, ko, Γ, p.Label, p.entry, σ, init, p.layout id none⟩

def input (ki : K) (init : σ) (w : List (Γ ki)) : Store Γ σ :=
  (init, fun k => if h : k = ki then (by rw [h]; exact w) else [])

noncomputable def realize [Fintype K] [Fintype σ] (p : Prog Γ σ) (ki ko : K)
    [Fintype (Γ ki)] (init : σ)
    (w : List (Γ ki)) (v : List (Γ ko)) (m : Nat)
    (h : ∃ n ≤ m, p.Run (input ki init w) (input ko init v) n) :
    TM2OutputsInTime (p.machine ki ko init) w (some v) m := by
  have aux : Nonempty (TM2OutputsInTime (p.machine ki ko init) w (some v) m) := by
    obtain ⟨n, hn, hr⟩ := h
    refine ⟨⟨⟨n, ?_⟩, hn⟩⟩
    exact hr.realize (p.layout id none) id none (fun _ => rfl)
  exact Classical.choice aux

def Bounded (p : Prog Γ σ) (s t : Store Γ σ) (cost : Nat) : Prop :=
  ∃ n ≤ cost, p.Run s t n

namespace Bounded

theorem atom (a : Stmt Γ Unit σ) (s : Store Γ σ) :
    Bounded (.atom a) s (effect a s) 1 :=
  ⟨1, le_rfl, .atom a s⟩

theorem atom_eq {a : Stmt Γ Unit σ} {s t : Store Γ σ} (h : effect a s = t) :
    Bounded (.atom a) s t 1 := h ▸ atom a s

theorem seq {p q : Prog Γ σ} {s t u : Store Γ σ} {m n : Nat}
    (h₁ : Bounded p s t m) (h₂ : Bounded q t u n) :
    Bounded (.seq p q) s u (m + n) := by
  obtain ⟨i, hi, hp⟩ := h₁
  obtain ⟨j, hj, hq⟩ := h₂
  exact ⟨i + j, Nat.add_le_add hi hj, .seq hp hq⟩

theorem left {b : σ → Bool} {p q : Prog Γ σ} {s t : Store Γ σ} {n : Nat}
    (hb : b s.1 = true) (h : Bounded p s t n) :
    Bounded (.branch b p q) s t (1 + n) := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨1 + i, by omega, .left hb h⟩

theorem right {b : σ → Bool} {p q : Prog Γ σ} {s t : Store Γ σ} {n : Nat}
    (hb : b s.1 = false) (h : Bounded q s t n) :
    Bounded (.branch b p q) s t (1 + n) := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨1 + i, by omega, .right hb h⟩

theorem done {b : σ → Bool} {p : Prog Γ σ} {s : Store Γ σ}
    (hb : b s.1 = false) : Bounded (.loop b p) s s 1 :=
  ⟨1, le_rfl, .done hb⟩

theorem more {b : σ → Bool} {p : Prog Γ σ} {s t u : Store Γ σ} {m n : Nat}
    (hb : b s.1 = true) (h₁ : Bounded p s t m) (h₂ : Bounded (.loop b p) t u n) :
    Bounded (.loop b p) s u (1 + m + n) := by
  obtain ⟨i, hi, hp⟩ := h₁
  obtain ⟨j, hj, hq⟩ := h₂
  exact ⟨1 + i + j, by omega, .more hb hp hq⟩

theorem weaken {p : Prog Γ σ} {s t : Store Γ σ} {m n : Nat}
    (h : Bounded p s t m) (hle : m ≤ n) : Bounded p s t n := by
  obtain ⟨i, hi, hr⟩ := h
  exact ⟨i, hi.trans hle, hr⟩

end Bounded

-- A loop whose body consumes one head supplies a linear bound in that list.
theorem foldLoop {α δ : Type} (b : σ → Bool) (p : Prog Γ σ) (cost : Nat)
    (cfg : List α → δ → Store Γ σ) (step : α → δ → δ) (stop xs : List α)
    (hnil : ∀ d, b (cfg stop d).1 = false)
    (hcons : ∀ x ∈ xs, ∀ ys d, b (cfg (x :: ys ++ stop) d).1 = true)
    (hbody : ∀ x ∈ xs, ∀ ys d, Bounded p (cfg (x :: ys ++ stop) d) (cfg (ys ++ stop) (step x d)) cost)
    (d : δ) :
    Bounded (.loop b p) (cfg (xs ++ stop) d) (cfg stop (xs.foldl (fun d x => step x d) d))
      ((1 + cost) * xs.length + 1) := by
  induction xs generalizing d with
  | nil => simpa using Bounded.done (p := p) (hnil d)
  | cons x xs ih =>
      refine (Bounded.more (hcons x (by simp) xs d) (hbody x (by simp) xs d)
        (ih (fun y hy => hcons y (List.mem_cons_of_mem _ hy))
          (fun y hy => hbody y (List.mem_cons_of_mem _ hy)) (step x d))).weaken ?_
      simp [Nat.mul_succ]
      omega

end Prog
end Stack
end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog

abbrev Symbol := Option Bool ⊕ Bool
abbrev Register := Fin 20
abbrev Slot := Option (Option Register)

abbrev alphabet : Slot → Type
  | none => Bool
  | some none => Option Bool
  | some (some _) => Symbol

structure Control where
  head : Option Symbol
  a : Option Symbol
  b : Option Symbol
  c : Option Symbol
  d : Option Symbol
  good : Bool
  hit : Bool
  same : Bool
  all : Bool
  found : Bool
  c1 : Bool
  c2 : Bool

instance : Fintype Control :=
  Fintype.ofEquiv
    (((Option Symbol × Option Symbol × Option Symbol) × (Option Symbol × Option Symbol × Bool)) ×
      ((Bool × Bool × Bool) × (Bool × Bool × Bool)))
    { toFun := fun (((h, a, b), (c, d, g)), ((x, y, u), (f, p, q))) => ⟨h, a, b, c, d, g, x, y, u, f, p, q⟩
      invFun := fun v => (((v.head, v.a, v.b), (v.c, v.d, v.good)), ((v.hit, v.same, v.all), (v.found, v.c1, v.c2)))
      left_inv := by rintro ⟨⟨⟨h, a, b⟩, ⟨c, d, g⟩⟩, ⟨⟨x, y, u⟩, ⟨f, p, q⟩⟩⟩; rfl
      right_inv := by intro v; cases v; rfl }

def initial : Control :=
  ⟨none, none, none, none, none, false, false, false, false, false, false, false⟩

abbrev Work := Register → List Symbol
abbrev State := Store alphabet Control
abbrev Code := Prog alphabet Control
abbrev Act := Stmt alphabet Unit Control

/-- The raw input stack holds the untagged input word. -/
def packR (v : Control) (w : Work) (o : List Bool) (raw : List (Option Bool)) : State :=
  (v, fun k => match k with | none => o | some none => raw | some (some j) => w j)

def pack (v : Control) (w : Work) (o : List Bool) : State := packR v w o []

theorem pack_work (v : Control) (w : Work) (o : List Bool) (i : Register) :
    (pack v w o).2 (some (some i)) = w i := rfl

theorem pack_control (v : Control) (w : Work) (o : List Bool) :
    (pack v w o).1 = v := rfl

theorem update_packR (v : Control) (w : Work) (o : List Bool) (raw : List (Option Bool))
    (i : Register) (xs : List Symbol) :
    Function.update (packR v w o raw).2 (some (some i)) xs =
      (packR v (Function.update w i xs) o raw).2 := by
  funext k
  rcases k with _ | _ | j
  · rw [Function.update_of_ne (by simp)] ; rfl
  · rw [Function.update_of_ne (by simp)] ; rfl
  · by_cases h : j = i
    · subst j
      simp [packR, Function.update_self]
    · rw [Function.update_of_ne (show (some (some j) : Slot) ≠ some (some i) from by simpa using h)]
      simp [packR, Function.update_of_ne h]

theorem update_pack (v : Control) (w : Work) (o : List Bool) (i : Register) (xs : List Symbol) :
    Function.update (pack v w o).2 (some (some i)) xs = (pack v (Function.update w i xs) o).2 :=
  update_packR v w o [] i xs

def probe (i : Register) (q : Act) : Act :=
  .peek (some (some i)) (fun v h => { v with head := h }) q

def pop (i : Register) (q : Act) : Act :=
  .pop (some (some i)) (fun v _ => v) q

def set (f : Control → Control) : Code := .atom (.load f .halt)

theorem set_run (f : Control → Control) (v : Control) (w : Work) (o : List Bool) :
    Bounded (set f) (pack v w o) (pack (f v) w o) 1 :=
  Bounded.atom_eq rfl

theorem probe_run (i : Register) (v : Control) (w : Work) (o : List Bool) :
    Bounded (.atom (probe i .halt)) (pack v w o)
      (pack { v with head := (w i).head? } w o) 1 :=
  Bounded.atom_eq rfl

theorem pop_run (i : Register) (v : Control) (w : Work) (o : List Bool) :
    Bounded (.atom (pop i .halt)) (pack v w o)
      (pack v (Function.update w i (w i).tail) o) 1 := by
  apply Bounded.atom_eq
  simp only [effect, pop, stepAux, update_pack]
  rfl

def pushed (dest : List Register) (x : Symbol) (w : Work) : Work :=
  fun j => if j ∈ dest then x :: w j else w j

def fan (dest : List Register) (q : Act) : Act :=
  dest.foldr (fun i q => .push (some (some i)) (fun v => v.head.getD (.inl none)) q) q

theorem fan_aux (dest : List Register) (hn : dest.Nodup) (q : Act)
    (v : Control) (w : Work) (o : List Bool) :
    stepAux (fan dest q) v (pack v w o).2 =
      stepAux q v (pack v (pushed dest (v.head.getD (.inl none)) w) o).2 := by
  induction dest generalizing w with
  | nil => rfl
  | cons i dest ih =>
      have hi := List.nodup_cons.mp hn
      change stepAux (.push (some (some i)) _ (fan dest q)) v (pack v w o).2 = _
      simp only [stepAux, update_pack, pack_work]
      rw [ih hi.2]
      apply congrArg (fun wt => stepAux q v (pack v wt o).2)
      funext j
      by_cases h : j = i
      · subst j
        simp [pushed, hi.1]
      · simp [pushed, h, Function.update_of_ne h]

def transfer (src : Register) (dest : List Register) (keep : Option Symbol → Bool) : Code :=
  .seq (.atom (probe src .halt))
    (.loop (fun v => keep v.head) (.atom (pop src (fan dest (probe src .halt)))))

def transferred (src : Register) (dest : List Register) (rest carried : List Symbol)
    (w : Work) : Work :=
  fun j => if j = src then rest else if j ∈ dest then carried ++ w j else w j

theorem transferred_src (src : Register) (dest : List Register)
    (rest carried : List Symbol) (w : Work) :
    transferred src dest rest carried w src = rest := by
  simp [transferred]

theorem transfer_atom (src : Register) (dest : List Register) (hn : dest.Nodup)
    (hs : src ∉ dest) (v : Control) (w : Work) (o : List Bool)
    (x : Symbol) (rest carried : List Symbol) :
    Bounded (.atom (pop src (fan dest (probe src .halt))))
      (pack { v with head := some x } (transferred src dest (x :: rest) carried w) o)
      (pack { v with head := rest.head? } (transferred src dest rest (x :: carried) w) o)
      1 := by
  apply Bounded.atom_eq
  simp only [effect, pop, stepAux, update_pack, pack_control, pack_work, transferred_src, List.tail_cons]
  rw [fan_aux dest hn]
  have hw : pushed dest x
      (Function.update (transferred src dest (x :: rest) carried w) src rest) =
      transferred src dest rest (x :: carried) w := by
    funext j
    by_cases hj : j = src
    · subst j
      simp [pushed, transferred, hs]
    · simp [pushed, transferred, hj, Function.update_of_ne hj]
      split <;> rfl
  change effect (probe src .halt)
    (pack { v with head := some x } (pushed dest x
      (Function.update (transferred src dest (x :: rest) carried w) src rest)) o) = _
  rw [hw]
  simp only [effect, probe, stepAux, pack_control, pack_work, transferred_src]
  rfl

theorem transfer_run (src : Register) (dest : List Register) (keep : Option Symbol → Bool)
    (hn : dest.Nodup) (hs : src ∉ dest)
    (v : Control) (w : Work) (o : List Bool) (taken rest : List Symbol)
    (hw : w src = taken ++ rest) (hp : ∀ x ∈ taken, keep (some x) = true)
    (hr : keep rest.head? = false) :
    Bounded (transfer src dest keep) (pack v w o)
      (pack { v with head := rest.head? } (transferred src dest rest taken.reverse w) o)
      (2 * taken.length + 2) := by
  let cfg := fun (xs ys : List Symbol) =>
    pack { v with head := xs.head? } (transferred src dest xs ys w) o
  have hl := foldLoop (fun (v : Control) => keep v.head) _
    1 cfg (fun x ys => x :: ys) rest taken (fun _ => hr)
    (fun x hx _ _ => hp x hx)
    (fun x _ xs ys => transfer_atom src dest hn hs v w o x (xs ++ rest) ys) []
  have hstart : transferred src dest (taken ++ rest) [] w = w := by
    funext j
    by_cases hi : j = src
    · subst j
      simp [transferred, hw]
    · simp [transferred, hi]
  have hrev : taken.foldl (fun ys x => x :: ys) [] = taken.reverse := by
    have aux (xs ys : List Symbol) :
        xs.foldl (fun acc x => x :: acc) ys = xs.reverse ++ ys := by
      induction xs generalizing ys with
      | nil => rfl
      | cons x xs ih => simp [ih, List.reverse_cons, List.append_assoc]
    simpa using aux taken []
  change Bounded _ (pack { v with head := (taken ++ rest).head? }
    (transferred src dest (taken ++ rest) [] w) o) (pack { v with head := rest.head? }
    (transferred src dest rest (taken.foldl (fun ys x => x :: ys) []) w) o) _ at hl
  rw [hstart, hrev, ← hw] at hl
  exact ((probe_run src v w o).seq hl).weaken (by omega)

def clear (i : Register) : Code := transfer i [] Option.isSome

theorem clear_run (i : Register) (v : Control) (w : Work) (o : List Bool) :
    Bounded (clear i) (pack v w o)
      (pack { v with head := none } (Function.update w i []) o) (2 * (w i).length + 2) := by
  have h := transfer_run i [] Option.isSome (by simp) (by simp) v w o (w i) []
    (by simp) (by simp) rfl
  have he : transferred i [] [] (w i).reverse w = Function.update w i [] := by
    funext j
    simp [transferred, Function.update_apply]
  simpa only [he, List.head?_nil, clear] using h

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate

def copy (src dst : Register) : Code :=
  .seq (clear dst)
    (.seq (transfer src [18] Option.isSome) (transfer 18 [src, dst] Option.isSome))

theorem copy_run (src dst : Register) (hs : src ≠ 18) (hd : dst ≠ 18) (hne : src ≠ dst)
    (v : Control) (w : Work) (o : List Bool) (htmp : w 18 = []) :
    Bounded (copy src dst) (pack v w o)
      (pack { v with head := none } (Function.update w dst (w src)) o)
      (2 * (w dst).length + 4 * (w src).length + 6) := by
  let w₁ := Function.update w dst []
  let w₂ := transferred src [18] [] (w src).reverse w₁
  let u := { v with head := none }
  have h₁ := clear_run dst v w o
  have h₂ := transfer_run src [18] Option.isSome (by simp) (by simpa using hs) u w₁ o (w src) []
    (by simp [w₁, hne]) (by simp) rfl
  have h₂tmp : w₂ 18 = (w src).reverse := by simp [w₂, transferred, Ne.symm hs, w₁, Ne.symm hd, htmp]
  have h₃ := transfer_run 18 [src, dst] Option.isSome (by simpa using hne)
    (by simp [Ne.symm hs, Ne.symm hd]) u w₂ o (w src).reverse [] (by simpa using h₂tmp)
    (by simp) rfl
  have hout : transferred 18 [src, dst] [] (w src).reverse.reverse w₂ = Function.update w dst (w src) := by
    funext j
    by_cases h : j = 18
    · subst j
      simp [transferred, Function.update_of_ne (Ne.symm hd), htmp]
    by_cases h₁ : j = src
    · subst j
      simp [transferred, w₂, hs, Function.update_of_ne hne]
    by_cases h₂ : j = dst
    · subst j
      simp [transferred, w₂, w₁, hd, Ne.symm hne]
    simp [transferred, w₂, w₁, h, h₁, h₂, Function.update_of_ne h₂]
  simp only [hout, List.length_reverse, List.head?_nil] at h₃
  exact (h₁.seq (h₂.seq h₃)).weaken (by omega)

def wordData (rows : List (List Bool)) : List Symbol :=
  (encodeRows rows).map Sum.inl

def data (r : List Bool) : List Symbol := r.map fun x => .inl (some x)

theorem wordData_cons (r : List Bool) (rs : List (List Bool)) :
    wordData (r :: rs) = data r ++ Sum.inl none :: wordData rs := by
  simp [wordData, data, encodeRows_cons, List.map_map, Function.comp_def]

theorem wordData_cons_nonempty (r : List Bool) (rs : List (List Bool)) :
    (wordData (r :: rs)).head?.isSome = true := by
  rw [wordData_cons]
  cases r <;> rfl

def isBit : Option Symbol → Bool
  | some (.inl (some _)) => true
  | _ => false

def skipRow (i : Register) : Code :=
  .seq (transfer i [] isBit) (.atom (pop i .halt))

theorem skipRow_run (i : Register) (v : Control) (w : Work) (o : List Bool)
    (r : List Bool) (rs : List (List Bool)) (hw : w i = wordData (r :: rs)) :
    Bounded (skipRow i) (pack v w o)
      (pack { v with head := some (.inl none) } (Function.update w i (wordData rs)) o)
      (2 * r.length + 3) := by
  have ht := transfer_run i [] isBit (by simp) (by simp) v w o (data r)
    (Sum.inl none :: wordData rs) (hw.trans (wordData_cons r rs))
    (by intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; rfl) rfl
  have h₁ : transferred i [] (Sum.inl none :: wordData rs) (data r).reverse w =
      Function.update w i (Sum.inl none :: wordData rs) := by
    funext j
    simp [transferred, Function.update_apply]
  rw [h₁] at ht
  have hp := pop_run i { v with head := some (.inl none) }
    (Function.update w i (Sum.inl none :: wordData rs)) o
  have h₂ : Function.update (Function.update w i (Sum.inl none :: wordData rs))
      i (wordData rs) = Function.update w i (wordData rs) := by
    funext j
    by_cases h : j = i <;> simp [Function.update_apply, h]
  simp only [Function.update_self, List.tail_cons, h₂] at hp
  have hh := ht.seq hp
  exact hh.weaken (by simp [data])

def rowBody (cursor : Register) (body : Code) : Code :=
  .seq body (.seq (skipRow cursor) (.atom (probe cursor .halt)))

def eachRow (cursor : Register) (body : Code) : Code :=
  .seq (.atom (probe cursor .halt)) (.loop (fun v => v.head.isSome) (rowBody cursor body))

theorem eachRow_run (i : Register) (body : Code) (N cost : Nat) (o : List Bool)
    (I : List (List Bool) → Control → Work → Prop)
    (hhead : ∀ rs v w h, I rs v w → I rs {v with head := h} w)
    (hbody : ∀ r rs v w, w i = wordData (r :: rs) → I (r :: rs) v w →
      ∃ u w', w' i = w i ∧ Bounded body (pack v w o) (pack u w' o) cost ∧
        I rs u (Function.update w' i (wordData rs)))
    (rs : List (List Bool)) (v : Control) (w : Work)
    (hw : w i = wordData rs) (hI : I rs v w)
    (hlen : ∀ r ∈ rs, r.length ≤ N) :
    ∃ u w', w' i = [] ∧ I [] u w' ∧
      Bounded (eachRow i body) (pack v w o) (pack u w' o)
        ((cost + 2 * N + 5) * rs.length + 2) := by
  have go (rs : List (List Bool)) (v : Control) (w : Work)
      (hw : w i = wordData rs) (hI : I rs v w) (hv : v.head = (w i).head?)
      (hlen : ∀ r ∈ rs, r.length ≤ N) :
      ∃ u w', w' i = [] ∧ I [] u w' ∧
        Bounded (.loop (fun v => v.head.isSome) (rowBody i body))
          (pack v w o) (pack u w' o) ((cost + 2 * N + 5) * rs.length + 1) := by
    induction rs generalizing v w with
    | nil =>
        refine ⟨v, w, hw, hI, ?_⟩
        simpa using Bounded.done (p := rowBody i body)
          (s := pack v w o) (show v.head.isSome = false by rw [hv, hw]; rfl)
    | cons r rs ih =>
        obtain ⟨u, w', hsame, hstep, hnext⟩ := hbody r rs v w hw hI
        let w₂ := Function.update w' i (wordData rs)
        let u₂ := { u with head := some (.inl none) }
        let u₃ := { u with head := (wordData rs).head? }
        have hskip := skipRow_run i u w' o r rs (hsame.trans hw)
        have hprobe : Bounded (.atom (probe i .halt)) (pack u₂ w₂ o) (pack u₃ w₂ o) 1 := by
          simpa [u₂, w₂, u₃, Function.update_self] using probe_run i u₂ w₂ o
        have hw₂ : w₂ i = wordData rs := Function.update_self i _ _
        obtain ⟨t, wt, hwt, hfinal, hloop⟩ := ih u₃ w₂ hw₂
          (hhead rs u w₂ _ hnext) (by simp [u₃, hw₂])
          (fun a ha => hlen a (List.mem_cons_of_mem _ ha))
        have hguard : v.head.isSome = true := by
          rw [hv, hw]
          exact wordData_cons_nonempty r rs
        refine ⟨t, wt, hwt, hfinal,
          (Bounded.more (s := pack v w o) hguard (hstep.seq (hskip.seq hprobe)) hloop).weaken ?_⟩
        have hn := hlen r (by simp)
        simp only [List.length_cons, Nat.mul_succ]
        omega
  let v₁ := { v with head := (w i).head? }
  obtain ⟨t, wt, ht, hIt, hr⟩ := go rs v₁ w hw (hhead rs v w _ hI) rfl hlen
  refine ⟨t, wt, ht, hIt, ((probe_run i v w o).seq hr).weaken ?_⟩
  omega

end CDU2Machine

namespace CDU2Atoms

def cmpM : List Bool → List Bool → List Bool → List Bool → Bool → Bool → Bool × Bool × Bool
  | m :: ms, s :: ss, t :: ts, c :: cs, g, h =>
      cmpM ms ss ts cs (g && (c == cond m s t)) (h || (m && s))
  | ms, ss, _, _, g, h => (g, h, ms.isEmpty && ss.isEmpty)

end CDU2Atoms

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

def heads (v : Control) : Option (Bool × Bool × Bool × Bool) :=
  match v.a, v.b, v.c, v.d with
  | some (.inl (some m)), some (.inl (some s)), some (.inl (some t)), some (.inl (some c)) =>
      some (m, s, t, c)
  | _, _, _, _ => none

def isDelimiter : Option Symbol → Bool
  | some (.inl none) => true
  | _ => false

def advanceFlags (v : Control) : Control :=
  match heads v with
  | none => v
  | some (m, s, t, c) =>
      { v with good := v.good && (c == cond m s t)
               hit := v.hit || (m && s) }

def refreshed (v : Control) (w : Work) : Control :=
  { v with a := (w 13).head?
           b := (w 14).head?
           c := (w 15).head?
           d := (w 16).head? }

def readFour (q : Act) : Act :=
  .peek (some (some 13)) (fun v h => { v with a := h })
    (.peek (some (some 14)) (fun v h => { v with b := h })
      (.peek (some (some 15)) (fun v h => { v with c := h })
        (.peek (some (some 16)) (fun v h => { v with d := h }) q)))

def cmpStep : Code :=
  .atom (.load advanceFlags (pop 13 (pop 14 (pop 15 (pop 16 (readFour .halt))))))

def finishFlags (v : Control) : Control :=
  { v with same := isDelimiter v.a && isDelimiter v.b }

def compareLoop : Code := .loop (fun v => (heads v).isSome) cmpStep

def compare : Code :=
  .seq (.atom (.load (fun v => { v with good := true, hit := false }) (readFour .halt)))
    (.seq compareLoop (set finishFlags))

def tailFour (w : Work) : Work :=
  fun j => if j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 then (w j).tail else w j

theorem cmpStep_run (v : Control) (w : Work) (o : List Bool) :
    Bounded cmpStep (pack v w o)
      (pack (refreshed (advanceFlags v) (tailFour w)) (tailFour w) o) 1 := by
  have h : Function.update (Function.update (Function.update (Function.update w 13 (w 13).tail)
      14 (w 14).tail) 15 (w 15).tail) 16 (w 16).tail = tailFour w := by
    funext j
    by_cases h5 : j = 13 <;> by_cases h6 : j = 14 <;>
      by_cases h7 : j = 15 <;> by_cases h8 : j = 16 <;>
      simp [Function.update_apply, tailFour, h5, h6, h7, h8] at *
  apply Bounded.atom_eq
  simp only [cmpStep, effect, stepAux, pop, update_pack, pack_control, pack_work]
  have h56 : (14 : Register) ≠ 13 := by decide
  have h75 : (15 : Register) ≠ 13 := by decide
  have h76 : (15 : Register) ≠ 14 := by decide
  have h85 : (16 : Register) ≠ 13 := by decide
  have h86 : (16 : Register) ≠ 14 := by decide
  have h87 : (16 : Register) ≠ 15 := by decide
  simp only [Function.update_of_ne h56, Function.update_of_ne h75, Function.update_of_ne h76,
    Function.update_of_ne h85, Function.update_of_ne h86, Function.update_of_ne h87, h]
  rfl

def preserved (w w' : Work) : Prop :=
  (∀ j, (w' j).length ≤ (w j).length) ∧
    ∀ j : Register, (j.val < 13 ∨ 16 < j.val) → w' j = w j

theorem preserved_tailFour (w : Work) : preserved w (tailFour w) := by
  constructor
  · intro j
    unfold tailFour
    split
    · cases w j <;> simp
    · exact le_rfl
  · intro j hj
    have hd : ¬(j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16) := by
      rintro (rfl | rfl | rfl | rfl) <;> simp at hj
    exact if_neg hd

theorem preserved.trans {x y z : Work} (h₁ : preserved x y) (h₂ : preserved y z) :
    preserved x z :=
  ⟨fun j => (h₂.1 j).trans (h₁.1 j), fun j hj => (h₂.2 j hj).trans (h₁.2 j hj)⟩

/-- Fields other than the comparator's own are kept. -/
def Kept (v u : Control) : Prop :=
  u.all = v.all ∧ u.found = v.found ∧ u.c1 = v.c1 ∧ u.c2 = v.c2

theorem compareLoop_run (m s t c : List Bool) (xa xb xc xd : List Symbol)
    (v : Control) (w : Work) (o : List Bool)
    (ha : w 13 = data m ++ Sum.inl none :: xa)
    (hb : w 14 = data s ++ Sum.inl none :: xb)
    (hc : w 15 = data t ++ Sum.inl none :: xc)
    (hd : w 16 = data c ++ Sum.inl none :: xd) :
    ∃ u w', preserved w w' ∧ Kept v u ∧
      ((finishFlags u).good, (finishFlags u).hit, (finishFlags u).same) =
        cmpM m s t c v.good v.hit ∧
      Bounded compareLoop (pack (refreshed v w) w o) (pack u w' o)
        (2 * m.length + 1) := by
  induction m generalizing s t c v w with
  | nil =>
      refine ⟨refreshed v w, w, ⟨fun _ => le_rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
      · cases s <;> simp [finishFlags, isDelimiter, refreshed, ha, hb, data, cmpM]
      · apply Bounded.done
        change (heads (refreshed v w)).isSome = false
        simp [heads, refreshed, ha, data]
  | cons x ms ih =>
      have hstop
          (h : (heads (refreshed v w)).isSome = false)
          (h' : ((finishFlags (refreshed v w)).good, (finishFlags (refreshed v w)).hit,
            (finishFlags (refreshed v w)).same) = cmpM (x :: ms) s t c v.good v.hit) :
          ∃ u w', preserved w w' ∧ Kept v u ∧
            ((finishFlags u).good, (finishFlags u).hit, (finishFlags u).same) =
              cmpM (x :: ms) s t c v.good v.hit ∧
            Bounded compareLoop (pack (refreshed v w) w o) (pack u w' o)
              (2 * (x :: ms).length + 1) := by
        refine ⟨refreshed v w, w, ⟨fun _ => le_rfl, fun _ _ => rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, h', ?_⟩
        exact (Bounded.done h).weaken (by omega)
      cases s <;> cases t <;> cases c
      all_goals first
      | apply hstop <;> (simp [heads, finishFlags, isDelimiter, refreshed, ha, hb, hc, hd, data, cmpM] <;> done)
      | skip
      rename_i s ss t ts c cs
      have hheads : heads (refreshed v w) = some (x, s, t, c) := by
        simp [heads, refreshed, ha, hb, hc, hd, data]
      let v₁ := advanceFlags (refreshed v w)
      let w₁ := tailFour w
      have h5 : w₁ 13 = data ms ++ Sum.inl none :: xa := by simp [w₁, tailFour, ha, data]
      have h6 : w₁ 14 = data ss ++ Sum.inl none :: xb := by simp [w₁, tailFour, hb, data]
      have h7 : w₁ 15 = data ts ++ Sum.inl none :: xc := by simp [w₁, tailFour, hc, data]
      have h8 : w₁ 16 = data cs ++ Sum.inl none :: xd := by simp [w₁, tailFour, hd, data]
      obtain ⟨u, w', hpres, hkept, hres, hrun⟩ := ih ss ts cs v₁ w₁ h5 h6 h7 h8
      have hv : v₁ = { refreshed v w with
          good := v.good && (c == cond x s t)
          hit := v.hit || (x && s) } := by
        unfold v₁ advanceFlags
        rw [hheads]
        rfl
      refine ⟨u, w', (preserved_tailFour w).trans hpres, ?_, ?_, ?_⟩
      · rw [hv] at hkept
        exact hkept
      · rw [hres, hv]
        rfl
      · have hg : (heads (refreshed v w)).isSome = true := by rw [hheads]; rfl
        exact (Bounded.more (s := pack (refreshed v w) w o) hg
          (cmpStep_run (refreshed v w) w o) hrun).weaken (by simp; omega)

theorem compare_run (m s t c : List Bool) (xa xb xc xd : List Symbol)
    (v : Control) (w : Work) (o : List Bool)
    (ha : w 13 = data m ++ Sum.inl none :: xa)
    (hb : w 14 = data s ++ Sum.inl none :: xb)
    (hc : w 15 = data t ++ Sum.inl none :: xc)
    (hd : w 16 = data c ++ Sum.inl none :: xd) :
    ∃ u w', preserved w w' ∧ Kept v u ∧
      (u.good, u.hit, u.same) = cmpM m s t c true false ∧
      Bounded compare (pack v w o) (pack u w' o) (2 * m.length + 3) := by
  let v₁ := { v with good := true, hit := false }
  obtain ⟨u, w', hp, hk, hg, hr⟩ := compareLoop_run m s t c xa xb xc xd v₁ w o ha hb hc hd
  refine ⟨finishFlags u, w', hp, hk, hg, ?_⟩
  have h₁ : Bounded (.atom (.load (fun v => { v with good := true, hit := false })
      (readFour .halt))) (pack v w o) (pack (refreshed v₁ w) w o) 1 := Bounded.atom_eq rfl
  exact (h₁.seq (hr.seq (set_run finishFlags u w' o))).weaken (by omega)

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms


def Work.Fits (N : Nat) (w : Work) : Prop :=
  w 18 = [] ∧ ∀ j, (w j).length ≤ N

theorem Work.Fits.put {N : Nat} {w : Work} (hw : Work.Fits N w) {i : Register}
    (hi : i ≠ 18) {xs : List Symbol} (hx : xs.length ≤ N) :
    Work.Fits N (Function.update w i xs) := by
  refine ⟨by simpa [Function.update_of_ne (Ne.symm hi)] using hw.1, ?_⟩
  intro j
  by_cases h : j = i
  · subst j
    simpa using hx
  · simpa [Function.update_of_ne h] using hw.2 j

theorem Work.Fits.of_preserved {N : Nat} {w w' : Work}
    (h : Work.Fits N w) (p : preserved w w') : Work.Fits N w' :=
  ⟨(p.2 18 (by decide)).trans h.1, fun j => (p.1 j).trans (h.2 j)⟩

def copyMany : List (Register × Register) → Code
  | [] => set (fun v => { v with head := none })
  | (src, dst) :: ps => .seq (copy src dst) (copyMany ps)

def assign (ps : List (Register × Register)) (w : Work) : Work :=
  ps.foldl (fun w p => Function.update w p.2 (w p.1)) w

theorem copyMany_run (pairs : List (Register × Register)) (N : Nat)
    (v : Control) (w : Work) (o : List Bool) (hw : Work.Fits N w)
    (hp : ∀ p ∈ pairs, p.1 ≠ 18 ∧ p.2 ≠ 18 ∧ p.1 ≠ p.2) :
    Work.Fits N (assign pairs w) ∧
    Bounded (copyMany pairs) (pack v w o) (pack { v with head := none } (assign pairs w) o)
      (6 * (N + 1) * pairs.length + 1) := by
  induction pairs generalizing v w with
  | nil => exact ⟨hw, set_run _ v w o⟩
  | cons p ps ih =>
      obtain ⟨hs, hd, hsd⟩ := hp p (by simp)
      have h := copy_run p.1 p.2 hs hd hsd v w o hw.1
      have hw₂ := hw.put hd (hw.2 p.1)
      obtain ⟨hl, hr⟩ := ih {v with head := none} _ hw₂
        (fun p h => hp p (List.mem_cons_of_mem _ h))
      refine ⟨hl, (h.seq hr).weaken ?_⟩
      have h₁ := hw.2 p.1
      have h₂ := hw.2 p.2
      simp only [List.length_cons, Nat.mul_succ]
      omega

def compareCopies : List (Register × Register) := [(2, 5), (3, 6), (4, 7), (0, 8)]

def probeCopies (i₁ i₂ i₃ i₄ : Register) : List (Register × Register) :=
  [(i₁, 13), (i₂, 14), (i₃, 15), (i₄, 16)]

def candidate4 (i₁ i₂ i₃ i₄ : Register) : Code :=
  .seq (copyMany (probeCopies i₁ i₂ i₃ i₄)) compare

theorem candidate4_run (i₁ i₂ i₃ i₄ : Register) (h₁ : i₁.val < 13) (h₂ : i₂.val < 13)
    (h₃ : i₃.val < 13) (h₄ : i₄.val < 13)
    (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (m s t c : List Bool) (ms ss ts cs : List (List Bool))
    (hm : w i₁ = wordData (m :: ms)) (hs : w i₂ = wordData (s :: ss))
    (ht : w i₃ = wordData (t :: ts)) (hc : w i₄ = wordData (c :: cs)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, (j.val < 13 ∨ 16 < j.val) → wt j = w j) ∧
      Kept v u ∧ (u.good, u.hit, u.same) = cmpM m s t c true false ∧
      Bounded (candidate4 i₁ i₂ i₃ i₄) (pack v w o) (pack u wt o) (30 * (N + 1)) := by
  let w₁ := assign (probeCopies i₁ i₂ i₃ i₄) w
  let v₁ := { v with head := none }
  have n13 : ∀ i : Register, i.val < 13 → i ≠ 13 := by intro i h he; subst he; simp at h
  have n14 : ∀ i : Register, i.val < 13 → i ≠ 14 := by intro i h he; subst he; simp at h
  have n15 : ∀ i : Register, i.val < 13 → i ≠ 15 := by intro i h he; subst he; simp at h
  have n16 : ∀ i : Register, i.val < 13 → i ≠ 16 := by intro i h he; subst he; simp at h
  have n18 : ∀ i : Register, i.val < 13 → i ≠ 18 := by intro i h he; subst he; simp at h
  obtain ⟨hw₁, hcopy⟩ := copyMany_run (probeCopies i₁ i₂ i₃ i₄) N v w o hw (by
    intro p hp
    simp only [probeCopies, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨n18 _ h₁, by simp, n13 _ h₁⟩
    · exact ⟨n18 _ h₂, by simp, n14 _ h₂⟩
    · exact ⟨n18 _ h₃, by simp, n15 _ h₃⟩
    · exact ⟨n18 _ h₄, by simp, n16 _ h₄⟩)
  have e5 : w₁ 13 = w i₁ := by
    simp [w₁, assign, probeCopies, Function.update_apply, n13 _ h₁, n14 _ h₂, n15 _ h₃, n16 _ h₄]
  have e6 : w₁ 14 = w i₂ := by
    simp [w₁, assign, probeCopies, Function.update_apply, n13 _ h₁, n14 _ h₂, n15 _ h₃, n16 _ h₄,
      n13 _ h₂]
  have e7 : w₁ 15 = w i₃ := by
    simp [w₁, assign, probeCopies, Function.update_apply, n13 _ h₁, n14 _ h₂, n15 _ h₃, n16 _ h₄,
      n13 _ h₃, n14 _ h₃]
  have e8 : w₁ 16 = w i₄ := by
    simp [w₁, assign, probeCopies, Function.update_apply, n13 _ h₁, n14 _ h₂, n15 _ h₃, n16 _ h₄,
      n13 _ h₄, n14 _ h₄, n15 _ h₄]
  rw [hm, wordData_cons] at e5
  rw [hs, wordData_cons] at e6
  rw [ht, wordData_cons] at e7
  rw [hc, wordData_cons] at e8
  obtain ⟨u, wt, hp, hk, hg, hr⟩ := compare_run m s t c _ _ _ _ v₁ w₁ o e5 e6 e7 e8
  refine ⟨u, wt, hw₁.of_preserved hp, ?_, hk, hg, ?_⟩
  · intro j hj
    rw [hp.2 j hj]
    have a5 : j ≠ 13 := by intro he; subst j; simp at hj
    have a6 : j ≠ 14 := by intro he; subst j; simp at hj
    have a7 : j ≠ 15 := by intro he; subst j; simp at hj
    have a8 : j ≠ 16 := by intro he; subst j; simp at hj
    simp [w₁, assign, probeCopies, Function.update_of_ne a5, Function.update_of_ne a6,
      Function.update_of_ne a7, Function.update_of_ne a8]
  · have hmask : (w i₁).length ≤ N := hw.2 i₁
    have hml : m.length ≤ N := by
      rw [hm, wordData_cons] at hmask
      simp [data] at hmask
      omega
    refine (hcopy.seq hr).weaken ?_
    simp [probeCopies]
    omega

theorem wordData_length (rows : List (List Bool)) :
    rows.length ≤ (wordData rows).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
      rw [wordData_cons]
      simp only [List.length_cons, List.length_append]
      omega

theorem row_mem_length (rows : List (List Bool)) (r : List Bool) (hr : r ∈ rows) :
    r.length ≤ (wordData rows).length := by
  induction rows with
  | nil => simp at hr
  | cons x xs ih =>
      rw [wordData_cons]
      simp only [List.length_append, List.length_cons, List.mem_cons] at *
      rcases hr with rfl | hr
      · simp [data]
      · have hh := ih hr
        omega

/- The current flag combined with the fold of the rows still to come is invariant
under a single iteration. This handles both existential and universal scans. -/
theorem eachRow_accumulate (i : Register) (hi : i ≠ 18) (body : Code)
    (N cost : Nat) (o : List Bool) (flag : Control → Bool)
    (hflag : ∀ v h, flag {v with head := h} = flag v)
    (combine : Bool → Bool → Bool) (unit : Bool)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hunit : ∀ a, combine a unit = a)
    (test : List Bool → Bool) (P : Control → Work → Prop)
    (Phead : ∀ v w h, P v w → P {v with head := h} w)
    (Pskip : ∀ v w xs, P v w → P v (Function.update w i xs))
    (step : ∀ r rs v w, Work.Fits N w → P v w → w i = wordData (r :: rs) →
      ∃ u w', Work.Fits N w' ∧ P u w' ∧ w' i = w i ∧
        flag u = combine (flag v) (test r) ∧
        Bounded body (pack v w o) (pack u w' o) cost)
    (rs : List (List Bool)) (v : Control) (w : Work)
    (hfit : Work.Fits N w) (hp : P v w) (hw : w i = wordData rs) :
    ∃ u w', Work.Fits N w' ∧ P u w' ∧
      flag u = combine (flag v) (rs.foldr (fun r a => combine (test r) a) unit) ∧
      Bounded (eachRow i body) (pack v w o) (pack u w' o)
        ((cost + 2 * N + 5) * rs.length + 2) := by
  let fold := fun rows : List (List Bool) => rows.foldr (fun r a => combine (test r) a) unit
  let I := fun rows v' w' => Work.Fits N w' ∧ P v' w' ∧
    combine (flag v') (fold rows) = combine (flag v) (fold rs)
  obtain ⟨u, w', _, ⟨hf, hP, he⟩, hr⟩ := eachRow_run i body N cost o I
    (fun _ _ _ h hI => ⟨hI.1, Phead _ _ h hI.2.1, by rw [hflag]; exact hI.2.2⟩)
    (by
      intro r tail v' w' hc hI
      obtain ⟨u, z, hz, hP, hcur, htest, hrun⟩ := step r tail v' w' hI.1 hI.2.1 hc
      have hlen : (wordData tail).length ≤ N := by
        have h := hI.1.2 i
        rw [hc, wordData_cons] at h
        simp only [List.length_append, List.length_cons] at h
        omega
      exact ⟨u, z, hcur, hrun, hz.put hi hlen, Pskip _ _ _ hP,
        by rw [htest, hassoc]; exact hI.2.2⟩)
    rs v w hw ⟨hfit, hp, rfl⟩ (by
      intro r hr
      exact (row_mem_length rs r hr).trans (hw ▸ hfit.2 i))
  exact ⟨u, w', hf, hP, by simpa only [fold, List.foldr_nil, hunit] using he, hr⟩

theorem fold_or (rows : List (List Bool)) (f : List Bool → Bool) :
    rows.foldr (fun r a => f r || a) false = rows.any f := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem fold_and (rows : List (List Bool)) (f : List Bool → Bool) :
    rows.foldr (fun r a => f r && a) true = rows.all f := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [ih]

def quantCost (N cost : Nat) : Nat := 6 * (N + 1) + ((cost + 2 * N + 5) * N + 2)

theorem forallRows_run (i : Register) (hi : i ≠ 18) (h1 : (1 : Register) ≠ i)
    (body : Code) (N cost : Nat) (o : List Bool)
    (rows : List (List Bool)) (test : List Bool → Bool) (v : Control) (w : Work)
    (hfit : Work.Fits N w) (hrows : w 1 = wordData rows)
    (step : ∀ r rs x z, Work.Fits N z →
      (∀ j : Register, j.val < i.val → z j = w j) → z i = wordData (r :: rs) →
      ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val ≤ i.val → wt j = z j) ∧
        u.all = (x.all && test r) ∧
        Bounded body (pack x z o) (pack u wt o) cost) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < i.val → wt j = w j) ∧
      u.all = (v.all && rows.all test) ∧
      Bounded (.seq (copy 1 i) (eachRow i body)) (pack v w o) (pack u wt o)
        (quantCost N cost) := by
  let P := fun (_ : Control) (z : Work) => ∀ j : Register, j.val < i.val → z j = w j
  have hp (x : Control) (z : Work) (xs : List Symbol) (h : P x z) :
      P x (Function.update z i xs) := by
    intro j hj
    rw [Function.update_of_ne (by intro he; subst j; omega)]
    exact h j hj
  let v₁ := {v with head := none}
  let w₁ := Function.update w i (w 1)
  have hcopy := copy_run 1 i (by decide) hi h1 v w o hfit.1
  have hfit₁ := hfit.put hi (hfit.2 1)
  have hw₁ : w₁ i = wordData rows := by simpa [w₁] using hrows
  obtain ⟨u, wt, hft, hP, he, hr⟩ := eachRow_accumulate i hi body N cost o
    Control.all (fun _ _ => rfl) Bool.and true Bool.and_assoc
    (by intro a; cases a <;> rfl) test P (fun _ _ _ h => h) hp
    (by
      intro r rs x z hz hP hc
      obtain ⟨u, wt, hf, hp, ha, hr⟩ := step r rs x z hz hP hc
      exact ⟨u, wt, hf, fun j hj => (hp j (by omega)).trans (hP j hj), hp i le_rfl, ha, hr⟩)
    rows v₁ w₁ hfit₁ (hp v₁ w (w 1) (fun _ _ => rfl)) hw₁
  refine ⟨u, wt, hft, hP, by simpa [v₁, fold_and] using he, (hcopy.seq hr).weaken ?_⟩
  have hN₁ := hfit.2 1
  have hNi := hfit.2 i
  have hlen : rows.length ≤ N := (wordData_length rows).trans (hrows ▸ hN₁)
  have hmul := Nat.mul_le_mul_left (cost + 2 * N + 5) hlen
  unfold quantCost
  omega

end CDU2Machine

namespace CDU2Atoms

def splitM (rows : List (List Bool)) (m : List Bool) : Bool :=
  rows.all fun s => rows.all fun t => rows.any fun c => (cmpM m s t c true false).1

def hitM (rows : List (List Bool)) (m : List Bool) : Bool :=
  rows.all fun r => (cmpM m r r r true false).2.1

def widthM (rows : List (List Bool)) (r₀ : List Bool) : Bool :=
  rows.all fun r => (cmpM r₀ r r r true false).2.2

end CDU2Atoms

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

theorem forallQ_run (i : Register) (hi : i ≠ 18) (h1 : (1 : Register) ≠ i)
    (body : Code) (N cost : Nat) (o : List Bool) (Q : Control → Prop)
    (hQ : ∀ v h, Q v → Q {v with head := h})
    (rows : List (List Bool)) (test : List Bool → Bool) (v : Control) (w : Work)
    (hq : Q v) (hfit : Work.Fits N w) (hrows : w 1 = wordData rows)
    (step : ∀ r rs x z, Work.Fits N z → Q x →
      (∀ j : Register, j.val < i.val → z j = w j) → z i = wordData (r :: rs) →
      ∃ u wt, Work.Fits N wt ∧ Q u ∧ (∀ j : Register, j.val ≤ i.val → wt j = z j) ∧
        u.all = (x.all && test r) ∧
        Bounded body (pack x z o) (pack u wt o) cost) :
    ∃ u wt, Work.Fits N wt ∧ Q u ∧ (∀ j : Register, j.val < i.val → wt j = w j) ∧
      u.all = (v.all && rows.all test) ∧
      Bounded (.seq (copy 1 i) (eachRow i body)) (pack v w o) (pack u wt o)
        (quantCost N cost) := by
  let P := fun (x : Control) (z : Work) => Q x ∧ ∀ j : Register, j.val < i.val → z j = w j
  have hp (x : Control) (z : Work) (xs : List Symbol) (h : P x z) :
      P x (Function.update z i xs) := by
    refine ⟨h.1, fun j hj => ?_⟩
    rw [Function.update_of_ne (by intro he; subst j; omega)]
    exact h.2 j hj
  let v₁ := {v with head := none}
  let w₁ := Function.update w i (w 1)
  have hcopy := copy_run 1 i (by decide) hi h1 v w o hfit.1
  have hfit₁ := hfit.put hi (hfit.2 1)
  have hw₁ : w₁ i = wordData rows := by simpa [w₁] using hrows
  obtain ⟨u, wt, hft, hP, he, hr⟩ := eachRow_accumulate i hi body N cost o
    Control.all (fun _ _ => rfl) Bool.and true Bool.and_assoc
    (by intro a; cases a <;> rfl) test P (fun _ _ h hx => ⟨hQ _ h hx.1, hx.2⟩) hp
    (by
      intro r rs x z hz hP hc
      obtain ⟨u, wt, hf, hq, hp, ha, hr⟩ := step r rs x z hz hP.1 hP.2 hc
      exact ⟨u, wt, hf, ⟨hq, fun j hj => (hp j (by omega)).trans (hP.2 j hj)⟩, hp i le_rfl, ha, hr⟩)
    rows v₁ w₁ hfit₁ (hp v₁ w (w 1) ⟨hQ _ _ hq, fun _ _ => rfl⟩) hw₁
  refine ⟨u, wt, hft, hP.1, hP.2, by simpa [v₁, fold_and] using he, (hcopy.seq hr).weaken ?_⟩
  have hN₁ := hfit.2 1
  have hNi := hfit.2 i
  have hlen : rows.length ≤ N := (wordData_length rows).trans (hrows ▸ hN₁)
  have hmul := Nat.mul_le_mul_left (cost + 2 * N + 5) hlen
  unfold quantCost
  omega

def cand : Code := .seq (candidate4 5 10 11 12) (set fun v => {v with found := v.found || v.good})

def search : Code :=
  .seq (set fun v => {v with found := false}) (.seq (copy 1 12) (eachRow 12 cand))

def innerAll : Code := .seq search (set fun v => {v with all := v.all && v.found})

def outerBody : Code := .seq (copy 1 11) (eachRow 11 innerAll)

def splitTest : Code := .seq (copy 1 10) (eachRow 10 outerBody)

theorem search_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (m s t : List Bool) (rows ms ss ts : List (List Bool))
    (hrows : w 1 = wordData rows) (hm : w 5 = wordData (m :: ms))
    (hs : w 10 = wordData (s :: ss)) (ht : w 11 = wordData (t :: ts)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 12 → wt j = w j) ∧
      u.all = v.all ∧ u.found = rows.any (fun c => (cmpM m s t c true false).1) ∧
      Bounded search (pack v w o) (pack u wt o) (50 * (N + 1)^2) := by
  let v₀ := { v with found := false }
  let v₁ := { v₀ with head := none }
  let w₁ := Function.update w 12 (w 1)
  have hcopy := copy_run 1 12 (by decide) (by decide) (by decide) v₀ w o hw.1
  have hw₁ := hw.put (i := 12) (by decide) (hw.2 1)
  let P := fun (u : Control) (wt : Work) => (∀ j : Register, j.val < 12 → wt j = w j) ∧ u.all = v.all
  have hpres : ∀ (xs : List Symbol) (wt : Work) (j : Register), j.val < 12 →
      Function.update wt 12 xs j = wt j := by
    intro xs wt j hj
    apply Function.update_of_ne
    intro he
    subst j
    simp at hj
  have hp : P v₁ w₁ := ⟨fun j hj => hpres _ _ j hj, rfl⟩
  obtain ⟨u, wt, hfit, ⟨hframe, hall⟩, hf, hr⟩ := eachRow_accumulate 12 (by decide)
    cand N (30 * (N + 1) + 1) o Control.found (fun _ _ => rfl) Bool.or false Bool.or_assoc
    (by intro a; cases a <;> rfl) (fun c => (cmpM m s t c true false).1) P
    (fun _ _ _ h => h) (fun _ _ _ h => ⟨fun j hj => (hpres _ _ j hj).trans (h.1 j hj), h.2⟩)
    (by
      intro r rs x z hz hp hc
      obtain ⟨u, wt, ht, hf, hk, hg, hr⟩ := candidate4_run 5 10 11 12 (by decide) (by decide)
        (by decide) (by decide) N x z o hz m s t r ms ss ts rs
        ((hp.1 5 (by decide)).trans hm) ((hp.1 10 (by decide)).trans hs)
        ((hp.1 11 (by decide)).trans ht) hc
      have hg1 : u.good = (cmpM m s t r true false).1 := by rw [← hg]
      refine ⟨{u with found := u.found || u.good}, wt, ht,
        ⟨fun j hj => (hf j (by omega)).trans (hp.1 j hj), hk.1.trans hp.2⟩,
        hf 12 (by decide), ?_, hr.seq (set_run _ u wt o)⟩
      simp [hk.2.1, hg1])
    rows v₁ w₁ hw₁ hp (by simpa [w₁] using hrows)
  refine ⟨u, wt, hfit, hframe, hall, by simpa [v₁, v₀, fold_or] using hf, ?_⟩
  have h₁ := hw.2 1
  have h₄ := hw.2 12
  have hn : rows.length ≤ N := (wordData_length rows).trans (hrows ▸ h₁)
  refine ((set_run _ v w o).seq (hcopy.seq hr)).weaken ?_
  have hmul := Nat.mul_le_mul_left (30 * (N + 1) + 1 + 2 * N + 5) hn
  nlinarith

theorem innerAll_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (m s t : List Bool) (rows ms ss ts : List (List Bool))
    (hrows : w 1 = wordData rows) (hm : w 5 = wordData (m :: ms))
    (hs : w 10 = wordData (s :: ss)) (ht : w 11 = wordData (t :: ts)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 12 → wt j = w j) ∧
      u.all = (v.all && rows.any (fun c => (cmpM m s t c true false).1)) ∧
      Bounded innerAll (pack v w o) (pack u wt o) (50 * (N + 1)^2 + 1) := by
  obtain ⟨u, wt, ht, hp, he, hf, hr⟩ := search_run N v w o hw m s t rows ms ss ts hrows hm hs ht
  exact ⟨{u with all := u.all && u.found}, wt, ht, hp, by simp [he, hf], hr.seq (set_run _ u wt o)⟩

def splitCost (N : Nat) : Nat := quantCost N (quantCost N (50 * (N + 1)^2 + 1))

theorem splitTest_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (m : List Bool) (rows ms : List (List Bool))
    (hrows : w 1 = wordData rows) (hm : w 5 = wordData (m :: ms)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 10 → wt j = w j) ∧
      u.all = (v.all && splitM rows m) ∧
      Bounded splitTest (pack v w o) (pack u wt o) (splitCost N) := by
  obtain ⟨u, wt, hfit, _, hframe, he, hr⟩ :=
    forallQ_run 10 (by decide) (by decide) outerBody N _ o (fun _ => True) (fun _ _ _ => trivial)
      rows _ v w trivial hw hrows (by
      intro s ss x z hz _ hp hc
      obtain ⟨u, wt, hfit, _, hframe, he, hr⟩ :=
        forallQ_run 11 (by decide) (by decide) innerAll N _ o (fun _ => True) (fun _ _ _ => trivial)
          rows _ x z trivial hz ((hp 1 (by decide)).trans hrows) (by
          intro t ts y q hq _ hp' hc'
          obtain ⟨u, wt, hfit, hframe, he, hr⟩ := innerAll_run N y q o hq m s t rows ms ss ts
            (((hp' 1 (by decide)).trans (hp 1 (by decide))).trans hrows)
            (((hp' 5 (by decide)).trans (hp 5 (by decide))).trans hm)
            ((hp' 10 (by decide)).trans hc) hc'
          exact ⟨u, wt, hfit, trivial, fun j hj => hframe j (by omega), he, hr⟩)
      exact ⟨u, wt, hfit, trivial, fun j hj => hframe j (by omega), he, hr⟩)
  exact ⟨u, wt, hfit, hframe, by rw [he]; rfl, hr⟩

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

def hitBody : Code := .seq (candidate4 5 10 10 10) (set fun v => {v with all := v.all && v.hit})

def hitTest : Code := .seq (copy 1 10) (eachRow 10 hitBody)

def widthBody : Code := .seq (candidate4 8 10 10 10) (set fun v => {v with all := v.all && v.same})

def widthTest : Code := .seq (copy 1 10) (eachRow 10 widthBody)

def loopCost (N : Nat) : Nat := quantCost N (30 * (N + 1) + 1)

theorem hitTest_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (m : List Bool) (rows ms : List (List Bool))
    (hrows : w 1 = wordData rows) (hm : w 5 = wordData (m :: ms)) :
    ∃ u wt, Work.Fits N wt ∧ u.c1 = v.c1 ∧ u.c2 = v.c2 ∧
      (∀ j : Register, j.val < 10 → wt j = w j) ∧
      u.all = (v.all && hitM rows m) ∧
      Bounded hitTest (pack v w o) (pack u wt o) (loopCost N) := by
  obtain ⟨u, wt, hfit, hq, hframe, he, hr⟩ :=
    forallQ_run 10 (by decide) (by decide) hitBody N _ o (fun u => u.c1 = v.c1 ∧ u.c2 = v.c2)
      (fun _ _ h => h) rows (fun r => (cmpM m r r r true false).2.1) v w ⟨rfl, rfl⟩ hw hrows (by
      intro r rs x z hz hq hp hc
      obtain ⟨u, wt, hf, hfr, hk, hg, hr⟩ := candidate4_run 5 10 10 10 (by decide) (by decide)
        (by decide) (by decide) N x z o hz m r r r ms rs rs rs
        ((hp 5 (by decide)).trans hm) hc hc hc
      have hg1 : u.hit = (cmpM m r r r true false).2.1 := by rw [← hg]
      refine ⟨{u with all := u.all && u.hit}, wt, hf, ⟨hk.2.2.1.trans hq.1, hk.2.2.2.trans hq.2⟩,
        fun j hj => hfr j (by omega), ?_, hr.seq (set_run _ u wt o)⟩
      simp [hk.1, hg1])
  exact ⟨u, wt, hfit, hq.1, hq.2, hframe, by rw [he]; rfl, hr⟩

theorem widthTest_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (r₀ : List Bool) (rows rs₀ : List (List Bool))
    (hrows : w 1 = wordData rows) (hm : w 8 = wordData (r₀ :: rs₀)) :
    ∃ u wt, Work.Fits N wt ∧
      (∀ j : Register, j.val < 10 → wt j = w j) ∧
      u.all = (v.all && widthM rows r₀) ∧
      Bounded widthTest (pack v w o) (pack u wt o) (loopCost N) := by
  obtain ⟨u, wt, hfit, _, hframe, he, hr⟩ :=
    forallQ_run 10 (by decide) (by decide) widthBody N _ o (fun _ => True)
      (fun _ _ _ => trivial) rows (fun r => (cmpM r₀ r r r true false).2.2) v w trivial hw hrows (by
      intro r rs x z hz _ hp hc
      obtain ⟨u, wt, hf, hfr, hk, hg, hr⟩ := candidate4_run 8 10 10 10 (by decide) (by decide)
        (by decide) (by decide) N x z o hz r₀ r r r rs₀ rs rs rs
        ((hp 8 (by decide)).trans hm) hc hc hc
      have hg1 : u.same = (cmpM r₀ r r r true false).2.2 := by rw [← hg]
      refine ⟨{u with all := u.all && u.same}, wt, hf, trivial,
        fun j hj => hfr j (by omega), ?_, hr.seq (set_run _ u wt o)⟩
      simp [hk.1, hg1])
  exact ⟨u, wt, hfit, hframe, by rw [he]; rfl, hr⟩

def pushC (i : Register) (x : Symbol) : Code := .atom (.push (some (some i)) (fun _ => x) .halt)

theorem pushC_run (i : Register) (x : Symbol) (v : Control) (w : Work) (o : List Bool) :
    Bounded (pushC i x) (pack v w o) (pack v (Function.update w i (x :: w i)) o) 1 := by
  apply Bounded.atom_eq
  simp only [pushC, effect, stepAux, update_pack, pack_work]
  rfl

def moveExt (src dst : Register) : Code :=
  .seq (transfer src [17] isBit) (.seq (clear src) (.seq (pushC dst (.inl none))
    (.seq (pushC dst (.inl (some false))) (transfer 17 [dst] Option.isSome))))

theorem moveExt_run (src dst : Register) (hs : src ≠ 17) (hd : dst ≠ 17) (hsd : src ≠ dst)
    (v : Control) (w : Work) (o : List Bool) (x : List Bool) (rest : List Symbol)
    (hw : w src = data x ++ Sum.inl none :: rest) (h17 : w 17 = []) :
    Bounded (moveExt src dst) (pack v w o)
      (pack { v with head := none } (Function.update (Function.update w src [])
        dst (data (x ++ [false]) ++ Sum.inl none :: w dst)) o)
      (4 * x.length + 2 * rest.length + 12) := by
  have h₁ := transfer_run src [17] isBit (by simp) (by simpa using hs) v w o (data x)
    (Sum.inl none :: rest) hw
    (by intro y hy; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; rfl) rfl
  let w₁ := transferred src [17] (Sum.inl none :: rest) (data x).reverse w
  have e17 : w₁ 17 = (data x).reverse := by simp [w₁, transferred, Ne.symm hs, h17]
  have esrc : w₁ src = Sum.inl none :: rest := by simp [w₁, transferred]
  have edst : w₁ dst = w dst := by simp [w₁, transferred, Ne.symm hsd, hd]
  have h₂ := clear_run src { v with head := some (Sum.inl none) } w₁ o
  let w₂ := Function.update w₁ src []
  have h₃ := pushC_run dst (Sum.inl none) { v with head := none } w₂ o
  let w₃ := Function.update w₂ dst (Sum.inl none :: w₂ dst)
  have h₄ := pushC_run dst (Sum.inl (some false)) { v with head := none } w₃ o
  let w₄ := Function.update w₃ dst (Sum.inl (some false) :: w₃ dst)
  have e4 : w₄ 17 = (data x).reverse := by
    simp [w₄, w₃, w₂, Function.update_of_ne (Ne.symm hd), Function.update_of_ne (Ne.symm hs), e17]
  have h₅ := transfer_run 17 [dst] Option.isSome (by simp) (by simpa using Ne.symm hd)
    { v with head := none } w₄ o (data x).reverse [] (by simpa using e4) (by simp) rfl
  have hout : transferred 17 [dst] [] (data x).reverse.reverse w₄ =
      Function.update (Function.update w src []) dst (data (x ++ [false]) ++ Sum.inl none :: w dst) := by
    funext j
    by_cases j17 : j = 17
    · subst j
      simp [transferred, Function.update_of_ne (Ne.symm hd), Function.update_of_ne (Ne.symm hs), h17, hd]
    by_cases jd : j = dst
    · subst j
      simp [transferred, w₄, w₃, w₂, Function.update_of_ne (Ne.symm hsd), edst, data, hd]
    by_cases js : j = src
    · subst j
      simp [transferred, w₄, w₃, w₂, j17, jd]
    simp [transferred, w₄, w₃, w₂, w₁, j17, jd, js, Function.update_of_ne jd, Function.update_of_ne js]
  rw [hout] at h₅
  have hlen : (w₁ src).length = rest.length + 1 := by simp [esrc]
  refine (h₁.seq (h₂.seq (h₃.seq (h₄.seq h₅)))).weaken ?_
  simp [data, hlen]
  omega

def orSym (v : Control) : Symbol :=
  match v.head, v.a with
  | some (.inl (some x)), some (.inl (some y)) => .inl (some (x || y))
  | _, _ => .inl none

def bothBits (v : Control) : Bool :=
  match v.head, v.a with
  | some (.inl (some _)), some (.inl (some _)) => true
  | _, _ => false

def readTwo (q : Act) : Act := probe 4 (.peek (some (some 19)) (fun v h => {v with a := h}) q)

def pushOr : Code := .atom (.push (some (some 17)) orSym .halt)

def orStep : Code :=
  .seq pushOr (.seq (.atom (pop 4 .halt)) (.seq (.atom (pop 19 .halt)) (.atom (readTwo .halt))))

theorem pushOr_run (v : Control) (w : Work) (o : List Bool) :
    Bounded pushOr (pack v w o) (pack v (Function.update w 17 (orSym v :: w 17)) o) 1 := by
  apply Bounded.atom_eq
  simp only [pushOr, effect, stepAux, update_pack, pack_work]
  rfl

theorem readTwo_run (v : Control) (w : Work) (o : List Bool) :
    Bounded (.atom (readTwo .halt)) (pack v w o)
      (pack { v with head := (w 4).head?, a := (w 19).head? } w o) 1 :=
  Bounded.atom_eq rfl

def orLoop : Code := .seq (.atom (readTwo .halt)) (.loop bothBits orStep)

def orInto : Code :=
  .seq (copy 5 19) (.seq orLoop (.seq (transfer 17 [4] Option.isSome) (clear 19)))

theorem orLoop_go (g m : List Bool) (x4 x19 acc : List Symbol)
    (v : Control) (w : Work) (o : List Bool) (hl : g.length = m.length)
    (h4 : w 4 = data g ++ Sum.inl none :: x4) (h19 : w 19 = data m ++ Sum.inl none :: x19)
    (h17 : w 17 = acc) :
    Bounded (.loop bothBits orStep)
      (pack { v with head := (w 4).head?, a := (w 19).head? } w o)
      (pack { v with head := some (Sum.inl none), a := some (Sum.inl none) }
        (Function.update (Function.update (Function.update w 4 (Sum.inl none :: x4))
          19 (Sum.inl none :: x19)) 17 ((data (orB g m)).reverse ++ acc)) o)
      (5 * g.length + 1) := by
  induction g generalizing m w acc with
  | nil =>
      cases m with
      | cons _ _ => simp at hl
      | nil =>
          have he : Function.update (Function.update (Function.update w 4 (Sum.inl none :: x4))
              19 (Sum.inl none :: x19)) 17 ((data (orB [] [])).reverse ++ acc) = w := by
            funext j
            by_cases a : j = 17
            · subst j; simp [h17, orB, data]
            by_cases b : j = 19
            · subst j; simp [h19, data]
            by_cases c : j = 4
            · subst j; simp [h4, data]
            simp [Function.update_apply, a, b, c]
          rw [he]
          have hv : { v with head := (w 4).head?, a := (w 19).head? } =
              { v with head := some (Sum.inl none), a := some (Sum.inl none) } := by
            simp [h4, h19, data]
          rw [hv]
          exact Bounded.done (by rfl)
  | cons x gs ih =>
      cases m with
      | nil => simp at hl
      | cons y ms =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
          let w₁ := Function.update (Function.update (Function.update w 17
            (Sum.inl (some (x || y)) :: w 17)) 4 (data gs ++ Sum.inl none :: x4))
            19 (data ms ++ Sum.inl none :: x19)
          have e4 : w₁ 4 = data gs ++ Sum.inl none :: x4 := by simp [w₁]
          have e19 : w₁ 19 = data ms ++ Sum.inl none :: x19 := by simp [w₁]
          have e17 : w₁ 17 = Sum.inl (some (x || y)) :: acc := by simp [w₁, h17]
          have hrec := ih (m := ms) (w := w₁) (acc := _) hl e4 e19 e17
          have hstep : Bounded orStep (pack { v with head := (w 4).head?, a := (w 19).head? } w o)
              (pack { v with head := (w₁ 4).head?, a := (w₁ 19).head? } w₁ o) 4 := by
            let v₀ : Control := { v with head := (w 4).head?, a := (w 19).head? }
            have hs : orSym v₀ = Sum.inl (some (x || y)) := by simp [v₀, orSym, h4, h19, data]
            have k₁ := pushOr_run v₀ w o
            rw [hs] at k₁
            let z₁ := Function.update w 17 (Sum.inl (some (x || y)) :: w 17)
            have k₂ := pop_run 4 v₀ z₁ o
            let z₂ := Function.update z₁ 4 (z₁ 4).tail
            have k₃ := pop_run 19 v₀ z₂ o
            let z₃ := Function.update z₂ 19 (z₂ 19).tail
            have hz : z₃ = w₁ := by
              funext j
              by_cases a : j = 19
              · subst j; simp [z₃, z₂, z₁, w₁, h19, data]
              by_cases b : j = 4
              · subst j; simp [z₃, z₂, z₁, w₁, h4, data]
              by_cases c : j = 17
              · subst j; simp [z₃, z₂, z₁, w₁]
              simp [z₃, z₂, z₁, w₁, Function.update_apply, a, b, c]
            have k₃' : Bounded (.atom (pop 19 .halt)) (pack v₀ z₂ o) (pack v₀ w₁ o) 1 := by
              rw [← hz]; exact k₃
            exact k₁.seq (k₂.seq (k₃'.seq (readTwo_run v₀ w₁ o)))
          have hg : bothBits { v with head := (w 4).head?, a := (w 19).head? } = true := by
            simp [bothBits, h4, h19, data]
          have hout : Function.update (Function.update (Function.update w₁ 4 (Sum.inl none :: x4))
              19 (Sum.inl none :: x19)) 17 ((data (orB gs ms)).reverse ++ Sum.inl (some (x || y)) :: acc) =
              Function.update (Function.update (Function.update w 4 (Sum.inl none :: x4))
              19 (Sum.inl none :: x19)) 17 ((data (orB (x :: gs) (y :: ms))).reverse ++ acc) := by
            funext j
            by_cases a : j = 17
            · subst j; simp [orB, data]
            by_cases b : j = 19
            · subst j; simp
            by_cases c : j = 4
            · subst j; simp
            simp [w₁, Function.update_apply, a, b, c]
          rw [hout] at hrec
          exact (Bounded.more hg hstep hrec).weaken (by simp; omega)

theorem orInto_run (g m : List Bool) (ms : List (List Bool))
    (v : Control) (w : Work) (o : List Bool) (hl : g.length = m.length)
    (h4 : w 4 = data g ++ [Sum.inl none]) (h5 : w 5 = wordData (m :: ms))
    (h17 : w 17 = []) (h18 : w 18 = []) :
    Bounded orInto (pack v w o)
      (pack { v with head := none, a := some (Sum.inl none) }
        (Function.update (Function.update w 4 (data (orB g m) ++ [Sum.inl none])) 19 []) o)
      (2 * (w 19).length + 20 * (w 5).length + 20) := by
  have h₁ := copy_run 5 19 (by decide) (by decide) (by decide) v w o h18
  let w₁ := Function.update w 19 (w 5)
  have e19 : w₁ 19 = data m ++ Sum.inl none :: wordData ms := by simp [w₁, h5, wordData_cons]
  have e4 : w₁ 4 = data g ++ Sum.inl none :: [] := by simp [w₁, h4]
  have e17 : w₁ 17 = [] := by simp [w₁, h17]
  have h₂ := orLoop_go g m [] (wordData ms) [] { v with head := none } w₁ o hl e4 e19 e17
  have hread : Bounded (.atom (readTwo .halt)) (pack { v with head := none } w₁ o)
      (pack { { v with head := none } with head := (w₁ 4).head?, a := (w₁ 19).head? } w₁ o) 1 :=
    Bounded.atom_eq rfl
  let w₂ := Function.update (Function.update (Function.update w₁ 4 (Sum.inl none :: []))
          19 (Sum.inl none :: wordData ms)) 17 ((data (orB g m)).reverse ++ [])
  let v₂ : Control := { v with head := some (Sum.inl none), a := some (Sum.inl none) }
  have h₃ := transfer_run 17 [4] Option.isSome (by simp) (by decide) v₂ w₂ o
    (data (orB g m)).reverse [] (by simp [w₂]) (by simp) rfl
  let w₃ := transferred 17 [4] [] (data (orB g m)).reverse.reverse w₂
  have h₄ := clear_run 19 { v₂ with head := none } w₃ o
  have hout : Function.update w₃ 19 [] =
      Function.update (Function.update w 4 (data (orB g m) ++ [Sum.inl none])) 19 [] := by
    funext j
    by_cases a : j = 19
    · subst j; simp
    by_cases b : j = 17
    · subst j; simp [w₃, w₂, transferred, h17]
    by_cases c : j = 4
    · subst j; simp [w₃, w₂, transferred, w₁]
    simp [w₃, w₂, w₁, transferred, Function.update_apply, a, b, c]
  rw [hout] at h₄
  have hv : { v₂ with head := none } = { v with head := none, a := some (Sum.inl none) } := rfl
  rw [hv] at h₄
  have hL : (w₃ 19).length ≤ (w 5).length := by
    simp [w₃, w₂, transferred, h5, wordData_cons, data]
  have hor : (data (orB g m)).length = g.length := by simp [data, length_orB g m hl]
  have hg5 : g.length + 1 ≤ (w 5).length := by
    rw [h5, wordData_cons]; simp [data, hl]
  refine (h₁.seq ((hread.seq h₂).seq (h₃.seq h₄))).weaken ?_
  simp only [List.length_reverse]
  omega

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

def keepAtom : Code := .seq (clear 17) (.seq (copy 5 19) (moveExt 19 3))

def mergeAtom : Code := .seq (clear 17) orInto

def atomBody : Code :=
  .seq (set fun v => {v with all := true}) (.seq splitTest (.branch Control.all keepAtom mergeAtom))

def atomCost (N : Nat) : Nat := 1 + (splitCost N + (1 + 30 * (N + 1)))

theorem atomBody_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (m g : List Bool) (rows ms Bs : List (List Bool))
    (hrows : w 1 = wordData rows) (hm : w 5 = wordData (m :: ms))
    (h3 : w 3 = wordData Bs) (h4 : w 4 = data g ++ [Sum.inl none]) (hl : g.length = m.length)
    (hB : (wordData ((m ++ [false]) :: Bs)).length ≤ N) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 10 → j ≠ 3 → j ≠ 4 → wt j = w j) ∧
      wt 3 = wordData (if splitM rows m then (m ++ [false]) :: Bs else Bs) ∧
      wt 4 = data (if splitM rows m then g else orB g m) ++ [Sum.inl none] ∧
      Bounded atomBody (pack v w o) (pack u wt o) (atomCost N) := by
  let v₁ := {v with all := true}
  obtain ⟨u, z, hz, hfr, hall, hsplit⟩ := splitTest_run N v₁ w o hw m rows ms hrows hm
  have z1 : z 1 = w 1 := hfr 1 (by decide)
  have z3 : z 3 = w 3 := hfr 3 (by decide)
  have z4 : z 4 = w 4 := hfr 4 (by decide)
  have z5 : z 5 = w 5 := hfr 5 (by decide)
  have hmN : (wordData (m :: ms)).length ≤ N := hm ▸ hw.2 5
  have hml : m.length + 1 ≤ N := by
    rw [wordData_cons] at hmN; simp [data] at hmN; omega
  by_cases hs : splitM rows m = true
  · have hu : u.all = true := by simp [hall, v₁, hs]
    -- keep the atom
    have k₁ := clear_run 17 u z o
    let z₁ := Function.update z 17 []
    have k₂ := copy_run 5 19 (by decide) (by decide) (by decide) {u with head := none} z₁ o
      (by simp [z₁, hz.1])
    let z₂ := Function.update z₁ 19 (z₁ 5)
    have e19 : z₂ 19 = data m ++ Sum.inl none :: wordData ms := by
      simp [z₂, z₁, z5, hm, wordData_cons]
    have e17 : z₂ 17 = [] := by simp [z₂, z₁]
    have k₃ := moveExt_run 19 3 (by decide) (by decide) (by decide) {u with head := none} z₂ o
      m (wordData ms) e19 e17
    let z₃ := Function.update (Function.update z₂ 19 []) 3
      (data (m ++ [false]) ++ Sum.inl none :: z₂ 3)
    have e3 : z₃ 3 = wordData ((m ++ [false]) :: Bs) := by
      simp [z₃, z₂, z₁, z3, h3, wordData_cons]
    refine ⟨{u with head := none}, z₃, ?_, ?_, by simp [hs, e3], ?_, ?_⟩
    · refine ⟨by simp [z₃, z₂, z₁, hz.1], fun j => ?_⟩
      by_cases a : j = 3
      · subst j; rw [e3]; exact hB
      by_cases b : j = 19
      · subst j; simp [z₃]
      by_cases c : j = 17
      · subst j; simp [z₃, z₂, z₁]
      simp only [z₃, z₂, z₁, Function.update_of_ne a, Function.update_of_ne b,
        Function.update_of_ne c]
      exact hz.2 j
    · intro j hj a b
      have c : j ≠ 19 := by intro he; subst he; simp at hj
      have d : j ≠ 17 := by intro he; subst he; simp at hj
      simp only [z₃, z₂, z₁, Function.update_of_ne a, Function.update_of_ne c,
        Function.update_of_ne d]
      exact hfr j hj
    · simp [z₃, z₂, z₁, z4, h4, hs]
    · have hk := (k₁.seq (k₂.seq k₃))
      have hb := Bounded.left (p := keepAtom) (q := mergeAtom) (s := pack u z o) hu hk
      refine ((set_run _ v w o).seq (hsplit.seq hb)).weaken ?_
      have a1 := hz.2 17
      have a2 := hz.2 19
      have a3 := hz.2 5
      have a4 : (z₁ 19).length ≤ N := by simpa [z₁] using a2
      have a5 : (z₁ 5).length ≤ N := by simpa [z₁] using a3
      have hms : (wordData ms).length ≤ N := by
        rw [wordData_cons] at hmN; simp at hmN; omega
      unfold atomCost
      omega
  · have hs' : splitM rows m = false := by simpa using hs
    have hu : u.all = false := by simp [hall, v₁, hs']
    have k₁ := clear_run 17 u z o
    let z₁ := Function.update z 17 []
    have k₂ := orInto_run g m ms {u with head := none} z₁ o hl
      (by simp [z₁, z4, h4]) (by simp [z₁, z5, hm]) (by simp [z₁]) (by simp [z₁, hz.1])
    let z₂ := Function.update (Function.update z₁ 4 (data (orB g m) ++ [Sum.inl none])) 19 []
    refine ⟨{ {u with head := none} with head := none, a := some (Sum.inl none) }, z₂, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨by simp [z₂, z₁, hz.1], fun j => ?_⟩
      by_cases a : j = 4
      · subst j
        have h4N := hw.2 4
        rw [h4] at h4N
        simp [z₂, data, length_orB g m hl] at h4N ⊢
        omega
      by_cases b : j = 19
      · subst j; simp [z₂]
      by_cases c : j = 17
      · subst j; simp [z₂, z₁]
      simp only [z₂, z₁, Function.update_of_ne a, Function.update_of_ne b,
        Function.update_of_ne c]
      exact hz.2 j
    · intro j hj a b
      have c : j ≠ 19 := by intro he; subst he; simp at hj
      have d : j ≠ 17 := by intro he; subst he; simp at hj
      simp only [z₂, z₁, Function.update_of_ne b, Function.update_of_ne c,
        Function.update_of_ne d]
      exact hfr j hj
    · simp [z₂, z₁, z3, h3, hs']
    · simp [z₂, hs']
    · have hk := k₁.seq k₂
      have hb := Bounded.right (p := keepAtom) (q := mergeAtom) (s := pack u z o) hu hk
      refine ((set_run _ v w o).seq (hsplit.seq hb)).weaken ?_
      have a2 := hz.2 19
      have a3 := hz.2 5
      have a4 : (z₁ 19).length ≤ N := by simpa [z₁] using a2
      have a5 : (z₁ 5).length ≤ N := by simpa [z₁] using a3
      have a1 := hz.2 17
      unfold atomCost
      omega

end CDU2Machine

namespace CDU2Atoms

def stageF (rows : List (List Bool)) (p : List (List Bool) × List Bool) :
    List (List Bool) × List Bool :=
  (((p.1.filter fun m => !splitM rows m).foldl orB p.2 ++ [false]) ::
     (p.1.filter (splitM rows)).reverse.map (· ++ [false]), false :: p.2)

def stF (rows : List (List Bool)) (k : Nat) : List (List Bool) × List Bool :=
  (stageF rows)^[k] ([], [true])

def sizeW (l : List (List Bool)) : Nat := (l.map fun r => r.length + 1).sum

theorem sizeW_ext (l : List (List Bool)) :
    sizeW (l.map (· ++ [false])) = (l.map fun r => r.length + 2).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [sizeW, List.map_cons, List.sum_cons] at *
      rw [ih]
      simp

theorem sizeW_cons (a : List Bool) (l : List (List Bool)) :
    sizeW (a :: l) = a.length + 1 + sizeW l := by
  simp [sizeW]

theorem sizeW_reverse (l : List (List Bool)) : sizeW l.reverse = sizeW l := by
  simp [sizeW, List.map_reverse, List.sum_reverse]

theorem sum_filter_le {α : Type*} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      by_cases h : p a <;> simp [List.filter_cons, h] <;> omega

end CDU2Atoms

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

theorem wordData_length_eq (l : List (List Bool)) : (wordData l).length = sizeW l := by
  induction l with
  | nil => rfl
  | cons r rs ih =>
      rw [wordData_cons]
      simp [sizeW, data, ih] at *
      omega

theorem atomLoop_run (N : Nat) (o : List Bool) (rows L : List (List Bool)) (u₀ : List Bool)
    (hL : ∀ m ∈ L, m.length = u₀.length)
    (hsize : sizeW (L.map (· ++ [false])) ≤ N)
    (v : Control) (w : Work) (hw : Work.Fits N w)
    (hrows : w 1 = wordData rows) (h5 : w 5 = wordData L)
    (h3 : w 3 = []) (h4 : w 4 = data u₀ ++ [Sum.inl none]) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 10 → j ≠ 3 → j ≠ 4 → j ≠ 5 → wt j = w j) ∧
      wt 3 = wordData ((L.filter (splitM rows)).reverse.map (· ++ [false])) ∧
      wt 4 = data ((L.filter fun m => !splitM rows m).foldl orB u₀) ++ [Sum.inl none] ∧
      Bounded (eachRow 5 atomBody) (pack v w o) (pack u wt o)
        ((atomCost N + 2 * N + 5) * L.length + 2) := by
  let I := fun (rest : List (List Bool)) (_ : Control) (z : Work) =>
    Work.Fits N z ∧ (∀ j : Register, j.val < 10 → j ≠ 3 → j ≠ 4 → j ≠ 5 → z j = w j) ∧
    ∃ pre, L = pre ++ rest ∧
      z 3 = wordData ((pre.filter (splitM rows)).reverse.map (· ++ [false])) ∧
      z 4 = data ((pre.filter fun m => !splitM rows m).foldl orB u₀) ++ [Sum.inl none]
  have hlen : ∀ r ∈ L, r.length ≤ N := by
    intro r hr
    exact (row_mem_length L r hr).trans (by rw [← h5]; exact hw.2 5)
  obtain ⟨u, wt, _, ⟨hfit, hfr, pre, hpre, e3, e4⟩, hr⟩ :=
    eachRow_run 5 atomBody N (atomCost N) o I (fun _ _ _ _ h => h)
    (by
      intro r rs x z hz hI
      obtain ⟨hf, hfr, pre, hpre, z3, z4⟩ := hI
      have hrL : r ∈ L := by rw [hpre]; simp
      have hfl := (foldl_orB u₀.length (pre.filter fun m => !splitM rows m)
        (fun e he => hL e (by rw [hpre]; exact List.mem_append_left _ (List.mem_filter.mp he).1))
        u₀ rfl).1
      have hB : (wordData ((r ++ [false]) ::
          (pre.filter (splitM rows)).reverse.map (· ++ [false]))).length ≤ N := by
        rw [wordData_length_eq, sizeW_cons, List.map_reverse, sizeW_reverse, sizeW_ext]
        have hs2 := hsize
        rw [sizeW_ext, hpre] at hs2
        have h1 := sum_filter_le pre (splitM rows) (fun r => r.length + 2)
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.length_append, List.length_cons, List.length_nil] at hs2 ⊢
        omega
      obtain ⟨u', wt, hft, hfr', e3, e4, hrun⟩ := atomBody_run N x z o hf r
        ((pre.filter fun m => !splitM rows m).foldl orB u₀) rows rs
        ((pre.filter (splitM rows)).reverse.map (· ++ [false]))
        ((hfr 1 (by decide) (by decide) (by decide) (by decide)).trans hrows) hz z3 z4
        (hfl.trans (hL r hrL).symm) hB
      refine ⟨u', wt, hfr' 5 (by decide) (by decide) (by decide), hrun, ?_, ?_, pre ++ [r], ?_, ?_, ?_⟩
      · have hsz : (wordData rs).length ≤ N := by
          have := hf.2 5
          rw [hz, wordData_cons] at this
          simp at this
          omega
        exact hft.put (by decide) hsz
      · intro j hj a b c
        rw [Function.update_of_ne c]
        exact (hfr' j hj a b).trans (hfr j hj a b c)
      · rw [hpre]; simp
      · rw [Function.update_of_ne (by decide), e3]
        by_cases hs : splitM rows r = true <;> simp [hs, List.filter_append]
      · rw [Function.update_of_ne (by decide), e4]
        by_cases hs : splitM rows r = true <;> simp [hs, List.filter_append])
    L v w h5 ⟨hw, fun _ _ _ _ _ => rfl, [], by simp, by simp [h3, wordData, encodeRows], by simp [h4]⟩ hlen
  rw [List.append_nil] at hpre
  subst hpre
  exact ⟨u, wt, hfit, hfr, e3, e4, hr⟩

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

def stage : Code :=
  .seq (copy 6 4) (.seq (clear 3) (.seq (copy 2 5) (.seq (eachRow 5 atomBody)
    (.seq (clear 17) (.seq (moveExt 4 3) (.seq (copy 3 2) (pushC 6 (.inl (some false)))))))))

def stageCost (N : Nat) : Nat := (atomCost N + 2 * N + 5) * N + 40 * (N + 1)

theorem stage_run (N : Nat) (o : List Bool) (rows L : List (List Bool)) (u₀ : List Bool)
    (hL : ∀ m ∈ L, m.length = u₀.length)
    (hsize : sizeW (L.map (· ++ [false])) ≤ N) (hsize' : sizeW (stageF rows (L, u₀)).1 ≤ N)
    (hu : u₀.length + 2 ≤ N)
    (v : Control) (w : Work) (hw : Work.Fits N w)
    (hrows : w 1 = wordData rows) (h2 : w 2 = wordData L)
    (h6 : w 6 = data u₀ ++ [Sum.inl none]) :
    ∃ u wt, Work.Fits N wt ∧
      (∀ j : Register, j.val < 10 → j ≠ 2 → j ≠ 3 → j ≠ 4 → j ≠ 5 → j ≠ 6 → wt j = w j) ∧
      wt 2 = wordData (stageF rows (L, u₀)).1 ∧
      wt 6 = data (stageF rows (L, u₀)).2 ++ [Sum.inl none] ∧
      Bounded stage (pack v w o) (pack u wt o) (stageCost N) := by
  have k₁ := copy_run 6 4 (by decide) (by decide) (by decide) v w o hw.1
  let w₁ := Function.update w 4 (w 6)
  have f₁ : Work.Fits N w₁ := hw.put (by decide) (hw.2 6)
  have k₂ := clear_run 3 {v with head := none} w₁ o
  let w₂ := Function.update w₁ 3 []
  have f₂ : Work.Fits N w₂ := f₁.put (by decide) (by simp)
  have k₃ := copy_run 2 5 (by decide) (by decide) (by decide) {v with head := none} w₂ o f₂.1
  let w₃ := Function.update w₂ 5 (w₂ 2)
  have f₃ : Work.Fits N w₃ := f₂.put (by decide) (f₂.2 2)
  obtain ⟨u₄, w₄, f₄, fr₄, e3, e4, k₄⟩ := atomLoop_run N o rows L u₀ hL hsize
    {v with head := none} w₃ f₃ (by simp [w₃, w₂, w₁, hrows]) (by simp [w₃, w₂, w₁, h2])
    (by simp [w₃, w₂]) (by simp [w₃, w₂, w₁, h6])
  have k₅ := clear_run 17 u₄ w₄ o
  let w₅ := Function.update w₄ 17 []
  have f₅ : Work.Fits N w₅ := f₄.put (by decide) (by simp)
  let G := (L.filter fun m => !splitM rows m).foldl orB u₀
  have k₆ := moveExt_run 4 3 (by decide) (by decide) (by decide) {u₄ with head := none} w₅ o G []
    (by simp [w₅, e4, G]) (by simp [w₅])
  let w₆ := Function.update (Function.update w₅ 4 []) 3 (data (G ++ [false]) ++ Sum.inl none :: w₅ 3)
  have e6 : w₆ 3 = wordData (stageF rows (L, u₀)).1 := by
    simp [w₆, w₅, e3, stageF, wordData_cons, G]
  have f₆ : Work.Fits N w₆ := by
    refine (f₅.put (i := 4) (by decide) (by simp)).put (by decide) ?_
    rw [show data (G ++ [false]) ++ Sum.inl none :: w₅ 3 = w₆ 3 by simp [w₆], e6,
      wordData_length_eq]
    exact hsize'
  have k₇ := copy_run 3 2 (by decide) (by decide) (by decide) {u₄ with head := none} w₆ o f₆.1
  let w₇ := Function.update w₆ 2 (w₆ 3)
  have f₇ : Work.Fits N w₇ := f₆.put (by decide) (f₆.2 3)
  have k₈ := pushC_run 6 (Sum.inl (some false)) {u₄ with head := none} w₇ o
  let w₈ := Function.update w₇ 6 (Sum.inl (some false) :: w₇ 6)
  have e86 : w₈ 6 = data (stageF rows (L, u₀)).2 ++ [Sum.inl none] := by
    have : w₄ 6 = w 6 := by
      rw [fr₄ 6 (by decide) (by decide) (by decide) (by decide)]
      simp [w₃, w₂, w₁]
    simp [w₈, w₇, w₆, w₅, this, h6, stageF, data]
  refine ⟨{u₄ with head := none}, w₈, ?_, ?_, ?_, e86, ?_⟩
  · refine f₇.put (by decide) ?_
    rw [show Sum.inl (some false) :: w₇ 6 = w₈ 6 by simp [w₈], e86]
    simp [stageF, data]
    omega
  · intro j hj a b c d e
    have f : j ≠ 17 := by intro he; subst he; simp at hj
    simp only [w₈, w₇, w₆, w₅, Function.update_of_ne a, Function.update_of_ne b,
      Function.update_of_ne c, Function.update_of_ne e, Function.update_of_ne f]
    rw [fr₄ j hj b c d]
    simp [w₃, w₂, w₁, Function.update_of_ne b, Function.update_of_ne c, Function.update_of_ne d]
  · simp [w₈, w₇, e6]
  · have hLN : L.length ≤ N := (wordData_length L).trans (h2 ▸ hw.2 2)
    have a1 := hw.2 4
    have a2 := f₁.2 3
    have a3 := f₂.2 5
    have a4 := f₂.2 2
    have a5 := f₄.2 17
    have a6 := f₅.2 3
    have a7 := f₆.2 2
    have a8 := f₆.2 3
    have a9 := hw.2 6
    have hG : (data G).length ≤ N := by
      have := f₄.2 4
      rw [e4] at this
      simp only [data, List.length_append, List.length_map, List.length_singleton] at this ⊢
      exact Nat.le_of_succ_le this
    have hmul := Nat.mul_le_mul_left (atomCost N + 2 * N + 5) hLN
    refine (k₁.seq (k₂.seq (k₃.seq (k₄.seq (k₅.seq (k₆.seq (k₇.seq k₈))))))).weaken ?_
    simp only [data, List.length_map] at hG ⊢
    unfold stageCost
    simp only [List.length_nil]
    generalize (atomCost N + 2 * N + 5) * L.length = P at hmul ⊢
    generalize (atomCost N + 2 * N + 5) * N = Q at hmul ⊢
    omega

end CDU2Machine

namespace CDU2Atoms

theorem stF_succ (rows : List (List Bool)) (k : Nat) :
    stF rows (k + 1) = stageF rows (stF rows k) := by
  simp [stF, Function.iterate_succ_apply']

theorem stF_len (rows : List (List Bool)) (k : Nat) :
    (stF rows k).2.length = k + 1 ∧ (∀ m ∈ (stF rows k).1, m.length = k + 1) ∧
      (stF rows k).1.length ≤ k := by
  induction k with
  | zero => simp [stF]
  | succ k ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [stF_succ]
      have hf := (foldl_orB (k + 1) ((stF rows k).1.filter fun m => !splitM rows m)
        (fun e he => h2 e (List.mem_filter.mp he).1) (stF rows k).2 h1).1
      refine ⟨by simp [stageF, h1], ?_, ?_⟩
      · intro m hm
        simp only [stageF, List.mem_cons, List.mem_map, List.mem_reverse, List.mem_filter] at hm
        rcases hm with rfl | ⟨a, ⟨ha, _⟩, rfl⟩
        · simp [hf]
        · simp [h2 a ha]
      · simp only [stageF, List.length_cons, List.length_map, List.length_reverse]
        have := List.length_filter_le (splitM rows) (stF rows k).1
        omega

def SizeOK (rows : List (List Bool)) (N i : Nat) : Prop :=
  sizeW ((stF rows i).1.map (· ++ [false])) ≤ N ∧ sizeW (stF rows (i + 1)).1 ≤ N ∧
    (stF rows i).2.length + 2 ≤ N

end CDU2Atoms

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

def isBitHead (v : Control) : Bool := isBit v.head

def stageBody : Code := .seq stage (.seq (.atom (pop 7 .halt)) (.atom (probe 7 .halt)))

def stages : Code := .seq (.atom (probe 7 .halt)) (.loop isBitHead stageBody)

theorem stages_go (N : Nat) (o : List Bool) (rows : List (List Bool)) (rest : List Symbol)
    (d : List Bool) (j : Nat) (hS : ∀ i, j ≤ i → i < j + d.length → SizeOK rows N i)
    (v : Control) (w : Work) (hw : Work.Fits N w)
    (hrows : w 1 = wordData rows) (h7 : w 7 = data d ++ Sum.inl none :: rest)
    (hv : v.head = (w 7).head?)
    (h2 : w 2 = wordData (stF rows j).1)
    (h6 : w 6 = data (stF rows j).2 ++ [Sum.inl none]) :
    ∃ u wt, Work.Fits N wt ∧
      (∀ i : Register, i.val < 10 → i.val < 2 ∨ 7 < i.val → wt i = w i) ∧
      wt 2 = wordData (stF rows (j + d.length)).1 ∧
      Bounded (.loop isBitHead stageBody) (pack v w o) (pack u wt o)
        ((stageCost N + 3) * d.length + 1) := by
  induction d generalizing j v w with
  | nil =>
      refine ⟨v, w, hw, fun _ _ _ => rfl, by simpa using h2, ?_⟩
      apply Bounded.done
      change isBit v.head = false
      rw [hv, h7]
      rfl
  | cons b d ih =>
      obtain ⟨s1, s2, s3⟩ := hS j le_rfl (by simp)
      obtain ⟨l1, l2, _⟩ := stF_len rows j
      obtain ⟨u₁, w₁, f₁, fr₁, e2, e6, k₁⟩ := stage_run N o rows (stF rows j).1 (stF rows j).2
        (fun m hm => (l2 m hm).trans l1.symm) s1 (by rw [← stF_succ]; exact s2) s3
        v w hw hrows h2 h6
      have w17 : w₁ 7 = w 7 := fr₁ 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have w11 : w₁ 1 = w 1 := fr₁ 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have k₂ := pop_run 7 u₁ w₁ o
      let w₂ := Function.update w₁ 7 (w₁ 7).tail
      have k₃ := probe_run 7 u₁ w₂ o
      have e7 : w₂ 7 = data d ++ Sum.inl none :: rest := by simp [w₂, w17, h7, data]
      have f₂ : Work.Fits N w₂ := f₁.put (by decide) (by
        have := f₁.2 7
        rw [List.length_tail]
        omega)
      obtain ⟨u, wt, ft, frt, et, kt⟩ := ih (j + 1) (by
          intro i hi hi'
          exact hS i (by omega) (by simp; omega))
        {u₁ with head := (w₂ 7).head?} w₂ f₂ (by simp [w₂, w11, hrows]) e7 rfl
        (by simp [w₂, e2, stF_succ]) (by simp [w₂, e6, stF_succ])
      refine ⟨u, wt, ft, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1] using et, ?_⟩
      · intro i hi hi'
        rw [frt i hi hi']
        have a : i ≠ 7 := by intro he; subst he; simp at hi'
        simp only [w₂, Function.update_of_ne a]
        exact fr₁ i hi (by intro he; subst he; simp at hi') (by intro he; subst he; simp at hi')
          (by intro he; subst he; simp at hi') (by intro he; subst he; simp at hi')
          (by intro he; subst he; simp at hi')
      · have hg : isBitHead v = true := by
          change isBit v.head = true
          rw [hv, h7]
          rfl
        exact (Bounded.more (s := pack v w o) hg (k₁.seq (k₂.seq k₃)) kt).weaken (by
          simp only [List.length_cons, Nat.mul_succ]
          omega)

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms

def cnt (p : Bool × Bool) (b : Bool) : Bool × Bool := (p.1 || b, p.2 || (p.1 && b))

def finalBody : Code :=
  .seq (set fun v => {v with all := true})
    (.seq hitTest (set fun v => {v with c2 := v.c2 || (v.c1 && v.all), c1 := v.c1 || v.all}))

def final : Code :=
  .seq (set fun v => {v with c1 := false, c2 := false})
    (.seq (copy 2 5) (.seq (eachRow 5 finalBody) (set fun v => {v with all := v.c2})))

def finalCost (N : Nat) : Nat := (loopCost N + 2 + 2 * N + 5) * N + 6 * N + 10

theorem final_run (N : Nat) (o : List Bool) (rows L : List (List Bool))
    (v : Control) (w : Work) (hw : Work.Fits N w)
    (hrows : w 1 = wordData rows) (h2 : w 2 = wordData L) :
    ∃ u wt, Work.Fits N wt ∧ u.all = ((L.map (hitM rows)).foldl cnt (false, false)).2 ∧
      Bounded final (pack v w o) (pack u wt o) (finalCost N) := by
  let v₀ := {v with c1 := false, c2 := false}
  have k₁ := copy_run 2 5 (by decide) (by decide) (by decide) v₀ w o hw.1
  let w₁ := Function.update w 5 (w 2)
  have f₁ : Work.Fits N w₁ := hw.put (by decide) (hw.2 2)
  let I := fun (rest : List (List Bool)) (x : Control) (z : Work) =>
    Work.Fits N z ∧ z 1 = w 1 ∧
      (rest.map (hitM rows)).foldl cnt (x.c1, x.c2) = (L.map (hitM rows)).foldl cnt (false, false)
  obtain ⟨u, wt, _, ⟨ft, _, he⟩, kr⟩ := eachRow_run 5 finalBody N
    (loopCost N + 2) o I (fun _ _ _ _ h => h)
    (by
      intro r rs x z hz hI
      obtain ⟨hf, h1, hfold⟩ := hI
      obtain ⟨u, wt, ft, hc1, hc2, fr, ha, kr⟩ := hitTest_run N {x with all := true} z o hf r rows rs
        (h1.trans hrows) hz
      refine ⟨{u with c2 := u.c2 || (u.c1 && u.all), c1 := u.c1 || u.all}, wt, fr 5 (by decide),
        ((set_run _ x z o).seq (kr.seq (set_run _ u wt o))).weaken (by omega), ?_, ?_, ?_⟩
      · have hsz : (wordData rs).length ≤ N := by
          have := hf.2 5
          rw [hz, wordData_cons] at this
          simp at this
          omega
        exact ft.put (by decide) hsz
      · rw [Function.update_of_ne (by decide), fr 1 (by decide), h1]
      · rw [← hfold]
        simp only [List.map_cons, List.foldl_cons]
        congr 1
        simp [cnt, hc1, hc2, ha])
    L {v₀ with head := none} w₁ (by simp [w₁, h2]) ⟨f₁, by simp [w₁], by simp [v₀]⟩
    (fun r hr => (row_mem_length L r hr).trans (h2 ▸ hw.2 2))
  refine ⟨{u with all := u.c2}, wt, ft, by rw [← he]; rfl, ?_⟩
  have hLN : L.length ≤ N := (wordData_length L).trans (h2 ▸ hw.2 2)
  have hmul := Nat.mul_le_mul_left (loopCost N + 2 + 2 * N + 5) hLN
  have a1 := hw.2 5
  have a2 := hw.2 2
  refine ((set_run _ v w o).seq (k₁.seq (kr.seq (set_run _ u wt o)))).weaken ?_
  unfold finalCost
  generalize (loopCost N + 2 + 2 * N + 5) * L.length = P at hmul ⊢
  generalize (loopCost N + 2 + 2 * N + 5) * N = Q at hmul ⊢
  omega

def isWord : Option Symbol → Bool
  | some (.inl _) => true
  | _ => false

def rawHead (v : Control) (h : Option (Option Bool)) : Control := {v with head := h.map Sum.inl}

def ingestStep : Act :=
  .pop (some none) (fun v _ => v) (.push (some (some 9)) (fun v => v.head.getD (.inl none))
    (.peek (some none) rawHead .halt))

def ingest : Code :=
  .seq (.atom (.peek (some none) rawHead .halt))
    (.loop (fun v => v.head.isSome) (.atom ingestStep))

def preparation : Code :=
  .seq ingest
    (.seq (.atom (probe 9 .halt))
      (.seq (set fun v => {v with all := isDelimiter v.head})
        (transfer 9 [1] Option.isSome)))

def clearAll : List Register → Code
  | [] => .atom (.push none (fun v => v.all) (.load (fun _ => initial) .halt))
  | i :: is => .seq (clear i) (clearAll is)


def core : Code :=
  .seq (copy 1 7) (.seq (pushC 6 (.inl none)) (.seq (pushC 6 (.inl (some true))) (.seq stages final)))

def afterNonempty : Code := .seq (copy 1 8) (.seq widthTest (.branch Control.all core (set id)))

def topBody : Code :=
  .seq (.atom (probe 1 .halt))
    (.seq (set fun v => {v with all := v.head.isSome}) (.branch Control.all afterNonempty (set id)))

def verifier : Code :=
  .seq preparation
    (.seq (.branch Control.all topBody (set id))
      (clearAll (List.ofFn (fun j : Register => j))))

def preparedWork (word : List (Option Bool)) : Work :=
  fun j => if j = 1 then word.map Sum.inl else []

theorem prepared_fits (word : List (Option Bool)) :
    Work.Fits word.length (preparedWork word) := by
  refine ⟨rfl, ?_⟩
  intro j
  unfold preparedWork
  split <;> simp

theorem delimiter_last (word : List (Option Bool)) :
    isDelimiter ((word.map (Sum.inl (β := Bool))).reverse.head?) = (word.getLast? == some none) := by
  rw [List.head?_reverse, List.getLast?_map]
  cases h : word.getLast? with
  | none => rfl
  | some b => cases b <;> rfl

theorem ingestStep_run (v : Control) (w : Work) (o : List Bool) (x : Option Bool)
    (xs : List (Option Bool)) :
    Bounded (.atom ingestStep) (packR {v with head := some (Sum.inl x)} w o (x :: xs))
      (packR {v with head := xs.head?.map Sum.inl} (Function.update w 9 (Sum.inl x :: w 9)) o xs) 1 := by
  apply Bounded.atom_eq
  refine Prod.ext rfl ?_
  funext k
  rcases k with _ | _ | j
  · rfl
  · rfl
  · by_cases h : j = 9
    · subst j
      rfl
    · change Function.update (Function.update (packR {v with head := some (Sum.inl x)} w o (x :: xs)).2
          (some none) xs) (some (some 9)) (Sum.inl x :: w 9) (some (some j)) = _
      rw [Function.update_of_ne (show (some (some j) : Slot) ≠ some (some 9) by simpa using h),
        Function.update_of_ne (show (some (some j) : Slot) ≠ some none by simp)]
      simp [packR, Function.update_of_ne h]

theorem ingest_go (o : List Bool) (xs : List (Option Bool)) (v : Control) (w : Work) :
    Bounded (.loop (fun v => v.head.isSome) (.atom ingestStep))
      (packR {v with head := xs.head?.map Sum.inl} w o xs)
      (pack {v with head := none} (Function.update w 9 ((xs.map Sum.inl).reverse ++ w 9)) o)
      (2 * xs.length + 1) := by
  induction xs generalizing w with
  | nil =>
      have he : Function.update w 9 ((([] : List (Option Bool)).map Sum.inl).reverse ++ w 9) = w := by
        funext j; by_cases h : j = 9 <;> simp [Function.update_apply, h]
      rw [he]
      exact Bounded.done rfl
  | cons x xs ih =>
      have h₁ := ingestStep_run v w o x xs
      have h₂ := ih (Function.update w 9 (Sum.inl x :: w 9))
      have he : Function.update (Function.update w 9 (Sum.inl x :: w 9)) 9
          ((xs.map Sum.inl).reverse ++ Function.update w 9 (Sum.inl x :: w 9) 9) =
          Function.update w 9 (((x :: xs).map Sum.inl).reverse ++ w 9) := by
        funext j; by_cases h : j = 9 <;> simp [Function.update_apply, h]
      rw [he] at h₂
      exact (Bounded.more (s := packR {v with head := (x :: xs).head?.map Sum.inl} w o (x :: xs))
        rfl h₁ h₂).weaken (by simp; omega)

theorem preparation_run (word : List (Option Bool)) :
    Bounded preparation (packR initial (fun _ => []) [] word)
      (pack {initial with all := word.getLast? == some none} (preparedWork word) [])
      (4 * word.length + 6) := by
  let front : List Symbol := word.map Sum.inl
  have h₀ : Bounded (.atom (.peek (some none) rawHead .halt)) (packR initial (fun _ => []) [] word)
      (packR {initial with head := word.head?.map Sum.inl} (fun _ => []) [] word) 1 :=
    Bounded.atom_eq rfl
  have h₁ := ingest_go [] word initial (fun _ => [])
  let w₁ : Work := Function.update (fun _ => []) 9 ((word.map Sum.inl).reverse ++ [])
  let v₁ : Control := {initial with head := none}
  have h₂ := probe_run 9 v₁ w₁ []
  let v₂ := {v₁ with head := (w₁ 9).head?}
  let v₃ := {v₂ with all := isDelimiter v₂.head}
  have h₃ := set_run (fun v => {v with all := isDelimiter v.head}) v₂ w₁ []
  have hscratch : w₁ 9 = front.reverse := by simp [w₁, front]
  have h₄ := transfer_run 9 [1] Option.isSome (by decide) (by decide) v₃ w₁ [] front.reverse []
    (by simpa using hscratch) (by simp) rfl
  have hout : transferred 9 [1] [] front.reverse.reverse w₁ = preparedWork word := by
    funext j
    rcases eq_or_ne j 9 with rfl | h9
    · simp [transferred, preparedWork]
    rcases eq_or_ne j 1 with rfl | h1
    · simp [w₁, transferred, preparedWork, front]
    simp [transferred, preparedWork, h9, h1, w₁]
  have hv : {v₃ with head := ([] : List Symbol).head?} =
      {initial with all := word.getLast? == some none} := by
    change {initial with all := isDelimiter (w₁ 9).head?} = _
    rw [hscratch, delimiter_last]
  rw [hout, hv] at h₄
  exact ((h₀.seq h₁).seq (h₂.seq (h₃.seq h₄))).weaken (by simp [front]; omega)

def erase (is : List Register) (w : Work) : Work :=
  fun j => if j ∈ is then [] else w j

theorem clearAll_run (is : List Register) (N : Nat)
    (v : Control) (w : Work) (o : List Bool) (hw : ∀ j, (w j).length ≤ N) :
    Bounded (clearAll is) (pack v w o) (pack initial (erase is w) (v.all :: o))
      ((2 * N + 2) * is.length + 1) := by
  induction is generalizing v w with
  | nil =>
      have he : erase [] w = w := by funext j; simp [erase]
      rw [he]
      apply Bounded.atom_eq
      change (initial, Function.update (pack v w o).2 (none : Slot) (v.all :: o)) =
        pack initial w (v.all :: o)
      refine Prod.ext rfl ?_
      funext k
      rcases k with _ | _ | j
      · simp [pack, packR]
      · simp [pack, packR]
      · change Function.update (pack v w o).2 (none : Slot) (v.all :: o) (some (some j)) = w j
        simp only [Function.update_of_ne (show (some (some j) : Slot) ≠ none by simp), pack_work]
  | cons i is ih =>
      let ws := Function.update w i []
      have hh : ∀ j, (ws j).length ≤ N := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [ws]
        · simpa [ws, Function.update_of_ne hj] using hw j
      have he : erase is ws = erase (i :: is) w := by
        funext j
        by_cases h : j = i <;> by_cases hm : j ∈ is <;>
          simp [erase, ws, Function.update_apply, h, hm]
      have hr := ih {v with head := none} ws hh
      rw [he] at hr
      refine ((clear_run i v w o).seq hr).weaken ?_
      have hi := hw i
      simp only [List.length_cons, Nat.mul_succ]
      omega

def checkCost (N : Nat) : Nat := quantCost N (quantCost N (50 * (N + 1)^2 + 1))

end CDU2Machine

namespace CDU2Atoms

open OMA.S_mo_107830_c2

def decideF (word : List (Option Bool)) : Bool :=
  let rows := incidenceRows word
  (word.getLast? == some none) && (!rows.isEmpty && (widthM rows (rows.headD []) &&
    (((stF rows (rows.headD []).length).1.map (hitM rows)).foldl CDU2Machine.cnt (false, false)).2))

theorem sizeW_const (l : List (List Bool)) (c : Nat) (h : ∀ m ∈ l, m.length = c) :
    sizeW l = l.length * (c + 1) := by
  induction l with
  | nil => simp [sizeW]
  | cons a l ih =>
      rw [sizeW_cons, ih (fun m hm => h m (List.mem_cons_of_mem _ hm)), h a (by simp)]
      simp only [List.length_cons]
      ring

theorem sizeOK_of (rows : List (List Bool)) (n i : Nat) (hi : i + 1 ≤ n) :
    SizeOK rows ((n + 3) ^ 2) i := by
  obtain ⟨a1, a2, a3⟩ := stF_len rows i
  obtain ⟨b1, b2, b3⟩ := stF_len rows (i + 1)
  have e1 : sizeW ((stF rows i).1.map (· ++ [false])) = (stF rows i).1.length * (i + 3) := by
    rw [sizeW_const _ (i + 2)]
    · simp
    · intro m hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
      simp [a2 x hx]
  have e2 : sizeW (stF rows (i + 1)).1 = (stF rows (i + 1)).1.length * (i + 3) :=
    sizeW_const _ (i + 2) b2
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    have := Nat.mul_le_mul_right (i + 3) a3
    nlinarith
  · rw [e2]
    have := Nat.mul_le_mul_right (i + 3) b3
    nlinarith
  · rw [a1]
    nlinarith

end CDU2Atoms

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms OMA.S_mo_107830_c2

theorem Work.Fits.mono {N N' : Nat} {w : Work} (h : Work.Fits N w) (hN : N ≤ N') :
    Work.Fits N' w := ⟨h.1, fun j => (h.2 j).trans hN⟩

def coreCost (N : Nat) : Nat := 6 * N + 6 + (1 + (1 + ((1 + ((stageCost N + 3) * N + 1)) + finalCost N)))

def afterCost (N : Nat) : Nat := 6 * N + 6 + (loopCost N + (1 + coreCost N))

def topCost (N : Nat) : Nat := 1 + (1 + (1 + afterCost N))

def verifierCost (N : Nat) : Nat := (4 * N + 6) + ((1 + topCost N) + ((2 * N + 2) * 20 + 1))

theorem core_run (N : Nat) (o : List Bool) (rows : List (List Bool)) (n : Nat)
    (hN : N = (n + 3) ^ 2) (r₀ : List Bool) (rs : List (List Bool)) (hr : rows = r₀ :: rs)
    (hn : r₀.length ≤ n)
    (v : Control) (w : Work) (hw : Work.Fits N w)
    (hrows : w 1 = wordData rows) (h2 : w 2 = []) (h6 : w 6 = []) :
    ∃ u wt, Work.Fits N wt ∧
      u.all = (((stF rows r₀.length).1.map (hitM rows)).foldl cnt (false, false)).2 ∧
      Bounded core (pack v w o) (pack u wt o) (coreCost N) := by
  have N9 : 9 ≤ N := by rw [hN]; nlinarith
  have k₁ := copy_run 1 7 (by decide) (by decide) (by decide) v w o hw.1
  let w₁ := Function.update w 7 (w 1)
  have f₁ : Work.Fits N w₁ := hw.put (by decide) (hw.2 1)
  have k₂ := pushC_run 6 (Sum.inl none) {v with head := none} w₁ o
  let w₂ := Function.update w₁ 6 (Sum.inl none :: w₁ 6)
  have k₃ := pushC_run 6 (Sum.inl (some true)) {v with head := none} w₂ o
  let w₃ := Function.update w₂ 6 (Sum.inl (some true) :: w₂ 6)
  have e6 : w₃ 6 = data (stF rows 0).2 ++ [Sum.inl none] := by
    simp [w₃, w₂, w₁, h6, stF, data]
  have f₃ : Work.Fits N w₃ := by
    refine ⟨by simp [w₃, w₂, w₁, hw.1], fun j => ?_⟩
    by_cases a : j = 6
    · subst j; rw [e6]; simp [stF, data]; omega
    · simp only [w₃, w₂, Function.update_of_ne a]; exact f₁.2 j
  have e7 : w₃ 7 = data r₀ ++ Sum.inl none :: wordData rs := by
    simp [w₃, w₂, w₁, hrows, hr, wordData_cons]
  have k₄ := probe_run 7 {v with head := none} w₃ o
  obtain ⟨u₅, w₅, f₅, fr₅, e₅, k₅⟩ := stages_go N o rows (wordData rs) r₀ 0
    (fun i _ hi => hN ▸ sizeOK_of rows n i (by omega))
    {{v with head := none} with head := (w₃ 7).head?} w₃ f₃ (by simp [w₃, w₂, w₁, hrows]) e7 rfl
    (by simp [w₃, w₂, w₁, h2, stF, wordData, encodeRows]) e6
  have h51 : w₅ 1 = wordData rows := by
    rw [fr₅ 1 (by decide) (by decide)]; simp [w₃, w₂, w₁, hrows]
  obtain ⟨u₆, w₆, f₆, e₆, k₆⟩ := final_run N o rows (stF rows r₀.length).1 u₅ w₅ f₅ h51
    (by simpa using e₅)
  refine ⟨u₆, w₆, f₆, e₆, ?_⟩
  have hsn : r₀.length ≤ N := by rw [hN]; nlinarith
  have hst : Bounded stages (pack {v with head := none} w₃ o) (pack u₅ w₅ o)
      (1 + ((stageCost N + 3) * r₀.length + 1)) := k₄.seq k₅
  have hmul := Nat.mul_le_mul_left (stageCost N + 3) hsn
  refine (k₁.seq (k₂.seq (k₃.seq (hst.seq k₆)))).weaken ?_
  have a1 := hw.2 7
  have a2 := hw.2 1
  unfold coreCost
  generalize (stageCost N + 3) * r₀.length = P at hmul ⊢
  generalize (stageCost N + 3) * N = Q at hmul ⊢
  omega

end CDU2Machine

namespace CDU2Machine

open Turing.TM2 Prog CDU2Certificate CDU2Atoms OMA.S_mo_107830_c2

theorem topBody_run (word : List (Option Bool)) (N : Nat)
    (hN : N = (word.length + 3) ^ 2)
    (hlast : word.getLast? = some none) (v : Control) :
    ∃ u wt, Work.Fits N wt ∧ u.all = decideF word ∧
      Bounded topBody (pack v (preparedWork word) []) (pack u wt []) (topCost N) := by
  let w := preparedWork word
  have hfit : Work.Fits N w := (prepared_fits word).mono (by
    rw [hN]; nlinarith [Nat.zero_le word.length])
  have hw1 : w 1 = wordData (incidenceRows word) :=
    congrArg (List.map (Sum.inl (β := Bool))) (encode_incidenceRows hlast)
  have k₁ := probe_run 1 v w []
  let v₁ := {v with head := (w 1).head?}
  have k₂ := set_run (fun v => {v with all := v.head.isSome}) v₁ w []
  let v₂ := {v₁ with all := v₁.head.isSome}
  have hwN : ∀ j : Register, j ≠ 0 → j ≠ 1 → w j = [] := by
    intro j a b; simp [w, preparedWork, a, b]
  rcases hr : incidenceRows word with _ | ⟨r₀, rs⟩
  · have hv : v₂.all = false := by simp [v₂, v₁, hw1, hr, wordData, encodeRows]
    refine ⟨v₂, w, hfit, by simp [hv, decideF, hr], ?_⟩
    exact (k₁.seq (k₂.seq (Bounded.right (p := afterNonempty) hv (set_run id v₂ w [])))).weaken
      (by unfold topCost afterCost; omega)
  · have hv : v₂.all = true := by
      simp only [v₂, v₁, hw1, hr]
      exact wordData_cons_nonempty r₀ rs
    have hrows : w 1 = wordData (r₀ :: rs) := hw1.trans (by rw [hr])
    have k₃ := copy_run 1 8 (by decide) (by decide) (by decide) v₂ w [] hfit.1
    let w₃ := Function.update w 8 (w 1)
    have f₃ : Work.Fits N w₃ := hfit.put (by decide) (hfit.2 1)
    obtain ⟨u₄, w₄, f₄, fr₄, e₄, k₄⟩ := widthTest_run N {v₂ with head := none} w₃ [] f₃ r₀
      (r₀ :: rs) rs (by simp [w₃, hrows]) (by simp [w₃, hrows])
    have hn : r₀.length ≤ word.length := by
      have h := row_length_bound (rows := r₀ :: rs) (row := r₀) (by simp)
      rw [← hr, ← encode_incidenceRows hlast] at h
      omega
    by_cases hwd : widthM (r₀ :: rs) r₀ = true
    · have hu : u₄.all = true := by rw [e₄]; simp only [hwd, Bool.and_true]; exact hv
      obtain ⟨u₅, w₅, f₅, e₅, k₅⟩ := core_run N [] (r₀ :: rs) word.length hN r₀ rs rfl hn
        u₄ w₄ f₄ (by rw [fr₄ 1 (by decide)]; simp [w₃, hrows])
        (by rw [fr₄ 2 (by decide)]; simp [w₃, hwN 2 (by decide) (by decide)])
        (by rw [fr₄ 6 (by decide)]; simp [w₃, hwN 6 (by decide) (by decide)])
      refine ⟨u₅, w₅, f₅, ?_, ?_⟩
      · rw [e₅]
        simp [decideF, hr, hlast, hwd]
      · have kb := Bounded.left (p := core) (q := set id) (s := pack u₄ w₄ []) hu k₅
        have ka : Bounded afterNonempty (pack v₂ w []) (pack u₅ w₅ []) (afterCost N) := by
          refine (k₃.seq (k₄.seq kb)).weaken ?_
          have a1 := hfit.2 8
          have a2 := hfit.2 1
          unfold afterCost
          omega
        exact (k₁.seq (k₂.seq (Bounded.left (p := afterNonempty) (q := set id) hv ka))).weaken
          (by unfold topCost; omega)
    · have hwd' : widthM (r₀ :: rs) r₀ = false := by simpa using hwd
      have hu : u₄.all = false := by rw [e₄]; simp only [hwd', Bool.and_false]
      refine ⟨u₄, w₄, f₄, ?_, ?_⟩
      · rw [hu]
        simp [decideF, hr, hwd']
      · have kb := Bounded.right (p := core) (q := set id) (s := pack u₄ w₄ []) hu (set_run id u₄ w₄ [])
        have ka : Bounded afterNonempty (pack v₂ w []) (pack u₄ w₄ []) (afterCost N) := by
          refine (k₃.seq (k₄.seq kb)).weaken ?_
          have a1 := hfit.2 8
          have a2 := hfit.2 1
          unfold afterCost coreCost
          omega
        exact (k₁.seq (k₂.seq (Bounded.left (p := afterNonempty) (q := set id) hv ka))).weaken
          (by unfold topCost; omega)

theorem verifier_run (word : List (Option Bool)) :
    Bounded verifier (packR initial (fun _ => []) [] word)
      (pack initial (fun _ => []) [decideF word])
      (verifierCost ((word.length + 3) ^ 2)) := by
  obtain ⟨N, hN⟩ : ∃ N, N = (word.length + 3) ^ 2 := ⟨_, rfl⟩
  rw [← hN]
  let w := preparedWork word
  let v := {initial with all := word.getLast? == some none}
  have hfit : Work.Fits N w := (prepared_fits word).mono (by
    rw [hN]; nlinarith [Nat.zero_le word.length])
  have hclear (u : Control) (wt : Work) (ht : Work.Fits N wt) :
      Bounded (clearAll (List.ofFn (fun j : Register => j))) (pack u wt [])
        (pack initial (fun _ => []) [u.all]) ((2 * N + 2) * 20 + 1) := by
    have he : erase (List.ofFn (fun j : Register => j)) wt = fun _ => [] := by
      funext j
      have hmem : j ∈ List.ofFn (fun j : Register => j) := List.mem_ofFn.mpr ⟨j, rfl⟩
      exact if_pos hmem
    simpa only [he, List.length_ofFn] using
      clearAll_run (List.ofFn (fun j : Register => j)) N u wt [] ht.2
  have hmiddle : ∃ u wt, Work.Fits N wt ∧ u.all = decideF word ∧
      Bounded (.branch Control.all topBody (set id)) (pack v w []) (pack u wt [])
        (1 + topCost N) := by
    by_cases hlast : word.getLast? = some none
    · have hvalid : v.all = true := by simp [v, hlast]
      obtain ⟨u, wt, ht, he, hr⟩ := topBody_run word N hN hlast v
      exact ⟨u, wt, ht, he, Bounded.left (s := pack v w []) hvalid hr⟩
    · have hb : (word.getLast? == some none) = false := by simpa using hlast
      have he : decideF word = false := by simp [decideF, hb]
      exact ⟨v, w, hfit, hb.trans he.symm,
        (Bounded.right (s := pack v w []) hb (set_run id v w [])).weaken (by unfold topCost; omega)⟩
  obtain ⟨u, wt, ht, he, hm⟩ := hmiddle
  have hc := hclear u wt ht
  rw [he] at hc
  refine ((preparation_run word).seq (hm.seq hc)).weaken ?_
  unfold verifierCost
  have : word.length ≤ N := by rw [hN]; nlinarith [Nat.zero_le word.length]
  omega

end CDU2Machine

namespace CDU2Machine

open Turing Turing.TM2 Prog CDU2Certificate CDU2Atoms Polynomial

noncomputable def quantP (N cost : Polynomial ℕ) : Polynomial ℕ :=
  6 * (N + 1) + ((cost + 2 * N + 5) * N + 2)

noncomputable def splitP (N : Polynomial ℕ) : Polynomial ℕ :=
  quantP N (quantP N (50 * (N + 1) ^ 2 + 1))

noncomputable def loopP (N : Polynomial ℕ) : Polynomial ℕ := quantP N (30 * (N + 1) + 1)

noncomputable def atomP (N : Polynomial ℕ) : Polynomial ℕ := 1 + (splitP N + (1 + 30 * (N + 1)))

noncomputable def stageP (N : Polynomial ℕ) : Polynomial ℕ :=
  (atomP N + 2 * N + 5) * N + 40 * (N + 1)

noncomputable def finalP (N : Polynomial ℕ) : Polynomial ℕ :=
  (loopP N + 2 + 2 * N + 5) * N + 6 * N + 10

noncomputable def coreP (N : Polynomial ℕ) : Polynomial ℕ :=
  6 * N + 6 + (1 + (1 + ((1 + ((stageP N + 3) * N + 1)) + finalP N)))

noncomputable def afterP (N : Polynomial ℕ) : Polynomial ℕ := 6 * N + 6 + (loopP N + (1 + coreP N))

noncomputable def topP (N : Polynomial ℕ) : Polynomial ℕ := 1 + (1 + (1 + afterP N))

noncomputable def verifierP (N : Polynomial ℕ) : Polynomial ℕ :=
  (4 * N + 6) + ((1 + topP N) + ((2 * N + 2) * 20 + 1))

noncomputable def verifierPolynomial : Polynomial ℕ := verifierP ((X + 3) ^ 2)

theorem verifierPolynomial_eval (n : ℕ) :
    verifierPolynomial.eval n = verifierCost ((n + 3) ^ 2) := by
  simp [verifierPolynomial, verifierP, verifierCost, topP, topCost, afterP, afterCost,
    coreP, coreCost, finalP, finalCost, stageP, stageCost, atomP, atomCost, loopP, loopCost,
    splitP, splitCost, quantP, quantCost]

theorem start_input (word : List (Option Bool)) :
    Prog.input (Γ := alphabet) (some none) initial word = packR initial (fun _ => []) [] word := by
  refine Prod.ext rfl ?_
  funext k
  rcases k with _ | _ | j
  · rfl
  · rfl
  · simp [Prog.input, packR]

theorem end_input (b : Bool) :
    Prog.input (Γ := alphabet) none initial [b] = pack initial (fun _ => []) [b] := by
  refine Prod.ext rfl ?_
  funext k
  rcases k with _ | _ | j <;> rfl

theorem decider_machine : Nonempty (TM2ComputableInPolyTime
    (Computability.encodingList (Option Bool)).encode Computability.encodeBool decideF) := by
  refine ⟨{ tm := verifier.machine (some none) none initial
            inputAlphabet := Equiv.refl (Option Bool)
            outputAlphabet := Equiv.refl Bool
            time := verifierPolynomial
            outputsFun := ?_ }⟩
  intro word
  have key : Prog.Bounded verifier (Prog.input (Γ := alphabet) (some none) initial word)
      (Prog.input (Γ := alphabet) none initial [decideF word])
      (verifierPolynomial.eval word.length) := by
    rw [verifierPolynomial_eval, start_input, end_input]
    exact verifier_run word
  convert CDU2Machine.Prog.realize verifier (some none) none initial word [decideF word] _ key
    using 2
  simp only [Computability.encodingList, Computability.encodeBool, Equiv.refl]
  erw [List.map_id, List.map_id]
  rfl

end CDU2Machine

namespace CDU2Atoms

variable {rows : List (List Bool)}

theorem cmpM_same (m s : List Bool) (g h : Bool) :
    (cmpM m s s s g h).2.2 = true ↔ m.length = s.length := by
  induction m generalizing s g h with
  | nil => cases s <;> simp [cmpM]
  | cons x ms ih =>
      cases s with
      | nil => simp [cmpM]
      | cons y ss => simp [cmpM, ih]

theorem cmpM_good (m s t c : List Bool) (g h : Bool) (hs : m.length ≤ s.length)
    (ht : m.length ≤ t.length) (hc : m.length ≤ c.length) :
    (cmpM m s t c g h).1 = (g && cmpB m s t c) := by
  induction m generalizing s t c g h with
  | nil => cases s <;> simp [cmpM, cmpB, cmpE]
  | cons x ms ih =>
      obtain ⟨y, ss, rfl⟩ := List.exists_cons_of_length_pos (by simp at hs; omega : 0 < s.length)
      obtain ⟨z, ts, rfl⟩ := List.exists_cons_of_length_pos (by simp at ht; omega : 0 < t.length)
      obtain ⟨d, cs, rfl⟩ := List.exists_cons_of_length_pos (by simp at hc; omega : 0 < c.length)
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hs ht hc
      simp only [cmpM, cmpB, cmpE]
      rw [ih ss ts cs _ _ hs ht hc]
      simp [cmpB, Bool.and_assoc]

theorem cmpM_hit (m r : List Bool) (g h : Bool) :
    (cmpM m r r r g h).2.1 = true ↔
      h = true ∨ ∃ i, i < m.length ∧ i < r.length ∧ bit m i = true ∧ bit r i = true := by
  induction m generalizing r g h with
  | nil => cases r <;> simp [cmpM]
  | cons x ms ih =>
      cases r with
      | nil => simp [cmpM]
      | cons y rs =>
          simp only [cmpM]
          rw [ih]
          constructor
          · rintro (hh | ⟨i, a, b, c, d⟩)
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at hh
              rcases hh with hh | ⟨hx, hy⟩
              · exact Or.inl hh
              · exact Or.inr ⟨0, by simp, by simp, by simp [bit, hx], by simp [bit, hy]⟩
            · exact Or.inr ⟨i + 1, by simp; omega, by simp; omega, by simpa [bit] using c,
                by simpa [bit] using d⟩
          · rintro (hh | ⟨i, a, b, c, d⟩)
            · simp [hh]
            · cases i with
              | zero =>
                  left
                  simp [bit] at c d
                  simp [c, d]
              | succ i =>
                  right
                  exact ⟨i, by simp at a; omega, by simp at b; omega, by simpa [bit] using c,
                    by simpa [bit] using d⟩

theorem splitM_eq (m : List Bool) (hw : ∀ r ∈ rows, m.length ≤ r.length) :
    splitM rows m = splitB rows m := by
  have key : ∀ s ∈ rows, ∀ t ∈ rows, ∀ c ∈ rows, (cmpM m s t c true false).1 = cmpB m s t c := by
    intro s hs t ht c hc
    rw [cmpM_good m s t c true false (hw s hs) (hw t ht) (hw c hc)]
    simp
  unfold splitM splitB
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.any_eq_true]
  constructor
  · intro h s hs t ht
    obtain ⟨c, hc, e⟩ := h s hs t ht
    exact ⟨c, hc, (key s hs t ht c hc) ▸ e⟩
  · intro h s hs t ht
    obtain ⟨c, hc, e⟩ := h s hs t ht
    exact ⟨c, hc, (key s hs t ht c hc).symm ▸ e⟩

theorem stF_atoms (w : Nat) (hw : ∀ r ∈ rows, r.length = w) (k : Nat) (hk : k ≤ w) :
    stF rows k = ((atomsB rows k).map (· ++ [false]), List.replicate k false ++ [true]) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [stF_succ, ih (by omega)]
      have hI := inv_atoms (rows := rows) k (fun r hr => by rw [hw r hr]; omega)
      have hs : ∀ m ∈ (atomsB rows k).map (· ++ [false]), splitM rows m = splitB rows m := by
        intro m hm
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
        apply splitM_eq
        intro r hr
        rw [hw r hr, List.length_append, hI.len a ha]
        simp
        omega
      have hf1 : ((atomsB rows k).map (· ++ [false])).filter (splitM rows) =
          ((atomsB rows k).map (· ++ [false])).filter (splitB rows) :=
        List.filter_congr (fun m hm => hs m hm)
      have hf2 : ((atomsB rows k).map (· ++ [false])).filter (fun m => !splitM rows m) =
          ((atomsB rows k).map (· ++ [false])).filter (fun m => !splitB rows m) :=
        List.filter_congr (fun m hm => by rw [hs m hm])
      simp only [stageF, atomsB, stepB, hf1, hf2, List.map_cons]
      simp [List.replicate_succ]

theorem hitM_key (w : Nat) (hw : ∀ r ∈ rows, r.length = w) (m : List Bool) (hm : m.length = w)
    (r : List Bool) (hr : r ∈ rows) :
    (cmpM (m ++ [false]) r r r true false).2.1 = !cmpB m (List.replicate w false) r r := by
  apply Bool.eq_iff_iff.mpr
  rw [cmpM_hit]
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  rw [cmpB_zero m r hm (hw r hr)]
  simp only [Bool.false_eq_true, false_or, List.length_append, List.length_singleton, hw r hr]
  constructor
  · rintro ⟨i, _, b, c, d⟩ hall
    rw [bit_ext, if_pos (by omega)] at c
    have := hall i b c
    rw [this] at d
    contradiction
  · intro h
    by_contra hno
    apply h
    intro i hi hb
    cases hr' : bit r i
    · rfl
    · exact absurd ⟨i, by omega, hi, by rw [bit_ext, if_pos (by omega)]; exact hb, hr'⟩ hno


theorem hitM_ext (w : Nat) (hw : ∀ r ∈ rows, r.length = w) (m : List Bool) (hm : m.length = w) :
    hitM rows (m ++ [false]) = hitB rows (List.replicate w false) m := by
  have key : ∀ r ∈ rows,
      (cmpM (m ++ [false]) r r r true false).2.1 = !cmpB m (List.replicate w false) r r := by
    intro r hr
    exact hitM_key w hw m hm r hr
  unfold hitM hitB
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h r hr => (key r hr) ▸ h r hr, fun h r hr => (key r hr).symm ▸ h r hr⟩


def cntT : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + cntT bs

theorem fold_cnt (bs : List Bool) (a b : Bool) :
    (bs.foldl CDU2Machine.cnt (a, b)).2 = true ↔
      b = true ∨ (a = true ∧ 1 ≤ cntT bs) ∨ 2 ≤ cntT bs := by
  induction bs generalizing a b with
  | nil => simp [cntT]
  | cons x bs ih =>
      simp only [List.foldl_cons, CDU2Machine.cnt]
      rw [ih]
      cases a <;> cases b <;> cases x <;> simp [cntT] <;> omega

theorem cntT_map {α : Type*} (l : List α) (f : α → Bool) : cntT (l.map f) = (l.filter f).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      by_cases h : f a <;> simp [cntT, h, ih, List.filter_cons] <;> omega

end CDU2Atoms

namespace CDU2Certificate

open OMA.S_mo_107830_c2 CDU2Atoms

theorem mem_side_bit (m : List Bool) (b : Bool) (r : List Bool) (i : Nat) :
    i ∈ side m b (rowSet r) ↔ bit r i = true ∧ bit m i = b := by
  simp [side, mem_rowSet_bit, bit]

theorem bit_lt {r : List Bool} {i : Nat} (h : bit r i = true) : i < r.length := by
  by_contra hi
  have hnone : r[i]? = none := getElem?_neg r i (by omega)
  simp [bit, hnone] at h

theorem cut_iff (rows : List (List Bool)) (w : Nat) (hw : ∀ r ∈ rows, r.length = w)
    (m : List Bool) :
    Cut (rows.toFinset.image rowSet) m ↔
      Split rows w (bit m) ∧ (∀ r ∈ rows, ∃ i < w, bit m i = true ∧ bit r i = true) ∧
        (∀ r ∈ rows, ∃ i < w, bit m i = false ∧ bit r i = true) := by
  have memC {s : Finset Nat} : s ∈ rows.toFinset.image rowSet ↔ ∃ a ∈ rows, rowSet a = s := by
    simp
  have key (a b c : List Bool) :
      rowSet c = side m true (rowSet a) ∪ side m false (rowSet b) ↔
        ∀ i, bit c i = cond (bit m i) (bit a i) (bit b i) := by
    simp only [Finset.ext_iff, Finset.mem_union, mem_side_bit, mem_rowSet_bit]
    change (∀ i, bit c i = true ↔ _) ↔ _
    apply forall_congr'
    intro i
    cases bit m i <;> cases bit c i <;> cases bit a i <;> cases bit b i <;> simp
  constructor
  · rintro ⟨hmeet, hprod⟩
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht
      obtain ⟨c, hc, hce⟩ := memC.mp (hprod _ (memC.mpr ⟨s, hs, rfl⟩) _ (memC.mpr ⟨t, ht, rfl⟩))
      exact ⟨c, hc, fun i _ => (key s t c).mp hce i⟩
    · intro r hr
      obtain ⟨i, hi⟩ := (hmeet _ (memC.mpr ⟨r, hr, rfl⟩)).1
      rw [mem_side_bit] at hi
      exact ⟨i, hw r hr ▸ bit_lt hi.1, hi.2, hi.1⟩
    · intro r hr
      obtain ⟨i, hi⟩ := (hmeet _ (memC.mpr ⟨r, hr, rfl⟩)).2
      rw [mem_side_bit] at hi
      exact ⟨i, hw r hr ▸ bit_lt hi.1, hi.2, hi.1⟩
  · rintro ⟨hsplit, h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      obtain ⟨i, _, hm1, hr1⟩ := h1 a ha
      obtain ⟨j, _, hm2, hr2⟩ := h2 a ha
      exact ⟨⟨i, (mem_side_bit _ _ _ _).mpr ⟨hr1, hm1⟩⟩, ⟨j, (mem_side_bit _ _ _ _).mpr ⟨hr2, hm2⟩⟩⟩
    · intro s hs t ht
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      obtain ⟨b, hb, rfl⟩ := memC.mp ht
      obtain ⟨c, hc, hce⟩ := hsplit a ha b hb
      refine memC.mpr ⟨c, hc, (key a b c).mpr fun i => ?_⟩
      by_cases hi : i < w
      · exact hce i hi
      · have hc' : bit c i = false := by
          cases h : bit c i
          · rfl
          · exact absurd ((hw c hc) ▸ bit_lt h) hi
        have ha' : bit a i = false := by
          cases h : bit a i
          · rfl
          · exact absurd ((hw a ha) ▸ bit_lt h) hi
        have hb' : bit b i = false := by
          cases h : bit b i
          · rfl
          · exact absurd ((hw b hb) ▸ bit_lt h) hi
        rw [hc', ha', hb']
        cases bit m i <;> rfl

theorem decide_spec (word : List (Option Bool)) :
    cduLanguage word ↔ decideF word = true := by
  change (word.getLast? = some none ∧
      (∀ a ∈ incidenceRows word, a.length = ((incidenceRows word).headD []).length) ∧
      ((incidenceRows word).toFinset.image rowSet).Nonempty ∧
      CDU ((incidenceRows word).toFinset.image rowSet)) ↔ _
  rcases hr : incidenceRows word with _ | ⟨r₀, rs⟩
  · simp [decideF, hr]
  · have hne : (r₀ :: rs) ≠ [] := List.cons_ne_nil _ _
    have hwidth : widthM (r₀ :: rs) r₀ = true ↔ ∀ r ∈ r₀ :: rs, r.length = r₀.length := by
      unfold widthM
      simp only [List.all_eq_true, cmpM_same]
      exact forall₂_congr fun r _ => eq_comm
    have hC : ((r₀ :: rs).toFinset.image rowSet).Nonempty := ⟨rowSet r₀, by simp⟩
    simp only [decideF, hr, List.headD_cons, List.isEmpty_cons, Bool.not_false, Bool.true_and,
      Bool.and_eq_true, beq_iff_eq]
    rw [hwidth]
    simp only [hC, true_and]
    apply and_congr_right
    intro _
    apply and_congr_right
    intro hw
    let w := r₀.length
    have hatoms := stF_atoms (rows := r₀ :: rs) w hw w le_rfl
    have hinv := inv_atoms (rows := r₀ :: rs) w (fun r hr => (hw r hr).ge)
    rw [fold_cnt, hatoms]
    simp only [Bool.false_eq_true, false_or, false_and, List.map_map]
    rw [cntT_map]
    have hf : ((atomsB (r₀ :: rs) w).filter (hitM (r₀ :: rs) ∘ fun x => x ++ [false])) =
        (atomsB (r₀ :: rs) w).filter (hitB (r₀ :: rs) (List.replicate w false)) :=
      List.filter_congr fun m hm => by
        simp only [Function.comp_apply]
        exact hitM_ext w hw m (hinv.len m hm)
    rw [hf, ← char hne hw]
    constructor
    · intro h
      obtain ⟨mask, hm, hc⟩ := cut_of_cdu h (n := w) (by
        intro s hs i hi
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hs
        have h1 := bit_lt ((mem_rowSet_bit).mp hi)
        rw [hw a (List.mem_toFinset.mp ha)] at h1
        exact h1)
      exact ⟨mask, hm, (cut_iff _ w hw mask).mp hc⟩
    · rintro ⟨mask, _, hc⟩
      exact cdu_of_cut hC ((cut_iff _ w hw mask).mpr hc)

end CDU2Certificate

theorem OMA.solution : type_of% @OMA.S_mo_107830_c2.main :=
  ⟨CDU2Atoms.decideF, CDU2Machine.decider_machine, CDU2Certificate.decide_spec⟩
