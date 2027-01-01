import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1

/-!
Prove Erdos 19 for Fin 12 linear families whose blocks all have size 2 or 3, with at least
four blocks of size 3 whose union U has cardinality 10.

Choosing a size-3 block b inside U and applying a permutation of Fin 12 mapping b to {0,1,2}
and U to {0..9} places every block into the 162-mask root domain rootList10 (all pairs in
Fin 12 and all triples inside Fin 10 compatible with {0,1,2}). The 12-color orbit-pruned
Kempe-chain and greedy coloring tree certificate (40 leaves, 1 chunk) shows every linear
subfamily of rootList10 is 12-colorable.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/428189
-- Credit: @vcheckk, @wqty123

open Finset

namespace E19Mask12

def encode {n : ℕ} (A : Finset (Fin n)) : ℕ :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode (n mask : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => mask.testBit i.val)

def count (mask : ℕ) : ℕ := mask.bitIndices.length

theorem testBit_encode_nat {n : ℕ} (A : Finset (Fin n)) (j : ℕ) :
    (encode A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (encode A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode_lt {n : ℕ} (A : Finset (Fin n)) : encode A < 2 ^ n := by
  induction A using Finset.induction_on with
  | empty => simp [encode]
  | @insert a A ha ih =>
    rw [show encode (insert a A) = 2 ^ a.val ||| encode A from fold_insert ha]
    exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide) a.isLt) ih

theorem decode_encode {n : ℕ} (A : Finset (Fin n)) : decode n (encode A) = A := by
  ext i
  simp [decode, testBit_encode]

theorem encode_injective {n : ℕ} : Function.Injective (@encode n) := by
  intro A B eq
  simpa only [decode_encode] using congrArg (decode n) eq

theorem encode_decode {n mask : ℕ} (lt : mask < 2 ^ n) : encode (decode n mask) = mask := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  by_cases hj : j < n
  · constructor
    · rintro ⟨i, hi, rfl⟩
      exact (mem_filter.mp hi).2
    · intro hb
      exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega : n ≤ j)))
    rw [h]
    simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩
    have := i.isLt
    omega

theorem encode_inter {n : ℕ} (A B : Finset (Fin n)) :
    encode (A ∩ B) = encode A &&& encode B := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode_nat, testBit_encode_nat, testBit_encode_nat]
  constructor
  · rintro ⟨i, hi, e⟩
    exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩
    have eq : i = k := Fin.ext (e.trans f.symm)
    exact ⟨i, mem_inter.mpr ⟨hi, eq ▸ hk⟩, e⟩

theorem count_encode {n : ℕ} (A : Finset (Fin n)) : count (encode A) = A.card := by
  have eq : (encode A).bitIndices.toFinset = A.image Fin.val := by
    ext j
    simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode_eq_zero {n : ℕ} (A : Finset (Fin n)) : encode A = 0 ↔ A = ∅ := by
  have zero : encode (∅ : Finset (Fin n)) = 0 := rfl
  rw [← zero, encode_injective.eq_iff]

theorem encode_nonzero_iff {n : ℕ} (A : Finset (Fin n)) : encode A ≠ 0 ↔ A.Nonempty := by
  rw [ne_eq, encode_eq_zero, nonempty_iff_ne_empty]

theorem inter_nonzero_iff {n : ℕ} (A B : Finset (Fin n)) :
    (encode A &&& encode B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode_inter, encode_nonzero_iff]

def permute (n : ℕ) (pos : ℕ → ℕ) (mask : ℕ) : ℕ :=
  (decode n mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

theorem encode_map {n : ℕ} (A : Finset (Fin n)) (e : Fin n ≃ Fin n)
    (pos : ℕ → ℕ) (hp : ∀ i : Fin n, pos i.val = (e i).val) :
    encode (A.map e.toEmbedding) = permute n pos (encode A) := by
  rw [encode, fold_map, permute, decode_encode]
  apply fold_congr
  intro i _
  simp [hp]

def permuteFast (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | k + 1 =>
    let lower := permuteFast k pos m
    if m.testBit k then lower ||| (1 <<< pos k) else lower

private theorem testFast (n : ℕ) (pos : ℕ → ℕ) (m j : ℕ) :
    (permuteFast n pos m).testBit j = true ↔ ∃ i < n, m.testBit i = true ∧ pos i = j := by
  induction n with
  | zero => simp [permuteFast]
  | succ k ih =>
    rw [permuteFast]
    by_cases h : m.testBit k = true
    · simp only [if_pos h, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq, ih]
      constructor
      · rintro (⟨i, hi, h1, h2⟩ | hk)
        · exact ⟨i, by omega, h1, h2⟩
        · exact ⟨k, by omega, h, hk⟩
      · rintro ⟨i, hi, h1, h2⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact Or.inl ⟨i, hi, h1, h2⟩
        · exact Or.inr h2
    · rw [if_neg h, ih]
      constructor
      · rintro ⟨i, hi, h1, h2⟩
        exact ⟨i, by omega, h1, h2⟩
      · rintro ⟨i, hi, h1, h2⟩
        have ne : i ≠ k := fun eq => h (eq ▸ h1)
        exact ⟨i, by omega, h1, h2⟩

theorem permuteFast_eq (n : ℕ) (pos : ℕ → ℕ) (m : ℕ) :
    permuteFast n pos m = permute n pos m := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  have bits (A : Finset (Fin n)) :
      (A.fold (fun a b : ℕ => a ||| b) 0 (fun i : Fin n => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, ih]
      simp
  rw [testFast, permute, bits]
  constructor
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩
  · rintro ⟨i, hi, h2⟩
    exact ⟨i.val, i.isLt, (mem_filter.mp hi).2, h2⟩

def clear (m : ℕ) : ℕ := m &&& (m - 1)

theorem count_clear (m : ℕ) : count (clear m) = count m - 1 := by
  induction m using Nat.binaryRec with
  | zero => simp [count, clear]
  | bit b m ih =>
    cases b
    · by_cases h : m = 0
      · subst m; simp [count, clear]
      have pred : Nat.bit false m - 1 = Nat.bit true (m - 1) := by
        change 2 * m - 1 = 2 * (m - 1) + 1
        omega
      have eq : clear (Nat.bit false m) = Nat.bit false (clear m) := by
        simp only [clear, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true m - 1 = Nat.bit false m := by
        change 2 * m + 1 - 1 = 2 * m
        omega
      have eq : clear (Nat.bit true m) = Nat.bit false m := by
        simp only [clear, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]
      simp only [count, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false, List.length_cons,
        List.length_map, Nat.add_sub_cancel]

theorem count_zero_iff (m : ℕ) : count m = 0 ↔ m = 0 := by
  constructor
  · intro h
    have empty : m.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices m
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl
    simp [count]

theorem clear_zero_test (m : ℕ) : (clear m == 0) = decide (count m ≤ 1) := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← count_zero_iff, count_clear]
  omega

end E19Mask12

namespace OrbitColor12
open Finset E19Mask12

def Linear {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1

def Colored {n : ℕ} (L : Finset (Finset (Fin n))) : Prop :=
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

def Win (n : ℕ) (D : List ℕ) : Prop :=
  ∀ L : Finset (Finset (Fin n)), Linear L → (∀ a ∈ L, encode a ∈ D) → Colored L

theorem pullback_coloring {n : ℕ} (L : Finset (Finset (Fin n))) (e : Fin n ≃ Fin n)
    (hc : Colored (L.image (Finset.map e.toEmbedding))) : Colored L := by
  obtain ⟨c, proper⟩ := hc
  let f : L → L.image (Finset.map e.toEmbedding) :=
    fun A => ⟨A.val.map e.toEmbedding, Finset.mem_image_of_mem _ A.property⟩
  refine ⟨fun A => c (f A), ?_⟩
  intro A B hne hi
  apply proper (f A) (f B)
  · intro eq
    exact hne (Subtype.ext (Finset.map_injective _ (congrArg Subtype.val eq)))
  · obtain ⟨x, hx⟩ := hi
    exact ⟨e x, Finset.mem_inter.mpr ⟨Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).1,
      Finset.mem_map_of_mem _ (Finset.mem_inter.mp hx).2⟩⟩

def pos (w i : ℕ) : ℕ := (w >>> (4 * i)) % 16

def permOK (n w : ℕ) : Bool :=
  (List.range n).all fun i => pos w i < n &&
    (List.range n).all (fun j => i == j || pos w i != pos w j)

private theorem witness_equiv {n w : ℕ} (ok : permOK n w = true) :
    ∃ e : Fin n ≃ Fin n, ∀ i : Fin n, pos w i.val = (e i).val := by
  simp only [permOK, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at ok
  let f (i : Fin n) : Fin n := ⟨pos w i.val, (ok _ i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j he
    have eq : pos w i.val = pos w j.val := congrArg Fin.val he
    exact Fin.ext (((ok _ i.isLt).2 _ j.isLt).resolve_right (fun h => h eq))
  exact ⟨Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj), fun _ => rfl⟩

lemma exists_equiv_image_eq {m : ℕ} (A B : Finset (Fin m)) (hcard : A.card = B.card) :
    ∃ σ : Fin m ≃ Fin m, A.map σ.toEmbedding = B := by
  have hc : (Aᶜ : Finset (Fin m)).card = (Bᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  obtain ⟨e1⟩ := Fintype.card_eq.mp (show Fintype.card ↥A = Fintype.card ↥B by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hcard)
  obtain ⟨e2⟩ := Fintype.card_eq.mp (show Fintype.card ↥(Aᶜ) = Fintype.card ↥(Bᶜ) by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hc)
  let toFun : Fin m → Fin m := fun x =>
    if h : x ∈ A then (e1 ⟨x, h⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr h⟩).1
  let invFun : Fin m → Fin m := fun y =>
    if h : y ∈ B then (e1.symm ⟨y, h⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr h⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x; dsimp only [toFun, invFun]
    split_ifs with h1 h2 h2
    · exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, h1⟩)
    · exact (h2 (e1 ⟨x, h1⟩).2).elim
    · exact (Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr h1⟩).2 h2).elim
    · exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, Finset.mem_compl.mpr h1⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro y; dsimp only [toFun, invFun]
    split_ifs with h1 h2 h2
    · exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, h1⟩)
    · exact (h2 (e1.symm ⟨y, h1⟩).2).elim
    · exact (Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr h1⟩).2 h2).elim
    · exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, Finset.mem_compl.mpr h1⟩)
  refine ⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩
  ext y; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_fn_mk]
  constructor
  · rintro ⟨x, hx, rfl⟩; dsimp only [toFun]; rw [dif_pos hx]; exact (e1 ⟨x, hx⟩).2
  · intro hy
    refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
    dsimp only [toFun]; rw [dif_pos (e1.symm ⟨y, hy⟩).2]
    exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)

def pairOK (a b : ℕ) : Bool :=
  let z := a &&& b
  z == 0 || clear z != 0

theorem pairOK_comm (a b : ℕ) : pairOK a b = pairOK b a := by
  simp only [pairOK, Nat.and_comm]

def checkPairs (a : ℕ) : List ℕ → Bool
  | [] => true
  | b :: bs => pairOK a b && checkPairs a bs

theorem checkPairs_true {a : ℕ} {bs : List ℕ} (h : checkPairs a bs = true) :
    ∀ b ∈ bs, pairOK a b = true := by
  induction bs with
  | nil => intro b hb; cases hb
  | cons c cs ih =>
    simp only [checkPairs, Bool.and_eq_true] at h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hcs
    · exact h.1
    · exact ih h.2 b hcs

def checkBucket : List ℕ → Bool
  | [] => true
  | a :: as => checkPairs a as && checkBucket as

theorem checkBucket_true {g : List ℕ} (h : checkBucket g = true) :
    ∀ a ∈ g, ∀ b ∈ g, a ≠ b → pairOK a b = true := by
  induction g with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    simp only [checkBucket, Bool.and_eq_true] at h
    intro a ha b hb hab
    rcases List.mem_cons.mp ha with rfl | hax <;> rcases List.mem_cons.mp hb with rfl | hbx
    · exact (hab rfl).elim
    · exact checkPairs_true h.1 b hbx
    · rw [pairOK_comm]; exact checkPairs_true h.1 a hax
    · exact ih h.2 a hax b hbx hab

def addBucket : ℕ → ℕ → List (List ℕ) → List (List ℕ)
  | _, _, [] => []
  | 0, x, g :: gs => (x :: g) :: gs
  | c + 1, x, g :: gs => g :: addBucket c x gs

theorem addBucket_length (c x : ℕ) (gs : List (List ℕ)) :
    (addBucket c x gs).length = gs.length := by
  induction c generalizing gs with
  | zero => cases gs <;> rfl
  | succ c ih => cases gs <;> simp [addBucket, ih]

theorem mem_addBucket_of_mem {c x y : ℕ} {gs : List (List ℕ)} {i : ℕ} (hi : i < gs.length)
    (hy : y ∈ gs[i]) : y ∈ (addBucket c x gs)[i]'(by rw [addBucket_length]; exact hi) := by
  induction c generalizing gs i with
  | zero =>
    cases gs with
    | nil => cases hi
    | cons g gs =>
      cases i with
      | zero => exact List.mem_cons_of_mem x hy
      | succ i => exact hy
  | succ c ih =>
    cases gs with
    | nil => cases hi
    | cons g gs =>
      cases i with
      | zero => exact hy
      | succ i => exact ih (Nat.lt_of_succ_lt_succ hi) hy

theorem mem_addBucket_self {c x : ℕ} {gs : List (List ℕ)} (hc : c < gs.length) :
    x ∈ (addBucket c x gs)[c]'(by rw [addBucket_length]; exact hc) := by
  induction c generalizing gs with
  | zero =>
    cases gs with
    | nil => cases hc
    | cons g gs => exact List.mem_cons_self
  | succ c ih =>
    cases gs with
    | nil => cases hc
    | cons g gs => exact ih (Nat.lt_of_succ_lt_succ hc)

def bucketize (n : ℕ) : List ℕ → ℕ → List (List ℕ) → Option (List (List ℕ))
  | [], _, gs => some gs
  | x :: xs, w, gs =>
    let c := w % 16
    if c < n then bucketize n xs (w >>> 4) (addBucket c x gs)
    else none

theorem bucketize_length (n : ℕ) (D : List ℕ) (w : ℕ) (gs gs' : List (List ℕ))
    (hlen : gs.length = n) (h : bucketize n D w gs = some gs') : gs'.length = n := by
  induction D generalizing w gs with
  | nil =>
    simp only [bucketize, Option.some.injEq] at h
    exact h ▸ hlen
  | cons x xs ih =>
    simp only [bucketize] at h
    split_ifs at h with hc
    · exact ih (w >>> 4) (addBucket (w % 16) x gs) (by rw [addBucket_length, hlen]) h

theorem bucketize_spec (n : ℕ) (D : List ℕ) (w : ℕ) (gs gs' : List (List ℕ))
    (hlen : gs.length = n) (h : bucketize n D w gs = some gs') :
    (∀ y, ∀ i (hi : i < n), y ∈ gs[i]'(hlen.symm ▸ hi) →
      y ∈ gs'[i]'((bucketize_length n D w gs gs' hlen h).symm ▸ hi)) ∧
    (∀ x ∈ D, ∃ i : Fin n, x ∈ gs'[i.val]'((bucketize_length n D w gs gs' hlen h).symm ▸ i.isLt)) := by
  induction D generalizing w gs with
  | nil =>
    simp only [bucketize, Option.some.injEq] at h
    subst h
    exact ⟨fun y i hi hy => hy, fun x hx => by cases hx⟩
  | cons x xs ih =>
    simp only [bucketize] at h
    split_ifs at h with hc
    · have hlen1 : (addBucket (w % 16) x gs).length = n := by rw [addBucket_length, hlen]
      obtain ⟨hKeep, hRest⟩ := ih (w >>> 4) (addBucket (w % 16) x gs) hlen1 h
      refine ⟨?_, ?_⟩
      · intro y i hi hy
        exact hKeep y i hi (mem_addBucket_of_mem (hlen.symm ▸ hi) hy)
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hxs
        · exact ⟨⟨w % 16, hc⟩, hKeep z (w % 16) hc (mem_addBucket_self (hlen.symm ▸ hc))⟩
        · exact hRest z hxs

def leafOK (n : ℕ) (D : List ℕ) (w : ℕ) : Bool :=
  match bucketize n D w (List.replicate n []) with
  | none => false
  | some gs => gs.all checkBucket

theorem leaf_sound {n D w} (hc : leafOK n D w = true) : Win n D := by
  classical
  intro L hlin hmem
  unfold leafOK at hc
  cases hb : bucketize n D w (List.replicate n []) with
  | none => rw [hb] at hc; cases hc
  | some gs =>
    rw [hb] at hc
    have hLen : gs.length = n := bucketize_length n D w (List.replicate n []) gs List.length_replicate hb
    obtain ⟨_, hIn⟩ := bucketize_spec n D w (List.replicate n []) gs List.length_replicate hb
    have pick (a : L) : ∃ i : Fin n, encode a.val ∈ gs[i.val]'(hLen.symm ▸ i.isLt) :=
      hIn (encode a.val) (hmem a.val a.property)
    choose f hf using pick
    refine ⟨f, ?_⟩
    intro a b hab hmeet he
    have ha : encode a.val ∈ gs[(f a).val]'(hLen.symm ▸ (f a).isLt) := hf a
    have hb' : encode b.val ∈ gs[(f a).val]'(hLen.symm ▸ (f a).isLt) := by
      have hfb := hf b
      simpa [he] using hfb
    have hchk : checkBucket (gs[(f a).val]'(hLen.symm ▸ (f a).isLt)) = true :=
      List.all_eq_true.mp hc _ (List.getElem_mem (hLen.symm ▸ (f a).isLt))
    have hne_enc : encode a.val ≠ encode b.val := fun eq =>
      hab (Subtype.ext (encode_injective eq))
    have ok := checkBucket_true hchk _ ha _ hb' hne_enc
    have cap := hlin a.val a.property b.val b.property (fun h => hab (Subtype.ext h))
    have one : clear (encode a.val &&& encode b.val) == 0 := by
      rw [clear_zero_test, ← encode_inter, count_encode]
      exact decide_eq_true cap
    have nz := (inter_nonzero_iff _ _).mpr hmeet
    simp [pairOK, nz, beq_iff_eq.mp one] at ok

def compatible (x y : ℕ) : Bool := x == y || clear (x &&& y) == 0

theorem comp_mem {n} {L : Finset (Finset (Fin n))} (hl : Linear L)
    {a b} (ha : a ∈ L) (hb : b ∈ L) : compatible (encode a) (encode b) = true := by
  by_cases he : a = b
  · simp [compatible, he]
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [clear_zero_test, ← encode_inter, count_encode]
    exact decide_eq_true (hl _ ha _ hb he)

theorem imageLinear {n} {L : Finset (Finset (Fin n))} (hl : Linear L) (e : Fin n ≃ Fin n) :
    Linear (L.image (Finset.map e.toEmbedding)) := by
  intro a ha b hb hab
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
  rw [← Finset.map_inter, Finset.card_map]
  exact hl u hu v hv (fun h => hab (h ▸ rfl))

def pack (l : List ℕ) := l.foldr (fun a s => (1 <<< a) ||| s) 0

theorem mem_pack (l : List ℕ) (a : ℕ) : (pack l).testBit a = true ↔ a ∈ l := by
  induction l with
  | nil => simp [pack]
  | cons b l ih =>
    change ((1 <<< b) ||| pack l).testBit a = true ↔ _
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      decide_eq_true_eq, ih, List.mem_cons]
    tauto

def move (n w : ℕ) := permuteFast n (pos w)


def strictNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  match x with
  | 0 => f 0
  | k + 1 => f (k + 1)

theorem strictNat_eq {α : Type} (x : ℕ) (f : ℕ → α) : strictNat x f = f x := by
  cases x <;> rfl

def swapMask (mij x : ℕ) : ℕ :=
  let t := x &&& mij
  if t == 0 || t == mij then x else x ^^^ mij

theorem testBit_swapMask {i j x k : ℕ} :
    (swapMask ((1 <<< i) ||| (1 <<< j)) x).testBit k =
      if k = i then x.testBit j
      else if k = j then x.testBit i
      else x.testBit k := by
  set mij := (1 <<< i) ||| (1 <<< j)
  have hmij : ∀ r, mij.testBit r = (decide (i = r) || decide (j = r)) := by
    intro r
    simp [mij, Nat.testBit_or, Nat.shiftLeft_eq, Nat.testBit_two_pow]
  set t := x &&& mij
  have ht : ∀ r, t.testBit r = (x.testBit r && (decide (i = r) || decide (j = r))) := by
    intro r
    simp [t, Nat.testBit_and, hmij]
  unfold swapMask
  change (if (t == 0 || t == mij) = true then x else x ^^^ mij).testBit k = _
  by_cases h0 : t = 0
  · rw [if_pos (by simp [h0])]
    have hi0 : x.testBit i = false := by
      have := ht i; rw [h0] at this; simpa using this.symm
    have hj0 : x.testBit j = false := by
      have := ht j; rw [h0] at this; simpa using this.symm
    split_ifs with h1 h2
    · subst h1; rw [hi0, hj0]
    · subst h2; rw [hi0, hj0]
    · rfl
  · by_cases hm : t = mij
    · rw [if_pos (by simp [hm])]
      have hi1 : x.testBit i = true := by
        have := ht i; rw [hm, hmij] at this; simpa using this.symm
      have hj1 : x.testBit j = true := by
        have := ht j; rw [hm, hmij] at this; simpa using this.symm
      split_ifs with h1 h2
      · subst h1; rw [hi1, hj1]
      · subst h2; rw [hi1, hj1]
      · rfl
    · rw [if_neg (by simp [h0, hm])]
      have hne : x.testBit i ≠ x.testBit j := by
        intro heq
        cases hbi : x.testBit i
        · have hbj : x.testBit j = false := heq.symm.trans hbi
          apply h0; apply Nat.eq_of_testBit_eq; intro r
          rw [ht r, Nat.zero_testBit]
          by_cases hri : i = r
          · subst hri; simp [hbi]
          · by_cases hrj : j = r
            · subst hrj; simp [hbj]
            · simp [hri, hrj]
        · have hbj : x.testBit j = true := heq.symm.trans hbi
          apply hm; apply Nat.eq_of_testBit_eq; intro r
          rw [ht r, hmij r]
          by_cases hri : i = r
          · subst hri; simp [hbi]
          · by_cases hrj : j = r
            · subst hrj; simp [hbj]
            · simp [hri, hrj]
      rw [Nat.testBit_xor, hmij k]
      split_ifs with h1 h2
      · subst h1
        have hxi : x.testBit k = !x.testBit j := by
          cases hx1 : x.testBit k <;> cases hx2 : x.testBit j <;> simp_all
        simp [hxi]
      · subst h2
        have hxj : x.testBit k = !x.testBit i := by
          cases hx1 : x.testBit i <;> cases hx2 : x.testBit k <;> simp_all
        simp [hxj]
      · have h1b : i ≠ k := fun h => h1 h.symm
        have h2b : j ≠ k := fun h => h2 h.symm
        simp [h1b, h2b]

theorem encode_map_swap {n i j : ℕ} (hi : i < n) (hj : j < n) (A : Finset (Fin n)) :
    encode (A.map (Equiv.swap (⟨i, hi⟩ : Fin n) ⟨j, hj⟩).toEmbedding) =
      swapMask ((1 <<< i) ||| (1 <<< j)) (encode A) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_swapMask]
  apply Bool.eq_iff_iff.mpr
  rw [testBit_encode_nat]
  simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  by_cases hki : k = i
  · subst hki
    rw [if_pos rfl, testBit_encode_nat]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hval⟩
      have hae : a = ⟨j, hj⟩ := by
        have h1 : Equiv.swap (⟨k, hi⟩ : Fin n) ⟨j, hj⟩ a = ⟨k, hi⟩ := Fin.ext hval
        simpa using congrArg (Equiv.swap (⟨k, hi⟩ : Fin n) ⟨j, hj⟩) h1
      exact ⟨a, ha, congrArg Fin.val hae⟩
    · rintro ⟨a, ha, hval⟩
      have hae : a = ⟨j, hj⟩ := Fin.ext hval
      exact ⟨⟨k, hi⟩, ⟨a, ha, by rw [hae]; simp⟩, rfl⟩
  · by_cases hkj : k = j
    · subst hkj
      rw [if_neg hki, if_pos rfl, testBit_encode_nat]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hval⟩
        have hae : a = ⟨i, hi⟩ := by
          have h1 : Equiv.swap (⟨i, hi⟩ : Fin n) ⟨k, hj⟩ a = ⟨k, hj⟩ := Fin.ext hval
          simpa using congrArg (Equiv.swap (⟨i, hi⟩ : Fin n) ⟨k, hj⟩) h1
        exact ⟨a, ha, congrArg Fin.val hae⟩
      · rintro ⟨a, ha, hval⟩
        have hae : a = ⟨i, hi⟩ := Fin.ext hval
        exact ⟨⟨k, hj⟩, ⟨a, ha, by rw [hae]; simp⟩, rfl⟩
    · rw [if_neg hki, if_neg hkj, testBit_encode_nat]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hval⟩
        have hne1 : a ≠ ⟨i, hi⟩ := fun h => hkj (by rw [h, Equiv.swap_apply_left] at hval; exact hval.symm)
        have hne2 : a ≠ ⟨j, hj⟩ := fun h => hki (by rw [h, Equiv.swap_apply_right] at hval; exact hval.symm)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2] at hval
        exact ⟨a, ha, hval⟩
      · rintro ⟨a, ha, hval⟩
        have hne1 : a ≠ ⟨i, hi⟩ := fun h => hki (hval.symm.trans (congrArg Fin.val h))
        have hne2 : a ≠ ⟨j, hj⟩ := fun h => hkj (hval.symm.trans (congrArg Fin.val h))
        exact ⟨a, ⟨a, ha, Equiv.swap_apply_of_ne_of_ne hne1 hne2⟩, hval⟩

inductive Gen where
  | sw (i j : ℕ)
  | pm (w : ℕ)

def moveGen (n : ℕ) : Gen → ℕ → ℕ
  | .sw i j, x => swapMask ((1 <<< i) ||| (1 <<< j)) x
  | .pm w, x => move n w x

def autOKGen (n u : ℕ) (D : List ℕ) : Gen → Bool
  | .sw i j =>
    i < n && j < n &&
    strictNat ((1 <<< i) ||| (1 <<< j)) fun mij =>
      D.all fun x =>
        let t := x &&& mij
        t == 0 || t == mij || u.testBit (x ^^^ mij)
  | .pm w => permOK n w && D.all fun x => u.testBit (move n w x)

def genStepOK (n : ℕ) (gens : List Gen) (seen : ℕ) (st : ℕ × ℕ) : Bool :=
  match gens[st.2]? with
  | none => false
  | some g => seen.testBit (moveGen n g st.1)

def genStepsOK (n : ℕ) (gens : List Gen) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | seen, st :: rest =>
    genStepOK n gens seen st && strictNat ((1 <<< st.1) ||| seen) fun s => genStepsOK n gens s rest

def names (a : ℕ) (ps : List (ℕ × ℕ)) := a :: ps.map Prod.fst

def absent (D : List ℕ) (a : ℕ) (ps : List (ℕ × ℕ)) :=
  strictNat (pack (names a ps)) fun excluded => D.filter fun x => !(excluded.testBit x)

def absent1 (D : List ℕ) (a : ℕ) := D.filter (· != a)

def present (D : List ℕ) (a : ℕ) := D.filter (compatible a)

theorem branch_sound {n D a}
    (left : Win n (absent1 D a)) (right : Win n (present D a)) : Win n D := by
  classical
  intro L hl hD
  by_cases h : ∃ b ∈ L, encode b = a
  · obtain ⟨b, hb, he⟩ := h
    apply right L hl
    intro c hc
    exact List.mem_filter.mpr ⟨hD c hc, he ▸ comp_mem hl hb hc⟩
  · apply left L hl
    intro c hc
    apply List.mem_filter.mpr
    refine ⟨hD c hc, ?_⟩
    simp only [bne_iff_ne]
    exact fun he => h ⟨c, hc, he⟩

theorem gen_sound {n D a gens steps}
    (hgens : gens.all (autOKGen n (pack D) D) = true)
    (hsteps : genStepsOK n gens (1 <<< a) steps = true)
    (left : Win n (absent D a steps)) (right : Win n (present D a)) : Win n D := by
  classical
  let Reach (x : ℕ) : Prop :=
    ∀ (K : Finset (Finset (Fin n))), Linear K → (∀ c ∈ K, encode c ∈ D) →
      (∃ b ∈ K, encode b = x) → Colored K
  have hReach_a : Reach a := by
    intro K hk hin ⟨b, hb, he⟩
    apply right K hk
    intro c hc
    exact List.mem_filter.mpr ⟨hin c hc, he ▸ comp_mem hk hb hc⟩
  have hReach_gen : ∀ g ∈ gens, ∀ x, Reach (moveGen n g x) → Reach x := by
    intro g hg x hmx K hk hin ⟨b, hb, hbx⟩
    have hv := List.all_eq_true.mp hgens g hg
    cases g with
    | sw i j =>
      simp only [autOKGen, strictNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hi, hj⟩, pd⟩ := hv
      let e : Fin n ≃ Fin n := Equiv.swap ⟨i, hi⟩ ⟨j, hj⟩
      have em (c : Finset (Fin n)) : encode (c.map e.toEmbedding) = moveGen n (.sw i j) (encode c) := by
        exact encode_map_swap hi hj c
      apply pullback_coloring K e
      apply hmx _ (imageLinear hk e)
      · intro c hc
        obtain ⟨v, hv1, rfl⟩ := Finset.mem_image.mp hc
        rw [em]
        have hxD : encode v ∈ D := hin v hv1
        have hok := List.all_eq_true.mp pd (encode v) hxD
        simp only [Bool.or_eq_true, beq_iff_eq] at hok
        dsimp only [moveGen, swapMask]
        rcases hok with (h1 | h2) | h3
        · rw [if_pos (by simp [h1])]; exact hxD
        · rw [if_pos (by simp [h2])]; exact hxD
        · split_ifs
          · exact hxD
          · exact (mem_pack D _).mp h3
      · exact ⟨b.map e.toEmbedding, Finset.mem_image_of_mem _ hb, by rw [em, hbx]⟩
    | pm w =>
      obtain ⟨pw, pd⟩ := Bool.and_eq_true_iff.mp hv
      obtain ⟨e, eh⟩ := witness_equiv pw
      have em (c : Finset (Fin n)) : encode (c.map e.toEmbedding) = moveGen n (.pm w) (encode c) := by
        rw [moveGen, move, permuteFast_eq, encode_map c e (pos w) eh]
      apply pullback_coloring K e
      apply hmx _ (imageLinear hk e)
      · intro c hc
        obtain ⟨v, hv1, rfl⟩ := Finset.mem_image.mp hc
        rw [em]
        exact (mem_pack _ _).mp (List.all_eq_true.mp pd _ (hin v hv1))
      · exact ⟨b.map e.toEmbedding, Finset.mem_image_of_mem _ hb, by rw [em, hbx]⟩
  have hSteps : ∀ (seen : ℕ) (sts : List (ℕ × ℕ)),
      (∀ x, seen.testBit x = true → Reach x) →
      genStepsOK n gens seen sts = true →
      ∀ x ∈ sts.map Prod.fst, Reach x := by
    intro seen sts
    induction sts generalizing seen with
    | nil => intro _ _ x hx; cases hx
    | cons st rest ih =>
      intro hseen hok x hx
      simp only [genStepsOK, strictNat_eq, Bool.and_eq_true] at hok
      have hst : Reach st.1 := by
        unfold genStepOK at hok
        cases hget : gens[st.2]? with
        | none => rw [hget] at hok; cases hok.1
        | some g =>
          rw [hget] at hok
          have hg : g ∈ gens := List.mem_of_getElem? hget
          exact hReach_gen g hg st.1 (hseen _ hok.1)
      have hseen1 : ∀ y, (((1 <<< st.1) ||| seen).testBit y = true) → Reach y := by
        intro y hy
        simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
          Nat.testBit_two_pow, decide_eq_true_eq] at hy
        rcases hy with rfl | hy
        · exact hst
        · exact hseen y hy
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact hst
      · exact ih _ hseen1 hok.2 x hrest
  have hInit : ∀ x, (1 <<< a).testBit x = true → Reach x := by
    intro x hx
    simp only [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq] at hx
    exact hx ▸ hReach_a
  have hAll : ∀ x ∈ names a steps, Reach x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact hReach_a
    · exact hSteps _ _ hInit hsteps x hrest
  intro L hl hD
  by_cases h : ∃ b ∈ L, encode b ∈ names a steps
  · obtain ⟨b, hb, hm⟩ := h
    exact hAll (encode b) hm L hl hD ⟨b, hb, rfl⟩
  · apply left L hl
    intro c hc
    change encode c ∈ strictNat (pack (names a steps)) fun excluded => D.filter fun x => !(excluded.testBit x)
    rw [strictNat_eq]
    apply List.mem_filter.mpr
    refine ⟨hD c hc, ?_⟩
    simp only [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun hy => h ⟨c, hc, (mem_pack _ _).mp hy⟩)

inductive Cert where
  | L (w : ℕ)
  | B (a : ℕ) (l r : Cert)
  | G (a : ℕ) (gens : List Gen) (steps : List (ℕ × ℕ)) (l r : Cert)

def checkTree (n : ℕ) (D : List ℕ) : Cert → Bool
  | .L w => leafOK n D w
  | .B a l r => checkTree n (absent1 D a) l && checkTree n (present D a) r
  | .G a gens steps l r =>
    strictNat (pack D) (fun u => gens.all (autOKGen n u D)) && genStepsOK n gens (1 <<< a) steps &&
      checkTree n (absent D a steps) l && checkTree n (present D a) r

theorem tree_sound (n : ℕ) (t : Cert) (D : List ℕ) (h : checkTree n D t = true) : Win n D := by
  induction t generalizing D with
  | L w => exact leaf_sound h
  | B a l r il ir =>
    obtain ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
    exact branch_sound (il _ hl) (ir _ hr)
  | G a gens steps l r il ir =>
    simp only [checkTree, strictNat_eq, Bool.and_eq_true] at h
    exact gen_sound h.1.1.1 h.1.1.2 (il _ h.1.2) (ir _ h.2)

def popK : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, m => (m % 2) + popK k (m / 2)

theorem count_eq_mod_add_div (m : ℕ) : count m = m % 2 + count (m / 2) := by
  induction m using Nat.binaryRec with
  | zero => simp [count]
  | bit b m _ =>
    cases b
    · have h1 : Nat.bit false m % 2 = 0 := by change (2 * m) % 2 = 0; omega
      have h2 : Nat.bit false m / 2 = m := by change (2 * m) / 2 = m; omega
      rw [h1, h2, zero_add, count, Nat.bitIndices_bit_false]
      simp [count]
    · have h1 : Nat.bit true m % 2 = 1 := by change (2 * m + 1) % 2 = 1; omega
      have h2 : Nat.bit true m / 2 = m := by change (2 * m + 1) / 2 = m; omega
      rw [h1, h2, count, Nat.bitIndices_bit_true]
      simp [count, Nat.add_comm]

theorem popK_eq_count : ∀ (k m : ℕ), m < 2 ^ k → popK k m = count m
  | 0, m, hm => by
    have : m = 0 := by omega
    subst this; simp [popK, count]
  | k + 1, m, hm => by
    rw [popK, count_eq_mod_add_div m]
    have hdiv : m / 2 < 2 ^ k := by
      have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    rw [popK_eq_count k (m / 2) hdiv]

def rootList (n k mask : ℕ) := (List.range (2 ^ n)).filter fun m =>
  2 ≤ popK n m && popK n m ≤ k && compatible mask m

theorem from_root {n k mask} (cap : mask < 2 ^ n) (pc : count mask = k)
    (win : Win n (rootList n k mask)) (L : Finset (Finset (Fin n))) (hl : Linear L)
    (lo : ∀ b ∈ L, 2 ≤ b.card) (hi : ∀ b ∈ L, b.card ≤ k) (b) (hb : b ∈ L)
    (card : b.card = k) : Colored L := by
  classical
  let t := decode n mask
  have ht : encode t = mask := encode_decode cap
  have tc : t.card = k := by rw [← count_encode, ht, pc]
  obtain ⟨e, he⟩ := exists_equiv_image_eq b t (card.trans tc.symm)
  apply pullback_coloring L e
  apply win _ (imageLinear hl e)
  intro a ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  have mt := Finset.mem_image_of_mem (Finset.map e.toEmbedding) hb
  have ma := Finset.mem_image_of_mem (Finset.map e.toEmbedding) hu
  have hp := comp_mem (imageLinear hl e) mt ma
  rw [he, ht] at hp
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (encode_lt _), ?_⟩
  rw [popK_eq_count n _ (encode_lt _)]
  simp [count_encode, Finset.card_map, lo u hu, hi u hu, hp]

def unpackN : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, w => (w % 4096) :: unpackN k (w >>> 12)

theorem joinG {n : ℕ} (D : List ℕ) (a : ℕ) (gens : List Gen) (steps : List (ℕ × ℕ)) {l r : List ℕ}
    (hl : Win n l) (hr : Win n r)
    (check : (strictNat (pack D) (fun u => gens.all (autOKGen n u D)) && genStepsOK n gens (1 <<< a) steps &&
      (absent D a steps == l) && (present D a == r)) = true) : Win n D := by
  simp only [strictNat_eq, Bool.and_eq_true] at check
  exact gen_sound check.1.1.1 check.1.1.2 ((beq_iff_eq.mp check.1.2).symm ▸ hl) ((beq_iff_eq.mp check.2).symm ▸ hr)

theorem joinB {n : ℕ} (D : List ℕ) (a : ℕ) {l r : List ℕ}
    (hl : Win n l) (hr : Win n r)
    (check : ((absent1 D a == l) && (present D a == r)) = true) : Win n D := by
  obtain ⟨el, er⟩ := Bool.and_eq_true_iff.mp check
  exact branch_sound ((beq_iff_eq.mp el).symm ▸ hl) ((beq_iff_eq.mp er).symm ▸ hr)


lemma exists_equiv_nested {m : ℕ} {A1 A2 B1 B2 : Finset (Fin m)}
    (hsubA : A1 ⊆ A2) (hsubB : B1 ⊆ B2)
    (hc1 : A1.card = B1.card) (hc2 : A2.card = B2.card) :
    ∃ σ : Fin m ≃ Fin m, A1.map σ.toEmbedding = B1 ∧ A2.map σ.toEmbedding = B2 := by
  have hc12 : (A2 \ A1).card = (B2 \ B1).card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hsubA
    have h2 := Finset.card_sdiff_add_card_eq_card hsubB
    omega
  have hc3 : (A2ᶜ : Finset (Fin m)).card = (B2ᶜ : Finset (Fin m)).card := by
    rw [Finset.card_compl, Finset.card_compl, hc2]
  obtain ⟨e1⟩ := Fintype.card_eq.mp (show Fintype.card ↥A1 = Fintype.card ↥B1 by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hc1)
  obtain ⟨e2⟩ := Fintype.card_eq.mp (show Fintype.card ↥(A2 \ A1) = Fintype.card ↥(B2 \ B1) by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hc12)
  obtain ⟨e3⟩ := Fintype.card_eq.mp (show Fintype.card ↥(A2ᶜ) = Fintype.card ↥(B2ᶜ) by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hc3)
  let toFun : Fin m → Fin m := fun x =>
    if h1 : x ∈ A1 then (e1 ⟨x, h1⟩).1
    else if h2 : x ∈ A2 then (e2 ⟨x, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).1
    else (e3 ⟨x, Finset.mem_compl.mpr h2⟩).1
  let invFun : Fin m → Fin m := fun y =>
    if h1 : y ∈ B1 then (e1.symm ⟨y, h1⟩).1
    else if h2 : y ∈ B2 then (e2.symm ⟨y, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩).1
    else (e3.symm ⟨y, Finset.mem_compl.mpr h2⟩).1
  have hleft : Function.LeftInverse invFun toFun := by
    intro x
    by_cases h1 : x ∈ A1
    · have hy : toFun x = (e1 ⟨x, h1⟩).1 := by simp only [toFun, dif_pos h1]
      rw [hy]
      simp only [invFun, dif_pos (e1 ⟨x, h1⟩).2]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨x, h1⟩)
    · by_cases h2 : x ∈ A2
      · have hsd : x ∈ A2 \ A1 := Finset.mem_sdiff.mpr ⟨h2, h1⟩
        have hy : toFun x = (e2 ⟨x, hsd⟩).1 := by simp only [toFun, dif_neg h1, dif_pos h2]
        have hy_mem := Finset.mem_sdiff.mp (e2 ⟨x, hsd⟩).2
        rw [hy]
        simp only [invFun, dif_neg hy_mem.2, dif_pos hy_mem.1]
        exact congrArg Subtype.val (e2.symm_apply_apply ⟨x, hsd⟩)
      · have hcp : x ∈ A2ᶜ := Finset.mem_compl.mpr h2
        have hy : toFun x = (e3 ⟨x, hcp⟩).1 := by simp only [toFun, dif_neg h1, dif_neg h2]
        have hy2 : (e3 ⟨x, hcp⟩).1 ∉ B2 := Finset.mem_compl.mp (e3 ⟨x, hcp⟩).2
        have hy1 : (e3 ⟨x, hcp⟩).1 ∉ B1 := fun h => hy2 (hsubB h)
        rw [hy]
        simp only [invFun, dif_neg hy1, dif_neg hy2]
        exact congrArg Subtype.val (e3.symm_apply_apply ⟨x, hcp⟩)
  have hright : Function.RightInverse invFun toFun := by
    intro y
    by_cases h1 : y ∈ B1
    · have hx : invFun y = (e1.symm ⟨y, h1⟩).1 := by simp only [invFun, dif_pos h1]
      rw [hx]
      simp only [toFun, dif_pos (e1.symm ⟨y, h1⟩).2]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, h1⟩)
    · by_cases h2 : y ∈ B2
      · have hsd : y ∈ B2 \ B1 := Finset.mem_sdiff.mpr ⟨h2, h1⟩
        have hx : invFun y = (e2.symm ⟨y, hsd⟩).1 := by simp only [invFun, dif_neg h1, dif_pos h2]
        have hx_mem := Finset.mem_sdiff.mp (e2.symm ⟨y, hsd⟩).2
        rw [hx]
        simp only [toFun, dif_neg hx_mem.2, dif_pos hx_mem.1]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, hsd⟩)
      · have hcp : y ∈ B2ᶜ := Finset.mem_compl.mpr h2
        have hx : invFun y = (e3.symm ⟨y, hcp⟩).1 := by simp only [invFun, dif_neg h1, dif_neg h2]
        have hx2 : (e3.symm ⟨y, hcp⟩).1 ∉ A2 := Finset.mem_compl.mp (e3.symm ⟨y, hcp⟩).2
        have hx1 : (e3.symm ⟨y, hcp⟩).1 ∉ A1 := fun h => hx2 (hsubA h)
        rw [hx]
        simp only [toFun, dif_neg hx1, dif_neg hx2]
        exact congrArg Subtype.val (e3.apply_symm_apply ⟨y, hcp⟩)
  let σ : Fin m ≃ Fin m := ⟨toFun, invFun, hleft, hright⟩
  refine ⟨σ, ?_, ?_⟩
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      show toFun x ∈ B1
      simp only [toFun, dif_pos hx]
      exact (e1 ⟨x, hx⟩).2
    · intro hy
      refine ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
      show toFun (e1.symm ⟨y, hy⟩).1 = y
      simp only [toFun, dif_pos (e1.symm ⟨y, hy⟩).2]
      exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, hy⟩)
  · ext y
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      show toFun x ∈ B2
      by_cases h1 : x ∈ A1
      · simp only [toFun, dif_pos h1]; exact hsubB (e1 ⟨x, h1⟩).2
      · simp only [toFun, dif_neg h1, dif_pos hx]; exact (Finset.mem_sdiff.mp (e2 ⟨x, Finset.mem_sdiff.mpr ⟨hx, h1⟩⟩).2).1
    · intro hy
      by_cases h1 : y ∈ B1
      · refine ⟨(e1.symm ⟨y, h1⟩).1, hsubA (e1.symm ⟨y, h1⟩).2, ?_⟩
        show toFun (e1.symm ⟨y, h1⟩).1 = y
        simp only [toFun, dif_pos (e1.symm ⟨y, h1⟩).2]
        exact congrArg Subtype.val (e1.apply_symm_apply ⟨y, h1⟩)
      · have hsd : y ∈ B2 \ B1 := Finset.mem_sdiff.mpr ⟨hy, h1⟩
        have hmem := (e2.symm ⟨y, hsd⟩).2
        refine ⟨(e2.symm ⟨y, hsd⟩).1, (Finset.mem_sdiff.mp hmem).1, ?_⟩
        show toFun (e2.symm ⟨y, hsd⟩).1 = y
        simp only [toFun, dif_neg (Finset.mem_sdiff.mp hmem).2, dif_pos (Finset.mem_sdiff.mp hmem).1]
        exact congrArg Subtype.val (e2.apply_symm_apply ⟨y, hsd⟩)

def rootList10 : List ℕ := (List.range 4096).filter fun m =>
  (popK 12 m == 2 || (popK 12 m == 3 && (m &&& 3072 == 0))) && compatible 7 m

lemma and_3072_eq_zero_of_subset {A : Finset (Fin 12)} (hsub : A ⊆ decode 12 1023) :
    encode A &&& 3072 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.zero_testBit]
  by_cases hj : j < 10
  · have h3 : (3072 : ℕ).testBit j = false := by
      have : ∀ k : Fin 10, (3072 : ℕ).testBit k.val = false := by decide
      exact this ⟨j, hj⟩
    simp [h3]
  · have hA : (encode A).testBit j = false := by
      rw [Bool.eq_false_iff]
      intro ht
      obtain ⟨i, hi, hij⟩ := (testBit_encode_nat A j).mp ht
      have hmem := hsub hi
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have hlt : i.val < 10 := by
        have : ∀ k : Fin 12, (1023 : ℕ).testBit k.val = true → k.val < 10 := by decide
        exact this i hmem
      omega
    simp [hA]

theorem from_root10 (win : Win 12 rootList10) (L : Finset (Finset (Fin 12)))
    (hl : Linear L) (lo : ∀ b ∈ L, 2 ≤ b.card) (hi : ∀ b ∈ L, b.card ≤ 3)
    (U : Finset (Fin 12)) (hU_card : U.card = 10)
    (hU_sub : ∀ b ∈ L, b.card = 3 → b ⊆ U)
    (b : Finset (Fin 12)) (hb : b ∈ L) (hbc : b.card = 3) : Colored L := by
  classical
  let t3 := decode 12 7
  let t10 := decode 12 1023
  have ht3 : encode t3 = 7 := encode_decode (by decide)
  have ht3c : t3.card = 3 := by rw [← count_encode, ht3]; decide
  have ht10c : t10.card = 10 := by
    have : encode t10 = 1023 := encode_decode (by decide)
    rw [← count_encode, this]; decide
  have hsubT : t3 ⊆ t10 := by decide
  obtain ⟨e, he3, he10⟩ := exists_equiv_nested (hU_sub b hb hbc) hsubT (hbc.trans ht3c.symm) (hU_card.trans ht10c.symm)
  apply pullback_coloring L e
  apply win _ (imageLinear hl e)
  intro a ha
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  have mt := Finset.mem_image_of_mem (Finset.map e.toEmbedding) hb
  have ma := Finset.mem_image_of_mem (Finset.map e.toEmbedding) hu
  have hp := comp_mem (imageLinear hl e) mt ma
  rw [he3, ht3] at hp
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (encode_lt _), ?_⟩
  rw [popK_eq_count 12 _ (encode_lt _), count_encode, Finset.card_map]
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨?_, hp⟩
  have hlo := lo u hu
  have hhi := hi u hu
  by_cases h3 : u.card = 3
  · right
    refine ⟨h3, ?_⟩
    apply and_3072_eq_zero_of_subset
    have hsubm : u.map e.toEmbedding ⊆ U.map e.toEmbedding :=
      Finset.map_subset_map.mpr (hU_sub u hu h3)
    rw [he10] at hsubm
    exact hsubm
  · left; omega

open Cert Gen

set_option maxRecDepth 20000 in set_option maxHeartbeats 16000000 in
private theorem c0 : Win 12 (unpackN 162 0xc00a009008808408208108088048028016005004804404204104084044024013803403203103083043023013002c02a029028828428228128026025024824424224124023022822422222122021821421221121020c20a2092082042022011c01a019018818418218118016015014814414214114013012812412212112011811411211111010c10a1091081041021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808408208107006806406206106005805405205105004c04a04904804404204103803403203103002c02a02902802402202101c01a01901801401201100c00a009007) :=
  tree_sound 12 (G 56 [sw 3 4,sw 3 5,sw 3 6,sw 3 7,sw 3 8,sw 3 9] [(112,2),(88,1),(104,0),(176,3),(208,3),(224,3),(152,1),(168,0),(200,0),(304,4),(336,4),(352,4),(400,4),(416,4),(448,4),(280,1),(296,0),(328,0),(392,0),(560,5),(592,5),(608,5),(656,5),(672,5),(704,5),(784,5),(800,5),(832,5),(896,5),(536,1),(552,0),(584,0),(648,0),(776,0)] (G 25 [sw 0 1,sw 0 2,sw 3 4,sw 3 5,sw 3 6,sw 3 7,sw 3 8,sw 3 9] [(26,0),(28,1),(49,3),(50,0),(52,1),(41,2),(42,0),(44,1),(81,4),(82,0),(84,1),(97,4),(98,0),(100,1),(73,2),(74,0),(76,1),(145,5),(146,0),(148,1),(161,5),(162,0),(164,1),(193,5),(194,0),(196,1),(137,2),(138,0),(140,1),(273,6),(274,0),(276,1),(289,6),(290,0),(292,1),(321,6),(322,0),(324,1),(385,6),(386,0),(388,1),(265,2),(266,0),(268,1),(529,7),(530,0),(532,1),(545,7),(546,0),(548,1),(577,7),(578,0),(580,1),(641,7),(642,0),(644,1),(769,7),(770,0),(772,1),(521,2),(522,0),(524,1)] (L 0x124695a87b432a819756a30728965816975049576a103852b7041a2364a0213) (G 98 [sw 1 2,sw 5 6,sw 5 7,sw 5 8,sw 5 9] [(100,0),(194,2),(196,0),(162,1),(164,0),(322,3),(324,0),(386,3),(388,0),(290,1),(292,0),(578,4),(580,0),(642,4),(644,0),(770,4),(772,0),(546,1),(548,0)] (G 42 [sw 1 2,sw 3 4,sw 5 6,sw 5 7,sw 5 8,sw 5 9] [(44,0),(50,1),(52,0),(74,2),(76,0),(82,1),(84,0),(138,3),(140,0),(146,1),(148,0),(266,4),(268,0),(274,1),(276,0),(522,5),(524,0),(530,1),(532,0)] (G 97 [sw 5 6,sw 5 7,sw 5 8,sw 5 9] [(193,1),(161,0),(321,2),(385,2),(289,0),(577,3),(641,3),(769,3),(545,0)] (L 0xa4387291659a176b8452b2613754885206937b4a579639421a5ba8916732b) (L 0x86354921a7b57216a3841a22754093610873429168b954a3a14b06a2571870)) (G 193 [sw 6 7,sw 6 8,sw 6 9] [(385,1),(321,0),(641,2),(769,2),(577,0)] (L 0xa82157394b54b973216a38499b22010767622b11a9a0531a5905659100baa8825766b484b873) (L 0x12549863ab8b6341297a66a900b22545373187a04a9a0821b997708ab57808666b253b514))) (G 140 [sw 3 4,sw 5 6,sw 7 8,sw 7 9,pm 0xba9874365201] [(148,0),(268,2),(276,0),(524,3),(532,0),(164,4),(196,1),(292,2),(324,1),(548,3),(580,1)] (G 138 [sw 3 4,sw 5 6,sw 7 8,sw 7 9,pm 0xba9874365201] [(146,0),(266,2),(274,0),(522,3),(530,0),(161,4),(193,1),(289,2),(321,1),(545,3),(577,1)] (L 0x753ba4682197156324ba066605554123ba80999328ba1464ba28701a971259585b067943) (L 0xa7613b582945926871b39666255b8b033127b303048211b9a07714a8b1569636a77a9a825004)) (G 289 [sw 5 6,sw 8 9,pm 0xba9846573012] [(321,0),(545,1),(577,0),(292,2),(324,0),(548,1),(580,0)] (L 0x12b3a96478a768412953b666977402229389584395aaa10b14aa1280581b6571267839b6340) (L 0x8b35a469725769432b8a266a7b44423000a12a99483511190a900128527b6a7816987b6543))))) (G 448 [sw 6 7,sw 6 8,sw 6 9] [(896,2),(704,1),(832,0)] (G 193 [sw 0 1,sw 0 2,sw 3 4,sw 3 5,sw 6 7,sw 6 8,sw 6 9,pm 0xba9876210543] [(194,0),(196,1),(385,5),(386,0),(388,1),(321,4),(322,0),(324,1),(641,6),(642,0),(644,1),(769,6),(770,0),(772,1),(577,4),(578,0),(580,1),(200,7),(208,2),(224,3),(328,7),(336,2),(352,3),(392,4),(400,2),(416,3),(584,7),(592,2),(608,3),(648,4),(656,2),(672,3),(776,5),(784,2),(800,3)] (G 73 [sw 0 1,sw 0 2,sw 3 4,sw 3 5,sw 6 7,sw 6 8,sw 6 9] [(74,0),(76,1),(81,2),(82,0),(84,1),(97,3),(98,0),(100,1),(137,4),(138,0),(140,1),(145,2),(146,0),(148,1),(161,3),(162,0),(164,1),(265,5),(266,0),(268,1),(273,2),(274,0),(276,1),(289,3),(290,0),(292,1),(521,6),(522,0),(524,1),(529,2),(530,0),(532,1),(545,3),(546,0),(548,1)] (L 0x1a8732945649267a581303527a9687465318204165a9a983210b956342470) (G 146 [sw 1 2,sw 4 5,sw 7 8,sw 7 9] [(148,0),(162,1),(164,0),(274,2),(276,0),(290,1),(292,0),(530,3),(532,0),(546,1),(548,0)] (L 0x9a5168247382b53471a66045521b3b7323077b9541548244a768691a8ba36698b029135ba80) (L 0x7482a356b98346b9251aba93333146100152582912a00a76a9110772939604475b7a8065b4478))) (G 328 [sw 3 4,sw 3 5,sw 6 7,sw 8 9] [(336,0),(352,1),(392,2),(400,0),(416,1),(584,3),(592,0),(608,1),(648,2),(656,0),(672,1)] (G 266 [sw 1 2,sw 3 4,sw 3 5,sw 8 9] [(268,0),(274,1),(276,0),(290,2),(292,0),(522,3),(524,0),(530,1),(532,0),(546,2),(548,0)] (G 322 [sw 1 2,sw 6 7,sw 8 9] [(324,0),(386,1),(388,0),(578,2),(580,0),(642,1),(644,0)] (B 769 (G 776 [sw 3 4,sw 3 5] [(784,0),(800,1)] (G 74 [sw 1 2,sw 3 4,sw 3 5,sw 6 7] [(76,0),(82,1),(84,0),(98,2),(100,0),(138,3),(140,0),(146,1),(148,0),(162,2),(164,0)] (L 0x82a3165794b142a5786944430267a2195265330908a70b7890291a6845082373b61) (L 0x7531a8942b876593214a0065b4342419a443221188ab90711b99bab8886a720765657563)) (L 0xb531a86429816b4a523797403126a0ba82443062191050a44a856697387057b798951813b)) (L 0x7931ab64258769b5213a6049213ab3418a5271199954a7886587a070873260604549b)) (G 776 [sw 3 4,sw 3 5] [(784,0),(800,1)] (L 0x72a369b584472a918b358ba890663135328933340566991b14bb47746645782b059a720208017a) (L 0xb52318976a5982a7b61319779643009a83a047663b10b65550440b8544a7b2894139a852))) (G 580 [sw 6 7] [(644,0)] (G 532 [sw 4 5] [(548,0)] (G 529 [sw 4 5] [(545,0)] (G 530 [sw 4 5] [(546,0)] (B 772 (G 84 [sw 4 5,sw 6 7] [(100,0),(148,1),(164,0)] (L 0x75b1a84926ba356928748288a544021931a96900777411b432140067683967a8b3521b36aa05) (L 0x6459b8273195674132b8000027115344482a18b377296a2319944001a82650a3867bb95)) (L 0x4526b8a7312164539a7831a0867559b47092a8638170190b01222555119048a0b62674)) (L 0x4b31a7652878b543219a2a668b35911900933222a417a4701162050a869808a84b7656943b)) (L 0x872b146a39ba32465718333a54900712164b805552192616889a0474a6778538a84b62a9503b)) (L 0x7a318b64294967b3218a288a5ab300619a10b35242417362711980409966008894a7355753b)) (L 0xb251378469734ba826910669aa800026451357ba58516147839110209698762905b27432aa7b))) (G 642 [sw 1 2,sw 4 5,pm 0xba9786210543] [(644,0),(784,2),(800,1)] (G 530 [sw 1 2,sw 4 5] [(532,0),(546,1),(548,0)] (G 146 [sw 1 2,sw 4 5,pm 0xba9786210543] [(148,0),(162,1),(164,0),(274,2),(276,0),(290,1),(292,0)] (G 578 [sw 1 2,sw 4 5,pm 0xba9786210543] [(580,0),(592,2),(608,1)] (G 522 [sw 1 2,sw 4 5,pm 0xba9786210543] [(524,0),(529,2),(545,1)] (L 0x5a7189624b246b371a856b66944489a073b111111922830573508a2ba40052647b76a5288309) (L 0x3451a86b2957632b81a4a66b449bb0712003a00b5512a98213779884465a0798676515a3)) (L 0x754b21698a39654271a82628bbb95804a11a03a33346078b1621a500577a63097b56578234)) (B 580 (L 0x64a7b23985914685a3b25aaa1110b38007b44745277802776783389b9236b5ba54a1a39256046081) (L 0x4a76b891538b1562473a21900031517216214637444465068528895abaa413279ab5b80))) (G 164 [pm 0xba9786210543] [(292,0)] (L 0x37682b519a83b67214a55b6444100a117999a291511a88854052b7398a80280b5539246b30347b36) (L 0x148a5639b2a17648b53967655304332879b739b2000353a9812460a7809051767586a4))) (G 276 [sw 4 5,pm 0xba2806543917] [(292,0),(784,1),(800,0)] (L 0x683a4927b5a3b2174568409751b5b33211b08b0264a72225b641b9880015160038834a697254936a) (L 0x8b3a27491626a79814b543a61000511395375305248417947028b83335b6867a85aa902))))) (G 521 [sw 0 1,sw 0 2,sw 3 4,sw 3 5,sw 6 7,sw 6 8,pm 0xba9543876210,pm 0xba9543210876] [(522,0),(524,1),(529,2),(530,0),(532,1),(545,3),(546,0),(548,1),(577,6),(578,0),(580,1),(641,4),(642,0),(644,1),(769,5),(770,0),(772,1),(584,7),(592,2),(608,3),(648,4),(656,2),(672,3),(776,5),(784,2),(800,3)] (G 73 [sw 0 1,sw 0 2,sw 3 4,sw 3 5,sw 6 7,sw 6 8] [(74,0),(76,1),(81,2),(82,0),(84,1),(97,3),(98,0),(100,1),(137,4),(138,0),(140,1),(145,2),(146,0),(148,1),(161,3),(162,0),(164,1),(265,5),(266,0),(268,1),(273,2),(274,0),(276,1),(289,3),(290,0),(292,1)] (L 0x49876531b2a315498267098765321a217658026543132496a835780914a) (L 0x982a643b1773918b5462b461285a30a49a1566127129775738886ba3b123b957483024595a690)) (G 578 [sw 1 2,sw 4 5,sw 6 7,sw 6 8,pm 0xba9876210543] [(580,0),(642,2),(644,0),(770,3),(772,0),(592,4),(608,1),(656,2),(672,1),(784,3),(800,1)] (G 82 [sw 1 2,sw 4 5,sw 6 7,sw 6 8] [(84,0),(98,1),(100,0),(146,2),(148,0),(162,1),(164,0),(274,3),(276,0),(290,1),(292,0)] (L 0x71ba985426872b45193ab516062a392a98a003423681177a460835346870872b705194a4b) (L 0xba537291864397186ab28302556917a1200065547b479b64b07a02806428845a9b329a67523)) (G 145 [sw 4 5,sw 7 8,pm 0xba9543876201] [(161,0),(273,1),(289,0),(146,2),(162,0),(274,1),(290,0)] (L 0x57ba214968368952741a48a1467207479b73aba8520a2900661a91a5811b4456273896b50583) (L 0xa875643b19213498a7b535564890445718203335990440a715a065b651883b97a6217b36982)))))) _ (by decide +kernel)
set_option maxRecDepth 20000 in set_option maxHeartbeats 16000000 in
private theorem win12_3 : Win 12 (rootList10) := by
  have h : rootList10 = unpackN 162 0xc00a009008808408208108088048028016005004804404204104084044024013803403203103083043023013002c02a029028828428228128026025024824424224124023022822422222122021821421221121020c20a2092082042022011c01a019018818418218118016015014814414214114013012812412212112011811411211111010c10a1091081041021010e00d00c80c40c20c10c00b00a80a40a20a10a009809409209109008c08a08908808408208107006806406206106005805405205105004c04a04904804404204103803403203103002c02a02902802402202101c01a01901801401201100c00a009007 := by decide +kernel
  rw [h]
  exact c0

end OrbitColor12

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
  classical
  intro L _ hlo hlin _ hhi _ hge4 hU hno5 hno4
  have hle3 : ∀ b ∈ L, b.card ≤ 3 := by
    intro b hb
    have h1 := hhi b hb
    have h5 : b.card ≠ 5 := fun e => by
      have hm : b ∈ L.filter (fun x => x.card = 5) := Finset.mem_filter.mpr ⟨hb, e⟩
      have := Finset.card_pos.mpr ⟨b, hm⟩
      omega
    have h4 : b.card ≠ 4 := fun e => by
      have hm : b ∈ L.filter (fun x => x.card = 4) := Finset.mem_filter.mpr ⟨hb, e⟩
      have := Finset.card_pos.mpr ⟨b, hm⟩
      omega
    omega
  have hnon : (L.filter fun b => 3 ≤ b.card).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨b, hb⟩ := hnon
  have hbL : b ∈ L := (Finset.mem_filter.mp hb).1
  have hbc : b.card = 3 := le_antisymm (hle3 b hbL) (Finset.mem_filter.mp hb).2
  set U := (L.filter fun b => 3 ≤ b.card).biUnion id
  have hU_sub : ∀ x ∈ L, x.card = 3 → x ⊆ U := by
    intro x hx hx3 v hv
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, hv⟩
  have hcol : OrbitColor12.Colored L :=
    OrbitColor12.from_root10 OrbitColor12.win12_3 L
      (by intro a ha b hb hne; convert hlin a ha b hb hne)
      hlo hle3 U (by convert hU) hU_sub b hbL hbc
  obtain ⟨c, hc⟩ := hcol
  refine ⟨c, ?_⟩
  intro A B hne hi
  apply hc A B hne
  convert hi
