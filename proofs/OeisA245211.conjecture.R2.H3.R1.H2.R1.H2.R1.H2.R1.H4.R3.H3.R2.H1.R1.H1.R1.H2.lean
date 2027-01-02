import OMAReductions.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1
import Mathlib

namespace A245211H2
open Finset
open scoped Fin.CommRing

private def foldVal {r : ℕ} [NeZero r] (d : Fin r → ℕ) (i : Fin r) : ℕ :=
  (List.range r).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

private def foldPrefix {r : ℕ} [NeZero r] (d : Fin r → ℕ) (k : ℕ) (i : Fin r) : ℕ :=
  (List.range k).foldl (fun s (j : ℕ) => d (i + (Nat.cast j : Fin r)) * s + 2 ^ j) 0

private theorem foldPrefix_succ {r : ℕ} [NeZero r] (d : Fin r → ℕ) (k : ℕ) (i : Fin r) :
    foldPrefix d (k + 1) i = d (i + (Nat.cast k : Fin r)) * foldPrefix d k i + 2 ^ k := by
  simp [foldPrefix, List.range_succ]

private theorem foldPrefix_shift {r : ℕ} [NeZero r] (d : Fin r → ℕ) (k : ℕ) (i : Fin r) :
    foldPrefix d (k + 1) i =
      (∏ j ∈ Finset.Ico 1 (k + 1), d (i + (Nat.cast j : Fin r))) + 2 * foldPrefix d k (i + 1) := by
  induction k with
  | zero =>
    simp [foldPrefix]
  | succ k ih =>
    rw [foldPrefix_succ, ih, foldPrefix_succ]
    have hprod : (∏ j ∈ Finset.Ico 1 (k + 2), d (i + (Nat.cast j : Fin r))) =
        d (i + (Nat.cast (k + 1) : Fin r)) * ∏ j ∈ Finset.Ico 1 (k + 1), d (i + (Nat.cast j : Fin r)) := by
      rw [show k + 2 = (k + 1) + 1 from rfl, Finset.prod_Ico_succ_top (by omega), mul_comm]
    have hidx : (i + 1) + (Nat.cast k : Fin r) = i + (Nat.cast (k + 1) : Fin r) := by
      push_cast; ring
    rw [hprod, hidx, pow_succ']
    ring

private theorem foldVal_step {r : ℕ} [NeZero r] (hr : 1 ≤ r) (d : Fin r → ℕ)
    (hprod : (∏ i, d i) = 2 ^ r + 1) (i : Fin r) :
    2 * foldVal d (i + 1) + 1 = d i * foldVal d i := by
  have h1 : foldVal d i = foldPrefix d ((r - 1) + 1) i := by
    simp [foldVal, foldPrefix, Nat.sub_add_cancel hr]
  have h2 : foldVal d (i + 1) = foldPrefix d ((r - 1) + 1) (i + 1) := by
    simp [foldVal, foldPrefix, Nat.sub_add_cancel hr]
  rw [h1, foldPrefix_shift, h2, foldPrefix_succ]
  have hfull : d i * (∏ j ∈ Finset.Ico 1 r, d (i + (Nat.cast j : Fin r))) = ∏ x : Fin r, d x := by
    have h0 : ∏ j ∈ Finset.Ico 0 r, d (i + (Nat.cast j : Fin r)) =
        d i * ∏ j ∈ Finset.Ico 1 r, d (i + (Nat.cast j : Fin r)) := by
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega)]
      simp
    rw [← h0, Nat.Ico_zero_eq_range, ← Fin.prod_univ_eq_prod_range]
    have hcast : ∀ j : Fin r, (Nat.cast j.val : Fin r) = j := fun j => Fin.cast_val_eq_self j
    simp_rw [hcast]
    exact Fintype.prod_equiv (Equiv.addLeft i) _ d (fun _ => rfl)
  have hwrap : (i + 1) + (Nat.cast (r - 1) : Fin r) = i := by
    have hr0 : (Nat.cast r : Fin r) = 0 := by
      apply Fin.ext; simp
    calc (i + 1) + (Nat.cast (r - 1) : Fin r)
        = i + ((Nat.cast (r - 1) : Fin r) + (Nat.cast 1 : Fin r)) := by push_cast; ring
      _ = i + (Nat.cast ((r - 1) + 1) : Fin r) := by push_cast; rfl
      _ = i + (Nat.cast r : Fin r) := by rw [Nat.sub_add_cancel hr]
      _ = i := by rw [hr0, add_zero]
  rw [Nat.sub_add_cancel hr] at *
  rw [mul_add (d i), hfull, hprod, hwrap]
  have h2r : 2 * 2 ^ (r - 1) = 2 ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr]
  rw [← h2r]
  ring

private def tokenMultiplier {ι : Type*} [DecidableEq ι] (L : List ℕ)
    (pos : Fin L.length → ι) (i : ι) : ℕ :=
  ∏ j : Fin L.length, if pos j = i then L[j] else 1

private theorem allocate_prime_tokens {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List ℕ) (hL : ∀ q ∈ L, Nat.Prime q)
    (d : ι → ℕ) (hprod : (∏ i, d i) = L.prod) :
    ∃ pos : Fin L.length → ι, ∀ i, d i = tokenMultiplier L pos i := by
  classical
  revert hprod d hL
  induction L with
  | nil =>
    intro hL d hprod
    refine ⟨Fin.elim0, fun i => ?_⟩
    have hdiv : d i ∣ 1 := by
      simpa only [hprod, List.prod_nil] using (dvd_prod_of_mem d (mem_univ i))
    simpa [tokenMultiplier] using hdiv
  | cons q L ih =>
    intro hL d hprod
    have hq : q.Prime := hL q (by simp)
    have htailprime : ∀ t ∈ L, t.Prime := fun t ht => hL t (by simp [ht])
    have hqdiv : q ∣ ∏ i, d i := by
      rw [hprod, List.prod_cons]; exact dvd_mul_right q L.prod
    obtain ⟨a, _, ha⟩ := (hq.prime.dvd_finsetProd_iff d).mp hqdiv
    obtain ⟨c, hc⟩ := ha
    let rest : ι → ℕ := fun i => if a = i then c else d i
    have hpoint (i : ι) : d i = (if a = i then q else 1) * rest i := by
      by_cases hai : a = i
      · subst i; simpa [rest] using hc
      · simp [rest, hai]
    have hsplit : (∏ i, d i) = q * ∏ i, rest i := by
      calc (∏ i, d i) = ∏ i, ((if a = i then q else 1) * rest i) := prod_congr rfl fun i _ => hpoint i
        _ = (∏ i : ι, if a = i then q else 1) * ∏ i, rest i := prod_mul_distrib
        _ = q * ∏ i, rest i := by simp
    have hrest : (∏ i, rest i) = L.prod := by
      apply Nat.eq_of_mul_eq_mul_left hq.pos
      rw [← hsplit, hprod, List.prod_cons]
    obtain ⟨pos, hpos⟩ := ih htailprime rest hrest
    refine ⟨Fin.cons a pos, fun i => ?_⟩
    rw [hpoint i, hpos i]
    simp [tokenMultiplier, Fin.prod_univ_succ]

private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.two_mul, pow_add, ← Nat.mul_mod (a ^ n) (a ^ n) m]
    · simp only [Nat.bit_true, ↓reduceIte]
      rw [Nat.two_mul, pow_succ, pow_add, ← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def certificates : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨2003, 5, [2, 7, 11, 13]⟩,
  ⟨2731, 3, [2, 3, 5, 7, 13]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨1277, 2, [2, 2, 11, 29]⟩,
  ⟨6156182033, 3, [2, 2, 2, 2, 7, 7, 11, 13, 43, 1277]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨8311, 3, [2, 3, 5, 277]⟩,
  ⟨36452047, 3, [2, 3, 17, 43, 8311]⟩,
  ⟨10425285443, 5, [2, 11, 13, 36452047]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨253501, 2, [2, 2, 3, 5, 5, 5, 13, 13]⟩,
  ⟨5577023, 5, [2, 11, 253501]⟩,
  ⟨479623979, 2, [2, 43, 5577023]⟩,
  ⟨15500487753323, 5, [2, 11, 13, 113, 479623979]⟩,
  ⟨11161, 7, [2, 2, 2, 3, 3, 5, 31]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨715827883, 5, [2, 3, 7, 11, 31, 151, 331]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨199, 3, [2, 3, 3, 11]⟩,
  ⟨797, 2, [2, 2, 199]⟩,
  ⟨2247541, 10, [2, 2, 3, 5, 47, 797]⟩,
  ⟨5947603221397891, 7, [2, 3, 5, 13, 13, 31, 113, 149, 2247541]⟩,
  ⟨3889, 11, [2, 2, 2, 2, 3, 3, 3, 3, 3]⟩,
  ⟨108893, 3, [2, 2, 7, 3889]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨352459, 2, [2, 3, 3, 3, 61, 107]⟩,
  ⟨71901637, 2, [2, 2, 3, 17, 352459]⟩,
  ⟨29126056043168521, 7, [2, 2, 2, 3, 5, 31, 108893, 71901637]⟩
]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem certificates_valid : checkAll certificates [] = true := by decide

private theorem certified {factors : List ℕ}
    (h : factors.all (fun p => (certificates.map Certificate.prime).contains p) = true) :
    ∀ p ∈ factors, Nat.Prime p := by
  intro p hp
  apply checkAll_sound certificates [] (by simp) certificates_valid
  simpa only [List.contains_eq_mem, decide_eq_true_eq] using (List.all_eq_true.mp h p hp)

private theorem quietBlock_gen (K r B M : ℕ) (hKM : K < M) (pos : Fin K → Fin r) :
    ∃ t : ℕ, t < M ∧ ∀ j : Fin K, (pos j).val / B ≠ t := by
  let used := Finset.univ.image (fun i : Fin K => (pos i).val / B)
  have size : used.card ≤ K := by
    simpa using (Finset.card_image_le (s := Finset.univ) (f := fun i : Fin K => (pos i).val / B))
  by_contra! h
  have sub : Finset.range M ⊆ used := by
    intro t ht
    obtain ⟨j, hj⟩ := h t (Finset.mem_range.mp ht)
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩
  have hle := Finset.card_le_card sub
  simp at hle
  omega

private theorem mod_step_eq (q inv2 : ℕ) (hq : 1 < q) (hinv : 2 * inv2 % q = 1)
    {a b c : ℕ} (heq : 2 * b + 1 = a * c) :
    b % q = ((a % q * (c % q) + (q - 1)) * inv2) % q := by
  have h1 : (2 * b + 1) % q = (a * c) % q := congrArg (· % q) heq
  have h2 : ((2 * b + 1 + (q - 1)) * inv2) % q = ((a % q * (c % q) + (q - 1)) * inv2) % q := by
    rw [Nat.mul_mod, Nat.add_mod (2 * b + 1), h1, Nat.mul_mod a c, ← Nat.add_mod, ← Nat.mul_mod]
  have h3 : (2 * b + 1 + (q - 1)) * inv2 = (2 * inv2) * b + q * inv2 := by
    have : 1 + (q - 1) = q := by omega
    calc (2 * b + 1 + (q - 1)) * inv2 = (2 * b + (1 + (q - 1))) * inv2 := by ring
      _ = (2 * b + q) * inv2 := by rw [this]
      _ = (2 * inv2) * b + q * inv2 := by ring
  rw [h3, Nat.add_mul_mod_self_left, Nat.mul_mod (2 * inv2), hinv, one_mul, Nat.mod_mod] at h2
  exact h2

private def bitMask (K : ℕ) (P : Fin K → Bool) : ℕ :=
  ∑ j : Fin K, if P j then 2 ^ j.val else 0

private theorem bitMask_lt (K : ℕ) (P : Fin K → Bool) : bitMask K P < 2 ^ K := by
  induction K with
  | zero => simp [bitMask]
  | succ K ih =>
    simp only [bitMask, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt := ih (fun j => P j.castSucc)
    simp only [bitMask] at hlt
    have hlast : (if P (Fin.last K) = true then 2 ^ K else 0) ≤ 2 ^ K := by split_ifs <;> omega
    have : 2 ^ (K + 1) = 2 ^ K + 2 ^ K := by rw [pow_succ]; ring
    omega

private theorem testBit_bitMask (K : ℕ) (P : Fin K → Bool) (i : ℕ) :
    (bitMask K P).testBit i = if h : i < K then P ⟨i, h⟩ else false := by
  induction K generalizing i with
  | zero => simp [bitMask]
  | succ K ih =>
    simp only [bitMask, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlow : ∑ j : Fin K, (if P j.castSucc = true then 2 ^ j.val else 0) < 2 ^ K :=
      bitMask_lt K (fun j => P j.castSucc)
    have hmul : (if P (Fin.last K) = true then 2 ^ K else 0) =
        2 ^ K * (if P (Fin.last K) = true then 1 else 0) := by split_ifs <;> simp
    rw [hmul, add_comm, Nat.testBit_two_pow_mul_add _ hlow]
    by_cases hi : i < K
    · simp only [hi, ↓reduceIte, show i < K + 1 by omega, ↓reduceDIte]
      have hih := ih (fun j => P j.castSucc) i
      simp only [bitMask, hi, ↓reduceDIte] at hih
      exact hih
    · by_cases hik : i = K
      · subst i
        simp only [lt_irrefl, ↓reduceIte, Nat.sub_self, show K < K + 1 by omega, ↓reduceDIte]
        change (if P (Fin.last K) = true then 1 else 0).testBit 0 = P (Fin.last K)
        cases hP : P (Fin.last K) <;> simp
      · have hne : i - K ≠ 0 := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
        simp only [hi, ↓reduceIte, show ¬ (i < K + 1) by omega, ↓reduceDIte, hm]
        cases hP : P (Fin.last K) <;> simp [Nat.testBit_succ]

private theorem bitMask_and_self (K : ℕ) (P Q : Fin K → Bool)
    (hPQ : ∀ j, P j = true → Q j = true) :
    (bitMask K P &&& bitMask K Q) = bitMask K P := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_bitMask, testBit_bitMask]
  split_ifs with hi
  · cases hP : P ⟨i, hi⟩
    · simp
    · simp [hPQ ⟨i, hi⟩ hP]
  · simp

private theorem bitMask_xor_eq (K : ℕ) (P Q R : Fin K → Bool)
    (hPQR : ∀ j, xor (P j) (Q j) = R j) :
    (bitMask K P ^^^ bitMask K Q) = bitMask K R := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_bitMask, testBit_bitMask, testBit_bitMask]
  split_ifs with hi
  · exact hPQR ⟨i, hi⟩
  · simp

private theorem bitMask_all_true (K : ℕ) :
    bitMask K (fun _ => true) = 2 ^ K - 1 := by
  induction K with
  | zero => simp [bitMask]
  | succ K ih =>
    simp only [bitMask, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ↓reduceIte] at ih ⊢
    rw [ih]
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    rw [pow_succ]
    omega

private theorem foldl_prod_eq_fin_prod (L : List ℕ) (K : ℕ) (hK : L.length = K) (m : ℕ) :
    (List.range K).foldl (fun acc j => if m.testBit j then acc * L.getD j 1 else acc) 1 =
      ∏ j : Fin K, if m.testBit j.val then L[j.val]'(by omega) else 1 := by
  have aux : ∀ n,
      (List.range n).foldl (fun acc j => if m.testBit j then acc * L.getD j 1 else acc) 1 =
        ∏ j ∈ Finset.range n, if m.testBit j then L.getD j 1 else 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, Finset.prod_range_succ]
      split_ifs <;> simp
  rw [aux K, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hj : j.val < L.length := by omega
  simp [List.getD_eq_getElem?_getD, hj]


private inductive BTree
  | leaf
  | single (v : ℕ)
  | node (v : ℕ) (l r : BTree)

private def BTree.mem (x : ℕ) : BTree → Bool
  | .leaf => false
  | .single v => x == v
  | .node v l r => if x == v then true else if x < v then l.mem x else r.mem x

private def BTree.all (p : ℕ → Bool) : BTree → Bool
  | .leaf => true
  | .single v => p v
  | .node v l r => p v && l.all p && r.all p

private theorem BTree.all_of_mem {p : ℕ → Bool} {t : BTree} {x : ℕ}
    (hall : t.all p = true) (hmem : t.mem x = true) : p x = true := by
  induction t with
  | leaf => simp [BTree.mem] at hmem
  | single v =>
    simp only [BTree.mem, beq_iff_eq] at hmem
    subst hmem; exact hall
  | node v l r ihl ihr =>
    simp only [BTree.all, Bool.and_eq_true] at hall
    simp only [BTree.mem] at hmem
    by_cases hxv : (x == v) = true
    · have : x = v := beq_iff_eq.mp hxv
      subst this; exact hall.1.1
    · simp only [hxv, Bool.false_eq_true, ↓reduceIte] at hmem
      split_ifs at hmem
      · exact ihl hall.1.2 hmem
      · exact ihr hall.2 hmem

section Case155

private abbrev primes155 : List ℕ :=
  [3, 11, 11161, 715827883, 5947603221397891, 29126056043168521]

private theorem primes155_prime : ∀ p ∈ primes155, Nat.Prime p := certified (by decide)

private def b155_0_3 : BTree := (.node 44341 (.node 26313 (.node 13466 (.node 8923 (.node 7231 (.node 6853 (.node 6131 (.node 5941 (.single 5436) (.single 5946)) (.node 6328 (.single 6156) .leaf)) (.node 7058 (.node 6926 (.single 6923) (.single 7043)) (.node 7221 (.single 7068) .leaf))) (.node 8236 (.node 8078 (.node 7241 (.single 7236) (.single 8058)) (.node 8153 (.single 8083) .leaf)) (.node 8468 (.node 8448 (.single 8446) .leaf) (.node 8921 (.single 8918) .leaf)))) (.node 11141 (.node 10451 (.node 9218 (.node 8986 (.single 8971) (.single 9213)) (.node 10441 (.single 9233) .leaf)) (.node 10696 (.node 10461 (.single 10456) (.single 10686)) (.node 10776 (.single 10756) .leaf))) (.node 12176 (.node 11681 (.node 11221 (.single 11161) (.single 11546)) (.node 12171 (.single 11686) .leaf)) (.node 13206 (.node 12981 (.single 12961) .leaf) (.node 13226 (.single 13221) .leaf))))) (.node 18933 (.node 17276 (.node 16621 (.node 15641 (.node 14756 (.single 14746) (.single 15636)) (.node 16596 (.single 16303) .leaf)) (.node 16726 (.node 16716 (.single 16706) (.single 16721)) (.node 16933 (.single 16898) .leaf))) (.node 18368 (.node 18226 (.node 17871 (.single 17281) (.single 18091)) (.node 18363 (.single 18233) .leaf)) (.node 18441 (.node 18436 (.single 18421) .leaf) (.node 18863 (.single 18471) .leaf)))) (.node 23273 (.node 20731 (.node 19488 (.node 19473 (.single 19086) (.single 19483)) (.node 20726 (.single 19493) .leaf)) (.node 21313 (.node 21058 (.single 20788) .leaf) (.node 23268 (.single 21863) .leaf))) (.node 24918 (.node 23931 (.node 23911 (.single 23376) (.single 23916)) (.node 24803 (.single 24793) .leaf)) (.node 26121 (.node 25968 (.single 25963) .leaf) (.node 26308 (.single 26298) .leaf)))))) (.node 34998 (.node 32771 (.node 28476 (.node 26833 (.node 26558 (.node 26551 (.single 26318) (.single 26556)) (.node 26786 (.single 26563) .leaf)) (.node 27838 (.node 26843 (.single 26838) (.single 26938)) (.node 28266 (.single 28103) .leaf))) (.node 30016 (.node 29386 (.node 28758 (.single 28743) (.single 28768)) (.node 29918 (.single 29903) .leaf)) (.node 30551 (.node 30541 (.single 30026) .leaf) (.node 31793 (.single 31078) .leaf)))) (.node 33378 (.node 33176 (.node 33068 (.node 32898 (.single 32786) (.single 33053)) (.node 33166 (.single 33156) .leaf)) (.node 33331 (.node 33273 (.single 33263) .leaf) (.node 33353 (.single 33348) .leaf))) (.node 34541 (.node 33941 (.node 33471 (.single 33383) (.single 33936)) (.node 33981 (.single 33956) .leaf)) (.node 34646 (.node 34636 (.single 34623) .leaf) (.node 34988 (.single 34648) .leaf))))) (.node 41083 (.node 37286 (.node 36188 (.node 35661 (.node 35656 (.single 35031) (.single 35658)) (.node 36133 (.single 35663) .leaf)) (.node 36883 (.node 36843 (.single 36536) (.single 36878)) (.node 36948 (.single 36888) .leaf))) (.node 39563 (.node 38843 (.node 38828 (.single 37301) (.single 38838)) (.node 39036 (.single 38848) .leaf)) (.node 40596 (.node 40571 (.single 39573) .leaf) (.node 41078 (.single 41068) .leaf)))) (.node 42871 (.node 41628 (.node 41331 (.node 41183 (.single 41088) (.single 41193)) (.node 41576 (.single 41571) .leaf)) (.node 41753 (.node 41743 (.single 41733) .leaf) (.node 42861 (.single 41943) .leaf))) (.node 43673 (.node 43351 (.node 42898 (.single 42883) (.single 42903)) (.node 43658 (.single 43491) .leaf)) (.node 44271 (.node 44163 (.single 43881) .leaf) (.node 44336 (.single 44273) .leaf))))))) (.node 71561 (.node 64041 (.node 59161 (.node 54833 (.node 53058 (.node 52836 (.node 44581 (.single 44561) (.single 52821)) (.node 53038 (.single 52846) .leaf)) (.node 54411 (.node 54248 (.single 53858) (.single 54396)) (.node 54823 (.single 54421) .leaf))) (.node 57288 (.node 56923 (.node 55013 (.single 54998) (.single 55506)) (.node 57268 (.single 56958) .leaf)) (.node 58123 (.node 58113 (.single 57881) .leaf) (.node 58618 (.single 58476) .leaf)))) (.node 60786 (.node 59946 (.node 59358 (.node 59181 (.single 59163) (.single 59353)) (.node 59941 (.single 59811) .leaf)) (.node 60748 (.node 60058 (.single 60038) (.single 60738)) (.node 60758 (.single 60753) .leaf))) (.node 62891 (.node 61753 (.node 61376 (.single 61366) (.single 61491)) (.node 62366 (.single 61963) .leaf)) (.node 63643 (.node 63441 (.single 63433) .leaf) (.node 64026 (.single 63958) .leaf))))) (.node 67896 (.node 66491 (.node 64251 (.node 64221 (.node 64181 (.single 64176) (.single 64201)) (.node 64246 (.single 64231) .leaf)) (.node 65968 (.node 64851 (.single 64846) (.single 65963)) (.node 66478 (.single 66476) .leaf))) (.node 66983 (.node 66743 (.node 66723 (.single 66498) (.single 66738)) (.node 66871 (.single 66861) .leaf)) (.node 67876 (.node 67291 (.single 67276) .leaf) (.node 67891 (.single 67886) .leaf)))) (.node 68978 (.node 68421 (.node 68273 (.node 68141 (.single 68136) (.single 68263)) (.node 68416 (.single 68411) .leaf)) (.node 68871 (.node 68856 (.single 68516) .leaf) (.node 68973 (.single 68963) .leaf))) (.node 69681 (.node 69278 (.node 69063 (.single 68983) (.single 69088)) (.node 69416 (.single 69298) .leaf)) (.node 70793 (.node 70068 (.single 69743) .leaf) (.node 71388 (.single 70798) .leaf)))))) (.node 84643 (.node 78466 (.node 73996 (.node 71958 (.node 71761 (.node 71608 (.single 71571) (.single 71743)) (.node 71953 (.single 71938) .leaf)) (.node 73493 (.node 73473 (.single 71988) (.single 73488)) (.node 73848 (.single 73828) .leaf))) (.node 76308 (.node 74851 (.node 74476 (.single 74001) (.single 74841)) (.node 74961 (.single 74956) .leaf)) (.node 76671 (.node 76333 (.single 76323) .leaf) (.node 78461 (.single 78421) .leaf)))) (.node 83208 (.node 81956 (.node 80736 (.node 78526 (.single 78498) (.single 79261)) (.node 81783 (.single 80846) .leaf)) (.node 82903 (.node 81993 (.single 81966) .leaf) (.node 83206 (.single 83203) .leaf))) (.node 83543 (.node 83331 (.node 83311 (.single 83223) (.single 83321)) (.node 83533 (.single 83521) .leaf)) (.node 84231 (.node 84096 (.single 84081) .leaf) (.node 84241 (.single 84236) .leaf))))) (.node 89036 (.node 86683 (.node 86288 (.node 85923 (.node 85078 (.single 85073) (.single 85903)) (.node 86133 (.single 86113) .leaf)) (.node 86601 (.node 86303 (.single 86301) (.single 86596)) (.node 86673 (.single 86616) .leaf))) (.node 88153 (.node 86988 (.node 86703 (.single 86693) (.single 86708)) (.node 88058 (.single 87171) .leaf)) (.node 88541 (.node 88436 (.single 88163) .leaf) (.node 89011 (.single 88548) .leaf)))) (.node 91396 (.node 90696 (.node 89316 (.node 89073 (.single 89063) (.single 89311)) (.node 90081 (.single 90066) .leaf)) (.node 90716 (.node 90711 (.single 90706) .leaf) (.node 90778 (.single 90763) .leaf))) (.node 94178 (.node 93128 (.node 93108 (.single 91406) (.single 93113)) (.node 93273 (.single 93248) .leaf)) (.node 94421 (.node 94183 (.single 94181) .leaf) (.node 94636 (.single 94616) .leaf))))))))
private def b155_0_7 : BTree := (.node 35566 (.node 18581 (.node 9968 (.node 9296 (.node 8726 (.single 8721) (.single 8741)) (.node 9963 (.single 9301) .leaf)) (.node 18556 (.node 16306 (.single 9973) .leaf) (.node 18576 (.single 18571) .leaf))) (.node 29141 (.node 21433 (.node 18993 (.single 18983) (.single 21428)) (.node 29131 (.single 21448) .leaf)) (.node 30651 (.node 30636 (.single 29151) .leaf) (.node 33661 (.single 30656) .leaf)))) (.node 62818 (.node 55556 (.node 44566 (.node 38008 (.single 35591) (.single 43188)) (.node 44586 (.single 44576) .leaf)) (.node 58303 (.node 58288 (.single 55566) .leaf) (.node 62813 (.single 58308) .leaf))) (.node 74828 (.node 66313 (.node 64083 (.single 64058) (.single 66298)) (.node 66323 (.single 66318) .leaf)) (.node 89158 (.node 84766 (.single 79586) .leaf) (.node 89178 (.single 89173) .leaf)))))
private def b155_0_11 : BTree := (.node 56534 (.node 30934 (.node 17774 (.node 10744 (.node 7959 (.node 6534 (.node 5774 (.single 5754) (.single 6524)) (.node 6614 (.single 6609) .leaf)) (.node 9954 (.node 8779 (.single 8759) (.single 8954)) (.node 10734 (.single 9989) .leaf))) (.node 14399 (.node 11909 (.node 11494 (.single 11339) (.single 11509)) (.node 12214 (.single 11934) .leaf)) (.node 16529 (.node 15954 (.single 14854) .leaf) (.node 16554 (.single 16549) .leaf)))) (.node 25564 (.node 18619 (.node 18089 (.node 18069 (.single 17779) (.single 18074)) (.node 18609 (.single 18594) .leaf)) (.node 20869 (.node 20014 (.single 19944) .leaf) (.node 20894 (.single 20884) .leaf))) (.node 29219 (.node 26474 (.node 25739 (.single 25574) (.single 25754)) (.node 28069 (.single 26494) .leaf)) (.node 30689 (.node 30674 (.single 29434) .leaf) (.node 30929 (.single 30919) .leaf))))) (.node 39889 (.node 34919 (.node 32129 (.node 31304 (.node 31179 (.single 30939) (.single 31184)) (.node 32124 (.single 31569) .leaf)) (.node 34159 (.node 34149 (.single 34134) .leaf) (.node 34534 (.single 34524) .leaf))) (.node 35934 (.node 35559 (.node 34929 (.single 34924) (.single 35024)) (.node 35804 (.single 35799) .leaf)) (.node 36259 (.node 36254 (.single 35944) .leaf) (.node 37299 (.single 37284) .leaf)))) (.node 44659 (.node 44204 (.node 43459 (.node 40974 (.single 40029) (.single 41194)) (.node 44184 (.single 43464) .leaf)) (.node 44444 (.node 44439 (.single 44429) .leaf) (.node 44639 (.single 44449) .leaf))) (.node 50599 (.node 45009 (.node 44989 (.single 44794) (.single 45004)) (.node 50589 (.single 45039) .leaf)) (.node 52244 (.node 50959 (.single 50714) .leaf) (.node 54974 (.single 53514) .leaf)))))) (.node 71834 (.node 64814 (.node 62804 (.node 60504 (.node 57994 (.node 56554 (.single 56539) (.single 57989)) (.node 58439 (.single 58424) .leaf)) (.node 61109 (.node 61089 (.single 60829) .leaf) (.node 62119 (.single 62114) .leaf))) (.node 63139 (.node 62904 (.node 62819 (.single 62814) (.single 62824)) (.node 63119 (.single 62929) .leaf)) (.node 64464 (.node 64434 (.single 64429) .leaf) (.node 64799 (.single 64469) .leaf)))) (.node 68144 (.node 67259 (.node 66384 (.node 65059 (.single 64819) (.single 66369)) (.node 67249 (.single 66389) .leaf)) (.node 67364 (.node 67269 (.single 67264) .leaf) (.node 68034 (.single 67374) .leaf))) (.node 69734 (.node 69369 (.node 69084 (.single 69069) (.single 69344)) (.node 69649 (.single 69639) .leaf)) (.node 69859 (.node 69849 (.single 69839) .leaf) (.node 70974 (.single 70049) .leaf))))) (.node 83454 (.node 77049 (.node 75069 (.node 72834 (.node 71849 (.single 71844) (.single 71854)) (.node 75034 (.single 74304) .leaf)) (.node 76509 (.node 75909 (.single 75894) .leaf) (.node 76614 (.single 76604) .leaf))) (.node 79754 (.node 77899 (.node 77259 (.single 77069) (.single 77279)) (.node 79744 (.single 77909) .leaf)) (.node 79779 (.node 79774 (.single 79764) .leaf) (.node 82824 (.single 80059) .leaf)))) (.node 87394 (.node 84699 (.node 84049 (.node 83469 (.single 83464) (.single 83474)) (.node 84624 (.single 84604) .leaf)) (.node 86919 (.node 85064 (.single 84854) .leaf) (.node 87339 (.single 86929) .leaf))) (.node 89379 (.node 89274 (.node 88409 (.single 88404) (.single 89264)) (.node 89284 (.single 89279) .leaf)) (.node 90014 (.node 90009 (.single 89974) .leaf) (.node 90079 (.single 90019) .leaf)))))))
private def b155_0_15 : BTree := (.node 60929 (.node 40564 (.node 36484 (.node 15744 (.single 15739) (.single 15749)) (.node 36504 (.single 36494) .leaf)) (.node 51094 (.node 51079 (.single 51074) .leaf) (.node 60924 (.single 60909) .leaf))) (.node 78014 (.node 72894 (.node 72884 (.single 60934) .leaf) (.node 78009 (.single 77994) .leaf)) (.node 82924 (.node 81299 (.single 81294) .leaf) (.node 86519 (.single 82949) .leaf))))
private def b155_0_19 : BTree := (.node 59668 (.node 36238 (.node 27321 (.node 23653 (.node 8223 (.single 8218) (.single 23638)) (.node 27311 (.single 23658) .leaf)) (.node 30771 (.node 30758 (.single 30753) (.single 30763)) (.node 30791 (.single 30776) .leaf))) (.node 54598 (.node 44026 (.node 36258 (.single 36253) (.single 44021)) (.node 54588 (.single 54578) .leaf)) (.node 56871 (.node 56861 (.single 56851) .leaf) (.node 59653 (.single 59648) .leaf)))) (.node 79551 (.node 72336 (.node 69241 (.node 60963 (.single 60958) (.single 60968)) (.node 72331 (.single 69256) .leaf)) (.node 77836 (.node 77816 (.single 72341) (.single 77831)) (.node 79546 (.single 79531) .leaf))) (.node 91151 (.node 81963 (.node 80838 (.single 80828) (.single 81948)) (.node 88326 (.single 88316) .leaf)) (.node 92238 (.node 91171 (.single 91161) .leaf) (.node 92258 (.single 92253) .leaf)))))
private def b155_0_23 : BTree := (.node 71273 (.node 58581 (.single 58566) (.single 58586)) (.node 71293 (.single 71288) .leaf))
private def b155_0_27 : BTree := (.node 58744 (.node 26859 (.node 13429 (.node 6909 (.single 6904) (.single 6924)) (.node 13439 (.single 13434) .leaf)) (.node 54054 (.node 26879 (.single 26869) .leaf) (.node 54074 (.single 54069) .leaf))) (.node 82134 (.node 74564 (.node 58764 (.single 58759) .leaf) (.node 74584 (.single 74574) .leaf)) (.node 85904 (.node 82144 (.single 82139) .leaf) (.node 85924 (.single 85919) .leaf))))
private def b155_0_31 : BTree := (.node 40874 (.single 40859) (.single 40879))
private def b155_0_35 : BTree := (.node 43678 (.node 31861 (.node 22776 (.node 15853 (.node 12061 (.single 6328) (.single 12066)) (.node 22771 (.single 22756) .leaf)) (.node 29386 (.node 25488 (.single 22781) (.single 25503)) (.node 29528 (.single 29518) .leaf))) (.node 33773 (.node 32023 (.node 32013 (.single 31998) (.single 32018)) (.node 32791 (.single 32781) .leaf)) (.node 42133 (.node 42118 (.single 42113) .leaf) (.node 43668 (.single 43653) .leaf)))) (.node 68768 (.node 65973 (.node 65578 (.node 59163 (.single 50608) (.single 61736)) (.node 65953 (.single 65583) .leaf)) (.node 66181 (.node 66101 (.single 66091) (.single 66156)) (.node 66881 (.single 66876) .leaf))) (.node 86308 (.node 82903 (.node 77921 (.single 77916) (.single 77936)) (.node 86301 (.single 86298) .leaf)) (.node 92186 (.node 88613 (.single 88598) .leaf) (.node 94673 (.single 94648) .leaf)))))
private def b155_0_39 : BTree := (.node 56828 (.node 33341 (.node 28416 (.single 28411) (.single 33326)) (.node 56813 (.single 33351) .leaf)) (.node 81933 (.node 81928 (.single 56838) .leaf) (.node 88511 (.single 88491) .leaf)))
private def b155_0_43 : BTree := (.node 56944 (.node 31829 (.node 13544 (.node 13534 (.node 13519 (.single 7959) .leaf) (.single 13539)) (.node 15954 (.single 14139) (.single 28279))) (.node 34544 (.node 33204 (.node 33189 (.single 31839) .leaf) (.single 34539)) (.node 54424 (.single 37299) (.single 56919)))) (.node 69064 (.node 64149 (.node 63269 (.node 62124 (.single 62104) .leaf) (.single 63274)) (.node 68684 (.single 68679) (.single 68699))) (.node 75914 (.node 72064 (.node 69089 (.single 69079) .leaf) (.single 75904)) (.node 78989 (.single 78974) (.single 79604)))))
private def b155_0_47 : BTree := (.node 9859 (.single 9844) (.single 9869))
private def b155_0_51 : BTree := (.node 62041 (.node 34393 (.node 20473 (.node 20468 (.single 20463) .leaf) (.single 34383)) (.node 52248 (.node 52233 (.single 34403) .leaf) (.single 52253))) (.node 70976 (.node 70956 (.node 62051 (.single 62046) .leaf) (.single 70966)) (.node 88051 (.single 88036) (.single 88056))))
private def b155_0_55 : BTree := (.node 53491 (.node 11928 (.node 11923 (.single 11913) .leaf) (.single 11933)) (.node 53506 (.single 53501) (.single 53511)))
private def b155_0_59 : BTree := (.node 28764 (.node 11689 (.node 11679 (.single 11669) .leaf) (.single 28749)) (.node 53194 (.node 53189 (.single 28769) .leaf) (.single 53199)))
private def b155_0_63 : BTree := (.node 95089 (.node 95084 (.single 95074) .leaf) (.single 95094))
private def b155_1_0 : BTree := (.node 52929 (.node 28304 (.node 15984 (.node 9809 (.node 7899 (.node 6726 (.node 6356 (.node 5596 (.single 5576) (.single 5956)) (.node 6361 (.single 6359) (.single 6364))) (.node 7129 (.node 7114 (.single 6746) (.single 7119)) (.node 7139 (.single 7134) .leaf))) (.node 8676 (.node 8289 (.node 7909 (.single 7904) (.single 8274)) (.node 8671 (.single 8666) .leaf)) (.node 9061 (.node 9054 (.single 9051) (.single 9056)) (.node 9429 (.single 9064) .leaf)))) (.node 13289 (.node 11346 (.node 10979 (.node 10966 (.single 9834) (.single 10976)) (.node 10989 (.single 10984) .leaf)) (.node 11371 (.node 11361 (.single 11354) (.single 11366)) (.node 13279 (.single 11374) .leaf))) (.node 14429 (.node 14064 (.node 14044 (.single 14041) (.single 14059)) (.node 14069 (.single 14066) .leaf)) (.node 14811 (.node 14449 (.single 14434) (.single 14451)) (.node 14831 (.single 14826) .leaf))))) (.node 23296 (.node 19831 (.node 18689 (.node 18299 (.node 15989 (.single 15986) (.single 17144)) (.node 18684 (.single 18664) .leaf)) (.node 19449 (.node 19436 (.single 19434) (.single 19446)) (.node 19821 (.single 19456) .leaf))) (.node 21381 (.node 21356 (.node 20974 (.single 19841) (.single 20989)) (.node 21376 (.single 21371) .leaf)) (.node 22911 (.node 21761 (.single 21756) (.single 21766)) (.node 23281 (.single 22916) .leaf)))) (.node 25999 (.node 24451 (.node 24066 (.node 23666 (.single 23301) (.single 23691)) (.node 24436 (.single 24076) .leaf)) (.node 25979 (.node 24829 (.single 24821) (.single 24846)) (.node 25994 (.single 25984) .leaf))) (.node 27904 (.node 27131 (.node 26751 (.single 26004) (.single 26771)) (.node 27901 (.single 27151) .leaf)) (.node 28289 (.node 27924 (.single 27919) (.single 27926)) (.node 28301 (.single 28294) .leaf)))))) (.node 36399 (.node 33679 (.node 29826 (.node 29059 (.node 28689 (.node 28311 (.single 28306) (.single 28314)) (.node 29056 (.single 28699) .leaf)) (.node 29456 (.node 29076 (.single 29074) (.single 29441)) (.node 29466 (.single 29461) .leaf))) (.node 32164 (.node 31774 (.node 30621 (.single 29841) (.single 31769)) (.node 32154 (.single 32144) .leaf)) (.node 32929 (.node 32911 (.single 32906) (.single 32924)) (.node 33316 (.single 32934) .leaf)))) (.node 34839 (.node 34081 (.node 34064 (.node 33699 (.single 33691) (.single 33701)) (.node 34079 (.single 34069) .leaf)) (.node 34449 (.node 34086 (.single 34084) (.single 34089)) (.node 34836 (.single 34464) .leaf))) (.node 36006 (.node 34859 (.node 34851 (.single 34849) (.single 34856)) (.node 36001 (.single 35986) .leaf)) (.node 36386 (.node 36374 (.single 36011) (.single 36379)) (.node 36391 (.single 36389) .leaf))))) (.node 42919 (.node 39474 (.node 38311 (.node 38296 (.node 37936 (.single 37926) (.single 37939)) (.node 38304 (.single 38299) .leaf)) (.node 38324 (.node 38319 (.single 38314) (.single 38321)) (.node 38709 (.single 38704) .leaf))) (.node 41009 (.node 40629 (.node 39839 (.single 39479) (.single 40614)) (.node 41006 (.single 40634) .leaf)) (.node 42149 (.node 41381 (.single 41014) (.single 41391)) (.node 42169 (.single 42166) .leaf)))) (.node 44481 (.node 43691 (.node 42941 (.node 42934 (.single 42921) (.single 42936)) (.node 43326 (.single 42944) .leaf)) (.node 44464 (.node 44086 (.single 43706) (.single 44091)) (.node 44479 (.single 44471) .leaf))) (.node 51001 (.node 44849 (.node 44844 (.single 44484) (.single 44846)) (.node 44861 (.single 44856) .leaf)) (.node 51779 (.node 51016 (.single 51004) (.single 51401)) (.node 52179 (.single 51794) .leaf))))))) (.node 72954 (.node 62939 (.node 57951 (.node 54874 (.node 53721 (.node 53699 (.node 52941 (.single 52931) (.single 53331)) (.node 53714 (.single 53711) (.single 53716))) (.node 54486 (.node 54096 (.single 54081) (.single 54469)) (.node 54869 (.single 54494) .leaf))) (.node 56796 (.node 56411 (.node 56024 (.single 56006) (.single 56406)) (.node 56794 (.single 56784) .leaf)) (.node 57931 (.node 56804 (.single 56801) (.single 57179)) (.node 57946 (.single 57936) .leaf)))) (.node 59879 (.node 58339 (.node 58331 (.node 57956 (.single 57954) (.single 58316)) (.node 58336 (.single 58334) .leaf)) (.node 59496 (.node 59109 (.single 58344) (.single 59486)) (.node 59874 (.single 59859) .leaf))) (.node 61016 (.node 60646 (.node 60626 (.single 59884) (.single 60641)) (.node 61011 (.single 60651) .leaf)) (.node 62169 (.node 61419 (.single 61026) (.single 61424)) (.node 62936 (.single 62184) .leaf))))) (.node 68341 (.node 64119 (.node 63349 (.node 63329 (.node 62959 (.single 62954) (.single 63324)) (.node 63344 (.single 63339) .leaf)) (.node 64106 (.node 63726 (.single 63706) (.single 63731)) (.node 64116 (.single 64109) .leaf))) (.node 66041 (.node 66021 (.node 65651 (.single 64876) (.single 65656)) (.node 66036 (.single 66031) .leaf)) (.node 68326 (.node 66426 (.single 66416) (.single 67944)) (.node 68331 (.single 68329) .leaf)))) (.node 69504 (.node 68736 (.node 68354 (.node 68349 (.single 68344) (.single 68351)) (.node 68729 (.single 68726) .leaf)) (.node 69484 (.node 69124 (.single 68739) (.single 69481)) (.node 69501 (.single 69499) .leaf))) (.node 71036 (.node 69891 (.node 69881 (.single 69874) (.single 69884)) (.node 71026 (.single 70664) .leaf)) (.node 71431 (.node 71041 (.single 71039) (.single 71049)) (.node 72949 (.single 71816) .leaf)))))) (.node 84519 (.node 81034 (.node 74504 (.node 74101 (.node 73351 (.node 72974 (.single 72964) (.single 73349)) (.node 73736 (.single 73716) .leaf)) (.node 74119 (.node 74106 (.single 74104) (.single 74109)) (.node 74124 (.single 74121) .leaf))) (.node 78359 (.node 77959 (.node 76414 (.single 74514) (.single 76419)) (.node 78344 (.single 77969) .leaf)) (.node 80651 (.node 79129 (.single 78364) (.single 80646)) (.node 81031 (.single 80666) .leaf)))) (.node 81816 (.node 81419 (.node 81051 (.node 81046 (.single 81039) (.single 81049)) (.node 81416 (.single 81054) .leaf)) (.node 81441 (.node 81431 (.single 81421) (.single 81434)) (.node 81809 (.single 81801) .leaf))) (.node 83341 (.node 81829 (.node 81821 (.single 81819) (.single 81826)) (.node 82979 (.single 82971) .leaf)) (.node 84134 (.node 83359 (.single 83344) (.single 83369)) (.node 84514 (.single 84504) .leaf))))) (.node 89131 (.node 86821 (.node 86061 (.node 86041 (.node 86036 (.single 85666) (.single 86039)) (.node 86056 (.single 86051) .leaf)) (.node 86441 (.node 86429 (.single 86424) (.single 86439)) (.node 86449 (.single 86444) .leaf))) (.node 87986 (.node 87969 (.node 87961 (.single 87194) (.single 87964)) (.node 87981 (.single 87979) .leaf)) (.node 88746 (.node 88349 (.single 87989) (.single 88371)) (.node 89116 (.single 88751) .leaf)))) (.node 91441 (.node 89901 (.node 89521 (.node 89506 (.single 89141) (.single 89516)) (.node 89891 (.single 89529) .leaf)) (.node 91061 (.node 91041 (.single 90676) (.single 91046)) (.node 91431 (.single 91426) .leaf))) (.node 93366 (.node 91811 (.node 91446 (.single 91444) (.single 91451)) (.node 92994 (.single 91816) .leaf)) (.node 93754 (.node 93374 (.single 93369) (.single 93739)) (.node 94139 (.single 93764) .leaf))))))))
private def b155_1_2 : BTree := (.node 44761 (.node 27219 (.node 13854 (.node 8444 (.node 7829 (.node 6994 (.node 5696 (.node 5676 (.single 5456) (.single 5681)) (.node 5911 (.single 5886) .leaf)) (.node 7276 (.node 7274 (.single 7259) .leaf) (.node 7819 (.single 7279) .leaf))) (.node 7941 (.node 7869 (.node 7854 (.single 7849) .leaf) (.node 7936 (.single 7921) .leaf)) (.node 8256 (.node 8149 (.single 8146) .leaf) (.node 8434 (.single 8409) .leaf)))) (.node 11416 (.node 11004 (.node 9199 (.node 8811 (.single 8791) (.single 9179)) (.node 10999 (.single 9966) .leaf)) (.node 11294 (.node 11279 (.single 11226) .leaf) (.node 11381 (.single 11304) .leaf))) (.node 12261 (.node 11716 (.node 11436 (.single 11431) .leaf) (.node 12051 (.single 11891) .leaf)) (.node 13804 (.node 13434 (.single 13431) .leaf) (.node 13839 (.single 13819) .leaf))))) (.node 21314 (.node 16849 (.node 14851 (.node 14601 (.node 14011 (.single 13859) (.single 14026)) (.node 14846 (.single 14699) .leaf)) (.node 16386 (.node 14979 (.single 14861) .leaf) (.node 16844 (.single 16394) .leaf))) (.node 19084 (.node 17266 (.node 17176 (.single 16864) .leaf) (.node 18176 (.single 17301) .leaf)) (.node 20536 (.node 19681 (.single 19104) .leaf) (.node 21309 (.single 21294) .leaf)))) (.node 23236 (.node 22799 (.node 22309 (.node 22046 (.single 22041) (.single 22114)) (.node 22796 (.single 22794) .leaf)) (.node 23054 (.node 23039 (.single 22814) .leaf) (.node 23164 (.single 23059) .leaf))) (.node 24681 (.node 23611 (.node 23596 (.single 23549) .leaf) (.node 24211 (.single 23621) .leaf)) (.node 26326 (.node 26291 (.single 24701) .leaf) (.node 26346 (.single 26331) .leaf)))))) (.node 36714 (.node 33396 (.node 31129 (.node 29119 (.node 28956 (.node 28204 (.single 28169) (.single 28951)) (.node 29114 (.single 28971) .leaf)) (.node 29181 (.node 29166 (.single 29161) .leaf) (.node 30741 (.single 29364) .leaf))) (.node 31916 (.node 31664 (.node 31649 (.single 31639) .leaf) (.node 31891 (.single 31669) .leaf)) (.node 33239 (.node 33229 (.single 32299) .leaf) (.node 33279 (.single 33264) .leaf)))) (.node 34719 (.node 34209 (.node 33564 (.node 33451 (.single 33416) (.single 33559)) (.node 33879 (.single 33874) .leaf)) (.node 34611 (.node 34259 (.single 34224) .leaf) (.node 34714 (.single 34699) .leaf))) (.node 36341 (.node 34999 (.node 34964 (.single 34939) .leaf) (.node 36336 (.single 36096) .leaf)) (.node 36484 (.node 36479 (.single 36351) .leaf) (.node 36689 (.single 36499) .leaf))))) (.node 40669 (.node 39654 (.node 38074 (.node 36901 (.node 36744 (.single 36729) (.single 36749)) (.node 37286 (.single 36919) .leaf)) (.node 39229 (.node 39059 (.single 38601) .leaf) (.node 39611 (.single 39596) .leaf))) (.node 40019 (.node 39886 (.node 39871 (.single 39791) .leaf) (.node 39984 (.single 39896) .leaf)) (.node 40649 (.node 40644 (.single 40034) .leaf) (.node 40664 (.single 40659) .leaf)))) (.node 43291 (.node 42186 (.node 41531 (.node 41516 (.single 40906) .leaf) (.node 41956 (.single 41536) .leaf)) (.node 43189 (.node 43076 (.single 42209) .leaf) (.node 43201 (.single 43196) .leaf))) (.node 43981 (.node 43481 (.node 43361 (.single 43356) .leaf) (.node 43966 (.single 43939) .leaf)) (.node 44231 (.node 44056 (.single 43986) .leaf) (.node 44751 (.single 44741) .leaf))))))) (.node 72339 (.node 60511 (.node 54909 (.node 51686 (.node 50569 (.node 44881 (.node 44779 (.single 44774) (.single 44794)) (.node 50566 (.single 45009) .leaf)) (.node 51429 (.node 50866 (.single 50861) .leaf) (.node 51651 (.single 51449) .leaf))) (.node 52846 (.node 51884 (.node 51716 (.single 51706) .leaf) (.node 52264 (.single 51899) .leaf)) (.node 54331 (.node 53859 (.single 53619) .leaf) (.node 54894 (.single 54346) .leaf)))) (.node 57099 (.node 56186 (.node 56116 (.node 55034 (.single 54999) (.single 55524)) (.node 56136 (.single 56131) .leaf)) (.node 56939 (.node 56691 (.single 56676) .leaf) (.node 57064 (.single 57059) .leaf))) (.node 58446 (.node 58401 (.node 57119 (.single 57114) .leaf) (.node 58421 (.single 58406) .leaf)) (.node 59779 (.node 59774 (.single 59651) .leaf) (.node 60506 (.single 60491) .leaf))))) (.node 64291 (.node 62886 (.node 61456 (.node 60791 (.node 60686 (.single 60666) (.single 60786)) (.node 61446 (.single 61436) .leaf)) (.node 61941 (.node 61646 (.single 61539) .leaf) (.node 62156 (.single 62151) .leaf))) (.node 63794 (.node 63514 (.node 63026 (.single 63011) .leaf) (.node 63524 (.single 63519) .leaf)) (.node 63866 (.node 63804 (.single 63799) .leaf) (.node 64286 (.single 63871) .leaf)))) (.node 70559 (.node 66839 (.node 64846 (.node 64466 (.single 64446) .leaf) (.node 65764 (.single 65739) .leaf)) (.node 67154 (.node 67144 (.single 67139) .leaf) (.node 70549 (.single 70539) .leaf))) (.node 72039 (.node 70796 (.node 70794 (.single 70779) .leaf) (.node 71329 (.single 70799) .leaf)) (.node 72264 (.node 72064 (.single 72061) .leaf) (.node 72324 (.single 72269) .leaf)))))) (.node 85606 (.node 78904 (.node 75576 (.node 74634 (.node 74074 (.node 73371 (.single 72341) (.single 73386)) (.node 74259 (.single 74249) .leaf)) (.node 75019 (.node 74786 (.single 74771) .leaf) (.node 75561 (.single 75536) .leaf))) (.node 76784 (.node 75746 (.node 75596 (.single 75591) .leaf) (.node 76076 (.single 75804) .leaf)) (.node 78081 (.node 78056 (.single 77376) .leaf) (.node 78221 (.single 78196) .leaf)))) (.node 84279 (.node 82001 (.node 81299 (.node 79919 (.single 79689) (.single 80526)) (.node 81996 (.single 81991) .leaf)) (.node 83541 (.node 83536 (.single 82994) .leaf) (.node 84259 (.single 83544) .leaf))) (.node 85021 (.node 84664 (.node 84659 (.single 84481) .leaf) (.node 84804 (.single 84676) .leaf)) (.node 85049 (.node 85041 (.single 85036) .leaf) (.node 85601 (.single 85586) .leaf))))) (.node 91854 (.node 89014 (.node 86939 (.node 86481 (.node 85694 (.single 85689) (.single 86476)) (.node 86934 (.single 86919) .leaf)) (.node 88296 (.node 87319 (.single 87299) .leaf) (.node 88424 (.single 88299) .leaf))) (.node 90941 (.node 89061 (.node 89051 (.single 89039) .leaf) (.node 90641 (.single 90626) .leaf)) (.node 91586 (.node 91571 (.single 91569) .leaf) (.node 91621 (.single 91589) .leaf)))) (.node 92379 (.node 92161 (.node 92081 (.node 92076 (.single 92061) .leaf) (.node 92151 (.single 92149) .leaf)) (.node 92249 (.node 92239 (.single 92186) .leaf) (.node 92361 (.single 92259) .leaf))) (.node 94044 (.node 93476 (.node 93456 (.single 93216) .leaf) (.node 94006 (.single 93934) .leaf)) (.node 94581 (.node 94424 (.single 94409) .leaf) (.node 94849 (.single 94666) .leaf))))))))
private def b155_1_4 : BTree := (.node 55649 (.node 31006 (.node 25599 (.node 6356 (.node 5599 (.node 5589 (.single 5574) .leaf) (.single 6346)) (.node 18666 (.single 9439) (.single 18686))) (.node 29079 (.node 29064 (.single 25619) (.single 29074)) (.node 30981 (.single 29084) (.single 30996)))) (.node 44856 (.node 38696 (.node 32151 (.single 32141) (.single 38681)) (.node 43319 (.single 38706) (.single 44841))) (.node 53314 (.node 51386 (.single 44866) (.single 51411)) (.node 53334 (.single 53329) (.single 55644))))) (.node 82191 (.node 66401 (.node 57181 (.node 57166 (.node 56034 (.single 56009) .leaf) (.single 57176)) (.node 59101 (.single 57186) (.single 63724))) (.node 71024 (.node 66421 (.single 66416) (.single 67191)) (.node 71044 (.single 71039) (.single 82186)))) (.node 86054 (.node 83754 (.node 83744 (.single 82206) (.single 83749)) (.node 84906 (.single 84901) (.single 86044))) (.node 89529 (.node 88756 (.single 88751) (.single 89524)) (.node 94129 (.single 94124) (.single 94144))))))
private def b155_1_6 : BTree := (.node 38476 (.node 16654 (.node 11406 (.node 9339 (.node 9324 (.single 6206) .leaf) (.node 11401 (.single 11386) .leaf)) (.node 16634 (.node 16546 (.single 11999) .leaf) (.single 16649))) (.node 23274 (.node 21726 (.node 19381 (.single 19366) .leaf) (.single 23254)) (.node 33244 (.node 29341 (.single 29336) .leaf) (.single 33249)))) (.node 74561 (.node 51094 (.node 43939 (.node 38496 (.single 38491) .leaf) (.node 51089 (.single 51079) .leaf)) (.node 59459 (.node 54279 (.single 51099) .leaf) (.single 74366))) (.node 76999 (.node 74581 (.node 74576 (.single 74571) .leaf) (.single 76974)) (.node 90606 (.node 80636 (.single 80616) .leaf) (.single 90611)))))
private def b155_1_8 : BTree := (.node 53338 (.node 29843 (.node 21383 (.node 13293 (.node 8678 (.node 6363 (.node 5588 (.single 5573) (.single 6358)) (.node 6753 (.single 6733) .leaf)) (.node 9438 (.node 9058 (.single 9053) (.single 9428)) (.node 13288 (.single 9448) .leaf))) (.node 17138 (.node 16378 (.node 16353 (.single 13298) (.single 16368)) (.node 17123 (.single 16763) .leaf)) (.node 18293 (.node 17148 (.single 17143) .leaf) (.node 21373 (.single 18688) .leaf)))) (.node 26768 (.node 24073 (.node 23668 (.node 22903 (.single 21758) (.single 22913)) (.node 24068 (.single 24053) .leaf)) (.node 25998 (.node 25978 (.single 24823) .leaf) (.node 26763 (.single 26748) .leaf))) (.node 29063 (.node 28673 (.node 28288 (.single 26773) (.single 28303)) (.node 28698 (.single 28688) .leaf)) (.node 29458 (.node 29083 (.single 29078) .leaf) (.node 29833 (.single 29463) .leaf))))) (.node 38313 (.node 34453 (.node 32143 (.node 31383 (.node 31003 (.single 29853) (.single 31368)) (.node 31393 (.single 31388) .leaf)) (.node 33698 (.node 33683 (.single 32153) .leaf) (.node 34078 (.single 34063) .leaf))) (.node 37148 (.node 34848 (.node 34468 (.single 34463) (.single 34473)) (.node 37143 (.single 35988) .leaf)) (.node 37928 (.node 37918 (.single 37163) .leaf) (.node 38298 (.single 37938) .leaf)))) (.node 43323 (.node 39843 (.node 38698 (.node 38323 (.single 38318) (.single 38683)) (.node 39453 (.single 38708) .leaf)) (.node 40993 (.node 39858 (.single 39853) .leaf) (.node 41008 (.single 40998) .leaf))) (.node 44843 (.node 43708 (.node 43688 (.single 43328) (.single 43703)) (.node 44483 (.single 44458) .leaf)) (.node 44868 (.node 44863 (.single 44858) .leaf) (.node 53318 (.single 51018) .leaf)))))) (.node 71808 (.node 63328 (.node 59103 (.node 55648 (.node 54108 (.node 54088 (.single 54083) (.single 54103)) (.node 54488 (.single 54483) .leaf)) (.node 58343 (.node 57178 (.single 57168) (.single 57188)) (.node 59093 (.single 58723) .leaf))) (.node 61038 (.node 59488 (.node 59473 (.single 59108) (.single 59478)) (.node 61028 (.single 59493) .leaf)) (.node 62953 (.node 62938 (.single 61418) .leaf) (.node 62963 (.single 62958) .leaf)))) (.node 68738 (.node 66403 (.node 66023 (.node 63728 (.single 63343) (.single 64493)) (.node 66043 (.single 66033) .leaf)) (.node 66808 (.node 66803 (.single 66423) .leaf) (.node 68733 (.single 68728) .leaf))) (.node 71038 (.node 69868 (.node 69103 (.single 69098) (.single 69113)) (.node 71023 (.single 69893) .leaf)) (.node 71408 (.node 71048 (.single 71043) .leaf) (.node 71793 (.single 71433) .leaf))))) (.node 84498 (.node 81058 (.node 73743 (.node 73353 (.node 72973 (.single 72948) (.single 73348)) (.node 73738 (.single 73733) .leaf)) (.node 76798 (.node 76438 (.single 74898) .leaf) (.node 81053 (.single 76813) .leaf))) (.node 82208 (.node 81438 (.node 81423 (.single 81418) (.single 81433)) (.node 82193 (.single 81443) .leaf)) (.node 83728 (.node 82978 (.single 82973) .leaf) (.node 84138 (.single 84113) .leaf)))) (.node 89508 (.node 86828 (.node 86063 (.node 85673 (.single 85668) (.single 86043)) (.node 86448 (.single 86438) .leaf)) (.node 88748 (.node 88733 (.single 86833) .leaf) (.node 89503 (.single 88753) .leaf))) (.node 91443 (.node 89903 (.node 89523 (.single 89518) (.single 89528)) (.node 91433 (.single 89908) .leaf)) (.node 94513 (.node 92973 (.single 92968) .leaf) (.node 94533 (.single 94528) .leaf)))))))
private def b155_1_10 : BTree := (.node 44448 (.node 23933 (.node 14348 (.node 11508 (.node 6893 (.node 5733 (.node 5543 (.single 5538) (.single 5553)) (.node 6873 (.single 5738) .leaf)) (.node 9343 (.node 9238 (.single 8378) .leaf) (.node 9688 (.single 9588) .leaf))) (.node 13333 (.node 13253 (.node 12018 (.single 11513) (.single 13238)) (.node 13328 (.single 13258) .leaf)) (.node 13953 (.node 13943 (.single 13818) .leaf) (.node 14343 (.single 13963) .leaf)))) (.node 19033 (.node 17773 (.node 16883 (.node 16403 (.single 16388) (.single 16413)) (.node 16933 (.single 16898) .leaf)) (.node 18093 (.node 18088 (.single 17778) .leaf) (.node 19018 (.single 18548) .leaf))) (.node 19598 (.node 19318 (.node 19313 (.single 19298) .leaf) (.node 19563 (.single 19538) .leaf)) (.node 21883 (.node 20918 (.single 20908) .leaf) (.node 22203 (.single 21903) .leaf))))) (.node 34893 (.node 32088 (.node 29483 (.node 27293 (.node 24218 (.single 24193) (.single 25788)) (.node 28658 (.single 28083) .leaf)) (.node 30648 (.node 30638 (.single 29588) .leaf) (.node 31233 (.single 30658) .leaf))) (.node 33453 (.node 33193 (.node 33068 (.single 32828) .leaf) (.node 33213 (.single 33208) .leaf)) (.node 34593 (.node 34503 (.single 34488) .leaf) (.node 34873 (.single 34628) .leaf)))) (.node 41363 (.node 39103 (.node 36813 (.node 35713 (.single 35523) (.single 35728)) (.node 38983 (.single 36818) .leaf)) (.node 40473 (.node 39558 (.single 39108) .leaf) (.node 40873 (.single 40768) .leaf))) (.node 43938 (.node 43168 (.node 43163 (.single 42888) .leaf) (.node 43888 (.single 43883) .leaf)) (.node 44233 (.node 43958 (.single 43953) .leaf) (.node 44443 (.single 44238) .leaf)))))) (.node 74653 (.node 59793 (.node 53853 (.node 51653 (.node 51193 (.node 50603 (.single 44543) (.single 50778)) (.node 51203 (.single 51198) .leaf)) (.node 53668 (.node 52828 (.single 52823) .leaf) (.node 53843 (.single 53683) .leaf))) (.node 54613 (.node 54238 (.node 54228 (.single 54223) .leaf) (.node 54403 (.single 54243) .leaf)) (.node 58263 (.node 58253 (.single 57338) .leaf) (.node 58968 (.single 58478) .leaf)))) (.node 68033 (.node 64433 (.node 60543 (.node 59813 (.single 59808) (.single 60528)) (.node 63133 (.single 61703) .leaf)) (.node 65023 (.node 65003 (.single 64743) .leaf) (.node 68028 (.single 65673) .leaf))) (.node 72238 (.node 71568 (.node 71443 (.single 68038) .leaf) (.node 72233 (.single 72218) .leaf)) (.node 74423 (.node 73988 (.single 73323) .leaf) (.node 74443 (.single 74438) .leaf))))) (.node 84063 (.node 79158 (.node 78588 (.node 75713 (.node 74983 (.single 74978) (.single 74998)) (.node 75733 (.single 75728) .leaf)) (.node 78848 (.node 78833 (.single 78828) .leaf) (.node 79148 (.single 79143) .leaf))) (.node 81843 (.node 79833 (.node 79823 (.single 79808) .leaf) (.node 81723 (.single 81698) .leaf)) (.node 83258 (.node 82228 (.single 82223) .leaf) (.node 83783 (.single 83763) .leaf)))) (.node 93533 (.node 91953 (.node 91608 (.node 87073 (.single 87058) (.single 90858)) (.node 91803 (.single 91628) .leaf)) (.node 93253 (.node 93248 (.single 91973) .leaf) (.node 93528 (.single 93268) .leaf))) (.node 93723 (.node 93648 (.node 93633 (.single 93548) .leaf) (.node 93708 (.single 93653) .leaf)) (.node 94653 (.node 93898 (.single 93728) .leaf) (.node 94703 (.single 94688) .leaf)))))))
private def b155_1_12 : BTree := (.node 41393 (.node 21768 (.node 9063 (.node 9053 (.single 9038) .leaf) (.single 21763)) (.node 39458 (.node 39093 (.single 39088) .leaf) (.single 39468))) (.node 64503 (.node 56418 (.node 56413 (.single 56408) .leaf) (.single 64478)) (.node 66813 (.node 66803 (.single 66788) .leaf) (.single 74118))))
private def b155_1_14 : BTree := (.node 51828 (.node 28873 (.node 20488 (.node 18998 (.single 10563) (.single 19003)) (.node 28848 (.single 20503) .leaf)) (.node 43798 (.node 43793 (.single 31948) .leaf) (.node 51813 (.single 43813) .leaf))) (.node 59078 (.node 58613 (.node 58598 (.single 51833) .leaf) (.node 59058 (.single 58618) .leaf)) (.node 93053 (.node 93043 (.single 71658) .leaf) (.node 93063 (.single 93058) .leaf))))
private def b155_1_16 : BTree := (.node 54854 (.node 31751 (.node 19844 (.node 11749 (.node 9059 (.node 9054 (.single 9039) .leaf) (.single 11734)) (.node 19819 (.single 11754) (.single 19834))) (.node 29084 (.node 29064 (.node 25996 (.single 25976) .leaf) (.single 29079)) (.node 31386 (.single 31371) (.single 31391)))) (.node 41006 (.node 37934 (.node 36399 (.node 36374 (.single 31776) .leaf) (.single 37914)) (.node 40626 (.single 40611) (.single 40631))) (.node 43329 (.node 43309 (.single 41011) (.single 43324)) (.node 52941 (.single 52926) (.single 52951))))) (.node 79121 (.node 66421 (.node 61806 (.node 61796 (.node 54874 (.single 54859) .leaf) (.single 61801)) (.node 66406 (.single 66401) (.single 66419))) (.node 73339 (.node 66429 (.single 66424) (.single 73331)) (.node 73356 (.single 73349) (.single 73359)))) (.node 86059 (.node 81444 (.node 81424 (.node 79131 (.single 79126) .leaf) (.single 81434)) (.node 83364 (.single 83359) (.single 86054))) (.node 89911 (.node 89891 (.single 86064) (.single 89901)) (.node 92214 (.single 92199) (.single 92219))))))
private def b155_1_18 : BTree := (.node 41556 (.node 19676 (.node 12154 (.node 7099 (.node 5439 (.single 5434) (.single 5454)) (.node 11106 (.single 11101) (.single 11116))) (.node 16306 (.node 13256 (.single 12159) (.single 16301)) (.node 18931 (.single 18926) .leaf))) (.node 32319 (.node 26419 (.node 19696 (.single 19681) (.single 26404)) (.node 32314 (.single 26424) .leaf)) (.node 38056 (.node 35636 (.single 32334) (.single 35641)) (.node 41551 (.single 38076) .leaf)))) (.node 81559 (.node 57831 (.node 43659 (.node 43414 (.single 41571) (.single 43429)) (.node 51654 (.single 43674) (.single 51659))) (.node 70784 (.node 66896 (.single 57846) (.single 66911)) (.node 74794 (.single 70804) .leaf))) (.node 88771 (.node 85081 (.node 85061 (.single 81584) (.single 85076)) (.node 87919 (.single 87914) .leaf)) (.node 90574 (.node 88791 (.single 88786) (.single 90559)) (.node 90821 (.single 90796) .leaf)))))
private def b155_1_20 : BTree := (.node 83741 (.node 64094 (.node 52171 (.single 52156) (.single 52176)) (.node 64114 (.single 64109) (.single 83731))) (.node 90674 (.node 83751 (.single 83746) (.single 90664)) (.node 90684 (.single 90679) .leaf)))
private def b155_1_22 : BTree := (.node 56664 (.node 9406 (.node 9391 (.single 9386) .leaf) (.single 56659)) (.node 75999 (.single 75994) (.single 76014)))
private def b155_1_24 : BTree := (.node 52158 (.node 23298 (.node 15983 (.node 6368 (.node 6358 (.single 6348) .leaf) (.single 15968)) (.node 19448 (.node 19438 (.single 15988) .leaf) (.single 19458))) (.node 32933 (.node 32908 (.node 23308 (.single 23303) .leaf) (.single 32923)) (.node 36778 (.single 36773) (.single 36783)))) (.node 82958 (.node 57188 (.node 57168 (.node 52178 (.single 52173) .leaf) (.single 57183)) (.node 64878 (.single 64863) (.single 64888))) (.node 83753 (.node 83733 (.node 82978 (.single 82963) .leaf) (.single 83748)) (.node 90678 (.single 90673) (.single 90683)))))
private def b155_1_26 : BTree := (.node 50793 (.node 28938 (.node 9973 (.node 9463 (.single 9458) (.single 9948)) (.node 28923 (.single 28918) .leaf)) (.node 39878 (.node 33563 (.single 33558) .leaf) (.node 39898 (.single 39893) .leaf))) (.node 62068 (.node 56573 (.node 50813 (.single 50798) .leaf) (.node 56593 (.single 56588) .leaf)) (.node 72933 (.node 72918 (.single 62083) .leaf) (.node 76153 (.single 76138) .leaf))))
private def b155_1_28 : BTree := (.node 71813 (.node 71808 (.single 71798) .leaf) (.single 71818))
private def b155_1_30 : BTree := (.node 32873 (.node 13543 (.single 13538) .leaf) (.node 32893 (.single 32878) .leaf))
private def b155_1_32 : BTree := (.node 41779 (.node 22901 (.node 14829 (.node 7896 (.node 6359 (.single 6344) (.single 7881)) (.node 11746 (.single 7906) (.single 14819))) (.node 21741 (.node 17911 (.single 16369) (.single 17916)) (.node 21761 (.single 21756) (.single 21766)))) (.node 31394 (.node 27154 (.node 26384 (.single 22921) (.single 26389)) (.node 27921 (.single 27916) (.single 31374))) (.node 39479 (.node 34856 (.single 34834) (.single 34859)) (.node 41769 (.single 41764) .leaf)))) (.node 69496 (.node 66794 (.node 42174 (.node 42154 (.single 41784) (.single 42164)) (.node 57946 (.single 51004) (.single 57956))) (.node 67189 (.node 66809 (.single 66804) (.single 66814)) (.node 69486 (.single 67941) .leaf))) (.node 84884 (.node 74119 (.node 72179 (.single 69506) (.single 72199)) (.node 74129 (.single 74121) (.single 84134))) (.node 94521 (.node 87976 (.single 84889) (.single 94511)) (.node 94531 (.single 94526) .leaf)))))
private def b155_1_34 : BTree := (.node 54836 (.node 31619 (.node 18746 (.node 12924 (.node 6429 (.single 6414) (.single 6439)) (.node 12944 (.single 12939) (.single 18731))) (.node 24876 (.node 23549 (.single 18756) (.single 24861)) (.node 29736 (.single 29726) .leaf))) (.node 43599 (.node 36341 (.node 35709 (.single 31634) (.single 35714)) (.node 36574 (.single 36554) (.single 43589))) (.node 50539 (.node 50529 (.single 44826) (.single 50534)) (.node 54831 (.single 54821) .leaf)))) (.node 78966 (.node 64721 (.node 62846 (.node 58564 (.single 54841) (.single 58569)) (.node 62856 (.single 62851) (.single 62906))) (.node 68699 (.node 68684 (.single 64726) (.single 68694)) (.node 74074 (.single 68704) .leaf))) (.node 92849 (.node 86319 (.node 78986 (.single 78971) (.single 83544)) (.node 92829 (.single 86339) (.single 92834))) (.node 94171 (.node 94001 (.single 93986) (.single 94156)) (.node 94951 (.single 94176) .leaf)))))
private def b155_1_36 : BTree := (.node 43316 (.node 33311 (.node 27919 (.node 27909 (.single 27904) .leaf) (.single 33306)) (.node 43301 (.node 37934 (.single 37929) .leaf) (.single 43306))) (.node 68341 (.node 52954 (.node 52944 (.single 52934) .leaf) (.single 68331)) (.node 73331 (.single 68351) (.single 73346))))
private def b155_1_38 : BTree := (.node 74929 (.node 12246 (.node 12236 (.single 12221) (.single 12241)) (.node 32056 (.single 32051) (.single 37196))) (.node 92126 (.node 84819 (.single 84814) (.single 84834)) (.node 92146 (.single 92131) .leaf)))
private def b155_1_40 : BTree := (.node 40633 (.node 27133 (.node 22148 (.node 20988 (.node 19833 (.single 6753) .leaf) (.node 22143 (.single 22133) .leaf)) (.node 25993 (.node 25983 (.single 22153) .leaf) (.single 26003))) (.node 30598 (.node 27903 (.node 27153 (.single 27138) .leaf) (.single 27908)) (.node 33308 (.node 30623 (.single 30613) .leaf) (.single 40628)))) (.node 69883 (.node 61798 (.node 52933 (.node 43318 (.single 43303) .leaf) (.single 52943)) (.node 68333 (.node 67968 (.single 67943) .leaf) (.single 68353))) (.node 86823 (.node 86058 (.node 84498 (.single 69888) .leaf) (.single 86808)) (.node 92203 (.node 88373 (.single 88368) .leaf) (.single 92213)))))
private def b155_1_42 : BTree := (.node 35978 (.node 18163 (.node 12028 (.node 10863 (.single 9238) (.single 10873)) (.node 12038 (.single 12033) (.single 16413))) (.node 35958 (.node 18543 (.single 18528) (.single 26348)) (.node 35973 (.single 35968) .leaf))) (.node 84778 (.node 52828 (.node 42903 (.single 42118) (.single 42908)) (.node 63518 (.single 57813) .leaf)) (.node 92308 (.node 91623 (.single 84798) (.single 92303)) (.node 95093 (.single 95073) .leaf))))
private def b155_1_44 : BTree := (.node 83733 (.node 58708 (.single 58703) (.single 58718)) (.node 83753 (.single 83743) .leaf))
private def b155_1_46 : BTree := (.node 24543 (.node 9358 (.single 9353) (.single 9373)) (.node 24563 (.single 24558) (.single 24568)))
private def b155_1_48 : BTree := (.node 86821 (.node 69884 (.node 16759 (.node 16754 (.single 16739) .leaf) (.single 69869)) (.node 74501 (.node 74486 (.single 69894) .leaf) (.single 74506))) (.node 91454 (.node 91444 (.node 86831 (.single 86826) .leaf) (.single 91449)) (.node 92986 (.node 92981 (.single 92971) .leaf) (.single 92991))))
private def b155_1_50 : BTree := (.node 58686 (.node 34261 (.node 28104 (.single 28099) (.single 34256)) (.node 42796 (.single 42781) (.single 58671))) (.node 91399 (.node 75509 (.single 58691) (.single 75524)) (.node 91419 (.single 91414) .leaf)))
private def b155_1_52 : BTree := (.node 22899 (.node 18296 (.node 18291 (.single 18276) .leaf) (.single 18301)) (.node 22919 (.single 22914) (.single 22924)))
private def b155_1_54 : BTree := (.node 65009 (.node 27291 (.single 27276) (.single 27296)) (.node 65029 (.single 65024) .leaf))
private def b155_1_56 : BTree := (.node 32138 (.node 22898 (.node 18298 (.single 18293) (.single 18303)) (.node 22923 (.single 22913) .leaf)) (.node 50633 (.node 32158 (.single 32153) (.single 50623)) (.node 50643 (.single 50638) .leaf)))
private def b155_1_58 : BTree := (.node 64833 (.node 27013 (.single 26998) .leaf) (.node 64853 (.single 64848) .leaf))
private def b155_1_60 : BTree := (.node 13678 (.node 13673 (.single 13658) .leaf) (.single 13683))
private def b155_1_62 : BTree := (.node 89663 (.single 89648) (.single 89668))
set_option maxRecDepth 16384 in
private def b155_2_0 : BTree := (.node 53374 (.node 28591 (.node 15554 (.node 9974 (.node 7274 (.node 6394 (.node 5939 (.node 5694 (.node 5634 (.node 5491 (.node 5486 (.single 5471) .leaf) (.node 5501 (.single 5494) .leaf)) (.node 5669 (.node 5659 (.single 5649) .leaf) (.single 5684))) (.node 5889 (.node 5739 (.node 5734 (.single 5719) .leaf) (.node 5774 (.single 5769) .leaf)) (.node 5909 (.node 5906 (.single 5894) .leaf) (.single 5914)))) (.node 6289 (.node 6219 (.node 6054 (.node 6034 (.single 5999) .leaf) (.node 6209 (.single 6079) .leaf)) (.node 6264 (.node 6261 (.single 6229) .leaf) (.single 6279))) (.node 6344 (.node 6314 (.node 6299 (.single 6294) .leaf) (.node 6329 (.single 6324) .leaf)) (.node 6376 (.node 6364 (.single 6359) .leaf) (.single 6384))))) (.node 6979 (.node 6504 (.node 6464 (.node 6434 (.node 6404 (.single 6399) .leaf) (.node 6454 (.single 6439) .leaf)) (.node 6489 (.node 6474 (.single 6469) .leaf) (.single 6499))) (.node 6749 (.node 6544 (.node 6539 (.single 6509) .leaf) (.node 6744 (.single 6626) .leaf)) (.node 6789 (.node 6784 (.single 6769) .leaf) (.single 6854)))) (.node 7114 (.node 7059 (.node 7021 (.node 7006 (.single 6989) .leaf) (.node 7049 (.single 7026) .leaf)) (.node 7094 (.node 7084 (.single 7069) .leaf) (.single 7104))) (.node 7174 (.node 7139 (.node 7134 (.single 7129) .leaf) (.node 7169 (.single 7164) .leaf)) (.node 7244 (.node 7239 (.single 7234) .leaf) (.single 7269)))))) (.node 9184 (.node 8049 (.node 7839 (.node 7764 (.node 7314 (.node 7304 (.single 7279) .leaf) (.node 7759 (.single 7749) .leaf)) (.node 7819 (.node 7814 (.single 7804) .leaf) (.single 7834))) (.node 7944 (.node 7869 (.node 7864 (.single 7854) .leaf) (.node 7884 (.single 7874) .leaf)) (.node 7974 (.node 7969 (.single 7959) .leaf) (.single 8044)))) (.node 8294 (.node 8189 (.node 8169 (.node 8164 (.single 8074) .leaf) (.node 8184 (.single 8179) .leaf)) (.node 8274 (.node 8259 (.single 8239) .leaf) (.single 8284))) (.node 9029 (.node 8994 (.node 8956 (.single 8551) .leaf) (.node 9009 (.single 9004) .leaf)) (.node 9114 (.node 9064 (.single 9039) .leaf) (.single 9124))))) (.node 9614 (.node 9374 (.node 9321 (.node 9219 (.node 9214 (.single 9199) .leaf) (.node 9309 (.single 9304) .leaf)) (.node 9354 (.node 9341 (.single 9336) .leaf) (.single 9359))) (.node 9509 (.node 9449 (.node 9414 (.single 9409) .leaf) (.node 9499 (.single 9464) .leaf)) (.node 9549 (.node 9544 (.single 9519) .leaf) (.single 9554)))) (.node 9799 (.node 9754 (.node 9689 (.node 9674 (.single 9619) .leaf) (.node 9719 (.single 9709) .leaf)) (.node 9789 (.node 9779 (.single 9759) .leaf) (.single 9794))) (.node 9894 (.node 9869 (.node 9849 (.single 9829) .leaf) (.single 9884)) (.node 9954 (.node 9939 (.single 9934) .leaf) (.single 9969))))))) (.node 12189 (.node 11139 (.node 10736 (.node 10584 (.node 10476 (.node 10009 (.node 10004 (.single 9989) .leaf) (.node 10464 (.single 10454) .leaf)) (.node 10569 (.node 10524 (.single 10514) .leaf) (.single 10579))) (.node 10674 (.node 10639 (.node 10604 (.single 10599) .leaf) (.node 10669 (.single 10664) .leaf)) (.node 10709 (.node 10704 (.single 10699) .leaf) (.single 10721)))) (.node 10894 (.node 10839 (.node 10769 (.node 10741 (.single 10739) .leaf) (.node 10824 (.single 10779) .leaf)) (.node 10879 (.node 10874 (.single 10864) .leaf) (.single 10884))) (.node 11054 (.node 10989 (.node 10919 (.single 10909) .leaf) (.node 11039 (.single 11004) .leaf)) (.node 11124 (.node 11094 (.single 11089) .leaf) (.single 11129))))) (.node 11774 (.node 11314 (.node 11264 (.node 11214 (.node 11164 (.single 11154) .leaf) (.node 11234 (.single 11224) .leaf)) (.node 11284 (.node 11269 (.single 11266) .leaf) (.single 11299))) (.node 11514 (.node 11374 (.node 11349 (.single 11329) .leaf) (.node 11469 (.single 11424) .leaf)) (.node 11654 (.node 11651 (.single 11634) .leaf) (.single 11759)))) (.node 12066 (.node 12019 (.node 11979 (.node 11934 (.single 11914) .leaf) (.node 11999 (.single 11984) .leaf)) (.node 12061 (.node 12039 (.single 12034) .leaf) (.single 12064))) (.node 12154 (.node 12119 (.node 12109 (.single 12099) .leaf) (.node 12139 (.single 12134) .leaf)) (.node 12174 (.node 12169 (.single 12159) .leaf) (.single 12179)))))) (.node 13556 (.node 12964 (.node 12786 (.node 12239 (.node 12209 (.node 12204 (.single 12194) .leaf) (.node 12229 (.single 12214) .leaf)) (.node 12769 (.node 12754 (.single 12249) .leaf) (.single 12774))) (.node 12839 (.node 12806 (.node 12804 (.single 12789) .leaf) (.node 12834 (.single 12809) .leaf)) (.node 12929 (.node 12889 (.single 12874) .leaf) (.single 12939)))) (.node 13186 (.node 13054 (.node 12984 (.node 12979 (.single 12974) .leaf) (.node 13019 (.single 13009) .leaf)) (.node 13154 (.node 13149 (.single 13084) .leaf) (.single 13174))) (.node 13326 (.node 13274 (.node 13264 (.single 13204) .leaf) (.node 13306 (.single 13299) .leaf)) (.node 13384 (.node 13334 (.single 13329) .leaf) (.single 13404))))) (.node 14539 (.node 14209 (.node 14014 (.node 13659 (.node 13576 (.single 13566) .leaf) (.node 13974 (.single 13909) .leaf)) (.node 14154 (.node 14069 (.single 14064) .leaf) (.single 14174))) (.node 14349 (.node 14244 (.node 14239 (.single 14224) .leaf) (.node 14344 (.single 14329) .leaf)) (.node 14449 (.node 14429 (.single 14414) .leaf) (.single 14504)))) (.node 14829 (.node 14729 (.node 14624 (.node 14619 (.single 14549) .leaf) (.node 14714 (.single 14629) .leaf)) (.node 14769 (.node 14759 (.single 14734) .leaf) (.single 14814))) (.node 14924 (.node 14849 (.node 14839 (.single 14834) .leaf) (.single 14864)) (.node 15469 (.node 15464 (.single 14944) .leaf) (.single 15519)))))))) (.node 20614 (.node 17934 (.node 16239 (.node 15854 (.node 15709 (.node 15634 (.node 15584 (.node 15574 (.single 15564) .leaf) (.node 15609 (.single 15604) .leaf)) (.node 15679 (.node 15659 (.single 15644) .leaf) (.single 15694))) (.node 15774 (.node 15739 (.node 15729 (.single 15714) .leaf) (.node 15764 (.single 15749) .leaf)) (.node 15834 (.node 15784 (.single 15779) .leaf) (.single 15849)))) (.node 16064 (.node 15949 (.node 15914 (.node 15899 (.single 15889) .leaf) (.node 15939 (.single 15919) .leaf)) (.node 16054 (.node 15994 (.single 15954) .leaf) (.single 16059))) (.node 16144 (.node 16124 (.node 16114 (.single 16099) .leaf) (.node 16134 (.single 16129) .leaf)) (.node 16229 (.node 16219 (.single 16149) .leaf) (.single 16234))))) (.node 17164 (.node 16554 (.node 16409 (.node 16339 (.node 16324 (.single 16274) .leaf) (.node 16394 (.single 16344) .leaf)) (.node 16484 (.node 16479 (.single 16474) .leaf) (.single 16544))) (.node 16904 (.node 16754 (.node 16739 (.single 16604) .leaf) (.node 16764 (.single 16759) .leaf)) (.node 17039 (.node 16999 (.single 16984) .leaf) (.single 17109)))) (.node 17811 (.node 17789 (.node 17269 (.node 17219 (.single 17214) .leaf) (.node 17779 (.single 17774) .leaf)) (.node 17804 (.node 17794 (.single 17791) .leaf) (.single 17809))) (.node 17874 (.node 17829 (.node 17821 (.single 17814) .leaf) (.node 17849 (.single 17844) .leaf)) (.node 17919 (.node 17894 (.single 17884) .leaf) (.single 17929)))))) (.node 19524 (.node 18581 (.node 18024 (.node 17984 (.node 17954 (.node 17949 (.single 17944) .leaf) (.node 17979 (.single 17969) .leaf)) (.node 18014 (.node 18004 (.single 17989) .leaf) (.single 18019))) (.node 18196 (.node 18054 (.node 18049 (.single 18039) .leaf) (.node 18094 (.single 18084) .leaf)) (.node 18404 (.node 18264 (.single 18249) .leaf) (.single 18474)))) (.node 19204 (.node 19034 (.node 19004 (.node 18994 (.single 18964) .leaf) (.node 19019 (.single 19014) .leaf)) (.node 19099 (.node 19089 (.single 19039) .leaf) (.single 19109))) (.node 19384 (.node 19344 (.node 19334 (.single 19214) .leaf) (.node 19369 (.single 19354) .leaf)) (.node 19504 (.node 19494 (.single 19484) .leaf) (.single 19509))))) (.node 19804 (.node 19694 (.node 19594 (.node 19554 (.node 19544 (.single 19529) .leaf) (.node 19579 (.single 19564) .leaf)) (.node 19634 (.node 19614 (.single 19599) .leaf) (.single 19684))) (.node 19736 (.node 19716 (.node 19704 (.single 19699) .leaf) (.node 19734 (.single 19731) .leaf)) (.node 19769 (.node 19764 (.single 19739) .leaf) (.single 19789)))) (.node 19964 (.node 19894 (.node 19854 (.node 19839 (.single 19824) .leaf) (.node 19879 (.single 19869) .leaf)) (.node 19944 (.node 19939 (.single 19904) .leaf) (.single 19949))) (.node 20019 (.node 20009 (.node 19979 (.single 19974) .leaf) (.single 20014)) (.node 20541 (.node 20516 (.single 20449) .leaf) (.single 20589))))))) (.node 25479 (.node 23181 (.node 22024 (.node 21099 (.node 20989 (.node 20859 (.node 20674 (.single 20659) .leaf) (.node 20974 (.single 20891) .leaf)) (.node 21059 (.node 20999 (.single 20994) .leaf) (.single 21079))) (.node 21641 (.node 21164 (.node 21129 (.single 21119) .leaf) (.node 21554 (.single 21499) .leaf)) (.node 21989 (.node 21759 (.single 21749) .leaf) (.single 22021)))) (.node 22829 (.node 22161 (.node 22049 (.node 22036 (.single 22026) .leaf) (.node 22129 (.single 22061) .leaf)) (.node 22806 (.node 22179 (.single 22166) .leaf) (.single 22811))) (.node 22924 (.node 22899 (.node 22849 (.single 22834) .leaf) (.node 22919 (.single 22914) .leaf)) (.node 22994 (.node 22959 (.single 22954) .leaf) (.single 23164))))) (.node 24054 (.node 23566 (.node 23289 (.node 23234 (.node 23196 (.single 23191) .leaf) (.node 23269 (.single 23254) .leaf)) (.node 23394 (.node 23369 (.single 23299) .leaf) (.single 23414))) (.node 23934 (.node 23601 (.node 23596 (.single 23581) .leaf) (.node 23694 (.single 23616) .leaf)) (.node 23966 (.node 23951 (.single 23939) .leaf) (.single 24034)))) (.node 24534 (.node 24409 (.node 24129 (.node 24079 (.single 24074) .leaf) (.node 24356 (.single 24304) .leaf)) (.node 24454 (.node 24429 (.single 24424) .leaf) (.single 24464))) (.node 24829 (.node 24779 (.node 24634 (.single 24564) .leaf) (.single 24824)) (.node 24929 (.node 24859 (.single 24849) .leaf) (.single 24989)))))) (.node 26404 (.node 25929 (.node 25759 (.node 25619 (.node 25594 (.node 25509 (.single 25504) .leaf) (.node 25614 (.single 25609) .leaf)) (.node 25654 (.node 25644 (.single 25634) .leaf) (.single 25749))) (.node 25879 (.node 25864 (.node 25794 (.single 25789) .leaf) (.node 25876 (.single 25874) .leaf)) (.node 25906 (.node 25896 (.single 25894) .leaf) (.single 25924)))) (.node 26109 (.node 25994 (.node 25959 (.node 25949 (.single 25934) .leaf) (.node 25969 (.single 25964) .leaf)) (.node 26019 (.node 26004 (.single 25999) .leaf) (.single 26039))) (.node 26299 (.node 26169 (.node 26134 (.single 26119) .leaf) (.node 26284 (.single 26229) .leaf)) (.node 26344 (.node 26334 (.single 26319) .leaf) (.single 26354))))) (.node 27184 (.node 26749 (.node 26484 (.node 26439 (.node 26424 (.single 26414) .leaf) (.node 26469 (.single 26454) .leaf)) (.node 26564 (.node 26544 (.single 26529) .leaf) (.single 26669))) (.node 27069 (.node 26994 (.node 26914 (.single 26769) .leaf) (.node 27049 (.single 27014) .leaf)) (.node 27154 (.node 27149 (.single 27139) .leaf) (.single 27159)))) (.node 27994 (.node 27854 (.node 27264 (.node 27254 (.single 27194) .leaf) (.node 27839 (.single 27314) .leaf)) (.node 27939 (.node 27889 (.single 27859) .leaf) (.single 27944))) (.node 28344 (.node 28174 (.node 28049 (.single 28034) .leaf) (.single 28341)) (.node 28484 (.node 28449 (.single 28349) .leaf) (.single 28589))))))))) (.node 38969 (.node 34119 (.node 31184 (.node 30474 (.node 29429 (.node 29114 (.node 29044 (.node 28956 (.node 28699 (.single 28694) .leaf) (.node 29006 (.single 28976) .leaf)) (.node 29079 (.node 29074 (.single 29059) .leaf) (.single 29099))) (.node 29354 (.node 29259 (.node 29239 (.single 29214) .leaf) (.node 29344 (.single 29309) .leaf)) (.node 29394 (.node 29389 (.single 29359) .leaf) (.single 29414)))) (.node 29609 (.node 29484 (.node 29459 (.node 29444 (.single 29434) .leaf) (.node 29469 (.single 29464) .leaf)) (.node 29519 (.node 29504 (.single 29499) .leaf) (.single 29589))) (.node 29884 (.node 29849 (.node 29844 (.single 29729) .leaf) (.node 29864 (.single 29854) .leaf)) (.node 29924 (.node 29904 (.single 29889) .leaf) (.single 30464))))) (.node 30904 (.node 30709 (.node 30584 (.node 30519 (.node 30499 (.single 30484) .leaf) (.node 30569 (.single 30554) .leaf)) (.node 30689 (.node 30619 (.single 30614) .leaf) (.single 30694))) (.node 30789 (.node 30729 (.node 30724 (.single 30719) .leaf) (.node 30764 (.single 30744) .leaf)) (.node 30884 (.node 30864 (.single 30794) .leaf) (.single 30899)))) (.node 31044 (.node 30984 (.node 30939 (.node 30929 (.single 30914) .leaf) (.node 30969 (.single 30949) .leaf)) (.node 31024 (.node 31016 (.single 31009) .leaf) (.single 31039))) (.node 31129 (.node 31074 (.node 31069 (.single 31059) .leaf) (.node 31104 (.single 31094) .leaf)) (.node 31159 (.node 31149 (.single 31144) .leaf) (.single 31179)))))) (.node 32234 (.node 31479 (.node 31324 (.node 31281 (.node 31249 (.node 31244 (.single 31234) .leaf) (.node 31266 (.single 31254) .leaf)) (.node 31289 (.node 31286 (.single 31284) .leaf) (.single 31314))) (.node 31389 (.node 31359 (.node 31354 (.single 31349) .leaf) (.node 31384 (.single 31369) .leaf)) (.node 31421 (.node 31419 (.single 31406) .leaf) (.single 31454)))) (.node 31774 (.node 31559 (.node 31499 (.node 31494 (.single 31489) .leaf) (.node 31549 (.single 31514) .leaf)) (.node 31704 (.node 31689 (.single 31569) .leaf) (.single 31709))) (.node 32094 (.node 32069 (.node 32054 (.single 32039) .leaf) (.node 32084 (.single 32074) .leaf)) (.node 32159 (.node 32144 (.single 32129) .leaf) (.single 32164))))) (.node 33109 (.node 32826 (.node 32794 (.node 32294 (.node 32264 (.single 32244) .leaf) (.node 32774 (.single 32319) .leaf)) (.node 32819 (.node 32809 (.single 32804) .leaf) (.single 32824))) (.node 32999 (.node 32859 (.node 32839 (.single 32829) .leaf) (.node 32984 (.single 32914) .leaf)) (.node 33054 (.node 33039 (.single 33004) .leaf) (.single 33074)))) (.node 33469 (.node 33334 (.node 33299 (.node 33284 (.single 33211) .leaf) (.node 33319 (.single 33314) .leaf)) (.node 33364 (.node 33354 (.single 33344) .leaf) (.single 33389))) (.node 33984 (.node 33699 (.node 33606 (.single 33489) .leaf) (.single 33704)) (.node 34104 (.node 34079 (.single 34069) .leaf) (.single 34114))))))) (.node 36029 (.node 34954 (.node 34614 (.node 34329 (.node 34204 (.node 34184 (.node 34139 (.single 34124) .leaf) (.node 34194 (.single 34189) .leaf)) (.node 34314 (.node 34264 (.single 34244) .leaf) (.single 34324))) (.node 34419 (.node 34379 (.node 34369 (.single 34364) .leaf) (.node 34399 (.single 34384) .leaf)) (.node 34604 (.node 34594 (.single 34439) .leaf) (.single 34609)))) (.node 34804 (.node 34744 (.node 34709 (.node 34699 (.single 34629) .leaf) (.node 34719 (.single 34714) .leaf)) (.node 34784 (.node 34769 (.single 34749) .leaf) (.single 34789))) (.node 34869 (.node 34839 (.node 34824 (.single 34814) .leaf) (.node 34854 (.single 34849) .leaf)) (.node 34929 (.node 34919 (.single 34889) .leaf) (.single 34944))))) (.node 35724 (.node 35554 (.node 35484 (.node 34994 (.node 34989 (.single 34979) .leaf) (.node 35034 (.single 34999) .leaf)) (.node 35539 (.node 35524 (.single 35514) .leaf) (.single 35549))) (.node 35644 (.node 35589 (.node 35574 (.single 35559) .leaf) (.node 35624 (.single 35594) .leaf)) (.node 35689 (.node 35679 (.single 35654) .leaf) (.single 35709)))) (.node 35936 (.node 35804 (.node 35764 (.node 35749 (.single 35734) .leaf) (.node 35799 (.single 35769) .leaf)) (.node 35904 (.node 35889 (.single 35884) .leaf) (.single 35909))) (.node 35989 (.node 35974 (.node 35969 (.single 35959) .leaf) (.single 35979)) (.node 36009 (.node 36004 (.single 35994) .leaf) (.single 36014)))))) (.node 37114 (.node 36424 (.node 36169 (.node 36084 (.node 36049 (.node 36044 (.single 36039) .leaf) (.node 36079 (.single 36074) .leaf)) (.node 36134 (.node 36109 (.single 36099) .leaf) (.single 36154))) (.node 36319 (.node 36259 (.node 36239 (.single 36189) .leaf) (.node 36294 (.single 36274) .leaf)) (.node 36364 (.node 36359 (.single 36329) .leaf) (.single 36374)))) (.node 36539 (.node 36484 (.node 36444 (.node 36434 (.single 36429) .leaf) (.node 36479 (.single 36464) .leaf)) (.node 36519 (.node 36504 (.single 36499) .leaf) (.single 36534))) (.node 36949 (.node 36569 (.node 36564 (.single 36554) .leaf) (.node 36676 (.single 36574) .leaf)) (.node 37094 (.node 37089 (.single 37029) .leaf) (.single 37099))))) (.node 37869 (.node 37304 (.node 37229 (.node 37169 (.node 37134 (.single 37124) .leaf) (.node 37219 (.single 37204) .leaf)) (.node 37274 (.node 37269 (.single 37254) .leaf) (.single 37299))) (.node 37829 (.node 37779 (.node 37774 (.single 37339) .leaf) (.node 37824 (.single 37799) .leaf)) (.node 37859 (.node 37849 (.single 37844) .leaf) (.single 37864)))) (.node 38219 (.node 38074 (.node 37964 (.node 37954 (.single 37939) .leaf) (.node 38069 (.single 37974) .leaf)) (.node 38114 (.node 38094 (.single 38079) .leaf) (.single 38199))) (.node 38581 (.node 38409 (.node 38394 (.single 38374) .leaf) (.single 38429)) (.node 38634 (.node 38614 (.single 38601) .leaf) (.single 38966)))))))) (.node 43114 (.node 40924 (.node 39839 (.node 39389 (.node 39129 (.node 39074 (.node 39049 (.node 38989 (.single 38986) .leaf) (.node 39069 (.single 39054) .leaf)) (.node 39109 (.node 39094 (.single 39089) .leaf) (.single 39124))) (.node 39264 (.node 39189 (.node 39159 (.single 39154) .leaf) (.node 39199 (.single 39194) .leaf)) (.node 39369 (.node 39339 (.single 39269) .leaf) (.single 39371)))) (.node 39724 (.node 39594 (.node 39454 (.node 39444 (.single 39434) .leaf) (.node 39579 (.single 39524) .leaf)) (.node 39714 (.node 39704 (.single 39609) .leaf) (.single 39719))) (.node 39784 (.node 39751 (.node 39739 (.single 39736) .leaf) (.node 39774 (.single 39759) .leaf)) (.node 39809 (.node 39794 (.single 39789) .leaf) (.single 39824))))) (.node 40529 (.node 39964 (.node 39899 (.node 39874 (.node 39864 (.single 39854) .leaf) (.node 39889 (.single 39879) .leaf)) (.node 39949 (.node 39924 (.single 39914) .leaf) (.single 39959))) (.node 40039 (.node 40014 (.node 39999 (.single 39994) .leaf) (.node 40029 (.single 40019) .leaf)) (.node 40494 (.node 40489 (.single 40474) .leaf) (.single 40519)))) (.node 40769 (.node 40704 (.node 40634 (.node 40624 (.single 40589) .leaf) (.node 40699 (.single 40694) .leaf)) (.node 40754 (.node 40739 (.single 40729) .leaf) (.single 40764))) (.node 40879 (.node 40799 (.node 40789 (.single 40774) .leaf) (.node 40869 (.single 40809) .leaf)) (.node 40909 (.node 40904 (.single 40894) .leaf) (.single 40914)))))) (.node 41504 (.node 41259 (.node 41051 (.node 40979 (.node 40941 (.node 40929 (.single 40926) .leaf) (.node 40946 (.single 40944) .leaf)) (.node 41026 (.node 40994 (.single 40984) .leaf) (.single 41029))) (.node 41124 (.node 41089 (.node 41084 (.single 41069) .leaf) (.node 41119 (.single 41104) .leaf)) (.node 41189 (.node 41184 (.single 41154) .leaf) (.single 41194)))) (.node 41369 (.node 41314 (.node 41294 (.node 41279 (.single 41264) .leaf) (.node 41299 (.single 41296) .leaf)) (.node 41349 (.node 41334 (.single 41329) .leaf) (.single 41359))) (.node 41429 (.node 41404 (.node 41399 (.single 41379) .leaf) (.node 41419 (.single 41414) .leaf)) (.node 41454 (.node 41439 (.single 41434) .leaf) (.single 41464))))) (.node 42349 (.node 41784 (.node 41579 (.node 41544 (.node 41534 (.single 41524) .leaf) (.node 41574 (.single 41569) .leaf)) (.node 41684 (.node 41679 (.single 41664) .leaf) (.single 41769))) (.node 42199 (.node 42079 (.node 42069 (.single 41789) .leaf) (.node 42184 (.single 42119) .leaf)) (.node 42294 (.node 42234 (.single 42209) .leaf) (.single 42304)))) (.node 42909 (.node 42829 (.node 42804 (.node 42799 (.single 42784) .leaf) (.node 42819 (.single 42816) .leaf)) (.node 42864 (.node 42839 (.single 42834) .leaf) (.single 42874))) (.node 43009 (.node 42979 (.node 42969 (.single 42919) .leaf) (.single 43004)) (.node 43064 (.node 43029 (.single 43014) .leaf) (.single 43084))))))) (.node 50939 (.node 44799 (.node 44449 (.node 43379 (.node 43304 (.node 43216 (.node 43201 (.single 43189) .leaf) (.node 43234 (.single 43221) .leaf)) (.node 43359 (.node 43354 (.single 43344) .leaf) (.single 43364))) (.node 43714 (.node 43689 (.node 43434 (.single 43424) .leaf) (.node 43709 (.single 43704) .leaf)) (.node 44129 (.node 44054 (.single 43939) .leaf) (.single 44204)))) (.node 44614 (.node 44511 (.node 44484 (.node 44474 (.single 44464) .leaf) (.node 44509 (.single 44499) .leaf)) (.node 44569 (.node 44534 (.single 44519) .leaf) (.single 44604))) (.node 44741 (.node 44719 (.node 44709 (.single 44619) .leaf) (.node 44729 (.single 44724) .leaf)) (.node 44779 (.node 44774 (.single 44751) .leaf) (.single 44789))))) (.node 50484 (.node 44929 (.node 44894 (.node 44834 (.node 44824 (.single 44814) .leaf) (.node 44884 (.single 44879) .leaf)) (.node 44914 (.node 44904 (.single 44899) .leaf) (.single 44919))) (.node 44984 (.node 44964 (.node 44939 (.single 44934) .leaf) (.node 44974 (.single 44969) .leaf)) (.node 45044 (.node 45009 (.single 45004) .leaf) (.single 50479)))) (.node 50644 (.node 50589 (.node 50546 (.node 50539 (.single 50494) .leaf) (.node 50571 (.single 50564) .leaf)) (.node 50634 (.node 50619 (.single 50609) .leaf) (.single 50639))) (.node 50779 (.node 50709 (.node 50679 (.single 50659) .leaf) (.single 50724)) (.node 50904 (.node 50884 (.single 50879) .leaf) (.single 50919)))))) (.node 51569 (.node 51169 (.node 51061 (.node 51024 (.node 50959 (.node 50954 (.single 50949) .leaf) (.node 51019 (.single 51004) .leaf)) (.node 51044 (.node 51041 (.single 51029) .leaf) (.single 51054))) (.node 51124 (.node 51094 (.node 51089 (.single 51064) .leaf) (.node 51114 (.single 51099) .leaf)) (.node 51159 (.node 51134 (.single 51129) .leaf) (.single 51164)))) (.node 51379 (.node 51324 (.node 51254 (.node 51199 (.single 51179) .leaf) (.node 51316 (.single 51269) .leaf)) (.node 51339 (.node 51336 (.single 51334) .leaf) (.single 51344))) (.node 51509 (.node 51439 (.node 51429 (.single 51389) .leaf) (.node 51464 (.single 51449) .leaf)) (.node 51554 (.node 51549 (.single 51514) .leaf) (.single 51564))))) (.node 52864 (.node 52209 (.node 52159 (.node 52059 (.node 51709 (.single 51589) .leaf) (.node 52104 (.single 52094) .leaf)) (.node 52184 (.node 52179 (.single 52174) .leaf) (.single 52199))) (.node 52354 (.node 52314 (.node 52234 (.single 52219) .leaf) (.node 52339 (.single 52319) .leaf)) (.node 52814 (.node 52809 (.single 52359) .leaf) (.single 52849)))) (.node 53049 (.node 52969 (.node 52899 (.node 52894 (.single 52874) .leaf) (.node 52919 (.single 52909) .leaf)) (.node 52989 (.node 52984 (.single 52979) .leaf) (.single 53024))) (.node 53234 (.node 53124 (.node 53094 (.single 53074) .leaf) (.single 53129)) (.node 53364 (.node 53329 (.single 53314) .leaf) (.single 53369)))))))))) (.node 74654 (.node 64949 (.node 60654 (.node 56699 (.node 54774 (.node 54244 (.node 53714 (.node 53514 (.node 53434 (.node 53409 (.single 53404) .leaf) (.node 53504 (.single 53439) .leaf)) (.node 53699 (.node 53649 (.single 53611) .leaf) (.single 53704))) (.node 54134 (.node 54084 (.node 54004 (.single 53964) .leaf) (.node 54109 (.single 54104) .leaf)) (.node 54214 (.node 54194 (.single 54179) .leaf) (.single 54239)))) (.node 54594 (.node 54459 (.node 54369 (.node 54349 (.single 54249) .leaf) (.node 54389 (.single 54384) .leaf)) (.node 54489 (.node 54474 (.single 54469) .leaf) (.single 54554))) (.node 54669 (.node 54634 (.node 54624 (.single 54599) .leaf) (.node 54659 (.single 54649) .leaf)) (.node 54754 (.node 54739 (.single 54734) .leaf) (.single 54769))))) (.node 55974 (.node 55019 (.node 54904 (.node 54879 (.node 54854 (.single 54819) .leaf) (.node 54894 (.single 54889) .leaf)) (.node 54979 (.node 54924 (.single 54914) .leaf) (.single 55009))) (.node 55719 (.node 55639 (.node 55629 (.single 55624) .leaf) (.node 55679 (.single 55649) .leaf)) (.node 55921 (.node 55804 (.single 55734) .leaf) (.single 55926)))) (.node 56269 (.node 56134 (.node 56094 (.node 56069 (.single 55989) .leaf) (.node 56104 (.single 56099) .leaf)) (.node 56184 (.node 56164 (.single 56149) .leaf) (.single 56259))) (.node 56409 (.node 56314 (.node 56309 (.single 56294) .leaf) (.node 56399 (.single 56349) .leaf)) (.node 56584 (.node 56524 (.single 56504) .leaf) (.single 56594)))))) (.node 59039 (.node 57934 (.node 57249 (.node 57094 (.node 56899 (.node 56884 (.single 56779) .leaf) (.node 57084 (.single 57079) .leaf)) (.node 57179 (.node 57164 (.single 57119) .leaf) (.single 57239))) (.node 57851 (.node 57344 (.node 57309 (.single 57259) .leaf) (.node 57849 (.single 57834) .leaf)) (.node 57914 (.node 57884 (.single 57854) .leaf) (.single 57919)))) (.node 58199 (.node 58094 (.node 57974 (.node 57969 (.single 57959) .leaf) (.node 58079 (.single 58064) .leaf)) (.node 58134 (.node 58129 (.single 58099) .leaf) (.single 58184))) (.node 58729 (.node 58234 (.node 58229 (.single 58216) .leaf) (.node 58514 (.single 58494) .leaf)) (.node 59004 (.node 58999 (.single 58954) .leaf) (.single 59009))))) (.node 59649 (.node 59371 (.node 59214 (.node 59104 (.node 59094 (.single 59074) .leaf) (.node 59174 (.single 59164) .leaf)) (.node 59249 (.node 59244 (.single 59219) .leaf) (.single 59254))) (.node 59419 (.node 59391 (.node 59386 (.single 59374) .leaf) (.node 59404 (.single 59394) .leaf)) (.node 59534 (.node 59514 (.single 59489) .leaf) (.single 59564)))) (.node 60524 (.node 59859 (.node 59779 (.node 59769 (.single 59744) .leaf) (.node 59849 (.single 59844) .leaf)) (.node 60509 (.node 59894 (.single 59879) .leaf) (.single 60514))) (.node 60581 (.node 60561 (.node 60544 (.single 60529) .leaf) (.single 60579)) (.node 60629 (.node 60614 (.single 60609) .leaf) (.single 60649))))))) (.node 62264 (.node 61344 (.node 60999 (.node 60819 (.node 60754 (.node 60704 (.node 60689 (.single 60669) .leaf) (.node 60724 (.single 60719) .leaf)) (.node 60789 (.node 60784 (.single 60774) .leaf) (.single 60794))) (.node 60914 (.node 60889 (.node 60829 (.single 60824) .leaf) (.node 60899 (.single 60894) .leaf)) (.node 60969 (.node 60934 (.single 60924) .leaf) (.single 60979)))) (.node 61124 (.node 61054 (.node 61034 (.node 61019 (.single 61004) .leaf) (.node 61046 (.single 61039) .leaf)) (.node 61074 (.node 61066 (.single 61064) .leaf) (.single 61109))) (.node 61264 (.node 61194 (.node 61159 (.single 61154) .leaf) (.node 61209 (.single 61204) .leaf)) (.node 61334 (.node 61331 (.single 61309) .leaf) (.single 61341))))) (.node 61719 (.node 61459 (.node 61419 (.node 61389 (.node 61379 (.single 61354) .leaf) (.node 61404 (.single 61399) .leaf)) (.node 61449 (.node 61439 (.single 61424) .leaf) (.single 61454))) (.node 61681 (.node 61589 (.node 61574 (.single 61564) .leaf) (.node 61599 (.single 61594) .leaf)) (.node 61701 (.node 61696 (.single 61684) .leaf) (.single 61704)))) (.node 62149 (.node 62034 (.node 61894 (.node 61809 (.single 61784) .leaf) (.node 61944 (.single 61909) .leaf)) (.node 62099 (.node 62049 (.single 62044) .leaf) (.single 62139))) (.node 62194 (.node 62169 (.node 62159 (.single 62154) .leaf) (.node 62189 (.single 62184) .leaf)) (.node 62229 (.node 62224 (.single 62209) .leaf) (.single 62254)))))) (.node 64084 (.node 63059 (.node 62919 (.node 62874 (.node 62824 (.node 62819 (.single 62359) .leaf) (.node 62859 (.single 62854) .leaf)) (.node 62894 (.node 62889 (.single 62884) .leaf) (.single 62909))) (.node 62979 (.node 62939 (.node 62929 (.single 62924) .leaf) (.node 62959 (.single 62954) .leaf)) (.node 63014 (.node 62999 (.single 62989) .leaf) (.single 63049)))) (.node 63231 (.node 63189 (.node 63099 (.node 63094 (.single 63069) .leaf) (.node 63139 (.single 63119) .leaf)) (.node 63221 (.node 63209 (.single 63199) .leaf) (.single 63224))) (.node 64004 (.node 63709 (.node 63454 (.single 63449) .leaf) (.node 63994 (.single 63979) .leaf)) (.node 64064 (.node 64049 (.single 64014) .leaf) (.single 64079))))) (.node 64679 (.node 64424 (.node 64219 (.node 64164 (.node 64149 (.single 64119) .leaf) (.node 64214 (.single 64189) .leaf)) (.node 64389 (.node 64274 (.single 64224) .leaf) (.single 64394))) (.node 64609 (.node 64589 (.node 64539 (.single 64504) .leaf) (.node 64604 (.single 64599) .leaf)) (.node 64644 (.node 64639 (.single 64624) .leaf) (.single 64669)))) (.node 64849 (.node 64779 (.node 64749 (.node 64739 (.single 64729) .leaf) (.node 64774 (.single 64764) .leaf)) (.node 64834 (.node 64819 (.single 64814) .leaf) (.single 64844))) (.node 64899 (.node 64884 (.node 64879 (.single 64854) .leaf) (.single 64889)) (.node 64934 (.node 64919 (.single 64904) .leaf) (.single 64939)))))))) (.node 69799 (.node 66954 (.node 66039 (.node 65674 (.node 65519 (.node 65024 (.node 64974 (.node 64959 (.single 64954) .leaf) (.node 65019 (.single 64984) .leaf)) (.node 65499 (.node 65064 (.single 65054) .leaf) (.single 65509))) (.node 65619 (.node 65579 (.node 65554 (.single 65534) .leaf) (.node 65614 (.single 65584) .leaf)) (.node 65649 (.node 65634 (.single 65624) .leaf) (.single 65659)))) (.node 65779 (.node 65744 (.node 65719 (.node 65694 (.single 65684) .leaf) (.node 65729 (.single 65724) .leaf)) (.node 65764 (.node 65759 (.single 65754) .leaf) (.single 65776))) (.node 65969 (.node 65829 (.node 65814 (.single 65786) .leaf) (.node 65899 (.single 65834) .leaf)) (.node 66009 (.node 66004 (.single 65999) .leaf) (.single 66034))))) (.node 66384 (.node 66219 (.node 66079 (.node 66056 (.node 66054 (.single 66044) .leaf) (.node 66076 (.single 66071) .leaf)) (.node 66144 (.node 66104 (.single 66089) .leaf) (.single 66149))) (.node 66339 (.node 66301 (.node 66289 (.single 66284) .leaf) (.node 66321 (.single 66316) .leaf)) (.node 66359 (.node 66354 (.single 66351) .leaf) (.single 66369)))) (.node 66534 (.node 66456 (.node 66429 (.node 66424 (.single 66394) .leaf) (.node 66454 (.single 66444) .leaf)) (.node 66499 (.node 66464 (.single 66459) .leaf) (.single 66529))) (.node 66686 (.node 66579 (.node 66564 (.single 66559) .leaf) (.node 66594 (.single 66584) .leaf)) (.node 66709 (.node 66704 (.single 66689) .leaf) (.single 66824)))))) (.node 68124 (.node 67841 (.node 67199 (.node 67154 (.node 67094 (.node 67089 (.single 67084) .leaf) (.node 67144 (.single 67119) .leaf)) (.node 67189 (.node 67174 (.single 67159) .leaf) (.single 67194))) (.node 67299 (.node 67244 (.node 67229 (.single 67214) .leaf) (.node 67294 (.single 67269) .leaf)) (.node 67809 (.node 67329 (.single 67304) .leaf) (.single 67819)))) (.node 67994 (.node 67899 (.node 67879 (.node 67856 (.single 67844) .leaf) (.node 67894 (.single 67889) .leaf)) (.node 67969 (.node 67944 (.single 67914) .leaf) (.single 67984))) (.node 68069 (.node 68019 (.node 68004 (.single 67999) .leaf) (.node 68049 (.single 68039) .leaf)) (.node 68109 (.node 68099 (.single 68089) .leaf) (.single 68119))))) (.node 69219 (.node 68379 (.node 68249 (.node 68224 (.node 68144 (.single 68139) .leaf) (.node 68239 (.single 68229) .leaf)) (.node 68354 (.node 68314 (.single 68294) .leaf) (.single 68369))) (.node 69044 (.node 68714 (.node 68524 (.single 68389) .leaf) (.node 69034 (.single 68959) .leaf)) (.node 69204 (.node 69124 (.single 69049) .leaf) (.single 69209)))) (.node 69484 (.node 69349 (.node 69259 (.node 69229 (.single 69224) .leaf) (.node 69294 (.single 69264) .leaf)) (.node 69396 (.node 69381 (.single 69364) .leaf) (.single 69474))) (.node 69594 (.node 69559 (.node 69504 (.single 69499) .leaf) (.single 69574)) (.node 69749 (.node 69744 (.single 69649) .leaf) (.single 69754))))))) (.node 71709 (.node 70899 (.node 70069 (.node 69924 (.node 69859 (.node 69819 (.node 69814 (.single 69804) .leaf) (.node 69839 (.single 69824) .leaf)) (.node 69904 (.node 69884 (.single 69874) .leaf) (.single 69909))) (.node 69994 (.node 69964 (.node 69959 (.single 69954) .leaf) (.node 69989 (.single 69979) .leaf)) (.node 70029 (.node 70014 (.single 69999) .leaf) (.single 70034)))) (.node 70659 (.node 70584 (.node 70519 (.node 70514 (.single 70504) .leaf) (.node 70549 (.single 70524) .leaf)) (.node 70629 (.node 70619 (.single 70609) .leaf) (.single 70654))) (.node 70784 (.node 70759 (.node 70734 (.single 70689) .leaf) (.node 70769 (.single 70764) .leaf)) (.node 70834 (.node 70829 (.single 70799) .leaf) (.single 70839))))) (.node 71289 (.node 71049 (.node 70994 (.node 70939 (.node 70924 (.single 70904) .leaf) (.node 70969 (.single 70944) .leaf)) (.node 71024 (.node 71014 (.single 71009) .leaf) (.single 71039))) (.node 71199 (.node 71144 (.node 71094 (.single 71074) .leaf) (.node 71154 (.single 71149) .leaf)) (.node 71224 (.node 71214 (.single 71204) .leaf) (.single 71284)))) (.node 71504 (.node 71441 (.node 71364 (.node 71339 (.single 71316) .leaf) (.node 71399 (.single 71389) .leaf)) (.node 71494 (.node 71469 (.single 71466) .leaf) (.single 71499))) (.node 71569 (.node 71534 (.node 71529 (.single 71519) .leaf) (.single 71539)) (.node 71659 (.node 71609 (.single 71589) .leaf) (.single 71704)))))) (.node 73074 (.node 72814 (.node 72219 (.node 72129 (.node 72089 (.node 72079 (.single 71904) .leaf) (.node 72114 (.single 72109) .leaf)) (.node 72179 (.node 72169 (.single 72164) .leaf) (.single 72199))) (.node 72324 (.node 72269 (.node 72239 (.single 72229) .leaf) (.node 72299 (.single 72274) .leaf)) (.node 72374 (.node 72369 (.single 72344) .leaf) (.single 72379)))) (.node 72904 (.node 72856 (.node 72834 (.node 72829 (.single 72824) .leaf) (.node 72849 (.single 72846) .leaf)) (.node 72884 (.node 72869 (.single 72864) .leaf) (.single 72899))) (.node 72964 (.node 72939 (.node 72934 (.single 72919) .leaf) (.node 72954 (.single 72949) .leaf)) (.node 72999 (.node 72989 (.single 72969) .leaf) (.single 73069))))) (.node 74159 (.node 73534 (.node 73124 (.node 73104 (.node 73094 (.single 73079) .leaf) (.node 73114 (.single 73109) .leaf)) (.node 73246 (.node 73209 (.single 73129) .leaf) (.single 73251))) (.node 74059 (.node 74019 (.node 73744 (.single 73616) .leaf) (.node 74054 (.single 74039) .leaf)) (.node 74124 (.node 74104 (.single 74094) .leaf) (.single 74129)))) (.node 74389 (.node 74264 (.node 74229 (.node 74214 (.single 74164) .leaf) (.node 74249 (.single 74234) .leaf)) (.node 74304 (.node 74299 (.single 74279) .leaf) (.single 74369))) (.node 74479 (.node 74459 (.node 74444 (.single 74409) .leaf) (.single 74474)) (.node 74619 (.node 74614 (.single 74549) .leaf) (.single 74644))))))))) (.node 84769 (.node 79659 (.node 76789 (.node 75844 (.node 75524 (.node 74914 (.node 74864 (.node 74794 (.node 74769 (.single 74684) .leaf) (.node 74859 (.single 74829) .leaf)) (.node 74899 (.node 74894 (.single 74889) .leaf) (.single 74909))) (.node 75014 (.node 74994 (.node 74934 (.single 74924) .leaf) (.node 75004 (.single 74999) .leaf)) (.node 75074 (.node 75049 (.single 75019) .leaf) (.single 75519)))) (.node 75669 (.node 75591 (.node 75554 (.node 75544 (.single 75529) .leaf) (.node 75576 (.single 75564) .leaf)) (.node 75644 (.node 75634 (.single 75596) .leaf) (.single 75659))) (.node 75764 (.node 75739 (.node 75734 (.single 75699) .leaf) (.node 75754 (.single 75749) .leaf)) (.node 75824 (.node 75774 (.single 75769) .leaf) (.single 75839))))) (.node 76299 (.node 76114 (.node 75984 (.node 75944 (.node 75929 (.single 75904) .leaf) (.node 75979 (.single 75949) .leaf)) (.node 76044 (.node 76034 (.single 76029) .leaf) (.single 76104))) (.node 76224 (.node 76139 (.node 76124 (.single 76119) .leaf) (.node 76159 (.single 76149) .leaf)) (.node 76289 (.node 76279 (.single 76229) .leaf) (.single 76294)))) (.node 76509 (.node 76454 (.node 76359 (.node 76329 (.single 76314) .leaf) (.node 76399 (.single 76384) .leaf)) (.node 76499 (.node 76489 (.single 76474) .leaf) (.single 76504))) (.node 76579 (.node 76544 (.node 76539 (.single 76534) .leaf) (.node 76574 (.single 76569) .leaf)) (.node 76679 (.node 76614 (.single 76604) .leaf) (.single 76784)))))) (.node 78049 (.node 77314 (.node 77174 (.node 77064 (.node 76824 (.node 76819 (.single 76799) .leaf) (.node 76859 (.single 76834) .leaf)) (.node 77154 (.node 77104 (.single 77069) .leaf) (.single 77164))) (.node 77221 (.node 77204 (.node 77199 (.single 77184) .leaf) (.node 77216 (.single 77209) .leaf)) (.node 77239 (.node 77236 (.single 77224) .leaf) (.single 77309)))) (.node 77874 (.node 77384 (.node 77344 (.node 77339 (.single 77329) .leaf) (.node 77379 (.single 77349) .leaf)) (.node 77854 (.node 77839 (.single 77829) .leaf) (.single 77864))) (.node 77979 (.node 77934 (.node 77909 (.single 77904) .leaf) (.node 77974 (.single 77954) .leaf)) (.node 78014 (.node 78009 (.single 78004) .leaf) (.single 78029))))) (.node 79064 (.node 78249 (.node 78134 (.node 78084 (.node 78079 (.single 78074) .leaf) (.node 78119 (.single 78109) .leaf)) (.node 78214 (.node 78149 (.single 78144) .leaf) (.single 78234))) (.node 78484 (.node 78309 (.node 78259 (.single 78254) .leaf) (.node 78399 (.single 78389) .leaf)) (.node 78529 (.node 78514 (.single 78494) .leaf) (.single 78876)))) (.node 79494 (.node 79274 (.node 79159 (.node 79124 (.single 79109) .leaf) (.node 79254 (.single 79199) .leaf)) (.node 79449 (.node 79414 (.single 79379) .leaf) (.single 79479))) (.node 79579 (.node 79554 (.node 79549 (.single 79544) .leaf) (.single 79569)) (.node 79639 (.node 79604 (.single 79589) .leaf) (.single 79654))))))) (.node 81389 (.node 80744 (.node 79969 (.node 79834 (.node 79794 (.node 79744 (.node 79739 (.single 79684) .leaf) (.node 79779 (.single 79764) .leaf)) (.node 79824 (.node 79814 (.single 79799) .leaf) (.single 79829))) (.node 79919 (.node 79899 (.node 79864 (.single 79849) .leaf) (.node 79914 (.single 79904) .leaf)) (.node 79954 (.node 79934 (.single 79929) .leaf) (.single 79964)))) (.node 80561 (.node 80059 (.node 79999 (.node 79989 (.single 79974) .leaf) (.node 80039 (.single 80034) .leaf)) (.node 80509 (.node 80079 (.single 80074) .leaf) (.single 80534))) (.node 80649 (.node 80604 (.node 80599 (.single 80584) .leaf) (.node 80634 (.single 80619) .leaf)) (.node 80699 (.node 80669 (.single 80654) .leaf) (.single 80739))))) (.node 81054 (.node 80914 (.node 80814 (.node 80794 (.node 80779 (.single 80754) .leaf) (.node 80809 (.single 80804) .leaf)) (.node 80899 (.node 80849 (.single 80839) .leaf) (.single 80909))) (.node 80989 (.node 80946 (.node 80934 (.single 80931) .leaf) (.node 80969 (.single 80951) .leaf)) (.node 81024 (.node 81014 (.single 81004) .leaf) (.single 81034)))) (.node 81209 (.node 81154 (.node 81089 (.node 81084 (.single 81059) .leaf) (.node 81129 (.single 81109) .leaf)) (.node 81189 (.node 81164 (.single 81159) .leaf) (.single 81194))) (.node 81294 (.node 81234 (.node 81229 (.single 81214) .leaf) (.single 81284)) (.node 81329 (.node 81319 (.single 81304) .leaf) (.single 81334)))))) (.node 83044 (.node 82189 (.node 81514 (.node 81459 (.node 81409 (.node 81404 (.single 81399) .leaf) (.node 81444 (.single 81419) .leaf)) (.node 81494 (.node 81479 (.single 81469) .leaf) (.single 81504))) (.node 81609 (.node 81564 (.node 81544 (.single 81539) .leaf) (.node 81584 (.single 81579) .leaf)) (.node 82174 (.node 82074 (.single 81724) .leaf) (.single 82179)))) (.node 82354 (.node 82274 (.node 82239 (.node 82214 (.single 82209) .leaf) (.node 82264 (.single 82249) .leaf)) (.node 82334 (.node 82319 (.single 82284) .leaf) (.single 82349))) (.node 82879 (.node 82844 (.node 82839 (.single 82369) .leaf) (.node 82874 (.single 82854) .leaf)) (.node 83019 (.node 83009 (.single 82999) .leaf) (.single 83034))))) (.node 84364 (.node 83399 (.node 83149 (.node 83104 (.node 83084 (.single 83054) .leaf) (.node 83124 (.single 83119) .leaf)) (.node 83241 (.node 83159 (.single 83154) .leaf) (.single 83384))) (.node 83754 (.node 83641 (.node 83636 (.single 83499) .leaf) (.node 83749 (.single 83646) .leaf)) (.node 84314 (.node 84059 (.single 83974) .leaf) (.single 84359)))) (.node 84551 (.node 84419 (.node 84399 (.node 84384 (.single 84374) .leaf) (.node 84411 (.single 84409) .leaf)) (.node 84479 (.node 84469 (.single 84454) .leaf) (.single 84539))) (.node 84654 (.node 84629 (.node 84609 (.single 84594) .leaf) (.single 84644)) (.node 84699 (.node 84679 (.single 84664) .leaf) (.single 84744)))))))) (.node 89474 (.node 86464 (.node 85739 (.node 85049 (.node 84909 (.node 84864 (.node 84801 (.node 84799 (.single 84784) .leaf) (.node 84814 (.single 84804) .leaf)) (.node 84889 (.node 84884 (.single 84869) .leaf) (.single 84904))) (.node 85004 (.node 84959 (.node 84944 (.single 84919) .leaf) (.node 84979 (.single 84974) .leaf)) (.node 85029 (.node 85014 (.single 85009) .leaf) (.single 85044)))) (.node 85634 (.node 85574 (.node 85539 (.node 85519 (.single 85084) .leaf) (.node 85566 (.single 85551) .leaf)) (.node 85609 (.node 85604 (.single 85599) .leaf) (.single 85624))) (.node 85679 (.node 85654 (.node 85644 (.single 85639) .leaf) (.node 85674 (.single 85669) .leaf)) (.node 85709 (.node 85704 (.single 85694) .leaf) (.single 85729))))) (.node 86044 (.node 85854 (.node 85799 (.node 85774 (.node 85749 (.single 85744) .leaf) (.node 85784 (.single 85779) .leaf)) (.node 85844 (.node 85829 (.single 85814) .leaf) (.single 85849))) (.node 85994 (.node 85959 (.node 85939 (.single 85919) .leaf) (.node 85989 (.single 85984) .leaf)) (.node 86029 (.node 86019 (.single 86009) .leaf) (.single 86039)))) (.node 86214 (.node 86134 (.node 86064 (.node 86059 (.single 86054) .leaf) (.node 86114 (.single 86094) .leaf)) (.node 86179 (.node 86169 (.single 86164) .leaf) (.single 86204))) (.node 86374 (.node 86336 (.node 86321 (.single 86229) .leaf) (.node 86369 (.single 86341) .leaf)) (.node 86404 (.node 86394 (.single 86379) .leaf) (.single 86414)))))) (.node 87919 (.node 87209 (.node 86729 (.node 86569 (.node 86544 (.node 86529 (.single 86484) .leaf) (.node 86554 (.single 86549) .leaf)) (.node 86624 (.node 86619 (.single 86604) .leaf) (.single 86709))) (.node 87174 (.node 87069 (.node 86869 (.single 86849) .leaf) (.node 87149 (.single 87079) .leaf)) (.node 87194 (.node 87184 (.single 87179) .leaf) (.single 87199)))) (.node 87384 (.node 87279 (.node 87244 (.node 87219 (.single 87214) .leaf) (.node 87254 (.single 87249) .leaf)) (.node 87349 (.node 87314 (.single 87284) .leaf) (.single 87359))) (.node 87874 (.node 87849 (.node 87839 (.single 87394) .leaf) (.node 87864 (.single 87859) .leaf)) (.node 87894 (.node 87884 (.single 87879) .leaf) (.single 87909))))) (.node 88299 (.node 88109 (.node 88054 (.node 87989 (.node 87949 (.single 87934) .leaf) (.node 88049 (.single 88014) .leaf)) (.node 88074 (.node 88069 (.single 88059) .leaf) (.single 88089))) (.node 88224 (.node 88144 (.node 88129 (.single 88124) .leaf) (.node 88164 (.single 88154) .leaf)) (.node 88259 (.node 88256 (.single 88244) .leaf) (.single 88261)))) (.node 89174 (.node 89034 (.node 88754 (.node 88734 (.single 88409) .leaf) (.node 89016 (.single 88759) .leaf)) (.node 89084 (.node 89039 (.single 89036) .leaf) (.single 89104))) (.node 89401 (.node 89244 (.node 89239 (.single 89229) .leaf) (.single 89384)) (.node 89421 (.node 89416 (.single 89404) .leaf) (.single 89424))))))) (.node 91524 (.node 90709 (.node 89949 (.node 89824 (.node 89789 (.node 89664 (.node 89609 (.single 89529) .leaf) (.node 89784 (.single 89704) .leaf)) (.node 89806 (.node 89804 (.single 89799) .leaf) (.single 89809))) (.node 89869 (.node 89844 (.node 89839 (.single 89834) .leaf) (.node 89859 (.single 89854) .leaf)) (.node 89929 (.node 89924 (.single 89879) .leaf) (.single 89939)))) (.node 90539 (.node 90034 (.node 89994 (.node 89979 (.single 89964) .leaf) (.node 90019 (.single 90009) .leaf)) (.node 90089 (.node 90054 (.single 90049) .leaf) (.single 90534))) (.node 90614 (.node 90569 (.node 90559 (.single 90544) .leaf) (.node 90606 (.single 90594) .leaf)) (.node 90649 (.node 90644 (.single 90629) .leaf) (.single 90674))))) (.node 91174 (.node 90961 (.node 90814 (.node 90754 (.node 90744 (.single 90734) .leaf) (.node 90789 (.single 90784) .leaf)) (.node 90854 (.node 90839 (.single 90819) .leaf) (.single 90859))) (.node 91099 (.node 91029 (.node 91024 (.single 90989) .leaf) (.node 91084 (.single 91034) .leaf)) (.node 91154 (.node 91139 (.single 91104) .leaf) (.single 91164)))) (.node 91374 (.node 91309 (.node 91224 (.node 91209 (.single 91189) .leaf) (.node 91244 (.single 91239) .leaf)) (.node 91341 (.node 91329 (.single 91314) .leaf) (.single 91364))) (.node 91419 (.node 91399 (.node 91394 (.single 91384) .leaf) (.single 91414)) (.node 91489 (.node 91479 (.single 91449) .leaf) (.single 91519)))))) (.node 93079 (.node 92274 (.node 91731 (.node 91619 (.node 91584 (.node 91549 (.single 91539) .leaf) (.node 91594 (.single 91589) .leaf)) (.node 91709 (.node 91629 (.single 91624) .leaf) (.single 91711))) (.node 92164 (.node 92109 (.node 92096 (.single 92091) .leaf) (.node 92119 (.single 92114) .leaf)) (.node 92254 (.node 92239 (.single 92189) .leaf) (.single 92259)))) (.node 92924 (.node 92394 (.node 92354 (.node 92344 (.single 92339) .leaf) (.node 92389 (.single 92364) .leaf)) (.node 92881 (.node 92849 (.single 92399) .leaf) (.single 92889))) (.node 93024 (.node 92989 (.node 92959 (.single 92949) .leaf) (.node 93009 (.single 93004) .leaf)) (.node 93064 (.node 93059 (.single 93044) .leaf) (.single 93074))))) (.node 94424 (.node 93264 (.node 93149 (.node 93124 (.node 93099 (.single 93089) .leaf) (.node 93134 (.single 93129) .leaf)) (.node 93249 (.node 93169 (.single 93159) .leaf) (.single 93254))) (.node 94139 (.node 93656 (.node 93651 (.single 93271) .leaf) (.node 94124 (.single 94059) .leaf)) (.node 94179 (.node 94174 (.single 94149) .leaf) (.single 94384)))) (.node 94814 (.node 94619 (.node 94509 (.node 94494 (.single 94429) .leaf) (.node 94534 (.single 94524) .leaf)) (.node 94709 (.node 94699 (.single 94634) .leaf) (.single 94779))) (.node 94989 (.node 94929 (.node 94884 (.single 94849) .leaf) (.single 94954)) (.node 95059 (.node 95034 (.single 95024) .leaf) (.single 95069)))))))))))
private def b155_2_4 : BTree := (.node 54014 (.node 31464 (.node 17829 (.node 9289 (.node 7189 (.node 6229 (.node 5834 (.node 5739 (.single 5599) .leaf) (.node 6219 (.single 5839) .leaf)) (.node 6639 (.node 6299 (.single 6294) .leaf) (.single 7114))) (.node 8679 (.node 8329 (.node 8074 (.single 7204) .leaf) (.node 8674 (.single 8669) .leaf)) (.node 9079 (.node 8959 (.single 8956) .leaf) (.single 9099)))) (.node 13964 (.node 12939 (.node 11509 (.node 11409 (.single 9299) .leaf) (.node 12134 (.single 12124) .leaf)) (.node 13049 (.node 13019 (.single 12944) .leaf) (.single 13054))) (.node 16484 (.node 14341 (.node 14336 (.single 14314) .leaf) (.single 16149)) (.node 17059 (.node 16686 (.single 16659) .leaf) (.single 17069))))) (.node 25879 (.node 18999 (.node 18304 (.node 17989 (.node 17979 (.single 17849) .leaf) (.node 18199 (.single 18194) .leaf)) (.node 18979 (.node 18669 (.single 18664) .leaf) (.single 18984))) (.node 24144 (.node 20834 (.node 19419 (.single 19414) .leaf) (.node 24129 (.single 22044) .leaf)) (.node 24439 (.node 24359 (.single 24354) .leaf) (.single 24464)))) (.node 28314 (.node 26666 (.node 26099 (.node 26039 (.single 25889) .leaf) (.node 26661 (.single 26109) .leaf)) (.node 27824 (.node 27014 (.single 27009) .leaf) (.single 28024))) (.node 30794 (.node 29014 (.node 28989 (.single 28924) .leaf) (.single 30779)) (.node 31254 (.node 31004 (.single 30984) .leaf) (.single 31424)))))) (.node 39544 (.node 34239 (.node 32829 (.node 31666 (.node 31494 (.node 31489 (.single 31479) .leaf) (.node 31651 (.single 31499) .leaf)) (.node 31701 (.node 31686 (.single 31681) .leaf) (.single 32119))) (.node 34104 (.node 32899 (.node 32879 (.single 32864) .leaf) (.node 32999 (.single 32994) .leaf)) (.node 34189 (.node 34154 (.single 34124) .leaf) (.single 34194)))) (.node 36774 (.node 35979 (.node 35729 (.node 35724 (.single 35524) .leaf) (.node 35959 (.single 35734) .leaf)) (.node 36249 (.node 36084 (.single 36079) .leaf) (.single 36759))) (.node 38709 (.node 37339 (.node 37214 (.single 36784) .leaf) (.single 37974)) (.node 39371 (.node 39224 (.single 39214) .leaf) (.single 39529))))) (.node 42279 (.node 41439 (.node 40999 (.node 40909 (.node 40904 (.single 40894) .leaf) (.node 40994 (.single 40914) .leaf)) (.node 41419 (.node 41159 (.single 41089) .leaf) (.single 41429))) (.node 41764 (.node 41684 (.node 41664 (.single 41474) .leaf) (.node 41716 (.single 41691) .leaf)) (.node 42254 (.node 41789 (.single 41779) .leaf) (.single 42269)))) (.node 51359 (.node 50589 (.node 43109 (.node 42309 (.single 42294) .leaf) (.node 44199 (.single 44004) .leaf)) (.node 50914 (.node 50749 (.single 50714) .leaf) (.single 50919))) (.node 51774 (.node 51514 (.node 51499 (.single 51379) .leaf) (.single 51554)) (.node 53244 (.node 51794 (.single 51789) .leaf) (.single 53269))))))) (.node 74679 (.node 64644 (.node 60789 (.node 57224 (.node 57084 (.node 55644 (.node 54529 (.single 54119) .leaf) (.node 56049 (.single 56034) .leaf)) (.node 57184 (.node 57169 (.single 57164) .leaf) (.single 57204))) (.node 60634 (.node 59409 (.node 58269 (.single 58249) .leaf) (.node 60584 (.single 59419) .leaf)) (.node 60774 (.node 60739 (.single 60644) .leaf) (.single 60784)))) (.node 62839 (.node 61459 (.node 61284 (.node 61104 (.single 60794) .leaf) (.node 61349 (.single 61334) .leaf)) (.node 62169 (.node 61494 (.single 61484) .leaf) (.single 62194))) (.node 64414 (.node 63479 (.node 63469 (.single 63079) .leaf) (.single 63969)) (.node 64609 (.node 64599 (.single 64479) .leaf) (.single 64624))))) (.node 68389 (.node 66599 (.node 65999 (.node 65759 (.node 65754 (.single 65589) .leaf) (.node 65989 (.single 65764) .leaf)) (.node 66184 (.node 66179 (.single 66044) .leaf) (.single 66594))) (.node 67999 (.node 67934 (.node 67899 (.single 67854) .leaf) (.node 67994 (.single 67984) .leaf)) (.node 68249 (.node 68244 (.single 68004) .leaf) (.single 68379)))) (.node 71094 (.node 70659 (.node 70629 (.node 69629 (.single 69589) .leaf) (.node 70644 (.single 70639) .leaf)) (.node 70784 (.node 70734 (.single 70724) .leaf) (.single 70794))) (.node 73249 (.node 73004 (.node 72989 (.single 72309) .leaf) (.single 73234)) (.node 73989 (.node 73739 (.single 73719) .leaf) (.single 74664)))))) (.node 86961 (.node 81059 (.node 77174 (.node 75949 (.node 75594 (.node 75519 (.single 75509) .leaf) (.node 75774 (.single 75599) .leaf)) (.node 77059 (.node 76464 (.single 76439) .leaf) (.single 77164))) (.node 79669 (.node 77889 (.node 77349 (.single 77344) .leaf) (.node 79094 (.single 79089) .leaf)) (.node 81049 (.node 80989 (.single 79684) .leaf) (.single 81054)))) (.node 84164 (.node 81704 (.node 81336 (.node 81314 (.single 81199) .leaf) (.node 81539 (.single 81529) .leaf)) (.node 84034 (.node 84029 (.single 82384) .leaf) (.single 84154))) (.node 85814 (.node 84664 (.node 84406 (.single 84396) .leaf) (.single 85809)) (.node 86354 (.node 86341 (.single 86219) .leaf) (.single 86951))))) (.node 90524 (.node 87864 (.node 87299 (.node 87209 (.node 87199 (.single 87184) .leaf) (.node 87219 (.single 87214) .leaf)) (.node 87839 (.node 87824 (.single 87324) .leaf) (.single 87849))) (.node 88759 (.node 87954 (.node 87884 (.single 87879) .leaf) (.node 88754 (.single 88399) .leaf)) (.node 89624 (.node 89564 (.single 89544) .leaf) (.single 89629)))) (.node 92359 (.node 91379 (.node 91014 (.node 90624 (.single 90534) .leaf) (.node 91364 (.single 91024) .leaf)) (.node 91834 (.node 91829 (.single 91814) .leaf) (.single 92344))) (.node 94041 (.node 93254 (.node 93059 (.single 93054) .leaf) (.single 93269)) (.node 94629 (.node 94174 (.single 94164) .leaf) (.single 94634))))))))
private def b155_2_8 : BTree := (.node 50616 (.node 24461 (.node 12901 (.node 9421 (.node 8271 (.node 6366 (.node 5591 (.single 5571) (.single 6341)) (.node 8266 (.single 6741) .leaf)) (.node 8651 (.node 8291 (.single 8281) .leaf) (.node 9061 (.single 8666) .leaf))) (.node 10596 (.node 9446 (.node 9441 (.single 9436) .leaf) (.node 10591 (.single 10581) .leaf)) (.node 10981 (.node 10976 (.single 10961) .leaf) (.node 12891 (.single 12116) .leaf)))) (.node 18681 (.node 14831 (.node 14061 (.node 13291 (.single 13286) (.single 13681)) (.node 14451 (.single 14066) .leaf)) (.node 17916 (.node 17891 (.single 15601) .leaf) (.node 18676 (.single 18661) .leaf))) (.node 22141 (.node 19456 (.node 19446 (.single 18686) .leaf) (.node 22126 (.single 20611) .leaf)) (.node 23296 (.node 22911 (.single 22896) .leaf) (.node 24436 (.single 23306) .leaf))))) (.node 34086 (.node 28671 (.node 27131 (.node 25591 (.node 24841 (.single 24821) (.single 24846)) (.node 25976 (.single 25616) .leaf)) (.node 27156 (.node 27151 (.single 27146) .leaf) (.node 28286 (.single 27926) .leaf))) (.node 32906 (.node 32151 (.node 29061 (.single 29056) .leaf) (.node 32161 (.single 32156) .leaf)) (.node 33691 (.node 32926 (.single 32921) .leaf) (.node 34081 (.single 33696) .leaf)))) (.node 39081 (.node 36781 (.node 36756 (.node 34851 (.single 34831) (.single 36011)) (.node 36776 (.single 36771) .leaf)) (.node 38696 (.node 38316 (.single 37166) .leaf) (.node 38706 (.single 38701) .leaf))) (.node 41376 (.node 40621 (.node 39856 (.single 39091) .leaf) (.node 40631 (.single 40626) .leaf)) (.node 42171 (.node 41396 (.single 41381) .leaf) (.node 44096 (.single 42936) .leaf)))))) (.node 77186 (.node 63706 (.node 60631 (.node 52951 (.node 51406 (.node 51386 (.single 50641) (.single 51401)) (.node 52946 (.single 51411) .leaf)) (.node 53696 (.node 53336 (.single 53311) .leaf) (.node 58331 (.single 54466) .leaf))) (.node 61781 (.node 61036 (.node 61031 (.single 60641) .leaf) (.node 61421 (.single 61396) .leaf)) (.node 62181 (.node 61801 (.single 61796) .leaf) (.node 62191 (.single 62186) .leaf)))) (.node 69121 (.node 66401 (.node 66016 (.node 63726 (.single 63721) (.single 63731)) (.node 66041 (.single 66036) .leaf)) (.node 69096 (.node 68351 (.single 67171) .leaf) (.node 69116 (.single 69111) .leaf))) (.node 74886 (.node 70641 (.node 69506 (.single 69501) .leaf) (.node 74871 (.single 70656) .leaf)) (.node 76436 (.node 74896 (.single 74891) .leaf) (.node 77181 (.single 76821) .leaf))))) (.node 84906 (.node 79511 (.node 78721 (.node 78336 (.node 77201 (.single 77196) (.single 77206)) (.node 78361 (.single 78351) .leaf)) (.node 78746 (.node 78736 (.single 78726) .leaf) (.node 79131 (.single 79106) .leaf))) (.node 83341 (.node 81416 (.node 81056 (.single 81051) .leaf) (.node 81436 (.single 81431) .leaf)) (.node 83751 (.node 83366 (.single 83361) .leaf) (.node 84881 (.single 84111) .leaf)))) (.node 90671 (.node 87196 (.node 85676 (.node 85666 (.single 85651) .leaf) (.node 87191 (.single 86806) .leaf)) (.node 87981 (.node 87966 (.single 87961) .leaf) (.node 90656 (.single 88366) .leaf))) (.node 92991 (.node 91831 (.node 91811 (.single 91041) .leaf) (.node 92986 (.single 92221) .leaf)) (.node 93371 (.node 93356 (.single 93351) .leaf) (.node 94916 (.single 93376) .leaf)))))))
private def b155_2_12 : BTree := (.node 62191 (.node 20996 (.node 18661 (.node 8656 (.node 8651 (.single 7136) .leaf) (.single 8671)) (.node 19066 (.single 19061) (.single 19071))) (.node 35986 (.node 29841 (.single 29826) (.single 29846)) (.node 44071 (.single 36011) (.single 44091)))) (.node 78741 (.node 74101 (.node 69881 (.single 69866) (.single 69891)) (.node 78726 (.single 74106) (.single 78736))) (.node 83726 (.node 79126 (.single 78746) (.single 79131)) (.node 93741 (.single 83751) (.single 93751)))))
private def b155_2_16 : BTree := (.node 50774 (.node 25024 (.node 12824 (.node 9054 (.node 6404 (.node 6119 (.node 5694 (.node 5454 (.single 5449) (.single 5594)) (.node 5824 (.single 5769) (.single 6089))) (.node 6329 (.node 6241 (.single 6219) (.single 6261)) (.node 6394 (.single 6384) .leaf))) (.node 7884 (.node 7784 (.node 7274 (.single 7014) (.single 7294)) (.node 7819 (.single 7794) .leaf)) (.node 8029 (.node 7924 (.single 7909) (.single 8014)) (.node 9044 (.single 8379) .leaf)))) (.node 10884 (.node 9849 (.node 9331 (.node 9169 (.single 9064) (.single 9321)) (.node 9694 (.single 9404) (.single 9764))) (.node 10009 (.node 9929 (.single 9919) (.single 9939)) (.node 10864 (.single 10494) .leaf))) (.node 11459 (.node 10949 (.node 10919 (.single 10914) (.single 10934)) (.node 11369 (.single 11349) .leaf)) (.node 12039 (.node 11894 (.single 11474) (.single 11899)) (.node 12819 (.single 12179) .leaf))))) (.node 17794 (.node 16029 (.node 15449 (.node 13979 (.node 13034 (.single 12999) (.single 13191)) (.node 14839 (.single 14559) (.single 15014))) (.node 15884 (.node 15519 (.single 15464) (.single 15534)) (.node 16006 (.single 16001) .leaf))) (.node 16394 (.node 16289 (.node 16094 (.single 16059) (.single 16229)) (.node 16389 (.single 16299) .leaf)) (.node 17074 (.node 16656 (.single 16544) (.single 17054)) (.node 17244 (.single 17184) .leaf)))) (.node 19874 (.node 19194 (.node 18049 (.node 17814 (.single 17809) (.single 17829)) (.node 18454 (.single 18339) .leaf)) (.node 19629 (.node 19454 (.single 19434) (.single 19554)) (.node 19859 (.single 19774) .leaf))) (.node 21769 (.node 20614 (.node 20019 (.single 19879) (.single 20609)) (.node 20929 (.single 20924) .leaf)) (.node 23566 (.node 22134 (.single 22129) (.single 22149)) (.node 24004 (.single 23581) .leaf)))))) (.node 36679 (.node 32094 (.node 29119 (.node 27159 (.node 26034 (.node 25526 (.single 25521) (.single 25619)) (.node 26229 (.single 26104) (.single 27154))) (.node 27954 (.node 27219 (.single 27186) (.single 27229)) (.node 28379 (.single 27959) .leaf))) (.node 30619 (.node 30479 (.node 29469 (.single 29364) (.single 30029)) (.node 30614 (.single 30584) .leaf)) (.node 31564 (.node 30899 (.single 30689) (.single 30904)) (.node 32074 (.single 32019) .leaf)))) (.node 35034 (.node 34559 (.node 32806 (.node 32264 (.single 32259) (.single 32774)) (.node 33576 (.single 33074) .leaf)) (.node 34814 (.node 34789 (.single 34574) (.single 34804)) (.node 34964 (.single 34919) .leaf))) (.node 36014 (.node 35989 (.node 35764 (.single 35759) (.single 35769)) (.node 36009 (.single 36004) .leaf)) (.node 36324 (.node 36099 (.single 36079) (.single 36319)) (.node 36464 (.single 36459) .leaf))))) (.node 41569 (.node 39754 (.node 38631 (.node 37989 (.node 37124 (.single 37064) (.single 37849)) (.node 38094 (.single 38004) (.single 38424))) (.node 39704 (.node 39374 (.single 39109) (.single 39494)) (.node 39749 (.single 39714) .leaf))) (.node 41379 (.node 40494 (.node 39934 (.single 39759) (.single 40039)) (.node 41174 (.single 40949) .leaf)) (.node 41464 (.node 41411 (.single 41404) (.single 41431)) (.node 41509 (.single 41504) .leaf)))) (.node 44054 (.node 43064 (.node 42784 (.node 42219 (.single 42209) (.single 42234)) (.node 42994 (.single 42864) .leaf)) (.node 43216 (.node 43204 (.single 43201) (.single 43214)) (.node 43989 (.single 43974) .leaf))) (.node 44964 (.node 44376 (.node 44149 (.single 44064) (.single 44356)) (.node 44834 (.single 44764) .leaf)) (.node 50519 (.node 45004 (.single 44969) (.single 45044)) (.node 50764 (.single 50639) .leaf))))))) (.node 74894 (.node 64954 (.node 57799 (.node 52979 (.node 51814 (.node 51264 (.node 51064 (.single 51059) (.single 51134)) (.node 51544 (.single 51369) (.single 51809))) (.node 52809 (.node 52324 (.single 52159) (.single 52794)) (.node 52929 (.single 52814) .leaf))) (.node 54084 (.node 53284 (.node 53004 (.single 52989) (.single 53014)) (.node 53444 (.single 53304) .leaf)) (.node 55054 (.node 54344 (.single 54104) (.single 54774)) (.node 55919 (.single 55909) .leaf)))) (.node 60999 (.node 59776 (.node 58239 (.node 57864 (.single 57819) (.single 57884)) (.node 59444 (.single 59339) (.single 59464))) (.node 60889 (.node 60599 (.single 60059) (.single 60809)) (.node 60984 (.single 60899) .leaf))) (.node 62979 (.node 61529 (.node 61174 (.single 61159) (.single 61389)) (.node 62324 (.single 62314) .leaf)) (.node 64749 (.node 62999 (.single 62994) (.single 64219)) (.node 64949 (.single 64814) .leaf))))) (.node 69964 (.node 67081 (.node 65829 (.node 65554 (.node 65064 (.single 65029) (.single 65551)) (.node 65779 (.single 65584) (.single 65799))) (.node 66349 (.node 66149 (.single 65969) (.single 66284)) (.node 67071 (.single 66384) .leaf))) (.node 69429 (.node 69149 (.node 67829 (.single 67199) (.single 68134)) (.node 69364 (.single 69154) .leaf)) (.node 69579 (.node 69534 (.single 69524) (.single 69574)) (.node 69929 (.single 69839) .leaf)))) (.node 72199 (.node 70729 (.node 70566 (.node 70029 (.single 70014) (.single 70069)) (.node 70624 (.single 70586) .leaf)) (.node 71534 (.node 71354 (.single 71014) (.single 71359)) (.node 71729 (.single 71539) .leaf))) (.node 74189 (.node 73079 (.node 73004 (.single 72204) (.single 73059)) (.node 73454 (.single 73114) .leaf)) (.node 74559 (.node 74269 (.single 74199) (.single 74389)) (.node 74889 (.single 74874) .leaf)))))) (.node 84799 (.node 79894 (.node 77934 (.node 76224 (.node 75809 (.node 75074 (.single 74934) (.single 75739)) (.node 76014 (.single 76009) (.single 76119))) (.node 77219 (.node 76534 (.single 76524) (.single 76544)) (.node 77924 (.single 77239) .leaf))) (.node 79519 (.node 78749 (.node 78039 (.single 78029) (.single 78724)) (.node 79134 (.single 79024) .leaf)) (.node 79829 (.node 79744 (.single 79639) (.single 79814)) (.node 79884 (.single 79869) .leaf)))) (.node 81574 (.node 80934 (.node 80529 (.node 80079 (.single 79904) (.single 80514)) (.node 80814 (.single 80794) .leaf)) (.node 81229 (.node 81194 (.single 80954) (.single 81209)) (.node 81529 (.single 81409) .leaf))) (.node 84114 (.node 82239 (.node 81929 (.single 81584) (.single 82174)) (.node 83219 (.single 83054) .leaf)) (.node 84454 (.node 84274 (.single 84139) (.single 84449)) (.node 84784 (.single 84489) .leaf))))) (.node 89914 (.node 87289 (.node 85989 (.node 85644 (.node 85084 (.single 85014) (.single 85639)) (.node 85809 (.single 85749) (.single 85969))) (.node 86379 (.node 86114 (.single 86024) (.single 86164)) (.node 87079 (.single 87059) .leaf))) (.node 88349 (.node 88024 (.node 87934 (.single 87389) (.single 88014)) (.node 88334 (.single 88144) .leaf)) (.node 89424 (.node 88369 (.single 88364) (.single 88494)) (.node 89889 (.single 89474) .leaf)))) (.node 92359 (.node 91014 (.node 90089 (.node 89939 (.single 89929) (.single 90054)) (.node 90534 (.single 90524) .leaf)) (.node 91829 (.node 91364 (.single 91024) (.single 91379)) (.node 92344 (.single 91834) .leaf))) (.node 93266 (.node 93239 (.node 93059 (.single 93054) (.single 93234)) (.node 93261 (.single 93254) .leaf)) (.node 94174 (.node 93271 (.single 93269) (.single 94164)) (.node 94634 (.single 94629) .leaf))))))))
private def b155_2_20 : BTree := (.node 43254 (.node 27149 (.node 15969 (.node 9554 (.node 7804 (.node 5949 (.single 5939) .leaf) (.single 9549)) (.node 10879 (.single 10864) (.single 13334))) (.node 19099 (.node 17269 (.single 15994) (.single 17289)) (.node 26669 (.single 19109) (.single 27134)))) (.node 39579 (.node 32014 (.node 31774 (.single 27154) (.single 31779)) (.node 38199 (.single 33029) (.single 38219))) (.node 40629 (.node 40609 (.single 39584) (.single 40624)) (.node 42874 (.single 42064) (.single 43234))))) (.node 71534 (.node 63244 (.node 58704 (.node 52979 (.node 52969 (.single 44164) .leaf) (.single 54214)) (.node 61559 (.single 58729) (.single 63224))) (.node 69381 (.node 66289 (.single 66059) (.single 68964)) (.node 69419 (.single 69396) (.single 71529)))) (.node 80809 (.node 76824 (.node 75614 (.single 74654) (.single 76819)) (.node 79169 (.single 79159) (.single 80794))) (.node 86134 (.node 84044 (.single 82179) (.single 84064)) (.node 91711 (.single 89369) (.single 91731))))))
private def b155_2_24 : BTree := (.node 37141 (.node 20611 (.node 16376 (.node 13291 (.single 13286) (.single 16351)) (.node 20601 (.single 20591) .leaf)) (.node 27921 (.node 24076 (.single 24051) (.single 27901)) (.node 31776 (.single 28306) .leaf))) (.node 40621 (.node 38686 (.node 37166 (.single 37161) (.single 38681)) (.node 40606 (.single 38701) .leaf)) (.node 43711 (.node 43706 (.single 40626) .leaf) (.node 90681 (.single 54876) .leaf))))
private def b155_2_28 : BTree := (.node 24846 (.node 9061 (.single 9036) (.single 24841)) (.node 33691 (.single 33676) (.single 33696)))
private def b155_2_32 : BTree := (.node 55509 (.node 28186 (.node 14854 (.node 9829 (.node 7796 (.node 6289 (.node 5774 (.node 5769 (.single 5459) .leaf) (.node 6279 (.single 6079) .leaf)) (.node 6754 (.node 6334 (.single 6324) .leaf) (.single 7791))) (.node 9339 (.node 8049 (.node 7944 (.single 7924) .leaf) (.node 9334 (.single 9324) .leaf)) (.node 9744 (.node 9589 (.single 9344) .leaf) (.single 9824)))) (.node 11119 (.node 10494 (.node 9904 (.node 9899 (.single 9834) .leaf) (.node 10479 (.single 9964) .leaf)) (.node 10919 (.node 10881 (.single 10709) .leaf) (.single 11004))) (.node 13089 (.node 12174 (.node 12169 (.single 11434) .leaf) (.single 13079)) (.node 14374 (.node 14364 (.single 13954) .leaf) (.single 14429))))) (.node 20641 (.node 18059 (.node 15889 (.node 15526 (.node 15516 (.single 14874) .leaf) (.node 15884 (.single 15539) .leaf)) (.node 17164 (.node 16309 (.single 16099) .leaf) (.single 18039))) (.node 19179 (.node 19069 (.node 19064 (.single 19054) .leaf) (.single 19074)) (.node 19909 (.node 19809 (.single 19799) .leaf) (.single 19929)))) (.node 25704 (.node 22816 (.node 21399 (.node 21394 (.single 20999) .leaf) (.node 22796 (.single 21414) .leaf)) (.node 25626 (.node 24754 (.single 23004) .leaf) (.single 25651))) (.node 26384 (.node 26364 (.node 26179 (.single 26159) .leaf) (.single 26379)) (.node 27229 (.node 27049 (.single 26424) .leaf) (.single 27244)))))) (.node 40509 (.node 34754 (.node 31359 (.node 30659 (.node 29744 (.node 29354 (.single 29344) .leaf) (.node 29749 (.single 29746) .leaf)) (.node 31319 (.node 31109 (.single 31094) .leaf) (.single 31339))) (.node 32894 (.node 31549 (.node 31534 (.single 31529) .leaf) (.single 32269)) (.node 34579 (.node 34089 (.single 34084) .leaf) (.single 34734)))) (.node 37159 (.node 36119 (.node 35694 (.node 35679 (.single 34884) .leaf) (.node 36114 (.single 35874) .leaf)) (.node 36469 (.node 36259 (.single 36164) .leaf) (.single 37144))) (.node 39369 (.node 38009 (.node 37204 (.single 37169) .leaf) (.single 38359)) (.node 39984 (.node 39894 (.single 39819) .leaf) (.single 40004))))) (.node 44794 (.node 41454 (.node 41114 (.node 40714 (.node 40564 (.single 40529) .leaf) (.node 41054 (.single 41034) .leaf)) (.node 41349 (.node 41184 (.single 41124) .leaf) (.single 41364))) (.node 44074 (.node 43224 (.node 42944 (.single 42259) .leaf) (.single 43954)) (.node 44704 (.node 44369 (.single 44359) .leaf) (.single 44761)))) (.node 52159 (.node 51129 (.node 44864 (.node 44809 (.single 44799) .leaf) (.node 51114 (.single 50569) .leaf)) (.node 52034 (.node 51589 (.single 51584) .leaf) (.single 52039))) (.node 54524 (.node 52914 (.node 52859 (.single 52814) .leaf) (.single 53049)) (.node 54984 (.node 54974 (.single 54959) .leaf) (.single 54994))))))) (.node 74129 (.node 64864 (.node 60619 (.node 59094 (.node 57364 (.node 56449 (.node 55744 (.single 55734) .leaf) (.node 57359 (.single 56696) .leaf)) (.node 58974 (.node 58969 (.single 57854) .leaf) (.single 59089))) (.node 59859 (.node 59489 (.node 59464 (.single 59109) .leaf) (.single 59529)) (.node 60494 (.node 59884 (.single 59874) .leaf) (.single 60599)))) (.node 62846 (.node 61459 (.node 60819 (.node 60724 (.single 60714) .leaf) (.node 61434 (.single 61179) .leaf)) (.node 62334 (.node 61474 (.single 61469) .leaf) (.single 62836))) (.node 63094 (.node 62939 (.node 62856 (.single 62851) .leaf) (.single 63084)) (.node 64379 (.node 64119 (.single 63734) .leaf) (.single 64399))))) (.node 69159 (.node 66579 (.node 65579 (.node 64924 (.node 64914 (.single 64869) .leaf) (.node 65039 (.single 64989) .leaf)) (.node 66174 (.node 65719 (.single 65709) .leaf) (.single 66324))) (.node 68064 (.node 67229 (.node 67224 (.single 67104) .leaf) (.single 68029)) (.node 68109 (.node 68104 (.single 68074) .leaf) (.single 68139)))) (.node 71484 (.node 69869 (.node 69734 (.node 69544 (.single 69519) .leaf) (.node 69769 (.single 69754) .leaf)) (.node 70819 (.node 69894 (.single 69889) .leaf) (.single 70839))) (.node 73079 (.node 72974 (.node 72289 (.single 71569) .leaf) (.single 73069)) (.node 74104 (.node 73104 (.single 73094) .leaf) (.single 74119)))))) (.node 83261 (.node 80009 (.node 77139 (.node 76019 (.node 75039 (.node 75034 (.single 75014) .leaf) (.node 75774 (.single 75589) .leaf)) (.node 76589 (.node 76399 (.single 76394) .leaf) (.single 76719))) (.node 79414 (.node 77944 (.node 77244 (.single 77234) .leaf) (.single 79124)) (.node 79949 (.node 79789 (.single 79774) .leaf) (.single 80004)))) (.node 81399 (.node 80681 (.node 80561 (.node 80509 (.single 80024) .leaf) (.node 80619 (.single 80594) .leaf)) (.node 81189 (.node 80701 (.single 80686) .leaf) (.single 81339))) (.node 81579 (.node 81424 (.node 81419 (.single 81404) .leaf) (.single 81439)) (.node 82866 (.node 82856 (.single 81584) .leaf) (.single 83256))))) (.node 87109 (.node 85624 (.node 84854 (.node 84499 (.node 84419 (.single 84414) .leaf) (.node 84524 (.single 84514) .leaf)) (.node 85554 (.node 84989 (.single 84874) .leaf) (.single 85564))) (.node 86444 (.node 85729 (.node 85714 (.single 85644) .leaf) (.single 85744)) (.node 86809 (.node 86519 (.single 86449) .leaf) (.single 86834)))) (.node 89974 (.node 89119 (.node 87254 (.node 87234 (.single 87114) .leaf) (.node 88246 (.single 87949) .leaf)) (.node 89559 (.node 89139 (.single 89124) .leaf) (.single 89784))) (.node 92199 (.node 90944 (.node 90804 (.single 89984) .leaf) (.single 91554)) (.node 94824 (.node 93019 (.single 92219) .leaf) (.single 94964))))))))
private def b155_2_36 : BTree := (.node 65649 (.node 33596 (.node 7904 (.node 7884 (.single 5504) (.single 7889)) (.node 12914 (.single 12909) (.single 33576))) (.node 51309 (.node 50644 (.single 50639) (.single 51289)) (.node 65634 (.single 52954) .leaf))) (.node 75664 (.node 70699 (.node 65659 (.single 65654) (.single 70689)) (.node 75644 (.single 71329) (.single 75649))) (.node 88651 (.node 88631 (.single 80709) (.single 88646)) (.node 93646 (.single 93636) .leaf))))
private def b155_2_40 : BTree := (.node 65651 (.node 12911 (.node 7881 (.node 5596 (.node 5586 (.single 5571) .leaf) (.single 6741)) (.node 7901 (.single 7886) (.single 12906))) (.node 37926 (.node 28671 (.single 19841) (.single 37916)) (.node 60626 (.single 41401) (.single 60646)))) (.node 77956 (.node 72961 (.node 67941 (.single 66426) (.single 72951)) (.node 72971 (.single 72966) (.single 77951))) (.node 81416 (.node 79876 (.single 77971) (.single 79901)) (.node 84496 (.single 84136) (.single 94531)))))
private def b155_2_44 : BTree := (.node 28311 (.node 23301 (.node 23286 (.single 23281) .leaf) (.single 28306)) (.node 63341 (.node 63336 (.single 63321) .leaf) (.single 63346)))
private def b155_2_48 : BTree := (.node 51159 (.node 30519 (.node 15749 (.node 12229 (.node 9764 (.node 8044 (.single 8029) .leaf) (.single 10654)) (.node 14044 (.single 12806) (.single 14069))) (.node 26349 (.node 16094 (.single 16089) (.single 19914)) (.node 29479 (.single 28939) (.single 29499)))) (.node 37826 (.node 36504 (.node 34824 (.single 32164) (.single 34894)) (.node 37194 (.single 37184) (.single 37811))) (.node 43221 (.node 39829 (.single 39724) (.single 41369)) (.node 44869 (.single 44844) (.single 44974))))) (.node 72934 (.node 64959 (.node 60934 (.node 55656 (.single 54389) (.single 55676)) (.node 64109 (.single 64094) (.single 64114))) (.node 66429 (.node 65729 (.single 64994) (.single 66404)) (.node 70034 (.single 69789) (.single 72239)))) (.node 81494 (.node 79409 (.node 78014 (.single 74899) (.single 79394)) (.node 80044 (.single 79834) (.single 81164))) (.node 89949 (.node 85599 (.single 84804) (.single 88129)) (.node 91464 (.single 90769) (.single 91484))))))
private def b155_2_52 : BTree := (.node 90719 (.node 35629 (.single 35604) (.single 73636)) (.node 92969 (.single 91349) (.single 92994)))
private def b155_2_56 : BTree := (.node 82976 (.node 82956 (.single 40631) (.single 82971)) (.node 92991 (.single 92966) .leaf))
private def b155_2_60 : BTree := (.node 88371 (.single 88346) .leaf)

private def getBucket155 (ph rem : ℕ) : BTree :=
  match ph, rem with
  | 0, 3 => b155_0_3
  | 0, 7 => b155_0_7
  | 0, 11 => b155_0_11
  | 0, 15 => b155_0_15
  | 0, 19 => b155_0_19
  | 0, 23 => b155_0_23
  | 0, 27 => b155_0_27
  | 0, 31 => b155_0_31
  | 0, 35 => b155_0_35
  | 0, 39 => b155_0_39
  | 0, 43 => b155_0_43
  | 0, 47 => b155_0_47
  | 0, 51 => b155_0_51
  | 0, 55 => b155_0_55
  | 0, 59 => b155_0_59
  | 0, 63 => b155_0_63
  | 1, 0 => b155_1_0
  | 1, 2 => b155_1_2
  | 1, 4 => b155_1_4
  | 1, 6 => b155_1_6
  | 1, 8 => b155_1_8
  | 1, 10 => b155_1_10
  | 1, 12 => b155_1_12
  | 1, 14 => b155_1_14
  | 1, 16 => b155_1_16
  | 1, 18 => b155_1_18
  | 1, 20 => b155_1_20
  | 1, 22 => b155_1_22
  | 1, 24 => b155_1_24
  | 1, 26 => b155_1_26
  | 1, 28 => b155_1_28
  | 1, 30 => b155_1_30
  | 1, 32 => b155_1_32
  | 1, 34 => b155_1_34
  | 1, 36 => b155_1_36
  | 1, 38 => b155_1_38
  | 1, 40 => b155_1_40
  | 1, 42 => b155_1_42
  | 1, 44 => b155_1_44
  | 1, 46 => b155_1_46
  | 1, 48 => b155_1_48
  | 1, 50 => b155_1_50
  | 1, 52 => b155_1_52
  | 1, 54 => b155_1_54
  | 1, 56 => b155_1_56
  | 1, 58 => b155_1_58
  | 1, 60 => b155_1_60
  | 1, 62 => b155_1_62
  | 2, 0 => b155_2_0
  | 2, 4 => b155_2_4
  | 2, 8 => b155_2_8
  | 2, 12 => b155_2_12
  | 2, 16 => b155_2_16
  | 2, 20 => b155_2_20
  | 2, 24 => b155_2_24
  | 2, 28 => b155_2_28
  | 2, 32 => b155_2_32
  | 2, 36 => b155_2_36
  | 2, 40 => b155_2_40
  | 2, 44 => b155_2_44
  | 2, 48 => b155_2_48
  | 2, 52 => b155_2_52
  | 2, 56 => b155_2_56
  | 2, 60 => b155_2_60
  | _, _ => .leaf

private def maskMod155Fast (m : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  match m with
  | 0 => (1, 1, 1, 1, 1, 1)
  | 1 => (0, 3, 3, 3, 3, 3)
  | 2 => (2, 1, 4, 0, 11, 11)
  | 3 => (0, 3, 5, 0, 7, 14)
  | 4 => (1, 1, 3, 7, 7, 8)
  | 5 => (0, 3, 2, 10, 8, 5)
  | 6 => (2, 1, 5, 0, 12, 12)
  | 7 => (0, 3, 1, 0, 10, 17)
  | 8 => (1, 3, 1, 1, 4, 14)
  | 9 => (0, 4, 3, 3, 12, 4)
  | 10 => (2, 3, 4, 0, 5, 2)
  | 11 => (0, 4, 5, 0, 2, 6)
  | 12 => (1, 3, 3, 7, 2, 17)
  | 13 => (0, 4, 2, 10, 6, 13)
  | 14 => (2, 3, 5, 0, 9, 16)
  | 15 => (0, 4, 1, 0, 1, 10)
  | 16 => (1, 1, 4, 9, 1, 16)
  | 17 => (0, 3, 5, 5, 3, 10)
  | 18 => (2, 1, 2, 0, 11, 5)
  | 19 => (0, 3, 6, 0, 7, 15)
  | 20 => (1, 1, 5, 8, 7, 14)
  | 21 => (0, 3, 1, 2, 8, 4)
  | 22 => (2, 1, 6, 0, 12, 2)
  | 23 => (0, 3, 4, 0, 10, 6)
  | 24 => (1, 3, 4, 9, 4, 15)
  | 25 => (0, 4, 5, 5, 12, 7)
  | 26 => (2, 3, 2, 0, 5, 13)
  | 27 => (0, 4, 6, 0, 2, 1)
  | 28 => (1, 3, 5, 8, 2, 6)
  | 29 => (0, 4, 1, 2, 6, 18)
  | 30 => (2, 3, 6, 0, 9, 9)
  | 31 => (0, 4, 4, 0, 1, 8)
  | 32 => (1, 1, 3, 8, 8, 2)
  | 33 => (0, 3, 2, 2, 11, 6)
  | 34 => (2, 1, 5, 0, 10, 3)
  | 35 => (0, 3, 1, 0, 4, 9)
  | 36 => (1, 1, 2, 1, 4, 16)
  | 37 => (0, 3, 6, 3, 12, 10)
  | 38 => (2, 1, 1, 0, 5, 5)
  | 39 => (0, 3, 3, 0, 2, 15)
  | 40 => (1, 3, 3, 8, 6, 9)
  | 41 => (0, 4, 2, 2, 5, 8)
  | 42 => (2, 3, 5, 0, 1, 4)
  | 43 => (0, 4, 1, 0, 3, 12)
  | 44 => (1, 3, 2, 1, 3, 15)
  | 45 => (0, 4, 6, 3, 9, 7)
  | 46 => (2, 3, 1, 0, 7, 13)
  | 47 => (0, 4, 3, 0, 8, 1)
  | 48 => (1, 1, 5, 6, 8, 13)
  | 49 => (0, 3, 1, 7, 11, 1)
  | 50 => (2, 1, 6, 0, 10, 10)
  | 51 => (0, 3, 4, 0, 4, 11)
  | 52 => (1, 1, 1, 9, 4, 9)
  | 53 => (0, 3, 3, 5, 12, 8)
  | 54 => (2, 1, 4, 0, 5, 4)
  | 55 => (0, 3, 5, 0, 2, 12)
  | 56 => (1, 3, 5, 6, 6, 11)
  | 57 => (0, 4, 1, 7, 5, 14)
  | 58 => (2, 3, 6, 0, 1, 7)
  | 59 => (0, 4, 4, 0, 3, 2)
  | 60 => (1, 3, 1, 9, 3, 12)
  | 61 => (0, 4, 3, 5, 9, 17)
  | 62 => (2, 3, 4, 0, 7, 18)
  | 63 => (0, 4, 5, 0, 8, 16)
  | _ => (1, 1, 1, 1, 1, 1)

private def validSubs155 (ph rem : ℕ) : List (ℕ × ℕ) :=
  match ph, rem with
  | 0, 3 => [(0,0),(1,1),(3,1)]
  | 0, 7 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1)]
  | 0, 11 => [(0,0),(1,1),(3,1),(8,0),(9,1),(11,1)]
  | 0, 15 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(8,0),(9,1),(11,1),(12,0),(13,1),(15,1)]
  | 0, 19 => [(0,0),(1,1),(3,1),(16,0),(17,1),(19,1)]
  | 0, 23 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(16,0),(17,1),(19,1),(20,0),(21,1),(23,1)]
  | 0, 27 => [(0,0),(1,1),(3,1),(8,0),(9,1),(11,1),(16,0),(17,1),(19,1),(24,0),(25,1),(27,1)]
  | 0, 31 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(8,0),(9,1),(11,1),(12,0),(13,1),(15,1),(16,0),(17,1),(19,1),(20,0),(21,1),(23,1),(24,0),(25,1),(27,1),(28,0),(29,1),(31,1)]
  | 0, 35 => [(0,0),(1,1),(3,1),(32,0),(33,1),(35,1)]
  | 0, 39 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(32,0),(33,1),(35,1),(36,0),(37,1),(39,1)]
  | 0, 43 => [(0,0),(1,1),(3,1),(8,0),(9,1),(11,1),(32,0),(33,1),(35,1),(40,0),(41,1),(43,1)]
  | 0, 47 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(8,0),(9,1),(11,1),(12,0),(13,1),(15,1),(32,0),(33,1),(35,1),(36,0),(37,1),(39,1),(40,0),(41,1),(43,1),(44,0),(45,1),(47,1)]
  | 0, 51 => [(0,0),(1,1),(3,1),(16,0),(17,1),(19,1),(32,0),(33,1),(35,1),(48,0),(49,1),(51,1)]
  | 0, 55 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(16,0),(17,1),(19,1),(20,0),(21,1),(23,1),(32,0),(33,1),(35,1),(36,0),(37,1),(39,1),(48,0),(49,1),(51,1),(52,0),(53,1),(55,1)]
  | 0, 59 => [(0,0),(1,1),(3,1),(8,0),(9,1),(11,1),(16,0),(17,1),(19,1),(24,0),(25,1),(27,1),(32,0),(33,1),(35,1),(40,0),(41,1),(43,1),(48,0),(49,1),(51,1),(56,0),(57,1),(59,1)]
  | 0, 63 => [(0,0),(1,1),(3,1),(4,0),(5,1),(7,1),(8,0),(9,1),(11,1),(12,0),(13,1),(15,1),(16,0),(17,1),(19,1),(20,0),(21,1),(23,1),(24,0),(25,1),(27,1),(28,0),(29,1),(31,1),(32,0),(33,1),(35,1),(36,0),(37,1),(39,1),(40,0),(41,1),(43,1),(44,0),(45,1),(47,1),(48,0),(49,1),(51,1),(52,0),(53,1),(55,1),(56,0),(57,1),(59,1),(60,0),(61,1),(63,1)]
  | 1, 0 => []
  | 1, 2 => [(2,2)]
  | 1, 4 => []
  | 1, 6 => [(2,2),(6,2)]
  | 1, 8 => []
  | 1, 10 => [(2,2),(10,2)]
  | 1, 12 => []
  | 1, 14 => [(2,2),(6,2),(10,2),(14,2)]
  | 1, 16 => []
  | 1, 18 => [(2,2),(18,2)]
  | 1, 20 => []
  | 1, 22 => [(2,2),(6,2),(18,2),(22,2)]
  | 1, 24 => []
  | 1, 26 => [(2,2),(10,2),(18,2),(26,2)]
  | 1, 28 => []
  | 1, 30 => [(2,2),(6,2),(10,2),(14,2),(18,2),(22,2),(26,2),(30,2)]
  | 1, 32 => []
  | 1, 34 => [(2,2),(34,2)]
  | 1, 36 => []
  | 1, 38 => [(2,2),(6,2),(34,2),(38,2)]
  | 1, 40 => []
  | 1, 42 => [(2,2),(10,2),(34,2),(42,2)]
  | 1, 44 => []
  | 1, 46 => [(2,2),(6,2),(10,2),(14,2),(34,2),(38,2),(42,2),(46,2)]
  | 1, 48 => []
  | 1, 50 => [(2,2),(18,2),(34,2),(50,2)]
  | 1, 52 => []
  | 1, 54 => [(2,2),(6,2),(18,2),(22,2),(34,2),(38,2),(50,2),(54,2)]
  | 1, 56 => []
  | 1, 58 => [(2,2),(10,2),(18,2),(26,2),(34,2),(42,2),(50,2),(58,2)]
  | 1, 60 => []
  | 1, 62 => [(2,2),(6,2),(10,2),(14,2),(18,2),(22,2),(26,2),(30,2),(34,2),(38,2),(42,2),(46,2),(50,2),(54,2),(58,2),(62,2)]
  | 2, 0 => [(0,2)]
  | 2, 4 => [(0,2),(4,2)]
  | 2, 8 => [(0,2),(8,2)]
  | 2, 12 => [(0,2),(4,2),(8,2),(12,2)]
  | 2, 16 => [(0,2),(16,2)]
  | 2, 20 => [(0,2),(4,2),(16,2),(20,2)]
  | 2, 24 => [(0,2),(8,2),(16,2),(24,2)]
  | 2, 28 => [(0,2),(4,2),(8,2),(12,2),(16,2),(20,2),(24,2),(28,2)]
  | 2, 32 => [(0,2),(32,2)]
  | 2, 36 => [(0,2),(4,2),(32,2),(36,2)]
  | 2, 40 => [(0,2),(8,2),(32,2),(40,2)]
  | 2, 44 => [(0,2),(4,2),(8,2),(12,2),(32,2),(36,2),(40,2),(44,2)]
  | 2, 48 => [(0,2),(16,2),(32,2),(48,2)]
  | 2, 52 => [(0,2),(4,2),(16,2),(20,2),(32,2),(36,2),(48,2),(52,2)]
  | 2, 56 => [(0,2),(8,2),(16,2),(24,2),(32,2),(40,2),(48,2),(56,2)]
  | 2, 60 => [(0,2),(4,2),(8,2),(12,2),(16,2),(20,2),(24,2),(28,2),(32,2),(36,2),(40,2),(44,2),(48,2),(52,2),(56,2),(60,2)]
  | _, _ => []


private def adv155 (dm : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (((dm.2.1 * s.1 + 4) * 3) % 5,
   ((dm.2.2.1 * s.2.1 + 6) * 4) % 7,
   ((dm.2.2.2.1 * s.2.2.1 + 10) * 6) % 11,
   ((dm.2.2.2.2.1 * s.2.2.2.1 + 12) * 7) % 13,
   ((dm.2.2.2.2.2 * s.2.2.2.2 + 18) * 10) % 19)

private def live155 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  s.1 != 0 && s.2.1 != 0 && s.2.2.1 != 0 && s.2.2.2.1 != 0 && s.2.2.2.2 != 0

private def enc155 (s : ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  s.1 + 5 * (s.2.1 + 7 * (s.2.2.1 + 11 * (s.2.2.2.1 + 13 * s.2.2.2.2)))

private def dec155 (c : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let s0 := c % 5; let c1 := c / 5
  let s1 := c1 % 7; let c2 := c1 / 7
  let s2 := c2 % 11; let c3 := c2 / 11
  let s3 := c3 % 13; let s4 := c3 / 13
  (s0, s1, s2, s3, s4)

private theorem dec155_enc155 (s : ℕ × ℕ × ℕ × ℕ × ℕ)
    (h0 : s.1 < 5) (h1 : s.2.1 < 7) (h2 : s.2.2.1 < 11) (h3 : s.2.2.2.1 < 13) :
    dec155 (enc155 s) = s := by
  rcases s with ⟨s0, s1, s2, s3, s4⟩
  simp only [dec155, enc155, Prod.mk.injEq] at *
  omega

private def inTable155 (ph rem : ℕ) (s : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  (getBucket155 ph rem).mem (enc155 s)

private def nextPhase (ph sub : ℕ) : Option ℕ :=
  let v3 := (maskMod155Fast sub).1
  if ph == 0 then
    if v3 == 1 then some 0
    else if sub.testBit 0 then some 1
    else none
  else if ph == 1 then
    if v3 == 2 then some 2 else none
  else
    if v3 == 1 then some 2 else none

private theorem validSubs155_complete :
    (List.range 3).all (fun ph => (List.range 64).all (fun rem =>
      match getBucket155 ph rem with
      | .leaf => true
      | _ =>
        (List.range 64).all (fun sub =>
          if (sub &&& rem) == sub then
            match nextPhase ph sub with
            | none => true
            | some nph => (validSubs155 ph rem).contains (sub, nph)
          else true))) = true := by decide

private def checkBucket155 (ph rem : ℕ) : Bool :=
  let t := getBucket155 ph rem
  (validSubs155 ph rem).all (fun p =>
    let sub := p.1; let nph := p.2
    let dm := maskMod155Fast sub
    let dst := getBucket155 nph (rem ^^^ sub)
    t.all (fun code =>
      let ns := adv155 dm (dec155 code)
      !live155 ns || dst.mem (enc155 ns)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem closed155_0 : (List.range 64).all (fun rem => checkBucket155 0 rem) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem closed155_1 : (List.range 64).all (fun rem => checkBucket155 1 rem) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem closed155_2 : (List.range 64).all (fun rem => checkBucket155 2 rem) = true := by decide

private theorem closed155_step {ph rem sub nph : ℕ} {s : ℕ × ℕ × ℕ × ℕ × ℕ}
    (hph : ph < 3) (hrem : rem < 64) (hsub : sub < 64)
    (hs0 : s.1 < 5) (hs1 : s.2.1 < 7) (hs2 : s.2.2.1 < 11) (hs3 : s.2.2.2.1 < 13)
    (hin : inTable155 ph rem s = true) (hand : (sub &&& rem) = sub)
    (hnp : nextPhase ph sub = some nph)
    (hl : live155 (adv155 (maskMod155Fast sub) s) = true) :
    inTable155 nph (rem ^^^ sub) (adv155 (maskMod155Fast sub) s) = true := by
  have hmem_vs : (sub, nph) ∈ validSubs155 ph rem := by
    have h1 := List.all_eq_true.mp validSubs155_complete ph (List.mem_range.mpr hph)
    have h2 := List.all_eq_true.mp h1 rem (List.mem_range.mpr hrem)
    cases htb : getBucket155 ph rem with
    | leaf => simp [inTable155, htb, BTree.mem] at hin
    | single v =>
      rw [htb] at h2
      have h3 := List.all_eq_true.mp h2 sub (List.mem_range.mpr hsub)
      simp only [hand, beq_self_eq_true, ↓reduceIte, hnp, List.contains_eq_mem, decide_eq_true_eq] at h3
      exact h3
    | node v l r =>
      rw [htb] at h2
      have h3 := List.all_eq_true.mp h2 sub (List.mem_range.mpr hsub)
      simp only [hand, beq_self_eq_true, ↓reduceIte, hnp, List.contains_eq_mem, decide_eq_true_eq] at h3
      exact h3
  have hchk : checkBucket155 ph rem = true := by
    have : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact List.all_eq_true.mp closed155_0 rem (List.mem_range.mpr hrem)
    · exact List.all_eq_true.mp closed155_1 rem (List.mem_range.mpr hrem)
    · exact List.all_eq_true.mp closed155_2 rem (List.mem_range.mpr hrem)
  simp only [checkBucket155] at hchk
  have hsub_ok := List.all_eq_true.mp hchk (sub, nph) hmem_vs
  have hcode_ok := BTree.all_of_mem hsub_ok hin
  rw [dec155_enc155 s hs0 hs1 hs2 hs3] at hcode_ok
  simp only [hl, Bool.not_true, Bool.false_or] at hcode_ok
  exact hcode_ok
private theorem maskMod155Fast_eq (m : ℕ) (hm : m < 64) :
    let prod := ∏ j : Fin 6, if m.testBit j.val then primes155[j.val]'(j.isLt) else 1
    maskMod155Fast m = (prod % 3, prod % 5, prod % 7, prod % 11, prod % 13, prod % 19) := by
  have h : (List.range 64).all (fun x =>
      let prod := (List.range 6).foldl (fun acc j => if x.testBit j then acc * primes155.getD j 1 else acc) 1
      decide (maskMod155Fast x = (prod % 3, prod % 5, prod % 7, prod % 11, prod % 13, prod % 19))) = true := by
    decide
  have hx := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [decide_eq_true_eq] at hx
  rw [foldl_prod_eq_fin_prod primes155 6 rfl m] at hx
  exact hx

private def unitRun1 (q inv2 : ℕ) : ℕ → ℕ → Bool
  | 0, x => x != 0
  | k + 1, x => x != 0 && unitRun1 q inv2 k (((x + (q - 1)) * inv2) % q)

private theorem unitRun1_q5 (x : ℕ) (hx : x < 5) (hu : unitRun1 5 3 22 x = true) : x = 4 := by
  have h : (List.range 5).all (fun a => !unitRun1 5 3 22 a || decide (a = 4)) = true := by decide
  have ha := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa [hu] using ha

private theorem unitRun1_q7 (x : ℕ) (hx : x < 7) (hu : unitRun1 7 4 22 x = true) :
    x = 2 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
  have h : (List.range 7).all (fun a =>
      !unitRun1 7 4 22 a || decide (a = 2 ∨ a = 4 ∨ a = 5 ∨ a = 6)) = true := by decide
  have ha := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa [hu] using ha

private theorem unitRun1_q11 (x : ℕ) (hx : x < 11) (hu : unitRun1 11 6 22 x = true) : x = 10 := by
  have h : (List.range 11).all (fun a => !unitRun1 11 6 22 a || decide (a = 10)) = true := by decide
  have ha := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa [hu] using ha

private theorem unitRun1_q13 (x : ℕ) (hx : x < 13) (hu : unitRun1 13 7 22 x = true) : x = 12 := by
  have h : (List.range 13).all (fun a => !unitRun1 13 7 22 a || decide (a = 12)) = true := by decide
  have ha := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa [hu] using ha

private theorem unitRun1_q19 (x : ℕ) (hx : x < 19) (hu : unitRun1 19 10 22 x = true) : x = 18 := by
  have h : (List.range 19).all (fun a => !unitRun1 19 10 22 a || decide (a = 18)) = true := by decide
  have ha := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  simpa [hu] using ha

private theorem starts_in_table155 :
    inTable155 0 63 (4, 2, 10, 12, 18) = true ∧
    inTable155 0 63 (4, 4, 10, 12, 18) = true ∧
    inTable155 0 63 (4, 5, 10, 12, 18) = true ∧
    inTable155 0 63 (4, 6, 10, 12, 18) = true := by decide

private theorem starts_not_in_final155 :
    inTable155 2 0 (4, 2, 10, 12, 18) = false ∧
    inTable155 2 0 (4, 4, 10, 12, 18) = false ∧
    inTable155 2 0 (4, 5, 10, 12, 18) = false ∧
    inTable155 2 0 (4, 6, 10, 12, 18) = false := by decide

private theorem solve155 (d : Fin 155 → ℕ) (hprod : (∏ i, d i) = 2 ^ 155 + 1)
    (hd0 : d 0 % 3 = 0) (hd1 : d 1 % 3 = 2) (hdrest : ∀ i : Fin 155, i ≠ 0 → i ≠ 1 → d i % 3 = 1) :
    ∃ (i : Fin 155) (q : ℕ), 1 < q ∧ q < 2 ^ 154 ∧ q ∣ foldVal d i := by
  by_contra hno
  push Not at hno
  have hndvd : ∀ (q : ℕ), 1 < q → q < 2 ^ 154 → ∀ i : Fin 155, foldVal d i % q ≠ 0 := by
    intro q hq1 hq2 i h0
    exact hno i q hq1 hq2 (Nat.dvd_of_mod_eq_zero h0)
  have hne5  : ∀ i : Fin 155, foldVal d i % 5  ≠ 0 := hndvd 5  (by norm_num) (by norm_num)
  have hne7  : ∀ i : Fin 155, foldVal d i % 7  ≠ 0 := hndvd 7  (by norm_num) (by norm_num)
  have hne11 : ∀ i : Fin 155, foldVal d i % 11 ≠ 0 := hndvd 11 (by norm_num) (by norm_num)
  have hne13 : ∀ i : Fin 155, foldVal d i % 13 ≠ 0 := hndvd 13 (by norm_num) (by norm_num)
  have hne19 : ∀ i : Fin 155, foldVal d i % 19 ≠ 0 := hndvd 19 (by norm_num) (by norm_num)
  have hprodL : (∏ i, d i) = primes155.prod := by rw [hprod]; norm_num [primes155]
  obtain ⟨pos, hpos⟩ := allocate_prime_tokens primes155 primes155_prime d hprodL
  obtain ⟨t, ht7, htquiet⟩ := quietBlock_gen 6 155 22 7 (by omega) pos
  let idx : ℕ → Fin 155 := fun k => (Nat.cast (22 * t + k) : Fin 155)
  let off : Fin 6 → ℕ := fun j => ((pos j).val + 155 - 22 * t) % 155
  have hoff_lt (j : Fin 6) : off j < 155 := Nat.mod_lt _ (by omega)
  have hoff_idx (j : Fin 6) : idx (off j) = pos j := by
    apply Fin.ext
    change (22 * t + ((pos j).val + 155 - 22 * t) % 155) % 155 = (pos j).val
    have hp := (pos j).isLt
    have h22 : 22 * t < 155 := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : 22 * t + ((pos j).val + 155 - 22 * t) = (pos j).val + 155 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
  have hquiet_d (k : ℕ) (hk : k < 22) : d (idx k) = 1 := by
    rw [hpos (idx k), tokenMultiplier]
    apply Finset.prod_eq_one
    intro j _
    have hne : pos j ≠ idx k := by
      intro heq
      have hval : (pos j).val = (idx k).val := congrArg Fin.val heq
      have hidxv : (idx k).val = 22 * t + k := by
        change (22 * t + k) % 155 = 22 * t + k
        exact Nat.mod_eq_of_lt (by omega)
      rw [hidxv] at hval
      have hdiv : (pos j).val / 22 = t := by omega
      exact htquiet j hdiv
    simp [hne]
  have hstep_mod (q inv2 : ℕ) (hq : 1 < q) (hinv : 2 * inv2 % q = 1) (k : ℕ) :
      foldVal d (idx (k + 1)) % q = ((d (idx k) % q * (foldVal d (idx k) % q) + (q - 1)) * inv2) % q := by
    have hidx1 : idx (k + 1) = idx k + 1 := by
      simp [idx]; push_cast; ring
    rw [hidx1]
    exact mod_step_eq q inv2 hq hinv (foldVal_step (by omega) d hprod (idx k))
  have hunit (q inv2 : ℕ) (hq : 1 < q) (hinv : 2 * inv2 % q = 1)
      (hne : ∀ i : Fin 155, foldVal d i % q ≠ 0) :
      ∀ m ≤ 22, ∀ k, k + m ≤ 22 → unitRun1 q inv2 m (foldVal d (idx k) % q) = true := by
    intro m hm
    induction m with
    | zero =>
      intro k _
      simp [unitRun1, hne (idx k)]
    | succ m ih =>
      intro k hkm
      simp only [unitRun1, Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨hne (idx k), ?_⟩
      have hdk : d (idx k) = 1 := hquiet_d k (by omega)
      have hnext := hstep_mod q inv2 hq hinv k
      rw [hdk, Nat.mod_eq_of_lt hq, one_mul] at hnext
      rw [← hnext]
      exact ih (by omega) (k + 1) (by omega)
  let X : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ := fun k =>
    (foldVal d (idx k) % 5, foldVal d (idx k) % 7, foldVal d (idx k) % 11,
     foldVal d (idx k) % 13, foldVal d (idx k) % 19)
  have hX0_5  : (X 0).1 = 4 :=
    unitRun1_q5 _ (Nat.mod_lt _ (by decide)) (hunit 5 3 (by decide) (by decide) hne5 22 le_rfl 0 (by omega))
  have hX0_7  : (X 0).2.1 = 2 ∨ (X 0).2.1 = 4 ∨ (X 0).2.1 = 5 ∨ (X 0).2.1 = 6 :=
    unitRun1_q7 _ (Nat.mod_lt _ (by decide)) (hunit 7 4 (by decide) (by decide) hne7 22 le_rfl 0 (by omega))
  have hX0_11 : (X 0).2.2.1 = 10 :=
    unitRun1_q11 _ (Nat.mod_lt _ (by decide)) (hunit 11 6 (by decide) (by decide) hne11 22 le_rfl 0 (by omega))
  have hX0_13 : (X 0).2.2.2.1 = 12 :=
    unitRun1_q13 _ (Nat.mod_lt _ (by decide)) (hunit 13 7 (by decide) (by decide) hne13 22 le_rfl 0 (by omega))
  have hX0_19 : (X 0).2.2.2.2 = 18 :=
    unitRun1_q19 _ (Nat.mod_lt _ (by decide)) (hunit 19 10 (by decide) (by decide) hne19 22 le_rfl 0 (by omega))
  let z0 : ℕ := (155 - 22 * t) % 155
  have hz0_lt : z0 < 155 := Nat.mod_lt _ (by omega)
  have hz0_idx : idx z0 = 0 := by
    apply Fin.ext
    change (22 * t + (155 - 22 * t) % 155) % 155 = 0
    have h22 : 22 * t < 155 := by omega
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have : 22 * t + (155 - 22 * t) = 155 := by omega
    rw [this, Nat.mod_self]
  have hidx0_ne0 : idx 0 ≠ 0 := by
    intro h; have := hquiet_d 0 (by omega); rw [h] at this; omega
  have hidx0_ne1 : idx 0 ≠ 1 := by
    intro h; have := hquiet_d 0 (by omega); rw [h] at this; omega
  have hz0_pos : 0 < z0 := by
    by_contra h; have : z0 = 0 := by omega
    rw [this] at hz0_idx; exact hidx0_ne0 hz0_idx
  have hz0_idx1 : idx (z0 + 1) = 1 := by
    have : idx (z0 + 1) = idx z0 + 1 := by simp [idx]; push_cast; ring
    rw [this, hz0_idx, zero_add]
  have hz0_lt154 : z0 + 1 < 155 := by
    by_contra h
    have : z0 = 154 := by omega
    have hwrap : idx (z0 + 1) = idx 0 := by
      apply Fin.ext; change (22 * t + (z0 + 1)) % 155 = (22 * t + 0) % 155; omega
    rw [hwrap] at hz0_idx1
    exact hidx0_ne1 hz0_idx1
  have hidx_inj : ∀ k1 k2 : ℕ, k1 < 155 → k2 < 155 → idx k1 = idx k2 → k1 = k2 := by
    intro k1 k2 hk1 hk2 heq
    have hv : (22 * t + k1) % 155 = (22 * t + k2) % 155 := congrArg Fin.val heq
    omega
  let phase : ℕ → ℕ := fun k => if k ≤ z0 then 0 else if k = z0 + 1 then 1 else 2
  let remMask : ℕ → ℕ := fun k => bitMask 6 (fun j => decide (k ≤ off j))
  let subMask : ℕ → ℕ := fun k => bitMask 6 (fun j => decide (off j = k))
  have hrem0 : remMask 0 = 63 := by
    have : remMask 0 = bitMask 6 (fun _ => true) := by simp [remMask]
    rw [this, bitMask_all_true]; norm_num
  have hrem155 : remMask 155 = 0 := by
    simp only [remMask, bitMask]
    apply Finset.sum_eq_zero
    intro j _
    have hlt := hoff_lt j
    simp [show ¬ 155 ≤ off j by omega]
  have hd_eq (k : ℕ) (hk : k < 155) :
      (d (idx k) % 3, d (idx k) % 5, d (idx k) % 7, d (idx k) % 11, d (idx k) % 13, d (idx k) % 19) =
        maskMod155Fast (subMask k) := by
    have hm := maskMod155Fast_eq (subMask k) (bitMask_lt 6 _)
    rw [hm]
    have hprod_eq : d (idx k) =
        ∏ j : Fin 6, if (subMask k).testBit j.val then primes155[j.val]'(j.isLt) else 1 := by
      rw [hpos (idx k), tokenMultiplier]
      refine Finset.prod_congr rfl fun j _ => ?_
      have htb : (subMask k).testBit j.val = decide (off j = k) := by
        simp [subMask, testBit_bitMask]
      rw [htb]
      have hiff : pos j = idx k ↔ off j = k := by
        constructor
        · intro heq; exact hidx_inj (off j) k (hoff_lt j) hk (by rw [hoff_idx j, heq])
        · intro heq; rw [← hoff_idx j, heq]
      simp only [decide_eq_true_eq, hiff]
      rfl
    rw [hprod_eq]
  have hX_adv (k : ℕ) :
      X (k + 1) = adv155 (d (idx k) % 3, d (idx k) % 5, d (idx k) % 7, d (idx k) % 11,
                          d (idx k) % 13, d (idx k) % 19) (X k) := by
    simp only [X, adv155, Prod.mk.injEq]
    exact ⟨hstep_mod 5 3 (by decide) (by decide) k,
           hstep_mod 7 4 (by decide) (by decide) k,
           hstep_mod 11 6 (by decide) (by decide) k,
           hstep_mod 13 7 (by decide) (by decide) k,
           hstep_mod 19 10 (by decide) (by decide) k⟩
  have hlive (k : ℕ) : live155 (X k) = true := by
    simp [live155, X, hne5, hne7, hne11, hne13, hne19]
  have hseed : inTable155 0 63 (X 0) = true := by
    have hX0_eq : X 0 = (4, (X 0).2.1, 10, 12, 18) := by
      rcases h : X 0 with ⟨a, b, c, d', e⟩
      simp only [h] at hX0_5 hX0_11 hX0_13 hX0_19
      rw [hX0_5, hX0_11, hX0_13, hX0_19]
    rw [hX0_eq]
    rcases hX0_7 with h7 | h7 | h7 | h7 <;> rw [h7]
    · exact starts_in_table155.1
    · exact starts_in_table155.2.1
    · exact starts_in_table155.2.2.1
    · exact starts_in_table155.2.2.2
  have trace : ∀ k ≤ 155, inTable155 (phase k) (remMask k) (X k) = true := by
    intro k hk
    induction k with
    | zero =>
      have hp0 : phase 0 = 0 := by simp [phase, hz0_pos.le]
      rw [hp0, hrem0]
      exact hseed
    | succ k ih =>
      have hk' : k < 155 := by omega
      have hprev := ih (by omega)
      have hand : (subMask k &&& remMask k) = subMask k :=
        bitMask_and_self 6 _ _ fun j hj => by simp at hj ⊢; omega
      have hxor : (remMask k ^^^ subMask k) = remMask (k + 1) :=
        bitMask_xor_eq 6 _ _ _ fun j => by
          by_cases h1 : k ≤ off j <;> by_cases h2 : off j = k <;> simp [h1, h2] <;> omega
      have hadv : X (k + 1) = adv155 (maskMod155Fast (subMask k)) (X k) := by
        rw [hX_adv k, hd_eq k hk']
      have hdm3 : (maskMod155Fast (subMask k)).1 = d (idx k) % 3 := by
        rw [← hd_eq k hk']
      have hph_lt : phase k < 3 := by simp only [phase]; split_ifs <;> omega
      have hnp : nextPhase (phase k) (subMask k) = some (phase (k + 1)) := by
        simp only [nextPhase, hdm3]
        by_cases hlt : k < z0
        · have hp1 : phase k = 0 := by simp [phase, show k ≤ z0 by omega]
          have hp2 : phase (k + 1) = 0 := by simp [phase, show k + 1 ≤ z0 by omega]
          have hne0 : idx k ≠ 0 := fun h => by
            have := hidx_inj k z0 hk' hz0_lt (h.trans hz0_idx.symm); omega
          have hne1 : idx k ≠ 1 := fun h => by
            have := hidx_inj k (z0 + 1) hk' hz0_lt154 (h.trans hz0_idx1.symm); omega
          rw [hp1, hp2, hdrest (idx k) hne0 hne1]; simp
        · by_cases heq0 : k = z0
          · subst k
            have hp1 : phase z0 = 0 := by simp [phase]
            have hp2 : phase (z0 + 1) = 1 := by simp [phase]
            have hd_z0 : d (idx z0) % 3 = 0 := by rw [hz0_idx]; exact hd0
            have hbit0 : (subMask z0).testBit 0 = true := by
              by_contra hb
              have hnot : (subMask z0).testBit 0 = false := by
                cases h : (subMask z0).testBit 0
                · rfl
                · exact absurd h hb
              have hmod : (maskMod155Fast (subMask z0)).1 ≠ 0 := by
                have hc : (List.range 64).all (fun m => m.testBit 0 || decide ((maskMod155Fast m).1 ≠ 0)) = true := by
                  decide
                have hm := List.all_eq_true.mp hc (subMask z0) (List.mem_range.mpr (bitMask_lt 6 _))
                simpa [hnot] using hm
              rw [hdm3, hd_z0] at hmod
              exact hmod rfl
            rw [hp1, hp2, hd_z0, hbit0]; simp
          · by_cases heq1 : k = z0 + 1
            · subst k
              have hp1 : phase (z0 + 1) = 1 := by simp [phase]
              have hp2 : phase (z0 + 1 + 1) = 2 := by simp [phase]
              have hd_z1 : d (idx (z0 + 1)) % 3 = 2 := by rw [hz0_idx1]; exact hd1
              rw [hp1, hp2, hd_z1]; simp
            · have hp1 : phase k = 2 := by simp [phase]; split_ifs <;> omega
              have hp2 : phase (k + 1) = 2 := by simp [phase]; split_ifs <;> omega
              have hne0 : idx k ≠ 0 := fun h => by
                have := hidx_inj k z0 hk' hz0_lt (h.trans hz0_idx.symm); omega
              have hne1 : idx k ≠ 1 := fun h => by
                have := hidx_inj k (z0 + 1) hk' hz0_lt154 (h.trans hz0_idx1.symm); omega
              rw [hp1, hp2, hdrest (idx k) hne0 hne1]; simp
      rw [hadv, ← hxor]
      exact closed155_step hph_lt (bitMask_lt 6 _) (bitMask_lt 6 _)
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
        hprev hand hnp (by rw [← hadv]; exact hlive (k + 1))
  have hlast := trace 155 le_rfl
  have hp155 : phase 155 = 2 := by simp [phase]; split_ifs <;> omega
  have hendX : X 155 = X 0 := by
    have : idx 155 = idx 0 := by
      apply Fin.ext; change (22 * t + 155) % 155 = (22 * t + 0) % 155; omega
    simp [X, this]
  rw [hp155, hrem155, hendX] at hlast
  have hX0_eq : X 0 = (4, (X 0).2.1, 10, 12, 18) := by
    rcases h : X 0 with ⟨a, b, c, d', e⟩
    simp only [h] at hX0_5 hX0_11 hX0_13 hX0_19
    rw [hX0_5, hX0_11, hX0_13, hX0_19]
  rw [hX0_eq] at hlast
  rcases hX0_7 with h7 | h7 | h7 | h7 <;> rw [h7] at hlast
  · exact absurd hlast (by rw [starts_not_in_final155.1]; decide)
  · exact absurd hlast (by rw [starts_not_in_final155.2.1]; decide)
  · exact absurd hlast (by rw [starts_not_in_final155.2.2.1]; decide)
  · exact absurd hlast (by rw [starts_not_in_final155.2.2.2]; decide)

end Case155



section Case143

private abbrev primes143 : List ℕ :=
  [3, 683, 2003, 2731, 6156182033, 10425285443, 15500487753323]

private theorem primes143_prime : ∀ p ∈ primes143, Nat.Prime p := certified (by decide)

private def foldValModLoop (q : ℕ) (dmod : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, s, _ => s
  | n + 1, j, s, p2 => foldValModLoop q dmod n (j + 1) ((dmod j * s + p2) % q) ((2 * p2) % q)

private def foldValMod (r q : ℕ) (dmod : ℕ → ℕ) : ℕ :=
  foldValModLoop q dmod r 0 0 (1 % q)

private theorem foldValMod_eq {r : ℕ} [NeZero r] (q : ℕ) (d : Fin r → ℕ) (dmod : ℕ → ℕ)
    (hd : ∀ j < r, d (Nat.cast j : Fin r) % q = dmod j % q) :
    foldVal d 0 % q = foldValMod r q dmod := by
  have aux : ∀ n j, j + n ≤ r →
      foldValModLoop q dmod n j (foldPrefix d j 0 % q) (2 ^ j % q) = foldPrefix d (j + n) 0 % q := by
    intro n
    induction n with
    | zero => intro j _; simp [foldValModLoop]
    | succ n ih =>
      intro j hjn
      simp only [foldValModLoop]
      have hs : (dmod j * (foldPrefix d j 0 % q) + 2 ^ j % q) % q = foldPrefix d (j + 1) 0 % q := by
        rw [foldPrefix_succ, zero_add]
        rw [Nat.add_mod, Nat.mul_mod, ← hd j (by omega), Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
      have hp2 : (2 * (2 ^ j % q)) % q = 2 ^ (j + 1) % q := by
        rw [pow_succ', Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [hs, hp2, show j + (n + 1) = (j + 1) + n by omega]
      exact ih (j + 1) (by omega)
  have h0 := aux r 0 (by omega)
  simpa [foldVal, foldPrefix, foldValMod] using h0.symm

private def hitsQAux (q inv2 : ℕ) (dmod : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, s => s == 0
  | n + 1, i, s =>
    s == 0 || hitsQAux q inv2 dmod n (i + 1) (((dmod i * s + (q - 1)) * inv2) % q)

private def hitsQ (r q inv2 : ℕ) (dmod : ℕ → ℕ) : Bool :=
  hitsQAux q inv2 dmod r 0 (foldValMod r q dmod)

private theorem hitsQAux_sound {r : ℕ} [NeZero r] (hr : 1 ≤ r) (q inv2 : ℕ)
    (hq : 1 < q) (hinv : 2 * inv2 % q = 1)
    (d : Fin r → ℕ) (hprod : (∏ i, d i) = 2 ^ r + 1) (dmod : ℕ → ℕ)
    (hd : ∀ j < r, d (Nat.cast j : Fin r) % q = dmod j % q) :
    ∀ n i, i + n ≤ r →
      hitsQAux q inv2 dmod n i (foldVal d (Nat.cast i : Fin r) % q) = true →
      ∃ idx : Fin r, q ∣ foldVal d idx := by
  intro n
  induction n with
  | zero =>
    intro i _ h
    simp only [hitsQAux, beq_iff_eq] at h
    exact ⟨(Nat.cast i : Fin r), Nat.dvd_of_mod_eq_zero h⟩
  | succ n ih =>
    intro i hin h
    simp only [hitsQAux, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h0 | hrest
    · exact ⟨(Nat.cast i : Fin r), Nat.dvd_of_mod_eq_zero h0⟩
    · have hstep := mod_step_eq q inv2 hq hinv (foldVal_step hr d hprod (Nat.cast i : Fin r))
      have hcast : (Nat.cast (i + 1) : Fin r) = (Nat.cast i : Fin r) + 1 := by push_cast; rfl
      rw [← hcast] at hstep
      have hdi : d (Nat.cast i : Fin r) % q = dmod i % q := hd i (by omega)
      have hmod_eq : ((dmod i * (foldVal d (Nat.cast i : Fin r) % q) + (q - 1)) * inv2) % q =
          foldVal d (Nat.cast (i + 1) : Fin r) % q := by
        rw [hstep, hdi]
        rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (dmod i), Nat.mod_mod]
        symm
        rw [Nat.mul_mod, Nat.add_mod, Nat.mul_mod (dmod i % q), Nat.mod_mod]
      rw [hmod_eq] at hrest
      exact ih (i + 1) (by omega) hrest

private theorem hitsQ_sound {r : ℕ} [NeZero r] (hr : 1 ≤ r) (q inv2 : ℕ)
    (hq : 1 < q) (hinv : 2 * inv2 % q = 1)
    (d : Fin r → ℕ) (hprod : (∏ i, d i) = 2 ^ r + 1) (dmod : ℕ → ℕ)
    (hd : ∀ j < r, d (Nat.cast j : Fin r) % q = dmod j % q)
    (hhits : hitsQ r q inv2 dmod = true) :
    ∃ idx : Fin r, q ∣ foldVal d idx := by
  unfold hitsQ at hhits
  rw [← foldValMod_eq q d dmod hd] at hhits
  exact hitsQAux_sound hr q inv2 hq hinv d hprod dmod hd r 0 (by omega) (by simpa using hhits)

private theorem no_left_isolated_4_mod5 (d : Fin 143 → ℕ) (hprod : (∏ i, d i) = 2 ^ 143 + 1)
    (hne5 : ∀ i : Fin 143, foldVal d i % 5 ≠ 0) (u : Fin 143)
    (hm3 : d (u - 3) % 5 = 1) (hm2 : d (u - 2) % 5 = 1) (hm1 : d (u - 1) % 5 = 1)
    (hu : d u % 5 = 4) :
    False := by
  have hs1 : foldVal d (u - 2) % 5 = ((foldVal d (u - 3) % 5 + 4) * 3) % 5 := by
    have := mod_step_eq 5 3 (by decide) (by decide) (foldVal_step (by omega) d hprod (u - 3))
    have heq : u - 3 + 1 = u - 2 := by ring
    rw [heq] at this; simpa [hm3] using this
  have hs2 : foldVal d (u - 1) % 5 = ((foldVal d (u - 2) % 5 + 4) * 3) % 5 := by
    have := mod_step_eq 5 3 (by decide) (by decide) (foldVal_step (by omega) d hprod (u - 2))
    have heq : u - 2 + 1 = u - 1 := by ring
    rw [heq] at this; simpa [hm2] using this
  have hs3 : foldVal d u % 5 = ((foldVal d (u - 1) % 5 + 4) * 3) % 5 := by
    have := mod_step_eq 5 3 (by decide) (by decide) (foldVal_step (by omega) d hprod (u - 1))
    have heq : u - 1 + 1 = u := by ring
    rw [heq] at this; simpa [hm1] using this
  have hs4 : foldVal d (u + 1) % 5 = ((4 * (foldVal d u % 5) + 4) * 3) % 5 := by
    have := mod_step_eq 5 3 (by decide) (by decide) (foldVal_step (by omega) d hprod u)
    simpa [hu] using this
  have hlt : foldVal d (u - 3) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hn0 := hne5 (u - 3); have hn1 := hne5 (u - 2); have hn2 := hne5 (u - 1)
  have hn3 := hne5 u; have hn4 := hne5 (u + 1)
  have hcases : foldVal d (u - 3) % 5 = 0 ∨ foldVal d (u - 3) % 5 = 1 ∨
      foldVal d (u - 3) % 5 = 2 ∨ foldVal d (u - 3) % 5 = 3 ∨ foldVal d (u - 3) % 5 = 4 := by omega
  rcases hcases with h | h | h | h | h
  · exact hn0 h
  · rw [h] at hs1; exact hn1 (by simpa using hs1)
  · rw [h] at hs1; rw [show foldVal d (u - 2) % 5 = 3 from by simpa using hs1] at hs2
    rw [show foldVal d (u - 1) % 5 = 1 from by simpa using hs2] at hs3
    exact hn3 (by simpa using hs3)
  · rw [h] at hs1; rw [show foldVal d (u - 2) % 5 = 1 from by simpa using hs1] at hs2
    exact hn2 (by simpa using hs2)
  · rw [h] at hs1; rw [show foldVal d (u - 2) % 5 = 4 from by simpa using hs1] at hs2
    rw [show foldVal d (u - 1) % 5 = 4 from by simpa using hs2] at hs3
    rw [show foldVal d u % 5 = 4 from by simpa using hs3] at hs4
    exact hn4 (by simpa using hs4)

private def dmod143 (q r0 r1 r2 r3 r4 r5 r6 : ℕ) (p13 a p11 b c e i : ℕ) : ℕ :=
  let m0 := if i == 0 then r0 else 1
  let m1 := if i == p13 then (m0 * r1) % q else m0
  let m2 := if i == a then (m1 * r2) % q else m1
  let m3 := if i == p11 then (m2 * r3) % q else m2
  let m4 := if i == b then (m3 * r4) % q else m3
  let m5 := if i == c then (m4 * r5) % q else m4
  if i == e then (m5 * r6) % q else m5

private def check143Tuple (p11 p13 a b c e : ℕ) : Bool :=
  hitsQ 143 5 3 (dmod143 5 3 3 3 1 3 3 3 p13 a p11 b c e) ||
  hitsQ 143 17 9 (dmod143 17 3 3 14 11 15 15 5 p13 a p11 b c e) ||
  hitsQ 143 19 10 (dmod143 19 3 18 8 14 13 16 14 p13 a p11 b c e)

private theorem pin11_143 :
    (List.range 143).all (fun k =>
      decide (k = 3 ∨ k = 140) ||
      hitsQ 143 11 6 (fun i => ((if i == 0 then 3 else 1) * (if i == k then 3 else 1)) % 11)) = true := by
  decide +kernel

private theorem pin13_143 :
    (List.range 143).all (fun k =>
      decide (k = 1 ∨ k = 141) ||
      hitsQ 143 13 7 (fun i => ((if i == 0 then 3 else 1) * (if i == k then 7 else 1)) % 13)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private def check143Eq (p11 x : ℕ) : Bool :=
  hitsQ 143 19 10 (dmod143 19 3 18 8 14 13 16 14 1 x p11 x x x) ||
  hitsQ 143 17 9 (dmod143 17 3 3 14 11 15 15 5 1 x p11 x x x)

private theorem check143_caseA_eq :
    ([3, 140] : List ℕ).all (fun p11 =>
      (List.range 143).all (fun x => check143Eq p11 x)) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check143_caseA_small :
    ([3, 140] : List ℕ).all (fun p11 =>
      (List.range 8).all (fun x =>
        (List.range 8).all (fun y =>
          check143Tuple p11 1 x x y y &&
          check143Tuple p11 1 x y x y &&
          check143Tuple p11 1 x y y x))) = true := by
  decide +kernel

private def bz143B : List ℕ := [0, 1, 2, 3, 4, 141, 142]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem check143_caseB :
    ([3, 140] : List ℕ).all (fun p11 =>
      bz143B.all (fun x =>
        check143Tuple p11 141 1 141 x x &&
        check143Tuple p11 141 1 x 141 x &&
        check143Tuple p11 141 1 x x 141 &&
        check143Tuple p11 141 141 1 x x &&
        check143Tuple p11 141 x 1 141 x &&
        check143Tuple p11 141 x 1 x 141 &&
        check143Tuple p11 141 141 x 1 x &&
        check143Tuple p11 141 x 141 1 x &&
        check143Tuple p11 141 x x 1 141 &&
        check143Tuple p11 141 141 x x 1 &&
        check143Tuple p11 141 x 141 x 1 &&
        check143Tuple p11 141 x x 141 1)) = true := by
  decide +kernel

private theorem tokenMultiplier_primes143 (pos : Fin 7 → Fin 143) (i : Fin 143) :
    tokenMultiplier primes143 pos i =
      (if pos 0 = i then 3 else 1) * ((if pos 1 = i then 683 else 1) *
      ((if pos 2 = i then 2003 else 1) * ((if pos 3 = i then 2731 else 1) *
      ((if pos 4 = i then 6156182033 else 1) * ((if pos 5 = i then 10425285443 else 1) *
      (if pos 6 = i then 15500487753323 else 1)))))) := by
  change (∏ j : Fin 7, if pos j = i then primes143[j.val] else 1) = _
  rw [Fin.prod_univ_seven]
  simp [primes143]

private theorem mod_mul_ite (a b c q : ℕ) (p : Prop) [Decidable p] (hb : b % q = c) :
    (a * (if p then b else 1)) % q = (if p then ((a % q) * c) % q else a % q) := by
  by_cases hp : p
  · simp [hp, Nat.mul_mod, hb]
  · simp [hp]

private theorem mod_mul_ite_step (a a' b r q : ℕ) (p : Prop) [Decidable p]
    (ha : a % q = a' % q) (hb : b % q = r) :
    (a * (if p then b else 1)) % q = (if p then (a' * r) % q else a') % q := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Nat.mod_mod]
    rw [Nat.mul_mod, ha, hb, Nat.mod_mul_mod]
  · simp only [hp, ↓reduceIte, mul_one, ha]

private theorem d_mod_eq_dmod143 (d : Fin 143 → ℕ) (pos : Fin 7 → Fin 143)
    (hpos : ∀ i, d i = tokenMultiplier primes143 pos i) (hp0 : pos 0 = 0)
    (q r0 r1 r2 r3 r4 r5 r6 : ℕ)
    (hr0 : 3 % q = r0) (hr1 : 683 % q = r1) (hr2 : 2003 % q = r2) (hr3 : 2731 % q = r3)
    (hr4 : 6156182033 % q = r4) (hr5 : 10425285443 % q = r5) (hr6 : 15500487753323 % q = r6)
    (j : ℕ) (hj : j < 143) :
    d (Nat.cast j : Fin 143) % q =
      dmod143 q r0 r1 r2 r3 r4 r5 r6 (pos 1).val (pos 2).val (pos 3).val (pos 4).val (pos 5).val (pos 6).val j % q := by
  have hjcast : (Nat.cast j : Fin 143).val = j := by
    change j % 143 = j; exact Nat.mod_eq_of_lt hj
  have hpeq : ∀ k : Fin 7, (pos k = (Nat.cast j : Fin 143)) ↔ (pos k).val = j := by
    intro k; constructor
    · intro h; rw [h, hjcast]
    · intro h; apply Fin.ext; rw [h, hjcast]
  have h0j : ((0 : Fin 143) = (Nat.cast j : Fin 143)) ↔ (0 : ℕ) = j := by
    simpa [hp0] using hpeq 0
  rw [hpos (Nat.cast j : Fin 143), tokenMultiplier_primes143]
  simp only [hp0, h0j, hpeq, ← mul_assoc]
  unfold dmod143
  simp only [beq_iff_eq, eq_comm (a := j)]
  have h0 : (if (0 : ℕ) = j then 3 else 1) % q = (if (0 : ℕ) = j then r0 else 1) % q := by
    by_cases h : (0 : ℕ) = j
    · simp only [h, ↓reduceIte]; rw [← hr0, Nat.mod_mod]
    · simp [h]
  exact mod_mul_ite_step _ _ _ r6 q _
    (mod_mul_ite_step _ _ _ r5 q _
      (mod_mul_ite_step _ _ _ r4 q _
        (mod_mul_ite_step _ _ _ r3 q _
          (mod_mul_ite_step _ _ _ r2 q _
            (mod_mul_ite_step _ _ _ r1 q _ h0 hr1) hr2) hr3) hr4) hr5) hr6

private theorem check143Tuple_sound (d : Fin 143 → ℕ) (hprod : (∏ i, d i) = 2 ^ 143 + 1)
    (pos : Fin 7 → Fin 143) (hpos : ∀ i, d i = tokenMultiplier primes143 pos i) (hp0 : pos 0 = 0)
    (hchk : check143Tuple (pos 3).val (pos 1).val (pos 2).val (pos 4).val (pos 5).val (pos 6).val = true) :
    ∃ (i : Fin 143) (q : ℕ), 1 < q ∧ q < 2 ^ 142 ∧ q ∣ foldVal d i := by
  simp only [check143Tuple, Bool.or_eq_true] at hchk
  rcases hchk with (h5 | h17) | h19
  · obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 5 3 (by decide) (by decide) d hprod _
      (d_mod_eq_dmod143 d pos hpos hp0 5 3 3 3 1 3 3 3 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) h5
    exact ⟨i, 5, by norm_num, by norm_num, hi⟩
  · obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 17 9 (by decide) (by decide) d hprod _
      (d_mod_eq_dmod143 d pos hpos hp0 17 3 3 14 11 15 15 5 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) h17
    exact ⟨i, 17, by norm_num, by norm_num, hi⟩
  · obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 19 10 (by decide) (by decide) d hprod _
      (d_mod_eq_dmod143 d pos hpos hp0 19 3 18 8 14 13 16 14 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)) h19
    exact ⟨i, 19, by norm_num, by norm_num, hi⟩

private theorem check143Eq_sound (d : Fin 143 → ℕ) (hprod : (∏ i, d i) = 2 ^ 143 + 1)
    (pos : Fin 7 → Fin 143) (hpos : ∀ i, d i = tokenMultiplier primes143 pos i) (hp0 : pos 0 = 0)
    (h1 : (pos 1).val = 1) (h2 : pos 4 = pos 2) (h3 : pos 5 = pos 2) (h4 : pos 6 = pos 2)
    (hchk : check143Eq (pos 3).val (pos 2).val = true) :
    ∃ (i : Fin 143) (q : ℕ), 1 < q ∧ q < 2 ^ 142 ∧ q ∣ foldVal d i := by
  simp only [check143Eq, Bool.or_eq_true] at hchk
  rcases hchk with h19 | h17
  · obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 19 10 (by decide) (by decide) d hprod _
      (fun j hj => by
        have h := d_mod_eq_dmod143 d pos hpos hp0 19 3 18 8 14 13 16 14
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) j hj
        rw [h1, h2, h3, h4] at h; exact h) h19
    exact ⟨i, 19, by norm_num, by norm_num, hi⟩
  · obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 17 9 (by decide) (by decide) d hprod _
      (fun j hj => by
        have h := d_mod_eq_dmod143 d pos hpos hp0 17 3 3 14 11 15 15 5
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) j hj
        rw [h1, h2, h3, h4] at h; exact h) h17
    exact ⟨i, 17, by norm_num, by norm_num, hi⟩

private theorem prod_mod_congr {a b c d q : ℕ} (h1 : a % q = b % q) (h2 : c % q = d % q) :
    (a * c) % q = (b * d) % q := by
  rw [Nat.mul_mod, h1, h2, ← Nat.mul_mod]

private theorem ite_mod_eq {a b q : ℕ} (p : Prop) [Decidable p] (h : a % q = b % q) :
    (if p then a else 1) % q = (if p then b else 1) % q := by
  by_cases hp : p <;> simp [hp, h]

private theorem d143_mod5_at (d : Fin 143 → ℕ) (pos : Fin 7 → Fin 143)
    (hpos : ∀ i, d i = tokenMultiplier primes143 pos i) (hp0 : pos 0 = 0) (i : Fin 143) :
    d i % 5 =
      ((if 0 = i then 3 else 1) * (if pos 1 = i then 3 else 1) *
       (if pos 2 = i then 3 else 1) * (if pos 4 = i then 3 else 1) *
       (if pos 5 = i then 3 else 1) * (if pos 6 = i then 3 else 1)) % 5 := by
  rw [hpos i, tokenMultiplier_primes143]
  simp only [hp0]
  have h1 : (if pos 3 = i then 2731 else 1) % 5 = 1 % 5 := by by_cases h : pos 3 = i <;> simp [h]
  calc _ = ((if (0 : Fin 143) = i then 3 else 1) * ((if pos 1 = i then 3 else 1) *
            ((if pos 2 = i then 3 else 1) * (1 * ((if pos 4 = i then 3 else 1) *
            ((if pos 5 = i then 3 else 1) * (if pos 6 = i then 3 else 1))))))) % 5 :=
        prod_mod_congr (ite_mod_eq _ rfl)
          (prod_mod_congr (ite_mod_eq _ (by decide))
            (prod_mod_congr (ite_mod_eq _ (by decide))
              (prod_mod_congr h1
                (prod_mod_congr (ite_mod_eq _ (by decide))
                  (prod_mod_congr (ite_mod_eq _ (by decide)) (ite_mod_eq _ (by decide)))))))
    _ = _ := by ring_nf

private theorem d143_mod3_at (d : Fin 143 → ℕ) (pos : Fin 7 → Fin 143)
    (hpos : ∀ i, d i = tokenMultiplier primes143 pos i) (hp0 : pos 0 = 0) (i : Fin 143) (hi0 : i ≠ 0) :
    d i % 3 =
      ((if pos 1 = i then 2 else 1) * (if pos 2 = i then 2 else 1) *
       (if pos 4 = i then 2 else 1) * (if pos 5 = i then 2 else 1) *
       (if pos 6 = i then 2 else 1)) % 3 := by
  rw [hpos i, tokenMultiplier_primes143]
  simp only [hp0, hi0.symm, ↓reduceIte, one_mul]
  have h1 : (if pos 3 = i then 2731 else 1) % 3 = 1 % 3 := by by_cases h : pos 3 = i <;> simp [h]
  calc _ = ((if pos 1 = i then 2 else 1) * ((if pos 2 = i then 2 else 1) *
            (1 * ((if pos 4 = i then 2 else 1) *
            ((if pos 5 = i then 2 else 1) * (if pos 6 = i then 2 else 1)))))) % 3 :=
        prod_mod_congr (ite_mod_eq _ (by decide))
          (prod_mod_congr (ite_mod_eq _ (by decide))
            (prod_mod_congr h1
              (prod_mod_congr (ite_mod_eq _ (by decide))
                (prod_mod_congr (ite_mod_eq _ (by decide)) (ite_mod_eq _ (by decide))))))
    _ = _ := by ring_nf



private theorem fin143_sub_val (u : Fin 143) (c : ℕ) (hc : c ≤ u.val) (hc143 : c < 143) :
    (u - (Nat.cast c : Fin 143)).val = u.val - c := by
  have hu := u.isLt
  rw [Fin.sub_def]
  change (143 - c % 143 + u.val) % 143 = u.val - c
  rw [Nat.mod_eq_of_lt hc143]
  omega

private theorem mul2_mod3_eq_one {a : ℕ} (h : (2 * a) % 3 = 2) : a % 3 = 1 := by omega
private theorem mul2_mod3_eq_two {a : ℕ} (h : (2 * a) % 3 = 1) : a % 3 = 2 := by omega

private theorem solve143 (d : Fin 143 → ℕ) (hprod : (∏ i, d i) = 2 ^ 143 + 1)
    (hd0 : d 0 % 3 = 0) (hd1 : d 1 % 3 = 2) (hdrest : ∀ i : Fin 143, i ≠ 0 → i ≠ 1 → d i % 3 = 1) :
    ∃ (i : Fin 143) (q : ℕ), 1 < q ∧ q < 2 ^ 142 ∧ q ∣ foldVal d i := by
  by_contra hno
  push Not at hno
  have hne5 : ∀ i : Fin 143, foldVal d i % 5 ≠ 0 := by
    intro i h0; exact hno i 5 (by norm_num) (by norm_num) (Nat.dvd_of_mod_eq_zero h0)
  have hprodL : (∏ i, d i) = primes143.prod := by rw [hprod]; norm_num [primes143]
  obtain ⟨pos, hpos⟩ := allocate_prime_tokens primes143 primes143_prime d hprodL
  have hp0 : pos 0 = 0 := by
    by_contra hne
    have h0 := hpos 0
    rw [tokenMultiplier_primes143] at h0
    simp only [hne, ↓reduceIte, one_mul] at h0
    have hcop : ∀ a b : ℕ, a % 3 ≠ 0 → b % 3 ≠ 0 → (a * b) % 3 ≠ 0 := by
      intro a b ha hb; rw [Nat.mul_mod]
      have h1 : a % 3 = 1 ∨ a % 3 = 2 := by omega
      have h2 : b % 3 = 1 ∨ b % 3 = 2 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    have hite : ∀ (p : Prop) [Decidable p] (v : ℕ), v % 3 ≠ 0 → (if p then v else 1) % 3 ≠ 0 := by
      intro p _ v hv; by_cases hp : p <;> simp [hp, hv]
    have hmod3 : d 0 % 3 ≠ 0 := by
      rw [h0]
      exact hcop _ _ (hite _ _ (by decide))
        (hcop _ _ (hite _ _ (by decide))
          (hcop _ _ (hite _ _ (by decide))
            (hcop _ _ (hite _ _ (by decide))
              (hcop _ _ (hite _ _ (by decide)) (hite _ _ (by decide))))))
    exact hmod3 hd0
  have hp11 : (pos 3).val ∈ ([3, 140] : List ℕ) := by
    by_contra hnot
    have hnot' : ¬ ((pos 3).val = 3 ∨ (pos 3).val = 140) := by simpa using hnot
    have hpin := List.all_eq_true.mp pin11_143 (pos 3).val (List.mem_range.mpr (pos 3).isLt)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hpin
    have hhits := hpin.resolve_left hnot'
    have hd11 : ∀ j < 143, d (Nat.cast j : Fin 143) % 11 =
        (((if j == 0 then 3 else 1) * (if j == (pos 3).val then 3 else 1)) % 11) % 11 := by
      intro j hj
      have h := d_mod_eq_dmod143 d pos hpos hp0 11 3 1 1 3 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) j hj
      rw [h]; simp only [dmod143, mul_one]
      have hite1 : ∀ (b : Bool) (x : ℕ), (if b then x % 11 else x) % 11 = x % 11 := by
        intro b x; cases b <;> simp
      simp only [hite1]
      by_cases h1 : (j == 0) = true <;> by_cases h2 : (j == (pos 3).val) = true <;> simp [h1, h2]
    obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 11 6 (by decide) (by decide) d hprod _ hd11 hhits
    exact hno i 11 (by norm_num) (by norm_num) hi
  have hp13 : (pos 1).val = 1 ∨ (pos 1).val = 141 := by
    by_contra hnot
    have hpin := List.all_eq_true.mp pin13_143 (pos 1).val (List.mem_range.mpr (pos 1).isLt)
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hpin
    have hhits := hpin.resolve_left hnot
    have hd13 : ∀ j < 143, d (Nat.cast j : Fin 143) % 13 =
        (((if j == 0 then 3 else 1) * (if j == (pos 1).val then 7 else 1)) % 13) % 13 := by
      intro j hj
      have h := d_mod_eq_dmod143 d pos hpos hp0 13 3 7 1 1 1 1 1
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) j hj
      rw [h]; simp only [dmod143, mul_one]
      have hite1 : ∀ (b : Bool) (x : ℕ), (if b then x % 13 else x) % 13 = x % 13 := by
        intro b x; cases b <;> simp
      simp only [hite1]
      by_cases h1 : (j == 0) = true <;> by_cases h2 : (j == (pos 1).val) = true <;> simp [h1, h2]
    obtain ⟨i, hi⟩ := hitsQ_sound (by omega) 13 7 (by decide) (by decide) d hprod _ hd13 hhits
    exact hno i 13 (by norm_num) (by norm_num) hi
  have hkill : check143Tuple (pos 3).val (pos 1).val (pos 2).val (pos 4).val (pos 5).val (pos 6).val = true → False := by
    intro hchk
    obtain ⟨i, q, hq1, hq2, hqd⟩ := check143Tuple_sound d hprod pos hpos hp0 hchk
    exact hno i q hq1 hq2 hqd
  have hpair_kill : ∀ (x y : Fin 143),
      pos 1 = 1 →
      ((pos 2 = x ∧ pos 4 = x ∧ pos 5 = y ∧ pos 6 = y) ∨
       (pos 2 = x ∧ pos 4 = y ∧ pos 5 = x ∧ pos 6 = y) ∨
       (pos 2 = x ∧ pos 4 = y ∧ pos 5 = y ∧ pos 6 = x)) →
      False := by
    intro x y h1 hcfg
    by_cases hxy : x = y
    · subst hxy
      have hA := List.all_eq_true.mp (List.all_eq_true.mp check143_caseA_eq (pos 3).val hp11)
        x.val (List.mem_range.mpr x.isLt)
      have hp1v : (pos 1).val = 1 := by rw [h1]; rfl
      have h24 : pos 4 = pos 2 := by rcases hcfg with ⟨h2,h4,_,_⟩|⟨h2,h4,_,_⟩|⟨h2,h4,_,_⟩ <;> rw [h2, h4]
      have h25 : pos 5 = pos 2 := by rcases hcfg with ⟨h2,_,h5,_⟩|⟨h2,_,h5,_⟩|⟨h2,_,h5,_⟩ <;> rw [h2, h5]
      have h26 : pos 6 = pos 2 := by rcases hcfg with ⟨h2,_,_,h6⟩|⟨h2,_,_,h6⟩|⟨h2,_,_,h6⟩ <;> rw [h2, h6]
      have h2x : pos 2 = x := by rcases hcfg with ⟨h2,_,_,_⟩|⟨h2,_,_,_⟩|⟨h2,_,_,_⟩ <;> exact h2
      obtain ⟨i, q, hq1, hq2, hqd⟩ := check143Eq_sound d hprod pos hpos hp0 hp1v h24 h25 h26 (by rw [h2x]; exact hA)
      exact hno i q hq1 hq2 hqd
    · by_cases hsm : x.val < 8 ∧ y.val < 8
      · have hA := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check143_caseA_small
          (pos 3).val hp11) x.val (List.mem_range.mpr hsm.1)) y.val (List.mem_range.mpr hsm.2)
        simp only [Bool.and_eq_true] at hA
        have hp1v : (pos 1).val = 1 := by rw [h1]; rfl
        rcases hcfg with ⟨h2,h4,h5,h6⟩|⟨h2,h4,h5,h6⟩|⟨h2,h4,h5,h6⟩
        · exact hkill (by rw [hp1v, h2, h4, h5, h6]; exact hA.1.1)
        · exact hkill (by rw [hp1v, h2, h4, h5, h6]; exact hA.1.2)
        · exact hkill (by rw [hp1v, h2, h4, h5, h6]; exact hA.2)
      · have hleft : ∀ (u v : Fin 143),
            ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) →
            5 ≤ u.val → (v.val < u.val - 3 ∨ u.val < v.val) → False := by
          intro u v huv hu5 hvfar
          have hne_uv : v ≠ u := by intro h; rw [h] at hvfar; omega
          have hfar3 : ∀ k : Fin 143, (k = u - 3 ∨ k = u - 2 ∨ k = u - 1) →
              k ≠ 0 ∧ k ≠ 1 ∧ k ≠ u ∧ k ≠ v := by
            intro k hk
            have hu_lt := u.isLt
            have hkv : k.val = u.val - 3 ∨ k.val = u.val - 2 ∨ k.val = u.val - 1 := by
              rcases hk with rfl | rfl | rfl
              · left; exact fin143_sub_val u 3 (by omega) (by omega)
              · right; left; exact fin143_sub_val u 2 (by omega) (by omega)
              · right; right; exact fin143_sub_val u 1 (by omega) (by omega)
            refine ⟨fun h => by rw [h] at hkv; simp at hkv; omega,
                    fun h => by rw [h] at hkv; simp at hkv; omega,
                    fun h => by rw [h] at hkv; omega,
                    fun h => by rw [h] at hkv; omega⟩
          have hd_one : ∀ k : Fin 143, (k = u - 3 ∨ k = u - 2 ∨ k = u - 1) → d k % 5 = 1 := by
            intro k hk
            obtain ⟨h0, h1', hnu, hnv⟩ := hfar3 k hk
            rw [d143_mod5_at d pos hpos hp0 k, h1]
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcfg with ⟨h2,h4,h5,h6⟩|⟨h2,h4,h5,h6⟩|⟨h2,h4,h5,h6⟩ <;>
              simp [h2, h4, h5, h6, h0.symm, h1'.symm, hnu.symm, hnv.symm]
          have hdu : d u % 5 = 4 := by
            have hu0 : (0 : Fin 143) ≠ u := fun h => by rw [← h] at hu5; simp at hu5
            have hu1 : (1 : Fin 143) ≠ u := fun h => by rw [← h] at hu5; simp at hu5
            rw [d143_mod5_at d pos hpos hp0 u, h1]
            rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases hcfg with ⟨h2,h4,h5,h6⟩|⟨h2,h4,h5,h6⟩|⟨h2,h4,h5,h6⟩ <;>
              simp [h2, h4, h5, h6, hu0, hu1, hne_uv]
          exact no_left_isolated_4_mod5 d hprod hne5 u
            (hd_one _ (Or.inl rfl)) (hd_one _ (Or.inr (Or.inl rfl))) (hd_one _ (Or.inr (Or.inr rfl))) hdu
        have hxyv : x.val ≠ y.val := fun h => hxy (Fin.ext h)
        by_cases hlt : x.val < y.val
        · by_cases hx5 : 5 ≤ x.val
          · exact hleft x y (Or.inl ⟨rfl, rfl⟩) hx5 (Or.inr hlt)
          · exact hleft y x (Or.inr ⟨rfl, rfl⟩) (by omega) (Or.inl (by omega))
        · by_cases hy5 : 5 ≤ y.val
          · exact hleft y x (Or.inr ⟨rfl, rfl⟩) hy5 (Or.inr (by omega))
          · exact hleft x y (Or.inl ⟨rfl, rfl⟩) (by omega) (Or.inl (by omega))
  rcases hp13 with h13 | h13
  · have h1 : pos 1 = 1 := Fin.ext h13
    have heven : ∀ i : Fin 143, i ≠ 0 →
        ((if pos 2 = i then 2 else 1) * (if pos 4 = i then 2 else 1) *
         (if pos 5 = i then 2 else 1) * (if pos 6 = i then 2 else 1)) % 3 = 1 := by
      intro i hi0
      have hm := d143_mod3_at d pos hpos hp0 i hi0
      rw [h1] at hm
      by_cases hi1 : i = 1
      · subst i; rw [hd1] at hm; simp only [↓reduceIte, mul_assoc] at hm
        have hm' := mul2_mod3_eq_one hm.symm; simpa [mul_assoc] using hm'
      · rw [hdrest i hi0 hi1] at hm; simp only [Ne.symm hi1, ↓reduceIte, one_mul] at hm; exact hm.symm
    have hpaired :
        (pos 2 = pos 4 ∧ pos 5 = pos 6) ∨
        (pos 2 = pos 5 ∧ pos 4 = pos 6) ∨
        (pos 2 = pos 6 ∧ pos 4 = pos 5) := by
      by_cases h20 : pos 2 = 0
      · by_cases h40 : pos 4 = 0
        · by_cases h50 : pos 5 = 0
          · by_cases h60 : pos 6 = 0
            · left; exact ⟨h20.trans h40.symm, h50.trans h60.symm⟩
            · have := heven (pos 6) h60; simp [h20, h40, h50, Ne.symm h60] at this
          · have h5 := heven (pos 5) h50
            by_cases h65 : pos 6 = pos 5
            · left; exact ⟨h20.trans h40.symm, h65.symm⟩
            · simp [h20, h40, Ne.symm h50, h65] at h5
        · have h4 := heven (pos 4) h40
          by_cases h54 : pos 5 = pos 4
          · by_cases h60 : pos 6 = 0
            · right; right; exact ⟨h20.trans h60.symm, h54.symm⟩
            · have h6 := heven (pos 6) h60
              by_cases h64 : pos 6 = pos 4
              · simp [h20, h54, h64, Ne.symm h40] at h4
              · simp [h20, h54, Ne.symm h60, Ne.symm h64] at h6
          · by_cases h64 : pos 6 = pos 4
            · by_cases h50 : pos 5 = 0
              · right; left; exact ⟨h20.trans h50.symm, h64.symm⟩
              · have h5 := heven (pos 5) h50; simp [h20, h64, Ne.symm h50, Ne.symm h54] at h5
            · simp [h20, Ne.symm h40, h54, h64] at h4
      · have h2 := heven (pos 2) h20
        by_cases h42 : pos 4 = pos 2
        · by_cases h52 : pos 5 = pos 2
          · by_cases h62 : pos 6 = pos 2
            · left; exact ⟨h42.symm, h52.trans h62.symm⟩
            · simp [h42, h52, h62] at h2
          · by_cases h62 : pos 6 = pos 2
            · simp [h42, h52, h62] at h2
            · by_cases h50 : pos 5 = 0
              · by_cases h60 : pos 6 = 0
                · left; exact ⟨h42.symm, h50.trans h60.symm⟩
                · have h6 := heven (pos 6) h60; simp [h42, h50, Ne.symm h60, Ne.symm h62] at h6
              · have h5 := heven (pos 5) h50
                by_cases h65 : pos 6 = pos 5
                · left; exact ⟨h42.symm, h65.symm⟩
                · simp [h42, Ne.symm h52, h65] at h5
        · by_cases h52 : pos 5 = pos 2
          · by_cases h62 : pos 6 = pos 2
            · simp [h42, h52, h62] at h2
            · by_cases h40 : pos 4 = 0
              · by_cases h60 : pos 6 = 0
                · right; left; exact ⟨h52.symm, h40.trans h60.symm⟩
                · have h6 := heven (pos 6) h60; simp [h52, h40, Ne.symm h60, Ne.symm h62] at h6
              · have h4 := heven (pos 4) h40
                by_cases h64 : pos 6 = pos 4
                · right; left; exact ⟨h52.symm, h64.symm⟩
                · simp [h52, Ne.symm h42, h64] at h4
          · by_cases h62 : pos 6 = pos 2
            · by_cases h40 : pos 4 = 0
              · by_cases h50 : pos 5 = 0
                · right; right; exact ⟨h62.symm, h40.trans h50.symm⟩
                · have h5 := heven (pos 5) h50; simp [h62, h40, Ne.symm h50, Ne.symm h52] at h5
              · have h4 := heven (pos 4) h40
                by_cases h54 : pos 5 = pos 4
                · right; right; exact ⟨h62.symm, h54.symm⟩
                · simp [h62, Ne.symm h42, h54] at h4
            · simp [h42, h52, h62] at h2
    rcases hpaired with ⟨h24, h56⟩ | ⟨h25, h46⟩ | ⟨h26, h45⟩
    · exact hpair_kill (pos 2) (pos 5) h1 (Or.inl ⟨rfl, h24.symm, rfl, h56.symm⟩)
    · exact hpair_kill (pos 2) (pos 4) h1 (Or.inr (Or.inl ⟨rfl, rfl, h25.symm, h46.symm⟩))
    · exact hpair_kill (pos 2) (pos 4) h1 (Or.inr (Or.inr ⟨rfl, rfl, h45.symm, h26.symm⟩))
  · have h141 : pos 1 = 141 := Fin.ext h13
    have hmod_at1 : ((if pos 2 = 1 then 2 else 1) * (if pos 4 = 1 then 2 else 1) *
        (if pos 5 = 1 then 2 else 1) * (if pos 6 = 1 then 2 else 1)) % 3 = 2 := by
      have hm := d143_mod3_at d pos hpos hp0 1 (by decide)
      rw [h141, hd1] at hm
      simp only [show (141 : Fin 143) ≠ 1 by decide, ↓reduceIte, one_mul] at hm
      exact hm.symm
    have hmod_at141 : ((if pos 2 = 141 then 2 else 1) * (if pos 4 = 141 then 2 else 1) *
        (if pos 5 = 141 then 2 else 1) * (if pos 6 = 141 then 2 else 1)) % 3 = 2 := by
      have hm := d143_mod3_at d pos hpos hp0 141 (by decide)
      rw [h141, hdrest 141 (by decide) (by decide)] at hm
      simp only [↓reduceIte, mul_assoc] at hm
      have hm' := mul2_mod3_eq_two hm.symm; simpa [mul_assoc] using hm'
    have hmod_other : ∀ i : Fin 143, i ≠ 0 → i ≠ 1 → i ≠ 141 →
        ((if pos 2 = i then 2 else 1) * (if pos 4 = i then 2 else 1) *
         (if pos 5 = i then 2 else 1) * (if pos 6 = i then 2 else 1)) % 3 = 1 := by
      intro i hi0 hi1 hi141
      have hm := d143_mod3_at d pos hpos hp0 i hi0
      rw [h141, hdrest i hi0 hi1] at hm
      simp only [Ne.symm hi141, ↓reduceIte, one_mul] at hm; exact hm.symm
    have hB_left : ∀ (x : Fin 143),
        (pos 2 = 1 ∨ pos 2 = 141 ∨ pos 2 = x) →
        (pos 4 = 1 ∨ pos 4 = 141 ∨ pos 4 = x) →
        (pos 5 = 1 ∨ pos 5 = 141 ∨ pos 5 = x) →
        (pos 6 = 1 ∨ pos 6 = 141 ∨ pos 6 = x) →
        d x % 5 = 4 → x.val ∉ bz143B → False := by
      intro x h2 h4 h5 h6 hdx hxbz
      have hx_rng : 5 ≤ x.val ∧ x.val ≤ 140 := by
        simp only [bz143B, List.mem_cons, List.not_mem_nil, or_false] at hxbz
        have := x.isLt; omega
      have hfar3 : ∀ k : Fin 143, (k = x - 3 ∨ k = x - 2 ∨ k = x - 1) →
          k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 141 ∧ k ≠ x := by
        intro k hk
        have hkv : k.val = x.val - 3 ∨ k.val = x.val - 2 ∨ k.val = x.val - 1 := by
          rcases hk with rfl | rfl | rfl
          · left; exact fin143_sub_val x 3 (by omega) (by omega)
          · right; left; exact fin143_sub_val x 2 (by omega) (by omega)
          · right; right; exact fin143_sub_val x 1 (by omega) (by omega)
        refine ⟨fun h => by rw [h] at hkv; simp at hkv; omega,
                fun h => by rw [h] at hkv; simp at hkv; omega,
                fun h => by rw [h] at hkv; change 141 = _ ∨ _ at hkv; omega,
                fun h => by rw [h] at hkv; omega⟩
      have hd_one : ∀ k : Fin 143, (k = x - 3 ∨ k = x - 2 ∨ k = x - 1) → d k % 5 = 1 := by
        intro k hk
        obtain ⟨h0, h1', h141', hnx⟩ := hfar3 k hk
        have hp2 : pos 2 ≠ k := by rcases h2 with h|h|h <;> rw [h] <;> exact Ne.symm ‹_›
        have hp4 : pos 4 ≠ k := by rcases h4 with h|h|h <;> rw [h] <;> exact Ne.symm ‹_›
        have hp5 : pos 5 ≠ k := by rcases h5 with h|h|h <;> rw [h] <;> exact Ne.symm ‹_›
        have hp6 : pos 6 ≠ k := by rcases h6 with h|h|h <;> rw [h] <;> exact Ne.symm ‹_›
        rw [d143_mod5_at d pos hpos hp0 k, h141]
        simp [h0.symm, h141'.symm, hp2, hp4, hp5, hp6]
      exact no_left_isolated_4_mod5 d hprod hne5 x
        (hd_one _ (Or.inl rfl)) (hd_one _ (Or.inr (Or.inl rfl))) (hd_one _ (Or.inr (Or.inr rfl))) hdx
    have huv_eq : ∀ (u v : Fin 143),
        ((if u = 1 then 2 else 1) * (if v = 1 then 2 else 1)) % 3 = 1 →
        ((if u = 141 then 2 else 1) * (if v = 141 then 2 else 1)) % 3 = 1 →
        (∀ i : Fin 143, i ≠ 0 → i ≠ 1 → i ≠ 141 → ((if u = i then 2 else 1) * (if v = i then 2 else 1)) % 3 = 1) →
        u = v := by
      intro u v h1u h141u hoth
      by_cases hu0 : u = 0
      · by_cases hv0 : v = 0
        · exact hu0.trans hv0.symm
        · by_cases hv1 : v = 1
          · rw [hu0, hv1] at h1u; norm_num at h1u
          · by_cases hv141 : v = 141
            · rw [hu0, hv141] at h141u; exact absurd h141u (by decide)
            · have := hoth v hv0 hv1 hv141; simp [hu0, Ne.symm hv0] at this
      · by_cases hu1 : u = 1
        · by_cases hv1 : v = 1
          · exact hu1.trans hv1.symm
          · simp [hu1, hv1] at h1u
        · by_cases hu141 : u = 141
          · by_cases hv141 : v = 141
            · exact hu141.trans hv141.symm
            · simp [hu141, hv141] at h141u
          · have := hoth u hu0 hu1 hu141
            by_cases hvu : v = u
            · exact hvu.symm
            · simp [hvu] at this
    have hhas1 : pos 2 = 1 ∨ pos 4 = 1 ∨ pos 5 = 1 ∨ pos 6 = 1 := by
      by_contra h; push Not at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2] at hmod_at1
    have hhas141 : pos 2 = 141 ∨ pos 4 = 141 ∨ pos 5 = 141 ∨ pos 6 = 141 := by
      by_contra h; push Not at h; simp [h.1, h.2.1, h.2.2.1, h.2.2.2] at hmod_at141
    have h1ne141 : (1 : Fin 143) ≠ 141 := by decide
    have hnotbz_ne : ∀ (x : Fin 143), x.val ∉ bz143B → (0 : Fin 143) ≠ x ∧ (1 : Fin 143) ≠ x ∧ (141 : Fin 143) ≠ x := by
      intro x hx
      simp only [bz143B, List.mem_cons, List.not_mem_nil, or_false] at hx
      refine ⟨fun h => hx (Or.inl (by rw [← h]; rfl)),
              fun h => hx (Or.inr (Or.inl (by rw [← h]; rfl))),
              fun h => hx (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [← h]; rfl)))))))⟩
    have hp1v : (pos 1).val = 141 := by rw [h141]; rfl
    have h1v : (1 : Fin 143).val = 1 := rfl
    have h141v : (141 : Fin 143).val = 141 := rfl
    rcases hhas1 with h2 | h4 | h5 | h6 <;> rcases hhas141 with g2 | g4 | g5 | g6
    · exact h1ne141 (h2.symm.trans g2)
    · have heq := huv_eq (pos 5) (pos 6)
        (mul2_mod3_eq_one (by rw [h2, g4] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h2, g4] at hmod_at141; simp only [↓reduceIte, h1ne141, one_mul, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h2, g4] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul] at this; exact this)
      by_cases hx : (pos 5).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 5).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h2, g4, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.1.1.1.1.1.1)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 5) hx
        exact hB_left (pos 5) (Or.inl h2) (Or.inr (Or.inl g4)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq.symm))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 5), h141, h2, g4, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 4) (pos 6)
        (mul2_mod3_eq_one (by rw [h2, g5] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h2, g5] at hmod_at141; simp only [↓reduceIte, h1ne141, one_mul] at hmod_at141; rw [mul_comm (if pos 4 = 141 then 2 else 1) 2, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h2, g5] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 4).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 4).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h2, g5, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.1.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 4) hx
        exact hB_left (pos 4) (Or.inl h2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl g5)) (Or.inr (Or.inr heq.symm))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 4), h141, h2, g5, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 4) (pos 5)
        (mul2_mod3_eq_one (by rw [h2, g6] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h2, g6] at hmod_at141; simp only [↓reduceIte, h1ne141, one_mul] at hmod_at141; rw [mul_comm _ 2] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h2, g6] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 4).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 4).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h2, g6, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 4) hx
        exact hB_left (pos 4) (Or.inl h2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq.symm)) (Or.inr (Or.inl g6))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 4), h141, h2, g6, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 5) (pos 6)
        (mul2_mod3_eq_one (by rw [h4, g2] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, one_mul, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h4, g2] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h4, g2] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul] at this; exact this)
      by_cases hx : (pos 5).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 5).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h4, g2, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 5) hx
        exact hB_left (pos 5) (Or.inr (Or.inl g2)) (Or.inl h4) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq.symm))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 5), h141, h4, g2, ← heq]; simp [hx0, hx1, hx141]) hx
    · exact h1ne141 (h4.symm.trans g4)
    · have heq := huv_eq (pos 2) (pos 6)
        (mul2_mod3_eq_one (by rw [h4, g5] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one] at hmod_at1; rw [mul_comm (if pos 2 = 1 then 2 else 1) 2, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h4, g5] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one] at hmod_at141; rw [mul_comm (if pos 2 = 141 then 2 else 1) 2, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h4, g5] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 2).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 2).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h4, g5, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 2) hx
        exact hB_left (pos 2) (Or.inr (Or.inr rfl)) (Or.inl h4) (Or.inr (Or.inl g5)) (Or.inr (Or.inr heq.symm))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 2), h141, h4, g5, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 2) (pos 5)
        (mul2_mod3_eq_one (by rw [h4, g6] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one] at hmod_at1; rw [mul_comm (if pos 2 = 1 then 2 else 1) 2, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h4, g6] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one] at hmod_at141; rw [mul_comm _ 2] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h4, g6] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 2).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 2).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h4, g6, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 2) hx
        exact hB_left (pos 2) (Or.inr (Or.inr rfl)) (Or.inl h4) (Or.inr (Or.inr heq.symm)) (Or.inr (Or.inl g6))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 2), h141, h4, g6, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 4) (pos 6)
        (mul2_mod3_eq_one (by rw [h5, g2] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, one_mul] at hmod_at1; rw [mul_comm (if pos 4 = 1 then 2 else 1) 2, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h5, g2] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h5, g2] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 4).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 4).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h5, g2, ← heq, h1v, h141v]; exact hB.1.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 4) hx
        exact hB_left (pos 4) (Or.inr (Or.inl g2)) (Or.inr (Or.inr rfl)) (Or.inl h5) (Or.inr (Or.inr heq.symm))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 4), h141, h5, g2, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 2) (pos 6)
        (mul2_mod3_eq_one (by rw [h5, g4] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one] at hmod_at1; rw [mul_comm (if pos 2 = 1 then 2 else 1) 2, mul_assoc] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h5, g4] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one] at hmod_at141; rw [mul_comm (if pos 2 = 141 then 2 else 1) 2, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h5, g4] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 2).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 2).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h5, g4, ← heq, h1v, h141v]; exact hB.1.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 2) hx
        exact hB_left (pos 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl g4)) (Or.inl h5) (Or.inr (Or.inr heq.symm))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 2), h141, h5, g4, ← heq]; simp [hx0, hx1, hx141]) hx
    · exact h1ne141 (h5.symm.trans g5)
    · have heq := huv_eq (pos 2) (pos 4)
        (mul2_mod3_eq_one (by rw [h5, g6] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one] at hmod_at1; rw [mul_comm _ 2] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h5, g6] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one] at hmod_at141; rw [mul_comm _ 2] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h5, g6] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 2).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 2).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h5, g6, ← heq, h1v, h141v]; exact hB.1.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 2) hx
        exact hB_left (pos 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq.symm)) (Or.inl h5) (Or.inr (Or.inl g6))
          (by rw [d143_mod5_at d pos hpos hp0 (pos 2), h141, h5, g6, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 4) (pos 5)
        (mul2_mod3_eq_one (by rw [h6, g2] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, one_mul] at hmod_at1; rw [mul_comm _ 2] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h6, g2] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h6, g2] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 4).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 4).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h6, g2, ← heq, h1v, h141v]; exact hB.1.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 4) hx
        exact hB_left (pos 4) (Or.inr (Or.inl g2)) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq.symm)) (Or.inl h6)
          (by rw [d143_mod5_at d pos hpos hp0 (pos 4), h141, h6, g2, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 2) (pos 5)
        (mul2_mod3_eq_one (by rw [h6, g4] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one] at hmod_at1; rw [mul_comm _ 2] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h6, g4] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one] at hmod_at141; rw [mul_comm (if pos 2 = 141 then 2 else 1) 2, mul_assoc] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h6, g4] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 2).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 2).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h6, g4, ← heq, h1v, h141v]; exact hB.1.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 2) hx
        exact hB_left (pos 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inl g4)) (Or.inr (Or.inr heq.symm)) (Or.inl h6)
          (by rw [d143_mod5_at d pos hpos hp0 (pos 2), h141, h6, g4, ← heq]; simp [hx0, hx1, hx141]) hx
    · have heq := huv_eq (pos 2) (pos 4)
        (mul2_mod3_eq_one (by rw [h6, g5] at hmod_at1; simp only [↓reduceIte, h1ne141.symm, mul_one] at hmod_at1; rw [mul_comm _ 2] at hmod_at1; exact hmod_at1))
        (mul2_mod3_eq_one (by rw [h6, g5] at hmod_at141; simp only [↓reduceIte, h1ne141, mul_one] at hmod_at141; rw [mul_comm _ 2] at hmod_at141; exact hmod_at141))
        (fun i hi0 hi1 hi141 => by have := hmod_other i hi0 hi1 hi141; rw [h6, g5] at this; simp only [Ne.symm hi1, Ne.symm hi141, ↓reduceIte, one_mul, mul_one] at this; exact this)
      by_cases hx : (pos 2).val ∈ bz143B
      · have hB := List.all_eq_true.mp (List.all_eq_true.mp check143_caseB (pos 3).val hp11) (pos 2).val hx
        simp only [Bool.and_eq_true] at hB
        exact hkill (by rw [hp1v, h6, g5, ← heq, h1v, h141v]; exact hB.2)
      · obtain ⟨hx0, hx1, hx141⟩ := hnotbz_ne (pos 2) hx
        exact hB_left (pos 2) (Or.inr (Or.inr rfl)) (Or.inr (Or.inr heq.symm)) (Or.inr (Or.inl g5)) (Or.inl h6)
          (by rw [d143_mod5_at d pos hpos hp0 (pos 2), h141, h6, g5, ← heq]; simp [hx0, hx1, hx141]) hx
    · exact h1ne141 (h6.symm.trans g6)

end Case143

end A245211H2

theorem OMA.solution :
    OMA.R_OeisA245211_conjecture_R2_H3_R1_H2_R1_H2_R1_H2_R1_H4_R3_H3_R2_H1_R1_H1_R1.H2 := by
  intro r _ hr d hprod hd0 hd1 hdrest
  rcases hr with rfl | rfl
  · exact A245211H2.solve143 d hprod hd0 hd1 hdrest
  · exact A245211H2.solve155 d hprod hd0 hd1 hdrest
