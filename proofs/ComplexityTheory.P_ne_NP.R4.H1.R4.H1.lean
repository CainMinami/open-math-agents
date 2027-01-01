import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4

-- Step ComplexityTheory.P_ne_NP.R4.H1.R4.H1
-- Credit: @AlAntonov
-- Credit: @mcmorrod-web
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R3.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ComplexityTheory.P_ne_NP.R2.H3.R1.H1.lean
-- Explicit linear-time FinTM2 evaluating the padded modular subset-sum map.

namespace OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H1

open Turing StateTransition

section Arithmetic

private def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * bitsToNat bs

private def blockVal (a : List Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (a.head?.getD false).toNat + 2 * blockVal a.tail k

private def addBits (addFlag : Bool) : List Bool → List Bool → Bool → List Bool
  | [], _, _ => []
  | xb :: xs, aRem, c =>
    let ab := if addFlag then aRem.head?.getD false else false
    let sb := xor (xor xb ab) c
    let nc := (xb && ab) || (c && xor xb ab)
    sb :: addBits addFlag xs aRem.tail nc

private lemma length_addBits (addFlag : Bool) (xs aRem : List Bool) (c : Bool) :
    (addBits addFlag xs aRem c).length = xs.length := by
  induction xs generalizing aRem c with
  | nil => rfl
  | cons xb xs ih =>
    simp only [addBits, List.length_cons]
    rw [ih]

private lemma full_adder_eq (xb ab c : Bool) :
    xb.toNat + ab.toNat + c.toNat =
      (xor (xor xb ab) c).toNat + 2 * ((xb && ab) || (c && xor xb ab)).toNat := by
  cases xb <;> cases ab <;> cases c <;> rfl

private lemma add_two_mul_mod_two_mul {b u v m : ℕ} (h : u % m = v % m) :
    (b + 2 * u) % (2 * m) = (b + 2 * v) % (2 * m) := by
  have hu := Nat.div_add_mod u m
  have hv := Nat.div_add_mod v m
  calc
    (b + 2 * u) % (2 * m)
        = (b + 2 * (m * (u / m) + u % m)) % (2 * m) := by rw [hu]
    _ = (b + 2 * (u % m) + (2 * m) * (u / m)) % (2 * m) := by ring_nf
    _ = (b + 2 * (u % m)) % (2 * m) := Nat.add_mul_mod_self_left _ _ _
    _ = (b + 2 * (v % m)) % (2 * m) := by rw [h]
    _ = (b + 2 * (v % m) + (2 * m) * (v / m)) % (2 * m) := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (b + 2 * (m * (v / m) + v % m)) % (2 * m) := by ring_nf
    _ = (b + 2 * v) % (2 * m) := by rw [hv]

private lemma bitsToNat_addBits_mod (addFlag : Bool) (xs aRem : List Bool) (c : Bool) :
    bitsToNat (addBits addFlag xs aRem c) % 2 ^ xs.length =
      (bitsToNat xs + (if addFlag then blockVal aRem xs.length else 0) + c.toNat) % 2 ^ xs.length := by
  induction xs generalizing aRem c with
  | nil => simp [addBits, bitsToNat, Nat.mod_one]
  | cons xb xs ih =>
    simp only [addBits, bitsToNat, List.length_cons, pow_succ']
    set ab := if addFlag then aRem.head?.getD false else false
    set sb := xor (xor xb ab) c
    set nc := (xb && ab) || (c && xor xb ab)
    have hih := ih aRem.tail nc
    have h1 := add_two_mul_mod_two_mul (b := sb.toNat) hih
    have hfa := full_adder_eq xb ab c
    have hblk : ab.toNat + 2 * (if addFlag then blockVal aRem.tail xs.length else 0) =
        if addFlag then blockVal aRem (xs.length + 1) else 0 := by
      cases addFlag <;> simp [ab, blockVal]
    rw [h1]
    congr 1
    linarith

private lemma bitsToNat_lt (xs : List Bool) : bitsToNat xs < 2 ^ xs.length := by
  induction xs with
  | nil => simp [bitsToNat]
  | cons b xs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> (simp; omega)

private lemma bitsToNat_replicate_false (d : ℕ) :
    bitsToNat (List.replicate d false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [List.replicate_succ, bitsToNat, ih]

private lemma testBit_bitsToNat (xs : List Bool) (j : ℕ) :
    (bitsToNat xs).testBit j = xs[j]?.getD false := by
  induction xs generalizing j with
  | nil => simp [bitsToNat]
  | cons b xs ih =>
    cases j with
    | zero =>
      simp only [bitsToNat, List.getElem?_cons_zero, Option.getD_some]
      cases b
      · simp [Nat.testBit_zero]
      · simp [Nat.testBit_zero]
    | succ j =>
      simp only [bitsToNat, List.getElem?_cons_succ, Nat.testBit_succ]
      have hdiv : (b.toNat + 2 * bitsToNat xs) / 2 = bitsToNat xs := by
        cases b
        · simp
        · simp; omega
      rw [hdiv, ih]

private lemma list_eq_ofFn_testBit (d : ℕ) (xs : List Bool) (s : ℕ)
    (hlen : xs.length = d) (hmod : bitsToNat xs = s % 2 ^ d) :
    xs = List.ofFn (fun j : Fin d => s.testBit j.val) := by
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ hi₂
    simp only [List.getElem_ofFn]
    have hid : i < d := by omega
    have htb := Nat.testBit_mod_two_pow s d i
    simp only [hid, decide_true, Bool.true_and] at htb
    rw [← htb, ← hmod, testBit_bitsToNat]
    simp [List.getElem?_eq_getElem hi₁]

private lemma head?_drop (a : List Bool) (offset : ℕ) :
    (a.drop offset).head? = a[offset]? := by
  induction a generalizing offset with
  | nil => simp
  | cons b a ih =>
    cases offset with
    | zero => simp
    | succ k => simp [ih k]

private lemma tail_drop (a : List Bool) (offset : ℕ) :
    (a.drop offset).tail = a.drop (offset + 1) := by
  induction a generalizing offset with
  | nil => simp
  | cons b a ih =>
    cases offset with
    | zero => simp
    | succ k => simp [ih k]

private lemma blockVal_drop (a : List Bool) (d offset : ℕ) :
    blockVal (a.drop offset) d =
      ∑ j ∈ Finset.range d, (a[offset + j]?.getD false).toNat * 2 ^ j := by
  induction d generalizing offset with
  | zero => simp [blockVal]
  | succ d ih =>
    rw [blockVal, head?_drop, tail_drop, ih (offset + 1), Finset.sum_range_succ']
    simp only [add_zero, pow_zero, mul_one, pow_succ', Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : offset + 1 + j = offset + (j + 1) := by omega
    rw [hidx]
    ring

private lemma sqrt_div_two_iff (n k : ℕ) :
    k = n.sqrt / 2 ↔ 4 * k * k ≤ n ∧ n < 4 * (k + 1) * (k + 1) := by
  constructor
  · intro hk
    subst hk
    have h1 : 2 * (n.sqrt / 2) ≤ n.sqrt := by omega
    have h2 : n.sqrt + 1 ≤ 2 * (n.sqrt / 2 + 1) := by omega
    have hsq1 : (2 * (n.sqrt / 2)) * (2 * (n.sqrt / 2)) ≤ n :=
      (Nat.mul_self_le_mul_self h1).trans (Nat.sqrt_le n)
    have hsq2 : n < (2 * (n.sqrt / 2 + 1)) * (2 * (n.sqrt / 2 + 1)) :=
      (Nat.lt_succ_sqrt n).trans_le (Nat.mul_self_le_mul_self h2)
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    have hlo' : (2 * k) * (2 * k) ≤ n := by linarith
    have hhi' : n < (2 * k + 2) * (2 * k + 2) := by linarith
    have h1 : 2 * k ≤ n.sqrt := Nat.le_sqrt.mpr hlo'
    have h2 : n.sqrt < 2 * k + 2 := Nat.sqrt_lt.mpr hhi'
    omega

private lemma width_le_len (n : ℕ) : 2 * (n.sqrt / 2) ≤ n := by
  have := Nat.sqrt_le_self n
  omega

end Arithmetic

section Machine

private inductive K : Type
  | sIn | sOut | sD | sDTmp | sRem | sMask | sAcc | sTmpB | sACopyRev
  deriving DecidableEq

private def K.toFin : K → Fin 9
  | .sIn => ⟨0, by decide⟩
  | .sOut => ⟨1, by decide⟩
  | .sD => ⟨2, by decide⟩
  | .sDTmp => ⟨3, by decide⟩
  | .sRem => ⟨4, by decide⟩
  | .sMask => ⟨5, by decide⟩
  | .sAcc => ⟨6, by decide⟩
  | .sTmpB => ⟨7, by decide⟩
  | .sACopyRev => ⟨8, by decide⟩

private def K.ofFin : Fin 9 → K
  | ⟨0, _⟩ => .sIn
  | ⟨1, _⟩ => .sOut
  | ⟨2, _⟩ => .sD
  | ⟨3, _⟩ => .sDTmp
  | ⟨4, _⟩ => .sRem
  | ⟨5, _⟩ => .sMask
  | ⟨6, _⟩ => .sAcc
  | ⟨7, _⟩ => .sTmpB
  | ⟨8, _⟩ => .sACopyRev

private instance : Fintype K :=
  Fintype.ofEquiv (Fin 9)
    { toFun := K.ofFin
      invFun := K.toFin
      left_inv := fun i => by
        rcases i with ⟨v, hv⟩
        match v with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
        | n + 9 => omega
      right_inv := fun k => by cases k <;> rfl }

private inductive L : Type
  | measure_rev | measure_restore
  | sqrt_check4 | sqrt_loop8 | sqrt_inc_restore | sqrt_fail_restore
  | split_mask | split_restore_d | rev_mask | copy_a_1 | copy_a_2
  | sum_outer | sum_add | sum_rev
  | drain_a | out_a | rev_acc | out_acc | out_zeros
  deriving DecidableEq

private def L.toFin : L → Fin 19
  | .measure_rev => ⟨0, by decide⟩
  | .measure_restore => ⟨1, by decide⟩
  | .sqrt_check4 => ⟨2, by decide⟩
  | .sqrt_loop8 => ⟨3, by decide⟩
  | .sqrt_inc_restore => ⟨4, by decide⟩
  | .sqrt_fail_restore => ⟨5, by decide⟩
  | .split_mask => ⟨6, by decide⟩
  | .split_restore_d => ⟨7, by decide⟩
  | .rev_mask => ⟨8, by decide⟩
  | .copy_a_1 => ⟨9, by decide⟩
  | .copy_a_2 => ⟨10, by decide⟩
  | .sum_outer => ⟨11, by decide⟩
  | .sum_add => ⟨12, by decide⟩
  | .sum_rev => ⟨13, by decide⟩
  | .drain_a => ⟨14, by decide⟩
  | .out_a => ⟨15, by decide⟩
  | .rev_acc => ⟨16, by decide⟩
  | .out_acc => ⟨17, by decide⟩
  | .out_zeros => ⟨18, by decide⟩

private def L.ofFin : Fin 19 → L
  | ⟨0, _⟩ => .measure_rev
  | ⟨1, _⟩ => .measure_restore
  | ⟨2, _⟩ => .sqrt_check4
  | ⟨3, _⟩ => .sqrt_loop8
  | ⟨4, _⟩ => .sqrt_inc_restore
  | ⟨5, _⟩ => .sqrt_fail_restore
  | ⟨6, _⟩ => .split_mask
  | ⟨7, _⟩ => .split_restore_d
  | ⟨8, _⟩ => .rev_mask
  | ⟨9, _⟩ => .copy_a_1
  | ⟨10, _⟩ => .copy_a_2
  | ⟨11, _⟩ => .sum_outer
  | ⟨12, _⟩ => .sum_add
  | ⟨13, _⟩ => .sum_rev
  | ⟨14, _⟩ => .drain_a
  | ⟨15, _⟩ => .out_a
  | ⟨16, _⟩ => .rev_acc
  | ⟨17, _⟩ => .out_acc
  | ⟨18, _⟩ => .out_zeros
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private instance : Fintype L :=
  Fintype.ofEquiv (Fin 19)
    { toFun := L.ofFin
      invFun := L.toFin
      left_inv := fun i => by
        rcases i with ⟨v, hv⟩
        match v with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9
        | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 => rfl
        | n + 19 => omega
      right_inv := fun l => by cases l <;> rfl }

private abbrev S : Type := Bool × Bool × Option Bool

private def initVar : S := (false, false, none)

private abbrev MStmt : Type := TM2.Stmt (fun _ : K => Bool) L S

private def popNRem (ok fail : MStmt) : ℕ → MStmt
  | 0 => ok
  | m + 1 =>
    .pop .sRem (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1) (popNRem ok fail m) fail)

private def prog : L → MStmt
  | .measure_rev =>
    .pop .sIn (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sTmpB (fun v => v.2.2.getD false)
          (.push .sRem (fun _ => true)
            (.load (fun _ => initVar) (.goto (fun _ => .measure_rev)))))
        (.load (fun _ => initVar) (.goto (fun _ => .measure_restore))))
  | .measure_restore =>
    .pop .sTmpB (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sIn (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .measure_restore))))
        (.load (fun _ => initVar) (.goto (fun _ => .sqrt_check4))))
  | .sqrt_check4 =>
    popNRem
      (.load (fun _ => initVar) (.goto (fun _ => .sqrt_loop8)))
      (.load (fun _ => initVar) (.goto (fun _ => .split_mask)))
      4
  | .sqrt_loop8 =>
    .pop .sD (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.push .sDTmp (fun _ => true)
          (popNRem
            (.load (fun _ => initVar) (.goto (fun _ => .sqrt_loop8)))
            (.load (fun _ => initVar) (.goto (fun _ => .sqrt_fail_restore)))
            8))
        (.load (fun _ => initVar) (.goto (fun _ => .sqrt_inc_restore))))
  | .sqrt_inc_restore =>
    .pop .sDTmp (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.push .sD (fun _ => true)
          (.load (fun _ => initVar) (.goto (fun _ => .sqrt_inc_restore))))
        (.push .sD (fun _ => true)
          (.load (fun _ => initVar) (.goto (fun _ => .sqrt_check4)))))
  | .sqrt_fail_restore =>
    .pop .sDTmp (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.push .sD (fun _ => true)
          (.load (fun _ => initVar) (.goto (fun _ => .sqrt_fail_restore))))
        (.load (fun _ => initVar) (.goto (fun _ => .split_mask))))
  | .split_mask =>
    .pop .sD (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.push .sDTmp (fun _ => true)
          (.push .sAcc (fun _ => false)
            (.pop .sIn (fun _ o => (false, false, o))
              (.push .sTmpB (fun v => v.2.2.getD false)
                (.pop .sIn (fun _ o => (false, false, o))
                  (.push .sTmpB (fun v => v.2.2.getD false)
                    (.load (fun _ => initVar) (.goto (fun _ => .split_mask)))))))))
        (.load (fun _ => initVar) (.goto (fun _ => .split_restore_d))))
  | .split_restore_d =>
    .pop .sDTmp (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.push .sD (fun _ => true)
          (.load (fun _ => initVar) (.goto (fun _ => .split_restore_d))))
        (.load (fun _ => initVar) (.goto (fun _ => .rev_mask))))
  | .rev_mask =>
    .pop .sTmpB (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sMask (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .rev_mask))))
        (.load (fun _ => initVar) (.goto (fun _ => .copy_a_1))))
  | .copy_a_1 =>
    .pop .sIn (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sTmpB (fun v => v.2.2.getD false)
          (.push .sACopyRev (fun v => v.2.2.getD false)
            (.load (fun _ => initVar) (.goto (fun _ => .copy_a_1)))))
        (.load (fun _ => initVar) (.goto (fun _ => .copy_a_2))))
  | .copy_a_2 =>
    .pop .sTmpB (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sIn (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .copy_a_2))))
        (.load (fun _ => initVar) (.goto (fun _ => .sum_outer))))
  | .sum_outer =>
    .pop .sMask (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.load (fun v => (v.2.2.getD false, false, none)) (.goto (fun _ => .sum_add)))
        (.load (fun _ => initVar) (.goto (fun _ => .drain_a))))
  | .sum_add =>
    .pop .sAcc (fun v o => (v.1, v.2.1, o))
      (.branch (fun v => v.2.2.isSome)
        (.pop .sIn (fun v oa =>
          let af := v.1
          let c := v.2.1
          let xb := v.2.2.getD false
          let ab := if af then oa.getD false else false
          let sb := xor (xor xb ab) c
          let nc := (xb && ab) || (c && xor xb ab)
          (af, nc, some sb))
          (.push .sTmpB (fun v => v.2.2.getD false)
            (.load (fun v => (v.1, v.2.1, none)) (.goto (fun _ => .sum_add)))))
        (.load (fun _ => initVar) (.goto (fun _ => .sum_rev))))
  | .sum_rev =>
    .pop .sTmpB (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sAcc (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .sum_rev))))
        (.load (fun _ => initVar) (.goto (fun _ => .sum_outer))))
  | .drain_a =>
    .pop .sIn (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.load (fun _ => initVar) (.goto (fun _ => .drain_a)))
        (.load (fun _ => initVar) (.goto (fun _ => .out_a))))
  | .out_a =>
    .pop .sACopyRev (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sOut (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .out_a))))
        (.load (fun _ => initVar) (.goto (fun _ => .rev_acc))))
  | .rev_acc =>
    .pop .sAcc (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sTmpB (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .rev_acc))))
        (.load (fun _ => initVar) (.goto (fun _ => .out_acc))))
  | .out_acc =>
    .pop .sTmpB (fun _ o => (false, false, o))
      (.branch (fun v => v.2.2.isSome)
        (.push .sOut (fun v => v.2.2.getD false)
          (.load (fun _ => initVar) (.goto (fun _ => .out_acc))))
        (.load (fun _ => initVar) (.goto (fun _ => .out_zeros))))
  | .out_zeros =>
    .pop .sD (fun _ o => (o.isSome, false, none))
      (.branch (fun v => v.1)
        (.push .sOut (fun _ => false)
          (.load (fun _ => initVar) (.goto (fun _ => .out_zeros))))
        (.load (fun _ => initVar) .halt))

private def tm : FinTM2 where
  K := K
  k₀ := .sIn
  k₁ := .sOut
  Γ := fun _ => Bool
  Λ := L
  main := .measure_rev
  σ := S
  initialState := initVar
  m := prog

private def mkStk (sIn sOut sD sDTmp sRem sMask sAcc sTmpB sACopyRev : List Bool) :
    K → List Bool
  | .sIn => sIn
  | .sOut => sOut
  | .sD => sD
  | .sDTmp => sDTmp
  | .sRem => sRem
  | .sMask => sMask
  | .sAcc => sAcc
  | .sTmpB => sTmpB
  | .sACopyRev => sACopyRev

private def mkCfg (l : Option L) (v : S)
    (sIn sOut sD sDTmp sRem sMask sAcc sTmpB sACopyRev : List Bool) :
    TM2.Cfg (fun _ : K => Bool) L S :=
  ⟨l, v, mkStk sIn sOut sD sDTmp sRem sMask sAcc sTmpB sACopyRev⟩

@[local simp] private lemma upd_sIn {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sIn l =
      mkStk l b c d e f g h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sOut {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sOut l =
      mkStk a l c d e f g h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sD {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sD l =
      mkStk a b l d e f g h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sDTmp {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sDTmp l =
      mkStk a b c l e f g h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sRem {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sRem l =
      mkStk a b c d l f g h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sMask {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sMask l =
      mkStk a b c d e l g h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sAcc {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sAcc l =
      mkStk a b c d e f l h i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sTmpB {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sTmpB l =
      mkStk a b c d e f g l i := by
  funext k; cases k <;> simp [Function.update, mkStk]

@[local simp] private lemma upd_sACopyRev {inst : DecidableEq K} (a b c d e f g h i l : List Bool) :
    @Function.update K (fun _ => List Bool) inst (mkStk a b c d e f g h i) K.sACopyRev l =
      mkStk a b c d e f g h l := by
  funext k; cases k <;> simp [Function.update, mkStk]

private def step1 {c₁ c₂ : tm.Cfg} (h : tm.step c₁ = some c₂) :
    EvalsToInTime tm.step c₁ (some c₂) 1 where
  steps := 1
  evals_in_steps := by
    change tm.step c₁ = some c₂
    exact h
  steps_le_m := le_rfl

private def chain {c₁ c₂ c₃ : tm.Cfg} {m₁ m₂ : ℕ}
    (h₁ : EvalsToInTime tm.step c₁ (some c₂) m₁)
    (h₂ : EvalsToInTime tm.step c₂ (some c₃) m₂) :
    EvalsToInTime tm.step c₁ (some c₃) (m₁ + m₂) := by
  have ht := EvalsToInTime.trans tm.step m₁ m₂ c₁ c₂ (some c₃) h₁ h₂
  exact ⟨ht.toEvalsTo, by have := ht.steps_le_m; omega⟩

private def weaken {c₁ c₂ : tm.Cfg} {m₁ m₂ : ℕ}
    (h : EvalsToInTime tm.step c₁ (some c₂) m₁) (hle : m₁ ≤ m₂) :
    EvalsToInTime tm.step c₁ (some c₂) m₂ :=
  ⟨h.toEvalsTo, le_trans h.steps_le_m hle⟩

private lemma stepAux_popNRem (lOk lFail : L) (m : ℕ) (v : S)
    (a b c d e f g h i : List Bool) :
    TM2.stepAux
      (popNRem (.load (fun _ => initVar) (.goto (fun _ => lOk)))
               (.load (fun _ => initVar) (.goto (fun _ => lFail))) m)
      v (mkStk a b c d e f g h i) =
    if m ≤ e.length then
      mkCfg (some lOk) initVar a b c d (e.drop m) f g h i
    else
      mkCfg (some lFail) initVar a b c d [] f g h i := by
  induction m generalizing v e with
  | zero =>
    simp [popNRem, TM2.stepAux, mkCfg]
  | succ m ih =>
    cases e with
    | nil =>
      simp [popNRem, TM2.stepAux, mkStk, mkCfg]
    | cons x xs =>
      simp only [popNRem, TM2.stepAux, mkStk, List.head?_cons, Option.isSome_some,
        List.tail_cons, upd_sRem, Bool.cond_true]
      rw [ih]
      simp [List.length_cons, List.drop_succ_cons]

private lemma tm_step_mkCfg (l : L) (v : S) (a b c d e f g h i : List Bool) :
    tm.step (mkCfg (some l) v a b c d e f g h i) =
      some (TM2.stepAux (Γ := fun _ : K => Bool) (prog l) v (mkStk a b c d e f g h i)) := rfl

private lemma initList_eq (x : List Bool) :
    initList tm x = mkCfg (some .measure_rev) initVar x [] [] [] [] [] [] [] [] := by
  unfold initList mkCfg
  congr 1
  funext k
  cases k <;> rfl

private lemma haltList_eq (out : List Bool) :
    haltList tm out = mkCfg none initVar [] out [] [] [] [] [] [] [] := by
  unfold haltList mkCfg
  congr 1
  funext k
  cases k <;> rfl

-- Phase 1: measure_rev and measure_restore
private def exec_measure_rev (xs accB accRem : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .measure_rev) initVar xs [] [] [] accRem [] [] accB [])
      (some (mkCfg (some .measure_restore) initVar [] [] [] []
        (List.replicate xs.length true ++ accRem) [] [] (xs.reverse ++ accB) []))
      (xs.length + 1) := by
  induction xs generalizing accB accRem with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons x xs ih =>
    have hs : tm.step (mkCfg (some .measure_rev) initVar (x :: xs) [] [] [] accRem [] [] accB []) =
        some (mkCfg (some .measure_rev) initVar xs [] [] [] (true :: accRem) [] [] (x :: accB) []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (x :: accB) (true :: accRem)
    have h1 : List.replicate xs.length true ++ (true :: accRem) =
        List.replicate (x :: xs).length true ++ accRem := by
      rw [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    have h2 : xs.reverse ++ (x :: accB) = (x :: xs).reverse ++ accB := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1, h2] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_measure_restore (xs accIn rem : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .measure_restore) initVar accIn [] [] [] rem [] [] xs [])
      (some (mkCfg (some .sqrt_check4) initVar (xs.reverse ++ accIn) [] [] [] rem [] [] [] []))
      (xs.length + 1) := by
  induction xs generalizing accIn with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons x xs ih =>
    have hs : tm.step (mkCfg (some .measure_restore) initVar accIn [] [] [] rem [] [] (x :: xs) []) =
        some (mkCfg (some .measure_restore) initVar (x :: accIn) [] [] [] rem [] [] xs []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (x :: accIn)
    have h1 : xs.reverse ++ (x :: accIn) = (x :: xs).reverse ++ accIn := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

-- Phase 2: sqrt computation
private def exec_sqrt_inc_restore (x : List Bool) (dAcc dTmp rem : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_inc_restore) initVar x [] dAcc dTmp rem [] [] [] [])
      (some (mkCfg (some .sqrt_check4) initVar x []
        (true :: List.replicate dTmp.length true ++ dAcc) [] rem [] [] [] []))
      (dTmp.length + 1) := by
  induction dTmp generalizing dAcc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b ds ih =>
    have hs : tm.step (mkCfg (some .sqrt_inc_restore) initVar x [] dAcc (b :: ds) rem [] [] [] []) =
        some (mkCfg (some .sqrt_inc_restore) initVar x [] (true :: dAcc) ds rem [] [] [] []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (true :: dAcc)
    have h1 : true :: List.replicate ds.length true ++ (true :: dAcc) =
        true :: List.replicate (b :: ds).length true ++ dAcc := by
      simp [List.length_cons, List.replicate_succ', List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_sqrt_fail_restore (x : List Bool) (dAcc dTmp : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_fail_restore) initVar x [] dAcc dTmp [] [] [] [] [])
      (some (mkCfg (some .split_mask) initVar x []
        (List.replicate dTmp.length true ++ dAcc) [] [] [] [] [] []))
      (dTmp.length + 1) := by
  induction dTmp generalizing dAcc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b ds ih =>
    have hs : tm.step (mkCfg (some .sqrt_fail_restore) initVar x [] dAcc (b :: ds) [] [] [] [] []) =
        some (mkCfg (some .sqrt_fail_restore) initVar x [] (true :: dAcc) ds [] [] [] [] []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (true :: dAcc)
    have h1 : List.replicate ds.length true ++ (true :: dAcc) =
        List.replicate (b :: ds).length true ++ dAcc := by
      simp [List.length_cons, List.replicate_succ', List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_sqrt_loop8_ok (x : List Bool) (k q : ℕ) (rem : List Bool)
    (hrem : 8 * k ≤ rem.length) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_loop8) initVar x [] (List.replicate k true) (List.replicate q true) rem [] [] [] [])
      (some (mkCfg (some .sqrt_inc_restore) initVar x [] [] (List.replicate (k + q) true) (rem.drop (8 * k)) [] [] [] []))
      (k + 1) := by
  induction k generalizing q rem with
  | zero =>
    simpa using step1 (c₁ := mkCfg (some .sqrt_loop8) initVar x [] [] (List.replicate q true) rem [] [] [] [])
      (c₂ := mkCfg (some .sqrt_inc_restore) initVar x [] [] (List.replicate q true) rem [] [] [] [])
      (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | succ k ih =>
    have h8 : 8 ≤ rem.length := by omega
    have hs : tm.step (mkCfg (some .sqrt_loop8) initVar x []
        (List.replicate (k + 1) true) (List.replicate q true) rem [] [] [] []) =
        some (mkCfg (some .sqrt_loop8) initVar x []
          (List.replicate k true) (List.replicate (q + 1) true) (rem.drop 8) [] [] [] []) := by
      rw [tm_step_mkCfg]
      simp only [prog, TM2.stepAux, mkStk, List.replicate_succ,
        List.head?_cons, Option.isSome_some, List.tail_cons, upd_sD, Bool.cond_true, upd_sDTmp]
      rw [stepAux_popNRem, if_pos h8]
    have hrest := ih (q + 1) (rem.drop 8) (by simp; omega)
    have h1 : k + (q + 1) = k + 1 + q := by omega
    have h2 : (rem.drop 8).drop (8 * k) = rem.drop (8 * (k + 1)) := by
      rw [List.drop_drop]; congr 1; omega
    rw [h1, h2] at hrest
    exact weaken (chain (step1 hs) hrest) (by omega)

private def exec_sqrt_loop8_fail (x : List Bool) (k q : ℕ) (rem : List Bool)
    (hrem : rem.length < 8 * k) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_loop8) initVar x [] (List.replicate k true) (List.replicate q true) rem [] [] [] [])
      (some (mkCfg (some .split_mask) initVar x [] (List.replicate (k + q) true) [] [] [] [] [] []))
      (2 * k + q + 2) := by
  induction k generalizing q rem with
  | zero => omega
  | succ k ih =>
    by_cases h8 : 8 ≤ rem.length
    · have hs : tm.step (mkCfg (some .sqrt_loop8) initVar x []
          (List.replicate (k + 1) true) (List.replicate q true) rem [] [] [] []) =
          some (mkCfg (some .sqrt_loop8) initVar x []
            (List.replicate k true) (List.replicate (q + 1) true) (rem.drop 8) [] [] [] []) := by
        rw [tm_step_mkCfg]
        simp only [prog, TM2.stepAux, mkStk, List.replicate_succ,
          List.head?_cons, Option.isSome_some, List.tail_cons, upd_sD, Bool.cond_true, upd_sDTmp]
        rw [stepAux_popNRem, if_pos h8]
      have hrest := ih (q + 1) (rem.drop 8) (by simp; omega)
      have h1 : k + (q + 1) = k + 1 + q := by omega
      rw [h1] at hrest
      exact weaken (chain (step1 hs) hrest) (by omega)
    · have hs : tm.step (mkCfg (some .sqrt_loop8) initVar x []
          (List.replicate (k + 1) true) (List.replicate q true) rem [] [] [] []) =
          some (mkCfg (some .sqrt_fail_restore) initVar x []
            (List.replicate k true) (List.replicate (q + 1) true) [] [] [] [] []) := by
        rw [tm_step_mkCfg]
        simp only [prog, TM2.stepAux, mkStk, List.replicate_succ,
          List.head?_cons, Option.isSome_some, List.tail_cons, upd_sD, Bool.cond_true, upd_sDTmp]
        rw [stepAux_popNRem, if_neg h8]
      have hrest := exec_sqrt_fail_restore x (List.replicate k true) (List.replicate (q + 1) true)
      have h1 : List.replicate (List.replicate (q + 1) true).length true ++ List.replicate k true =
          List.replicate (k + 1 + q) true := by
        rw [List.length_replicate, ← List.replicate_add]; congr 1; omega
      rw [h1] at hrest
      exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_sqrt_iter_ok (x : List Bool) (k : ℕ) (rem : List Bool)
    (hrem : 8 * k + 4 ≤ rem.length) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_check4) initVar x [] (List.replicate k true) [] rem [] [] [] [])
      (some (mkCfg (some .sqrt_check4) initVar x [] (List.replicate (k + 1) true) []
        (rem.drop (8 * k + 4)) [] [] [] []))
      (2 * k + 3) := by
  have h4 : 4 ≤ rem.length := by omega
  have hs : tm.step (mkCfg (some .sqrt_check4) initVar x [] (List.replicate k true) [] rem [] [] [] []) =
      some (mkCfg (some .sqrt_loop8) initVar x [] (List.replicate k true) [] (rem.drop 4) [] [] [] []) := by
    rw [tm_step_mkCfg]
    simp only [prog]
    rw [stepAux_popNRem, if_pos h4]
  have hloop := exec_sqrt_loop8_ok x k 0 (rem.drop 4) (by simp; omega)
  have hrest := exec_sqrt_inc_restore x [] (List.replicate (k + 0) true) ((rem.drop 4).drop (8 * k))
  have h1 : true :: List.replicate (List.replicate (k + 0) true).length true ++ [] =
      List.replicate (k + 1) true := by
    simp [List.replicate_succ]
  have h2 : (rem.drop 4).drop (8 * k) = rem.drop (8 * k + 4) := by
    rw [List.drop_drop]; congr 1; omega
  have hall := chain (step1 hs) (chain hloop hrest)
  rw [h1, h2] at hall
  exact weaken hall (by simp; omega)

private def exec_sqrt_loop_to (x : List Bool) (d : ℕ) (rem : List Bool)
    (hrem : 4 * d * d ≤ rem.length) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_check4) initVar x [] [] [] rem [] [] [] [])
      (some (mkCfg (some .sqrt_check4) initVar x [] (List.replicate d true) []
        (rem.drop (4 * d * d)) [] [] [] []))
      (d * d + 2 * d) := by
  induction d with
  | zero =>
    simpa using EvalsToInTime.refl tm.step (mkCfg (some .sqrt_check4) initVar x [] [] [] rem [] [] [] [])
  | succ d ih =>
    have hpre : 4 * d * d ≤ rem.length := by nlinarith
    have h1 := ih hpre
    have hrem2 : 8 * d + 4 ≤ (rem.drop (4 * d * d)).length := by
      simp only [List.length_drop]
      have hle : 4 * d * d + (8 * d + 4) ≤ rem.length := by nlinarith
      omega
    have h2 := exec_sqrt_iter_ok x d (rem.drop (4 * d * d)) hrem2
    have hdrop : (rem.drop (4 * d * d)).drop (8 * d + 4) = rem.drop (4 * (d + 1) * (d + 1)) := by
      rw [List.drop_drop]; congr 1; ring
    rw [hdrop] at h2
    exact weaken (chain h1 h2) (by nlinarith)

private def exec_sqrt_finish (x : List Bool) (d : ℕ) (rem : List Bool)
    (hrem : rem.length < 8 * d + 4) :
    EvalsToInTime tm.step
      (mkCfg (some .sqrt_check4) initVar x [] (List.replicate d true) [] rem [] [] [] [])
      (some (mkCfg (some .split_mask) initVar x [] (List.replicate d true) [] [] [] [] [] []))
      (2 * d + 3) := by
  by_cases h4 : 4 ≤ rem.length
  · have hs : tm.step (mkCfg (some .sqrt_check4) initVar x [] (List.replicate d true) [] rem [] [] [] []) =
        some (mkCfg (some .sqrt_loop8) initVar x [] (List.replicate d true) [] (rem.drop 4) [] [] [] []) := by
      rw [tm_step_mkCfg]
      simp only [prog]
      rw [stepAux_popNRem, if_pos h4]
    have hfail := exec_sqrt_loop8_fail x d 0 (rem.drop 4) (by simp; omega)
    simpa using weaken (chain (step1 hs) hfail) (by omega)
  · have hs : tm.step (mkCfg (some .sqrt_check4) initVar x [] (List.replicate d true) [] rem [] [] [] []) =
        some (mkCfg (some .split_mask) initVar x [] (List.replicate d true) [] [] [] [] [] []) := by
      rw [tm_step_mkCfg]
      simp only [prog]
      rw [stepAux_popNRem, if_neg h4]
    exact weaken (step1 hs) (by omega)

-- Phase 3: split_mask, split_restore_d, rev_mask, copy_a_1, copy_a_2
private def exec_split_mask (k : ℕ) (xs dTmp acc tmpB : List Bool) (hxs : 2 * k ≤ xs.length) :
    EvalsToInTime tm.step
      (mkCfg (some .split_mask) initVar xs [] (List.replicate k true) dTmp [] [] acc tmpB [])
      (some (mkCfg (some .split_restore_d) initVar (xs.drop (2 * k)) [] []
        (List.replicate k true ++ dTmp) [] [] (List.replicate k false ++ acc)
        ((xs.take (2 * k)).reverse ++ tmpB) []))
      (k + 1) := by
  induction k generalizing xs dTmp acc tmpB with
  | zero =>
    simpa using step1 (c₁ := mkCfg (some .split_mask) initVar xs [] [] dTmp [] [] acc tmpB [])
      (c₂ := mkCfg (some .split_restore_d) initVar xs [] [] dTmp [] [] acc tmpB [])
      (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | succ k ih =>
    rcases xs with _ | ⟨b0, _ | ⟨b1, rest⟩⟩
    · simp at hxs
    · simp at hxs; omega
    · have hs : tm.step (mkCfg (some .split_mask) initVar (b0 :: b1 :: rest) []
          (List.replicate (k + 1) true) dTmp [] [] acc tmpB []) =
          some (mkCfg (some .split_mask) initVar rest []
            (List.replicate k true) (true :: dTmp) [] [] (false :: acc) (b1 :: b0 :: tmpB) []) := by
        rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk, List.replicate_succ]; rfl
      have hrest := ih rest (true :: dTmp) (false :: acc) (b1 :: b0 :: tmpB) (by simp at hxs; omega)
      have h1 : rest.drop (2 * k) = (b0 :: b1 :: rest).drop (2 * (k + 1)) := by
        simp [Nat.mul_add, List.drop_succ_cons]
      have h2 : List.replicate k true ++ (true :: dTmp) = List.replicate (k + 1) true ++ dTmp := by
        simp [List.replicate_succ', List.append_assoc]
      have h3 : List.replicate k false ++ (false :: acc) = List.replicate (k + 1) false ++ acc := by
        simp [List.replicate_succ', List.append_assoc]
      have h4 : (rest.take (2 * k)).reverse ++ (b1 :: b0 :: tmpB) =
          ((b0 :: b1 :: rest).take (2 * (k + 1))).reverse ++ tmpB := by
        have ht : (b0 :: b1 :: rest).take (2 * (k + 1)) = b0 :: b1 :: rest.take (2 * k) := by
          simp [Nat.mul_add]
        rw [ht]
        simp [List.reverse_cons, List.append_assoc]
      rw [h1, h2, h3, h4] at hrest
      exact weaken (chain (step1 hs) hrest) (by omega)

private def exec_split_restore_d (a dAcc dTmp acc tmpB : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .split_restore_d) initVar a [] dAcc dTmp [] [] acc tmpB [])
      (some (mkCfg (some .rev_mask) initVar a []
        (List.replicate dTmp.length true ++ dAcc) [] [] [] acc tmpB []))
      (dTmp.length + 1) := by
  induction dTmp generalizing dAcc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b ds ih =>
    have hs : tm.step (mkCfg (some .split_restore_d) initVar a [] dAcc (b :: ds) [] [] acc tmpB []) =
        some (mkCfg (some .split_restore_d) initVar a [] (true :: dAcc) ds [] [] acc tmpB []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (true :: dAcc)
    have h1 : List.replicate ds.length true ++ (true :: dAcc) =
        List.replicate (b :: ds).length true ++ dAcc := by
      simp [List.length_cons, List.replicate_succ', List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_rev_mask (a dStk maskAcc acc tmpB : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .rev_mask) initVar a [] dStk [] [] maskAcc acc tmpB [])
      (some (mkCfg (some .copy_a_1) initVar a [] dStk [] [] (tmpB.reverse ++ maskAcc) acc [] []))
      (tmpB.length + 1) := by
  induction tmpB generalizing maskAcc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .rev_mask) initVar a [] dStk [] [] maskAcc acc (b :: bs) []) =
        some (mkCfg (some .rev_mask) initVar a [] dStk [] [] (b :: maskAcc) acc bs []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: maskAcc)
    have h1 : bs.reverse ++ (b :: maskAcc) = (b :: bs).reverse ++ maskAcc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_copy_a_1 (a dStk mask acc tmpB aCopyRev : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .copy_a_1) initVar a [] dStk [] [] mask acc tmpB aCopyRev)
      (some (mkCfg (some .copy_a_2) initVar [] [] dStk [] [] mask acc
        (a.reverse ++ tmpB) (a.reverse ++ aCopyRev)))
      (a.length + 1) := by
  induction a generalizing tmpB aCopyRev with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .copy_a_1) initVar (b :: bs) [] dStk [] [] mask acc tmpB aCopyRev) =
        some (mkCfg (some .copy_a_1) initVar bs [] dStk [] [] mask acc (b :: tmpB) (b :: aCopyRev)) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: tmpB) (b :: aCopyRev)
    have h1 : bs.reverse ++ (b :: tmpB) = (b :: bs).reverse ++ tmpB := by
      simp [List.reverse_cons, List.append_assoc]
    have h2 : bs.reverse ++ (b :: aCopyRev) = (b :: bs).reverse ++ aCopyRev := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1, h2] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_copy_a_2 (aAcc dStk mask acc tmpB aCopyRev : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .copy_a_2) initVar aAcc [] dStk [] [] mask acc tmpB aCopyRev)
      (some (mkCfg (some .sum_outer) initVar (tmpB.reverse ++ aAcc) [] dStk [] [] mask acc [] aCopyRev))
      (tmpB.length + 1) := by
  induction tmpB generalizing aAcc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .copy_a_2) initVar aAcc [] dStk [] [] mask acc (b :: bs) aCopyRev) =
        some (mkCfg (some .copy_a_2) initVar (b :: aAcc) [] dStk [] [] mask acc bs aCopyRev) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: aAcc)
    have h1 : bs.reverse ++ (b :: aAcc) = (b :: bs).reverse ++ aAcc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

-- Phase 4: sum_outer, sum_add, sum_rev
private def exec_sum_add (af : Bool) (aRem dStk mask acc tmpB aCopyRev : List Bool) (c : Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .sum_add) (af, c, none) aRem [] dStk [] [] mask acc tmpB aCopyRev)
      (some (mkCfg (some .sum_rev) initVar (aRem.drop acc.length) [] dStk [] [] mask []
        ((addBits af acc aRem c).reverse ++ tmpB) aCopyRev))
      (acc.length + 1) := by
  induction acc generalizing aRem tmpB c with
  | nil =>
    simpa [addBits] using
      step1 (c₁ := mkCfg (some .sum_add) (af, c, none) aRem [] dStk [] [] mask [] tmpB aCopyRev)
        (c₂ := mkCfg (some .sum_rev) initVar aRem [] dStk [] [] mask [] tmpB aCopyRev)
        (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons xb xs ih =>
    let ab := if af then aRem.head?.getD false else false
    let sb := xor (xor xb ab) c
    let nc := (xb && ab) || (c && xor xb ab)
    have hs : tm.step (mkCfg (some .sum_add) (af, c, none) aRem [] dStk [] [] mask (xb :: xs) tmpB aCopyRev) =
        some (mkCfg (some .sum_add) (af, nc, none) aRem.tail [] dStk [] [] mask xs (sb :: tmpB) aCopyRev) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk, ab, sb, nc]; rfl
    have hrest := ih aRem.tail (sb :: tmpB) nc
    have h1 : aRem.tail.drop xs.length = aRem.drop (xb :: xs).length := by
      cases aRem <;> simp
    have h2 : (addBits af xs aRem.tail nc).reverse ++ (sb :: tmpB) =
        (addBits af (xb :: xs) aRem c).reverse ++ tmpB := by
      simp [addBits, List.reverse_cons, List.append_assoc, ab, sb, nc]
    rw [h1, h2] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_sum_rev (aRem dStk mask acc tmpB aCopyRev : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .sum_rev) initVar aRem [] dStk [] [] mask acc tmpB aCopyRev)
      (some (mkCfg (some .sum_outer) initVar aRem [] dStk [] [] mask (tmpB.reverse ++ acc) [] aCopyRev))
      (tmpB.length + 1) := by
  induction tmpB generalizing acc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .sum_rev) initVar aRem [] dStk [] [] mask acc (b :: bs) aCopyRev) =
        some (mkCfg (some .sum_rev) initVar aRem [] dStk [] [] mask (b :: acc) bs aCopyRev) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: acc)
    have h1 : bs.reverse ++ (b :: acc) = (b :: bs).reverse ++ acc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def foldSum (d : ℕ) : List Bool → List Bool → List Bool → List Bool
  | [], _, acc => acc
  | m :: ms, aRem, acc => foldSum d ms (aRem.drop d) (addBits m acc aRem false)

private lemma length_foldSum (d : ℕ) (ms aRem acc : List Bool) (hacc : acc.length = d) :
    (foldSum d ms aRem acc).length = d := by
  induction ms generalizing aRem acc with
  | nil => exact hacc
  | cons m ms ih =>
    exact ih (aRem.drop d) (addBits m acc aRem false) (by rw [length_addBits, hacc])

private lemma bitsToNat_foldSum (d : ℕ) (a mask acc : List Bool) (i : ℕ)
    (hacc : acc.length = d) :
    bitsToNat (foldSum d (mask.drop i) (a.drop (i * d)) acc) =
      (bitsToNat acc +
        ∑ k ∈ Finset.range (mask.length - i),
          ((mask[i + k]?.getD false).toNat *
            ∑ j ∈ Finset.range d, (a[(i + k) * d + j]?.getD false).toNat * 2 ^ j)) % 2 ^ d := by
  generalize hm : mask.length - i = r
  induction r generalizing i acc with
  | zero =>
    have hle : mask.length ≤ i := by omega
    rw [List.drop_eq_nil_of_le hle]
    simp only [foldSum, Finset.range_zero, Finset.sum_empty, add_zero]
    exact (Nat.mod_eq_of_lt (hacc ▸ bitsToNat_lt acc)).symm
  | succ r ih =>
    have hi : i < mask.length := by omega
    have hdrop : mask.drop i = mask[i] :: mask.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop, foldSum]
    have hdrop_a : (a.drop (i * d)).drop d = a.drop ((i + 1) * d) := by
      rw [List.drop_drop]; congr 1; ring
    rw [hdrop_a]
    have hacc' : (addBits mask[i] acc (a.drop (i * d)) false).length = d := by
      rw [length_addBits, hacc]
    rw [ih (addBits mask[i] acc (a.drop (i * d)) false) (i + 1) hacc' (by omega)]
    have hmod_step :
        bitsToNat (addBits mask[i] acc (a.drop (i * d)) false) % 2 ^ d =
          (bitsToNat acc + mask[i].toNat * blockVal (a.drop (i * d)) d) % 2 ^ d := by
      have h := bitsToNat_addBits_mod mask[i] acc (a.drop (i * d)) false
      rw [hacc] at h
      rw [h]
      cases mask[i] <;> simp
    have hmod_step' :
        bitsToNat (addBits mask[i] acc (a.drop (i * d)) false) =
          (bitsToNat acc + mask[i].toNat * blockVal (a.drop (i * d)) d) % 2 ^ d := by
      have hlt := bitsToNat_lt (addBits mask[i] acc (a.drop (i * d)) false)
      rw [hacc'] at hlt
      rw [← Nat.mod_eq_of_lt hlt, hmod_step]
    rw [hmod_step', Nat.mod_add_mod, Finset.sum_range_succ']
    congr 1
    have hterm : mask[i].toNat * blockVal (a.drop (i * d)) d =
        (mask[i + 0]?.getD false).toNat *
          ∑ j ∈ Finset.range d, (a[(i + 0) * d + j]?.getD false).toNat * 2 ^ j := by
      rw [add_zero, List.getElem?_eq_getElem hi, Option.getD_some, blockVal_drop]
    have hsum :
        (∑ k ∈ Finset.range r,
          (mask[i + 1 + k]?.getD false).toNat *
            ∑ j ∈ Finset.range d, (a[(i + 1 + k) * d + j]?.getD false).toNat * 2 ^ j) =
        (∑ k ∈ Finset.range r,
          (mask[i + (k + 1)]?.getD false).toNat *
            ∑ j ∈ Finset.range d, (a[(i + (k + 1)) * d + j]?.getD false).toNat * 2 ^ j) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx]
    rw [hterm, hsum]
    ring

private def exec_sum_loop (d : ℕ) (aRem dStk mask acc aCopyRev : List Bool) (hacc : acc.length = d) :
    EvalsToInTime tm.step
      (mkCfg (some .sum_outer) initVar aRem [] dStk [] [] mask acc [] aCopyRev)
      (some (mkCfg (some .drain_a) initVar (aRem.drop (mask.length * d)) [] dStk [] [] []
        (foldSum d mask aRem acc) [] aCopyRev))
      (mask.length * (2 * d + 3) + 1) := by
  induction mask generalizing aRem acc with
  | nil =>
    simpa [foldSum] using
      step1 (c₁ := mkCfg (some .sum_outer) initVar aRem [] dStk [] [] [] acc [] aCopyRev)
        (c₂ := mkCfg (some .drain_a) initVar aRem [] dStk [] [] [] acc [] aCopyRev)
        (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons m ms ih =>
    have hs : tm.step (mkCfg (some .sum_outer) initVar aRem [] dStk [] [] (m :: ms) acc [] aCopyRev) =
        some (mkCfg (some .sum_add) (m, false, none) aRem [] dStk [] [] ms acc [] aCopyRev) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hadd := exec_sum_add m aRem dStk ms acc [] aCopyRev false
    rw [hacc, List.append_nil] at hadd
    have hrev := exec_sum_rev (aRem.drop d) dStk ms [] (addBits m acc aRem false).reverse aCopyRev
    rw [List.reverse_reverse, List.append_nil, List.length_reverse, length_addBits, hacc] at hrev
    have hacc' : (addBits m acc aRem false).length = d := by rw [length_addBits, hacc]
    have hrest := ih (aRem.drop d) (addBits m acc aRem false) hacc'
    have hdrop : (aRem.drop d).drop (ms.length * d) = aRem.drop ((m :: ms).length * d) := by
      rw [List.drop_drop, List.length_cons]
      congr 1
      ring
    rw [hdrop] at hrest
    exact weaken (chain (step1 hs) (chain hadd (chain hrev hrest))) (by simp [Nat.succ_mul]; omega)

-- Phase 5: drain_a, out_a, rev_acc, out_acc, out_zeros
private def exec_drain_a (aRem dStk acc aCopyRev : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .drain_a) initVar aRem [] dStk [] [] [] acc [] aCopyRev)
      (some (mkCfg (some .out_a) initVar [] [] dStk [] [] [] acc [] aCopyRev))
      (aRem.length + 1) := by
  induction aRem with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .drain_a) initVar (b :: bs) [] dStk [] [] [] acc [] aCopyRev) =
        some (mkCfg (some .drain_a) initVar bs [] dStk [] [] [] acc [] aCopyRev) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    exact weaken (chain (step1 hs) ih) (by simp; omega)

private def exec_out_a (outAcc dStk acc aCopyRev : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .out_a) initVar [] outAcc dStk [] [] [] acc [] aCopyRev)
      (some (mkCfg (some .rev_acc) initVar [] (aCopyRev.reverse ++ outAcc) dStk [] [] [] acc [] []))
      (aCopyRev.length + 1) := by
  induction aCopyRev generalizing outAcc with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .out_a) initVar [] outAcc dStk [] [] [] acc [] (b :: bs)) =
        some (mkCfg (some .out_a) initVar [] (b :: outAcc) dStk [] [] [] acc [] bs) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: outAcc)
    have h1 : bs.reverse ++ (b :: outAcc) = (b :: bs).reverse ++ outAcc := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_rev_acc (out dStk acc tmpB : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .rev_acc) initVar [] out dStk [] [] [] acc tmpB [])
      (some (mkCfg (some .out_acc) initVar [] out dStk [] [] [] [] (acc.reverse ++ tmpB) []))
      (acc.length + 1) := by
  induction acc generalizing tmpB with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .rev_acc) initVar [] out dStk [] [] [] (b :: bs) tmpB []) =
        some (mkCfg (some .rev_acc) initVar [] out dStk [] [] [] bs (b :: tmpB) []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: tmpB)
    have h1 : bs.reverse ++ (b :: tmpB) = (b :: bs).reverse ++ tmpB := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_out_acc (out dStk tmpB : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .out_acc) initVar [] out dStk [] [] [] [] tmpB [])
      (some (mkCfg (some .out_zeros) initVar [] (tmpB.reverse ++ out) dStk [] [] [] [] [] []))
      (tmpB.length + 1) := by
  induction tmpB generalizing out with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b bs ih =>
    have hs : tm.step (mkCfg (some .out_acc) initVar [] out dStk [] [] [] [] (b :: bs) []) =
        some (mkCfg (some .out_acc) initVar [] (b :: out) dStk [] [] [] [] bs []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (b :: out)
    have h1 : bs.reverse ++ (b :: out) = (b :: bs).reverse ++ out := by
      simp [List.reverse_cons, List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

private def exec_out_zeros (out dStk : List Bool) :
    EvalsToInTime tm.step
      (mkCfg (some .out_zeros) initVar [] out dStk [] [] [] [] [] [])
      (some (mkCfg none initVar [] (List.replicate dStk.length false ++ out) [] [] [] [] [] [] []))
      (dStk.length + 1) := by
  induction dStk generalizing out with
  | nil =>
    exact step1 (by rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl)
  | cons b ds ih =>
    have hs : tm.step (mkCfg (some .out_zeros) initVar [] out (b :: ds) [] [] [] [] [] []) =
        some (mkCfg (some .out_zeros) initVar [] (false :: out) ds [] [] [] [] [] []) := by
      rw [tm_step_mkCfg]; simp [prog, TM2.stepAux, mkCfg, mkStk]; rfl
    have hrest := ih (false :: out)
    have h1 : List.replicate ds.length false ++ (false :: out) =
        List.replicate (b :: ds).length false ++ out := by
      simp [List.length_cons, List.replicate_succ', List.append_assoc]
    rw [h1] at hrest
    exact weaken (chain (step1 hs) hrest) (by simp; omega)

-- Full end-to-end execution
private def scoreFn (d : ℕ) (a mask : List Bool) : ℕ :=
  ∑ i ∈ Finset.range (2 * d), (mask[i]?.getD false).toNat *
    ∑ j ∈ Finset.range d, (a[i * d + j]?.getD false).toNat * 2 ^ j

private def targetFn (x : List Bool) : List Bool :=
  let d := x.length.sqrt / 2
  let a := x.drop (2 * d)
  let s := scoreFn d a (x.take (2 * d))
  List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a

private noncomputable def timePoly : Polynomial ℕ :=
  Polynomial.C 30 * Polynomial.X + Polynomial.C 30

private noncomputable def exec_full (x : List Bool) :
    TM2OutputsInTime tm x (some (targetFn x)) (timePoly.eval x.length) := by
  let n := x.length
  let d := n.sqrt / 2
  let mask := x.take (2 * d)
  let a := x.drop (2 * d)
  have hsqrt := (sqrt_div_two_iff n d).mp rfl
  have h4d2 : 4 * d * d ≤ n := hsqrt.1
  have h4d2_lt : n < 4 * (d + 1) * (d + 1) := hsqrt.2
  have h2d : 2 * d ≤ n := width_le_len n
  have hd_le_n : d ≤ n := by omega
  have hmask_len : mask.length = 2 * d := by
    simp only [mask, List.length_take]
    exact Nat.min_eq_left h2d
  have ha_len : a.length ≤ n := by
    simp only [a, List.length_drop, n]
    omega
  -- Phase 1
  have p1a := exec_measure_rev x [] []
  rw [List.append_nil, List.append_nil] at p1a
  have p1b := exec_measure_restore x.reverse [] (List.replicate n true)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at p1b
  -- Phase 2
  have p2a := exec_sqrt_loop_to x d (List.replicate n true) (by simpa [n] using h4d2)
  have hrem_lt : n - 4 * d * d < 8 * d + 4 := by
    have hlt : n < 4 * d * d + 8 * d + 4 := by nlinarith
    omega
  have p2b := exec_sqrt_finish x d ((List.replicate n true).drop (4 * d * d))
    (by simp only [List.length_drop, List.length_replicate]; exact hrem_lt)
  -- Phase 3
  have p3a := exec_split_mask d x [] [] [] h2d
  rw [List.append_nil, List.append_nil, List.append_nil] at p3a
  have p3b := exec_split_restore_d a [] (List.replicate d true) (List.replicate d false) mask.reverse
  rw [List.length_replicate, List.append_nil] at p3b
  have p3c := exec_rev_mask a (List.replicate d true) [] (List.replicate d false) mask.reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at p3c
  have p3d := exec_copy_a_1 a (List.replicate d true) mask (List.replicate d false) [] []
  rw [List.append_nil] at p3d
  have p3e := exec_copy_a_2 [] (List.replicate d true) mask (List.replicate d false) a.reverse a.reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at p3e
  -- Phase 4
  have p4 := exec_sum_loop d a (List.replicate d true) mask (List.replicate d false) a.reverse
    (List.length_replicate)
  let accFin := foldSum d mask a (List.replicate d false)
  have haccFin_len : accFin.length = d := length_foldSum d mask a (List.replicate d false) (List.length_replicate)
  have haccFin_val : bitsToNat accFin = scoreFn d a mask % 2 ^ d := by
    have hb := bitsToNat_foldSum d a mask (List.replicate d false) 0 (List.length_replicate)
    simp only [List.drop_zero, zero_mul, Nat.sub_zero, bitsToNat_replicate_false, zero_add] at hb
    rw [hmask_len] at hb
    exact hb
  have haccFin_eq : accFin = List.ofFn (fun j : Fin d => (scoreFn d a mask).testBit j.val) :=
    list_eq_ofFn_testBit d accFin (scoreFn d a mask) haccFin_len haccFin_val
  -- Phase 5
  have p5a := exec_drain_a (a.drop (mask.length * d)) (List.replicate d true) accFin a.reverse
  have p5b := exec_out_a [] (List.replicate d true) accFin a.reverse
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at p5b
  have p5c := exec_rev_acc a (List.replicate d true) accFin []
  rw [List.append_nil] at p5c
  have p5d := exec_out_acc a (List.replicate d true) accFin.reverse
  rw [List.reverse_reverse, List.length_reverse] at p5d
  have p5e := exec_out_zeros (accFin ++ a) (List.replicate d true)
  rw [List.length_replicate] at p5e
  -- Chain everything together
  have hall :=
    chain p1a (chain p1b (chain p2a (chain p2b (chain p3a (chain p3b (chain p3c
      (chain p3d (chain p3e (chain p4 (chain p5a (chain p5b (chain p5c (chain p5d p5e)))))))))))))
  have hout_eq : List.replicate d false ++ (accFin ++ a) = targetFn x := by
    simp only [targetFn, ← List.append_assoc, haccFin_eq, d, a, mask, n]
  rw [← initList_eq x, hout_eq, ← haltList_eq (targetFn x)] at hall
  refine weaken hall ?_
  have hbound : (a.drop (2 * d * d)).length ≤ n := by
    simp only [List.length_drop]
    omega
  have hd2_le : d * d ≤ n := by nlinarith
  have h4d2_le : 2 * d * (2 * d + 3) ≤ n + 6 * d := by nlinarith
  have hn : x.length = n := rfl
  simp only [timePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, hmask_len, haccFin_len, hn]
  omega

private noncomputable def polyTimeEval : TM2ComputableInPolyTime id id targetFn where
  tm := tm
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := timePoly
  outputsFun x := by
    have h1 : List.map (Equiv.refl Bool).invFun (id x) = x := List.map_id x
    have h2 : List.map (Equiv.refl Bool).invFun (id (targetFn x)) = targetFn x :=
      List.map_id (targetFn x)
    exact h1.symm ▸ h2.symm ▸ exec_full x

end Machine

theorem h1_proof :
    let score := fun (d : ℕ) (a mask : List Bool) =>
      ∑ i ∈ Finset.range (2*d), (mask[i]?.getD false).toNat *
        ∑ j ∈ Finset.range d, (a[i*d+j]?.getD false).toNat * 2^j
    Nonempty (TM2ComputableInPolyTime id id (fun x : List Bool =>
      let d := x.length.sqrt / 2
      let a := x.drop (2*d)
      let s := score d a (x.take (2*d))
      List.replicate d false ++ List.ofFn (fun j : Fin d => s.testBit j.val) ++ a)) :=
  ⟨polyTimeEval⟩

end OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.H1 :=
  OMA.P_ComplexityTheory_P_ne_NP_R4_H1_R4_H1.h1_proof
