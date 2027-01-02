import OMAReductions.R_mo_168099_R2

-- Step mo-168099.R2.H1: hypothesis H1 of reduction mo-168099.R2
-- Credit: @CainMinami
-- Construction inspired by @mahdip72 (PR #260662)

namespace OMA.Mo168099H1

open OMA.S_mo_168099

-- =========================================================================
-- Section 1: Pure-Nat SIMD operations (evaluated via GMP in Lean 4 kernel)
-- =========================================================================

def joinNat (bits lo hi : Nat) : Nat := Nat.lor lo (Nat.shiftLeft hi bits)

def packListAux : Nat → List Nat → List Nat
  | _, [] => []
  | _, [x] => [x]
  | b, x :: y :: rest => joinNat b x y :: packListAux b rest

def packTree : Nat → Nat → List Nat → Nat
  | 0, _, xs => xs.headD 0
  | k + 1, b, xs => packTree k (Nat.mul 2 b) (packListAux b xs)

def repStep (stride : Nat) : Nat → Nat → Nat
  | 0, pat => pat
  | k + 1, pat =>
    let x := repStep stride k pat
    Nat.lor x (Nat.shiftLeft x (Nat.mul stride (Nat.pow 2 k)))

def rep32Pow (k pat : Nat) : Nat := repStep 32 k pat

def expandStep (w k j : Nat) (X : Nat) : Nat :=
  let powJ := Nat.pow 2 j
  let halfW := Nat.mul w powJ
  let pat := Nat.sub (Nat.shiftLeft 1 halfW) 1
  let blockStride := Nat.mul 64 powJ
  let blocks := Nat.sub k (Nat.add j 1)
  let loMask := repStep blockStride blocks pat
  let hiMask := Nat.shiftLeft loMask halfW
  let lo := Nat.land X loMask
  let hi := Nat.land X hiMask
  Nat.lor lo (Nat.shiftLeft hi (Nat.mul (Nat.sub 32 w) powJ))

def expandLoop (w k : Nat) : Nat → Nat → Nat
  | 0, X => X
  | j + 1, X => expandLoop w k j (expandStep w k j X)

def expandTo32 (w k X : Nat) : Nat := expandLoop w k k X

def mux32 (allF m A B : Nat) : Nat :=
  Nat.lor (Nat.land A m) (Nat.land B (Nat.xor allF m))

def pow2Step (all1 allF b sh bitPos R : Nat) : Nat :=
  let m := Nat.mul (Nat.land (Nat.shiftRight bitPos b) all1) 0xFFFFFFFF
  mux32 allF m (Nat.shiftLeft R sh) R

def pow2Lane (k bitPos : Nat) : Nat :=
  let all1 := rep32Pow k 1
  let allF := rep32Pow k 0xFFFFFFFF
  let R0 := all1
  let R1 := pow2Step all1 allF 0 1 bitPos R0
  let R2 := pow2Step all1 allF 1 2 bitPos R1
  let R3 := pow2Step all1 allF 2 4 bitPos R2
  let R4 := pow2Step all1 allF 3 8 bitPos R3
  pow2Step all1 allF 4 16 bitPos R4

def unpackLeafLoop (all1 allF all255 P : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, out, _ => out
  | n + 1, b, out, rem =>
    let pZero := Nat.xor all1 (Nat.land (Nat.shiftRight P b) all1)
    let take := Nat.land pZero (Nat.land rem all1)
    let out' := Nat.lor out (Nat.shiftLeft take b)
    let m := Nat.mul pZero 0xFFFFFFFF
    let rem' := mux32 allF m (Nat.land (Nat.shiftRight rem 1) all255) rem
    unpackLeafLoop all1 allF all255 P n (Nat.add b 1) out' rem'

def unpackLeafDelta (n k P zmask : Nat) : Nat :=
  let all1 := rep32Pow k 1
  let allF := rep32Pow k 0xFFFFFFFF
  let all255 := rep32Pow k 0xFF
  unpackLeafLoop all1 allF all255 P n 0 0 zmask

def simdPermBit (all1 src dst X : Nat) : Nat :=
  Nat.shiftLeft (Nat.land (Nat.shiftRight X src) all1) dst

def simdPermLoop (all1 : Nat) (p : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | i + 1, X => Nat.lor (simdPermLoop all1 p i X) (simdPermBit all1 i (p i) X)

def simdPerm (n k : Nat) (p : Nat → Nat) (X : Nat) : Nat :=
  simdPermLoop (rep32Pow k 1) p n X

def applyG4 (n k : Nat) (perm : Nat → Nat → Nat) (Gvec X : Nat) : Nat :=
  let all1 := rep32Pow k 1
  let allF := rep32Pow k 0xFFFFFFFF
  let step := fun (b gen : Nat) (acc : Nat) =>
    let m := Nat.mul (Nat.land (Nat.shiftRight Gvec b) all1) 0xFFFFFFFF
    mux32 allF m (simdPermLoop all1 (perm gen) n acc) acc
  step 0 1 (step 1 2 (step 2 4 (step 3 8 X)))

def dupHalf (k V : Nat) : Nat :=
  Nat.lor V (Nat.shiftLeft V (Nat.mul 32 (Nat.pow 2 (Nat.sub k 1))))

def simdLtErr (k A B : Nat) : Nat :=
  let allG := rep32Pow k 0x07FFFFFF
  let allS := rep32Pow k 0x08000000
  Nat.xor (Nat.land (Nat.sub (Nat.add B allG) A) allS) allS

def checkCanonErr (n k : Nat) (perm : Nat → Nat → Nat) (Q : Nat) : Nat → Nat
  | 0 => 0
  | g + 1 =>
    Nat.lor (simdLtErr k Q (simdPerm n k (perm (Nat.add g 1)) Q))
            (checkCanonErr n k perm Q g)

def strideMaskAux (s pat : Nat) : Nat → Nat
  | 0 => pat
  | j + 1 =>
    let x := strideMaskAux s pat j
    if Nat.beq j s then x
    else Nat.lor x (Nat.shiftLeft x (Nat.mul 32 (Nat.pow 2 j)))

def dirMaskAux (stage1 s : Nat) : Nat → Nat
  | 0 => 1
  | j + 1 =>
    let x := dirMaskAux stage1 s j
    if Nat.beq j s then x
    else if Nat.beq j stage1 then Nat.shiftLeft x (Nat.mul 32 (Nat.pow 2 j))
    else Nat.lor x (Nat.shiftLeft x (Nat.mul 32 (Nat.pow 2 j)))

def dirMask (k stage s : Nat) : Nat :=
  if Nat.ble k (Nat.add stage 1) then 0
  else dirMaskAux (Nat.add stage 1) s k

def bitonicStep (k stage s allG : Nat) (X : Nat) : Nat :=
  let d := Nat.mul 32 (Nat.pow 2 s)
  let loM := strideMaskAux s 0x07FFFFFF k
  let lo1 := strideMaskAux s 1 k
  let dir := dirMask k stage s
  let A := Nat.land X loM
  let B := Nat.land (Nat.shiftRight X d) loM
  let subAB := Nat.sub (Nat.add A allG) B
  let gt1 := Nat.land (Nat.shiftRight subAB 27) lo1
  let swap1 := Nat.xor gt1 dir
  let swapM := Nat.mul swap1 0x07FFFFFF
  let delta := Nat.land (Nat.xor A B) swapM
  Nat.xor (Nat.xor X delta) (Nat.shiftLeft delta d)

def bitonicMerge (k stage allG : Nat) : Nat → Nat → Nat
  | 0, X => bitonicStep k stage 0 allG X
  | s + 1, X => bitonicMerge k stage allG s (bitonicStep k stage (Nat.add s 1) allG X)

def bitonicSortAux (k allG : Nat) : Nat → Nat → Nat
  | 0, X => bitonicMerge k 0 allG 0 X
  | st + 1, X =>
    let X1 := bitonicSortAux k allG st X
    bitonicMerge k (Nat.add st 1) allG (Nat.add st 1) X1

def bitonicSort (k X : Nat) : Nat :=
  let allG := rep32Pow k 0x07FFFFFF
  bitonicSortAux k allG (Nat.sub k 1) X

def isStrictlyIncErr (k X : Nat) : Nat :=
  let n := Nat.pow 2 k
  let mask := Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub n 1))) 1
  let A := Nat.land X mask
  let B := Nat.shiftRight X 32
  let allG := Nat.land (rep32Pow k 0x07FFFFFF) mask
  let allS := Nat.land (rep32Pow k 0x08000000) mask
  Nat.xor (Nat.land (Nat.sub (Nat.add B allG) A) allS) allS

def checkNodupErr (k X : Nat) : Nat :=
  if Nat.beq k 0 then 0 else isStrictlyIncErr k (bitonicSort k X)

def checkIntErr (n k P D : Nat) : Nat :=
  let allN := rep32Pow k (Nat.sub (Nat.shiftLeft 1 n) 1)
  let all1 := rep32Pow k 1
  let allG31 := rep32Pow k 0x7FFFFFFF
  let allS31 := rep32Pow k 0x80000000
  Nat.lor (Nat.xor (Nat.land D allN) D)
  (Nat.lor (Nat.land P D)
  (Nat.lor (Nat.xor (Nat.land (Nat.add D allG31) allS31) allS31)
           (Nat.land D (Nat.sub D all1))))

def checkLeafErr (n k P D : Nat) : Nat :=
  let allN := rep32Pow k (Nat.sub (Nat.shiftLeft 1 n) 1)
  let allG31 := rep32Pow k 0x7FFFFFFF
  let allS31 := rep32Pow k 0x80000000
  Nat.lor (Nat.xor (Nat.land D allN) D)
  (Nat.lor (Nat.land P D)
           (Nat.xor (Nat.land (Nat.add D allG31) allS31) allS31))

-- =========================================================================
-- Section 2: Bitwise & Lane Soundness Lemmas
-- =========================================================================

def lane (X j : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 32 j)) 0xFFFFFFFF

lemma nat_land_eq (a b : Nat) : Nat.land a b = (a &&& b) := rfl
lemma nat_lor_eq (a b : Nat) : Nat.lor a b = (a ||| b) := rfl
lemma nat_xor_eq (a b : Nat) : Nat.xor a b = (a ^^^ b) := rfl
lemma nat_shl_eq (a b : Nat) : Nat.shiftLeft a b = (a <<< b) := rfl
lemma nat_shr_eq (a b : Nat) : Nat.shiftRight a b = (a >>> b) := rfl
lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl

lemma testBit_mask32 (b : Nat) : (0xFFFFFFFF : Nat).testBit b = decide (b < 32) := by
  have h : (0xFFFFFFFF : Nat) = 2 ^ 32 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

lemma testBit_mask27 (b : Nat) : (0x07FFFFFF : Nat).testBit b = decide (b < 27) := by
  have h : (0x07FFFFFF : Nat) = 2 ^ 27 - 1 := by decide
  rw [h, Nat.testBit_two_pow_sub_one]

lemma testBit_lane (X j b : Nat) :
    (lane X j).testBit b = (decide (b < 32) && X.testBit (32 * j + b)) := by
  rw [lane, nat_land_eq, Nat.testBit_and, nat_shr_eq, Nat.shiftRight_eq_div_pow,
      Nat.testBit_div_two_pow, testBit_mask32, nat_mul_eq, Bool.and_comm, Nat.add_comm]

lemma lane_lt (X j : Nat) : lane X j < 2 ^ 32 := by
  apply Nat.lt_pow_two_of_testBit
  intro b hb
  rw [testBit_lane]
  have : ¬ (b < 32) := by omega
  simp [this]

lemma lane_eq_div_mod (X j : Nat) : lane X j = (X / 2 ^ (32 * j)) % 2 ^ 32 := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [testBit_lane, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

lemma nat_lor_eq_zero {a b : Nat} (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := by
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro i
  · have := congrArg (fun x => x.testBit i) h
    rw [nat_lor_eq, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
    rw [Nat.zero_testBit]; exact this.1
  · have := congrArg (fun x => x.testBit i) h
    rw [nat_lor_eq, Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at this
    rw [Nat.zero_testBit]; exact this.2

lemma nat_xor_eq_zero {a b : Nat} (h : Nat.xor a b = 0) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun x => x.testBit i) h
  rw [nat_xor_eq, Nat.testBit_xor, Nat.zero_testBit] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma lane_land (X Y j : Nat) : lane (Nat.land X Y) j = Nat.land (lane X j) (lane Y j) := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, nat_land_eq, Nat.testBit_and]
  by_cases h : b < 32 <;> simp [h]

lemma lane_lor (X Y j : Nat) : lane (Nat.lor X Y) j = Nat.lor (lane X j) (lane Y j) := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, nat_lor_eq, Nat.testBit_or]
  by_cases h : b < 32 <;> simp [h]

lemma lane_xor (X Y j : Nat) : lane (Nat.xor X Y) j = Nat.xor (lane X j) (lane Y j) := by
  apply Nat.eq_of_testBit_eq; intro b
  simp only [testBit_lane, nat_xor_eq, Nat.testBit_xor]
  by_cases h : b < 32 <;> simp [h]

lemma lane_zero (j : Nat) : lane 0 j = 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  simp [testBit_lane]

lemma lane_shiftLeft_32 (X s j : Nat) :
    lane (Nat.shiftLeft X (Nat.mul 32 s)) j = if j < s then 0 else lane X (j - s) := by
  apply Nat.eq_of_testBit_eq; intro b
  split_ifs with h
  · rw [testBit_lane, nat_shl_eq, Nat.shiftLeft_eq, nat_mul_eq, Nat.testBit_mul_two_pow, Nat.zero_testBit]
    by_cases hb : b < 32
    · have : ¬ (32 * s ≤ 32 * j + b) := by omega
      simp [hb, this]
    · simp [hb]
  · rw [testBit_lane, testBit_lane, nat_shl_eq, Nat.shiftLeft_eq, nat_mul_eq, Nat.testBit_mul_two_pow]
    by_cases hb : b < 32
    · have hle : 32 * s ≤ 32 * j + b := by omega
      have hsub : 32 * j + b - 32 * s = 32 * (j - s) + b := by omega
      simp [hb, hle, hsub]
    · simp [hb]

lemma lane_shiftRight_32 (X s j : Nat) :
    lane (Nat.shiftRight X (Nat.mul 32 s)) j = lane X (j + s) := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_lane, testBit_lane, nat_shr_eq, Nat.shiftRight_eq_div_pow, nat_mul_eq, Nat.testBit_div_two_pow]
  have : 32 * j + b + 32 * s = 32 * (j + s) + b := by omega
  rw [this]

lemma testBit_sub_two_pow_ne {j k s : Nat} (hge : 2 ^ k ≤ j) (hlt : j < 2 ^ (k + 1)) (hne : k ≠ s) :
    (j - 2 ^ k).testBit s = j.testBit s := by
  by_cases hsk : s < k
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
    have h2 : 2 ^ (k - s) = 2 * 2 ^ (k - s - 1) := by rw [← pow_succ']; congr 1; omega
    have hdiv_add : j / 2 ^ s = (j - 2 ^ k) / 2 ^ s + 2 ^ (k - s) := by
      have h1 := Nat.add_mul_div_right (j - 2 ^ k) (2 ^ (k - s)) (by positivity : 0 < 2 ^ s)
      rw [← hpow, Nat.sub_add_cancel hge] at h1
      exact h1
    have hmod : j / 2 ^ s % 2 = (j - 2 ^ k) / 2 ^ s % 2 := by
      rw [hdiv_add, h2, Nat.add_mul_mod_self_left]
    rw [hmod]
  · have hks : k + 1 ≤ s := by omega
    have hlt1 : j < 2 ^ s := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hks)
    have hlt2 : j - 2 ^ k < 2 ^ s := by omega
    rw [Nat.testBit_lt_two_pow hlt2, Nat.testBit_lt_two_pow hlt1]

lemma testBit_repStep (stride k pat t : Nat) (hpat : pat < 2 ^ stride) (hpos : 0 < stride) :
    (repStep stride k pat).testBit t = (decide (t / stride < 2 ^ k) && pat.testBit (t % stride)) := by
  induction k generalizing t with
  | zero =>
    simp only [repStep, pow_zero]
    by_cases hlt : t < stride
    · have hdiv : t / stride = 0 := Nat.div_eq_of_lt hlt
      have hmod : t % stride = t := Nat.mod_eq_of_lt hlt
      simp [hdiv, hmod]
    · have hge : 1 ≤ t / stride := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have hdiv : ¬ (t / stride < 1) := by omega
      simp only [hdiv, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega) (by omega)))
  | succ k ih =>
    simp only [repStep, nat_lor_eq, Nat.testBit_or, nat_shl_eq, Nat.shiftLeft_eq,
      Nat.testBit_mul_two_pow, nat_mul_eq, nat_pow_eq]
    rw [ih t]
    by_cases hle : stride * 2 ^ k ≤ t
    · rw [decide_eq_true hle, Bool.true_and, ih (t - stride * 2 ^ k)]
      have hge : 2 ^ k ≤ t / stride := (Nat.le_div_iff_mul_le hpos).mpr (by nlinarith)
      have hdiv1 : ¬ (t / stride < 2 ^ k) := by omega
      have hdiv2 : (t - stride * 2 ^ k) / stride = t / stride - 2 ^ k := by
        have := Nat.add_mul_div_left (t - stride * 2 ^ k) (2 ^ k) hpos
        rw [Nat.sub_add_cancel hle] at this
        omega
      have hmod2 : (t - stride * 2 ^ k) % stride = t % stride := by
        have := Nat.add_mul_mod_self_left (t - stride * 2 ^ k) stride (2 ^ k)
        rw [Nat.sub_add_cancel hle] at this
        exact this.symm
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      have heq : decide (t / stride - 2 ^ k < 2 ^ k) = decide (t / stride < 2 ^ (k + 1)) := by
        apply decide_eq_decide.mpr; omega
      simp [hdiv1, hdiv2, hmod2, heq]
    · have hdiv1 : t / stride < 2 ^ k := (Nat.div_lt_iff_lt_mul hpos).mpr (by nlinarith)
      have hdiv2 : t / stride < 2 ^ (k + 1) := lt_of_lt_of_le hdiv1 (Nat.pow_le_pow_right (by omega) (by omega))
      simp [hle, hdiv1, hdiv2]

lemma lane_rep32Pow (k pat j : Nat) (hpat : pat < 2 ^ 32) :
    lane (rep32Pow k pat) j = if j < 2 ^ k then pat else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_lane, rep32Pow, testBit_repStep 32 k pat (32 * j + b) hpat (by omega)]
  by_cases hb : b < 32
  · have hdiv : (32 * j + b) / 32 = j := by omega
    have hmod : (32 * j + b) % 32 = b := by omega
    rw [hdiv, hmod]
    split_ifs with hj <;> simp [hb, hj]
  · split_ifs with hj
    · simp only [hb, decide_false, Bool.false_and]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    · simp [hb]

lemma lane_strideMaskAux (s pat k j : Nat) (hpat : pat < 2 ^ 32) :
    lane (strideMaskAux s pat k) j = if j < 2 ^ k ∧ j.testBit s = false then pat else 0 := by
  induction k generalizing j with
  | zero =>
    simp only [strideMaskAux, pow_zero]
    apply Nat.eq_of_testBit_eq; intro b
    rw [testBit_lane]
    split_ifs with h
    · obtain ⟨hj, _⟩ := h
      have hj0 : j = 0 := by omega
      subst hj0
      by_cases hb : b < 32
      · simp [hb]
      · simp only [hb, decide_false, Bool.false_and]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega) (by omega)))).symm
    · by_cases hj0 : j = 0
      · subst hj0; simp at h
      · have : 32 ≤ 32 * j + b := by omega
        by_cases hb : b < 32
        · simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le hpat (Nat.pow_le_pow_right (by omega) this))]
        · simp [hb]
  | succ k ih =>
    simp only [strideMaskAux]
    by_cases hks : k = s
    · subst hks
      simp only [Nat.beq_refl, ite_true]
      rw [ih j]
      congr 1
      apply propext
      constructor
      · intro ⟨hj, _⟩
        exact ⟨lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega)),
               Nat.testBit_lt_two_pow hj⟩
      · intro ⟨hj, htb⟩
        refine ⟨?_, htb⟩
        by_contra hge
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        have hdiv : j / 2 ^ k = 1 := by
          have h1 : 1 ≤ j / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
          have h2 : j / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
          omega
        have : j.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
        rw [this] at htb; contradiction
    · have hbeq : Nat.beq k s = false := by
        cases h : Nat.beq k s
        · rfl
        · exfalso; exact hks (Nat.eq_of_beq_eq_true h)
      simp only [hbeq, Bool.false_eq_true, ite_false]
      rw [lane_lor, lane_shiftLeft_32, nat_pow_eq, ih j]
      by_cases hj : j < 2 ^ k
      · have hj' : j < 2 ^ (k + 1) := lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega))
        rw [if_pos hj, nat_lor_eq, Nat.or_zero]
        by_cases htb : j.testBit s = false <;> simp [hj, hj', htb]
      · rw [if_neg hj, ih (j - 2 ^ k), if_neg (fun h => hj h.1), nat_lor_eq, Nat.zero_or]
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        by_cases hj2 : j < 2 ^ (k + 1)
        · have hsub : j - 2 ^ k < 2 ^ k := by omega
          have htb_eq := testBit_sub_two_pow_ne (by omega) hj2 hks
          by_cases htb : j.testBit s = false <;> simp [hj2, hsub, htb_eq, htb]
        · have hnsub : ¬ (j - 2 ^ k < 2 ^ k) := by omega
          simp [hj2, hnsub]

lemma lane_dirMaskAux_zero_or_one (stage1 s k j : Nat) :
    (j < 2 ^ k ∧ j.testBit s = false → lane (dirMaskAux stage1 s k) j ≤ 1) ∧
    (¬ (j < 2 ^ k ∧ j.testBit s = false) → lane (dirMaskAux stage1 s k) j = 0) := by
  induction k generalizing j with
  | zero =>
    simp only [dirMaskAux, pow_zero]
    constructor
    · intro ⟨hj, _⟩
      have : j = 0 := by omega
      subst this; rw [lane_eq_div_mod]; decide
    · intro h
      have hj : j ≠ 0 := by intro h0; subst h0; exact h ⟨by omega, by simp⟩
      rw [lane_eq_div_mod]
      have : 1 < 2 ^ (32 * j) := Nat.one_lt_pow (by omega) (by omega)
      rw [Nat.div_eq_of_lt this]; simp
  | succ k ih =>
    simp only [dirMaskAux]
    by_cases hks : k = s
    · subst hks
      simp only [Nat.beq_refl, ite_true]
      have hiff : (j < 2 ^ (k + 1) ∧ j.testBit k = false) ↔ (j < 2 ^ k ∧ j.testBit k = false) := by
        constructor
        · intro ⟨hj, htb⟩
          refine ⟨?_, htb⟩
          by_contra hge
          have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
          have hdiv : j / 2 ^ k = 1 := by
            have h1 : 1 ≤ j / 2 ^ k := (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
            have h2 : j / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega)
            omega
          have : j.testBit k = true := by rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]; decide
          rw [this] at htb; contradiction
        · intro ⟨hj, htb⟩
          exact ⟨lt_of_lt_of_le hj (Nat.pow_le_pow_right (by omega) (by omega)), htb⟩
      exact ⟨fun h => (ih j).1 (hiff.mp h), fun h => (ih j).2 (fun h' => h (hiff.mpr h'))⟩
    · have hbeq1 : Nat.beq k s = false := by
        cases h : Nat.beq k s
        · rfl
        · exfalso; exact hks (Nat.eq_of_beq_eq_true h)
      simp only [hbeq1, Bool.false_eq_true, ite_false]
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
      by_cases hkst : k = stage1
      · subst hkst
        simp only [Nat.beq_refl, ite_true]
        rw [lane_shiftLeft_32, nat_pow_eq]
        constructor
        · intro ⟨hj, htb⟩
          split_ifs with hlt
          · omega
          · exact (ih (j - 2 ^ k)).1 ⟨by omega, by rw [testBit_sub_two_pow_ne (by omega) hj hks]; exact htb⟩
        · intro h
          split_ifs with hlt
          · rfl
          · apply (ih (j - 2 ^ k)).2
            intro ⟨hsub, htb⟩
            have hj : j < 2 ^ (k + 1) := by omega
            exact h ⟨hj, by rw [← testBit_sub_two_pow_ne (by omega) hj hks]; exact htb⟩
      · have hbeq2 : Nat.beq k stage1 = false := by
          cases h : Nat.beq k stage1
          · rfl
          · exfalso; exact hkst (Nat.eq_of_beq_eq_true h)
        simp only [hbeq2, Bool.false_eq_true, ite_false]
        rw [lane_lor, lane_shiftLeft_32, nat_pow_eq]
        constructor
        · intro ⟨hj, htb⟩
          by_cases hlt : j < 2 ^ k
          · rw [if_pos hlt, nat_lor_eq, Nat.or_zero]
            exact (ih j).1 ⟨hlt, htb⟩
          · rw [if_neg hlt, (ih j).2 (fun h => hlt h.1), nat_lor_eq, Nat.zero_or]
            exact (ih (j - 2 ^ k)).1 ⟨by omega, by rw [testBit_sub_two_pow_ne (by omega) hj hks]; exact htb⟩
        · intro h
          by_cases hlt : j < 2 ^ k
          · rw [if_pos hlt, nat_lor_eq, Nat.or_zero]
            apply (ih j).2
            intro ⟨_, htb⟩
            exact h ⟨lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)), htb⟩
          · rw [if_neg hlt, (ih j).2 (fun h' => hlt h'.1), nat_lor_eq, Nat.zero_or]
            apply (ih (j - 2 ^ k)).2
            intro ⟨hsub, htb⟩
            have hj : j < 2 ^ (k + 1) := by omega
            exact h ⟨hj, by rw [← testBit_sub_two_pow_ne (by omega) hj hks]; exact htb⟩

-- =========================================================================
-- Section 3: Carry-Free SIMD Addition, Subtraction & Mask Multiplication
-- =========================================================================

lemma div_add_of_mod_add_lt {a b c : Nat} (hc : 0 < c) (h : a % c + b % c < c) :
    (a + b) / c = a / c + b / c := by
  have ha := Nat.mod_add_div a c
  have hb := Nat.mod_add_div b c
  have hsum : a + b = (a % c + b % c) + c * (a / c + b / c) := by linarith
  rw [hsum, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt h, Nat.zero_add]

lemma add_div_pow32 (A B : Nat) (h : ∀ j, lane A j + lane B j < 2 ^ 32) :
    ∀ j, (A + B) / 2 ^ (32 * j) = A / 2 ^ (32 * j) + B / 2 ^ (32 * j) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 2 ^ (32 * (j + 1)) = 2 ^ (32 * j) * 2 ^ 32 := by rw [← pow_add]; ring_nf
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    have hlt : (A / 2 ^ (32 * j)) % 2 ^ 32 + (B / 2 ^ (32 * j)) % 2 ^ 32 < 2 ^ 32 := by
      have := h j; rwa [lane_eq_div_mod, lane_eq_div_mod] at this
    exact div_add_of_mod_add_lt (by positivity) hlt

lemma lane_add_no_carry (A B : Nat) (h : ∀ j, lane A j + lane B j < 2 ^ 32) (j : Nat) :
    lane (Nat.add A B) j = lane A j + lane B j := by
  rw [nat_add_eq, lane_eq_div_mod, add_div_pow32 A B h j]
  have hlt := h j
  rw [lane_eq_div_mod, lane_eq_div_mod] at hlt ⊢
  rw [Nat.add_mod, Nat.mod_eq_of_lt hlt]

lemma sub_no_borrow_gen (c : Nat) (hc : 0 < c) :
    ∀ m A B, A < c ^ m → B < c ^ m →
      (∀ j, (B / c ^ j) % c ≤ (A / c ^ j) % c) →
      B ≤ A ∧ ∀ j, ((A - B) / c ^ j) % c = (A / c ^ j) % c - (B / c ^ j) % c := by
  intro m
  induction m with
  | zero =>
    intro A B hA hB _
    simp only [pow_zero] at hA hB
    have hA0 : A = 0 := by omega
    have hB0 : B = 0 := by omega
    subst hA0; subst hB0
    exact ⟨le_rfl, fun j => by simp⟩
  | succ m ih =>
    intro A B hA hB hle
    have hpow : c ^ (m + 1) = c * c ^ m := by rw [pow_succ']
    have hA' : A / c < c ^ m := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [mul_comm, ← hpow]; exact hA)
    have hB' : B / c < c ^ m := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [mul_comm, ← hpow]; exact hB)
    have hshift : ∀ X j, X / c / c ^ j = X / c ^ (j + 1) := by
      intro X j; rw [Nat.div_div_eq_div_mul, pow_succ']
    have hle' : ∀ j, (B / c / c ^ j) % c ≤ (A / c / c ^ j) % c := fun j => by
      rw [hshift, hshift]; exact hle (j + 1)
    obtain ⟨hBA', hsub'⟩ := ih (A / c) (B / c) hA' hB' hle'
    have hle0 : B % c ≤ A % c := by have := hle 0; simpa using this
    have hAsplit : A = A % c + c * (A / c) := (Nat.mod_add_div A c).symm
    have hBsplit : B = B % c + c * (B / c) := (Nat.mod_add_div B c).symm
    have hBA : B ≤ A := by nlinarith
    refine ⟨hBA, ?_⟩
    have hsub_eq : A - B = (A % c - B % c) + c * (A / c - B / c) := by
      have hmul : c * (A / c - B / c) = c * (A / c) - c * (B / c) := Nat.mul_sub c (A / c) (B / c)
      have hle_mul : c * (B / c) ≤ c * (A / c) := Nat.mul_le_mul_left c hBA'
      rw [hmul]; omega
    have hdiff_lt : A % c - B % c < c := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt A hc)
    intro j
    cases j with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [hsub_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hdiff_lt]
    | succ j =>
      have hdiv : (A - B) / c = A / c - B / c := by
        rw [hsub_eq, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hdiff_lt, Nat.zero_add]
      rw [← hshift (A - B) j, hdiv, hsub' j, hshift A j, hshift B j]

lemma lane_sub_no_borrow (A B : Nat) (h : ∀ j, lane B j ≤ lane A j) (j : Nat) :
    lane (Nat.sub A B) j = lane A j - lane B j := by
  have hc : 0 < 2 ^ 32 := by positivity
  have hpow_eq : ∀ k, (2 ^ 32) ^ k = 2 ^ (32 * k) := fun k => by rw [← pow_mul]
  have hltA : A < (2 ^ 32) ^ (max A B + 1) := by
    rw [hpow_eq]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hltB : B < (2 ^ 32) ^ (max A B + 1) := by
    rw [hpow_eq]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hle : ∀ i, (B / (2 ^ 32) ^ i) % 2 ^ 32 ≤ (A / (2 ^ 32) ^ i) % 2 ^ 32 := by
    intro i; rw [hpow_eq]; have := h i; rwa [lane_eq_div_mod, lane_eq_div_mod] at this
  have hres := (sub_no_borrow_gen (2 ^ 32) hc (max A B + 1) A B hltA hltB hle).2 j
  rw [hpow_eq] at hres
  rw [nat_sub_eq, lane_eq_div_mod, lane_eq_div_mod, lane_eq_div_mod]
  exact hres

lemma lane_mul_const_gen (c K : Nat) (hc : 0 < c) (hK : K < c) :
    ∀ m Z, Z < c ^ m → (∀ i, (Z / c ^ i) % c ≤ 1) →
      ∀ i, ((Z * K) / c ^ i) % c = if (Z / c ^ i) % c = 1 then K else 0 := by
  intro m
  induction m with
  | zero =>
    intro Z hZ _ i
    simp only [pow_zero] at hZ
    have hZ0 : Z = 0 := by omega
    subst hZ0; simp
  | succ m ihm =>
    intro Z hZ hZ1 i
    have hpow : c ^ (m + 1) = c * c ^ m := by rw [pow_succ']
    have hZ' : Z / c < c ^ m := (Nat.div_lt_iff_lt_mul hc).mpr (by rw [mul_comm, ← hpow]; exact hZ)
    have hshift : ∀ X r, X / c / c ^ r = X / c ^ (r + 1) := fun X r => by
      rw [Nat.div_div_eq_div_mul, pow_succ']
    have hZ'1 : ∀ r, (Z / c / c ^ r) % c ≤ 1 := fun r => by rw [hshift]; exact hZ1 (r + 1)
    have hz0_le : Z % c ≤ 1 := by have := hZ1 0; simpa using this
    have hZsplit : Z = Z % c + c * (Z / c) := (Nat.mod_add_div Z c).symm
    have hprod : Z * K = (Z % c) * K + c * ((Z / c) * K) := by
      conv_lhs => rw [hZsplit]
      ring
    have hsmall : (Z % c) * K < c := by
      have : Z % c = 0 ∨ Z % c = 1 := by omega
      rcases this with h | h <;> simp [h, hc, hK]
    cases i with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      rw [hprod, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsmall]
      have : Z % c = 0 ∨ Z % c = 1 := by omega
      rcases this with h | h <;> simp [h]
    | succ r =>
      have hdiv : (Z * K) / c = (Z / c) * K := by
        rw [hprod, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hsmall, Nat.zero_add]
      rw [← hshift (Z * K) r, hdiv, ihm (Z / c) hZ' hZ'1 r, hshift Z r]

lemma lane_mul_const_of_le_one {K Z : Nat} (hK : K < 2 ^ 32) (hZ : ∀ i, lane Z i ≤ 1) (i : Nat) :
    lane (Nat.mul Z K) i = if lane Z i = 1 then K else 0 := by
  have hc : 0 < 2 ^ 32 := by positivity
  have hpow_eq : ∀ k, (2 ^ 32) ^ k = 2 ^ (32 * k) := fun k => by rw [← pow_mul]
  have hlt : Z < (2 ^ 32) ^ (Z + 1) := by
    rw [hpow_eq]
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) (by omega))
  have hle1 : ∀ r, (Z / (2 ^ 32) ^ r) % 2 ^ 32 ≤ 1 := by
    intro r; rw [hpow_eq]; have := hZ r; rwa [lane_eq_div_mod] at this
  have hres := lane_mul_const_gen (2 ^ 32) K hc hK (Z + 1) Z hlt hle1 i
  rw [hpow_eq] at hres
  rw [nat_mul_eq, lane_eq_div_mod, lane_eq_div_mod]
  exact hres

-- =========================================================================
-- Section 4: Soundness of simdLtErr, bitonicSort, isStrictlyIncErr
-- =========================================================================

lemma simdLt_of_err_zero {k A B : Nat}
    (hA : ∀ j, lane A j < if j < 2 ^ k then 2 ^ 27 else 1)
    (hB : ∀ j, lane B j < if j < 2 ^ k then 2 ^ 27 else 1)
    (herr : simdLtErr k A B = 0) :
    ∀ j, j < 2 ^ k → lane A j < lane B j := by
  intro j hj
  have heq := nat_xor_eq_zero herr
  have hlane := congrArg (fun x => lane x j) heq
  rw [lane_land] at hlane
  have hG : ∀ i, lane (rep32Pow k 0x07FFFFFF) i = if i < 2 ^ k then 2 ^ 27 - 1 else 0 := by
    intro i; rw [lane_rep32Pow k 0x07FFFFFF i (by decide)]; rfl
  have hS : ∀ i, lane (rep32Pow k 0x08000000) i = if i < 2 ^ k then 2 ^ 27 else 0 := by
    intro i; rw [lane_rep32Pow k 0x08000000 i (by decide)]; rfl
  have hadd : ∀ i, lane B i + lane (rep32Pow k 0x07FFFFFF) i < 2 ^ 32 := by
    intro i; rw [hG i]; have := hB i; split_ifs at this ⊢ <;> omega
  have hle : ∀ i, lane A i ≤ lane (Nat.add B (rep32Pow k 0x07FFFFFF)) i := by
    intro i; rw [lane_add_no_carry _ _ hadd i, hG i]; have := hA i; split_ifs at this ⊢ <;> omega
  rw [lane_sub_no_borrow _ _ hle j, lane_add_no_carry _ _ hadd j, hG j, hS j, if_pos hj, if_pos hj] at hlane
  have htb := congrArg (fun x => x.testBit 27) hlane
  rw [nat_land_eq, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at htb
  have hAj := hA j; rw [if_pos hj] at hAj
  have hBj := hB j; rw [if_pos hj] at hBj
  set v := lane B j + (2 ^ 27 - 1) - lane A j
  have hv_ge : 2 ^ 27 ≤ v := by
    by_contra hlt
    have : v.testBit 27 = false := Nat.testBit_lt_two_pow (by omega)
    rw [this] at htb; contradiction
  omega

lemma isStrictlyInc_of_err_zero {k X : Nat}
    (_hk : 1 ≤ k)
    (hX : ∀ j, lane X j < if j < 2 ^ k then 2 ^ 27 else 1)
    (herr : isStrictlyIncErr k X = 0) :
    ∀ j, j + 1 < 2 ^ k → lane X j < lane X (j + 1) := by
  intro j hj
  set n := 2 ^ k
  set mask := Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub n 1))) 1
  have hmask : ∀ i, lane mask i = if i < n - 1 then 2 ^ 32 - 1 else 0 := by
    intro i
    apply Nat.eq_of_testBit_eq; intro b
    rw [testBit_lane]
    have hmeq : mask = 2 ^ (32 * (n - 1)) - 1 := by
      dsimp only [mask]
      rw [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, nat_mul_eq, nat_sub_eq, Nat.one_mul]
    rw [hmeq, Nat.testBit_two_pow_sub_one]
    split_ifs with hi
    · rw [Nat.testBit_two_pow_sub_one]
      by_cases hb : b < 32
      · have h1 : 32 * i + b < 32 * (n - 1) := by omega
        simp [hb, h1]
      · simp [hb]
    · by_cases hb : b < 32
      · have h1 : ¬ (32 * i + b < 32 * (n - 1)) := by omega
        simp [hb, h1]
      · simp [hb]
  have hA : ∀ i, lane (Nat.land X mask) i = if i < n - 1 then lane X i else 0 := by
    intro i; rw [lane_land, hmask i]
    split_ifs with hi
    · apply Nat.eq_of_testBit_eq; intro b
      rw [nat_land_eq, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hb : b < 32
      · simp [hb]
      · have hge32 : 32 ≤ b := by omega
        simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt X i) (Nat.pow_le_pow_right (by omega) hge32))]
    · rw [nat_land_eq, Nat.and_zero]
  have hB : ∀ i, lane (Nat.shiftRight X 32) i = lane X (i + 1) := by
    intro i
    simpa [nat_mul_eq] using lane_shiftRight_32 X 1 i
  have hlt_n : n - 1 < 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
  have hG : ∀ i, lane (Nat.land (rep32Pow k 0x07FFFFFF) mask) i = if i < n - 1 then 2 ^ 27 - 1 else 0 := by
    intro i; rw [lane_land, lane_rep32Pow k 0x07FFFFFF i (by decide), hmask i]
    by_cases h2 : i < n - 1
    · have h1 : i < 2 ^ k := by omega
      rw [if_pos h1, if_pos h2, if_pos h2]; decide
    · rw [if_neg h2, if_neg h2, nat_land_eq, Nat.and_zero]
  have hS : ∀ i, lane (Nat.land (rep32Pow k 0x08000000) mask) i = if i < n - 1 then 2 ^ 27 else 0 := by
    intro i; rw [lane_land, lane_rep32Pow k 0x08000000 i (by decide), hmask i]
    by_cases h2 : i < n - 1
    · have h1 : i < 2 ^ k := by omega
      rw [if_pos h1, if_pos h2, if_pos h2]; decide
    · rw [if_neg h2, if_neg h2, nat_land_eq, Nat.and_zero]
  have hadd : ∀ i, lane (Nat.shiftRight X 32) i + lane (Nat.land (rep32Pow k 0x07FFFFFF) mask) i < 2 ^ 32 := by
    intro i; rw [hB i, hG i]; have := hX (i + 1); split_ifs at this ⊢ <;> omega
  have hle : ∀ i, lane (Nat.land X mask) i ≤ lane (Nat.add (Nat.shiftRight X 32) (Nat.land (rep32Pow k 0x07FFFFFF) mask)) i := by
    intro i; rw [lane_add_no_carry _ _ hadd i, hA i, hB i, hG i]; have := hX i; split_ifs at this ⊢ <;> omega
  have heq : Nat.land (Nat.sub (Nat.add (Nat.shiftRight X 32) (Nat.land (rep32Pow k 0x07FFFFFF) mask)) (Nat.land X mask))
      (Nat.land (rep32Pow k 0x08000000) mask) = Nat.land (rep32Pow k 0x08000000) mask :=
    nat_xor_eq_zero herr
  have hlane := congrArg (fun x => lane x j) heq
  rw [lane_land, lane_sub_no_borrow _ _ hle j, lane_add_no_carry _ _ hadd j,
      hA j, hB j, hG j, hS j] at hlane
  have hj1 : j < n - 1 := by omega
  rw [if_pos hj1, if_pos hj1, if_pos hj1] at hlane
  have htb := congrArg (fun x => x.testBit 27) hlane
  rw [nat_land_eq, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at htb
  have hXj := hX j; rw [if_pos (by omega)] at hXj
  have hXj1 := hX (j + 1); rw [if_pos hj] at hXj1
  set v := lane X (j + 1) + (2 ^ 27 - 1) - lane X j
  have hv_ge : 2 ^ 27 ≤ v := by
    by_contra hlt
    have : v.testBit 27 = false := Nat.testBit_lt_two_pow (by omega)
    rw [this] at htb; contradiction
  omega

lemma bit_add_lt_pow {j s k : Nat} (hsk : s < k) (hj : j < 2 ^ k) (htb : j.testBit s = false) :
    j + 2 ^ s < 2 ^ k ∧ (j + 2 ^ s).testBit s = true := by
  have hdiv : j / 2 ^ s % 2 = 0 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb; simp at htb; omega
  have hpow : 2 ^ k = 2 ^ (k - s) * 2 ^ s := by rw [← pow_add]; congr 1; omega
  have h2k : 2 ^ (k - s) = 2 * 2 ^ (k - s - 1) := by rw [← pow_succ']; congr 1; omega
  have hq : j / 2 ^ s < 2 ^ (k - s) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [← hpow]; exact hj)
  constructor
  · have hq2 : j / 2 ^ s + 2 ≤ 2 ^ (k - s) := by omega
    have h1 : j < (j / 2 ^ s + 1) * 2 ^ s := by
      have := Nat.lt_mul_div_succ j (by positivity : 0 < 2 ^ s); linarith
    have h2 : (j / 2 ^ s + 2) * 2 ^ s ≤ 2 ^ (k - s) * 2 ^ s := Nat.mul_le_mul_right _ hq2
    linarith
  · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_div_right _ (by positivity)]
    have : (j / 2 ^ s + 1) % 2 = 1 := by omega
    simp [this]

lemma bit_sub_of_true {j s : Nat} (htb : j.testBit s = true) :
    2 ^ s ≤ j ∧ (j - 2 ^ s).testBit s = false := by
  have hdiv : j / 2 ^ s % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at htb; simp at htb; exact htb
  have hge : 2 ^ s ≤ j := by
    by_contra hlt
    have : j / 2 ^ s = 0 := Nat.div_eq_of_lt (by omega)
    omega
  constructor
  · exact hge
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv2 : j / 2 ^ s = (j - 2 ^ s) / 2 ^ s + 1 := by
      have h1 := Nat.add_div_right (j - 2 ^ s) (by positivity : 0 < 2 ^ s)
      rwa [Nat.sub_add_cancel hge] at h1
    have : (j - 2 ^ s) / 2 ^ s % 2 = 0 := by omega
    simp [this]

lemma land_mask27_of_lt {x : Nat} (hx : x < 2 ^ 27) : Nat.land x 0x07FFFFFF = x := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [nat_land_eq, Nat.testBit_and, testBit_mask27]
  by_cases hb : b < 27
  · simp [hb]
  · have hge : 27 ≤ b := by omega
    simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge))]

lemma bitonicStep_perm {k stage s X : Nat}
    (hsk : s < k)
    (hX : ∀ j, lane X j < if j < 2 ^ k then 2 ^ 27 else 1) :
    let Y := bitonicStep k stage s (rep32Pow k 0x07FFFFFF) X
    (∀ j, lane Y j < if j < 2 ^ k then 2 ^ 27 else 1) ∧
    ∃ σ : Fin (2 ^ k) → Fin (2 ^ k),
      (∀ i, σ (σ i) = i) ∧
      (∀ i : Fin (2 ^ k), lane Y i.val = lane X (σ i).val) := by
  intro Y
  set allG := rep32Pow k 0x07FFFFFF
  set d := Nat.mul 32 (Nat.pow 2 s)
  set loM := strideMaskAux s 0x07FFFFFF k
  set lo1 := strideMaskAux s 1 k
  set dir := dirMask k stage s
  set A := Nat.land X loM
  set B := Nat.land (Nat.shiftRight X d) loM
  set subAB := Nat.sub (Nat.add A allG) B
  set gt1 := Nat.land (Nat.shiftRight subAB 27) lo1
  set swap1 := Nat.xor gt1 dir
  set swapM := Nat.mul swap1 0x07FFFFFF
  set delta := Nat.land (Nat.xor A B) swapM
  have hswap1_prop : ∀ j,
      (j < 2 ^ k ∧ j.testBit s = false → lane swap1 j ≤ 1) ∧
      (¬ (j < 2 ^ k ∧ j.testBit s = false) → lane swap1 j = 0) := by
    intro j
    have hgt1 : lane gt1 j ≤ 1 ∧ (¬ (j < 2 ^ k ∧ j.testBit s = false) → lane gt1 j = 0) := by
      rw [lane_land, lane_strideMaskAux s 1 k j (by decide)]
      split_ifs with h
      · exact ⟨Nat.and_le_right, fun hn => (hn h).elim⟩
      · simp
    have hdir : (j < 2 ^ k ∧ j.testBit s = false → lane dir j ≤ 1) ∧
        (¬ (j < 2 ^ k ∧ j.testBit s = false) → lane dir j = 0) := by
      simp only [dir, dirMask]
      split_ifs
      · simp [lane_zero]
      · exact lane_dirMaskAux_zero_or_one (Nat.add stage 1) s k j
    rw [lane_xor]
    constructor
    · intro h
      have h1 := hgt1.1; have h2 := hdir.1 h
      have hx1 : lane gt1 j = 0 ∨ lane gt1 j = 1 := by omega
      have hx2 : lane dir j = 0 ∨ lane dir j = 1 := by omega
      rcases hx1 with h1' | h1' <;> rcases hx2 with h2' | h2' <;> simp [h1', h2']
    · intro h; rw [hgt1.2 h, hdir.2 h]; rfl
  have hswap1_le1 : ∀ i, lane swap1 i ≤ 1 := fun i => by
    by_cases h : i < 2 ^ k ∧ i.testBit s = false
    · exact (hswap1_prop i).1 h
    · rw [(hswap1_prop i).2 h]; omega
  have hswapM : ∀ j, lane swapM j = if lane swap1 j = 1 then 0x07FFFFFF else 0 :=
    lane_mul_const_of_le_one (by decide) hswap1_le1
  have hdelta : ∀ j, lane delta j =
      if j < 2 ^ k ∧ j.testBit s = false ∧ lane swap1 j = 1
      then Nat.xor (lane X j) (lane X (j + 2 ^ s))
      else 0 := by
    intro j
    rw [lane_land, lane_xor, hswapM j]
    by_cases h1 : j < 2 ^ k ∧ j.testBit s = false
    · by_cases h2 : lane swap1 j = 1
      · rw [if_pos h2, if_pos ⟨h1.1, h1.2, h2⟩]
        have hj2 := (bit_add_lt_pow hsk h1.1 h1.2).1
        have hXj : lane X j < 2 ^ 27 := by have := hX j; rwa [if_pos h1.1] at this
        have hXj2 : lane X (j + 2 ^ s) < 2 ^ 27 := by have := hX (j + 2 ^ s); rwa [if_pos hj2] at this
        have hA_j : lane A j = lane X j := by
          rw [lane_land, lane_strideMaskAux s 0x07FFFFFF k j (by decide), if_pos h1]
          exact land_mask27_of_lt hXj
        have hB_j : lane B j = lane X (j + 2 ^ s) := by
          rw [lane_land, lane_shiftRight_32, nat_pow_eq, lane_strideMaskAux s 0x07FFFFFF k j (by decide), if_pos h1]
          exact land_mask27_of_lt hXj2
        rw [hA_j, hB_j]
        apply land_mask27_of_lt
        apply Nat.lt_pow_two_of_testBit; intro b hb
        rw [nat_xor_eq, Nat.testBit_xor,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hXj (Nat.pow_le_pow_right (by omega) hb)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hXj2 (Nat.pow_le_pow_right (by omega) hb))]
        rfl
      · rw [if_neg h2, if_neg (fun h => h2 h.2.2), nat_land_eq, Nat.and_zero]
    · have h2 : lane swap1 j = 0 := (hswap1_prop j).2 h1
      rw [if_neg (by omega), if_neg (fun h => h1 ⟨h.1, h.2.1⟩), nat_land_eq, Nat.and_zero]
  let σ : Fin (2 ^ k) → Fin (2 ^ k) := fun i =>
    if htb : i.val.testBit s = false then
      if lane swap1 i.val = 1 then ⟨i.val + 2 ^ s, (bit_add_lt_pow hsk i.isLt htb).1⟩ else i
    else
      if lane swap1 (i.val - 2 ^ s) = 1 then ⟨i.val - 2 ^ s, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩ else i
  have hY_in : ∀ i : Fin (2 ^ k), lane Y i.val = lane X (σ i).val := by
    intro i
    show lane (Nat.xor (Nat.xor X delta) (Nat.shiftLeft delta d)) i.val = _
    rw [lane_xor, lane_xor, lane_shiftLeft_32, nat_pow_eq]
    by_cases htb : i.val.testBit s = false
    · have hshift0 : (if i.val < 2 ^ s then 0 else lane delta (i.val - 2 ^ s)) = 0 := by
        split_ifs with hlt
        · rfl
        · rw [hdelta]
          have hsub_tb : (i.val - 2 ^ s).testBit s = true := by
            have hdiv : i.val / 2 ^ s % 2 = 0 := by
              rw [Nat.testBit_eq_decide_div_mod_eq] at htb; simp at htb; omega
            have hge : 2 ^ s ≤ i.val := by omega
            have hdiv_add : i.val / 2 ^ s = (i.val - 2 ^ s) / 2 ^ s + 1 := by
              have h1 := Nat.add_div_right (i.val - 2 ^ s) (by positivity : 0 < 2 ^ s)
              rwa [Nat.sub_add_cancel hge] at h1
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have : (i.val - 2 ^ s) / 2 ^ s % 2 = 1 := by omega
            simp [this]
          rw [if_neg (fun h => by rw [hsub_tb] at h; exact Bool.noConfusion h.2.1)]
      rw [hshift0, hdelta]
      simp only [σ, dif_pos htb]
      by_cases hsw : lane swap1 i.val = 1
      · rw [if_pos ⟨i.isLt, htb, hsw⟩, if_pos hsw]
        apply Nat.eq_of_testBit_eq; intro b
        simp
      · rw [if_neg (fun h => hsw h.2.2), if_neg hsw]
        apply Nat.eq_of_testBit_eq; intro b
        simp
    · have htb_t : i.val.testBit s = true := by cases h : i.val.testBit s <;> simp_all
      obtain ⟨hge, hsub_tb⟩ := bit_sub_of_true htb_t
      have hnotlt : ¬ (i.val < 2 ^ s) := by omega
      rw [if_neg hnotlt, hdelta i.val, if_neg (fun h => by rw [htb_t] at h; exact Bool.noConfusion h.2.1)]
      rw [hdelta (i.val - 2 ^ s)]
      simp only [σ, dif_neg htb]
      have hsub_add : i.val - 2 ^ s + 2 ^ s = i.val := Nat.sub_add_cancel hge
      by_cases hsw : lane swap1 (i.val - 2 ^ s) = 1
      · rw [if_pos ⟨lt_of_le_of_lt (Nat.sub_le _ _) i.isLt, hsub_tb, hsw⟩, if_pos hsw, hsub_add]
        apply Nat.eq_of_testBit_eq; intro b
        simp
      · rw [if_neg (fun h => hsw h.2.2), if_neg hsw]
        apply Nat.eq_of_testBit_eq; intro b
        simp
  have hY_out : ∀ j, ¬ (j < 2 ^ k) → lane Y j = 0 := by
    intro j hj
    show lane (Nat.xor (Nat.xor X delta) (Nat.shiftLeft delta d)) j = 0
    rw [lane_xor, lane_xor, lane_shiftLeft_32, nat_pow_eq]
    have hXj : lane X j = 0 := by have := hX j; rw [if_neg hj] at this; omega
    have hdj : lane delta j = 0 := by rw [hdelta]; exact if_neg (fun h => hj h.1)
    have hsh : (if j < 2 ^ s then 0 else lane delta (j - 2 ^ s)) = 0 := by
      split_ifs with hlt
      · rfl
      · rw [hdelta]
        split_ifs with h
        · exfalso; have := (bit_add_lt_pow hsk h.1 h.2.1).1; omega
        · rfl
    rw [hXj, hdj, hsh]; rfl
  refine ⟨?_, σ, ?_, hY_in⟩
  · intro j
    by_cases hj : j < 2 ^ k
    · rw [if_pos hj, hY_in ⟨j, hj⟩]
      have := hX (σ ⟨j, hj⟩).val; rwa [if_pos (σ ⟨j, hj⟩).isLt] at this
    · rw [if_neg hj, hY_out j hj]; omega
  · intro i
    apply Fin.ext
    by_cases htb : i.val.testBit s = false
    · simp only [σ, dif_pos htb]
      by_cases hsw : lane swap1 i.val = 1
      · rw [if_pos hsw]
        have htb2 := (bit_add_lt_pow hsk i.isLt htb).2
        have hnotf : ¬ ((i.val + 2 ^ s).testBit s = false) := by rw [htb2]; decide
        simp only [dif_neg hnotf, Nat.add_sub_cancel, if_pos hsw]
      · simp [hsw, htb]
    · have htb_t : i.val.testBit s = true := by cases h : i.val.testBit s <;> simp_all
      obtain ⟨hge, hsub_tb⟩ := bit_sub_of_true htb_t
      simp only [σ, dif_neg htb]
      by_cases hsw : lane swap1 (i.val - 2 ^ s) = 1
      · rw [if_pos hsw]; simp only [dif_pos hsub_tb, if_pos hsw, Nat.sub_add_cancel hge]
      · simp [hsw, htb]

lemma bitonicMerge_perm {k stage s X : Nat}
    (hs : s < k)
    (hX : ∀ j, lane X j < if j < 2 ^ k then 2 ^ 27 else 1) :
    let Y := bitonicMerge k stage (rep32Pow k 0x07FFFFFF) s X
    (∀ j, lane Y j < if j < 2 ^ k then 2 ^ 27 else 1) ∧
    (Function.Injective (fun i : Fin (2 ^ k) => lane Y i.val) →
     Function.Injective (fun i : Fin (2 ^ k) => lane X i.val)) := by
  induction s generalizing X with
  | zero =>
    obtain ⟨hY, σ, hσ, hlane⟩ := bitonicStep_perm (stage := stage) hs hX
    refine ⟨hY, ?_⟩
    intro hinj i j hij
    have h1 : lane (bitonicStep k stage 0 (rep32Pow k 0x07FFFFFF) X) (σ i).val =
              lane (bitonicStep k stage 0 (rep32Pow k 0x07FFFFFF) X) (σ j).val := by
      rw [hlane, hlane, hσ, hσ]; exact hij
    simpa [hσ] using congrArg σ (hinj h1)
  | succ s ih =>
    obtain ⟨hX1, σ, hσ, hlane⟩ := bitonicStep_perm (stage := stage) hs hX
    obtain ⟨hY, hinj1⟩ := ih (by omega) hX1
    refine ⟨hY, ?_⟩
    intro hinj
    have hinjX1 := hinj1 hinj
    intro i j hij
    have h1 : lane (bitonicStep k stage (Nat.add s 1) (rep32Pow k 0x07FFFFFF) X) (σ i).val =
              lane (bitonicStep k stage (Nat.add s 1) (rep32Pow k 0x07FFFFFF) X) (σ j).val := by
      rw [hlane, hlane, hσ, hσ]; exact hij
    simpa [hσ] using congrArg σ (hinjX1 h1)

lemma bitonicSortAux_perm {k st X : Nat}
    (hst : st < k)
    (hX : ∀ j, lane X j < if j < 2 ^ k then 2 ^ 27 else 1) :
    let Y := bitonicSortAux k (rep32Pow k 0x07FFFFFF) st X
    (∀ j, lane Y j < if j < 2 ^ k then 2 ^ 27 else 1) ∧
    (Function.Injective (fun i : Fin (2 ^ k) => lane Y i.val) →
     Function.Injective (fun i : Fin (2 ^ k) => lane X i.val)) := by
  induction st generalizing X with
  | zero => exact bitonicMerge_perm hst hX
  | succ st ih =>
    obtain ⟨hX1, hinj1⟩ := ih (by omega) hX
    obtain ⟨hY, hinj2⟩ := bitonicMerge_perm hst hX1
    exact ⟨hY, fun h => hinj1 (hinj2 h)⟩

lemma nodup_of_checkNodupErr {k X : Nat}
    (hX : ∀ j, lane X j < if j < 2 ^ k then 2 ^ 27 else 1)
    (herr : checkNodupErr k X = 0) :
    Function.Injective (fun i : Fin (2 ^ k) => lane X i.val) := by
  cases k with
  | zero => intro i j _; exact Fin.ext (by omega)
  | succ k =>
    simp only [checkNodupErr, Nat.beq_eq, Nat.add_one_ne_zero, ite_false, bitonicSort,
      nat_sub_eq, Nat.add_sub_cancel] at herr
    obtain ⟨hY, hinj_back⟩ := bitonicSortAux_perm (k := k + 1) (st := k) (by omega) hX
    apply hinj_back
    have hinc := isStrictlyInc_of_err_zero (k := k + 1) (by omega) hY herr
    have hmono : ∀ a b : Nat, a < b → b < 2 ^ (k + 1) →
        lane (bitonicSortAux (k + 1) (rep32Pow (k + 1) 0x07FFFFFF) k X) a <
        lane (bitonicSortAux (k + 1) (rep32Pow (k + 1) 0x07FFFFFF) k X) b := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ihb =>
        by_cases h : a = b
        · subst h; exact hinc a hb
        · exact lt_trans (ihb (by omega) (by omega)) (hinc b hb)
    intro i j hij
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact absurd hij (ne_of_lt (hmono i.val j.val hlt j.isLt))
    · exact absurd hij.symm (ne_of_lt (hmono j.val i.val hgt i.isLt))

-- =========================================================================
-- Section 5: dupHalf, maskToFinset, checkIntErr, checkLeafErr
-- =========================================================================

lemma lane_dupHalf (k V j : Nat) (_hk : 1 ≤ k) (hV : ∀ i, 2 ^ (k - 1) ≤ i → lane V i = 0) :
    lane (dupHalf k V) j = if j < 2 ^ k then lane V (j % 2 ^ (k - 1)) else 0 := by
  simp only [dupHalf, nat_sub_eq, nat_pow_eq]
  rw [lane_lor, lane_shiftLeft_32]
  have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  by_cases h1 : j < 2 ^ (k - 1)
  · rw [if_pos h1, if_pos (by omega), Nat.mod_eq_of_lt h1, nat_lor_eq, Nat.or_zero]
  · rw [if_neg h1, hV j (by omega), nat_lor_eq, Nat.zero_or]
    by_cases h2 : j < 2 ^ k
    · rw [if_pos h2]
      have hmod : j % 2 ^ (k - 1) = j - 2 ^ (k - 1) := by
        have hlt : j - 2 ^ (k - 1) < 2 ^ (k - 1) := by omega
        have := Nat.add_mod_right (j - 2 ^ (k - 1)) (2 ^ (k - 1))
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hlt] at this
        exact this
      rw [hmod]
    · rw [if_neg h2, hV (j - 2 ^ (k - 1)) (by omega)]

def maskToFinset (n m : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun i => m.testBit i.val

lemma maskToFinset_injective {n m₁ m₂ : Nat} (h1 : m₁ < 2 ^ n) (h2 : m₂ < 2 ^ n)
    (heq : maskToFinset n m₁ = maskToFinset n m₂) : m₁ = m₂ := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < n
  · have hmem : (⟨b, hb⟩ : Fin n) ∈ maskToFinset n m₁ ↔ (⟨b, hb⟩ : Fin n) ∈ maskToFinset n m₂ := by
      rw [heq]
    simpa [maskToFinset] using hmem
  · have hge : n ≤ b := by omega
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hge)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) hge))]

lemma maskToFinset_ssubset_lor {n p d : Nat}
    (hd_lt : d < 2 ^ n) (hd_ne : d ≠ 0) (hdisj : Nat.land p d = 0) :
    maskToFinset n p ⊂ maskToFinset n (Nat.lor p d) := by
  rw [Finset.ssubset_iff_subset_ne]
  constructor
  · intro i hi
    simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [nat_lor_eq, Nat.testBit_or, hi]; rfl
  · intro heq
    have hex : ∃ b, d.testBit b = true := by
      by_contra hall
      apply hd_ne; apply Nat.eq_of_testBit_eq; intro b
      cases h : d.testBit b
      · rw [Nat.zero_testBit]
      · exfalso; exact hall ⟨b, h⟩
    obtain ⟨b, hb⟩ := hex
    have hbn : b < n := by
      by_contra hge
      have hge' : n ≤ b := by omega
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le hd_lt (Nat.pow_le_pow_right (by omega) hge'))
      rw [this] at hb; contradiction
    have hpb : p.testBit b = false := by
      have := congrArg (fun x => x.testBit b) hdisj
      rw [nat_land_eq, Nat.testBit_and, Nat.zero_testBit, hb, Bool.and_true] at this
      exact this
    have hmem : (⟨b, hbn⟩ : Fin n) ∈ maskToFinset n (Nat.lor p d) := by
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, nat_lor_eq,
        Nat.testBit_or, hb, Bool.or_true]
    rw [← heq] at hmem
    simp [maskToFinset, hpb] at hmem

lemma pow2_of_and_sub_one {d : Nat} (hne : d ≠ 0) (h : Nat.land d (Nat.sub d 1) = 0) :
    ∃ b, d = 2 ^ b := by
  have hex : ∃ b, d.testBit b = true := by
    by_contra hall
    apply hne; apply Nat.eq_of_testBit_eq; intro b
    cases htb : d.testBit b
    · rw [Nat.zero_testBit]
    · exfalso; exact hall ⟨b, htb⟩
  classical
  let b := Nat.find hex
  have hb : d.testBit b = true := Nat.find_spec hex
  have hbelow : ∀ i < b, d.testBit i = false := fun i hi => by
    have := Nat.find_min hex hi; cases htb : d.testBit i <;> simp_all
  have hmod : d % 2 ^ b = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < b
    · simp [hi, hbelow i hi]
    · simp [hi]
  have hq_odd : (d / 2 ^ b) % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at hb; simp at hb; exact hb
  have hd_eq : d = (d / 2 ^ b) * 2 ^ b := by
    have := Nat.mod_add_div d (2 ^ b); rw [hmod, Nat.zero_add, mul_comm] at this; exact this.symm
  have hq_eq1 : d / 2 ^ b = 1 := by
    by_contra hne1
    have hhalf_ne : (d / 2 ^ b) / 2 ≠ 0 := by omega
    have hex2 : ∃ c, ((d / 2 ^ b) / 2).testBit c = true := by
      by_contra hall
      apply hhalf_ne; apply Nat.eq_of_testBit_eq; intro c
      cases htb : ((d / 2 ^ b) / 2).testBit c
      · rw [Nat.zero_testBit]
      · exfalso; exact hall ⟨c, htb⟩
    obtain ⟨c, hc⟩ := hex2
    have hdt : d.testBit (b + (c + 1)) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq] at hc ⊢
      have hdiv : d / 2 ^ (b + (c + 1)) = (d / 2 ^ b) / 2 / 2 ^ c := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        congr 1; rw [pow_add, pow_add, pow_one]; ring
      rw [hdiv]; exact hc
    have hdm1 : (d - 1).testBit (b + (c + 1)) = true := by
      set P := 2 ^ b
      set Q := d / P
      have hP : 0 < P := by positivity
      have hQ : 1 ≤ Q := Nat.pos_of_ne_zero (fun h0 => by change Q % 2 = 1 at hq_odd; rw [h0] at hq_odd; simp at hq_odd)
      have hsub_eq : d - 1 = (P - 1) + P * (Q - 1) := by
        have hmul : Q * P = (Q - 1) * P + P := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel]; nlinarith
        have h1 : d = (Q - 1) * P + P := by rw [hd_eq]; exact hmul
        have h2 : (Q - 1) * P = P * (Q - 1) := Nat.mul_comm _ _
        omega
      have hdiv1 : (d - 1) / P = Q - 1 := by
        rw [hsub_eq, Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      have hdiv2 : (d - 1) / P / 2 = Q / 2 := by rw [hdiv1]; omega
      rw [Nat.testBit_eq_decide_div_mod_eq] at hc ⊢
      have hdiv : (d - 1) / 2 ^ (b + (c + 1)) = (d - 1) / P / 2 / 2 ^ c := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
        congr 1; show 2 ^ (b + (c + 1)) = 2 ^ b * (2 * 2 ^ c); rw [pow_add, pow_add, pow_one]; ring
      rw [hdiv, hdiv2]; exact hc
    have hand := congrArg (fun x => x.testBit (b + (c + 1))) h
    rw [nat_land_eq, Nat.testBit_and, nat_sub_eq, Nat.zero_testBit, hdt, hdm1] at hand
    exact Bool.noConfusion hand
  exact ⟨b, by rw [hd_eq, hq_eq1, Nat.one_mul]⟩

lemma card_maskToFinset_lor_pow2 {n p d : Nat}
    (hd_lt : d < 2 ^ n) (hd_ne : d ≠ 0) (hdisj : Nat.land p d = 0)
    (hpow2 : Nat.land d (Nat.sub d 1) = 0) :
    (maskToFinset n (Nat.lor p d)).card = (maskToFinset n p).card + 1 := by
  obtain ⟨b, rfl⟩ := pow2_of_and_sub_one hd_ne hpow2
  have hbn : b < n := by
    by_contra hge
    have hge' : n ≤ b := by omega
    have : 2 ^ n ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hge'
    omega
  have hpb : p.testBit b = false := by
    have := congrArg (fun x => x.testBit b) hdisj
    rw [nat_land_eq, Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true] at this
    exact this
  have hset : maskToFinset n (Nat.lor p (2 ^ b)) = insert ⟨b, hbn⟩ (maskToFinset n p) := by
    ext i
    simp only [maskToFinset, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [nat_lor_eq, Nat.testBit_or, Nat.testBit_two_pow]
    by_cases h : b = i.val
    · have hi : i = ⟨b, hbn⟩ := Fin.ext h.symm
      rw [hi, decide_eq_true rfl, Bool.or_true]; simp
    · have hi : i ≠ ⟨b, hbn⟩ := fun heq => h (congrArg Fin.val heq).symm
      rw [decide_eq_false h, Bool.or_false]; simp [hi]
  have hnotmem : (⟨b, hbn⟩ : Fin n) ∉ maskToFinset n p := by
    simp [maskToFinset, hpb]
  rw [hset, Finset.card_insert_of_notMem hnotmem]

lemma unpack_checkIntErr {n k P D : Nat} (hn : n ≤ 27)
    (herr : checkIntErr n k P D = 0) :
    (∀ j, lane D j < if j < 2 ^ k then 2 ^ n else 1) ∧
    (∀ j, j < 2 ^ k → Nat.land (lane P j) (lane D j) = 0) ∧
    (∀ j, j < 2 ^ k → lane D j ≠ 0) ∧
    (∀ j, j < 2 ^ k → Nat.land (lane D j) (Nat.sub (lane D j) 1) = 0) := by
  simp only [checkIntErr] at herr
  obtain ⟨h1, h234⟩ := nat_lor_eq_zero herr
  obtain ⟨h2, h34⟩ := nat_lor_eq_zero h234
  obtain ⟨h3, h4⟩ := nat_lor_eq_zero h34
  have h1' := nat_xor_eq_zero h1
  have h3' := nat_xor_eq_zero h3
  have hpatEq : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
    rw [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have h2n_le : 2 ^ n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) hn
  have hpatN : Nat.sub (Nat.shiftLeft 1 n) 1 < 2 ^ 32 := by rw [hpatEq]; omega
  have hD_lt : ∀ j, lane D j < if j < 2 ^ k then 2 ^ n else 1 := by
    intro j
    have hlane := congrArg (fun x => lane x j) h1'
    rw [lane_land, lane_rep32Pow k _ j hpatN, hpatEq] at hlane
    split_ifs with hj
    · rw [if_pos hj] at hlane
      rw [← hlane, nat_land_eq]
      calc lane D j &&& (2 ^ n - 1) ≤ 2 ^ n - 1 := Nat.and_le_right
        _ < 2 ^ n := by have := @Nat.one_le_two_pow n; omega
    · rw [if_neg hj, nat_land_eq, Nat.and_zero] at hlane
      rw [← hlane]; omega
  have hPD : ∀ j, j < 2 ^ k → Nat.land (lane P j) (lane D j) = 0 := by
    intro j _
    have := congrArg (fun x => lane x j) h2
    rwa [lane_land, lane_zero] at this
  have hD_ne : ∀ j, j < 2 ^ k → lane D j ≠ 0 := by
    intro j hj
    have hadd : ∀ i, lane D i + lane (rep32Pow k 0x7FFFFFFF) i < 2 ^ 32 := by
      intro i; rw [lane_rep32Pow k 0x7FFFFFFF i (by decide)]
      have hDi := hD_lt i
      split_ifs at hDi ⊢ <;> omega
    have hlane := congrArg (fun x => lane x j) h3'
    rw [lane_land, lane_add_no_carry _ _ hadd j,
        lane_rep32Pow k 0x7FFFFFFF j (by decide),
        lane_rep32Pow k 0x80000000 j (by decide), if_pos hj, if_pos hj] at hlane
    intro h0; rw [h0] at hlane; simp at hlane
  have hD_pow2 : ∀ j, j < 2 ^ k → Nat.land (lane D j) (Nat.sub (lane D j) 1) = 0 := by
    intro j hj
    have hle1 : ∀ i, lane (rep32Pow k 1) i ≤ lane D i := by
      intro i; rw [lane_rep32Pow k 1 i (by decide)]
      split_ifs with hi
      · have := hD_ne i hi; omega
      · omega
    have hlane := congrArg (fun x => lane x j) h4
    rw [lane_land, lane_sub_no_borrow _ _ hle1 j, lane_rep32Pow k 1 j (by decide),
        if_pos hj, lane_zero] at hlane
    exact hlane
  exact ⟨hD_lt, hPD, hD_ne, hD_pow2⟩

lemma unpack_checkLeafErr {n k P D : Nat} (hn : n ≤ 27)
    (herr : checkLeafErr n k P D = 0) :
    (∀ j, lane D j < if j < 2 ^ k then 2 ^ n else 1) ∧
    (∀ j, j < 2 ^ k → Nat.land (lane P j) (lane D j) = 0) ∧
    (∀ j, j < 2 ^ k → lane D j ≠ 0) := by
  simp only [checkLeafErr] at herr
  obtain ⟨h1, h23⟩ := nat_lor_eq_zero herr
  obtain ⟨h2, h3⟩ := nat_lor_eq_zero h23
  have h1' := nat_xor_eq_zero h1
  have h3' := nat_xor_eq_zero h3
  have hpatEq : Nat.sub (Nat.shiftLeft 1 n) 1 = 2 ^ n - 1 := by
    rw [nat_sub_eq, nat_shl_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have h2n_le : 2 ^ n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) hn
  have hpatN : Nat.sub (Nat.shiftLeft 1 n) 1 < 2 ^ 32 := by rw [hpatEq]; omega
  have hD_lt : ∀ j, lane D j < if j < 2 ^ k then 2 ^ n else 1 := by
    intro j
    have hlane := congrArg (fun x => lane x j) h1'
    rw [lane_land, lane_rep32Pow k _ j hpatN, hpatEq] at hlane
    split_ifs with hj
    · rw [if_pos hj] at hlane
      rw [← hlane, nat_land_eq]
      calc lane D j &&& (2 ^ n - 1) ≤ 2 ^ n - 1 := Nat.and_le_right
        _ < 2 ^ n := by have := @Nat.one_le_two_pow n; omega
    · rw [if_neg hj, nat_land_eq, Nat.and_zero] at hlane
      rw [← hlane]; omega
  have hPD : ∀ j, j < 2 ^ k → Nat.land (lane P j) (lane D j) = 0 := by
    intro j _
    have := congrArg (fun x => lane x j) h2
    rwa [lane_land, lane_zero] at this
  have hD_ne : ∀ j, j < 2 ^ k → lane D j ≠ 0 := by
    intro j hj
    have hadd : ∀ i, lane D i + lane (rep32Pow k 0x7FFFFFFF) i < 2 ^ 32 := by
      intro i; rw [lane_rep32Pow k 0x7FFFFFFF i (by decide)]
      have hDi := hD_lt i
      split_ifs at hDi ⊢ <;> omega
    have hlane := congrArg (fun x => lane x j) h3'
    rw [lane_land, lane_add_no_carry _ _ hadd j,
        lane_rep32Pow k 0x7FFFFFFF j (by decide),
        lane_rep32Pow k 0x80000000 j (by decide), if_pos hj, if_pos hj] at hlane
    intro h0; rw [h0] at hlane; simp at hlane
  exact ⟨hD_lt, hPD, hD_ne⟩


-- =========================================================================
-- Section 6: Coordinate Permutations, applyG4, and Canonicality
-- =========================================================================

def maskPerm (n : Nat) (p : Nat → Nat) (x : Nat) : Nat :=
  simdPermLoop 1 p n x

lemma testBit_one_eq (t : Nat) : (1 : Nat).testBit t = decide (t = 0) := by
  cases t with
  | zero => decide
  | succ t =>
    have : 1 < 2 ^ (t + 1) := Nat.one_lt_pow (by omega) (by omega)
    simp [Nat.testBit_lt_two_pow this]

lemma testBit_simdPermBit_one (src dst x b : Nat) :
    (simdPermBit 1 src dst x).testBit b = (decide (b = dst) && x.testBit src) := by
  simp only [simdPermBit, nat_shl_eq, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow,
    nat_land_eq, Nat.testBit_and, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow,
    testBit_one_eq]
  by_cases h : b = dst
  · subst h; simp
  · by_cases hle : dst ≤ b
    · have hne : b - dst ≠ 0 := by omega
      simp [h, hne]
    · simp [h, hle]

lemma lane_simdPermBit (k src dst X j : Nat) (hsrc : src < 32) (hdst : dst < 32) :
    lane (simdPermBit (rep32Pow k 1) src dst X) j =
      if j < 2 ^ k then simdPermBit 1 src dst (lane X j) else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_lane]
  by_cases hj : j < 2 ^ k
  · rw [if_pos hj, testBit_simdPermBit_one]
    by_cases hb : b < 32
    · rw [decide_eq_true hb, Bool.true_and]
      simp only [simdPermBit, nat_shl_eq, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow,
        nat_land_eq, Nat.testBit_and, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
      rw [rep32Pow, testBit_repStep 32 k 1 _ (by decide) (by omega), testBit_one_eq]
      by_cases hbd : b = dst
      · subst hbd
        have hle : b ≤ 32 * j + b := by omega
        have hsub : 32 * j + b - b = 32 * j := by omega
        have hdiv : (32 * j) / 32 = j := by omega
        have hmod : (32 * j) % 32 = 0 := by omega
        rw [decide_eq_true hle, Bool.true_and, hsub, hdiv, hmod, decide_eq_true hj,
            decide_eq_true rfl, Bool.and_true, Bool.and_true, decide_eq_true rfl, Bool.true_and,
            testBit_lane, decide_eq_true hsrc, Bool.true_and, Nat.add_comm]
      · rw [decide_eq_false hbd, Bool.false_and]
        by_cases hle : dst ≤ 32 * j + b
        · have hmod_ne : (32 * j + b - dst) % 32 ≠ 0 := by omega
          rw [decide_eq_true hle, Bool.true_and, decide_eq_false hmod_ne, Bool.and_false, Bool.and_false]
        · rw [decide_eq_false hle, Bool.false_and]
    · have hne : b ≠ dst := by omega
      rw [decide_eq_false hb, decide_eq_false hne, Bool.false_and, Bool.false_and]
  · rw [if_neg hj, Nat.zero_testBit]
    by_cases hb : b < 32
    · rw [decide_eq_true hb, Bool.true_and]
      simp only [simdPermBit, nat_shl_eq, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow,
        nat_land_eq, Nat.testBit_and, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
      rw [rep32Pow, testBit_repStep 32 k 1 _ (by decide) (by omega), testBit_one_eq]
      by_cases hle : dst ≤ 32 * j + b
      · rw [decide_eq_true hle, Bool.true_and]
        by_cases hbd : b = dst
        · subst hbd
          have hsub : 32 * j + b - b = 32 * j := by omega
          have hdiv : (32 * j) / 32 = j := by omega
          rw [hsub, hdiv, decide_eq_false hj, Bool.false_and, Bool.and_false]
        · have hmod_ne : (32 * j + b - dst) % 32 ≠ 0 := by omega
          rw [decide_eq_false hmod_ne, Bool.and_false, Bool.and_false]
      · rw [decide_eq_false hle, Bool.false_and]
    · rw [decide_eq_false hb, Bool.false_and]

lemma lane_simdPermLoop (k m : Nat) (p : Nat → Nat) (X j : Nat)
    (hm : m ≤ 32) (hp : ∀ i < m, p i < 32) :
    lane (simdPermLoop (rep32Pow k 1) p m X) j =
      if j < 2 ^ k then simdPermLoop 1 p m (lane X j) else 0 := by
  induction m with
  | zero =>
    simp only [simdPermLoop, lane_zero]
    split_ifs <;> rfl
  | succ m ih =>
    simp only [simdPermLoop]
    rw [lane_lor, ih (by omega) (fun i hi => hp i (by omega)),
        lane_simdPermBit k m (p m) X j (by omega) (hp m (by omega))]
    split_ifs <;> rfl

lemma testBit_simdPermLoop_one (m : Nat) (p pinv : Nat → Nat) (n x b : Nat)
    (hmn : m ≤ n) (_hn : n ≤ 32)
    (hp : ∀ i < n, p i < n ∧ pinv (p i) = i)
    (hpinv : ∀ i < n, pinv i < n ∧ p (pinv i) = i) :
    (simdPermLoop 1 p m x).testBit b =
      (decide (b < n) && decide (pinv b < m) && x.testBit (pinv b)) := by
  induction m with
  | zero =>
    simp [simdPermLoop]
  | succ m ih =>
    simp only [simdPermLoop, nat_lor_eq, Nat.testBit_or]
    rw [ih (by omega)]
    have hbit : (simdPermBit 1 m (p m) x).testBit b = (decide (b = p m) && x.testBit m) := by
      simp only [simdPermBit, nat_shl_eq, Nat.shiftLeft_eq, Nat.testBit_mul_two_pow,
        nat_land_eq, Nat.testBit_and, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow,
        testBit_one_eq]
      by_cases h : b = p m
      · subst h; simp
      · by_cases hle : p m ≤ b
        · have hne : b - p m ≠ 0 := by omega
          simp [h, hne]
        · simp [h, hle]
    rw [hbit]
    by_cases hbn : b < n
    · rw [decide_eq_true hbn, Bool.true_and]
      have hpinv_b := hpinv b hbn
      by_cases hbm : b = p m
      · have hpm_eq : pinv b = m := by rw [hbm]; exact (hp m (by omega)).2
        rw [hbm, decide_eq_true rfl, Bool.true_and, ← hbm, hpm_eq]
        have hlt_s : m < m + 1 := by omega
        have hnlt : ¬ (m < m) := by omega
        simp [hlt_s]
      · have hne_m : pinv b ≠ m := by
          intro heq; apply hbm; rw [← heq]; exact hpinv_b.2.symm
        rw [decide_eq_false hbm, Bool.false_and, Bool.or_false]
        have hiff : pinv b < m ↔ pinv b < m + 1 := by omega
        simp [hiff]
    · have hne : b ≠ p m := by intro heq; rw [heq] at hbn; exact hbn (hp m (by omega)).1
      rw [decide_eq_false hbn, decide_eq_false hne]; simp

lemma testBit_maskPerm {n : Nat} {p pinv : Nat → Nat} (hn : n ≤ 32)
    (hp : ∀ i < n, p i < n ∧ pinv (p i) = i)
    (hpinv : ∀ i < n, pinv i < n ∧ p (pinv i) = i) (x b : Nat) :
    (maskPerm n p x).testBit b = (decide (b < n) && x.testBit (pinv b)) := by
  rw [maskPerm, testBit_simdPermLoop_one n p pinv n x b le_rfl hn hp hpinv]
  by_cases hbn : b < n
  · rw [decide_eq_true hbn, Bool.true_and, decide_eq_true (hpinv b hbn).1, Bool.true_and]
  · simp [hbn]

lemma maskPerm_lt {n : Nat} {p pinv : Nat → Nat} (hn : n ≤ 32)
    (hp : ∀ i < n, p i < n ∧ pinv (p i) = i)
    (hpinv : ∀ i < n, pinv i < n ∧ p (pinv i) = i) (x : Nat) :
    maskPerm n p x < 2 ^ n := by
  apply Nat.lt_pow_two_of_testBit; intro b hb
  rw [testBit_maskPerm hn hp hpinv]
  have : ¬ (b < n) := by omega
  simp [this]

lemma maskPerm_id {n : Nat} (hn : n ≤ 32) {x : Nat} (hx : x < 2 ^ n) :
    maskPerm n (fun i => i) x = x := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_maskPerm (pinv := fun i => i) hn (fun i hi => ⟨hi, rfl⟩) (fun i hi => ⟨hi, rfl⟩)]
  by_cases hb : b < n
  · simp [hb]
  · have hge : n ≤ b := by omega
    simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge))]

lemma maskPerm_comp {n : Nat} {p₁ p₁inv p₂ p₂inv : Nat → Nat} (hn : n ≤ 32)
    (hp1 : ∀ i < n, p₁ i < n ∧ p₁inv (p₁ i) = i)
    (hp1i : ∀ i < n, p₁inv i < n ∧ p₁ (p₁inv i) = i)
    (hp2 : ∀ i < n, p₂ i < n ∧ p₂inv (p₂ i) = i)
    (hp2i : ∀ i < n, p₂inv i < n ∧ p₂ (p₂inv i) = i) (x : Nat) :
    maskPerm n p₁ (maskPerm n p₂ x) = maskPerm n (fun i => p₁ (p₂ i)) x := by
  have hpc : ∀ i < n, p₁ (p₂ i) < n ∧ p₂inv (p₁inv (p₁ (p₂ i))) = i := by
    intro i hi
    have h2 := hp2 i hi
    have h1 := hp1 (p₂ i) h2.1
    exact ⟨h1.1, by rw [h1.2, h2.2]⟩
  have hpci : ∀ i < n, p₂inv (p₁inv i) < n ∧ p₁ (p₂ (p₂inv (p₁inv i))) = i := by
    intro i hi
    have h1 := hp1i i hi
    have h2 := hp2i (p₁inv i) h1.1
    exact ⟨h2.1, by rw [h2.2, h1.2]⟩
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_maskPerm hn hp1 hp1i, testBit_maskPerm hn hp2 hp2i, testBit_maskPerm hn hpc hpci]
  by_cases hb : b < n
  · rw [decide_eq_true hb, Bool.true_and, decide_eq_true (hp1i b hb).1, Bool.true_and]
  · simp [hb]

lemma maskToFinset_maskPerm {n : Nat} {p pinv : Nat → Nat} (hn : n ≤ 32)
    (hp : ∀ i < n, p i < n ∧ pinv (p i) = i)
    (hpinv : ∀ i < n, pinv i < n ∧ p (pinv i) = i) (x : Nat) :
    maskToFinset n (maskPerm n p x) =
      (maskToFinset n x).map ⟨fun i : Fin n => ⟨p i.val, (hp i.val i.isLt).1⟩, by
        intro a b hab
        have hval : p a.val = p b.val := congrArg Fin.val hab
        apply Fin.ext
        rw [← (hp a.val a.isLt).2, ← (hp b.val b.isLt).2, hval]⟩ := by
  ext i
  simp only [maskToFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
]
  rw [testBit_maskPerm hn hp hpinv, decide_eq_true i.isLt, Bool.true_and]
  constructor
  · intro h
    refine ⟨⟨pinv i.val, (hpinv i.val i.isLt).1⟩, h, ?_⟩
    exact Fin.ext (hpinv i.val i.isLt).2
  · rintro ⟨a, ha, rfl⟩
    show x.testBit (pinv (p a.val)) = true
    rw [(hp a.val a.isLt).2]; exact ha

lemma card_maskToFinset_maskPerm {n : Nat} {p pinv : Nat → Nat} (hn : n ≤ 32)
    (hp : ∀ i < n, p i < n ∧ pinv (p i) = i)
    (hpinv : ∀ i < n, pinv i < n ∧ p (pinv i) = i) (x : Nat) :
    (maskToFinset n (maskPerm n p x)).card = (maskToFinset n x).card := by
  rw [maskToFinset_maskPerm hn hp hpinv, Finset.card_map]

lemma ssubset_maskPerm {n : Nat} {p pinv : Nat → Nat} (hn : n ≤ 32)
    (hp : ∀ i < n, p i < n ∧ pinv (p i) = i)
    (hpinv : ∀ i < n, pinv i < n ∧ p (pinv i) = i) {x y : Nat}
    (h : maskToFinset n x ⊂ maskToFinset n y) :
    maskToFinset n (maskPerm n p x) ⊂ maskToFinset n (maskPerm n p y) := by
  rw [maskToFinset_maskPerm hn hp hpinv, maskToFinset_maskPerm hn hp hpinv]
  exact Finset.map_ssubset_map.mpr h

lemma lane_mux32_clean (k m A B j : Nat)
    (hm_in : j < 2 ^ k → lane m j = 0 ∨ lane m j = 0xFFFFFFFF)
    (hm_out : ¬ (j < 2 ^ k) → lane m j = 0) :
    lane (mux32 (rep32Pow k 0xFFFFFFFF) m A B) j =
      if j < 2 ^ k then (if lane m j = 0xFFFFFFFF then lane A j else lane B j) else 0 := by
  simp only [mux32]
  rw [lane_lor, lane_land, lane_land, lane_xor, lane_rep32Pow k 0xFFFFFFFF j (by decide)]
  by_cases hj : j < 2 ^ k
  · rw [if_pos hj, if_pos hj]
    rcases hm_in hj with h0 | hF
    · rw [h0]
      have hne : (0 : Nat) ≠ 0xFFFFFFFF := by decide
      rw [if_neg hne]
      apply Nat.eq_of_testBit_eq; intro b
      rw [nat_lor_eq, nat_land_eq, nat_land_eq, nat_xor_eq, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit, Bool.and_false, Bool.false_or,
          Bool.xor_false, testBit_mask32]
      by_cases hb : b < 32
      · simp [hb]
      · have hge : 32 ≤ b := by omega
        simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt B j) (Nat.pow_le_pow_right (by omega) hge))]
    · rw [hF, if_pos rfl]
      apply Nat.eq_of_testBit_eq; intro b
      rw [nat_lor_eq, nat_land_eq, nat_land_eq, nat_xor_eq, Nat.testBit_or, Nat.testBit_and,
          Nat.testBit_and, Nat.testBit_xor, Bool.xor_self, Bool.and_false, Bool.or_false, testBit_mask32]
      by_cases hb : b < 32
      · simp [hb]
      · have hge : 32 ≤ b := by omega
        simp [hb, Nat.testBit_lt_two_pow (lt_of_lt_of_le (lane_lt A j) (Nat.pow_le_pow_right (by omega) hge))]
  · rw [if_neg hj, if_neg hj, hm_out hj, nat_land_eq, Nat.and_zero, nat_xor_eq, Nat.xor_self,
        nat_land_eq, Nat.and_zero, nat_lor_eq, Nat.or_zero]

-- =========================================================================
-- Section 7: SymGroup16, wordIdx, admits_trivial, admits_sym16
-- =========================================================================

structure SymGroup16 (n : Nat) where
  hn : n ≤ 27
  mul : Nat → Nat → Nat
  inv : Nat → Nat
  perm : Nat → Nat → Nat
  topS : Nat → Nat
  gRaw : Nat → Nat
  g0 : Nat
  mul_lt : ∀ g₁ < 16, ∀ g₂ < 16, mul g₁ g₂ < 16
  inv_lt : ∀ g < 16, inv g < 16
  g0_lt : g0 < 16
  mul_assoc : ∀ a < 16, ∀ b < 16, ∀ c < 16, mul (mul a b) c = mul a (mul b c)
  mul_zero_left : ∀ g < 16, mul 0 g = g
  mul_zero_right : ∀ g < 16, mul g 0 = g
  mul_inv_left : ∀ g < 16, mul (inv g) g = 0
  mul_inv_right : ∀ g < 16, mul g (inv g) = 0
  perm_lt : ∀ g < 16, ∀ i < n, perm g i < n
  perm_zero : ∀ i < n, perm 0 i = i
  perm_mul : ∀ g₁ < 16, ∀ g₂ < 16, ∀ i < n, perm (mul g₁ g₂) i = perm g₁ (perm g₂ i)
  gen_factor : ∀ g < 16,
    mul (if g.testBit 0 then 1 else 0)
      (mul (if g.testBit 1 then 2 else 0)
        (mul (if g.testBit 2 then 4 else 0)
          (if g.testBit 3 then 8 else 0))) = g
  topS_lt : ∀ i ≤ 4, topS i < 2 ^ n
  topS_card : ∀ i ≤ 4, (maskToFinset n (topS i)).card = i
  gRaw_lt : ∀ w < 16, gRaw w < 16
  gRaw_inj : ∀ w₁ < 16, ∀ w₂ < 16, gRaw w₁ = gRaw w₂ → w₁ = w₂
  top_step : ∀ i < 4, ∀ w < 2 ^ i, ∀ b : Bool,
    let pw := maskPerm n (perm (gRaw w)) (topS i)
    let cw := maskPerm n (perm (gRaw (w + if b then 2 ^ i else 0))) (topS (i + 1))
    Nat.land pw cw = pw ∧ pw ≠ cw
  top_inj : ∀ i ≤ 4, ∀ w₁ < 2 ^ i, ∀ w₂ < 2 ^ i,
    maskPerm n (perm (gRaw w₁)) (topS i) = maskPerm n (perm (gRaw w₂)) (topS i) → w₁ = w₂

lemma SymGroup16.perm_bijective {n : Nat} (G : SymGroup16 n) {g : Nat} (hg : g < 16) :
    (∀ i < n, G.perm g i < n ∧ G.perm (G.inv g) (G.perm g i) = i) ∧
    (∀ i < n, G.perm (G.inv g) i < n ∧ G.perm g (G.perm (G.inv g) i) = i) := by
  have hgi := G.inv_lt g hg
  refine ⟨fun i hi => ⟨G.perm_lt g hg i hi, ?_⟩, fun i hi => ⟨G.perm_lt _ hgi i hi, ?_⟩⟩
  · rw [← G.perm_mul _ hgi g hg i hi, G.mul_inv_left g hg, G.perm_zero i hi]
  · rw [← G.perm_mul g hg _ hgi i hi, G.mul_inv_right g hg, G.perm_zero i hi]

lemma SymGroup16.maskPerm_mul {n : Nat} (G : SymGroup16 n) {g₁ g₂ : Nat}
    (hg1 : g₁ < 16) (hg2 : g₂ < 16) (x : Nat) :
    maskPerm n (G.perm g₁) (maskPerm n (G.perm g₂) x) = maskPerm n (G.perm (G.mul g₁ g₂)) x := by
  have hb1 := G.perm_bijective hg1
  have hb2 := G.perm_bijective hg2
  have hbm := G.perm_bijective (G.mul_lt g₁ hg1 g₂ hg2)
  rw [maskPerm_comp (by have := G.hn; omega) hb1.1 hb1.2 hb2.1 hb2.2]
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_maskPerm (pinv := fun i => G.perm (G.inv g₂) (G.perm (G.inv g₁) i)) (by have := G.hn; omega)
        (fun i hi => ⟨(hb1.1 _ (hb2.1 i hi).1).1, by rw [(hb1.1 _ (hb2.1 i hi).1).2, (hb2.1 i hi).2]⟩)
        (fun i hi => ⟨(hb2.2 _ (hb1.2 i hi).1).1, by rw [(hb2.2 _ (hb1.2 i hi).1).2, (hb1.2 i hi).2]⟩),
      testBit_maskPerm (by have := G.hn; omega) hbm.1 hbm.2]
  by_cases hbn : b < n
  · rw [decide_eq_true hbn, Bool.true_and, Bool.true_and]
    -- Show G.perm (G.inv g₂) (G.perm (G.inv g₁) b) = G.perm (G.inv (G.mul g₁ g₂)) b
    have hinv_eq : G.inv (G.mul g₁ g₂) = G.mul (G.inv g₂) (G.inv g₁) := by
      have hm := G.mul_lt g₁ hg1 g₂ hg2
      have hgi1 := G.inv_lt g₁ hg1
      have hgi2 := G.inv_lt g₂ hg2
      have hprod : G.mul (G.mul (G.inv g₂) (G.inv g₁)) (G.mul g₁ g₂) = 0 := by
        rw [G.mul_assoc _ hgi2 _ hgi1 _ hm, ← G.mul_assoc _ hgi1 g₁ hg1 g₂ hg2,
            G.mul_inv_left g₁ hg1, G.mul_zero_left g₂ hg2, G.mul_inv_left g₂ hg2]
      calc G.inv (G.mul g₁ g₂)
          = G.mul 0 (G.inv (G.mul g₁ g₂)) := (G.mul_zero_left _ (G.inv_lt _ hm)).symm
        _ = G.mul (G.mul (G.mul (G.inv g₂) (G.inv g₁)) (G.mul g₁ g₂)) (G.inv (G.mul g₁ g₂)) := by rw [hprod]
        _ = G.mul (G.mul (G.inv g₂) (G.inv g₁)) (G.mul (G.mul g₁ g₂) (G.inv (G.mul g₁ g₂))) :=
            G.mul_assoc _ (G.mul_lt _ hgi2 _ hgi1) _ hm _ (G.inv_lt _ hm)
        _ = G.mul (G.mul (G.inv g₂) (G.inv g₁)) 0 := by rw [G.mul_inv_right _ hm]
        _ = G.mul (G.inv g₂) (G.inv g₁) := G.mul_zero_right _ (G.mul_lt _ hgi2 _ hgi1)
    rw [hinv_eq, G.perm_mul _ (G.inv_lt g₂ hg2) _ (G.inv_lt g₁ hg1) b hbn]
  · simp [hbn]

lemma SymGroup16.maskPerm_zero {n : Nat} (G : SymGroup16 n) {x : Nat} (hx : x < 2 ^ n) :
    maskPerm n (G.perm 0) x = x := by
  have hb := G.perm_bijective (by omega : 0 < 16)
  apply Nat.eq_of_testBit_eq; intro b
  rw [testBit_maskPerm (by have := G.hn; omega) hb.1 hb.2]
  by_cases hbn : b < n
  · have hinv0 : G.inv 0 = 0 := by
      have := G.mul_inv_right 0 (by omega)
      rw [G.mul_zero_left _ (G.inv_lt 0 (by omega))] at this
      exact this
    rw [decide_eq_true hbn, Bool.true_and, hinv0, G.perm_zero b hbn]
  · have hge : n ≤ b := by omega
    simp [hbn, Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hge))]

lemma lane_applyG4 {n k : Nat} (G : SymGroup16 n) (Gvec X : Nat)
    (hX : ∀ j, lane X j < if j < 2 ^ k then 2 ^ n else 1) (j : Nat) :
    lane (applyG4 n k G.perm Gvec X) j =
      if j < 2 ^ k then maskPerm n (G.perm (lane Gvec j % 16)) (lane X j) else 0 := by
  have hn32 : n ≤ 32 := by have := G.hn; omega
  have hstep : ∀ (b gen : Nat) (hgen : gen < 16) (hb : b < 4) (acc : Nat)
      (hacc : ∀ i, lane acc i < if i < 2 ^ k then 2 ^ n else 1),
      let all1 := rep32Pow k 1
      let allF := rep32Pow k 0xFFFFFFFF
      let m := Nat.mul (Nat.land (Nat.shiftRight Gvec b) all1) 0xFFFFFFFF
      let res := mux32 allF m (simdPermLoop all1 (G.perm gen) n acc) acc
      (∀ i, lane res i < if i < 2 ^ k then 2 ^ n else 1) ∧
      ∀ i, lane res i =
        if i < 2 ^ k then
          maskPerm n (G.perm (if (lane Gvec i % 16).testBit b then gen else 0)) (lane acc i)
        else 0 := by
    intro b gen hgen hb acc hacc all1 allF m res
    have hbit : ∀ i, lane (Nat.land (Nat.shiftRight Gvec b) all1) i =
        if i < 2 ^ k then (if (lane Gvec i % 16).testBit b then 1 else 0) else 0 := by
      intro i
      rw [lane_land, lane_rep32Pow k 1 i (by decide)]
      by_cases hi : i < 2 ^ k
      · rw [if_pos hi, if_pos hi]
        apply Nat.eq_of_testBit_eq; intro t
        rw [nat_land_eq, Nat.testBit_and, testBit_one_eq]
        cases t with
        | zero =>
          rw [decide_eq_true rfl, Bool.and_true, testBit_lane, decide_eq_true (by omega), Bool.true_and,
              Nat.add_zero, nat_shr_eq, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
          have hmod16 : (lane Gvec i % 16).testBit b = Gvec.testBit (32 * i + b) := by
            rw [show (16 : Nat) = 2 ^ 4 by decide, Nat.testBit_mod_two_pow, decide_eq_true hb,
                Bool.true_and, testBit_lane, decide_eq_true (by omega : b < 32), Bool.true_and]
          rw [hmod16]
          cases Gvec.testBit (32 * i + b) <;> decide
        | succ t =>
          rw [decide_eq_false (by omega), Bool.and_false]
          split_ifs
          · symm; exact Nat.testBit_lt_two_pow (Nat.one_lt_pow (by omega) (by omega))
          · simp
      · rw [if_neg hi, if_neg hi, nat_land_eq, Nat.and_zero]
    have hle1 : ∀ i, lane (Nat.land (Nat.shiftRight Gvec b) all1) i ≤ 1 := by
      intro i; rw [hbit i]; split_ifs <;> omega
    have hm_lane : ∀ i, lane m i =
        if i < 2 ^ k then (if (lane Gvec i % 16).testBit b then 0xFFFFFFFF else 0) else 0 := by
      intro i; rw [lane_mul_const_of_le_one (by decide) hle1 i, hbit i]
      by_cases hi : i < 2 ^ k
      · rw [if_pos hi, if_pos hi]
        cases (lane Gvec i % 16).testBit b <;> simp
      · rw [if_neg hi, if_neg hi]; simp
    have hres_lane : ∀ i, lane res i =
        if i < 2 ^ k then
          maskPerm n (G.perm (if (lane Gvec i % 16).testBit b then gen else 0)) (lane acc i)
        else 0 := by
      intro i
      rw [lane_mux32_clean k m _ acc i
            (fun hi => by rw [hm_lane i, if_pos hi]; split_ifs <;> simp)
            (fun hi => by rw [hm_lane i, if_neg hi])]
      by_cases hi : i < 2 ^ k
      · rw [if_pos hi, if_pos hi, hm_lane i, if_pos hi]
        rw [lane_simdPermLoop k n (G.perm gen) acc i hn32 (fun r hr => lt_of_lt_of_le (G.perm_lt gen hgen r hr) hn32),
            if_pos hi]
        cases htb : (lane Gvec i % 16).testBit b
        · simp only [Bool.false_eq_true, ite_false]
          have hne : (0 : Nat) ≠ 0xFFFFFFFF := by decide
          rw [if_neg hne]
          have haci := hacc i; rw [if_pos hi] at haci
          exact (G.maskPerm_zero haci).symm
        · simp only [ite_true]; rfl
      · rw [if_neg hi, if_neg hi]
    refine ⟨?_, hres_lane⟩
    intro i; rw [hres_lane i]
    by_cases hi : i < 2 ^ k
    · rw [if_pos hi, if_pos hi]
      have hg_lt : (if (lane Gvec i % 16).testBit b then gen else 0) < 16 := by split_ifs <;> omega
      have hbi := G.perm_bijective hg_lt
      exact maskPerm_lt hn32 hbi.1 hbi.2 (lane acc i)
    · rw [if_neg hi, if_neg hi]; omega
  obtain ⟨h3_lt, h3_eq⟩ := hstep 3 8 (by omega) (by omega) X hX
  obtain ⟨h2_lt, h2_eq⟩ := hstep 2 4 (by omega) (by omega) _ h3_lt
  obtain ⟨h1_lt, h1_eq⟩ := hstep 1 2 (by omega) (by omega) _ h2_lt
  obtain ⟨_, h0_eq⟩ := hstep 0 1 (by omega) (by omega) _ h1_lt
  unfold applyG4
  dsimp only
  rw [h0_eq j]
  by_cases hj : j < 2 ^ k
  · rw [if_pos hj, if_pos hj, h1_eq j, if_pos hj, h2_eq j, if_pos hj, h3_eq j, if_pos hj]
    set g := lane Gvec j % 16
    have hg : g < 16 := Nat.mod_lt _ (by omega)
    have hlt0 : (if g.testBit 0 then 1 else 0) < 16 := by split_ifs <;> omega
    have hlt1 : (if g.testBit 1 then 2 else 0) < 16 := by split_ifs <;> omega
    have hlt2 : (if g.testBit 2 then 4 else 0) < 16 := by split_ifs <;> omega
    have hlt3 : (if g.testBit 3 then 8 else 0) < 16 := by split_ifs <;> omega
    rw [G.maskPerm_mul hlt2 hlt3, G.maskPerm_mul hlt1 (G.mul_lt _ hlt2 _ hlt3),
        G.maskPerm_mul hlt0 (G.mul_lt _ hlt1 _ (G.mul_lt _ hlt2 _ hlt3)), G.gen_factor g hg]
  · rw [if_neg hj, if_neg hj]

lemma canon_of_checkCanonErr_aux {n k : Nat} (G : SymGroup16 n) (Q : Nat)
    (hQ : ∀ j, lane Q j < if j < 2 ^ k then 2 ^ n else 1) (m : Nat) (hm : m < 16)
    (herr : checkCanonErr n k G.perm Q m = 0) :
    ∀ g, 1 ≤ g → g ≤ m → ∀ j, j < 2 ^ k → lane Q j < maskPerm n (G.perm g) (lane Q j) := by
  induction m with
  | zero => intro g h1 h2; omega
  | succ m ih =>
    simp only [checkCanonErr] at herr
    obtain ⟨hcur, hrest⟩ := nat_lor_eq_zero herr
    have h2n_le : 2 ^ n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) G.hn
    have hQ27 : ∀ j, lane Q j < if j < 2 ^ k then 2 ^ 27 else 1 := fun j => by
      have := hQ j; split_ifs at this ⊢ <;> omega
    have hg_lt : m + 1 < 16 := by omega
    have hbi := G.perm_bijective hg_lt
    have hP_lane : ∀ j, lane (simdPerm n k (G.perm (m + 1)) Q) j =
        if j < 2 ^ k then maskPerm n (G.perm (m + 1)) (lane Q j) else 0 := fun j =>
      lane_simdPermLoop k n (G.perm (m + 1)) Q j (by have := G.hn; omega)
        (fun i hi => lt_of_lt_of_le (G.perm_lt _ hg_lt i hi) (by have := G.hn; omega))
    have hP27 : ∀ j, lane (simdPerm n k (G.perm (m + 1)) Q) j < if j < 2 ^ k then 2 ^ 27 else 1 := by
      intro j; rw [hP_lane j]
      split_ifs with hj
      · exact lt_of_lt_of_le (maskPerm_lt (by have := G.hn; omega) hbi.1 hbi.2 (lane Q j)) h2n_le
      · omega
    have hlt_cur := simdLt_of_err_zero hQ27 hP27 hcur
    intro g hg1 hgm j hj
    by_cases heq : g = m + 1
    · subst heq
      have := hlt_cur j hj
      rwa [hP_lane j, if_pos hj] at this
    · exact ih (by omega) hrest g hg1 (by omega) j hj

lemma canon_unique {n : Nat} (G : SymGroup16 n) {x y g : Nat}
    (hx_lt : x < 2 ^ n) (hg : g < 16)
    (hx : ∀ h, 1 ≤ h → h < 16 → x < maskPerm n (G.perm h) x)
    (hy : ∀ h, 1 ≤ h → h < 16 → y < maskPerm n (G.perm h) y)
    (hxy : y = maskPerm n (G.perm g) x) : g = 0 ∧ y = x := by
  have hg0 : g = 0 := by
    by_contra hne
    have h1 : x < y := by rw [hxy]; exact hx g (by omega) hg
    have hgi := G.inv_lt g hg
    have hgi_ne : G.inv g ≠ 0 := by
      intro h0
      have := G.mul_inv_left g hg
      rw [h0, G.mul_zero_left g hg] at this
      exact hne this
    have h2 : y < maskPerm n (G.perm (G.inv g)) y := hy (G.inv g) (by omega) hgi
    rw [hxy, G.maskPerm_mul hgi hg, G.mul_inv_left g hg, G.maskPerm_zero hx_lt] at h2
    omega
  refine ⟨hg0, ?_⟩
  rw [hxy, hg0, G.maskPerm_zero hx_lt]

-- Word index encoding (LSB-first: word ++ [b] adds b * 2^word.length!)
def wordIdx : List Bool → Nat
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * wordIdx rest

lemma wordIdx_lt (w : List Bool) : wordIdx w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordIdx]
  | cons b rest ih =>
    simp only [wordIdx, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

lemma wordIdx_append_singleton (w : List Bool) (b : Bool) :
    wordIdx (w ++ [b]) = wordIdx w + if b then 2 ^ w.length else 0 := by
  induction w with
  | nil => cases b <;> simp [wordIdx]
  | cons c rest ih =>
    simp only [List.cons_append, wordIdx, List.length_cons, pow_succ', ih]
    cases c <;> cases b <;> simp <;> omega

lemma wordIdx_injective {w₁ w₂ : List Bool} (hlen : w₁.length = w₂.length)
    (hidx : wordIdx w₁ = wordIdx w₂) : w₁ = w₂ := by
  induction w₁ generalizing w₂ with
  | nil =>
    cases w₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ r₁ ih =>
    cases w₂ with
    | nil => simp at hlen
    | cons b₂ r₂ =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [wordIdx] at hidx
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp at hidx ⊢ <;> omega
      subst hb
      have hr : wordIdx r₁ = wordIdx r₂ := by cases b₁ <;> simp at hidx <;> omega
      rw [ih hlen hr]

-- =========================================================================
-- Section 8: Main Embedding Theorems (Trivial Group & Order-16 SymGroup)
-- =========================================================================

theorem admits_trivial {d n : Nat} (hd : 1 ≤ d) (hn : n ≤ 27)
    (V : Fin (d + 1) → Nat) (D : Fin d → Nat)
    (hV0 : V ⟨0, by omega⟩ = 0)
    (hstep : ∀ i : Fin d, V i.succ = Nat.lor (dupHalf (i.val + 1) (V i.castSucc)) (D i))
    (hInt : ∀ i : Fin d, i.val + 1 < d → checkIntErr n (i.val + 1) (dupHalf (i.val + 1) (V i.castSucc)) (D i) = 0)
    (hLeaf : checkLeafErr n d (dupHalf d (V ⟨d - 1, by omega⟩)) (D ⟨d - 1, by omega⟩) = 0)
    (hNodup : ∀ i : Fin d, checkNodupErr (i.val + 1) (V i.succ) = 0) :
    AdmitsMonotoneEmbedding d n := by
  -- Prove bounds and cardinality by induction on level i : Nat (i ≤ d)
  have hbound : ∀ (i : Nat) (hi : i ≤ d),
      (∀ j, lane (V ⟨i, by omega⟩) j < if j < 2 ^ i then 2 ^ n else 1) ∧
      (i < d → ∀ j < 2 ^ i, (maskToFinset n (lane (V ⟨i, by omega⟩) j)).card = i) ∧
      (i = d → ∀ j < 2 ^ i, d ≤ (maskToFinset n (lane (V ⟨i, by omega⟩) j)).card) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro j; rw [hV0, lane_zero]; split_ifs <;> positivity
      · intro _ j _; rw [hV0, lane_zero]; simp [maskToFinset]
      · intro h0; omega
    | succ i ih =>
      obtain ⟨hprev_lt, hprev_card, _⟩ := ih (by omega)
      have hV_eq := hstep ⟨i, by omega⟩
      have hP_lane : ∀ j, lane (dupHalf (i + 1) (V ⟨i, by omega⟩)) j =
          if j < 2 ^ (i + 1) then lane (V ⟨i, by omega⟩) (j % 2 ^ i) else 0 := by
        intro j
        simpa using lane_dupHalf (i + 1) (V ⟨i, by omega⟩) j (by omega) (fun r hr => by
          have := hprev_lt r; rw [if_neg (by simp at hr; omega)] at this; omega)
      have hV_lane : ∀ j, lane (V ⟨i + 1, by omega⟩) j =
          Nat.lor (lane (dupHalf (i + 1) (V ⟨i, by omega⟩)) j) (lane (D ⟨i, by omega⟩) j) := by
        intro j; rw [show (⟨i + 1, by omega⟩ : Fin (d + 1)) = (⟨i, by omega⟩ : Fin d).succ from rfl,
          hV_eq, lane_lor]; rfl
      by_cases hilt : i + 1 < d
      · obtain ⟨hD_lt, hPD, hD_ne, hD_pow2⟩ := unpack_checkIntErr hn (hInt ⟨i, by omega⟩ hilt)
        refine ⟨?_, ?_, ?_⟩
        · intro j; rw [hV_lane j, hP_lane j]
          by_cases hj : j < 2 ^ (i + 1)
          · rw [if_pos hj, if_pos hj]
            have hP_j : lane (V ⟨i, by omega⟩) (j % 2 ^ i) < 2 ^ n := by
              have := hprev_lt (j % 2 ^ i); rw [if_pos (Nat.mod_lt j (by positivity))] at this; exact this
            have hD_j : lane (D ⟨i, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
            apply Nat.lt_pow_two_of_testBit; intro b hb
            rw [nat_lor_eq, Nat.testBit_or,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hP_j (Nat.pow_le_pow_right (by omega) hb)),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hD_j (Nat.pow_le_pow_right (by omega) hb))]
            rfl
          · rw [if_neg hj, if_neg hj]
            have hD0 : lane (D ⟨i, by omega⟩) j = 0 := by have := hD_lt j; rw [if_neg hj] at this; omega
            rw [hD0]; decide
        · intro _ j hj
          rw [hV_lane j]
          have hD_j : lane (D ⟨i, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
          have hPD' : Nat.land (lane (dupHalf (i + 1) (V ⟨i, by omega⟩)) j) (lane (D ⟨i, by omega⟩) j) = 0 := hPD j hj
          rw [card_maskToFinset_lor_pow2 hD_j (hD_ne j hj) hPD' (hD_pow2 j hj),
              hP_lane j, if_pos hj, hprev_card (by omega) (j % 2 ^ i) (Nat.mod_lt j (by positivity))]
        · intro heq; omega
      · have heq_d : i + 1 = d := by omega
        have hi_eq : i = d - 1 := by omega
        have hLeaf' : checkLeafErr n (i + 1) (dupHalf (i + 1) (V ⟨i, by omega⟩)) (D ⟨i, by omega⟩) = 0 := by
          have hfin1 : (⟨i, by omega⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
          have hfin2 : (⟨i, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
          rw [heq_d, hfin1, hfin2]; exact hLeaf
        obtain ⟨hD_lt, hPD, hD_ne⟩ := unpack_checkLeafErr hn hLeaf'
        refine ⟨?_, ?_, ?_⟩
        · intro j; rw [hV_lane j, hP_lane j]
          by_cases hj : j < 2 ^ (i + 1)
          · rw [if_pos hj, if_pos hj]
            have hP_j : lane (V ⟨i, by omega⟩) (j % 2 ^ i) < 2 ^ n := by
              have := hprev_lt (j % 2 ^ i); rw [if_pos (Nat.mod_lt j (by positivity))] at this; exact this
            have hD_j : lane (D ⟨i, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
            apply Nat.lt_pow_two_of_testBit; intro b hb
            rw [nat_lor_eq, Nat.testBit_or,
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hP_j (Nat.pow_le_pow_right (by omega) hb)),
                Nat.testBit_lt_two_pow (lt_of_lt_of_le hD_j (Nat.pow_le_pow_right (by omega) hb))]
            rfl
          · rw [if_neg hj, if_neg hj]
            have hD0 : lane (D ⟨i, by omega⟩) j = 0 := by have := hD_lt j; rw [if_neg hj] at this; omega
            rw [hD0]; decide
        · intro hlt; omega
        · intro _ j hj
          rw [hV_lane j]
          have hD_j : lane (D ⟨i, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
          have hPD' : Nat.land (lane (dupHalf (i + 1) (V ⟨i, by omega⟩)) j) (lane (D ⟨i, by omega⟩) j) = 0 := hPD j hj
          have hss := maskToFinset_ssubset_lor hD_j (hD_ne j hj) hPD'
          have hcard := Finset.card_lt_card hss
          rw [hP_lane j, if_pos hj, hprev_card (by omega) (j % 2 ^ i) (Nat.mod_lt j (by positivity))] at hcard
          rw [hP_lane j, if_pos hj]
          omega
  -- Define embedding f
  let f : TreeVertex d → Finset (Fin n) := fun v =>
    maskToFinset n (lane (V ⟨v.val.length, by have := v.property; omega⟩) (wordIdx v.val))
  have hf_inj : Function.Injective f := by
    intro u v huv
    -- First show u.val.length = v.val.length via cardinality!
    have hu_b := hbound u.val.length u.property
    have hv_b := hbound v.val.length v.property
    have hcard_eq : (f u).card = (f v).card := congrArg Finset.card huv
    have hlen : u.val.length = v.val.length := by
      by_cases hu : u.val.length < d <;> by_cases hv : v.val.length < d
      · have c1 := hu_b.2.1 hu (wordIdx u.val) (wordIdx_lt u.val)
        have c2 := hv_b.2.1 hv (wordIdx v.val) (wordIdx_lt v.val)
        change (f u).card = u.val.length at c1
        change (f v).card = v.val.length at c2
        omega
      · have c1 := hu_b.2.1 hu (wordIdx u.val) (wordIdx_lt u.val)
        have c2 := hv_b.2.2 (by have := v.property; omega) (wordIdx v.val) (wordIdx_lt v.val)
        change (f u).card = u.val.length at c1
        change d ≤ (f v).card at c2
        omega
      · have c1 := hu_b.2.2 (by have := u.property; omega) (wordIdx u.val) (wordIdx_lt u.val)
        have c2 := hv_b.2.1 hv (wordIdx v.val) (wordIdx_lt v.val)
        change d ≤ (f u).card at c1
        change (f v).card = v.val.length at c2
        omega
      · have := u.property; have := v.property; omega
    -- Same depth! Show wordIdx u.val = wordIdx v.val via hNodup!
    have hmask_eq : lane (V ⟨u.val.length, by have := u.property; omega⟩) (wordIdx u.val) =
                    lane (V ⟨u.val.length, by have := u.property; omega⟩) (wordIdx v.val) := by
      have hu_lt := hu_b.1 (wordIdx u.val); rw [if_pos (wordIdx_lt u.val)] at hu_lt
      have hv_lt := hu_b.1 (wordIdx v.val); rw [if_pos (by rw [hlen]; exact wordIdx_lt v.val)] at hv_lt
      apply maskToFinset_injective hu_lt hv_lt
      simpa [f, hlen] using huv
    have hidx : wordIdx u.val = wordIdx v.val := by
      cases hk : u.val.length with
      | zero =>
        have h1 : wordIdx u.val < 2 ^ 0 := by rw [← hk]; exact wordIdx_lt u.val
        have h2 : wordIdx v.val < 2 ^ 0 := by rw [← hk, hlen]; exact wordIdx_lt v.val
        omega
      | succ k =>
        have h2n_le : 2 ^ n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) hn
        have h27 : ∀ j, lane (V ⟨k + 1, by have := u.property; omega⟩) j < if j < 2 ^ (k + 1) then 2 ^ 27 else 1 := by
          intro j; have := (hbound (k + 1) (by have := u.property; omega)).1 j
          split_ifs at this ⊢ <;> omega
        have hinj := nodup_of_checkNodupErr h27 (hNodup ⟨k, by have := u.property; omega⟩)
        have h1 : (⟨wordIdx u.val, by rw [← hk]; exact wordIdx_lt u.val⟩ : Fin (2 ^ (k + 1))) =
                  ⟨wordIdx v.val, by rw [← hk, hlen]; exact wordIdx_lt v.val⟩ := by
          apply hinj
          simpa [hk] using hmask_eq
        exact congrArg Fin.val h1
    exact Subtype.ext (wordIdx_injective hlen hidx)
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro v b hv
  set i := v.val.length
  set j := wordIdx (v.val ++ [b])
  have hj_lt : j < 2 ^ (i + 1) := by simpa [j, i] using wordIdx_lt (v.val ++ [b])
  have hj_mod : j % 2 ^ i = wordIdx v.val := by
    simp only [j, wordIdx_append_singleton, i]
    have hlt := wordIdx_lt v.val
    cases b
    · simp [Nat.mod_eq_of_lt hlt]
    · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  have hP_lane : lane (dupHalf (i + 1) (V ⟨i, by omega⟩)) j = lane (V ⟨i, by omega⟩) (wordIdx v.val) := by
    have h1 := lane_dupHalf (i + 1) (V ⟨i, by omega⟩) j (by omega) (fun r hr => by
      have := (hbound i (by omega)).1 r; rw [if_neg (by simp at hr; omega)] at this; omega)
    simpa [if_pos hj_lt, hj_mod] using h1
  have hV_lane : lane (V ⟨i + 1, by omega⟩) j =
      Nat.lor (lane (dupHalf (i + 1) (V ⟨i, by omega⟩)) j) (lane (D ⟨i, by omega⟩) j) := by
    have := hstep ⟨i, hv⟩
    rw [show (⟨i + 1, by omega⟩ : Fin (d + 1)) = (⟨i, hv⟩ : Fin d).succ from rfl, this, lane_lor]; rfl
  show f v ⊂ f ⟨v.val ++ [b], by simpa using Nat.succ_le_of_lt hv⟩
  change maskToFinset n (lane (V ⟨i, by omega⟩) (wordIdx v.val)) ⊂
         maskToFinset n (lane (V ⟨(v.val ++ [b]).length, _⟩) j)
  have hlen_eq : (⟨(v.val ++ [b]).length, by simp; omega⟩ : Fin (d + 1)) = ⟨i + 1, by omega⟩ :=
    Fin.ext (by simp [i])
  rw [hlen_eq, hV_lane, ← hP_lane]
  by_cases hilt : i + 1 < d
  · obtain ⟨hD_lt, hPD, hD_ne, _⟩ := unpack_checkIntErr hn (hInt ⟨i, hv⟩ hilt)
    have hD_j : lane (D ⟨i, hv⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj_lt] at this
    exact maskToFinset_ssubset_lor hD_j (hD_ne j hj_lt) (hPD j hj_lt)
  · have hi_eq : i = d - 1 := by omega
    have hLeaf' : checkLeafErr n (i + 1) (dupHalf (i + 1) (V ⟨i, by omega⟩)) (D ⟨i, hv⟩) = 0 := by
      have h1 : (⟨i, hv⟩ : Fin d) = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
      have h2 : (⟨i, by omega⟩ : Fin (d + 1)) = ⟨d - 1, by omega⟩ := Fin.ext hi_eq
      rw [show i + 1 = d by omega, h1, h2]; exact hLeaf
    obtain ⟨hD_lt, hPD, hD_ne⟩ := unpack_checkLeafErr hn hLeaf'
    have hD_j : lane (D ⟨i, hv⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj_lt] at this
    exact maskToFinset_ssubset_lor hD_j (hD_ne j hj_lt) (hPD j hj_lt)

-- Accumulator for group element along suffix of length m (structural recursion on reversed suffix)!
def accumRev {d n : Nat} (G : SymGroup16 n) (Gv : Fin (d - 4) → Nat) (gInit : Nat) :
    (rsuf : List Bool) → rsuf.length ≤ d - 4 → Nat
  | [], _ => gInit
  | b :: rprev, h =>
    let aPrev := accumRev G Gv gInit rprev (by simp at h; omega)
    let gStep := lane (Gv ⟨rprev.length, by simp at h; omega⟩) (wordIdx (rprev.reverse ++ [b])) % 16
    G.mul aPrev (G.inv gStep)

def accumSuffix {d n : Nat} (G : SymGroup16 n) (Gv : Fin (d - 4) → Nat) (gInit : Nat)
    (suf : List Bool) (hsuf : suf.length ≤ d - 4) : Nat :=
  accumRev G Gv gInit suf.reverse (by simpa using hsuf)

lemma accumSuffix_of_nil {d n : Nat} (G : SymGroup16 n) (Gv : Fin (d - 4) → Nat)
    (gInit : Nat) {suf : List Bool} (hs : suf = []) (h : suf.length ≤ d - 4) :
    accumSuffix G Gv gInit suf h = gInit := by subst hs; rfl

lemma accumSuffix_append {d n : Nat} (G : SymGroup16 n) (Gv : Fin (d - 4) → Nat)
    (gInit : Nat) (suf : List Bool) (b : Bool) (h : suf.length < d - 4) :
    accumSuffix G Gv gInit (suf ++ [b]) (by simp; omega) =
      G.mul (accumSuffix G Gv gInit suf (by omega))
            (G.inv (lane (Gv ⟨suf.length, h⟩) (wordIdx (suf ++ [b])) % 16)) := by
  simp only [accumSuffix, List.reverse_append, List.reverse_singleton, List.singleton_append,
    accumRev, List.length_reverse, List.reverse_reverse]

lemma accumSuffix_lt {d n : Nat} (G : SymGroup16 n) (Gv : Fin (d - 4) → Nat)
    {gInit : Nat} (hg : gInit < 16) :
    ∀ (suf : List Bool) (hsuf : suf.length ≤ d - 4), accumSuffix G Gv gInit suf hsuf < 16 := by
  intro suf
  induction suf using List.reverseRecOn with
  | nil => intro _; exact hg
  | append_singleton suf b ih =>
    intro hsuf
    have hlt : suf.length < d - 4 := by simp at hsuf; omega
    rw [accumSuffix_append G Gv gInit suf b hlt]
    exact G.mul_lt _ (ih (by omega)) _ (G.inv_lt _ (Nat.mod_lt _ (by omega)))

lemma accumSuffix_right_cancel {d n : Nat} (G : SymGroup16 n) (Gv : Fin (d - 4) → Nat)
    {g1 g2 : Nat} (hg1 : g1 < 16) (hg2 : g2 < 16)
    (suf : List Bool) (hsuf : suf.length ≤ d - 4)
    (heq : accumSuffix G Gv g1 suf hsuf = accumSuffix G Gv g2 suf hsuf) : g1 = g2 := by
  induction suf using List.reverseRecOn with
  | nil => exact heq
  | append_singleton suf b ih =>
    have hlt : suf.length < d - 4 := by simp at hsuf; omega
    rw [accumSuffix_append G Gv g1 suf b hlt, accumSuffix_append G Gv g2 suf b hlt] at heq
    set s := lane (Gv ⟨suf.length, hlt⟩) (wordIdx (suf ++ [b])) % 16
    have hs : s < 16 := Nat.mod_lt _ (by omega)
    have ha1 := accumSuffix_lt G Gv hg1 suf (by omega)
    have ha2 := accumSuffix_lt G Gv hg2 suf (by omega)
    have hprev : accumSuffix G Gv g1 suf (by omega) = accumSuffix G Gv g2 suf (by omega) := by
      have hmul := congrArg (fun x => G.mul x s) heq
      rw [G.mul_assoc _ ha1 _ (G.inv_lt s hs) s hs,
          G.mul_assoc _ ha2 _ (G.inv_lt s hs) s hs,
          G.mul_inv_left s hs, G.mul_zero_right _ ha1, G.mul_zero_right _ ha2] at hmul
      exact hmul
    exact ih (by omega) hprev

theorem admits_sym16 {d n : Nat} (hd : 5 ≤ d) (G : SymGroup16 n)
    (V : Fin (d - 4 + 1) → Nat) (D Gv : Fin (d - 4) → Nat)
    (hV0 : V ⟨0, by omega⟩ = maskPerm n (G.perm G.g0) (G.topS 4))
    (hstep : ∀ t : Fin (d - 4),
      V t.succ = applyG4 n (t.val + 1) G.perm (Gv t) (Nat.lor (dupHalf (t.val + 1) (V t.castSucc)) (D t)))
    (hInt : ∀ t : Fin (d - 4), t.val + 1 < d - 4 →
      checkIntErr n (t.val + 1) (dupHalf (t.val + 1) (V t.castSucc)) (D t) = 0)
    (hLeaf : checkLeafErr n (d - 4) (dupHalf (d - 4) (V ⟨d - 5, by omega⟩)) (D ⟨d - 5, by omega⟩) = 0)
    (hCanon : ∀ t : Fin (d - 4), checkCanonErr n (t.val + 1) G.perm (V t.succ) 15 = 0)
    (hNodup : ∀ t : Fin (d - 4), checkNodupErr (t.val + 1) (V t.succ) = 0) :
    AdmitsMonotoneEmbedding d n := by
  have hn32 : n ≤ 32 := by have := G.hn; omega
  have h2n_le : 2 ^ n ≤ 2 ^ 27 := Nat.pow_le_pow_right (by omega) G.hn
  -- Bounds and cardinality for V t (t ≤ d - 4)
  have hbound : ∀ (t : Nat) (ht : t ≤ d - 4),
      (∀ j, lane (V ⟨t, by omega⟩) j < if j < 2 ^ t then 2 ^ n else 1) ∧
      (t < d - 4 → ∀ j < 2 ^ t, (maskToFinset n (lane (V ⟨t, by omega⟩) j)).card = t + 4) ∧
      (t = d - 4 → ∀ j < 2 ^ t, d ≤ (maskToFinset n (lane (V ⟨t, by omega⟩) j)).card) := by
    intro t ht
    induction t with
    | zero =>
      have hbi0 := G.perm_bijective G.g0_lt
      have hroot_lt : maskPerm n (G.perm G.g0) (G.topS 4) < 2 ^ n :=
        maskPerm_lt hn32 hbi0.1 hbi0.2 (G.topS 4)
      have hlane0 : ∀ j, lane (V ⟨0, by omega⟩) j = if j = 0 then maskPerm n (G.perm G.g0) (G.topS 4) else 0 := by
        intro j; rw [hV0]
        cases j with
        | zero =>
          simp only [ite_true, lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one]
          exact Nat.mod_eq_of_lt (lt_of_lt_of_le hroot_lt (Nat.pow_le_pow_right (by omega) (by omega)))
        | succ j =>
          simp only [Nat.add_one_ne_zero, ite_false, lane_eq_div_mod]
          have : maskPerm n (G.perm G.g0) (G.topS 4) < 2 ^ (32 * (j + 1)) :=
            lt_of_lt_of_le hroot_lt (Nat.pow_le_pow_right (by omega) (by omega))
          rw [Nat.div_eq_of_lt this]; simp
      refine ⟨?_, ?_, ?_⟩
      · intro j; rw [hlane0 j]; split_ifs with h1 h2
        · exact hroot_lt
        · omega
        · omega
        · omega
      · intro _ j hj
        have hj0 : j = 0 := by simp at hj; exact hj
        rw [hlane0 j, if_pos hj0, card_maskToFinset_maskPerm hn32 hbi0.1 hbi0.2, G.topS_card 4 le_rfl]
      · intro heq; omega
    | succ t ih =>
      obtain ⟨hprev_lt, hprev_card, _⟩ := ih (by omega)
      have hV_eq := hstep ⟨t, by omega⟩
      have hP_lane : ∀ j, lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) j =
          if j < 2 ^ (t + 1) then lane (V ⟨t, by omega⟩) (j % 2 ^ t) else 0 := by
        intro j
        simpa using lane_dupHalf (t + 1) (V ⟨t, by omega⟩) j (by omega) (fun r hr => by
          have := hprev_lt r; rw [if_neg (by simp at hr; omega)] at this; omega)
      have hC_step : ∀ (hD_lt : ∀ j, lane (D ⟨t, by omega⟩) j < if j < 2 ^ (t + 1) then 2 ^ n else 1),
          ∀ j, lane (Nat.lor (dupHalf (t + 1) (V ⟨t, by omega⟩)) (D ⟨t, by omega⟩)) j <
            if j < 2 ^ (t + 1) then 2 ^ n else 1 := by
        intro hD_lt j; rw [lane_lor, hP_lane j]
        by_cases hj : j < 2 ^ (t + 1)
        · rw [if_pos hj, if_pos hj]
          have hP_j : lane (V ⟨t, by omega⟩) (j % 2 ^ t) < 2 ^ n := by
            have := hprev_lt (j % 2 ^ t); rw [if_pos (Nat.mod_lt j (by positivity))] at this; exact this
          have hD_j : lane (D ⟨t, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
          apply Nat.lt_pow_two_of_testBit; intro b hb
          rw [nat_lor_eq, Nat.testBit_or,
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hP_j (Nat.pow_le_pow_right (by omega) hb)),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hD_j (Nat.pow_le_pow_right (by omega) hb))]
          rfl
        · rw [if_neg hj, if_neg hj]
          have hD0 : lane (D ⟨t, by omega⟩) j = 0 := by have := hD_lt j; rw [if_neg hj] at this; omega
          rw [hD0]; decide
      by_cases htlt : t + 1 < d - 4
      · obtain ⟨hD_lt, hPD, hD_ne, hD_pow2⟩ := unpack_checkIntErr G.hn (hInt ⟨t, by omega⟩ htlt)
        have hC_lt := hC_step hD_lt
        have hV_lane : ∀ j, lane (V ⟨t + 1, by omega⟩) j =
            if j < 2 ^ (t + 1) then
              maskPerm n (G.perm (lane (Gv ⟨t, by omega⟩) j % 16))
                (Nat.lor (lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) j) (lane (D ⟨t, by omega⟩) j))
            else 0 := by
          intro j
          rw [show (⟨t + 1, by omega⟩ : Fin (d - 4 + 1)) = (⟨t, by omega⟩ : Fin (d - 4)).succ from rfl,
              hV_eq]
          dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
          rw [lane_applyG4 G _ _ hC_lt j, lane_lor]
        refine ⟨?_, ?_, ?_⟩
        · intro j; rw [hV_lane j]
          split_ifs with hj
          · have hbi := G.perm_bijective (Nat.mod_lt (lane (Gv ⟨t, by omega⟩) j) (by omega))
            exact maskPerm_lt hn32 hbi.1 hbi.2 _
          · omega
        · intro _ j hj
          rw [hV_lane j, if_pos hj]
          have hbi := G.perm_bijective (Nat.mod_lt (lane (Gv ⟨t, by omega⟩) j) (by omega))
          have hD_j : lane (D ⟨t, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
          have hPD' : Nat.land (lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) j) (lane (D ⟨t, by omega⟩) j) = 0 := hPD j hj
          rw [card_maskToFinset_maskPerm hn32 hbi.1 hbi.2,
              card_maskToFinset_lor_pow2 hD_j (hD_ne j hj) hPD' (hD_pow2 j hj),
              hP_lane j, if_pos hj, hprev_card (by omega) (j % 2 ^ t) (Nat.mod_lt j (by positivity))]
        · intro heq; omega
      · have heq_d : t + 1 = d - 4 := by omega
        have ht_eq : t = d - 5 := by omega
        have hLeaf' : checkLeafErr n (t + 1) (dupHalf (t + 1) (V ⟨t, by omega⟩)) (D ⟨t, by omega⟩) = 0 := by
          have h1 : (⟨t, by omega⟩ : Fin (d - 4)) = ⟨d - 5, by omega⟩ := Fin.ext ht_eq
          have h2 : (⟨t, by omega⟩ : Fin (d - 4 + 1)) = ⟨d - 5, by omega⟩ := Fin.ext ht_eq
          rw [heq_d, h1, h2]; exact hLeaf
        obtain ⟨hD_lt, hPD, hD_ne⟩ := unpack_checkLeafErr G.hn hLeaf'
        have hC_lt := hC_step hD_lt
        have hV_lane : ∀ j, lane (V ⟨t + 1, by omega⟩) j =
            if j < 2 ^ (t + 1) then
              maskPerm n (G.perm (lane (Gv ⟨t, by omega⟩) j % 16))
                (Nat.lor (lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) j) (lane (D ⟨t, by omega⟩) j))
            else 0 := by
          intro j
          rw [show (⟨t + 1, by omega⟩ : Fin (d - 4 + 1)) = (⟨t, by omega⟩ : Fin (d - 4)).succ from rfl,
              hV_eq]
          dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
          rw [lane_applyG4 G _ _ hC_lt j, lane_lor]
        refine ⟨?_, ?_, ?_⟩
        · intro j; rw [hV_lane j]
          split_ifs with hj
          · have hbi := G.perm_bijective (Nat.mod_lt (lane (Gv ⟨t, by omega⟩) j) (by omega))
            exact maskPerm_lt hn32 hbi.1 hbi.2 _
          · omega
        · intro hlt; omega
        · intro _ j hj
          rw [hV_lane j, if_pos hj]
          have hbi := G.perm_bijective (Nat.mod_lt (lane (Gv ⟨t, by omega⟩) j) (by omega))
          have hD_j : lane (D ⟨t, by omega⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj] at this
          rw [card_maskToFinset_maskPerm hn32 hbi.1 hbi.2]
          have hPD' : Nat.land (lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) j) (lane (D ⟨t, by omega⟩) j) = 0 := hPD j hj
          have hss := maskToFinset_ssubset_lor hD_j (hD_ne j hj) hPD'
          have hcard := Finset.card_lt_card hss
          rw [hP_lane j, if_pos hj, hprev_card (by omega) (j % 2 ^ t) (Nat.mod_lt j (by positivity))] at hcard
          rw [hP_lane j, if_pos hj]
          omega
  -- Define vertex mask m(v) for ALL v : TreeVertex d!
  let gTop (pre : List Bool) : Nat := G.mul (G.gRaw (wordIdx pre)) (G.inv G.g0)
  have hgTop_lt : ∀ pre : List Bool, pre.length = 4 → gTop pre < 16 := fun pre hlen =>
    G.mul_lt _ (G.gRaw_lt _ (by change wordIdx pre < 2 ^ 4; rw [← hlen]; exact wordIdx_lt pre)) _ (G.inv_lt _ G.g0_lt)
  let maskOf (v : TreeVertex d) : Nat :=
    if hle : v.val.length ≤ 4 then
      maskPerm n (G.perm (G.gRaw (wordIdx v.val))) (G.topS v.val.length)
    else
      let pre := v.val.take 4
      let suf := v.val.drop 4
      let acc := accumSuffix G Gv (gTop pre) suf (by simp [suf]; have := v.property; omega)
      maskPerm n (G.perm acc) (lane (V ⟨v.val.length - 4, by have := v.property; omega⟩) (wordIdx suf))
  -- Key agreement at length 4!
  have hmask4 : ∀ (v : TreeVertex d) (h4 : v.val.length = 4),
      maskOf v = maskPerm n (G.perm (gTop (v.val.take 4))) (lane (V ⟨0, by omega⟩) 0) := by
    intro v h4
    have hle : v.val.length ≤ 4 := by omega
    simp only [maskOf, dif_pos hle, h4]
    have htake : v.val.take 4 = v.val := List.take_of_length_le hle
    rw [htake, hV0]
    have hbi0 := G.perm_bijective G.g0_lt
    have hroot_lt : maskPerm n (G.perm G.g0) (G.topS 4) < 2 ^ n := maskPerm_lt hn32 hbi0.1 hbi0.2 (G.topS 4)
    have hlane0 : lane (maskPerm n (G.perm G.g0) (G.topS 4)) 0 = maskPerm n (G.perm G.g0) (G.topS 4) := by
      simp only [lane_eq_div_mod, mul_zero, pow_zero, Nat.div_one]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le hroot_lt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hlane0, G.maskPerm_mul (hgTop_lt v.val h4) G.g0_lt]
    have hgRaw_lt := G.gRaw_lt (wordIdx v.val) (by change wordIdx v.val < 2 ^ 4; rw [← h4]; exact wordIdx_lt v.val)
    have hmul_eq : G.mul (gTop v.val) G.g0 = G.gRaw (wordIdx v.val) := by
      simp only [gTop]
      rw [G.mul_assoc _ hgRaw_lt _ (G.inv_lt _ G.g0_lt) _ G.g0_lt,
          G.mul_inv_left _ G.g0_lt, G.mul_zero_right _ hgRaw_lt]
    rw [hmul_eq]
  -- Bounds and cardinality for maskOf v
  have hmask_lt : ∀ v : TreeVertex d, maskOf v < 2 ^ n := by
    intro v
    by_cases hle : v.val.length ≤ 4
    · simp only [maskOf, dif_pos hle]
      have hgw : wordIdx v.val < 16 := lt_of_lt_of_le (wordIdx_lt v.val) (Nat.pow_le_pow_right (by omega) hle)
      have hbi := G.perm_bijective (G.gRaw_lt _ hgw)
      exact maskPerm_lt hn32 hbi.1 hbi.2 _
    · simp only [maskOf, dif_neg hle]
      have hpre4 : (v.val.take 4).length = 4 := by simp; omega
      have hacc := accumSuffix_lt G Gv (hgTop_lt _ hpre4) (v.val.drop 4) (by simp; have := v.property; omega)
      have hbi := G.perm_bijective hacc
      exact maskPerm_lt hn32 hbi.1 hbi.2 _
  have hmask_card : ∀ v : TreeVertex d,
      (v.val.length < d → (maskToFinset n (maskOf v)).card = v.val.length) ∧
      (v.val.length = d → d ≤ (maskToFinset n (maskOf v)).card) := by
    intro v
    by_cases hle : v.val.length ≤ 4
    · refine ⟨fun _ => ?_, fun heq => by omega⟩
      simp only [maskOf, dif_pos hle]
      have hgw : wordIdx v.val < 16 := lt_of_lt_of_le (wordIdx_lt v.val) (Nat.pow_le_pow_right (by omega) hle)
      have hbi := G.perm_bijective (G.gRaw_lt _ hgw)
      rw [card_maskToFinset_maskPerm hn32 hbi.1 hbi.2, G.topS_card _ hle]
    · have hpre4 : (v.val.take 4).length = 4 := by simp; omega
      have hacc := accumSuffix_lt G Gv (hgTop_lt _ hpre4) (v.val.drop 4) (by simp; have := v.property; omega)
      have hbi := G.perm_bijective hacc
      have hsuf_lt : wordIdx (v.val.drop 4) < 2 ^ (v.val.length - 4) := by
        simpa using wordIdx_lt (v.val.drop 4)
      have hb := hbound (v.val.length - 4) (by have := v.property; omega)
      refine ⟨fun hlt => ?_, fun heq => ?_⟩
      · simp only [maskOf, dif_neg hle]
        rw [card_maskToFinset_maskPerm hn32 hbi.1 hbi.2, hb.2.1 (by omega) _ hsuf_lt]; omega
      · simp only [maskOf, dif_neg hle]
        rw [card_maskToFinset_maskPerm hn32 hbi.1 hbi.2]
        exact hb.2.2 (by omega) _ hsuf_lt
  let f : TreeVertex d → Finset (Fin n) := fun v => maskToFinset n (maskOf v)
  have hf_inj : Function.Injective f := by
    intro u v huv
    have hcard_eq : (f u).card = (f v).card := congrArg Finset.card huv
    have hlen : u.val.length = v.val.length := by
      by_cases hu : u.val.length < d <;> by_cases hv : v.val.length < d
      · have c1 : (f u).card = u.val.length := (hmask_card u).1 hu
        have c2 : (f v).card = v.val.length := (hmask_card v).1 hv; omega
      · have c1 : (f u).card = u.val.length := (hmask_card u).1 hu
        have c2 : d ≤ (f v).card := (hmask_card v).2 (by have := v.property; omega); omega
      · have c1 : d ≤ (f u).card := (hmask_card u).2 (by have := u.property; omega)
        have c2 : (f v).card = v.val.length := (hmask_card v).1 hv; omega
      · have := u.property; have := v.property; omega
    have hmeq : maskOf u = maskOf v := maskToFinset_injective (hmask_lt u) (hmask_lt v) huv
    by_cases hle : u.val.length ≤ 4
    · have hle_v : v.val.length ≤ 4 := by omega
      simp only [maskOf, dif_pos hle, dif_pos hle_v, hlen] at hmeq
      have hidx := G.top_inj v.val.length hle_v (wordIdx u.val) (by rw [← hlen]; exact wordIdx_lt u.val)
        (wordIdx v.val) (wordIdx_lt v.val) hmeq
      exact Subtype.ext (wordIdx_injective hlen hidx)
    · have hle_v : ¬ (v.val.length ≤ 4) := by omega
      simp only [maskOf, dif_neg hle, dif_neg hle_v] at hmeq
      set t := u.val.length - 4
      have ht_pos : 1 ≤ t := by omega
      have ht_le : t ≤ d - 4 := by have := u.property; omega
      have ht_v : v.val.length - 4 = t := by omega
      set au := accumSuffix G Gv (gTop (u.val.take 4)) (u.val.drop 4) (by simp; have := u.property; omega)
      set av := accumSuffix G Gv (gTop (v.val.take 4)) (v.val.drop 4) (by simp; have := v.property; omega)
      have hau : au < 16 := accumSuffix_lt G Gv (hgTop_lt _ (by simp; omega)) _ _
      have hav : av < 16 := accumSuffix_lt G Gv (hgTop_lt _ (by simp; omega)) _ _
      set xu := lane (V ⟨t, by omega⟩) (wordIdx (u.val.drop 4))
      set xv := lane (V ⟨t, by omega⟩) (wordIdx (v.val.drop 4))
      have hmeq' : maskPerm n (G.perm au) xu = maskPerm n (G.perm av) xv := by
        simpa [t, ht_v, au, av, xu, xv] using hmeq
      -- Multiply both sides on left by G.inv av!
      have hxv_eq : xv = maskPerm n (G.perm (G.mul (G.inv av) au)) xu := by
        have h1 := congrArg (maskPerm n (G.perm (G.inv av))) hmeq'
        have hxv_lt : xv < 2 ^ n := by
          have := (hbound t ht_le).1 (wordIdx (v.val.drop 4))
          rwa [if_pos (by simpa [t, ht_v] using wordIdx_lt (v.val.drop 4))] at this
        rw [G.maskPerm_mul (G.inv_lt av hav) hau, G.maskPerm_mul (G.inv_lt av hav) hav,
            G.mul_inv_left av hav, G.maskPerm_zero hxv_lt] at h1
        exact h1.symm
      have hxu_lt : xu < 2 ^ n := by
        have := (hbound t ht_le).1 (wordIdx (u.val.drop 4))
        rwa [if_pos (by simpa [t] using wordIdx_lt (u.val.drop 4))] at this
      have hcan := canon_of_checkCanonErr_aux G (V ⟨t, by omega⟩) (hbound t ht_le).1 15 (by omega)
        (by
          have hcanon_t := hCanon ⟨t - 1, by omega⟩
          have h1 : (⟨t - 1, by omega⟩ : Fin (d - 4)).succ = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
          have h2 : (⟨t - 1, by omega⟩ : Fin (d - 4)).val + 1 = t := by dsimp; omega
          rw [h1, h2] at hcanon_t; exact hcanon_t)
      have hxu_can : ∀ h, 1 ≤ h → h < 16 → xu < maskPerm n (G.perm h) xu := fun h h1 h16 =>
        hcan h h1 (by omega) (wordIdx (u.val.drop 4)) (by simpa [t] using wordIdx_lt (u.val.drop 4))
      have hxv_can : ∀ h, 1 ≤ h → h < 16 → xv < maskPerm n (G.perm h) xv := fun h h1 h16 =>
        hcan h h1 (by omega) (wordIdx (v.val.drop 4)) (by simpa [t, ht_v] using wordIdx_lt (v.val.drop 4))
      obtain ⟨hg_zero, hxv_xu⟩ := canon_unique G hxu_lt (G.mul_lt _ (G.inv_lt av hav) _ hau) hxu_can hxv_can hxv_eq
      -- From hxv_xu and hNodup: wordIdx (u.val.drop 4) = wordIdx (v.val.drop 4), hence u.drop 4 = v.drop 4!
      have hV27 : ∀ j, lane (V ⟨t, by omega⟩) j < if j < 2 ^ t then 2 ^ 27 else 1 := fun j => by
        have := (hbound t ht_le).1 j; split_ifs at this ⊢ <;> omega
      have hnod := nodup_of_checkNodupErr hV27 (by
        have hnod_t := hNodup ⟨t - 1, by omega⟩
        have h1 : (⟨t - 1, by omega⟩ : Fin (d - 4)).succ = ⟨t, by omega⟩ := Fin.ext (by dsimp; omega)
        have h2 : (⟨t - 1, by omega⟩ : Fin (d - 4)).val + 1 = t := by dsimp; omega
        rw [h1, h2] at hnod_t; exact hnod_t)
      have hidx_fin : (⟨wordIdx (u.val.drop 4), by simpa [t] using wordIdx_lt (u.val.drop 4)⟩ : Fin (2 ^ t)) =
                      ⟨wordIdx (v.val.drop 4), by simpa [t, ht_v] using wordIdx_lt (v.val.drop 4)⟩ :=
        hnod hxv_xu.symm
      have hsuf_eq : u.val.drop 4 = v.val.drop 4 :=
        wordIdx_injective (by simp; omega) (congrArg Fin.val hidx_fin)
      -- From hg_zero: au = av!
      have hau_eq_av : au = av := by
        have h1 := congrArg (G.mul av) hg_zero
        rw [← G.mul_assoc av hav _ (G.inv_lt av hav) au hau, G.mul_inv_right av hav,
            G.mul_zero_left au hau, G.mul_zero_right av hav] at h1
        exact h1
      -- Since u.drop 4 = v.drop 4, accumSuffix_right_cancel gives gTop (u.take 4) = gTop (v.take 4)!
      have hacc_eq : accumSuffix G Gv (gTop (u.val.take 4)) (u.val.drop 4) (by simp; have := u.property; omega) =
                     accumSuffix G Gv (gTop (v.val.take 4)) (u.val.drop 4) (by simp; have := u.property; omega) := by
        simpa [au, av, hsuf_eq] using hau_eq_av
      have hgTop_eq : gTop (u.val.take 4) = gTop (v.val.take 4) :=
        accumSuffix_right_cancel G Gv (hgTop_lt _ (by simp; omega)) (hgTop_lt _ (by simp; omega)) _ _ hacc_eq
      -- Cancel inv g0 on right to get gRaw (wordIdx (u.take 4)) = gRaw (wordIdx (v.take 4))!
      have hgw_u : wordIdx (u.val.take 4) < 16 := by
        have h4 : (u.val.take 4).length = 4 := by simp; omega
        simpa [h4] using wordIdx_lt (u.val.take 4)
      have hgw_v : wordIdx (v.val.take 4) < 16 := by
        have h4 : (v.val.take 4).length = 4 := by simp; omega
        simpa [h4] using wordIdx_lt (v.val.take 4)
      have hgRaw_eq : G.gRaw (wordIdx (u.val.take 4)) = G.gRaw (wordIdx (v.val.take 4)) := by
        have h1 := congrArg (fun x => G.mul x G.g0) hgTop_eq
        simp only [gTop] at h1
        rw [G.mul_assoc _ (G.gRaw_lt _ hgw_u) _ (G.inv_lt _ G.g0_lt) _ G.g0_lt,
            G.mul_assoc _ (G.gRaw_lt _ hgw_v) _ (G.inv_lt _ G.g0_lt) _ G.g0_lt,
            G.mul_inv_left _ G.g0_lt, G.mul_zero_right _ (G.gRaw_lt _ hgw_u),
            G.mul_zero_right _ (G.gRaw_lt _ hgw_v)] at h1
        exact h1
      have hpre_eq : u.val.take 4 = v.val.take 4 :=
        wordIdx_injective (by simp; omega) (G.gRaw_inj _ hgw_u _ hgw_v hgRaw_eq)
      apply Subtype.ext
      rw [← List.take_append_drop 4 u.val, ← List.take_append_drop 4 v.val, hpre_eq, hsuf_eq]
  -- Now prove strict monotonicity along every edge v -> v ++ [b]!
  refine ⟨⟨f, hf_inj⟩, ?_⟩
  intro v b hv
  let u : TreeVertex d := ⟨v.val ++ [b], by simpa using Nat.succ_le_of_lt hv⟩
  show maskToFinset n (maskOf v) ⊂ maskToFinset n (maskOf u)
  by_cases hlt4 : v.val.length < 4
  · have hle_v : v.val.length ≤ 4 := by omega
    have hle_u : u.val.length ≤ 4 := by simp [u]; omega
    simp only [maskOf, dif_pos hle_v, dif_pos hle_u]
    have hulen : u.val.length = v.val.length + 1 := by simp [u]
    have huidx : wordIdx u.val = wordIdx v.val + if b then 2 ^ v.val.length else 0 :=
      wordIdx_append_singleton v.val b
    rw [hulen, huidx]
    obtain ⟨hand, hne⟩ := G.top_step v.val.length hlt4 (wordIdx v.val) (wordIdx_lt v.val) b
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro i hi
      simp only [maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have htb := congrArg (fun x => x.testBit i.val) hand
      rw [nat_land_eq, Nat.testBit_and, hi, Bool.true_and] at htb
      exact htb
    · intro heq
      have hgw1 : wordIdx v.val < 16 := lt_of_lt_of_le (wordIdx_lt v.val) (Nat.pow_le_pow_right (by omega) hle_v)
      have hgw2 : wordIdx u.val < 16 := lt_of_lt_of_le (wordIdx_lt u.val) (Nat.pow_le_pow_right (by omega) hle_u)
      have hb1 := G.perm_bijective (G.gRaw_lt _ hgw1)
      have hb2 := G.perm_bijective (G.gRaw_lt _ hgw2)
      rw [← huidx] at heq
      have h1 := maskToFinset_injective (maskPerm_lt hn32 hb1.1 hb1.2 _) (maskPerm_lt hn32 hb2.1 hb2.2 _) heq
      rw [huidx] at h1
      exact hne h1
  · -- v.val.length ≥ 4!
    have hge4 : 4 ≤ v.val.length := by omega
    have hu_nle4 : ¬ (u.val.length ≤ 4) := by simp [u]; omega
    set t := v.val.length - 4
    have ht_lt : t < d - 4 := by omega
    have hpre_u : u.val.take 4 = v.val.take 4 := List.take_append_of_le_length hge4
    have hsuf_u : u.val.drop 4 = v.val.drop 4 ++ [b] := List.drop_append_of_le_length hge4
    have hsuf_len : (v.val.drop 4).length = t := by simp [t]
    have hpre4 : (v.val.take 4).length = 4 := by simp; omega
    -- Uniform formula for maskOf v whether v.val.length = 4 or > 4!
    have hmv : maskOf v =
        maskPerm n (G.perm (accumSuffix G Gv (gTop (v.val.take 4)) (v.val.drop 4) (by simp; omega)))
          (lane (V ⟨t, by omega⟩) (wordIdx (v.val.drop 4))) := by
      by_cases h4 : v.val.length = 4
      · have hdrop : v.val.drop 4 = [] := List.drop_eq_nil_of_le (by omega)
        rw [hmask4 v h4]
        have ht0 : (⟨t, by omega⟩ : Fin (d - 4 + 1)) = ⟨0, by omega⟩ := Fin.ext (by dsimp [t]; omega)
        have hacc0 : accumSuffix G Gv (gTop (v.val.take 4)) (v.val.drop 4) (by simp; omega) = gTop (v.val.take 4) :=
          accumSuffix_of_nil G Gv _ hdrop _
        have hidx0 : wordIdx (v.val.drop 4) = 0 := by rw [hdrop]; rfl
        rw [ht0, hacc0, hidx0]
      · have hnle : ¬ (v.val.length ≤ 4) := by omega
        simp only [maskOf, dif_neg hnle]; rfl
    have hmu : maskOf u =
        maskPerm n (G.perm (accumSuffix G Gv (gTop (v.val.take 4)) (v.val.drop 4 ++ [b]) (by simp; omega)))
          (lane (V ⟨t + 1, by omega⟩) (wordIdx (v.val.drop 4 ++ [b]))) := by
      simp only [maskOf, dif_neg hu_nle4, hpre_u, hsuf_u]
      have hlen_u : u.val.length - 4 = t + 1 := by simp [u, t]; omega
      have hfin : (⟨u.val.length - 4, by have := u.property; omega⟩ : Fin (d - 4 + 1)) = ⟨t + 1, by omega⟩ :=
        Fin.ext hlen_u
      rw [hfin]
    rw [hmv, hmu]
    set aPrev := accumSuffix G Gv (gTop (v.val.take 4)) (v.val.drop 4) (by simp; omega)
    have haPrev : aPrev < 16 := accumSuffix_lt G Gv (hgTop_lt _ hpre4) _ _
    set j := wordIdx (v.val.drop 4 ++ [b])
    have hj_lt : j < 2 ^ (t + 1) := by
      have := wordIdx_lt (v.val.drop 4 ++ [b]); simpa [j, hsuf_len] using this
    have hj_mod : j % 2 ^ t = wordIdx (v.val.drop 4) := by
      simp only [j, wordIdx_append_singleton, hsuf_len]
      have hlt : wordIdx (v.val.drop 4) < 2 ^ t := by simpa [hsuf_len] using wordIdx_lt (v.val.drop 4)
      cases b
      · simp [Nat.mod_eq_of_lt hlt]
      · simp [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    set gStep := lane (Gv ⟨t, ht_lt⟩) j % 16
    have hgStep : gStep < 16 := Nat.mod_lt _ (by omega)
    have hacc_u : accumSuffix G Gv (gTop (v.val.take 4)) (v.val.drop 4 ++ [b]) (by simp; omega) =
        G.mul aPrev (G.inv gStep) := by
      have := accumSuffix_append G Gv (gTop (v.val.take 4)) (v.val.drop 4) b (by omega)
      simpa [aPrev, gStep, j, hsuf_len] using this
    rw [hacc_u]
    -- Unpack lane of V ⟨t + 1⟩ at j!
    have hP_lane : ∀ r, lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) r =
        if r < 2 ^ (t + 1) then lane (V ⟨t, by omega⟩) (r % 2 ^ t) else 0 := by
      intro r
      simpa using lane_dupHalf (t + 1) (V ⟨t, by omega⟩) r (by omega) (fun i hi => by
        have := (hbound t (by omega)).1 i; rw [if_neg (by simp at hi; omega)] at this; omega)
    have hD_props : (∀ r, lane (D ⟨t, ht_lt⟩) r < if r < 2 ^ (t + 1) then 2 ^ n else 1) ∧
        Nat.land (lane (dupHalf (t + 1) (V ⟨t, by omega⟩)) j) (lane (D ⟨t, ht_lt⟩) j) = 0 ∧
        lane (D ⟨t, ht_lt⟩) j ≠ 0 := by
      by_cases ht1 : t + 1 < d - 4
      · obtain ⟨h1, h2, h3, _⟩ := unpack_checkIntErr G.hn (hInt ⟨t, ht_lt⟩ ht1)
        exact ⟨h1, h2 j hj_lt, h3 j hj_lt⟩
      · have ht_eq : t = d - 5 := by omega
        have hLeaf' : checkLeafErr n (t + 1) (dupHalf (t + 1) (V ⟨t, by omega⟩)) (D ⟨t, ht_lt⟩) = 0 := by
          have h1 : (⟨t, ht_lt⟩ : Fin (d - 4)) = ⟨d - 5, by omega⟩ := Fin.ext ht_eq
          have h2 : (⟨t, by omega⟩ : Fin (d - 4 + 1)) = ⟨d - 5, by omega⟩ := Fin.ext ht_eq
          rw [show t + 1 = d - 4 by omega, h1, h2]; exact hLeaf
        obtain ⟨h1, h2, h3⟩ := unpack_checkLeafErr G.hn hLeaf'
        exact ⟨h1, h2 j hj_lt, h3 j hj_lt⟩
    obtain ⟨hD_lt, hPD_j, hD_ne_j⟩ := hD_props
    have hC_lt : ∀ r, lane (Nat.lor (dupHalf (t + 1) (V ⟨t, by omega⟩)) (D ⟨t, ht_lt⟩)) r <
        if r < 2 ^ (t + 1) then 2 ^ n else 1 := by
      intro r; rw [lane_lor, hP_lane r]
      by_cases hr : r < 2 ^ (t + 1)
      · rw [if_pos hr, if_pos hr]
        have hP_r : lane (V ⟨t, by omega⟩) (r % 2 ^ t) < 2 ^ n := by
          have := (hbound t (by omega)).1 (r % 2 ^ t)
          rwa [if_pos (Nat.mod_lt r (by positivity))] at this
        have hD_r : lane (D ⟨t, ht_lt⟩) r < 2 ^ n := by have := hD_lt r; rwa [if_pos hr] at this
        apply Nat.lt_pow_two_of_testBit; intro bit hbit
        rw [nat_lor_eq, Nat.testBit_or,
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hP_r (Nat.pow_le_pow_right (by omega) hbit)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hD_r (Nat.pow_le_pow_right (by omega) hbit))]
        rfl
      · rw [if_neg hr, if_neg hr]
        have hD0 : lane (D ⟨t, ht_lt⟩) r = 0 := by have := hD_lt r; rw [if_neg hr] at this; omega
        rw [hD0]; decide
    have hV_j : lane (V ⟨t + 1, by omega⟩) j =
        maskPerm n (G.perm gStep) (Nat.lor (lane (V ⟨t, by omega⟩) (wordIdx (v.val.drop 4))) (lane (D ⟨t, ht_lt⟩) j)) := by
      have hs := hstep ⟨t, ht_lt⟩
      rw [show (⟨t + 1, by omega⟩ : Fin (d - 4 + 1)) = (⟨t, ht_lt⟩ : Fin (d - 4)).succ from rfl, hs]
      dsimp only [Fin.castSucc, Fin.castAdd, Fin.castLE]
      rw [lane_applyG4 G _ _ hC_lt j, if_pos hj_lt, lane_lor, hP_lane j, if_pos hj_lt, hj_mod]
    rw [hV_j, G.maskPerm_mul (G.mul_lt _ haPrev _ (G.inv_lt _ hgStep)) hgStep,
        G.mul_assoc _ haPrev _ (G.inv_lt _ hgStep) _ hgStep,
        G.mul_inv_left _ hgStep, G.mul_zero_right _ haPrev]
    have hbi := G.perm_bijective haPrev
    apply ssubset_maskPerm hn32 hbi.1 hbi.2
    have hD_j : lane (D ⟨t, ht_lt⟩) j < 2 ^ n := by have := hD_lt j; rwa [if_pos hj_lt] at this
    rw [hP_lane j, if_pos hj_lt, hj_mod] at hPD_j
    exact maskToFinset_ssubset_lor hD_j hD_ne_j hPD_j

-- =========================================================================
-- Section 9: Concrete Group Instances Q8_o_Z4 (n = 22) and Q16 (n = 27)
-- =========================================================================

def mulQ16 (g x : Nat) : Nat :=
  let k := Nat.mod g 8
  let e := Nat.div g 8
  let l := Nat.mod x 8
  let f := Nat.div x 8
  let nk := Nat.mod (Nat.add (Nat.add k (if Nat.beq e 1 then Nat.sub 8 l else l))
                             (if Nat.beq (Nat.land e f) 1 then 4 else 0)) 8
  Nat.lor (Nat.shiftLeft (Nat.xor e f) 3) nk

def invQ16 (g : Nat) : Nat :=
  let k := Nat.mod g 8
  let e := Nat.div g 8
  if Nat.beq e 0 then Nat.mod (Nat.sub 8 k) 8
  else Nat.lor 8 (Nat.mod (Nat.add k 4) 8)

def permQ16 (g i : Nat) : Nat :=
  let k := Nat.mod g 8
  let e := Nat.div g 8
  if Nat.blt i 2 then Nat.xor i e
  else if Nat.blt i 4 then Nat.add 2 (Nat.xor (Nat.sub i 2) (Nat.mod k 2))
  else if Nat.blt i 8 then
    let z := Nat.sub i 4
    Nat.add 4 (Nat.mod (Nat.add k (if Nat.beq e 1 then Nat.sub 4 z else z)) 4)
  else if Nat.blt i 24 then Nat.add 8 (mulQ16 g (Nat.sub i 8))
  else i

def topSQ16 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 21
  | _ => 277

def gRawQ16 (w : Nat) : Nat :=
  let b0 := Nat.mod w 2
  let b1 := Nat.mod (Nat.div w 2) 2
  let b2 := Nat.mod (Nat.div w 4) 2
  let b3 := Nat.mod (Nat.div w 8) 2
  Nat.add (Nat.mul 8 b0) (Nat.add (Nat.mul 4 b3) (Nat.add (Nat.mul 2 b2) b1))

def mulQ8 (g x : Nat) : Nat :=
  let k := Nat.mod g 4
  let e := Nat.div g 4
  let l := Nat.mod x 4
  let f := Nat.div x 4
  let nk := Nat.mod (Nat.add (Nat.add k (if Nat.beq e 1 then Nat.sub 4 l else l))
                             (if Nat.beq (Nat.land e f) 1 then 2 else 0)) 4
  Nat.lor (Nat.shiftLeft (Nat.xor e f) 2) nk

def mulQ8Z4 (a b : Nat) : Nat :=
  let g1 := Nat.mod a 8; let r1 := Nat.div a 8
  let g2 := Nat.mod b 8; let r2 := Nat.div b 8
  let g := mulQ8 g1 g2
  let g' := if Nat.beq (Nat.land r1 r2) 1 then mulQ8 g 2 else g
  Nat.lor (Nat.shiftLeft (Nat.xor r1 r2) 3) g'

def invQ8Z4 (a : Nat) : Nat :=
  let g := Nat.mod a 8; let r := Nat.div a 8
  let k := Nat.mod g 4; let e := Nat.div g 4
  let gi := if Nat.beq e 0 then Nat.mod (Nat.sub 4 k) 4 else Nat.lor 4 (Nat.mod (Nat.add k 2) 4)
  let gi' := if Nat.beq r 1 then mulQ8 gi 2 else gi
  Nat.lor (Nat.shiftLeft r 3) gi'

def permQ8Z4 (idx i : Nat) : Nat :=
  let g := Nat.mod idx 8
  let r := Nat.div idx 8
  let k := Nat.mod g 4
  let e := Nat.div g 4
  if Nat.blt i 2 then Nat.xor i e
  else if Nat.blt i 4 then Nat.add 2 (Nat.xor (Nat.sub i 2) (Nat.mod k 2))
  else if Nat.blt i 6 then Nat.add 4 (Nat.xor (Nat.sub i 4) r)
  else if Nat.blt i 14 then
    let y := mulQ8 g (Nat.sub i 6)
    Nat.add 6 (if Nat.beq r 1 then mulQ8 y 4 else y)
  else if Nat.blt i 22 then
    let y := mulQ8 g (Nat.sub i 14)
    Nat.add 14 (if Nat.beq r 1 then mulQ8 y 1 else y)
  else i

def topSQ8Z4 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 5
  | 3 => 21
  | _ => 85

def gRawQ8Z4 (w : Nat) : Nat :=
  let b0 := Nat.mod w 2
  let b1 := Nat.mod (Nat.div w 2) 2
  let b2 := Nat.mod (Nat.div w 4) 2
  let b3 := Nat.mod (Nat.div w 8) 2
  Nat.add (Nat.mul 8 b2) (Nat.add (Nat.mul 4 b0) (Nat.add (Nat.mul 2 b3) b1))

def grpQ16 (g0 : Nat) (hg0 : g0 < 16) : SymGroup16 27 where
  hn := le_rfl
  mul := mulQ16
  inv := invQ16
  perm := permQ16
  topS := topSQ16
  gRaw := gRawQ16
  g0 := g0
  mul_lt := by decide
  inv_lt := by decide
  g0_lt := hg0
  mul_assoc := by decide
  mul_zero_left := by decide
  mul_zero_right := by decide
  mul_inv_left := by decide
  mul_inv_right := by decide
  perm_lt := by decide
  perm_zero := by decide
  perm_mul := by decide
  gen_factor := by decide
  topS_lt := by decide
  topS_card := by intro i hi; interval_cases i <;> decide
  gRaw_lt := by decide
  gRaw_inj := by decide
  top_step := by decide
  top_inj := by decide

def grpQ8Z4 (g0 : Nat) (hg0 : g0 < 16) : SymGroup16 22 where
  hn := by omega
  mul := mulQ8Z4
  inv := invQ8Z4
  perm := permQ8Z4
  topS := topSQ8Z4
  gRaw := gRawQ8Z4
  g0 := g0
  mul_lt := by decide
  inv_lt := by decide
  g0_lt := hg0
  mul_assoc := by decide
  mul_zero_left := by decide
  mul_zero_right := by decide
  mul_inv_left := by decide
  mul_inv_right := by decide
  perm_lt := by decide
  perm_zero := by decide
  perm_mul := by decide
  gen_factor := by decide
  topS_lt := by decide
  topS_card := by intro i hi; interval_cases i <;> decide
  gRaw_lt := by decide
  gRaw_inj := by decide
  top_step := by decide
  top_inj := by decide


-- =========================================================================
-- Section 10: Packed Certificate Data & Five Embedding Proofs
-- =========================================================================

-- Certificate c7: d=7, n=10, h=0
def c7_root : Nat := 0
def c7_b1 : Nat := 0x400
def c7_b2 : Nat := 0x8050906
def c7_b3 : Nat := 0x509020506010303
def c7_b4 : Nat := 0x1080508070207010303000709090104
def c7_b5 : Nat := 0x1010402080007020405080503020207070702010706080708070302060801
def c7_b6 : Nat := 0x9070803000408040006060401040505030606090203010506070804030807090303060109090202010801020307000800040104050802070202050201070502
def c7_leafZ : Nat := 0xd03060d090c040c0c0c0c08020d060e06040404020a04040202030b030902060c04040c0207060802060608030206060702030502050202020502040202040605010205020502030204020201020302010101020101010101010101010101010303020201020101010202010101010101010201010101010101010101010101

-- Certificate c10: d=10, n=14, h=0
def c10_root : Nat := 0
def c10_b1 : Nat := 0xb00
def c10_b2 : Nat := 0x7050306
def c10_b3 : Nat := 0x90c080d02020108
def c10_b4 : Nat := 0x3080409080a0d0305040c0b0d0b0207
def c10_b5 : Nat := 0xa0b07020608050501090901040d0d0c020d020a010604020d030a0808070009
def c10_b6 : Nat := 0x10a0c050c070709000b000c060a0a0500030907090c000c030a0d070c0606010401050303090c0106010605010409040604000b0001080a0c0909030a0d0502
def c10_b7 : Nat := 0xc070a0c0101080a0d08010709090c090d0201040c0b09010a08070406040c0301020c0c050c0a07040a02080606080b01010c010407000506010009030a0605080d01040a04060b0c0607040a01060a0c090a05050d0a070202040a040c040a00030901040b07040a02040c050c0a010007050c0909050b0407060c01080d0d
def c10_b8 : Nat := 0x203060b0d0d0a0b060a0d030304040b080105020d0402040007090305030a0c05060a040c0106040c0d0102000705030c0a0d030c04070c030a02020009070300070a08010108010a0301090c0404010d0a0104060705040a07050909080a0d060a0a0c0d06020c000a0d04090606090c0106010c03000708080705060406030501020105030204080d040a0808080d0407000c0409070d080d060900090d040c0d060a0a07090d0806050a0c0a0c0a04020a04060d020d020d04010c030c0c0d04050309060a0704080d08090c0c030a020d030a080c0106060104030a0c030d090204010c040a040802070609070b01060c05050d06010a0b010a040a0905
def c10_b9 : Nat := 0x80900080903040d03020a04050c0501010a060300080c0901010405040c090d0d0909070d06080c0a0704040901040d00060907050c0c0401080d0504040c0402060d0a0d0d000d040a0a03050c07020a0b06010d040701000d02030a0a08040c06010a0001090d020b0107000a050a0d09070806040709020a0d01090c0a04060901040409040d0c0307080a01050a01010a010d040c09060704030903070d06070a080d0107020c030a09000805090509060509030909010a020a0001040a0001090800010401060a06020507070b06060602060107050009020500030d02020d0a050d060809030607020801060308030604040b00050106070400090c040602010a040902070401040a0103090305040c010a010a0a0602050a0a0a070a0204020a040d0409020205090a030a05080901040a0b06010402010c010c04010403000103090c040d0d0d0703080503050105030301090a0c01060500030702010900070c03060a0307050a0a070402040a090303070a040a0204020003040a020309070a0b060b04070609030400010c0a05020a01050404090102040a0a0c02060d0b040406090d0707070a0307020c07050205040507080701020504090405070a0b0d03080403070a090c0805090107000c0304050d0c0d09090a040a0d06060d0c0a03020708030d0309060c0a04010d070c0c090d020a02050906070c
def c10_leafZ : Nat := packTree 1 4096 [
  0x201030102050201050403050101020104010602030105050302010401060101010201020101020201010304070602010502020301050302010101020202040803010101020104030101010101030402020102010101040601010101010205020301020305020204060101020502040101010701020304010101010201010303010102020102030101010301010303010402020202010201010101010106040101010101010101010202010101020201020101010203010101020201010201010101010201020105030101020101020102010101010101010102020101010101010101010201010101040103010301010101030101010201010101010201010101030101020101010301010101020101010301010103030401010101010401010101010101030102010102010102010101010202020201030101030101030601010101010101010301010201010202010101010101010101010101010101010201020101010102010101010101010203020102020101010301010102010101020101010101010101010101010101010201010101010102010101010101010101020101010101010101010103010101020101010101010101010101010101010101010101010201010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101,
  0x411110404160c0419080512040204141a0d1a12121013151414020c0814120204140a04081105140a040a19181a0a081904121116150e14081202121208171819030410041415141310110b020a0e120302040c08040e140a060405020c18040c02080414140606081106040e05080c02021a0213040c1004040209020a130c08080c0a08180c0408051404020a0502150b160304020a090204020804160c06040908020410050f081204040c0c04030e0a0c05040e0d0804040402030c150902020404041304140a04020a0202060a08020206080403140c04040402080a1208040a040c08060e0410040a0804060c14020c020d040c0f0408020209020204060806020402060908080302060a020804090406020e0b0e020c0202020e0a09020c04020204040a08050809020c0204020407070a0a0a0e020d050405060e08080306050204050c05050402040a0405050408030a03060402080202020a0b040404090704040404060a0204020204060a0308030a0802040207020602090b040405040602020402080304020204040302020b0203030605020203040504060404040202040202020204020503060404020502040a020902020204090202060402020406020a02040602020302040402030202020402040502020203020205030202020302050404020602050202020406040302020204020202020202040a02
]

-- Certificate c13: d=13, n=18, h=0
def c13_root : Nat := 0
def c13_b1 : Nat := 0x700
def c13_b2 : Nat := 0xf04100a
def c13_b3 : Nat := 0xb0f0002030d0d0e
def c13_b4 : Nat := 0xe090c0105110003110c0b1002010905
def c13_b5 : Nat := 0x107080f010a060d050305110a0e0e02060b040304080c0b00110d070b02050f
def c13_b6 : Nat := 0xc0a06040c0e09090306110b0609041104060f110a050a020c0d0c110c03080c0a0d1109080702050a08060c0907111002100505020b010d0601040f10110c04
def c13_b7 : Nat := 0xd08040b0008010406010d0408060c0410110e0809070e080d030309000f010610010b070e10090c090e0106110a0311080c11070b050a100e070e0d09070a0d00110206090c0a010c050201100c0a080c030a0e0109080f090806030d0b0211050601050b06030700090e0d0d030603010d0b0d0e060206100e08050e060808
def c13_b8 : Nat := 0x40c0a08080f03060810090f0005050b080102070c0c09090507040b090e1108090b030c020c050401070a01050b08010c010e0c0d03060f090a020e0505110b0802040c0b09080b0607010e0d07030703020b0410020e0c100909060809040910030b0b040f01010806010900060004090c09040c0a11110a02110c060e0b02100b01070e020f020a0b030d0e0f020c090509090d0e0510060b0e01100c0e04040a0a0e110304060d100304080802090d060f0b000f030408090511110a01010210030e0007020404010c040c100106100e0e08020a01050a02080e110801100c0505080e050e08040b02080b100f0d040e0611090c051002050a0101080a07
def c13_b9 : Nat := 0x21003050a01080f000d08070b0a0f08050a0b0c010a03050e0a090e04090b0b081104040d03110904020d090b0204080505080e1109040905050c0b080b000206060b08080b11080211090c05050f0d080a03070b03040d0d060a05060c11070d0b06110d080f1001050f0405050b06080203091005040c090b01080d0a04100006090d04100e07010708060505050d0308060411030209040e11030d070f0900060f0d0c0101040e0a0a0504060c010511020c060c0b080c080a010c090b0c030d04090b09030b08100d090806110901020509080109010407030c0810060b10030f0e00101101030e080b040b0c09110c11040a0e0a050e1009030a030e0d110d0509020b11080d11040c0d0b06010002010610060b0c0309060d0605031006100906090b03070c0d080310060a07090a0d061001110104060604060f0206040e0f1010060f05100a030f110f0c03051006100d0f0f110503020401060a020902030606030b0f090711030c0c050705080e100d09080f010a020b080c0f0c03030e0c06090c060c0a04050411010b080303050801060601010508080a001111030e101008080106060908000901040a0103040c0706110d1008050d08110b090501080d010e1109020e080b0305011101110b110c0e06020e090f0e0a0e0d00100a0702020f0606060305080203080906010e0603030903090f06090b030b
def c13_b10 : Nat := packTree 1 4096 [
  0xa0109100d0c0b11100e0e080c0303030d1008040e020606080201060a080a0d0308060510080f080d11090e0c08010304080304090e02110c0d010c000c03090a0c0e0b060f0e0c0e0e080d0e02080b0911080f080c06040e100f09040701081108090d0a1008060d0d040f0b02080f110a0208110309070e060e09050b020b08020303110103080209020901100f0f0d10020c000908040205090f0406040b020b0d030d02050208020c030c0f080c0c030608111004020a05020e04060410060205050808010c0e09010c050a020c080802040c0e11090e090a01100c0f0704010d0d1009051101050a0f100f02110a03030c0b100b0f050b060c0d0f0b010505110511100211020802050407080f1103050b020f0107080b0f08110906090d020a0e0a0908090e0a040f08100504000d02110009040901020f030a100307110d090804021107080e0a0601080206010e0e060c100908010e040e06050003000b0d11110b0f0203110304061103090d1106070001060c0d10030909080101110e110d100b0808010509031002060100080a060e060b0f0402110c111003010310030c0609010b03050f0b04100c060402080908020f0705030c0b000f020204020a0b02020407081009090e060c0b090c080908060304010b020c05060c09020b0f1100030c09090a040b0606080f080a0d04080f0e050e10030b0a050401,
  0x50e0e1106030c100a080c0d010711060a0c110f1101080702010808111006030c030e08110e0c0f080911050809060d100a0909010a0f0708020a08010e0f08050e0a090a100506040a0608040b01090a0c050b020b02090a0103080e050303080a02030905041106020d01110b01010005080f0b10030903030606040f1111110505050806110b0e110f0f0c080b090a0c11061002110f0a07020b09091107081106060a050b1100010e0d1003040f09020809080a0f0c020209030a0b06090d0e0d0b0e0511020a070f030911060d0207010f000f0508080105090a090c030d0e0610060e0c02101009031105010103050909110a091109080c08050906110206090d0603040b040d080305110f070308030d060b03050a060e0e05080b0b0c1102030c050f0b04060d0b01020b090a0e090e080702080d0811080c060411030b0d090a0703080d0d040905100b0c1005090f0606050103020508040c06070810040c0210051010050808100a0c080c020a06080f0e020c090c080505060906010b100d10020f0007060111080b08050e0510060c040c09050f0606060602090c020d0905111002070809060b0f0b10080d060a09110603060a08060906030d0c04100b0b0510061104070d050f10010d0d100d0b06010805110509050b060d0a0e060d0b080c10020c010c090a06100c0206010908020a0d090d0c100111
]
def c13_b11 : Nat := packTree 2 4096 [
  0x803050d06030e100a0b0106110806070307090b0606110c09050604011002030c0e090811020c10020d080b0109060b10020908010605080d0906080e030f0710050f050e010206090b0f0f110a010c0a0c060606100301040a03080508030306110f0c100e050c020208010c08010d0d061107010f03050808050d010c060909110511020c0a0c0902010311070b0b110a1110010206050e0606080910110d08050e0804080308011109010d090403010a03060101090c051011050e0c0203110c0b100a0b0c08101106030d11030d0d0d0607060c0f060201050b04050b09081102060d010c0f0c010409110808010d020109110908110c030c0908100f10100b020306010b0c0e0e0e0810080f0805080b04110e02050a0e080510100b010c1102030c050b11040b0c0b0c080b080a05010d0c0f08081005050b1106000305010507020b02110a110c0500050f0f021105081106060706100309110c0b0b0d0105040901080910010d06040b02080405010b06070b090e0706060c03111006010b080b07041002100108110311100c020b0c000902090905040d050b060b080505080b0c0b100c0b080d0c0c0b080011060e0e090409020b020c0a060606080d11100608010c000e0d05000a0b0905110b040c071108100a0e090a05000211080e0e0a0f09110e0511010005000b10110f060c090f0f080d1104000e0b0d,
  0x801010c09100f080105030810030a10110d010e0803060601080e040e0c0409110e0a1006010810100102070e050b0b09110204100e0e08031006060a09010c1108050d11030c0f0a08040f0b110c0111080806110f09080103110b0a0e060d020e09080c010b0b020a02050808020903010a0c0d090b0101100f111108030303031109060503060d100101090b0306020e0505080f0107050a040608050a0b1108021106060a010102040f0b10060c040e090d0a0108110d0b060c0e0c03030805090c1102011010090107110b0b0f0d0a060d1106040c060501040e051101021103030d01010b0e1104050809080b0901080f06100f08010601041105030208020e0e0e0208050e0e010e0c1002090a10080e08020810100205030e0c0f020403010810080e0208050f0d040f010b01080810110e0e06020e010c010e0608110d0505060b0110040b08080c0202090a0c080d0e0c0309080a0f05100a110d02050f0d00090a11010d020608020101110108090a020b010e030a0104100a0d08110303090f0b01090e0c0c0d1011060a10080d11031101030a0a0401050c08080806080c0e03080c0a040b0e05080c110e01090e100f05010e030301050f1106031109110501080a0d08090402020f020503070e01020c0d10050106110607060c0b0309010401031009060108010b0a0808091002060c04020e0900030209,
  0x90602060e060f050d080f050d0f110c0a03030e0d0905111001050c060b0c10060a01030406010b0806110810030b0c0a0a010606100f01010e0a09060a01030d0e110d0205040708100603091102060d0d020b000b02060201110f0e0e0b06040e05100c050e110c0a02050e1105110a0e081008070802030302060c08110302010e080905020604050e010b0811030a0103060b0103110a080a06110803020903060b02050c0b0209110e0e030006090d0d11080608090d0e0108060b060708060e0706060b02060b040e0e0f0510030c080f100f0611010e0104090e030402080e0c0c0c0802080d090305090a0f0c0509080c030901090603080407110202110e0d0905080f0a0a0606050c11070d0a09090e011104060a0e0e05080a040808060d04020a06100611090105020611070a09080c0b0c0503090c040b0e110d03110d0a0f050c0d09090d0b03060c0d010d0b0e0103010401110d040e0c08081109100d0c0c06020e0a0e110f040d0a0a020c090e0f0408060e040d0903090a110205040505110e020809000808030310010f0b0a091102090f050d110a0d06020606000505020e0d0e0110110f0d050a0d0c0a0c05010902060e051003100d0e090c0b060f060208010d050506030a07090d0d0b020906090a05040e0b08090304040909080b0d01090e050b0a011101020f0a010b020d0a0903050f0e06,
  0xa0511061007110c090a020e0d0c010701030a100e10110403090f0505110f070208090b0906030802110f0b04100c0911060110060f110601090f05040808060401030e0e010302100103040e0f0b10010d0d0c0e070111030a050100100f060308031000021109090e0906010c0a0805110106110106050808090108100f06061002030a03051104020e0e0d0c0603110108100b06080c10050a08010806080c0c0508100c0f08030508030e11050600050e110d03040f01060f0b010302060a0305110a1008110e0a090f0b020f0b0a0503060d100b11020a0e0601110f08080b02110a0b0f09090a01060c0f0b0c10020a0b0d050e09080302060c0a0209030b011104010c100a0b0a090e0a0106110c060b020e0101021002010a060211000a0e0b00031109061111090d09060311030b0909060b0c100b0c110d0908020d060b030d0f050201110e070811060d090d0309020e04100e10030b11080e0106080d08090e090b0c02030b010b0f060a05010f090e030505080f0e010b03070a100a11110c110c0108010f0b070807030c0b04100603040a06090e050e0a0b0d0609110b010e1100090a0f040c050f0c03090e11060b080a0a0c0e08030e0805060d0d1003110501090f0c090706070511090d10020f1005010f08010e0a030303060b04100a110d07080f0e110c010c050308110709070d06020806050f03
]
def c13_b12 : Nat := packTree 3 4096 [
  0x9110f11090502050211030d0d0f000d020511060d0b0b1002080e0508070f011103010e06050b0f0c10030808100b060a0e06100c010805010e09060d08060c0308030d1108030501090e03090606011108110b020e05070105010410110b06040e040806030a0f0611020b010f0a0c00050e0b060c0604011009030910110c06010a0c09090b050d080e050d0c11080201080d020f010c10090806080b0311090e010b060f080704050d0d0e1005060a0709090e0605060d0e0806010e0f11050801030605080602080e060e08080b0a11090c0d03030c06030e040e0f0c0809080903090e080902060906010c0b040c08020708050308090801080505031102060e0c0d090a0f100d0106050f0b090a10030501100f0d01020a0e040c0c03020c061110030c060611030e06050606050e090b09100504020909080e0c08010d0b030b0d100e020e010903090305011005080d0e07050d0302110104100608080e060d0a100a10010208050e02010c110a080c0b100f0702060f0305090e0d090c0d100a0c1107090d06090907050303010d040b0c010d03090f0b060e0408090b0d0604020304080d02030b0b000d0c080a0f110a020201020f0606030b091101050d04100b0b010808070802060f000209070e02091106010a08060f060b090a0310110b0b02081008060c0f05041105090f1110110c0906050908090602,
  0x905090910090e0c0c0a04090e020b090d1005060e0b010d030e010308110e110202060609080e020606080406030a0601070106080c0b1102081105060f0e06100503100e0503110d0d0e0609061106010e020c060e0606040b080909060e0211010e100603050c041008060b0c080b0408010811030a0805050e09050c0e09020102080b0b08110c0e0603041001030d020a0e0c10080501050a0e11080c010305010c0d080f09060d110b06020a040a050e0809060501030503080606110609010e1008080506010b090d0103030b05100b0c0b0e0304010b0401010f03090410090c0903080c08020d0e01020a0f08070208010f0e090d090f0d0c0e01090501010509090a070a020c08090a0306090d1109010e0211020e0906080b0c110d0e0511040f08110201110808100c0404110a0f0906030c05020805040c03010a030b080d0f0b0c01080f0d0103050111011108080b1108020b0e0f0e080e06030b0d100d01110b0d11090f0e0b030f100e060f0b010f080305010e11080403110505081107050b0e0908060b0b080303080d0f101002040810020c050911090606030606060f110805110504030b0d050a08100d0e08080c0a010e04060810110e0e110e060b0b080b0a0c0e0a080d0a100b0d0b060f0406060a04040e0a0309030604040e0c110e0a040f100c05010301110b08070f010c06060b05050401,
  0x30311030205110c0a050109051101090c0809050203020701050e050d11040905100d080c020e0106050f030d11020611030b0b01010906020805050d0604100503030304010b0f010203050c031104111011080e0e11100503020e09080a01080c0a08060e0a080e010308080c0a011008010b06020e090c0d0f0109070a060410020e0a0305010c110905040a0806080c080e100f110608020f0e050b061005080511090608080c06020b010b010d0002030410020e0609060803080808080d01010810030e11010d080801020f03090d110b0d100e040201020501060403080b0210020f01040e0201050e02010609110a06010208090a020211080e060c0a0b03060d0c0f05010b0a0e09080b0c050e060d11090406010511060d060411040e01030d050b01060903080e0f0f0c01050f0e09100311100808110c0e0b0206080d0b06100e1109020f0908060104090809080b0e11060d05080f0a11010606050a0d02020a0c0410090f010802060c03010e11030e0209090911040b0e03040509060201041010110e0f01070a090d020b0c0c0b020d0a06060e060802100c0e0d0304010a0910110a0f0605060f0c0309060d03080f0a0511080e060e060a06040708080308060b0f060808020c0d050d0c09030b110d01010608110a030811030e110b110c0210110910050c060503090b0d0a09040c08020e04100109,
  0x80b0f0311090511010b060309080809110e0306060f0201080211030105020d04020105000901110e0d03080c0301060d0d0b080c060b08030d0901110f021002030e03060501100809040d11080501090506090606090808050f0405110c01110c0f0c1101080f0e0102080602040904030e110a030a080c050c0d0a0c010105010e0e090c08080908060809020a01010d0b0c0e0906060909050f110a02010d0504030d08111008060c08010f010d0103060e0c02110605050108080c030806081105040201061011080801030201031111100c060e1001060905100e0e041102040b09030a0f0e05040501060811091101060c030b0c0d02030e0d100b0b060202030e060e01090206050b03030c01050b0c01030204010b08080e110c09050506101108080808100e050b0c0104010506080a0205110505050b1103010105080e050e080b0f02090806010608010a01050c0c070609020611090a100f061101091111010f02030d0901110901091006110b11100f0c0207010311100e0302020906020505050d050e03100b0509110a08060c030205050706030e09040802110f0b040b0f0908050e0305060b01110d0208060c0e011003060c0a0b02100801050908080f0b0d08080e080a080f080801090601030c0e060e0b0a0c04010408090d060e1109010d1103110f040405020a0c0c0e0b0f0e0b06110d09060c,
  0x110e0e0711020c0801090c0e0502110c09030a0e100f01040310110c11060602060a050d09010306060a0c0500060009110701060e100f0208080309040e0110050b01090d030c070d0806050c0b0c06050501100c01090908010801090506040c0a030e090c09040c0a0305060b05110a080a060d100f0203030a040a0f010d0210110808061101080a0f01040208030a0201050b010f0d080105040a0e0208110c02040b090c0f06010e0f060c060f030e0b0e090e0807030a0f030a0806090406090d0e060502090a040e090f051003050d05000b0507050602080a0e0a0d030c040c0c0f040b0e0d01030c11050803060a0b0d0a0f02080903040c0c0203060303100b060802090a08030c02011009070a10060a110609081101010b0f0b080804040606110f0306090d0b0302031108080e060a0f0c030d1101040b0e1006030e05080105060d020e090c02080d0a0a0d0c090103060a010a0c09080c04110a020c0d050e0c060e0f0f110a0b0b0c020311110509020c0d0e080a070006020603090d06030f1011020c001008080a0d050d100f04050a0e010f0d090a10020609040a0e0f1104110e07050f04030905010c09010e05040a03040c0e000c050c0b090b05110f1011040304111107031001060b1006070810040409100a031003060d0c101104030e0a0f040a040c0c07080c0d0a0807010809030c0c020c,
  0x61111100e0502050e090a05091108010c03090506090201040b050d05060f100d0609110409030b02100f0e01100c0c110303100e0f08010d0e01090d080609090c0d110d0f02050e010f0308030b0b02010d050d100505060e040d01110f01040505060a1008060e0e0c0806090c1105110f100901080f080d0a0e0110010609100d030a010b0c090504091102080b0c01020b020b09111006080c010b0602060e0504040c0c08020b090e0e110b08110d03110c031109010d010e0d050e0b0403050810060411090e030f0e0202030805090606030e0d0503090d050e0f0811010e04020f0906020a0309060f04070a020f100d050b020307020904071103060e110311060c020c0706060e02110d0d0e0a0b02010f01010b020f04060a0103080e0e0d010a090d0b0e090b08050300030f090a0f0f0510090306080a0e020910090e020505020909090c080a01060d0e020b021001070e05080d05050b080c0a02080c080f06040e030b01080b0b08030d08100e030709080f110a090e0605060a1102050411100d0a090c050a01020101060e0901090a09010e0d070f01051101110a09050210010f0e0b0c0c010303061110060b0c0a030c090510040804080f03101011050108090605060c090311060908100b11050a0f09080c0309020e04110a100504090501090605080705050e0f11050e050d08050c060c1102,
  0x60b0b0d09030c0b040a030601100b0f010e050611010f0c060e110311060e010d0c0f0600090310020d030d0e0c0c0f09060a10100f1105030611060e080601090d09110d0205110a0a0a060106010f0105060c06070109080b080c0a11060d09020e030e021109090b11030610020c0311110c010c03080405030e080c0f0105050b05100c080b0d020c0e0c020a090c0e0a0d0e0b04050e0a05050e100b0111100e060b0f1110100708090b05050f040508090e03020c0102030b0103030b09050b0d04010510090a030f0403080102110b100602020d061004060e090a0606100611040104101011110600080b0b08080e0e08091111080d010b090b0406090e011010090e0b040901030b0201060c0d0d0c080b060f0902090c08110b0202050e080b060e0b02020c050603060f030301040e060e0202090c050803080809050b0311080306020d0d080c0a0b0d0a05020f0803050d0e0b050b0907030d04080e030a08090410020808080a0c1103060a11100c09100c030f060110040d08060b1011030a07020d020c050c0306010c051010021104100808030a0611090d0c0511020b0f100c0211050c060a0301110e1009060408100601060a0e0f1103030e030e03110b0d0a080e0911110d020d06050c02050d05060508060c1106060c0b06040c0b1103110f070e0902110d0c080c010e0611050b010c0c0e0602,
  0x90209100b050f050c110101051002030905080e10020506060b0e040d0b0c090d0a0f0e0b02040106010e0d060f0f0b010e0a0b0e100e0c040e11090e100309100501100d08040c0a020e030b1111040d100205080a0f100503080d090a01100605090e0c0e0e0b0d100c0b08110f0c0c060f0b010c0b0104100e0e0103060d0302030c0b0f0b0c0d050201010b110b0503010f0c0b040102060604040e0b0b02080905060f0302060b040b05050b040a0a010610100202101006090605080b11010a0c11030c070d0b0405110f05030801020b06030f040d050f080506040d060809040d09050402060f0e0611040f08080e08010106010409110c040f010608010d1010100a05100a0f0804080b10020709050d0905110e08090311100e030d02040e10020e1002050c080605020810020f0d0e0a0e04010e0303010c06100601011111010e0c080209050408110902080e0d090303070a010a0d09070c030c0c0e0310090c0801110c0e0510030b11030211010104070806050904030406080e0205080f0e100e0e080c011006060c080107020211090808020f0a080b0708100503020f01020c0d020e0d020c030102010d0902080c09020f09010f0306110811030a050b0c100e06061106030309100b0f080f1108101003060606030809110d0c10030c0f03100904010501090d110d0f00010e0c08030c0e080e0b06
]
def c13_leafZ : Nat := packTree 4 4096 [
  0x101010101010101010101010102010101010101010101010101020101010101010101010101010101010101010101010101010101020101010101010201010102010101010101010101010101010101010101010101010101010101010101010101010101010201010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010102010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010102010101010101010101010101010101010101010101010101010101010101010101020101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101,
  0x101010101010101010101010101010101010102010101010101010102010101010201010102020101020101010101010101010101010101010101010101010101010201010101010101010101010102010102010101010101010101010101010102010101020101020201020101010101010101010101010101010101010101010201010101010101010101010101020101010101010102010101010102010101010101010101010102010101010101010102010201010102020101010101010101010101010101010201010101010101020101010102010101010102010101010101010101010101010101010101010101020101010101010101020101010102020101010101010101010102010101010101010201010101010201010101010101010101010101010101030101010101010101010101010201010102010101010201010101010101010101010101020101010101010101010101010201010101010101010201010201010101010101020201010101010101010101010101010101010101010102010101010101010101010101010101010101010101010101010101010101010101010101010101010101010102010101010101010101010101010101010101010101010101020101010101010101010101010101010101010101010101010101010101010101010101010201010101010101010101010101,
  0x203020202010101010101010101010101010103010101010101030101030101010201010101010101010101010402010101010102010102020101010103010202020103020101010103030101010102010101020101010101010101010101010101010102010101010202010101010202010301010102010101010201030101030103030102010202010203010101010101010101020201010101010101010102010102010301010101010201010101010102020302020101010301010201020102010101010301010101010101020102010102010101020101010202010101010201010201010102010101010101010201010101010101010201020201010101010101020102010202010101010101010202010101010101010102010301010201020201010202010101010201010101020101010101010101010101010101010102010101010101010101010101010101020201010101010101010101020101010201010301010201010101010301020103010101020101010102010101010201010102010101010201010201020101020101010101010103010102010101010301010101030101010101020101010101010201020101010201020101010101010201010101020102010101010102010101010101010101010101010201010101030101010101010302010101010101010201010102020101010101010101,
  0x102010204020201010201020301010102010101020102020103010104010102010201020301030102030101010101010102010202010101020101020101010102030105010304020102020201020101010101020202010101010205010101020101010201040301010503010203010203010105010103010101020201010102010106040201030201010101010101020102010101020101010102010304010101010101020202010101010101010203030101010201010102050101010102010101010202010203010101030101010101010102060102010301010101020101010201010101010201010102010102010201010201010101010101020201010201010201020201020101010101020202010103010401010105010101010201010201020101010201010101020102010201010102010101010101010101030103010101010101010201020201020101010104030302010101020201010101010101020101020203010103020101010101010101010101030101020202010101030101010202010102010101020101010101010102010202020102010102030102010202010101010201010202010102010101010102010101010101010101010201010301010101010103010101020101010201020101020101010101010301010201010101010101010101030101010201010201020101030201010102010101,
  0x102010101030101020202010302010201010201010201040101020102010102010101060105020102020101030201010102030502010302010101010102010301010204010102010102010101010101010203030101010101010104020301020101010101010603020402010102010101010202020102010104020101020201010102010302010204010305020201010102010201020101030201030101010102010205010405010203010202010102020101030201020201010101010101020201040102010103010101010103010101010106030102060101010201030101010102010103010102020101010201010101020102010201020101040101010101010406020201010101030101010102010301050101010201010101030401010101020501010101010102010101010302010203030301010202010301010201030102010101010101020201010201020201010201010101010201010201010101010301010201040101010104010101010102030202010101030201010203020201020201010102020103010102010101010101010401010103010301010102020301010101010101010101010102010102020102020101010101010102010101010101010201010104010402010103010101010101010202010101010101010201010301020203020102020203010101010201010102010301020302010102,
  0x101030306020201030101010501010201010203020202060202010101020201010201030202020102050302010501030102020402010301010201010101010103020101020101020104010301010201010201010202020102010104010102030302010502010501010403020204010407020101010105020101020201010202010201090402020401020202010401010102010201020301010102010307020402010102010403020201040201010101010102020403020104010102010201020301020202010602010603030102020102060301070601010205020101010101010401020601040302010201010201040201010101010102020203010103010402020102020301020101010202010102010101020402010302020203040302010102020501010102020102010202010301010301010202010101030103030102020202010401060301010501010102020101010201010103010102040105010101020101050102030201030101040103010301040101010201010101010301020104020101020102010301010101020301030304010102010201030201060201010102010101020101010201010101020101020203010101010203010102020101010201020101020103020201010102020101030101010101010101010101010101020402020204010202010204010102010402010101010202010101010203,
  0x1020401020201010202010106020101010204020205010101030301040601010301030d05010101020302010104010202010404010102020601030204040505010101050102010101010503020301010202040207020101010101030102020101010103020401020301010206070202020105040201010102050601010101030404010b01010106060d0103010301010101020301030502020101010303020801020104030307020104010201040102010103020201060101050701020501050102020106010101010604030103020202020303040301010201020501010201020701020205040301020101030201010101010503010102010102020103010201010501040102010102060206060102010204010103010201020101040402010202010104010201010101020101010502030103010202010306010102040101010303050101010101040203020101020203030202020102030201010507060102020101030103010205010201010203010101050301010101010201010101030101020105020104010602020203020501010101010601010101010403010301010101010201020301020401020101020201010704010203010301010203020205020403010502040104030201020106010301030202010404010202010602010601010602020101010202010103010302010502020102010301030102010104,
  0x404010104020304010106030c040102010602010209010e0103010105010202020201020103060204070201040401030202010401010303060201020602020804060a0301010409040b0802010401020201040704040102030201060101050102040a030a050103020103020504010209020a0e03010601010301050306010103040b0c09020102010b01030201010201020306010201020205020607060201010101080102060402020603010401010101050606010502010501050207020301030402050402050109020701010104010e03050f0201050205030102070201010102040401010c050102010102010202020105020103020301010604070102010805010b020102010201010401010304010602010103030101040205070401020305080202020102040101010a02060103010203060301030301020206010205030405010201090106070104020101010203010402030301010201020201030104020806010602030203010502010601020302020303020201020202030108010303030401030203090203020302040103020704060202020101010403020101030101020202010201020105030102020a020d06040101010401010202010603010605050301030102020401020402020101010401010201010104020802010105020402040202010104020202010603010b01010303010202020101010102,
  0x40404020804040202020404020c040804050206020202050204040210050302020206080202030202020a03020502040202040402040a0202040202040a0202030805020202020602020203020802020202020c0a02060402020202020404030202020302020a0205020402041603020302021004020b02030205020202020202080c0a0d030208040e060602050202020202090d0602040202020a040a02020408030902040d020202090602030205020206020d030a02020202040208020207020f030402020202060305020204020202050402020208020d020202080202020a020a040502040b0204020202030b0203020a040208020204080405060202020202040602040202030202080402070202050e020203020402020302040202020402040202080402030602020202060803050204020602060c02020204040a04030a0204020307020603020406020204020305020502020402020605060402020c060404050804050a0204060206020302080b02020202020304060206020202080204020204040605060202060403020e020d020404020405040304030202020a02020402040402020c04090202020503020e05020602030402020204020a02040803100304020407020402040202020202020204030402030202020c0202060202030606020602020605020b020202020407040203020402030604020204,
  0x20404020c020302090402030b1c02030202060a0204050406030502050302020305030a0404040602160a0c021602050303021a02020202080204020804020a02060c040204040402080802080302040204040202040802020602040202020502040502040c16020c08020904140a041504081004080802060602040404020202080e0c0e04060203020504020302060204020e02020505020206040210020c030802030204060603030202020e02040202040e16040402040a04020204040a0a05020409020c0a020e060502020302020506030f060c0408040a0404050202040307090c06050202020202040a020402020409060203020502020e02020209040a0c0a08020c0402060402040504040202020404020202020204020805020202020c040202040509040309020402090203020402060203050207040a020205030404080202020302080a0302040404020d0207020202030202040505080202040a02041b050b05050402020312050703050402040602020305050504040208020c080b0303061102080202020202040202020202020409050502020c140202020c02040204040302040202020c02020203050e06020203020204040206020402030604050406020808020a020402050204020202040512020202020308020302050317020a03050308040402060308030206090204080305020202020a0208,
  0x408061c08060202020203040c09020402080317040c0404031311020209040205060d1a020a0208020a0206020c06020208041c0c030203060506020c0c0a06040a02080802050806040e06020d02040206020c020202020202030504020404020404020802080402141a02080b020705020a0d040606020305030c02090204060c1d150a08061c0a0e060c0605020202050604040a040404020305021a020208140204020f160202020d04041407020503050f0a0404080202080a020c020514071b10080215060204020202020402040603040403020d08020e0a030404060618020204020d0e0a020402020202060602040c02020c0503070c0a040802020202051004020602080608031804020402090a04040c020c0c050504041602020302040c0603081602080c0204060207020404040c02040306040402090402040504040208020204020c080202120606020503090403020204020206060a0c06050c06050a0602130c0402020204060806020c11060905020205040402020215030404081304020502120402140b040a03080608020402020c09030303050c03050c020802080e0a0204020606080204020a041d0c060a05020b0203020402061204160c1408020c020e060802050206021202020204060805020905040602020803090a0d040208080809020819020404020a06020904060402040c0902020d,
  0x60302080c08140418090a061c18040c0308040d0402051e061304041a060210021404100a03160208040608081902080205041a120203020d12040a020803041a14041802040c080216150402040404041404060c0c1202020a0c161210020c0410060708160a0602140504122a0b1e1a06180804080c04030408080406020605041a1a1805040c0416030402100611020802150208050202040409041c0214020802180412040202120c0c060406081009050a14040402081605020218060414040a0c14050c100208020902050209041406081a04080214110804020b02040208060214030218020418040402040706030c1c0402020202050a160514020402081a0e2b040604020408021208040e040c100c0a04091c08020603080e06020404060c0402040c080502110410060d020a031a021b0c02020d0202021604081202021d0202080a040c04020402020a02180807040a0404060304080404040c021e0e080e060e0c051804060310030e0208021c04020703090a030904040214040c0907060405080d1a0405020402050504080e020a0c0c0213040c0a04040502040505030d0205090a0404160203020204062c0e02040403090203020e020910021f080a0207060419060602100204020a03040409040802060404021004060804020c0a020a02041404060204021a04021d0406020a040403080a06080202,
  0x4041402040a1402130c03060804020a020e0a1902140a18030210021c0808080306082806150402080a1005181c020a041c0c36040208050202220214190504020c0c180405031002140202021a04040408180d0815101202021016041c060402080a0404021816041816021834060c02050a2f04020404021404040205080202091610100903200c2c04180c14020502080a10121e090804040215021a04080718042804152b10030618130410040404020c1c1e0218040408040d02180c0617021a0210041e08020d1202040402020410081c2e04041c040810080405040204120608090906020c121c030205020a050610180402100703030c260202020c021012101a04160802020406121e0203021c0a1804020314020204080e150403020208180a040e0402101402020c020e03030c04100803020716051004060404040e080c040a080a02140806031802040e05020f040902060404100404080804021c08080c121612020406030c040208040218100a0c080202070808020a05080414061202081404040c110806040802020c0202020c0c060a08020605081405051202090204180602020804140404020c0a0a2c081508040a0614040308141010021502080c0e06040703140a060204020202140c0a0704060204040204100304120404180604040c080a030827040306020808040205040603042708060208,
  0xc020a08100a2404181002082a0e020c02120408080c12360a1410021204080202080214060a140208200c0e0a2002040208042c0404140204062208080806080804100810041008021e0e0508040408041c102c06061010050502140a140804040414080a0c2306181c0c160810021c32091814020816041103080404040408031814352c0c040802120604021404060408062f060c08040304041124340308060802080816280a080222060304040302020c042c140402081214080218021224021a0804041c1002240b1602030409041c1a042d181c120826280603280205021605102e05112c0a021e04040a021c0c06020c040211040d04182b0204020808110218140a151808021407140402080a08180e0c1a031805041a041a12040c0203112802040c18041008040618040c1008042c02140408050804080c0c0208040410140a021c0a02081d040204040c041414090609100402020c14082e040202161510350825040c141a02042c062c0414042e040203060416050c080c021002141e1310040810021204120202050404051c1c020404090902040423320a150208080602081604021c1c020a1802060202062e120204020406040806140312040413140404090a1004040c02080408040e0409040202080a020209021902021008041a0412041c04102811042c020204022208020c2802060a021020040408,
  0x8082418180418100412020c280c020a04082432042c081103241006183002020810143a2a081a040c1814100338060a0c08183308020604120c08060c181830080208121805080208041c0908300802081028242c0828100303020e08040c02021802100c0c100808100206242109080c04143004082c0205261c02041004241436243a0c18251c123804180c18020a020810040c04280a0404041e062c061802200324042b261402180808023212050805081c1a062812021c320306360810280826322c123428021c2e040c0a06080c0810080c0818080c02281a02201002082002041818142616040402242002020804042c0802100608072c28062a02100202181a1602180908091e0c2e340418022421080414030804100802182304080604021016081c1002181410042a02080c221437230808021c2c08140e1b020804160a280204082404181804042008140804080c040d02040606120c10382a0421180614081021330c140c04100204140202102a0c060802020c0408040c041802100c140b1604140432140c27040a2a2408180c022c02080213021c040c0a08022602040302261002040818080e040a1208062e1c14220802141009040c0406100c2c2c2a1e0808042a0a04080404080218020c04082a1818021806082804021814121e320e080810122603042e040806022a1c140825020604242a0a04022c,
  0x10180814282804081002120a3c300634082804040430103a1410020c140303100418032c08181c24182408100c08021409080834020204081c28041108100610222a3a1008040c28063a2a260810050814202434181c20050618183628380e020a2c2c0a341c1e1818200819143202342c082836060a32110804102412160209091c3c392c0b0a18083a0a0c12140212022a091c042a0c1406180c343131031022180228020e3210081832140434061414090c382a043108021a0808043c0e10040a3010120c1232022c04180208041808372a083c0a0425082c140c12180402021c080a2c02023b16102604040c020a0a0c02340a102811080a103412200a1008182c0436061a0902060802321104080c1828381002221a0a08241818080a05080c0c2820180610140c10180a3804240222032a082e04020604060a180804092414241804110828041c200808060208100408021810080604082018083c041402240c101c043814102a10052c28052e0208041c120424121108050816260418042230180c020722182c180e0e05081804082434143204181124080c2830180c022004130804181410023a021c28040806290c3a18141102021a0a040a34062c0c0832242412020804260c1c022a0c2a060202020c04021c0406020906380602200c081c0c1a140409281812042b0314040239102d0430180a1a040c0c110418
]

-- Certificate c16: d=16, n=22, h=4
def c16_root : Nat := 85
def c16_g0 : Nat := 0
def c16_b5 : Nat := 0xc12
def c16_g5 : Nat := 0x4d
def c16_b6 : Nat := 0x70a1108
def c16_g6 : Nat := 0x80
def c16_b7 : Nat := 0xc1504070b131400
def c16_g7 : Nat := 0x810004b0
def c16_b8 : Nat := 0x140707040d11050a0313120b0904100c
def c16_g8 : Nat := 0xf00050000e00f000
def c16_b9 : Nat := 0x60e10140d14000204080f121311130d080c0c150f0e15140e03151114090606
def c16_g9 : Nat := 0xb1c000000e00b00bda0db00d1f000
def c16_b10 : Nat := 0x11040d110e10020f121414020f100c050109140d0d0211081415141014060f1410130f141300100d110a09131215021505140d03150d0614100b02000501140d
def c16_g10 : Nat := 0x10b909006ee0099000beb000415040040004700b8004da0d05b0100d000000f0
def c16_b11 : Nat := 0xa0d0d13111006140b10060f15081413100e100d110c09150b0d090a110a090711101303111008110f1010041308050d150d121509020a11120715110d020b1101140c0a120a141310000d0010010d100d0a030710131510110114151411000d140411010b0715140007130e080d0904130e0f0a10151006131109041215090a
def c16_g11 : Nat := 0x9f890b090010f4000e100d0f009000903019080000400e100ee009001100f1059000d890900099b000201090ea40002000b01400e0d9004000010080000e00
def c16_b12 : Nat := 0x10111211110a0f09081515060c15131513111314020a01130d0715130e10130f15080c1511080a080609070603150a151110150c0e100d14070c0b08140611101115080e130c1511120a0e1112100a09031300150f010c03080d0b09030e0a070b0a1403030a100c1110031415010c021102120b1406070200080b141015130b14150f010413090a0d0814100307090c150814130c070a0910150c14130e15040d150a13140709100d13110a000c11141015090e060c151311150911030e0c15130d0d08100d111411070115000806130f1511101514060a14090d0d110d11020a0c130b00131508100b06130c03150a0a011010031403070705130a0c0c1111
def c16_g12 : Nat := 0x9190001e001fe300e0000d0e30000a00110000000060e09d0090000004090870040a9000909000e0e00000f00000090b0009d100bd09090006000000b06fbb1000000b0e00000106e0000069b00a0b600b000b0000095010000e09101009189900b96900d00080e90100060b0900000800e702000d0d00000000000e00021
def c16_b13 : Nat := 0x130c0f0a01081015070b130c1411110b090411101006070d10110102020700141400140b06070f07110b0d14110015020a0b0c001401030904140d140f1100041511120211081515150d100815060f0f13110901010407150e0e09130f1409130f11130d150e060f0a110c01110b0f14150911151103140914070c06150c02031314140c10070a10111407150c03110303130f13110a0b11130106130215080d0b15150913131108081400110411070c0d11151510130b03070b0d121007131113100f1114090805111014090210150d13141115010114050a080c1300100d15060815110f070813150c1004110f0110110d001115060a04000110120d130d100313110711151111110315130e060a1515030d1313151410090d0910070d0811130d130e14090c14141500080c0806080d14110b1309141513130e12140a0312070d150c0307060c08100c14070a11081103060e050614130b0d10070613080f04140c15111002131301140c1311091310130d0e00080b14050c0a1508060c1210021115130a140815150d06131502111411031112100d13060a1414041010151404080b090415120a0c0c02070d0d1311140313030a090500051503150604140707131311100c110b0c06111213090e120e06110e091106050e130313150c1015030314120a0714111411140f110b0e101512010e11070f1013110b13091314
def c16_g13 : Nat := 0x300000010000f000009900009900000500b00000100690600000500005fb0000a00090e11900a0008000000a000000040000d00000000005100e900070001000efb00000100a0020000e100000000100051000900f09090009da000000f090f90909000099e000d9869a00f000b0099d00a900041000900090096000000000b0009092008060000a10908100df0000000000b00bba000000900000e60000d0000b10000009060090800000f00f9000000e91190480e0e90e900000040001000d003689d0d100f109c0000000007b009db000001000000900940000000060100f00809209000000000009009000e00109100fd00d250f0900010009009000400b
def c16_b14 : Nat := packTree 1 4096 [
  0x151013100d030c0b12080314091509131314141015130d150b141314110c0c0e0315070a120309110c13110f0c10070715030a111514110b15140e1311070d1113150a11040011141402010b071515141414101114151110130715100a0a14130b10081410080a11120b0d071515111414060b0e080811151009140a141500150c07071115020f15010015150e130a100e111515121415101510100a151502111302150102090b131115150a0e1115090e11100711100d0c11110a0c120c110a110911141502130601101315070c1507111514110a100b141115031402010d1111090308130813140a130d020e0b15130a0c13151103151415090d1500151108010c02081309080a11151500130208140d100f141511071404090b020a11111414000a1514100f110607061313150f0a0c050c0715010e11140a0d13110e041111130e08111315090f070115111415140d11130b1109150f0e0b0714140d1502010b001511030c0a1415071300140d0a15011310110d141510101511110202111106141013040a13130d10130911011307031113021303150d150d0307130b1011150214100a0e0d130300111301150d02091115101514090c110b150d0d0d150e0e1000130a141408150714050c141515150010130a0909090c0d13090108151508001310100a14140c0b110c110a0713030b1115050109060c00110e0a0402,
  0x14030d151513080e1511090d0f0b151103150209111015060f0d1106151302100d090c0613130d14080115141413130e03140115010a0b150f0e0008031513121409030d0a15151115100614080a110c0e0b131415060a151111070015020d1415080c11111515071014151114140b0e0f150914020d0311131315110a140d121115000d1308100d10021009081401140a0013030104070614071506110a09140215000d000c1412000a030113141410150b0c0015010e1508151414151513100d02141501130915121415100b13060e0e0f10150b0a0d130f0c10071514151301150b071502110b1501140a070a131514131510150111151315110d151401041200000a140615080b06111514140d081414061011150a0609110c15140c05100d0c0906131313101403110e0e0c11110115100e03050d090d09151115100d0c0d15150013150914140c0a0913130b0f100b15010a10090d11141513110c131309070a0a140a141506110b0514060f081406140c0407130f0b010c0e0d1013040209060901030d0911050c0a0d0c0810100a0f1511060b0a1301090d0a1505141506150a130d0a1510150608140b070301030f0a15070b14130d150d00101103030b070d1405150712090a0a1503020d130315151506151511080c05060d1505141513110213151315070115130104150e0a0d0d1401090a0815060709111509
]
def c16_g14 : Nat := 0x1a000190000c9010000100000af09b0b0300b00af0000000a000b0000010000000b6079060000004fa00e0900a00fa099051002e00400010f000970100e0d0a0030000000000500000000f0e090040c0000b00000ff09a000600606f0a1f9f0b10e0600b00000000e00000090abae0e001000100000ea20a9e0010100df0000002010b09e0000f0099a00d901000900000000500000990500009000a010b0b610f50bf000000000d000099f2090000000b0ea0000e000b0e00000000000000000009000b0f0099001000000000a05a010eb0a0600f9000000e00f00e10090000f00a00000a000006110aa900009107e020eb0a006e00e0000b000010009f01909b00f000e010f00f9a00e000b900006000001b0000900a009e2001e0000b1020000007000016be009b1990050000f000d000000e01d0cf000002a9050ee0d0009a00a00b10000006e0b1060906609306000031f1009600900990099000020900b6000090e09b096b0000696000090900080f600000050003100a0100e0690000030001660000e000ea900000009000001b000000ffb009000e009f00090099f0090e0000d0b62b04030600f0020a0000e1000fa000f9010e090069919900900b90000e020f0000090000e9eb0f000950f00008009f060009a01f00901009d009000bf0e0000f1ea09000000e00001700f0902b90909000009a00000080000
def c16_b15 : Nat := packTree 2 4096 [
  0x151415010b040d141106110a02070a060b130b1413010a15140d09091514151509100c141110131415071414151308150313151013150b1506100d1514100a0d1507140c0a070d110c15020e040a0211131511061307090a110d0006000c0c1513141411140d1515110114151513140d13140d1415070d1413130d1113080a1506111506140815150b150c060d0c1509131011141410070a10151511101014130d0a080d110d0706120b0810030610031314151514140e1407100e0b0f0a13151502150b0a1306091214150a110a07151505061510070d15001410060b0c151004100b0a140a150c0c141414130615141002100b0c0d100d1115110b151503140914131007150d141201031514110d091514150111140b0a151411040401151009151515150a150911030c140703111510071400151315021310090b06150a14130d14130a1015100110100613131513111509110114150611091306131510130b150b0d150d150d11101501140a151003060d0c14070d131301150c070815110c0d0d0c140d1306101500141101111010150a15140614110f09011311150a15050a100b13030a131307070d14110b1015130e0615110a0c1314150a140a1115150a1314110d131111150e1515090b1411151103100d060f150d021014080a0e15091509020611151410151515151302060a1414140d150a0009061501140105,
  0x13150a01150a151514080314110c09071402110715140a111109091315141102130d021010150c111215000b07150d0a10071506101513150d150711110a1513091314151406070607100714100c090813140714060c061314050103101511110309140610070c13080a11130c0911101115130f150713141014111015141510100d1315010a151514101514110c15100d14090a1215101513060814140e1415140c0615150a0a111400141307111114141415101007030d11100609141115130e150308110c0a0c0c15091412030d14131509071415031115140c101015151502110d090e1507130d150314131409090c1014141415090e100d001113140815111014150b150a10110902151108110d0c130f0c150c03091110031413141415141102140d07150901150b1111150015100913140613001515140b0c0e1307081308140814100e130f070214000c0a0d12151511151515151411060d130711080b15140e100d06100b1314071502001103150d110c14140810130808030d001515111203130a15131400150d0802150915140c0010151004141501130e09151415080d0d110c14101515140e110f0915151514110e04070a070608150e0c0d0d110e000a08000714150d0c1010140f15090b061415100b0915060a13000d140d0c010d061410030f13000c0911090d1514071311150c14151011151315131513,
  0x14150d15121509110109070515150d0d1015031514090b1113100c1309020210100408100d130d0d0b0c1506141510080f150615070c150a0e130707150e020c0506130014090c0607141513080b101515030614141114100a1515051413081401080615051514041003150c11090d0c010d0913020b150607010b070a140d0d150a110a130d130c120a06111314130d0d150300130d0a140d071008091506151015150c0c0c0915110c1503130b010e03071409100b1115151511151411011310061315150b1514140a06151502100b13150d030e0a1111110c010015131313110a14131313060f13110b1115110c0800130c151011091514080811081413151309111413000a0d010c0d0c110c00100600020a0d0b15061415150a151514080a1102110613091314080d0e11150c0e1313060d061514091511151113140d0615110a0b13090913150a0a0d0c0d0915120b1315130a061515110a13151414091114140a120a06130a0b0c031507110b1414070107030a07150a0d141315090814091408110a1511140b09110e150808131411101001060b130608001502050a1400091111130b0715110d0b0e0f150e0c151108140706140a0b0815101000101414000c0215070b14050a0b111011110e07140a0a150d150a0b0815000d091013100a030f1313131503140c040701140204150a010811021008080311060611,
  0x101014150a0713110e0a1104021401130c0a001012130b1415100b15141514141014130e0c0d150615140c15150c0a1107131415150710090c0d1413130b0d0b150a110c0702150c11070c0f02130612151013111410011501140d10150a150d14140a0a14061514130d140301111414021400060b15111309150e150e15130f0c0a1511150508141509130c0509131314150c0913130114081511110c011014150b0914101002071511130311070d08110c011411091115130c14130e0e0a151506141513150c10130a10111115150315110b010e061506051507001510140913151411151315150f130b011415150d0e14150d11070103060b0807140a15131408081403090915101108110011150a13000b090c150715140a15150a02000310000015030d14061514060a15130a14020a151510070c1114150c15100e11111415110d1102140c1314100f140d0002110810131209071113080a15060114151410150609101011080c100d10111110100d03141511150d071411110f090a14061415150b0c11140d0313150d111310080d0715140913141106030b01100d0e10100c090509151513091315070b0b10080a0d0713151115150915140d1315081303021411070b0b110e1514150b0d070d141011110c0310000b0710091415131011140a0f0c110c1014140a1014101413150915110d1113060b10100e150b14
]
def c16_g15 : Nat := packTree 1 4096 [
  0x10010a6e00e0900e09010000000ef00e0090e000a0005e090109106010900f000dab000090f00000b0f000020009b990000900e000000900a00a00b0099ee600006001ab0209bb99e000101f00f00e1b80de000b000090bef1900000000c9f00100900095000000060025096fb90bae090005009e0f00e0c0b0ff009000ef0a09b19d001006009e000010009000f6f1090000600e0995019000000f6e00000030f0f000000f00000110a16db900000001000b000000e000019000009000000da9000910005000b050000190fe00001e10000be0ae20900e16e00000000100b99000000fa0909e01000f600060000900b090d000000000b6b009600a9918a01e60a0000f9000000000f2000ad0001fa10907000ba020100a0019020b0206b901e00000b0be00000905900000000000060002f01100e6a0050000a027e000e00e09a00011050000b0009f00000ae9990000000e000900000000aeb0000900000110a0be0000e01001100190fd00900019000060f09eff005f9090000d9190d10b00090d0b000e000060600000df00001906efb0a0000ff00a90b0a0e0f000010b3f00096009900050110000009f00f190910babe099e0e06000e000b0006000699090f900060f90292101e0b000009a0a00000000f000f909100069000e105025a00f9009a605a00091900e00d009000060a0000db913ea00000be9a0000a0600,
  0x99060009000000000009000ea90106fe9fe000a0a006b0090e5ee00000f000f0509000f090900000e9f9b00b000010a0e00000fe3200000b00000a2001010ef000a9100bae0000000e0030000e29009fa00f0900190090f00000000500f0000160b64e0900001150a00000600600e00e0a09aeba00006ae00010000000005063000000010000006000000e0640ba000000010ef0e000a000001a0009fe019029b69090e0fe90f900a00000f9000e000e29100990000009000005606b0b09000d0f1e099500eaf0f90006000e900b0900090000e1300609090000f196a0fb0060000f900090e0e0000009000900090f10090000090e000f0f0a0609000000010e010102090000d3909501b0090000000000090000b0100200010100100e0010000000b0b00e10090a100bb9090650b00f000d0be000e00095000000200000000ee090090000000e000e000b000090010a0c5000012910000000009096ae9140000085606fb006a0000bb000099000a00090000e000009a0000006090df009000a3090000000900009000000b046b0a10000000000500095000e000100b0a00eb019000000a00b0be1000a3006a900dee09e2000000000e0900000000010000e00b0b090a0ef000100e09000000000600000000000a99000e00b90f00f000100020e00020fb000092900f00e91000e0909f00000ffa000000500a0000090000000
]
def c16_leafZ : Nat := packTree 3 4096 [
  0x101010110010101020102010102010201010101010101022001020101010201020101010102010104010102010102020101010101010201010101010101010201010201010101010201020301020103030101030101010102010101020101010101010101010101010101010101010101010101010101020101010101020102010101010101030202010101010101020101010101010101020201010201010201010101010101020201010101010102010101010101010202010201010301020101010101010203010201010201010201010101010201010102010101010101010101020101010101010101010101010101010101010202020101010101010102010101010101011001010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010102200101010101010101080101010101010101010101010101010101010102010101010101010101010101020101010101010201010101010101010101010201010101010101010101080101010101010101010101010101010101010801010101010101010101010101010201010102010101010401010101010102010101010101010101010101010101010101010101010101010801010101010101010101010101010101010801010101010101010101010101010101,
  0x102010301010102010101010102010102010101300102010203010101011001010201010101380404020101010202010402010a01010201060101010405010202010202010103020201010101020104010101040103020201030201020201010101010202010202020101010101010101010301010102030101010102010102010203010201030305040101010101030801010103010101020201020220010201010101010201010501010206010201010102030101010101010101040101010101030101011002020303020203010101010201010202040101010101020202200101010202030202050101010101020801020102010101020101020101010302010101010105010401010101010105010101010101010101010102010102010101020201020201020102010102010102010102020201010101010101060101010201080201030101010202010101020301020104020101020201010101010101010101020101030401010101030302020102020101010103010201040202010101020202010103020101010102010201010101020101010101010102020101010101020101020201010102010102080201010201300202013001010401010408016c02010202010201010201010102020201010101020201010101010101040103010201010102020201020101010101010101020102010101010102020101,
  0x20102010201020216010201010201080101020102010402010103010106050202020202020404040c0101010202020c0203040602020102020102020207030a0401010801010104020201030201010403010d0605010102020301010201010501030207040102040b0202040103020902040402020102020206040201050302010101020301080406010101010301033802010301020202010202010104040101010101020302020201020602010101040101020102010201010203030201010201010101010405060202020603010601010202340201020103030101020101020201030201050603010101010103040201040201010201010601020602010202010202010103030c010106020401020202040102020101400201010201010401010301010302030201020102010202010101020105020202010404010202010101020402010502020202020102010208010301010201050204010201030102020101020201030204020102200102020101020a0101020103010101010501020104010201010502020101010202040202010101300102010101010201010105010102020103020401010101020101013001020101010102040101010107010102020204010101030201010101010102010105030102010202010101010802010102020304010202010101010101030402030802020103060102060501020102,
  0x111010108011303080101080202010614040a0108020c020202010401030a040105020208040216040402020205040214010a0b0206080540020901040c030a05020c04020106020204020202060114020101040104040102010303010404040102021008050308110102020505010b050212040204020a06020606010302180101040202011906100104010801010c0904010a02020e0501020201020c01043401200604020b08180105150501060401010c030201010401010301040d02020204010401011306020102040e010112010204020804020a0404020103010108060201040105020e010102050201030a040302080101090a0a08040c050101080106080205010a020c0101010301010804050102040207010c020201010c0a3a010504060202050a02010608020106050c0202020202040302020202021601020403010a01020502060201010202011b0a040a060804010202040101040401030801010b080303010c0101010102010801030838020201050e030a010406010a040201010a0202060c0202040101010403010204010301010105020109010202010101020404050370010106040102050101020401020202040401060e0a01060a0406040202030102010202020202050401010101020201050601020102010d010402040601010208010101020303020204200c020104020102020804020101,
  0x202020418062a12140204020404021204040202020c16040804060202040304040304020206341008040404060608180c020214020510030e040405081b0418020308120802050306020614040604120a021b12040a020c050c0202040502030203020c020a0808190804040203020e040408020204040803020a15020c0a180204020608021a081e0202020c0202290c0202030204021004030202040202120803041a040518081602020a1a040216020202060202020404020a04041c0204040802020202131a14050211180402140408040210040402120706021408030402040818080602101c02020302020411041204040202050c0811020c1804040c1c0404020402150438040412020602040402040204040a020c20020408140204030302020204041112041602040606080402081d0205020502020a080819040310020404080207111605030c02040212180419040c06020a040c02020404050a1604110e080503041204040208020218080a041204020206041206080817020c040a04030402110804020504040402080504020402020402080204030202020c0402040202080404060408080406020504020410040202080402020a141902050204040c02020903100206030802020204021108020202040606020202580a0c020c060618040507050202020202021a04090209020209040a020204040c031a,
  0x2121006100222041c020a040204032a1a120a081002180804040c020204200202100a100c042a12100824040808081c14041828100a1802180410101831031a09020c0c02021d100c0204040220022a2a0834081027080a0525121e08061008040c04201006061238020204040a02300202041402080e0e0204081a0406031c020404211202291c18050302140a02311c0408181804101204140203040c02381002180a1206061435020a10180204050202082002141004080202021029020810041408080235120804040a18040204120310020c06042008100502060404121c040218180607182c080c02080a041c0c05080306030808082323100806081e10040402100224141c040403020a021802040c040202111014020a030202040202040c060204121a2a0412101404240c1002020a0804100308090214062b0408100408380a02260a0a040a06040a021c18082a080804020e0814040204080c0c10040226100408043406020802251218080604161c02020a2a0818041c12141c02020421080412100a0404080c0c041a0602041208040c1402060e020804040a0304040e020c0a081402021010040c0410030c2808120406120404102d29051214081c0804041c050a0a3a140207041215080a020304040c041402020802042d0211060a1c0508101804100302230614080c0419040204020402021a080a0208,
  0x3041004300259280202102c0804022804040c04121438081c04120414382a0c040604221008343c3a040a10100a083410081c320814221008042008143e083828021c3c0408291410100228081202102c103e1014150220100604040c0408241808083134020c3a3b10240c02300438261418040410042e10322a34100810360410042210043b2a3c080602080c023c20040824040c100414040402040518281002023910042c243802062a200823102a02022010040412040510180c38020808041004020c2232310414242c310238080208101804021214263205182a0420100c042008040c203808081208100828340828060803202404391030360e02102804100502063a303c04042a041209042430241014040408340c0410040c021002022002040928102a082c080802081810061434020804050604081c04381408180210181002342810082410081202102c1038041008040a042608040208062c1804043018123118381c0c04180c14390208103904100818320428080431041802100221080410222802020410060c280c08020410081c0408020410041404100404280e10042428280420241814040c1c021a061408040a241210202c3818040404282a0c0231041806281422060318100231100404060c18220403112410100212301818030a1229040a02180212201c280434140231201216243810340920,
  0x2500408100201205c03086c140404383c10011030202828102102280c102808020808321014305c38200404062412363c02382028303c0858240120340108380808383818084108242408342422083a381002302801240c300e100810301828020c1001181016380102122414300c01300838380808082810082a3024220c3e040230281004013430080c205c3205023010023830243824202004021438023e300230302804013c010201013008142018183c01042810061018080538200420042c0c080802026024080a34380a020124103024302205382a2c08200c0205282c0404322908063a02280828101808380c050830201001783401203c2820083818303a04180430243c04041818050238082c100c2804240234080802083432300221302218083034140430180404241401040824103008040c200c200801042028041020140470282404023208242401381c023218260424102004022830142018180201340812240128200c022018010408282828080210013030221824043c1010180a3409702a380c080810100410141014080810041010081002280208300404083018142a0a3002043a2810282238083c30101808040a2c062002720430282a36100804702030182c28045120382804221002060410512c043010080201022206103c0402283902080208260424080c18590a033022200a123c18200218
]
def c16_leafG : Nat := packTree 2 4096 [
  0xc000000000000090000000900000000000000000000000000000000000000000000000000000000000000000b0000000000000000000000900000000000000009000000000000000000000000000f000000000000000b00000000000000000000000000000000000200000000f00000000000000000000000000000020000000000000000000000000000000000000000000e00000000000000000000000000b00000000000000000000000000000000000000000000000000000000c00000000000000000000000000000000000000000000000090000090020000000000000000000000000000000000000000000000000000000000000000030000000000000000000f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,
  0x900000000000000000000000000000000e000000000000000090a000000000900000000000000000000000000000000000000000000000000000000000000000009000009000000000000000000de0f0090090000000000000000000000000000000000000000000000000000000900000000000000000000000000000090000000000000000f0000000000009000000000000090000000000900000000000000000000000000000000000000000000000000000000000000000909000090000900000000009000000000000000000000000e00e0000000000000f0090000000000000000000e000000000000000000b0000900000000000000000000000000000000000000000000000000000000000000300000000000000000000000000090000000000000000000000000000000000000000000000000000009000000000000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e00000000000000000000900e000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000009000f000000000000000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000090000000000020000,
  0xe0000000000000009000000000000900b000e00009009090900090040000000000b000000b0bf0000000000000000b0000f00000000000000b0000000000000000900e0b0e0000000000000000000090000020000000000900000020009000b00090000000000000ff00000009000900090000000000b0009000000fb000000000000000000000002000000000090000000000000000000090b0000000000000000000000000009000b00000000f000000f0000f0000909000900000f000000090000000f0000000900000000000000b09000090000000000000000009000000900000000009000000000000000900000090000f000009090000090000000000900000900900000000000000000000000000000009000000000000b90000009000000000000000000000000000000b0b009900000b0090000b000000090000b00000000002000000000000000900000090000000000000000f0000000000000000900900090b0000000000090000090009000000000000000b000000000000000b90000000000000009f000000000000000000fe0000b000000000000000009000000000090090000000000000000b900090f0000900e00000000090090000009000000000000000000000000000000b0000000000000e000000000000000000008000000000000000000001900000900000000000f000000000000000,
  0x100000010020009000000fe9000090000000e9a9f00000000000090a0000009009990f00e000000000900000090f09f00900e0000000900000000200009090900000000e000100070000000f0009000e0000000000090f090000e90090000000eb0b00f00000000090f00000eb0000f0000f000000f90090000000d7000e009b0009000000090000e9020000000b0000f90909000090000000090000f000000909b000e000000f0000000ff0f00b0ff090000000b000090000ee002000000000000f0fe70009900000e00009000000000040900e00009fe0b0099000f0b000400e0007f000e01f000f000091f000b90000200000000000f000a000000000f000090001e00f0000000002090900009f0000e00f0f000200f0090b2f90000000000090b0f90000000f20000000000b00f9000f0000000000000000000000f20000900000e0e000009000f0b9000000090000000900000f000200000000099b000000000000000900700b900099000900e000f000f000009e0e09e00e0b00900009000000090000000400000000000000000e000b900200009900f0000000900299000900e90e00b0920900000009000099000090009000000000009bb0000090909000090000000000000009000020000002000090020900090009000b990b0000090000090e02009909000000000940900000002090000079f0e00000000000b
]

-- Certificate c20: d=20, n=27, h=4
def c20_root : Nat := 277
def c20_g0 : Nat := 0
def c20_b5 : Nat := 0xf12
def c20_g5 : Nat := 0x18
def c20_b6 : Nat := 0xf181203
def c20_g6 : Nat := 0x1060
def c20_b7 : Nat := 0x1109010710171a15
def c20_g7 : Nat := 0x70000a0a
def c20_b8 : Nat := 0x161104121204060504081909040b1604
def c20_g8 : Nat := 0x200a0000000000f0
def c20_b9 : Nat := 0xe0008131a151413160f14171111130d01190b1619080b180d110d0015010708
def c20_g9 : Nat := 0xe0ff920f100d0000e00000000a000
def c20_b10 : Nat := 0x140e091518020a1a050517130d0d130518151a0b110717150c160c160516050f080d02180e09161613150a120e0c0f11020512130b1708110e0b09080c091619
def c20_g10 : Nat := 0xa0000001b00900a0000130a0a02000000002db30b0000000c0100000000d0
def c20_b11 : Nat := 0x170c15191112120b0f0717120b040f150d04110807010d0f1707181307191307050e0514041a15191a050e0b01161914061a0d1616020d140616150d001a0f0d0c0b170d17080c12181204041a0508130c011906140d140b130f130d1906000116160d08150c0a18090f0d191609111617120c090114040d15151a0c16121913
def c20_g11 : Nat := 0xb03000000010000300000000100800d0000a0090000002000008b009023000000010a00d000000000000a080000000002200a00000002002ba0009003b002000
def c20_b12 : Nat := 0x7140816160c08050d1107131415160a040b020d15141614041a081a0a0714161906150b0f0f130f07150613191116010f161416150b19111a16111a080c1301050f120b09150e1416170b141216051906130814080100190e161218080515171509130b05140f190e090505141401160b07130f140b130f1714080d190d071109190d0103091519130308170f1a030b1a12180e1313061a17141117180f0a110f13180914080207180008170b05150b050011190806110a071903050a03021a180316041512091704140d05010a091516150c1113170a12180902121415060a0f0e17191517081a1717160b1a0504180c14150111171701181513140f0a0e15
def c20_g12 : Nat := 0x2a000000f0f200000a82000000092008000000d0000900a0e90000d00000000000309b10f0200000c0000080000d1d00000000000c00b0000b0001a000009000000b0000f00000000a80018010000000000000001009000000000000000000020f0090a000009c300010c000099000010e100112000000ef001100a000009
def c20_b13 : Nat := 0x13150f1709000900160c040f07171712141617051316150d03150a151516081813051501151605080814120a0f010e1a0d07060d17150c1a0b0c16150d170c0716190e0807110015190c1618030b19011a0c1314060506150609080f0f0b0f151404141a00150b0a191a131a131a0a191a03140c160009170800110f07191414140505040f160b0c041a15120505120f1703061100190e0e010712150317020d180c14151619191416080c060715160c160617090c141316140f17190516180b0d06150a0c0416140c1607190b170f090d121115141a19160b050a0c17060a0d1503070014030c011a0a1615071919161813180b1706011616171418090801090c0f111a0014000915061a1615040006131715131a0b0711140404161a0c19190117090d0b06181613031704140b17070412151a1a0e140f020d151413190415040719110a0c13191312060e1605030f0f0a1613050c090f1a0417090b16170c1a160a16070f0004000e08130b1217080516090a09131204151616161714110b19080e16161a131708170b0d0e19140e150c0219140f18140d17080b0b131315040f1516180f0917140f1a170c16060a19121405071909080a00181217140717010d03051206150916191a141203120c071a0513181503140a1509140e15081a131919170b13110f090704091113021507080817040b0b0b03020b05181a1606
def c20_g13 : Nat := 0x8008000020000e90021008a0080ca90000f0a200000000000000130000c30100e000000d00c000000008000c0000000a90800e000000800000f0f001000000bd000002000090000010000000000d01000085a000f00009d0b010090d4010020000c0002e0e0001000c0ce0080000100000000000009f000b00001002ce00000000000e00000b000001f00000000c000001000002f01000f000f0004000c0000300000000000020000020000000f009100c020000000f00900e000000de2280000002a00d01000000d000e0000c00000900820001f00109000af000000000140100000030b00f0000000c090809080d00000100000000000b0001000000000020
def c20_b14 : Nat := packTree 1 4096 [
  0x31314090506180f11001612011a19111a171409060d151616140917170c0c160d121a15070e160103170c0c0714151916161a160a1913151914040f0f120e1a0b05060a0019181116171a001317181511080918130b1616170d1a171a0e1315110315090b02041214111a0b05151417071a171a150e15190f17050b0305091a0e07121517111206170e040603160c141714191413130107130f0b190a060d17140b1a14000a130f1919180b13170a191a0b0a060600020d180505150b051916170504171609140119070f0905140c0e0916121603191814021a0819170c1812181a06151619150c0b170c1714161300130f0d070208140c091611190d0d020e1a171a06141a0917010b0401130c14140f14050e150e150e18051318170b1514111a06141902120a050f18180d0313131514060e16160e19130216161404151516140c16031a09080b19070816150f0c150317170f0a151a1807151918190813030718070308150d0b02071615131812090b161604000d010b16111914170a0405131411170a0b0c0e19070f010306010e13080f1a0a0b0a180b1517001118181a0c15090d04040e0409060617000008140805110b0d19160c070d141a190d061307161505150619081402170f01030b0f15130a000a1619120a18070207151515150c00140b19120c150b0a171706170600050d0f00171a0606171711050f14,
  0x191616050f0d0d191a1a17060f02160b060c0a1716111817071514041202120e1a070d0f0f170115161a0716130a141717151713181615170c0805161717180b0f1615040516070b1a0d1809070a060804170d1518110d171605110b14070a1806080b0d191a190c151406120d0a130e150a1206040f05141a1118130a0c0a0a0317110d150e010915131819170c1919191514050f0b1506190e06160c15011a16070b0d0f1201151116170a05150c150a0e1816040f17081216080f150c0a1516161a180d0f030b0811171518170718141108180b0a060f060c1a160119140716111516110004140f1602000e0a0b1a19030316061519110f05121a07031512130512091519070e0c0c180a050d0412081a0c190a161912120306190c130a0f160219050519150c0c0516140c05160b0e0a0d170f04120518050919190a140a01081612160a15150000170c0e0e0014170402071409031101161614030e03140a1605150812050a0708160f0a1708060c031114181a0c160315141113110f1218151816000005170c1203080c070e160a0715000c1a0e01050516181a0b17160115080d0b16111801080516161a1413110f1700000418060b0412110413041311191812191305180e161414151a0609190f15170915150615161615170b13171108120c0c1a141919190816180317080a070f15071613121612060b03081817
]
def c20_g14 : Nat := 0xe200000009000400001e0050c40000000000105800200f918f00e3d0002110002a00b0000000000010c00012000900000000000000f000000b00000000000000100a000b000100009f0003000090a002000000b02100d0e0002001002000003e2000000001f010000000000000800d0409a00000400000000020e0000900000000080000000000000000c000000000020000050002f00c0000100000000000000a0200d00100000100000000ec000000a0d000000200100000000020f0000000308000a0000000200f00000002000a8000002000009200000b0000000000000000000000e0b0000003808c05d2c10010000000000020090000a0e00c00000010e00000000900000018000e52001e00b000e00500e0009f02804000d000000000000000091000109000000cd1001000900c000000000040500b000500e00000000051000b000020010000c0000000001000b000000000d0000000000000300021001200000000000080200000000e000000aa000010ec290000000000f00000001000001000000900000e0a0000010db0000000000000009b800d200008400bce00200000000c900001800c000c00000000000a0000b0000002200000f000100000810000000000000000000003d000000f0000000001000b00000020000000000c508000e0b00000c0000c0000000330f0000000000c10f0000001000140000
def c20_b15 : Nat := packTree 2 4096 [
  0x6131805061403140e1708141519181a0e02061a171a190818071219181a0e0c1a1a0d0c160c0104190316191808170b180f13190415110d14041a150704110b0003131a1416160b08040d19191a14161315110d071317011607091717190d12190e091916171711070415130e1916171708051903160f0b1a04151a18030314130d1a170116191409141a070c161401080a081a051a03140416090d0c16151a151a0f050f13160d04170d1a181118120b0c18160e0514161909040a0d0c0a1316081616040c160b15160916151a120f0f170a0e010a030d0116110b170a120c1107120a1816171916140418150f150e170d151515090a141a120b051a16040418070e0d0f1713070e1a141a1a19020e020b08000519180a0f01150f0c1a021414191a16070d0f0c180502190f0104110e1508040e06011a14190b150a111106161a161913111414140d141613160e01160f1400061409140205051407080c16191a140f1800080a1a110e160007150a15150f05181717080e16041816160e181406041a1604180d140c0a0018140e170d1a051a0417091617191716130e1519131716160512151601080c181a191715071319080a04170411050b0c020c1808081407110d190518161716180e1315061912141707151314141a170d14030f080117070613070508171a071805021305131a0312131601160100130a0711131a,
  0xd0408080716151215031219170d050e19140e0701191701190a02160f071714170b05141700181a1215051a031716121a151305011a0d12121517111a170d14171a17170b0615070a0e13120c160f181904160d16150f0b011516040a161806041a0a1118190c0f08190c0007080604190418141815190513150a141615170b0a08170b1517050f000d0e0f1303060d0600080d16141917161a0a181707181819150d1103150c1708081518170b061819141418181a060f1a0a0c110715010d0411091a0815110914060712140a00170612050a0d170d071903181103160b1119191a0b070e0b0d0706081501140d121a141a130e121305001704170c070d1519120316170c0e0c0813170b17170e0b0c020915060514071719050c16161207170c1619130013160e0a040e0b060b151a071a0e110a130a0b0418181514170f020c0a180f0d170a1a0f0815190a17161507040b0b0306121511121517120b1216051a0a0a19031717121517090509110a131a181419190d0f1a0c081a0814150c0408110b151513181405171a0c180919011618160e051104130408141a081218141414110f16150516140e1712030c0d090a06150a1512150f05061509141215080f0b0f00180f1a1a06120308051102020517150d0d0d04050d0a010a0e0d0e0d0a15041600161a1717061907161a19161506161a0614191a0c15160c060a,
  0x80c0d000304170c170d0e15120c17061106150f0b160c121517130d13090f190c0f1906081109111716130516070d120704170d1a0905130a050b09130917161a080c11150a0d12091709090f12000914160216141a1814150f18130c0f140f061417001304160106120e1615160d0f06011107111a0a1a120c12150a140a0f171a0f1119190211161618181411151109150c171a1114190d111517130c17141a080a0c0516040817041709160c17150a130d0d15160417171a1811131915090313170814000f160e17171216160618190d1611150b120a0a14120a151a0c1309150b160f0518120000111707110808050016060f1918111703021219170c181617151703140c091a0c0c181908060d17150d06181a060d070b02171914110e1809131101160c11191a150c120a0219160d17050604170b071707060b0d0017040507091507030616040a00170c12141a161519141a0e1119161717131a0f04140b16110b16141a1519141518171616070d0c0106070507190e161a0b041608170f171304060907170718081712160d030f140d17151506151504170f0b0c15010712190716111314120501170c091818041a151617051117170e11060504140d1917010817150513130a150c16191504160d0c0b140101190612151514111818151a0e16030e040205111a071a1809050d1707170f191917160306190d0e12,
  0x1160718191a0e080612020e180f060f0f071515030f081a0b0f05121508000c0c0c1719191502171607080a1407181709080e0408050104170d0c130c14191811050a18130813160b0f0b160e151707081514011514120d191415051817160a13050f0c15061108130818151117040b0a09091305140c16061a060e150a1517060c181607090c001806171717130e181515061506030d01020002090f1a1115021417170b061809141306191403111a170f0b0d0b17171213171a120316160f091a150104170405110b14150c0e030b151a141413140f150e19040d0712150b06080a04050705070203090c0d15140b0e1717180d02060a0714071317110a000a080f0f0516170f04190f0418060a1611131709001316170b1614091311080c1a040b010d0a03011607060d1a14091214151316060d08160a161a1707030d1418120b1505160d0119171818170114120f050c1516050d150b1a16161515190e071612170f0a1815161514070301051a0e1419190e081814160c18040f0a04090302160516130c09011516151605071a07141911030b171502161a191616191719031607160418170e1a161518160f0f1316171a181213150103111519080e1602121918060f0b14150309191414141a1a1111000819090e16160c1a120e171906170b160f090f0a150f180a160d09150903190a050d18150f11051a0a131105
]
def c20_g15 : Nat := packTree 1 4096 [
  0xe0000001000000000e00008001010009000ee0001b00f00000000af010080e100300000020000202800008002000000000000000000000000000e00b0100010e8000000000000002c01200010000000000c000010000080000000000000000008000000000a08000100000e0d0000000000000e00000a0000000f04000a0003c00000904e00000000a010002900102000a30000000e00000000000090b0000000f0000000190000000050091f00d0000001100100000c0000000000000d00000bff0b01000000e02000090000000a80004c0200100000009030300000000000000000000000000d000000000000000c0f02011000e00a00b000000480000a000e000100000000001000000000000000e0000020001000f00e004005000000000b200000000a00000010400990000000ee10000000ae1000020000300009000b0d0d040009000000000002000a0000000050010000000002000e00000000f08400e0cc023000090000000200b000000002d0200080d080e0c0000000020000000a0000900000000000000080000f000e0000000000000c000000000e0000a020000000c20d00300004000000000200000000000900e00c000d100300d80000009000000000010000010510ba00a00123004f000000100000001000000000000000009a80000000010d0c001000000b0000001000009000000e0200000000,
  0xe00000000000000000000000000e00000100e03e000000e00000000100f000000000005000b00100f000800008001200000e000000b01000000000a0000b00100020000001c1000e50000000000000300130000d0000000100001900900022000800100009e0000a00000000000009000000000000003000ab000000f00100000000a100000000c00e000a90840000000000000c0000000000d000202040000000005000b00f0090008e00000a90f0004090005250000000c00000090000000002080000bd0200000000019090022010080b00c00200f00b28009050000000a000000009000a0000000000033000010010c00000000c005000000000000000000000010104b00e000c004000c00b000000000001300200000f0000000000012000000000d000000c20c000b40090000008000200002c4040000000000030000900b0000820000000901000000f10010000002001010203e0b000d0e400000b00010000a0110280000f0a0000000b0000f0e0000000b000000e00000a000010033c80a00000000001f000000000a00000000020000000000f01000400100000d000000002000300002b000000e810000902004e0000901e900000000002000b0305c0000100010f00000a030000a000800000200b0001000000e21001d00000000100c50000802050d000000000c59000b0040000000000000b0100015000000
]
def c20_b16 : Nat := packTree 3 4096 [
  0x8170e0e0b0c1616170f150c190f05181917191100120717050905060007150b150f11151406181113131818171508171a110e0f12071617131918061417070c111a0b0f190a0a0d131315140516070d050f0217030a130d180804150a1a1517020a1214111719041a16070c030102051915160b07150a17131918060913160b07060e0e140c170a19190f181219171206080c000f0b090a05030a120f130706170f191a15000b12050f15131219071814140b0f00160c19010e1611180e110c06140d0d020a16190d1a020d1709140b0c120516171413081101170f1412131609170d1a13170d0719021701110606041907120a0a0f0d06000c151a0a19110b031615171919140f13121714031311190804091a1613160b0c09061909160116171516080319150f0e190e12150a0f0b08041313181a051701080f0b16080b1517170d061515001703171a19190a15071417051118110d171508120a001a150d000915190f02181a08141805030405040a0a190e06150a1418061713000d0400170f0f181606190b1a0e14070513070711030c1705151612141a1a0f171500160113190101130a14190e070b17060401170a0d09000b0117141a15110912151417121814141317150a0106121315190e140a15040801050911160511110f16040205151719160f19160f0305160b0f110e0f160b17061305150a151a1517020c,
  0x3050f1a0b060e17190e170d170f020d150507080e12161a1516050d0a0e151917161504110f0f0f110314171715071116160d11160007011105181706150e181a111913130819120b170919051318070d171418050a1315190d02131717070c130a180013061108000209071903160a1615171a0514171616170b060e16180717171a0a191116121715120e0412070a080e19170c16150b1a16050b1a0c07120e1a090a1800151a1714131a1619170f0e07170a170b180d181a0f1319160d181a1514050f14000d020b0a0f0717180409061517170d170a0114170b09030e140716071617150f0c02190e1618170715091a1216041a120e06170f16051916061419160d0a0d0d18180e120418161815170b161708170d0a181311120a12000c180d161515080a18141a06190f170f08170b0314050d021a0c02050f04171514181209160a1609160b17180603170a00161415170919190a1419181a170c080e171319010d15140d0b16160d0f011704140c170b1a1605150e07021a14040a15000a17141417000d141a18191809160c030b051407160916190e0c0e000a0d16061a0e1903020813160617060415171a0f161a16070c041a150e041314070c160d140d1a0209080b0c0318191404160e17070d1708110a0708161a0416070a041909160a191703050c00161a0519160906090c16150b0113061117181a07170d,
  0x161a151315130e1917060415160412170f0a0906030503070e14160a1604180a1707050b15190c0c15060304151a050c060906111708180f0102031918060b1302130714170d1904170b12081607160b150d0a190b14130e031a060f070c1118071a070e151a0716031714110f0a061a0c0f06150e030915171a02040f0c0e0c071704140d170c0e0d0d050e0e140619170a0d1809150b06081508151504011302160617090e151a0f1402190f1a01161713070f181316140a11171515170714091a08150716191101000b0a03131519150608191a131615060714170c160f14190d0c11191a16111513180e171706061617190c1a17030e130705150c140d17121703110715031608150817121a0e1a060316090e14001219151105080e0a1a02160a15161102010f080916050c171213090b0d071109140c0d140a1a120416110c14171612150f191615140c15060b050d141a070317161701051a14170e140e0f13150d060817130606171609141313170a110c1a020c03050f090f140c1a09031a0614160408010f151519010918160b1309081a04080c0a0e17031417040d05111a151112010319131915150e130c1706111616020d13151a150c16010b041a0d0c150c0e17190b0b09191418181a1712180509180f06190516131a120f0411060d0508031114091a170301011a141718191a090b080f0c06170007090f,
  0x17031614060814181815161819170414171117180d1a0f1715011709160a141a14081908070b1916160513011a15020d140d15151216170d14141514190a151118150f1a081a121203190d17130c0a14171718170b1907081708041a0214081a18141505160b16111704160c18051906181a1a0a161618191702131a1811160d00160e0a161608181a14030a1a080c061516161a1a15170815140916080415110f120a04051711181919161313141807171617110e090a0c150a0e18160c110a06090e1405190f121a0e1a1a121a0616160a021a1a021811111511080b1317120a1a0f17010b11081705160616010c06071716190f060d15170718110b1a0c18051a15140e09021902150a1a19091619190d1716141918160c0016050f1415180f191a1a140c06170f14151a130f041613131707180c1614160e160f161516160f0d150a04041608160b1708060b160c06160f1801140e061417031214080c1a19190b0f161a0c130a07170d1a021419180b15060c031419171204150e0301180a061a06091408121a0c160e141215130e150615151717160c160b0917030a08141715110a14130e08151717140c090108060f0f140a0416131617170817171519160d17081a090b1616071313120316060d0c1a170815190e0f060f18190a0c17170c06111404010b06051109121717160f0512130e12160c19120f1115151a,
  0x12081a18031415080a1916180f17090b06040d160917181911171a0b081700170c13140601150b07171107120d0f0d12171618151815150b160107130b1502131a0d17150a04050a060813160112001115050c1a0f150c1a13161419141714110e081900070e15170b060e15170917080a0b19010f1a111a020d1612161107040c1a1418060105040a1216081913151509050a13160a15171516161800070c0b16190d060d170616081a1405050b02171607140d0219180d15001a140719160e1912081616171805140f16171919051a1a03090c16120d071a0e05051a0e1419131519080f16051209170e0d170c171708161611061517150b0f1606070507060a190f091517180d111602151708171511171711130a0a17150c170b0e11151306090e061412041314070609120f181817030301061904000a171219150a080e0103150707070811160e170f14161412091218130b16190a191a180f1615141405030b080815170f03190311051a0716060616150704181716191614041902140312161308191601160d031a17070c12190f0615170f121716130e090d07020f0c191a080702050914120d0c041a0a1715071516161a0508150e040b190819181a1619190817151616080919030700170b040a190b17190b0704070901110d0e0617180704150b1717061112000914090b0d1217181a160c1711160f17190e09,
  0x70717001415190806120916021606170807191a031611131a13061816121617081718111707170504160819141a0c04190c1919020b040c07061705041914161916141916170504150217150f1a07171416111a111603170c19181206160d1a170519090d11151a140e120c160504110614081517130d0b06060219120a09051a0c181801140c061819150d17190e0e140f06061105160e0a0f140816061914020f0a14090416170c161715190f14171a081917001905150105180c14140716190e0f1714130f040e1908081903170c1a170d1318160e171507140c1a0f190b170718140319000f150304120f130a001501160c0819161916191717151411141616040a190b1816131211010b02141606170d0f1309000816141a15190c0311031308080c15080502080b181a1416191504061813061816071a1a1514070e17111304080d150507150216160711190b09150b0a030b071a190316160b13151512171715130a170418191114170e16161601051a0215011a1a061114161a02010e1615131514191819161718050a0913170f08111819191216081a1a1305151102030f0a050e13160d1a091508091516140b09170f15031918070d1909041517020c1a110d19020619000e0a171900151a04180c0519170e1a010c0c081312150914140c0f160e0f0006120c16161916140f16070604141a0005051a14051113,
  0x1a08191717170f0e0316180917060015081218131616140d11031a081a1317160f14121a18020e1a0b171a09161906160a03160414011719161a18181a0e17171906151708081417011a161618160e1816161701161619080104171a0b160a051a0d14160f0c0815180817161516041213121a180515010d19190a051a070c0b0213171a04090418151412161a19000d0a1a091608171812160d0717170d080d040514090704180a0809140d1717140513141600040a0a160b030f0e191408111a0f0b1719140306170c160d1807181a170a18150b170e1912131a18171317181715150e160711080c1a0217030518110b0608181816150a191608130316160f041a180906160e13041705080e15181117171515040f0f1613030a0c140616170d060b050d150e160c161a1a1a160e0f1914161808140c1501170418031715130d19180a0017070b080c13060e1a1518190e16181605050d060d030c0f021517181904161317140806050c1a1906191a14141a1a1a14180a17031715180d160f001a1618170c12040e1a04161309060f050a0d180a0d020d010416190c17190119060d0f1119191a151503170912161608090c1a0e130c1a14080f18040411160f1716180f1416060e03090e050e0c190c141814140b151a1a0f1a0907040c120e160d150119181404131401150e171915031614151518040812091516151616,
  0x1a131417050f031619190814120108010c03061405170619010c040c1a0c0c161815161a16190c17150d03070b1615130d04080b06090c1517041a0f1715110a0d17070f001406180800050b190e1617150609071a151907141a060c0808171902110e1707010e0107060e15170e0b08070f17070f1a0a00071615161617111616090817000a1911160b141a0801151a051713130a0804111419160416080d151108191a0704091300021a0d1601131418171609070f161a1602151a17130817020f1817120e16171719160b17140c0f17161819070609160a0a151a081a0e190d14141a191716151907051a190701160a150615151318140c190f0f190c041a000d0d070d061412110e0b15160f0b1a15040f14030d1607070d0f18000516010e1a181416170e0517171815171602180c0c0c0a150115170c1715081a0d011517191a17190d1804140a1a17181a06171903161a1a1316080a1507150f0d0416060b091a170d0e1a1a03080c180b170e1515080c16160a161805021303050c1606151914110418171619111603151918111a130d140314140800020511070705161a160f04150c0d15110516190416121a14090d1a151611161a161a17121812081a0414050c120602171709160117120c06030e0315161a19071319091a0d06040b0d090717161117090a0116010a070e13181914190a070e16111900190f00
]
def c20_g16 : Nat := packTree 2 4096 [
  0xd00e03000d00000b0330000e0c2500000a0091b002500e000000b000000000000010000000fa0000e0000110000000000000000a08ef0001ada000300b1000040f5000000000108b002000000000000401000203000c01000000003000d000c000000010000311010001000000f08a00000050109000600000408003080c0000000000b0c104d0a0008000f0000be0000000001001000000000040480000e050501000100d001000000001000200000000260001000100d000000d009001f0f00000000f0000002090000000e00000000b0100fd0020e00005000f00a000000000000a020a00100000300f00000200d0000a00020000e9000001000100e000025104000000900000100000000000f000000001001000200210000010000000000004b0a0000010000000e000d000004000200000003800801000000200000b010000000f00000000000000000b0000000003000000c000d0000d000000000008000005000000aa0c0001080d20f00090000f0000000000000000000000303000000400e000000a0e00000020b1020000000004000000000010000a00d21000e0a01000000f100000c50000000005000000000000000000a00001000009000f00000000f0000010d29000019080000000f000010001000000300500000100b0cf000080000a0f000000d000080003b0f000400900000b01000c0008100,
  0xc03f00000040010010c0000e3040a0000000000b6000000000000f10000b000000000000000900001b0100003000000000003020902000000000dd00100000f00200e6000a000000aab00c10000d00a0000001000020090012100000d000e0000000000000000005e0000000000000100008000010b020000f30000ba0000000000000000300006000b20003004000000000000300a0000e001000cb2090939c000000f090d000d0020004000100b000000090080010000000000000400000000000000000b000f00e00011a0d00d0000ae00000051f0000000090030dca011802010000dc0f0005000010000000000011000000000000132000000e000000d0c0500e00e00fd0ec000000000020f000100090009000c0000000e00000000000000090001000a0d080000400000000000000e00b010000000000000a10000000010f0d000000090010000800000aa00a020f00500000000a1f00002b00dd01000004020000000000000000c000010d00000000d0000081008a000100000c0001be000e040301d00000e0000000000000020e2000000f00cd0000000000000003000130000bc00d0000f0008c10000f00000d0001000d80000100000000000000000092000000000090000000000f001000000000000000000100ba000a0a040000000001000000000e0000000008000000000000000100000100000000080000,
  0x300c00000b050100000e0e00009fe10100e0d0030000000000000000f000040200230000ab0001cf000f0e00000f00d00000000000d000000010000000000000000d0000001000000090b00000f0000000004b0330000e000800000000e00200010c00000000100c00020150000000200000000000000080b00090a0d8000e800000020000009c01000000b800000000000300000000c0000000020004d00100000500909f00000000000000ad0bd009100010000c102920000d000000d000055f0f000f100000c00000002000008000000093000000de000e0a00000000ba000000000000a000000000100000000300000d000000c20500b000000000000000000ab000400b00000204000c000f0100000000100000001f040f004000000000150000000b0000c00005000200e10000000401000f10100000000000c080000000000000d000f50000e0390e200000b00001050000000e2000000040000020000b8100002100000000a000000000d00f0009000f00c0150aa0001c00f0000000008f000209d0d50110a0014090009000000000b0000000f00000000100000000000000f080090000000400000028000000041000000006004000010020000d005c00f0b00010000000a0092000000000000000b0000004f0b220003000000004000c5af000000d000009000000000008000001100000d00001002010808000,
  0xf000200000000000e0100000000020340900b00000ab00000000a1000100001000000000000e1c0000c000000001000010000000f1000001000000e32f10b90080000f0e000000ab0000000f0200c000000000000b00a018000e0d000e001000100e110d01000e800000f005000000000012b000000050f00d00b00000000000000c000004000000000800000002000002100a10019000000000b0900000c100e00009001000d002000400c090004000090000000001008002d0b0000000d050fe001200d0f0000e0000a0000000020e00000000f008009000d2020c01000000000000110e0d0000005c000000000000001a0a000a0000000b0000e00000000031e000200100c0000ea0000000019000000000e00c00900c00010200000110001000900ab0a008b10e200001002000092000b00198f000e0000000000000000100000000c0000000d0800200aa00000c000000000d1000f20000b000000000001000010900000100a01000900f0104b30a0000008000000000a900400022000000e00010000001be000090000b09f000000030900020000c00000010001f000000e000000000000f0000000000001000d04a00000000000000d00d0d0009000409000000200000000000000b0010000000000f00900d4000000000000000a01b00bc0000000000e0000c0000000000f000000000090908080c0000008806a
]
def c20_b17 : Nat := packTree 4 4096 [
  0xe1a1218191a0418141402160e040419060709150b0804171715140b1702191a060b081603041617060d0704130218130e1619070709110c080605111a17140a0f0716110a161907011506121800121a0e12120a05140a1319150a1a081319170611160c191200170007161819050413160e06141603171a01090511111405040a17040b0817050f160f0616130e110e0a131706161215171608130f151513151a161500071505160c05111717071617130b0d0a1617191713041a0f07170c07041318131615070d0217130c1701181a191a1313151215010e17150a14041913060f0a110d0619150516050f0d05151a15080c1815161609060005160c06131a09170514050017091a0d1805191a1816141615160616010716140b050d0418150d0217161613090116170401121a05081a1716010c0c120b18010d171a03180a1a1717140507120d0a1613180906090a0409181a0003180a140d0a0f150e03110a1619161604031419150917171a151517161a041615011516090d090a170f0e1a14190d170c1614151a05181300190b15150a0e0c0d1614060f041a19060f04151613170b140b110e150919190c0b17170b060f0214150b170311190c130c15161a170c02000a1415040f1718141412170f0316140b010f1616171a060b17160e090809181a0e110505161a151714071413180c151516160f1216181a150116,
  0xe19140e0a1a1714171417171715171a081a091a05050217150706081a1511071819161214030c161616170f151315171909161602191807071411170c0b1116060f07150d17051516150c151803171411031607171a180c161407090117190f17170e060d01151a0a1103081a1318150717151111071819071a1612181a0416051a1317130b111816190617151417120f16161a1715070c070f13081713190b1519170809060a051916020116110d05170316001a140a150e1705061a1616110d1a070f161315051713160c16191619190412170d190f1a0a15091713111913170f181a0b090519040011170302140f0e0117191a17060a070b0c0f1517160a1803151407040c141719050d191a160903081708171716081911170b0f0c141803160716170a191a11170c15170202190d0c060f090c1706120111120e03190e0615170511170f0107051709081219171a0f0f161513130619161a04181719150f190619170d0417141a0904191a0419131718111702020e1606131608160c061a1a1a161504030901040c15030a131817150f090d191413141707190c05181a140c190f170618090816180906030116180c150e18010319010711180512110f04151911150a0606190d09151319091a130d0b170505161617121117181a161206161a091416041707060917140418160515161a09170e170c080b150f19030f,
  0xc050205071a0f140c141a190e01171a050d16191a1a0419110b0d1616170a160813081a0f17170a161608141a190618181116150c150a0d151916040716170c190c18171905171909190d1a16171606161a150715190d161707041703170a1913150e140c1118080805060e0a190b07150818181805161616050c051108080b0f16191a0f0c0108180f09161616000e1604141a160718150c0003170a0b0c0f0c1919080f1718110d1a0a1417071613140f19180e160c040116161a1a150b1301190406161a050b17171714171a071a0b040c1616021317160a051716030318170a1a0605140d190c02041601060f11120a160f061515090312181703020713030c0c090615141919150e170a1513160f0d0d150b0a0a1a1a0905080d050d0c1a0e0817170e0416180d0e0f1a0f161a0817090917190517111a0b0f180a16161916180b0616190e0817181a17031717080e140e031917170b15160d1616181913091719081111011917150c190e070e1607110e07080a1a1519050d11061617110d06091617120d0515141613050c160e1712181607161119160d19190c15160c141a01031619090e041215031a161a13020e0b0e0b12080c160408150414170815081a0f14060817150f15171705160d14061609071914071a15111804191701090d16181414151817030d15190d07181719151608130a1916131a0a03151a,
  0x507140a160a1916190d0b120e010b15121705171a1919190f160b14010c1717061a1216000c1808190d18170d161517190e1618060c13011701180716161405171a1a11001616051316060a1811151a16040a040f14181a17190e0a06190f19171614000e1700140f16030816090b110e141701171a160b13040a18120704180708141a140a05081714161a0514150d0f160d130905180b0d1604170d150a180416070b1714160d0b140c181817170b17151a1a07150216181618110e16080d17190412141a1419141a1516031905000202051701131608141a051a16091916191918110714150d190b08080b060a041517170c150c171714190819190d181a1716170a07130f16131a08181a0f17180e1613170305171a1a0d16150017060d0216131403171311170b0d090706170f16161a0f111900161406060b040818180d1307081906180b02160b170e160a170e0918191a170a17190f1115091a0416160314190a06031a1a17181417190f0e1a0a170c170f091a01060614070c150e0705091a190f151816170519150a17181917121a17190c161a0c071a1913081a16191a0f04061507111306191617181a160a0614131519141a170c1a1512150a1a091101151700170c050e0d18150c1417121519081a011706020d18091a181805070a160703191707091a150b19181107150d1a03170d19150f14121a110a18,
  0x171917160a0819171a1604071a0a111508011808060d0b071a01151614151816011908050511171a171416050c0e07080b0c0d0e160a041618050c19171914170913151803140f19021a171a16190614041a060f160e19140403110a0b021716171611160300180e0a1917170417041614040a0a0c051409060607111a0a0e1617141505151613150e160f1716000d0f0e1a120f0b090d0c191704151416171900030917190d170d1507121519031317190d1709160805080a140f1a170f15181a1719180b190115160d18151504151214070d05170d0019150d151a0a09140b16190a150714020406150807031615191a160a1714171812061915121717161616021214170d0c080c190e191606111a160e1418170f1916010a1a0c080e1201131419191708111408160a15071516150813161708141815160b030c0f1717090619040c0b0f0d181a040e0b070e1717160c081916051501111716050c021918170f0c15001a0712070415180a15171707160801160c0b17070f160706021616181a0d1317130918030f16140d12081a030a1406150c191917030217141a080b11060a0a170c010c1702161a180e181a1a160c0d0e0c0d131a08121a1416170c190b09170c0a13121915181a160c160c1616180c1514171a01171a19060e19141a131a161703180d0d16080813190b17160c0a180d1205190816071519131115,
  0x18081a06131a16160e060f150f1a1919051a1818160f14060c0c1a14160d13170308141602150c1317190d0a0b06170f18170e1a1a090c0f1419120d160202110e0c160817111519071a17091907150d0b1a1813160f19111a1a16051617140417150d16171608151806180d04070b1614131516041a120d0e160c17160300180c15091a0719091615061616190a09150d061516180908190f150b0e1615170b16081613070a0d18150c0909150a0d070c0c13051417191a080b1317130f19180619161919190819160e151703010608191509190c111807171a1206130516180f170e0f191a19111907050b0d0417110d090a1a180c0e14071315150d15041a070d19161614191711170916191a19161501170e1816121a19170b040d0e0f140a1a0c16011617161914170615190b1a18170a1901140e19011517150b15170e06061617030d19150e0d0809151a0711170f161a17151817041a070c0e061718180c161a1904191a171414090416031a190b0a010c0d0905061915090a0c01050707111716170c04110e161a1617080f1617161a16170a191a000d15151405170c0806130f14190619110613020c14160e07181a170c1614121a141416160e1816120808141a12050313161a16160c1a14170c1507150a1a1917160903191916021a171517110c14160b171417161400160b050f160e16080919110617140516,
  0x18031609081a04160b0417161819021906150a181617081a17161406130e1716060b161919190b1814171615170e16120e080918080f0b04181917111514161817141819161a120f0e170b150b13150c150e18161515090c19140b140a1a1916161712131801191a1619021707070c0f141409010c0818130216181916041601040f16130e0f151519151a011303090a0211121703081917060e1a1a1714151a0c170a19130f0917150e0415191703000e0d1a111419121919161a090f110b15011a18140f1700171a16120815001906070b0318150e150f151515090f0f171a1a080f1a0b0e0f070f041a1a161a170b070305161606191a1a170a0f1a060c15050c0a180f16180d170e180a1606160e0406081603150d110c160517090306180c041a1a0714191a15190d0a031904081a0f1719141a0112110405080d140c170f121316171408051a0f1a0d191717070d1a17161809180601050e131a12041a161a0b1a0f1705071708150e1a010e190e081817150b151a01171513170b06180d14161619080c0b15150a111615191208051506180b12111a191a131a1a0b0d16030811010e0c180d020c160f1604161514130402171819010d0b1a0e11181502130813020109001a0c07160b0a160c140f0215030f0a17140e0b151619161617060a170309150a0b0a0e0c1904190a15140d16061a0e07171a15181a081801,
  0x816181103060609020b040d161a1819150e190b1a14070418141615191315190f111a17111115171715090e0c0f0514170a0d170707070f0c19161315191712190f0b1a16111914141a1a1a1719110b0f1a060f0909170f111616090115141401171a1914041717081914180216171216041219070a150f191507131a0603130a1a190b0a15130f190c161415070817160b1617151415070c16061919160719151a1a16160c05110b1714151711071904161a1614160e150a04050e0f110e181a171717060d09180f03151515050e190402120d160c071207160e171815181a1909091503140d19040b1a161816130f1517190c1a1a16051905050b061917161a191a0c191309111616151708170e1506020c18050b1719190f110c0d150e0e110d161505141714171908160e1915081903181917170d0719190311170419171a0c0f1a0f0c120d15090a1904140e071a171808070b171a1119051a07191217170706161802190c0c1a1a1a0909190a161717180206050e061416081607131a161407081716040b19170c1a1500090c041717060f19011904121416191709191116170a170c170b190415181a05051614021a180414111a1111160e150919000d06080f0d0908111a07170d07171819150b0b16160616151606160c0b17181516041817030017041a05071a031700081a0c060f171a1917190d080e0d0d1713,
  0x19051a0607060812010e120e0c17060b15121618160908051408020a1609170a18070c0a17140e18141a15160e060308130a0c1a1417010b0e15071618140114040d150108041519061702130f150c040d050d1a1815180a0116020b060f0e1a171a1a060d1a091408001204150409180d11190704170914180203180f040c15000f081717140a141516130807041617160c05051a0a18191916021613160c18191413061816060c14030609151a0407180a17070b1218140f1a1516080a14161716111907140d1600060b0a131907001a14060907150b0619190c1618161515131216040604160f1104081601140719160305161a0b031a16060c1515070f0f051a160d16160d191600171616020e011a09061716170d151717160b0207131a08090f090d160c1a14150d1613170619150a0c11001116060b0c1719070d001309060509190c1917170d121403161816070c03131a1305060f140713141218081417081306160a0c1517141a0716160b0e0d11170a0f120a0f19181a121918140a151113190d151517140e151617161616071515011a0c0e01160e181a1a190f020c07141502081a021a121617070a120b121814060a130013140b0e1817160407050c19170a090b16030d0f0b1a0c0004170519090a1517060413040a0513061911050a07160b0119171713191315160b0d080704191815091a12151616160e,
  0x161717181419070808161615191218140416061603080b0f1a1615170b04181a17150c051707040108071309161616041701170e16171119150d08191907071a1314181a17040c18170505061408030a08130d191a1417140c16161a081a0e151611171407140404180e0e0e0f19150b061a0501171a0d110f120c181604160f1a0a05180e0617171411160d01171614160406071a1300010e06090900060d1511160e19130d150a0517040d1a0603141a0f0a0d0400190a0205041a131414010f0619121414181811170b1a1507151a041a080114160817160b0c180f1711160406091306071815150b051a111601131308050a0d0614170903181719160f0812161a1203111800191a1514080317000817131a0f15171a16070905150308170504171a19161614160b0200031617180616191207170d0e010a161714160e1613160b1a1712161408160e0817151318070c0e0a16140d080f0715120c0e15130c070b160b0a0e161906030e1709170b0e1a0619040115171a05060d0403170f0a171318090607050e0116130503061408131115090a1507170516091616001102070d16150e0b1a0e13171a191617171615160b0f15120e190315151a1918171705040f010d111616000f1305121606090b110d171917011a0d130f0e050f0e1a04161207001611180a180c1515110b170f0a190f15180c00041616070d0f18,
  0x1719160b191409151717161617021913161918150d1617140404131816151a0315141719141915170f07161502021617160d1a17171407131611161413011618170b16040c130a01010c1607060f1219160c1a0312151701160b1a0b11161a1a160b0c1916161a130615151a080705180a19190f1511080f0817150d1a141418150e0a0105170501190f141919081503060a080a080508041617121a1a081716051417070406120506160d0901071a17071615170a0b0517150718161717171708161719040a18110f0f17051700110215170c170116161a15091504191417020f130b170b0508190609141508181a1507140a180d0616071a17060506141a07151508161715180212161a060f0c11150c1600010303191219120a151507081602190b1115170e011916170c060b16111117040a141806141612050517170a0d190b1217050d00161a160c040e14180e141808060b0a1215051a1715030c1811170e0e0a190b170a11131601061619141a1917170a160b18121115030d080f051a191417090815170e0517020c160a1103091317030219130317150c070e12180b0d0d19170e170815150b1619151907140c0e1815040914021618190c19161a160c16140d031814111519151a0f13190517141617150e0e0f1a1a010a0f190603171a0b00171415120514180213170a16161802160f141a19160f0c151809,
  0x1a061205171300121316180c1a0717170d0a130813031507160a170c171706070d0313040d190e0b0b171519151a0c160d111819170a1713161a07061519170c0b14071419140819081516080c19130c1516120a050a150616170d19160f18170e0d060e180c0a1606120b040f0e07160917180b16041117181202051a1a170c18151a0c0106181608170f181609000105141506140c120a1a1a1a1516081615191a0b170705121617081a0d151a0d0808050a0718000707190c0c0b190517161a1418151507160c0d0d060c160a161716160919040d091a070a1818181a0f141814150e17191904171a170d0708060e0a09040417171506161a170e0d0c13150e0d1416060f16181a170b15131a031a160914071703161616150a161915160116130a08190d0c17091a171905170f12150709040e1a1819171918080816170f15141a180a0d0c171a1a120d0a1a180e17170e160719180d12040c0a08160e0b0e130c130708171611050609151716041714080116171705191a0d1305171815161a1918170c19170d1a0e12050909170d0b08131614170a180414040c1613120d1a11160c17190016030817091900181805160917081505190c16190c0a0e0e0d161509160a110508060f0c14090e17090e0b140c171911121911191a030f06011a17170405170d02170e0e161a171a151a0a06170b161a0e16181716190308,
  0x7161511161a0415130c181a170d020f170a13090817030f160a060d170812091616191618191414180005171a16161817071617061a0a121616160f160e0a180f0c1a01050104150a030c050c020e1a190b181618160e0c0f000b1418151618040d05111117061a170e09160e030c070f091a161111180115051706140c0a0f03031809161a180b0b06171a150819160a0b15160d0515160c041a0515020b060e080a110b160e1a0e0a131917140c0d15031a130a1a17161208170f190708010f19161a191609190f1104180605031115121519091715161211090a02130c1819161314161704161808091a13140e0f0f1a1a18161a17190e031716001a181a140e170f1616151618150f0f110005141909181703030f091a19081715130615180c151518141917191a1a1a181611040e070519161711050717160f0b05090c130617011919060c04161317170c001a0b08040f131a17150b0d030b090d181116121a0e1513180719160c15090d04041a1a0e111a1a190d1a02180418040c0c0a0b06160516161118141a1815151518151412090a040e00110c06150814160e191a0f0d130015180916051515080d08150f080004151507010905160e150a12160c041304131901001a160b0c0814181a061618171a0d051a0512141a13181116080a1a0c190e04180914140b050a1405071a150304190e151a171613070c17,
  0x61706141609070e1714170419190b120f150b19181a170b1409171719170b16121612050e0d19160c0416140d19051809011a041716170b191a040417170a150605181819170818031908171711161a09060e151517180c18001519170e15160b0e0f170b1705110b1208130c011508131605070f031509010c17120807021a16161605170b18140e0c0908151418180515130f1517181615191a040f040f19111619080b14050914031a160d1411130715150e06080b190f1316061719110400141713061a1913150d1a090f1a17090406131a161509191a19041707170c0c151a0b0a0f1415150b17170f161a1819060816051a1513091407080a0a0d170c1606171817011519160d13171219171a1a16151a050c08171716140f1807180c1a151a121503140a0f07181a180a0412190f16050e1305160a1415060a111813151a180f1617040d0f1a090c18161616190518140916130e1117090a08160f04151a1808150615160c051718140617190809150c07170216180d0d1317150d161a120c05170d0d0c15171a0719121916110a12171a030b060a0f14050d150908160517010715051a151918191916060516031316150a01111a1517151905080a0f15111408160b140a150a0d0b120e190c06030d06051616160a17150b030a0f06040b0501190f13021a020103170419151a060a0b0d19070716041907130c1a,
  0xe0512140b1607091a14151a16170509160b190e051911010113061508150715151915170d0a141718191418160f0108191719191816170b170a07050316050f180c0d080b1708001119041614190715131a1313051916091619030e1715180e0f190e1616140a080b02170917000b1609150a0a1a05160c060516120c08171719160f0c170618141800130b19050806130e0d010f161514190915140815171906060b1a19111611170f0714170c11080c0c1717070c141a1a0916141a070901140c191a020a16180e19170b080d03160d1a05160f07070817160b161a19191902170d060509140d0916181615160e12140b141414010e190708151a171a0916190915081911160f0e15151a170904191904181a0c191906150a0b060a1a0e0f060817191417051617160e0116170f0e16170615180f041a12160d0f18040d0f17131a010b0c160e031416160607001204111205131416140b16140b17131707110919010a191712191713150f040516191a11150e0c1415060c1714031a0e161616050a07160218170d1405170801160a0805150319190e0c1317051916161502050f140b0c010d191a071307060d110a151918060515081a0416171607160b17091a0d041a03161716181918150e1716030913090006150b16150c170e0f0802071612081a04160717180516150f0e0d070b1a160815150e1417190f040211,
  0x70b160d0a191916010e1a17050c021a160a14081609030f1a19120d1409160111191605161716040b0f16110d040c091809160e0f081513181a031917050d15061a161214011419150706150c1718170a03151a03160f15180f1a151a1a0615190e0d160c1618150312070d0f021818191519181a1701160e17110d09020e181315151719111712160e17161717090a03050a19050e19191504071a1515180e1a0f1714180d120e171a041416060a18141519181a0c16171a1a171417051501050a08060f15011714150f12140a14060206130c0417031a120713191a0f15051a16170d0b1a19070b0d061714080612140911110d160b080b1a1105121518140e131817070f170018170319071505000f0b1916151611171308160b180a0015160c141911160106190b0f0e0217181a18041a0005130e0111150c120307180914061606111a190a1a151515160a071816140d19030a060e190a181913150b110e0e110717040b171717160e16170b12071a1817110d191112060e0d170816170e13060c110d1514080b1a191a15080f0b0a0c090b08150f011a16150e13181715081906061901111709161905130f080b150608160b0e1419051a0c0716160a1305161a010016150e16161818040c11041608181a17180712041109150719171a061515160c18160a13031707081614190b1a161a0b14130b1418131917090c
]
def c20_g17 : Nat := packTree 3 4096 [
  0x3ad0b1f5a00000000e50000f0000300003e310bf0e00d800000003000400000300200b001000e0100030000800d1000000000000050dc00000002000020001a000c001001005b01e0000001000001000000400e000109000000400082000002000c0a04020000100000001000020000000000f000000b00100000001c000ae00003000009000a01fe0001000d0020fb00001001000000000c00000000000100b000010000a000900000c00010000001001000000000100100090020000000b000000000000c000000001000000000010000300000e000000000000000000000000000f0000000b00023001002002000a030001c0050050010e0008000000000000000c00000000000b1c00b000000b00a10000000f0f00000000000100002003000d000000000000000000000a0060000100f0000e9000d0300000000001000300940c00000010f031b000080a0280000f0001103e00002b0100000100000080000c0040000000f0800b00c000000000050f000090d0000240000400000e0b00b0000000050fb208004000000000b82000b100000008b00000000300000c1800000e80000000000000000000000a049000000f80a03b002e0900000f00000090f0000000009e00002d0000000000d1000005000004800000001000000ad010000a000c0fd0e00200000910009200000000002001008000c0d80080000d,
  0x200200000000010e0000080000d10002000000010abf00f00000100020c0800003f002000000d0000c00e0000000dcc00e000500d000001090200000000000000000fee0000003000000060c0e000e0010d00f000d30cc00000c06000f00a000000000da0000000800400000e00200000000000000008cb0001f0000000014c00002000000b00f0f0080008a0900020001a0a0000010ba00000f00000000000000000201020d0000040c00090004d00000000300100000f01000000000b000000000210000b00a00a00900000000b00000000000640020000d00010000000000010e00000f0aa000000100000000000a0001000000000a0001000000000000000000000000a000c000000000e10a00000110de00000000ce05003060021000010010000081b0c050000f400101000c000000000000000000003e000000000200000000024d00e000e005000e000000000100000010e000000b000fa00000000080001d101000000ae00e20013000400000000008000000a00b900008000000000a00050a00050000000000000000000a1003000000900100f001000000fd04000e000100601500b000da0cd0bc0000c000000100000020000000d00000910000dd0003d30002010080500b0000050000020000090020000000000e000001030000009000190a000200000000000100020000040090000100c00003000000,
  0x3d00090000000030b0000ed00c000f0e00a0000010050000000000a00000b0105000f000000000800000e0d900d002ea05000000098e0900000a01d00000000002f042000500b2000000003e10d020000000000000000001000001a0000020000000910000090000003000e0200f000000000000100000000b00a90000000e30030102000a00100ae00c0004000002051800e0000001000000001e0410002100050000f000d02013010000009000400000100008000000000000000000000b3b0000e021009150c1000000b00e00000000000f000a000010500000b500e000000000803200a90005000330000500a83000a0a01900000090c00000a00bc01300010200000c00000000000cbc0a00000010909000000000e0040000100100b000000010a00b0000200b0000009d1202000000fb0404000000000000000d90d0b3090e012000000000000e000830000f00a00000000b00102000000010d001000000800c50000000100050000090d00000000c0002a008030a0000b011223000c0000000600020c0e00b0000000000001000090000cd00b10000500001100000000000000011300020000e80000090000000003000120800200100d000290008100000200f000000f0006001000000001000f02000000800000000000410000b0008000020d0bd00e0c00d000000000bb0000400900c800000000e05000a,
  0xe0e000000000000000000000040000000010058ae00000f10010000006000100000900000001000000000d00ec00000010000110000031030000050000000000000000000a90001a0fc005002000000000a00000f00b0000b040a0b0000000001c1000000e500000000b009020e0d0000080000000e05000f0000200000003a00000000320a010a000000c000000000002e0030f00b0000000041000000100d00000000d00000000100009000000004d00e0000000000003c10000000b060003000ab00010000000ea00000000d0b000ae0f01000000000f000000000a080000000000000e00100000e208030600303000a00e0000001000000f00e0000001000500002004000000900c100c300f01f00b000000bf0a00000000000001000b0c00090000a090000000ea000000d0005d1000000900100000a0000000f00b020000f00fd0c000000000200010000f0000100000100000200000090000200000000000b0a0d000000000000000d0000e000000000000080100002c0000f00000000000a003000b0d000060000020f000000000d00c0000000004000000000000a00063b00000001b000ed000000000f00d0000200300000000001000001a0d00000f800000b00200000800000000f000020000000000e0f0400000a000000000a000b000000080020000000010000308d600b000000000000c00a000010400000,
  0x3e30000002b0000008020004094300009000e0000000bff0e010df000000000000001000100000000000001a0ee0000ed0100a0000000080000010000f003080000000b1c00001f020000000000000090e0000900400000a000000000000080000000800010000000000020120000304000e00050000030000000001000902000000000000e0009001a00fe0b0000001003002e860000a10020001000094d505020010c00c00f0000000040000a00000000d00040000101000000009000000b00100000000d00000000000301020b2000008b00000c00b312000030000ca0001e0000002200f00f0000010100000000000c000a00000c0e01000000000480000000000000000010000c0f0000000b010000040008092000000000f0000030000000000000d0f0e000000050002000000d00000000000000000000c000000000d0003f000940000c1800000000e09080000000200000000000010000000d20002eb000004000000000e000a0000020d900c20005000050000d0030000a004000000308f006099d000000131001190000000000200090f010000000040001000000000000f108d060200000000000000009a00040001000fa0000100000000000d000c00f010002bf490300000000000000000000000021000000000000d0001300000e000f00000000d0000c10000009000000d00041000080000000800053c60,
  0x1000030000a100b0000050509100000000000e00a00f00001010400000c00d00000000400000da0000d0e100d001000000020000000501009001000000900900000d0e00200000400000000c20ec000a00039000b00000000000000000d2000500200000202aee000000000000000000a000b0b0000000001130f0d0000a000b00c001000000200010890e0a09d06000000800400100b0000000100002b000000009000000001c0c000000000b000d00001c00000880100021800000010d300010010000000e0000a01000000b0000030100200c00000000d0000090000008d0b0000000e00a000d010000000000001a00a00100a0f00000b0c00e04b00004060000b14b91000a00006e00000400000f0000d002800e1e00b1000f02000b01000000000b0000060000cf020000900c000a4000f9000000000000001500000000001000000000000000000cb0000eb0cf000000200000102090001000e1f11094000000010c000910e08e090000010000a0000008d000000000080090000005808a000090000000e000000000b000200000d000cd000900c00000080001f0000ad000908000000800000a4001b00001000001000a00c000011080000000000008d0001001004000001000001c00000000010f0000e00000000800002000040203b0009000000a0010edc000000000001000100000009c0b80020000400000,
  0xe009000d0100000080000b0004e0b0c02000003002900000000ef100000110000000100000f10200000010000e0100900010e00000000a08e00005000100000b2e0a000000000000500d8040000000003000b00000300000ac000000040a000001000000000001000000d0000010300b000000504b0200000300af000000030c0109000600100d008000009fc400000000000000000000000f0000f0000000000006300000002e6000002000c000f00900000bc00d00060000009020000f009000080000100000600010000000000002010000000000b00d00b000000100000030008000000000000000092303000000000000000000900000000000e0000000c5020050000400010000a00c000b0002a0f0000000100d0e0b800002fa020000000000000000000000d0300000e009000000400100b00000002000000d000000000b00000d03003003c00ba00000000000f0c00000010000000008300d000000060020000000000000001de000000000b90ab0e000090000000803000b400000010ccbe0d000000000100000001000b000f000d000002000000f10001c0000060e000000201e000000000150000000e90009000020f00000000000000000000000802b000000f0090000000000009e00000004002000000b0000900000d0400600b0b00005000d00050e00000000000600000000000000c000b0000d0c5000a,
  0xe000030001000060c03004000000d000b06a5000200000000000500000100300e000000000010a0050080e0003000000020a05000000000300010601000000000f0010b0a91100000000000000b00000d000009000b0000b0000ab0040d0000000090c0000000000000a000000000008d00000000e000000000a000000c0000003008001000f00000d0a03004000006000020000000d00000000000b0000000080000000d0c0002000000000000f000000e00813600100000100000000102b0000a0f000000e000000009000ad000400000000b02000000d0090000000062000c000fa0da000000900090000000001000a300200010020000e000e0000010000000b000040e100d00000000009000000bf00010000a0000e0005101000020000000b000009000a0000004040001000000dfe000010c00e0a000030002000110200b00d0000000000000d8000bf0010000000501000a00000a10000004000000000006000100005000300001d0200000f0000d00304820000000000009010020080002000d0b00000000000a000000000100d081f00a6003d00000009000000e000002000c200000000848006d01fa0000000e0010d000b0000000300a00002c2000200100010020000000000c00a25000000000000000003000030002af0201000000a9a00000a2000000c00003000002b000b0800d000000080030b100000
]
def c20_b18 : Nat := packTree 5 4096 [
  0x1919191a140f051919171809030d02010c1216161a170b00160a13151615181604190f111700160b09171a1a1a120d0716120611170802051815151918080a1309151a120d011617170b170a0f171611160416060f1718170119181406170e06161a080d181a1817080a16090713090914110b1508141105171603160c110a00170818131504160c0a11090c0e08050a040f0b05020a04190b06151a0d050c0b170a090818140e0e16120516020c030d070e0909061a1517151417170f071605050d171908190d0c0a19141a080216161a0c061917160e171617051704191715070a0b051916010d0b041107171a0f0b0f0619111706061a1503021100050706191a140e060405171719151812040e0a051a190400030d1a1703070415111704181319071804011417170d05170702041509060907140813121a0516150d001a020d1714161708160c1a1600001a07120d171615131a0605011a03120c0912171713060f190a19150a00151a1619170b161a17110c06061a191a04141807151a07121108170d09111714150e17161616160e1917180a0a0b0d0c150a161a130f170c171a171905130d111401071208121717171a060a14161904170604041600061616000c0c190f1a17180d07040a161a15050c0b170e1a0719130e15110f16041a0e0d050e161704161a041919080e19151a180a160617070f0d0b1719110f,
  0x161a171703160516171517161a1404181616160f0b1517071804171901170b0d0316181506160e0115121a0c1617030d11141a0f1615151514190805040d191a1517130619191117161906161404020b0f1a11191a19191612080819071a0d08180216190a0b1807140e0e0f17191918080c090a1a170b1a0f1206170a0616110c0d1812141902050200151a1a15171514170816120f091906190b170a0a0f1913141a13070d1817161a040b181a01081516171a1705191a1306181a140a171616191812041a19121a1912180a1619010b0e150f05160817170b160e1816180c06120b1303051908141a161a0905131313041606160315140c1611191a1617040e161a18050106170103081812160e0a17160b0d181a0b190c07030f19040b1a05150e1a1716000401170b0d160d15121703160c131917120717151516110d151619021919191608171a0c160d1718090f15181703170d0d0f0516160c17151a0c03160600170e17070012171a1719181715171907151819080c1819180a170906020213160f07051916150713010e0f07160b161705190b1800160908111906130412110d19051a15070208181918081715171815160f16131715151619160a0f051a180d1402110a0e021817010e1817150c1903150501141a161702050e19161a181a13050c0104071a0d16120f08150419120e01121a000a181519170f0c,
  0x1a110b16191702171a0b02171815150c0e120d1417131104160104191617191718150c15180d0617181a1408050e18070a000919041a1212161607180b150609180717170a17130b0b0c0c0d0501141a0d171809050d191a17051104140b160917170b1611081604180015011601181818130a190f19171614040b1809030316040e170d0c11181416110e191905170a07000a161715130d170d171a160f080801170b191816061612061a1a150f0b1a0f170b150a0d191a0c0f1716080d041705080d17061115171516151a091905060c1106050b0d010c11151a07070a130c1715141a180b0408171408131116180a190705141509070a190f0a1a1512180c0809090b150819111316031a1a000c17150718180c15191913170a0914060b1413191a080f140f1715191a150f1618150c1517181117181719010d0b0317181318130619121106110c15090d021a0f04020913080911180104090a05040b19171105170b0f0e031217120c16090b15080e091916180a1516130c1716181a1807050b05180c140117191511000608011a0c020d13161617191619120d0a05080a131605111109181217160c1a19120919161418171a161717191a110402171914110b1a08060f170d1700061902080607190f091916190b1715151a161119180f19160a14070e150704171509170417161515170c151a15041319161805131617,
  0x1a061901150f031411190d00171a150e1402190e0b1207061614040c1313181617191611151117000608091a1804070f0d09181904040d121704170c0a15000c17141919191618180a171a140c06080c0a160c141a160f0a16171613171618160b1609131416070d0917050419141517140f1918110e171718060c11061a1706190b121604150416011617141709090e03010c09170c17141a190a1a1a0b170f1a0d170d04160a1a0a1a0617190f16170709150a15170f051a0413151a06160406070811080e110c0f170b180f0a141a190f0d09030d0d140a03090f161a0d1801171a161305180a18000e16181a16161a16070e051a141a01130e0f180411150a070a11080d1518161116170c170a151514071a170c110b17080b18181a12160e15081119151714191517160d0118120e03170d1314040c161a040a16140c1a19190f17170d0417131a0d0718130f1a150a111a071a191a181605110c15171817061607141608000d160f00041a071816010d181a150d0a0a1a0e13110816151612140b05161708061711061a1518111117130d13090d17040f1604141107050808190a1717170a191718180d17050c0503140b1a0d0a1618160a171a13140e151a051616191116130d06170719190809060d17160e0e1a121a171517130f161a06161704000516180514181514090e161a150f0c130a0b091717150903140d,
  0xa06061a150f09171708171a17170f19110a191908171117190f16171a16141616160c08160615181619081a131a030a190f171a0417051611161816140917131912081917170b181a0e130816150318190f120e171113080f19170804080606030c1a131916091a171513180e080813180a06151a0c0914130c161507150816010b08130b1a0c0e161517161a090c0b020b151916150c0b0d0f0a1a0f1714150c171416151518170c1315130c16141608150c07180b15161a16060f150a0b16090e0d1a190e09121309170e0e010318150f15010a17120f190c1204131a0c1719070c0b161118140b0316160716170f06030c16180819130c13151517041616091614180b0707181811040f0d160b1417160a0618090f1516131616021616151a171500021419180e160e120c060f17190f1719140f1605140d1a180b16181a13131106160a070f11171717190c0d160e171615050b05060a0c0a0c1116180f060c121615021301061a160e0908161a1317170e1115151a06171809161a1617071617141915000f081a1a16040d0919110516171719160f0d0c151908171509020c0e191413191a0d1105140809041915151509060b131919110e1915040b0416061817151718070807170b11190d17160716150317070517071316161618190907141602191616190b1a04061a150a191716150c0d080e120d061a07161614,
  0x1a1911140b19160a1314040f16121818150906161705130c130f04161a07180a1617161a0605080f160615141517170b170f18040f151815190118080216190b04170c1a1719181817071a1a1819181609060e190711180c110d1a140d1a160b1216181703120e161311171718171411091619171208161302050b1a07161807171602150c1a131616160b1616121618171a0911171517131619091209060e130c1a081a160d150b0e160d0d1a1611160e07050e16170b16181a150c16170d141a090c08161a1715151617180f161701040f0a1703150f151416041a181a171417061905160b180a0c111618191a0d0a0e0f1909170e080803170416180c0f0f17170f0816110616160f021908151719050a19160815180b1a1309121504060c12081a1a18040b18150d0c0c120c01180d0a1916031a16170a19060516170b180f14031a110c1218191a171706010f0e16051619080d19170f1717040819180d17071817151515170a061715180609051609150c0a0a15160a0d181a1716130b051a061a0d16070e171913081913161a0906061609021407110f160501151717160c161903190c0c17141318181617180c0816131408121719150e18130b1915110711160c1615190a1102181814030b090c081400021916161917041314170c19111807010d0b13061702110a150d161313160a110d19190e16121819150f1a,
  0x161a0b11161914131a15090808040c1719050e141a02190819191515191a08160403180e161501160f1a040808060c08130a0b13010d161716040d0e050b060f15151408190d060817061804161a121a16040d170b1716090f00070516110e1a191a1a11190b0709160207041719161a151317191703110c0e03141a171a1717180d18130f1a060d0917150b1715171a150f0a150f161516171705180e0f19161513191115060c18051207130d010f17080c16160f161401110b15160715170c07121913020c1808140d171505130715161a0e160f16130d1115091a0704191704051509190b0e15160609161814041a16161a171a010f1416191505170f151a0d09161416041512140f081704090316020116181619161a1916170e15171715061515120517150a1508060513170f11161502130417180e171a170b17120a16190d0e0a08091817031518160419171a0409031a15150a0e110e141a15151916080519160a1a0f0a17111a15091605051617110e1819160806190f0902170112061706081715170f190b050406161318110719051717190705171615190b0f1111171906130c050d0208171a1a1906191a131616080514081a04151617070a0f1a150a1315080d0c160b161307150813190c14161617130b0e17161912171716060c1705081a0517150f030517010f1a1907081618190f161a14181a13190709,
  0x121916141617150e0117180c1a040b1a08161316160a1616150517160b09170517151706020505050d171a1a1716060719160a190f1a1507190618051a1305141817161708161819171512170d1a141616031819051a0c150c111a15161a18170f150a0f181416161a04170c0f01180a0912161a150e161918081507170400171a0e0f1705191716161905081609071617161215090e1617171a171a0d021417060b0b19090d161a150a1713171906051a07080e1a0f14081a111814130c190e161914140f171719170d0b170817190e1a0f131608150d1215051419120a131107150e0e0b1a17130c16171103160c190b1a141a1616151a1617040e00151709171617010e0d0b17010f0319161916170e1411170b05151717191205080b170717191119180519060a0b161718170d05160f0504050b131a150f160f1805110c141a09171119080b0a140f17160c1216170d05130f170c17150a181917130819191a19071919150419161113151a0a1112160e170504151719061615171a0d15091609181719190916050d171a0f08170d0f05141a0a160f1602161a0f150d17130c1a06170f1914080e0f1911110d17041619110616170b1417111916190a090513051a150d18190e1a160a1914061616170d051117180f090f1516070619080e1a0c0801190517061a17141904151913140c0c150206191717161211171718,
  0x14170d1a1516170d071a1a151312130e13170e191819140111191117140a0b14011618060f0a190c12190e171a0e14060a0813180613140811170b19190a0d05160c0717171117080e040f0616120918160b15171a170e1a11071717160c17140e15160d180d18080a141712190c151607071a141a19191712151217051517161614190416190908170c05141a150619041a13130905161218171a180d1a0f1905050a16030e051a021602181a14170a1909170a041a1208111608181507130b1a0d1611110d19110c0914160c1517190417151a1a0b1319070e1a151a050f111a191a160b0c181209070d1709110a0b170c030a14190b190f05081316130c150912151805120716150e150818110f1119170d17121a08121a0d0604160c0b0e1a0411191416051701091415051a171719031719081604070a1617160f0a1905180e0f14170116080f040e0b180a19131a1a0d1807121905141915040a130b181105140815161712171a1a16090e061a18170c191404190c031a16081a08020a010316070e08060817070f161a0c0c19170b15061705150016041715080f0a0d19190a060c1516180c021416160e1613151517060416161a190c1a16190a190b0617140917140d0c0c161217191618161103090a031a190b170c0c0f1213161211071a1a1108171615171614170918080515141a1a12190b1615181617040a18,
  0x18191617161419161817051a17190b190b0f19191a15070f1619161618171917061a17190c1919181605151805071816150317151a0d040f0a1a1a0b180617110e040d17191708160d190b0d1904070c161a071a0d150f1a0d0611191716191317171516080f0e1707151a0c0e160d06170816191617151a0a0c060b1a0b170c090f0f150b0f1900140b021a1a0b171617120c18071717090a11141a0e1a0c09060b13171717160d0d191a17190714120712071a1608160c11001818180607170b190a140219151619000f180e0f17081617170406160a1514191711120d141915150f0b1714150c0c071a09170716170a1715180815170e071a07140d151718181a16171316151713140c191a190917191519160b130d171a16131609170c161a1917170c16170a18160b1317190e1a19150a060e1711140a0c0c060306181a080f1616041417081703140d0e190f1a1917131a031116170817110b1a1a17180219181a191311161613171a1a0417151a150e011613161a1819171812170c1403161712170f16170d1417041714170f150a16110f1511140d081a1219171519141916061915130d19190a08081701080e05061709160d0513071a0f0d0517180217191514150b000c160a0c190c171a160416190c17161414190a1714170c171707150e1105130a14160c1417011612161a171a0e19141a0708171513111215,
  0xe070618170d0f120c1908180c121815081a170e18190e1a1a131408190e19141219170d0f04181716191a1814160c141716191705170216110e15161604150b0f0e1519090f08160702131a1919061a1712050b0f190a1a08190919161719090f190619040a0e0b1a16091518170b1816150d161a13130f18170c11150a1801190e1416161a191209151a1701040e06140e05191415090b0c160614151717180519091a16160b041716041719190f1208150b171a171616130815170b150d121917171a11190316081a07140e15140b1605160e170d0f19120511081814190c1a19190d1517190d041902130817160e060805191408161a19190b0a17050f0d19020513161916190419081917090f161a160d160f0d160b0f160a06090317141a17181a0e17141a16140d1407190f0b1a0e1a0b1816120a0a19171917060d17091718150419140c170b17190e0a1815191716161313180f171a1406171619150f151a0b0f16051606081a0c031a07170e0f04141a160b16061717080e160a0e0606131a17161918191a0a1a0d09041114140c1a0a1619120419060a191a161a14160f170b1518180a1a18141706071215040d151a01141a1a06160b08160e0c160e16191904190c15171818140b0e1716060b1a1a0b171a0b16110f1a0e17110e14140a03191717191917130b05190c1a0a0b040d16180c190d18161519110c,
  0xa190a170c15150e15161a0d170518180f0e09171709120612051a0d190d1516111a17121617120e13191a18171917181a09081a0319170c17151114080f0a1619171516160d19170717080417051612150b1116131516070908061717161705161a171607141709160e0e150506141a191415181a1a14171917171408170c1a1a04141a0b00170f09190715191616141205131913170f070515081a161507171a160f08181609060402051416060a0c0d0e190f161619190a06130c171519180b170514121a1817151a161507160e07021518150d16130a1201170f120f160c0d16180b1709171519110c0f1916180a1a1a0d0e090c160b0c1704120e16071316150d18160d0515180915161a1512180e041918170c01190716090a0b1a1714180d17140104161619160c0e150b16141a0f0b1903160f1a0e04080a0916181a061a1416031216170604051a02170c1a131a130d031a06141617161716060b0d1417171a18150f041616160c0f171616151a18181a19190c1a19171a171914150f17161a0e15041618151a1719141819050f091415150d0b16170416131a091611161a16160f16140619050a1a0e0c1a141719170216050f150a16140e0f1716150f0b1717171619141a0618161316070b1516171a1a1307161a1a0c071713180f170b17191909041a14031705010e190d13181709040614171a160a1707170a,
  0x80513160d090818190e1a19051616170d0b18190c160717090414151a17160f0417111a03160e18150d170503170d17151215070f17160717050919070918120615041915130a170e0f0912150b07130a070d140b0c06161909060d14040609061a160616190d151805061219160313191609161603131617060b19070817060a15160e07191514150818191815041a1717040b040c18191819061a17170f1719070e19151614180c1209161a19170f170e070a171419190c1a1118160f11111715180c051906170d06181611161619061a131a150714171716140f0c120e1a0711151a031a190d0e17171219150c0d1617051a0f1919090716121a0c071418191a171107160916020d16181809171906140e16081a061a01161316190e0e181614160d1117150b1719131403190d1a1a01130d0f1a050b121a0c0c1715190a1a19171a1612190e13091a1703191511170b1516090918171403070c0c090e1a1704111119060e121317091619171909141419170217161a170f0e0d1a1a011a16160c180e0a1717191a0f190606190804171416051717111916090a0a170f1a17020917191318001916140a0e06161213141518060916091a160f0714130c0d02191a1a190718051a0b170a131918171515140d0c16180906191611061717170604170d110518170917181a0c171605190b0a160e1918171919071616081117,
  0x1719161a190a180619161a080d1a1816160d170813050917181916091709011a170a161a00170b16150e1a071a020a0f1211160e1719181618040a0f0707170e1316171716190c151415050816190e0d0f160c071a1a131a13160b091a191105181914190a0608120704160e1a130f18051a06181a0a11190e1517160608151218061a1214081308131613141a13171a150b09090b0807171a171516130c160a04170f191914180c161a03190e190a19160b0a091514150c1600111819061616050a151712161819171a16180517171a0c0b0a0c130b130e040a171a08141518050d0e1116131117001a09171916150a080f041915170f0617120c1618171816141a0e120a1a160a1a1515160817030c15051816140b1508081611091602171a140d18041108191a1817150d1217180b0c14151609190107130c110a17160a0f19191715171a170817071618080e161a0617131906190f170f190f1a151a191a1706120e1808170e14060b15061414161a170817161705161905161a120a0c1803141a12110c18160e080d1618051612031a0d0e090a1715111a1719190618190f07141716041717040b15161619140d18131718160b150f11081618180709161a1a15081508080c0b0b1313141315161611161a0f0e090c010c1a0f170e19151a071806190a160c180a151a0b1517161a0b18181819170a1a0b081719191615,
  0x17191a18170a1906181608161a17090c171707150e1618170d14041914040f0e161316061714120b0f1a0d1a1606180a1a0d18130f170c17181705171502060d160d1a16131417141516091a1509161404020d1513140f0e0c15170717171718181a130a191718070a140b0817171912191716170f19120b180618150f15090406161517061a080b19150617130b14171515151a180c07151715091701121613161a17060b0f060c0a111a1a0a1a180c19071a150a160c19110e0a18080f0e0c19190207161a170b161a0f15170919090c04080b160b091a1619180608020a1a0116120b0414190a16171716160e0f1617170b1a06090f1414000f11180211140919050e170d1615191913161a160f15161a0805160d17080c0c1705081616151a14191a15071907120c140a1817181718160c01041716060c171a170509170c191515170d0d19180a0d1a160a19140a1314161117170a0816190a14171617160e0f0d151606110a171a1804030b1617161313181617111913121611160618081314170c16171714170e0516150a1114171413141507160b160c161a0d151716171a0c0a130f121216161316190e0c1a0e060e131a161213190c1416170819181a07191a161916091617160a1919060b0f140a150f0719121604080f170c0a19161a150807140b19150615140a190911171a17191a04070b1217131a07161817,
  0x14171914130918181806121a19160b160e1111190e1a1909131613050f161819151a18161505170908191517051a080d1a1717091a191116140204180d190716180416141719170d0c16161616190d0c151314170f09090116171716140b170b111417090f0a16130816160f1909150616170b0a17041619161907190c1409071a13160f0b0f1708150c1709190a1712111419141a17110d05150e081a0a150a13170c0f09140e1617191809190a04191908050702090f110c010a0c11190f160d151619170e0e070e0716161619150e1a0f16160519150a160b160f160a190c17161a0a0c160919181a0c0411121316090d1319041414061913170d090d0c0b091a1a1709161814191a0c1a1619070c14081816160c16111619090c16150e17110917171917051817151709181a0f0a1716051613060d131519170b161219150714051615061711081615160e0c0f161716090e17140b16170311131a130f0f05051508171616160d140709190708191a0d06161a16111a17190c191519080013160912091417071816170d171606130e150d0f1a17191613151514160c150c0f0b0b1a16060f1a190e081a0717030c170a0e06151716081a170c16161716090d161a161514160811110715171618000d1714160f16191614191a131a19150e190e0a14191909171817161a1715181a1a0f050b1415170e090b15170912051a,
  0x16051700170608170b1913050516010d051415141513171a12191513020e14001413160b1902050e141a03150d0f14120a151801160b0713151703130b1515181a17171503170f121615120915190f040d14140800160e1a1a03170e1811141a0f1504110704160e03020f17170c190b161213180e1a0c0d06050d170d1518121a161109161703010116150b160c1817071606151815150e08000415170d01161903131105041807111a160e170f0f0c0a0d03170d15090c0f171814080813170f0f1416111400121a110a01191500190407090d0c0b0d1a060616040a090c161712130b0f08080a0205081a050a031617140b1a180e130a0c190609031a0f1717190d160a130a081613111601170f1817120d07130819150719161419170a0c07170e1917121116191a150c0f15160e09050a1814190d16071412070512151818161a0b171919180e160f170b1617181a040f190b170314111517151a16141414051317171216010605061819050f1117170a1a081619150a151808041a0d14011612050114170101120e061a0918150207170014140e0403041606021602171604130e0306160d0c19050e1608181a180f0817161606001414131a14081318171908140f1301120e1a111a1617161816050d11090a180b0b171719161912090704171417060b07180616080201060d0f140816091a0a120c16171514140e12,
  0x1403060b190b190f03191218170517140a0e19151616080f17171a16150816170a031a161705021219170916180d00180f04171a0809160c1617070e161916161703031a161716180e031217160713150817181502091604040f1a1603161119191919171717050d1316080d03160f00091a19150c1a17171906171914170f090914190616160c151917161718171601090c12190b0c15170f1716090c160d050217171a1914160f080f0e051a0f081a140f060f0319131711001a170b19080102130f15061708130f07031419171417170d111704170219150a0a121a17110b0c1a16111817170f0b03180615131516140809170d0f1415031a051717140c0f0d13060c190f1719191402011703041a120919071519151a011617160d17071712170a0504141712181615001804090f1516180506061619191a071709040b160814180e15171818190d0508090c071702120b0e071a0e1713070b190f020e170511140e140a0c0a1a19070e130e150b0701150603161717010515180415161803121305190a0c121a14140f0714051a0a1a0813160a17191316171a0d0e07090d05160601151911171a0a17190506191a17160d170b120e0c050e0c181113001a160817060d110503130a1a161319190906181816080619110d170a1a0e09180207110e05010f0d0216040f0a17050718171817070e17160f1617190b161605,
  0x16191a0a0d0408191a170c190f0617060f0918181619140916060612160e1a0316180e1707011a0a191601181217081716160f08011619110a1505030618150d1a0d19171607071a0e15171616040e1711171a170e03071214151a1515151719070a19141917141315070b1a170c0f141216110c0a05140f0917120d13171217051813051305151a0e0f0f1103140d190f13190d08190115171a181507040913030d1717080e1215170e1319160318161216110b071609190c0f141417111608140b0119040a06080b0b0d06090300021717090d0a171919011616171308160a12190e170e121714081705190d070405150f1805080e1608130c11070614161217150017170d09170e160402061118091a0f1a040f0f0a1214090c17131308140f0e17061911090d170d170c17060c14121a19010e160718091211191314180d160d17080d1614050c15090c1615010e0a1716160b0b05120707081a0714161614041516191404070518180719051a1a1707150205180a18161608131906161714120719190c16150917190407061911161515090e0a1608080705170e01160608150a010616160a170d130f1617151a160818071a0c0912171618140d110106110c130c0016121a110e000f19071614070815060e171511090a0916120c1206081616081a0b14161a0a1819020c111605140806150f16160a0d1515040c15,
  0x617181a03140708130b1819011302171a15061a161715171a0902171a1213080f0b171708190f0b13151515070f0c0d1a00171707190e13191a0b181605051419070b141507190d17161219050113120d051617050a1913090d0614140b110b061a1906060c0801110311151a1917180c12091518190c1504121506160311040a170f0d170d190e111916171917180a051a1900031205110803080b160416191319151419170c0e17140805161a0d14170f0a07180b070b0802160617070f0102051117150a190d0e0703170e14180b0b17130e17190917150b06091516081a18140b1a191a14040c1a170d0712130e0e0b170404160f06161a0c0b1a1913140f1703160d0f180411160b190708150b1703180d15151312070f160f19131711091a14191314161a081a0213181503181a17180a071218040e1717110e04190e1a1709140a12191208030c0e0a17170b1a1a140e1819180c02010f0f080d120615081a171819190819041a1517141504090d181307051917190d0d1a0316081613040a170f1501170815181a16081904050308090a160b191817040f0b0c00181a0c0b0914190c130d141708051903190b0c0909051a1500111a15130c161918080e151a040d1704160f15180f081619130b18080416181219161619081716130f05181a05160c1304160a0705080b171715121615070e1a1a1a021707170e17,
  0x191a020e0f1a1713080e131919030517151612110b0b160d05170618160f151904070f1a0b0406170f1316081502010f1a0e19051a0614130715031415131615180809051608170d131916130f06120907070a1611171609171a1504021419191a0f17150f1a160d181718160817051716141516170916161816051311080c18040f15161619170f0b0f0e0811041914190c130915161216081707040d160a0d07120a1a031717140e080618170c11040e030a1605150c00170e0817081307170c15051316080b160f171a090c0a16150608131817130f1a0f110b140c1617131a150d041704160f181a170c1903071219050f0a1a1a140a0e030c1a001a0f09191317171916160919161705180f1716161a181a0e15170c1914071917141717151517150e19160f1508090c16140b0a1a071a060a0c130a04170d14190217151a1616091508120b19160f0e0b02001a1a1a0f111a1a0317170e140a1a0e16191712110b0b1719170a151a1a071905191a0d18170a1a0a150a120c040e130e0e06170617010c03160e140e0e150e001316030a09021a15001a0a091a0f1616161816091a16060b06110e170b190208080f161a0b04151809120916060915141206190c09170d1713171a0515191511160a140604170f130f1a19170f11131616170513141708140e051917171516140f0d130d191419091613160a081a0c1817,
  0x121706090a1700160a0b080e140c151616170d19090b08161214131413131619071a0f090e110309080f14180d160919050c17160a050116151604140f040e180616161712160d081304070814160e040a05170f15190e141814060c150f13141a0d0e08070417050b02161416190c070d1511160207150c17161412151a0d15191a150f190818080d0c1a0a170914110f1116091a160e1511091a051916140a08160b0c000611171905160b1714180c180f17130b0f170413131613180a150c0d0f181615060a0c110b090e05140d1a1505160c1a0e090e111708180b0309051a0f161605171604040d1a0f1507160609171411141a141a1a0d060e1a1117041a1a180404160c190219160f07191117110916111519160e171512180312080e1a1915011617060017161616051617080517131407150d08110a0f0b07090a1a191a1a080713160a11141218171616180216151600040d0e170b0f190d0917160d191905180805130c1103121717161918151813070b17171717170402171514061619181205130502170b0f051415170c1508131515120618190612160a13061a1a1a06190617090419031a15061119171613181a16141a171116151517111616140e0a040c061615160d1916160f0f0f0b161817140f11070d141a09170f1801040716190517110a140901060e1514150a06190817170f1506041215071513,
  0x191302161916070b140d1619060f0f00171a1606090c11191a0104161717180e111908150d16140d1817161817020117080f161106111312140d0415180603040a0c161a170c151416080914141906120d1a121a03030b111a08151503030b140019130f15140a160804180a110219090516181516170f0b151706170e03161617150917171708040d090f191514081206120517140e17090e0908170d04041519150d06190e1616060f0214171911181807181a0e130c161708160a0807091717151a190a1a051915061a0b141a160b17020517171507081a070b1416090d0b191419051708050d19080805170a16121a17141504090e171408121a16161616120f15080a0d0d180b130e1a0817050f0809121917131916150e1a0d13110e0e1a130e15181304050a160217151a160e0e11181500190916190c0d0f180417050b1a0d040e19160c00000f190016191111051815061906140b191a17070e1217190f1305191416141a1a12170a04151819030a19160c1415170405111a120915180d0509061702111a1616160205181a0a0b0615161a1617190c1518081517170f16051a191615150519070d150c0a1716031815111a130d130c1a1519151504111a191a061414160b11171a170b090b0b0316190807070f0b1a0404010a18151404161a190817161a1908140e15000d171a0b180a040b0c1619160d01040a11,
  0xd1a0f0b0715180b11161a1a1919131417150d17141a0d0d140a1605031519130d1a13121413161a180c1606160316181809151804161117011a1704070703150b020f0a191a14170e19161915160117190d0513170c170018170b1a060d080c1a1a0d060b160d1a180503001612151a17011717160319050e0b0e190f160c0a19131a16141702061116160717191613060a0e181a0f1819180b14050c130b150e050e150d15110d19170417161a0d16160c19180611161717160c130e1517011912191917150d1414151a0b191616151915090717010319120d181803131218040a150713191611150d081615010d0b0517091115150f091a1615191a1a160f06171611081519081a1108170b1603080f17191118190f141a081a121414111415131609190e0e1a0d1a1a19080e060f080b1717011517091317111506130a1703140a181604070a03150e1a120b151803170d190d19160d181616161a16181517130b0f0a000b13181316161a060b12060a0607160a0d0a1a07071612080a161a1a131608051514180c170a17161619160c081816070c1715150d0c03171812181919131917050e0d1616110513031a14140e0f0c1a06161515170c171701171907150b020417081614131805191106060a1719091a0d0a01191717150a15151512150416060c120a0011111116070b06150307160b141a071a18110515070c,
  0xd08111319110018190c160d05130915081617130c0f0c170e0d1405190213150c1516050904051516170411020f0e0b08141913170d1604070d0509170f181117131816151711160a16160d0b19061604070a0005190f040f16160c09140a04181717111406121706190e080f1619110a15060a160a111a161616190c0c000b03160f0e19161815180b170d1909000705170d170a0c14080d1a13091a1614160c150e0813041808151a1a16191713081717040d170d171a0811061114190d18191908081413030d171615110713161802070d190917060a1705130c0e0e151a0e16111505160d14180a06091905171107150c050715150e1617040b181a18120e16080c0917060d0a16051619150c180e0618081808160d140813050d110f040e170816130c04181914130e0f161116161315050204150c1514180f18150e1713141601141717170403160a1615120a0c05120f0915180e1316161a171719110e06170e0d19060707130c091a121917131416181a1a0d121704030d080414071816170a0c160711180f180e1416171a051411120b1717170d030a0917041716150717080b1913170517160c1517061a0a0f1315171a0b19120b140f160917161a191a1a041a1811081a161607191719061617150619161301071a17181a0e11180a12170f0a1417080a1a010a1a0e161a0605170f0415190a11170e19160c17,
  0x150f191117170c1701141814111513170a050d111316160c180e1a19171a0c1504191811190d151303130d0715190615130f0b1a05121513170217160819160f04031716151615190f081a1a0e160c0f0e06060a070e0a0f1707181607190d0c160d0419161614150608161615011111140f0d0a04031600190316170d060a1201050805161917120f0813081416160607151208160a09191703161908020f0f0f05191a16131713190d18051116170f0b151a091519151a0f07130c0f190e12050d161912160f170f170c15191a06161a0e05151a150216130413161716160f180e140c16080e13170d130509040c0c0609190f181916171a0011170a1606140715040f0f0f130f040d0616070d191a16161817150d0816030e0a17181a0e1417060b081417090e0b17181a1a02050f140b0805181a161513141a0b16090d140f1a1a1719190012151a161a040118080f0b18011a050f16110b16150519120b011717071308190409041a1416160c0a0606171a0a1618170a0d1815180c0a1a1717191416160d0c02191317070809190d0f0417181615061816041a08161716170f17091719110713021717150e141817160c160508010f1714151a171719160f0f1611150c09160d0b0e1213160a181116120c06080f0a111604090211150c15170b090307061302170f0e09161715171519141a16151916190d1719050616,
  0x160f1409190c0d150414171a15131517150f0e160f0c010c17171a191a0a1217170b181a1606121a0c140911161518161a171713010e110b0c0c17141a190e040d1a181a141a120b140c060d170f0d151605140f180e031704030a151516141513051a170b0400070b190c0703051309190b0a131719190b1402180e050715171a08080d04070a0f120412190715090e0f111314171416141913160b0a160d160a090b0518021615081105160716031715140d160f1217171a171a1a180e110d1a151619040f18090d190c181919170f1a1607151606131a1716150a1a050e1911120a161707161609161a0d0b0d150b17091a11040a120f090c080f180d15071617120b1913191319090916161916150d08061a0516180a160c0919120615150f151a19161917130e0b041a1815001a0503061904191512120018180d09180e16130e0f1916181513140f1517161508140d05110b1216081311160e0808121a171a0719180916170705150f051909051a081a19160f0813170c08171809181718070d0d191917140e0d1618151319170c160514020e01011a051a160d150411191919110c191709160e0316181717011a0a19130511161718121114171517170511180a00160809131a091a05151608170e07190e191307160208160c170c06111a0c1204090c0c0f0315181909080f150b1a1a0f04140f15140d1909171716,
  0x171a171a1416171716170d19131a1717191617190508030f1a1903190f1417190f130905170318110e0d0c0b161716190f1717160b121812180218180b06160a160b0419150a181415041a1914110f11191a150b091a1915160418141a0d0d0704190e150e01081a171716131719170f13160601130a171a011912171716001719170f0d04151517150c131611190817030b190f091a16110c191412150a190a060f190a15081714020408160919141815170216060b040a151a16150e080c111616160606150a1316190e0e1117181913061617150117191a0b161a1717141a1a0d0907131a150c06171817131a0a11140e081103141817171617161917170f19121616191a0c11190f17181613171609151808090d0f0e190b1516150f0f0e0215180415150b081817060c0d17151a1903060d01150d110f1a0e12021419181105071a0f19020c17070c12120c170815071719131116010a1609161a19171917041919190d0c0c0c191216090e110b1717161a0c0b160d0a170c0716090d0d12160a13161912171619181911130d06171416181a04190f191306051104150e0619191902160f1a0f0b160719111612150d1816040e0c190c080c0a06160d141a1a171a160c19160a1613170c07171704160d1604060a160b010d15171315141603041a160b14140f06071807160d0917161a0f1a19090619140809190c0e0f,
  0x1915060e19191714151a150e080e0c15030d19180b0508140b1405080b16170b171218160b1716120f19160914151508130a080f1213090a151a110e1619141119160c131314111609160b1a1819170416141517141616171a1902160414080f1a141a0c140919170016070a121316181514020d0c07190512170c16161a15181a140814151413181319060e1a191812020108060e11070a1a16170b080a18130717160d17050c0f16161618081a04140e15190914160a0517110f161a11160c09070d16061a190d0a0b161a160a1816160808161815061916191a1518090b16061918110b15160717051a0f161a04130e010619050c170a1917040f19160c0f130619071607041914171717001611170c071615161612041715070a0d051216150818160519160809080917150c170f18161605180817060b1705040d03150f15171a1408161716151a161207130c180305171a1719021417140c1a1a0615041816171914021911181a060d180a160c0e0c170d0c06060b1806171a020a0f070c171417110f0c0b080e0e1214160916060a16141715140f041a1716190e170a151516190b17121a0e06070b140e0f18091716171a16180d19150e160c0d0e1515170f0b061a160d17070a0118140a19170f170a1a0f151615090617081912150c03161205140c01160f150c160e071a1a161917140b091407040d171a0c1718,
  0x16131809020617090b0d14171a0c0d19131a160f0b0d071316011116081a1914160b1a16180b0818180f15061217150817151509160c041915161608180c0e1818071a150c0911160b1a04061516000c07050b16160f0a0d1117061518171919031117151712160106161515180d191a1215110b171a180c1908140b141a0f0f1702161a1612171119121618160a08170d05161a151703080f16041911170b051a041a0a1811131a0419091a181a1717180707111a16171a181606160b17171309150d15171708120f15141513190819170402150717071501041119150f0a15001415170c1a1919190f1815170d1604160705110d16160a191a1606030c0f0f090317140411091806161717160d11171107061816170d1717130e140f12141617091701180d0018150f1a150503151616011906050c111917160c051805191518161a0a19191912060e12160d19170c0f08071707170e16160a050f0d160d19070a13190f16160b0b1517121a190a0e0b1616071a08091716160e191816161a051a14171608170d1a190415121617010b1515070d161616010e070f160a0d151112191a1316161608080c080a15180b17151908050c1116190e0f161a08161808051716170f1615140d17081715141a0b0e140b161a061306130616130f09121517171a050517060f130f1813171805051608161a06150c170d1506170d0e18,
  0x1417111608170d19191a1701021902170c040e1a181a0308090f150a171a181a141506190b0c1616160e0919051a0c111817061a120d1612140611190b161315041707181909071816040c0e16070f1617121509070b0a140b1a1204161916191708171705190e130316140e1915151a0a080d0b0c0714091316021a050c121515141618090f050a16171709150c1918160f141909170a160e19130616160d17150f190e1809140d02120616041905180814191a1a0d180b1617111a161616160815150a0616130c080e0a16050214071717151a181603111507141a0d0a0817071918170b1a0b0f19031a0a190407191907170c151a0b17010718150b16051a1705191616191716111a0a0b170d190f0a17160f17141616031911191605171a13191616031917040e110a16071a0d0b090c1a0b0e1a020e1513140b16161418150d0d18161904150c1a0c190c0e091a080d0c151513160e121a1a1a04130a1817050e1a060a1907160717080909070c0a0f1716171a190b07170308111909160f071816151519081a0c0c0403130c180d17191109160d081a16061515020f0b161716170c170f17020e0d1a14070219141108160414111718150d1919151616031a11170614191209150e0d0b1714160416121a17190d06111a171a1613150f1a020d1717070f1316160e04190906171616160b17020e16060918111317040f,
  0x6091a1a16161607110b110d0c1917181709090b18060f1717170619130a1317040e16041807190b16160e1915050708061119180a0b1619011518051806140f0915171916130d050a1713130b150208160d0f090b170a0f13191519060f190c160d1611161203161a19151817140d17060107141502140f13170d1105160c1a15170e0d0a06091417120a1706020811161a080f151a0c080d0f161801130b090f060b1716150f1a0814150b1a0b0616171213110e1a190708170b18061613130b1919080819050a19131a010616190c071706171817130c17130715130c12181805190f0f0a16080c19110f0506171905081613180c0d161a03161617130d1616121405171a1916081516140a1a170b1906051a0f1a061a19161a05031a161606160a0413030b1a090e0b170c17150508140317180a1617010c161714050a04081a1614160c090711070d0717191817040f171713150a0d1105160414060c1608080c190c13110819190c161a0a17110a0e0a14060116080e170d1a1a161617071a170515171916171a0a1a160c1814190508160d1603140c19171a190e16120e141a17020f191707120d160f161817080b140f0515191a15091118170f19151a0f1519140a1716160d161203091106150e1505060f071506061415170f13180115171a160f14111715140d0f140a19161706081606120b1a170a1815171508
]
def c20_g18 : Nat := packTree 4 4096 [
  0x30430c0ed480000098200ed000400100020f0a000000fb000000df5a00000000a100000f600f00000000000600000000002000000000100000000d000f0100800000e00000000f800d02a000000100000e00000be00000000a10a0000000e012e00000000000000000b0020110400d00000e00000080000000302090050002b00000000500009f001200000000000000000082000f00300010f00090010e3005e0000050100301000a04010000ad0d0000200f08000108001910000000000010000080000f0000000e00e0000020000000000000900000001080d20201cab0c0000000000000e000f5000000003f000000000000000080000000000000080100000000000100000000c30100d00c3f0200004090010000004000e00000a000000300002180400ed02020050900000100d000000c0040000000000c001b02000010000080000000000000000000000000b0000b00d00900000000000bd0d1002000e00000000000050000ba012801009000000e000000100000001000a0000000000000011090d0000000000040000090000000009a00e000000000000009e00000fcaa0300c0000001bd00000000000ed0020005003060e0604000000000000000002000b0d01bf4d00100000080c000b090100b00000000d1100006003000300eb000000f000006000001000000e00300000021040000000a000c0e00003000,
  0xf000010c0000000005f00900210f090d0000000000000000030800b002d000300010000000a090800b100de0a0e000b0001000001000000310000009000030c020ad01000000010400000001000d00c000001006e00900a00000000d00000000001000000000000000000e000010da00000000005030000000000000a0000000060a1010a0d00100010000002090000e80e40000000800000c000f0000001100500000000000000000b000010206000000600000020000000000f00f030000b800800000009e0f008002000000000b1d0010002000000000d0c090000000fb00b00010000000d000000381002002e000400000000600000000110000000060a01000b0580000010000000a308000f000100000000000000002f000000001101000000000001000000a00000c0d80b004000f00000000000130000000200100000000000f0000dcc0010b040000100000b000050000100000000390001000400010a000000000000000000000020000000e0000a000000000000000000000080000300000a000000000300000f00000008b000020900c0010e00000100000000000a00000000f000000000000100900000f00300c00000000290120000000000010e0000000000cc803000000000000000f2000f00f00108130000010000000030e0000000000020010d0c0000000000a00a00d01c8c80a0000080004a,
  0xe0000030000002f0f0000a0000c1500000f0000b8014000000000002000f00a000a000000400000000000000400c010003901101000a0900200000030013050003b2060020e000d0c06000000000000000030006040000910b0000e4000000001040d0021000010d00020000f02000a00000400000000010000c040000c200c00b00000bd000060a000900000000000000000000000003006f0000010000000000004b0000a0f0000d0ce00000900d00b100d00000600000020000c0b000000a001000000000020000002000cb2040000010000090000b00010000000f000208f00000000000000002301000100000000003000b0d806000000e0000000000000410104c0000000101003103042a0030c0e0000000001003040f0d00100000140000b030000000a0000090000000000400100000000000000000d00000000a0000009d00000000250000000c00010400010000000803000083060000020000000000b00000a0000100000000010000a000004504e0000c0008005ca0dc0300000000000000d8000005403202db010000000f00000100f000400000020060e020000111000a01bd000000000c00000490d0005000b00e2000000200d0d1021c0b00000000000083b020008009000000b00000000000be0000000000f00060030b000010000e90500e0010025300000900200000000001bb000000000b00,
  0xea2100010000000200300e301800d019b0000003001800020000500000000001e1090010010004800000000003d00e0d000a0400f000000080003000c0e00f000f0012b0000004c309003110d0000d00000040001040000000000000000000a00801c0100309000008040050000000000000fc04b0030000009ab0840000e0141000010000906e000100c3100000f01000000000a20d002000000030900000000100000001c00a1000010c0000300000000000030000000901000100f0800b0a00f000e00c00030000009020a00b04000020000000000f0d0009100d00c000000000000040080da10009000058000000000001001000000000c000a12001c0c000200000000008000000000059000900009002000000000006004920000000e000000010002000e00203404000200000000000d000c0008010d0000000d041000b000008d01910000b0d8a6100000a000000000000000e00ae0b0000020d100000000000f00005b00302000900000100500000200400008a0100003000100000b080000001000000a0a0000a1041dc00c0090080000600300001001010100f00000001000200800000830000000b0d00090000a000080001000080000001000100e010000003000000130009cb0000010000000010000000ca0000005a1000000f0000902000000008e10001200dcb0010000b0000d000000e00020b000000,
  0x630c0a0100f0000000000450490f010030000000f0000eb0e0000000000010000103060000000020000c000000180af1d0000105000400f0c0ed40000000c000050000800000d5e0000ec00000000000031390000100000000a090000000010000000400000010ac100600001000009000ff000000102d01b00a900000001000ae020100000008000a000c0c020b02008f0280020010000000010000000000002c00d0100000000e0000410c0000d00000000b20b000800800f08000109100041010310fb010b0c0e00b00000004000040000000000b000001050000000010010000000c000090402001000001f30110000000030080a020100000004800000600021000000000ee000000000c00000200000000090000000000000f000000c00190100000a000d00e03000011e09a0060000000f0000e0000000c0f0100d99000c000d0000f00000000200e000000000f000004000a30001000000200000000e00000000200100a000000000000000002000000080000100000000000600000f0000450a00a000101c0000000c000000002030000001d00100200022300000000a00000000000000000000080000000009410300f00000100000000c0000000000000c0030000d050a0000080000000000040000bf0e000100220000000000100b0000f010f0500000000100000d000000012f8e0100000000000d503f000,
  0xb00000f00100000011000000000d2001094000000e01000000030400f00020905900c010010e0900d0c9000011a1060c200d0600000a00000000f0e100100000000100000022000f0f1000000b0080e000c000000f00000002a000000d0000d00000100d502000a080400001000300800f0150000050000000050040002000400f005000a00b00000f0000a0000c00010003d0e0000a00000020000000300008e00ee00000100000000006d61600009100000b3e00dc5000000000010100905300e080f0100000000ed00290d000d0f0bd0d9000000000901020050b00016000191000000a000002900c0000003000a0f000000010000000e00001020f0900000300000000009001000000900000000b00001a0000d00ec020409000390000000000a00000000100000000000210000000000000d01002303000001000000000b2000000e000000000000080ee11000000200150100000b010b6f00a90f000110800a00000400a0e0b00000000d000000f100000001d00000009000001000000060300000900d030200e0080000100d000da0b000000000000d0000a0100d010e0000203000050cbd000040d0fc00090004080000000b00000d02011008000000ad000000000000000c000000000002030e000000a000f000000000300200e0f00000d100000ea0000080000000800f0000bb001000000000060000098000,
  0x106000000c000000001000040050d00010200e0b0000000000c0b000000000100fb16005a0002000030000000e000000000000000020000000000000001600000000900002000010e000000e01f3002002000f00d00000002000000060000023000f0800409001100000000000f000000000a0030001000000000e00e00d0100d000003000e00b00000600000a0080d0e000000001e0010000b3000000001400001020c0104000a00e00000100000000d00000f0000800ed0101fe0b000000000000f00c000e00000000001900a000000004b0df000f00000010d05000e0000f000000000000000d20a0000000001005000000a000a00e1d00000010000800db000300000000084100000f0100000c20040006009090020eb0000330200000000300000c0000000b000000030000a0000050a00c00000400020bb0024000001003d000f000000000110000000000e801000008000002003090001d000000200080000001000c0820000000981b00000000d000000240000408000000009000000010080e004000d0000f0000080c0000b0900100f0000000000000000000c300006020006002000010b600090000000040000000010b0100000c0a90e0000000b2000021000000000903011000000d0010010000040000e000000030020000000000000000b0000e0d000e0000a009810010000104000120000f00010003d00f,
  0xce0e00000000050220800000030004000002b0a000d100000120000a0000000200a09010024f2000b0010000b1c500f00010002006200000310010204000000000d00030d0f00010000001000000000001000006e0000000000000000000000400c0100000f6e0000088000020c040002c0008000000000a0000000000100000000e080000009000000fe0c00000e00300ce0e00ff100000130400003060900d000b00f00898000a1a00a003100d0b000000102f0000000000030900d000b0000a0000b00fb015000e000103008080f00000f00000000b00100001600d0d89d0020eb0900004d400030e0802000000e0000e000d0120e0000000f010000c000010001000060004009100080e0900000060f090a00000400000060b0101010000c00008100a00a02b0000a0000090141000000a000000e2000101000000000000080300000c01000105300009600b00c0b010000000000000000f040000000000000080d02000100000000000000000000c0000002af9c00981000000000c00000000806000090c00d000d01000100d300000000000800b050a000150020100100b010000000d000008e0c4002000cbfd0000e0003000002200002100a0f0d00000f0e110100600001000005030900ec910000000b60e000000000a00000fd000000020b0e12000000a0000002000e0006000000000000000101000000f000303,
  0x908000003e00a90300a1000fe0000d080000002000202900202420002150000f20090c000080000204000001ee000000000000000011001001000000ed0003010f80000000c104f00e000e100b40000000000000000900010000090508000000010fa00d010050000d00008e03100000000400090000000990000000001000009000000000000c120401010000e00fe000000200009000010005000008000000000f000000010000000a000000000000000000000b11000009c0000000000f000000000060100f10000000400000100100000180100000000000040100000000e000000000000030000000000000030001000901001b001002e03010100c000005000ec0f0a00000000000200000800000000000e0005100000001d001008900a0000900050000100090000000c000011000f00000000001000002002100040020010a0000540000300e000f00000000c00000040800010000010006000000000000000000000090000610000000000000059000000000000001300f0f0060090a001000000000c001000f001003000000c000000000000000f00b00a0000a0d061000000100001408000002d0c000000000e9000a0905000000000000b0000000000010000000800d01b090004000002000000124000d000000e000080000002b90b00d00000d30e0000010b000004000000a0200000e250c00,
  0xe0000000000000c0900310e000b0000001300008e0b0000002800000000600000009000160000e9005900000000d0000000000000000010000000000000f0000100c00000d1010000000000000020e000d00c001b00b00e9000000000404000000e0000000b0000010010010000ed00000000d00020000000800400f0000000040b0000050000501000ead0008000d0000000e0000000000400000009b0000001000000000004100000000000000000500400000000f0800000000b00000002000f0b010800600000000d000200000000000000001000000000000000000c0000d00050300000d000000500053003e000000d00040000081e0eb00000010b0b040000000040000900000a0e0e0003000a001000002000101e8000200090000000008e0000016b008030e000a08000c1000000d900000104008000000010001020000000000000f0000000000c000000000910000d000600b02000600009ee060000000000000000091000100068a00a0000a00100f00000000000020000000bf2808e00309000000000000000001000000f0000010101000000005000000000040200300080090000fe00000000000c600900a0000000000e0000000360000ec0000002009000000880000c0000100900b000da01000fb0020000000a20f00000000030000000090000001c0000bd000026000b00000000808000024009b00a,
  0x400080b000000a0d800000a000af0a00000000000000b0000160000090000000ff10a00a000040000a0c00b0e00b2090000001000f0f0000a8900001e009000000000000000100000f0020400000ab00300000a0060c00000c0009000d000b00004000000000000a0200000010000000088012000000020010000f00000003000000600004000d4003000a0f900000000002b001abb09200100000000000000000000c00000b2e00a020000300000ec0000000000001c60000000119bc001b00a00b000010000010000ea00000030c0000000d00000000012000e0010daf10f600000029c00c2000020e00000000d00000c0010000000c080000180a000f0d0000000f000000008090000600900f0000000000100b0300000000000000d00040000001000b00000000603d0e0900000001d00c001080f02a00240820f0000000093f0f0000000000000020e02000c00000001f00000100000040000100d000100006004080000000000f000000004d00b00a0a0004000000000000000000000001900200d4000d3d0000010000010dbb01f00b00000a000000000000100009004e00000020000000000000c100000d04000040100000000000c000b00000f00010c00020000000090000000000009080000b000001000000e00030000200000000010cc1008000e0000a000001000556000d0000011d000000000020a00000e,
  0xf00020000a0400100040040080000b00aa0002000f00000060100e000000000000c00400601000030a00a00000000000a000000e000e08100000000020000030b0002e010800000000000d0090d000c00000c034004b000080f19000f1000001000000009250000f0000000000000d0a0f0000a000004009a00040000e001200800000f0800010000000000090000e00000000000000014004002090003000060000000c0000100009008ed0f0aa000000000620000000090000002000b000b00f000901e00c000a00e00000b0000000d0002d00000bd0000030dc0c10800c00010d00000a00010000000f100eed0003000000000000000c0000000000000060b000050000010c000000009b100000f020002d0f001003000000000000000308000400d0000000000000009000000000e0f000000000e00d3000b010042e00b110000000900000b0080000f0000000000540000a0000000000a50400003f000000000000020b003e0000000c0000000e000000010e00a0000010000666ab000000000000c000000a00d00000000000e09000f0100600000000d000000100000002000000e0000000000000100a100000be0000100000000f083a0000000000001000a2000000000f0b100c000110200020f00000002800a0000000a000000000f0a0010100000f000000000000b002000ab000000008000000030400000,
  0x80001c01000000a1000000d00000100b000000500000000eb000000a3013002400300350000006000000000030020000f000e40500220000f000004000210000000030b0000008d0050090001020000000008090000006100a00a0900000000000900c010d00000f00000000000b18200000f000a000000000000099000e0d000a00000000000000080a000c00010000e0000100010000000000006000009000000c0000009000000000000200e900000910000000000a0000100b0e00000000340b0e0000be0000000c0b500e0004181010f00000b100001b0c00003080b109002000040000020005000000050000000100000003000fa510000c00a008000e000000000000000c0e10000b0000000000200000cb0000000006e0a000001000c00293000a40000300000000062000000110000b000004000b00d0000fc000000200040a00100000010100000000060200000000d0020a0011001010000f0000000000001a00000000000e00100000d008000e000000001000000040310000000e00010002060a0000000060000000000b0a00000d00000da00000005000030900e0011e00c0e900000000000c80b8000030000000000001009000001000000003100200000008b0000009110000c0e500d0000b01200f0000001000000020ca0000000000ec00d00a80008a0001000000010001000000040001000000800a01,
  0x909008116f00008d02f00000000000d0000090000000eac001f80000000000908000900000000000008000008000000000000000e1d01010020060100001f2010d000f4b00020001000000c00000b000000000df00020000c108000090400000ad60090020000100004800100020ed0000000000040e000000000b0f941a011000cb00000410d0ba0000000000080000000003000e000a00000003000000000000000000100000900010a0400d0d00101000000000020000189000d001006000050ff0082000000010b00000090000f000000e000000009080020000000004000090900e0a01001f090900020008f000e00030f000000200c200000000000000b00000050050b0a900020000690000011000d0000000cd030c100400001000000000000000008000c000000c00000205000100000000000000001000000000010000000000000d00000010400080020b000000ab00020604cb06001f0f00000000d00000000000100d0db0c01d000000000cf0f20f000000e000000000000000fd000f0a000a904000000800a00000080d00d0a0000000000000005000000000e0000e0060006900000000d000d0000010000068000000000000e000d00300010000001000d0000102000000000800000000001080020f9000000023000e101f0000030000000920a0000080200c04000000000000000000000000000000031a,
  0x300000300009000000200000400d0000c00f000000d00b0015c0b00009c000000004000500000d00000880000e000f000010e060060c00000e00100000000000f0a090100040d00100b09d0002000e00000000000000009b0000021006020d10080f180000900000a00009000000e0030fd1000000004020c0000eb000a0000000d0000002e1f00a0000e103c00000d2e0b000000000008a300000001f00000002000000000e00a00001010230000b00000000f000a8000009f0000b93000900000bf03000000210000002290000e0000e0006df00000f001300000d000a0060001e105a001030000000e000000e00000110001000000e00080e0000a050a0000d0000f0000000000000000000000c10400901b000900590b0000000400060000200000c0d000010800f0833000a00000000000c020000f0000000000f02a000000a00000000000c000000000e10000001201000240000000c000d00900500d0000b000000b0500aa0060b0020000002000008a0a000d0000000008001000000000080000941000f00c0e2004800000fb00b0060000100c008b0001009000000a1080e1d40d0000000b01009100000000a50d000000000a00020000000d00000010f000000000f0000201000008e00a00030010000000000010c08000009000aa40000c01000000010c0000800010000002b0f0084000000020f000000010010,
  0x222000000020200000041300a0b100b000006900000000000030000000000ea0900001000500b000080000c00000d02030030000f005000000000b00020093000000d00f0000a000000000d00000000a00000f000004b0e0000009000f00000000000000000001010f00100e0000000000f0000000100080000800b5800a000010020020001000000000020000f30200000000080b00000400440069000000e0c0000000d0010011a50000e0b00e000000000002001000000020010000e80030e1084000200000020200008000fb0003000900060b010000000000008000000000948040000000a000000000f00000303000100000002100f0000a00b10004080100001000010000000000503000000000ac20000000010000300000060001000000d000a00be0000000009020c01041000002900500000000000f000000e8000000ccd000000000010900004301000000a0000000000000000051002da200000b000002000011d0020000000001000300000000000000a0c001000c0600b00380100000c00008a0d0fd0000401000de0010000f0000000000009000c2008000300000000000000dc0c000000b00d00000003010000000ec1000010000060003e0000000000001000300090f00002124010f00000000000a0a030a00046000030f08000009090a00e0000090e080000f200026000001f2c0100500000300
]
def c20_b19 : Nat := packTree 6 4096 [
  0x140316130311150909040d170512131605160d17020a0c07130f0b090e0912171715141a1819170d15150505160e0e1617151713180b0b161116170f030d19141711161715170919061a121516171104161a0f1a15021715131a0219160b181618071a11140a15041604131615071717120c171617170c0119171518051508121a0208050611170b1715131a1a130e16091716191a1415131613080a13140f0a0219161613140c171615020715141616170a1418051505170a170c0a16080f160c0f0e160d1400040c030a0a16150719160518160909160816121605180f080519150c150f17050c0e0516110a0a0916040b0b1a0d1a0f19031a061703130a1405081914070a04160d0015080b1606180e160c09160517150b190a0d1608161a030d16170e171611011414091719110f170f08050a1102170c171217031508161505051a041207041903180f0317181502140a151a1619061915181a140a0e1817061400111a140918161218180307160f051719051716061a1218160e081317060d0506071717151700171904050e111705160003191301161612171a0e0d120b040f15171618000813130c16160d07160209161613030e0c0e0516151119180a0506140f0a1617090e0d17030711181705170f0f13180a020e1a17141312181a1712140306060b180613121706091915081708041717130c16061706161812,
  0x120b1a00160c06070116171702190614080b0418181617081a0c11170817181305171a19171516160b060219161916130f0c0a1a1a0d11150a041a0f141604150f16031a00080b19071a16160e0e15110813181704150a151a1a1a161a16140408191a161617161107121a13171717160d1119180e0b0d160c19040f0812111609160f06171619160c0b090e02171718031117190814160e0a06151a09160b1416051717170f0418171917160b1616140c0c1a131319130a1112160c1619160c191319171119171515150a15050f1117070f0e1a041614071a170e1a081a151517170a0c1914171119170417161306191607190717170f151700160b03040a1a070b16140f151817140b0f150e12160c171516171619170e16150c0911111817140a161104151614191716090715000f0a141718061a1214190b040f1812011717131a16150518120d1716001817161a141a0b0c1a0c0f081311040c0f07040d021a0e17140318160206060013040212040b0a1a0b0d010117050d150b05181707171717190a0c0e17151608050817010f17121a1a0a031908090f150d1613181a121609160c0a0a02190a1717170c1817170609140812111809160f17080909061a110a060d19191413170c0e09050f0e0f1818061a15191717120f161917160111051516190e160f140f180316170b180f1808151918160b0517170b021608,
  0x16081a1516091512191a16171a0717160c17181318171816180a160b0c11141a161a150c171717180f191612171617161317190f16040415140e0c051a17181511150c180413160d1a0e050e111604160b0d0a160f15090419140b09161718111908180816190e160a150d14050d170f14141916071719161a091512181a18170a080f1316160512190e1a11131904160e17090d1116151315170a18010d1718040209160b0a141606150713051903120c0d16170b1918171a1704160d17080d0807171716190019161a1718190f14121a0f150f050a05161a040b150b130815141713170b17170f15170516091207121a151219140819190806150e0a1a0a17061a18081917060c1809140417090f17070817160f09180b150f1616171a0f0e0f02141a1219010e1714140c1319161611061917010d16131217161305090c17021617170b0b16171717161718190a1714170d1517171605131a18150a16140f160c0c12191a140d17151a171a021707080004041a1419150f060506051602001a171217081917121801020504151117081a0611131116011a0c16161716171a14121706131917160d130916140407120c04130f1816171918081719080e1305050f0c18140a080015160e0e0f16071a1603150d09170612161714090d1209050e04150e0b1a1816171a0e15190e17120e1a131816140713170413151a080111,
  0x18190b1105131717021718190619190d091a111a130d15071719161719150b111212081a0e070804030a170f0305150d1804170514141516031505091706041a190b081714150c19141212161905160f161a0619051a170705080d161a1319160803170e0a0d160f06040b09020117181915171617190f081915041517170c0c1a170f0c0b011808110c0d1517150801171a0819161a0516081317150a04040111051514171411110c071a151711031914150f160616141a190d160c19070a18131503081907081713140f1217161217160b13161719130d071706190d1608191a0b151a170e0f190d11171a07111716170d0604040e1516170517151a07070a0f190417170007041a0916151314170f140a1418060906190414170819130e0811131416150e1418110c1a0e12070e18080f1716151a091a190218151616030f02140915170c16170e05021a02171617030513150f17170a0a151a0f170516170c1a1a131808040d0c150c171609170b16161a1317140a171a1911191613130417160a180d080406170f171a11170c1908020518170f071916190e1413080d170c0c0b191916191a171508081a170a050d170e0816151416140b16190e0d190608111517170a08190a061616030d0f190804120c0c05180b191906171a1115170f05151a01080c171a120b0e05071909170b1a180d1619121a17051916040417,
  0xc0d0f14161a0c171716160c080c04170c171617181308080d160318190d0f171807051908191516171a1a081502180c0f070713081a160f1619170802170b1617171a0c161719120a13180d0c0f07161614151515191611190a171618151818081a120814091216170005171203050b0b1518110e19190d17050a170f0718071a0f1616171901171519180a170c19161507131818110416080c17140b0c110c0715191a1813111a17080514160c170d16160e180c0a0e1a0c171817020e160b0215161916080b1817171a091715170c191a13180c15091a141518130c1217171a171a1715160811021418141917071319161a1807060f1a1503071719141713000f0d0c1717150f1a0e150509091719050716161716121916151207190917151609161a0d17170f160f0416051407060e0415170416020a01050d0519061912180c16110f0516161708160f0b07001107150d161719181114191a1a161617171709161a191317161716121a0f0a1419171a1a131a16120c0f02041a0f17170f1a07070a120b131618130812160816071607091700140c0b140a160817170a151509111409160a14191507170e160808180c160416161411160f0f0e160a14160408041814160811151a08161517170c16170e14040706171a011717180a16160705131a09080815061905130f16071a0d141a12160218170e1a0d19160a1717,
  0xe13061a190a15111916110517160b120e150b0a160d0c191519051717170d14181416060c171417160f1818180715190e130a0e1708010b180d040c17161117150416171716090116040719171714160d1316180d1509141816021a150a15151a051619160a111716080909171302180d171a0f14050c09190f14171a1a0f16191a19160e0815181916170e1a1316130d1217150c1a0a16051116040a0c04171719150a0b16161a0109161a0e15180817120d11160818070f070f151a1914170f140515040a19050b0b1a1a121708170b1606041a0b0716111515170d1618051a0f0f1613090519041613170501070b151a05161a1618110f07060a0a17140b181914050e1a090b190c160f1a000309161408150f080c0e080e1618090c150d16191114190a171614161609070f0608050c050d09191315191402171713191a1315181615190d0517040a1a0a0b04161712181517191316071917190d16161605190e190d0d140f191a1a1808081619061619071a0b17190e070e160203081516141a091717090c1a151a17140912170c140a170f0b150619160d16141718191a1a1a0907161814171618161a0e160708141a08021516081111170f19121616191a0d1615160d1713150d1917111706161712180f161619061607190b0f0b14170a08121119190e1811080716041706151a17190812180a1517181508070c17,
  0x1613060e1714190b19031a1516161216170f0606090e161717011613180419111a190605120c05051819121a0904171708091619061a0e1713151a151702180d061a1616090f1719030817111609091111060e130f0f0f16161a0516170e0d170a190f0e161a18160a170d091a0619170d040606161309141a17060418150c15011615180c0a080a1a190a171809181806121606090d090c0c1908160d150d0b19190617190e12130d110a1608191117190718181307191717110817150a0f14121616191609111915161714081a160c0817150a17160716060f0b14081914160a0719060309140d16080e17170a0f190d1514140c090b190b1a120e0b1917060c17071119190d19171915190d0d0e15071a091a0f17191717090c171208181a1719160f160c091716090e171814160e0b05171616081216170e13160b020d181817171a1606150f0a000f1a06140f161614081606190d08151a16160a130b0e0a1707190006191508141218071917170a1a0a0616161916071a03160b0615091a041906090d19111617151a1816111a041617090a1a1701141704150d0611190e1a161419040e080c1915150317160f140a0b091a151707180c1414150e13131609170f041a140b1611160f1716161609170819150a18150b1a0a0f0f160d0a040f0c1a180e0f191a1a15080b090611140f131a090813110717171603041713,
  0x161a090d16050c1315141719130d04161617161a12060f170a16171803121909071a051214071615181614190416080c0616191612191415181613140507171a0b1a1717191708170b19091917160f1616170a0a0b1317081a0b0b0d070d120c11051916171606110a1704141a0319060408181618071609130516111815161706081a0d140c17040b0e1618171617111304081a03071209050906121a0a0c1704170e150d0f08140a14161a0d070412160305170a09061915170c0b181611171317171317190c140f151816041706060f1705091a1617011a0d17150f13171618170b0b170c180f1617131517060705170d1611160c13060f0916161a130c130f0f1716070f17151917160a0e09120c0c17150813190e1117141a160b0f070d1406161519090f1a16151a18160c181a0f0b1718150d17091607131716070a0b1616150f16060717161604171717191a0f08171915120a0e06111a1618050c0d15130b190a160b1715190b091319171517140b1a1a1714161a1217091a161718060b061604110b1402161a0a070c15191517060515080a07111917140e1a0a170f161913031716171106161a091917170e0a0f08150e170c150d0d16160e13150f150f0104041715191408180519040706050515040f0a0d1a191a041a0a1318151213041802151317171a0e1113191306061517171515140717171517121215,
  0x161a110b19111707170c16071705040d0b1a0d160c050413170d150a0b08071a160d161a15171615060d0c1a0c1a181407091615080e1714170d11160a060a161a131916160d02160a1a12121719121a171616190b0919130f191707181417190719190c03160f15181911140d1607120a1518110e03161a190d1619171a0b08151a160e1511060b180b151a1716191a0d1515170a17160d081517121716181616150d131906180a0e1117050d1714080803190d150c160d150a180b0f0f0418151a1a17161503080f1916180f1617171508141309170e0a0a05151a0e190e1a17171517171a080406081717151616170d16171209151916171a16151715140600071716090c19181a1605111616130b161a0c17180b141a171511160915180a0d080816130e11180d16170c0f16180f0c170b050209151519171a040913170f191718161219071817051618091a0c181716151a17190a0e111616170d1716110e0816110a0a1711190612141a1a1917191616181a170b15160f030908171414130b17130c161617070d05180e16131317140a07151611171a05170a170907080d1a111a17170f0c1715050e07090d1917070d16141a0f14151711180412140c03160b16071a14161116111a14190e0c1a080c141514170c0c141619061a1615161a1604040a181117061a1a18151716171618140f1a17171919170619170f04,
  0x9131714170a140f13191714061a0d1a1a1a0d1a1816081916171a17081317080f191a1717031511150b0c13081a150b0c17150b0612181516020d1714191712190f1a17171416150f0806140e1a09150814061707190a0d170718051719130a1819170c0d0605040b0716181616191a0f0c090b170b16150c1615191717151a0114180c131a0917181609080f1907181517091611170b13171908051415190e15051a17160304130f0f14060a16110f15130609090e1416191305161a19111709171715171a1919161a08090c151719130b16160d0c16171a0a130d150f19160a161606060d051619171616080c1606141617151a19170d171911161513151416070914191116091719170d031a020e16090f151617151108140a0f18160e140a131317110907130b171a1a060f0a170e0b0805060408191608060b17160b161a1705190617050a0f0b0f1a12121808161714191a161116190716050f160517060a160c0606190e0b04180a14060316160817061702080017171613171707091a0717050816080d020c1a0f131206190a05061716161617140f111a160c070b1912110d171418070a1a05070619111906160c0e1712110f111a090a1617161617170e16151419071716171616171819170a171a1513190f1706171807111917160a0415050b06141505161709141615180a1714180e17161506181916160a16,
  0x517161717151711151a091617170b1a190f16130f1a121911191a0b0f1306171a0c1819160a12040f041717181717071a1708061316170e170c171716151617041a18050a1a07071215150d09150c170f15110f1608190a190a150918151812130f0f141719191618000d140a14160c1712151603161817160715181116080b1717181a0807180f151309070717191a19040917161717151419140c08150e1717110b1719091715091415181816171817141106091515080c14171a0717171713041a090e0f1511140e17151817180f16171705180a071a0e0a0b1814040e0d11151a060c0f040f16041705160c0a0a1609171308150b070912081518021507120e0e0e0409060b0e0918150c15110c1906111a0c09111616091608121a180a0e130d08160b0f13150b1a170b0f17180c170a130e0a1715190f18181616110d1a090e15190816141516171616190c131711070c16160608041907140f07171919140705080419171a14120f17040b1a19151819170a0f160e041614130a1515170b1205080815170e0d0f180615170f1616120617170d0e17131a09171519111714050a0519130d1904030a171a0c0f1517190c0517120812161616161711170d17180b07161608151a1317170e14171612161917021911160904140c190f17190c0b0f1915180a18030f15191616190b1a190c160417151214160816170c15,
  0xc0f1a1a040a16170817151a0d191907171a19081a15190c0f1303191a0a1316161313170e050f11000d1616071716130f141309171a02191219170d14050f16041a17061719150a0a151a1716060b1a060f16121709090a0b04150b1a09170c150e0519060f150f15060516161408140e081114150a0d05140d151114170a1319110814190a0317170e0816181111111416091417060515131713091413160e06051515091716160516150b170c130f19030409161a141a1517160612070e110f04160d140a071616130c181516141713041616160f1517150409171604171a1a19161308050f140706051309171319140e1915171317191a1711151219160f1813050c191a1816190f08180f0808111a0b17090f1506171809150615040a1a061a141718131615070b17150f1a1818191419181104000e170a1518040813161616050e0f0a0618160a151519170a0f151715191a13071618191a16171a1606051a121919160c16071a1213070c0f0b19170a17060807170c171417121a131716130d1408171215170f171a18130c18160c131a1a051913170a170f1915081a130717191519110f1913170f0f091712091509180c16160e1a04081a1a16160813170a0d0719190c0a171817070800180202071815171817060413090b0a150e1903151a17081617181a16161616170e180c16181a020907160d0a181a0c170d,
  0xe06160e090d17191a13130d19070b1517150511170c14150c0b16131416170c161617161302090d121308160c19150d190c0a181a011713170e14181814190a11051605131a17171716060a07191718171a1708161914080819171a080b0e1918140f17130919091712141817050a0f141606081717140e0a1517050d1718080012151a170a070c170917171219160e16170f19171615131a0f0a0b170f17161a15171717130c1216131615080c081618130d091517140b0a0718051a151615021a1719110a170e0a190d160916080b1914170b17160f1717061518090f191306081a0f0f0917070619170c0f1117171a0e160c0d0409060f17171615110c14130c161813121519081918111616120c15070a150f0d0d0c19090712081618150a0d1419130b05160d1716050c171519160f0a0b1317080e1817150b03060e0f04121417161507180a1702140c1a1915040c0817180b0e091509160a150e0f160a0f191516090614141218180f0b16061617020d0e0b160c141a17170e171315051618141917190c1a1717120d0d121a06160c0817161906071704160316110907170e070c0a160616060917140e16170815091716161811161711081717170b0b0b17180614080408150d0d140c190e040b18160d1905061915040e0f191613151616140708170f060315171619181a18170d16170d0907160815121914180f,
  0x1509170b171113180016080d170c1319150e140f141517060b04080715160d04171a1708191705160d0f160c1717171617151209150e1717151412161917191a150a1a13171511140714020d1913080b16160b0f0519171619071a0518170e120817070d170c110d171617141619080616131a1304160f150f08151514140d0717081917191915171a111700180a0a140c1a0c1a070f0e0c0f0e161a171a11130e060e16070615140a0c161a1616171a15161613160a18171916170b17170e1709050d190f14040c1a15150d0c1609080b0406071a17180b130b0d0e0b040a130808160d1709051614191a0d0b080c17170916150d1716161716110a051a17170a0b1a14040d1911170e1705071708180e0719070019160f17170e140f1a0d0d1406161a180b17041415091513081716140b1917180c110a19161708041616150f150c14030f0e1816190c1715170d1517131416181616040717160f17161818180f0c12191505091916040a1a04191a0415191613161615151907190517181716161918171613091a040f0b12090c190a160b150d14150e15191604160c13170e0f0a1a0c191117161416171a15181716151a16040c190b0f0e121a0c0e0e05171705171714090b160d1718081618160b0e0c14161a0613161616190a161518151a0c12180d16170f17170705170c170917190c16171304091414181a111714,
  0x191704090d1a1708191509040219150a1517161a141a0b0e0e0f1507130816171816050e1706080d0a041615181616110817140716170b1717161712170d190e17141918061a160613051508160f111a050b151600170a1a160815160f1a19151715171612171916131616161919130b17170d190c0f18170e170414091a0f171a0b1a040b160c170f190919170c161919070b180a0d190c1a190818091619160816190e1309160d0e0617131915171616150516001718050a07110a14171616081215190d150c09160e1a080a1917121506160a171513161a041416131608151909170d0f1a0a07190c0d1a190917190f1603131617140d1a17040a0d0f0c0416030d180f151516130f161909190c0f13060b1617130e1903011a091304050e16151708170b1116150f0208051a15051a120916160f16080b1a050c0a16190b1817130d13090f0c0c151619040f0716111a12151817191517071a1a170e19171716141a19040c170607120809160f18060f020e1114151116170c180e19150b060f1813190b0911190c1a0618170c041605091a0813141107170518141a0d1916081707191115160a0c14191415130814171717081a0717161a171902160c0c121a18080414080f1a0808130e1718080408061a030e070c041905131a19181117160d1a1917170414160a0c180b0a070f0c0e0b04090e1115170e111716131a,
  0x17150f1414080c0b160d15191619130f11151818180e161712041a16161316160f121a0f080d14070d161a1a070916170f161918120b161713170b141713151416080f19191a180f17170815180d0f08140d091909170a1a08191414160218080f0a160c11190a0a141317141a170d1617040914040f190f16060e160305071315170f06151616180a121a0817161511041a161a14171807160908190e17160f1606161713160c000d080a161a1117121a12130f181a141608160b1317161116191919151617050c150e15170b0b1915190a061a170907120514180917150913060d0c150f110d1109051a16181517191715090c17170e090e0d181111190d18191916170e1619171616150d1717110f0e140d1a0e09090b19171a0f19171406150d1a090e16060e1717051a131716081a170a04071a171a061a071612050c1a16170d19160c160d0e030b160419160f1507180d18160a0d13190f050a08081617080c1904060e1116110c151a1719181316160f161517151707111a081615171a1a1316081919131a17180a180818141717081618190e19191917050d17121813141a13190f040a0e1218041a191818090d1a0f051a19190e061118131219151911150b170919131a0d1316061916160b11161a160d07160717140c0805130d17041417181603071316171605141916140d170813170e060c170c061a060218,
  0x811160616111911071a0d19170a110e130517061a170a191a1702150b040a1411150e191614171a16170b140c120716160e130c160c1619180e0e181904170f16151704170914151a1a160d070f0e16170616141619140c1719161706140e08181608150f1a130d130a18051207151a18150b11110e170a181a0f0f0a0a1718191618160b0e1716081609151708160e13090a180e1117171a0614140e060f17161909160d17121801071a181617080519051a1211191709120417051a190d12161a0318081606180f190615070d19120b14180f1a0c091917091a1a17131517190d190d170f170c171711170915090f0f1a1a0f1a16170e0f130816161316160517190a07160919120c04191716161a191608190f0f1117190c140b16120d080513111a181704120a160a171a0c1616060e1a110411110f0c1a170409140c0b1711181a19171717070d150d160c181a170d1216140e190f160f1717170f1919171307090d0d191116001a111a15081a0c1717180c06121319190e1112081609061a111407171715160f1714141615191914131515190a07090c0d191a161916161a0e130c0d16090516151611090f1611151618081a13140c160b0e1616191514170a191504180d09070519161916150a11050a05171612151711171717161317160f1104160c1417190e130e0a090e1a08171a17161219191915171313170c,
  0x1a11180913160f17170b171a1a19180f160a160f0e0b0b06080f110d171a190e0b0e0f0e0216170d170d14180806160c041219191a1511190c0f0d0618020c1708150c190c170819031a0d0d1919040b130d16190c17191a170818111613150b18040719160216120706121311120a0d080e1a171a130f0817120f150a17121a1717171a161a1911160c151619171617071a0a1817141819170d0c19191a1619130c1516130c090a16191609190a11190d0d0e1a0b080b17190c160f18170e120f171908191316151a0e13091308170d060f1619140f171611190c1a160417180f150f11191a121209111a161716130806151908180718061a051619141a06130e06190814161608090d04160614090a15140801080e18150d0b1516150c1817170c1611160d0e17170e0c0c1a080d18061519161719180816171a1716150e1a11161519030e19081517081a1117041717170e1a1317150f040b170b1a0e180b0616121a1616191a17020c1818140b0e1816091a0916170606160e1618061717161512080716191615150e0805171913160f1916181701171a0807121314190b13190b1a0816110d160b07181613110704151909171a1715171a0f0e0c0e191219161517081a19080b160e15170c0e161a16151a0719190916171716141118191605171a170f190a0f1706041716190b1a160a1311191619090a0a1616070408,
  0x19151717141415061719121a0c17090c0e1a051616160b1a1a1914081a0e171415090c1715080c0d14161a090c0417131903081a1816141214170a171608161817071a1a1117041514041819171a170f080c0c170708190419161617131a091a181617160b141906160909161906190d190a160a0f16160d171516110c1a161404111a170c1609180919061916190c1a150e170a18151717160c151316161204171a1419191714171208131512120e0a160e1108041a12131a110d051807161319080d16061717160e1a151a0f19170b1a0c130f16150a091a0c1506160519161a16121317081916170a1616181a150a08080c17081a191614191506181718130c170e180711130c160d0e16170d19190d160b1405190d150c191a160a1a18150d190b19170c15171715020f0719160b0c0614110d0c1416191505130f15170f09081a141916171717090e0604190a1317090d05151706040c171a16040f0b1719050c16191705081a0913081716151919170f13160e17191a1217171617111606150d17080b171617151715160c191a080613061717191113060c0d1605191a18191711110e0c171309150e1817060f150e1701181717191a1211040d07190d160a160816171918081614181408151a0b0e151614190c091a16161914160f0909170515070718110b0e15140409070d1a160e161506160e1705170f120c110f,
  0x17190517160f170b1117160c1a171717140719190e1717161919170a131a181915191a050b08161a0d0b031a0c1a16131511070e041618171615111706070a1a1a14181909190c0a15040c161505060c0f0c061314170e15170718161a0f18061916170e140e0e171819141319170716191717160f0c161717150b1705150c1a0c1719141615121416110d151619161a17040c1916150d14161914181a141816191a19050a070a08160906151a19051806090b18161a17150a1513161a0a13121715180c0f1605041613181415150c160f080a0f1615171a17130b1516161313170d190f0f1919160a0d041a191515191a1409110816181a1705160d060c1416150b1916171a190e1717170b1615030f160717170f160b1719141a160d0f0d1518160e0f1505170a19191716150c18190a0e161805060417190c130a1a060e09171a04040f1a0504161a16191208151816110b080f0b0f16170e09160c0c18131413180f0804140d1119061a1916170a17110f0b05070d0e17170c180519110a1415071711080b0b1619171218161809170a170d1a0d0d0e14190d0414111319161a151906110f0b16071617170507170d15160d0f170a1a18151a0b0619180e0f0a0b0c171619051a17060c1419190f15171415060b171a1a1a0616170d0d14190b1614181217090f1a161a07151615171615191513140b1916150e19041114,
  0x1a05050513190e0a15151806120e1614160b15190c19121a141611121705161318081719131618121717171517190517140a0a170417090b130a110a0606181804070814051a19161a150c0b1315171a0c1415171a1118081a17051616160f0c17131306110d060813150f0a1915191a13090613171517110e1a0f060b170a1617130f1a0e0f1718131916181819171606160519160d11190c1a1a160b061116080f13190709181a161717190d19171a08130c0e0d14150616170e1714170e1709160f17040b1708131a08180f1606170b0508161a0b071719191a1801040b1405090b0517171515191915040a160f0f15171a1109171319151a170f0d0f111a161a19180a010f1813170b0e06150b191503050f161a091a0f13160d161716181a0614061415171a091a1417181a1505171617181717080e081717161a0e1517020c111419191916150e091605070a160e150d0e1609170a130d1a120f17161a0d0c1711190a15171314150b13170d17131a0e16081919170f090517160e111a1a06140a1916190a18071a18140c18161716121816040509191a0a080a04071a150419171919180e191a040e1307160b18091800180e141a1611161117171515171a171a051a19041a170815181a17190816080a1a170a061517071a080a0f0c0f17161719160f1516160617180e0c191807191a170e15070f170d19170d050c,
  0x1712191a191916111916181119090608110717150811191a15190f19171a17171715191a0c0b0f170d160c1115081617160f0e09120d1413191a161917171517170a17140d12161617140615131909120f0e06191516171a1907040a081a191719171a190c0612160a080e0e1715160e17151a070619161617081613061415170e0e08170b161718170b02111615150f08161317171618160e16161a091617130c1a091a150f0a0d0417170d181a1712151315160a0c161917171a150f191514091519171717181719151217161618190f120c151319171916151115181a11190c12050b0c091817091113111112160812050d1916151809111a080c1617171418060e16171a16161a0c170a120d111a1914121a080f0d161a0e0a14151a17161704161a0f131916081a160807061814190e080a0e1705111917160f18121207131618171917131606040919170d170c190c09090a1119040b191a1a1a08181119060919161a09091a041716091417131109160c0813120d16161615161916171a15161a09071609141a131919130c05160c17050b16130d16161514161616191912091a160417140e060c1912080a18050c1a0e160b19051a170c17170715171a0519151609090e1605181618041519130f0f1a1606191911160d0f0702090e17151516170a021606160818040c0a19121619180e131215130a1215040d0e16,
  0xe0b0b1507190e19171514150d1618180f170b170c060b07070d0b0a1616141a18150b171517160c1519071406080c18180a19051712160b1302161417131712020308170517091817160f13051a070b050417071a0e12160f1a161717190e0b170b0f190716070c1716090d19171816180b1906061619151a1a0c13120c180e1416190b0e1a181517170e15171514171615080a0f171716191915141915121706171708171414171211171a1a14170c16171118160d16150f0b1718141516110d081617061916131219181416090815131612191614161a14191615051917111511081617130e0f1513180e1717171a140a0b170613071617140c151717181a1905170b091507191615080d0415111a191a1907160a0a1a0f190617081a180f04140d0c151611041711160a18111712080e17170c15151a170714191a121817160d1a1a0b091714191a091802140917161417170716171714170f151508171917171915080719160612061705190516181719050f150d1916191608041917091a1217170f08080817161608190c0c1116150705060708090416141715161209180d0c130c090512151a12161a160d19090708181a0a0a081716041315090c0c15060a13190d190a0c1a181918191614150c15131a1a11041519150a1a0c1613190a161715140508190f03130f19161116171a1a160c1317190c0b0e0f11111a,
  0x170b1a170a170718171718180c0d090e1a171615180a19131609060a181a1811040e191617170a1515140e11181a170c1316171716171609161505170c161517091a15190917080017170815171214141708150a0a1708131a08161415160906160414150f0a1616161615171607160a120b05161308010b010d1618181a1807180e14171619170514190716180818150708151a1813130a1613160e0f05160b1a19161518130e1a050a1511151916130b07051a1a11060d090e160c190d12130d1516141917050d19070b16141611161a0a0d16150d1708191a130c120319141a170a160f0a17161716180f0916181706121413180f1616170717160d140413161407140e17161712170e0e191716191909160e141a1208171916151717181a0606160b16030c0f16160c1816170d130d170918031904110b1a161216171618190d07190b1a0912150714091617161a17141118131a170e19070b0e0c080e150905151914060c1419171317151a16190c170e1a070409171217170f0c16180a0d0b160b0919161706150f171515171407131509171313171a17161a0c051316020f131a050717130c14180c14191419170a0f090a151716180d0719070d130f0f0f0a1116140a0c160c171a0f17041709150e0e0d161311061a0916181614171a060616190f1916171714180b13180e161a12120b1212191514040d16140608,
  0x1816161a0f14190e1a160d1717120c190c13141417160b1a19171a170c04191404161117180f19140e0e160b131a0d17170417150c0a0d1311060c0e1716191206150c160717141711190c0c0c060e0f160b180f1a14160c1a15170715161914160e190d0b0a17090b17080a11070b17060918181605180a170509110a0a181819141616150e0518160d061516160f190f0c1308161517110c041a16191518110e170d0e091612150a1317170508171a16160e090b0a0a171208180d1307160715171616091a13111519171619170e17190b180f080d171a1a17150b04161413191918110d1a05110e1a170c170c0e16161a14171604131519021616160e160c1917041116170e18170e0f180a06160d1516160a160e0e1719151a17160c161817090a1a0c0e17110f08091a121715161a151a090c141813191a0e161a1108091a17091a0b190911171a18080b190c0c16040f050b12191619130f160a170f1a16051a080817191118191618161717191a0605171704161a0b050408060a160f0f15161711090d04171a16181707191917170d0e15040412151717150b0e0f140c161617191617171713181917110d1818170e1a1617141a1a081a180a12150b16080f0806171717161715161708181517170e17160616080e16090f1619171409170d1a18170e150c190f1a1705061a16161a190d120f0b15040e0816171516,
  0x1807160e191a060417191a0e18161917170b1509171a0e0f1619130d1916111716111a0918120b1116111516161a150c181419191a19180f181917121516170519161a15171a1617171a0d150f190e1213160f0f111919131a191611180d191a15191a1714091813131216091715161518081a181719160b171a141a050b0f14171a160f0f17091517161515160818170517151a081616120819151a161a13091708151419060914151a0714151a0919161719111a160f1619170e1716070c1517191515041a1519171a160012150e1919170c1918191707111615080c1a171a130f0b1719091505191a1614171a18110e1206181616161417120c0e171612131a0f161414151919141916150b071609120f0f17130c0d06071616050f111517171a171611170b1315161a0d160f16140d1615181517181619191505091619171a1617170e1a041614070914120d190617160c16170f0a08170507121a160f1a0f17170f0f040c1a141917160619161a17091816150c141a171407130a19070e1a1a0805171918151109081814171911161a1206170a160b1608171614150b1a1a05160d0f150a0a0a0411041a0c111918170918181a07170f1a160a0e120d1716151a18080f0b0a16170b151916170f171608161a1506191707141a170f16190217071618111806150e06170a1719130b170d0716020d1a14150f130d191216,
  0x15191617140e1918151a17190c190c161706171a08171219170a0616080e160918080f0a180c0b17171a1816090a16170f171919151a041911150a1119041915161719191916140d1a170d0a171a14160b1a171609170e1a0819160e170c191418120f15180f1516160709151517040c1308151814171715190d0b170c0817180607141705111914090e0e160c0514121716090a17151615161a021a190d040a0816191a151618160d1217161905111809161609090e040d1917111316150a18090d181a09161517171a16170e040f0607110f17170a090b120a1a14181709171616191a14090c0c171a160e0a06091908150d18081619131412181a1a1a071609030e160f1914161708160f0516150b070d19141709081a090915091717160d16171516160e191417160c19161a1516181613180e17141515171a0f1512161a181606190f19191413161a0618190c0a041a080f18190616041518171416170b1913161719040717171a171a071611160a0f04180d17171a17191717051a140f1a0d1617060f1618130c110717081713160a15151607190d19040e0d170c150e1512080f0f1714140f111708191a09160a1515171701151912051617051315180616151a0319140d0e0717151716080f08070a130b16170d130e0619180a15170e08181613150616181a1716160b14190908190c0e161513190f171117070716,
  0x171717140217190d19161a0d16050f0f1a070a071a090d1614131314180d191411191a1211161516190c1816070a170f180f1a1a171a171619150e16040c12161706180f0f19060f131713040b16080f0f110717160f16160d190e13151616050f071a0917080e140907150906130c1416170a170a061616161615181707151417170813191a191319191a1a16140616140a0e17160919191316151508130d091619151a090e0b09040911071912040b0a150b1a171508190e1116110f160e17060a191408091919191a0816170c161a190811140c170f1416131619080c0d161309160f19160b1218191a0c1717181209081a161719121919090517120e15040617161507061617111216171119190f1a140e180612131603111a17081a111615170d11110b0513171412160b080b141816160a16191713190a0211180617171a190a080d160f08091517190d141211061a151a0913161a19191a19180a1313090a1617171512161a1a091a131717180c13070b060f12151a170e18050d140a1616140c19161817160916181715170c061a0a0d0f0f17161a17160f130e171a150a171708110e0b1116061916050e08081506181609140e1216151a1809191813170f12110d120b190f0a1616040819160e1618160f1805170618170e0f0d16141618090616190c170a111a0f16141104171517161a1919170d151916031418,
  0x1a07160b0c041309191417190a1711191915181606160c0b190f1715170b180c150a0c0c140719181716080a151903160a0e11181716121317191606180619150611171719060f190e0c050d161517130d170a131a0d1617171616150d1a190713171806161209170b191712170e0c171417110c1a0a14170e0d141307170e081608150d07131614190f0d1409091712191a160b0b160e190d0b0d14161614180817080c190b181409171513130c0d180814171a1a150e0e1615151808060c14161a1a0605190d04090d08120e15171906060d17160907170c051513141516110e110f0419121914191913171717171a1a0a1616180f0e13001a121505190a0c1717150a15160808190f170a0f060b131505121a0b050d0e0c0d1705161416111a1614081617151a0a150d130c170b190d0f181315171708171715051a141915181705140b0519161316140f190918160815090504050e0f04190a0a0f1a0f0c0e050611060e0614151114181a190f061414060416190b1a1717161616060d1607171606150e08080a1a1815191319080c030b181819050907170419171a191a17021716190b17161913121408170b070c17150f111614131517141a091514060b1a1a0916080d131917170a1912171a0a16051416191806190f1a1a12160a16171a0d0b1911151919171a080a13170a0a1616170c1915160e15031a0e081613,
  0xb19110e0e150f0c190b1214161415081a0e0b18160b091617190b080e0c17190515171617120b0c0d170a170c0a1715181416161a16151717051a131617190b15091916171a19120e0f1619190a0e120d0814111713120f190c1609090813111a140719160e06161704180919170f1217130919091714160f050d171a160a0c001a15080e1a09081a060b151a080c150f1a1519161517170e0b0909160c171215120e130d16110c151a181715170a0d16160d160e170e171505130d170e14140f11191905191818170b0816030e0e1a08161719170515071415151a0f1a161a17161908160b18141715171a1708170b141a0d151806171a1717091611111718170718170f16190a181917180c1607190f0f0f09161a170b040b170b170e161a1719180f190b0f1a180d171915190d0f0f0b0e1216151612160c050a0f15111813140b1903050f1816151a191516151a140c0c190f150a16061a0f13171717170e17121a170416141a04151502040f05180c0f13080f0a17161515151704151814161a0d1716061511080f0814170d180f171715170a0c111a1917090107161716171a190c1918120e140d17170616080b0b160c131a0f171416171608190f17131a0914051614161507161916161917160b0d141a0119160e1a1a1a1519161617061809110816141517170709120d16180d1817081216081a1916161a161515,
  0x181a160d170b0e110911141616051718110d13141709160b1714160e18121913060c0b130519180d0c1a150403061812111618180206180f170d0515171919140d1a1a1a140a12110e150914190f091a0c0218190b1317160c161614020c0b18141a12160c09111a1611161318190c12170a0911181617171616181709160913140d1509160a170b0919071a121718170817120a1507160e171406141606190c13151619151608171606150518040f1a0716180c181712171409160f16160d1512170818110c190f1a171717191a190c06051619171513170f171607070e1604190f0f17190e1917181213161517091a171515190a060a07141917170602170e16071614160d05080c140d1718190f1a0e1512190e07181919131605181718150f1416081817050a150f140f160f17110f040c1914161216180e1a19090d0a16091a171708050f051116090e1909190b05161415170d0d0a170c16060d0a161a19140717181a181606150f171616160818060f1815170a15131908071a1618090905080a0b16150d17131a1a1615161617020a161812121204191a1a1a0f130d110c0a09150f0c0e170416060f17170b0c160d0618151817121a07170e1218121a17160b150d170d151a1713070915170b0f08171a1a16160e091719180f17151717180f030e150a161a15140c160812191a19040e170f0f19170c1714110714,
  0x1605190f151516171515161919120617151a111816130d0b1416130a08041719170b13111716050e0e171a181219081416150d1a160716081917110c19171617190b180a140d120a131916191814110b191a140a171116170d15040c1516141a08070c090e13081a0b11170c00171417170b090b1319170d16040f180c0b1716181a1a1a170f170e1916050d1919140e170a161813170e17181a0a0819160c1519150c1519141117150c0e1a0b1a1816070b171714161409150c17160b0c0f171a091716151a1912150d18171319181a16171514150d15051914141715131812150d1a09031718171716181718150b0f130d19191a04130a190d130b181717161415150f0a0a070e0e1611160b1609091a1508181705130b0f05170c0b140a170f0a060f1908090e1308081914040b1911171712161605191517050f16081117191616191219141515190a0917140f120b151214171917141519121a161917150b190b111919140b181a18180f0f0517181506181616071916040717151a091a1a0f061a0c1616121a04180613110c160d161618160f15131a1705140a0c1209161215191416130a171909171a15070d1805191417160c0b130f151418191118190816080c0419161a0a0e1a0f1916190b16051416161614141a17040416160d17121a1418161706170a161a191a110b16150d181817160e191a150d160f0c16,
  0xd041511151919170b0312051815091402140e001808011919031a17120d161116131608121412150b1915090d1a160d19160d1704151601020a03181504160f04050e18170806090f170c16150d0a0902070719091306120f05140e14020b081a0817130b17160a170808081717150c060716171a07141507081615161617151917150c161413140e06181915091817151a14180e15190e1a170414160e181909050d06090d170a0d130616160601071815071a0d17170403150b15190b08110f19191a1600191314151a14190a061204170d181a150d0b110e17151a0e0f18130d1a0b0512161716070d16021414081a141406150e03051607161615110d171712040909131617050c05190a0c1601060c0d110f081919071608161916170c05040e1911150e0e19061a16180c181906160a18040f040c150607150512190f0f160907170d030108160911140317180905020a070d120e071409161606191912030e0614160601071a150d190504181900081a17190d0e171717171a170d09020b15090e1616081613111419080116080b1307171a1708031313160b0f160d03151419160217081503181a091716161a081a0b18150b00130f1617061512080f041a17190909120212120b191706131616121a0617161617060a191619091616041817041700051a1908170a1a0e14071619191802191615151711090d1617,
  0x150817171709170b0e19160d15070916131217141a0f0e170c190b0a0b1a17010b160c06180c110d0d171707181a00160417170017171306010d06190806140e0b0b1a0b161a16170c0417061616161a140607090209070d04190f0a171315151a151113060c05161716121406150213181a07161615161500060e171a170101191719090c1a0c0e18130f0718190f1705041211161a17010f17080f0f020d1611080f010b0a1609050d1a171a17081a0d120f11090e0519171717181717171605061619020905010a1a161a170c08131511171714051612040711171716161804060e171308140f090d181815090a0e1517050a0a0d18160917070617160d181217180c130b1413190d0201061704150817170702170117020f17140d070a110811140e151608170f0d0f161a010616160f13190e161815160d0c041a1612050b1a180b031614161615081716160d140405160a1316120704171713171416161911161216170b001a13070f1802150b180e19070d0c140c191611050a031704050512050d08130c0d0f04131415010411160d1700151314011a130f0a1416191107130a19160b1706170d1a1204130d1a0d17150b1707130c1a09130804181719170e19041600141606070d13171106160508170f01171a110606190c0f0b0c1a070e1603121714021a0c01160a011709171a0d070f19190715051a14160618,
  0x171305180a17190907121718171406191604091a0b1119140d19060e17170e171a0b160a0e0701130c1717161615041715080b1a0e13140a181a1512150601161714171a170d0216071a1506070e0e0f0404171503120e010c08151713140b1a171117051416190a1519040a1507021705151514050a1812191617191611000c180b180c0e1719151a0015091a0c0d0d170e15191703050116160505131a0d171312150d13080c0a03090e150f16091817131716170a140519110a0917080e171a0c0a190d0911180e191615060403160f150518011515191413090d160f0e190219161416070a1719191305160903190d1a0a180d130b061a1a0c161a04111a18070a1615000e180e161811040d11160d0c0b1a1713031717161a0a0016151615151705061619040017130e15051711181217190708121a170703050a06170f000c030d160d180b030f1516060a191a161618171612070417111a0c11130c1a17191a0e0000161605051807071a03191917131816190c0d1a1a16181309170806140c070a17180c15161a150d160e111909051503170e12071a150e0c1a1616190b080d0b11010b17110d0616051716170b191a0517161a03040713181218010f12050d171a160917071800170f150b060c1811050b05041405040c170e0d120617180c1719050a0b1916061813151919071712021501121517180a03110601,
  0x6050a1603150616080e1a17141200190d161316180803081a171a050e1a19170e13121411050b0e0b151a19160308071a1115161a010e15191a15141a0c0913060a0b160d1216161717170817160f180d0f0216030f1906151706190b1a1712030819190f1708011a071a16041906090916091a151714060f081616080518130a151708160916170e09170c09171612120e16171509090a17060807190f191713031a191407160e110d161a1a19150c16161717180a1915000a0f13071916161a0a190b020a1709150408091914180b0b160a0f0d150317120a081617040f1a04151612190919040c0d1a1711161317081a17051419180d1a0015170e05040f17110c160616180a1915050e1617151a1a06160d0c030e171619161515121617041a151907140c0d18171719160307141a17150a16130d04090408160f15150e1a1a16171612010f111116160a0e180b1a03140e1319130015170f05010315190f0b1916191919040417051508171915171512151607170e190d171214040a0f0f0813110719180a110e1616051312040b1616141a04151701170417011a18090e120c09151700130d02051a1507161616161709051a170a0c171a0a0c160b1117151414060d0217190b0f0a08041512131503140617131617120d0d04031915171a0f120516160d0213171a130804171a171816161a160e161a1806170d1713,
  0x1a16170e171917191609140e0a07010a130b121516191605171907150c17160509091816180f121715170c1714190e131a17170b0b110a1917050e0d190b0e1704141916171a0a0d0119170b0a0d16120a1718190d090f0e0809081515120819181906160d0c0d0809080f0c011707170d120d1818110a0119190c16140811121913190f160416121a0405190515161817150c150f1318141a1707041a1a17160e130e0c0b160c180f0f1a161517111a171204131a0f0a05171a131108130a1316080f130514160d0d0b0e18130514190f120619180c0f080b011a0f16131915070a140d190e171617091a170a010e161211171a1a1a0e1617050d0d0412140f121617131608191204171811190f18180b1618190e03171a19170a111807180e0417171617191511170c15141a161519131605180a15160b1909050f07170f0f130d1a160a08060e1916081a160207090616170b18171607170106150f17120811141a0f14120a081915180503190a0e0e0c0819020d171918171713150d1416060919090a160c080e140919190e18160b031918031a111119170e1819040d0e0d04070d17060b0815191516130c1718090b081108011616151411180d161213061a0c00191a0e130017060d1609160e0b0a1716171a0b0916160908171a0c1704160b09171a16121a0e0e151815140f18041617071619151a19180817081808,
  0x1617170e17151717110d1518080c17171717160c0d0b161316141213181a191a050a1917090816090e021a0b1a0a040806161a110a19150117020f13190d071a06020215081a0d0d1419031705110e041616170a03160e17161417190c19171619191a090f1616010f121a1819050d17140b171806071316071a130f0d0b0a1418071513160717141a1313171514001a170a0c16171712151a0913171a0b1612000b1717150f0a0917041a051717071a161717131316151916161213190e150909070312060616161a07180e051a160415071315160a090e17191716081703120212091a0b130e08091908151116160e1717111815151415191512131a160a0c1a151a180416171817160f1a160d1717140e0707171316060b0f13140a1716181a060f060717060d0d070d13181709160c1603170e15151a17010b1414160a07150d0d17171a16171617160d02141508131a171618040a12171606051409120408150917161a17091a02050b160405180e1408151501141715160d13170717140a1219060c051809030f0d0f18020518171517150614130a0119040e090c130e15120d1a170c0f170d06171712190f15161617170f1a170616090b151a190915160f1517160f1414150617170e0618170f0b170d161a07130b0d1317091a1618010909160405050a0f1a0916170d0419170a04081a19170c0b14080a070d1518,
  0x19191a18060d0e11170815041a010f1415160d0e17081714181207041617180711161311160f120f17090f181117040e0614171a17071114010a0204181519170217191804120918161915190e1517120b0b121705141714121616150f191116060913080a0f110b1316170f0a15181619171913060f1909150502120f170e1817171708161616150d0f07050413090e0e0614000a131614080a0d0b161a0c180d0409130f09051a160f1514181a180c141406051817010b1606161a0d111605161417180a1a050516170d17090f170906150604060516111a19170b0d160e1519161a14071616141817060c0d1607161a0f171a170f0705060d0c0d171618171811190e150d16180b1a0f1a0200041a0a170c0d14070a190b19130618161315130818081416171211111409170f111a09170d040a191717160c15171915111a090c0d120b08190d0e1a160b17171912170a05080512091507171a0d0d08180617160e0e06040d01191a0e09031a160c150f0405171717130b1512171a1a181a1706030d1504170105141619110f0e1519140a1a06110c0e081a171714041715041715170516160519041417170c1815160f140b171a13161915061709131518081606141607181119071119191704000d0612181a0f11170116130c14171913141a161407070c04170618150c15090e13151915040917150805130a1407020f,
  0xd150b1705091904180e0f170e161715131a0b190917170f17091216170a180f160b160a01131318190f0c1418090c051a08150a02110a0814150f19030c0f16091716150e1a1612171215061506021a191405130016161a180709111a0f0916071a0d060b19180c1805020817050d170c1619170e19170b15060919151609180e17161a1716131815171a07030a16171516090e1615180c091715170a1713161a190f0a1914171611191709181602160d0a0f0b16160b16180f0e1519151612060a0f1719040a01151603170f0f161a170a0a0f0a1903171917131617161915131a191316190a0a091318181408160d1301111314161415171a1706181a140a0a1102181616180d0b1604001a1705091a151812061a011a16090e140f0e171a0a171a09110e0c1317080d1a0c060f1707141917171a1811170505181511161a091416190d041918080b0e1a0616170d0a0c0d161313171717091617110318120d080c0f0708160d161605160f04150b1a0e17171119161a0e030c1705080a111207141a1717090e170a130516160c17080d08170b1717131908060d0915161217121714071913000416041115090f1a150c170b0b0819160e170f0f18170c171a07140b1414110c150f18170f090c18170b120b09090d071504141618041615180e151a19150c09161212180705181616161a181516160c111a18111a040c0c,
  0x170e05110a1a16090917151a05071714170c09150e0f180e15031714081619191415120d1216120d0e0c0f1602170e17081418110f160b16081a17041507181818161a18081705040917171614170616161a12160f170c17171607170d111916171704160b0a061a0b0405151103170f17171718170c1817061315061a17130604171411160514151a1506151511170b0516090d161419150d1704160b0614130e1906080d0f1608161a1a0d160f110f151517181a0d01120e16061607060e1719140b080a1613181a1706090e13181a07070d160808150f17160a160d1417190e06190a1611170a1817060e050a180a1a0819191717060a09190a1705050d171616070c0f1517110313080e0a1517150e1418090a0219191419170d01080a080e170d1516161617151a161316071215181316171606090b181608120312081a1314041a0a160d17191515080719170d0917170513170e1408170615031514190f0a091a160d0e161105151813150719160718051516161a19150917021a17150612181417191711191318191112061715011312171917160d1506130e04081a151514170f1918160e19131503151817180f170f1815160b0b0a051714090d1319091700160f19081907161707130f180f1616181619160704191a170f0e0d141a1617110f190d0e06190817091719131a1305170d0e0e16060616090916070f,
  0x121a071103041715011208160a0c151717171814161a190717150f1413160b1716141616190b1209090c181915060c041714171a1219151719040716080d030f04151716161a121917170c0817070e1a17050b0103090b00050e0b0c1a1711141a150b0e160d141a1a140808111316160d17170a1a0218171903131a181a0a140515160d1401180f19141a1518160b170e091314040c160c110b1712150f11041a1706110e0f1817191717170814080817160d071314001a0817120c0f161315050b0716190e041617161a0817191516170a0e0a161714091707061918111713070e1809181a110d161a111202170e08171308190f0b0f0a19000e081716071a070d1905161713161a1706151717161812171707170a1714070f120d17131711071717011616120d151611181a1507051809051817151806191408151a04161717191606021914160d1a0b180d0c1917170d0b0e07170b1a171603151719180d0417151913160c1a171712160619170a130b190c050c0d0c190d18140f04030e14160716070a02051513171604081511111517091708191918160f1708150a170c08171709161116171104191513051308110517160d19171a110f081104190816141119041606040d090e1a0713190f15060d0c060f141119071614171a141503140f1616170f060f030918071a181117171917031216170b19090617190d0c,
  0x9151a09191a1918040f17171519171815090b15160c18130916160517161716171a0a1a0e1714171614090a0e051817080f15150106111907070e160e0e180419161a171408091916040616180b160e091714160515131313170a141517061519071713160d00071617161616191807160e1a0d05171905030e17190913170a15131517061105080f0e121a0c0f00161612081a0f0e1911181a1617140c171a0a09190a1811160c070e170b16141817190d041a061619191a0e0f14190d11011a0d0912111a16171616181a141a191a0f060b1a1715171619151806160b17170e16120514170d0a17171a18180e171208160d11150c1406170c180d0b1a0a0c181419050504080914160405050d180f17151316051619170b14060916111615160814150519121716071716171500111614161904160c0e1606170804141418161316041515060b13140c09110b160d160a17171515161617160a1607130b16171a1416180d040816161617161905181a14170504040d171a1707170717161818140c171617170b16170c04131615150e15051416191617080f0417080e0c0e0c1117141603190e0e0e071a1a1717171a081718170e1716151a0814041317110504071a171708001a0e070a031915190a141516070c090d11150611110c190e1a0d150c131405170f130405160e060f16081a141402150a131a0f1a0e16010e,
  0xe0b18111519131119161617020e170e191517191705071714190e1516170a09040f16141707041a1513140e180b17051716171704140501181616171817171a160a04191611160c151a161a190e17110e16151709171617161616150b170e19171519040e020b160d1911171a04151613150601130c0a1717190c1712141817161619130417170d1512061708170b0d0613160d15151319180d0b121a0c141813161a19160b0c0916141817191716140a1715161113040f171112140e1917160d08170c160b0c141707080b0507170a0b17170d151916190a16131a030e081519160b0f051a1616110b1a161314070809040c13180f161a1719080f1916171a191717170e041609160a16151716170c17140716160b111a15161a180813181715060f191715121718111a17171915161317060f17160d1619170c061817050b17131616191a19130e091717180d0f08190a0b160d161307020b0f061819081918071a110819190c17161714091517080a1617130a0f00150714170915090a141217161319111604141911181a170d0c04130f09171916171517070a171717190c090c0d170816171116160716161619161618171515121a111a1a0a151213121a070d09110a081616050a1a171607170d0a0a0f0716090d0b161817151617120a171a0d161605151706170d07040d0411141a1a151719160a0411061711130c,
  0x1417020b1908160b06140a0c031217161416151818130817161611180b05111a0917080a1406191a0e170c0a12060412040e170f1211150f080c110e190b140f18150d170b14110a1a190b170f0d160814141217170a180711110a0c171a190f17151a16181a121714081808180a0816180c150e180c1917071a0c15131617151a0519110a0c1315181906181a0e0d180f1a08151415190f190b0c171617180e031715161805181405031a180d07170c0c0f17170c130a0e1a110b1a18110f09061719181700050d090b0c0918170517170f02180b0d061512161a1716040a14160517150b0b0b160b0f02070616031612160a19181716161513151511150d121717070c05190b131708161919151516080e0d0e1316080417151606140f121a16060a1a15050c170f161715151605080d171805180513060b1618090702171a0b1607140f1603061305161713130c181a05060c1719070f12080a171706160b0d1416170a1a1708061715160a170b0c170a171706170019171215130608140a0107141607150e18071318151417081305110905151515161a1a161a19150716150c160b1606130e151518161715171617121a161a0b0817171115190c0a040c151a160b17090e121507181318170a190914170104010b1715161a150a0417171a1a170c03140406190b050c0a17050a0e151909140e16161a0a1715060d1518,
  0xf0518110a1a060f080b0918061615180c0b151716080407150317160b0c190e160b11190c190f0b1106150f160d060a180d0b15170a0d1516190d19160c1211040c02140a121616171a040e0e1616131717180a160809040d171114091a17110e160607071216161a171a0819170a1a070d0a191417141a160417131705180f05050b1a17171915170806161717161107050e130a160a170605070c1915160c1307160a130d111105170d12181a130e0a0f0d1a1a0e1707170b0b0e161117161a0f041604061617190b090f13190f0d150a16140c0a15091616160c130f1805140a15150b1a190a09121812171214111516051a0f061714071706081a120f141408151706171609061715171616181716171218150d1216181115180b04151407140f151416050d111a121605191508181713151616160f140805161511191a18160a0a071918170f141a1a01110a131616161a151a170b170a1a190d15170b171717190613090d1a151a0d0409040a050d140c1a140d080a07041707161509050b130c16131717140d151a0713151a0b151607071317141816040f0a030e0d17190f19190c0b160e040c0c0a041308150a19120614171a1705160f1411170e13151718041306081411091a130c031a160d15180708171719170d09040f161319171a1a111709061414040e171a171513040d17171218191519150a0b161616,
  0x131a051a150e0e11090e0418110a0216171a09190b0d190716170b1818170b161708140a040f05161916081213151506160c16170409140b14031a16071118140607181a160d17181606161717170b16190e16071811090719030f151519121a190e0f0c1711071415190e17140617150c0806161613171516021704051700180413170e140e15041a0f1a0a1817190f170c161917170e141417061a130b171816190a17161512151616061615081617140817051809160817170c0507130b1406170a0d16161705110f0318061612191a070f1a080e1615171717170f170917151218170b170417111917040f0c071a1a0e19151a161309081918060b1918060c0f0e1405171707141a18161706111a17170f090e150b170f161308161718170c0c15090c0d09001619041907191708090f180d140717050a19161917150b16131a0d1917190a160e0e1308180e09170d171713070b16160c0c1813110c150a011a130c111719160d15160b07190d0018160a0d160c1912171a020d161217181a071a0f0912170b0f150c12170c1618121a060918171617190a03090815151a0d17141a0c0e051513060d0d15160405150a0611170f011918160d0f080e1606071616110e090b1715160d0d130614170213160b160f090a160e141a1616190f0f120509181516161a1708160c0908160a1404080d0c13150619140d14190f17,
  0x14050b051514150913140917151401111a090e0117160f0c15120f1417070a050415081403070516180a17071713170c170e0f05040d14191614180a180716130405191a11130a1716081a0c171506121916130b051a17160e040b0a150d17161a191504160f07160b190b0c16130617050f1219160618150b16161118151608191a17110f0c050f15150d1718190915070a0818150e160a081a1514080f07090f1a1a0b190f151a0c140e171807060f151506110e161904191712180609170a0609070c060f17171a1a040e17170e170704130d16080d0c1a1306110f16121a0c05160f1806081707190e1115170207160c05041819121217070d151a1416170507140519171719131708081913140b191517180b16151717090512171a111804080d16180c190f0813030c1715070c121208070e15130b1604171114080a0508031108170a0d07061a171a191517121a17130807121117070f09080d131817031a1a111508191612190916050a160b0a0e1712050314190e160d08171a170a16130308170f04090f0c091a0609090c080f1213151517161a120d171103170d1a191516131613161614131614091401141619180316051317150b170d0a0c0c06170f190b0d180f161a16120e110b1715050c17140517111606161516170b150117071214060f08020b0d0f1317090805150617161a170c0619081717150616,
  0x1a0c061a0414110e181704160f1206160816180e1319180c0a09060d0c080f171807110e1719111818161a08141a0e0719160d0604171805130617141608161619171a12161a11180d051816171716130f0f0a1a0b0e1907161a070b160f13190e1a13160d1615040619161708170917171717060819190607160e17160c0e1516111511161909041708161a16151718021a16090f0c16130b0f1605081618160c1715171914141314160606060b070f150a091a0c13121517170e091716151719190f150b0f1515000f151117050e06140f16181617120f150a0e13130f1707040e18170b1112050b15181117011816170b081916170f050b07121318070a0d16150f16171519170a140b08050d13120f1a0913161717191a13170d1802111808161606120a17170b0b1309070702180c09080b02161517120603190f15161313080918171406131a0f0a17051915160c150c131506160613091a16140d17171616161319190c17130616160e0a0a171a0f0c190e0b0d071a0c16170e17131a181516110f080516110d18160c0e090e040c07121805051619130f1716140d12191917150f0c050c0d141714071a06191314130e170a181919081a15171717160d15151608111908160d08130704170f0809170b1714151a17050f160b1a090804141a0b091104041a0d1a15191719170d0f19181817161615051816070a0605,
  0x181a1918170416160e0d160d191715170e071817170f16130b170d1616160b14071a1919180712181616160d170c1814170c150d140714041517141606141915061716120a0914081719170e0d1715150e0a13170e0d170f1616161a18150d15170616141706141406121618171506141417030a0e0a171a0f090316060302071805081614170d141406130a0d160d15150715151a17131618170f1a151714150f16191907161113171a14130916070c1a15170d1716160f1512151717071704160e1811110e1912160d121a0517080f1a17081a17141311041617160b13160c060c110b08060f1717160c180d1a060a130f130a0f030e1a0b070e070c0e171a1a1a11160f1518061a0b130816160618190d181814140b190817171818170a150816130e0b0405091919171a060d171a090b16181813170e11161709060c12171513081705130d0a0e0f1512161a0f12070b0c080f11160416090315051a16171817180608061714151715141516080a0e170b1316170b0d17031111160a04041711161a0919161811190a1a19130c1117080b0f0f11160e181a0e170a0c1611190817130419041a14070e1a1817040d0e060d161a13160f1616070b19190e18131a051604171617150b1318071418150a0e08151a15181719011614171611131a13041716070b05180b1617050e1608140f14041a161817171914150d161100,
  0x90c1616130b16160e0e171411120419170b1815080b140c180b1a17191a120918190f16131713160f170b190a0e0d16170b170b170a0607171a1214170d1916061217130e1a140b0705061719170e1a0409160b0c16091a17190e0a1819110a1a0514151817081a0b19120c150415170a040f191a130a0b190618161707170a1a17160a161a0816121317091a05041217120917160a091605160f17170d0818061416041605161509030716181717170a1416151a16171a1704130a160c040a1416181a16151815090d08130a161912141a171a17170e16131518131717120f150c0d170b0b17150f1608041515091a0f1715160d13171a1a1616131a190408181a1205090c0e17111912170b161714150c17190f1515170b1716191811151615111416040f191211161a1a131508121a02170b170f090b15191618170719171a1917171209061811151316190e190f0d060817181519161509160b0a0d161115170a1a1509191608061a0b0d040e16110c19190e190116170618160712160f1816181a0a16151312120f1a14151116170d0d160d0d12191a19111a1703170b110b060f17090a09150f140f09041716140a0c15130914131408131407080c1317121816140f160d1607130e061a0c160c0f17110f1a17171417141a161715071a1615120b09171615191816161314050d170d1a161917160608180e02191708,
  0x160c0a140d1616040e19131a0c1a190a191a110c09060a12151609161709171604170e11160711041219051917160919060a190b1a1217161806070c080c0f0a040f0817190d0f19161a130f0f1917080c16120916090306061a151316170d0f03090a15170903071a1208040c04150a130f16191317191a190f16141a0513150e0b170c111a1306191612160e0b1714141615180a1a130a13130b19190f1317060b1a161717161312081a0b1916170c0b03160f060c161a0b1a081a18160617190f1709080d151817151616170b1517170616160d12110b1a070811170a180e1a0a0e0b16150a0f16131715161a17110d170e13180a0b171a0d11151615160e1907160c160a17170e0b05171219180c17140608050f130b0316130815121614110a0d0419161917111506190d19171a180b0b19131607190d0f0c181817170613171a190d0a17111a05130a190a1808090304161315170e0a190c1911150b18171a110c0e0d160e17171709170e0d1716171a1a0b140a161a141519171317040c171918081319090f1a08171a0c121711130f0f18170709171a0c17111a17170a0a1714020f161a0416180407150a080511140817151417151616161417120d16150a190c0e131719160a1a170d0c160a150d18151719160b17171716041915171a0d0f01190b120c110e061617170e0e131718170c150e0b08161615160313,
  0x50f0f17191507180217161a171604180c07171817160614190f130b160a1909060f0c111906130d12191a180e16160a17161515080c1819110616081616170c0617171608060515161604050a161616090f1807181903110919161a15041316051a17080d170e0917170d18160d0c0a191309161507181615131818171a150a0617190f160d130e190b0a151516110a0a130d0d0d070e011a0e16170813191716140b0d1706061211151a140e0f040918081a131a1309140c15170419111515020d160e0e150d18160b161a14170e16041a16170406091117151713181a191a17160c1a0b1a060a160912160b0418130e16051915021917170c0415170718140414060a071919151416120902091718051409141709131907091716000a110a08160b14060a191114170e08050c091913090c1418111612161a05131613190f1905171a0615170c0e05151a181a180b120b1618050b0d0f04190d0b09061211120b1a1316061309161616051a0516181908020d1a150306170615081a0c0609160e0c17160d0c111a0e0919171605080e17091115171411171617160c170a1606130f0d1617121808151614140817161314080f1611160d191713180e1117171506150c190f171717160f090d160d1a05071616090717150e160616181a09170c1a121a07091519060e16140a17181a160b18161a0d08081604180716071712,
  0x14050a1617140904110d02051a050f1a0c0f1316181704160b1704170e160d0418141606170516041504160b17160418061717151417171702171a081816041a0b0518170b00140a0a190d1618130c080713081507111314130b0d14170c1715170e17160d1618131716170f15131918141606151a161809191705071404171a181316160c170417141417181a161718070e091a080d0d0f06111512170a07170a170819050c16161707151a1416041a0b17171a15150812151a17181a1317170b171711040a160d131716080719131617171814151707120714150b0d140813040e160d171608150b0b0915190d11041604110e1502080809160f06190d0a170d0715080613091816160b1a1a1718121a1616050b160919170a150917040e180f061a130517050d1209181216150612160b0505171611170a14060c160c1917161417010a16040d1617181a0519180e0f030e1616140f15160e110a1817171a171a080b0d16170d151508151a1a0a08170c17190a1717191317060d18141115130f14171719071516141a17010a190d040b190f170a151701150b170b07090c13190d160c16180802080d04180e171a1415160904141717160e17160c0c091619130d180c0f190d09160f0d161319161714170b0c130b150b171a161a06161716171a0e02171913180a1a16161917170d1a1817170e18070f00181917190a18,
  0x14111712161514181a080d0b1415121a080e0d19160818080a0e1518191719081417131405091915190511120d1a040b11161517041a150d11150f191616191618161613120f08081509170b0c0f1611171613190f160d1412160c160d15171a05161815171a1714160e0a141a1906180e15150a1a0a161716060b1a0a110e18190d1a05060d190d0f1515171217160e190e1518170f0e0c18001618160f1919171a190503090c1316141a190806081719150d0f1704091713110c0f070c1718190717160111191817160e13051907110a0f0e16180d0f0d060b1405030419150209161107161714180a130416160604060919190c161415081a1606081a04171207161616171415181917190d1919151a1718170b14180601160b0618160815150c17160c0e0f09181717130b17040b11151916040f160d0b19120a15130b1a1a1716171708160e0e1614170617180817060e1a0b0b15151715171a0c16190f0805140c0d19171102170918160b1617151a16160c1a19160b0d170d0e1a111a11151616150e1717180f171a171416161908191a0c190716130509161602160f1316190a0f1112061616141a170e181517151614170804071515140818131418160d111401191609151616181416171a17120f070f150d0e17041617141a17081a0705160b160a0e14091a12180b0614190c180c170915121a16171913170417,
  0xe13130e0b08160e1508130c1a040615191a14190d0e0a1212160f170c040e0f141718090812140512161a170d17041906151a19141a171715170d0c050f1605040b19170e0a16170716170a0c0a0f0d0a1316160e15181a0d19180a1a17171704191617171905050b0e1a070b0c171715121a121707170613191716170b07161704150b151a16141a1617001a170812091a0c0a161514121a110614160e15180f171706030f13140c120e170d0b040c1915160e1817180f16170618160c1716060b0a0d161916131a161413060814140604171a0d17180e1401141517050915171a1a1516170a090c110e07111a1519141a161716040c1a091a0e0d12041706180416180711051509140c061a131716170c180f0b0c181a13091704160e1617040c140c15170416180c151a041a181a171319090717121307090e170c1515110717170605161907080b150e06151911050d06150411190614161505140e0b1919191a0b161517041519181617191517171615060c19111913191517170c141809160a061917190e0f1a0a16191618161417120f0f0a1706181615140f1a16080f16171417191914160b0d08090e0707161517110b0b0e1213161a0b1805171405050c16171717190c0e06081604170e1604091a170b19141a0d170a0719170c0a17171a0119151516161a0c0719081717061a0c16160d120c1617181a170a15,
  0x121117181415041416130a19160e16090f170a150e0514151511040b14151819170b090c1919171209090c0a060e1718160d0d051714040518081518190a1513181419190a0819041a0f061207170f171517061914170a1308171314080716170b120b1616190f140a161814180a150f0f17161408171916061a151611080e161a0a17180d1506161a060716180e171a191a15181705130608091517150d161507061511050f0e0a170815190f160c13140e1918151513081a041616151315160c0418130f0d0809171513140f0119110b0c140d170215110f15171817170a1716170d0f0f09081505061812181116081a171912151718111706120f051714170a19181407041909060f0b07111a0f11171715190e0b12081317171208170a0803160c0916170e160c0a0a1508190e0f180f0515040c130b18171513091615180f13160c081704081a171517180e171a1a13161516190a0b161a18041a1217170f131116171a1212191a1311130c14071415061a15171516040f170717130c14151a09061715060f16171a06150f180f110a17141419150a170c041a1309141a16090e0a130c120e0c1617080a1a0f0c1a141a061a13050c19151106171605160e0c0416120f160f170817170c070b111a050a160516180f170c161512110f19040711150c1a170e05171815081609161707170d170b19171608131406110718,
  0x6161716070b130e160d0a181a1a09121a170b1914050609110b15171a1219140f17141506051317171917131717170b171616160d0e17060d160e160c041612060e17120e140d04041606081715150b141a0b161508041617160b14171414170c150f09110c160a07041815181717080d1317161a0e13171817110f121204170c0f1511160f170f09130218181911160b070e1516070709161717171715140e04190605170a050f170416160a08151a07080d13171516190e061615170d1316161412141613040d15171416160219080704160e0417180e08151719160b161115070f161416190c0607090814120a17150f151715170717150b17160d0e071616070b18191a0c081a15151a19190419060d1908051415191a151a15191714181415110e0712160a19171709121a0e0b09171617130715141717080e0e0e0b0b19070716020c1917190b16120617150b0a1a16080f1a071a04150b051805170d1915070c160215171a1a061a1a1a17181514161516070a0f190c1114161a0c140412161a1306170e1915110c151205181508171a16191719090b0d04110c0a0616161706071618170b170909171918090916190d17170f0b11111a18060d16110c1219190c1519130a15090d140501170614161a171217161614181618161717160b180514191616161a1307131a0d0b0d0b16161506140f0716160e16151712,
  0x8030612061a17171817180b1a0e0f17060913081a15091a190f0d181616190c171916160a0f05181808160b1a16170a180f140107171201141a04130716150a19161a150a170916161a181616190c0f0d1511171608191713170409181a1716040918060419181718030417191917180a04161717131406161707181611070b151319160f0117081a14170f1a15171a0b0e150e09160d1718190405130f181917070a1917140f0806151a18161217171717040e16160f1716160e161117170f13191709160c170b160e0a1a111515151604170a0c1413090f131705141317121319150c170809090c15061319160e041a1a161516081316160616110a0418131805161416071717131a08171717130f091617180c0f1916030a1713081a0f171a08081a0e06170f0c051a141a1617170e0f1616081a170e191a05150a0217040b171315171714170a150d1a1716071a1917170e1511160a071a16061a15160e17060b12060e1707190816171104161819151606170e0f190c1a06140e190b131605061a0c0e181706130d191a151819041119050617120e081304171a17190d1408141611031817191609171711181a1704181a0e17140b1a08140c0908120a0809171809160d0c16060e1713071119091718091a1a131117091415111918160914130608170d151a0614050a05170a19131608170a130c081a180a0d170d18,
  0x18071a160b0d14081517161a171619161208190a14191206160416161a1a18170417151a0117040818130d110b050717150a190d03190e0b130a11090813051a060819120e0d190d170e0616151a0d1a0d0f160e170d1313120e1a040a120f091a1117061204070f1719170b0409171a1407161a130c130c140f171611030518070615170d15161117110a0d0817090f081316140a1215121415160e1a06141817080819190b0e170f1706161a07131919081516161a141718060b16181919161908171916161709111618171619190c0b171709171200170a1a0d071713170517170708061516160a0f0c0f16151508061612091617161a1a050c1918161216181519180815190608170d141608121704040a0918050d091515160f16070a0d181417190703190e0b110909071718160617071803110b1a150c040b140d0c06161716171106051717170d1a04150c1619121209181213081817110a0c1208181517140b08191617171616110719050e190e1a161a17191a1602161a181a0c17170d17160c17150818081717190c0117191716060a190c0b151a1116191a180913040f0519160c0d161718170f160619170b0e0a1a1a120f151a08181719160a0f0b041717190601171a181a071916090c0b08171716170f071a1407140a191519070e0c02151607181a0a16160c1619141616150a0417170b17020a1a110413,
  0xd1414080916061318171a1718070f181712171717150b16131315131417190f120f12130d05080d07171a17161a06130417170914171804180e0d141917161617050211170d15141317180a17160d0c080f05070917180d191a0a0f160b0e171805170e181a161417141804180c191a070f0d1618190a04180e04190b141615190b11140a1609161509161812040d09170c0f15180c191208190b170b171719160611161417161201161a0d19171705160a060f040c0f171507170e18171617040c12170d0816120c19160d181315040f14131a150b0f0908160b0913040e151a170e0b051a0f17020717041905151717030313141611090714060b0c131618090c1618170b151508080c1906130e0005160d07160916170b17160e080a1716070608170d150a0b17171506071a16161a170c1613121315111317180f0816171a1917180d0b0e121909170c131716151a140d151811181616151a0c1514171711130e0b0f091312160a13171608171913091a010e0c150c0f090c071a1a150f170e120d0e0912150e151407131217130f051611091416161915161a16040d090d04161a150d0c08131714191909151a1413091a0e0d13141a1a17110812150b151216131511171616160d13160c0b0c03090e0d050b0e11160e1518181a191406161414070c160b1a190e17191a19190915171a150d161919080b0914171808,
  0x17161a0b171116180e0e1718141608171616171613170419130517111a16181a1716110c0c0f1117170618071a090a06150f181a170e18160a0e170c071517171a08060c041502171617170e0f1518080b17170d031a1916051a040c0f0a0e0906151a160f020c17070e1a151a1218060e1617181a080f1a0e0b16160a11181513161a0f1619190e1516061715150916171417131a1a0d131713130b170f0c130619161615090a171917030e17111409140f160b160d0b0a191a0a1119130d181a19020916170a191a13151816151804190f1817150f0f0e04140504080d0f040817131a05050f1714171a110b1202160e12081616160715160f16151a1a06170e0d0716060d0c130c17080a190c19180e1618170e171511170c0d170a040718081617111608170d17171116071506161813181418140e0717150a1617081712061617161708181617170e150911170e1a0b0e08171a150f0a1711050013111a170f170b1917181319170c0d1609071a051a120b170318130e0617161215171707170609110a1717011a0d1a150a170d07131117110c1719161506120b171304041a0f0917041913161703071a17171a0d170c1817171916171716140c1719080612151903080e1917060c1a1104150b1416111a07161711120714171a171711161214161617061617071a0a16170e0809090d08151512161309181817140917,
  0x170715150c1a16120f161618190e180b0716171916170b070519081819041511021a170a0f150f180e17181a0f0404161715160a0f17120d12040c0a1404160e160e1906161415161a0c151a161a140b16080b15130c051a16080e08081a161a050e1a17171a130b07170e180a0717071514051307130c04170e0416170a04180b171816150e19160e16170c160a17190e110813140e19081616051a1717051717190a11160e1115081416170815170f0e171a16141319051216081517070f16161918190f0a181615141a15090f1709171215181617090d16191117171609161a0a1608171512140f170e1a0d0e1617151a1a13160f130e081a0e0a0d0d16160d19120905160612140f1705040f0e171a0917050d17151a08171717160f090d16161a15161617170f0513150b14111814051104170e0906151716131a02190c18170e06171116141715130b1816171111050f17090f19151519131617121415160c160a160408140b1316141a0b15190c0818170b04161a0c1a17111612170e151119050411161706160a17150a18171115161a17060c17130e0b18161509050f130715190813091602180f18150413150d0e0d0c170311150a161a16150c0016140819140a14181716131a140f0f181a0717190d16070517171604160c1817111a14140d050b081a0c1a0c13040917110e1a181819140a0f08170b17161809,
  0x80316081717110c17170f1316060f1913160519091a1712190d0d151315161602121916060d18180b16171a0503170417161817170d0d0b0c1407180619171a04051a170e1a19140e170d1a15170f1516141618071907161608181a161909080a0a191717160c121617091319131616090e18160e1711041715151a1716090c19090416081714181719070e1515161506130917141418161a141712140a1517161a1719170a1708170707160817170b1215031a06150416160f120e0e0a0e1504070512190916190807070e1606160e1904120105130d17151606090b170f1419161714160f0a1918170e16171204051a160d170b191417151615160e0d07131a060e1409150f11140e0805191717170e140c040b191811171911150f171606111708120e0b190f18161a0e1717170f0d0316091117090a0b14030c0a16161a1a17181a170a0708061715171917090c070c0a0e1808190a170f15171a13151816031a0b0e08080e0d111a17151717181917051a1719131613191315040c180b0c0b16120b0914151214131818120909151515110405171915121117170517170417161a0c17051a0b15130a17190516160a1817071a1119181509190f130c1715160c150819181919170b0a1612191817131615171a17190712040c17050f1318040d0c1209050a071a070f091217051a16160d0f150d17150804160805170a
]
def c20_g19 : Nat := packTree 5 4096 [
  0x200004d2000000000a20000308000a00ee5b0000b0f00000000e0000000000000000000b000000010c05000204000002eed00000e18300000006000000000200ad0200000bd0001000c000000e0060111000a012006a0000f0000040a030090100e09000000f0000060001000000b1000010040c200020008b0b1000000000ea000400000060f06120100c000001e03000e80ce0000000b0000000000003c00c00000ce00ce000000000000000000001000f00000000000000001000000d011a000010d000800d000000000002000000d00000011b00110090000080b0000000000000100000000000d06c00f01200006008000002c00000000b001400f0006000d00001000c0e0800000000000f100000b00500b00b2d1000030fe0000010d1010000a0ac00800000de0000200f0000000090a2001af0c468000fc0000000000010d000000601200050f000000000c40f02b000c0e010000809010020020006000000009000200c0000609000000000080000f0000500000000000800000000000300a00a000b0030100000d0e0003201b00000b000a0000001010b0303e0000000000001000009040000000000a00000000500000600d00a0000060001000001b0d0900000f02000000001000000081b0000002f00a0022000000d0000000000c400010000b08000000001a000010000000000d000c0f006b006050c00,
  0x1b03000000000000001051000000000000001000f00020000a0000600000010500000e00c0b000001000020004005000d0000000b0048220000e00f10001000000000a1000100020050a1a000000a010000000b000000e0f000000000000000001000b120ae003100003000d000000e0000020002ac000000cf0100000000b1000008000200080000000100000000e0000f0000000002400000005e500000fd0e400000b6a000c05100c0010e4000000000501f080a200100b00000000e6000000e0b00f000000b0002000a00400000e001b000b000100d0050060000000d31000009c000000000000000c00010000000800000000200000000800b00ed00b3000004800c901000a0e003000000050112000008e1e0100d00900000c0000000f2000000b05000004000000910000000009000900140003010b0000000100002300000800000100080001000010000600af050000000021000f0b080e000098a000f0a0000000000006000000000b0c01f0bf0c00000090c00000a0000100000c000000600f00e60000a022100000000000f00000dd000100500150000c061200316eb10004010011a000000300000000a0c002008000000000000008000103001000000003000000d0006010b00010a01a000d000000000c100010000000000000bb000b00a0000d0d69900d000030000b100000100000e00010c90000,
  0xf00c00580000006000000cf10000b00a08b00000000000100000008c0140f12a009000140e003000000e00004e0020b001d000f0000100e0000004000200030000031000600010000a00000001d0000390006005001000d000000000040004000000000c030500000800f10300000800000af1000000060000000004000000000000400000d005000000200000e000002f005000000000000c000ee00000000000100000002000100a00800fea000000f000000060020000100000000030009a000001000100010040000d09000000060f1f0b009000000090001000fb000603010c00c010ee0003000c000000100c00000000b010c0a00000a8080003000030081630000801d10000030000020000005210000000000800800010030ac100bb000000000f8000c0d000e200000000000f100800000300000010030000009e1005400010030000000e0019000000000000d00820b098000000020100d0006060001600381000000000000000d10b01ab000800020006000000000800f000001100004000d00032d200a000004fb0900110200f0000009106000000000000a0000a20900000000910000000d41c406000921200000090000a0000000ff000000002000020009001000080c01e00000002000009000000f062005000b00200000a000004016063000001001f00550000000a00000000000f20010000308e,
  0xc000b000004000024ac0f00e08100000000000aa0d0008000e05000002eb00d000a10d0c0000160f3b000030000000f00002a400010000000002003000d000f20000008000e0d2109000000000000003010c000c00000000b002000009000f01019c1000000b0e0001000410004b00120900100022b010003080d0f0006500000013001001f000000f0000001002000000ef0000cf003000401050602001a000f2000005d009d1000010a000000d0000a000000300000010b0000b0800200010000b000008000000030000000010000b050001340060001d000090c0000ac0000000001a00000000000c000000000000800000b0f1000000000180000210109bb000cb00000ac50d10000061903d00000000000000d000210030000e0000900000a0001000106000000c0006400910010000f003010000080000a0000b00000002e000000001000000200000000f0000000d0000000000040000000a100100000bf080000ec000200100f606000000bb00000000600910000000000000a0004006000000e00000050000080d100100001080200ec0010b600028900fa0b000000110600000000e05300f000000e20000010000050000001b0000f002000600000000000051000a00028000100e0f00000020000000000bb080000f100000800060400000f0f0166a0100000d00000d000000000000000000000000000f490020,
  0x2020000010000000000c00a20b00a000051050e00000b00800000a300300100008105d000000050c0100003000f00000900000002064000000d0400030a1c00000000103000000b1020b0010000e0000069000000006000a00000000020001091e1000c0000020004c003d0000000e0d90000304430060033b0030a00e00a0c00000301010000000052b0000000b0000d300000800000a000000002000930901000b0000000000cba0049d00e000010020000000000005001020009bd0d1000010030000000000000c6fc4000030000e00f000000000000b001000000041d9b306b0001a1ce10020c0f000401000019000000000e100c000d0001ea000a20ec00000e08000d0000002000bc0000000602051a000000000000400a0100800040004e000000b8000b3300000001000e000000f0b000f04000b00003000c010000020000000001b00000101200b1f1602b000000000100e00000000800000000050018000000009e100000e000000000018b8c000006d092502a00008305820000089000002006e002008000030020000000a00000d1000000100000a060000f00309f00080000000b00010000cc108d000d000d0000000010040010400000200002802b100000800f000f90100d0c00000004b0015000000800a000a010000000f03000e0300000000000080000000c0d0500000b00000f41300001c00800a00,
  0x106a0000010000000000000060081000000b60ade0000f0000080000200f0f000000100000080e00000000010000000f0c00f00000000400000a001000d00000b100a0090e900b0050c00003000090adf0600b0000000600006000000006000003000060f004c00010001e0a00080000800000100000010900f00006000000003040000000080000800000000000500b5008000000a00000010b0009840000000f0a001000400000d000ee0200000000b0000000008010001010f00bd500f0a0c106000006000000010100b0000e09000001000100e000f30000004000a0000000c0100000000040100000000000030010020e21000b00000900000e0023b9010f00f2d0000d000000000000a00003000001901100e00095010b1d05100000000000000010e000000000000000000a00300090000108c0e0100000600ef00000000000d000001ec15008000019002003b0a000610c000089000e00b310000000000100d00ed6000000000000000000000e0d09000e0a0000000000000f0000000000a00000000000fa02000000a000000900a0010010000100000d200000a0050d2f0600030008200000b00100900000f000060000000100200e00000c000000a000000f0bf001b00100010001000000000003000b9000c000e33220f01000330900110018080c0002000000100000000000000d00000201000c0c300,
  0xe020d000080030004000ce100000f000d0800b0a00d01b1910008012000b0100a000fb00000000009e00001600000f00010010001660f000c0000d0000080000f0010001005000000000000000b010000009009000602610ce0090090690ad0100000f000000000000000100000000000080e00f0000000110a00bbb8c0000ce000e000020a00800000000c0ce000000a0b000600000008e000c00000f90046000000000300e0609d00c02c00960cb0000000000020000000a036b2b9000010f3a00b300000000000200000000f0e00100000004b04f0f0f900d00000000000015011000201002050000f00033600600000000e103e00f0c010021d000000090009000a000000000f00010ab0040a9604c1900000008009000000020d000000000b0001d10000010101020000010000000010000800050000200f8800f10010000001000104100b00f0012c00000d032001b1000200a0000000009d0000000d000a0001000060c000e10eb0d10000000000000a000200014009000000bd80000000000000000a000000b00000000020f0080000c01800b00300001000980000000e8ce00060d0000000200005080000a0000d000000000a0980000d000110f00060f0d00011000f00e001c000e000a0001000040d00100a1080c6d005800f11000100f0000000000000200000d000090ba200010000100000108100090a80000,
  0x800a000040000000000000040008a0b600000000090000010d00003401009000800000003105000000000c000090d0000000000090900305e000000040030000910000b00000108000400100b00001a0d04a00000000001000e000980900df0400040e0000b90005000010000000a00000000000000b00b010009e0000000000002b0c0132006b000000000001000d00c0000b00fb000ba00900004000060000f100c0c000050000500005000000000410000000a0000e0000209910a0000008000f00000d0000001a02000000c00d0000000000000000000000000000000f000000f0000004006d00a020040c000000100a00000440000d0010010001000000040000100a0000b0bd8000000050000f0a00e00000f000000100580d1d109000e000003000a0e000000a010040ee0005105b060300000000110000010f00000100000d01000010d0000000000000000a020000a0001005e0200b0800000001a200000b009000001000d0f00600080d0000100000000000100c00c40001000000b000000c009000000006c0000000000020d04006d000000000049030000002000f00000000a00006000d0500300090091300000100000d0000000a80e10000000000000000000100b00000800e0000002010000f00000f00011a00014040040000000f04000009000000000000000000e9000f1006000000000000000c003360,
  0xe000c01d0800000602000000000f00000000a1010c000f0000000000000000200000d000000000000400100e000e900000030d000000000000900009f00020021e0a000e0ee0c41000010001000002000f30000000000000000000e00400f000d000000000090d000b000320000e01000000000000cc000000000000060b00000000220000200000000000c00ae0001e03080081000000000091000210f3500000000000100010cca000100001000000900f4001000000009000f100b06008d300003000b00010060060b010000000000000600a00000000000e010300000000f0f0000060b1000055000000ec0f00000c040000c001000050b000000083000005020000000400000800100080c000000004090c100000b6000a0a00000009080f0100000e0000310b02000e001000000000080000000000b000010000000900903008a0f0060c00000083400090003b00b0b0000009a000000001000d0000080000c00000000000e00000010001002000010108f010000000006600009602002000b000000dfb00b00000c00002000000001000a0f00e00000000000100000e0000a1300000000b00d0000e094b000d000000020000000064000000000002000000180b0100bf00a00000000000904d008004003320005000000000900060a010000000000c0b0000001c003e1a38066000d00f000000000101c0000b30810,
  0x900bb01003b00c2e0000089e0050900000000050000000f000000301300f00000d000000000e000000000109b00400000e800001009003000116203eee0100000a006400c00020f01000280030000a0c00000000a0000000000020e50902000020000200000009030000ca405000a40020000005000000000000040090d0000a900b10001c104000008f0e09000f000009000080004000000080000f0090000010000000604000c02000000350040000e0000000000008c01000000091000000050e000040b0020010b000000000000090e0000020f62001000001000c0000000000b90008000000f10000c00008100000200910002000f5d300f0000f0000080b310000200001000002e80000000010000f00000d0000100000030001012000e0000a090000a0100001000000c89000081b0a009002000400c0023030200000000b060000004000a0f0001e00b042001000010bf000000030000000000000f900040d1e000000100000400000e0f00c0000f00fe06c0000000100060000010003000000600f600003000000000800000000e0de1a0000d00000000e00000090000006f1900000003000810008020008000d010000006ac00b002010002108fa00030014c59520000000c3000000c00000f0000e00000600f01001100f00000060000c000b000000000a00000d60090001090000000000000c0aa0204010f000,
  0x100000e002000000001000000000b0c910000001030000a12400000a00c0810120b00035e0000000000085100000000d01000003000020201e00006010400001000109101000e3000801db0406f009f00000000001200040009800e0160000f0000b580100014000000000100000000000000001000000600000000000006bca000dc02b00a0009000a000090000001be0c0000f00c0000a0000040001a0000002010103000060a000000000000000000000a00000d90ae000200000e890c0f90930000000000000d0100e006d0da6800000b06b0000000000000000010ef0f100000000d00f00000000b0000600000010fd10090f000000000000000008000f00000000000000b040d0000008001030001000001b201001000803000000000000000000000000d009020000080e2a00f0000400000008000000208000000100e00000c0009000690e00c0000009000200000000611000b000000900310e01010c0b00100000000a0006000e000000000000fbb00050040009000fd000200000500000000b000000f000000040300140000000f00001000038f01100091e00590000000d4006000a000060c000000890001000d100500f0a000c000f0001f000000002000000000db200b0000000000000010000000000a00000000060f0140010100000080800900f0008000a0000000d2900008c010000000010000e003000,
  0x10010b00110000000838000a400000000008de0ac00000b0021e3820200b09d3000009001100b0008050010000000300d000000495fba0c0000a600000500000000ae010000d000000f000000090002000e500000000c00a00000000004000000998090000030d030008001000000000010c00fca40003010800002010b5000000000c9101000160006000001040e40000800000ff00320003000000009da16000000000900081e0180000200000000b00000008010e00f00100000101100000008000b1080c55200000e00d0da0000f00b0003000000000f000091d000000000000e00030b00801000009000009060f000f000b1100080020000000a000600000050000e00f05000d0100000000880000039b50000000000000500000c090f0000101002009000000100000409d100090000a006200020000000600000000000a000009e100bd010d0001da00b0000a01101008001009e0a100002540f00d6000f9006f0000f00586d000c0006000105003c0000004d110000b000df00cf20000b00e0060000900000030000001000000000d0010300020002800501000000f600000100000000138b90281010000e0d1000005000f000b01002000f0e0001000f1000015f00000600000000e0b0a0000000000000006000000000012000000000f00000000006000d00000000000400028f000000000e0f100000100000000,
  0x600000400006051000100450000f0fe000000000fbf0b008000000002d0a400d058031100b00000c00000000aa000000010000006060c00000e0409000000080000d0083e0000103b00ec00000a0001000000be000e0002e0002000401a00080d000001020000001000030000000b000040000006f100000002a30a000190000a0000000ac00e0000f000002200001b01a01000f0040900600010300b003090619000f0000c0001e0d2000100000000210000000b00080100200801000000000002000000001006000c0302042090000300000000000000d00000100c0000600000000610b0660190000003000f0300100000000010e00090060000e00000a060000000201400000d03600010c0000030b000000d00003101900000000a9000003010f00000000d000009000b0020aa00000100100000e0000d000200000000026c000d000200000002510000d0a0005000d00001b00b0ad00000a000000005b04000090320101000000100b000990000000000090c0099001200800f460200f000c002000000000b0c0050a0120901000006000000c0900000000000300000c0000008000000000000009080a0d004000040000408b8000011000000000b00d430000c0001000de00000f0910000000c9021bb000f0000100010000000090d00003cebff81005ee0b20800900e010010006000000100022000000d000f6ef,
  0xeeeb0e000600000000000004000000000000045d000600800000f03a000f0002c00000000100000000013099000000000000100000f00000b901000f3e90c090960000000000f00400430000060d000000d0000000000d000d00100000400603000000000005f060000d01002090000200a002000000810000001000000e00d0018d000100ca000000000008000c00024f00000010a000000aa060ef0000002100000300001000e000000040000000000026d006000002c00d0000000d000000ea000e0d40601010000000b30db000b000eb0000030060000900a000020000000a000000020d4000a0200000100c0004aa000000100009000c0180001000f000504b0000f040000eb0100100e00d0000000000011009000d090040000500000961000e000100d00d001801000020300000000499f00d810000000e300003006000030000000e00008d00fcc5200000000600020f001600000f6000000c096f000000060a102100000009f00000000d0b0900000010d00000000000000000000b0003000e304000400000a0000000f4a069c090001200000602000d000c0000c00000000a99000000000000060c010c100061000f10b00a0b000001a0a011000000410000000030f0d00090000000100000000e0000b0000000c1d000003a00000800000000303d0000000ac0000000810002000f00d09000000006000040100e,
  0xf0304000003006e0000040001b8000010d00f9008605013000b100a0041000006000000000200000a000000000b00210000100ca000d000001030000e00000000000040000dac40000301000000f00000b06002e080b0b0000100000000000400b00000910200000f00020fb00400015b02010000000d0e40d0090d00e020000b000000040c01000408090b000000000e00004000000c920000000e000000060000cf00000000900001f1c0200a0e0008c00000000000bd50020900a0093000000010003a0e00000a0000cda000000000110300000000b0f1300010000030e00f0a30d2000000600000026100000b00910000d000a00c00038020b003000000040080000060f000010100050000000930040000000eb00f0c00000001100000000d0fb0e06005f686800000100a0030010f0040100000100000100900000f0000000b80050020000003000010000000a5000000b100b00e0a00000000000000000001000020008000080200000000c0001e1100093000000980000d300880000500000000000000030f0d00290b190090006000000b130128000000c0c0009f60000020000000000000000000000000000000000002000eeafd00901b0000000000000000000000100100010b300db00000100098405005e0004000000200001b000600800b00000000903e0000000040000100cb800080e000050,
  0xc000096a00400001d000f0000b0000f01000ba000d00000020003030010009010000000000b0090000003003000002000000000000f0010430000010000000ff0000103002000000c040010100000900000c00010000000a00ae02e000fa000100c40000d0010000ed89000000ca000040000103140105000000000000f0013380000000030a0b00000030000010000f20000000000000000e1842003f00900d02608005d000e00b0a0de0400080f01a000e000000000009000099004001b00000000fb0000000040e5000d0010000004ae00600800d0d0000001c0000a0000000a0000a000000a003002880009003e0100e00e0306000006c0001c00000f00000001000000060e00000c0f0c930000000000000000000000c00000010051000000000000a000000000000cb02d00000000a000000d0000010000e910b010400a050201000000101050000c0600bc00000800201d00000000c00010100f089000100800001e100000090100101600020000b000100f0cb0080f0000000d1001050c06000000100000d00000000200100003004000000e010000006030000000a001100000c00000008098000109000000001000204094a2000000105a00003000000080010000043100300000000000000000000b0200f400c000e06000f000e01f000b0001000060001008800e000c069000000600004000000010001090000,
  0x5021106000d090020010000e000000100a0000000d80000309202b0000000000000020a20010d600000000000000e00000000002100000000000da40000b010001000000000000010000e0c0040000020000004000010100000000001210a116009000000080400000f100300001ec20000a0000000000000e00000b0d009e000a0000000000020001c00c0c00100000090052080008000a00b0020020000000000008938c0f6c000030040008e0d0da00300c000000000000000000030000d000000000000003000d020b00000000800000020c0100000000d0010f0000000104000b0020000100c008002000000000000000d80000c00109000000000002000000000c0000050c0e0000000008d030602000b0009000000d0200a00000000000001000010fa0000000000e0000000000200fc010001b0000c4000000c0cfbd0100800000000001000000040400300000000010000dc00000000880000000000000a000040000000e0000000090000000000053600500000000900030f8000130000f83000000b000000000090a0fe000000000000f00000d000000900b00000900e0000a00001000000000000a3000a0000400005000000000d000e2110d00000002b0d090000400001040000000f00800301000000fcf0000000000d100000003000000000b00b6000289a000a00a60010b00000100080e00000b802000b1,
  0xb000b0001000009b000000b000001000000000900a0000058000000a00000000200dc12101000000d00005d00001000000200000200000400b2000022000000e0c04300a001000041000030000001000000d0006000a090de0008000a00920000001000000000000000090006400009200000000c05010080000000010000e00b0000000041500080000100ce00d1000000000aa0000004000000000505d0008fd0040a4000000000a0005c0000e0000400000200080510008010001000000000000000b3000006a0000d0201000000008e0000000090aad0001004000c00e000000c00000000090a010d10000000e00b0da0009000080e00c020a00010a0d0000f000040900000000a0e0000b90d002000000d10800e0000000000900002c010100f00000000003000000088000010100a0000008004080000000f10b0000000030000000000204090000000000100c0000000000600b01610000000100c0000000000a00005090000000a00a000004ca0010000d00000000000000d00000003c0000f00000f000030091c00000b00100900010000d000900000100000900000d000000000003601000010000000e00000af000000000100200000e000f000000a000f05020000000b00000000b300000000c000e0b010000c20000000000000b060b0001000000000000000b0000c00200000d000a000d000000f000000,
  0x341018fb000000a1d12000b020000000000b006000000000040000501000000000040000000100002330000130a0002e00000e600000000d008000000000000000003010000dd000b008199000080020001fa0001000c20021c00b00d400000000000004000000d0a00c000060f6030000000000000000201100000509e9040009000010d0005064000010a00000042000000b000000010a0b0c00a0100ee300000110c36150000000920000390000000502a0f0000000000000000b0300d0f00000000000000000b0f00000000000000000100f001b0005e22f0090200a000ba00600b00011000d0010e00000010090000c00000000b000c0000080000000000c4030a0000000000000a00010090b00000600010b01000001a00000100000010003b00000f000d00900000000000000000d00000000050f0000000000030009000020f000000060100000000200006300000d0000080b001000000010000000b00000a0000000000000000000008000000000ae600100040050000c100000000e104000010000000c000010010000000c9fc000100009000800006000000100a00800000000e00000f001c0100404000000d00000000000000000900310e00800000f000000000000000000010000000000f000000900e000000026500002000000000c0800c06000c9a000ba00b0050d00d0f00000000000ff000000003000,
  0x40e000000410520000001c05004300000b00aa000000000000000000000000008a40020a00000000000043000000004000000000000f001020100100000520001201680d10000899a0030000ea109030000001c001009040000080600000f00000c0000000b0020e000000d010b13030000b0000000000000800effc01000000000f800020008000f000000000000c00100000dc0000001000420001000a0900020000000000910000ca0e910ede00a000000a0630c0000001100604001000f0000c300e0006f01000101100000050b10b0000002000000b0d00003010001010000e000000100002000000050cc00e500000000f00000032a008020f000000000000000e050000d0d0060600c00b10000003000100001000010500e000000010400000030000ee0000c0d800009000300000000f21005080e00000000000100e1e029b00000000000000b800000f00000000000c000000000000b00004009c0f0100000fe030010000000c00010080006000200030009000010a0000000a60a00000030000000000800000000000ea8000009e00000a0000600005fa0b100000000000000c09e00300000000100000093000000004000209000f1a000010000e000b0800020000000000000001f0010010302400001100b80006003000300000f0bb000000001000000000d0900ed0000200000100300000005001800000000,
  0x80000038000300c11a003000aa000c0ce8650000000000002820000a000300000d38800011001000100000000000040e00009400000000650a8000010000000000f0000000000201000000300010f0000d0000030c1100001a00000004000c04000e0004cd0040c3e00002004000001000000000800008001000000000001d000000060401009f6008e010100000c01001d06f00a8000e0000001000000500a9106000050000000ac0000100490dd00009500c00a60200d000000000000000000a0b000000be005080406000000109080048060810000000000d000100000000b000090000000000400000e00060b00000003a0000000000b10100ce0000a000c00000e0010000e0a0000000c01904000c000600000e050300000c030010000002000300014b8e03b00b0103e601000e11000000000f00e01ba0d00900c00fd00100800a000c00e000002000020f000000000030d000b00000e00000040f0004000000000a000000000c00801b0a00100000c0c00f00000000001100000800013e00001000000e1000000000003000000b002b61b08de00a00a19000060000000000060c0000001001100109010a08000000d00200400500300000a00e010010000890b000000009f000f0160908000000df000b000d0f0b00c000c0000200000010800000ed00000ab020800001000008c00000000101000001000c00800a00,
  0x6a1008000d0b00e004053000080d000d0b000d012980000098b01b08000f020004000a006820881a0000e0020000006000f00e30f006002300100019d000f30000a010009b0b900000000000a000000e0010d3001080800100000a30010e00030000010021000c0030000000c0000e8800f000000000090e0000610041b00a030b5def0f00fc0000c000001400013020001a0eafa00120f0900010040ca000000a10000000e04000000000000000000f3f00be00810000c0010500004bf0000000001000000e0030f001b100000909d030064008e01af00000000000000000e9000e00f000004000501f6100f003d05101000000a00010d000080000b000000005f00a00000e0000d40e41a10000102e000000a000800000003000000020000e00900b00e000c000600010500d0a0009eb98000a0000e0000100010e00a00000000000ce0000000008aa010000000300010600e00000800000000000000006423000000000080260d00301100000100ef0000b00800c090f00000000d0000000f000000c50408010f0000b8d0000003908a1000b090090050200000a0c05e00000000b030a905d6ac0b000c10000000020e60000040000102030920000cff10d10002f000000051000100000010400000000f910010d013000006100000f30000000000000000000d00000000a00008000000000000000000000300,
  0x3c00001c000001d0000d000000000d0a0000000800c2000b00000000b53e0000d601e0080000a000030020000620100010000000100001010000000d505f000df8000000d0e00000ec00020000001000000000000902000a0d3000c0021000000000020000032800000f000000000004000c40000bb0c00000a900e01e001ad9801de00e00300c000a00f00050000a00080010c02c00004f0000200000100000009d420001030000090c91000000000000000000000000100000000b03800e00050006000100000000010000004000000000000003010a0001005c0000000000000a08000140300002001000c00000010dc00011000a05002930d0000a00000002d00d00002a30000000c0000000300000000f00e50000000000503000000090000000910000000e00010020003000000060000000100000210000000be00000000000405040001dd00010b000000000010001e0900000000000b00a00000000c01a000000d0f013000d01000060000060406000a8400d80000130000003020005f000002004e60f000f000000c09100b00080000000900001004080e0090dd000000001000000110000a010020023d080090290f00c0000000000f0d00000001000000000e00000a080030a000000a30aaf80a000310500000a0a010080000010000c000010d00009100100f0000000100000000f900a80000,
  0x80000000000c00000000f3000000a0000500000600901810100000000000002000000001300015000b00001a0000d0ce000030060000f0050000300c0bc0000000c00000550100000000000000000000000000000f010004b0000200090000400000008b0000a1010000b0000000000000a0000c00000100000000001005003d00000cd001000b0000b00659b000c000000f000000003b000000000050f0000000e0c000009000100400000200000f010000c00e00020000001000000300c0109000e00000000000000000dd0009001000036d098006000086000d0a1a0c0000080000008040000d000c0080a090f300010a000000000100000cb0d00009100e0000000000000006200000000d000d0f20e0000c0b00a000608200000004000000009030d0ade20f00000000000e00d00000b0000001001a0002b090001004000050800000000100d0501100f1000080900400a0d20050e100c00000110000000100abb0000000000000000021110d015003010100c00000000004000000000000000120000fc0002800000a0200490c00d00000d0000010000000100030130600003002000000010ca000c0000090c000000202040000000d009000e000d01000000980030010b00000038500000ac00100000f00000f000000600002000460024000040d00000f0e2000004000b40000000f24060400090000000500000049,
  0x106f008003e10001d0a00203fb0c00000000aac0f00010b000000ef60004013000f010100d0a000800c0efe00900f0203000002015000a000030000600000004090000000c0000b001030c0081000b000f00100000000a10ada00001e010e000000090000c0001001000041c0c20000000051400000000000000000000d0000f000000006f0000000000011008000a00000000a0001000f000d0021000010001000000a0600000000000e009002f0900001004b008000900af00d00090003000003000000000100000300001008000800000a0000b000004006032000000000f0101000000000008000f00c0f3000001400000b100e000e0000a10080000000000000108000d0a0000000000000100004000060000000d00010000ad0092010000000000eeb000000000e00020d000fc0f8000480408e1a000000b01900d0000a000d04060c0002000300020060301cb0b09040000000000000d11001201000900c0000090000020010000000010000100000f00100ee00086000000000065091b01000000000000941009100000043000b1000000000000020e000000b00000fa00000a0002000000000004b0ded9fb0005002c000a0000000000210d000a60000e00020004000000090001c00000d80000001000000000d0000000111a00bf0000f00000b0008010c0d00d000000000d000003010800000cbe80030000,
  0x900b00000000000000000000500890a201009000000014000000001a0000000000010000800000a00a0030000000910000001000000000000050690000a00000001000000a0b00f00c4000000a00000c000c19d000000660000000e0000009010010000010e81001e0830a000000a0000000a00000d040100300000c000cc0600090f013000100001d000090026000a0000000080e0000b000000200000001b0010000e0000000000002a51000000000e000002011e0c0052100000800001010050000000001000e09000b001001001400e000d0060005000000d90d0c9902000000000b0800100e0000090d0318000090000000000001f00010100000fdb800003600250050000010000000000d0000000f01020d000009e0f010001000100c00100000000c020000b00400e000008000000e000000000400000000000210100920200300100000200da003090b40000020b03b0000028e00a006801000a0000b00ad0000000c0000e011060000fd00500300ff0000d0000f9200900b9d00000000000a00ff0cba0010000109200002b00800000a00000000c0200000c0100c001e0000000b00000008030f009000a00100e00f0000000f00000002900200f00000030000000f0310030000000010b00000a000000000dbf000000000000000100e0050e000000d001000d80100d9800009001fa002d0000c00a01200000040,
  0x31d00000000000002010a0e0e0600005080e000001f00048e01120d00020000030000000009000008000f0000f01d2016040015d000000e000d000f00901000e2090300a0021000000000000080010200009fd0a0b6000190000b009000f301b0002001d00003ed000e000000000000e0a80000000000000000000500000a00c00a000d000b0a02a00a00c00010000000080000004d003000140100000001e080000001000000000ef000900001b0200000b00009000010100110080000090008f00b200100000000e009000d00000006060000000090f000009100fe000b000000000e00600a103000000600008101000f000006b08d000110000000f0000001000001604c00001015000000b000000000c0000000d01008000000600890011300008d000ad30000000000d000e900a00400110050000002500d000030000100d00000000f000000000000690e01b00010000008000000000000001000900060000030b0010a00210000301000003f0000006005000e0600800e100ca000000000000b000020080010f0003200000b0000008100000000000050f000a000008000102000000000b000000000000ea00000d0235000b000000000e00000009009500800003b000100b100c01f0f0e0000a10000000015000060200100001100000098c8000f00005200900a020001000000d000000200e00b0000d000301d,
  0x2000000000000000000428000001000090030108000000001b010000d0000100f202f0000000580400000001de00214000000000c1500020300016600f2000e0f003e00100000030000000600001100000090b000000e00c008b0040140000f0ac0c00000000100100000b1003200ce800000000000031d0000000c0800060000000000014100000000010e0f10000010d00a0000010000300000d05000110030000000000000000000a8000000000e010000e1001b6000000000680000a000300000c0503030000100d00000009b0200060000000f910000d09000010000611500000d0e0a000600000d000a00130000044000003100080000010010e001020000000e5000000600000500800010000000000000002d200000000900c04d0000040100030e5000300000d00100e00f04e600000000c000031000000000000000000010d000000800000b0f00010000008c000000e000010020000001000190800fc0000000009000000000000005002100000d2000000040d00a00009f0b30e00001000000a0c08000a000d00001a000009800600000400500000000001226060020101003000008010100b00000000600100e0ab004d000500e0000000f6e01100f060420000000e000b2004060000006600100df4cef00000000f00000f00b00ae00260100000001029e0c00008020000000000000010000ba00303,
  0x8130000400000000a00000000490f0f080f000810f0ff20f8e80010000d004000e00000000010000000000c1a0a180300000000000d01c0001400010b0000010000d080000000050000b0005e111e0000002000e00200d00000e0d00000a002800000000a0f400000500d00001030b09004f3000000000d00b20103a01b000ec000000000a000000000000000000b00000000a00fe00000010900b0110000000009000f00f00be000300000000000d00b0000ab000000800090b00000009000000000300ff0300000e0c030000000002530020c0100f0000d001100000000c0000000000000e00109a0f012300003118000003d20000000005a00000e4030100010000c800040400100000900000400100000a0000000106000100000a000000000000000000201d90003000e00006a000ba000060000000fa0060c00d2000000100004000200e000301000000d004c0080000010500f0000000090009b00040000000094000000000010000b10190401000005000000a00a00010090000101000000000000000011b00000011001000a0021030000000000000000010005f00c8008000e0f001000b02000600000d100061000000080800000010a00109f0900006800c100000000100000100000b0b000000004100000000000000000d30a000f00c0b0f80000000b030010ae000000000010050000081010100cd0000000,
  0xb0000b6a0140a0000000030420001010004000000000e0000000000000000000000003006000000c03009000000000010000080f000b00060900000940000000305408000010000f00080009000001000000b010a000000062001000300030020ed400005f0000a40b00f0000b0f0280000d50000650000000f5000000203000000000400600c000000000040a0000f10000000000f0a0a00000000000000c18e000e8100000600000000060000008900000113e00000000a0e0050000009e03b0e000061000b01b00000000d000000000600430e0d00c00000005000102000016000300000c0000f14c00000c000000000b00002e000ecb000ad0a000000000000130100000e000000000000e40010bc00000020091000000400000002000c050100e009600005010002060000d300000009000100100009c00001006000e00300100010091000000c0900000000b00010000d0060ea8f004b0c4c0901c00090801020000400a0e00080006000100000d0000b00000000a0c00c0060000000c0603e0001b100034000000010000c000000f00000001100940030000000c00108280a0900fd000ab0009000900020f000002000b900600040200000000000c000000a00000f0000000300000c09000003000c060ba00010000c000000000000100500d0010000010000c0400e00020f0001000000001000a0100000000100,
  0x8e00d06000f003016c120e00e01008008600000b100000000000200000d0001400000b01311009000330000600000000000c0001000800000a80000000b6000006006000f2019404e0100000600030000020000a010010e0008090000000000000004f0000d00000000b0000000000000b900003020a000900002a0b60cd0001000e00000c0000000e0103093008000000806060110b0004000000001b0e101006122006110f00f00000100006000f00d01002000100f0000000100b0010099f0a0000b10000001000010010600001000000b00063000f300100110b1f00010000d000001000000005a005d0000e011009083f091000a200000000ce0000200b09000e0001010000f0d11f0a00000e00000b00000301400001100b00000003026000100d09001a0000000f000000a001005000c08000000000020000000000b0000e040e004000001008000000010130f00408300a000b30f0000002e0a00191000200a000d00000000000000b0080000f00000c004000ac1000e00000000620000080fe00000c000000d00b0c3000db000a00001100009d0c020000008000a10060000000300d000000000d4e0008da004000d02001e0800000009000000000100000000000005d00a0000600d0200000b00000040000000900000000100000a0a00fb4c800200000000000600000000a0f0020000100000cb0b06000000100,
  0xe019001100000002000010000000f300020000061000f01c01100000000010000100000100030030300003b000d00000011c009100002400090e001500b600000e0100b0000800000100020010000100102010100001100f00000890000000000000c00000e0000000000e020001000ca00000040b10000b0b000c04f900000000080000000be10000000010000190090000000f0033a000f001000f000260010080000848010000000000108d0bd0000000000001ee80010090000000000000b000b500000000ce5000d00001801f0ae0010000001000200100000d00090e020e00000600d000e0ee10800000c00000000000000000600cb00001000c00b0100a0020063004000c10c1000000000000f000000f0000001c800100000000b0c000304e0000e000b000a000000000e00008b0000600001000000000100210000c03000a09a04010000000006200c20bb000e000000205e00c0f9000000080065000000600000010809001005001ed0b0050e0000a000029800080000000000c00000a0000100001004001b0011fb000220024f9000d0b0000009000dd5000000100f0606c000010000900000092cf00a030e00000e00000000c008000f0d01040000801020100030080100100003e00000d0000b0000f0000000e000030d400500000b0ec00000000100d001de0800100000000000000020000000000301600
]
def c20_leafZ : Nat := packTree 7 4096 [
  0x4001010110500101080401200120010120010110010128018008800108010101010108010110018801010101014001011001024001080101080401010120200840014008010101040120010101200101010180010801010120081001010120010101400801804002080401010201010401100101408010012001010120012401010101010120102004011001080110300401040101400101208001080820800180100101010120801804080101080104010810080101010101200201041401010410010101014001040110100101010801010101010104100108018001800128040101010101010128010101400c280101041001080810010101010108040104040101100801010108011001280101040101010101010420080101010801012001010104500201808001010101010801040110010104010101010801010120014008400404010401081001018004018001010101200120010104010401200180010101010114010201019002010101401001010480010101010108010101280101a0400101200101012001010c01010101040120010101014004010101010801010801010101010101101001800808010101400201100104040101010101040101010180010801011001010101013010010101010101010101010101010101010101100101010108040401010140140101010101100140010101010174010101,
  0x40020801200108010101404002014080080101180801010180040101010110200440010101011001201001a00140010101010101010120010401010101010401100101080801080804010101800108011001010101014001100180018001400101010101010101040401100808100101020108084080040120014008082001010401010101010108010101014001100140010101088001044001010102800101100101100480080101012010010101012001010104200150100101012001010101800480010401040101100110010101100801109801010828100101010110010101010101012401040101010204040101012001201401010208010110100801200101202020800180041008080801010104010101010104082410012804014001800101040101014001011080010120011401013004480101010101204001200101400401c001100110010101080101010101200101010401200101040101800101800102010120010101011001010820040101010101010894010101401840040101010101010801200140900101010101100104020201040820400401048001b00101010808080140803001010140010110010108200180100120012001040201014001c01001010101020108012001010101802004010101400101200101010101080101010104010101040801a001080101010180010108010102400110,
  0x100101010103020120020101010101010101011002200801010140010c02010101010101010108010c010104010101040101040101012080048001011001011001100ac001200108201001010801040101010101500101088010101040040401100101400101010110011002080101010101085401010101200120011001081001101001010801048004400408010108010101010101010110040101010404105001010180010108010101040101010101048001200101a00201020120010202010120084001010120104001020104080102100c08780108040420020401018004010101010810010101048001480448010404010101010101080101082014010801010c0101080801800101010128010108012010100120010108012010081401040101200401010410022010100802500180024008100101010101010101018080010101100110042001100104c00101010104040188012001080104010420010820201001010102010101010101100101202010100204010104010101010110200101010440a8010101010402100120480104012001010101014001010120108801010c01040110081001010101010101044001080401040101010101018001018001082004010101010110014020010110200101010104010101040108010101040101010102800101101801010401011001010101010810010101102001,
  0x10120010801200102080122041004022001010101010120040101010101040804010201082001010108014001080101100101010101010101080801d0011001010180102002040108010104100401010802080120011008040101014080020240010101010104600801010101a001200110011001010c4001012810200104040101080108010204200401010120040101010408040101010108010404040101048002100404010101022002020101020208010104c0101008010102010101245020010128010202900108010101400102010101010101011001040101010101010101019010041001018001010801010101010840010101440101010114010408010801010101080104018020084010a00102020140010104010101020120101001010104010440010e40400101010201010148010808400802011002010101010230080408018001018808080401010101010101100108010101012001010108010140280401010810200204080104018010080110040401010401880102080101100101400810010801081004010101040101010404010280010101010404010101080140010c01012001010101010101080101020801060101018080011001010101010480010802020401010210010140010808010401010101010140012004010110010401010401040410010201080840100101010210010101010180,
  0x80128010201010101048004080101140801010220040104040201040101088001010201010102020401101001800101010401012001011001010401010108011001104801101022040801020101010201010208010202010402104001011001100201400108040201014001b001010101040801010410202001010102014001c00140020140102001010102200102600180010108010104010890010201101820010104010101040102010801010180010101100801201004800101010101010101040101040802044008080108401001011001100101010101010101100101010101010101080104011010010101010108010101200101080101010104010401011002010410022004010140100102020101010810040140100101020101020201010120040101012001010401010180040201010102020108010110100102040104011010400101100410010401010101010204020201080101020401010101010120010120011001010110080101400101020101100404010101080101100401020101042001080101010108040120040101011001010808010120010220012001010414010820100104080110020101020160200204140801010101010801020101010428010401400401020101010204800108010108010101010108010801010101200120201801101001080402010180011001014040010101010110,
  0x1204001044001010402080120020402020401100101010108018002040208280102010101010101010801a008040101100820100101100101020820010101012001c0d001010201081004010201010104010104100101024001400104010101480201900101010108018028080801a8014002100110080420010101040101028001010104010801020201a001200120010101204001101010018001c020010201010280200101010808c02401100120010880040201018001088002010101010101800801040180020101040101800101010610102001401001011001010101018001010108010101010101080830010101010302204001010408011001020201011001010801c04004010201010102800410020110080810020101040180020101800108010401040101022004010101082001200201010101010101010120010801021001012001014040040888010102010108020101080101010401010101010201010101010404204004c00101010104140110011008080140010101841001800101010401010401010420012080020101010101010810010101010104180102a04001080101010408020180020218010201041008080101010401020101200120010102040101010201020204010101100420010c08010102020401202040011008010101010801200104020201010101101004020101010101040801,
  0x4c0800140010850a002404008010110020180020101020101010101010101010401010208018001010101100104010101022002020170010101010101080101088080020120102801010201010180010440010140020401080101100810100101010101080101014001010101010101020110010120200108010101010101020104040102010201014010012004010801200801808001020810040102012401100101010108011401200440010120010101010101010401010201010101080101010104010101010808200801010101a0040808400801800201400804010201010102020104010260400201041001800101020101100101010101012008010150010101040108012004800101040102010101010801010104020202040201202008011001040101010201010101180101010102080401010102010101019001010220d08001040201200201040110010101100401020801010101010201010101010108011008a00408100101010401020102010220010201201002010101010150080101201010500402080401010802010106042002010104100110021801080101080401080250020102024001080180040101011002800801020201020801010101080201080102010804010108020101040190010201010101400101010801018001300101020101022001010201018001800110010208010101080120,
  0x101408001010c80010801020102010110010104012001010201100102010802012002010101022001800114022010400401404001140240010101014001010208010104104010010101040101012c800101200410010801100102010102022001010201010101080101010102010188010201010210040104010290010880010210040101010102040401010108010101084001010104010140010104020310100101020804018401010102120220080101200110042020044001010108020101029001202040010402204002100840400101800101040104010101040101010150084001012002020801020220040101041008012001011820012002011010c0010102018002040204010201480120020c20010208012080010101020401010101034004080401400101020101010101010402010101010801010101020802010401200101010101010140011001200101018001010101020101042008010108010180020101010101a00208420210010101040140104001010104010408010401010201012001012040180402100401010208010410014003010201010101108001022001010101080201010101c0010101028002100802010102108004010401010210042001440101020403010201010802012801100108010104010104100201a40110080801010280010a011080020101020101020401010101200101,
  0xd40108020401010104040108100101020228011810020101010101010101040201010102010201010102010140010101010240010408200801100102012008022001020101200101040101020101100201014001040201018810010108021001040102200101040220010282400101102004011003012001010101021003011001010104011020105004014002010101404801010280010402080101080104020101018001010440200102020101081c010101010c01080202011001102001010101100202608040020801020401010801020102010101080102200101011040010101020101010201d0010101800402010401042020200101010102010202200108100101302002012001010108010101010140010101013002010101010110018002400401100104080104010108010101c00401100201010120010120280304201004011001014008020110080101080101010101200401014001010888800802022002010114019004100102022001010102a040018010010802010120012001080110020101088001010180010102010102018001010101010120602020040101010102011001010140010101010101804001404080080101014001010201020140014401010101030208020101010101102020040120010101010301010101030204401001012001010110042002010101040110010101010101010101,
  0x10120010101100108020140010101044001030201010101010101020401010420020101010101010280040110010118040140800101040150140101200101020102500101010101010c020206084001200101010108400108040101100202900801020102012884080108010801010201041002040101015001780101080102010102010104042080014004040104040101400201800101010201010102038020010110041002182008010820010101010101010480010101019002020202020101010230010101200208010160011008200101040108100102010801020202040101400101044001041001081001010101010210010101010108010402020101080101010102020404010804010101a0010101020204040101010104020842042001012001010101080101100101010102010408021002020c01011001080210e808021008400808010101281001018001010102020108080120010101030102010102280401020208020c1080080801011802010104010102018001012410040101020202021050030160180201040202010150100101980c010180010102030802010101011001020404040120101002082004010120040102010401010102010101020201010101010202c00420010102200108010310102010010201080201020204010102018001010801014001010101080102010180020418080110,
  0x202010010203104040011001080401020102020210011001080102400802200110400202010101014004014002010403011002040102080150010101011001011001020110010810010101022001080201a00240014080040501020101080420400102048004040101010808100101200102102010014001020101040801100101010401018001042002800101010102108802010210020204080202100c10040120020102012002010101100401010101020880010101085801020102010120800201100101040102040101030120020101100201020101402c1001040201011001020304020810040401010180040201a080044020020101010101100201010101010201010224010401010420018002040110010203010101010101080108018002010120010102010104020820010301010801200104020190010208011008081002020201100101200304100804020102080124010110400401400280021010010104010401800801c00130010102010401201004014020800120c0204001040103500110100802042003010102010880040101020840010101010401010180010101080101040101028001200101010120010104020801010380011002010102020140042024010240018001080801400c0120012001010102100208100820010801010108801010203001010105020203010101010404010302021018,
  0x101020210010101010101e8010201200210010408010101100802040101010201030102010180024004010101010102180120022020010220010801014801020101a00208012018020102011004200102010802040101022850010104080202200103020230010110100801502002020240900402100802012001010140100104808403400101010840020101200102010880800101040102022001100101040120010108010102010108400102021002031080010101400c0102030103015001020102280240010110010208014040010104010102040108018004020102010403020101019001100110010101012803020302d0020201010101010801020101011002010101020208010101100102010102100101020104030202010801020201010310040801044004020101010101010801080201041001010110010101010208040802080102020210040102080101010203010102010101401002010208014001240108010c2002020401c002020110010102080201010140800101c002200101010801011014010210010108020401010202200102c0010320800820801001100101020280400410080101020120010101020180010101014001080120080101011001014001020101100110010310010108011008010101010140010801010101200101200102012001010102081002030848010801020101300140,
  0x2040104040140020120200102010104010810100101010204a0800101080104180102020302800201011810010201400104100110010102200802010220300104010202020101019001200101400103011004012002020808010201010101010102200120800101010401018001011001024001010128011002010102022020010101030202100201020102140108020104040801020101100102010104010801040280010802011001800208401090020220021001010101020102020201010201010401010801010102800201c8046801012801280108010140011010010148010201010101012001014020040840010101020104080310010101100201040140c0020180010801010401010240480101028002010402014020011801800240010204080201010404010208020103040104020201020102018001010801800801010201042804010101400101010140020802080101010102010401042001010101d002080801200104102001010201010108010201101001010101010401040108011001010101080302012001010101010101021802080402010101a008040105022c08020120800120200480020101200104010102400105010101081001010110010104014001010402100101040104040101028001080302010101010401020250011802100102020201010402040102020104010220010102040120,
  0x404020010101100401048001100108010410010201400101080201040401200201020101010240020c01020820500102200201020101100198200201020101201001010801800201010101020101040101014080010301011001010210011003010103080101100101010201400450010102018001010820012040010820041004100402010208080101010208020120040402040810010101010101800801014001020110010340010401010201010101018804400c0120010101078001028808022001200104c0010101040401042030080208010820081018011003020202102001080101010108020201100120018002020201048003020801010402018001020201010102014008012008010102040201200102010420040201010110010102030210010101081001107004014001010102010201082002010202010801010120081001c00801042002010801018001010208050301100801018001010101010404010808200404010204400101010101010101040101180102080101012020020101020408010201201004014002021003010210020410010220012020c00102012008080101010298200110020202080108020320981001010102400202010202010202020108080280014020010201080108d02001100101208040100880010101010101020101020240040101010202010101030201020201700102,
  0x1034001010102010140408003010102010102c00440010128020202040101012001010401404808020101040101010202020101010108021001020503800102010802180230010202080102a08001010101014002020230202001042004020401010202804004012001010450019001020102028002021001010210040104400101800220022001848080100801012001023002080102010110100202020410801080080104020201020220010101020140404008010201040201011002010801020302010108030104010210900102a08002200104100104080102084002010103010201080102010201010210020101020202010120030102010180202002010108040101200201040202012410024001204001010101100101020c0102204002020c100220010404040201080202010104010128010801018001820401010101010201300104c00101020802010101010102010204010801a0010103010301010201100101024004142090408801011001400201010110200180010108400801100202c00102400401040810020102010210a00102018040080201010101010240041010010401010102040102040220100101022801282001034001a008800101050101100208010102200202202001080201020101100140200280020102010101081001020408010120010801040320030208010208c0020140010102,
  0x20200140012002020104010801012001020202010c400401020102046804040110400140020101020801010202040101010101100120010210080101e00201024010208008800201010201010101100302020203010104022004010201021020400101010802040120010201040101a80102010a010401030404040104402401010204020180010220020101500108020150020201010101031005100201021480800140010140010102200804010101010102080c0c100104010102200202400102020101500202c42002022001010402010101040101200420010302010101200102019001900201040102012001020220100101080202080c01030101200208400101010204010101019004010203100101020102020401011001014001010101030208020103018004d0010101050801300101052008020180010101020101200102018001010801010808020204a0010110010802010160010302020302014008104008200204028002010101040201010101010101010140020101a0800101010101010480200202108020018020010101020228020502010304010102030802020808022001010101020130100230080301080101020101010202022801010102010208048001040220012001020202020201020130010880020202a01001018001010102040101028010010102010140020120010240020101500201,
  0x8010101020102010848900801010110020801028008010a02010101050120010140010108020104a001100c0220010101080201a0042020100203011040100401030234080101040250010301010101040101140302010401010101200801012002010401020210010402022002018020010a028010401008040102020202040102020201021001080420020808100202180101a0010101400201010204030801010201080101020104010480011004402010022001018802080101020102042001010101400402020106054001201c100101080108010302200102400201100103020101080401024001010408200101010204014001080201010180011002010108080202020201040201020101104010020101800202040210022010028002010101010120800101010110080104010120020102080102014001100210050202100401010102021001021001100101010180010102012004d0010202020101010104010803010201020403202002010801020102100302010180010104030401020110020101011040010801010402010401280101040801018001020102010203010201020208080a04010401010101020401024002040101030140040101012001020202014002010101020101c001010c10400302010103030102020220020103010804014001010c40080204022001010110800204808001480103c0,
  0x20308041002010102080802010488240420010408202001020103280201080201010201040203a00880010120c0022001018020030110020820011004012001080302021008020101081002020804062001010101020102012002010201400104042001010118012002480408100103012002040204100140012004080101082001200501800120021001402010010402010104010234080220400202400302a001600440012001011002010430010201030801800120d0040140050801080102010102101001020208012001010202010401021008080430011002010301500103010101010401020102010201280201020402020402010308800204400130100105040110100428040102040401020202032001010202200102016801010201020320080801010108020101020101030101022006010258034402104001200601020820010101012002022050020201020202a001010202200202020102400101010201010301040104080101020401030208010202800140010102801020010301010101018001020340801001a8084001010102020102580440024001040202030210020108400220d002900201020101050201010102020103020202010201040202022806020104400101010102020201010401400140400101020403800204080180010402010401010201010201c001010101010202080201800202,
  0x1010402010210029801401080400102040103020402080101010102040204010801010101028001040101040102011003010202018010018801040602020401012006020102030201010104080101071001010201010120020102800108800108010204080201030201020210010201020190b0010308012080020602010120080103040201200490040201020410080108040101020402e8080801020202080201030104014002010408200101022002100102080104100201200340030402010202050802100304a00140010104030301010401010101800480014003020101020201010201010101020802010405044002040201010301020101a00102a004c08002060204080220800202012040100102023020020108010201044008010101060202020280040208020410020102010120100210080240041002010220400401020810010110a010030110d0014001800201014802010201010101200301100104018002030114022001040120020104010104800401018004040101205002c00201020101010201d82001900201018002011020042040100101100280020102010304010540200202200201020301020210010208dc0101010102030308030105010201021001010320040104040102010404010101010102020202040401010101010401c02001020302062001080201010108010280010101064008,
  0x201020201011008200101d0088001100284040280200101043008052001084020040104200101011808080110d00110010403080101010301900802200101020101011040040210041890020204040104040101012002201010010302031002010101070120010201020420010108010101010501010401040140030101200202020403020120100804c0b0010102020104020402040802080306010204014004100220080101040101600208010102020401011010480104010101010140010103020120082008011003020102020201400208100204012008050580040340020104020201040208020206080201040110100410080802100101040401010208010102040102202002010401d001020110200202020101080102038001200201010302020401010802044002010102030880980404800202084001010501020808020201040102020201885010028001010404020202080101010204200304048001010801021008280104201040200101010801021004034020010202020201020405010401012010020840280180010101010204010110010802010204010801010201011004200101e020010802024002010202010302100202020202021001010101401002010204010101010201010102080101040801040120018004100402020101011008010102040102040202200205400803180102060ca00402,
  0x24020202d001010601028010040101020201010290020140020402014802010404010401020180050801010c082004200101020108b80204048002030201010180800408030410020201020303014001010202020102020308010101040201010102010202010120100801010c01040101021002010120010210080602040204200220014005208004028002880202801004401008200248020801010601040402010202040101100101a040080101080303084004010210018002020404014801050204082001012808100240012060a00128010310010101010240021002040404080502020103010108020180010248040203010101020102010640200202010220010102010402080201100402048001010201020101400801100101040210010304010201300102010201200106030803020101200102020101010110010101100201010101012008a01002020302200120010201012004030201010102020101100201020805800101020110c0010180040208200a08041001010310010202028001020203880201028002010202080602010201010180100102020110200103020802040204010202020101d0010202080102200104088005014002080201400220200401010105010201022002010102020101040201010204041004080202010150080160040201400104020504100201c002020480200502020102,
  0x203040101020102040610204002010402040140030401031001050110010210020202010102010108010402010102010201040402040808a0015002801090050401020401400180080401024001080401021008040208020401c0029802080110042001800801011001200404010401020280040202010110010180010204013002600402010204010201012020400408040202020220010201010302a005200101068001020480080801040210012010020101020204010101015020100202010101100140100438300402010202020208040220010802010401030303010a010106809001020124e00101080101100801030201010103040102200880040101020201020102020201011004010102100101010402200404200801020202010103030302080101020280020201010101044002100201040501010120501002010404400202010480402010081001040110020201020140010120012002020101020202040805041890800202040108010204018020082080010184040202101801010103010102020102010101200201020101020250030101100101010102020107040128010202080701011080010408b002010401200802010701020201010301060102020410010120010210200302014010020802010410010a0201024001059080200101040101010102100840100101010102020114010501a40201,
  0x101010820010802028002020401010110040106800204010210100401012001040105010202010201010140020201010440100201040101200102010108010208050202020102020101108004020202018802030206200102100180040602010101060104020402200102200101020201024004282004013001100202a00801a001080402020404040202020102081001010240201010020208020340012008200101102004010801200204100120010202010110020480081001180203020180010101010101010801040402020128041005b88001023002010101010102020101020102400106010201018001010201030201010408800150400102010210010101080501040102600220400101020804018001010401c0022001010108100402070104011002010201020202010402010101800102300480020801020102040201400102400208100206010102800402020c02020201080401021405040101400602100101048001040101010208062080020880200201010180024804200801010102044002400204c00102010101800104010280024008010204010810040207680401020201020501020104010405040201020420040102020202020210050106200110022c02020204011010020202040101200101010101040802010404020301080184080180010101022007012002200208030220200602040101,
  0x1108001040202050401060c08010102020401e002802002020102408002010202020303010202010801062c0101010101020802010404180401040104020201400210040210081001010204020101010440050b010a1401080102020120040302200201140101401010010101020108020601020102022004010204010104400102080301800420800201021001010402400410020304010108060404010602501006802001063010400410010208080410010102084001040102040101a0010105010201100401040404020140080402080820080404029801020202011001300104010102400201c00201010202900101010101040101010101020110010102c0040201010202541001802040020420020260010201100102400104080103080202031804400220020210100120020601d00102020101040101010240180201a802010101080302100104201802048005010210400150020450010201030301400a0210091002041020408080010820020808040404020240020402081020010190040202100101a4010208020101081001020402020101c002020201011002010118040201c020020401080102020a0108010804080102010203808005200102024002025840020801022002800201020202020801a002010805100104010410030201010828010208010203062004040504060808040220400602010110,
  0xb01002020109200104040408200101010201050401101802021004030302101401021002010404040402021003014001010408020404010102080206080240020201800402900801308008060c01010410084001020201040101030604010205010402041001019004010404e8022002041002020202280230010106080302010202040501c0080480801006040801062001020980080601040208030201020401010308020201080102010202010101042010010101800102010304040608040101202002082010100204022001200108a02018081002080202010604200202010201050102400501020201020402010201020401900203020101020202031001102002010110020102030204010203200102050180010101020801100105100101060288020120041001024001080104020101024040020201010301010403201004010101200101010208040190010101030901010201100101020204011003800110020110020802040202480202013002080102900120280420040101011001020101040102021001020201010201040320040290100201010420020802060104802002020202200408010202010402010201020801700401040203010280070240010244019401040210010107020104400102100204010406020601028001020201011001010101010190020101040608048004020301408020010201,
  0x1021001010204012004010290c00c2001200202040101400208100108020840010202040120010402400302100110040302020208010801089002030840080104010102010204020810040202010201040201a820808001100801010802020860580201040120900201200210010208020202091001010401021001400418100202010a010202010602204803010206020102068008040101010402020309a0022001010180010201010210020101a0010102a001010880100101040180030101050204100280200628010101200201020108020401082020020302600202040401040401060101020240030210a001010102024001010601020204020102100801070240080404040410440402012002010101200808020204020401010402010a01020802010120a0030340040102020102020104010105020102080110010202100201010202010802040102100402200201010b0840c0080110040204204004020208200602081002024001010250020140028001a018200402010404080102080202050608d8020101040201c0020201010101a00804010101020102200a0202c01001a00208060208010108010301010302020404d002020201030101c003010101400401010201020301010402010230010802040101010a40068002020802800410050280010120020201010808400180018001400104030c040202,
  0x201010118020106101004010801080201040204400280042010080180020102080a02020108080101200a0402100201040402028020305004021003030101050108020110010102020802018002020102010102800201080a0101021408020101030a0202020201200202024001041802028002c0041001100140060258010101030a05060250100602010206012050020108c8010104020408020101020a24014004020301010401080202060101020802100201091002280102024002040110020120010101010402022008080808028020e001020201020801030802040130030c400204208080030108042020011001010d02010108200102010202040108010420040102a0022001020402010280010602010102019430010508014001020306c002020102042020020104010109080120c0020102030201041010080458010a1001020102010c020901202c0402032002500410010201282010011004010103020440a010200802020101400804080401080240020101200204a00110080402020402010280020402020402061001018002010501010801080b0290041008060201080104080203220301020105020128100702010c040106080106020401010402c40402040103020102010c01040302a004030530020201072004062050020248400801280201030204040202011001044030020202020902020810,
  0x28004020103010108010210018002e8010404040406010105020106040104021004050a3002040210a0010202010102041001040402020208020101200801010101407010100220011002020401100b01020202200202205008020102020201500202040104100250041004100110048004a00a012020900201010a08100201028008040601010101040201200102060390028001040203010103051001020401010602a020012004100102100201020a0101100101d010040410040402b080100102084002104001010602a8040104010202082001010108200502200201010110020101010407200303084801100401900305020404010110020140402005040140020250020202020202010401040101021001020802080602010420010901080420010240052805020280a0100303023080010401010401030103010101040202b004208001020202a85002020202088002010201011001010301080310010203101830200102108002040102020204040a02b8080201040109881040901001010703020102020101906820020210010302010201010844010e400101020201080480012007200201102001010602030802401808020240010104020601010101020101200208c02002400240800201020301b0020240020103010220010102050250010104c00801100210010402080209022004040120010280080204,
  0x1001080202030204010201020202200201100402040401a001100401100104100102010102010220024008d80201010140240102010120a0010101050808040402010401080408010c040205020101010103040c01020201100110011c010802010406040440200204080204a001010201010402100101030802c00c024004020104800303100802040204010402010a100301048002046004c001050303040420a0010201100204100240100408010105050204020108c00408020408a00202020702800801010b84580202060108011004088001080202040210060104040201010c0401101003010101024001080104010205011010400250010440010606010490020102010208200301100405020220020102010104200402040c020404044806100144010101010104014001050a010303010101070601010408010102010104050401010404010208082003020880010c54020201500209040402020c400105020202040220010a020101010406010202010201040102010301080202080101030202040401902003020108030240a0020108a8010401040104010201080301010402020104800202100108040a4402040440010201020604200102020104030401041008010101060208010202040202030402020101010203010405100302012080080504010490042002a002040402060204010903200208080102,
  0x500104500105010a01200204010101d0040202020408041080481001500320042802040502200844a00405040201010101040101010408010101800202400101010201100402010490080210500102020202a0100101010208020202082002010840061020011002480104020120402001804004a0020408800202062801d0040102020a1001800205048001c00808080206020201020202010102060202100201020902020101040840010204010102020608020240d8011001030d01010402a00210011002081808200402010204020280080108885002020203080b020206010801030203020208020302010801030207010a0801020401010102040801801005020204200202d001038068040801104001100102020c0401020201010402020105060102020202060802040202060102028001020402060101060801108001021040010201020403020201040104a0020280dc040d0204a0204004020701400103020108030402040102c802100204080120010106020220800201010440010310030106201001800208280101020101010101020405040104088010011001400301040102022001d802010104040205080d020302020401020204040202200404080104020130020808010140a002020504020802c0080201028004040220040302800101040101010a0120500101012002020420040301020702010868,
  0x20801010209080ec008010242180202802001020102010204080280020208010101040264012002020101080c04020104040428020101011020010a042020030240049001880401020120010110040301020102040140c0040102031004020a1020090110040401012001102001020206021010010401080401100904022001108001060101042004020404082840011050a00108041001e001100201200280020203010201080201064002020101040402c006010c10012001800202020101020504020109030208100402010101020101011810020802d01003010402020201010b030102080120010101020208012002c004080204141001020108a00202014001200220100206020620022004040108010208010101100401031002020210040b02040201d03404010201010104040102010101400204010101060204010180400502040820c001020428a0050802020206010404011001020401020801010407051001481002b02004015002080a0801010102010c0110012002032004180402108008010640021006010202044040060201020804021001050202010c010604402001060201400401080301020202010401042001a0020103020502021001030190020202c002010604010280040102c008010101010401040105020140010201100801020201010e20010220040204080201020206c0020c04010104,
  0x24008010140010701080608040120030202020404028010080202080806100102020202010103044004070408020102092820020108800402010402080101081002100210040402012002020440400802800208080102020101040428040501400204a0040101020210040101020180020e0404020106050101600598040102012020060208010101020202e80202020102060104040405100204010501040201040d01010c020201010804040601020a0401011001011094020105080104100202010a2002020290010404080101040201020201b81002101001030101020d01040602400101052040020101011001020202010108800501010203200202012002024002010202040101021001010c0201010104080204040402060a1020010102040a200204070108010802100106080402010c01100103400402010602060205011001010103052004020104070208014008020102028801020102020a0908010204010110208001020201c02080800404010401180204c42002800118800401020610050102400202080808480801440102010101020c04010310010104080203020204050201180101040110080220020202020402020401020602020140200402020d01a040081002010240040402020901300208201002024c1001020880400210020402010402020101020203880103011008060101010701100103,
  0x5002b002010208010206010404020801040403010240080302020103020101011002080101060204040202020240010208020204940402010410020708041008080a02981005400802400203040204060110030404010503402050022802040a0101040101020104021001020102010804020201010258020401010da005020210101002024028010402100204200208080304400a010c020204a00102040402010103010201080410088008020402100201041810010220011001c006041001040a10020102080104010104040201040201020c01010105010201080106020510060e010102010301044005e00118050190010d01c0070110092001020406100201020402050201010c02012001010d0b0102040302200408010602040805020201040404020204100208080206020d0201080a0108020206033002204001018090010401021002100102020102020404400208020a04040204080102020301010303020284010504030404030220040101a006080204010101208001010402020280101004012001024804100505080338051002018420080101030240020601010301020204100808040320010101061004a801040802100601040d01b802d8040309010204010102030204010106800106011002010180010106020102060402040208011050010206020202100409030201300803010101010101800202,
  0x10402040102010108020208801002080101010804020102060104060601100d02010e080140040540020108808001040501020c0103200d04088006020102014010010201400102022004020802010214048004022004040810010a08080401010101020202010402010c0b010103020106018002100440020202020101020920020408010105040c0301028002022040010204080210080401080102200820010101090202030101104004800101080904040601022020280105088002010201030220a0a001040620020202016003010202d0020820a0064001010204040a50040b020804014002010201060120a00302060508040104060104034803010120020102040602010808052484010201010202a010031002100408012007200202010208200201480102080120090102050102010404020106090102014002060e044004100201010a04040240400104200205080205040201010101020101040803050440010c010101020108020202021003020102020298010108044080011004050102080904200404040204010a01010401100104200401080102030104040101a00101010180200210020402a00301c001040d0402080206090403025001012010010a050210100704010460020101020208020407040805060440040401020402c01006020a040106082080010e010208020102010101040401300208,
  0x2010201200c3805500c0901400501010820040210040202080104080102100820200d020101060802010104020101020804040101012090020104010402100420020808020204403004a00e02020104010301028004020304080102020402021001200304010108080402080840100208052001100101020108040f020202080102020110900402010a10c020020108010a0101020202042002010502a00e080201060120010202020204010101200209010804010c400204010402010402010102040438060404010402020e010a0180040602010220010228100104020c09010210010104010101010180040808040201020e01020a0c200820024009080102080401030408040204040310101802100405080108020804010104020220020140090404900401020201e8080202040201108004a00802020301120404020504040e80010202020208030301c0048003010840040902020104020528021003012040880801020401020a02020103d00280084005200208010101090104010204022080010204800202020504040402010802a001080404200102080a01010104100d01a80102092040040c0102010101020202010404020c01010a020307020280080f010880180420040601400408400101080140020720010102020301100880020108010102080103040404020204040208080104020880020d02090101,
  0x402040202800205011004a020400804800405020104040204a0020804020404200205102020034004800208010801090210c080010d0206080801020101400e01020101020804010201040208c0010a10a00109010102480801080101020420c00140020202014010040602010102040840010c01010108100a0106044002040902010a02010a04010402a098100108020102c00402040210020c010120020218080202c0010310010220080340011001020101010401020308020104031004010608041004e002040802800802060110030d0802080202080108054006020e800301010204010f0802080101201002100206040202061001040110010604034004080204100504040101040102010201010101400a010101023002020101010c03030302014006040240010109010b0902010402040202020402080401010108600220010802020801100110040604080604200102040504010108080209050101060420020606020104040402800204090801011010100201040410018090020401060502085001d80102c801800620010301020620011508020102010404040101040201020260408001100101010c0224020104010806030106100102080180012001020e8010020402040202028001020650010101100102019003030302020902d40204020408022002010280050401010c2008094001020202010202,
  0x202400402060201100406a80404010180020402d08001020204010102030207080202020401010d04011004042020040108021010010404010204010210c00408200830010202010b0202040501020308010820400c080480400104200a0a0a0104020101102001d001010204010401080404080202280104204004014008020210080202022804040202020801100a2002010204010602080808050101040102020206010102011802010406200180040204060115a40c2401020608040101010c04010202010420200206040208480308201201020510020804040210040401070f0201880202010101a0040201022008020302308009840201800108030801040102021006040c010e80010101021001010401020802040102100402040201030d0920020101940204800640010301010e020104200202010202021001040402800290042001010401011002020604010180040a800b0102040204030102020101c807024004020108010d0101400d40044002c0010604010202010102010101040108020210c0040601040290030102038002020101010108010101046004080b40010820040140040804a0040104020202600d200101100a014002602002020a010220040206100304020402024001010280010201010120060b0302010201080440020101010104700602100204802402020104010202020ea40101a0,
  0x202010e010401010410060404010140020106020504010801010803800c0104010e020104020104048402060101080c05010404020108032880020a0403200a08020908040104040804050206010205040102a0042009011001010908030101080207a0010101040120010104a01002040401d0040404080a080402c002020201020c02010210020240010804020804010208408004010101080840040406a001200820020104020104010401403004040120c0021008010401020c04020a08020c050401040208800401100604011488011001100210011802030206020410011202040104060410020204080101020104010102101806040120022004042001010201010440100101020404020201040302e001040206012006020102080a030204020a01010218024008022001020610040110020102158001010201100802020a800210020280040204020201040202010220150f200480010f40020109402003200801050210018002080402018008400101082008040102080202040c02040205020228080802090101020102010202201002100410201003010101e802020c01a0100202040102028001010106040808080602040801040a02202001010c05020106040402080202050213020203022004040401040201800c50020402100308020102020401080201d004028008400c014010800401010e80020104,
  0x1020102020e30011020020802040102020404040806010104081812040201029c0101010402400501010404901001012a04209001042002080240088040080601040802012020020401200a0210100204018004800201904001010c200428032001040a020402020102020208010208010101061004200108010108010201100202040228010401a018041402010108100410090c020808040804010201102050200a020204025002080102020202140901020908060440100202040c080104010502040109010d028002010810048002020402d0280180010802041005020201010c200102010202020408020102080208020c010102040810080c01e00808200102100404400206100202010403040402011001060401a0060403040302048806041002080201240102020110a00804010c02180218010801020510010402044040c0020854020201020f010202020408060401800202022008010206010830040c010410400b40024002020101040601020c0420010ce001030303020504020160090402010d40040208100101040204010401040402040102010440180904090a800202024008020202040106100204400208020101020402010802040220400e09800d010c028001020403010e408003020204030140400309040301014001040202401002e0600204010202020104040e02010105c804021101040206,
  0x2010410020aa00d0c0416041006010a04020280020101021420200610800408010201080402020201200c044008010820400108040402080408010502010103010104022001060101080202042808056002060d800204042020020c020204010e020c040404010101040202c0400202090602020201902004020804010207020201040106010101010603041004202002100280080450110101080306010e02100202010820020401070204020302021404080801021002040208060402010101040101200804070402120202200202024003a020300680041005028001020c1020120408050401040102010202020302030603200202040808060e80020204e0080802010408480a040207010480040404012016020204104020010c100216500303010c30020a40020402010102090a014098010c018004104001200908020210010201041009021010020101010401010203040c02010101010201030c03189015041020020102020401e0080408028001402002100208040202c8100801200110052004200210046002c00320801001020a080102080a040301042001021001040801400106041006024090084008020104060602020a02100208010820040510020108010204028004010202040110011001200106010401021004200a080104100402100401300402020d010806040401100201010102040f8080010c,
  0x4022002040c020c040802c00802010401800a042004020680200901040208010102040a4001020c0640c0800410010706080403100201a0a00104090804080e8001080c01010208080102120201020c101001044002080404010d040408010101020402a020440208c004080405040206060102040110901001051b040602014004081203020102020208010610c0120101080c0204090120020403040c020280c006020102028002060208020110040302020202060102800108010417020201020808044801010288110c0c01300c0201040203010120080110061004020a010511010180010801020402082004040204050e01101506a8202001400804f008018080600340021204080c012008120404120430024080010820060a080a0410011102100210020284010410040104050208a001020404080201010c08900c50010a04014002020102040404080214040103133002080280200c040e020108800404040204c00402010240084001040204180401020108020101040301040a044008040104012001021003200208058006050204030806020102800401400401030306020204020a020408030210040b01010a040401080401041603104006040e040e010220010106080208020114020304041005040240020128080c081510200201011001023001020401e004040e01040a04041005140a010c08800101,
  0x202c040800401040104040102900102022009020402100402010405c80c100101011401010106010104020112020114200608c0010204010828c0010440a00a01010202010424020110200a0604020e10480405800802030202020a2002010e08010c030202014802010510080101040102040c01010201010168140102010c0101030c01080401060403010210a002020a20080240040e029004010d080402200216204003040408028804022002d015022010100408a00a50080c04030605200602020110020104060802200802101001021701380204020801080402030c01060e0804056009402040030508088803040c040401100c02032006e003010130080304010140080102010401080215a00803022c8010a401020204010402040411040c01020104010213040c01010d0202080410d002020a040103080101010204010440022001400102021004100604020a02400a07022010100202200540c0020804100104040810010250040104091010020802010102010502010802100402040302061104900220409c04020c01020404100220060204010901011002160108d00210010201040404100106d00420041004040504300a012a800c020201030c0403080206080106060f02020402080a040102021501c010240206081510040402010208040101040401021004050101040c01040410018015c0080102,
  0x1020402200f010cb00c0ec00210010601010808200402020480021028020180c0020a0608020102022004080801300126040601010401040c040a010104a00c01010c02020202041012040802a00113010116020403010110011004900802080807290905100601020101a0200104020504a002010210020890020cdc010c04010404120302020408600401140408010304040401040c080208c0010404120202040c02020140060202030802038001020208a0011002010108080908010204010c200802062001060404021501020220024002010402800428040a0101200a020114080102010408010180046002020e20801702020c041030040802081002011002020408010202480802d01002020102090801060a201001080e100310060110118808010104060180020680400a010804c0010402040410011502020a0208a004800204100e01010a0c500802040410020c040c02020102a00204060806400205080a02400204800104040101010a0880200604081404010809040201080810010201040102020604100402020a01020a08020102020890080416020108021011010104480a04010205100801010780040401110401200a020a0a021904010a080c01061001040805020105010410010120041002012801060a0c01040801010a0c020ca80140080106010a080802801011040408040440040110081808,
  0x400250020180010a08100104010c010802010102010402020440020c01010c0a20160512010115020802010302200205120102c001040211100108100220010a01400a04010802200101080604080115108003040101080208010204040602034002010c800401021010040690040802020404160402800208018015080102400101020c0b040102a0010a0101010215010406040202040d05010a02840211020201010801042040014004800a0104022a060102100202020201010e0c0301020102021220042044013808040a01c0040901020201010202d40203011202022802800a08800c040d8010020c012004040a04020a020402040201040108080202040302028080138002080204010105200220060201120201cc050204b00101020113080208040180010880048020010c01010406800201026020030c80010101409008c0040804050208040804040208060208040a060c04020201020401200201800c020401040402040404080110040a0408080101080204012014400202800102020b03050101040403015820100404800d0c010408050202040e01021001080111080120020a06010802010101040e040804020290080c40020a01080201080404080202010102010c020101020404010a0401020208200102010104060a080109080801040a02010a022404d0010104040c02080102d008021202020104,
  0x2080480040c8002080806402a010102010204080104040240045002200804042005100e04020209020602040e8001020a20020420012002180420060c04010a03010c0408030a012804b00608e0020220203002200a080a100410080840071018040d0a0402080310a0048480028002040201038003010140022008060404081008020a0a0801020402200208014005011006808004010202a0400a010908080810020210010101040220101001011006190204080d010204900e08040c5001010402100101100a200402040104d00401010604100202040c010c04040808050106120101022002020101040401020c4001c004080104012040800704041502010320088002800212280302012006800801011404090c088005020402400250060114401006020104020202050101130c0614150104080e04020205080a10010201040a01040820020240040102100c400c012498080202010808020404020101060180040801080402160240010204040102040c04900e0101010c0202080401020803b001200188041002040202110201130401010801010101010801080202010ac82414060402020602400202c015022002040608040610080103010c04010109040340180204200202041101020804080c10020108020303241415010a4004140e60010106202402010410020202021010110401010106010404100201,
  0x402080a0101011a022008020408010202840a022008020c8040020601111002200e1b0202020218042006080201300e04020402010101010401c012010420125002040208040c0202040c02d80104060401080801041204020101020808021020061208040c0102100101160201020213040802010404028010010404040410010a0802041002080806020208020108060e060802040102401001040a0206060402060110080a0420050101040101881504c001044402040a02201706020c01020a08040204020420010c0802020140100401a0010204a820a003021102021b0102040280080401080203020201010102080e0a01280212020102013010050101022a0202108004084401086010030401020602b81202d801010201400a020a01010608500201021002024002200410082004020106100404100201a001010c0420024001034008040280020420060104020204040e1302a8010104840802120201018001040e0a02400104e05001200c04089804010d0402040405018004030280a01001030401200401043c0102020304020a0106040c0c02020c0106080412081202181020010806018002010220050ad008040410020c04010e200202010101020a010e0c08302006020c10120404040d0804148002020809140c140108010409042001020402040e082002020802200816020102040a01060a04040104,
  0x20304010118201602080a011010800802010e409008011208020402304090021004031580020403600201020104010e0a08020401020202020106080808e00c010e08080280a00102010806a00102040120030401040208021003100202021001041405020204048010400440020480080d0408c0020101010c022a08040c202002080a01800206020402082001040c01300404028001200208040416020804020804100401020401800404800101020c060109020c0202042008150c010212010c0a0c08050811040101040c406004010801010201010202011001240804050102100401040809040102c0403004060810040d050204110820010201080904020104020d0202080804040101401006800c0a0a1008040202080c020402014004021504020210022001020a040202140c010c08021108021608020201020404020250091001040404900428402011024001020608040220100840040101022e20080c021001024004020402022803020408e0060808021310080304020202800201020b040220024002062020400a0c030111040140010804d005010c2001021806144808101640010410280c0808020c0c0202010606022806080a0e1604040412060a0880020280010508080aa0020e030108010409040101010c02020a0c010206081001040104400204600104012c0602080608010a0e01011201040202,
  0x4010240010610040a301402e004040808041208e002020115010815600a4015080614011001020202021204041004800c04020a0104c02008900a041001010ec0040404080408010180010204010811010204130804200301010814030e0802020224180202010340020408010108080618010801040c010402050c20400102030210080c08021404040102b808014406800204040a011212080d0c0a010208101015023001040480040402021620020808020208e001020403010c2d010106c001021510e00b0602040206801002060340029004040201042004010601021b100213040112b80d01010e132008040203a0190601a40612020102042008040504101002010110111002020280040814020104020110020808040c080618200c08040102020405150108090c0402021510010a082015101108020108060c04120810011001040212020101800104140201070a0c020a1202040203010880150c0880040440c004100440040c020210041460109001030101101008150260020480020c1280086004041002200402080410010311280602030c0280040403100a0401050604020804010820020c01300810010804030601080e0a10101201064002020c02010c04300a020402d006010404021204020401040164030101020c0204020480010220021004010c0280020416020604010102140c02040502010416,
  0x401080a24150404012415f0141801020c8005a004040102081801084c08080c010a12140206061002020980040102060908010e540204900804021208014014011210a00302040206020403040101170a0111a01904c00401a0081101140203a8012401800401041201010208010802030208040c0108300808091604010202020e1214010104190b48800a040220120c010412020104020c14010c020813040240050103014004d88001040801019014041001044920020a30020c100101012014084002040205130112160404b008080210040101021216040114500c0428080a4c0501a0040f04010405040c02030810c80a0104024b02a00206a0401808900108020101010201904014020140020c040812010204021006800120090e04080316080401020502200a140420021016040c090102080113018001020520141001020802020201040104040801101904060204022e060202cc01050104120c4002040220150301024002040c2804300308080e010404470110010c0a80a80a01010801200c0405020c08160808042f0240160904080104040102131502090208020a2016940c0806020e041002050515081208010402120401021201010102010314040406080204021104021401080202110c0208040201010102080c0e142a040e120101280602080408884004062c030e041004040a1412030104401208,
  0xc00504041019010902020ca81004010410011802040a020302010e0902051002081513060112040102800a020a0148400320e00808050416981002080a0101028408128008020608040801040402041408040108040802080202050a120a040a08040811028030082001141902018004020401020c0201020101010a0101800ec00208160280040206020201d0040416500c0406020601040810080406011604a00202020604030201010814080110020a0f020802020101040110150201040e300910061004020804c81104020202800220808001010108040110200405042c01a012041018cc050805030c08021001040808090204020c492002100480020801011202010280060120012c800201020a100120010608284002080608011006080815020406012808800807040a0206120105201004010204020403020808044d02040202c001040604040801040c140204160e0812040c032003020402201001880e1108101508020280080802800a2a08800803020804040202080102040201020106040c1120040202010c2080040104141108028005041010060c585004120204040c400104020a600402041d0110088016881b02080e0a194c0a050a0303031808011804080202800202400302010d020201d020024020802a080610191002124010050c0204040404040202901920010d08200a080201080a98010116,
  0x280804030219201188040202020401022004060c58080202f00110069404280804081b03400140080820101b0502100145040420010c3802080103141404010640040c06020104022030020c01c0011602020102020214020802020c0402020a101420010104040308010a882001080412160402011608200110044e040810081007090c0401140424080208040c1008010202020204020b0c04020408121c0804100740802001020105040401100101160280020243040204010c0e02400320040a0c1502011002160c80021d010402010201044004014004100401010a1801010c1c0a01040103400106040220a8131c08024a080108080202030708021a80888010161102100208a08018a802040280020c401002120201010c0c0408020404804d4004040201040270040802040a1802020c0404a0a00802c0100408040604011020900402100280061210200110010aa00204160402010a0114100804120202180201040205040806200210081008b0020819061a1a011001044001020602088016020401900204010210130815a0010c010108a00220010c041502020a1608110c0404040a020204142c040201040a140402400408e80202120c0c170c02050c12010848080828094a01020402042001020a9805069001011202080a1404010c05100103a080104020040411082001040c0210280202c0041b011a02e0,
  0x60808020806180d042811060402080810021602400201030e020c1204140404a8140805060102081004060104c001041204040202a08009100101120101011e0104100102021008020290080cb020170401034f8016150402010211020a0804e40208100488091401a004040102080404010114100208030105031501102402280480148080201601040180041001040301041214110118140c180c0a0412040c011404010202040110020a060201102e0802012804029008010319120908140214041050040160040819021010060a100104a0300501c0080104010a08041c010110114009011502020214d802200206100a0104201612010108011002020420022102010208020c0404040104030402010a020a1001a00c0a02120602040804060a18020102090802192040200206010101040104050204010105020a010108041002200a0211161008902002020a0802160201060aa00c0210080802190c0201100204100404101002040102200404080104020420040510100204400404081a020602018010080601800134020201020e204001a8040801080a040108044004070804140102020220040a0128101e040814050201010a03021402010c0203081011100808020402040280102040040101110102060220400a0201010604100414020c01020102200a0802a0010420800204110820040202041402800206,
  0xa010c02080d200c0804800402010840021a0a042002010208020105040890c8040c1a110e04021a10a00208080801160201024001081002040409060402800c06154020070a1003020102120c01200c12040808010610030801011404190201010a0305160140022004030204010402070608030208200202080214040c0c084001041a011430041004020c10062028020288980402160a044002024f02065008011a0209010801010802020ad801080a1d020204160812300110130e04042004040a081008900204100804020101020609020402040c011401010201020a0801054e0602440414020110c004100106010802160a0804104010011604081a0802060c020203030c0801120401b004020a020c1108040101080c020a1206040810011a103070010204021ac0020201141404141d010402010202100404081002020208048002100101040c082005010c01040212040e09020104101440160201020112080780020408300c020c08408019c0122a0108044a0801021a01020c0402010e030102020702040c081001101102101b080210010401020405080204020a011a0220081d0c100220088009020111400a0810080808b008011b11030808020c100a0102480104020c040118020202840104020110010c010c14160a04088002110440080101080104d00802a0012a081003040814041201104e02100210,
  0x206121610041014080c160e08020102020810020502081c10020c0a08044008040c4e1002060e0c02040a01080320061c012001030c04020804041204020c0c0803020a081040140218080440012824080602c00204150208018048010e0413100610800802020401020418e8101004090108f00480400c10080412010901080204010d09a0140a020408a0080203280112040803022004080101080420110802c008021d1805040114c040162001081a201002020104040803011804020e1001100204010cc0240408040c1d10100205400a04080104084004011c190c08540114020208040a0b0404101102902012041208140102020c04100104011204010810120202010406040401040201020c8802084002120c026004040a0204080c10110a1214011408080402020201010416281202020a02021e04010401501001240c061408020104040402c002010a2014010a060a4e160205a0010cb40c0a040401148010011406040111044008020204120806040106080402022e02021012200402060105a004041001011610010c030407120106040d08020808a00480081a011802204002021a401c020c0804400c02011802040102c006012320010a01031114140204200c040104040290080201050408100290c0200201091a020c02080112801020010201201006010201030c08124a0880020c08020816020204a0,
  0x3010e080113040c801a04011010400808040402010c0102040801092403010408011208040108050601a0200c08020a3a068008080a20024001060502020215010c08d0024040d008200412080104120103070101160c040402010e0c1402120c0514060204080308010a04980208a0490a020c02a0020202010c1410168004010204080201a0085801031102010108060802c005100204080c01070c0c06040102100415100406010c11080401021813020118081c0c023003011e18140201031902400212110501d0020c0602010c02101202200801100808021404020e0c02104e0c200c1004060a08080402011a19160612104002100102010a40080d809801800402c00a020494050210044c0e0401120102040206080216112008040604101f010c020104010202021001041a140102080406c0011002121811040c090c0220f81001040e2004124c0601030803050202020e04440204800630060a0401042202060101021a080c04014001031440800408880419d00802060202900401010a0302a0400c04020280220202140a10050801020402408804121403011404141a504008040602041c14080840c00c070402044450018002080e08070402020202111404401a08010a02081c02081003090a12041409011005604a060604010a1601018802010404040c202016404b10402a080418188001021040080112,
  0xa020a0c50120c0c02281c0802180810040211020602600253010b4a08010804020404110201120428011608084001052c2008040202080214030214140202290111040a02c00802040204029001025402010c68011402012002011a10040208140414040108040c08300e040801d002082608120818015108011004010202108004800c0802021024048012010a800206401240021204040408154e100220040840020204040a0a02020802281220011c100208040801800c1002182008010210104018020204020240040a020498020202400602080a20080a09011906120804201a0b0316040e04d80c090102014006010c0603040a122002020a020820120a0810060a0602080428010c01010802080204901410020430040412120c08140818082c50180212010404010c08900a1a010301022601080c010305080c040419a040c00102021615700204040411081212140a101403010a01020a04051d0c28404f022011020402300306a00802044810140c08010808060405220208b801010308410316014002440850040603060201011a011006011404011206010c080201020801020210030805e00c040e0210050612200220012804041804101c08081c12040108010404a0100c0c0d020c04a8181202028002022003040802021350a0010408011002010c10180805140814041214020108100202061a19020440,
  0xc0202120451160a021408080401010202801420141420061010161a08060110020c183002080a160402088029d0010a010110a00202040804010a0a06a00a10800c0c144008010202100a140c0104410c021a0b0c0a400418010c18d00c200c4008120201010480a80204040201010618060a0418022c010120041c401a1201081a141610020110180402040e040a4b05020c140614140a140409080a0202020180140402020208140801200402100402060804045002030e025114101402100410120c020808080c0214101202012810011080120404101804101102020a08800568051002020e01080401040108122002046812400c14800102180406120c0201400204020c0824140c0a200401221404151408040840041208120c05140a14054c80d006020124021008100208102a022a12060e02040402800404020c0ca0040c1801010801040104020210021c01111828020404400201081504080424010214c0060408080c02040610080208280804020408012c50010112020244230201140401040130040c40681002024e0108020410022088d0010201020904301408291408020a0401080204020210401d01040c040c1015d008096806020480a0141a04400401032001190a0c03204c04401202140408020a080669081b141d09a04c060120020608201112100220021c12612e041201040812021a02020402,
  0x2040a022014501202080802020204080a014e801404010c0c010412c81901060202585220080e4004020a0c0801011411208002030401192020010a0801021601050304480c1004045802040250282e040408041410120204202014c004144204010814040102080430041a40200208040210280801042401114048400204d8080c102a02080440040203a814040208082a0c402012041a020204061312250838012a0ca001040402200312085002801e800280020c01010c010a190202120502080104010414081240020a040c0404040406180108300a0c081006160c0848021651400112081004080812100208010408092404240c1202140206d406100120011c0208040c1a04080104010205190c4803044808020202041a0501031012025514040202022010041c1a180201484c010504020801081408200c1202080118040c0202800208020114020410061a040a0b68011f1c02088002040e02142801021c24600212040c04060820040112300404020101040830400c200410010201080803011e0808081602909408040403041a0301010215b0c00c1a0e0110805502280204088006021402080201020114208050100c080e0c0807190c050202d0141808021202043c0308101c020c0c1203020808200155300105440a04081e01080404041010020203a00c0214c0a81a100214060204102b02014c020c0102,
  0x2c030411041e0114501212c00601020840021216200440200220080340040306980c13160108400904c01e08020403081c01140920060116086014060402d01f040114c0c002a0020280042ad008081402011404021602806d02080c04040409c018121a0a02020a0640060e08011204181d0202030630042010144e0648200402801a1a152ad00c100610021401d002800802c008031c060c01021a040818840114249001040a042012060420020501100810020434040408010c0810050102010e0c1201540112080c180c1d0802010208060c010a01080402101c0402081420026a14010c0805080620d0010102250904036b033019400408061a380c060420021408030605a012900c01a010020a1201441c010819020250120c2002a00402091b01200402141208030604c0061668020802900401020a01020c1210061c200a0420010402013002141e4004080802020404dc1c024001140117010a081402024c081048010408040602102003021208021420080a290220040808041008041a021202480204280a02021002011c1080140c02081b1a1008012c1c902008041014200204201a05c01a1a0403020c180c0c0804021410041201480c041ea40812140801040e600404180a0a1101020402060c0403101810900a121c01120a1001181858183002c00202100618160250020218111020101002045511010204,
  0x11204040110100c01010612020208082090060a081a060408010c089c01080c10522a2702011c90204008182002020c48102004020a4010184004180406011c4002108002040201022004020401181e0202014e20040c080840021902080414180420080114100240010410c00108a0090a042c400c04010402041c020802a01006101e1804a009011230900410082e0c02060c101240180a0404280a081c0208021a040140060401040804140102041c141404201c9404a0010814181420010104012e0808060890080c01020144064006030401180102a8010214020514530220692d121208191202011c0401300a120248180c12021202040203080401042804c00206021204168001040804020601010c02021001d0801604160201101e0116182608c8021004040c040c60031052042a0a0c0401020802021012201014021206069002040c01040408080a0904020a14020410801a108010182006180208021c900802a002600108100c0110041408040e02010108c002024e010a18080209012a100208020802028058020c0102020914020801180884022304020814160512060201501402040408100102901a0c100e020820121e08081810011202085014060108200ad0040206080801040a01081a010402020803120804100a0c90052c028010040c025810900108040124010848129802140202163602010610,
  0x1202040c0a080e48010108020801010c120814040414080210080814d0011212010614420401095d080a04e0098001024201040602010104010108080a02020b021c1a14020812080804601c0a0203240204020820120206200308082008101801501c180402140404010908400180803608120b10010829a0121018061002020118041c12060104c80c0810080402601026040218161a0416010318590c08088040120a040108020902010a140180101a250610101ea0028014043416120208012f080402020214301008080a04a012020ac002100102020201184c01161810010329140103040102010168040828041801141a14011016080202211210250a0208040401a00c0a0ca01402080214651801122002160202040a1018c00c0c040a1229086004010820121206020401401a01690a010c080e14010206081e0424060e01183008c80202011004084014091014021a01060602020411100404084a010218040208020c0410560208100c022204024c0a16024e0102031a04010814c0042c100260040c600c1418010480040201293002021002800104080680020804020404401c1206100410040a6001405110040c200c010c02081c620808040402065108040104100c011229144c040a0a0c020c200801020128164a1c0208080c101816e8280218010240a001021202540214140814020c2e10204802600402,
  0x40414508048031c8c081012080140040208010a0c06800c0a101214020c18020402084401120204040404040201022512050614022020010c01085508030103010902080402510402020a1208010a1812040614a0101c021608021a400a0a042008140103100804c8011012300c04021102140c0308300c14080510200104044001041c010206a0121002086804040c012204140212010602010218180e2a020490020402010801200a0204182801011e1010a002080c021401085d12031c60400c1802010438b89001080a0230b008061019040120c8020e12134c250210a9100214040c120480100205140c01010d0c141c2806101212022003150814020110486f0302181401ec504030401002081402180204040610a04018030404060202100c18021c030202160a0818100148081004040114010216010214020401085402058001040404121408801001030802082b10101c5102a0c0d04c4c0a1a01400612a0080114049002100c02200a026a14021006401e044008901001010206200110480114082006021208282001440104011c031c281424c00118c80208045a142a1004100402050210048001040852070c3306020c0208040852081802010810101201280404010680140c04080106061808080402e0a018142c041c1404600214020401108011021028020402044c011068028008181202061902080202,
  0x10c041c9022041c04100111440206280480060c0205a04ca9180812040504041003161620906004040804b01c080c05220606080205284008401218108810160808140802881408031004010102042c06010452021a0a180810081c0808021e101211090402900c04100404c80206022a12020408120808c0041a28041004201002040602040a020119a8040204801201010814a0080604c0380211040116d401181ca0060101d8021401082c01020c18050114a448202090020c12020d02060226010c014c500ca0080c121a0488040201040202080ca00110110601011840080391220104010812050360108001180c12a892040112200802011208900e02280401062202020412b0141870a002100304161401040204080e1c020214020406045206020103025008031c080202244801020c0114040251400418031a0418024008500338080104200850010414020214040c041402020202401204161092a0041c1c1210020c120c02020240040454200110a0140128d002050c01a0020802040a1c08040208100c04084802165212100202400a080802680c14040318941a10780204021a0204122c1c14121a021804120290120801a8101006060b0a07020118220804a802c0201a121228020604010810020c0822020201520408061403021016010810041001022a012008016a180214011108011c08035b01040414,
  0x10080c08010c042310301808c024042808185012c00a04032c011a1ad41414440414481801010404012848041091012c5010040210140408180114101406011cec05060c04061402051410040801068a02140229020c10080401301c04180418d018180201033008080210841001a0901c2804120e061844b001041c0102040190041c141804060c04040240e81601040c021a101018480e0208121a62011c0404122c0203060cc0c018100218420204520604209008020402010226a9128010101c0995200254048008109102c0011a0102062208a0048808282311140212950428401201180416500224060590100618c0482408c012440103020901120412041818020a041012c89001080120085108021402140202040402080c29200650061c289108020c2802080210044001294e020c14085401461e02030212290414040c030401080225160a0408020420010418120c031e1a08082810140414220858184c0c580808040c200304020310e44c0418381003040a02010c2c800201100409028c01140810200106020850020a10020428122202056a0105103806242814050b0c04081a04040202020c0204d01401141c10060101080c051214040402090c260602200104040208140c190112020218912802040608d03412041c1210080418039010200201011a1c40288806180801042028284a0260101e14020193,
  0x40204020a28041504182c08940202221c0422021a0804420c021021142302040208500c0216045212c008020410101002020a080820a00a1002081824a0041a021c80d0020204020e300a18060204290204100a1094040c02021a0c20020460022818280404080c0228020412042802800420402018d0250c040c2a12120e1410951c90101002049c02160c14100844148040261e0455022c0c2018020214140103048006030a0404061808520402c055100804122d020214601854141e020c08540840200a08101802541a04042004020212040802025044022c56021814680816ad0602040814480402260830081c1430081004c41c211c0a0c211c14291240040c04121812140218081cb008140850021428048902040423102106120a02120223c0100a04180c022a9102180cab4202365102a81c0224090c040c0ca01a0a0c10200204100202020c241828086050021022081808040a0210140804481402061402021e060412081404080410042004021004141a25020210080612042204100814020802c04025082c181a02aa02081c10120c30112010021c0806020404802206090214560c1414200404026891101420501402c010240c9212042008100491aa202a0420200818141e93020804022a2c11141404c002064a0850162618024c2202040202c0201c04040808024c20094c140218149310022802041108,
  0x90081022d0189010040604040406041604045614100804240420181c1c280416020c232498050406400425041405021004020404040a1016d0041050100210040402520c1008148002020402081004910804020c040c04020c0808281206149640140c10040502080802282a20200202101480101404500402020c6804050402e002089502021804ad1208901080020414120204d00a04081004080412042d04020412c00c042206020210202802101412298006020802060402142c02020a030202021002021810165012121202028a12d0060808022010084020282c06021004083a0c20520c14020218022a08a04080290c400204085212c002100c24020c080c240280241802181a20d088020228080220c0020c02120202941804100c1620289402a00c0202120214080412205252020204040c0610145404050420881c8da0112002022012121210a00240031802041828403423140280040c100827180480291420032a04ad04089102082010680c200203022424e0981204021802100c0a1a04051456100c0414040418035e050c040502160a089818021410050206120212c004020a0608140c08240210c0220280940c951004201222940814042010081110024804023820060c082c0410141104021005028502020264280c0418040218021002280e28060240080a020888c090201006180a24a0025a041c040c,
  0x2081c120436a020101a2e400418041018040c1448120a0c060a080ae006020402102c1c020202180202142c16030214960214a0020608022809022d1404a022020c1c02040802a00420142c0210022a020314041010080410040250041c0210c01452148004042608c00226e0020810120c1004a01202020204109e0a1814a0f0041c180820140c880c0cd802045080062c080380100608080212049f18540c26082904140202c00214180c04020480480c100610260204140214041405042054284a2a0418040c020408081a02900220100414200804c8080c125208243c280202540c020404120208100208043050100606964008121c0610020280101e02028012a0220228c008081a24020404121012120402081402042028020218381010185b02040a182020024004120203126802040404122002181006542202121402080204200804040210085003050c0c228004201218030528080c1190040250c0181010140818100802160a044080806c1810602012042d10040c241006022402101a240440140816911464141418261002149802040421020202189204041814022a150a040240080208221406040618231012020a10020c080c954c0222041a0c1c2a02e0c01802042a021844100a4006041020082440880205600880122a06021e090850020a40020408080424029402022a0204242910041032081c020c,
  0xa2608220410080a0402103af0060214140624040804020828031852122010022018521104a0125c06a01020141803181804040404100821040440520202042f0203100802400c040402201050d0282d0420049504120a408002c0220e060c060448502ca0400808d0848a08020c80040504025a080280880228081804021008221018220214181204101102c002409604041c0c10292022188028241c0293221408c808a002060402200204121002c0c904120390045004040305282310801004165450200a040498021004180210220a1120400204021014022c101810142c0411212310c8a01c03100c10040c02061108a13412160a1c10080206022c0c10680a2c02041093041408020440c818120202500322183002102a062510022414182222240c10881402140c08080802526e020802040402020604041c0a200814341010e0021e020c34082c1604121006041808020402180402020e4c04102206020246c00220960c1c0230910c021408102206140280280218020c529018140402120816081c020c1210020c4008904808a0291102089806140208220404300210040c0202020204080504800204204895220c22020e04021a1c021c08200602031022c102020802100a800c040220080804021c0438080805025a1202020410401218061418080202200490084004c06230041a950208189002042208040208,
  0x1802080408200408020808a002020210182009b004080284080808050440100ca0049b901403062b020208141010021c2808120410020404020280086c02e0060214083002040c04089008281402232402020c0402180804d040030c082a1840c010101c0c50480404060204e002140614201828080c200810200248062c0c060450048c18081210e002052c100c306c110404020406960204c00204c80404141002080602022002020a12121ac004900810100e9098040230042928c92c044002481004020c1012801080140a040804020280c818021c040c101c351008121002142d110202a0101040a004121002211802a04422d0080c04404081021c1c12020c088003a004100c40351880040a045002414002142002281402241808c05c04482a0c100c04204412940a2a5002c2560660180202180e4290181212040310420802128012200202041a0c040848521c400350c81804200204061810040444041448021608102a9902500430020602c402406c0510402c08030618c0050606200460180206800c10600c421c40802a01205204021428020410802842080c080c082a0402042f040804040c140204201008041208081008021828280614041403549204020a0c02a0021102082a0a280204060422c408060a120252905204041806220202040202082008080880120652025044060814045c180228020402a8,
  0x210102820080220800a1004220402121a022a0c281a022414022e12c08a10100230c0220808040408201006240802221202041403041c0830100656500202580203e00202021829041a060410020428140405060440284018020391c00c0a8c40180c020202020202021018401050061802032c060c3810081018200808041203032c0a18021a0214044006020202180418142c080a02040c0802541c18281020026a040802020414180408180202081a1c1202060604c01c02115e1e02260202211006020a0408c88008020408105804021a122004301804040c40220404cb023424020218181204085422181238140518184206020c3a54201414c04004200880520602021c0848c806500212081014162840044e400404201c0c208008141c12124018020210800812140820200c80201002100402043602020c0402021ccd1034043008020c082a080408183204c0140410805c220214030c2808120220024004020402160a10204004c8b01812502410280440020240200220020926500204088002090c04020a40023810020403142402021c4023a00c2822180504102c0889a81802030402020cd01802020c5808022914120206a804189208140c0208281c080215a0080802280c08404c0804021a1412080802020618545c1112145002210410020802100410080210800830022094180808181402049180203004,
  0x20a10102029305404c408800404020409082cc0205603020c060252029020040c28122302081416100202141c1c0221aa161006a01008040402020814180226020420c040020808280804c90220042440082840020c8008041008082004124820805014012a240604022412c002042054260434081418021002103f040a06800208140c30501204200220520c0804141030180218020a04e02040801202041818102a020620600203101820120202502a4008340880201488040408101002081024061002901422020208121404080c104005108004048810040814100a100c02289918021c0228021010020204021c802280c1050c10230202402402100502d002060218041802080c042440101024c10550880406048080042c12a0280202080a93041c020202040404121802806e1c026c08040c06809e042a180808140c041014084008080c0408109d2002040802061c100204180c02a0020304141452020295025202040e48d80806020202026402c054050402981a021209801008180c8012280404040840021a04100206282602081c0206042108020248184020221824221002201a040c101c522c8004020c101c08041206061c1818142e291a80091864c9c008503d04b022281c440202160328080240212202020c541612101404801c0a029008021204041e0818100893201444104002241804028c020c0464,
  0x2021008029a14088a0494140434041c08082840024a0410ca02042818180c1c041ac2182004c90404082aa81010025494041c0402020c0604200352180202260204080c04c0180208090806100228c404060cca20200c080202d09c121a040268102802051202180404124410100814501cc0121c18022c0c0208a8021028040408509204a80622401680042022020202a012049498d099880892140c06ca0248082c046030240808080204508a40048c25100808d00202d006062a508006040306029202100802080818041850800202020c0402083008180806040808082804c0ac280222041204c004180404100a10a028210308049201040424160808140810101c0204100812942004c0040c16084028082a1208100202121a4e4004ce082d288a80240391020806080320029654041860029602080202020804361454080c08060204042004c0100402042208112c1a14024c5020080206050a1298100206cc0403040402c0021008d0800408680208400206040404c803a803809002080c18221c120420901c12081414060a020225a8022a14132e640322020308100c40131402020288041c80020410022096082022041802184e14182480081805500299100434400208020c1a0c040806040454e1040206080240080850100408040428082408040408040c20035a2508541608101c04043a021004214202028c,
  0x1080201408c806c8481c021004180418030528040810028812081022481410100218222c04200240122008021c08021422040802900402a0082002181014149a04183450200802020808149304022010020609400830040c100410900404121880120404180210040820041214054802284040a8222402050228223402140420121804cc02400420a44808161804202608020452081c2c201e04082448021c1002082c04060402081022291418020418261408141499a00618028a884c3c400402241804041002081a048a0410021094a82012101402021c9604112402181c100208ca0a020403310210020c1c022030080290aa10042a14040402220308281c2e0c08020206100402101a50041008cc1202cd410404040290141c1c160423020804c880100402021806241210031092500448020602160226020322541802c80808080a0240060204900a04200202800c0226360810080620140224240c04541008441014480208c0a080045020061028020208044a0498c002111820020e90c028281602140202901e1452180210c2041028200214040c48020250040480101002942606041c022528180402100810ca0210024c140804d00610601c02041c60505016089010030c102614110402e40c06141a04120280500214cc16910cc9180293282008080a1002040404120c08e502904810080826341802040408a008,
  0x4020806109030240304080404040610080298120c0204041002144a089904804008cd8040220404581a544096040258400a38280410381258080610060608240208040402121402081026101804149c04021204041a1c0214080c33040a1294042048110804081e18200c3cc00202080808142c06080802600620960280021804101c0410401204520610184c04081802441a140804042c0204082895063f1004042c028020280c040408181a04021098185002082c0208120396080a8008110224200c02060a040408540414100340100214c2100404040410025060081292c018cb8c04921418a020040412020202180210440402049252100c0410240604020250800a80102c022802180a0518e60602180250400212040c28088c14181a0a9488289002200410029424940202229a031014204c04403e14042a920228803210180408c00480105002164004100408142208888a2604120406241004c850800c160ca440244008c080b00214114240081494030c0c020403181c024408900214022810244ca0143405160804041004208c14401c021608d004280e0312089c0490040202200204040c1c50022406c80504c814020818082822e6181204202810940c0692042a080506102810101410291010041002c8042002924a4c1c54031c9206480250040418020c0422a00824020824100218219c10108a040402a0,
  0xaa02041203a1022c082a560820020210380410540820c00404020850a0100802202843880208028a102424421818802ac10418800804041010c8480c100804240c125402140214080810043a0490042202022c04021e4020940204120c280828d010e428060802400606040c020228062422080412220802808022b804400418020450260314020868041824d206040406261e020402400a2c02045012046e1488189e020602040a04220814240402805e122802029a0410d003480e6a060a02029d18e00298021026402816a808080820080314021804021c0c080802081a6c02059c8a020c02280610040280100234901404d21404982a04101404029c18200840580404105a02d450060aa08408120602525c0c2cc88004022898241404a018189808801402140820031052a802605003101c021002081c0202340a021028101c1cc00516022802034440024012c00410040420281c04021402140434102840c020481c0810041ca818080220800292041454041212c8124003241420600804240692040c2004181020049612049c040221180222100404a0206c990202121810d50806021284080a1c90200512a0a20c1810044418901020039c02039c06021420ca024408080c0204180218020404040804021440080802105026044e2102082418062402040420120208022e02ce0412980c1004020cc005e8060a0212,
  0x1210180a041c0222a0022218400402520430180c044803124c14092c08284a0802989292100228040230141410020224540214080406040a58020250100c02480203341a020210051c020842044004a0240202a80224521c04c0102c204204344018e8400c900208049018140404180411080628060a98c0028012540202060802141432118c2004901a2802020408a220021a0412a1d09c260818400806c11004049c04a002060804040410600404149051120802220204080408a8402c4802023a069c80161404040218100202124242020a020210020210242450220240960209a49208a81094061208920c080408041022281244209002084028a8200614401c080404209504080c0304200808040220220408220e0408241c982004022c0632283280200244101c1c0a123002a42402d00a101c4006080403285011020a420804e01408400804181812080c24104204211012209c080602054c0204225e0402b4020402180c20280c18101018100404a08c031004104002045010041280040840101404040424080540080420040a082402031a042010c804900803200410022c080204058a0c1402e01002021492160426281206181e981010124012021002203004800808f00412082408140826061c2a022802181004211c0428442c200550062006502208048a9010284002582002641a1c042640020a3c0802041a,
  0x4e20040a148c04280418040840020208080ca204081806061ca8022404021810101026854a0320980c4050042c03020404480802020c0210101804085808082e1094502a0c101410a81008a2260802080204120202285014d0a0801002284c24082894101240040402080204400208082290122404240424e85202ab08300c100824a01a92181804c41e03180802204002c018045016880618400c2cd194141a02082a0c0c02800204020618180202c018348014043a0402a01c26a4222c030410280880020402289004140204020814880202081804021014025098140818044010a92002022826020210c004020258080206305420a08a0802032c04244008020a100c06028014c6042a25020c141284045060182810100a1c0824240402041820cc10201002080c0c0c0c280102295c22e92c03041c321e020424641810902018122602800c400802a51008041024100802c43024040490188c380c1818180310241006100c1010029c802408044848204810280402380202068803023206020450080402021404041021480a40700602a1102846042a0202106cd4901404100254080898089204441cc01c080510d00c08848002025452089ae8104014080a1894080412023624020418309405140608062010030604080284c8a488281020069234100802a050080804300c8014a9189a6010180252881c02c604400208,
  0x614282a045002520a08181c180280020c041418240a02c0440428a580141c162024d22802080a0a080812201c04024024061030080202020c0604d3160202280402061402045004020890140402c0280602041a020a8202242002a8040828a5c0149a4004181830400218280818181c220a264006202804141808449008081802220ca105040c10140202501004040c181c241e182802a00a0402182018261014c09804080422100224040250020204a50a068018400202020210ad040494040cc8100690020c180404081c18020208101418180202041004140648a42418ce201086280228521418050c101802020a062c1898300204a110041102102c02c0020454020320100806d005c4e80250121c040a0412280a10e00224210204041c24922214682a0210180804040808029032040604021c02421c04032810021050940a12c004409030022410080240128008222a0a1894d0041802a02840062248028068d00202d12812080812c00402029c10140a1402a102060806180202a0020480089212041004105021140810028008182c24022c08981008065506080412cac0c605021014020402040202020224800a12882018141818182455109414040a10284a028a140840400420500418040426421402481018041810481c4812280208301208020204180220a812041402240214d1220404a128041c2602140212,
  0x6041828d0a104d702141c084002026a0220142810040250c8080a10c01808800214aca90408501818020208040a020838160414022488030202229650200434022418e01004219204020290c0040c24220321c4440c085008020292900a06c4020960100880082050040402080210102c22e01412041260082410cc16042020020818a610041002a022080804080818030c2410121c080c0208b830d209021404182ca020100c14022c0808080202102004189450c0120210048092182c032402989218028240940402103c1c040c08c018042802a820028010218202281c181012e9940c1002981403080214300420580458a3240c1020024008240818240c020c10582002e0081808200a02081812a00290140218040250aa29a4100604100c14d5200410280408060894040203d414026e8202100840d6021c2cc818045c0408046c100c081418801cd0142894020488021c201810020220182020240ce502049428080404042074201404480202c2025418081404a220c006040220021440032828040a120c041e1c48180880e8142092400822061210c0122c080302802e20c81808182a10020aa29018240a0c980208020810100208101092d2281404023014ad080414109004181428104014520624141052a22404020cc8122810244003240c2002040a4c800c2c30021aa0e930040414181024100408a78012030c,
  0x18c018200428102a06502c10042804944210881010180202de0421db08020c8c021a84320302924a80053a04581802443804801c0210101608102a040406108a080810100e110404044004c00c0220d9042418a508442420800204c002a81428082870901004020814032002020212140910185022102a2408024058182c1006040410d01402c02808280208c008021226040e081c901456922898281202941004400404200404940812100410ca020221100c0c081c4002d0031834ce0c0814a01804ab0204c81c080414081210044c05020404100204021ca002280e0820db50c09c18309008550418202c024014041840c810141828c80204069810181422e00410061404148004080c10c00450d5182008040810101cc0061828141004d5029c12969004aaa804402410040202949802289a08ac028c240202102a2c102440240a1802080220246404041014ce0802ab281804549402104880840840a8600418ca04080c10041c08285604041048400420c002020402100c1034800ca854040518961824020810080520080808081102286c082c30089a0603aa180224501810240810049c0640100c08280408e82a0210ac0a1a02101e560890520a040221242a1806c8500c120210080824029018202892041004080202102408041a3e02145888020210042020180506200204281006501c0240d6f05008a522304845,
  0x3408100404030884e018c8185405021818144c1202042002180410548002289028109c20021c026c080490042410022418020cc4c08002020880049214040456103040080c8030140a1008900a0202a12480211801204814040802240c241854a050e008140a061428080808081124040a20680890206040140228d20460060210202aac1810142c5240084a300204e614082a881006a21252d010584480021c021128905002020418280314200204103c142c141004a004201014e82a28a0100298c4040280422104020802049002141803182810100220c810025404520c6802040118021402200ac00810100c109408041198020408c81804100408403a040c061880081810184008082824040a0c28049a2808180614a0200a0804043c10500ad5020406049002049004082004d0d208029203081802ed4010e01818209a048006100202a003480210a0020802a41028041822ce280204d0185806061058081094060acc082812202c240404140840040226044414cc03022038100420900a0218280c140224241810d0221206df06023002041208101804123a5a04321804049c489a10121822181c0806281044ae0448a0200414c00c04213e040640080414c80420bb24020812a912082402400440ba68084888a0200248104290509e680498920204280404029a6004681c4c9c0cc054100c18189234028e80b02412,
  0xa0a258100292084a0a04180802180414080494500424089014042c9404340218020401c880888c20040252021018042c282010080a041820140210c808060486d00894043014220402201812121008201c88041280240ab0525020d0d044089020229a34801020042808d402100210cc24180410241004040804089004020404e004140602a0140448080408040c02d018240440102404a0220424300c02011c8002ccc0080a24180208100212400804c8094808082004104802240114033c2c062812282004401822140510042004041410120c0230042010800844240110cc0409040c02241021542006c088027004241014581810221402020418e02808142092a2100618480c405064e08c082018940424902028030418102210d080101020580428c0200202201c50c8105030920a022408282a0414049014180414082403028014021804120c48103c10c004c00418981401389a041802042404c83270101002210402e0041002080410041250cc96081808041608e004081805040414400910c8088448041c0428182c0220080510282804062a0a20c032242260041858059204200640101020121440042c0208020603180904046a20080a582410240412282a2098041c18021c0410080440080c141404280a14040204c0082810200408242004c0920c182210180406041454020488540248501404188c04100c54,
  0x9490942414010405082a20200828024c2820c22402181004100208c014048002104802940404202c100420020424022001064808028a02041c028801d0180234081c2c3003081810021004388002020a80042406042c241014020424081818100486e00a180804941402180c0802180c9230401c80101002401020021820061010042c881002c8081010380220085414031410020818400608100280522008680812010408020606020c28104002100890081c080402081828029006083206042830740c030502c2380424180502102a1010021402040820081c44c20202148c02040a94020402241050800410023011d008040898083c40c0080c80105028081010101801985004081404d0c00808025802c81c0422540240063a8810800210201204080a140c104008301828200490e802401002182006180408c8080a4824c04414080308020e02082e200408109018080406c04c080c10541c22041410c20240c48008844808c00428141008080224206ca8022c1c0c0602022c020c040a40204003021008066a2c080c30020418100828140218240c30c034d0060809122e209028908008c0102c10406004040428225292200608801802200320010450102060d002c008080c022806a0340410100204c010082448100238c80c202228100214280210080cd804100c18210508080c08ca105004280608240602131010,
  0x50245205022408240430901c1090141806081204010602021c0288d052182418082ca0941802280804989844181002542408642008020292200a0490421402010202a008140804180810180808180c0308100c090428220604302088082a24282008500214040c840204080402021404180402e01802080214280aa408880810e804100804021c2c801802300404031e0408242098051ca2608498481010a20818060152a004081802101c142402040801200806040410c018100203c62c082c044a10ca040218180c20340c300324c2500a2404300802024003045c540c20d00802a420042c1008100888a44008020c22a09098804428804004022428080618600a90040802441c40040860041048128004340424220280189410181802081828140418080806200412d2c008040294d00208180c2c0644085006282254023002105c2802120250843408180840481020082c2804343802300428501c1001c40204a00420082204185002140480101c28180a1c1018081008022890502024802001280621282040441814a0500c062004040420040c180808042834042808500c028818040608180c14080844020a24d20c2890281c04842a0408c858040c08202890020210281c04401418a005400a14020690200420200202d0140802202420149004a00408200c080a14a0020408e010142401900408030244d008061004,
  0x409aa04183002d01824221410040214129092100804020814181014040806802828d403500214040410200828302424203818c0040830a024409a24a804802020a86c24820a149012020c22180211302a041c040852081810060290c488109002989026ca2888809002020810020c205008902850100250244010d412981c0240081002208402142c040452180a03e840081820c008c80614021240082218184020a040981002020208141028180204980130101c8004d40c08a6a86c1004c002ce7420102406c0080418182802041010a0d84804084a041c0224280c5c2a9402100401040410380202042618040220080208e028041488040402020818041a02140806020818261004949c0802181e84020828041404802822062c04020c920206052202100410a01c9a0814280210c440c0030202181850041010183004c2050240100204044002046e2c14485020800640c8102e241c0418069a089004080824981c44080c18d002a8046c022210040820e0044028d2600208050808a00208086c2c0604061018282028400820c00502010e88280c18020a305c540406080412560804180854083c1818202c0518030410c8041a0804181828091003080c0614c808100c10040802480622921050080410560608400c1004349802c8225c02043602300810a01402581010021814d218d004c0485218d24402d40404020c,
  0x104018030208028208202c10080804101008300a902004a8280328462442040822180124a024a20210029608501003082a100802100826040c0204984004a0a0c0022010042854200408261014031009180c061402289c0408020406d01820050408280814040280080204a44004084014180264060804c004400c94040818040240104828042a0c40260a1060080634048820040424400410280490041826a0040acc06d00830040448c028444002105024040224121006540208d050085204109002080204b04080089248028828100680281004200418041008d03802221002900184103004900c1090985090029a22902824022002301002223004940808020aa8800402100a180404b0101808122020541020541810020c2c1404081a500444a038580402c21c0840202804029c0320500402540210090202112408409c042806e0301002082ad030120420821884184820900c141020081014089898900208a40608200218100288c0e020180490a0103050021210100203e880058cd21040b02108020420101898081404026003182448080630260440142880021040542106080210061c280aac28a8a0080201201004022a030c90048802208050040c943068023418220c8004080820500824201414040412180808585c42102a200804d00484041002100218a00408040c9002900a940440248808281004240408,
  0x40509484100314ac109824049204050c2002245c14962004482002d0048080069830a228040408300c04144892900e11d41802400290021428020a080410100620ae501210042204080208d0140310a21806280180051c021c020324184218e80210c82424c8082002022210100210040956100110081408100318d4042402201004189c0808100cc40a14400404103008082ae02414160a18180634081052184008a40826020618022c401004080280a224045804a21c040c3004ac5044040820aa04080224ca8404a0125810220218a88044080202040410044080041c283002201828402808a81a18041840040228a29248029808102402041002040804020804021428022c0c4c102838020404542402a22004101006d0100924084a10182c240a10180a301c040602101c0402d0a604040c080418020818403c302204c0e008200828040c1206242a0820043024010c06c0042c240428082008054456980202a4221440060c5a08900402240804a40808a20c1090050404042005100c1c040c4082101c1828100c0808201004d424a00218022a041008020694280202d410d0090210042004081804e0104022049804240aa0041004a80834921250281058529c0114c804051808461820980218500850e010a0da280202200807521c2402182806081002801c02903002043010081024a04014300414401808202802a8,
  0x806280218ac2e5810020924802804d00808a8200822080405308801040a0410103e94100204d0021002d00802240230980448400848281054020cd0680504a85008600812043228020c10101002241208102804029c0898020818a4449e28a654245008203404080404045420200410480258508c5010d41008106002120610020410d02402340404048010c01004021c18280214a8a0082410a0062a020210c020540402024c1040b01814a42402020122040410480408100824a8d4108028022404a4082050101024244004501010060a402480342a08140224340148245c1060e80702a00c540c181824081418a0a802a29404a080c0020808240c18222044105010080414181808026010086822100410a02810021808100418522404b8240182d2302008a0400822040804a0d0de062802288005501c0204242a2c068446180820022004a0a24c44480408c01030b2242602044460100230241e2402a00820080428d0180a1002041a08104010e8082004810c104418040ce810484080021208c0100120802c205004e0120440220404ae1004140854400950140c2050a2068010104040204024061022060c06a224103820120420961088a8900801282854a0500a5008100c1006045a04040c0840a8d00420c01018082028200c22aa0218a80808140208021810304080ac4cd008a0d092040454140226aec4020808,
  0x20420408081828a018544828920208040404ba184818980a1004280588080218042adad6021014b608042840b62220342828180660100818104020d8500a10a8b028509c0a040202140424b81804080128903ca81a8810ae080210d8140240d202282014200804181002a02858092818a8040418c858100a02ac245818ac3008906058c80418040a0810225254040802108004d01018aa149410204010021040028064240804042c080402108e0202c09008505418101406941001d25868040204aa6428081804248804c048240204da10082c08941404180822601090102498242c10460404502402104488181004a2841040022414d42006020856100842140204301803045004603a282820101020980a019802240480103804604808a008100202041014040810189848101002c0dc04445004240410a808802c141018d0802020a002021406580622100804020240aaa480085422080214501c881a0c58042690142028141c28202808d840061050024430181008ac080456301040040c8088681802200210041c88d4100c04010210ac8024221004500202c028220210d04005840c0410040818220c048028282008180c502a1c04182218dc58100a1a0cb0a01808040c401024aa485020041892032a5a225028105004240a04094c08300201440208080a6002aa5020a05210d40c08d258901048d2a004d4040204c0,
  0x298200402249412120c121804080240040c096c980202380e0220a01003500c0288010c022450340410921480030408180818100608202804a008441402040840040210022210040420101050041814202018240c901090244008caa0082cacc022a834080202182802400180101050092620d8240408d0022820b0082002304128842204904010ac200218c010045e18a422540844203418122808012802100810da02040c1014029028185a020210b81418c0044804900404b4b84008982808b2201420086040568094090c042812200836a002020240082809c4d84448dc10900a8104d608a2120398b82402200404a00140240402dc02801428088822020280dc083010246a10500c4c145004081004880208941022500c9601040c20520404cc08300a0208601401a8281802d2140224080418040a54a00472540304948010020402064804241820501850280948045004020abc08041020201c20d0988040a8c0b040900a5030081808021052ee2802020606040810084a6002901080020c10a4084430104c528008241c0618060403201020080558100c282a0310100524e8102008d8082204085004048002a0041806201c3c181020a803102826024094a82808d4089004240852a2020254900a2c400204140c0c0434d8deca50be5014d604161498060410401820080410d004100902806424ba0220d210100410,
  0xc00204840401109420209404600204521020482c08c8a022602018404028040c80c80412021060100480026a509006140c0828040412020828c090241018100604129c040404101808401002241440e0060258041030020284021028205c20203001d098082a8c84180480220802921062b0500804082002a02030025c2004080404d6e0d42c1422ce2c08229204d04c20081018102496103002102424a058480848110820080e0820042808960220084024601002040810080352484434120808d04002040202449a0c18260102442024101810023203c0182020c0040c549c0208402403180494020402181410044ca014400c3004039010a02844201802061050700428042410a01c20481004c054c010010406a004060812045010201418842802400c0404903204020c241020800302c818081802085240060c4008823008149820020806ac02062a0802041024201804180801501004c20224200250a00204e208180c200260404008c0020210f40c109048244a010204800828180a24023804c00c040404683e0844983406d01810020804080458025004b0180808502820b01008021002141284f2120404840a04104004a4240818a202d022060204200cc00124222812080248261230025018142010240288e804040490c224920414185a0a10c81004100802060494e606080808323444202c0408200208483080,
  0x44040080880a04204180428042a04280808c8301c04100c5004880410882c2a041201080804400804a8208022200224d00210080808041018402802581402064008c81c044098a002040424180208080403040104202610c020226206c01c02c09008280428021002022420d00224202808280450c008042421240104140a180888300801020224082a0804c80428012810144004a0046024020cc0502001180c020204d054281810241052982002100426c814100210a014021801088c10084044040204520880040434180810080804039004080404064002103092189a0402300418c0582805100608090804081090180402a82222022004042010280401d40450042408011a1c1004040808102a02029408040404d0480220c01014200214024801104804a404209a0428042002020c64540410029028020420a810028424288008080ac0241810242810280830c216380c20208428280220810c1002300214029006402402103010221868281cc824c01008102804280228100c502410040c100204140204201408100804041024024098045204981410040c9088022c94400218900408581080081c080208c8042220420438402c9688200250202a022008941802181018a00c105a1810100222022201201040140808902802901004401002081004282890a8200804041080e00424e02a30024402020c0402020418,
  0x24041828080212011022140ca8040412032009101448101810202c80c00810500228020828041002088890180404020cc0143480080640180402020240100850089850c022029820184420100c0404080404400804c244060408089020022004202001025018100450048020e0021008d012029c201008081810804004202214405010020180041418141850242002041801021854224004102002a00880202cd00608640806041004042018c82014a0020206a0100318089020c80138180654041048420204040a10049c202002b0020894182080041610880430040650889c02200401020808010202801008020498280410010208508808020408300208280244082c8006202434a008a04080a860901404d0200a10500820280214202c1808100140020402c00824091830880208020801040208040154022003504804064402020310120880c002806010043084cc941408c828500418081030140414020c02021024c006223c24041824102468050440ac02260c08020404181004282a1818c0021204025c102830281406020140080204048210281002249890500610040aa0400810500218743454500418480424040820140854c820020528181414803008588808900a840428023860100622083a10400206280414c0040203282020080405080810020202181058485210100802e098241898080210d0102c0404,
  0x10445404020404012028585408100450a0049828842202c0221090101844041002c014010410241208809008d00202022440048004c0a802140214043404020404100280020c22240810101818042c402c90121802c002102818080110c016042810040a0814084404042008041020149008509818080848109028d00404181c5024444030022c1424284010101810282402842810820c041030100288920226044402280404041004080280800402c0031c2c80280414028c028402c804010820d018042004102010103490286010503804020604020c040c8a245002143a100221029010282014040884844404024408700202608008020202100110d0060402010404088c1012100404d020805024280804080840244828121080042414283c9082040480a0041c6c04501210040404301222049602082c040209281006a002082c181018080488901010020244082294204050021004240840c45440020210880140400404481808402418082060d0014ca8240202100660c0c0028880240204300430900406021c0448a80202010808840203012802a80818249202402005c0013810020804280c1008180240680834180c541c90181824900424a848406028986a040208140410a0588006281414d00168042a0c480c0828c050909c98600898225402080a9804a4142044140408205804281004a80202240408180208,
  0x804d0c012089004241028c0021030600828282c082402d0028080d01406280618100c01106008901802029412200830012424040402020408109002c80204020428cc18021028402804140804022c02b00628c0083404066c02200218282404602ce88848c0182402040404040358880404082440920412c00c080424181090400464020618221c1044142818082188040422c010922410c0302418901814501898100410020c20049808a6c00404120c1008010404a00208308403204204240402402802040a04580860503010082080020c0404064010100820041008200404100801042802201838111012082024a4844008201828020808080c1038a0400220040810405010b8102c9004141428c080041802280404842a900404080410582410082008102010080608140202010804c80c0204080402101002c4281040301020c82014502610049010301424042e08088810961002201020080804440802100ca02602041490085880020806c0a00c18a0020810201402204004041020480c98a01024022e482c2254e0040908281002085030a01810080c021238040408c802801002048006280508acc20804010428120c2414022010a8022c0112042838c00610041226100438529cc42010c2022820021002041002090224c6c420028838a0201002086002200c02022c020205401240c010829608081810200c10,
  0x2050048002300405241002101c9010024018045080c81802100394021c105002409804010202055818800424508a02c00404101804980822280244a8201802020410402c18cccc0c06948210288010060418101404c81210080410090840221010cce880302810481002921260102210010850982020cec0180420d4188802041006180224501090043210081804202822109020a4021c019032020209031218186002020202300404902c10c4020208100210c0200802181003041028902050a0540812300c01180820222834041034c004122404b0140660900288280822a402dc0808100204011080032418182402a0100380086034d002020a0c046004886450481024209410d4080444e0084c5004040402902008081828400402202402c0080c146024a80840902040240402040402c0c004108002040202a00604201244240250021002282024289a022202202802a024c09804c010042002108a12a010100a0a1008281004088040082050180480289010020824201838040414a42012089018300202064810200420180804080430a810020888840c2802049008a81010018a100228200c40108030020828062254040a800824ca011203900c2a04225801220810021424a00418900880240206094206040824040c2003042028141004440404040808400888a00298c008c8182290300804041002020284800404,
  0x58060808040322021010020808040402012401022428288828224004c20504040c2404d044200402280408083008020424049018101008042804040228200802ac04501820a0142888c0100202180c090228018c94c48084280410a80803200404a8e01818040418244008185004d4280224e0408804a0041020030210841209029892062020042010222040680204061008200202220210804024a080902422102802112002c048044030040814102412045c144810400204040202a610501810022c1002080420200402282420025024049804080208d0d00888d0149824d4c0a401060410020810445004480804041014080808d4011024d00802505810280402ca0808035010c01c28281010201812020410a2031008c01096011420a09424021420241408d80c44020a20a822480802e402021c9c14023054c04450800c108020940414d0a0500228012028101050a440049804240c0310d890882802c420900248040584202c20282090083454900c08681410b002020224900240080610205050043c02101010200238400122141010200828880850040c109c101094024002141818545404d028062c0814e00240202802922001140c08091014100540020204100410020220019e100202aa04020c5a405002020402a0025002d002e0240201040224200404082c04084894110804a82214800310c808021002800c,
  0x1818500c1011400404088010c0501024240402502020020194044809d002020806940102029018b010209050a0a0a4d40102040480204001cc044002cc201002100824bc0514020804102024241002402802109004382408c802c804cc8828020490c8042412021c1002101120024880282c501004600c045428280404042008182124800204101c40021018141028242003200820100804900228c836940418200608d41018082a041890a0880220240802404010101c041002a8012408840404022430182403083404d018100410012020205050200422a45002e004021810c090060c100210485a100848022810220804020220240402c804280204a840940888a4041004c8c040940428900424a8c004c050089024202420219090942834c0d404180208080a5028d004100404040208040810380424340810030c0904040110ac2404080260102428a0c0502802408402201006109820020303109402c002900102440208029004588020088090d018042804042228101020a008c84094220198084802102438300340182828cc2430108c481014a0981020a8a0100408cc281108200a08088cc25054c84030100404400820123404e604a010e00210082480582a0602011008042190d00204288803aa4010c4140a1020200102a0c806040c3009304002202a0820900450880808200a04d010a8400c10280106101818,
  0x800448804022180810d08280943802201410102c24921040604878880824300402c824040802c4d02402c0c4a01030042134d004040210a01002021098c050020230d0800408600c1020101468908028280654901020184068182004229c586820200402c01c02022440440cc008a00614010806200408040210b00254a840180420a00208c010140c0428241810d05c0202080604082002684080029a2c0260a0040a803c021410063a3018a802020604025c12020210209404900440201004a004e892040210a08008882408045408202ca28c100402288004a002100401bc020808020222204480080850a0401406b4041090a00422480810300404d01010a040d81002a0b008281002a804201020902402200238100608040402100818a0440404502c04080222081008241804110402a8200820100a2aac900c202080d01050110890240c18804094040820102802200620100828040460200208201806022884200290d0038020948a0802a0d8081410c082306804100280502028042c0898d410a0043c18d08c0ce49408d0081818051804881010380404d01422028a2c5004501402080408802021c024080602082810042020089608022801020c0150200909881008220828022460d01420204028202010040218040210101226a820020488041410285040401c2422010411202004881810041804140901100404,
  0x90442001049828020804100814a0045054a002080420220894102828e8201010a05002a4240801e00c0c249004020410a008480802112008102808042202040402081010100410048002102018d020043410484010a432268002800292222c144040d008200402d0020802280802101820080802980808a0800210a8182805100428680c1040d04888228010280802982890904424040808808804022c1c042428d012280808041810148c102c80025004041002a0101040980228061030082c02022802242450201498281a680490028008082008040810d00810dc8038a80a0820030424500c24040810040408021448040202803620a0108408482008142010286808a090031898020810080802040802040290180410080404038808102404020202340810e402a2940c1804020a0406105003281040200814a0c808022428184040049228b0028020a00858a024300228281404a8012802c01002060210028402083004020cd002442018081408a806403803240808d0902402c8ec48101002221401300418c8508044d0041038800204a008341002907018040804089a848002540810a04018842402580202c01403600420321050aa802810283892c008100402020404100408a09220080450200204020204c00a4008dca0100428380414dc042c84101824100a0a041020c0040c38c8120404a00402080a04200422,
  0x18202812100806090438c024900208143410010c10100208081440940410084030080808a010840108402024900410b04210a0080cb0080602c024b01040d00224b894028408341002101002a402010110022418c0d428502ca040401008d00402a00a1002d0080210080440e00240c0e430d27030101864282420d026b8280a10202001a404042c1084109a3404041438101004581408100488900110081004501008a02002042410220650a2100202012410920208244c04021002e8584008024094180824020818c084882442100820a028882818483060d8902404584808020448b8020208010410080860180c90b8201001440424d080040218106001980890500608242430d40c24a008080842d0020408100c0208849018a030101210a208111810100204a0c0020430c00401020c2009041012061010a030c8040802e050288820101c080808d044021010047040020218d0242110a09410108024d0d080b85080a050222440029202021010c00c682003b00408c0020604040c0624884088b8020830506822b0909820a0022018040880224004020420909228082854500c101028102034a828229822180401045050082440081034b402a0341830040420112002140498400228d80810a828140204a802282044023008010248a858020110100404020408282c98085420022802d0981a984012a0080208080220,
  0x4242048022004034050d428a822020882020590e020080228020401042002a004d4119040a61818100ca818a420040202022224040430c018a8a002021804088808102820049028041c4c243a02040406020c2008c0040820020220180a0804501201880202104820042002081c58488090104c903010409e403808109024940260040ca0069810801408804022b018020198ca04902808040418c092a0012c84280a901008012802c004cca0021014024464102804100280048018d4100240040801200210c024020ca29002c0502818403804809028c00220480401241208c0140402205834e8201804a0280420a0800160e028a0241006020801088030180240100408022004c00850a00828068ad250064004d2229008404c030c04242090010118a82a081828c890c8040240010404020420920240010808020840140430c801080418040440d4406026240250101002181001020810d084a050a0020402020108200401282010102080200480d8029802844080145402c0e804080208a808280130010c18202cf020080890180290032408010801d0942002a80c146c01c012062402081024101020d002041001304001503204421018c010903028044004a4c4020424221e28018090081250404030682408c022082040080412a2b89818a024940850082802c04002442004c090e024a2080250a002280408300414,
  0x23010012808500848d09c60904802920c18d05c0402020420021022100410801c020202020880402004285c9c8008a0032210080208100a2c20a00424300404068c8c182410601880060201100808011020a00210801420106002081020100840800104200810540206082c200208400c08080284b0181028044404142208441024a8080404980c142018509c18505c201420e001843806208020a4cc20220418700208c0103014049880681084040402284090200202a008208024d4480628a8088454020208080410989aa4940c90849002c2e0240220a004180890a020a804a028c0109004042024b020940210800112100918a4320204042802025040040208040480082424d81c489044d2018c1082045002441806b01808021002201098aa0824ac8003081080049ca402100c02040220140a02041010c002d0105c881c3098201028283624082030041008221028021008ac30145014285008022022402002049604540288102804800208240804240408800418600280400408202408104002029608041002a410c80210082810543405c018983802060444202802a8020210a6042a2460081010583024800424502218241002a4388006d4099810a02008011001101404200498ae040210201802082010d044200210029480809002060204c018188860d4a0021028100812025004940808022c10200a02280410,
  0x28809820080228021018026c02100202a808044824400404484090010ca0502002d20402b00421080280085038500280040ccc5810102c9010200204e40420020220a8304002240202280c94180c04091474480134b810081008200222a03ca8804408281c4402a00428101c6080281810985064d402100110282c20049001080824c002020228a00c30081440a804040480906090062410040a020240201224240808060218011028c00c504002222420222028045050081004540920280218044c280830c8200414100488281818281020202450343cc028080180a018301804281001020210032840440418840408200102c00818300204028804983018a83020040408203850e81c0302042090b02014021001a4102004189002d82404a82001020228180a22049020481204100844042008020802202c048403182818b028202004202820029468301010100290300406a402d80102040208019c0114c00830042408100818100420105824085401205008b40820203050100420301810801020022880081088929048302810042008010180080448b41010081402049e948002c4043040081c50a00821c0105002a8140220940324ea48200420403c84a8022190045804148008029c100440060490080102140c920218208024a22408182202041808082402042048044004200c102804d204081228042402b0080201,
  0x104834101402a008ea301018d20402240420101c98080402ca100402dc10040808800818100828022404800802503002022034085010400868020c42846030084004d204802424282414c00228020c14400880081cd2904090101001103820020288020420084024383820222020202402261028015004c02002b40324020c08c8802084403c04101408acc8d0401006a204580434500206a8440802cc28c82810241150a008082824980130200228500224408828020220a4024402d40108200204d05010500202422001c89c0404043028ae48012008240202380204d2a401020421021028020402449801da0814141030020428080204381010040494085c242240242006500404b048052024904101202008010420901020a202602808102202c0081c0a0280a214882894a004080122cc240284a8240404d003063020104010dc2804a012040804a4501402081848280201149028241004d201202820a04030088082e02008501808020404a224011c20d084880204080222280202320288a010030234041808922802a004cc2002081224a43204a0700208019822281810220103940a300804011058f0a61ce0092018c8a88080022c285010203018a2840405c00220101014080cc8300102209022809ec0200210240448a05844d0020824040604a008801404043004401454c0180108288020014830020410200804,
  0x410e00c2021300c0824e002c0280810a00418c0801808022204e0045028080404806008202824a02094de0804c004444004c844022010026804200430202802101010040240300402049498101838242008240122dc1050de4090040288500cb02801012004102c18047405100644cc042290100680040804502804020802900428802002200c05d2241080aa241840040444c8a2982018301498042110c092081002100420502004800228201020102410cc4004081020a00a0102a201205004081080202408088040a82882900804b810280140020460503802040280d4100c0211012004900144042008022028b01002040194088010a4c0240110021004020601102002100208182050041404605002011410da04241432100910a028c048200202084004100424c0100104040210080c082058202008082001020830020490402008080402900210c80810a002408008d0600408048008800120280208022002012002284040400424102008e401242004042008080408600110022448a004c4010102408c10109060082808ac209802c040304002181808085c026048010404200a0410040420181898020420100cc00290a40892180404039030360440020228010218021c081094112c04cac01820500280c09004a438089080dc08049040100240013202a0202408010410011020020402a6021860080804280428,
  0x40820900820040430020c48e0020494c00601cc3808042458041002181004084054201880040401486020d2a00222026020a01004022018a8700280903020240a10021040283020801020044420040408040c20504490060402204408d00880300401083828022024202010800298180209282024c02024282001085c2010020220080248102498021c2810121010c80828101410200434cc042004aa400410282821140602222008a20180c010080408540c100430802814020202b02024010204d05403080804d02002984802202290a40810042404142c14900404045001200801040214024040201008100204082004400210102402041002021090041802c00428020405065004a803101820c48004020428010280d00801240801042020c0141030141020a010186402c02008080c80a404581028d00850900828ea03209484ac0822200a0402021008c81828182004028030280402a0200580022c041008c0482880d018c0208044c002208008049404a4a8ca28102020019c4010209044200a80140818904a985801a004108880081804022808c820aa08242002909cc81004022424022818440248201010214002240204502028024002a00c10143006400102c428021820029e20202028200c28242018a002100202080828a00204201204180428242880da200402188041102818010210011018081040241050,
  0x20011088044040080404026828d408589010401008140488e8202804080204a4b0040202020220a05808880214100401040280040438240104021008404002022004081802c020083802209024400488900208201804d09610089c0838c0400110200498381802400820908810189004200c44242088240404480114200404109084080810083848901006081004202824288050900c10480180080420044824202008800814029004c02294e02c02540450081002101010141030480401044010054004043430200898a028086040c0c8020418100804085408010414240410041002144010100628202002041018340820200230d42002c00420a0104038038010600610284020982808500408022420040428040414022002200818020420020218063008240108904824300802101002c8281028020c300406089018081002301048202c0201049c02382460012094281048088018840508a02010a414080210040410021098c81880d020882030044020040a021882200202080490a41010100801100102109018200218109010a0100104402004a07018200404082050d0100460020404024850206438021060084410010188109802600402c820d0023001a0d0042010041414b028400244c03006301002100898400203080880021068020120200410080a0402500408500604102808041808c05060040844040450,
  0xea4801201402201010983020040202544020084010981080202028481018902408841408020440082c02045808400201040880589002023080c0240104282801200804012002040818303804012208040884241c1004d002405020010444a0080410020110041c08042430208804108401286001080404037004284092089422d0300810020104205032101028041004280802100290021090202202600254d4a030088c50040c0c28042846022004200814901048080410303004040208180804088420020220021410049242025c2440200128a01410440102b00c2404020102016002300410243002082010021080a0048c022004200408080201c810213c04129428840830c008180290029804401008020124012424900280080420920810201050089004101c22040a01100801020201140228b018d0042008e008080890024009040824a008a00860200404041808804010482808109c100408b02408400802502480089808040160d01030a40810106810a40202020402140408042802900c01280c042404240405c83240080c02121c0408a00402028002d004a020143004480802a2080c803848c810104050281008902030d00c840480012850288802229010941001a00401900810408020103002a0100428180810401808b00484082042501808a00404a202d044d2c001800808023010040802140ac0382808,
  0x1004c008040414011034a0a2d6200480280801980244200442080304100a50240212c003502028042418022806281002012c28a0080818081802908108220210c0081028064004940c08049858020801248428d008020224c82020101810881210300830200248040802100204a0ac2408280aa604021820a040080110988030020290012040281004183048102040300420a0ea90a0081034281808a4c2042890c00210d0020690040428280c020228282090102404088004308001029010140408943430900834081004a83040502880109430201440600c90020130800406040102012088a002cc1001401802020440100c0220242808c004900410040c10048408040860882c28c020022082c0c0280801081c02249408040108104824a2030202a41001042828989810444002240428902002aa28c0a4900406400820080102985802808028900820283018011484c0039490108008203018029088040210800420040804a820a0028850c020501014c03001023024221810010404240404583802200110080858022c28080450301080040804102250042404180118581004088008a05c0aa0303050800224700204604080a2042c100202208811c802403001cc02109838101820c80450022440062230802c10503050200c1004c040089001322802501004021020040808040110c0900a1008100814041410c00418,
  0x400828021002300328c00408c018a0e0280204943090021002104c0110905020049402011810480130042038c090202402200c4002c0100630b002010290c0100404a81810303004800410020804240828100184044218481020200a0408841802a0080208801808900420202004205010019c280210405010012005a00894288408c00224142044040224a8280428ec1010080120a0020410c0940150284828185402200808289002902850e0040240040240c00c04480a2004020102041001040810d40602c012100802900210102420103050102804102002300204010640c080020210a0040450020884d018100202902004018890102090080824300420080890c002a040c0040c0205021020a4080602d002500850489002241840048430a0102430a440041002240424400a040402020204d00c24020214080448908018103001a010280c9840020118180484108004a2800284040804100108020460802002405004100490044030083010030220500104d004241810200210880428300ca00810105024e04a02a8c00802040104023004a40428281001020804020824020210a02002280284a008d04088280802042404a2a4081040a008044808301008010410145ca0400802d038081850082818688010080102103008c010a020100a021018040204d044841018042080a004080420d01010d428200110380440,
  0x38a8908020010808602420402480080220900810508824186002a001480890a030021004020c5084400410e0d0a80208010cd0ea2060201010280208c0140214444284309810040202d44048240418c0201820801402980604041020088002a01090012828a804019004a02c02208050022090ac1002020258061002088008040408c0040150280440a80208a828022404400c820208040a04440204a8180890183002281020801828023890040260121020081028a0022414183004c0020801a002404004900cd0101004c0108410d40420801024082808101001020202010190c0021002141c06240c041008a002208010a001404402a00802c80240802002e890209008108001a0281024080802083040012004c008904034081002282404240228080802022808c408ac010408040806c804101002044804020102142040042020b0041004210404a02002908808020102a0040408102410280228d42402d010103408c82804500488d04860202c0a2494201080202450043814c01010080880180290042020d88c201058081c28300202041002040114242014200104ec104001a01808091802902408020808041808a02844902094060230061080a0103001044628042028d00820882004020828040240041402400228500402800210502008080220300820100801800208241c900240020404089c08100804082411,
  0x4830c8041424681020980660080c400404a80650d4540410d408a0100102200208081010105a012048180490a0900404011030a01484084020100102c030c0100210c05801062010a0542c0228040222a82004380420a002021838020250582058020402286080aa2004182094020460010c04280802182c06a05810140242340401062080102430082824a8c80440040804442890440a2402084810d08044d004880202020210c8082080d402402828245004189001100402140490040408240410d0a88050a00108200805401022a4308040a4800422045090c0041004010418040401201002242404100140102402202098028808b002a0909002182802288880c810400210d4c0242408040220902002040810840c842802080208080130d00150482028100404100210d00110a0080cec060418408012029804c004041004202080080a3012302008802804c02820042802a801010428502802042010042884022004020103a8200ca2041030c0011438a810a0380120040801d00228020a84c00288a60202c0382050ac021004082001040804182090021012084014a2908002021014d09838901220902402204420089402a830142810480204101010c00120e820080208102810a4800204d0202814e828d0208004020204c810020244880208020418300480052c340290d0020802089440900210400604100802a0,
  0x2806d83008040202282cc03018c02050901408c02010c802d0080402400250aa042020040414104004200240045002040214c860800402502804080404021001184804602098024002202088ba4002c0400808d2402080900408800814020204903001020a600218d402284c2004902001220460b8a004100480200204204aec402034010420c008024230105458301230081810288410203004a010408028b2c0800418200802a40282d0c0020218200201c00208080450240208c004040604180490ac20c40194d250c0a2031030a80890a024101024180240400202020204c050a00140105001d00240180404040820101080a844040801089812600404300402020420209c6e08180402042802a00120808c08082020a4200220102002a0020460ac201a04082018020298d404181020026440de0840380488010404280160b090400440080202cc02e810500440089004ee180208a820102001a006080404204810102090208003c0d4900820d2080230903008a09008a0a010109008a42008900810010c10904210203808102828301010604420011020a004062008940420084402241c20a406305008308040043848a00890201084049005c001da01041050d40c0808a05608202004280830040204c0025040a290b040104490081822c00430088424101890402420a0103050085040020240022802200820104002,
  0x102002022002400c18201220d0a40490041880d428042494c8023004381450202802a0081804c004980408c050280403a014026002021c20a0200101289010142c340810040c201008081014081858848420024410040840c80424016aa0a80818480204308010019c0402342802a0201024c8141822540c48900c049c90182c02010808021880201098a82010a4029c0290200610125002e8c04008d2040290589808c0c018142402020884840820040848c0200488842802040110d0502418d00108010424201408c8d0ea08042014a028282c043002c0902802041002040202b0070202240201204020dc040428220820200204080c021040020128042820200804900220012490249002580860a8d0100428049004401808081408900428012004500830240250103834a01010102008d43880981820901290080858080224889060224008240408041402a42401a8012010400c300a020cc008020484081080020440902001d0a80280802090400210d0040402280220080c1010840810408090a01018182408b20490d021100408020420040208401002a402a0a040d404d0010112a0180288a0900110a0100410100888102420506c20040404080204c80208012002041010040806a84034c0a00802c0a82410012004021020a00204803002010430102850082010240108b49094a00840903001ac48400102081028,
  0x420c8044001202810100830bc0430c82418c08020060208020404022004d08818041004a010109404100402a84010082038c090082020042020880240200201082098602440202410042090049004a090a00808040822245004c004a002d001a0a0010310200120042040a802082820902080108008280824010810040208900420c804201098200444a01028200808240202021002200204024004a0340224022090c00404019804805002800802502002202418cc100250021048020198040802c0c0a03410201030028801040202c0800234221004401002010802a0022002208006300250010424c8024c20109004280430200410400802200220500a0808802008202010a0080820240c1c10b0300a02d00c08042012010814c080089818020801200c100104b404245004080804024028049008a898c0040104020404a810206008e20404102098cc08c00198b4060c84040a04300828d0049ca00204080450102024031888180a02208090020820083c109010240250240490c00a842084080350022008ec2802085028208828840401200228809802480830102828a00804c82408104298080898020220010154e80820b8080408028818c040a41004a00108029090300882b442082058242402401204040120180404010448420228340408d4082002141050d00c2828504020d002012060023004060488502028,
  0xe428024030021010a8980228a0100494a09002501080028020842001c020449c020202010418040128802098bce00a10040204800898080420800201e0042804a008e898010202108402101804044420042050800808060168400202242048040208040440021040400204106002d4100140d008400204049cd411041004a034682820080204880a543020029008042030082050d008020c2420840a01802830cc2090a80224c09420503006025010880603209824809004282014a006060202021002c00298200410c030a0a8028040a4024006101004240420081010b00210020104020418021204028098309004015804d0100220440204801022c0a020c00402d018100a0406d0080420181820c00410101004b008201008280102102450e02890882434024024d0249008d0201050200801029428020404040180042808c005c030408440240420089c8020020820200a02100402042820401024880810100401900aa02490481004460204a410112c04a002a09801100228020280b0808222440198303801a4980110c80890881040012818a004020204a001200818802840141010a002a4a010809020011240a028a098c04828d020a00401022004301008500602904008100440442004d8d0a00884802040c00290041124a02002044004040c20c802186008c038d008900440206001103002010102080208200428,
  0x1008d001020130c05008040298600438801001420208200c080404046006080a280a0188100208a81008041801100404102480803044081004804010c0019002283050a0200a02041048a4c0300480014028109804020828a00240021408888240a00820300404180210a4246030309008a0c0d0020814d0208008102001a4380410d0020228082010500610043008a84402020c280a1010d0901080a4b0429c28a0101001108080020402a004a010a818102020200808480204a0020280082020011008080860a4441808084408d42008206080041028022490604808901804021001012001d80808c42004b82002012808010480209008a0042014201040341090102028285424c018242004240808a00104900802a41080240201a4a06802082002101002100224a0a0d040040220102402242002088402081801d430180201a0a008284004384010809010040890040208c201080204a828600998022401020804202008904c502001940402d8280810a00101204040980428100440025018888804a804102080c00820183002e004a402020244100604a4302028444004285001c05004040640502498081820081210c0411002040810640401e0800c0480b00418080242c0440490020104b894040180cca0045090188028081480020110040230188028100240306002802802011004c0049008080410040170281890,
  0x18e0040414841008c020a06008089001a420010410040208500210021008048428a0040624022004241028c00205240101200840200110200802808080300822020202182820a0509010380220040618200601028888482888142001a40824408002040180068001040840285008a020010280182090900850205001281088085820c08128402402204410049038c0e80218044001042428d4d4400202a8042410200102011420a4080404a008081004100880102020d40808080202020408045082b08406040402042004080144040490d80440805004389490b0204004020208a002040402040830982004020404080108409004082401021220109088042854884008010898280210020104881014a404028810a808c004040c10108414984002054004204060140a0198140274022804900ca02c103001a004301044a008502088e08002600480a008028004040408020410040602142024200120020208022040042804c0442028dc0802d004040824200188b00c80805820010480182480024002249850042008885010040c2040180228025040200824080110300210a80801284404380210800108c8c0444008029006502428140420200202028042c00104011002188824100212d0080420d0500208a050600102280101010202080202600408300480b018300830a00120c001d010c0b81001900230a028a81802,
  0x3804c09830149c08801801d0040c38408020084034a0a030040208010602a090200c0c04300202100210282098040801141ce0a020823080d4101860200820041008c8a404200208200848284040a0013010040404200404180480020808c404504404248440241020081028a8029828020188104020280120023008089004602030401001080120088030042002082840080480080818240190030190080130a0500484880802c03001a0c0040810108150041024c010102008402008a0800108042810288088842080a4025410588010042802100402805c9801028002044018a040042002500224580402084028180408100420a804103004840418100802c0a85010309008c85020200810200204c828022020b0042424a8482210a81004800c02202010880a3042202004040c0250048810a0080810060420080208a0080190288802c0080202c8243024a014022804020402080144600240020602484008800bc01002200280100a04283030c00884e480200828902020010240dc20080804a04020440820c020d04058400a44d40202901001a4020240102802020410b80804c00204308804a89050b81002c02001900240504084040110608004010440508002080204240680a01608011004142824101010084004a0c00858400402408804080430041802a05008800101c028020210040430209008400210100802,
  0xd0c0400428010804c0dc027040080498280810981010308008905001060210900408a008180402102810c43004c008050220a8100890a40418200204a0200242c802c00428a02810244008200202104002a890020210a002e00401102808c00830040824800c202018082408c0024088101040b808c0280a04041028900802800210d040505020280802a0800818d00644040212a40490040440a0010420c008109004c0844030c80c041050a0041490084ca002900128100c10011004082008088808d084d068100404100802080208d0800290023010d00820e00404d00804400205020484040402c0b00850201420088ca0040118082448183002182004c8980810202008d004080a04088030d8010420010804020498200280021024100204300260a008240420900888d0905002081004020210803008203040c030d4242884d0200408982088300280064090010204024008c0a824c008a80402040810508004840201a004d420a002402008060804c04030801014100c0402c0042802040404020602102208982002d0048002802404200c40a818c00820080820202008d09008c030d08860a0a0c0a0040204028030020202ac0850242006010882c0902002140820101040020202080208080230080808908440d0900101980120010490010804880c01400402081804c8c0c0040104010844028810122204a08804,
  0xc002c004101028109098b020042008e0400404020106020804100230502010102004010108020201a8300ca00a0404100404f08880082002d0408004b0080402484820a00408a80810480106084020024848b88808020840d088c00a40060c0228204008500210a806281001204098c80104d410040218080201348820a01cd001a808010420c030609080901028940201c00404040406501010a00401080294180405482040484808c0400240081028010690c004081020041001100848080210c0800602c040380280121070a0400202280410040224c4a8d008010110040404240401601020040830201004080c2001300208a0100810040110025c0404c0108010105810a801182848c008901001d01001802802281490020c040401a008a0010824089008d00484042008080840080402902002028808c010080210e80424b8a830043008287020800802d001200820060a30010404041810080204044408c0040810200c02204002400480020201800828045018c028180110080c101090804001a0901c30900401603438949048080101084420142848b0100404d0080480108890041002a00830c00c040810041020c0220804a85002020102018210a01808026004082028044c0460040202100104d020804001104001a02002200202a01094a808401410809002100c502888408802c01002020410100424dc0280,
  0x2088d802500202084404024001200410900c1012040c0488c0045008208010304002448008042408a04010200401080190140802402020240438400208089001080418408008308088904440c02420902810040c200404080114a00418a08008540c222002900608a080a402980204384048c00420012020602010020230183008202048040440100408029020085090209c309060011402a8800801023030c41804018402300688300201a060800108880408a02010c0c02402100202011828040402d00402040110b00860a002c09840a4029008080248a8048008100604100820090402088002404008101420040101200a0a01200120409880223008022418c004200290028024280202180880040408c02854122808041c1002102018900404012008022808045002a8a0981004042004081c4c049002b0a0c008080460aca0d8c804062008100404082018045020a0102050248008080a48021802d004108090a806109002d89804c002a0209010202010c00408904090a002888840901002a840203018300802988008010818049004d0a004c01820c0020401881002400402100824104010902004c08010010104049480840260280880242002022020041002a0c0d02824200802c00108a8a00a0298200801302088020402480808501020061808208450040120241010200280840410041008a810020420841090,
  0x1210c0200402b00808083048209004e0a0a002a0c00a40020202040250020a20200410030408016080a0020440a00404402080c020a0504030308004d8200420108008403088501834884082d402100244200404180802a81850422144140820200840022004081050020208e820022001204004c0042808a4010208084004800490a86004c0100118049080a020100105400204040890280120100802500190a0109010183001a02001d0c0042804281004088010305440b80210100210082002082001140280d028040402a0202088c0080428104802085c1001080c54020c04d0020102082080c85080014010209010084060010880201024200104c0480160402008400420060620408804941002a03004d81020085040102008080820010220140224402820200804a4024004400330080608a00214a004041440a00402c0d02028240ec00120a0d8a054b001c8a010080688020408a004e004900220081088043020208084e808c004d0a0d40804900802082804024020a0040401043008043001d00420400420a01050184004080402020802200890144801180104ec080102021808200a100a40e0800480011202c008040e10026004b02004101428604008020430180450144402041040c0080810802008288050040404021104082001022890201004501020300820401004228060022820085004100208082404,
  0x680a0a034120244400210480c0402a0049004a0d80a1810c0200404500290d0200210040208020210010690100402014010a010040802a4048020100204500450300480c00a0a4038cc4001010c101008800410800a04040410020248c0d01002010410a4200808900860045010045020381001a0101020200402018401042408280882010404026804a004a8081040022858c4040202a0d01404040510a00220103002800284a058200202160420d0020244d0d05030c02cb8128804041210100404900488041010040a020220280880808030802024900802209024102408040101040210200220405048c8181802040202040402040810109801048001080410400220900202082c28040cc0080190081060400280402004a00850401084040803c02008048010041402100208012014019002a4a80110108008e81050010102100420241828100404e010c004100410500410600114283404081002a008281008aca4200804080408c8022080104830c020040804020c4020302810301010a0200158282004d0a88020d01450140420a020180408040802100402a880982804080810281044900c04a00128a03001540810040404040478010110505044800402022428080804080480040118040220a0a8241002040410101004040204e080400158201020042002900290021801100804020490020208300120500230,
  0x1008a8021020042848a00208204018d0902004080440200102a0011020181084200401900410040c202802081008080104100208a08848182c04c00a021080080280088028c001020408a008d40404140c0240d082081088401880082402041008a00410204010106002022804a0300804800404300228b0d0c85002501030ac80049001a008809008049050603030a05028082850024440800444200820280640402840300410842808a090084004c04202a410202050080804200602401050080408a4028018a4280402042828a01040202820080828908010028002900828c0012802c80208010480010804082802018008014208102288122004d4400140204009041820d010c440284018a02002b02801041008a0d4e030200224080e080101083008084090c004488802d0182002084408205820040804080180480810058880c802c00888040820e0081002c050120108d002010428409020020210200480088840041008a804c0a00410c840060401bc01242220201020020230802018100440a004021002084080204002a0400208100422240804480290280830100801180424209028044808d0b00440d04004d001010408a020020102100a0410100801100440a0080890200c043002a4010201d8342090d020d0081002100820c0900420140408080408041818c03024202008080430242024500802c4a01854,
  0x8004c00468031001809004040420200aa00404b020015010081050101010241098010128106010019004483880020401080202880404202020200248201004040204100c2028080101200a0820082008a0100290080404100220882004028028180208080204d0040202203018809084502004082808106820a0c0a006041040c0400202049402404820a0f89020a010802848029002024080080410402048c0280a0830021830d4301002e0080410a804021042240408902804088001801002101208a8021030042818010810c02002800848844004449040080101202022025088054040022010a88848300424020404042004c0020408b830400190400a08203020a0020804c8042c10041020302028200402040104800c040106280210a002020284081408c02ca02020023010020202201002a8ec20026002040110a00840c05808882004a8cc281401200804204404200240200412100480042408020604c010040408900204a804a004c028080218800810200c0110302004102820a0c020040204a8080250400802083020c004200608200848a8904804400290080410080384180808a44001015010024830040204482002b0202802010404420402010808012884200654800802040410900202442010020201040804400620020424040404e01018900440480408900420022080108004200450c8104004a020e4,
  0x14200848040128010240a0e810804040c0a804d84008a0100602140a64080408601004010804029820040120040104c0020402d840dc30440c201008080102c06c4004a0d020042408040480a84050019010a001480808a4800408141c14100810080840800228108004044c402082804024800802023088580818802001201080a0304010c0a0014002a02068101058184818c40404280404100102012008c0d0100804081802a0808208c008400820c002100828a004844002010202015008d430480408a406a4108008040410189a048444043024a0a0d8180104080408030204800202501001104001041020083004808020209002081008800810040202c00cd006c01802086828040220800101a0101028040110945010a408014088058008140150440102101004e001800202024804040c011004024001042030a018800408c002800c0304045820044402801020080810c282a820208408800402104801044010500438203020085080c0a401241028884808c05008600288c80850a80101010810280402242808404020a028180808e80298010420480428a030402001020a0204404408400488040410c022200c2402020430040208048080060801020208444018088010a0042010021001400802201488202050040880080822a0a0041080501028800404401004500810b40410081060085080080208480408
]
def c20_leafG : Nat := packTree 6 4096 [
  0x60000000000000000000a00000060a000000100408000000000000000000a000000000000000000000000000004000000000000000000000000090250000000000000000000000000000100000000000030000e00000100000010000a0000d00000000e00000000000000a0000000000000000000000000060000000600050003600000000000000000000000002000000001000000a000000e0000090060010080009000000000000000800000000000009000000000000000000000000000000000d00000000000000004100000f0000000131000a00d0006000030000000100000000000000000d0000c000000000000000000003000000000000020000000100000000000009000000000000000000000000000000000000000000000000000000000a0000000000e0000000000000c000000000000000000000c04000000102000000020000060000000c00000000300000000000000000050000000000000000000000000000050000000600000000600000000000004000000000000f0000000060000000000c000000090000600000000000006000000000000000000000000000000000000000000000000000000000000020000000000000000000020000000000000000000000000000000000000000000000000000000000000000000000000c000000000000000000600000000001000000000000008000,
  0x50000000020000c000000e000000000000040000000000000000000000a0000000900000000000000000900000a0000000000200000008000400050000c00000000000c000050000000000000000000006000000600000000000f800000000fd0000000000000000000000000000000000bf000000000000000000000000000000000000000000b0000100000000000000000c00a000000000000f0000000000300000000000000000000000002000000600000050000000000000000000000000040000000000000000000000000000000600000000000080000000000000000000000000000000100000000000a09000300000000000000120000000000b900000000000000000060f00001000000000000000000000000000000000000000000b0000000000000080000000d000a00900000000800000000000e03000000000000000400000000000001000000040000000000000000000000c000010000009c000e000000000000000006000000000000000000e0000000000000000000000000000000010000200000000c00000000000000da00010002000000000000000000008090000000000000000000b00200000000000010010000000000000000000000000000060000b000000000360000000000000000000000000000000000001000000002900060000000000000000000000000000000000000f000040,
  0x600060000000000000000000040000100000000000a00000000000000030000e0010000000000000000000030a0000000050000000e000d0f0200000000000000000000000f00060000100000000300000020000003000100000000000000000004000000000000000c0000000b00000000000000000000000004300000600000c00000000000000000040000000000000000000000c0000000000000000000000000000000000000000000000000000000000000590000000000000000000000000000000000021000000005000000000610000000000000000000000000000000000000000000000a0d00000000011008000000010000000000000000000000000000000000000000a0000000000000000000000000000000a00000000000000300000000000000000000000800e0000d000000c0f0000000000010000020000003f4000000000100000000000090d000000000000000000000900000000000000000000000000000f0000000000000000000000000000000010000000000000000003000000000000000000000000000300009000000000000000000000000000000000200000000000000000000000e00f0200010000000000000000008000000b000000000000000000000a00000000000000000000000d00000000000000000000040000000000000000000000000000b800000000000000001000000,
  0x4000010000a000000d00000b00000c000000000a00000000000000000000000000500000000000040000000000000000000000000001000000000000000000000010000004000000d00000000000209000c000100200000000000a00003000018000000000000000000200f00000050000000e0005030000000000000000010e00c00009000000000003000000000000000000000000000000020000000e0a0c000000000000e000000e0000000000050000060000000000000000000310000000000000000000000000e00000000000000010000000410000000050600000000000000000000000c00000000000000000000000000000000600e006e050000500000000000000000000000000030000002000600000000004000080000000100f000000000f0000000000002000000000a0003000000000000000000d00c00000000000f000003000000000020000f000000000000000000000000000e9000040000000001000000000000083000001000000000000500050000000209000000000000000000008200f0000000000000000000000000060000500000c000090000000000000000000000004000000000000090000000000000003009000000000000600000000000000000060000d0001000000000000000000000000080000000000000000000000080000000000000000000000000001,
  0xb000060000000000000004000000000009000000000005000a0000000000000000020000000000000000e000000000000000000500000000000000000000f002000000040000000000000000000000000e000000000000000000000000000800001000000000a000000000004000f000000000000000000000000000000000000000050000000000000000200000000003000000000000000e00001000000000000000000000000a00000000000000000000a009000000000000000000000600100000000a0008000100000000000000000d060010002000000000000000000000100000000000059000000000000000000060000000000000000000000000000a00000000000000000000000000000002000000000c000000000200003000000000000c00000000000500000000000000000200000300000c00000000000a00c0000e00001000000000000000001e0000000000000000000320000a0010100000000000000000040000000000000040000000000004000000001000000000d0000000000000000000000030e0000000000000000000000f000600600000000000000000000000000000000000000000000050000b000900000b0e090000000000c0000000000000090050000000000000000000002600000200000000b0000000000000b0a00e000000000000000090000010000000000000000,
  0x2000d000000001000000000000000000000005090000020000000000000000000f0600000000010000000c0000f008000040000000000000000000000300005000000000000000000d0000a000000000000000000000c000000000000004000000000000000000010000000000000804000000000f0000000000000100000000000000000000000000000000000000300000000000000000030000000000000000000000000000000c00000000000f3000000000000000000000a0000000000000000000000000000020d00000000d60300000a00000000001000e0000000000000000000000000000000000000000000400000000010000000010d5000010050f0000000008000000000030000000000000000000000100000000000000e000000000a000c4000000006000000000000000000cb0010000000000000030000100000000000000000a000000000e000000000000000000000000d0005000000000050000000001000000000000000000000000000c900000000000000000000000000000400000000000000000400000000a0000006000000000a0000000000200000000003000c0090000000000000000a000000f00012006001000080000000000000000000000000000000000000000000000100000000000000000000000d000000c00100000000000500000000080000000000000000000a,
  0x10000000000600000000a0000000040000000e00000b40000000000190000040000000000000000003000000000000000000000000000000000000b01c004000000000000000005000000000000000010000000000000000000100a000000000010000100000003e0000000000500000000000000000000d0000000000000000000000000009000000b000000000000000000000b000000000000005000000000f000000010000000000000000000000000000300000000000000000000000000000000000c000000000000000000cd0000f000000050000000000200000000000000000000001b00000056050030e001000000000000000000000000000000000000f00200000000d00000032000000000000000bc000300000000b0000400000000000000000000006000000000000010e000000000060010000050000000000000000000000000000000000000000000000000000e00008000000000000000000000000000000000000000000000100000006006500000000000000060000300000000000000000000000e60001010000000000000000000000000000000a000000000000000000000000000000000040000f000100000090000000000000000000000000f0000000000000000a000000000900b10000010000000000000000f00001000000000000000000000000000000000000000000000000000000c,
  0xdb0e000000000020000003000000100009030000000000000006060000000000000004000000000000000000b000000000000000d00000000000000000000100000000002000f0000f00000000000000000c000000000000000000000000000200000b000000c0000000000b0000000020000000000006000f9000000000000000000000000000000000000000000a00000000000000000000f00050000000000c00000000000000d00000000e000000000000400000000000000000000000600000000040000000d00000000000000000002000000000000000000000000000000000000000a08000000000a0000002000000000000050000000000000000000010000000100000000004000000000050000100000000000000000000000000000000000000a0000000000000000000000000000000000000000000000600010000000008000001000000000000000e00900000000100000c000000000000000000000000000000f10000000000030000000000000000000000009000000600000000c000000800d0000000e00000016000000000000004000001000000000000000600000000000000000000400000000000000009006000040000a20f000000c00f00000000000000400000000000000000000000000000000000400000600000005000000001a00000000090000000000000000000008000000000006000,
  0x100000600000500000000000000000003000c000003060060000000000000000000000000010000300020000010000000050000002000000000b000000000c9000000000005d00a0060b0a04000000000000010000040000000000d0000010000000000004000000000000000000000000000000000000c0f0000006000000000000100000000800000030000000000000000000000005303000000000e0000000000e000060000000000000000000000000000000a00000a0000000000000000030000000002060000000000e0000000000000000000000000000000000f00000000000400e00000000000000000000000000000000001005000000080000000000000000000005001000000800001000000e0e000000a00000300000100000000050000000000000000000f0000d00000000000000000000000000000400000000000000000000000000000000000001000100000000000c000000000009000000800000000000200000000000000d000000000000000d00000000000000000c000000000006000000000b0000000000060000000000000000000000000000000000000a00000000000000000000f00000000000000000000000000000000000000a0000000000000000000000000000000001000000b000010000000000000500a00000000000000000000000000000000000000001001,
  0x1000300000f000000d002600000000000090e000000000000f0000000d000000000000000030080000000000005000008000000000000003000e000000000005000000000000000000008000c0000001000000000000000000010000050600000000009000000e000000000000000000000000000000000000000000000030000000000d000000000006000000000000000000000008000d0000000000000000005000000000000000000000000000000c005000000000000000000000000200000000000000000000000000000006003e000060000000000000000000d00000000000000000000000000900000000000000000900000000008000000000000100400000000000000000000000000000000000000000000000000000000000000000000000009000000000000000000000000008400000000000000000010000000600000000000000000000000a0000900050000000c0030a000000000000c01000000000000300000000000000000000000050000000000600f00000000030000ba00000000000006000000000000000000000060000100000900000000000000c01000000000000000050000000003000f000000000000000e9000000000006000000000000050000000000000f000100000000000000000000000000000000000000000000000000000000000050000000000000000000010,
  0x10000000e0000000020000000000000000000000000004050000000000000000010000000000000a080000020340000600000000000008000000000100000000025f000000000000005000000000000000001000000000000100000000f000000000000000000000000000000000001000009000000000004000000000000000600000000000000000000000000000000000000000000000000a000000000001000000000000e006020000000000000000000000000000000000e0000000000000050000000800000000000000000000000000000000d0000000000000000000b000a000100000050000000000c0000000000000000000000000000001000000b00000000000300000000000000000000000a00000f000000000000000000000000a000000000000000000000000000000000006000d000000000006010910000000000b0000d000000000000000000080000000000030000000000000200000030dc00000000000804000000000000000000500000000000030000000000000000000000000040000000f0000000000009000000005000000000008000000600e000000e0000a0000000000000000000000000000000000000000000000000000000000000000100000000000000000000050000000000000d000000000000000001000000000000000000000d000000900000000a0000000000,
  0xa00000000000000a000000a000000000000000f000000000000003000000000002000d00000400000000000000010000000000000002000000000309000000000000e000400d000b0000000000000000000000000e0000000000000c0000000000009000000000000000000000000000000001000000a0004000b00e00000080000000000060200000a000a00000000004000000000000009000100002000050000000000000008b00000000000000000006000000000000000000000000000000060000000100000000000000000000000600000001000010000000000c000000000000000000000003000000000a20000c000000000000000000000000000000f0000000000000000002000000000000000000000000000000010000000000000000000000f00e000000009f0000000400000000000000000e000080000000f0b0000090000200f0000000000000000000000000000000000800090000000000000000010000000000000000000010000000000000010200000000000000500000000000000000000000000000000000000000000000000000000000000000000009000000000000000e4000a0000001030000000000000000000000003000000400000000000000000000000000000000f000000000000000000000100000000000000000000000000010800000000000,
  0x500000500000000c00000400000004000000000a000000000000000000050000000000000000000000000000000000000000000020000000000000000000000000000000a0000000000000000000000a000900000000050000000000000c000000000000000b000000000d000030000000000000000030000080000000000e0000100000000001000000000000000000000000cb004000000000000000000000000000000000000a00000600000001000000000000000010040f0c050000000000000000000000000000c000000002000600100008000000000000600000000000000000000000000d00000000000000000000100000000000000040000000590000000000900000000600000000000080000000000010000000000000002000000000d0000000b020000000000000000000000000000000000000000000000000000001000000500000000000000000000000000000004000000000000000000200ff0000d0200500000000000d000000000000000000000000000000000200200000000000006000000000006000000000000900000000000d4000000000e00000000000000000000000000000000000000000000000080000a01500000000000000000000000000000000003000000000000000000000000000200000000003001000000000000000000000000000000000000000000000000000208000,
  0xa00000000000000000000f000030000000000000000001000000600090000000000005005500000006000000000000000006002a200000000000000000000200000000000000000000000100b0000000050000000000000a0000b100100000000000000000000b000000000008000000000000000000001e000000000000000000000000000000000000200300000020000e000000000000000000c00000000000400000000000000000000000000000000000000000000000000000000000000000000000000100000000000000e00000000e0000b000000000000000200000000000500000000f00000500000000000000800000a00000000000000b000f000000000000000000000000000050000000000008000c000000000000000000000000000000000000000000000b00000000000000000200000000000800000001900000000000000000000000000000000008000c00000000000050000000c000000ce000000000000000b00500000000060000000f000000000050006010000000000000000000020000f000000500000000010000000e000a008000000050d1000001090000c000000000420000000100000000000000500000000000000000000000000000f000000000000000600000001000000000000000001000000000000000000000005008000000010000000000000000000000a,
  0x50040000000000000000000900006050a0000e03600000000000000000000e0000000000100cb000000800000000020001000000000003190000000000000010000000000000000000000000000000000000000003000000000008a000000000a0000000000000000000005000000000000000000000000000000000000000000000060050000000030000000000000000000000000000000000000000000000000100002000000050000000066000000000000000000000000600000000000f0000006000000000000000000000000200000000602000000000000000000000100a00000000001500000000000000000000000000000c00006000d000000004c00000000000000000000005000090000000000b0e000000000000000000000000000000000000000000000000000000000000c000000000000000000010020000000000000000000000000c000000001800000000d000000000000000000d000000000000000000000000000000000000000000000000000000006e03001000000000000600a0000000000050000000060a0a000000000000000000000000000000000000000d00000000000000000a40400000000000000000000000000000000000000100000000d00000000000000000000000000000000009000000200000000000000000000000000000000000c00060000000010e0000000000500000,
  0xd00000000c0000000000000009000000000000000000020000000000000a0f00000000000a0030000000000000000000000000000000000000000500000003000000000e000000000000000000000000000000000000000000000006000000000009000000000000000000000000000100002000000000000100000a0000001000000004000000000000000006000000000000009000000000000000000000b000008000000008000000000000000000000c0000080000000000000000000000000000000000c000000000000000000000000000000000000000000000000000006a000000000000f00a000000000c00000000000000000000000000000000000001000000000000000000000000000e0b00000000000060000000000b00200000000000000000000cd0000000000a050000f00e0000000000000000000040000000000000000f00000f0f00500000000000010000000c00000e0000000000000000000000000000000500000000000000000000000d0000000f00005000b0d00500000000000000000e000000000500006000000000000001000000000012000060000600000000000000000000000e060051000000000000a00040000000000000000000081000000000000000002000001000000000000000000000000000000000000000000000000000000e00000000000400a0000000000000000,
  0x4000000000000000000000b0e0000000000000000000000000000000600040000000000000000000000000000000000000000000a0e0000000080000000000000020000009000000e00000000000010000000000000500000000000690000000060000b005000000000b000000500000006000000000000000000000000000100000001000000a060600000300d0000500000000000000005000010000000002000900500000000000000000000000000000000000000000000000000006000000000008006000000000004000002000001000000006000000900000000000000f0000000000000030000006000000002000000000000000000300000000000000000000100000000000000000000000d0020000000000000000000004000000000090000004000000500000000000000000000000000008000000000000000000500010000000000000000000000000000000060090000000000000000000000000000000000000000000000000000e0000a00000090800000000000000000600000000000000000000000000000000000006000000030e20000000000000000000c0000000000000000000000000000b00050000000e00000000000000000000d0000000000000000000000050000200000000000000000800006000000000000f0000000000000000000000a000000000000800000000100,
  0x10c0000000000080000005000d4000000000000000000000000500000000000000000060900000000000800000001000000000400000000000200000000000000000000000000000000000000000000200605000000000000000000000080000b000000000000000000000000000000000000000000000000000000000000000000000000f0000080000000000010000000000000000000000000000000000000000000000000000000000000d00000000000000000000000a0000000000000000000000000000000000000000000021000000000000000000000060b00000000000010002000000000000000000000000000000000000000000000000004000000000000f00080000000010000000000000000000000000000000000000b504000000000000000000000b000000000000c000080000000000000000000000006400000000000000001090000a00000000000800000a00000000000000000000000000000000000000000004000000000000000000000f000600000000000000000005000000000000000060000000008000000e1000000000000000000000000010000010000000000000320000000000000000000000000000000400000000000000006000050000000050000009f0000000000000000000000010000000b000000a00001006000000000000000000000000000000000000000,
  0xe00000000000000000000000001000000000000000000000000f000000000000000000b005000000000050000000003000000000000000000000000400c0000000000000000000009030000000000009000980000000000000000000000000000400000000000000000000000000000000000000000a06000000000c00000000000020000000000000000000000000f00000000000f00005000000000200000000000000a000000003b080000000000000000006000000000000000000000000000000000000000080080c000000000000000000000000060000000000000000000000000000006000000000000000500000500010000000000900000800000000000e40000000000000000000050000000000000000000000000000000000000000000000600b0000000045000000000000000100f1003000000000000000000000000000000000000000000000003000000000000000000000000006600000600360000000000000000000000090000d00009300000000000000000000000004000000000000000000090000000000000900060000000000000001000000000000000000000000000000000000000000d0000000000000000000000000000000001000000000002000100400100050000006060000040c000000a0000000000600000000000000000000000000b0090010000000000600b,
  0x300000000000000000b4900000000000000600100004000000000000000000600000000000c00030000a00000000000000000001000000000600000000000000000000d0c0000000b0000000000000000000000000000000000000000000000a0000300f00060010000000000099000000000000000000d00000000000e000000050000000000e0000c2000000f00000000000000060100000002000000000000000000000000000000000000000600000000010000002900000000000c0009000009000000000000000000800e00006000000e000000000000000000a00c0000000f00000000100000000000000000000000000000000c0000000010000000000b10a000000000000000e00000000000000004f000020000000e001000000000000000000001000000000600090000000000000000000a000000000000000000050000000000f00000000000e6100000c00000000a00000019000000000000000000008000000f000000040000000000000000000000000000000020050000050000000000005000000000000000000000000000000f000000000f00001100000000000000000000001000000000000000040000000000a0010000000000000000000e00000000000000000000000000f0000000000000000000000006b00000000000000110000006000000000000200050000000000000010000000,
  0xb0000000000000f0000040000000000d000000000900ad00000000030010000000060000000000d0010000000f000000000000000000000000000000000000000000000000a6000c0010000000000000a9000000006000010000005000000800000000000500eb000000000000000000000d00080000000000000000010000000001000000000000000060000000000000000000000000000000000000000000010b010000000000000002000000000000000000000000000200000000008000000b060d000000000a00000000040000a0000000050080b0a00006000000000000000000000000000000005000000000000000000000000000000d000f0000050000000000000000030000000000000000000061000000000f0050000000000000000000000000000200000000000000005000f00000000000000000000000000000000000005000000002000000002000000000000000000000000000000000000000000000000000006000000000000000000000000000000000050000c00018000e0000a050000806000600000009060000100f000000900000000800000000d0000000009000000000d000000000000200009e00000000000000000000100000000002000000000000000000000000000000000000000000000020030000000000000000b00000000000009000c000000b0000e000000000090000000,
  0x100008000000000000000000030000000000000000000000400200000006000006a000050000000000000000000000000000100000000000000000000010000100000000a000000000000000000000c0000000010800000000000000000000000000a04000000000000000000000000400000000000005000000000000000000000000630000000000000000000000000000000000000000000010003b00000000000000000000000000000000000020000000000000000000000000000000000000000000001000000000000000000000e0050000000000000000000200000000000000000000000000000030000000000000000000a000000000000000000000000000f00000000000a000000050010000000005000000000000000000005000000000d0000000000000005000000000000000000dc000008000000000000000050000040000000000000000c04000000000e00000001000650c0000000000000000000000000040600000040000000000000000000b000c00000000000000090000000900b00000000008000000000ac000000000001000010000000000000000005000009000000000000040000000000000000000000000000a00000000000000000000000000000000000000000000000000008000090000001000000000b0000000000000000805000000000000000040000000000000000003000000,
  0x600000000006000a000000090000000030000f00000000000000004a0000000000080000000000000000000f000000000000000000000000f000000000000000000000000020000d000000000000000900000000010000000400000000000008000000300000000060000000000000000000000000000000000000000000000000000000000a009000040000000000000020c000b0000000000b000000000200000010000000000600000000000000001000a020000000000000000006c00006000000000000000000000003000006000000000000000000000b000000000000000000000000000000100000000300000000000000400000000000000000000000c5000000000000000800040000000000000000000008000c000000000000000500e0005000000f0000a00000000000200000000000000003000000000000000000060000000000e6000000000000000000000000000000100000000000000900000600000000000000000000000c00000000000b00000b00000000010000060000c00000200000000020f0001000000000000009000000000900000000000003000502000000000000000000000000000000000000010000000000050609000000000000000000000000000000000000000000080000008000000000001000000000000000000000000000000e00005000c0000b1000000000000,
  0xa00000000b000000a80000000f0b0005000000060000000000010000090000000000000000008000000000000000000000000000000000000000000006500005000000000000600000000000000000000000000000000000006000000a0000000010000000000060000000200000000b000000000e00000900b0000006000000000a00000000000000c00900000f0000000000000000000086006000000040002000000000090000000000000000000000000060000900f000000a000000000000080000e000000020000004000050000000000600000c000000000054001000000050000100000000000050000000000000000000000000000000004000000000f000000a00400000000d0008200000000009000000000000000000090b0000000600000b00000000000000a000500100000001000000000f00000000000e00001000000000a0000000d00000000000900000000000000000000000000000000000000000000000000000000000000e0000000000800000000000400000000000000000000000000000000000000000000009000000000000c000000000000a00000000560b060000000001000000000a0040000000000e0000000000000000000d00000020000000800000000000004000b000000000000000000000000000001000000000000080000000000000000000000001000e000000000000000,
  0x500000000000f0000000000000000000000000000000009b000000000000000000500000000000000000000000000000000004f01000000000000000000000800000000000000000000000000000000040000000000000000000000000000000a000000000e000000e0000000000000501000a000000000000000000050e000000e0000000000000000a0000b000000000000000040000003009000000000000000000000040000e000000000600006d000000500000000000000000000000000000005000000000000000000000008000000600000000000000e0000000000000000c0000d00000000005d01e0000a000010000000000000500000000000000000000000002000000010000000000000006000000000000000000000005000000f10000000000000003001000000000100000000000000000400000000000000000000a000000950000000094000000020000b0f4009000d0200000090020008000000000000000000000000000800400a0000000000000000000000000600000000000000000b00006000000000000000000000000000000000000000000d0000000000000000000000f00000000502000a0000000000f00000000000000000000000000000000030009000000000000080000000000000000000000000000006000000000050000d90000000000066000000000000000000000005a000100,
  0x401000000a00000080000000000000000000000000000000000000000000c00000000000000000100000000000000000000000000000b0000000000000000000000000000000c000000000000000050000000000005000000be0080000000000090000000000060020100000040000000004000000000020000000f0000000000000000000000000000000005009000000000000000000000000000a00500000000003008000000000000005000014000000000000000000000000000000000003200000000000b000000000f000000000000000060000000000000000009f0000000030000000e00000000000000000009000000e00000000006000000000c0000000c000000000000000056500000000000000000000e0000000000000000000000000000000000000000000800000000000000a000000000000000000b0000000000000a0500000000000000000000000000000040000000000000000000000300e0a0000000000000000000f00f00000000000000000c000000309100000010050000000000000000000900000b000003e000000000000000000090104005000000000000a00b00000000300000c000000000000000000000000000000800000000000000000000000000000000000000000000000000600000004000000000000000000000000000f002000001000000000050003,
  0x600000000000000000000000000000000b0000000000a00020000000000000000005000000000a00000000000000000000000000000000000d00600000000000000a00000600000000000000000b000000000000036200000000000000000009000000000000000e00000010000000000000000006000000000000000000000000000000000008000000003000000000000000000000000000000000000000a0000000000b000000000000000000000000000000a0000000000000000000f0000000000c000000000000000000300600000200030000020000000000010000000000f00000060000000001000000000000050004000000006000000000000f000000000000000d000080000000001100500000fb00000000000000000000000003000000000000000000c0000000000000002000000000000000800000000000000000000000040010000000000001000000000400000000000005000000000000000000000000000000000000000000000b00000100000006000bc00000000000000000000000000000000000000000005000000100000060000000000000000000000000e000000000000000d000000000000a0000f003000000000000000000000000006000000000000000000000005090005010000800000060000000000000000000080009000000000400000000000080010090a0000000b0000009,
  0xc00000020000000000000005000050000f0000000000080060000010000000000000c0000000000006060040000000090020000060000000000d0000000000000030000000000a03001000000000000000000000000000000000800000800000000a000050000000000a000000000000300000000000000d0000000000008000000000000b00000000f0f6000000000e05000060000000000001100000300000000000000000000000d00a4000000000088000000000000000000000100080000000000000000000000000000000100000000000000000000000000000b00000001000000050000003a000000000000000000000d00000000000000000000a08000000000000000000000000000e100002000005000000000000f001600040000000000000000000500000000000000000000060000000000000000b0800b00000000000000000000000000000000000000000000e0000000000000000500000000000000000000000000c00000000000000002090000200000000c000000006000000000000000000000000000000005000000100000e000006b000090000000000000050000000000600000000000004d00000af0000000000002000000000000000000000000000500a000000000b00000000000000000000000000000000090000040000000000000000000000406000e00000009c006,
  0xf00000000000000000065b00d00000000d0000000630000000000100000000000000000000e600000000000000000600000a6000f0820000000e000010000000000004000000000000000e04002000200010000000000000009000000000000000009000000005004000205000000000000000006050000008080000000000000050010000000000000000000000000000000000000005000000000000000080000000000000000600002e0000000300010000000a10100000000000000000000000000000000000000a00000050000005f0e000000000000000000000000a00000000004000000000000009000800000a00500006000000000000c0000000000000d006060000000006300000000050000090000000000000000d000080000000000001060001020105000000000000000009000000010000000000a00000000000000000000000000000000000600000000090000b000000b000000000050010000800000a0000000000000000000000000000000000000002000000000e00000000000000000000000600000005009e00a0000000000000006000000000a00000d000300000000000200000000c00500000008a00000000010000f000360000000b05090000000d0a500000000000000000000000000005000b000d0000000050000000000000000000600000000109000000000000000,
  0xe000000000000000001000004100500050c000300100000000010000030000000000600000000000000000000000000300060000000f00000000004000f000000000000000080000000002000000000080006000d000000000000000f000006000000a00000000500d00f00060000000000000000000000000000000000000000000000a000000000000020400000d0ed00000000000500000000000000000000000000000006000008000e0000000c000000000000000000000000000000000000000000000000100a0000000000000008000000000006005000000600000000000000000400000a010000000000000000f00000002000b000b0000f0000000b000f0040500a000000000100000000000e040000de000500000e0100001b006000000000000000000000000000000b000000000000000600b0006900000000000000000000000000000000000000000d0600f000000a000000500000000000000000000008f0000000000000000000000000000000000008000000600008000500000000ea080a000009000000000000090000000000000000000000000000000000006000000000000010000008a000000c00000000000000006000000000000000000000000000000000002000000800000060000000000a0000c00000d000000008000050000000000f0000000008000060000000000,
  0x40000008000000000000000000000000000000000000600000500000000000000000000000000000600000000f000000000000000f000000000000000100000000000000000000d0000000000e00000000000000009000004000000000006a0a000000000000009000610000000000000000f00000000000d000000000000000000000ebe00000000000d0e0000000c00000000000b000000000000000000c000000000000000000900c0500000a00005000000800000000000001008000000400000000000000000000000001000000000000000000050050000000e0000009006000000000000000008a0600000000000bb00a60000006a0000000000000000000000000000000000008000800000000000000100000000000000000000000000000050000300000500600080090600000000000004300000000000000000000000000000000000000000000000000000000000001b000600000003000000a000008000000b00100000000000000000000000050000000060a00004000000000000060000a0000000000000000000a040000000000000600000000000010000000000c00050000000000000000000000000000000001000000000000000000006009000000000c00000000000000000b00000400501b000600000000000006f0000000000000000b000000000000000e600000000000000000000500000,
  0x3000000000040d000000000000000000000005e01000000000000000000000000000000000000000000000000f000000000010060060b005040000000000d0000000600000009f0000000d00000000001c00060000000000000006000c000008000060005000a0c00066a000008000000001000c00ff20e00000000000a00000000000805000000000000ae0f00c0000600030009000500000000000000000000000000d000000000060004c0000000000000000200000000000f0000000000000000000000080e0000000009000000000000000c00000000000000000000020000000000000000000cc00090000000e000006900000005000200000000000e0000000005000000f000000000600000100005800030000000010000f00000000000000000000c00000000000000500060000000001000000000060000000000000090000000000000000b000a00040000000090000000000c00000000030000f030060000000000000000000f00360000000b00000006000000000000500000000000b10b00000000000000000030000050000000000000006000000001060000080d00000000000000d000fb00006000500000000004000d400008000000000000050006000010000200000900900000000f06000000600000000000009600500400080000000000000000000000000060000400d000000050000000,
  0xa056606000000000000000040500ad00003500000000000000000000000b0000000000000000060000000000000b0000000000000000f0000000000000050000000000000000c00000000000000000000000000000a6800000000000000000000000000001000000060000400001000100e044000080009bb0000005b0000600001006008000000000a0000000000000a1a0200000800f8000000000000000000006009009000000000514000000003a0960f00000000009e0b000060000000a0400000000000000000000000f000000000100000000100a0000000010cf40004000000000000000000000000000b000000000e000000000090160000009000000000a000c00b00000000000000350000000000000000000000006000000000000000000090f000000008d000000600000900000000060f00002fa0000060000000680000000000000600000f0000000000000000000000ba0006000050000000000600400000000000000050020000600000000600000000000069c000d000030000005000090006006000000c000000030000000000000001600006000000000880000000605018001000000000000000000000000000000000a00000000000000000e000000040000000080000000006000050002000f300c60003005000000440000d00000000000000000000003800600000800000000000080000b0000,
  0xb00000000c00100900000400a5d00d050040a00020e0f0000050e0026000000000c0000080000000000000006000000e05200600000000006000000000000b0f300000000001000000083000e000000e0e0000b000a0b500000f0000a4000000000000000000900880009000060000080b0a0000c000000a4000090000000000000005000d00000c08000000000000dc000000000000000000000000000004000000060000d500000000000000b0000060000008c0000040000000005a00000000000b000000e060000000000004090000000000000000006000000000e0000a0000000000000000000000060000000000000000001000000000000040000000500080000000b00000000000000000a9000000008000000030000400000060000000f0000040800008000f0000000000000000e000000000000000008000520800500000100c0040000000000000000000009000000000060060000000005000000000000005009000000000a00d100000000000000000000800000000000000300c8000600005000000006a00000000000060090a00000000000900000050000d00000090000400400000000000b055000f000000000000000000000000000060a000a00000600000000000f000000000000000b000000b000000000006000060100000000008000600900000900000008000000000000000000008b0000,
  0x8000b00000000000020040000000b0d0b000000005006000000000000600e00000000000000080000000c0000000000000000000000b00000000005050000000000f000d00000000800000000000040100000000000000000000c00000000006000000000000f000000090000000005000000005c000000000009090000000000000000060004c0000060000060000004000000900040000000000000000005800000000000c0000006d0000e000e0e00000000200c00d4060000000200690000000000a000000030004c000cf00d00060000000f00000000000000000000000e00900000000000000000000080050080000000400c00d000d000000c040030000000000c00000b050000000009006050000000000000000000000090a010000000000000000e0000000066000000000000e000000000050000400f000000000000f0000000000000000000000000d00000000000000f00900000000e000400500000088000000000000000000000000000a06000000c0050940001c0000b00040e0402000000f0000000100600d00000000666001900000a000000000000000000200000000b0806000c00000000000000f00080100000000a9090000000000000009300000000e00000000100000000000000000005000600000066000000000000b0000000000000000a09b500000000000000020050f00000000d0005,
  0xa000000000050000800000000c00000000d00000000000000000000606800000f0000000000000000000000086000009000a00000cf000b0000000000000b000060606d00006000a0000b000000000000020000000201000000600f006b00000040a000000000000000000000000060000000000000000018d00000003000000f00040506000060cf000090000010000a0100000000000008c000000000000000000040000000000000000000000d500000000900001008003000000000000000a0000e0000000000e00000d0b00060b0000000000000000000000000e0000000902500000000000100000010010000000300000060a0000040000000400000030e0000000000000006000000401000000000000000005005050000000000000e0000080000000e0000080000050000e0000000000000d000000000000000000a00000c00000000000000000be0008000000d00000000f020a000000000000ff0906040004000005050000000000f000000000000000000500000c00e60000500000000000000000b000000000b000000000000000000100900000f020f00000008000000090000000000006000006000000000100000000100000000004000bf0000000006006004000000000000000400000000c100000000000000010000000b00000b80000000000690004005000000100000000f00a10080000000001,
  0x800000000000000000000c10000000000b000000b8000000000000000006000000000000000000000000000000000000000000005000001050000000000100600000000f060000000d0000000000d00000000fa0a0000000000c000ec0000000000003e00000000000f00a0000000085000000000000000000660000600000000f000000006009000000080090005000000009000e000000005050658000000000900000c000000000000b00000c0600000000000000000000000000000c0e00000004020000000000004000a0006000080000000000000000f00030000b000008a000000000000500000000a010e000000580600c000a00000005d0000000d00100000080000f40060040006005010000000060000000050000000034000000000000000b03004000005000000000000060000fa0460000000005d0000100000000e50009000000060000000000000b000000000400c0000006b000a0000000005000000c00000006000000000000040000cc00f00000000000000000000000000000000000000000000000b000000000500080000000000b2000000006000000000000500000400c0000000000006410e505000000050000900a00900000900500d00003000020040015000500000600000b0000000050020000db0508900000000000000000000000000000b000000000000060000060000000,
  0xa000006000300500000100004000000050000000000005000000000009a00100300000000001093009000000d0c00c009400000000000000060002000000000006003000000000a00080000000000500f000000000000006000e00000004000a0f000000000060000000000305000000200000000000000038f0e000aa0000000000000000000000d00a000600000000051000a000000ed0000080000030000001000000000060006005000000006000900000000040000000000d500c000000300000000000000000000c500b00000000000000000000000000050009010000080c00b000e00000000000a0900000900060f000000600f001000500080000000006000000000d00060000000000000f30000043000000000000000000900e000000000b09000c0000004000000100000000080000002050000a0000ad040000600000500600000000000000040010000000000000600e0000000550b060000081000001a0f000a00000000000000000000000000000056002000000000000005000806600e005004800000060000000000000000c000dd008060000000001a0000000000001010000c6000000000a1060000000000a0000000000000462300000005000b0000500000a000b000000060000000000000030040e000a09000000b00000000000000000058000066000000000000e00000000000f00050b000a,
  0x900006000990000000600040060000a6d00000000d000b000200000000000f000000000000001000090000660000060002000000800090b0600900000090000600000000000000000090060000c000000000d603006000300000000000000000a000000000000000000000000006003000000080050000009d000900006000000000000000906000400003000a0000500030000000000a600000000000f00540000640004000000b0000800020000a009a00ca00000000ae00004000000010000000000c000000000000001000000d000000a0000000000000d00000a00000000a0000640f400000c00058000000000000000000b600000000b000a000000f0d0000000000000000000000000900900000101000b00000000000000000600080f6000000000000000008e0660000000000e10000000000a10b00001000000000f0a000000000d00c000000080060000000000000000000000600000000600000000009000000001000000b00500000d0a000500006000f000e0a600000000000000000000000a400100000400a00000000000000400000f00000000003000020a00a000003000f40000000100500000a04050000001000000900040000000000300000000000ba0000000000000000001000000000000bb004000030090a000000000060002000000b0000000000d00000000b000040000000000100000b00,
  0x8e000000400004000af0000000000000000090009050005000000000000000002000000000000500000000000000000120000000e000000006306000050000009600d006000000000000000c0a00000000000500000000b000000000060000a0000009000f00000000c0000000004000a00e00004006000f0000000000900d10000000000000d00000060000000000000000860050000000fa090000000004000f00000200000000000000060000000000000000800006006000008000006000050e00000e0000000100000000000500000000800000010008000a000c6000000000d000000009000000000000000000000000f0000500000500102000000000068200000000000506a000000d000000060000000000006004000000c0e600000200560000a00000a0000000000000000f000bf00000000b8000000508000b008600005000000a00500000000800000004c0000000000af0f5a000000000060090000000890000f005010000000000005000000000000d0006009000000000000000c000d0000590050000e0000000000000000000000c000005030000000000000000000f60d00100a0000800b00000090000a5000000000000001000000000f000000005000400040a005000000002000000000a010000000000000060000000005000000020600a004000000e0000604000a00000094000000000000000,
  0x5b600a0100f000000003060040000000000000000050000080b0000000f00000000090300400000d0000000eb0eba000f000e09010000000300e00000006000000000900000000000002060e500500000005004000900100000000000040000000060000a0000004000000000000c000000006000a000090000900c8000000005060000011f000bb006a090000086090ba0b0000d0800a0000000000000000030000000000ac000000040a000000000f000000d0900000f00000000a00000000500000100000000000040000005006006000c0900300000000000000000060c0000100000000b00200000000000000000000020006b00000000f000f0000000020a0000000085000001000c000050050008600020000200000000000000000000c0000090000000300600300000000050c000000f00000a00fc0fa2200020b000b0e05050900d000000000604400000f000080000000d000f0000040600d0010000000000000000000080000000100000000000000000000000000000000060000000000000d60005008000040000009d0000000000000020000000029090060000000d000c5000100000000000100df0000000005000000000000000000d06000f0000610c000000000090900090000000000400000000000006000000000640000f0000000050000860000d06e00600050000000030ef00006a0000a000050,
  0xe05000000800090b00000000000650600080000000000000500200005000000000000000000000000006090000000000f09000000000000000000000000000000000000000000000004c0000509000c00006000000000000000000b0a00000000600000000000020800000000000a0c60020009000004000f400000000005000009000200000000000000a00000000000000000000500000d00000000000300a00900009200000006006055050140000006000000600009000000000000f6400b060045000000006000300000000000d0000000000000000600000000000d000000000000200f090000d00500030004090003000000000000005000000630000006e000000f00000000000000000000050000020b0600009000000000000b000000f000000000000006000000006009000000400000000000000005000c08000b00000000050006000000030040006000000000000090000a000000f000000000b98000050100000000000060000000000000000000000d00000000000000000005000000009000050000000000001080000000f00490000600000500000000000000000000100cc000002000600000000000000f050000068000000000000000500000000006000000000000050000000e0a000f000100000004000000060010006000000000000000000050080090060050000000000000000000000000000,
  0xe0000050000500a00040600d005806000005000000000000000006e000002530004000000000800000060000000000100000000000000000000000003000000000f200300b00d00050000000000a04000011600d00000005000c0600800000300000000006000000a0a00b300000000040000000040000000c50000000000000006f005d00008000000000f02e060000009c00000000500000000000001000000d0060000d60000600004080040000000000e0006069000a00000000200000b0000000000020000090000800b0000000000900000000000000000b0000000040e000000000000000000000300b000f0000600008060000000fc00000000000c0660000000000000000000000000600008e00500e000009600050000c00400000000000500000000800c600000a0000000005009e06000000b00000000600000000000090000000000080b00002400000000000000d40000000b800a00c202000000000c0310000000300a00000000c00000000c00000000000000000000000000000000000000000000000000030000000000000600000030f00000000600090010000e00000050000000000090000020808008002000000000000000000000f0f00000000000000000000000600000000000000000000000f00000000000000000000a000000600000003000000005c0a090905000c06000000000,
  0x40000d0000000600500d00000000000000000000600405f0a000000006800000000055000000cd00e00a0000001010900045000008000000de01000003000f00060090000000000080008000b0000010a000006b0000000000000010460000050d0ea000300900000e04000000090001500e0000000000804000d0000000a800600000800000d4000000000000050600006004000000a90010500a00050000300003064000000005000005005500000d600000000000b05010000000068020000000504c90000460000000000c000600000a96660f0000c00000050000c00000ef0000000000000c0a080000d640b0009000000000e00060b0000000000000360000002650000000006010050d00000f30000000009000600000000000000000500040000d00060000000000000005000090000000c0000000900000000006c0000000000a000e000000009000000f2030b008001400005000000000000400e00000000c040c0000600000002000000850080600000000000000000000000000000000000a0000000c0000500a0000000000000000000630000000a900e00000006000000090a8000200e000000200006b000000d00a0000030400000000000000000000006000400000000000900006000040000000400000f00000000b00000000000020200080980000000b050600000000000500c0601e00000c00000e,
  0x8200000000000000000000000090010000000190a0000000080000000060000a00c03000000000008000f006a010000000000000000008500066000000b030200020000fb000000060006800060000000e000000000000090010600002b000004e000f300600000a05c00000200440f0000000c009800000100600f000500900080a00600005f0000000006f000000000000000c0004805000000000006500000000000b0d5050000690000008d0cb000a02100060900000000000000010000000c068009000000000c0d001a00000005a0000000080000e00000006060800000ff00000000000000000000000000b01000000000800000005000300046000030000a080000500000a000000000000f0590000000610500500010000f05f00020000000004d0000900f00000000001500a0e0000080c0000000f000000000009960000400e00000000090000000000c00840001000d00026004000000000600040f00040000b0050000000008960d0000bc00f0000000060000605c000000d00050000000056e05000500000f0c00b0000000000000fa00a00a0000e005008b09a600006005000000000000000000000000950008008005000e0000000092000000060000005000000000008000600060000000000000002000c000a00af0000b20000bd000000b000a6a2000000000000000002000e00060000c036e000002,
  0x20000000000000a00050000b0005040000000300600a400000000000960f0000000040900060000000000000d0900000006000000520001a00000005000000000300000000000000000010300000000000000000606c9000000000060000000210001000050000000000000100000900900ff00800000000000f800500c000000c00000000000000000000000090090002000010b0000000000000000090000000000000800000e00002d00006000050000010000b6032005000000500f0000000000002000000d50b00a000b00000105000009000000000dd4005000d0140000000000300000000060f0c0000400f0000050000020000000500003000000000000000100500005081000d405091000000000d00000b0000080000000c000000000000f0000209f00100d00000060da00000004000a000004800060100080000016b000000a0000d000050060004e3f0000a000005000e000050005000300000b0000010000000a000a00060060001000000000000000006050000cf006000000c000006091b0050000040000060a00060f000b500000e0009000006000000500080000000500d0400000900000600c00200020020000042000000000000000000000000000f000000000000b0f8000020000c00006000000800060000f0000e00005100060090000000002000e15008000f000a00000e0a000000000a00100,
  0x5b000000d0060000b0000000b0009000000000000050000009000e000000900000000000000000000008000000000000f0000006000000f00006000000050000000280000010900000009000600000000001000000000000000000000000d000ac00400b505f000080000000000b008500000000000000060e0000000000100000000000500e00f4000003400000040e0010056001080000000000000000000d00000000000f00205000000050000000000a00010000003f600000090b1000000060000000000000000000006002000000000000000000c0000000000b000b981000000000b400000900000000005080000000000010a0000000900000300000d0000000f000500005060b00040000000400000000b00000000000100000000900d0009d0000000f00300000000000b00100000000000000a00000000000006000000000000000000008000002000040000100000000000b000600000010000600000000009c3000000e0000005005000000000000000000000000600000900006000080060200f0000fd00000000d400000000a0e00a0000000000000c000000000000000000054000000e0000000000000e0000000000400000000000000050000000100000000d0000000a00a000000820060060000000006d0000b0000000b040000008001800000f00600a00002000000000000000020000000900e0000,
  0xb0010000d00000c0000000000000009000000008000000000040060a00099000000000000000000000000000008001d090605e03000000000056b00000000000000000000600000090001000000000090100000000000000800b00009000606bc6040000000c000500000000200080b2000000000005000080000e0c00000d000a0050040000100600000e0008900d602000d000606000000000060000050000100b000f9000000f0080c00500c09000000000000001028f0a000000b000005a0000a0000000600000000000000000064000000e02000000000000000000000000000200660000000000000600e003a0e0600000000000000000d0000000010000000000004000ca0001000000100000000000000000400900000000000000000000000e400000000001000000000060e0a00a00000000000002d00000006000000000900c00000000000040000fc0000500000100000000000000000000a4060000000000ba000f000000c0500000a0005000000000000050000000000050360600005540000000100000000000000010c0000600000000000000000000006cc0005066900690000000005000900000000a0000a0900000000c000300540002008b060000d00000500008600000000000000000000e0000000000000060000050000004e000000b00090000000000060009200000f0000000000001000e0004,
  0x30000004000454b0003a000010000000000005aa04b8950000006000100000000f000000bd5b050000000000000000000000000020e00000540e0000000000000000c00000000200b01000000000000000000000020060000c0000f000c00000500000a0600000b06b0000040000000000f000000e00060000600000000d200060000b1001006b00000b090020000010000000006000000000060d000000000000000c60002800100000d04000a0000000000000000000e0000000000600a0000060b00b000000095000060fc000000500000000000baa00000050006e0000400000000000b000000000a00cc0030000000c0c000001000500600b00000000500000008c0a0000000000009e600000000a0600000000006008ba0000004a0000600301000000000000000040000060000000000100d00100020010040080000000c6004001000000000000000900600000a02001500000000000900000200080000000e000500000f00005000000060000000000f000000000060c50006100000000c600a000f560083000000000bd000c00060100b000a0000000000000f04016000a00a0ab000030000000000000e00200100506b006c0010a20000000000056080090d000000000000000040000000000050300000000c0000000002000000a00000c00000000001c0000b050300000006c00000000d0000600c0000000,
  0x10000000000c060d000000000c5008500000060000000c00000300000060000000000010060000000000000000000000505005000a000a0000f00f00000000061000460000e000000000000000000004000000000000050000040000004000000000800000000000030000000000f0000000000000000000000000f00b5000c4006000b00000000000f00000000003000000010900000000040000a0030000000000e50042006050000000000d00000000f000601b9000500a0000500001100060000000006008100e00002b00000500000061000000000000d00500060051000000000090000b00000000000000000000100000000000009000030000000000303000000009090050000a0060a00000300000000060004030000000009c00050000800000cf660000e009f0c0a0850d0000004010000000000000000090100000060000060060000008800000000060000000000000000000000f000000003005000f000c0000050000060060b00000000050000c92000004d0300000000050000c0008000e02530608000000000fc00500000000000d00000000005000090600000006000a0c050340400e000000000004e000000080000000600006050000000000c0000040000000000000000005000000002d060000000ec000000000000000000609c001050a800000020000600000000f20000008a0000000000000,
  0x5200c0001405000000066000000000b00000400508054000000000a0090000000f05000000000000000000050089200a0000003008000000000e9000e0040000800d0800000009000000000000003000000a0000000b00003200000000060040000080400000c910150000000000000000000020006006080c604400000000000000000000600006000060c0020006c00006000005000200000000c00000c50100000004e005000000000000104000000000000b0550c008000000000d1000000009000d0a000000a0000000000600000400000000800000000900b001ef000000000600000000a630a001606000060000500004000000000000000000006000d500000000050000000e00000300000640e30000810000b30f00f00000f03a06f000000000050000000000806ee00b00400040000080000e06608000035009000906000400000000000f000000000f0f0024004000c3a0000960000000000000000000000000000f000000641020e0000000000000010000900900e0008f1080000000e00000009400000000000000f000000009000400000000000f0c000000060600000900440a80003550c000006e0840d522300000a00040400000000060c09000690d00000000000000000000001000043000d0000004a006000004000002d0000020080f06000004000a000800000000000000001000800080f00000b,
  0x8b00000000000010005000010000a60000d0100006000000000000000010000d0510000000000000000d000000b3040100040400c0000050020000000100000010000f000000000000505000001f05000000000100009020020a000000b00000000a6000000000000000006000f000000000c000b00000000600b000000000e0000c9050000d5b00000000000000020000000f00e0000000f0000800000004506000000100000e000e05000000a00000040000000a0000080000585500e00000400c000090500000000000d0000000000000e006600b00060000050080cc0000d00900000800600100000000300600000000000006000d0000000000008000000060190600000500100000900e000000000006a050000600000000005000000000002000000000051000060f000000900000000000000c000004001000000000f000f0540200004000000000e500300f00000000090000000c000c00f60e00e0000000000060000600f00000004c050594000066d40000000004000050054000000050e0200000d00503f0500000e0008000000100400000000000e000f000040000056001000000000050950000a6e90000500000e00090002000100d000000000000506000000000000000000000d0000040600b0000008c00000a0000006b4000000608000a80000980000000000000000005f00400004000000f000003,
  0x490000100005e00000009040080000000004e0100000000000003000af00a00001600000e0000000094c00000000c00000000030000000900000000000000003010064000600000060c000003010000000d60000606020040000d000a06b0000000000000000b0000001f90000ce0000c0000080090a0000000a080050000000a000000c000de00000060a00eb0032000f00060b000000000000000000000006000000000000900020000000a0000b0000fb00060a000080000000d00000000000006b0a0000000c0dc000000010000a00900f0090086000030000000000000f000000000000f060000d05098080000002000a00000000d000500e000004905000f000005000000000000000a00000068000000000000000f06020010b000000165060806000f0000506b00000e0000000000f40c0b50000090e009000000060c00000083b00c000060000000000000980000100f0010000000a00000005001000002c0000000000000600000b0000c00000009000000000000000000000550000c00b1060000d4000000060a000000000000006a000000b00600000000900f60d0000e5000910000d000000b0d61f010240004000060043000000a000000a500000000020090000000c80000000080000600009b00000000000106800000000080000000001f0006000e000f0000000060400080005000000000b000600,
  0x8000001000000000000b00000000000006600000000000000600050100000f0016000400109000000500000001006000002000000a000619000000000000000000000000066050ef0020000d0050a0000000800b6000d080c000001000300d0006900900c00000000000000000400000000004000050c100080000a52f000000000000b0000900f00000000000d000050b00050f002b009000000000000000000000009520600000100002e050000000000000010250aa00000900000b00000000000f0000060000006980000d90006000010b00005000000000000000000fb0c5000a00000006f000000000000000e5000000000000000000e0a05000c00300000f0000000b000a0060000000000c000000526600000d000000b00f0500008600e00a00000000c0c00000000000000900060f0000000030100190000000f606000000000000000090000c00000d00000b60300000000000c050000600000e00000ee0000500b0000000000008000000001bc009000c0f00040000050000008000040d0b040000000001000000c0a000006400e010000000000309000100000005000000000060004000e40000000a00060060000600050090a0ee00000005000009200090300000000000920000000060000300600b90000a510302000800000000000a0000054c0a0000000300500004a10100000004a0000000b1000,
  0x40000000003a0000000006404000406006008b0010000000000800000050000f00840f0000008000000e00000c000000f000002000000010000400002000a0c00000f0000000acc003b009000000610000001000006d0005c00000000f0001a000000f00000b0080000800520000e0000000e1d000000000800000df0000000000e00d0020000060c00000c500000f000006000000000c0100fd00000000000000000e00009500000f0000006a000000000500088600f03560050080000000000100d00000000009000000040000000030000600600f006100110000000a0000c000000a000f000540000005066030800900000000e20000000f000000000400000d006000000000fc060000e50d0080000000800008000000080004000000006000c00000000000000000e0096003b00000000002090090009000005003000a0900000a00000000000001000e00d010f000800000060b016008000090000000000d00a008000000f000e0000050500000a0000000000000d00000a000000000000000f00001000000000000a00000000061000900000000000000c060800000000000000600200000f0000000000550200000000002000000900000000000000000000000000050000000000000106e000000d000000000400000060000000000400000b00000600090c004000000e00022000d000000600300000000000080,
  0x2e00000d0000000400a80001060000600b000f06060060000200240000000000006000000f0500000e000000001000a00000000006000050480f0006000000000000060060000000f0000000600000000060040500000c00a00060000f00000e0e100060000005000c090000000000000000000000b050e00809b0800e0600000000000d00000000000000e00000000009000060000000000000300100000000ba2000000e500000002000000000000f0a00000a0062e20000e0000a00000000000008a60605000000000000900c009030b0000006000000010db50000040d0e0030000c0a0500a0000000e05300100d400000040000000000000000000000000000000000000b00000c60b0020000f00000000000f000000000a0008000010000000000000000000000001400000000f500000000c00000000000000006000000000820001000a00009a0000008000000900050004000000000000a00000000000000090000000000500003000000b00000e0080008000005000904000500c00040f00000008b50006080c00080400009064600000030000000c00000000508000600001000000000d0000000000000000a00060df0800000000060080000080c000000000000000060600500000002000000000200004000000600c400200000000080000000c0008000008000a00000000000000002000d0000000b00000,
  0x50600000400000350000e0e0f000000000e0000b0000000000f2000a10000000f00f600904b0800e200692000000000000000b000062e0810b010d000000000100000e00068008660000508500b0c000420000090091000f0000000a00000000000000000000000c00b500000030000000e01600001000009000010000000004000006050000050900a000cc0b000e0d0010d0000000000a300b0002000000004c00000000000100000000008000b00005a004ee0000001000800005abc0000e000000000c040000005020d00f0000000506000c0000080f000200a00000b0000010000000db000a000005290eec4000060000100000000580a00010e04030d00f0006d080000040050000000040005000060000c00000000002000100000a000000000050000006000001000000099f00000200900d500d000000000f02004a0003000a00000090006c0605006960ad0000000000000100d000600000000004006000c004006000a16e0000300080000000000060000000f0000090d000000000009000000000b0100000000000000f00b2e000000040010000004c00000000065000c0f00000060000000000000850500f0000050b00f000060ea0000050000000000000060000000000060000090d000000480009000510000d001900000000ff0000f000000650060581000000000000000b000090fd000006c0c0000009,
  0x2006000000000c0000050000000e0c00080d006000000000005000000000000000f01b00000000d060400d0b000d000f5000500009800000006000000050000050090050c900400000000c00010b000009000000060000500a400a0000a000000005000000000000f000000000004010000a050060000000606d0000000d000000090d600000006800900000000a00000006000060000000080000600000000000e01000a00000000040005008008000000000000002000000000000000500004000080100000800000400100200005b000b006000000000000ad00000d0ea00600095800000005003000090000064000000000006b00050aa0013080000200100000600401960e000100600000a0100050000000000000b00000000000a000600f000000a0000000000009000043100800a40000001015d00002000000000000000009000640000000000000b050001000000600000050000f0d040000cd005000060e00010030b000000e0400000000000000806f000008a0000000000064b000060a0300003550000008000000060000000000000009b006000e00800000a000a100000c01c06056800000000000000000e000000a0000000060e000000020030006c6000b00000300080000d02000000600000016000000f000050000000000000000000e0080000000000c59000000000f0000000900a0e00040000000,
  0x6000044000030f000600400000000000000000800000000000010000cb80002006c00002000000200000006060060006000000006000000a0d0000400bd04000a00006660000000000000000006b000f6000000003020000e0900600500000e0000060000040050a6000000a8000000000f080004080000000000060c060c9008600000006000ed000000000005b200000400002cf800ae000e0000000000000a0000fec00000000000500d0800020000d0080900000040000001af001010d0000000f0000600000000600050a060065000000200000e0500c000050000000000000646000000000f00000005000002008000001f20000000000000000e000100200001000f00040018000000000300000000000c002000000000000000034c0800000000000620000000008000a100000000110000090086000000000006000d00000080000000000000008000000000f00c00e00000000ba6000060a00000d000000000600000060000000080600000000000000e000005c0fd00000030000000000400d00ca00000005000000001000300055200900c0000000000000502006100006800800a000000000e0000a000605500000000000000a00c090006000000000900000000000000000a0100008000203c6000000b008000660000000000000000050600a501000b00001e9000000c000000000000010000000000006,
  0x80a000000000000000000d0000000155000000100008000000000c012a00000040000000000dd00040000000005000a00000000000bf0d500000000e000300000000000a0091f000000000000000f00000000404000000000000050000000000000000000020000a0f000000300000090000000000010000000500d0c00000005000630a00000014000f8e5000030005006009000b00000000000085900000000032000002000010000000000f080100000d50000c00060010448000f03100080000000000d000000000000e000b0f02c10000300001e00000000b00000000c000c0500f60000000000040000001000000d0000000001000000013fa0000000900000000000100000500a0000000a00500900010a0000000046f0000000b00000000000205000000000000ec000000090000800000000000e005c00b0000000000060f0000004000001000100000000fb0000000000e080000002000c0001000000008000000600000000d4000000a0000000e0002500200005000000010000000000000000300e066e000000c0000090090904e0206c0000200e0000000000000046f0000000000000a0000d000040040000f000000000a080500fc00460000dd50000000400000000000000400000000000500004000000000000000390000d400000000000200f00e0900406004e0f0090f90000,
  0x10005b060060000000000e0b0040000000fa0b00030020000060000000008f0000000000000df0000c506000000000a006000063000004000000002a0000000a0800000000030000000ea000000003e0e100d00005000600000000f000000000100000f03000090000040000000000bb000660000f0000e0090000000080000000004000005000000000000000b00a0101004b0000000500000000001060000005900008060000000000000000000000002401000008000600000400000020ed0500015000600000c00060000000a00000f000000000401006000000a01000c0090000a000000000000000f020000000000a0000f00100600000000100001000000002000000d030a0004000000010000b005a00000f0000c00900a00100b0060f000b00000e0000b04000000000000008000000e000060000000000000001000400e00000c000000001000500000b0600000bb0000000a000000f00000006002000000000100000000f100e00000000000090090900f00000e0f00000000600b0500000000000000010002000000e406000005010000000000a01000e000100060000000000000c002000000f600000c018000d00000100aea0000000000000000000600000090e50000000f00000b000c450f00001000000000000040e0000000000000000000005b00000100000000000000000000000d000010a00,
  0xc000820800e60300900000500060c0000106001f000000fb01000000030006000000400000000000050f04000b600000000000100309d000000000060000010000000090000e00000a000800003000000800600000800000000000000500c000000000b000000001001000000001000050080000000002009c040006d0318060000800009060060a0a00c00060040045010000000000a00000300006000060000009120600e000000060e00000000f000000000500000000000060000f00008082009f000000000000000000000000000000b0000000000000300300064c00000060000000000080000000000030005df010200600000000f08000000000a000000000050b000000000060a00000300000006000000000258000000050000000000000000b0000e0000010060000d20c00f10000002200b00009a00000001000000000400000f9f00000000030000000000006000000620f004000000000050000050bf000e60500060000f00b0030000010000a000000000c00006000000d0000600000000006000000a0000000000000000610000000000000ae00010d0000500000e0060f00420000d0006000600000f0000a80004d0000100000200001000c0000000000069010000000002000000000b00000000000060011000c6080003000001000f00000095000050000200000a00000e50000000000000000,
  0xe00001000000c20e90000b8000006000000d0000b000a000000090000000000004000000005000000066000000000000d9000b00100000000000000050f000000000b030000e00040a01100c00830b00d2000000006009000000f00000400d080000000000000000f9080000300000050000000000000000000060080040610030000210000000f0000000e000400000000e00c000e00b0100b005000000000d0010060000100000000900005004009c0000a000000d000f0000000f4000000c0000900000e0360000000000000000dc00000500060450cc0000000640000000000a033001f00005000000a8a00c05010000000000000000106a0a5a61000600009300000001000c000300000a00800000000000900a000000a5000000e600003600b000000000000006000000000c0e0040c500d050f00b10000000000000000000000000e000000e00000c00000060b0a000004000000b00a60c0000000000000900000000000000080f000023002000000020c020e000000000000000000000200000006008000000900050300200000000000000a000300a00000000000000000000f00000000a8008000000005c000041000000000400000000020f0000000010f0900200050030000000000000000000d3000000fa000600000f00006000000000000000000090000000ae00000010060c00000000000000000000d000,
  0xe060000024000020400d0a00000e00ac0000000d00a000000092050090000020a006600000000a0a050300500000000f00900000000080030000020f000d0000630004000460c000f00000000000000d00000060000000000a00800000000e00060000500000a050a00b00c000000000000010002000600000200000000a0000000e0001000f000000f0000c0100e00000006000b0000000e0000000000a09000000000000d0000000000000600000a000e0000a040200000050000f060000000000000000046040000e000000006004000004e010000006000000000000000000001000000500d0f000000ac00000005000100000000000a0500d08000000000002000000000e5600660f0c060000000000e0000000000000000d000021000003000000000a000d00a0000001200060000006000000000b0000050e514000a0c00000803f300e000000006000b0f00d00f000500005000000b000000000900000000f00000000000b0f0000000b000250100900040060000f0c0008a0052005003000000000101000000000000d0000000000009090000008000200b00009001000f0600006009300005000000600001000000000900000000090040800052000006000200004000000000000b000000000000d00f009f000e605f00000400000000f0000000000008000000000e00800020000000000c0600000040000561
]


-- Tree (7, 10) with trivial group
def v7_0 : Nat := 0
def d7_1 : Nat := pow2Lane 1 (expandTo32 8 1 c7_b1)
def v7_1 : Nat := Nat.lor (dupHalf 1 v7_0) d7_1
def d7_2 : Nat := pow2Lane 2 (expandTo32 8 2 c7_b2)
def v7_2 : Nat := Nat.lor (dupHalf 2 v7_1) d7_2
def d7_3 : Nat := pow2Lane 3 (expandTo32 8 3 c7_b3)
def v7_3 : Nat := Nat.lor (dupHalf 3 v7_2) d7_3
def d7_4 : Nat := pow2Lane 4 (expandTo32 8 4 c7_b4)
def v7_4 : Nat := Nat.lor (dupHalf 4 v7_3) d7_4
def d7_5 : Nat := pow2Lane 5 (expandTo32 8 5 c7_b5)
def v7_5 : Nat := Nat.lor (dupHalf 5 v7_4) d7_5
def d7_6 : Nat := pow2Lane 6 (expandTo32 8 6 c7_b6)
def v7_6 : Nat := Nat.lor (dupHalf 6 v7_5) d7_6
def d7_7 : Nat := unpackLeafDelta 10 7 (dupHalf 7 v7_6) (expandTo32 8 7 c7_leafZ)
def v7_7 : Nat := Nat.lor (dupHalf 7 v7_6) d7_7
def allErr7 : Nat := Nat.lor (checkIntErr 10 1 (dupHalf 1 v7_0) d7_1) (Nat.lor (checkNodupErr 1 v7_1) (Nat.lor (checkIntErr 10 2 (dupHalf 2 v7_1) d7_2) (Nat.lor (checkNodupErr 2 v7_2) (Nat.lor (checkIntErr 10 3 (dupHalf 3 v7_2) d7_3) (Nat.lor (checkNodupErr 3 v7_3) (Nat.lor (checkIntErr 10 4 (dupHalf 4 v7_3) d7_4) (Nat.lor (checkNodupErr 4 v7_4) (Nat.lor (checkIntErr 10 5 (dupHalf 5 v7_4) d7_5) (Nat.lor (checkNodupErr 5 v7_5) (Nat.lor (checkIntErr 10 6 (dupHalf 6 v7_5) d7_6) (Nat.lor (checkNodupErr 6 v7_6) (Nat.lor (checkLeafErr 10 7 (dupHalf 7 v7_6) d7_7) (checkNodupErr 7 v7_7)))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma okErr7 : allErr7 = 0 := rfl
def V7 (i : Fin 8) : Nat := match i.val with
  | 0 => v7_0
  | 1 => v7_1
  | 2 => v7_2
  | 3 => v7_3
  | 4 => v7_4
  | 5 => v7_5
  | 6 => v7_6
  | _ => v7_7
def D7 (i : Fin 7) : Nat := match i.val with
  | 0 => d7_1
  | 1 => d7_2
  | 2 => d7_3
  | 3 => d7_4
  | 4 => d7_5
  | 5 => d7_6
  | _ => d7_7
theorem emb7 : AdmitsMonotoneEmbedding 7 10 := by
  have h := okErr7
  unfold allErr7 at h
  obtain ⟨h0, h⟩ := nat_lor_eq_zero h
  obtain ⟨h1, h⟩ := nat_lor_eq_zero h
  obtain ⟨h2, h⟩ := nat_lor_eq_zero h
  obtain ⟨h3, h⟩ := nat_lor_eq_zero h
  obtain ⟨h4, h⟩ := nat_lor_eq_zero h
  obtain ⟨h5, h⟩ := nat_lor_eq_zero h
  obtain ⟨h6, h⟩ := nat_lor_eq_zero h
  obtain ⟨h7, h⟩ := nat_lor_eq_zero h
  obtain ⟨h8, h⟩ := nat_lor_eq_zero h
  obtain ⟨h9, h⟩ := nat_lor_eq_zero h
  obtain ⟨h10, h⟩ := nat_lor_eq_zero h
  obtain ⟨h11, h⟩ := nat_lor_eq_zero h
  obtain ⟨h12, h⟩ := nat_lor_eq_zero h
  have h13 := h
  refine admits_trivial (d := 7) (n := 10) (by omega) (by omega) V7 D7 rfl ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> rfl
  · intro i hi; fin_cases i
    · exact h0
    · exact h2
    · exact h4
    · exact h6
    · exact h8
    · exact h10
    · simp at hi
  · exact h12
  · intro i; fin_cases i
    · exact h1
    · exact h3
    · exact h5
    · exact h7
    · exact h9
    · exact h11
    · exact h13

-- Tree (10, 14) with trivial group
def v10_0 : Nat := 0
def d10_1 : Nat := pow2Lane 1 (expandTo32 8 1 c10_b1)
def v10_1 : Nat := Nat.lor (dupHalf 1 v10_0) d10_1
def d10_2 : Nat := pow2Lane 2 (expandTo32 8 2 c10_b2)
def v10_2 : Nat := Nat.lor (dupHalf 2 v10_1) d10_2
def d10_3 : Nat := pow2Lane 3 (expandTo32 8 3 c10_b3)
def v10_3 : Nat := Nat.lor (dupHalf 3 v10_2) d10_3
def d10_4 : Nat := pow2Lane 4 (expandTo32 8 4 c10_b4)
def v10_4 : Nat := Nat.lor (dupHalf 4 v10_3) d10_4
def d10_5 : Nat := pow2Lane 5 (expandTo32 8 5 c10_b5)
def v10_5 : Nat := Nat.lor (dupHalf 5 v10_4) d10_5
def d10_6 : Nat := pow2Lane 6 (expandTo32 8 6 c10_b6)
def v10_6 : Nat := Nat.lor (dupHalf 6 v10_5) d10_6
def d10_7 : Nat := pow2Lane 7 (expandTo32 8 7 c10_b7)
def v10_7 : Nat := Nat.lor (dupHalf 7 v10_6) d10_7
def d10_8 : Nat := pow2Lane 8 (expandTo32 8 8 c10_b8)
def v10_8 : Nat := Nat.lor (dupHalf 8 v10_7) d10_8
def d10_9 : Nat := pow2Lane 9 (expandTo32 8 9 c10_b9)
def v10_9 : Nat := Nat.lor (dupHalf 9 v10_8) d10_9
def d10_10 : Nat := unpackLeafDelta 14 10 (dupHalf 10 v10_9) (expandTo32 8 10 c10_leafZ)
def v10_10 : Nat := Nat.lor (dupHalf 10 v10_9) d10_10
def allErr10 : Nat := Nat.lor (checkIntErr 14 1 (dupHalf 1 v10_0) d10_1) (Nat.lor (checkNodupErr 1 v10_1) (Nat.lor (checkIntErr 14 2 (dupHalf 2 v10_1) d10_2) (Nat.lor (checkNodupErr 2 v10_2) (Nat.lor (checkIntErr 14 3 (dupHalf 3 v10_2) d10_3) (Nat.lor (checkNodupErr 3 v10_3) (Nat.lor (checkIntErr 14 4 (dupHalf 4 v10_3) d10_4) (Nat.lor (checkNodupErr 4 v10_4) (Nat.lor (checkIntErr 14 5 (dupHalf 5 v10_4) d10_5) (Nat.lor (checkNodupErr 5 v10_5) (Nat.lor (checkIntErr 14 6 (dupHalf 6 v10_5) d10_6) (Nat.lor (checkNodupErr 6 v10_6) (Nat.lor (checkIntErr 14 7 (dupHalf 7 v10_6) d10_7) (Nat.lor (checkNodupErr 7 v10_7) (Nat.lor (checkIntErr 14 8 (dupHalf 8 v10_7) d10_8) (Nat.lor (checkNodupErr 8 v10_8) (Nat.lor (checkIntErr 14 9 (dupHalf 9 v10_8) d10_9) (Nat.lor (checkNodupErr 9 v10_9) (Nat.lor (checkLeafErr 14 10 (dupHalf 10 v10_9) d10_10) (checkNodupErr 10 v10_10)))))))))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma okErr10 : allErr10 = 0 := rfl
def V10 (i : Fin 11) : Nat := match i.val with
  | 0 => v10_0
  | 1 => v10_1
  | 2 => v10_2
  | 3 => v10_3
  | 4 => v10_4
  | 5 => v10_5
  | 6 => v10_6
  | 7 => v10_7
  | 8 => v10_8
  | 9 => v10_9
  | _ => v10_10
def D10 (i : Fin 10) : Nat := match i.val with
  | 0 => d10_1
  | 1 => d10_2
  | 2 => d10_3
  | 3 => d10_4
  | 4 => d10_5
  | 5 => d10_6
  | 6 => d10_7
  | 7 => d10_8
  | 8 => d10_9
  | _ => d10_10
theorem emb10 : AdmitsMonotoneEmbedding 10 14 := by
  have h := okErr10
  unfold allErr10 at h
  obtain ⟨h0, h⟩ := nat_lor_eq_zero h
  obtain ⟨h1, h⟩ := nat_lor_eq_zero h
  obtain ⟨h2, h⟩ := nat_lor_eq_zero h
  obtain ⟨h3, h⟩ := nat_lor_eq_zero h
  obtain ⟨h4, h⟩ := nat_lor_eq_zero h
  obtain ⟨h5, h⟩ := nat_lor_eq_zero h
  obtain ⟨h6, h⟩ := nat_lor_eq_zero h
  obtain ⟨h7, h⟩ := nat_lor_eq_zero h
  obtain ⟨h8, h⟩ := nat_lor_eq_zero h
  obtain ⟨h9, h⟩ := nat_lor_eq_zero h
  obtain ⟨h10, h⟩ := nat_lor_eq_zero h
  obtain ⟨h11, h⟩ := nat_lor_eq_zero h
  obtain ⟨h12, h⟩ := nat_lor_eq_zero h
  obtain ⟨h13, h⟩ := nat_lor_eq_zero h
  obtain ⟨h14, h⟩ := nat_lor_eq_zero h
  obtain ⟨h15, h⟩ := nat_lor_eq_zero h
  obtain ⟨h16, h⟩ := nat_lor_eq_zero h
  obtain ⟨h17, h⟩ := nat_lor_eq_zero h
  obtain ⟨h18, h⟩ := nat_lor_eq_zero h
  have h19 := h
  refine admits_trivial (d := 10) (n := 14) (by omega) (by omega) V10 D10 rfl ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> rfl
  · intro i hi; fin_cases i
    · exact h0
    · exact h2
    · exact h4
    · exact h6
    · exact h8
    · exact h10
    · exact h12
    · exact h14
    · exact h16
    · simp at hi
  · exact h18
  · intro i; fin_cases i
    · exact h1
    · exact h3
    · exact h5
    · exact h7
    · exact h9
    · exact h11
    · exact h13
    · exact h15
    · exact h17
    · exact h19

-- Tree (13, 18) with trivial group
def v13_0 : Nat := 0
def d13_1 : Nat := pow2Lane 1 (expandTo32 8 1 c13_b1)
def v13_1 : Nat := Nat.lor (dupHalf 1 v13_0) d13_1
def d13_2 : Nat := pow2Lane 2 (expandTo32 8 2 c13_b2)
def v13_2 : Nat := Nat.lor (dupHalf 2 v13_1) d13_2
def d13_3 : Nat := pow2Lane 3 (expandTo32 8 3 c13_b3)
def v13_3 : Nat := Nat.lor (dupHalf 3 v13_2) d13_3
def d13_4 : Nat := pow2Lane 4 (expandTo32 8 4 c13_b4)
def v13_4 : Nat := Nat.lor (dupHalf 4 v13_3) d13_4
def d13_5 : Nat := pow2Lane 5 (expandTo32 8 5 c13_b5)
def v13_5 : Nat := Nat.lor (dupHalf 5 v13_4) d13_5
def d13_6 : Nat := pow2Lane 6 (expandTo32 8 6 c13_b6)
def v13_6 : Nat := Nat.lor (dupHalf 6 v13_5) d13_6
def d13_7 : Nat := pow2Lane 7 (expandTo32 8 7 c13_b7)
def v13_7 : Nat := Nat.lor (dupHalf 7 v13_6) d13_7
def d13_8 : Nat := pow2Lane 8 (expandTo32 8 8 c13_b8)
def v13_8 : Nat := Nat.lor (dupHalf 8 v13_7) d13_8
def d13_9 : Nat := pow2Lane 9 (expandTo32 8 9 c13_b9)
def v13_9 : Nat := Nat.lor (dupHalf 9 v13_8) d13_9
def d13_10 : Nat := pow2Lane 10 (expandTo32 8 10 c13_b10)
def v13_10 : Nat := Nat.lor (dupHalf 10 v13_9) d13_10
def d13_11 : Nat := pow2Lane 11 (expandTo32 8 11 c13_b11)
def v13_11 : Nat := Nat.lor (dupHalf 11 v13_10) d13_11
def d13_12 : Nat := pow2Lane 12 (expandTo32 8 12 c13_b12)
def v13_12 : Nat := Nat.lor (dupHalf 12 v13_11) d13_12
def d13_13 : Nat := unpackLeafDelta 18 13 (dupHalf 13 v13_12) (expandTo32 8 13 c13_leafZ)
def v13_13 : Nat := Nat.lor (dupHalf 13 v13_12) d13_13
def allErr13 : Nat := Nat.lor (checkIntErr 18 1 (dupHalf 1 v13_0) d13_1) (Nat.lor (checkNodupErr 1 v13_1) (Nat.lor (checkIntErr 18 2 (dupHalf 2 v13_1) d13_2) (Nat.lor (checkNodupErr 2 v13_2) (Nat.lor (checkIntErr 18 3 (dupHalf 3 v13_2) d13_3) (Nat.lor (checkNodupErr 3 v13_3) (Nat.lor (checkIntErr 18 4 (dupHalf 4 v13_3) d13_4) (Nat.lor (checkNodupErr 4 v13_4) (Nat.lor (checkIntErr 18 5 (dupHalf 5 v13_4) d13_5) (Nat.lor (checkNodupErr 5 v13_5) (Nat.lor (checkIntErr 18 6 (dupHalf 6 v13_5) d13_6) (Nat.lor (checkNodupErr 6 v13_6) (Nat.lor (checkIntErr 18 7 (dupHalf 7 v13_6) d13_7) (Nat.lor (checkNodupErr 7 v13_7) (Nat.lor (checkIntErr 18 8 (dupHalf 8 v13_7) d13_8) (Nat.lor (checkNodupErr 8 v13_8) (Nat.lor (checkIntErr 18 9 (dupHalf 9 v13_8) d13_9) (Nat.lor (checkNodupErr 9 v13_9) (Nat.lor (checkIntErr 18 10 (dupHalf 10 v13_9) d13_10) (Nat.lor (checkNodupErr 10 v13_10) (Nat.lor (checkIntErr 18 11 (dupHalf 11 v13_10) d13_11) (Nat.lor (checkNodupErr 11 v13_11) (Nat.lor (checkIntErr 18 12 (dupHalf 12 v13_11) d13_12) (Nat.lor (checkNodupErr 12 v13_12) (Nat.lor (checkLeafErr 18 13 (dupHalf 13 v13_12) d13_13) (checkNodupErr 13 v13_13)))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
lemma okErr13 : allErr13 = 0 := rfl
def V13 (i : Fin 14) : Nat := match i.val with
  | 0 => v13_0
  | 1 => v13_1
  | 2 => v13_2
  | 3 => v13_3
  | 4 => v13_4
  | 5 => v13_5
  | 6 => v13_6
  | 7 => v13_7
  | 8 => v13_8
  | 9 => v13_9
  | 10 => v13_10
  | 11 => v13_11
  | 12 => v13_12
  | _ => v13_13
def D13 (i : Fin 13) : Nat := match i.val with
  | 0 => d13_1
  | 1 => d13_2
  | 2 => d13_3
  | 3 => d13_4
  | 4 => d13_5
  | 5 => d13_6
  | 6 => d13_7
  | 7 => d13_8
  | 8 => d13_9
  | 9 => d13_10
  | 10 => d13_11
  | 11 => d13_12
  | _ => d13_13
theorem emb13 : AdmitsMonotoneEmbedding 13 18 := by
  have h := okErr13
  unfold allErr13 at h
  obtain ⟨h0, h⟩ := nat_lor_eq_zero h
  obtain ⟨h1, h⟩ := nat_lor_eq_zero h
  obtain ⟨h2, h⟩ := nat_lor_eq_zero h
  obtain ⟨h3, h⟩ := nat_lor_eq_zero h
  obtain ⟨h4, h⟩ := nat_lor_eq_zero h
  obtain ⟨h5, h⟩ := nat_lor_eq_zero h
  obtain ⟨h6, h⟩ := nat_lor_eq_zero h
  obtain ⟨h7, h⟩ := nat_lor_eq_zero h
  obtain ⟨h8, h⟩ := nat_lor_eq_zero h
  obtain ⟨h9, h⟩ := nat_lor_eq_zero h
  obtain ⟨h10, h⟩ := nat_lor_eq_zero h
  obtain ⟨h11, h⟩ := nat_lor_eq_zero h
  obtain ⟨h12, h⟩ := nat_lor_eq_zero h
  obtain ⟨h13, h⟩ := nat_lor_eq_zero h
  obtain ⟨h14, h⟩ := nat_lor_eq_zero h
  obtain ⟨h15, h⟩ := nat_lor_eq_zero h
  obtain ⟨h16, h⟩ := nat_lor_eq_zero h
  obtain ⟨h17, h⟩ := nat_lor_eq_zero h
  obtain ⟨h18, h⟩ := nat_lor_eq_zero h
  obtain ⟨h19, h⟩ := nat_lor_eq_zero h
  obtain ⟨h20, h⟩ := nat_lor_eq_zero h
  obtain ⟨h21, h⟩ := nat_lor_eq_zero h
  obtain ⟨h22, h⟩ := nat_lor_eq_zero h
  obtain ⟨h23, h⟩ := nat_lor_eq_zero h
  obtain ⟨h24, h⟩ := nat_lor_eq_zero h
  have h25 := h
  refine admits_trivial (d := 13) (n := 18) (by omega) (by omega) V13 D13 rfl ?_ ?_ ?_ ?_
  · intro i; fin_cases i <;> rfl
  · intro i hi; fin_cases i
    · exact h0
    · exact h2
    · exact h4
    · exact h6
    · exact h8
    · exact h10
    · exact h12
    · exact h14
    · exact h16
    · exact h18
    · exact h20
    · exact h22
    · simp at hi
  · exact h24
  · intro i; fin_cases i
    · exact h1
    · exact h3
    · exact h5
    · exact h7
    · exact h9
    · exact h11
    · exact h13
    · exact h15
    · exact h17
    · exact h19
    · exact h21
    · exact h23
    · exact h25

-- Tree (16, 22) with order-16 group grpQ8Z4
def v16_0 : Nat := c16_root
def d16_1 : Nat := pow2Lane 1 (expandTo32 8 1 c16_b5)
def g16_1 : Nat := expandTo32 4 1 c16_g5
def v16_1 : Nat := applyG4 22 1 permQ8Z4 g16_1 (Nat.lor (dupHalf 1 v16_0) d16_1)
def d16_2 : Nat := pow2Lane 2 (expandTo32 8 2 c16_b6)
def g16_2 : Nat := expandTo32 4 2 c16_g6
def v16_2 : Nat := applyG4 22 2 permQ8Z4 g16_2 (Nat.lor (dupHalf 2 v16_1) d16_2)
def d16_3 : Nat := pow2Lane 3 (expandTo32 8 3 c16_b7)
def g16_3 : Nat := expandTo32 4 3 c16_g7
def v16_3 : Nat := applyG4 22 3 permQ8Z4 g16_3 (Nat.lor (dupHalf 3 v16_2) d16_3)
def d16_4 : Nat := pow2Lane 4 (expandTo32 8 4 c16_b8)
def g16_4 : Nat := expandTo32 4 4 c16_g8
def v16_4 : Nat := applyG4 22 4 permQ8Z4 g16_4 (Nat.lor (dupHalf 4 v16_3) d16_4)
def d16_5 : Nat := pow2Lane 5 (expandTo32 8 5 c16_b9)
def g16_5 : Nat := expandTo32 4 5 c16_g9
def v16_5 : Nat := applyG4 22 5 permQ8Z4 g16_5 (Nat.lor (dupHalf 5 v16_4) d16_5)
def d16_6 : Nat := pow2Lane 6 (expandTo32 8 6 c16_b10)
def g16_6 : Nat := expandTo32 4 6 c16_g10
def v16_6 : Nat := applyG4 22 6 permQ8Z4 g16_6 (Nat.lor (dupHalf 6 v16_5) d16_6)
def d16_7 : Nat := pow2Lane 7 (expandTo32 8 7 c16_b11)
def g16_7 : Nat := expandTo32 4 7 c16_g11
def v16_7 : Nat := applyG4 22 7 permQ8Z4 g16_7 (Nat.lor (dupHalf 7 v16_6) d16_7)
def d16_8 : Nat := pow2Lane 8 (expandTo32 8 8 c16_b12)
def g16_8 : Nat := expandTo32 4 8 c16_g12
def v16_8 : Nat := applyG4 22 8 permQ8Z4 g16_8 (Nat.lor (dupHalf 8 v16_7) d16_8)
def d16_9 : Nat := pow2Lane 9 (expandTo32 8 9 c16_b13)
def g16_9 : Nat := expandTo32 4 9 c16_g13
def v16_9 : Nat := applyG4 22 9 permQ8Z4 g16_9 (Nat.lor (dupHalf 9 v16_8) d16_9)
def d16_10 : Nat := pow2Lane 10 (expandTo32 8 10 c16_b14)
def g16_10 : Nat := expandTo32 4 10 c16_g14
def v16_10 : Nat := applyG4 22 10 permQ8Z4 g16_10 (Nat.lor (dupHalf 10 v16_9) d16_10)
def d16_11 : Nat := pow2Lane 11 (expandTo32 8 11 c16_b15)
def g16_11 : Nat := expandTo32 4 11 c16_g15
def v16_11 : Nat := applyG4 22 11 permQ8Z4 g16_11 (Nat.lor (dupHalf 11 v16_10) d16_11)
def d16_12 : Nat := unpackLeafDelta 22 12 (dupHalf 12 v16_11) (expandTo32 8 12 c16_leafZ)
def g16_12 : Nat := expandTo32 4 12 c16_leafG
def v16_12 : Nat := applyG4 22 12 permQ8Z4 g16_12 (Nat.lor (dupHalf 12 v16_11) d16_12)
def allErr16 : Nat := Nat.lor (checkIntErr 22 1 (dupHalf 1 v16_0) d16_1) (Nat.lor (checkCanonErr 22 1 permQ8Z4 v16_1 15) (Nat.lor (checkNodupErr 1 v16_1) (Nat.lor (checkIntErr 22 2 (dupHalf 2 v16_1) d16_2) (Nat.lor (checkCanonErr 22 2 permQ8Z4 v16_2 15) (Nat.lor (checkNodupErr 2 v16_2) (Nat.lor (checkIntErr 22 3 (dupHalf 3 v16_2) d16_3) (Nat.lor (checkCanonErr 22 3 permQ8Z4 v16_3 15) (Nat.lor (checkNodupErr 3 v16_3) (Nat.lor (checkIntErr 22 4 (dupHalf 4 v16_3) d16_4) (Nat.lor (checkCanonErr 22 4 permQ8Z4 v16_4 15) (Nat.lor (checkNodupErr 4 v16_4) (Nat.lor (checkIntErr 22 5 (dupHalf 5 v16_4) d16_5) (Nat.lor (checkCanonErr 22 5 permQ8Z4 v16_5 15) (Nat.lor (checkNodupErr 5 v16_5) (Nat.lor (checkIntErr 22 6 (dupHalf 6 v16_5) d16_6) (Nat.lor (checkCanonErr 22 6 permQ8Z4 v16_6 15) (Nat.lor (checkNodupErr 6 v16_6) (Nat.lor (checkIntErr 22 7 (dupHalf 7 v16_6) d16_7) (Nat.lor (checkCanonErr 22 7 permQ8Z4 v16_7 15) (Nat.lor (checkNodupErr 7 v16_7) (Nat.lor (checkIntErr 22 8 (dupHalf 8 v16_7) d16_8) (Nat.lor (checkCanonErr 22 8 permQ8Z4 v16_8 15) (Nat.lor (checkNodupErr 8 v16_8) (Nat.lor (checkIntErr 22 9 (dupHalf 9 v16_8) d16_9) (Nat.lor (checkCanonErr 22 9 permQ8Z4 v16_9 15) (Nat.lor (checkNodupErr 9 v16_9) (Nat.lor (checkIntErr 22 10 (dupHalf 10 v16_9) d16_10) (Nat.lor (checkCanonErr 22 10 permQ8Z4 v16_10 15) (Nat.lor (checkNodupErr 10 v16_10) (Nat.lor (checkIntErr 22 11 (dupHalf 11 v16_10) d16_11) (Nat.lor (checkCanonErr 22 11 permQ8Z4 v16_11 15) (Nat.lor (checkNodupErr 11 v16_11) (Nat.lor (checkLeafErr 22 12 (dupHalf 12 v16_11) d16_12) (Nat.lor (checkCanonErr 22 12 permQ8Z4 v16_12 15) (checkNodupErr 12 v16_12)))))))))))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma okErr16 : allErr16 = 0 := rfl
def V16 (t : Fin 13) : Nat := match t.val with
  | 0 => v16_0
  | 1 => v16_1
  | 2 => v16_2
  | 3 => v16_3
  | 4 => v16_4
  | 5 => v16_5
  | 6 => v16_6
  | 7 => v16_7
  | 8 => v16_8
  | 9 => v16_9
  | 10 => v16_10
  | 11 => v16_11
  | _ => v16_12
def D16 (t : Fin 12) : Nat := match t.val with
  | 0 => d16_1
  | 1 => d16_2
  | 2 => d16_3
  | 3 => d16_4
  | 4 => d16_5
  | 5 => d16_6
  | 6 => d16_7
  | 7 => d16_8
  | 8 => d16_9
  | 9 => d16_10
  | 10 => d16_11
  | _ => d16_12
def Gv16 (t : Fin 12) : Nat := match t.val with
  | 0 => g16_1
  | 1 => g16_2
  | 2 => g16_3
  | 3 => g16_4
  | 4 => g16_5
  | 5 => g16_6
  | 6 => g16_7
  | 7 => g16_8
  | 8 => g16_9
  | 9 => g16_10
  | 10 => g16_11
  | _ => g16_12
theorem emb16 : AdmitsMonotoneEmbedding 16 22 := by
  have h := okErr16
  unfold allErr16 at h
  obtain ⟨h0, h⟩ := nat_lor_eq_zero h
  obtain ⟨h1, h⟩ := nat_lor_eq_zero h
  obtain ⟨h2, h⟩ := nat_lor_eq_zero h
  obtain ⟨h3, h⟩ := nat_lor_eq_zero h
  obtain ⟨h4, h⟩ := nat_lor_eq_zero h
  obtain ⟨h5, h⟩ := nat_lor_eq_zero h
  obtain ⟨h6, h⟩ := nat_lor_eq_zero h
  obtain ⟨h7, h⟩ := nat_lor_eq_zero h
  obtain ⟨h8, h⟩ := nat_lor_eq_zero h
  obtain ⟨h9, h⟩ := nat_lor_eq_zero h
  obtain ⟨h10, h⟩ := nat_lor_eq_zero h
  obtain ⟨h11, h⟩ := nat_lor_eq_zero h
  obtain ⟨h12, h⟩ := nat_lor_eq_zero h
  obtain ⟨h13, h⟩ := nat_lor_eq_zero h
  obtain ⟨h14, h⟩ := nat_lor_eq_zero h
  obtain ⟨h15, h⟩ := nat_lor_eq_zero h
  obtain ⟨h16, h⟩ := nat_lor_eq_zero h
  obtain ⟨h17, h⟩ := nat_lor_eq_zero h
  obtain ⟨h18, h⟩ := nat_lor_eq_zero h
  obtain ⟨h19, h⟩ := nat_lor_eq_zero h
  obtain ⟨h20, h⟩ := nat_lor_eq_zero h
  obtain ⟨h21, h⟩ := nat_lor_eq_zero h
  obtain ⟨h22, h⟩ := nat_lor_eq_zero h
  obtain ⟨h23, h⟩ := nat_lor_eq_zero h
  obtain ⟨h24, h⟩ := nat_lor_eq_zero h
  obtain ⟨h25, h⟩ := nat_lor_eq_zero h
  obtain ⟨h26, h⟩ := nat_lor_eq_zero h
  obtain ⟨h27, h⟩ := nat_lor_eq_zero h
  obtain ⟨h28, h⟩ := nat_lor_eq_zero h
  obtain ⟨h29, h⟩ := nat_lor_eq_zero h
  obtain ⟨h30, h⟩ := nat_lor_eq_zero h
  obtain ⟨h31, h⟩ := nat_lor_eq_zero h
  obtain ⟨h32, h⟩ := nat_lor_eq_zero h
  obtain ⟨h33, h⟩ := nat_lor_eq_zero h
  obtain ⟨h34, h⟩ := nat_lor_eq_zero h
  have h35 := h
  refine admits_sym16 (d := 16) (n := 22) (by omega) (grpQ8Z4 c16_g0 (by decide)) V16 D16 Gv16 (by decide) ?_ ?_ ?_ ?_ ?_
  · intro t; fin_cases t <;> rfl
  · intro t ht; fin_cases t
    · exact h0
    · exact h3
    · exact h6
    · exact h9
    · exact h12
    · exact h15
    · exact h18
    · exact h21
    · exact h24
    · exact h27
    · exact h30
    · simp at ht
  · exact h33
  · intro t; fin_cases t
    · exact h1
    · exact h4
    · exact h7
    · exact h10
    · exact h13
    · exact h16
    · exact h19
    · exact h22
    · exact h25
    · exact h28
    · exact h31
    · exact h34
  · intro t; fin_cases t
    · exact h2
    · exact h5
    · exact h8
    · exact h11
    · exact h14
    · exact h17
    · exact h20
    · exact h23
    · exact h26
    · exact h29
    · exact h32
    · exact h35

-- Tree (20, 27) with order-16 group grpQ16
def v20_0 : Nat := c20_root
def d20_1 : Nat := pow2Lane 1 (expandTo32 8 1 c20_b5)
def g20_1 : Nat := expandTo32 4 1 c20_g5
def v20_1 : Nat := applyG4 27 1 permQ16 g20_1 (Nat.lor (dupHalf 1 v20_0) d20_1)
def d20_2 : Nat := pow2Lane 2 (expandTo32 8 2 c20_b6)
def g20_2 : Nat := expandTo32 4 2 c20_g6
def v20_2 : Nat := applyG4 27 2 permQ16 g20_2 (Nat.lor (dupHalf 2 v20_1) d20_2)
def d20_3 : Nat := pow2Lane 3 (expandTo32 8 3 c20_b7)
def g20_3 : Nat := expandTo32 4 3 c20_g7
def v20_3 : Nat := applyG4 27 3 permQ16 g20_3 (Nat.lor (dupHalf 3 v20_2) d20_3)
def d20_4 : Nat := pow2Lane 4 (expandTo32 8 4 c20_b8)
def g20_4 : Nat := expandTo32 4 4 c20_g8
def v20_4 : Nat := applyG4 27 4 permQ16 g20_4 (Nat.lor (dupHalf 4 v20_3) d20_4)
def d20_5 : Nat := pow2Lane 5 (expandTo32 8 5 c20_b9)
def g20_5 : Nat := expandTo32 4 5 c20_g9
def v20_5 : Nat := applyG4 27 5 permQ16 g20_5 (Nat.lor (dupHalf 5 v20_4) d20_5)
def d20_6 : Nat := pow2Lane 6 (expandTo32 8 6 c20_b10)
def g20_6 : Nat := expandTo32 4 6 c20_g10
def v20_6 : Nat := applyG4 27 6 permQ16 g20_6 (Nat.lor (dupHalf 6 v20_5) d20_6)
def d20_7 : Nat := pow2Lane 7 (expandTo32 8 7 c20_b11)
def g20_7 : Nat := expandTo32 4 7 c20_g11
def v20_7 : Nat := applyG4 27 7 permQ16 g20_7 (Nat.lor (dupHalf 7 v20_6) d20_7)
def d20_8 : Nat := pow2Lane 8 (expandTo32 8 8 c20_b12)
def g20_8 : Nat := expandTo32 4 8 c20_g12
def v20_8 : Nat := applyG4 27 8 permQ16 g20_8 (Nat.lor (dupHalf 8 v20_7) d20_8)
def d20_9 : Nat := pow2Lane 9 (expandTo32 8 9 c20_b13)
def g20_9 : Nat := expandTo32 4 9 c20_g13
def v20_9 : Nat := applyG4 27 9 permQ16 g20_9 (Nat.lor (dupHalf 9 v20_8) d20_9)
def d20_10 : Nat := pow2Lane 10 (expandTo32 8 10 c20_b14)
def g20_10 : Nat := expandTo32 4 10 c20_g14
def v20_10 : Nat := applyG4 27 10 permQ16 g20_10 (Nat.lor (dupHalf 10 v20_9) d20_10)
def d20_11 : Nat := pow2Lane 11 (expandTo32 8 11 c20_b15)
def g20_11 : Nat := expandTo32 4 11 c20_g15
def v20_11 : Nat := applyG4 27 11 permQ16 g20_11 (Nat.lor (dupHalf 11 v20_10) d20_11)
def d20_12 : Nat := pow2Lane 12 (expandTo32 8 12 c20_b16)
def g20_12 : Nat := expandTo32 4 12 c20_g16
def v20_12 : Nat := applyG4 27 12 permQ16 g20_12 (Nat.lor (dupHalf 12 v20_11) d20_12)
def d20_13 : Nat := pow2Lane 13 (expandTo32 8 13 c20_b17)
def g20_13 : Nat := expandTo32 4 13 c20_g17
def v20_13 : Nat := applyG4 27 13 permQ16 g20_13 (Nat.lor (dupHalf 13 v20_12) d20_13)
def d20_14 : Nat := pow2Lane 14 (expandTo32 8 14 c20_b18)
def g20_14 : Nat := expandTo32 4 14 c20_g18
def v20_14 : Nat := applyG4 27 14 permQ16 g20_14 (Nat.lor (dupHalf 14 v20_13) d20_14)
def d20_15 : Nat := pow2Lane 15 (expandTo32 8 15 c20_b19)
def g20_15 : Nat := expandTo32 4 15 c20_g19
def v20_15 : Nat := applyG4 27 15 permQ16 g20_15 (Nat.lor (dupHalf 15 v20_14) d20_15)
def d20_16 : Nat := unpackLeafDelta 27 16 (dupHalf 16 v20_15) (expandTo32 8 16 c20_leafZ)
def g20_16 : Nat := expandTo32 4 16 c20_leafG
def v20_16 : Nat := applyG4 27 16 permQ16 g20_16 (Nat.lor (dupHalf 16 v20_15) d20_16)
def allErr20 : Nat := Nat.lor (checkIntErr 27 1 (dupHalf 1 v20_0) d20_1) (Nat.lor (checkCanonErr 27 1 permQ16 v20_1 15) (Nat.lor (checkNodupErr 1 v20_1) (Nat.lor (checkIntErr 27 2 (dupHalf 2 v20_1) d20_2) (Nat.lor (checkCanonErr 27 2 permQ16 v20_2 15) (Nat.lor (checkNodupErr 2 v20_2) (Nat.lor (checkIntErr 27 3 (dupHalf 3 v20_2) d20_3) (Nat.lor (checkCanonErr 27 3 permQ16 v20_3 15) (Nat.lor (checkNodupErr 3 v20_3) (Nat.lor (checkIntErr 27 4 (dupHalf 4 v20_3) d20_4) (Nat.lor (checkCanonErr 27 4 permQ16 v20_4 15) (Nat.lor (checkNodupErr 4 v20_4) (Nat.lor (checkIntErr 27 5 (dupHalf 5 v20_4) d20_5) (Nat.lor (checkCanonErr 27 5 permQ16 v20_5 15) (Nat.lor (checkNodupErr 5 v20_5) (Nat.lor (checkIntErr 27 6 (dupHalf 6 v20_5) d20_6) (Nat.lor (checkCanonErr 27 6 permQ16 v20_6 15) (Nat.lor (checkNodupErr 6 v20_6) (Nat.lor (checkIntErr 27 7 (dupHalf 7 v20_6) d20_7) (Nat.lor (checkCanonErr 27 7 permQ16 v20_7 15) (Nat.lor (checkNodupErr 7 v20_7) (Nat.lor (checkIntErr 27 8 (dupHalf 8 v20_7) d20_8) (Nat.lor (checkCanonErr 27 8 permQ16 v20_8 15) (Nat.lor (checkNodupErr 8 v20_8) (Nat.lor (checkIntErr 27 9 (dupHalf 9 v20_8) d20_9) (Nat.lor (checkCanonErr 27 9 permQ16 v20_9 15) (Nat.lor (checkNodupErr 9 v20_9) (Nat.lor (checkIntErr 27 10 (dupHalf 10 v20_9) d20_10) (Nat.lor (checkCanonErr 27 10 permQ16 v20_10 15) (Nat.lor (checkNodupErr 10 v20_10) (Nat.lor (checkIntErr 27 11 (dupHalf 11 v20_10) d20_11) (Nat.lor (checkCanonErr 27 11 permQ16 v20_11 15) (Nat.lor (checkNodupErr 11 v20_11) (Nat.lor (checkIntErr 27 12 (dupHalf 12 v20_11) d20_12) (Nat.lor (checkCanonErr 27 12 permQ16 v20_12 15) (Nat.lor (checkNodupErr 12 v20_12) (Nat.lor (checkIntErr 27 13 (dupHalf 13 v20_12) d20_13) (Nat.lor (checkCanonErr 27 13 permQ16 v20_13 15) (Nat.lor (checkNodupErr 13 v20_13) (Nat.lor (checkIntErr 27 14 (dupHalf 14 v20_13) d20_14) (Nat.lor (checkCanonErr 27 14 permQ16 v20_14 15) (Nat.lor (checkNodupErr 14 v20_14) (Nat.lor (checkIntErr 27 15 (dupHalf 15 v20_14) d20_15) (Nat.lor (checkCanonErr 27 15 permQ16 v20_15 15) (Nat.lor (checkNodupErr 15 v20_15) (Nat.lor (checkLeafErr 27 16 (dupHalf 16 v20_15) d20_16) (Nat.lor (checkCanonErr 27 16 permQ16 v20_16 15) (checkNodupErr 16 v20_16)))))))))))))))))))))))))))))))))))))))))))))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
lemma okErr20 : allErr20 = 0 := rfl
def V20 (t : Fin 17) : Nat := match t.val with
  | 0 => v20_0
  | 1 => v20_1
  | 2 => v20_2
  | 3 => v20_3
  | 4 => v20_4
  | 5 => v20_5
  | 6 => v20_6
  | 7 => v20_7
  | 8 => v20_8
  | 9 => v20_9
  | 10 => v20_10
  | 11 => v20_11
  | 12 => v20_12
  | 13 => v20_13
  | 14 => v20_14
  | 15 => v20_15
  | _ => v20_16
def D20 (t : Fin 16) : Nat := match t.val with
  | 0 => d20_1
  | 1 => d20_2
  | 2 => d20_3
  | 3 => d20_4
  | 4 => d20_5
  | 5 => d20_6
  | 6 => d20_7
  | 7 => d20_8
  | 8 => d20_9
  | 9 => d20_10
  | 10 => d20_11
  | 11 => d20_12
  | 12 => d20_13
  | 13 => d20_14
  | 14 => d20_15
  | _ => d20_16
def Gv20 (t : Fin 16) : Nat := match t.val with
  | 0 => g20_1
  | 1 => g20_2
  | 2 => g20_3
  | 3 => g20_4
  | 4 => g20_5
  | 5 => g20_6
  | 6 => g20_7
  | 7 => g20_8
  | 8 => g20_9
  | 9 => g20_10
  | 10 => g20_11
  | 11 => g20_12
  | 12 => g20_13
  | 13 => g20_14
  | 14 => g20_15
  | _ => g20_16
theorem emb20 : AdmitsMonotoneEmbedding 20 27 := by
  have h := okErr20
  unfold allErr20 at h
  obtain ⟨h0, h⟩ := nat_lor_eq_zero h
  obtain ⟨h1, h⟩ := nat_lor_eq_zero h
  obtain ⟨h2, h⟩ := nat_lor_eq_zero h
  obtain ⟨h3, h⟩ := nat_lor_eq_zero h
  obtain ⟨h4, h⟩ := nat_lor_eq_zero h
  obtain ⟨h5, h⟩ := nat_lor_eq_zero h
  obtain ⟨h6, h⟩ := nat_lor_eq_zero h
  obtain ⟨h7, h⟩ := nat_lor_eq_zero h
  obtain ⟨h8, h⟩ := nat_lor_eq_zero h
  obtain ⟨h9, h⟩ := nat_lor_eq_zero h
  obtain ⟨h10, h⟩ := nat_lor_eq_zero h
  obtain ⟨h11, h⟩ := nat_lor_eq_zero h
  obtain ⟨h12, h⟩ := nat_lor_eq_zero h
  obtain ⟨h13, h⟩ := nat_lor_eq_zero h
  obtain ⟨h14, h⟩ := nat_lor_eq_zero h
  obtain ⟨h15, h⟩ := nat_lor_eq_zero h
  obtain ⟨h16, h⟩ := nat_lor_eq_zero h
  obtain ⟨h17, h⟩ := nat_lor_eq_zero h
  obtain ⟨h18, h⟩ := nat_lor_eq_zero h
  obtain ⟨h19, h⟩ := nat_lor_eq_zero h
  obtain ⟨h20, h⟩ := nat_lor_eq_zero h
  obtain ⟨h21, h⟩ := nat_lor_eq_zero h
  obtain ⟨h22, h⟩ := nat_lor_eq_zero h
  obtain ⟨h23, h⟩ := nat_lor_eq_zero h
  obtain ⟨h24, h⟩ := nat_lor_eq_zero h
  obtain ⟨h25, h⟩ := nat_lor_eq_zero h
  obtain ⟨h26, h⟩ := nat_lor_eq_zero h
  obtain ⟨h27, h⟩ := nat_lor_eq_zero h
  obtain ⟨h28, h⟩ := nat_lor_eq_zero h
  obtain ⟨h29, h⟩ := nat_lor_eq_zero h
  obtain ⟨h30, h⟩ := nat_lor_eq_zero h
  obtain ⟨h31, h⟩ := nat_lor_eq_zero h
  obtain ⟨h32, h⟩ := nat_lor_eq_zero h
  obtain ⟨h33, h⟩ := nat_lor_eq_zero h
  obtain ⟨h34, h⟩ := nat_lor_eq_zero h
  obtain ⟨h35, h⟩ := nat_lor_eq_zero h
  obtain ⟨h36, h⟩ := nat_lor_eq_zero h
  obtain ⟨h37, h⟩ := nat_lor_eq_zero h
  obtain ⟨h38, h⟩ := nat_lor_eq_zero h
  obtain ⟨h39, h⟩ := nat_lor_eq_zero h
  obtain ⟨h40, h⟩ := nat_lor_eq_zero h
  obtain ⟨h41, h⟩ := nat_lor_eq_zero h
  obtain ⟨h42, h⟩ := nat_lor_eq_zero h
  obtain ⟨h43, h⟩ := nat_lor_eq_zero h
  obtain ⟨h44, h⟩ := nat_lor_eq_zero h
  obtain ⟨h45, h⟩ := nat_lor_eq_zero h
  obtain ⟨h46, h⟩ := nat_lor_eq_zero h
  have h47 := h
  refine admits_sym16 (d := 20) (n := 27) (by omega) (grpQ16 c20_g0 (by decide)) V20 D20 Gv20 (by decide) ?_ ?_ ?_ ?_ ?_
  · intro t; fin_cases t <;> rfl
  · intro t ht; fin_cases t
    · exact h0
    · exact h3
    · exact h6
    · exact h9
    · exact h12
    · exact h15
    · exact h18
    · exact h21
    · exact h24
    · exact h27
    · exact h30
    · exact h33
    · exact h36
    · exact h39
    · exact h42
    · simp at ht
  · exact h45
  · intro t; fin_cases t
    · exact h1
    · exact h4
    · exact h7
    · exact h10
    · exact h13
    · exact h16
    · exact h19
    · exact h22
    · exact h25
    · exact h28
    · exact h31
    · exact h34
    · exact h37
    · exact h40
    · exact h43
    · exact h46
  · intro t; fin_cases t
    · exact h2
    · exact h5
    · exact h8
    · exact h11
    · exact h14
    · exact h17
    · exact h20
    · exact h23
    · exact h26
    · exact h29
    · exact h32
    · exact h35
    · exact h38
    · exact h41
    · exact h44
    · exact h47

end OMA.Mo168099H1

theorem OMA.solution : OMA.R_mo_168099_R2.H1 :=
  ⟨OMA.Mo168099H1.emb7, OMA.Mo168099H1.emb10, OMA.Mo168099H1.emb13,
   OMA.Mo168099H1.emb16, OMA.Mo168099H1.emb20⟩
