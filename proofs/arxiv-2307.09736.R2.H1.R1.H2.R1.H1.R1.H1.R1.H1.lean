import OMAReductions.R_arxiv_2307_09736_R2_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
-- Credit: @Qwert-ly

namespace CyclicOrders259

open Finset
open OMA.R_arxiv_2307_09736_R2

private def Sign (x : ℤ) : Prop := x = 1 ∨ x = -1

private theorem signNeg {x : ℤ} (h : Sign x) : Sign (-x) := by
  rcases h with h | h <;> simp [Sign, h]

private def Good (n : ℕ) : Prop :=
  ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

section Blocks

variable {G : Type} [AddCommGroup G]

-- The three kinds of blocks have arguments z-i, z+i and -(z+i).
private def diff (a : G → ℤ) (i z : G) := a (z - i)
private def plus (a : G → ℤ) (i z : G) := a (z + i)
private def back (a : G → ℤ) (i z : G) := a (-(z + i))

private def pick {α : Type} (a b c d : α) (r : Fin 4) : α :=
  if r = 0 then a else if r = 1 then b else if r = 2 then c else d

-- Goethals–Seidel with the two middle block rows interchanged.
private def tile (a b c d : G → ℤ) (r t : Fin 4) : G → G → ℤ :=
  pick
    (pick (-(diff a)) (back b) (back c) (back d) t)
    (pick (back c) (plus d) (diff a) (-(plus b)) t)
    (pick (back b) (diff a) (-(plus d)) (plus c) t)
    (pick (back d) (-(plus c)) (plus b) (diff a) t) r

private theorem tileSign (a b c d : G → ℤ)
    (pa : ∀ x, Sign (a x)) (pb : ∀ x, Sign (b x))
    (pc : ∀ x, Sign (c x)) (pd : ∀ x, Sign (d x))
    (r t : Fin 4) (i j : G) : Sign (tile a b c d r t i j) := by
  fin_cases r <;> fin_cases t <;> simp +decide [tile, pick, diff, plus, back] <;>
    first | exact pa _ | exact pb _ | exact pc _ | exact pd _
          | exact signNeg (pa _) | exact signNeg (pb _)
          | exact signNeg (pc _) | exact signNeg (pd _)

variable [Fintype G]

private def dot (f g : G → G → ℤ) (i j : G) := ∑ z, f i z * g j z

omit [AddCommGroup G] in
private theorem negL (f g : G → G → ℤ) (i j : G) :
    dot (-f) g i j = -dot f g i j := by
  simp [dot, neg_mul, Finset.sum_neg_distrib]

omit [AddCommGroup G] in
private theorem negR (f g : G → G → ℤ) (i j : G) :
    dot f (-g) i j = -dot f g i j := by
  simp [dot, mul_neg, Finset.sum_neg_distrib]

private theorem swapPlus (a b : G → ℤ) (i j : G) :
    dot (diff a) (plus b) i j = dot (plus b) (diff a) i j := by
  unfold dot
  apply Fintype.sum_equiv (Equiv.addLeft (j-i))
  intro z
  change a (z-i) * b (z+j) = b (j-i+z+i) * a (j-i+z-j)
  rw [show j-i+z+i = z+j by abel, show j-i+z-j = z-i by abel, mul_comm]

private theorem swapBack (a b : G → ℤ) (i j : G) :
    dot (diff a) (back b) i j = dot (back b) (diff a) i j :=
  swapPlus a (fun x => b (-x)) i j

private theorem crossBack (b d : G → ℤ) (i j : G) :
    dot (back b) (plus d) i j = dot (back d) (plus b) i j := by
  unfold dot
  apply Fintype.sum_equiv (Equiv.subLeft (-i-j))
  intro z
  change b (-(z+i)) * d (z+j) = d (-(-i-j-z+i)) * b (-i-j-z+j)
  rw [show -(-i-j-z+i) = z+j by abel, show -i-j-z+j = -(z+i) by abel, mul_comm]

private theorem bothBack (b d : G → ℤ) (i j : G) :
    dot (back b) (back d) i j = dot (plus d) (plus b) i j := by
  unfold dot
  apply Fintype.sum_equiv (Equiv.subLeft (-i-j))
  intro z
  change b (-(z+i)) * d (-(z+j)) = d (-i-j-z+i) * b (-i-j-z+j)
  rw [show -i-j-z+i = -(z+j) by abel, show -i-j-z+j = -(z+i) by abel, mul_comm]

private def corr (a : G → ℤ) (s : G) := ∑ x, a x * a (x+s)

private theorem dotPlus (a : G → ℤ) (i j : G) :
    dot (plus a) (plus a) i j = corr a (j-i) := by
  unfold dot corr
  apply Fintype.sum_equiv (Equiv.addLeft i)
  intro z
  change a (z+i) * a (z+j) = a (i+z) * a (i+z+(j-i))
  rw [show i+z+(j-i) = z+j by abel, add_comm i z]

private theorem dotDiff (a : G → ℤ) (i j : G) :
    dot (diff a) (diff a) i j = corr a (j-i) := by
  unfold dot corr
  apply Fintype.sum_equiv (Equiv.addLeft (-j))
  intro z
  change a (z-i) * a (z-j) = a (-j+z) * a (-j+z+(j-i))
  rw [show -j+z+(j-i) = z-i by abel, show -j+z = z-j by abel, mul_comm]

private def gram (a b c d : G → ℤ) (r t : Fin 4) (i j : G) : ℤ :=
  dot (tile a b c d r 0) (tile a b c d t 0) i j +
  dot (tile a b c d r 1) (tile a b c d t 1) i j +
  dot (tile a b c d r 2) (tile a b c d t 2) i j +
  dot (tile a b c d r 3) (tile a b c d t 3) i j

private theorem gramSum (a b c d : G → ℤ) (r t : Fin 4) (i j : G) :
    (∑ z : Fin 4 × G, tile a b c d r z.1 i z.2 * tile a b c d t z.1 j z.2) =
      gram a b c d r t i j := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_four, gram, dot, add_assoc]

private theorem diagonal (a b c d : G → ℤ) (r : Fin 4) (i j : G) :
    gram a b c d r r i j =
      corr a (j-i) + corr b (j-i) + corr c (j-i) + corr d (j-i) := by
  fin_cases r <;>
    simp +decide [gram, tile, pick, negL, negR, bothBack, dotPlus, dotDiff,
      add_comm, add_left_comm, add_assoc]

-- Only six pairs need to be checked. Each has two cancellations.
private theorem upper (a b c d : G → ℤ) (r t : Fin 4) (i j : G)
    (h : r < t) : gram a b c d r t i j = 0 := by
  fin_cases r <;> fin_cases t <;> simp +decide at h
  all_goals
    simp +decide [gram, tile, pick, negL, negR, bothBack, swapPlus, swapBack,
      crossBack b d, crossBack c d, crossBack b c]

private theorem orthogonal (a b c d : G → ℤ)
    (hc : ∀ s : G, s ≠ 0 → corr a s + corr b s + corr c s + corr d s = 0)
    (r t : Fin 4) (i j : G) (h : r = t → i ≠ j) :
    (∑ z : Fin 4 × G, tile a b c d r z.1 i z.2 * tile a b c d t z.1 j z.2) = 0 := by
  rcases lt_trichotomy r t with hrt | rfl | htr
  · rw [gramSum, upper a b c d r t i j hrt]
  · rw [gramSum, diagonal, hc _ (sub_ne_zero.mpr (h rfl).symm)]
  · calc
      _ = ∑ z : Fin 4 × G, tile a b c d t z.1 j z.2 * tile a b c d r z.1 i z.2 :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = 0 := (gramSum a b c d t r j i).trans (upper a b c d t r j i htr)

end Blocks

section Twist

variable {G : Type} [CommRing G]

private theorem twistedSymmetry (a b c d : G → ℤ) (u : G)
    (hu : u * u = 1) (ha : ∀ x, a (-(u*x)) = a x)
    (hbc : ∀ x, c x = b (u*x)) (hd : ∀ x, d (u*x) = d x)
    (r t : Fin 4) (i j : G) :
    tile a b c d r t (u*i) j = tile a b c d t r (u*j) i := by
  have he : -(u*(j-u*i)) = i-u*j := by rw [mul_sub, ← mul_assoc, hu, one_mul, neg_sub]
  have hp : u*(j+u*i) = i+u*j := by rw [mul_add, ← mul_assoc, hu, one_mul, add_comm]
  have hq : u*(i+u*j) = j+u*i := by rw [mul_add, ← mul_assoc, hu, one_mul, add_comm]
  have ea : a (j-u*i) = a (i-u*j) := (ha _).symm.trans (congrArg a he)
  have ep : d (j+u*i) = d (i+u*j) := (hd _).symm.trans (congrArg d hp)
  have key (x y : G) : -(u*x) + -y = u * (-(u*y) + -x) := by
    rw [mul_add, mul_neg, mul_neg, ← mul_assoc, hu, one_mul, add_comm]
  fin_cases r <;> fin_cases t <;>
    simp +decide [tile, pick, diff, plus, back, ea, ep, hbc, hp, hq]
  all_goals
    first
    | exact congrArg b (key i j)
    | exact congrArg b (key j i).symm
    | exact ((hd (-(u*i) + -j)).symm).trans (congrArg d (key j i).symm)

private theorem fromBlocks [Fintype G] [DecidableEq G] (n : ℕ)
    (size : 4 * Fintype.card G = n+1)
    (a b c d : G → ℤ) (u : G)
    (pa : ∀ x, Sign (a x)) (pb : ∀ x, Sign (b x))
    (pc : ∀ x, Sign (c x)) (pd : ∀ x, Sign (d x))
    (hu : u * u = 1) (ha : ∀ x, a (-(u*x)) = a x)
    (hbc : ∀ x, c x = b (u*x)) (hd : ∀ x, d (u*x) = d x)
    (hc : ∀ s : G, s ≠ 0 → corr a s + corr b s + corr c s + corr d s = 0) :
    Good n := by
  let H : Matrix (Fin 4 × G) (Fin 4 × G) ℤ :=
    Matrix.of fun i j => tile a b c d i.1 j.1 (u*i.2) j.2
  have hs : H.IsSymm := by
    apply Matrix.IsSymm.ext
    rintro ⟨r,i⟩ ⟨t,j⟩
    exact twistedSymmetry a b c d u hu ha hbc hd _ _ _ _
  have pm : ∀ i j, H i j = 1 ∨ H i j = -1 :=
    fun i j => tileSign a b c d pa pb pc pd i.1 j.1 (u*i.2) j.2
  have bound : ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (0 : ℤ) := by
    rintro ⟨r,i⟩ ⟨t,j⟩ h
    have ne : r = t → u*i ≠ u*j := by
      intro e f
      apply h
      refine Prod.ext e ?_
      change i = j
      simpa only [← mul_assoc, hu, one_mul] using congrArg (u * ·) f
    have hz : (∑ z, H (r,i) z * H (t,j) z) = 0 :=
      orthogonal a b c d hc r t (u*i) (u*j) ne
    simp only [hz, abs_zero, le_refl]
  have card : Fintype.card (Fin 4 × G) = n+1 := by
    rw [Fintype.card_prod, Fintype.card_fin, size]
  obtain ⟨K, sk, pk, bk⟩ :=
    restrict_bound (γ := Fin 4 × G) n (by rw [card]; omega) 0 H hs pm bound
  refine ⟨K, sk, pk, fun i j hij => (bk i j hij).trans ?_⟩
  rw [card]
  omega

end Twist

-- Bit i is one precisely at a negative position. Work with distances in ℕ
-- so the closed checks use only shifts, remainders, comparisons and addition.
private def bitAt (w i : ℕ) := (w >>> i) % 2

private def valAt (w i : ℕ) : ℤ := if bitAt w i = 0 then 1 else -1

private def seqAt (m w : ℕ) (x : ZMod (m+1)) : ℤ := valAt w x.val

private theorem seqSign (m w : ℕ) (x : ZMod (m+1)) : Sign (seqAt m w x) := by
  unfold seqAt valAt
  split <;> simp [Sign]

private def mismatch (w i j : ℕ) : ℕ := if bitAt w i = bitAt w j then 0 else 1

private theorem valProd (w i j : ℕ) :
    valAt w i * valAt w j = 1 - 2 * (mismatch w i j : ℤ) := by
  have hi : bitAt w i < 2 := Nat.mod_lt _ (by decide)
  have hj : bitAt w j < 2 := Nat.mod_lt _ (by decide)
  rcases (show bitAt w i = 0 ∨ bitAt w i = 1 by omega) with e | e <;>
    rcases (show bitAt w j = 0 ∨ bitAt w j = 1 by omega) with f | f <;>
      norm_num [valAt, mismatch, e, f]

noncomputable section

private def tally (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i s => s + f i) n

private theorem tallySum (f : ℕ → ℕ) (n : ℕ) :
    tally f n = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change tally f n + f n = (∑ i : Fin n, f i.val) + f n
    rw [ih]

private def distance (v w h : ℕ) :=
  tally (fun i => mismatch w i ((i+h) % v)) v

private theorem corrDistance (m w : ℕ) (s : ZMod (m+1)) :
    corr (seqAt m w) s =
      ((m+1 : ℕ) : ℤ) - 2 * (distance (m+1) w s.val : ℤ) := by
  have h : distance (m+1) w s.val =
      ∑ x : ZMod (m+1), mismatch w x.val (x+s).val := by
    unfold distance
    rw [tallySum]
    apply Fintype.sum_equiv (show Fin (m+1) ≃ ZMod (m+1) from Equiv.refl _)
    intro i
    rfl
  unfold corr seqAt
  simp only [valProd, Finset.sum_sub_distrib, ← Finset.mul_sum, h, Nat.cast_sum]
  simp [ZMod.card]

-- A half-open interval of shifts. Keeping the chunks separate also keeps
-- each kernel computation independent of the size of the whole certificate.
private def Verified (p : ℕ → Bool) (l r : ℕ) : Prop :=
  ∀ i, l ≤ i → i < r → p i = true

private def scan (p : ℕ → Bool) (l n : ℕ) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun i acc => acc && p (l+i)) n

private theorem scanOk (p : ℕ → Bool) (l n : ℕ) (ok : scan p l n = true) :
    ∀ i, i < n → p (l+i) = true := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    change (scan p l n && p (l+n)) = true at ok
    rw [Bool.and_eq_true] at ok
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact ih ok.1 i h
    · exact ok.2

private theorem certify (p : ℕ → Bool) (l r : ℕ) (ok : scan p l (r-l) = true) :
    Verified p l r := by
  intro i hi hr
  have h := scanOk p l (r-l) ok (i-l) (by omega)
  rwa [Nat.add_sub_of_le hi] at h

private theorem combine {p : ℕ → Bool} {l m r : ℕ}
    (a : Verified p l m) (b : Verified p m r) : Verified p l r := by
  intro i hi hr
  by_cases h : i < m
  · exact a i hi h
  · exact b i (by omega) hr

private def checkTwist (m a b c d : ℕ) (u : ZMod (m+1)) (i : ℕ) : Bool :=
  let x : ZMod (m+1) := i
  decide (seqAt m a (-(u*x)) = seqAt m a x ∧
    seqAt m c x = seqAt m b (u*x) ∧ seqAt m d (u*x) = seqAt m d x)

private def checkFour (v a b c d h : ℕ) : Bool :=
  decide (distance v a h + distance v b h + distance v c h + distance v d h = 2*v)

private theorem posVal {m : ℕ} (s : ZMod (m+1)) (hs : s ≠ 0) : 1 ≤ s.val := by
  have hn : s.val ≠ 0 := by
    intro e
    apply hs
    calc
      s = (s.val : ZMod (m+1)) := (ZMod.natCast_zmod_val s).symm
      _ = 0 := by rw [e, Nat.cast_zero]
  omega

private theorem blockCertificate (n m a b c d : ℕ) (u : ZMod (m+1))
    (size : 4 * (m+1) = n+1) (hu : u*u = 1)
    (ht : Verified (checkTwist m a b c d u) 0 (m+1))
    (ok : Verified (checkFour (m+1) a b c d) 1 (m+1)) : Good n := by
  have twist (x : ZMod (m+1)) :
      seqAt m a (-(u*x)) = seqAt m a x ∧
      seqAt m c x = seqAt m b (u*x) ∧ seqAt m d (u*x) = seqAt m d x := by
    have h := ht x.val (Nat.zero_le _) (ZMod.val_lt x)
    simpa only [checkTwist, ZMod.natCast_zmod_val, decide_eq_true_eq] using h
  refine fromBlocks (G := ZMod (m+1)) n (by rw [ZMod.card]; exact size)
    (seqAt m a) (seqAt m b) (seqAt m c) (seqAt m d) u
    (seqSign m a) (seqSign m b) (seqSign m c) (seqSign m d)
    hu (fun x => (twist x).1) (fun x => (twist x).2.1) (fun x => (twist x).2.2) ?_
  intro s hs
  have h := ok s.val (posVal s hs) (ZMod.val_lt s)
  simp only [checkFour, decide_eq_true_eq] at h
  rw [corrDistance, corrDistance, corrDistance, corrDistance]
  omega

-- For a single cyclic sequence, the symmetric sum-index matrix already
-- has the requested size. A distance of 162 gives inner product -1.
private def checkSingle (w h : ℕ) := decide (distance 323 w h = 162)

private theorem cyclicCertificate (w : ℕ) (ok : Verified (checkSingle w) 1 323) :
    Good 323 := by
  let a := seqAt 322 w
  let H : Matrix (ZMod (322+1)) (ZMod (322+1)) ℤ := Matrix.of (plus a)
  have hs : H.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp [H, plus, add_comm]
  have pm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j => seqSign 322 w (j+i)
  have bound : ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (1 : ℤ) := by
    intro i j hij
    have h := ok (j-i).val (posVal (m := 322) (j-i) (sub_ne_zero.mpr hij.symm))
      (ZMod.val_lt _)
    simp only [checkSingle, decide_eq_true_eq] at h
    change |dot (plus (seqAt 322 w)) (plus (seqAt 322 w)) i j| ≤ 1
    change distance (322+1) w (j-i).val = 162 at h
    rw [dotPlus, corrDistance, h]
    norm_num
  obtain ⟨K, sk, pk, bk⟩ :=
    restrict_bound (γ := ZMod (322+1)) 323 (by simp [ZMod.card]) 1 H hs pm bound
  refine ⟨K, sk, pk, fun i j hij => (bk i j hij).trans ?_⟩
  rw [ZMod.card]
  norm_num

-- Order 259, with cyclic blocks of length 65 and multiplier 14.
private def twist65 := checkTwist 64
  15876371787255025953 30706633143576792511 10162623481811095457 5643109587938588741 14

private theorem twist65_0 : Verified twist65 0 16 :=
  certify twist65 0 16 (by decide +kernel)

private theorem twist65_16 : Verified twist65 16 32 :=
  certify twist65 16 32 (by decide +kernel)

private theorem twist65_32 : Verified twist65 32 48 :=
  certify twist65 32 48 (by decide +kernel)

private theorem twist65_48 : Verified twist65 48 64 :=
  certify twist65 48 64 (by decide +kernel)

private theorem twist65_64 : Verified twist65 64 65 :=
  certify twist65 64 65 (by decide +kernel)

private theorem twist65Ok : Verified twist65 0 65 :=
  (combine (combine twist65_0 twist65_16)
    (combine twist65_32 (combine twist65_48 twist65_64)))

private def shifts65 := checkFour 65
  15876371787255025953 30706633143576792511 10162623481811095457 5643109587938588741

private theorem shifts65_1 : Verified shifts65 1 5 :=
  certify shifts65 1 5 (by decide +kernel)

private theorem shifts65_5 : Verified shifts65 5 9 :=
  certify shifts65 5 9 (by decide +kernel)

private theorem shifts65_9 : Verified shifts65 9 13 :=
  certify shifts65 9 13 (by decide +kernel)

private theorem shifts65_13 : Verified shifts65 13 17 :=
  certify shifts65 13 17 (by decide +kernel)

private theorem shifts65_17 : Verified shifts65 17 21 :=
  certify shifts65 17 21 (by decide +kernel)

private theorem shifts65_21 : Verified shifts65 21 25 :=
  certify shifts65 21 25 (by decide +kernel)

private theorem shifts65_25 : Verified shifts65 25 29 :=
  certify shifts65 25 29 (by decide +kernel)

private theorem shifts65_29 : Verified shifts65 29 33 :=
  certify shifts65 29 33 (by decide +kernel)

private theorem shifts65_33 : Verified shifts65 33 37 :=
  certify shifts65 33 37 (by decide +kernel)

private theorem shifts65_37 : Verified shifts65 37 41 :=
  certify shifts65 37 41 (by decide +kernel)

private theorem shifts65_41 : Verified shifts65 41 45 :=
  certify shifts65 41 45 (by decide +kernel)

private theorem shifts65_45 : Verified shifts65 45 49 :=
  certify shifts65 45 49 (by decide +kernel)

private theorem shifts65_49 : Verified shifts65 49 53 :=
  certify shifts65 49 53 (by decide +kernel)

private theorem shifts65_53 : Verified shifts65 53 57 :=
  certify shifts65 53 57 (by decide +kernel)

private theorem shifts65_57 : Verified shifts65 57 61 :=
  certify shifts65 57 61 (by decide +kernel)

private theorem shifts65_61 : Verified shifts65 61 65 :=
  certify shifts65 61 65 (by decide +kernel)

private theorem shifts65Ok : Verified shifts65 1 65 :=
  (combine (combine (combine (combine shifts65_1 shifts65_5)
        (combine shifts65_9 shifts65_13))
      (combine (combine shifts65_17 shifts65_21)
        (combine shifts65_25 shifts65_29)))
    (combine (combine (combine shifts65_33 shifts65_37)
        (combine shifts65_41 shifts65_45))
      (combine (combine shifts65_49 shifts65_53)
        (combine shifts65_57 shifts65_61))))

private theorem order259 : Good 259 :=
  blockCertificate 259 64
    15876371787255025953 30706633143576792511 10162623481811095457 5643109587938588741
    14 (by decide) (by decide +kernel) twist65Ok shifts65Ok

-- Order 267, with cyclic blocks of length 67 and multiplier 1.
private def twist67 := checkTwist 66
  119167574220436749030 7285506072300834046 7285506072300834046 126181890005215839879 1

private theorem twist67_0 : Verified twist67 0 16 :=
  certify twist67 0 16 (by decide +kernel)

private theorem twist67_16 : Verified twist67 16 32 :=
  certify twist67 16 32 (by decide +kernel)

private theorem twist67_32 : Verified twist67 32 48 :=
  certify twist67 32 48 (by decide +kernel)

private theorem twist67_48 : Verified twist67 48 64 :=
  certify twist67 48 64 (by decide +kernel)

private theorem twist67_64 : Verified twist67 64 67 :=
  certify twist67 64 67 (by decide +kernel)

private theorem twist67Ok : Verified twist67 0 67 :=
  (combine (combine twist67_0 twist67_16)
    (combine twist67_32 (combine twist67_48 twist67_64)))

private def shifts67 := checkFour 67
  119167574220436749030 7285506072300834046 7285506072300834046 126181890005215839879

private theorem shifts67_1 : Verified shifts67 1 5 :=
  certify shifts67 1 5 (by decide +kernel)

private theorem shifts67_5 : Verified shifts67 5 9 :=
  certify shifts67 5 9 (by decide +kernel)

private theorem shifts67_9 : Verified shifts67 9 13 :=
  certify shifts67 9 13 (by decide +kernel)

private theorem shifts67_13 : Verified shifts67 13 17 :=
  certify shifts67 13 17 (by decide +kernel)

private theorem shifts67_17 : Verified shifts67 17 21 :=
  certify shifts67 17 21 (by decide +kernel)

private theorem shifts67_21 : Verified shifts67 21 25 :=
  certify shifts67 21 25 (by decide +kernel)

private theorem shifts67_25 : Verified shifts67 25 29 :=
  certify shifts67 25 29 (by decide +kernel)

private theorem shifts67_29 : Verified shifts67 29 33 :=
  certify shifts67 29 33 (by decide +kernel)

private theorem shifts67_33 : Verified shifts67 33 37 :=
  certify shifts67 33 37 (by decide +kernel)

private theorem shifts67_37 : Verified shifts67 37 41 :=
  certify shifts67 37 41 (by decide +kernel)

private theorem shifts67_41 : Verified shifts67 41 45 :=
  certify shifts67 41 45 (by decide +kernel)

private theorem shifts67_45 : Verified shifts67 45 49 :=
  certify shifts67 45 49 (by decide +kernel)

private theorem shifts67_49 : Verified shifts67 49 53 :=
  certify shifts67 49 53 (by decide +kernel)

private theorem shifts67_53 : Verified shifts67 53 57 :=
  certify shifts67 53 57 (by decide +kernel)

private theorem shifts67_57 : Verified shifts67 57 61 :=
  certify shifts67 57 61 (by decide +kernel)

private theorem shifts67_61 : Verified shifts67 61 65 :=
  certify shifts67 61 65 (by decide +kernel)

private theorem shifts67_65 : Verified shifts67 65 67 :=
  certify shifts67 65 67 (by decide +kernel)

private theorem shifts67Ok : Verified shifts67 1 67 :=
  (combine (combine (combine (combine shifts67_1 shifts67_5)
        (combine shifts67_9 shifts67_13))
      (combine (combine shifts67_17 shifts67_21)
        (combine shifts67_25 shifts67_29)))
    (combine (combine (combine shifts67_33 shifts67_37)
        (combine shifts67_41 shifts67_45))
      (combine (combine shifts67_49 shifts67_53)
        (combine shifts67_57 (combine shifts67_61 shifts67_65)))))

private theorem order267 : Good 267 :=
  blockCertificate 267 66
    119167574220436749030 7285506072300834046 7285506072300834046 126181890005215839879
    1 (by decide) (by decide +kernel) twist67Ok shifts67Ok

-- Order 291, with cyclic blocks of length 73 and multiplier 1.
private def twist73 := checkTwist 72
  8109903229895066458038 1877281387527104315774 1877281387527104315774 3184604653085780249777 1

private theorem twist73_0 : Verified twist73 0 16 :=
  certify twist73 0 16 (by decide +kernel)

private theorem twist73_16 : Verified twist73 16 32 :=
  certify twist73 16 32 (by decide +kernel)

private theorem twist73_32 : Verified twist73 32 48 :=
  certify twist73 32 48 (by decide +kernel)

private theorem twist73_48 : Verified twist73 48 64 :=
  certify twist73 48 64 (by decide +kernel)

private theorem twist73_64 : Verified twist73 64 73 :=
  certify twist73 64 73 (by decide +kernel)

private theorem twist73Ok : Verified twist73 0 73 :=
  (combine (combine twist73_0 twist73_16)
    (combine twist73_32 (combine twist73_48 twist73_64)))

private def shifts73 := checkFour 73
  8109903229895066458038 1877281387527104315774 1877281387527104315774 3184604653085780249777

private theorem shifts73_1 : Verified shifts73 1 5 :=
  certify shifts73 1 5 (by decide +kernel)

private theorem shifts73_5 : Verified shifts73 5 9 :=
  certify shifts73 5 9 (by decide +kernel)

private theorem shifts73_9 : Verified shifts73 9 13 :=
  certify shifts73 9 13 (by decide +kernel)

private theorem shifts73_13 : Verified shifts73 13 17 :=
  certify shifts73 13 17 (by decide +kernel)

private theorem shifts73_17 : Verified shifts73 17 21 :=
  certify shifts73 17 21 (by decide +kernel)

private theorem shifts73_21 : Verified shifts73 21 25 :=
  certify shifts73 21 25 (by decide +kernel)

private theorem shifts73_25 : Verified shifts73 25 29 :=
  certify shifts73 25 29 (by decide +kernel)

private theorem shifts73_29 : Verified shifts73 29 33 :=
  certify shifts73 29 33 (by decide +kernel)

private theorem shifts73_33 : Verified shifts73 33 37 :=
  certify shifts73 33 37 (by decide +kernel)

private theorem shifts73_37 : Verified shifts73 37 41 :=
  certify shifts73 37 41 (by decide +kernel)

private theorem shifts73_41 : Verified shifts73 41 45 :=
  certify shifts73 41 45 (by decide +kernel)

private theorem shifts73_45 : Verified shifts73 45 49 :=
  certify shifts73 45 49 (by decide +kernel)

private theorem shifts73_49 : Verified shifts73 49 53 :=
  certify shifts73 49 53 (by decide +kernel)

private theorem shifts73_53 : Verified shifts73 53 57 :=
  certify shifts73 53 57 (by decide +kernel)

private theorem shifts73_57 : Verified shifts73 57 61 :=
  certify shifts73 57 61 (by decide +kernel)

private theorem shifts73_61 : Verified shifts73 61 65 :=
  certify shifts73 61 65 (by decide +kernel)

private theorem shifts73_65 : Verified shifts73 65 69 :=
  certify shifts73 65 69 (by decide +kernel)

private theorem shifts73_69 : Verified shifts73 69 73 :=
  certify shifts73 69 73 (by decide +kernel)

private theorem shifts73Ok : Verified shifts73 1 73 :=
  (combine (combine (combine (combine shifts73_1 shifts73_5)
        (combine shifts73_9 shifts73_13))
      (combine (combine shifts73_17 shifts73_21)
        (combine shifts73_25 (combine shifts73_29 shifts73_33))))
    (combine (combine (combine shifts73_37 shifts73_41)
        (combine shifts73_45 shifts73_49))
      (combine (combine shifts73_53 shifts73_57)
        (combine shifts73_61 (combine shifts73_65 shifts73_69)))))

private theorem order291 : Good 291 :=
  blockCertificate 291 72
    8109903229895066458038 1877281387527104315774 1877281387527104315774 3184604653085780249777
    1 (by decide) (by decide +kernel) twist73Ok shifts73Ok

private def shifts323 := checkSingle
  11803601839596234866749642412057956409909297002263802893429964751087107657800090967981473876322788

private theorem shifts323_1 : Verified shifts323 1 5 :=
  certify shifts323 1 5 (by decide +kernel)

private theorem shifts323_5 : Verified shifts323 5 9 :=
  certify shifts323 5 9 (by decide +kernel)

private theorem shifts323_9 : Verified shifts323 9 13 :=
  certify shifts323 9 13 (by decide +kernel)

private theorem shifts323_13 : Verified shifts323 13 17 :=
  certify shifts323 13 17 (by decide +kernel)

private theorem shifts323_17 : Verified shifts323 17 21 :=
  certify shifts323 17 21 (by decide +kernel)

private theorem shifts323_21 : Verified shifts323 21 25 :=
  certify shifts323 21 25 (by decide +kernel)

private theorem shifts323_25 : Verified shifts323 25 29 :=
  certify shifts323 25 29 (by decide +kernel)

private theorem shifts323_29 : Verified shifts323 29 33 :=
  certify shifts323 29 33 (by decide +kernel)

private theorem shifts323_33 : Verified shifts323 33 37 :=
  certify shifts323 33 37 (by decide +kernel)

private theorem shifts323_37 : Verified shifts323 37 41 :=
  certify shifts323 37 41 (by decide +kernel)

private theorem shifts323_41 : Verified shifts323 41 45 :=
  certify shifts323 41 45 (by decide +kernel)

private theorem shifts323_45 : Verified shifts323 45 49 :=
  certify shifts323 45 49 (by decide +kernel)

private theorem shifts323_49 : Verified shifts323 49 53 :=
  certify shifts323 49 53 (by decide +kernel)

private theorem shifts323_53 : Verified shifts323 53 57 :=
  certify shifts323 53 57 (by decide +kernel)

private theorem shifts323_57 : Verified shifts323 57 61 :=
  certify shifts323 57 61 (by decide +kernel)

private theorem shifts323_61 : Verified shifts323 61 65 :=
  certify shifts323 61 65 (by decide +kernel)

private theorem shifts323_65 : Verified shifts323 65 69 :=
  certify shifts323 65 69 (by decide +kernel)

private theorem shifts323_69 : Verified shifts323 69 73 :=
  certify shifts323 69 73 (by decide +kernel)

private theorem shifts323_73 : Verified shifts323 73 77 :=
  certify shifts323 73 77 (by decide +kernel)

private theorem shifts323_77 : Verified shifts323 77 81 :=
  certify shifts323 77 81 (by decide +kernel)

private theorem shifts323_81 : Verified shifts323 81 85 :=
  certify shifts323 81 85 (by decide +kernel)

private theorem shifts323_85 : Verified shifts323 85 89 :=
  certify shifts323 85 89 (by decide +kernel)

private theorem shifts323_89 : Verified shifts323 89 93 :=
  certify shifts323 89 93 (by decide +kernel)

private theorem shifts323_93 : Verified shifts323 93 97 :=
  certify shifts323 93 97 (by decide +kernel)

private theorem shifts323_97 : Verified shifts323 97 101 :=
  certify shifts323 97 101 (by decide +kernel)

private theorem shifts323_101 : Verified shifts323 101 105 :=
  certify shifts323 101 105 (by decide +kernel)

private theorem shifts323_105 : Verified shifts323 105 109 :=
  certify shifts323 105 109 (by decide +kernel)

private theorem shifts323_109 : Verified shifts323 109 113 :=
  certify shifts323 109 113 (by decide +kernel)

private theorem shifts323_113 : Verified shifts323 113 117 :=
  certify shifts323 113 117 (by decide +kernel)

private theorem shifts323_117 : Verified shifts323 117 121 :=
  certify shifts323 117 121 (by decide +kernel)

private theorem shifts323_121 : Verified shifts323 121 125 :=
  certify shifts323 121 125 (by decide +kernel)

private theorem shifts323_125 : Verified shifts323 125 129 :=
  certify shifts323 125 129 (by decide +kernel)

private theorem shifts323_129 : Verified shifts323 129 133 :=
  certify shifts323 129 133 (by decide +kernel)

private theorem shifts323_133 : Verified shifts323 133 137 :=
  certify shifts323 133 137 (by decide +kernel)

private theorem shifts323_137 : Verified shifts323 137 141 :=
  certify shifts323 137 141 (by decide +kernel)

private theorem shifts323_141 : Verified shifts323 141 145 :=
  certify shifts323 141 145 (by decide +kernel)

private theorem shifts323_145 : Verified shifts323 145 149 :=
  certify shifts323 145 149 (by decide +kernel)

private theorem shifts323_149 : Verified shifts323 149 153 :=
  certify shifts323 149 153 (by decide +kernel)

private theorem shifts323_153 : Verified shifts323 153 157 :=
  certify shifts323 153 157 (by decide +kernel)

private theorem shifts323_157 : Verified shifts323 157 161 :=
  certify shifts323 157 161 (by decide +kernel)

private theorem shifts323_161 : Verified shifts323 161 165 :=
  certify shifts323 161 165 (by decide +kernel)

private theorem shifts323_165 : Verified shifts323 165 169 :=
  certify shifts323 165 169 (by decide +kernel)

private theorem shifts323_169 : Verified shifts323 169 173 :=
  certify shifts323 169 173 (by decide +kernel)

private theorem shifts323_173 : Verified shifts323 173 177 :=
  certify shifts323 173 177 (by decide +kernel)

private theorem shifts323_177 : Verified shifts323 177 181 :=
  certify shifts323 177 181 (by decide +kernel)

private theorem shifts323_181 : Verified shifts323 181 185 :=
  certify shifts323 181 185 (by decide +kernel)

private theorem shifts323_185 : Verified shifts323 185 189 :=
  certify shifts323 185 189 (by decide +kernel)

private theorem shifts323_189 : Verified shifts323 189 193 :=
  certify shifts323 189 193 (by decide +kernel)

private theorem shifts323_193 : Verified shifts323 193 197 :=
  certify shifts323 193 197 (by decide +kernel)

private theorem shifts323_197 : Verified shifts323 197 201 :=
  certify shifts323 197 201 (by decide +kernel)

private theorem shifts323_201 : Verified shifts323 201 205 :=
  certify shifts323 201 205 (by decide +kernel)

private theorem shifts323_205 : Verified shifts323 205 209 :=
  certify shifts323 205 209 (by decide +kernel)

private theorem shifts323_209 : Verified shifts323 209 213 :=
  certify shifts323 209 213 (by decide +kernel)

private theorem shifts323_213 : Verified shifts323 213 217 :=
  certify shifts323 213 217 (by decide +kernel)

private theorem shifts323_217 : Verified shifts323 217 221 :=
  certify shifts323 217 221 (by decide +kernel)

private theorem shifts323_221 : Verified shifts323 221 225 :=
  certify shifts323 221 225 (by decide +kernel)

private theorem shifts323_225 : Verified shifts323 225 229 :=
  certify shifts323 225 229 (by decide +kernel)

private theorem shifts323_229 : Verified shifts323 229 233 :=
  certify shifts323 229 233 (by decide +kernel)

private theorem shifts323_233 : Verified shifts323 233 237 :=
  certify shifts323 233 237 (by decide +kernel)

private theorem shifts323_237 : Verified shifts323 237 241 :=
  certify shifts323 237 241 (by decide +kernel)

private theorem shifts323_241 : Verified shifts323 241 245 :=
  certify shifts323 241 245 (by decide +kernel)

private theorem shifts323_245 : Verified shifts323 245 249 :=
  certify shifts323 245 249 (by decide +kernel)

private theorem shifts323_249 : Verified shifts323 249 253 :=
  certify shifts323 249 253 (by decide +kernel)

private theorem shifts323_253 : Verified shifts323 253 257 :=
  certify shifts323 253 257 (by decide +kernel)

private theorem shifts323_257 : Verified shifts323 257 261 :=
  certify shifts323 257 261 (by decide +kernel)

private theorem shifts323_261 : Verified shifts323 261 265 :=
  certify shifts323 261 265 (by decide +kernel)

private theorem shifts323_265 : Verified shifts323 265 269 :=
  certify shifts323 265 269 (by decide +kernel)

private theorem shifts323_269 : Verified shifts323 269 273 :=
  certify shifts323 269 273 (by decide +kernel)

private theorem shifts323_273 : Verified shifts323 273 277 :=
  certify shifts323 273 277 (by decide +kernel)

private theorem shifts323_277 : Verified shifts323 277 281 :=
  certify shifts323 277 281 (by decide +kernel)

private theorem shifts323_281 : Verified shifts323 281 285 :=
  certify shifts323 281 285 (by decide +kernel)

private theorem shifts323_285 : Verified shifts323 285 289 :=
  certify shifts323 285 289 (by decide +kernel)

private theorem shifts323_289 : Verified shifts323 289 293 :=
  certify shifts323 289 293 (by decide +kernel)

private theorem shifts323_293 : Verified shifts323 293 297 :=
  certify shifts323 293 297 (by decide +kernel)

private theorem shifts323_297 : Verified shifts323 297 301 :=
  certify shifts323 297 301 (by decide +kernel)

private theorem shifts323_301 : Verified shifts323 301 305 :=
  certify shifts323 301 305 (by decide +kernel)

private theorem shifts323_305 : Verified shifts323 305 309 :=
  certify shifts323 305 309 (by decide +kernel)

private theorem shifts323_309 : Verified shifts323 309 313 :=
  certify shifts323 309 313 (by decide +kernel)

private theorem shifts323_313 : Verified shifts323 313 317 :=
  certify shifts323 313 317 (by decide +kernel)

private theorem shifts323_317 : Verified shifts323 317 321 :=
  certify shifts323 317 321 (by decide +kernel)

private theorem shifts323_321 : Verified shifts323 321 323 :=
  certify shifts323 321 323 (by decide +kernel)

private theorem shifts323Ok : Verified shifts323 1 323 :=
  (combine (combine (combine (combine (combine (combine shifts323_1 shifts323_5)
            (combine shifts323_9 (combine shifts323_13 shifts323_17)))
          (combine (combine shifts323_21 shifts323_25)
            (combine shifts323_29 (combine shifts323_33 shifts323_37))))
        (combine (combine (combine shifts323_41 shifts323_45)
            (combine shifts323_49 (combine shifts323_53 shifts323_57)))
          (combine (combine shifts323_61 shifts323_65)
            (combine shifts323_69 (combine shifts323_73 shifts323_77)))))
      (combine (combine (combine (combine shifts323_81 shifts323_85)
            (combine shifts323_89 (combine shifts323_93 shifts323_97)))
          (combine (combine shifts323_101 shifts323_105)
            (combine shifts323_109 (combine shifts323_113 shifts323_117))))
        (combine (combine (combine shifts323_121 shifts323_125)
            (combine shifts323_129 (combine shifts323_133 shifts323_137)))
          (combine (combine shifts323_141 shifts323_145)
            (combine shifts323_149 (combine shifts323_153 shifts323_157))))))
    (combine (combine (combine (combine (combine shifts323_161 shifts323_165)
            (combine shifts323_169 (combine shifts323_173 shifts323_177)))
          (combine (combine shifts323_181 shifts323_185)
            (combine shifts323_189 (combine shifts323_193 shifts323_197))))
        (combine (combine (combine shifts323_201 shifts323_205)
            (combine shifts323_209 (combine shifts323_213 shifts323_217)))
          (combine (combine shifts323_221 shifts323_225)
            (combine shifts323_229 (combine shifts323_233 shifts323_237)))))
      (combine (combine (combine (combine shifts323_241 shifts323_245)
            (combine shifts323_249 (combine shifts323_253 shifts323_257)))
          (combine (combine shifts323_261 shifts323_265)
            (combine shifts323_269 (combine shifts323_273 shifts323_277))))
        (combine (combine (combine shifts323_281 shifts323_285)
            (combine shifts323_289 (combine shifts323_293 shifts323_297)))
          (combine (combine shifts323_301 (combine shifts323_305 shifts323_309))
            (combine shifts323_313 (combine shifts323_317 shifts323_321)))))))

private theorem order323 : Good 323 :=
  cyclicCertificate
    11803601839596234866749642412057956409909297002263802893429964751087107657800090967981473876322788
    shifts323Ok

private theorem band : OMA.R_arxiv_2307_09736_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro n lo hi rem4 _ hS
  obtain ⟨S, two, paley, _, _, _, _, _, _, avoid⟩ := hS
  have mem3 (q : ℕ) (hp : q.Prime) (hr : q % 4 = 3) : q+1 ∈ S := by
    have h := (paley q 1 hp (by omega) (by decide)).1
    rw [pow_one] at h
    exact h hr
  have mem1 (q : ℕ) (hp : q.Prime) (hne : q ≠ 2) (hr : q % 4 = 1) :
      2 * (q+1) ∈ S := by
    have h := (paley q 1 hp hne (by decide)).2
    rw [pow_one] at h
    exact h hr
  have twice {k : ℕ} (hk : k ∈ S) : 2*k ∈ S := S.mul_mem two hk
  have exclude : n+1 ∈ S → Good n :=
    fun h => (avoid (n+1) (by omega) (by omega) h).elim
  change Good n
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℕ, j ≤ 18 ∧ n = 259 + 4*j :=
    ⟨(n-259)/4, by omega, by omega⟩
  interval_cases j
  · exact order259
  · exact exclude (mem3 263 (by norm_num) (by decide))
  · exact order267
  · exact exclude (mem3 271 (by norm_num) (by decide))
  · exact exclude (mem1 137 (by norm_num) (by decide) (by decide))
  · exact exclude (twice (mem3 139 (by norm_num) (by decide)))
  · exact exclude (mem3 283 (by norm_num) (by decide))
  · exact exclude (twice (twice (mem3 71 (by norm_num) (by decide))))
  · exact order291
  · exact exclude (twice (mem1 73 (by norm_num) (by decide) (by decide)))
  · exact exclude (mem1 149 (by norm_num) (by decide) (by decide))
  · exact exclude (twice (mem3 151 (by norm_num) (by decide)))
  · exact exclude (mem3 307 (by norm_num) (by decide))
  · exact exclude (mem3 311 (by norm_num) (by decide))
  · exact exclude (mem1 157 (by norm_num) (by decide) (by decide))
  · exact exclude (twice (twice (mem3 79 (by norm_num) (by decide))))
  · exact order323
  · exact exclude (twice (mem3 163 (by norm_num) (by decide)))
  · exact exclude (mem3 331 (by norm_num) (by decide))

end

end CyclicOrders259

theorem OMA.solution : OMA.R_arxiv_2307_09736_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  CyclicOrders259.band
