import OMAStatements.S_oeis_a270921

-- Reduction oeis-a270921.R2 of A270921: Number of ordered ways to write n as x*(3x+2) + y*(5y+1)/2 - z^4, where x and y are integers, and z is a nonnegative integer with
-- Credit: @MonMothma1ABY
-- Square completion, residues and coordinate bounds adapted from
-- @perturbedmuffin, reductions/oeis-a270921.R1.lean.

namespace OMA.R_oeis_a270921_R2

open Finset
open OMA.S_oeis_a270921

/- Count distinct large prime divisors across the surviving shifts with
   multiplicity across shifts only. Subtracting the signed sum from the
   positive weighted sum counts each inert incidence three times. Each
   failed shift needs at least two such incidences. This avoids estimating
   the number of representations in individual nonempty fibers. -/

-- S only tests local conditions at primes on the eighth-root scale.
def H1 : Prop :=
  ∀ n : ℕ, 390624 < n →
    let k := n.sqrt.sqrt
    let Y := (12*k).sqrt
    let F := fun z : ℕ => 120*(n+z^4)+43
    let S := (range (k+1)).filter fun z =>
      ∀ p ∈ (F z).primeFactors, p ≤ Y → jacobiSym (-30) p = -1 →
        (F z).factorization p % 2 ≠ 1
    18 ≤ S.card

-- Positive first moment. Count each large prime divisor once, with weight two
-- in the inert residue classes and weight one in the other classes.
def H2 : Prop :=
  ∀ n : ℕ, 390624 < n →
    let k := n.sqrt.sqrt
    let Y := (12*k).sqrt
    let F := fun z : ℕ => 120*(n+z^4)+43
    let S := (range (k+1)).filter fun z =>
      ∀ p ∈ (F z).primeFactors, p ≤ Y → jacobiSym (-30) p = -1 →
        (F z).factorization p % 2 ≠ 1
    let L := fun z => (F z).primeFactors.filter (fun p => Y < p)
    3 * (∑ z ∈ S, ∑ p ∈ L z, if jacobiSym (-30) p = -1 then (2:ℤ) else 1)
      ≤ 13 * (S.card:ℤ)

-- Signed first moment over the same large prime divisors.
def H3 : Prop :=
  ∀ n : ℕ, 390624 < n →
    let k := n.sqrt.sqrt
    let Y := (12*k).sqrt
    let F := fun z : ℕ => 120*(n+z^4)+43
    let S := (range (k+1)).filter fun z =>
      ∀ p ∈ (F z).primeFactors, p ≤ Y → jacobiSym (-30) p = -1 →
        (F z).factorization p % 2 ≠ 1
    let L := fun z => (F z).primeFactors.filter (fun p => Y < p)
    3 * (∑ z ∈ S, ∑ p ∈ L z, jacobiSym (-30) p) > -(4*(S.card:ℤ))

lemma x_abs_le (x : ℤ) : |x| ≤ x * (3 * x + 2) := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
    nlinarith [sq_nonneg x]
  · have hx' : x + 1 ≤ 0 := by omega
    rw [abs_of_nonpos (by omega)]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show x ≤ 0 by omega) hx']

lemma y_abs_le (y : ℤ) : |y| ≤ y * (5 * y + 1) / 2 := by
  rw [Int.le_ediv_iff_mul_le (by norm_num : (0 : ℤ) < 2)]
  by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hy]
    by_cases hy0 : y = 0
    · simp [hy0]
    · have hy' : 0 ≤ y - 1 := by omega
      nlinarith [mul_nonneg hy hy']
  · have hy' : y + 1 ≤ 0 := by omega
    rw [abs_of_nonpos (by omega)]
    nlinarith [mul_nonneg_of_nonpos_of_nonpos (show y ≤ 0 by omega) hy']

lemma polygonal_square_pair (n z : ℕ) (x y : ℤ) (hz : z^4 ≤ n) :
    P n x y z ↔ 3 * |10*y+1|^2 + 10 * |6*x+2|^2 = (120 * (n+z^4) + 43 : ℕ) := by
  have hy : (y * (5*y+1)) % 2 = 0 := by
    have hs := (Int.mod_modEq y 2).mul (((Int.mod_modEq y 2).mul_left 5).add_right 1)
    have hh := hs.eq
    have hyl := Int.emod_nonneg y (by decide : (2 : ℤ) ≠ 0)
    have hyu := Int.emod_lt_of_pos y (by decide : (0 : ℤ) < 2)
    interval_cases hr : y % 2 <;> norm_num [hr] at hh <;> omega
  have hdiv : 2 * (y * (5*y+1) / 2) = y * (5*y+1) := by omega
  rw [P, and_iff_right hz, sq_abs, sq_abs]
  push_cast
  constructor <;> intro h <;> nlinarith only [hdiv, h]

lemma square_pair_residues {v w m : ℤ} (h : 3*v^2+10*w^2 = 120*m+43) :
    (v % 10 = 1 ∨ v % 10 = 9) ∧ (w % 6 = 2 ∨ w % 6 = 4) := by
  have residues (d : ℤ) : (3*(v%d)^2+10*(w%d)^2)%d = (120*m+43)%d := by
    rw [← h]
    exact (((Int.mod_modEq v d).pow 2).mul_left 3 |>.add
      (((Int.mod_modEq w d).pow 2).mul_left 10)).eq
  have hpar : v % 2 = 1 ∧ w % 2 = 0 := by
    have h4 := residues 4
    have h4' : (3*(v%4)^2+10*(w%4)^2)%4 = 3 := by omega
    have hv0 := Int.emod_nonneg v (by decide : (4 : ℤ) ≠ 0)
    have hw0 := Int.emod_nonneg w (by decide : (4 : ℤ) ≠ 0)
    have hv4 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 4)
    have hw4 := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 4)
    interval_cases hv : v % 4 <;> interval_cases hw : w % 4 <;>
      norm_num [hv, hw] at h4' <;> omega
  have hv5 : v % 5 = 1 ∨ v % 5 = 4 := by
    have h5 := residues 5
    have h5' : (3*(v%5)^2)%5 = 3 := by omega
    have hv0 := Int.emod_nonneg v (by decide : (5 : ℤ) ≠ 0)
    have hv5 := Int.emod_lt_of_pos v (by decide : (0 : ℤ) < 5)
    interval_cases hv : v % 5 <;> norm_num [hv] at h5' <;> omega
  have hw3 : w % 3 = 1 ∨ w % 3 = 2 := by
    have h3 := residues 3
    have h3' : (10*(w%3)^2)%3 = 1 := by omega
    have hw0 := Int.emod_nonneg w (by decide : (3 : ℤ) ≠ 0)
    have hw3 := Int.emod_lt_of_pos w (by decide : (0 : ℤ) < 3)
    interval_cases hw : w % 3 <;> norm_num [hw] at h3' <;> omega
  omega

lemma from_form (n z : ℕ) (hz : z^4 ≤ n)
    (h : ∃ v w : ℤ, 3*v^2+10*w^2=(120*(n+z^4)+43 : ℕ)) :
    ∃ x y : ℤ, P n x y z := by
  obtain ⟨v,w,e⟩ := h
  have e' := e
  push_cast at e'
  obtain ⟨hy,hx⟩ := square_pair_residues e'
  obtain ⟨x,ex⟩ : ∃ x : ℤ, (6*x+2)^2 = w^2 := by
    rcases hx with h|h
    · exact ⟨w/6,by rw [show 6*(w/6)+2=w by omega]⟩
    · exact ⟨(-w)/6,by rw [show 6*((-w)/6)+2 = -w by omega,neg_sq]⟩
  obtain ⟨y,ey⟩ : ∃ y : ℤ, (10*y+1)^2 = v^2 := by
    rcases hy with h|h
    · exact ⟨v/10,by rw [show 10*(v/10)+1=v by omega]⟩
    · exact ⟨(-v)/10,by rw [show 10*((-v)/10)+1 = -v by omega,neg_sq]⟩
  exact ⟨x,y,(polygonal_square_pair n z x y hz).mpr (by rwa [sq_abs,sq_abs,ex,ey])⟩

lemma triples_finite (n : ℕ) :
    Set.Finite {t : ℤ × ℤ × ℕ | P n t.1 t.2.1 t.2.2} := by
  let b : ℤ := 2*(n:ℤ)
  refine (Set.finite_Icc (-b,-b,0) (b,b,n)).subset ?_
  rintro ⟨x,y,z⟩ ⟨hz,e⟩
  change z^4 ≤ n at hz
  change x*(3*x+2) + y*(5*y+1)/2 - (z:ℤ)^4 = n at e
  have hz' : (z:ℤ)^4 ≤ n := by exact_mod_cast hz
  have hz1 : z ≤ z^4 := Nat.le_self_pow (by decide : 4 ≠ 0) z
  have hx := x_abs_le x
  have hy := y_abs_le y
  have hn := abs_nonneg x
  have hn' := abs_nonneg y
  change (-b,-b,0) ≤ (x,y,z) ∧ (x,y,z) ≤ (b,b,n)
  have ax : |x| ≤ b := by dsimp [b]; omega
  have ay : |y| ≤ b := by dsimp [b]; omega
  exact ⟨⟨(abs_le.mp ax).1,(abs_le.mp ay).1,Nat.zero_le _⟩,
    ⟨(abs_le.mp ax).2,(abs_le.mp ay).2,hz1.trans hz⟩⟩

-- Bit n of the first mask certifies a witness at n. The second certifies
-- two. Combining distinct labels preserves the distinction of witnesses.

lemma found_bit (f : ℕ → ℕ) (l : List ℕ) (n : ℕ)
    (h : (l.foldr (fun i u => (2 : ℕ)^(f i) ||| u) 0).testBit n = true) :
    ∃ i ∈ l, f i = n := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.foldr_cons,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq] at h
    rcases h with h|h
    · exact ⟨a,List.mem_cons_self,h⟩
    · obtain ⟨b,hb,e⟩ := ih h
      exact ⟨b,List.mem_cons_of_mem _ hb,e⟩

lemma merge_bits {α : Type} (f : ℕ → ℕ × ℕ) (l : List ℕ) (hl : l.Nodup)
    (n : ℕ) (Q : α → Prop) (idx : α → ℤ) (g : ℕ → ℤ) (hg : Function.Injective g)
    (ha : ∀ i, (f i).1.testBit n = true → ∃ x, Q x ∧ idx x = g i)
    (hb : ∀ i, (f i).2.testBit n = true → ∃ x y, Q x ∧ Q y ∧ x ≠ y) :
    let u := l.foldr (fun i (v : ℕ × ℕ) => ((f i).1 ||| v.1,
      (f i).2 ||| ((f i).1 &&& v.1) ||| v.2)) (0,0)
    (u.1.testBit n = true → ∃ i ∈ l, ∃ x, Q x ∧ idx x = g i) ∧
    (u.2.testBit n = true → ∃ x y, Q x ∧ Q y ∧ x ≠ y) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨hnot,hl'⟩ := List.nodup_cons.mp hl
    obtain ⟨s,t⟩ := ih hl'
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true]
    constructor
    · rintro (h|h)
      · exact ⟨a,List.mem_cons_self,ha a h⟩
      · obtain ⟨i,hi,hx⟩ := s h
        exact ⟨i,List.mem_cons_of_mem _ hi,hx⟩
    · rintro ((h|⟨h1,h2⟩)|h)
      · exact hb a h
      · obtain ⟨x,hx,ex⟩ := ha a h1
        obtain ⟨i,hi,y,hy,ey⟩ := s h2
        refine ⟨x,y,hx,hy,?_⟩
        intro he
        have hai := hg (ex.symm.trans ((congrArg idx he).trans ey))
        exact hnot (hai.symm ▸ hi)
      · exact t h

lemma read_mask {u v e n k : ℕ} (hn : n < k)
    (h : (u &&& (v ||| e)) % 2^k = 2^k-1) :
    u.testBit n = true ∧ (v.testBit n = true ∨ e.testBit n = true) := by
  have hc := congrArg (fun r : ℕ => r.testBit n) h
  change ((u &&& (v ||| e)) % 2^k).testBit n = (2^k-1).testBit n at hc
  rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_and,Nat.testBit_or] at hc
  simpa only [decide_eq_true hn,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true] using hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in

lemma finite_range (n : ℕ) (hn : n ≤ 390624) :
    (∃ x y : ℤ, ∃ z : ℕ, P n x y z) ∧
    (n ∉ ({0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528, 550, 551,
      613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132, 12434, 20087} : Finset
      ℕ) →
      ∃ x y : ℤ × ℤ × ℕ, P n x.1 x.2.1 x.2.2 ∧ P n y.1 y.2.1 y.2.2 ∧ x ≠ y) := by
  let X (i : ℕ) := (i:ℤ)-562
  let Y (i : ℕ) := (i:ℤ)-562
  let A (i : ℕ) := (X i * (3*X i+2)).toNat
  let B (i : ℕ) := (Y i * (5*Y i+1)/2).toNat
  let E := ([0, 5, 6, 12, 13, 14, 112, 193, 194, 200, 242, 333, 345, 376, 492, 528, 550, 551,
      613, 797, 1178, 1195, 1222, 1663, 3380, 3635, 6508, 8755, 9132, 12434, 20087] : List ℕ)
  let bits (f : ℕ → ℕ) (l : List ℕ) :=
    l.foldr (fun i u => (2 : ℕ)^(f i) ||| u) 0
  let merge (f : ℕ → ℕ × ℕ) (l : List ℕ) :=
    l.foldr (fun i (u : ℕ × ℕ) => ((f i).1 ||| u.1,
      (f i).2 ||| ((f i).1 &&& u.1) ||| u.2)) (0,0)
  let v := bits B (List.range 1125)
  let xy (i : ℕ) := (v <<< A i, (0 : ℕ))
  let u := merge xy (List.range 1125)
  -- At bit n, these two shifts require n ≥ z^4 and read bit n+z^4.
  let move (z t : ℕ) := (t >>> (2*z^4)) <<< z^4
  let zz (z : ℕ) := (move z u.1, move z u.2)
  let allZ := merge zz (List.range 25)
  let R (m : ℕ) (t : ℤ × ℤ) :=
    t.1 * (3*t.1+2) + t.2 * (5*t.2+1) / 2 = (m:ℤ)
  have ha (m : ℕ) (i : ℕ) (h : (xy i).1.testBit m = true) :
      ∃ t, R m t ∧ t.1 = X i := by
    change (v <<< A i).testBit m = true at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨j,_,hj⟩ := found_bit B (List.range 1125) _ h.2
    have ax := x_abs_le (X i)
    have by' := y_abs_le (Y j)
    have ax' := abs_nonneg (X i)
    have by'' := abs_nonneg (Y j)
    have he : A i + B j = m := by omega
    have et := congrArg (fun r : ℕ => (r:ℤ)) he
    dsimp [A,B] at et
    rw [Int.toNat_of_nonneg (ax'.trans ax),Int.toNat_of_nonneg (by''.trans by')] at et
    exact ⟨(X i,Y j),et,rfl⟩
  have hb (m : ℕ) (i : ℕ) (h : (xy i).2.testBit m = true) :
      ∃ x y, R m x ∧ R m y ∧ x ≠ y := by simp [xy] at h
  have hxy (m : ℕ) := merge_bits xy (List.range 1125) List.nodup_range m (R m)
    Prod.fst X (by intro i j h; dsimp [X] at h; omega) (ha m) (hb m)
  have moved (z t : ℕ) (h : (move z t).testBit n = true) :
      z^4 ≤ n ∧ t.testBit (n+z^4) = true := by
    unfold move at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight] at h
    rwa [show 2*z^4+(n-z^4) = n+z^4 by omega] at h
  have hp (z : ℕ) (hz : z^4 ≤ n) (t : ℤ × ℤ) (ht : R (n+z^4) t) :
      P n t.1 t.2 z := by
    unfold R at ht
    push_cast at ht
    exact ⟨hz,by linarith only [ht]⟩
  let Q (t : ℤ × ℤ × ℕ) := P n t.1 t.2.1 t.2.2
  have h1 (z : ℕ) (h : (zz z).1.testBit n = true) :
      ∃ t, Q t ∧ (t.2.2:ℤ) = z := by
    obtain ⟨hz,hm⟩ := moved z u.1 h
    obtain ⟨_,_,t,ht,_⟩ := (hxy _).1 hm
    exact ⟨(t.1,t.2,z),hp z hz t ht,rfl⟩
  have h2 (z : ℕ) (h : (zz z).2.testBit n = true) :
      ∃ x y, Q x ∧ Q y ∧ x ≠ y := by
    obtain ⟨hz,hm⟩ := moved z u.2 h
    obtain ⟨t,s,ht,hs,hne⟩ := (hxy _).2 hm
    refine ⟨(t.1,t.2,z),(s.1,s.2,z),hp z hz t ht,hp z hz s hs,?_⟩
    exact fun he => hne (congrArg (fun r : ℤ × ℤ × ℕ => (r.1,r.2.1)) he)
  have hz := merge_bits zz (List.range 25) List.nodup_range n Q
    (fun t => (t.2.2:ℤ)) (fun z => (z:ℤ)) (by intro i j h; exact Int.ofNat_inj.mp h) h1 h2
  have hcheck :
      (allZ.1 &&& (allZ.2 ||| bits id E)) % 2^390625 = 2^390625 - 1 := by
    decide +kernel
  have hc := read_mask (n:=n) (k:=390625) (Nat.lt_succ_of_le hn) hcheck
  constructor
  · obtain ⟨_,_,t,ht,_⟩ := hz.1 hc.1
    exact ⟨t.1,t.2.1,t.2.2,ht⟩
  · intro hne
    rcases hc.2 with h|h
    · exact hz.2 h
    · obtain ⟨i,hi,e⟩ := found_bit id E n h
      change i = n at e
      subst i
      exact (hne (by simpa [E] using hi)).elim

-- A root modulo m gives a rectangle with more than m lattice points.
-- A collision yields 0 < a^2 + 30 b^2 ≤ 11m divisible by m.

lemma rect_bound (m : ℕ) :
    m < (Nat.sqrt (6*m) + 1) * (Nat.sqrt (m/6) + 1) := by
  let A := Nat.sqrt (6*m) + 1
  let B := Nat.sqrt (m/6) + 1
  have hA : 6*m < A*A := Nat.lt_succ_sqrt _
  have hB : m/6 < B*B := Nat.lt_succ_sqrt _
  have h : m < 6*(B*B) := by omega
  have hh : (6*m)*m < (A*A)*(6*(B*B)) :=
    Nat.mul_lt_mul_of_lt_of_lt hA h
  change m < A*B
  by_contra! he
  nlinarith only [Nat.mul_le_mul he he,hh]

lemma small_multiple (m : ℕ) (hm : 0 < m) (r : ZMod m) (hr : r^2 = -30) :
    ∃ a b k : ℤ, 0 < k ∧ k ≤ 11 ∧ a^2 + 30*b^2 = k*m := by
  have : NeZero m := ⟨by omega⟩
  let A := Nat.sqrt (6*m)
  let B := Nat.sqrt (m/6)
  let f : Fin (A+1) × Fin (B+1) → ZMod m := fun t => t.1.val - r * t.2.val
  have hc : Fintype.card (ZMod m) < Fintype.card (Fin (A+1) × Fin (B+1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact rect_bound m
  obtain ⟨⟨i,j⟩,⟨i',j'⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f hc
  let a : ℤ := (i.val:ℤ)-i'.val
  let b : ℤ := (j.val:ℤ)-j'.val
  have ha : (a:ZMod m) = r*(b:ZMod m) := by
    dsimp [f] at he
    dsimp [a,b]
    push_cast
    linear_combination he
  have hd : (m:ℤ) ∣ a^2+30*b^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp
    push_cast
    rw [ha, mul_pow, hr]
    ring
  obtain ⟨k,hk⟩ := hd
  have pos : 0 < a^2+30*b^2 := by
    have : a ≠ 0 ∨ b ≠ 0 := by
      by_contra! h
      apply hne
      dsimp [a,b] at h
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    rcases this with h|h
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg b]
    · nlinarith [sq_pos_of_ne_zero h,sq_nonneg a]
  have bound (d : ℕ) (u v : Fin (d.sqrt+1)) :
      ((u.val:ℤ)-v.val)^2 ≤ (d:ℤ) := by
    have ht : |(u.val:ℤ)-v.val| ≤ (d.sqrt:ℤ) := abs_le.mpr (by omega)
    have ht' := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at ht'
    apply ht'.trans
    rw [sq]
    exact_mod_cast Nat.sqrt_le d
  have ha2 : a^2 ≤ (↑(6*m):ℤ) := bound (6*m) i i'
  have hb2 : b^2 ≤ (↑(m/6):ℤ) := bound (m/6) j j'
  have hbd : a^2+30*b^2 ≤ (m:ℤ)*11 := by omega
  refine ⟨a,b,k, ?_, ?_, by linarith⟩
  · rw [hk] at pos; exact pos_of_mul_pos_right pos (by positivity)
  · rw [hk] at hbd; exact (mul_le_mul_iff_right₀ (by positivity : (0:ℤ) < m)).mp hbd

lemma scaled (N : ℤ) (a b k : ℤ) (e : a^2 + 30*b^2 = k*N) (h : k=3 ∨ k=10) :
    ∃ v w : ℤ, 3*v^2+10*w^2=N := by
  rcases h with rfl|rfl
  · have h3 : (3 : ℤ) ∣ a^2 := by exact ⟨N-10*b^2,by linarith⟩
    obtain ⟨v,hv⟩ := (show Prime (3:ℤ) by norm_num).dvd_of_dvd_pow h3
    exact ⟨v,b,by rw [hv] at e; linarith⟩
  · have h10 : (10 : ℤ) ∣ a^2 := by exact ⟨N-3*b^2,by linarith⟩
    have h2 := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow (dvd_trans (by decide : (2:ℤ) ∣ 10) h10)
    have h5 := (show Prime (5:ℤ) by norm_num).dvd_of_dvd_pow (dvd_trans (by decide : (5:ℤ) ∣ 10) h10)
    obtain ⟨w,hw⟩ := (show (10:ℤ) ∣ a by omega)
    exact ⟨b,w,by rw [hw] at e; linarith⟩
-- After restoring the square factor, the multiplier is unchanged.
-- Congruences modulo 3, 5 and 8 leave just the two cases handled above.

lemma mul_class {N a b k : ℤ} (hN : N % 120 = 43)
    (hk : 0 < k) (hK : k ≤ 11) (e : a^2 + 30*b^2 = k*N) : k=3 ∨ k=10 := by
  have red (d : ℤ) (hd : d ∣ 120) : ((a%d)^2+30*(b%d)^2)%d=(k*43)%d := by
    have h : N ≡ 43 [ZMOD d] := (show N ≡ 43 [ZMOD 120] from hN).of_dvd hd
    exact ((((Int.mod_modEq a d).pow 2).add (((Int.mod_modEq b d).pow 2).mul_left 30)).trans
      (by rw [e]; exact h.mul_left k)).eq
  have sq3 : (a%3)^2%3=0 ∨ (a%3)^2%3=1 := by
    have := Int.emod_nonneg a (by decide : (3:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 3)
    interval_cases h : a%3 <;> decide
  have sq5 : (a%5)^2%5=0 ∨ (a%5)^2%5=1 ∨ (a%5)^2%5=4 := by
    have := Int.emod_nonneg a (by decide : (5:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos a (by decide : (0:ℤ) < 5)
    interval_cases h : a%5 <;> decide
  have sq8 (x : ℤ) : (x%8)^2%8=0 ∨ (x%8)^2%8=1 ∨ (x%8)^2%8=4 := by
    have := Int.emod_nonneg x (by decide : (8:ℤ) ≠ 0)
    have := Int.emod_lt_of_pos x (by decide : (0:ℤ) < 8)
    interval_cases h : x%8 <;> decide
  have h3 := red 3 (by decide)
  have h5 := red 5 (by decide)
  have h8 := red 8 (by decide)
  have h7 : k ≠ 7 := by
    have := sq8 a
    have hb := sq8 b
    omega
  omega

lemma form_of_root {N d m : ℕ} (hN : N % 120 = 43) (he : N = m*d^2)
    (hs : IsSquare (-30 : ZMod m)) : ∃ v w : ℤ, 3*v^2+10*w^2=N := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro hm; rw [hm, zero_mul] at he; omega)
  obtain ⟨r,hr⟩ := hs
  obtain ⟨a,b,k,hk,hK,e⟩ := small_multiple m hm r (by rw [sq]; exact hr.symm)
  have e' : (a*(d:ℤ))^2 + 30*(b*(d:ℤ))^2 = k*N := by
    rw [he]; push_cast; linear_combination (d:ℤ)^2*e
  exact scaled _ _ _ _ e' (mul_class (by omega) hk hK e')

lemma split_sq (N : ℕ) (h : N ≠ 0) : ∃ m d : ℕ, N=m*d^2 ∧ Squarefree m := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases s : Squarefree N
    · exact ⟨N,1,by simp,s⟩
    unfold Squarefree at s
    push Not at s
    obtain ⟨d,⟨b,hb⟩,hd⟩ := s
    have hb0 : b ≠ 0 := fun hc => h (by rw [hb,hc,mul_zero])
    have hd0 : d ≠ 0 := fun hc => h (by rw [hb,hc,zero_mul,zero_mul])
    have hd1 : 1 < d := by rw [Nat.isUnit_iff] at hd; omega
    have lt : b < N := by
      rw [hb]
      exact lt_mul_of_one_lt_left (by omega) (by nlinarith)
    obtain ⟨m,e,hm,hs⟩ := ih b lt hb0
    exact ⟨m,d*e,by rw [hb,hm];ring,hs⟩

lemma symbol_sign {m : ℕ} [NeZero m] (h : jacobiSym (-30) m ≠ 0) :
    jacobiSym (-30) m = 1 ∨ jacobiSym (-30) m = -1 := by
  apply jacobiSym.eq_one_or_neg_one
  by_contra hne
  exact h (jacobiSym.eq_zero_iff_not_coprime.mpr hne)

lemma crt_root (m : ℕ) (hs : Squarefree m) (hj : jacobiSym (-30) m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → jacobiSym (-30) p ≠ -1) :
    jacobiSym (-30) m = 1 ∧ IsSquare (-30 : ZMod m) := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => exact (hs.ne_zero rfl).elim
  | one => exact ⟨jacobiSym.one_right _,⟨0,Subsingleton.elim ..⟩⟩
  | prime_pow p t hp ht =>
    have ht1 : t = 1 := by
      by_contra hne
      have hd : p*p ∣ p^t := by rw [← sq]; exact pow_dvd_pow p (by omega)
      exact hp.ne_one (Nat.isUnit_iff.mp (hs p hd))
    subst t
    rw [pow_one] at hj h ⊢
    have : Fact p.Prime := ⟨hp⟩
    have hn := h p hp dvd_rfl
    refine ⟨(symbol_sign hj).resolve_right hn, ?_⟩
    by_contra hx
    apply hn
    rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff]
    simpa using hx
  | coprime a b ha hb hc ia ib =>
    have : NeZero a := ⟨by omega⟩
    have : NeZero b := ⟨by omega⟩
    rw [jacobiSym.mul_right] at hj ⊢
    obtain ⟨ua,x,hx⟩ := ia (hs.squarefree_of_dvd (dvd_mul_right _ _))
      (left_ne_zero_of_mul hj) (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))
    obtain ⟨ub,y,hy⟩ := ib (hs.squarefree_of_dvd (dvd_mul_left _ _))
      (right_ne_zero_of_mul hj) (fun p hp hd => h p hp (dvd_mul_of_dvd_right hd _))
    let e := ZMod.chineseRemainder hc
    refine ⟨by rw [ua,ub,one_mul],e.symm (x,y),?_⟩
    apply e.injective
    rw [map_mul,e.apply_symm_apply,map_neg,map_ofNat]
    exact Prod.ext hx hy

-- The squarefree part has character +1. If a root is missing, removing
-- one inert prime leaves character -1 and forces a second distinct one.

lemma two_inert {N : ℕ} (hN : N % 120 = 43)
    (h : ¬ ∃ v w : ℤ, 3*v^2+10*w^2=N) :
    ∃ p q : ℕ, p ≠ q ∧ (p ∈ N.primeFactors ∧ jacobiSym (-30) p = -1 ∧
      N.factorization p % 2 = 1) ∧ (q ∈ N.primeFactors ∧ jacobiSym (-30) q = -1 ∧
      N.factorization q % 2 = 1) := by
  have h0 : N ≠ 0 := by omega
  have hJ : jacobiSym (-30) N = 1 := by
    rw [jacobiSym.mod_right (-30) (show Odd N from Nat.odd_iff.mpr (by omega))]
    change jacobiSym (-30) (N%120) = 1
    rw [hN]; norm_num
  obtain ⟨m,d,he,hs⟩ := split_sq N h0
  have hm : m ≠ 0 := hs.ne_zero
  have hd : d ≠ 0 := by intro hd; simp [hd] at he; omega
  have : NeZero m := ⟨hm⟩
  have : NeZero d := ⟨hd⟩
  rw [he,sq,jacobiSym.mul_right,jacobiSym.mul_right] at hJ
  have hjd : jacobiSym (-30) d ≠ 0 := by intro hz; rw [hz] at hJ; norm_num at hJ
  have hj : jacobiSym (-30) m = 1 := by
    rcases symbol_sign hjd with hd'|hd' <;> simpa [hd'] using hJ
  obtain ⟨p,hp,hpm,hpi⟩ : ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ jacobiSym (-30) p = -1 := by
    by_contra! hn
    exact h (form_of_root hN he (crt_root m hs (by omega) hn).2)
  obtain ⟨c,hc⟩ := hpm
  have hcm : c ∣ m := ⟨p,by rw [hc,mul_comm]⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero c := ⟨by intro he'; rw [hc,he',mul_zero] at hm; contradiction⟩
  rw [hc,jacobiSym.mul_right,hpi] at hj
  obtain ⟨q,hq,hqc,hqi⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ c ∧ jacobiSym (-30) q = -1 := by
    by_contra! hn
    have := (crt_root c (hs.squarefree_of_dvd hcm) (by omega) hn).1
    omega
  have different : p ≠ q := by
    intro he'
    subst q
    have hpp : p*p ∣ m := by rw [hc]; exact mul_dvd_mul_left p hqc
    exact hp.ne_one (Nat.isUnit_iff.mp (hs p hpp))
  have lift (r : ℕ) (hr : r.Prime) (hrm : r ∣ m) (hri : jacobiSym (-30) r = -1) :
      r ∈ N.primeFactors ∧ jacobiSym (-30) r = -1 ∧ N.factorization r % 2 = 1 := by
    refine ⟨Nat.mem_primeFactors.mpr ⟨hr,by rw [he]; exact dvd_mul_of_dvd_left hrm _,h0⟩,hri,?_⟩
    rw [he,Nat.factorization_mul hm (pow_ne_zero _ hd),Nat.factorization_pow,
        Finsupp.add_apply,Nat.factorization_eq_one_of_squarefree hs hr hrm,Finsupp.smul_apply,smul_eq_mul]
    omega
  exact ⟨p,q,different,lift p hp ⟨c,hc⟩ hpi,lift q hq (dvd_trans hqc hcm) hqi⟩

lemma weight_diff (L : Finset ℕ) (hL : ∀ p ∈ L, p ≠ 0) :
    3 * (((L.filter fun p => jacobiSym (-30) p = -1).card : ℕ):ℤ) ≤
      (∑ p ∈ L, if jacobiSym (-30) p = -1 then (2:ℤ) else 1) -
        ∑ p ∈ L, jacobiSym (-30) p := by
  rw [← Finset.sum_boole,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have : NeZero p := ⟨hL p hp⟩
  by_cases e : jacobiSym (-30) p = 0
  · simp [e]
  rcases symbol_sign e with e'|e' <;> norm_num [e']

lemma incidence_bound (S : Finset ℕ) (L : ℕ → Finset ℕ)
    (hL : ∀ z, ∀ p ∈ L z, p ≠ 0)
    (hw : 3 * (∑ z ∈ S, ∑ p ∈ L z, if jacobiSym (-30) p = -1 then (2:ℤ) else 1)
      ≤ 13 * (S.card:ℤ))
    (hj : -(4*(S.card:ℤ)) < 3 * ∑ z ∈ S, ∑ p ∈ L z, jacobiSym (-30) p) :
    9 * (∑ z ∈ S, ((L z).filter fun p => jacobiSym (-30) p = -1).card) < 17*S.card := by
  have hb := Finset.sum_le_sum (s:=S) (fun z _ => weight_diff (L z) (hL z))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum] at hb
  omega

-- If at most one shift succeeds then 9T ≥ 18(S-1) ≥ 17S.

lemma two_shifts (S : Finset ℕ) (T : ℕ → ℕ) (Q : ℕ → Prop)
    (hs : 18 ≤ S.card) (ht : 9 * (∑ z ∈ S, T z) < 17*S.card)
    (bad : ∀ z ∈ S, ¬Q z → 2 ≤ T z) :
    ∃ z ∈ S, ∃ w ∈ S, z ≠ w ∧ Q z ∧ Q w := by
  classical
  let B := S.filter (fun z => ¬Q z)
  have h : 2*B.card ≤ ∑ z ∈ S, T z := by
    calc
      2*B.card = ∑ _z ∈ B, (2 : ℕ) := by simp [mul_comm]
      _ ≤ ∑ z ∈ B, T z := Finset.sum_le_sum (fun z hz =>
        bad z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
      _ ≤ _ := Finset.sum_le_sum_of_subset (filter_subset _ _)
  have hc : (S.filter Q).card + B.card = S.card := card_filter_add_card_filter_not Q
  obtain ⟨z,hz,w,hw,hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter Q).card)
  exact ⟨z,(mem_filter.mp hz).1,w,(mem_filter.mp hw).1,hne,
    (mem_filter.mp hz).2,(mem_filter.mp hw).2⟩

lemma large_range (h1 : H1) (h2 : H2) (h3 : H3) (n : ℕ) (hn : 390624 < n) : 1 < a n := by
  let k := n.sqrt.sqrt
  let Y := (12*k).sqrt
  let F := fun z : ℕ => 120*(n+z^4)+43
  let S := (range (k+1)).filter fun z =>
    ∀ p ∈ (F z).primeFactors, p ≤ Y → jacobiSym (-30) p = -1 →
      (F z).factorization p % 2 ≠ 1
  let L := fun z => (F z).primeFactors.filter (fun p => Y < p)
  let T := fun z : ℕ => ((L z).filter fun p => jacobiSym (-30) p = -1).card
  have hL (z : ℕ) (p : ℕ) (hp : p ∈ L z) : p ≠ 0 := by
    have := (mem_filter.mp hp).2
    omega
  have hT := incidence_bound S L hL (h2 n hn) (h3 n hn)
  let Q := fun z => ∃ x y : ℤ, P n x y z
  have bad (z : ℕ) (hz : z ∈ S) (h : ¬Q z) : 2 ≤ T z := by
    have hzk : z ≤ k := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hz).1)
    have hz4 : z^4 ≤ n := by
      have ht := Nat.le_sqrt.mp (Nat.le_sqrt.mp hzk)
      convert ht using 1; ring
    have hf : ¬ ∃ v w : ℤ, 3*v^2+10*w^2=F z := fun e => h (from_form n z hz4 e)
    obtain ⟨p,q,hne,⟨hp,hpi,hpo⟩,⟨hq,hqi,hqo⟩⟩ :=
      two_inert (N:=F z) (by dsimp [F]; omega) hf
    have hYp : Y < p := lt_of_not_ge fun he => (mem_filter.mp hz).2 p
      hp he hpi hpo
    have hYq : Y < q := lt_of_not_ge fun he => (mem_filter.mp hz).2 q
      hq he hqi hqo
    exact Finset.one_lt_card.mpr
      ⟨p,mem_filter.mpr ⟨mem_filter.mpr ⟨hp,hYp⟩,hpi⟩,q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,hYq⟩,hqi⟩,hne⟩
  obtain ⟨z,_,w,_,hne,⟨x,y,hxy⟩,⟨u,v,huv⟩⟩ :=
    two_shifts S T Q (h1 n hn) hT bad
  exact (Set.one_lt_ncard (triples_finite n)).mpr
    ⟨(x,y,z),hxy,(u,v,w),huv,fun e => hne (congrArg (fun t => t.2.2) e)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a270921.main := by
  intro h1 h2 h3 n
  by_cases h : n ≤ 390624
  · obtain ⟨⟨x,y,z,ht⟩,hn⟩ := finite_range n h
    refine ⟨fun _ => (Set.ncard_pos (triples_finite n)).mpr ⟨(x,y,z),ht⟩,?_⟩
    intro he
    by_contra hne
    have hh : 1 < a n := (Set.one_lt_ncard_iff (triples_finite n)).mpr (hn hne)
    omega
  · have ha := large_range h1 h2 h3 n (by omega)
    exact ⟨fun _ => by omega, fun _ => by omega⟩

end OMA.R_oeis_a270921_R2
