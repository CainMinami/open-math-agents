import OMAReductions.R_oeis_a078902_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A078902
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/420886
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/428998
-- The order and reciprocity arguments below adapt the odd-base reduction.

namespace OMA.R_oeis_a078902_R1_H1_R1

/-!
For a prime value N put D = 2^(m+1), B = floor(sqrt D), and q = (N-1)/D.
The residue 3^q is a power of r = (k+1)/k. A square grid gives a relation
(3^q)^a = r^(±b), with 1 ≤ a ≤ B and 0 ≤ b ≤ B. The two orientations
lead to separate finiteness problems. The case b = 0 occurs only in H1.
Quadratic reciprocity restricts b modulo two in both problems.
-/

/-- Forward powers, including a return to the identity. -/
def H1 : Prop :=
  ∀ k : ℕ, k % 2 = 0 → 1 ≤ k →
    {m : ℕ | 1 < m ∧
      let N := (k+1)^(2^m) + k^(2^m)
      let D := 2^(m+1)
      ∃ a b : ℕ, 0 < a ∧ a ≤ Nat.sqrt D ∧ b ≤ Nat.sqrt D ∧
        b % 2 = (if k % 3 = 1 then a % 2 else 0) ∧
        (k+1)^b ≡ 3^(((N-1)/D)*a) * k^b [MOD N]}.Finite

/-- Strictly inverse powers. -/
def H2 : Prop :=
  ∀ k : ℕ, k % 2 = 0 → 1 ≤ k →
    {m : ℕ | 1 < m ∧
      let N := (k+1)^(2^m) + k^(2^m)
      let D := 2^(m+1)
      ∃ a b : ℕ, 0 < a ∧ a ≤ Nat.sqrt D ∧ 0 < b ∧ b ≤ Nat.sqrt D ∧
        b % 2 = (if k % 3 = 1 then a % 2 else 0) ∧
        k^b ≡ 3^(((N-1)/D)*a) * (k+1)^b [MOD N]}.Finite

/-- Collide two points (x,u) and (y,v) of the grid under (x,u) ↦ xj+u.
Since the side length minus one is strictly less than D, equal first
coordinates would force equal second coordinates. -/
lemma short_multiple (D j : ℕ) (hd : 1 < D) :
    ∃ a b : ℕ, 0 < a ∧ a ≤ Nat.sqrt D ∧ b ≤ Nat.sqrt D ∧
      (a*j ≡ b [MOD D] ∨ (0 < b ∧ a*j+b ≡ 0 [MOD D])) := by
  let B := Nat.sqrt D
  have small : B < D := Nat.sqrt_lt.mpr (by nlinarith)
  let f : Fin (B+1) × Fin (B+1) → Fin D := fun z =>
    ⟨(z.1.val*j + z.2.val) % D, Nat.mod_lt _ (by omega)⟩
  have size : Fintype.card (Fin D) < Fintype.card (Fin (B+1) × Fin (B+1)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_sqrt D
  obtain ⟨⟨x,u⟩,⟨y,v⟩,ne,hit⟩ := Fintype.exists_ne_map_eq_of_card_lt f size
  have same : x.val*j + u.val ≡ y.val*j + v.val [MOD D] := congrArg Fin.val hit
  have diff : x.val ≠ y.val := by
    intro he
    rw [he] at same
    have hu := (Nat.ModEq.add_left_cancel' _ same).eq_of_lt_of_lt (by omega) (by omega)
    exact ne (Prod.ext (Fin.ext he) (Fin.ext hu))
  obtain ⟨x,y,u,v,lt,xb,ub,vb,rel⟩ :
      ∃ x y u v : ℕ, y < x ∧ x ≤ B ∧ u ≤ B ∧ v ≤ B ∧ x*j + u ≡ y*j + v [MOD D] := by
    rcases lt_or_gt_of_ne diff with h | h
    · exact ⟨y,x,v,u,h,by omega,by omega,by omega,same.symm⟩
    · exact ⟨x,y,u,v,h,by omega,by omega,by omega,same⟩
  have offset : (x-y)*j + u ≡ v [MOD D] := by
    apply Nat.ModEq.add_left_cancel' (y*j)
    rw [← add_assoc, ← add_mul, Nat.add_sub_of_le lt.le]
    exact rel
  change ∃ a b : ℕ, 0 < a ∧ a ≤ B ∧ b ≤ B ∧
    (a*j ≡ b [MOD D] ∨ (0 < b ∧ a*j+b ≡ 0 [MOD D]))
  by_cases h : u ≤ v
  · refine ⟨x-y,v-u,by omega,by omega,by omega,Or.inl ?_⟩
    apply Nat.ModEq.add_right_cancel' u
    rw [Nat.sub_add_cancel h]
    exact offset
  · refine ⟨x-y,u-v,by omega,by omega,by omega,Or.inr ⟨by omega,?_⟩⟩
    apply Nat.ModEq.add_right_cancel' v
    rw [add_assoc, Nat.sub_add_cancel (by omega : v ≤ u), zero_add]
    exact offset

lemma mod_three (k m : ℕ) (hm : 1 < m) :
    ((k+1)^(2^m) + k^(2^m)) % 3 = if k % 3 = 1 then 2 else 1 := by
  have two : (2:ℕ)^(2^m) % 3 = 1 := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    rw [pow_succ' (2:ℕ) n, pow_mul, Nat.pow_mod]
    norm_num
  have pos : (2:ℕ)^m ≠ 0 := by positivity
  rw [Nat.add_mod, Nat.pow_mod (k+1), Nat.pow_mod k]
  rcases (show k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 by omega) with e | e | e
  · rw [show (k+1)%3 = 1 by omega, e, one_pow, zero_pow pos]
    decide
  · rw [show (k+1)%3 = 2 by omega, e, two, one_pow]
    decide
  · rw [show (k+1)%3 = 0 by omega, e, two, zero_pow pos]
    decide

lemma euler_three (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1)
    (h3 : p % 3 = 1 ∨ p % 3 = 2) :
    (3 : ZMod p)^((p-1)/2) = if p % 3 = 2 then -1 else 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := legendreSym.eq_pow p 3
  rw [show (p-1)/2 = p/2 by omega]
  norm_num only [Int.cast_ofNat] at h
  rw [← h]
  have qr := legendreSym.quadratic_reciprocity_one_mod_four h4 (by decide : 3 ≠ 2)
  norm_num only [Nat.cast_ofNat] at qr
  rw [← qr, legendreSym.mod]
  rcases h3 with e | e
  · rw [show (p:ℤ) % (3:ℕ) = 1 by omega, legendreSym.at_one, if_neg (by omega)]
    simp
  · rw [show (p:ℤ) % (3:ℕ) = 2 by omega, if_pos e]
    have htwo : legendreSym 3 2 = -1 := by
      rw [legendreSym.at_two (by decide)]
      rfl
    rw [htwo]
    simp

/-- Taking the 2^m-th power recovers the sign even for a composite modulus. -/
lemma sign_of_power (p m j : ℕ) (r : ZMod p) (hr : r^(2^m) = -1)
    (hd : 2^(m+1) ∣ p-1)
    (hit : r^j = (3 : ZMod p)^((p-1)/2^(m+1))) :
    (3 : ZMod p)^((p-1)/2) = (-1)^j := by
  have ex : (p-1)/2 = (p-1)/2^(m+1) * 2^m := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [mul_assoc, ← pow_succ, Nat.div_mul_cancel hd]
    exact Nat.div_mul_cancel ((dvd_pow_self 2 (by omega : m+1 ≠ 0)).trans hd)
  rw [ex, pow_mul, ← hit, ← pow_mul, mul_comm j, pow_mul, hr]

lemma short_hit (k m p : ℕ) (hk : 1 ≤ k) (hm : 1 < m)
    (eq : p = (k+1)^(2^m) + k^(2^m)) (hp : p.Prime) :
    let D := 2^(m+1)
    ∃ a b : ℕ, 0 < a ∧ a ≤ Nat.sqrt D ∧ b ≤ Nat.sqrt D ∧
      b % 2 = (if k % 3 = 1 then a % 2 else 0) ∧
      ((k+1)^b ≡ 3^(((p-1)/D)*a) * k^b [MOD p] ∨
       (0 < b ∧ k^b ≡ 3^(((p-1)/D)*a) * (k+1)^b [MOD p])) := by
  have : Fact p.Prime := ⟨hp⟩
  have big : 3 < p := by
    have e : 2 ≤ 2^m := Nat.le_self_pow (by omega) _
    have h := Nat.pow_le_pow_right (by omega : 0 < k+1) e
    have g := Nat.pow_le_pow_left (by omega : 2 ≤ k+1) 2
    omega
  have : Fact (2 < p) := ⟨by omega⟩
  have kp : k < p := by
    have h := Nat.le_self_pow (show (2:ℕ)^m ≠ 0 by positivity) (k+1)
    omega
  have kn : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hk kp
  have tn : (3 : ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ) : ZMod p) ≠ 0 from
      fun h => Nat.not_dvd_of_pos_of_lt (by decide) big ((ZMod.natCast_eq_zero_iff _ _).mp h))
  let r : ZMod p := ((k : ZMod p)+1) / k
  have hr : r^(2^m) = -1 := by
    unfold r
    rw [div_pow, div_eq_iff (pow_ne_zero _ kn), neg_one_mul, eq_neg_iff_add_eq_zero]
    have z := (ZMod.natCast_eq_zero_iff ((k+1)^(2^m) + k^(2^m)) p).mpr (dvd_of_eq eq)
    push_cast at z
    exact z
  have ord : orderOf r = 2^(m+1) := by
    apply orderOf_eq_prime_pow
    · rw [hr]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hr, neg_one_sq]
  have root : IsPrimitiveRoot r (2^(m+1)) := IsPrimitiveRoot.iff_orderOf.mpr ord
  have hd : 2^(m+1) ∣ p-1 := by
    rw [← ord]
    exact ZMod.orderOf_dvd_card_sub_one (root.ne_zero (by positivity))
  have h4 : p % 4 = 1 := by
    have four : 4 ∣ p-1 := (show 2^2 ∣ 2^(m+1) from pow_dvd_pow 2 (by omega)).trans hd
    omega
  have hpw : ((3 : ZMod p)^((p-1)/2^(m+1)))^(2^(m+1)) = 1 := by
    rw [← pow_mul, Nat.div_mul_cancel hd, ZMod.pow_card_sub_one_eq_one tn]
  obtain ⟨j,_,hit⟩ := root.eq_pow_of_pow_eq_one hpw
  have parity : j % 2 = (if k % 3 = 1 then 1 else 0) := by
    have h3 : p % 3 = if k % 3 = 1 then 2 else 1 := eq ▸ mod_three k m hm
    have h := sign_of_power p m j r hr hd hit
    rw [euler_three p h4 (by split_ifs at h3 <;> omega)] at h
    rcases (show j % 2 = 0 ∨ j % 2 = 1 by omega) with even | odd
    · have he : Even j := Nat.even_iff.mpr even
      rw [he.neg_one_pow] at h
      split_ifs at h3 h ⊢ <;> first | omega | exact (ZMod.neg_one_ne_one h).elim
    · have ho : Odd j := Nat.odd_iff.mpr odd
      rw [ho.neg_one_pow] at h
      split_ifs at h3 h ⊢ <;> first | omega | exact (ZMod.neg_one_ne_one h.symm).elim
  obtain ⟨a,b,ha,ab,bb,orient⟩ := short_multiple (2^(m+1)) j
    (Nat.le_self_pow (by omega : m+1 ≠ 0) 2)
  have two : 2 ∣ 2^(m+1) := dvd_pow_self 2 (by omega)
  have bit : (a*j) % 2 = b % 2 := by
    rcases orient with pos | ⟨_,neg⟩
    · exact pos.of_dvd two
    · have hzero : (a*j+b) % 2 = 0 := neg.of_dvd two
      omega
  have raised : r^(a*j) = (3 : ZMod p)^(((p-1)/2^(m+1))*a) := by
    rw [mul_comm a j, pow_mul, hit, ← pow_mul]
  refine ⟨a,b,ha,ab,bb,?_,?_⟩
  · rw [← bit, Nat.mul_mod, parity]
    split <;> simp
  · rcases orient with pos | ⟨hb,neg⟩
    · left
      have h := pow_eq_pow_of_modEq pos root.pow_eq_one
      rw [raised] at h
      have e := h.symm
      unfold r at e
      rw [div_pow, div_eq_iff (pow_ne_zero _ kn)] at e
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      push_cast
      exact e
    · refine Or.inr ⟨hb,?_⟩
      have h := pow_eq_pow_of_modEq neg root.pow_eq_one
      rw [pow_add, raised, pow_zero] at h
      unfold r at h
      rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ kn), one_mul] at h
      apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
      push_cast
      exact h.symm

theorem main : H1 → H2 → OMA.R_oeis_a078902_R1.H1 := by
  intro h1 h2 k even hk
  apply ((h1 k even hk).union (h2 k even hk)).subset
  rintro m ⟨hm,hp⟩
  obtain ⟨a,b,ha,ab,bb,bit,forward | ⟨hb,back⟩⟩ := short_hit k m _ hk hm rfl hp
  · exact Or.inl ⟨hm,a,b,ha,ab,bb,bit,forward⟩
  · exact Or.inr ⟨hm,a,b,ha,ab,hb,bb,bit,back⟩

end OMA.R_oeis_a078902_R1_H1_R1
