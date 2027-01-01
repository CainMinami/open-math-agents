import OMAReductions.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2_H1_R1

-- Step Erdos1209.erdos_1209.parts.iii.d.R2.H2.R2.H1.R1.H1
-- Credit: @kumagi

/-!
# Minimal dyadic first coordinates and distinct square classes

The proof of H1 is already in the merged parent reduction. We also show
that two shifts 2^m + 1 and 2^n + 1 can have square product only for m = n.
This uses both cases of the parity split and treats the square 9 separately.
-/

open OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2_H1_R1

namespace DyadicShift

lemma common_part {a b z : ℕ} (ha : 0 < a) (h : a*b = z^2) :
    ∃ D u v : ℕ, 0 < D ∧ a = D*u^2 ∧ b = D*v^2 := by
  obtain ⟨g,u,v,hg,hcop,he,hz⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left z ha)
  have hu : 0 < u := Nat.pos_of_ne_zero (by intro e; simp [e] at he; omega)
  have rel : u*b = g*v^2 := by
    apply Nat.mul_right_cancel hg
    rw [he,hz] at h
    linear_combination h
  have dvd : u ∣ g := (hcop.pow_right 2).dvd_of_dvd_mul_right
    (by rw [← rel]; exact dvd_mul_right _ _)
  obtain ⟨D, rfl⟩ := dvd
  refine ⟨D,u,v,Nat.pos_of_ne_zero (by intro e; simp [e] at hg), ?_, ?_⟩
  · rw [he]; ring
  · apply Nat.eq_of_mul_eq_mul_left hu
    rw [rel, mul_assoc]

/-- The two adjacent factors of 2^m differ by two and the smaller divides
the larger, since both are powers of two. -/
lemma square_shift {m u : ℕ} (h : 2^m + 1 = u^2) : m = 3 := by
  have hu : 2 ≤ u := by
    by_contra! hh
    have : 0 < (2 : ℕ)^m := by positivity
    interval_cases u <;> norm_num at h
  have fact : (u-1)*(u+1) = 2^m := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ u)
    rw [Nat.add_sub_cancel_left]
    nlinarith
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show u-1 ∣ 2^m from ⟨_, fact.symm⟩)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show u+1 ∣ 2^m from ⟨u-1, by rw [mul_comm, fact]⟩)
  have hij : i ≤ j := by
    by_contra! hn
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hn
    omega
  have hd : u-1 ∣ u+1 := by rw [hi,hj]; exact Nat.pow_dvd_pow _ hij
  rw [show u+1 = u-1+2 by omega] at hd
  have hle := Nat.le_of_dvd (by decide : 0 < 2)
    ((Nat.dvd_add_iff_right (dvd_refl (u-1))).mpr hd)
  have : u = 3 := by
    by_contra! hu3
    have h2 : u = 2 := by omega
    rw [h2] at h
    have hm : 2 ≤ m := by
      by_contra! ht
      interval_cases m <;> norm_num at h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hm
    norm_num at h this
    omega
  subst u
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  change 2^m = 2^3
  omega

lemma different_parity {D i j : ℕ} (hd : 1 < D)
    (he : D ∣ 2^(2*i) + 1) (ho : D ∣ 2^(2*j+1) + 1) : False := by
  have e : (2 : ZMod D)^(2*i) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr he
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have o : (2 : ZMod D)^(2*j+1) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff _ _).mpr ho
    push_cast at h
    exact eq_neg_of_add_eq_zero_left h
  have bad : (-1 : ZMod D) = 1 := by
    calc
      _ = ((2 : ZMod D)^(2*i))^(2*j+1) := by rw [e, pow_succ, pow_mul]; simp
      _ = ((2 : ZMod D)^(2*j+1))^(2*i) := by rw [← pow_mul, mul_comm (2*i), pow_mul]
      _ = 1 := by rw [o, pow_mul]; simp
  have ht : D ∣ 2 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    calc
      (2 : ZMod D) = 1+1 := by ring
      _ = 0 := by nth_rw 1 [← bad]; exact neg_add_cancel _
  have hD : D = 2 := ((Nat.dvd_prime Nat.prime_two).mp ht).resolve_left hd.ne'
  subst D
  have htwo : 2 ∣ 2^(2*j+1) := dvd_pow_self _ (by omega)
  exact (by decide : ¬ 2 ∣ 1) ((Nat.dvd_add_iff_right htwo).mpr ho)

lemma exponent_unique {c D m n u v : ℕ} (hc : c = 1 ∨ c = 2) (hd : c ∣ D)
    (hgt : c < D) (hm : (2^m)^2 + c = D*u^2) (hn : (2^n)^2 + c = D*v^2) :
    m = n := by
  apply Nat.pow_right_injective (by decide : 2 ≤ 2)
  exact le_antisymm (dyadic_minimal c D m u hc hd hgt hm _ _ hn)
    (dyadic_minimal c D n v hc hd hgt hn _ _ hm)

lemma even_form {D i u : ℕ} (h : 2^(2*i) + 1 = D*u^2) :
    (2^i)^2 + 1 = D*u^2 := by rw [← pow_mul, mul_comm i, h]

lemma odd_form {D i u : ℕ} (h : 2^(2*i+1) + 1 = D*u^2) :
    (2^(i+1))^2 + 2 = 2*D*u^2 := by
  rw [← pow_mul, show (i+1)*2 = (2*i+1)+1 by omega, pow_succ]
  linear_combination 2*h

lemma shift_unique {m n D u v : ℕ} (hd : 0 < D)
    (hm : 2^m + 1 = D*u^2) (hn : 2^n + 1 = D*v^2) : m = n := by
  by_cases hone : D = 1
  · subst D
    rw [one_mul] at hm hn
    exact (square_shift hm).trans (square_shift hn).symm
  have gt : 1 < D := by omega
  have split (k : ℕ) : (∃ i, k = 2*i) ∨ ∃ i, k = 2*i+1 := by
    by_cases h : k % 2 = 0
    · exact Or.inl ⟨k/2, by omega⟩
    · exact Or.inr ⟨k/2, by omega⟩
  rcases split m with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases split n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have := exponent_unique (Or.inl rfl) (one_dvd D) gt (even_form hm) (even_form hn)
    omega
  · exact (different_parity gt (dvd_of_mul_right_eq _ hm.symm)
      (dvd_of_mul_right_eq _ hn.symm)).elim
  · exact (different_parity gt (dvd_of_mul_right_eq _ hn.symm)
      (dvd_of_mul_right_eq _ hm.symm)).elim
  · have := exponent_unique (Or.inr rfl) (dvd_mul_right 2 D)
      (by omega) (odd_form hm) (odd_form hn)
    omega

/-- The square classes of all the shifts are pairwise distinct. -/
theorem square_product_iff (m n : ℕ) :
    IsSquare ((2^m + 1) * (2^n + 1) : ℕ) ↔ m = n := by
  constructor
  · rintro ⟨z, hz⟩
    rw [← pow_two] at hz
    obtain ⟨D,u,v,hd,hu,hv⟩ := common_part (by positivity) hz
    exact shift_unique hd hu hv
  · rintro rfl
    exact ⟨_, rfl⟩

lemma extract (a : ℕ) (ha : 0 < a) :
    ∃ D y : ℕ, 0 < D ∧ Squarefree D ∧ a = D*y^2 := by
  classical
  have h : ∃ d : ℕ, ∃ y : ℕ, a = d*y^2 := ⟨a,1, by simp⟩
  obtain ⟨y, hy⟩ := Nat.find_spec h
  have hd : 0 < Nat.find h := Nat.pos_of_ne_zero (by
    intro e
    rw [e, zero_mul] at hy
    omega)
  refine ⟨_, y, hd, ?_, hy⟩
  intro x hx
  obtain ⟨k, hk⟩ := hx
  have hkpos : 0 < k := Nat.pos_of_ne_zero (by intro e; rw [e, mul_zero] at hk; omega)
  have hxpos : 0 < x := Nat.pos_of_ne_zero (by intro e; rw [e, zero_mul, zero_mul] at hk; omega)
  have hmin : Nat.find h ≤ k :=
    Nat.find_min' h ⟨x*y, by rw [hy, hk]; ring⟩
  rw [hk] at hmin
  have hle := Nat.le_of_mul_le_mul_right (hmin.trans_eq (one_mul k).symm) hkpos
  exact Nat.isUnit_iff.mpr (by nlinarith)

/-- In any B+1 consecutive Fermat numbers some squarefree part exceeds B.
This allows a nontrivial square factor in every term. -/
theorem fermat_block (N B : ℕ) :
    ∃ k ∈ Finset.Icc N (N+B), ∃ D y : ℕ,
      B < D ∧ Squarefree D ∧ 2^(2^k) + 1 = D*y^2 := by
  choose D y hd sq he using fun k : ℕ => extract (2^(2^k) + 1) (by positivity)
  have inj : Function.Injective D := by
    intro i j hij
    have hh := he j
    rw [← hij] at hh
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) (shift_unique (hd i) (he i) hh)
  by_contra bad
  have sub : (Finset.Icc N (N+B)).image D ⊆ Finset.Icc 1 B := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨hd i, le_of_not_gt (fun h =>
      bad ⟨i, hi, D i, y i, h, sq i, he i⟩)⟩
  have h := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ inj, Nat.card_Icc, Nat.card_Icc] at h
  omega

end DyadicShift

theorem OMA.solution : OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2_H1_R1.H1 := by
  exact OMA.R_Erdos1209_erdos_1209_parts_iii_d_R2_H2_R2_H1_R1.dyadic_minimal
