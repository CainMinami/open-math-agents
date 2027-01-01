import OMAStatements.S_oeis_a078901_c2
import Mathlib

namespace A78901
open OMA.S_oeis_a078901_c2

lemma two01 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
lemma two11 : (1 : ZMod 2) + 1 = 0 := by decide

lemma legendre (k m p : ℕ) (hp : p.Prime) (h : p ∣ genFermat k m) :
    ∃ f : ℕ, p = 1 + f * 2 ^ (m + 1) := by
  have := Fact.mk hp
  have h0 : ((k : ZMod p) + 1) ^ 2 ^ m + (k : ZMod p) ^ 2 ^ m = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr h
    unfold genFermat at this
    exact_mod_cast this
  have hN : 2 ^ m ≠ 0 := by positivity
  have hp2 : p ≠ 2 := by
    rintro rfl
    rcases two01 (k : ZMod 2) with hk | hk <;> rw [hk] at h0
    · simp [hN] at h0
    · rw [two11] at h0
      simp [hN] at h0
  have hk : (k : ZMod p) ≠ 0 := by
    intro hk
    rw [hk] at h0
    simp [hN] at h0
  have : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
  have hx : (((k : ZMod p) + 1) / k) ^ 2 ^ m = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero _ hk)]
    linear_combination h0
  have hx0 : ((k : ZMod p) + 1) / k ≠ 0 := by
    intro h
    rw [h, zero_pow hN] at hx
    exact one_ne_zero (by linear_combination hx : (1 : ZMod p) = 0)
  have ho : orderOf (((k : ZMod p) + 1) / k) = 2 ^ (m + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hx]; exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hx]; ring
  obtain ⟨f, hf⟩ := ho ▸ ZMod.orderOf_dvd_card_sub_one hx0
  exact ⟨f, by rw [mul_comm f, ← hf]; have := hp.two_le; omega⟩

lemma root (m p f : ℕ) (hp : p.Prime) (e : p = 1 + f * 2 ^ (m + 1)) :
    ∃ u : ZMod (p ^ 2), u ^ 2 ^ m = -1 := by
  have := Fact.mk hp
  have hp2 : p % 2 = 1 := by rw [e, pow_succ, ← mul_assoc]; omega
  obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; omega)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (IsSquare.zero)
  have h1 : b ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p hb0 with h | h
    · exact absurd ((ZMod.euler_criterion p hb0).mpr h) hb
    · exact h
  have h2 : p / 2 = f * 2 ^ m := by
    have : p = 1 + 2 * (f * 2 ^ m) := by rw [e]; ring
    omega
  rw [h2, pow_mul] at h1
  obtain ⟨g, hg⟩ := ZMod.intCast_surjective (b ^ f)
  rw [← hg] at h1
  have h3 : (p : ℤ) ∣ g ^ 2 ^ m - (-1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1]; ring
  have h4 := dvd_sub_pow_of_dvd_sub h3 1
  have hodd : Odd (p ^ 1) := by rw [pow_one]; exact Nat.odd_iff.mpr hp2
  rw [hodd.neg_one_pow, ← pow_mul, mul_comm, pow_mul] at h4
  refine ⟨((g ^ p ^ 1 : ℤ) : ZMod (p ^ 2)), ?_⟩
  have h5 : (((g ^ p ^ 1) ^ 2 ^ m - (-1) : ℤ) : ZMod (p ^ 2)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact h4
  rw [Int.cast_sub, Int.cast_pow] at h5
  rw [sub_eq_zero.mp h5]
  simp

lemma square (m p f : ℕ) (hp : p.Prime) (e : p = 1 + f * 2 ^ (m + 1)) :
    {k : ℕ | p ^ 2 ∣ genFermat k m}.Infinite := by
  have hp2 : p % 2 = 1 := by rw [e, pow_succ, ← mul_assoc]; omega
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  obtain ⟨u, hu⟩ := root m p f hp e
  have h2 : IsUnit (-((2 : ℕ) : ZMod (p ^ 2))) := by
    rw [IsUnit.neg_iff, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right 2 (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hp2))
  have hd : u - 1 ∣ -((2 : ℕ) : ZMod (p ^ 2)) := by
    have h := sub_dvd_pow_sub_pow u 1 (2 ^ m)
    rw [hu, one_pow] at h
    convert h using 1
    push_cast; ring
  obtain ⟨k, hk⟩ := (isUnit_of_dvd_unit hd h2).exists_right_inv
  have hinj : Function.Injective (fun j : ℕ => k.val + p ^ 2 * j) := fun a b h => by
    have h' : p ^ 2 * a = p ^ 2 * b := Nat.add_left_cancel h
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) h'
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨j, rfl⟩
  show p ^ 2 ∣ genFermat (k.val + p ^ 2 * j) m
  rw [← ZMod.natCast_eq_zero_iff]
  have hc : ((k.val + p ^ 2 * j : ℕ) : ZMod (p ^ 2)) = k := by
    rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  rw [genFermat, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_add, hc, Nat.cast_one,
    show k + 1 = u * k by linear_combination -hk, mul_pow, hu]
  ring

lemma notsq (m : ℕ) : {k : ℕ | ¬ Squarefree (genFermat k m)}.Infinite := by
  obtain ⟨p, ⟨hp, hm⟩⟩ :=
    (Nat.infinite_setOfPred_prime_modEq_one (k := 2 ^ (m + 1)) (by positivity)).nonempty
  obtain ⟨f, hf⟩ := (Nat.modEq_iff_dvd' hp.one_lt.le).mp hm.symm
  refine (square m p f hp (by rw [mul_comm f, ← hf]; have := hp.two_le; omega)).mono ?_
  intro k hk hs
  have := hs p (by rw [← pow_two]; exact hk)
  exact hp.one_lt.ne' (Nat.isUnit_iff.mp this)

end A78901

theorem OMA.solution : type_of% @OMA.S_oeis_a078901_c2.main :=
  ⟨A78901.legendre, A78901.square, A78901.notsq⟩
