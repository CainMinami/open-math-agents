import OMAReductions.R_oeis_a305048_R1_H1_R1_H2_R1_H2_R1
import Mathlib
/-!
# Primitive roots of the required form between 600 and 1200

Test each proposed order against its proper positive divisors.
-/

open OMA.S_oeis_a305048

private def certificate (p g : ℕ) : Prop := g < p ∧ g^(p-1) % p = 1 ∧
  ∀ d : Fin 35, 0 < d.val → d.val ∣ p-1 →
    g^d.val % p ≠ 1 ∧ (1 < d.val → g^((p-1)/d.val) % p ≠ 1)

private instance (p g : ℕ) : Decidable (certificate p g) := by
  unfold certificate
  infer_instance

private lemma verify (p g : ℕ) (hp : 1 < p) (hi : p ≤ 1200) (h : certificate p g) :
    g < p ∧ IsPrimitiveRootMod g p := by
  obtain ⟨lt,e,check⟩ := h
  refine ⟨lt,?_⟩
  have cor (n : ℕ) : (g : ZMod p)^n = 1 ↔ g^n%p = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, Nat.mod_eq_of_lt hp]
  have d := orderOf_dvd_of_pow_eq_one ((cor _).mpr e)
  have le := Nat.le_of_dvd (by omega : 0 < p-1) d
  unfold IsPrimitiveRootMod
  apply le_antisymm le
  by_contra! bad
  have nz : orderOf (g : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at d
    omega
  let m := orderOf (g : ZMod p)
  have e1 : g^m%p = 1 := (cor _).mp (pow_orderOf_eq_one _)
  by_cases sm : m < 35
  · exact (check ⟨m,sm⟩ (Nat.pos_of_ne_zero nz) d).1 e1
  obtain ⟨k,hk⟩ := d
  change p-1 = m*k at hk
  have sk : k < 35 := by
    by_contra! hk'
    have := Nat.mul_le_mul (Nat.le_of_not_gt sm) hk'
    omega
  have lk : 1 < k := by
    change m < p-1 at bad
    by_contra! lt
    have : m*k ≤ m*1 := Nat.mul_le_mul_left _ lt
    omega
  have kd : k ∣ p-1 := by rw [hk]; exact dvd_mul_left _ _
  apply (check ⟨k,sk⟩ (by change 0 < k; omega) kd).2 lk
  change g^((p-1)/k) % p = 1
  rw [hk,Nat.mul_div_cancel _ (by omega : 0 < k)]
  exact e1

private def primes : List ℕ := [601,613,617,641,653,661,673,677,701,709,733,757,761,769,773,797,809,821,829,853,857,877,881,929,937,941,953,977,997,1009,1013,1021,1033,1049,1061,1069,1093,1097,1109,1117,1129,1153,1181,1193]

set_option maxRecDepth 5000 in
private lemma cover : ∀ i : Fin 150, (601+4*i.val).Coprime 200560490130 →
    601+4*i.val ∈ primes := by decide +kernel

private lemma in_list (p : ℕ) (lo : 600 < p) (hi : p ≤ 1200) (hp : p.Prime)
    (hm : p % 4 = 1) : p ∈ primes := by
  have cop : p.Coprime 200560490130 := by
    rw [show 200560490130 = primorial 31 by decide +kernel,
      hp.coprime_iff_not_dvd, hp.dvd_primorial_iff]
    omega
  obtain ⟨i, rfl⟩ : ∃ i : Fin 150, p = 601+4*i.val :=
    ⟨⟨(p-601)/4,by omega⟩,by simp; omega⟩
  exact cover i cop

private lemma case601 : certificate 601 (5^0+10^1) := by decide +kernel
private lemma case613 : certificate 613 (5^0+10^0) := by decide +kernel
private lemma case617 : certificate 617 (5^2+10^0) := by decide +kernel
private lemma case641 : certificate 641 (5^0+10^2) := by decide +kernel
private lemma case653 : certificate 653 (5^0+10^0) := by decide +kernel
private lemma case661 : certificate 661 (5^0+10^0) := by decide +kernel
private lemma case673 : certificate 673 (5^0+10^1) := by decide +kernel
private lemma case677 : certificate 677 (5^0+10^0) := by decide +kernel
private lemma case701 : certificate 701 (5^0+10^0) := by decide +kernel
private lemma case709 : certificate 709 (5^0+10^0) := by decide +kernel
private lemma case733 : certificate 733 (5^0+10^2) := by decide +kernel
private lemma case757 : certificate 757 (5^0+10^0) := by decide +kernel
private lemma case761 : certificate 761 (5^0+10^1) := by decide +kernel
private lemma case769 : certificate 769 (5^0+10^1) := by decide +kernel
private lemma case773 : certificate 773 (5^0+10^0) := by decide +kernel
private lemma case797 : certificate 797 (5^0+10^0) := by decide +kernel
private lemma case809 : certificate 809 (5^0+10^1) := by decide +kernel
private lemma case821 : certificate 821 (5^0+10^0) := by decide +kernel
private lemma case829 : certificate 829 (5^0+10^0) := by decide +kernel
private lemma case853 : certificate 853 (5^0+10^0) := by decide +kernel
private lemma case857 : certificate 857 (5^0+10^1) := by decide +kernel
private lemma case877 : certificate 877 (5^0+10^0) := by decide +kernel
private lemma case881 : certificate 881 (5^0+10^2) := by decide +kernel
private lemma case929 : certificate 929 (5^1+10^0) := by decide +kernel
private lemma case937 : certificate 937 (5^0+10^1) := by decide +kernel
private lemma case941 : certificate 941 (5^0+10^0) := by decide +kernel
private lemma case953 : certificate 953 (5^0+10^1) := by decide +kernel
private lemma case977 : certificate 977 (5^1+10^0) := by decide +kernel
private lemma case997 : certificate 997 (5^0+10^1) := by decide +kernel
private lemma case1009 : certificate 1009 (5^0+10^1) := by decide +kernel
private lemma case1013 : certificate 1013 (5^0+10^2) := by decide +kernel
private lemma case1021 : certificate 1021 (5^1+10^2) := by decide +kernel
private lemma case1033 : certificate 1033 (5^0+10^1) := by decide +kernel
private lemma case1049 : certificate 1049 (5^0+10^2) := by decide +kernel
private lemma case1061 : certificate 1061 (5^0+10^0) := by decide +kernel
private lemma case1069 : certificate 1069 (5^0+10^1) := by decide +kernel
private lemma case1093 : certificate 1093 (5^1+10^1) := by decide +kernel
private lemma case1097 : certificate 1097 (5^0+10^1) := by decide +kernel
private lemma case1109 : certificate 1109 (5^0+10^0) := by decide +kernel
private lemma case1117 : certificate 1117 (5^0+10^0) := by decide +kernel
private lemma case1129 : certificate 1129 (5^0+10^1) := by decide +kernel
private lemma case1153 : certificate 1153 (5^0+10^3) := by decide +kernel
private lemma case1181 : certificate 1181 (5^1+10^1) := by decide +kernel
private lemma case1193 : certificate 1193 (5^0+10^3) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a305048_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p lo hi hp _ hm _
  have h := in_list p lo hi hp hm
  simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,1,verify 601 _ (by decide) hi case601⟩
  · exact ⟨0,0,verify 613 _ (by decide) hi case613⟩
  · exact ⟨2,0,verify 617 _ (by decide) hi case617⟩
  · exact ⟨0,2,verify 641 _ (by decide) hi case641⟩
  · exact ⟨0,0,verify 653 _ (by decide) hi case653⟩
  · exact ⟨0,0,verify 661 _ (by decide) hi case661⟩
  · exact ⟨0,1,verify 673 _ (by decide) hi case673⟩
  · exact ⟨0,0,verify 677 _ (by decide) hi case677⟩
  · exact ⟨0,0,verify 701 _ (by decide) hi case701⟩
  · exact ⟨0,0,verify 709 _ (by decide) hi case709⟩
  · exact ⟨0,2,verify 733 _ (by decide) hi case733⟩
  · exact ⟨0,0,verify 757 _ (by decide) hi case757⟩
  · exact ⟨0,1,verify 761 _ (by decide) hi case761⟩
  · exact ⟨0,1,verify 769 _ (by decide) hi case769⟩
  · exact ⟨0,0,verify 773 _ (by decide) hi case773⟩
  · exact ⟨0,0,verify 797 _ (by decide) hi case797⟩
  · exact ⟨0,1,verify 809 _ (by decide) hi case809⟩
  · exact ⟨0,0,verify 821 _ (by decide) hi case821⟩
  · exact ⟨0,0,verify 829 _ (by decide) hi case829⟩
  · exact ⟨0,0,verify 853 _ (by decide) hi case853⟩
  · exact ⟨0,1,verify 857 _ (by decide) hi case857⟩
  · exact ⟨0,0,verify 877 _ (by decide) hi case877⟩
  · exact ⟨0,2,verify 881 _ (by decide) hi case881⟩
  · exact ⟨1,0,verify 929 _ (by decide) hi case929⟩
  · exact ⟨0,1,verify 937 _ (by decide) hi case937⟩
  · exact ⟨0,0,verify 941 _ (by decide) hi case941⟩
  · exact ⟨0,1,verify 953 _ (by decide) hi case953⟩
  · exact ⟨1,0,verify 977 _ (by decide) hi case977⟩
  · exact ⟨0,1,verify 997 _ (by decide) hi case997⟩
  · exact ⟨0,1,verify 1009 _ (by decide) hi case1009⟩
  · exact ⟨0,2,verify 1013 _ (by decide) hi case1013⟩
  · exact ⟨1,2,verify 1021 _ (by decide) hi case1021⟩
  · exact ⟨0,1,verify 1033 _ (by decide) hi case1033⟩
  · exact ⟨0,2,verify 1049 _ (by decide) hi case1049⟩
  · exact ⟨0,0,verify 1061 _ (by decide) hi case1061⟩
  · exact ⟨0,1,verify 1069 _ (by decide) hi case1069⟩
  · exact ⟨1,1,verify 1093 _ (by decide) hi case1093⟩
  · exact ⟨0,1,verify 1097 _ (by decide) hi case1097⟩
  · exact ⟨0,0,verify 1109 _ (by decide) hi case1109⟩
  · exact ⟨0,0,verify 1117 _ (by decide) hi case1117⟩
  · exact ⟨0,1,verify 1129 _ (by decide) hi case1129⟩
  · exact ⟨0,3,verify 1153 _ (by decide) hi case1153⟩
  · exact ⟨1,1,verify 1181 _ (by decide) hi case1181⟩
  · exact ⟨0,3,verify 1193 _ (by decide) hi case1193⟩
