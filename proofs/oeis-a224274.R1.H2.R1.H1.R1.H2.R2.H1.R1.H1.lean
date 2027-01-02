import OMAReductions.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-! Cubic precision by permuting the paired binomial factors by multiplication by three. -/

open Finset OMA.S_oeis_a224274

namespace CubicDescent

theorem linearize (m : ℕ) (S : Finset ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ S, (f i + 9*(12*m^2))) + 8 * (∏ i ∈ S, f i) ≡
      9 * (∏ i ∈ S, (f i + 12*m^2)) [MOD m^3] := by
  induction S using Finset.induction_on with
  | empty => simp; exact Nat.ModEq.rfl
  | @insert x S hx ih =>
    have h : (∏ i ∈ S, (f i + 9*(12*m^2))) ≡ (∏ i ∈ S, (f i + 12*m^2)) [MOD m] := by
      apply Nat.ModEq.prod
      intro i _
      have hd : m ∣ 12*m^2 := dvd_mul_of_dvd_right (dvd_pow_self m (by decide)) _
      have h0 := Nat.modEq_zero_iff_dvd.mpr hd
      exact ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd 9)).trans h0.symm).add_left _
    have lift := (h.mul_left' (9*(12*m^2))).of_dvd
      (show m^3 ∣ 9*(12*m^2)*m by exact ⟨108, by ring⟩)
    simp only [Finset.prod_insert hx]
    convert (ih.mul_left (f x)).add lift using 1 <;> ring

theorem invariant (m : ℕ) (S : Finset ℕ) (f r : ℕ → ℕ)
    (hperm : ∀ g : ℕ → ℕ, (∏ i ∈ S, g (r i)) = ∏ i ∈ S, g i)
    (hscale : ∀ i ∈ S, f (r i) ≡ 9 * f i [MOD m]) :
    (∏ i ∈ S, (f i + 12*m^2)) * (∏ i ∈ S, f i) ≡
      (∏ i ∈ S, (f i + 9*(12*m^2))) * (∏ i ∈ S, f i) [MOD m^3] := by
  conv_lhs => rhs; rw [← hperm f]
  conv_rhs => lhs; rw [← hperm (fun i => f i + 9*(12*m^2))]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply Nat.ModEq.prod
  intro i hi
  have h := ((hscale i hi).mul_left' (12*m^2)).of_dvd
    (show m^3 ∣ 12*m^2*m by exact ⟨12, by ring⟩)
  convert h.add_left (f i * f (r i)) using 1 <;> ring

theorem permutation {p m : ℕ} (hp : p.Prime) (hm : p ∣ m) (hpos : 0 < m)
    (h3 : Nat.Coprime m 3) :
    let S := (Ico 1 m).filter fun i => ¬ p ∣ i
    let r := fun i => 3*i % m
    (∀ g : ℕ → ℕ, (∏ i ∈ S, g (r i)) = ∏ i ∈ S, g i) ∧
    ∀ i ∈ S, r i * (m-r i) ≡ 9*(i*(m-i)) [MOD m] := by
  intro S r
  have inj : Set.InjOn r (S : Set ℕ) := by
    intro i hi j hj hij
    have h : 3*i ≡ 3*j [MOD m] := hij
    exact (Nat.ModEq.cancel_left_of_coprime h3 h).eq_of_lt_of_lt
      (mem_Ico.mp (mem_filter.mp hi).1).2 (mem_Ico.mp (mem_filter.mp hj).1).2
  have sub : S.image r ⊆ S := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    have hn : ¬ p ∣ r i := by
      intro hd
      have h := ((Nat.mod_modEq (3*i) m).dvd_iff hm).mp hd
      rcases hp.dvd_mul.mp h with h | h
      · exact (hp.coprime_iff_not_dvd.mp (h3.coprime_dvd_left hm)) h
      · exact (mem_filter.mp hi).2 h
    have hr : r i ≠ 0 := fun h => hn (h ▸ dvd_zero p)
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, Nat.mod_lt _ hpos⟩, hn⟩
  have him : S.image r = S := Finset.eq_of_subset_of_card_le sub (card_image_of_injOn inj).ge
  constructor
  · intro g
    exact (prod_image inj).symm.trans (congrArg (fun T : Finset ℕ => ∏ i ∈ T, g i) him)
  intro i hi
  have hi' := (mem_Ico.mp (mem_filter.mp hi).1).2.le
  have hr' : r i ≤ m := (Nat.mod_lt _ hpos).le
  have hc : r i ^ 2 ≡ 9 * i^2 [MOD m] := by
    simpa only [mul_pow, show (3:ℕ)^2 = 9 by decide] using (Nat.mod_modEq (3*i) m).pow 2
  apply hc.add_right_cancel
  rw [show r i * (m-r i) + r i ^ 2 = r i * m by
        rw [sq, ← mul_add, Nat.sub_add_cancel hr'],
      show 9 * (i * (m-i)) + 9 * i^2 = 9 * (i*m) by
        rw [← mul_add, sq, ← mul_add, Nat.sub_add_cancel hi']]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left m _)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_left m _) 9)).symm

/- The product splitting and reversal below are from the parent reduction by mjkang-estrella. -/
private lemma chooseForm {n : ℕ} (hn : 0 < n) :
    a n = (4*n-1).choose (n-1) := by
  rw [a, Nat.choose_mul_right hn.ne', Nat.mul_div_cancel_left _ (by decide : 0 < 4)]

private lemma prodFormula (d k : ℕ) :
    (d+k).choose k * (∏ i ∈ Ico 1 (k+1), i) = ∏ i ∈ Ico 1 (k+1), (d+i) := by
  rw [prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  conv_lhs => rhs; simp only [add_comm 1, ← Nat.factorial_eq_prod_range_add_one]
  simp only [← add_assoc, ← Nat.ascFactorial_eq_prod_range]
  rw [Nat.ascFactorial_eq_factorial_mul_choose, mul_comm]

private lemma extract {p k : ℕ} (hp : 0 < p) (d : ℕ) :
    (∏ i ∈ Ico 1 (k+1) with p ∣ i, (p*d+i)) =
    p ^ (Ico 1 (k/p+1)).card * ∏ i ∈ Ico 1 (k/p+1), (d+i) := by
  rw [← prod_const, ← prod_mul_distrib]
  symm
  refine prod_bij (fun i _ => p*i) ?_ ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := mem_Ico.mp hi
    have hit := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_lt_succ hi₂)
    rw [mul_comm] at hit
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp hi₁, Nat.lt_succ_of_le hit⟩,
      dvd_mul_right _ _⟩
  · exact fun _ _ _ _ h => Nat.mul_left_cancel hp h
  · intro j hj
    obtain ⟨hj, i, rfl⟩ := mem_filter.mp hj
    obtain ⟨hpos, hlt⟩ := mem_Ico.mp hj
    refine ⟨i, mem_Ico.mpr ⟨Nat.pos_of_mul_pos_left hpos, ?_⟩, rfl⟩
    apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hp, mul_comm]
    exact Nat.le_of_lt_succ hlt
  · intro i _
    rw [mul_add]

private lemma strip {p : ℕ} (hp : 0 < p) (d k : ℕ) :
    (p*d+k).choose k * (∏ i ∈ Ico 1 (k+1) with ¬p ∣ i, i) =
    (d+k/p).choose (k/p) * ∏ i ∈ Ico 1 (k+1) with ¬p ∣ i, (p*d+i) := by
  have hd : 0 < p ^ (Ico 1 (k/p+1)).card * ∏ i ∈ Ico 1 (k/p+1), i :=
    Nat.mul_pos (pow_pos hp _) (prod_pos fun i hi => (mem_Ico.mp hi).1)
  apply Nat.mul_left_cancel hd
  have hm := prodFormula (p*d) k
  have hz := extract (k := k) hp 0
  simp only [mul_zero, zero_add] at hz
  rw [← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i) (fun i => i),
      ← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i) (fun i => p*d+i),
      hz, extract hp d, ← prodFormula d (k/p)] at hm
  convert hm using 1 <;> ring


private lemma stripA {p n : ℕ} (hp : 0 < p) (hn : 0 < n) :
    a (p*n) * (∏ i ∈ Ico 1 (p*n) with ¬p ∣ i, i) =
      a n * ∏ i ∈ Ico 1 (p*n) with ¬p ∣ i, (3*(p*n)+i) := by
  have hdiv : (p*n-1)/p = n-1 := by
    apply Nat.div_eq_of_lt_le
    · rw [mul_comm, Nat.mul_sub, mul_one]
      have := Nat.mul_pos hp hn
      omega
    · rw [Nat.sub_add_cancel hn, mul_comm n p]
      have := Nat.mul_pos hp hn
      omega
  have hpos := Nat.mul_pos hp hn
  have ht := strip hp (3*n) (p*n-1)
  rw [hdiv, Nat.sub_add_cancel hpos, show p*(3*n) = 3*(p*n) by ring,
      show 3*(p*n)+(p*n-1) = 4*(p*n)-1 by omega, show 3*n+(n-1)=4*n-1 by omega] at ht
  rw [chooseForm hpos, chooseForm hn]
  exact ht

private lemma reverseProd {p m : ℕ} (hm : p ∣ m) (f : ℕ → ℕ) :
    (∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), f (m-i)) = ∏ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), f i := by
  have mem : ∀ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), m-i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)) := by
    intro i hi
    obtain ⟨hi, hn⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := mem_Ico.mp hi
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega), mt (Nat.dvd_sub_iff_right h2.le hm).mp hn⟩
  have inv : ∀ i ∈ ((Ico 1 m).filter (fun i => ¬p ∣ i)), m-(m-i)=i :=
    fun i hi => Nat.sub_sub_self (mem_Ico.mp (mem_filter.mp hi).1).2.le
  exact prod_bij' (fun i _ => m-i) (fun i _ => m-i) mem mem inv inv (fun _ _ => rfl)

theorem pairedCube {p m d : ℕ} (hp : p.Prime) (hm : p ∣ m) (hpos : 0 < m)
    (h3 : Nat.Coprime m 3) (hd : d ∣ m) (ho : Nat.Coprime d 2)
    (hV : Nat.Coprime d (∏ i ∈ Ico 1 m with ¬p ∣ i, i)) :
    (∏ i ∈ Ico 1 m with ¬p ∣ i, (3*m+i))^2 ≡
      (∏ i ∈ Ico 1 m with ¬p ∣ i, i)^2 [MOD d^3] := by
  let S := (Ico 1 m).filter fun i => ¬ p ∣ i
  let f := fun i => i*(m-i)
  let V := ∏ i ∈ S, i
  have hbase : (∏ i ∈ S, f i) = V^2 := by
    unfold f
    rw [prod_mul_distrib, reverseProd hm (fun i => i), sq]
  have hc : Nat.Coprime (d^3) (∏ i ∈ S, f i) := by
    rw [hbase]
    exact (hV.pow_right 2).pow_left 3
  obtain ⟨hperm, hscale⟩ := permutation hp hm hpos h3
  have hsh := Nat.ModEq.cancel_right_of_coprime hc
    ((invariant m S f (fun i => 3*i % m) hperm hscale).of_dvd (pow_dvd_pow_of_dvd hd 3))
  have hl := (linearize m S f).of_dvd (pow_dvd_pow_of_dvd hd 3)
  have hu := (hsh.add_right (8 * ∏ i ∈ S, f i)).trans hl
  have hb : (∏ i ∈ S, (f i + 12*m^2)) ≡ (∏ i ∈ S, f i) [MOD d^3] := by
    have h8 : Nat.Coprime (d^3) 8 := (ho.pow_left 3).pow_right 3
    apply Nat.ModEq.cancel_left_of_coprime h8
    apply Nat.ModEq.add_left_cancel' (∏ i ∈ S, (f i + 12*m^2))
    convert hu.symm using 1
    ring
  have hpairs : (∏ i ∈ S, (3*m+i))^2 = ∏ i ∈ S, (f i + 12*m^2) := by
    rw [sq]
    conv_lhs => rhs; rw [← reverseProd hm (fun i => 3*m+i)]
    rw [← prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    have he : i + (m-i) = m := Nat.add_sub_of_le (mem_Ico.mp (mem_filter.mp hi).1).2.le
    unfold f
    nlinarith [congrArg (fun j => m*j) he]
  rw [← hpairs, hbase] at hb
  exact hb

theorem descent : ∀ p n e : ℕ, p.Prime → 3 ≤ p → 0 < n →
    Nat.Coprime (p*n) 3 → p^e ∣ p*n → a (p*n) ≡ a n [MOD (p^e)^3] := by
  intro p n e hp hp3 hn h3 hd
  let m := p*n
  have hm : p ∣ m := dvd_mul_right _ _
  let U := ∏ i ∈ Ico 1 m with ¬p ∣ i, (3*m+i)
  let V := ∏ i ∈ Ico 1 m with ¬p ∣ i, i
  have hV : Nat.Coprime p V := Nat.Coprime.prod_right fun i hi =>
    hp.coprime_iff_not_dvd.mpr (mem_filter.mp hi).2
  have ho : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have hu : U ≡ V [MOD p] := by
    apply Nat.ModEq.prod
    intro i _
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hm 3)).add_right i
  have hc : Nat.Coprime p (U+V) := by
    apply hp.coprime_iff_not_dvd.mpr
    rw [(hu.add_right V).dvd_iff (dvd_refl p), ← two_mul, hp.dvd_mul]
    exact not_or.mpr ⟨hp.coprime_iff_not_dvd.mp ho, hp.coprime_iff_not_dvd.mp hV⟩
  have hs : U^2 ≡ V^2 [MOD (p^e)^3] := pairedCube hp hm (Nat.mul_pos hp.pos hn)
    h3 hd (ho.pow_left e) (hV.pow_left e)
  have he : U ≡ V [MOD (p^e)^3] := by
    apply Nat.ModEq.cancel_left_of_coprime ((hc.pow_left e).pow_left 3)
    rw [show (U+V)*U = U^2+U*V by ring, show (U+V)*V = V^2+U*V by ring]
    exact hs.add_right _
  apply Nat.ModEq.cancel_right_of_coprime ((hV.pow_left e).pow_left 3)
  change a (p*n) * (∏ i ∈ Ico 1 (p*n) with ¬p ∣ i, i) ≡ a n * V [MOD (p^e)^3]
  rw [stripA hp.pos hn]
  exact he.mul_left _

end CubicDescent

theorem OMA.solution : OMA.R_oeis_a224274_R1_H2_R1_H1_R1_H2_R2_H1_R1.H1 := CubicDescent.descent
