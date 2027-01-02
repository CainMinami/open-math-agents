import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1

/-!
A semiprime count with no enumerated prime list. Adapted from the
row_next and pair_next arguments by @para1lel in
proofs/OeisA238902.conjecture_1.R1.H1.R2.H3.lean.
-/
namespace OuterCount
open Finset
open scoped Nat.Prime

private def ps := (Icc 21000 127000).filter Nat.Prime
private def row (x p : ℕ) := Nat.count Nat.Prime (x/p+1) - Nat.count Nat.Prime p
private def pairs (x : ℕ) := ∑ p ∈ ps, row x p
private abbrev rough (x : ℕ) := 21000 ≤ x.minFac

private lemma row_next {x p : ℕ} (hpr : p.Prime) :
    row (x+1) p = row x p +
      if x.succ.minFac = p ∧ Nat.Prime (x.succ / p) ∧ p ≤ x.succ / p
        then 1 else 0 := by
  have hpos := hpr.pos
  have hl := hpr.two_le
  unfold row
  by_cases hd : p ∣ x+1
  · let q := (x+1) / p
    have hmul : q * p = x+1 := Nat.div_mul_cancel hd
    have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hpos
    have hprev : x / p + 1 = q := by
      have h1 := (Nat.div_lt_iff_lt_mul hpos).mpr (show x < q*p by omega)
      have h2 : (q-1)*p ≤ x := by rw [Nat.sub_mul,one_mul]; omega
      have := (Nat.le_div_iff_mul_le hpos).mpr h2
      omega
    change Nat.count Nat.Prime (q+1) - _ = _ + if (x+1).minFac = p ∧ Nat.Prime q ∧ p ≤ q then 1 else 0
    rw [hprev, Nat.count_succ]
    by_cases hb : p ≤ q
    · have hle := Nat.count_monotone Nat.Prime hb
      by_cases hprime : Nat.Prime q
      · have he : (x+1).minFac = p := by
          have hmin := Nat.minFac_le_of_dvd hpr.one_lt hd
          have h0 := Nat.minFac_prime (show x+1 ≠ 1 by nlinarith)
          have h1 := Nat.minFac_dvd (x+1)
          rw [←hmul] at h1
          rw [←hmul] at hmin h0 ⊢
          rcases h0.dvd_mul.mp h1 with h|h
          · exact le_antisymm hmin (hb.trans ((hprime.eq_one_or_self_of_dvd _ h).resolve_left h0.ne_one).symm.le)
          · exact (hpr.eq_one_or_self_of_dvd _ h).resolve_left h0.ne_one
        rw [if_pos hprime,if_pos ⟨he,hprime,hb⟩]; omega
      · simp [hprime]
    · have hle := Nat.count_monotone Nat.Prime (Nat.lt_of_not_ge hb)
      rw [Nat.count_succ] at hle
      rw [if_neg (fun h : (x+1).minFac = p ∧ Nat.Prime q ∧ p ≤ q => hb h.2.2)]
      omega
  · have hq : (x+1) / p = x / p := by
      have hq1 := Nat.div_mul_le_self (x+1) (p)
      have hq2 : (x+1) / p * p ≠ x+1 := fun e => hd ⟨(x+1)/p, by rw [Nat.mul_comm, e]⟩
      exact le_antisymm ((Nat.le_div_iff_mul_le hpos).mpr (by omega)) (Nat.div_le_div_right (by omega))
    rw [if_neg (fun h : x.succ.minFac = p ∧ Nat.Prime (x.succ / p) ∧ p ≤ x.succ / p => hd (h.1 ▸ Nat.minFac_dvd (x+1))),hq,add_zero]

private lemma pair_next {n : ℕ} (hn : 21000 ≤ n) (hu : n ≤ 16100000000) :
    pairs n + Nat.count Nat.Prime (n+1) =
    pairs (n-1) + Nat.count Nat.Prime n + if rough n then 1 else 0 := by
  let E := fun i => if n.minFac = i ∧ Nat.Prime (n/i) ∧ i ≤ n/i then 1 else (0 : ℕ)
  have add : pairs n = pairs (n-1) + ∑ i ∈ ps, E i := by
    unfold pairs
    rw [← sum_add_distrib]
    refine sum_congr rfl (fun i hi => ?_)
    have h := row_next (x:=n-1) (mem_filter.mp hi).2
    dsimp [E]; simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ n by omega)] at h
    exact h
  rw [add,Nat.count_succ]
  by_cases h : Nat.Prime n
  · have h1 : rough n := by unfold rough; rw [h.minFac_eq]; omega
    have hz : ∑ i ∈ ps, E i = 0 := by
      apply sum_eq_zero
      intro i hi
      by_cases e : n = i
      · subst i
        simp [E, Nat.div_self h.pos, Nat.not_prime_one]
      · simp [E,h.minFac_eq,e]
    rw [hz,if_pos h,if_pos h1]; omega
  rw [if_neg h]
  by_cases hs : rough n
  · rw [if_pos hs]
    have p := Nat.minFac_prime (show n ≠ 1 by omega)
    have pl : 21000 ≤ n.minFac := hs
    have psq := Nat.minFac_sq_le_self (show 0 < n by omega) h
    have hi : n.minFac ∈ ps := mem_filter.mpr ⟨mem_Icc.mpr ⟨pl, by nlinarith⟩,p⟩
    have hq : n.minFac ≤ n / n.minFac := (Nat.le_div_iff_mul_le p.pos).mpr (by rwa [←sq])
    have hq' : Nat.Prime (n / n.minFac) := by
      by_contra hh
      have hd := Nat.minFac_dvd (n / n.minFac)
      have hd' := hd.trans (Nat.div_dvd_of_dvd (Nat.minFac_dvd n))
      have hp' := (Nat.minFac_prime (show n / n.minFac ≠ 1 by omega)).two_le
      have hf := Nat.minFac_le_of_dvd hp' hd'
      have hh' := Nat.minFac_sq_le_self (show 0 < n / n.minFac by omega) hh
      have le : 21000*21000 ≤ n / n.minFac := by nlinarith
      have := Nat.mul_le_mul le pl
      rw [Nat.div_mul_cancel (Nat.minFac_dvd n)] at this
      omega

    have ho : ∑ j ∈ ps, E j = 1 := by
      rw [sum_eq_single_of_mem n.minFac hi]
      · simp [E,hq',hq]
      intro j _ hj
      simp [E,Ne.symm hj]
    rw [ho]; omega
  · have hz : ∑ i ∈ ps, E i = 0 := by
      apply sum_eq_zero
      intro i hi
      have hi' := (mem_Icc.mp (mem_filter.mp hi).1).1
      unfold rough at hs
      simp [E, show n.minFac ≠ i by omega]
    rw [hz,if_neg hs]; omega

private lemma init : pairs 20999 = 0 := by
  apply sum_eq_zero
  intro i hi
  have h := (mem_Icc.mp (mem_filter.mp hi).1).1
  unfold row
  exact Nat.sub_eq_zero_of_le (Nat.count_monotone Nat.Prime (by rw [Nat.div_eq_of_lt (by omega)]; omega))

private lemma fromBase (b x : ℕ) (hb : b ≥ 20999) (hzero : pairs b = 0)
    (hl : b ≤ x) (hu : x ≤ 16100000000) :
    Nat.count Nat.Prime (x+1) + pairs x + Nat.count rough (b+1) =
    Nat.count Nat.Prime (b+1) + Nat.count rough (x+1) := by
  induction x,hl using Nat.le_induction with
  | base => rw [hzero,Nat.add_zero]
  | succ x hx ih =>
    have h := pair_next (n:=x+1) (by omega) hu
    have t := ih (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [Nat.count_succ rough (x+1)]
    omega

theorem formula (x : ℕ) (hl : 20999 ≤ x) (hu : x ≤ 16100000000) :
    π x + (∑ p ∈ (Icc 21000 127000).filter Nat.Prime, (π (x/p) - π (p-1))) +
      Nat.count (fun n : ℕ => 21000 ≤ n.minFac) 21000 =
    π 20999 + Nat.count (fun n : ℕ => 21000 ≤ n.minFac) (x+1) := by
  have eq : (∑ p ∈ (Icc 21000 127000).filter Nat.Prime, (π (x/p) - π (p-1))) = pairs x := by
    apply sum_congr rfl
    intro i hi
    have h := (mem_Icc.mp (mem_filter.mp hi).1).1
    change Nat.count Nat.Prime (x/i+1) - Nat.count Nat.Prime (i-1+1) = row x i
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rfl
  rw [eq]
  have h := fromBase 20999 x le_rfl init hl hu
  rw [show (20999:ℕ)+1 = 21000 by decide] at h
  exact h
end OuterCount

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1.H1 := by
  exact OuterCount.formula
