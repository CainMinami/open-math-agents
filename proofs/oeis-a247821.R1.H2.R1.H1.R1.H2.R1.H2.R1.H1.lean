import OMAReductions.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction Finset OMA.R_oeis_a247821_R1

/- Length argument adapted from the ancestor R1.H2.R1. -/
private def G (r n : ℕ) : ℕ := ∑ i ∈ Finset.range n, r ^ i

private theorem G_succ (r n : ℕ) : G r (n + 1) = G r n + r ^ n :=
  Finset.sum_range_succ (fun i => r ^ i) n

private theorem G_ge (r : ℕ) (hr : 0 < r) (n : ℕ) : n ≤ G r n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [G_succ]
    have h : 0 < r ^ n := pow_pos hr n
    omega

private theorem G_mul (r a b : ℕ) : G r (a * b) = G r a * G (r ^ a) b := by
  induction b with
  | zero => simp [G]
  | succ b ih =>
    rw [Nat.mul_succ, G, Finset.sum_range_add, G_succ]
    have hf : (∑ i ∈ Finset.range a, r ^ (a * b + i)) = (r ^ a) ^ b * G r a := by
      unfold G
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [pow_add, pow_mul]
    change G r (a * b) + (∑ i ∈ Finset.range a, r ^ (a * b + i)) =
      G r a * (G (r ^ a) b + (r ^ a) ^ b)
    rw [hf, ih]
    ring

private theorem length_prime {r n : ℕ} (hr : 1 < r) (hn : 2 ≤ n)
    (hp : (G r n).Prime) : n.Prime := by
  by_contra hnp
  obtain ⟨a, hd, hne, hlt⟩ := Nat.exists_dvd_of_not_prime hn hnp
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos hd (by omega)
  have ha : 2 ≤ a := by omega
  have hal : a ≤ n := Nat.le_of_dvd (by omega) hd
  let b := n / a
  have hab : a * b = n := Nat.mul_div_cancel' hd
  have hb : 2 ≤ b := by
    by_contra! h
    have hh := Nat.mul_le_mul_left a (show b ≤ 1 by omega)
    rw [hab, mul_one] at hh
    omega
  rw [← hab, G_mul, Nat.prime_mul_iff] at hp
  have l := G_ge r (by omega) a
  have u := G_ge (r ^ a) (pow_pos (by omega) _) b
  rcases hp with ⟨_, he⟩ | ⟨_, he⟩ <;> omega


private lemma split_square {x y r : ℕ} (h : x*y = r^2)
    (hp : r.Prime) (hx : x ≠ 1) (hy : y ≠ 1) : x = r ∧ y = r := by
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow hp).mp (show x ∣ r^2 from ⟨y, h.symm⟩)
  interval_cases i
  · exact False.elim (hx (by simpa using e))
  · rw [pow_one] at e
    rw [e, pow_two] at h
    exact ⟨e, Nat.eq_of_mul_eq_mul_left hp.pos h⟩
  · rw [e] at h
    have h' : y = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using h)
    exact False.elim (hy h')

private lemma base_odd {p m : ℕ} (hp : p.Prime) (hd : p ∣ m) (ho : Odd m) : Odd p := by
  rcases hp.eq_two_or_odd' with rfl | h
  · have := Nat.odd_iff.mp ho
    omega
  exact h

private lemma rep_length {p a r : ℕ} (hp : p.Prime) (hpo : Odd p) (ha : 0 < a)
    (hr : r.Prime) (he : sigma 1 (p^a) = r) :
    (a+1).Prime ∧ Odd (a+1) ∧ (∑ i ∈ range (a+1), p^i) = r := by
  have hsp : (sigma 1 (p^a)).Prime := he.symm ▸ hr
  have hev := even_exp p a hp hpo hsp
  rw [sigma_one_apply_prime_pow hp] at he hsp
  refine ⟨length_prime hp.one_lt (by omega) hsp, ?_, he⟩
  have := Nat.even_iff.mp hev
  rw [Nat.odd_iff]
  omega

theorem OMA.solution : OMA.R_oeis_a247821_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro m r ho hm hn hr hs
  let p := m.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ m := Nat.minFac_dvd m
  obtain ⟨u,t,hpt,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : m ≠ 0) p hp.one_lt.ne'
  have hu : 0 < u := by
    by_contra! e
    rw [show u = 0 by omega, pow_zero, one_mul] at he
    exact hpt (he ▸ hd)
  have ht : t ≠ 1 := by
    intro e
    rw [e,mul_one] at he
    exact hn ((isPrimePow_nat_iff m).mpr ⟨p,u,hp,hu,he.symm⟩)
  have hc := Nat.Coprime.pow_left u ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  rw [he, isMultiplicative_sigma.map_mul_of_coprime hc] at hs
  obtain ⟨h₁,h₂⟩ := split_square hs hr
    (by rw [Ne, sigma_eq_one_iff]; exact (Nat.one_lt_pow hu.ne' hp.one_lt).ne')
    (by rw [Ne, sigma_eq_one_iff]; exact ht)
  obtain ⟨q,v,hq,hv,eq⟩ := sigma_prime_pow t (h₂.symm ▸ hr)
  have hqt : q ∣ t := by rw [eq]; exact dvd_pow_self _ hv.ne'
  have hqm := dvd_trans hqt (show t ∣ m from ⟨_, he.trans (mul_comm _ _)⟩)
  have hpq : p < q := lt_of_le_of_ne (Nat.minFac_le_of_dvd hq.two_le hqm)
    (fun h => hpt (h.symm ▸ hqt))
  have op := base_odd hp hd ho
  have oq := base_odd hq hqm ho
  rw [eq] at h₂
  obtain ⟨au,ou,eu⟩ := rep_length hp op hu hr h₁
  obtain ⟨bv,ov,ev⟩ := rep_length hq oq hv hr h₂
  refine ⟨p,q,u+1,v+1,hp,hq,op,oq,hpq,au,bv,ou,ov,?_,eu,ev⟩
  by_contra! hle
  have lt : (∑ i ∈ range (u+1), p^i) < ∑ i ∈ range (u+1), q^i := by
    apply sum_lt_sum (fun i _ => Nat.pow_le_pow_left hpq.le i)
    exact ⟨1,mem_range.mpr (by omega),by simpa using hpq⟩
  have le : (∑ i ∈ range (u+1), q^i) ≤ ∑ i ∈ range (v+1), q^i :=
    sum_le_sum_of_subset (range_mono hle)
  exact (lt_irrefl r) (by simpa [eu,ev] using lt.trans_le le)
