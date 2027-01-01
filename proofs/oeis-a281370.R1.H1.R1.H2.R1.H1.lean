import OMAReductions.R_oeis_a281370_R1_H1_R1_H2_R1

namespace Frontier281370
open OMA.S_oeis_a281370

-- The foundational lemmas below are from the parent reduction by @justinehler.
private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 := (rad_pos n).ne'

private lemma prime_dvd_rad_iff_mem {p n : ℕ} (hp : p.Prime) :
    p ∣ rad n ↔ p ∈ n.primeFactors := by
  unfold rad
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    simpa [heq] using hq
  · intro h
    exact Finset.dvd_prod_of_mem _ h

private lemma prime_dvd_rad_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ rad n ↔ p ∣ n := by
  rw [prime_dvd_rad_iff_mem hp, Nat.mem_primeFactors]
  exact ⟨fun h => h.2.1, fun h => ⟨hp, h, hn⟩⟩

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) := by
  intro x hx
  by_contra hxu
  have hx1 : x ≠ 1 := fun h => hxu (by simp [h])
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
  have hp2 : p * p ∣ a * b := (mul_dvd_mul hpx hpx).trans hx
  have hpab : p ∣ a * b := dvd_of_mul_left_dvd hp2
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · have hpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hcop_pb : Nat.Coprime (p * p) b :=
      (hp.coprime_iff_not_dvd.mpr hpb).mul_left (hp.coprime_iff_not_dvd.mpr hpb)
    have hp2a : p * p ∣ a := hcop_pb.dvd_of_dvd_mul_right hp2
    exact hp.prime.not_isUnit (ha p hp2a)
  · have hpa : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hcop_pa : Nat.Coprime (p * p) a :=
      (hp.coprime_iff_not_dvd.mpr hpa).mul_left (hp.coprime_iff_not_dvd.mpr hpa)
    have hp2b : p * p ∣ b := hcop_pa.dvd_of_dvd_mul_left hp2
    exact hp.prime.not_isUnit (hb p hp2b)

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hap : a.Prime := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hndvd : ¬ a ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, haq⟩ := (hap.prime.dvd_finsetProd_iff id).mp hdvd
        have heq : a = q := (Nat.prime_dvd_prime_iff_eq hap (hs' q hqs)).mp haq
        exact ha (heq ▸ hqs)
      exact squarefree_mul_of_coprime hap.prime.squarefree (ih hs') (hap.coprime_iff_not_dvd.mpr hndvd)

private lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  exact squarefree_prod_primes n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma prod_primes_dvd (s : Finset ℕ) {n : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Prime ∧ p ∣ n := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hndvd : ¬ a ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, haq⟩ := (ha'.1.prime.dvd_finsetProd_iff id).mp hdvd
        have heq : a = q := (Nat.prime_dvd_prime_iff_eq ha'.1 (hs' q hqs).1).mp haq
        exact ha (heq ▸ hqs)
      exact (ha'.1.coprime_iff_not_dvd.mpr hndvd).mul_dvd_of_dvd_of_dvd ha'.2 (ih hs')

private lemma rad_dvd_self (n : ℕ) : rad n ∣ n := by
  unfold rad
  exact prod_primes_dvd n.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

private lemma coprime_div_of_squarefree {a w : ℕ} (ha : Squarefree a) (hw : w ∣ a) :
    Nat.Coprime w (a / w) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpw : p ∣ w := hpg.trans (Nat.gcd_dvd_left w (a / w))
  have hpd : p ∣ a / w := hpg.trans (Nat.gcd_dvd_right w (a / w))
  have hp2 : p * p ∣ a := by
    calc
      p * p ∣ w * (a / w) := mul_dvd_mul hpw hpd
      _ = a := Nat.mul_div_cancel' hw
  exact hp.prime.not_isUnit (ha p hp2)

private lemma exists_list_upper_bound (l : List ℕ) : ∃ B : ℕ, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil =>
      exact ⟨0, by simp⟩
  | cons a tl ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxtl
      · exact le_max_left _ _
      · exact (hB x hxtl).trans (le_max_right _ _)

private lemma next_set_nonempty (l : List ℕ) :
    {k : ℕ | 0 < k ∧
      (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ k ∧
      k ∉ l ∧
      Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) k}.Nonempty := by
  set r0 := rad (l.getD 0 1)
  set r1 := rad (l.getD 1 1)
  set w := Nat.gcd r0 r1
  set m := r0 / w
  have hr0 : 0 < r0 := rad_pos _
  have hw_dvd : w ∣ r0 := Nat.gcd_dvd_left r0 r1
  have hw_pos : 0 < w := Nat.gcd_pos_of_pos_left r1 hr0
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hr0 hw_dvd) hw_pos
  have hcop_wm : Nat.Coprime w m := coprime_div_of_squarefree (rad_squarefree _) hw_dvd
  obtain ⟨B, hB⟩ := exists_list_upper_bound l
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max w B + 1)
  have hwp : w < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left w B)) hp_ge
  have hBp : B < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right w B)) hp_ge
  refine ⟨m * p, Nat.mul_pos hm_pos hp_prime.pos, dvd_mul_right m p, ?_, ?_⟩
  · intro hmem
    have hle : m * p ≤ B := hB (m * p) hmem
    have hple : p ≤ m * p := Nat.le_mul_of_pos_left p hm_pos
    omega
  · have hndvd : ¬ p ∣ w := fun h => by
      have := Nat.le_of_dvd hw_pos h
      omega
    exact hcop_wm.mul_right (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm

private lemma next_spec (l : List ℕ) :
    0 < next l ∧
      (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ next l ∧
      next l ∉ l ∧
      Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) (next l) := by
  exact Nat.sInf_mem (next_set_nonempty l)

private lemma next_le (l : List ℕ) {k : ℕ}
    (hk0 : 0 < k)
    (hkm : (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ k)
    (hkl : k ∉ l)
    (hkw : Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) k) :
    next l ≤ k := by
  exact Nat.sInf_le ⟨hk0, hkm, hkl, hkw⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero =>
      simp [terms]
  | succ k ih =>
      simp [terms, ih]

private lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero =>
      simp [terms]
  | succ k ih =>
      exact List.nodup_cons.mpr ⟨(next_spec (terms k)).2.2.1, ih⟩

private lemma terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero =>
      intro x hx
      simp [terms] at hx
      omega
  | succ k ih =>
      intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact (next_spec (terms k)).1
      · exact ih x hx'

private lemma terms_reverse_getD_le {k k' i : ℕ} (hk : k ≤ k') (hi : i < k + 2) :
    (terms k').reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hlen : (terms (k + d)).reverse.length = k + d + 2 := by
        rw [List.length_reverse, terms_length]
      have hrev : (terms (k + d + 1)).reverse =
          (terms (k + d)).reverse ++ [next (terms (k + d))] := by
        simp [terms]
      have hadd : k + (d + 1) = k + d + 1 := by omega
      rw [hadd, hrev, List.getD_append _ _ _ _ (by omega), ih]

private lemma t_eq_terms_reverse_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k + 2) :
    t n = (terms k).reverse.getD (n - 1) 0 := by
  unfold t
  rcases le_total n k with hle | hle
  · exact (terms_reverse_getD_le hle (by omega)).symm
  · exact terms_reverse_getD_le hle (by omega)

private lemma t_one : t 1 = 1 := by
  rw [t_eq_terms_reverse_getD (k := 0) (by omega) (by omega)]
  simp [terms]

private lemma t_two : t 2 = 2 := by
  rw [t_eq_terms_reverse_getD (k := 0) (by omega) (by omega)]
  simp [terms]

private lemma t_add_three (k : ℕ) : t (k + 3) = next (terms k) := by
  rw [t_eq_terms_reverse_getD (k := k + 1) (by omega) (by omega)]
  have hlen : (terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  have hrev : (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
    simp [terms]
  rw [hrev, List.getD_append_right _ _ _ _ (by omega)]
  have hsub : k + 3 - 1 - (terms k).reverse.length = 0 := by omega
  rw [hsub]
  rfl

private lemma terms_getD_zero (k : ℕ) : (terms k).getD 0 1 = t (k + 2) := by
  cases k with
  | zero =>
      simpa [terms] using t_two.symm
  | succ k =>
      simpa [terms] using (t_add_three k).symm

private lemma terms_getD_one (k : ℕ) : (terms k).getD 1 1 = t (k + 1) := by
  cases k with
  | zero =>
      simpa [terms] using t_one.symm
  | succ k =>
      simpa [terms] using terms_getD_zero k

private lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ t i = x := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  have hlen : (terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [t_eq_terms_reverse_getD (k := k) (by omega) (by omega)]
    simpa [Nat.add_sub_cancel] using (List.getD_eq_getElem (terms k).reverse 0 hj)
  · rintro ⟨i, hi1, hi2, rfl⟩
    refine ⟨i - 1, by omega, ?_⟩
    rw [t_eq_terms_reverse_getD (k := k) hi1 hi2]
    exact (List.getD_eq_getElem (terms k).reverse 0 (by omega)).symm

private lemma t_pos {n : ℕ} (hn : 1 ≤ n) : 0 < t n := by
  exact terms_pos n (t n) (mem_terms_iff.mpr ⟨n, hn, by omega, rfl⟩)

private lemma t_ne_zero {n : ℕ} (hn : 1 ≤ n) : t n ≠ 0 := (t_pos hn).ne'

private lemma t_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (heq : t i = t j) : i = j := by
  set k := max i j
  have hlen : (terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  have hi_lt : i - 1 < (terms k).reverse.length := by omega
  have hj_lt : j - 1 < (terms k).reverse.length := by omega
  have hget : (terms k).reverse[i - 1]'hi_lt = (terms k).reverse[j - 1]'hj_lt := by
    rw [← List.getD_eq_getElem _ 0 hi_lt, ← List.getD_eq_getElem _ 0 hj_lt,
      ← t_eq_terms_reverse_getD hi (by omega), ← t_eq_terms_reverse_getD hj (by omega)]
    exact heq
  have hnodup : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  have hsub : i - 1 = j - 1 := hnodup.getElem_inj_iff.mp hget
  omega

private lemma t_eventually_gt (B : ℕ) : ∃ N : ℕ, 3 ≤ N ∧ ∀ m : ℕ, N ≤ m → B < t m := by
  induction B with
  | zero =>
      exact ⟨3, le_rfl, fun m hm => t_pos (by omega)⟩
  | succ B ih =>
      obtain ⟨N, hN3, hNgt⟩ := ih
      by_cases hex : ∃ m0 : ℕ, 1 ≤ m0 ∧ t m0 = B + 1
      · obtain ⟨m0, hm0, htm0⟩ := hex
        refine ⟨max N (m0 + 1), le_trans hN3 (le_max_left _ _), ?_⟩
        intro m hm
        have hBm : B < t m := hNgt m (le_trans (le_max_left _ _) hm)
        have hne : t m ≠ B + 1 := by
          intro hEq
          have := t_inj (by omega) hm0 (hEq.trans htm0.symm)
          have : m0 + 1 ≤ m := le_trans (le_max_right _ _) hm
          omega
        omega
      · refine ⟨N, hN3, ?_⟩
        intro m hm
        have hBm : B < t m := hNgt m hm
        have hne : t m ≠ B + 1 := fun hEq => hex ⟨m, by omega, hEq⟩
        omega


lemma forced_two {n r p : ℕ} (hx : next (terms n) = 2^r)
    (hp : p.Prime) (hlt : p < 2^r) (hf : ∀ v ∈ terms n, ¬ p ∣ v) :
    2 ∣ t (n+2) := by
  let u := rad ((terms n).getD 0 1)
  let w := Nat.gcd u (rad ((terms n).getD 1 1))
  let m := u / w
  have hu : u ∣ t (n+2) := by
    unfold u
    rw [terms_getD_zero]
    exact rad_dvd_self _
  have hm : m ∣ 2^r := hx ▸ (next_spec (terms n)).2.1
  have hm1 : m ≠ 1 := by
    intro he
    have ht : t (n+2) ∈ terms n := mem_terms_iff.mpr ⟨n+2, by omega, le_rfl, rfl⟩
    have hw : w.Coprime p := (hp.coprime_iff_not_dvd.mpr (fun h =>
      hf _ ht (h.trans ((Nat.gcd_dvd_left _ _).trans hu)))).symm
    have hl := next_le (terms n) hp.pos (show m ∣ p by rw [he]; exact one_dvd _)
      (fun h => hf _ h (dvd_refl p)) hw
    omega
  obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hm1
  have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow (hqm.trans hm))
  subst q
  exact hqm.trans ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hu)

lemma after_power {n r p : ℕ} (hx : next (terms n) = 2^r)
    (hp : p.Prime) (hlt : p < 2^r) (hf : ∀ v ∈ terms n, ¬ p ∣ v) :
    ∀ y : ℕ, Odd y → y ∉ terms (n+1) → t (n+4) ≤ y := by
  have he := forced_two hx hp hlt hf
  have hd : 2 ∣ rad (t (n+2)) :=
    (prime_dvd_rad_iff Nat.prime_two (t_ne_zero (by omega))).mpr he
  have hr : r ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hlt
    have := hp.two_le
    omega
  have hrad : rad (2^r) = 2 := by
    have hm : (2^r : ℕ).primeFactors = {2} := by
      ext q
      rw [Nat.mem_primeFactors,Finset.mem_singleton]
      constructor
      · rintro ⟨hq,hq2,_⟩
        exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hq2)
      · rintro rfl
        exact ⟨Nat.prime_two,dvd_pow_self _ hr,by positivity⟩
    simp [rad,hm]
  have hw : Nat.gcd (rad ((terms (n+1)).getD 0 1)) (rad ((terms (n+1)).getD 1 1)) = 2 := by
    rw [terms_getD_zero,terms_getD_one,t_add_three,hx,hrad,Nat.gcd_eq_left hd]
  intro y hy hmem
  change t (n+1+3) ≤ y
  rw [t_add_three]
  apply next_le _ (Odd.pos hy) _ hmem
  · rw [hw]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr hy.not_two_dvd_nat
  · rw [hw,terms_getD_zero,t_add_three,hx,hrad]
    simp

theorem property :
    ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∀ r p : ℕ, next (terms n) = 2^r →
      p.Prime → p < 2^r → (∀ v ∈ terms n, ¬ p ∣ v) →
      ∀ y : ℕ, y ≤ B → Odd y → ∃ m : ℕ, 1 ≤ m ∧ m ≤ n+3 ∧ t m = y := by
  intro B
  obtain ⟨N,_,hlarge⟩ := t_eventually_gt B
  refine ⟨N,?_⟩
  intro n hn r p hx hp hlt hf y hy hodd
  apply (mem_terms_iff (k:=n+1)).mp
  by_contra hmiss
  exact (hlarge (n+4) (by omega)).not_ge ((after_power hx hp hlt hf y hodd hmiss).trans hy)

end Frontier281370

theorem OMA.solution : OMA.R_oeis_a281370_R1_H1_R1_H2_R1.H1 :=
  Frontier281370.property

