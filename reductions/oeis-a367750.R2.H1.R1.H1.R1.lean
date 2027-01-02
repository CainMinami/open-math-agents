import OMAReductions.R_oeis_a367750_R2_H1_R1

-- Credit: @djinyus
-- Source: https://oeis.org/A367750
-- Uses the R2 recurrence and @winsid96's novelty lemmas in R2.H1.R1.
/-!
A prime q needs both preceding terms to cover every prime below q.
Each term can contribute just one exceptional prime beyond a cofactor
at most linear in its index, even in the forced product case.
In the opposite direction it suffices to control the arrival times
of powers of r alone, as each such power certifies coverage below it.
-/

namespace OMA.R_oeis_a367750_R2_H1_R1_H1_R1
open OMA.S_oeis_a367750 Finset
open OMA.R_oeis_a367750_R2
open OMA.R_oeis_a367750_R2_H1_R1 (prime_novel novel_large)

private lemma small_cofactor (k : ℕ) {z : ℕ} (hz : z.Prime) :
    ∃ m : ℕ, 0 < m ∧ m ≤ k+3 ∧ lnm (terms k) z = z*m := by
  obtain ⟨pos, ⟨m, hm⟩, _⟩ := least_novel_spec (terms k) hz.pos
  refine ⟨m, Nat.pos_of_ne_zero (by rintro rfl; simp [hm] at pos), ?_, hm⟩
  by_contra! h
  have hc : (Icc 1 (k+3)).card ≤ (terms k).toFinset.card := by
    apply card_le_card_of_injOn (fun i => z*i)
    · intro i hi
      obtain ⟨lo,up⟩ := mem_Icc.mp hi
      apply List.mem_toFinset.mpr
      exact least_novel_prior _ (Nat.mul_pos hz.pos lo) (dvd_mul_right _ _)
        (hm.symm ▸ Nat.mul_lt_mul_of_pos_left (up.trans_lt h) hz.pos)
    · intro i _ j _ e
      exact Nat.eq_of_mul_eq_mul_left hz.pos e
  have ht := hc.trans (List.toFinset_card_le _)
  rw [length_terms, Nat.card_Icc] at ht
  omega

private lemma support (k : ℕ) :
    ∃ z m : ℕ, z.Prime ∧ 0 < m ∧ m ≤ k+3 ∧
      ∀ p : ℕ, p.Prime → p ∣ a (k+3) → p = z ∨ p ∣ m := by
  rcases classify k with ⟨z,hz,eq⟩ | ⟨_,hz,_,he,hf⟩
  · obtain ⟨m,hm,hu,hl⟩ := small_cofactor k hz
    refine ⟨z,m,hz,hm,hu,?_⟩
    rw [eq,hl]
    intro p hp hd
    exact (hp.dvd_mul.mp hd).imp_left (Nat.prime_dvd_prime_iff_eq hp hz).mp
  · obtain ⟨m,hm,hu,hl⟩ := small_cofactor (k-1) hz
    refine ⟨_,m,hz,hm,by omega,?_⟩
    rw [hf,he,hl,← mul_assoc,← sq]
    intro p hp hd
    exact (hp.dvd_mul.mp hd).imp_left
      (fun h => (Nat.prime_dvd_prime_iff_eq hp hz).mp (hp.dvd_of_dvd_pow h))

private lemma compress (k q : ℕ) (hq : 0 < q) :
    ∃ b : ℕ, 0 < b ∧ b ≤ q*(k+3) ∧
      ∀ p : ℕ, p.Prime → p < q → p ∣ a (k+3) → p ∣ b := by
  obtain ⟨z,m,hz,hm,hu,hs⟩ := support k
  refine ⟨min z q * m, Nat.mul_pos (lt_min hz.pos hq) hm,
    Nat.mul_le_mul (min_le_right _ _) hu, ?_⟩
  intro p hp lt hd
  rcases hs p hp hd with rfl | h
  · rw [min_eq_left lt.le]
    exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_right h _

private lemma prior_divides {k : ℕ} (hq : (a (k+3)).Prime)
    {p : ℕ} (hp : p.Prime) (lt : p < a (k+3)) :
    p ∣ a (k+1) * a (k+2) := by
  have hj : ¬ (a (k+2)).Prime := (prime_guard (k+1) hq).1
  have hi : ¬ (a (k+1)).Prime := by
    intro hi
    have e := recurrence k
    by_cases h : a (k+1) ∣ a (k+2)
    · simp [hi,hj,h] at e
      rw [e] at hq
      exact forced_composite hi (a_pos (by omega)) h hq
    · simp [hi,hj,h] at e
      rw [e] at hq
      exact lnm_composite hi (mem_terms_iff.mpr ⟨k+1,by omega,by omega,rfl⟩) hq
  let z := sInf {u : ℕ | u.Prime ∧ ¬ u ∣ a (k+1) * a (k+2)}
  have hz : z.Prime := (fresh_prime_spec (a_pos (j := k+1) (by omega))
    (a_pos (j := k+2) (by omega))).1
  have eq : a (k+3) = lnm (terms k) z := by rw [recurrence]; simp [hi,hj,z]
  have zd : z ∣ a (k+3) := eq.symm ▸ (least_novel_spec (terms k) hz.pos).2.1
  have ze := (Nat.prime_dvd_prime_iff_eq hz hq).mp zd
  by_contra miss
  have le : z ≤ p := Nat.sInf_le (show p ∈ {u : ℕ | u.Prime ∧
      ¬ u ∣ a (k+1) * a (k+2)} from ⟨hp,miss⟩)
  omega

theorem primorial_bound {k : ℕ} (hk : 2 ≤ k) (hq : (a (k+3)).Prime) :
    primorial (a (k+3) - 1) ≤ (a (k+3))^2 * (k+3)^2 := by
  obtain ⟨u,hu,lu,su⟩ := compress (k-2) _ hq.pos
  obtain ⟨v,hv,lv,sv⟩ := compress (k-1) _ hq.pos
  rw [show k-2+3 = k+1 by omega] at lu su
  rw [show k-1+3 = k+2 by omega] at lv sv
  have sub : (a (k+3)-1).primesLE ⊆ (u*v).primeFactors := by
    intro p h
    obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp h
    have lt : p < a (k+3) := by have := hq.pos; omega
    apply hp.mem_primeFactors _ (Nat.mul_pos hu hv).ne'
    rcases hp.dvd_mul.mp (prior_divides hq hp lt) with d | d
    · exact dvd_mul_of_dvd_left (su p hp lt d) _
    · exact dvd_mul_of_dvd_right (sv p hp lt d) _
  rw [primorial_eq_prod_primesLE]
  have hd := dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
    (Nat.prod_primeFactors_dvd _)
  refine (Nat.le_of_dvd (Nat.mul_pos hu hv) hd).trans ?_
  rw [← mul_pow, sq]
  exact Nat.mul_le_mul (lu.trans (Nat.mul_le_mul_left _ (by omega)))
    (lv.trans (Nat.mul_le_mul_left _ (by omega)))

/-- A power in the history forces all smaller multiples up to a factor r.
The factor r allows for a forced product rather than a novel choice. -/
theorem power_covers {k e r v : ℕ} (hr : r.Prime) (old : r^e ∈ terms k)
    (pos : 0 < v) (dv : r ∣ v) (lt : r*v < r^e) : v ∈ terms k := by
  obtain ⟨j,hj,hjk,eq⟩ := mem_terms_iff.mp old
  have large : 2 < r^e := (hr.two_le.trans (Nat.le_mul_of_pos_right _ pos)).trans_lt lt
  have late : 3 ≤ j := by
    by_contra! h
    interval_cases j <;> norm_num [a,terms] at eq <;> omega
  obtain ⟨t,rfl⟩ : ∃ t, j = t+3 := ⟨j-3,by omega⟩
  have only {z : ℕ} (hz : z.Prime) (d : z ∣ a (t+3)) : z = r := by
    rw [eq] at d
    exact (Nat.prime_dvd_prime_iff_eq hz hr).mp (hz.dvd_of_dvd_pow d)
  rcases classify t with ⟨z,hz,he⟩ | ⟨_,hz,_,he,hf⟩
  · have d : z ∣ a (t+3) := he.symm ▸ (least_novel_spec (terms t) hz.pos).2.1
    have low : v < a (t+3) := eq.symm ▸ (Nat.le_mul_of_pos_left _ hr.pos).trans_lt lt
    rw [he] at low
    exact mem_prior_terms (by omega : t ≤ k)
      (least_novel_prior _ pos (by rwa [only hz d]) low)
  · have z := only hz (by rw [hf]; exact dvd_mul_right _ _)
    have big : v < a (t+2) := by
      rw [← eq, hf, z] at lt
      exact Nat.lt_of_mul_lt_mul_left lt
    rw [he, z] at big
    exact mem_prior_terms (by omega : t-1 ≤ k) (least_novel_prior _ pos dv big)

-- A numerical lower estimate for the primorial, independent of the walk.
def H1 : Prop :=
  ∃ Q : ℕ, ∀ q > Q, 2^q * (q^2)^2 < (primorial (q-1))^2

-- Subexponential arrival time of powers, only at bases with unbounded
-- least novel multiples. No timing assumption on other multiples.
def H2 : Prop :=
  ∀ r : ℕ, r.Prime → (∀ B : ℕ, ∃ n : ℕ, B < lnm (terms n) r) →
    ∀ D : ℕ, ∃ Y : ℕ, ∀ e : ℕ, Y < r^e →
      ∃ t : ℕ, r^e ∈ terms t ∧ (t+3)^D < 2^(r^e)

theorem main : H1 → H2 → OMA.R_oeis_a367750_R2_H1_R1.H1 := by
  rintro ⟨Q,hQ⟩ timing r hr unbounded C
  let A := r*(C+1)
  have ha : 0 < A := Nat.mul_pos hr.pos (by omega)
  obtain ⟨Y,hY⟩ := timing r hr unbounded (4*(A*r))
  obtain ⟨K,hK⟩ := novel_large (max Y Q)
  refine ⟨K+2, ?_⟩
  intro k hk hq dv
  let q := a (k+3)
  have high : max Y Q < q := hK k (by omega) _ hq (prime_novel k hq)
  have hq0 : 0 < q := hq.pos
  have speed : 2^q < (k+3)^4 := by
    have hb : primorial (q-1) ≤ q^2 * (k+3)^2 := primorial_bound (by omega) hq
    have h := (hQ q (by omega)).trans_le (Nat.pow_le_pow_left hb 2)
    rw [mul_pow, mul_comm ((q^2)^2), ← pow_mul (k+3)] at h
    exact Nat.lt_of_mul_lt_mul_right h
  let e := (Nat.log r (A*q)).succ
  have lo : A*q < r^e := Nat.lt_pow_succ_log_self hr.one_lt _
  have up : r^e ≤ q*(A*r) := by
    unfold e
    rw [pow_succ]
    exact (Nat.mul_le_mul_right r (Nat.pow_log_le_self r (Nat.mul_pos ha hq0).ne')).trans
      (le_of_eq (by ring))
  have y : Y < r^e := (show Y < q by omega).trans
    ((Nat.le_mul_of_pos_left _ ha).trans_lt lo)
  obtain ⟨t,old,ht⟩ := hY e y
  have before : t < k := by
    have hh := ht.trans_le ((Nat.pow_le_pow_right (by decide : 0 < 2) up).trans
      (by rw [pow_mul]; exact Nat.pow_le_pow_left speed.le (A*r) :
        2^(q*(A*r)) ≤ ((k+3)^4)^(A*r)))
    rw [← pow_mul] at hh
    by_contra! h
    exact hh.not_ge (Nat.pow_le_pow_left (by omega) _)
  have eq : a (k+4) = lnm (terms (k+1)) q := after_prime (k+1) hq
  have fresh : a (k+4) ∉ terms (k+1) := by
    rw [eq]
    exact (least_novel_spec _ hq0).2.2
  by_contra! low
  have bound : r*a (k+4) < r^e := by
    have h : a (k+4) ≤ (C+1)*q := low.trans (Nat.mul_le_mul_right _ (by omega))
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ h)
    rwa [← mul_assoc]
  exact fresh (mem_prior_terms (by omega : t ≤ k+1)
    (power_covers hr old (a_pos (by omega)) dv bound))

end OMA.R_oeis_a367750_R2_H1_R1_H1_R1
