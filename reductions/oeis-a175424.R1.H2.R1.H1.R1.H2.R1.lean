import OMAReductions.R_oeis_a175424_R1_H2_R1_H1_R1

/-!
It suffices to preclude two successive large smooth exponents with both
digit products indivisible by 625. A zero or four occurrences of 5 ensure
divisibility.
The exceptional cycle of exponents 2 and 3 never terminates.
-/

namespace OMA.R_oeis_a175424_R1_H2_R1_H1_R1_H2_R1


lemma smooth_prod (ds : List ℕ) (hs : ∀ d ∈ ds, d < 10) (hp : 0 < ds.prod) :
  ∀ p : ℕ, p.Prime → p ∣ ds.prod → p ≤ 7 := by
  induction ds with
  | nil =>
    intro p pr hd
    exact (pr.not_dvd_one hd).elim
  | cons d ds ih =>
    rw [List.prod_cons] at hp ⊢
    intro p pr hpd
    rcases pr.dvd_mul.mp hpd with hd | ht
    · have := (Nat.le_of_dvd (Nat.pos_of_mul_pos_right hp) hd).trans_lt (hs d List.mem_cons_self)
      by_contra! hn
      have : p = 8 ∨ p = 9 := by omega
      rcases this with rfl | rfl <;> norm_num at pr
    · exact ih (fun z hz => hs z (List.mem_cons_of_mem d hz))
        (Nat.pos_of_mul_pos_left hp) _ pr ht

-- The residue 09376 supplies a zero in the fourth non-units place.
lemma many_fives {e : ℕ} (he : 0 < e) (hd : 625 ∣ e) :
    (Nat.digits 10 (6^e / 10)).prod = 0 := by
  have hcycle (k : ℕ) : 6^(625*(k+1)) % 100000 = 9376 := by
    induction k with
    | zero => decide +kernel
    | succ k ih =>
      rw [show 625*(k+1+1)=625*(k+1)+625 by omega,pow_add,Nat.mul_mod,ih]
      decide +kernel
  have hr : 6^e%100000=9376 := by
    obtain ⟨k,rfl⟩ := hd
    cases k with
    | zero => omega
    | succ k => exact hcycle k
  have hbig : 100000 ≤ 6^e := (by decide : 100000 ≤ 6^7).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  generalize 6^e = n at hr hbig ⊢
  rw [Nat.digits_def' (by decide : 1 < 10) (show 0 < n/10 by omega),
    Nat.digits_def' (by decide : 1 < 10) (show 0 < n/10/10 by omega),
    Nat.digits_def' (by decide : 1 < 10) (show 0 < n/10/10/10 by omega),
    Nat.digits_def' (by decide : 1 < 10) (show 0 < n/10/10/10/10 by omega)]
  simp [show n/10/10/10/10%10=0 by omega]

def H1 : Prop :=
  ∀ e : ℕ, (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) → e ≤ 10^21 →
    let F := fun t : ℕ => if t = 0 then 0 else (Nat.digits 10 (6^t / 10)).prod
    e = 2 ∨ e = 3 ∨ F e ≤ 1 ∨ F (F e) = 0

def H2 : Prop :=
  ∀ e : ℕ, (∀ p : ℕ, p.Prime → p ∣ e → p ≤ 7) → 10^21 < e → ¬625 ∣ e →
    let u := (Nat.digits 10 (6^e / 10)).prod
    10^21 < u → ¬625 ∣ u → 625 ∣ (Nat.digits 10 (6^u / 10)).prod

theorem main : H1 → H2 → OMA.R_oeis_a175424_R1_H2_R1_H1_R1.H2 := by
  intro finite large e _ he hs F hit
  have loop (x : ℕ) (hx : x = 2 ∨ x = 3) (n : ℕ) :
      F^[n] x = 2 ∨ F^[n] x = 3 := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h <;> rw [h] <;> unfold F <;> decide +kernel
  have miss (x : ℕ) (hx : x = 2 ∨ x = 3) : ¬ ∃ k, F^[k] x ≤ 1 := by
    rintro ⟨k,hk⟩
    have := loop x hx k
    omega
  have kill (x : ℕ) (hx : 625 ∣ x) : F x = 0 := by
    by_cases hz : x = 0
    · simp [F,hz]
    · simp only [F, if_neg hz, many_fives (by omega : 0 < x) hx]
  by_cases low : e ≤ 10^21
  · rcases finite e hs low with h | h | h | h
    · exact (miss e (.inl h) hit).elim
    · exact (miss e (.inr h) hit).elim
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h.le.trans (by decide)⟩
  by_cases hd : 625 ∣ e
  · exact ⟨1,by decide,(kill e hd).le.trans (by decide)⟩
  have hu : F e = (Nat.digits 10 (6^e / 10)).prod := if_neg he.ne'
  by_cases small : F e ≤ 1
  · exact ⟨1,by decide,small⟩
  have hsu : ∀ p : ℕ, p.Prime → p ∣ F e → p ≤ 7 := by
    rw [hu]
    apply smooth_prod _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h)
    omega
  by_cases short : F e ≤ 10^21
  · have ht : ∃ k, F^[k] (F e) ≤ 1 := by
      obtain ⟨k,hk⟩ := hit
      cases k with
      | zero => change e ≤ 1 at hk; omega
      | succ k => exact ⟨k,hk⟩
    rcases finite (F e) hsu short with h | h | h | h
    · exact (miss (F e) (.inl h) ht).elim
    · exact (miss (F e) (.inr h) ht).elim
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h.le.trans (by decide)⟩
  by_cases hd' : 625 ∣ F e
  · exact ⟨2,by decide,(kill _ hd').le.trans (by decide)⟩
  have last : 625 ∣ F (F e) := by
    change 625 ∣ if F e = 0 then 0 else (Nat.digits 10 (6^(F e) / 10)).prod
    rw [if_neg (by omega : F e ≠ 0),hu]
    exact large e hs (by omega) hd (by omega) (by rwa [← hu])
  exact ⟨3,by decide,(kill _ last).le.trans (by decide)⟩

end OMA.R_oeis_a175424_R1_H2_R1_H1_R1_H2_R1

