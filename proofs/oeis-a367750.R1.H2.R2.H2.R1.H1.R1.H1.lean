import OMAReductions.R_oeis_a367750_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
When a prime q first appears, its square is still unused. Hence the
next term is at most q^2. If the multiplication branch produces a
prime power, its prime factor must be the older of the two terms.
This limits its exponent to three. The remaining branch selects a
least unused multiple, and the selector divides the prime power.
-/

section
open OMA.S_oeis_a367750 OMA.R_oeis_a367750_R1_H2_R2

lemma pw_head : ∀ k, (terms k).headD 0 = a (k+2)
  | 0 => rfl
  | k+1 => (next_eq_a k).symm

lemma pw_tail : ∀ k, (terms k).tail.headD 0 = a (k+1)
  | 0 => rfl
  | k+1 => pw_head k

lemma pw_mem (k : ℕ) : a (k+1) ∈ terms k ∧ a (k+2) ∈ terms k :=
  ⟨mem_terms_iff.2 ⟨_, by omega, by omega, rfl⟩, mem_terms_iff.2 ⟨_, by omega, le_rfl, rfl⟩⟩

lemma pw_shape (k : ℕ) : 0 < a (k+3) ∧
    (a (k+3) = a (k+1) * a (k+2) ∧ ¬(a (k+3)).Prime ∧
        ((a (k+1)).Prime ∨ (a (k+2)).Prime ∧ a (k+2) ∣ a (k+1)) ∨
      ∃ p : ℕ, p.Prime ∧ a (k+3) = lnm (terms k) p ∧
        (p ∈ terms k ∨ ((a (k+1)).Prime ↔ (a (k+2)).Prime) ∧ ¬p ∣ a (k+2))) := by
  have hi : 0 < a (k+1) := match k with
    | 0 => Nat.one_pos
    | 1 => Nat.two_pos
    | n+2 => (pw_shape n).1
  have hj : 0 < a (k+2) := match k with
    | 0 => Nat.two_pos
    | n+1 => (pw_shape n).1
  have hij := Nat.mul_pos hi hj
  refine (and_iff_right_of_imp ?_).2 ?_
  · rintro (h | ⟨p, hp, h, -⟩)
    exacts [h.1 ▸ hij, h ▸ (least_novel_spec _ hp.pos).1]
  simp only [next_eq_a, next, pw_head, pw_tail]
  split_ifs with h hd h hd
  · exact .inl ⟨rfl, Nat.not_prime_mul h.1.ne_one fun e => h.1.ne_one (Nat.dvd_one.1 (e ▸ hd)), .inl h.1⟩
  · exact .inr ⟨_, h.1, rfl, .inl (pw_mem k).1⟩
  · exact .inl ⟨rfl, Nat.not_prime_mul (fun e => h.1.ne_one (Nat.dvd_one.1 (e ▸ hd))) h.1.ne_one, .inr ⟨h.1, hd⟩⟩
  · exact .inr ⟨_, h.1, rfl, .inl (pw_mem k).2⟩
  · obtain ⟨p, h, hp⟩ := Nat.exists_infinite_primes (a (k+1) * a (k+2) + 1)
    have c := Nat.sInf_mem (s := {q : ℕ | q.Prime ∧ ¬q ∣ a (k+1) * a (k+2)})
      ⟨p, hp, fun hd => by have := Nat.le_of_dvd hij hd; omega⟩
    exact .inr ⟨_, c.1, rfl, .inr ⟨by tauto, fun hd => c.2 (dvd_mul_of_dvd_right hd _)⟩⟩

lemma pw_status (k : ℕ) (hp : (a (k+3)).Prime) :
    ¬(a (k+2)).Prime ∧ ¬a (k+3) ∣ a (k+2) ∧ a (k+3) ∉ terms k := by
  obtain h | ⟨p, hq, he, hor⟩ := (pw_shape k).2
  · exact (h.2.1 hp).elim
  obtain ⟨-, hd, hf⟩ := least_novel_spec (terms k) hq.pos
  rw [← he] at hd hf
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq hp).1 hd
  obtain ⟨hiff, hd⟩ := hor.resolve_left hf
  refine ⟨fun h => ?_, hd, hf⟩
  have hI := hiff.2 h
  cases k with
  | zero => exact Nat.not_prime_one hI
  | succ n => exact (pw_status n h).1 hI

lemma pw_sq {q : ℕ} (hq : q.Prime) (k : ℕ) (hab : q ∉ terms k) : q*q ∉ terms k := by
  have := hq.two_le
  have hgt : q < q*q := by nlinarith
  induction k with
  | zero =>
    simp [terms]
    omega
  | succ k ih =>
    have hn : q ∉ terms k := fun h => hab (List.mem_cons_of_mem _ h)
    have key : ∀ r : ℕ, r.Prime → r ∣ q*q → r = q := fun r hr h =>
      (Nat.prime_dvd_prime_iff_eq hr hq).1 ((hr.dvd_mul.1 h).elim id id)
    refine fun hd => (List.mem_cons.1 hd).elim (fun he => ?_) (ih hn)
    rw [← next_eq_a] at he
    obtain ⟨h, -, hr | ⟨hr, -⟩⟩ | ⟨p, hp, h, -⟩ := (pw_shape k).2
    · exact hn (key _ hr (he ▸ h ▸ dvd_mul_right _ _) ▸ (pw_mem k).1)
    · exact hn (key _ hr (he ▸ h ▸ dvd_mul_left _ _) ▸ (pw_mem k).2)
    · replace he := he.trans h
      obtain rfl := key p hp (he ▸ (least_novel_spec _ hp.pos).2.1)
      exact hn (least_novel_prior _ hp.pos dvd_rfl (he ▸ hgt))

lemma pw_after (k : ℕ) (hp : (a (k+2)).Prime) :
    ¬a (k+2) ∣ a (k+1) ∧ a (k+3) ≤ a (k+2) * a (k+2) := by
  obtain ⟨h1, h2, h3⟩ : ¬(a (k+1)).Prime ∧ ¬a (k+2) ∣ a (k+1) ∧ a (k+2) * a (k+2) ∉ terms k := by
    cases k with
    | zero =>
      change ¬Nat.Prime 1 ∧ ¬2 ∣ 1 ∧ 2 * 2 ∉ [2,1]
      decide
    | succ n =>
      obtain ⟨h1, h2, h3⟩ := pw_status n hp
      refine ⟨h1, h2, fun h => (List.mem_cons.1 h).elim (fun h => ?_) (pw_sq hp n h3)⟩
      rw [← next_eq_a] at h
      nlinarith [hp.two_le]
  refine ⟨h2, ?_⟩
  simp only [next_eq_a, next, pw_head, pw_tail]
  simp [h1, h2, hp]
  exact Nat.sInf_le ⟨Nat.mul_pos hp.pos hp.pos, dvd_mul_left _ _, h3⟩

theorem OMA.solution : OMA.R_oeis_a367750_R1_H2_R2_H2_R1_H1_R1.H1 :=
by
  intro k p e hp he hm
  rw [← next_eq_a] at hm ⊢
  have key : ∀ q : ℕ, q.Prime → q ∣ a (k+3) → q = p := fun q hq h =>
    (Nat.prime_dvd_prime_iff_eq hq hp).1 (hq.dvd_of_dvd_pow (hm ▸ h))
  obtain ⟨h, -, hr | ⟨hr, hd⟩⟩ | ⟨q, hq, ho, -⟩ := (pw_shape k).2
  · have hip := key _ hr (h ▸ dvd_mul_right _ _)
    cases k with
    | zero => exact (Nat.not_prime_one hr).elim
    | succ n =>
      change a (n+2) = p at hip
      have h1 := (pw_after n hr).2
      have h2 : a (n+2) * a (n+3) = p ^ e := h.symm.trans hm
      rw [hip] at h1 h2
      linarith [Nat.mul_le_mul_left p h1, Nat.pow_lt_pow_right hp.one_lt he]
  · exact ((pw_after k hr).1 hd).elim
  · obtain rfl := key q hq (ho ▸ (least_novel_spec _ hq.pos).2.1)
    exact ho

end
