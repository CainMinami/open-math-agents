import OMAStatements.S_mse_2014146_c2

open EuclideanDomain

theorem OMA.solution : type_of% @OMA.S_mse_2014146_c2.main := by
  intro R e test
  have small (a : R) (ha : a ≠ 0) : EuclideanDomain.r 0 a := by
    have h := mod_lt a ha
    rw [mod_eq_sub_mul_div] at h
    have eq : a - a * (a / a) = a * (1 - a / a) := by rw [mul_sub, mul_one]
    rw [eq] at h
    rcases test (1 - a / a) with hz | hn
    · rwa [hz, mul_zero] at h
    · exact (e.mul_left_not_lt a hn h).elim
  let nz : NoZeroDivisors R := ⟨by
    intro a b hab
    rcases test a with h | h
    · exact Or.inl h
    rcases test b with k | k
    · exact Or.inr k
    exact (e.mul_left_not_lt a k (hab.symm ▸ small a h : EuclideanDomain.r (a * b) a)).elim⟩
  let dom : IsDomain R := {
    e with
    mul_left_cancel_of_ne_zero := by
      intro a ha b c h
      apply sub_eq_zero.mp
      exact (nz.eq_zero_or_eq_zero_of_mul_eq_zero
        (show a * (b - c) = 0 by rw [mul_sub, sub_eq_zero]; exact h)).resolve_left ha
    mul_right_cancel_of_ne_zero := by
      intro a ha b c h
      apply sub_eq_zero.mp
      exact (nz.eq_zero_or_eq_zero_of_mul_eq_zero
        (show (b - c) * a = 0 by rw [sub_mul, sub_eq_zero]; exact h)).resolve_right ha }
  have descent (a : R) : a ≠ 0 → ∀ b : R, b ∣ a → Acc DvdNotUnit b := by
    induction a using e.r_wellFounded.induction with
    | h a ih =>
      intro ha b hb
      constructor
      rintro c ⟨hc, t, ht, hbt⟩
      have hcb : c ∣ b := ⟨t, hbt⟩
      have hca := dvd_trans hcb hb
      apply ih (c % a) (mod_lt c ha) _ c ((dvd_mod_iff hca).mpr (dvd_refl c))
      intro hz
      have hac : a ∣ c := by
        refine ⟨c / a, ?_⟩
        simpa only [hz, add_zero] using (div_add_mod c a).symm
      obtain ⟨u, hu⟩ := dvd_trans hb hac
      apply ht
      apply isUnit_of_dvd_one
      refine ⟨u, mul_left_cancel₀ hc ?_⟩
      rw [mul_one, ← mul_assoc, ← hbt]
      exact hu
  have bez (a : R) : ∀ b : R, ∃ d x y : R, d ∣ a ∧ d ∣ b ∧ d = a*x + b*y := by
    induction a using e.r_wellFounded.induction with
    | h a ih =>
      intro b
      rcases test a with ha | ha
      · subst a
        exact ⟨b, 0, 1, dvd_zero b, dvd_refl b, by rw [zero_mul, zero_add, mul_one]⟩
      obtain ⟨d,x,y,hr,hd,eq⟩ := ih (b % a) (mod_lt b ha) a
      refine ⟨d, y - b/a*x, x, hd, (dvd_mod_iff hd).mp hr, ?_⟩
      rw [eq, mod_eq_sub_mul_div, sub_mul, mul_assoc a, mul_sub]
      rw [sub_add_eq_add_sub, add_comm (b * x), sub_add_eq_add_sub]
  have cop (p a : R) (hp : Irreducible p) (hn : ¬ p ∣ a) :
      ∃ x y : R, p*x + a*y = 1 := by
    obtain ⟨d,x,y,hd,ha,eq⟩ := bez p a
    rcases hp.dvd_iff.mp hd with h | h
    · obtain ⟨u, hu⟩ := (h.dvd : d ∣ (1 : R))
      exact ⟨x*u, y*u, by rw [← mul_assoc, ← mul_assoc, ← add_mul, ← eq, ← hu]⟩
    · exact (hn (dvd_trans h.dvd ha)).elim
  refine ⟨dom, ?_, descent, cop⟩
  refine { dom with
    wf := ⟨fun a => Acc.intro a fun b hb => descent b hb.1 b (dvd_refl b)⟩
    irreducible_iff_prime := ?_ }
  intro p
  refine ⟨fun hp => ⟨hp.ne_zero, hp.not_isUnit, ?_⟩, fun h => h.irreducible⟩
  intro a b hab
  rcases test (a % p) with hz | hn
  · exact Or.inl ⟨a/p, by simpa only [hz, add_zero] using (div_add_mod a p).symm⟩
  have hna : ¬ p ∣ a := fun h =>
    let ⟨u, hu⟩ := (dvd_mod_iff (dvd_refl p)).mpr h
    (Or.elim (test u) (fun h0 => hn (by rw [hu,h0,mul_zero]))
      (fun h0 => e.mul_left_not_lt p h0 (hu ▸ mod_lt a hp.ne_zero)))
  obtain ⟨x,y,eq⟩ := cop p a hp hna
  right
  rw [← one_mul b, ← eq, add_mul, mul_right_comm a y b]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_right p x) b) (dvd_mul_of_dvd_left hab y)

/- Remote audit of OMA.solution with #print axioms yielded [propext, Quot.sound]. -/
