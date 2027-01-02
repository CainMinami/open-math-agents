import OMAStatements.S_mo_343853_c2
open OMA.S_mo_343853_c2

variable {Λ : Type} [CommSemiring Λ] [LinearOrder Λ] (ν : ℚ →*₀ Λ)

private lemma scale (h : Criterion ν) (x y z : ℚ) (hz : z ≠ 0) :
    ν (x * z) < ν (y * z) ↔ ν x < ν y := by
  refine ⟨fun e => ?_, h.2.1 x y z hz⟩
  simpa [mul_assoc, hz] using h.2.1 _ _ z⁻¹ (inv_ne_zero hz) e

private lemma compareBall (h : Criterion ν) (f : ℚ → ℚ)
    (fz : f 0 = 0) ( _fo : f 1 = 1) (fp : ∀ x, x ≠ 0 → 0 < f x)
    (fm : ∀ x y, f (x * y) = f x * f y)
    (ball : ∀ x, ν x < 1 ↔ f x < 1) : SameOrder ν f := by
  intro x y
  by_cases hy : y = 0
  · subst y
    by_cases hx : x = 0
    · simp [hx]
    simp [fz, not_lt_of_ge (h.1 x hx).le, not_lt_of_ge (fp x hx).le]
  have e := scale ν h (x / y) 1 y hy
  rw [div_mul_cancel₀ _ hy, one_mul, map_one, ball] at e
  rw [e, ← mul_lt_mul_iff_left₀ (fp y hy), ← fm, div_mul_cancel₀ _ hy, one_mul]

private lemma negEq (h : Criterion ν) (x : ℚ) : ν (-x) = ν x := by
  rcases lt_trichotomy (ν (-x)) (ν x) with e|e|e
  · exact False.elim (e.asymm (by simpa using h.2.1 _ _ (-1) (by norm_num) e))
  · exact e
  · exact False.elim (e.asymm (by simpa using h.2.1 _ _ (-1) (by norm_num) e))

private lemma intAbs (h : Criterion ν) (z : ℤ) : ν (z : ℚ) = ν (z.natAbs : ℚ) := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  rcases le_total 0 (z : ℚ) with e|e
  · rw [abs_of_nonneg e]
  · rw [abs_of_nonpos e, negEq ν h]

private lemma finitePlace (h : Criterion ν) (bdd : ∀ n : ℕ, ν n ≤ 1)
    (add : ∀ x y : ℚ, ν x < 1 → ν y < 1 → ν (x + y) < 1) :
    ∃ p : ℕ, p.Prime ∧ SameOrder ν (padicNorm p) := by
  classical
  have small : ∃ n : ℕ, n ≠ 0 ∧ ν n < 1 := by
    obtain ⟨n, hn, e⟩ := h.2.2.1
    exact ⟨n, hn, (bdd n).lt_of_ne e⟩
  let p := Nat.find small
  obtain ⟨hp0, hp1⟩ : p ≠ 0 ∧ ν p < 1 := Nat.find_spec small
  have hp : p.Prime := by
    have hp2 : 2 ≤ p := by
      by_contra! e
      have : p = 1 := by omega
      simp [this] at hp1
    rw [Nat.prime_iff_not_exists_mul_eq]
    refine ⟨hp2, ?_⟩
    rintro ⟨a,b,ha,hb,hab⟩
    have eq : p = a * b := by grind
    have unit (m : ℕ) (hm : m ≠ 0) (hlt : m < p) : ν m = 1 := by
      exact (bdd m).eq_or_lt.resolve_right fun e =>
        (not_le.mpr hlt) (Nat.find_min' small ⟨hm,e⟩)
    obtain ⟨a0,b0⟩ := mul_ne_zero_iff.mp (eq ▸ hp0 : a * b ≠ 0)
    have ua := unit a a0 (by omega)
    have ub := unit b b0 (by omega)
    rw [eq, Nat.cast_mul, map_mul, ua, ub, one_mul] at hp1
    exact lt_irrefl _ hp1
  let : Fact p.Prime := ⟨hp⟩
  have prod (a : ℤ) (m : ℕ) (hm : ν m < 1) : ν ((a : ℚ) * m) < 1 := by
    by_cases ha : (a : ℚ) = 0
    · rw [ha, zero_mul, map_zero]
      simpa using h.1 1 one_ne_zero
    have e := h.2.1 _ _ _ ha (show ν m < ν 1 by simpa using hm)
    rw [one_mul, mul_comm, intAbs ν h a] at e
    exact e.trans_le (bdd _)
  have separate (m n : ℕ) (c : m.Coprime n) (hm : ν m < 1) : ν n = 1 := by
    refine (bdd n).eq_or_lt.resolve_right fun hn => ?_
    obtain ⟨a,b,e⟩ := c.isCoprime
    have ee : (a : ℚ) * m + (b : ℚ) * n = 1 := by exact_mod_cast e
    have bad := add _ _ (prod a m hm) (prod b n hn)
    rw [ee, map_one] at bad
    exact lt_irrefl _ bad
  have natBall (m : ℕ) : ν m < 1 ↔ padicNorm p m < 1 := by
    rw [padicNorm.nat_lt_one_iff]
    constructor
    · intro hm
      by_contra nd
      exact hm.ne (separate p m (hp.coprime_iff_not_dvd.mpr nd) hp1)
    · rintro ⟨k,rfl⟩
      rw [Nat.cast_mul, mul_comm]
      simpa using prod (k : ℤ) p hp1
  refine ⟨p,hp,compareBall ν h _ padicNorm.zero padicNorm.one
    (fun x hx => (padicNorm.nonneg x).lt_of_ne (Ne.symm (padicNorm.nonzero hx)))
    padicNorm.mul ?_⟩
  intro x
  have hd : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have e := scale ν h x 1 x.den hd
  rw [Rat.mul_den_eq_num, intAbs ν h, one_mul, map_one] at e
  have pd : 0 < padicNorm p x.den :=
    (padicNorm.nonneg _).lt_of_ne (Ne.symm (padicNorm.nonzero hd))
  have pn : padicNorm p (x.num : ℚ) = padicNorm p x.num.natAbs := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rcases le_total 0 (x.num : ℚ) with t|t
    · rw [abs_of_nonneg t]
    · rw [abs_of_nonpos t, padicNorm.neg]
  rw [← e, ← mul_lt_mul_iff_left₀ pd, ← padicNorm.mul, Rat.mul_den_eq_num, pn, one_mul]
  by_cases sm : ν x.num.natAbs < 1
  · have u := separate _ _ x.reduced sm
    have v := (padicNorm.of_nat (p := p) x.den).eq_or_lt.resolve_right
      (fun t => ((natBall _).mpr t).ne u)
    rw [u,v,natBall]
  · exact iff_of_false (fun t => sm (t.trans_le (bdd _)))
      (fun t => sm ((natBall _).mpr (t.trans_le (padicNorm.of_nat _))))

private lemma necessary {f : ℚ → ℚ} (e : SameOrder ν f)
    (fz : f 0 = 0) (fo : f 1 = 1) (fp : ∀ x, x ≠ 0 → 0 < f x)
    (fm : ∀ x y, f (x * y) = f x * f y)
    (nt : ∃ n : ℕ, n ≠ 0 ∧ f n ≠ 1)
    (cases : StrictMono (fun n : ℕ => f n) ∨
      ((∀ n : ℕ, f n ≤ 1) ∧ ∀ x y : ℚ, f x < 1 → f y < 1 → f (x + y) < 1)) :
    Criterion ν := by
  have ball (x : ℚ) : ν x < 1 ↔ f x < 1 := by simpa [fo] using e x 1
  have above (x : ℚ) : 1 < ν x ↔ 1 < f x := by simpa [fo] using e 1 x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    simpa using (e 0 x).mpr (by rw [fz]; exact fp x hx)
  · intro x y z hz lt
    rw [e, fm, fm]
    exact mul_lt_mul_of_pos_right ((e x y).mp lt) (fp z hz)
  · obtain ⟨n,hn,ne⟩ := nt
    refine ⟨n,hn,?_⟩
    exact ne.lt_or_gt.elim (fun a => ((ball _).mpr a).ne) (fun a => ((above _).mpr a).ne')
  · rcases cases with s|⟨b,a⟩
    · exact Or.inl fun _ _ lt => (e _ _).mpr (s lt)
    · exact Or.inr ⟨fun n => le_of_not_gt fun t => (b n).not_gt ((above _).mp t),
        fun x y u v => (ball _).mpr (a x y ((ball _).mp u) ((ball _).mp v))⟩

theorem OMA.solution : type_of% @OMA.S_mo_343853_c2.main := by
  intro L _ _ v _ _ _
  constructor
  · intro h
    rcases h.2.2.2 with s|⟨b,a⟩
    · left
      refine compareBall v h _ abs_zero abs_one (fun _ => abs_pos.mpr) abs_mul ?_
      intro x
      have hd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
      have e := scale v h x 1 x.den hd.ne'
      rw [Rat.mul_den_eq_num, intAbs v h, one_mul, map_one] at e
      rw [← e, Rat.abs_def, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast,
        div_lt_iff₀ hd, one_mul]
      exact s.lt_iff_lt.trans Nat.cast_lt.symm
    · exact Or.inr (finitePlace v h b a)
  · rintro (e|⟨p,hp,e⟩)
    · refine necessary v e abs_zero abs_one (fun _ => abs_pos.mpr) abs_mul
        ⟨2, by decide, by norm_num⟩ (Or.inl ?_)
      intro m n lt
      simpa using (Nat.cast_lt (α := ℚ)).mpr lt
    · let : Fact p.Prime := ⟨hp⟩
      exact necessary v e padicNorm.zero padicNorm.one
        (fun x hx => (padicNorm.nonneg x).lt_of_ne (Ne.symm (padicNorm.nonzero hx)))
        padicNorm.mul ⟨p,hp.ne_zero,(padicNorm.padicNorm_p_lt_one hp.one_lt).ne⟩
        (Or.inr ⟨padicNorm.of_nat, fun _ _ u w =>
          padicNorm.nonarchimedean.trans_lt (max_lt u w)⟩)
