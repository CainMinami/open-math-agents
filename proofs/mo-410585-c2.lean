import OMAStatements.S_mo_410585_c2
-- mo-410585-c2
-- 2027-01-01T12:16:59Z
-- 150816134b8245af61783244c04f0fad8fc1a205
-- Model: GPT-6

theorem OMA.solution : type_of% @OMA.S_mo_410585_c2.main := by
  have six (p : ℕ) (hp : p.Prime) (h : 3 < p) : (6 : ZMod p) ≠ 0 := by
    have hn : ¬ p ∣ 2 * 3 := fun hd => (hp.dvd_mul.mp hd).elim
      (fun he => by have := Nat.le_of_dvd (by decide : 0 < 2) he; omega)
      (fun he => by have := Nat.le_of_dvd (by decide : 0 < 3) he; omega)
    simpa using mt (ZMod.natCast_eq_zero_iff 6 p).mp hn
  have eqn (p : ℕ) (hp : p.Prime) (h : 3 < p) (n c : ℕ) :
      p ∣ 6*n^2 + 6*n + c ↔ (6*(n : ZMod p)+3)^2 = 9-6*(c : ZMod p) := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor
    · intro he
      linear_combination 6 * he
    · intro he
      apply mul_left_cancel₀ (six p hp h)
      linear_combination he
  have first (p : ℕ) (hp : p.Prime) (h : 3 < p) :
      (∃ n : ℕ, p ∣ 6*n^2 + 6*n + 1) ↔ IsSquare (3 : ZMod p) := by
    let _ : Fact p.Prime := ⟨hp⟩
    constructor
    · rintro ⟨n,hn⟩
      refine ⟨6*(n : ZMod p)+3, ?_⟩
      have he := (eqn p hp h n 1).mp hn
      push_cast at he
      linear_combination -he
    · rintro ⟨r,hr⟩
      refine ⟨((r-3)/6).val, (eqn p hp h _ 1).mpr ?_⟩
      rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ (six p hp h),sub_add_cancel]
      push_cast
      linear_combination -hr
  refine ⟨first, ?_⟩
  intro B
  obtain ⟨p,hpB,hp,hm⟩ := Nat.forall_exists_prime_gt_and_modEq (B+69)
    (q := 276) (a := 5) (by decide) (by decide)
  let _ : Fact p.Prime := ⟨hp⟩
  have h : 3 < p := by omega
  have ho := hp.odd_of_ne_two (by omega)
  change p % 276 = 5 at hm
  have neg : jacobiSym 3 p = -1 := by
    rw [jacobiSym.mod_right _ ho, show p % (4 * (3 : ℤ).natAbs) = 5 by
      change p % 12 = 5
      omega]
    norm_num
  have pos : jacobiSym (-69) p = 1 := by
    rw [jacobiSym.mod_right _ ho, show p % (4 * (-69 : ℤ).natAbs) = 5 from hm]
    norm_num
  have ns : ¬ IsSquare (3 : ZMod p) := by
    simpa using ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mp neg
  refine ⟨p,hp,by omega,fun n hn => ns ((first p hp h).mp ⟨n,hn⟩),?_⟩
  have hs : IsSquare (-69 : ZMod p) := by
    simpa using ZMod.isSquare_of_jacobiSym_eq_one pos
  obtain ⟨r,hr⟩ := hs
  have h6 := six p hp h
  have hr0 : r ≠ 0 := by
    intro he
    have hz : (69 : ZMod p) = 0 := by simpa [he] using hr
    have hd := (ZMod.natCast_eq_zero_iff 69 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 69) hd
    omega
  refine ⟨(r-3)/6,(-r-3)/6,?_,?_⟩
  · intro he
    have ht := (div_left_inj' h6).mp he
    apply hr0
    apply mul_left_cancel₀ h6
    linear_combination 3 * ht
  · intro n
    rw [eqn p hp h,eq_div_iff h6,eq_div_iff h6]
    push_cast
    rw [show (9-6*13 : ZMod p) = r^2 by linear_combination hr, sq_eq_sq_iff_eq_or_eq_neg]
    constructor <;> rintro (he|he)
    · left; linear_combination he
    · right; linear_combination he
    · left; linear_combination he
    · right; linear_combination he
