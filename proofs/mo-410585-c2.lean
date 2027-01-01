import OMAStatements.S_mo_410585_c2

private lemma castDvd (p n c : ℕ) :
    p ∣ 6*n^2 + 6*n + c ↔ 6*(n : ZMod p)^2 + 6*n + c = 0 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rfl

private lemma criterion (p : ℕ) (hp : p.Prime) (h : 3 < p) :
    (∃ n : ℕ, p ∣ 6*n^2 + 6*n + 1) ↔ IsSquare (3 : ZMod p) := by
  let : Fact p.Prime := ⟨hp⟩
  have h6 : (6 : ZMod p) ≠ 0 := by
    have : ¬ p ∣ 6 := by
      intro hd
      rcases hp.dvd_mul.mp (show p ∣ 2*3 from hd) with h2 | h3
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 3) h3
        omega
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 6 p).mp this
  constructor
  · rintro ⟨n, hn⟩
    rw [castDvd] at hn
    push_cast at hn
    refine ⟨6*n+3, ?_⟩
    linear_combination -6 * hn
  · rintro ⟨x, hx⟩
    let y := (x - 3) / 6
    refine ⟨y.val, ?_⟩
    rw [castDvd, ZMod.natCast_zmod_val]
    push_cast
    dsimp [y]
    field_simp
    linear_combination -hx

private lemma largePrime (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ jacobiSym 3 p = -1 ∧
      ∃ n : ℕ, p ∣ 6*n^2 + 6*n + 13 := by
  let S := (Finset.range (B+1)).filter fun q => Nat.Prime q ∧ q ≠ 5
  let t := ∏ q ∈ S, q
  have ht : ¬ 5 ∣ t := by
    intro hd
    obtain ⟨q, hq, h5⟩ := ((show Nat.Prime 5 by decide).prime.dvd_finsetProd_iff
      (fun q : ℕ => q)).mp (show 5 ∣ ∏ q ∈ S, q from hd)
    obtain ⟨_, hq', hn⟩ := Finset.mem_filter.mp hq
    exact hn ((Nat.prime_dvd_prime_iff_eq (by decide) hq').mp h5).symm
  -- Removing a factor of five leaves a cofactor congruent to five modulo twelve.
  let m := 120*t^2 + 36*t + 5
  have hm : jacobiSym 3 m = -1 := by
    have he : m = 12*(10*t^2 + 3*t) + 5 := by unfold m; ring
    rw [jacobiSym.mod_right 3 (show Odd m from ⟨6*(10*t^2+3*t)+2, by omega⟩)]
    rw [show m % (4 * (3 : ℤ).natAbs) = 5 by change m % 12 = 5; omega]
    norm_num
  obtain ⟨p, hp, hd, hj⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hm
  have hn : p ≠ 5 := by
    rintro rfl
    have h36 : 5 ∣ 36*t := by unfold m at hd; omega
    exact ht (((show Nat.Prime 5 by decide).dvd_mul.mp h36).resolve_left (by decide))
  refine ⟨p, hp, ?_, hj, 10*t+1, ?_⟩
  · by_contra! h
    have hs : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hn⟩
    have hpt : p ∣ t := Finset.dvd_prod_of_mem (fun q : ℕ => q) hs
    have hu : p ∣ 120*t^2 + 36*t :=
      dvd_add (dvd_mul_of_dvd_right (dvd_pow hpt (by decide : 2 ≠ 0)) _)
        (dvd_mul_of_dvd_right hpt _)
    exact hn ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp ((Nat.dvd_add_right hu).mp hd))
  · rw [show 6*(10*t+1)^2 + 6*(10*t+1) + 13 = 5*m by unfold m; ring]
    exact dvd_mul_of_dvd_right hd _

theorem OMA.solution : type_of% @OMA.S_mo_410585_c2.main := by
  refine ⟨criterion, fun B => ?_⟩
  obtain ⟨p, hp, hB, hj, k, hk⟩ := largePrime (B+46)
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p, hp, by omega, ?_, k, -1-(k : ZMod p), ?_, ?_⟩
  · intro n hn
    have hs := (criterion p hp (by omega)).mp ⟨n, hn⟩
    apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hj
    simpa using hs
  · rw [castDvd] at hk
    push_cast at hk
    intro he
    have hz : (46 : ZMod p) = 0 := by
      linear_combination 4 * hk - (12*(k : ZMod p)+6) * he
    have hd : p ∣ 46 := (ZMod.natCast_eq_zero_iff 46 p).mp (by simpa using hz)
    have := Nat.le_of_dvd (by decide : 0 < 46) hd
    omega
  · rw [castDvd] at hk
    push_cast at hk
    have h6 : (6 : ZMod p) ≠ 0 := by
      have h : ¬ p ∣ 6 := fun hd => by
        have := Nat.le_of_dvd (by decide : 0 < 6) hd
        omega
      exact_mod_cast mt (ZMod.natCast_eq_zero_iff 6 p).mp h
    intro n
    rw [castDvd]
    push_cast
    rw [show 6*(n : ZMod p)^2 + 6*n + 13 =
        6*((n : ZMod p)-k)*((n : ZMod p)-(-1-k)) by linear_combination hk]
    simp [mul_eq_zero, h6, sub_eq_zero]
