import OMAReductions.R_oeis_a248597_c2_R1

open OMA.S_oeis_a248597_c2

theorem OMA.solution : OMA.R_oeis_a248597_c2_R1.H1 := by
  intro p r g hp hr hg hgr hrp hq hrest
  let Q := p * r + g
  have hdiv : Q / r = p := by
    refine Nat.div_eq_of_lt_le (Nat.le_add_right _ _) ?_
    calc
      p * r + g < p * r + r := Nat.add_lt_add_left hgr _
      _ = (p + 1) * r := by ring
  have hpcount : Nat.nth Nat.Prime (Nat.count Nat.Prime p) = p := Nat.nth_count hp
  have hadm : admissible p Q r := ⟨hq, hr, hdiv⟩
  have key :
      ∀ {s q : ℕ}, admissible p q s → s < r → False := by
    intro s q hadm' hslt
    obtain ⟨hqP, hsP, hqs⟩ := hadm'
    have hs0 : 0 < s := hsP.pos
    let u := q % s
    have hmodlt : u < s := Nat.mod_lt q hs0
    have hqeq : q = p * s + u := by
      calc
        q = s * (q / s) + q % s := (Nat.div_add_mod q s).symm
        _ = s * p + u := by rw [hqs]
        _ = p * s + u := by rw [Nat.mul_comm]
    have hupos : 0 < u := by
      apply Nat.pos_of_ne_zero
      intro hz
      have hqmul : q = p * s := by simpa [u, hz, add_zero] using hqeq
      exact Nat.not_prime_mul hp.ne_one hsP.ne_one (hqmul ▸ hqP)
    exact hrest s u hsP (Nat.le_of_lt hslt) hupos hmodlt (Or.inl hslt) (hqeq ▸ hqP)
  unfold gapAt
  rw [hpcount]
  refine ⟨Q, r, ?_, ?_, by simp [Q]⟩
  · refine ⟨⟨r, hadm⟩, ?_⟩
    intro q ⟨s, hqP, hsP, hqs⟩
    rcases lt_trichotomy s r with hlt | heq | hgt
    · exact (key ⟨hqP, hsP, hqs⟩ hlt).elim
    · cases heq
      let u := q % r
      have hr0 : 0 < r := hr.pos
      have hmodlt : u < r := Nat.mod_lt q hr0
      have hqeq : q = p * r + u := by
        calc
          q = r * (q / r) + q % r := (Nat.div_add_mod q r).symm
          _ = r * p + u := by rw [hqs]
          _ = p * r + u := by rw [Nat.mul_comm]
      have hupos : 0 < u := by
        apply Nat.pos_of_ne_zero
        intro hz
        have hqmul : q = p * r := by simpa [u, hz, add_zero] using hqeq
        exact Nat.not_prime_mul hp.ne_one hr.ne_one (hqmul ▸ hqP)
      have huge : g ≤ u := by
        by_contra hlt
        exact hrest r u hr le_rfl hupos hmodlt (Or.inr (Nat.lt_of_not_ge hlt)) (hqeq ▸ hqP)
      change p * r + g ≤ q
      omega
    · have hle : r + 1 ≤ s := Nat.succ_le_of_lt hgt
      have hqge : p * (r + 1) ≤ q := by
        calc
          p * (r + 1) ≤ p * s := Nat.mul_le_mul_left _ hle
          _ ≤ p * s + q % s := Nat.le_add_right _ _
          _ = q := by
            calc
              p * s + q % s = s * p + q % s := by rw [Nat.mul_comm]
              _ = s * (q / s) + q % s := by rw [hqs]
              _ = q := Nat.div_add_mod q s
      have hQg : Q < p * (r + 1) := by
        have hgp : g < p := hgr.trans hrp
        calc
          Q = p * r + g := rfl
          _ < p * r + p := Nat.add_lt_add_left hgp _
          _ = p * (r + 1) := by rw [Nat.mul_add, Nat.mul_one]
      exact le_of_lt (hQg.trans_le hqge)
  · refine ⟨⟨Q, hadm⟩, ?_⟩
    intro s ⟨q, hadms⟩
    by_contra hns
    exact key hadms (Nat.lt_of_not_ge hns)
