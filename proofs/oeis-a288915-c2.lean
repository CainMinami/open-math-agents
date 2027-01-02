import OMAStatements.S_oeis_a288915_c2

open OMA.S_oeis_a288915_c2 Finset

private lemma hit (p : ℕ) [Fact p.Prime] (m b : ℕ) (h : ¬ p ∣ m) (y : ZMod p) :
    ∃ t : ℕ, (↑(m*t+b) : ZMod p) = y := by
  have hm := mt (ZMod.natCast_eq_zero_iff m p).mp h
  refine ⟨((y-b)/(m : ZMod p)).val, ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val, mul_div_cancel₀ _ hm, sub_add_cancel]

private def Good (k d m b : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i < k, (↑(m*t+b) : ZMod p) + ↑(d*i) ≠ 0

private lemma start (k d : ℕ) (hf : k.factorial ∣ d) : Good k d d 1 := by
  intro p hp
  let inst : Fact p.Prime := ⟨hp⟩
  by_cases h : p ∣ d
  · refine ⟨0, fun i _ => ?_⟩
    simp [ (ZMod.natCast_eq_zero_iff d p).mpr h ]
  obtain ⟨t, ht⟩ := hit p d 1 h d
  refine ⟨t, fun i hi => ?_⟩
  have hk : k < p := lt_of_not_ge fun e => h ((Nat.dvd_factorial hp.pos e).trans hf)
  rw [ht, Nat.cast_mul]
  have hn : (↑(1+i) : ZMod p) ≠ 0 :=
    mt (ZMod.natCast_eq_zero_iff _ p).mp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  push_cast at hn
  simpa [mul_add] using mul_ne_zero (mt (ZMod.natCast_eq_zero_iff d p).mp h) hn

private lemma sieve (H : Dickson) (k d m b w : ℕ) (hd : 6 ∣ d)
    (hm : 0 < m) (hg : Good k d m b) :
    ∃ t ≥ 6, (∀ i < k, (m*t+b+d*i).Prime) ∧
      ∀ j < w, (m*t+b+j).Prime → j % 6 = 0 := by
  induction w generalizing m b with
  | zero =>
    obtain ⟨t, ht, h⟩ := H (range k) (fun _ => m) (fun i => b+d*i)
      (fun _ _ => hm) (by
        intro p hp
        obtain ⟨u, hu⟩ := hg p hp
        refine ⟨u, fun i hi => ?_⟩
        rw [← add_assoc, ← ZMod.natCast_eq_zero_iff, Nat.cast_add]
        exact hu i (mem_range.mp hi)) 6
    exact ⟨t, ht, fun i hi => by simpa [add_assoc] using h i (mem_range.mpr hi),
      fun j hj => by omega⟩
  | succ w ih =>
    by_cases hw : w % 6 = 0
    · obtain ⟨t, ht, h, f⟩ := ih m b hm hg
      refine ⟨t, ht, h, fun j hj hjp => ?_⟩
      by_cases e : j = w
      · exact e.symm ▸ hw
      exact f j (by omega) hjp
    obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes (m+w+d*k+1)
    let inst : Fact q.Prime := ⟨pq⟩
    obtain ⟨v, hv⟩ := hit q m b (Nat.not_dvd_of_pos_of_lt hm (by omega)) (-↑w)
    have E (t : ℕ) : m*q*t+(m*v+b) = m*(q*t+v)+b := by ring
    have Q (t : ℕ) : (↑(m*q*t+(m*v+b)) : ZMod q) = -↑w := by
      rw [Nat.cast_add, hv, Nat.cast_mul, Nat.cast_mul, ZMod.natCast_self]
      ring
    have G : Good k d (m*q) (m*v+b) := by
      intro p pp
      by_cases e : p = q
      · subst p
        refine ⟨0, fun i hi => ?_⟩
        rw [Q, ne_eq, neg_add_eq_zero]
        intro eq
        have lt := Nat.mul_le_mul_left d hi.le
        have a := congrArg ZMod.val eq
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show w < q by omega),
          Nat.mod_eq_of_lt (show d*i < q by omega)] at a
        apply hw
        apply Nat.mod_eq_zero_of_dvd
        rw [show w = d*i by omega]
        exact dvd_mul_of_dvd_left hd _
      let inst : Fact p.Prime := ⟨pp⟩
      obtain ⟨u, hu⟩ := hg p pp
      obtain ⟨t, ht⟩ := hit p q v (fun h => e ((pq.eq_one_or_self_of_dvd p h).resolve_left pp.ne_one)) u
      refine ⟨t, fun i hi => ?_⟩
      rw [E, Nat.cast_add, Nat.cast_mul, ht, ← Nat.cast_mul, ← Nat.cast_add]
      exact hu i hi
    obtain ⟨t, ht, h, f⟩ := ih (m*q) (m*v+b) (Nat.mul_pos hm pq.pos) G
    have tq := Nat.mul_le_mul_right t pq.pos
    have mq := Nat.mul_le_mul_right q hm
    refine ⟨q*t+v, by omega, ?_, ?_⟩
    · simp_rw [← E]
      exact h
    intro j hj
    rw [← E]
    by_cases e : j = w
    · subst j
      intro pr
      have dv : q ∣ m*q*t+(m*v+b)+w := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Q, neg_add_cancel]
      have eq := (pr.eq_one_or_self_of_dvd q dv).resolve_left pq.ne_one
      have lo := Nat.mul_le_mul_left (m*q) ht
      have := pq.pos
      omega
    exact f j (by omega)

private lemma above (H : Dickson) (y : ℕ) :
    ∃ p : ℕ, y < p ∧ p.Prime ∧ p % 6 ≠ 1 := by
  obtain ⟨t, ht, h⟩ := H {0} (fun _ => 6) (fun _ => 5) (by simp) (by
    intro p hp
    by_cases e : p = 5
    · subst p
      exact ⟨1, by simp⟩
    exact ⟨0, fun _ _ dv => e (((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd p
      (by simpa using dv)).resolve_left hp.ne_one)⟩) y
  exact ⟨6*t+5, by omega, h 0 (by simp), by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a288915_c2.main := by
  intro H N
  let d := 6 * (N+1).factorial
  have hd : 6 ∣ d := dvd_mul_right _ _
  have pos : 0 < d := Nat.mul_pos (by decide) (Nat.factorial_pos _)
  obtain ⟨t, ht, primes, clean⟩ := sieve H (N+1) d d 1 (d*N+1) hd pos
    (start _ _ (dvd_mul_left _ _))
  let x := d*t+1
  have hx : 3 < x := by
    have := Nat.mul_le_mul_right t pos
    unfold x
    omega
  have res : x % 6 = 1 := by
    have := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left hd t)
    unfold x
    omega
  let bad := fun p : ℕ => p.Prime ∧ p % 6 ≠ 1
  let l := Nat.findGreatest bad (x-1)
  have hl : bad l := Nat.findGreatest_spec (m := 3) (by omega) ⟨Nat.prime_three, by decide⟩
  have ll : l < x := by
    have : l ≤ x-1 := Nat.findGreatest_le _
    omega
  have ex : ∃ p, x+d*N < p ∧ bad p := above H _
  let r := Nat.find ex
  have hr : x+d*N < r ∧ bad r := Nat.find_spec ex
  let s := (Ioo l r).filter Nat.Prime
  have bound : N < s.card := by
    have inj : Function.Injective (fun i : ℕ => x+d*i) := by
      intro i j e
      exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel e)
    have sub : (range (N+1)).image (fun i => x+d*i) ⊆ s := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
      have h := mem_range.mp hi
      have := Nat.mul_le_mul_left d (show i ≤ N by omega)
      exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, primes i h⟩
    have := card_le_card sub
    rw [card_image_of_injective _ inj, card_range] at this
    omega
  refine ⟨s.card, bound, l, r, 1, hl.1, hr.2.1, by omega, hl.2, hr.2.2, ?_, rfl, by omega⟩
  intro p hp pl pr
  by_contra ne
  have bp : bad p := ⟨hp, ne⟩
  have low : x ≤ p := by
    by_contra! e
    have : p ≤ l := Nat.le_findGreatest (by omega) bp
    omega
  have high : p ≤ x+d*N := by
    by_contra! e
    exact pr.not_ge (Nat.find_min' ex ⟨e, bp⟩)
  have z := clean (p-x) (by omega) (by change (x+(p-x)).Prime; rwa [Nat.add_sub_of_le low])
  omega
