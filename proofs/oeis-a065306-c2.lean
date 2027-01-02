import OMAStatements.S_oeis_a065306_c2

open OMA.S_oeis_a065306_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a065306_c2.main := by
  classical
  have leastValue (v : ℕ) (h : ∃ k, valid k ∧ value k = v) :
      ∃ k, firstOccurrence k ∧ value k = v := by
    obtain ⟨hk, hv⟩ := Nat.find_spec h
    refine ⟨Nat.find h, ⟨hk, ?_⟩, hv⟩
    intro j hj hjv he
    exact (Nat.not_lt_of_ge (Nat.find_min' h ⟨hjv, he.trans hv⟩)) hj
  have hinf : {k | firstOccurrence k}.Infinite := by
    intro h
    obtain ⟨b, hb⟩ := (h.image value).bddAbove
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * b + 10)
    have hv : valid (Nat.pair p 3) := by
      simpa [valid] using (show p.Prime ∧ Nat.Prime 3 ∧ 2 < 3 ∧ 3 ≤ p from
        ⟨hprime, by decide, by decide, by omega⟩)
    obtain ⟨k, hk, he⟩ := leastValue _ ⟨_, hv, rfl⟩
    have hle : value k ≤ b := hb ⟨k, hk, rfl⟩
    rw [he] at hle
    simp [value] at hle
    omega
  have nthMem (n : ℕ) : firstOccurrence (Nat.nth firstOccurrence n) := by
    exact Nat.nth_mem_of_infinite hinf n
  have nthOnto {k : ℕ} (hk : firstOccurrence k) : ∃ n, Nat.nth firstOccurrence n = k := by
    exact Nat.subset_range_nth hk
  have nthInj : Function.Injective (Nat.nth firstOccurrence) := by
    exact Nat.nth_injective hinf
  have valueInj {i j : ℕ} (hi : firstOccurrence i) (hj : firstOccurrence j)
      (he : value i = value j) : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (hj.2 i h hi.1 he).elim
    · exact h
    · exact (hi.2 j h hj.1 he.symm).elim
  have unpairFacts {k : ℕ} (h : valid k) :
      (Nat.unpair k).1.Prime ∧ (Nat.unpair k).2.Prime ∧
        2 < (Nat.unpair k).2 ∧ (Nat.unpair k).2 ≤ (Nat.unpair k).1 := by
    unfold valid at h
    cases e : Nat.unpair k with
    | mk p q => simpa [e] using h
  have oddPrime {p : ℕ} (hp : p.Prime) (h : 2 < p) : Odd p := by
    exact hp.odd_of_ne_two (by omega)
  have primeAboveTwo {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
      (he : Even (p + q)) (hm : 6 < p + q) : 2 < p := by
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    by_contra! hn
    have ep : p = 2 := by omega
    by_cases eq : q = 2
    · omega
    · obtain ⟨r, hr⟩ := oddPrime hq (by omega)
      obtain ⟨s, hs⟩ := he
      omega
  have encode (n : ℕ+) :
      Equiv.pnatEquivNat (a065306 n) =
        value (Nat.nth firstOccurrence (Equiv.pnatEquivNat n)) := by
    exact Equiv.pnatEquivNat.apply_symm_apply _
  constructor
  · rintro ⟨hb, _, _⟩ m hm he
    obtain ⟨r, hr⟩ := he
    by_cases hs : m ≤ 6
    · have hcases : m = 4 ∨ m = 6 := by omega
      rcases hcases with rfl | rfl
      · exact ⟨2, 2, by decide, by decide, rfl⟩
      · exact ⟨3, 3, by decide, by decide, rfl⟩
    · obtain ⟨n, hn⟩ := hb.2 (Equiv.pnatEquivNat.symm (r - 3))
      have hv := congrArg Equiv.pnatEquivNat hn
      rw [encode, Equiv.apply_symm_apply] at hv
      let k := Nat.nth firstOccurrence (Equiv.pnatEquivNat n)
      change value k = r - 3 at hv
      have hk : valid k := (nthMem (Equiv.pnatEquivNat n)).1
      obtain ⟨hp, hq, hq2, hqp⟩ := unpairFacts hk
      obtain ⟨u, hu⟩ := oddPrime hp (by omega)
      obtain ⟨v, hvo⟩ := oddPrime hq hq2
      refine ⟨_, _, hp, hq, ?_⟩
      unfold value at hv
      omega
  · intro gold
    have attained (v : ℕ) : ∃ k, valid k ∧ value k = v := by
      let m := 2 * (v + 3)
      by_cases hz : v = 0
      · subst v
        refine ⟨Nat.pair 3 3, ?_, ?_⟩
        · simp [valid, Nat.prime_three]
        · simp [value]
      obtain ⟨p, q, hp, hq, hsum⟩ :=
        gold m (by dsimp [m]; omega) ⟨v + 3, by dsimp [m]; omega⟩
      have hm : 6 < p + q := by dsimp [m] at hsum; omega
      have he : Even (p + q) := ⟨v + 3, by dsimp [m] at hsum; omega⟩
      have hp2 := primeAboveTwo hp hq he hm
      have hq2 := primeAboveTwo hq hp (by rwa [Nat.add_comm]) (by omega)
      have mk (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hb2 : 2 < b) (hle : b ≤ a)
          (hab : a + b = m) : ∃ k, valid k ∧ value k = v := by
        refine ⟨Nat.pair a b, ?_, ?_⟩
        · simpa [valid] using And.intro ha (And.intro hb (And.intro hb2 hle))
        · simp [value, hab, m]
      rcases le_total q p with h | h
      · exact mk p q hp hq hq2 h hsum
      · exact mk q p hq hp hp2 h (by omega)
    have hb : Function.Bijective a065306 := by
      constructor
      · intro x y h
        have hxy := congrArg Equiv.pnatEquivNat h
        rw [encode, encode] at hxy
        exact Equiv.pnatEquivNat.injective (nthInj (valueInj (nthMem _) (nthMem _) hxy))
      · intro y
        obtain ⟨k, hk, hv⟩ := leastValue _ (attained (Equiv.pnatEquivNat y))
        obtain ⟨n, hn⟩ := nthOnto hk
        refine ⟨Equiv.pnatEquivNat.symm n, Equiv.pnatEquivNat.injective ?_⟩
        rwa [encode, Equiv.apply_symm_apply, hn]
    exact ⟨hb, Function.leftInverse_invFun hb.1, Function.rightInverse_invFun hb.2⟩
