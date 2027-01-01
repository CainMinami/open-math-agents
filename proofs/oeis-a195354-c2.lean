import OMAStatements.S_oeis_a195354_c2

namespace OMA.S_oeis_a195354_c2

private def cap (n : ℕ) : ℕ :=
  if n < 13 then 2 else if n < 31 then 3 else if n < 91 then 7 else 19

set_option maxHeartbeats 800000 in
private theorem cover : ∀ i : Fin 92, 5 < i.val → i.val % 2 = 1 →
    ∃ j : Fin 20, j.val ≤ cap i.val ∧ j.val.Prime ∧
      2*j.val ≤ i.val ∧ (i.val - 2*j.val).Prime := by
  decide +kernel

private theorem upper {n p : ℕ} (hn : n ≤ 91) (h : Best n p) : p ≤ cap n := by
  obtain ⟨hn5, ho, _, q, _, eq, mx⟩ := h
  obtain ⟨j, hj, hp, le, hq⟩ := cover ⟨n, by omega⟩ hn5 ho
  change j.val ≤ cap n at hj
  change 2*j.val ≤ n at le
  have := mx j.val (n - 2*j.val) hp hq (by omega)
  omega

private theorem atStart {n p : ℕ} (hn : 5 < n) (ho : n % 2 = 1)
    (hp : p.Prime) (le : 2*p ≤ n) (hq : (n - 2*p).Prime)
    (small : ∀ r : Fin p, r.val.Prime → ¬(n - 2*r.val).Prime) : Best n p := by
  refine ⟨hn, ho, hp, n - 2*p, hq, by omega, ?_⟩
  intro r s hr hs eq
  by_contra h
  have hh : ¬(n - 2*r).Prime := small ⟨r, by omega⟩ hr
  exact hh (by rwa [show n - 2*r = s by omega])

private theorem firstRecords (n p : ℕ) (hn : n ≤ 91) : IsRecord n p ↔
    (n = 7 ∧ p = 2) ∨ (n = 13 ∧ p = 3) ∨
    (n = 31 ∧ p = 7) ∨ (n = 91 ∧ p = 19) := by
  have a : Best 7 2 := by apply atStart <;> decide
  have b : Best 13 3 := by apply atStart <;> decide
  have c : Best 31 7 := by apply atStart <;> decide
  have d : Best 91 19 := by apply atStart <;> decide
  constructor
  · rintro ⟨h, recLt⟩
    have hp := upper hn h
    have eq : ∀ k, Best n k → p = k := by
      rintro k ⟨_, _, hk, s, hs, es, ms⟩
      obtain ⟨_, _, hr, q, hq, er, mr⟩ := h
      have := ms p q hr hq er
      have := mr k s hk hs es
      omega
    have h5 := h.1
    have ho := h.2.1
    have ha := recLt 7 2
    have hb := recLt 13 3
    have hc := recLt 31 7
    have ha' (e : n = 7) := eq 2 (e.symm ▸ a)
    have hb' (e : n = 13) := eq 3 (e.symm ▸ b)
    have hc' (e : n = 31) := eq 7 (e.symm ▸ c)
    have hd' (e : n = 91) := eq 19 (e.symm ▸ d)
    have la : 7 < n → 2 < p := fun l => ha l a
    have lb : 13 < n → 3 < p := fun l => hb l b
    have lc : 31 < n → 7 < p := fun l => hc l c
    unfold cap at hp
    split_ifs at hp <;> omega
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    all_goals
      refine ⟨by assumption, ?_⟩
      intro m r hm h
      have hr := upper (by omega) h
      have := h.1
      have := h.2.1
      unfold cap at hr
      split_ifs at hr <;> omega


/- For any prime p, choose q congruent to 1 modulo (2p+1)!.
For r < p the alternative summand q + 2(p-r) has the proper divisor
1 + 2(p-r). -/
private theorem realize (p : ℕ) (hp : p.Prime) : ∃ n, Best n p := by
  obtain ⟨q, hq, hlarge, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one 5 (Nat.factorial_ne_zero (2*p+1))
  obtain ⟨k, hk⟩ := hq.odd_of_ne_two (by omega)
  refine ⟨2*p+q, by omega, by omega, hp, q, hq, rfl, ?_⟩
  intro r s _ hs he
  by_contra h
  let d := 1 + 2*(p-r)
  have hd : d ∣ (2*p+1).factorial := Nat.dvd_factorial (by unfold d; omega)
    (by unfold d; omega)
  have hm : s ≡ d [MOD d] := by
    rw [show s = q + 2*(p-r) by omega]
    exact (hmod.of_dvd hd).add_right _
  have dv : d ∣ s := (hm.dvd_iff (dvd_refl d)).mpr (dvd_refl d)
  have := hs.eq_one_or_self_of_dvd d dv
  unfold d at this
  omega

private theorem records (B : ℕ) : ∃ n p, IsRecord n p ∧ B < p := by
  classical
  obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes (B+1)
  obtain ⟨n, hn⟩ := realize p hp
  have ex : ∃ m, ∃ r, Best m r ∧ B < r := ⟨n, p, hn, hB⟩
  obtain ⟨r, hr, lt⟩ := Nat.find_spec ex
  refine ⟨Nat.find ex, r, ⟨hr, ?_⟩, lt⟩
  intro m s hm hs
  by_contra h
  exact Nat.find_min ex hm ⟨s, hs, by omega⟩

end OMA.S_oeis_a195354_c2

open OMA.S_oeis_a195354_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a195354_c2.main :=
  ⟨firstRecords, records⟩

