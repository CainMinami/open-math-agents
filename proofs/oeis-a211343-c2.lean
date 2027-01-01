import OMAStatements.S_oeis_a211343_c2

open OMA.S_oeis_a211343_c2

private lemma total (a k : ℕ) :
    2 * (∑ i ∈ Finset.range k, (a + i)) + k = k * (2*a+k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ]; nlinarith

private lemma baseEq (k : ℕ) : 2 * (k * (k+1) / 2) = k * (k+1) := by
  have h := total 1 k
  have : k * (k+1) = 2 * (∑ i ∈ Finset.range k, (1 + i)) := by nlinarith
  omega

private lemma entry (n k : ℕ) (hk : 0 < k) (a : ℕ) :
    Parts n k a ↔ 0 < T n k ∧ a = T n k := by
  let b := k * (k+1) / 2
  have hb : 2*b = k*(k+1) := baseEq k
  have h := total a k
  change Parts n k a ↔ 0 < (if b ≤ n ∧ k ∣ n-b then (n-b)/k+1 else 0) ∧
    a = (if b ≤ n ∧ k ∣ n-b then (n-b)/k+1 else 0)
  constructor
  · rintro ⟨ha, hs⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    have he : n = b + k*t := by nlinarith
    have hd : n-b = k*t := by omega
    rw [if_pos (show b ≤ n ∧ k ∣ n-b from ⟨by omega, t, hd⟩), hd,
      Nat.mul_div_cancel_left _ hk]
    omega
  · split
    · rintro ⟨ha, rfl⟩
      rename_i hc
      have he := Nat.mul_div_cancel' hc.2
      have hh := hc.1
      exact ⟨ha, by nlinarith [show b + k*((n-b)/k) = n by omega]⟩
    · simp

private lemma factors (n k : ℕ) (hk : 0 < k) :
    k ∈ columns n ↔ ∃ l, k < l ∧ k*l = 2*n ∧ (k+l)%2 = 1 := by
  constructor
  · intro hc
    obtain ⟨ha, hs⟩ := (entry n k hk _).mpr ⟨hc.2, rfl⟩
    have h := total (T n k) k
    refine ⟨2*T n k+k-1, by omega, ?_, by omega⟩
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  · rintro ⟨l, hl, he, ho⟩
    let a := (l-k+1)/2
    have ha : 2*a+k = l+1 := by unfold a; omega
    have h := total a k
    rw [ha, Nat.mul_add, he, Nat.mul_one] at h
    exact ⟨hk, ((entry n k hk a).mp ⟨by omega, by omega⟩).1⟩

private lemma describe (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : d ∈ odds n) :
    0 < width n d ∧ ∃ l, width n d < l ∧ width n d * l = 2*n ∧
      (width n d + l)%2 = 1 ∧ (d = width n d ∨ d = l) := by
  obtain ⟨⟨e, he⟩, u, hu⟩ := hd
  have hp : 0 < d := by omega
  have he' : 0 < e := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < d*e)
  have hh : 2*n = d*(2*e) := by rw [he]; ring
  have hw : width n d = min d (2*e) := by
    unfold width
    rw [hh, Nat.mul_div_cancel_left _ hp]
  rw [hw]
  by_cases h : d ≤ 2*e
  · rw [min_eq_left h]
    exact ⟨hp, 2*e, by omega, hh.symm, by omega, Or.inl rfl⟩
  · rw [min_eq_right (by omega : 2*e ≤ d)]
    exact ⟨by omega, d, by omega, by rw [mul_comm, hh], by omega, Or.inr rfl⟩

private lemma fromOdd (n d e : ℕ) (ho : d%2 = 1) (he : e%2 = 0)
    (hm : d*e = 2*n) : d ∈ odds n ∧ width n d = min d e := by
  have hp : 0 < d := by omega
  have hh : e = 2*(e/2) := by omega
  refine ⟨⟨⟨e/2, ?_⟩, d/2, by omega⟩, ?_⟩
  · nlinarith [congrArg (d * ·) hh]
  · unfold width
    rw [← hm, Nat.mul_div_cancel_left _ hp]

private lemma correspondence (n : ℕ) (hn : 0 < n) :
    Set.BijOn (width n) (odds n) (columns n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    obtain ⟨hp,l,hl,hm,ho,_⟩ := describe n hn d hd
    exact (factors n _ hp).mpr ⟨l,hl,hm,ho⟩
  · intro d hd e he hw
    obtain ⟨hp,l,_,hm,ho,hd'⟩ := describe n hn d hd
    obtain ⟨_,r,_,hr,_,he'⟩ := describe n hn e he
    rw [← hw] at hr he'
    have : l = r := Nat.eq_of_mul_eq_mul_left hp (hm.trans hr.symm)
    obtain ⟨u,hu⟩ := hd.2
    obtain ⟨v,hv⟩ := he.2
    omega
  · intro k hk
    obtain ⟨l,hl,hm,ho⟩ := (factors n k hk.1).mp hk
    by_cases h : k%2 = 1
    · obtain ⟨hd,hw⟩ := fromOdd n k l h (by omega) hm
      exact ⟨k, hd, hw.trans (min_eq_left hl.le)⟩
    · obtain ⟨hd,hw⟩ := fromOdd n l k (by omega) (by omega) (by rw [mul_comm, hm])
      exact ⟨l, hd, hw.trans (min_eq_right hl.le)⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a211343_c2.main := by
  intro n hn
  have bij := correspondence n hn
  have eq : {k : ℕ | 0 < k ∧ ∃ a, Parts n k a} = columns n := by
    ext k
    constructor
    · rintro ⟨hk,a,ha⟩
      exact ⟨hk, ((entry n k hk a).mp ha).1⟩
    · intro h
      exact ⟨h.1, T n k, (entry n k h.1 _).mpr ⟨h.2,rfl⟩⟩
  have ne : (columns n).Nonempty :=
    ⟨width n 1, bij.mapsTo (show 1 ∈ odds n from ⟨one_dvd _, 0, rfl⟩)⟩
  have bd : BddAbove (columns n) := by
    refine ⟨2*n, ?_⟩
    intro k hk
    obtain ⟨l,hl,hm,_⟩ := (factors n k hk.1).mp hk
    exact Nat.le_of_dvd (by omega) ⟨l,hm.symm⟩
  have last : IsGreatest (columns n) (A109814 n) := by
    unfold A109814
    rw [eq]
    exact ⟨Nat.sSup_mem ne bd, fun _ h => le_csSup bd h⟩
  exact ⟨entry n, last, bij, bij.image_eq.symm ▸ last⟩
