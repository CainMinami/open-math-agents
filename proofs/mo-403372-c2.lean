import OMAStatements.S_mo_403372_c2

namespace OMA.S_mo_403372_c2

open Finset

private def period (s : Finset ℕ) := ∏ p ∈ s, p

private lemma memP {p m : ℕ} :
    p ∈ primes m ↔ 3 ≤ p ∧ p ≤ m ∧ p.Prime := by
  simp [primes, and_assoc]

private lemma subP {a b : ℕ} (h : a ≤ b) : primes a ⊆ primes b := by
  intro p hp
  obtain ⟨l,u,pr⟩ := memP.mp hp
  exact memP.mpr ⟨l, u.trans h, pr⟩

private lemma per_pos (m : ℕ) : 0 < period (primes m) := by
  exact Finset.prod_pos fun p hp => (memP.mp hp).2.2.pos

private lemma den_pos (m : ℕ) : 0 < density (primes m) := by
  apply Finset.prod_pos
  intro p hp
  have h : (3 : ℝ) ≤ p := by exact_mod_cast (memP.mp hp).1
  exact div_pos (by linarith) (by linarith)

private lemma dvd_per {p : ℕ} {s : Finset ℕ} (hp : p ∈ s) : p ∣ period s :=
  dvd_prod_of_mem (fun x => x) hp

private lemma per_dvd {a b : ℕ} (h : a ≤ b) :
    period (primes a) ∣ period (primes b) :=
  prod_dvd_prod_of_subset _ _ (fun x => x) (subP h)

private lemma shift {s : Finset ℕ} {L : ℕ} (hL : period s ∣ L) (i : ℕ) :
    indicator s (L + i) = indicator s i := by
  unfold indicator
  congr 1
  apply propext
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have hd : q ∣ 2 * L := dvd_mul_of_dvd_right ((dvd_per hq).trans hL) _
  rw [show 2 * (L + i + 1) + 1 = 2 * L + (2 * (i + 1) + 1) by ring,
    ← Nat.dvd_add_iff_right hd]

private lemma blocks (f : ℕ → ℝ) (k d : ℕ) :
    ∑ i ∈ range (k * d), f i =
    ∑ j ∈ range k, ∑ i ∈ range d, f (j * d + i) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma coprime_per {s : Finset ℕ} {p : ℕ} (hp : p.Prime) (hn : p ∉ s)
    (hs : ∀ q ∈ s, q.Prime) : p.Coprime (period s) := by
  unfold period
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    rw [prod_insert hq]
    simp only [mem_insert, not_or] at hn
    exact Nat.Coprime.mul_right
      ((Nat.coprime_primes hp (hs q (mem_insert_self _ _))).mpr hn.1)
      (ih hn.2 fun r hr => hs r (mem_insert_of_mem hr))

-- 加入素数 p 时，每个幸存位置的 p 个平移遍历模 p 的剩余类，恰好删去一个。
private lemma column {p : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (hc : p.Coprime (2 * period s)) (i : ℕ) :
    (∑ j ∈ range p, indicator (insert p s) (j * period s + i)) =
      ((p : ℝ) - 1) * indicator s i := by
  let f := fun j : ℕ => (2 * (j * period s + i + 1) + 1) % p
  have hm : Set.MapsTo f (↑(range p) : Set ℕ) ↑(range p) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp.pos)
  have hinj : Set.InjOn f (↑(range p) : Set ℕ) := by
    intro j hj k hk hjk
    have eq : 2 * (j * period s + i + 1) + 1 ≡
        2 * (k * period s + i + 1) + 1 [MOD p] := hjk
    have rearr (x : ℕ) : 2 * (x * period s + i + 1) + 1 =
        2 * period s * x + (2 * (i + 1) + 1) := by ring
    rw [rearr j, rearr k] at eq
    have h := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel (Nat.ModEq.refl _) eq)
    exact h.eq_of_lt_of_lt (mem_range.mp hj) (mem_range.mp hk)
  have hsur := Finset.surjOn_of_injOn_of_card_le f hm hinj le_rfl
  calc
    _ = ∑ r ∈ range p, (indicator s i - if r = 0 then indicator s i else 0) := by
      refine sum_bij (fun j _ => f j) (fun j hj => hm hj)
        (fun _ hj _ hk h => hinj hj hk h) ?_ ?_
      · intro r hr
        obtain ⟨j,hj,he⟩ := hsur hr
        exact ⟨j,hj,he⟩
      · intro j _
        have sh := shift (s := s) (L := j * period s) (dvd_mul_left _ _) i
        dsimp only [f]
        simp only [← Nat.dvd_iff_mod_eq_zero]
        by_cases h : p ∣ 2 * (j * period s + i + 1) + 1
        · simp [indicator, h]
        · rw [if_neg h, sub_zero, ← sh]
          simp [indicator, h]
    _ = _ := by
      rw [sum_sub_distrib, sum_const, sum_ite_eq']
      simp [hp.pos, sub_mul]

private lemma complete {s : Finset ℕ} (hs : ∀ p ∈ s, 3 ≤ p ∧ p.Prime) :
    count s (period s) = (period s : ℝ) * density s := by
  induction s using Finset.induction_on with
  | empty => simp [period, count, indicator, density]
  | @insert p s hn ih =>
    obtain ⟨hl,hp⟩ := hs p (mem_insert_self _ _)
    have ht : ∀ q ∈ s, 3 ≤ q ∧ q.Prime := fun q h => hs q (mem_insert_of_mem h)
    have hc : p.Coprime (2 * period s) :=
      Nat.Coprime.mul_right (hp.coprime_iff_not_dvd.mpr
        (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega))
        (coprime_per hp hn fun q h => (ht q h).2)
    have he : period (insert p s) = p * period s := prod_insert hn
    have hd : density (insert p s) = ((p : ℝ) - 1) / p * density s := prod_insert hn
    rw [he, hd, count, blocks, sum_comm]
    simp_rw [column hp hc]
    rw [← Finset.mul_sum, ← count, ih ht, Nat.cast_mul]
    have h0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp

private lemma exact_count {m L : ℕ} (h : period (primes m) ∣ L) :
    count (primes m) L = (L : ℝ) * density (primes m) := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.mul_comm, count, blocks]
  have eq (j i : ℕ) := shift (s := primes m) (L := j * period (primes m))
    (dvd_mul_left _ _) i
  simp_rw [eq]
  rw [sum_const, card_range, nsmul_eq_mul, ← count,
    complete (fun p hp => ⟨(memP.mp hp).1, (memP.mp hp).2.2⟩), Nat.cast_mul, mul_assoc]


-- 从 10 开始，即使把合数对应的因子也乘进去，连乘消去后仍有足够的下界。
private lemma density_bound {m : ℕ} (hm : 10 ≤ m) :
    4 < (m : ℝ) * density (primes m) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : primes 10 = {3, 5, 7} := by decide
    rw [h]
    norm_num [density]
  | succ m hm ih =>
    have h0 : 0 < (m : ℝ) + 1 := by positivity
    by_cases hp : (m + 1).Prime
    · have h : primes (m + 1) = insert (m + 1) (primes m) := by
        ext q
        simp only [memP, mem_insert]
        by_cases e : q = m + 1
        · subst q
          exact iff_of_true ⟨by omega, le_rfl, hp⟩ (Or.inl rfl)
        · simp only [e, false_or, show q ≤ m + 1 ↔ q ≤ m by omega]
      have hn : m + 1 ∉ primes m := by simp [memP]
      rw [h, density, prod_insert hn, Nat.cast_succ]
      unfold density at ih
      convert ih using 1
      field_simp
      ring
    · have h : primes (m + 1) = primes m := by
        ext q
        simp only [memP]
        by_cases e : q = m + 1
        · simp [e, hp]
        · rw [show q ≤ m + 1 ↔ q ≤ m by omega]
      rw [h, Nat.cast_succ]
      linarith [den_pos m]

private lemma killed {m i d : ℕ} (hd : 1 < d) (ho : d % 2 = 1)
    (hu : d ≤ m) (hdiv : ∀ p ∈ primes m, p ∣ d → p ∣ 2 * (i + 1) + 1) :
    indicator (primes m) i = 0 := by
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
  have h3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! h
    have he : p = 2 := by omega
    rw [he, Nat.dvd_iff_mod_eq_zero] at hpd
    omega
  have hm := memP.mpr ⟨h3, (Nat.le_of_dvd (by omega : 0 < d) hpd).trans hu, hp⟩
  exact if_neg fun h => h p hm (hdiv p hm hpd)

-- 完整周期之后的短前缀没有幸存者。
private lemma above {m L t : ℕ} (hL : period (primes m) ∣ L)
    (hl : 0 < L) (ht : 0 < t) (hm : 2 * t + 1 ≤ m) :
    0 < count (primes m) (L + t) ∧ 1 < R m (L + t) := by
  have he : count (primes m) (L + t) = (L : ℝ) * density (primes m) := by
    rw [count, sum_range_add, ← count, exact_count hL]
    suffices (∑ i ∈ range t, indicator (primes m) (L + i)) = 0 by rw [this, add_zero]
    apply sum_eq_zero
    intro i hi
    rw [shift hL]
    have := mem_range.mp hi
    exact killed (d := 2 * (i + 1) + 1) (by omega) (by omega) (by omega) (fun _ _ h => h)
  have hd := den_pos m
  have hpos : 0 < count (primes m) (L + t) := by rw [he]; positivity
  refine ⟨hpos, (one_lt_div hpos).mpr ?_⟩
  rw [he, Nat.cast_add, add_mul]
  exact lt_add_of_pos_right _ (mul_pos (by exact_mod_cast ht) hd)

-- 完整周期的短后缀中，只有最后两个位置可能幸存。
private lemma below {u N : ℕ} (hu : 5 ≤ u)
    (hL : period (primes (2 * u)) ∣ N + u) :
    0 < count (primes (2 * u)) N ∧ R (2 * u) N < 1 := by
  let s := primes (2 * u)
  have he := exact_count hL
  rw [count, sum_range_add, ← count, Nat.cast_add] at he
  have htail : (∑ i ∈ range u, indicator s (N + i)) ≤ 2 := by
    rw [show u = (u - 2) + 1 + 1 by omega]
    rw [sum_range_succ, sum_range_succ]
    have hz : (∑ i ∈ range (u - 2), indicator s (N + i)) = 0 := by
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      refine killed (d := 2 * u - (2 * i + 3)) (by omega) (by omega) (by omega) ?_
      intro p hp hpd
      have hd : p ∣ 2 * (N + u) := dvd_mul_of_dvd_right ((dvd_per hp).trans hL) _
      apply (Nat.dvd_add_iff_left hpd).mpr
      rwa [show 2 * (N + i + 1) + 1 + (2 * u - (2 * i + 3)) = 2 * (N + u) by omega]
    rw [hz]
    unfold indicator
    split_ifs <;> norm_num
  have hb := density_bound (m := 2 * u) (by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hb
  have hlt : (N : ℝ) * density s < count s N := by
    change count s N + _ = ((N : ℝ) + u) * density s at he
    change 4 < 2 * (u : ℝ) * density s at hb
    linarith
  have hpos := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg N) (den_pos (2 * u)).le) hlt
  exact ⟨hpos, (div_lt_one hpos).mpr hlt⟩


-- 构造任意大的 x，使 x + t 为周期的倍数。
private lemma offset (m t A : ℕ) :
    ∃ x : ℕ, A < x ∧ period (primes m) ∣ x + t := by
  let k := A + t + 1
  have h : k ≤ k * period (primes m) := Nat.le_mul_of_pos_right k (per_pos m)
  refine ⟨k * period (primes m) - t, ?_, ?_⟩
  · unfold k at *
    omega
  · rw [Nat.sub_add_cancel (show t ≤ k * period (primes m) by unfold k at *; omega)]
    exact dvd_mul_left _ _

private lemma prime_cut {m y : ℕ} (hy : y ∈ primes m) :
    ∃ b : ℕ, y ≤ b ∧ b ≤ m ∧ b.Prime ∧ primes b = primes m := by
  have hn : (primes m).Nonempty := ⟨y,hy⟩
  let b := (primes m).max' hn
  have hb : b ∈ primes m := max'_mem _ hn
  obtain ⟨_,hle,hpr⟩ := memP.mp hb
  refine ⟨b, le_max' _ _ hy, hle, hpr, Subset.antisymm (subP hle) ?_⟩
  intro q hq
  exact memP.mpr ⟨(memP.mp hq).1, le_max' _ _ hq, (memP.mp hq).2.2⟩

end OMA.S_mo_403372_c2

open OMA.S_mo_403372_c2

theorem OMA.solution : type_of% @OMA.S_mo_403372_c2.main := by
  intro B N₀
  obtain ⟨a,ha,hpa⟩ := Nat.exists_infinite_primes (B + 3)
  obtain ⟨y,hy,hpy⟩ := Nat.exists_infinite_primes (a + 1)
  -- 让 N 对三个依次整除的周期分别偏移 +1、-u、+v。
  -- 增大最后一个周期的倍数可保留这些同余关系，同时使 c 落在临界点之前。
  obtain ⟨u,hu,du⟩ := offset a 1 (y + 5)
  have hya : y ∈ primes (2 * u) := memP.mpr ⟨by omega, by omega, hpy⟩
  obtain ⟨b,hb,hbu,hpb,eqb⟩ := prime_cut hya
  obtain ⟨v,hv,dv⟩ := offset (2 * u) u (2 * u)
  obtain ⟨c,hc,hpc⟩ := Nat.exists_infinite_primes (2 * v + 1)
  obtain ⟨L,hL,dL⟩ := offset c 0 (N₀ + c ^ 2)
  rw [Nat.add_zero] at dL
  let N := L + v
  have db : period (primes (2 * u)) ∣ N + u := by
    unfold N
    rw [Nat.add_assoc]
    exact dvd_add ((per_dvd (by omega : 2 * u ≤ c)).trans dL) dv
  have da : period (primes a) ∣ N - 1 := by
    have h := ((per_dvd (by omega : a ≤ 2 * u)).trans db)
    rw [show N - 1 = (N + u) - (u + 1) by omega]
    exact Nat.dvd_sub h du
  have hN : 1 < N := by unfold N; omega
  have ra := above (t := 1) da (by omega) (by decide) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at ra
  have rb := below (by omega : 5 ≤ u) db
  have rc := above (t := v) dL (by omega) (by omega) hc
  have rb' : 0 < count (primes b) N ∧ R b N < 1 := by
    unfold R
    rw [eqb]
    exact rb
  refine ⟨N,a,b,c,?_,by omega,by omega,by omega,?_,hpa,hpb,hpc,
    ra.1,rb'.1,rc.1,ra.2,rb'.2,rc.2⟩ <;> unfold N <;> omega
