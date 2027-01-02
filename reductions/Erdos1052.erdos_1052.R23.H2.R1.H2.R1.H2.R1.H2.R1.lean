import OMAReductions.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1

-- Credit: @Qwert-ly

/-! Separate the simple primes according to the source that consumes them.
The two square equations can be tested before choosing the dyadic exponent.
Here l counts copies of q reached from the smaller square, and b counts
copies of p reached from the larger one. -/

namespace OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

private def bases (T : Finset ℕ) : ℕ := ∏ r ∈ T, r

private def successors (T : Finset ℕ) : ℕ := ∏ r ∈ T, (r + 1)

variable {U T : Finset ℕ} {p q a n : ℕ}

private lemma bases_pos (h : ∀ r ∈ T, Nat.Prime r) : 0 < bases T := by
  unfold bases
  exact prod_pos fun r hr => (h r hr).pos

/-- Record a source for each current prime divisor. This lets the original
closure predicate follow the calculation even when two factors are multiplied. -/
private def tracked (C : ℕ → Prop) (x : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ x → ∃ m, C m ∧ r ∣ m

/-- Consume simple divisors until the residual factor is coprime to all
remaining bases. The closure condition prevents a return to p. -/
private lemma consume (hu : ∀ r ∈ U, Nat.Prime r) (hp : p.Prime)
    (C : ℕ → Prop) (hc : C n) (avoid : ∀ m, C m → ¬p ∣ m)
    (step : ∀ m, C m → ∀ r ∈ U, r ∣ m → C (r + 1)) :
    ∃ (A : Finset ℕ) (x : ℕ), A ⊆ U ∧ n * successors A = x * bases A ∧
      ¬p ∣ x ∧ x.Coprime (bases (U \ A)) := by
  classical
  let F := U.powerset.filter fun A =>
    ∃ x, n * successors A = x * bases A ∧ tracked C x
  have hF : F.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), n, ?_, ?_⟩⟩
    · simp [successors, bases]
    · exact fun _ _ hd => ⟨n, hc, hd⟩
  obtain ⟨A, hA, hmax⟩ := exists_max_image F Finset.card hF
  obtain ⟨hsub, x, he, ht⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp hsub
  refine ⟨A, x, hs, he, ?_, ?_⟩
  · intro hd
    obtain ⟨m, hm, hd'⟩ := ht p hp hd
    exact avoid m hm hd'
  unfold bases
  apply Nat.coprime_prod_right_iff.mpr
  intro r hr
  obtain ⟨hrU, hrA⟩ := mem_sdiff.mp hr
  apply Nat.Coprime.symm
  apply (hu r hrU).coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨m, hm, hrm⟩ := ht r (hu r hrU) hd
  have hnext := step m hm r hrU hrm
  obtain ⟨d, hd⟩ := hd
  have hins : insert r A ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hrU hs), d * (r + 1), ?_, ?_⟩
    · unfold successors bases at he ⊢
      rw [prod_insert hrA, prod_insert hrA, mul_left_comm n, he, hd]
      ac_rfl
    · intro t hprime hdiv
      rcases hprime.dvd_mul.mp hdiv with h | h
      · exact ht t hprime (by rw [hd]; exact dvd_mul_of_dvd_right h r)
      · exact ⟨r + 1, hnext, h⟩
  have hle := hmax _ hins
  rw [card_insert_of_notMem hrA] at hle
  omega

/-- Strip off one square and its simple descendants. Only the other
square base and powers of two can remain in their product. -/
private lemma split_square {w c : ℕ} (hu : ∀ r ∈ U, Nat.Prime r)
    (hp : p.Prime) (hq : q.Prime)
    (safe : ∃ C : ℕ → Prop, C (p ^ 2 + 1) ∧ (∀ m, C m → ¬p ∣ m) ∧
      (∀ m, C m → ∀ r ∈ U, r ∣ m → C (r + 1)))
    (eqn : (p ^ 2 + 1) * w * successors U = 2 ^ a * q ^ 2 * p ^ c * bases U) :
    ∃ (A : Finset ℕ) (i l : ℕ), A ⊆ U ∧ i ≤ a ∧ l ≤ 2 ∧
      (p ^ 2 + 1) * successors A = 2 ^ i * q ^ l * bases A ∧
      w * successors (U \ A) = 2 ^ (a - i) * q ^ (2 - l) * p ^ c * bases (U \ A) := by
  obtain ⟨C, hc, avoid, step⟩ := safe
  obtain ⟨A, x, hs, he, hn, hcop⟩ := consume hu hp C hc avoid step
  have hrest : x * (w * successors (U \ A)) = 2 ^ a * q ^ 2 * p ^ c * bases (U \ A) := by
    apply Nat.mul_right_cancel (bases_pos (T := A) fun r hr => hu r (hs hr))
    calc
      _ = x * bases A * (w * successors (U \ A)) := by ac_rfl
      _ = (p ^ 2 + 1) * w * (successors (U \ A) * successors A) := by rw [← he]; ac_rfl
      _ = _ := by
        unfold successors bases at eqn ⊢
        rw [prod_sdiff hs, eqn, ← prod_sdiff (f := fun r => r) hs]
        ac_rfl
  have hd : x ∣ 2 ^ a * q ^ 2 := by
    apply ((hp.coprime_iff_not_dvd.mpr hn).symm.pow_right c).dvd_mul_right.mp
    apply hcop.dvd_mul_right.mp
    rw [← hrest]
    exact dvd_mul_right _ _
  obtain ⟨u, v, hu', hv, huv⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, hi, hi'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu'
  obtain ⟨l, hl, hl'⟩ := (Nat.dvd_prime_pow hq).mp hv
  rw [hi', hl'] at huv
  rw [huv] at he hrest
  refine ⟨A, i, l, hs, hi, hl, he, ?_⟩
  have hq0 := hq.pos
  apply Nat.mul_left_cancel (show 0 < 2 ^ i * q ^ l by positivity)
  rw [hrest]
  calc
    _ = (2 ^ i * 2 ^ (a - i)) * (q ^ l * q ^ (2 - l)) * p ^ c * bases (U \ A) := by
      rw [← pow_add, ← pow_add, Nat.add_sub_of_le hi, Nat.add_sub_of_le hl]
    _ = _ := by ac_rfl

/-- The maximum prime cannot divide any of the simple successors. -/
private lemma support_bound {m : ℕ} (ht : ∀ r ∈ T, Nat.Prime r ∧ Odd r)
    (hn : 0 < n) (eqn : n * successors T = m * bases T) :
    ∀ r ∈ T, (Even n → 2 * r ≤ n) ∧ r ≤ n := by
  intro r hr
  let t := T.max' ⟨r, hr⟩
  have hmem : t ∈ T := max'_mem T ⟨r, hr⟩
  obtain ⟨hprime, ho⟩ := ht t hmem
  have hcop : t.Coprime (successors T) := by
    unfold successors
    apply Nat.coprime_prod_right_iff.mpr
    intro x hx
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    have hle : x ≤ t := le_max' T x hx
    have htwo := ho.coprime_two_left.mul_dvd_of_dvd_of_dvd (ht x hx).2.add_one.two_dvd hd
    have hsmall := Nat.le_of_dvd (Nat.succ_pos x) htwo
    have := hprime.one_lt
    omega
  have hd : t ∣ n := by
    apply hcop.dvd_mul_right.mp
    rw [eqn]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) hmem) m
  have hle : r ≤ t := le_max' T r hr
  refine ⟨fun he => ?_, hle.trans (Nat.le_of_dvd hn hd)⟩
  exact (Nat.mul_le_mul_left 2 hle).trans
    (Nat.le_of_dvd hn (ho.coprime_two_left.mul_dvd_of_dvd_of_dvd he.two_dvd hd))

/-- Each simple successor costs at least one factor of two, and
replacing r by r + 1 increases a product by at most a factor of two. -/
private lemma limits {d i m : ℕ} (ht : ∀ r ∈ T, Nat.Prime r ∧ Odd r)
    (hn : 2 ^ d ∣ n) (hm : Nat.Coprime 2 m)
    (eqn : n * successors T = 2 ^ i * m * bases T) :
    d + T.card ≤ i ∧ 2 ^ d * m ≤ n ∧ n ≤ 2 ^ i * m := by
  have hb := bases_pos (T := T) fun r hr => (ht r hr).1
  have hc : Nat.Coprime 2 (bases T) := by
    unfold bases
    exact Nat.coprime_prod_right_iff.mpr fun r hr => (ht r hr).2.coprime_two_left
  have hd : 2 ^ T.card ∣ successors T := by
    unfold successors
    rw [← prod_const]
    exact prod_dvd_prod_of_dvd (fun _ => 2) (fun r => r + 1) fun r hr =>
      (ht r hr).2.add_one.two_dvd
  have hdi : 2 ^ (d + T.card) ∣ 2 ^ i := by
    apply ((hm.mul_right hc).pow_left (d + T.card)).dvd_mul_right.mp
    rw [← mul_assoc, ← eqn, pow_add]
    exact mul_dvd_mul hn hd
  have hi := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdi
  have hu : successors T ≤ 2 ^ T.card * bases T := by
    unfold successors bases
    rw [← prod_const, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro r hr
    have := (ht r hr).1.pos
    omega
  have hl : bases T ≤ successors T := by
    unfold bases successors
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun r _ => Nat.le_succ r)
  refine ⟨hi, ?_, Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left n hl).trans_eq eqn) hb⟩
  refine Nat.le_of_mul_le_mul_right ?_ (show 0 < 2 ^ T.card * bases T by positivity)
  calc
    _ = 2 ^ (d + T.card) * m * bases T := by rw [pow_add]; ac_rfl
    _ ≤ 2 ^ i * m * bases T :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hi))
    _ = n * successors T := eqn.symm
    _ ≤ _ := Nat.mul_le_mul_left _ hu

private lemma at_most_one {l : ℕ} (hpq : p < q) (hl : l ≤ 2)
    (h : 2 * q ^ l ≤ p ^ 2 + 1) : l ≤ 1 := by
  by_contra hn
  have he : l = 2 := by omega
  rw [he, sq, sq] at h
  have hh := Nat.mul_le_mul (show p + 1 ≤ q from hpq) (show p + 1 ≤ q from hpq)
  rw [add_mul, mul_add, one_mul, mul_one] at hh
  omega

private lemma deficient {i j k m : ℕ} (ha : i + j + k = a + 1)
    (h : 2 ^ a + 1 ≤ 2 ^ k * m) : 2 ^ (i + j) < 2 * m := by
  suffices 2 ^ (i + j) * 2 ^ k < 2 * m * 2 ^ k from Nat.lt_of_mul_lt_mul_right this
  calc
    _ = 2 ^ a * 2 := by rw [← pow_add, ha, pow_succ]
    _ < 2 ^ k * m * 2 := Nat.mul_lt_mul_of_pos_right h (by decide)
    _ = _ := by ac_rfl

/-- The square and dyadic equations with their common bounds, before
splitting into the small and large base cases. -/
private def Ready (a : ℕ) : Prop :=
  ∃ (p q i j l b k : ℕ) (A B D : Finset ℕ),
    p.Prime ∧ Odd p ∧ q.Prime ∧ Odd q ∧ p < q ∧
    Disjoint A B ∧ (∀ r ∈ A ∪ B, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q) ∧
    l ≤ 1 ∧ b ≤ 2 ∧ 1 + A.card ≤ i ∧ 1 + B.card ≤ j ∧
    (∀ r ∈ A, 2 * r ≤ p ^ 2 + 1) ∧ (∀ r ∈ B, 2 * r ≤ q ^ 2 + 1) ∧
    2 * q ^ l ≤ p ^ 2 + 1 ∧ 2 * p ^ b ≤ q ^ 2 + 1 ∧
    (p ^ 2 + 1) * (∏ r ∈ A, (r + 1)) = 2 ^ i * q ^ l * (∏ r ∈ A, r) ∧
    (q ^ 2 + 1) * (∏ r ∈ B, (r + 1)) = 2 ^ j * p ^ b * (∏ r ∈ B, r) ∧
    2 ^ (i + j) < 2 * (q ^ (2 - l) * p ^ (2 - b)) ∧
    4 ≤ a ∧ i + j + k = a + 1 ∧ D.card ≤ k ∧
    Disjoint A D ∧ Disjoint B D ∧
    (∀ r ∈ D, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q ∧ r ≤ 2 ^ a + 1) ∧
    q ^ (2 - l) * p ^ (2 - b) ≤ 2 ^ a + 1 ∧
    (2 ^ a + 1) * (∏ r ∈ D, (r + 1)) =
      2 ^ k * (q ^ (2 - l) * p ^ (2 - b)) * (∏ r ∈ D, r)

private lemma collect_bounds
    {i j k l b : ℕ} {A B D : Finset ℕ}
    (hp : p.Prime) (op : Odd p) (hq : q.Prime) (oq : Odd q) (hlt : p < q)
    (ha : 4 ≤ a) (hab : Disjoint A B) (had : Disjoint A D) (hbd : Disjoint B D)
    (hs : ∀ r ∈ A ∪ B, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q)
    (ht : ∀ r ∈ D, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q)
    (hl : l ≤ 2) (hb : b ≤ 2) (he : i + j + k = a + 1)
    (ea : (p ^ 2 + 1) * successors A = 2 ^ i * q ^ l * bases A)
    (eb : (q ^ 2 + 1) * successors B = 2 ^ j * p ^ b * bases B)
    (ed : (2 ^ a + 1) * successors D = 2 ^ k * (q ^ (2 - l) * p ^ (2 - b)) * bases D) : Ready a := by
  have pa : ∀ r ∈ A, Nat.Prime r ∧ Odd r := by
    intro r hr
    have h := hs r (mem_union_left _ hr)
    exact ⟨h.1, h.2.1⟩
  have pb : ∀ r ∈ B, Nat.Prime r ∧ Odd r := by
    intro r hr
    have h := hs r (mem_union_right _ hr)
    exact ⟨h.1, h.2.1⟩
  have pd : ∀ r ∈ D, Nat.Prime r ∧ Odd r :=
    fun r hr => ⟨(ht r hr).1, (ht r hr).2.1⟩
  have evp : Even (p ^ 2 + 1) := op.pow.add_one
  have evq : Even (q ^ 2 + 1) := oq.pow.add_one
  obtain ⟨hi, hqsize, _⟩ := limits (d := 1) pa (by rw [pow_one]; exact evp.two_dvd)
    (oq.coprime_two_left.pow_right l) ea
  obtain ⟨hj, hpsize, _⟩ := limits (d := 1) pb (by rw [pow_one]; exact evq.two_dvd)
    (op.coprime_two_left.pow_right b) eb
  rw [pow_one] at hqsize hpsize
  have hl' := at_most_one hlt hl hqsize
  obtain ⟨hk, hsize, hupper⟩ := limits (d := 0) pd (by rw [pow_zero]; exact one_dvd _)
    ((oq.coprime_two_left.pow_right _).mul_right (op.coprime_two_left.pow_right _)) ed
  rw [zero_add] at hk
  rw [pow_zero, one_mul] at hsize
  have hdef := deficient he hupper
  have ra : ∀ r ∈ A, 2 * r ≤ p ^ 2 + 1 :=
    fun r hr => (support_bound pa (Nat.succ_pos _) ea r hr).1 evp
  have rb : ∀ r ∈ B, 2 * r ≤ q ^ 2 + 1 :=
    fun r hr => (support_bound pb (Nat.succ_pos _) eb r hr).1 evq
  have rd : ∀ r ∈ D, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q ∧ r ≤ 2 ^ a + 1 := by
    intro r hr
    obtain ⟨hrp, hro, hr1, hr2⟩ := ht r hr
    exact ⟨hrp, hro, hr1, hr2, (support_bound pd (Nat.succ_pos _) ed r hr).2⟩
  exact ⟨p, q, i, j, l, b, k, A, B, D, hp, op, hq, oq, hlt, hab, hs, hl', hb, hi, hj,
    ra, rb, hqsize, hpsize, ea, eb, hdef, ha, he, hk, had, hbd, rd, hsize, ed⟩

private lemma ordered
    {S : Finset ℕ} {e : ℕ → ℕ}
    (ha : 4 ≤ a) (prime : ∀ r ∈ S, Nat.Prime r) (odd : ∀ r ∈ S, Odd r)
    (pos : ∀ r ∈ S, 0 < e r)
    (eqn : (2 ^ a + 1) * (∏ r ∈ S, (r ^ e r + 1)) = 2 ^ (a + 1) * (∏ r ∈ S, r ^ e r))
    (safe : ∀ r ∈ S, e r = 2 → ∃ C : ℕ → Prop, C (r ^ 2 + 1) ∧
      (∀ n, C n → ¬r ∣ n) ∧ (∀ n, C n → ∀ t ∈ S, e t = 1 → t ∣ n → C (t + 1)))
    (hlt : p < q) (hs : (S.filter fun r => 2 ≤ e r) = {p, q})
    (ep : e p = 2) (eq : e q = 2) : Ready a := by
  have hsub : ({p, q} : Finset ℕ) ⊆ S := by rw [← hs]; exact filter_subset _ S
  have hp : p ∈ S := hsub (by simp)
  have hq : q ∈ S := hsub (by simp)
  let U := S \ {p, q}
  have us : U ⊆ S := fun _ hr => (mem_sdiff.mp hr).1
  have simple (r : ℕ) (hr : r ∈ U) : e r = 1 := by
    have hn : ¬2 ≤ e r := by
      intro h
      apply (mem_sdiff.mp hr).2
      rw [← hs]
      exact mem_filter.mpr ⟨us hr, h⟩
    have := pos r (us hr)
    omega
  have good (r : ℕ) (hr : r ∈ U) : Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q := by
    have hn : r ∉ ({p, q} : Finset ℕ) := (mem_sdiff.mp hr).2
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact ⟨prime r (us hr), odd r (us hr), hn⟩
  have closed (r : ℕ) (hr : r ∈ S) (he : e r = 2) (V : Finset ℕ) (hv : V ⊆ U) :
      ∃ C : ℕ → Prop, C (r ^ 2 + 1) ∧ (∀ n, C n → ¬r ∣ n) ∧
        (∀ n, C n → ∀ t ∈ V, t ∣ n → C (t + 1)) := by
    obtain ⟨C, hc, hn, step⟩ := safe r hr he
    exact ⟨C, hc, hn, fun n h t ht => step n h t (us (hv ht)) (simple t (hv ht))⟩
  have start : (p ^ 2 + 1) * ((q ^ 2 + 1) * (2 ^ a + 1)) * successors U =
      2 ^ (a + 1) * q ^ 2 * p ^ 2 * bases U := by
    have hx : ∀ r ∈ U, r ^ e r = r := fun r hr => by rw [simple r hr, pow_one]
    have hy : ∀ r ∈ U, r ^ e r + 1 = r + 1 := fun r hr => by rw [hx r hr]
    have hne : p ∉ ({q} : Finset ℕ) := fun h => hlt.ne (mem_singleton.mp h)
    rw [← prod_sdiff (f := fun r => r ^ e r + 1) hsub,
      ← prod_sdiff (f := fun r => r ^ e r) hsub,
      prod_insert hne, prod_insert hne, prod_singleton, prod_singleton,
      ep, eq, prod_congr rfl hy, prod_congr rfl hx] at eqn
    unfold successors bases U
    simpa only [mul_assoc, mul_left_comm, mul_comm] using eqn
  obtain ⟨A, i, l, hA, hi, hl, ea, remain⟩ :=
    split_square (fun r hr => (good r hr).1) (prime p hp) (prime q hq)
      (closed p hp ep U (Finset.Subset.refl U)) start
  let V := U \ A
  have vu : V ⊆ U := fun _ hr => (mem_sdiff.mp hr).1
  have second : (q ^ 2 + 1) * (2 ^ a + 1) * successors V =
      2 ^ (a + 1 - i) * p ^ 2 * q ^ (2 - l) * bases V := by
    unfold V
    rw [remain]
    ac_rfl
  obtain ⟨B, j, b, hB, hj, hb, eb, last⟩ :=
    split_square (fun r hr => (good r (vu hr)).1) (prime q hq) (prime p hp)
      (closed q hq eq V vu) second
  let D := V \ B
  have dv : D ⊆ V := fun _ hr => (mem_sdiff.mp hr).1
  have ed : (2 ^ a + 1) * successors D =
      2 ^ (a + 1 - i - j) * (q ^ (2 - l) * p ^ (2 - b)) * bases D := by
    unfold D
    rw [last]
    ac_rfl
  have hd : Disjoint A V := disjoint_sdiff
  have hsum : i + j + (a + 1 - i - j) = a + 1 := by omega
  refine collect_bounds (A := A) (B := B) (D := D)
    (prime p hp) (odd p hp) (prime q hq) (odd q hq)
    hlt ha (hd.mono_right hB) (hd.mono_right dv) disjoint_sdiff ?_
    (fun r hr => good r (vu (dv hr))) hl hb hsum ea eb ed
  intro r hr
  rcases mem_union.mp hr with hr | hr
  · exact good r (hA hr)
  · exact good r (vu (hB hr))

/-- Sieve the two square equations for small p. When l is positive
the first size bound already bounds q, even if q exceeds the cutoff. -/
def H1 : Prop :=
  ∀ (p q i j l b : ℕ) (A B : Finset ℕ),
    p.Prime → Odd p → q.Prime → Odd q → p < q →
    Disjoint A B → (∀ r ∈ A ∪ B, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q) →
    l ≤ 1 → b ≤ 2 → 1 + A.card ≤ i → 1 + B.card ≤ j →
    (∀ r ∈ A, 2 * r ≤ p ^ 2 + 1) → (∀ r ∈ B, 2 * r ≤ q ^ 2 + 1) →
    2 * q ^ l ≤ p ^ 2 + 1 → 2 * p ^ b ≤ q ^ 2 + 1 →
    (p ^ 2 + 1) * (∏ r ∈ A, (r + 1)) = 2 ^ i * q ^ l * (∏ r ∈ A, r) →
    (q ^ 2 + 1) * (∏ r ∈ B, (r + 1)) = 2 ^ j * p ^ b * (∏ r ∈ B, r) →
    2 ^ (i + j) < 2 * (q ^ (2 - l) * p ^ (2 - b)) →
    p < 100000 →
    (p, q) ∈ ([(3, 5), (5, 7), (19, 181), (5, 11), (5, 17), (5, 97), (5, 137),
      (5, 139), (5, 181), (5, 199), (5, 277), (5, 521), (5, 2731), (5, 4219),
      (11, 139), (11, 181), (139, 181), (181, 199), (181, 271)] : List (ℕ × ℕ)) ∨
    (p ∈ ([5, 11, 139, 181, 199, 271] : List ℕ) ∧ l = 0 ∧ 100000 ≤ q)

/-- Complete the dyadic equation for the surviving explicit pairs. -/
def H2 : Prop :=
  ∀ (p q i j l b : ℕ) (A B : Finset ℕ),
    p.Prime → Odd p → q.Prime → Odd q → p < q →
    Disjoint A B → (∀ r ∈ A ∪ B, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q) →
    l ≤ 1 → b ≤ 2 → 1 + A.card ≤ i → 1 + B.card ≤ j →
    (∀ r ∈ A, 2 * r ≤ p ^ 2 + 1) → (∀ r ∈ B, 2 * r ≤ q ^ 2 + 1) →
    2 * q ^ l ≤ p ^ 2 + 1 → 2 * p ^ b ≤ q ^ 2 + 1 →
    (p ^ 2 + 1) * (∏ r ∈ A, (r + 1)) = 2 ^ i * q ^ l * (∏ r ∈ A, r) →
    (q ^ 2 + 1) * (∏ r ∈ B, (r + 1)) = 2 ^ j * p ^ b * (∏ r ∈ B, r) →
    2 ^ (i + j) < 2 * (q ^ (2 - l) * p ^ (2 - b)) →
    ∀ (a k : ℕ) (D : Finset ℕ), 4 ≤ a → i + j + k = a + 1 → D.card ≤ k →
    Disjoint A D → Disjoint B D →
    (∀ r ∈ D, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q ∧ r ≤ 2 ^ a + 1) →
    q ^ (2 - l) * p ^ (2 - b) ≤ 2 ^ a + 1 →
    (2 ^ a + 1) * (∏ r ∈ D, (r + 1)) =
      2 ^ k * (q ^ (2 - l) * p ^ (2 - b)) * (∏ r ∈ D, r) →
    (p, q) ∈ ([(3, 5), (5, 7), (19, 181), (5, 11), (5, 17), (5, 97), (5, 137),
      (5, 139), (5, 181), (5, 199), (5, 277), (5, 521), (5, 2731), (5, 4219),
      (11, 139), (11, 181), (139, 181), (181, 199), (181, 271)] : List (ℕ × ℕ)) →
    a = 6 ∨ a = 18

/-- Small unlinked square with a large second base. -/
def H3 : Prop :=
  ∀ (p q i j l b : ℕ) (A B : Finset ℕ),
    p.Prime → Odd p → q.Prime → Odd q → p < q →
    Disjoint A B → (∀ r ∈ A ∪ B, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q) →
    l ≤ 1 → b ≤ 2 → 1 + A.card ≤ i → 1 + B.card ≤ j →
    (∀ r ∈ A, 2 * r ≤ p ^ 2 + 1) → (∀ r ∈ B, 2 * r ≤ q ^ 2 + 1) →
    2 * q ^ l ≤ p ^ 2 + 1 → 2 * p ^ b ≤ q ^ 2 + 1 →
    (p ^ 2 + 1) * (∏ r ∈ A, (r + 1)) = 2 ^ i * q ^ l * (∏ r ∈ A, r) →
    (q ^ 2 + 1) * (∏ r ∈ B, (r + 1)) = 2 ^ j * p ^ b * (∏ r ∈ B, r) →
    2 ^ (i + j) < 2 * (q ^ (2 - l) * p ^ (2 - b)) →
    ∀ (a k : ℕ) (D : Finset ℕ), 4 ≤ a → i + j + k = a + 1 → D.card ≤ k →
    Disjoint A D → Disjoint B D →
    (∀ r ∈ D, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q ∧ r ≤ 2 ^ a + 1) →
    q ^ (2 - l) * p ^ (2 - b) ≤ 2 ^ a + 1 →
    (2 ^ a + 1) * (∏ r ∈ D, (r + 1)) =
      2 ^ k * (q ^ (2 - l) * p ^ (2 - b)) * (∏ r ∈ D, r) →
    (p ∈ ([5, 11, 139, 181, 199, 271] : List ℕ) ∧ l = 0 ∧ 100000 ≤ q) →
    a = 6 ∨ a = 18

/-- Both bases large. -/
def H4 : Prop :=
  ∀ (p q i j l b : ℕ) (A B : Finset ℕ),
    p.Prime → Odd p → q.Prime → Odd q → p < q →
    Disjoint A B → (∀ r ∈ A ∪ B, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q) →
    l ≤ 1 → b ≤ 2 → 1 + A.card ≤ i → 1 + B.card ≤ j →
    (∀ r ∈ A, 2 * r ≤ p ^ 2 + 1) → (∀ r ∈ B, 2 * r ≤ q ^ 2 + 1) →
    2 * q ^ l ≤ p ^ 2 + 1 → 2 * p ^ b ≤ q ^ 2 + 1 →
    (p ^ 2 + 1) * (∏ r ∈ A, (r + 1)) = 2 ^ i * q ^ l * (∏ r ∈ A, r) →
    (q ^ 2 + 1) * (∏ r ∈ B, (r + 1)) = 2 ^ j * p ^ b * (∏ r ∈ B, r) →
    2 ^ (i + j) < 2 * (q ^ (2 - l) * p ^ (2 - b)) →
    ∀ (a k : ℕ) (D : Finset ℕ), 4 ≤ a → i + j + k = a + 1 → D.card ≤ k →
    Disjoint A D → Disjoint B D →
    (∀ r ∈ D, Nat.Prime r ∧ Odd r ∧ r ≠ p ∧ r ≠ q ∧ r ≤ 2 ^ a + 1) →
    q ^ (2 - l) * p ^ (2 - b) ≤ 2 ^ a + 1 →
    (2 ^ a + 1) * (∏ r ∈ D, (r + 1)) =
      2 ^ k * (q ^ (2 - l) * p ^ (2 - b)) * (∏ r ∈ D, r) →
    100000 ≤ p → a = 6 ∨ a = 18

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 S e a
  dsimp only
  rintro ha prime odd pos eqn safe ⟨p, q, hne, hs, ep, eq⟩
  have ready : Ready a := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact ordered ha prime odd pos eqn safe hlt hs ep eq
    · exact ordered ha prime odd pos eqn safe hlt
        (hs.trans (Finset.pair_comm p q)) eq ep
  obtain ⟨p, q, i, j, l, b, k, A, B, D, hp, op, hq, oq, hlt, hab, hs, hl', hb, hi, hj,
    ra, rb, hqsize, hpsize, ea, eb, hdef, ha, he, hk, had, hbd, rd, hsize, ed⟩ := ready
  rcases lt_or_ge p 100000 with hsmall | hlarge
  · rcases h1 p q i j l b A B hp op hq oq hlt hab hs hl' hb hi hj ra rb hqsize hpsize
      ea eb hdef hsmall with hpair | hsingle
    · exact h2 p q i j l b A B hp op hq oq hlt hab hs hl' hb hi hj ra rb hqsize hpsize
        ea eb hdef a k D ha he hk had hbd rd hsize ed hpair
    · exact h3 p q i j l b A B hp op hq oq hlt hab hs hl' hb hi hj ra rb hqsize hpsize
        ea eb hdef a k D ha he hk had hbd rd hsize ed hsingle
  · exact h4 p q i j l b A B hp op hq oq hlt hab hs hl' hb hi hj ra rb hqsize hpsize
      ea eb hdef a k D ha he hk had hbd rd hsize ed hlarge

end OMA.R_Erdos1052_erdos_1052_R23_H2_R1_H2_R1_H2_R1_H2_R1
