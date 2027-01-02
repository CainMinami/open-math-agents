import OMAStatements.S_oeis_a360209

-- Reduction oeis-a360209.R2 of A360209: Lexicographically earliest infinite sequence of distinct positive numbers such that, for n > 2, a(n) shares a factor with a(n-2) +
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a360209_R2

open OMA.S_oeis_a360209

/-!
Fix a prime support S, the set of distinct prime factors of an integer.
Write x, y, z for three consecutive terms. A useful pair has x coprime to
every prime in S and x+y divisible by some p in S.

* At arbitrarily late useful pairs, any finite list of missing integers m
  of support S gives shifted integers m+y supported on S without p. Each
  needs a prime power larger than every difference on the list, so there
  are at most |S|-1 omissions.
* A term z of support S supplies such a pair for S. The second hypothesis
  lets us enlarge S by one prime. Inducting from prime powers gives all
  but finitely many integers of each support.
* A remaining omission would make the predecessors of these terms sparse
  in every polynomial height range. The shifted predecessors have at most
  |S|-1 free exponents, whereas the outputs have |S|. The third hypothesis
  rules out this loss of one exponent.

The shifted smooth integer observation also appears in @bjquinn's
oeis-a360209.R1.H1.R3 and was discussed by @huynd2210 on the board.
-/

/-- For one odd prime at a time, twice the count of divisible adjacent sums
exceeds the count of divisible terms by an unbounded amount. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → p ≠ 2 → ∀ K : ℕ, ∃ N : ℕ,
    ((Finset.range (N+1)).filter fun i => p ∣ a (i+1)).card + K <
      2 * ((Finset.range N).filter fun i => p ∣ a (i+1) + a (i+2)).card

/-- If all sufficiently large integers of support S occur, no prime larger
than every member of S divides the term two places earlier at every late occurrence. -/
def H2 : Prop := ∀ (S : Finset ℕ) (q : ℕ), S.Nonempty → (∀ p ∈ S, Nat.Prime p) →
    q.Prime → (∀ p ∈ S, p < q) →
    (∃ B : ℕ, ∀ z > B, Nat.primeFactors z = S → ∃ n : ℕ, a (n+3) = z) →
    ∀ N : ℕ, ∃ n ≥ N, (a (n+3)).primeFactors = S ∧ ¬ q ∣ a (n+1)

/-- When all sufficiently large integers of support S occur, a positive
fraction of the integers of this support in (B,X] have a predecessor at
most X^C, for arbitrarily large X. Both constants are independent of B. -/
def H3 : Prop := ∀ S : Finset ℕ, 2 ≤ S.card → (∀ p ∈ S, Nat.Prime p) →
    (∃ B : ℕ, ∀ z > B, Nat.primeFactors z = S → ∃ n : ℕ, a (n+3) = z) →
    ∃ C K : ℕ, ∀ B N : ℕ, ∃ X ≥ N, ∃ I : Finset ℕ,
      ((Finset.Ioc B X).filter fun z => z.primeFactors = S).card ≤ K * I.card ∧
      ∀ i ∈ I, B < a (i+3) ∧ a (i+3) ≤ X ∧ (a (i+3)).primeFactors = S ∧ a (i+2) ≤ X^C

-- The prime-power continuation argument and list convention are from
-- @perturbedmuffin's reduction oeis-a360209.R1.
lemma head (k : ℕ) : (terms k).getD 0 0 = a (k+2) := by
  cases k <;> simp [a, terms, List.getD]

lemma prev (k : ℕ) : (terms k).getD 1 0 = a (k+1) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [← show k+2 = k.succ + 1 by omega, ← head]
    simp [terms, List.getD]

lemma step (n : ℕ) : a (n+3) = next (terms n) := by
  rw [a, if_neg (by omega), show n+3-2=n+1 by omega]
  rfl

lemma extend {y m : ℕ} (hy : 0 < y) (hm : 0 < m) (hc : Nat.Coprime m y) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m+y ∧ ¬ p ∣ y := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show m+y ≠ 1 by omega)
  refine ⟨p,hp,hd,fun h => ?_⟩
  exact hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd ((Nat.dvd_add_iff_left h).mpr hd) h : p ∣ 1)

lemma available (L : List ℕ) (hy : 0 < L.getD 0 0)
    (h : ∃ p : ℕ, p.Prime ∧ p ∣ L.getD 1 0 + L.getD 0 0 ∧ ¬p ∣ L.getD 1 0) :
    0 < next L ∧ next L ∉ L ∧ 1 < Nat.gcd (next L) (L.getD 1 0 + L.getD 0 0) ∧
      Nat.gcd (next L) (L.getD 1 0) = 1 ∧
      ∃ q : ℕ, q.Prime ∧ q ∣ next L + L.getD 0 0 ∧ ¬q ∣ L.getD 0 0 := by
  obtain ⟨p,hp,hs,hx⟩ := h
  have hn : ¬p ∣ L.getD 0 0 := fun hd => hx ((Nat.dvd_add_iff_left hd).mpr hs)
  let k := L.sum+1
  have hpos : 0 < p^k := pow_pos hp.pos _
  have hbig : L.sum < p^k := by
    exact Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.one_lt)
  have hf : p^k ∉ L := fun hm => hbig.not_ge (List.le_sum_of_mem hm)
  have hd : p ∣ p^k := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hc := (hp.coprime_iff_not_dvd.mpr hx).pow_left k
  let S := {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 1 0 + L.getD 0 0) ∧
    Nat.gcd m (L.getD 1 0) = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m + L.getD 0 0 ∧ ¬ p ∣ L.getD 0 0}
  change sInf S ∈ S
  apply Nat.sInf_mem
  refine ⟨p^k,hpos,hf,?_,hc.gcd_eq_one,extend hy hpos ((hp.coprime_iff_not_dvd.mpr hn).pow_left k)⟩
  exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpos) (Nat.dvd_gcd hd hs))

lemma rule (n : ℕ) :
    0 < a (n+3) ∧ a (n+3) ∉ terms n ∧ 1 < Nat.gcd (a (n+3)) (a (n+1)+a (n+2)) ∧
    Nat.Coprime (a (n+3)) (a (n+1)) ∧
    ∃ q : ℕ, q.Prime ∧ q ∣ a (n+3)+a (n+2) ∧ ¬ q ∣ a (n+2) := by
  induction n with
  | zero =>
    rw [step, ← prev, ← head]
    exact available _ (by decide) ⟨3,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨p,hp,hd,hn⟩ := ih.2.2.2.2
    rw [step n.succ, ← prev n.succ, ← head n.succ]
    apply available
    · rw [head]; exact ih.1
    · rw [head,prev, Nat.add_comm (a (n.succ+1))]
      exact ⟨p,hp,hd,hn⟩

lemma appears (k m : ℕ) : m ∈ terms k ↔ ∃ i ≤ k+1, a (i+1) = m := by
  induction k with
  | zero =>
    constructor
    · simp only [terms,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl)
      · exact ⟨1,le_rfl,rfl⟩
      · exact ⟨0,by omega,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      interval_cases i <;> decide
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← step]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨k+2,by omega,rfl⟩
      · exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,hi,he⟩
      by_cases ht : i = k+2
      · subst i
        exact Or.inl he.symm
      · exact Or.inr ⟨i,by omega,he⟩

lemma pos (i : ℕ) : 0 < a (i+1) := by
  match i with
  | 0 => exact Nat.zero_lt_one
  | 1 => exact Nat.zero_lt_succ 1
  | k+2 => exact (rule k).1

lemma distinct {i j : ℕ} (h : i < j) : a (i+1) ≠ a (j+1) := by
  match j with
  | 0 => omega
  | 1 =>
    have : i = 0 := by omega
    subst i
    exact (by decide : 1 ≠ (2 : ℕ))
  | k+2 =>
    intro he
    exact (rule k).2.1 ((appears k _).mpr ⟨i,by omega,he⟩)

lemma inject : Function.Injective (fun i => a (i+1)) := by
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct h e).elim
  · exact h
  · exact (distinct h e.symm).elim

lemma escapes (m : ℕ) : ∃ B, ∀ i ≥ B, m < a (i+1) := by
  obtain ⟨b,hb⟩ := ((Set.finite_Iic m).preimage inject.injOn).bddAbove
  refine ⟨b+1,fun i hi => ?_⟩
  by_contra! h
  exact (Nat.not_succ_le_self b) (hi.trans (hb (show i ∈ (fun j => a (j+1)) ⁻¹' Set.Iic m from h)))

lemma force {m n : ℕ} (hm : 0 < m) (hx : m.Coprime (a (n+1)))
    (hs : 1 < Nat.gcd m (a (n+1)+a (n+2)))
    (he : ∃ q : ℕ, q.Prime ∧ q ∣ m+a (n+2) ∧ ¬q ∣ a (n+2))
    (hz : m < a (n+3)) : ∃ i : ℕ, a (i+1) = m := by
  by_contra hm'
  have hn : m ∉ terms n := by
    intro h
    obtain ⟨i,_,hi⟩ := (appears n m).mp h
    exact hm' ⟨i,hi⟩
  rw [step] at hz
  apply hz.not_ge
  unfold next
  apply Nat.sInf_le
  simp only [Set.mem_ofPred_eq,prev,head]
  exact ⟨hm,hn,hs,hx.gcd_eq_one,he⟩

lemma skip (n : ℕ) : ¬ 2 ∣ a (n+1) ∨ ¬ 2 ∣ a (n+3) := by
  by_cases h : 2 ∣ a (n+1)
  · right
    intro h'
    have hd := Nat.dvd_gcd h' h
    rw [(rule n).2.2.2.1.gcd_eq_one] at hd
    omega
  · exact Or.inl h

lemma oddPair (n : ℕ) : ∃ j, n ≤ j ∧ j ≤ n+3 ∧ ¬ 2 ∣ a (j+1) ∧ ¬ 2 ∣ a (j+2) := by
  have h0 := skip n
  have h1 : ¬ 2 ∣ a (n+2) ∨ ¬ 2 ∣ a (n+4) := skip (n+1)
  have h2 : ¬ 2 ∣ a (n+3) ∨ ¬ 2 ∣ a (n+5) := skip (n+2)
  by_cases h : ¬ 2 ∣ a (n+1) ∧ ¬ 2 ∣ a (n+2)
  · exact ⟨n,le_rfl,by omega,h⟩
  by_cases h' : ¬ 2 ∣ a (n+2) ∧ ¬ 2 ∣ a (n+3)
  · exact ⟨n+1,by omega,by omega,h'⟩
  by_cases h'' : ¬ 2 ∣ a (n+3) ∧ ¬ 2 ∣ a (n+4)
  · exact ⟨n+2,by omega,by omega,h''⟩
  exact ⟨n+3,by omega,le_rfl,show ¬ 2 ∣ a (n+4) ∧ ¬ 2 ∣ a (n+5) by omega⟩

lemma share {p m x : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m) (hpx : p ∣ x) :
    1 < Nat.gcd m x :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hpx))

lemma powers {p : ℕ} (hp : p.Prime)
    (recur : ∀ N : ℕ, ∃ n ≥ N, ¬p ∣ a (n+1) ∧ p ∣ a (n+1) + a (n+2)) (k : ℕ) :
    ∃ i : ℕ, a (i+1) = p^k := by
  by_cases hk : k = 0
  · subst k
    exact ⟨0,by rw [pow_zero]; rfl⟩
  obtain ⟨N,hN⟩ := escapes (p^k)
  obtain ⟨n,hn,hx,hs⟩ := recur N
  have hy : ¬p ∣ a (n+2) := fun h => hx ((Nat.dvd_add_iff_left h).mpr hs)
  have hm := pow_pos hp.pos k
  refine force (n:=n) hm ((hp.coprime_iff_not_dvd.mpr hx).pow_left k)
    (share hp hm (dvd_pow_self p hk) hs) ?_ (hN (n+2) (by omega))
  exact extend (pos (n+1)) hm ((hp.coprime_iff_not_dvd.mpr hy).pow_left k)

-- Every power of two occurs unconditionally.
lemma twoPower (k : ℕ) : ∃ i : ℕ, a (i+1) = 2^k := by
  apply powers Nat.prime_two _ k
  intro N
  obtain ⟨n,hn,_,hx,hy⟩ := oddPair N
  exact ⟨n,hn,hx,by omega⟩

lemma permutation (h : ∀ m : ℕ, 0 < m → ∃ i : ℕ, a (i+1) = m) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  refine ⟨?_,?_,?_⟩
  · rintro (_|n) hn
    · exact (Nat.not_succ_le_zero _ hn).elim
    · exact pos n
  · rintro (_|i) hi (_|j) hj e
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact (Nat.not_succ_le_zero _ hj).elim
    · exact congrArg Nat.succ (inject e)
  · intro m hm
    obtain ⟨i,hi⟩ := h m hm
    exact ⟨i+1, Nat.succ_le_succ (Nat.zero_le i), hi⟩

lemma root_of_step (n : ℕ) : ∃ p ∈ (a (n+3)).primeFactors, p ∣ a (n+1) + a (n+2) := by
  obtain ⟨hz,_,hs,_⟩ := rule n
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hs)
  obtain ⟨hdz,hds⟩ := Nat.dvd_gcd_iff.mp hd
  exact ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hdz,hz.ne'⟩,hds⟩

lemma off (n : ℕ) {q : ℕ} (hq : q ∈ (a (n+3)).primeFactors) : ¬q ∣ a (n+1) := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  intro hx
  have hg := Nat.dvd_gcd hd hx
  rw [(rule n).2.2.2.1.gcd_eq_one] at hg
  exact hp.not_dvd_one hg

-- At a late eligible sum for a missed m, all the primes of m+y divide m
-- and at least the active prime is absent.
lemma obstruction {m n p : ℕ} (hm : 0 < m) (hn : ¬ ∃ i : ℕ, a (i+1) = m)
    (hz : m < a (n+3)) (hx : ∀ q ∈ m.primeFactors, ¬ q ∣ a (n+1))
    (hp : p ∈ m.primeFactors) (hs : p ∣ a (n+1) + a (n+2)) :
    (m+a (n+2)).primeFactors ⊆ m.primeFactors.erase p := by
  have hc : m.Coprime (a (n+1)) :=
    Nat.coprime_of_dvd fun q hq hd => hx q (Nat.mem_primeFactors.mpr ⟨hq,hd,hm.ne'⟩)
  obtain ⟨hpp,hpm,_⟩ := Nat.mem_primeFactors.mp hp
  intro q hq
  obtain ⟨hqp,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hy : q ∣ a (n+2) := by
    by_contra hy
    exact hn (force hm hc (share hpp hm hpm hs) ⟨q,hqp,hd,hy⟩ hz)
  refine Finset.mem_erase.mpr ⟨?_,Nat.mem_primeFactors.mpr ⟨hqp,(Nat.dvd_add_iff_left hy).mpr hd,hm.ne'⟩⟩
  rintro rfl
  exact hx _ hp ((Nat.dvd_add_iff_left hy).mpr hs)

lemma bigPower {S : Finset ℕ} {d t : ℕ} (ht : d^S.card < t)
    (hs : t.primeFactors ⊆ S) :
    ∃ q ∈ S, d < q ^ t.factorization q := by
  have hpos : 0 < t := (Nat.zero_le _).trans_lt ht
  by_contra! h
  apply ht.not_ge
  calc
    t = ∏ q ∈ t.primeFactors, q ^ t.factorization q := by
      simpa [Finsupp.prod] using (Nat.prod_factorization_pow_eq_self hpos.ne').symm
    _ ≤ ∏ q ∈ S, q ^ t.factorization q := by
      apply Nat.le_of_dvd _ (Finset.prod_dvd_prod_of_subset _ _ _ hs)
      apply Finset.prod_pos
      intro q hq
      by_cases hq0 : q = 0
      · subst q
        simp
      · exact pow_pos (Nat.pos_of_ne_zero hq0) _
    _ ≤ ∏ _q ∈ S, d := Finset.prod_le_prod' fun q hq => h q hq
    _ = _ := by simp

-- A shared power larger than d would divide a nonzero difference at most d.
lemma separate {d u v y q : ℕ} (hu : u ≤ d) (hv : v ≤ d) (hne : u ≠ v)
    (hq : q.Prime) (hy : 0 < y)
    (huq : d < q ^ (u+y).factorization q) (hvq : d < q ^ (v+y).factorization q) : False := by
  let b := min ((u+y).factorization q) ((v+y).factorization q)
  have hb : d < q^b := by
    unfold b
    rcases min_choice ((u+y).factorization q) ((v+y).factorization q) with h|h
    · rw [h]; exact huq
    · rw [h]; exact hvq
  have hd1 : q^b ∣ u+y := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_left _ _)
  have hd2 : q^b ∣ v+y := (hq.pow_dvd_iff_le_factorization (by omega)).mpr (min_le_right _ _)
  rcases Nat.lt_or_gt_of_ne hne with h|h
  · have hd := Nat.le_of_dvd (show 0 < v+y-(u+y) by omega) (Nat.dvd_sub hd2 hd1)
    omega
  · have hd := Nat.le_of_dvd (show 0 < u+y-(v+y) by omega) (Nat.dvd_sub hd1 hd2)
    omega

-- No density or upper bound on terms is needed here.
lemma few_exceptions {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    (hits : ∀ N : ℕ, ∃ n ≥ N, (∀ q ∈ S, ¬ q ∣ a (n+1)) ∧ ∃ p ∈ S, p ∣ a (n+1)+a (n+2))
    (T : Finset ℕ) (bad : ∀ m ∈ T, 0 < m ∧ m.primeFactors = S ∧ ¬∃ i : ℕ, a (i+1) = m) :
    T.card < S.card := by
  classical
  let d := 1 + ∑ m ∈ T, m
  have hd : 0 < d := by unfold d; omega
  have bound : ∀ m ∈ T, m ≤ d := by
    intro m hm
    have h := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) hm
    exact h.trans (Nat.le_add_left _ _)
  obtain ⟨B,hB⟩ := escapes (max d (d^S.card))
  obtain ⟨n,hn,hx,p,hp,hs⟩ := hits B
  have hz := (le_max_left d (d^S.card)).trans_lt (hB (n+2) (by omega))
  have hy : d^S.card < a (n+2) :=
    (le_max_right d (d^S.card)).trans_lt (hB (n+1) (by omega))
  have key : ∀ m ∈ T, ∃ q ∈ S.erase p, d < q ^ (m+a (n+2)).factorization q := by
    intro m h
    obtain ⟨hm,he,hnm⟩ := bad m h
    have hsub := obstruction hm hnm ((bound m h).trans_lt hz) (by rwa [he]) (p:=p) (by rwa [he]) hs
    rw [he] at hsub
    apply bigPower _ hsub
    apply lt_of_le_of_lt (Nat.pow_le_pow_right hd (Finset.card_le_card (Finset.erase_subset p S)))
    exact hy.trans_le (Nat.le_add_left _ _)
  choose! f hf using key
  by_contra! hc
  have hlt : (S.erase p).card < T.card := (Finset.card_erase_lt_of_mem hp).trans_le hc
  obtain ⟨u,hu,v,hv,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
    (f:=f) (fun m h => (hf m h).1)
  have hq := hS (f u) (Finset.mem_of_mem_erase (hf u hu).1)
  exact separate (bound u hu) (bound v hv) hne hq (pos (n+1)) (hf u hu).2 (by rw [he]; exact (hf v hv).2)

lemma saturated {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q)
    (hits : ∀ N : ℕ, ∃ n ≥ N, (∀ q ∈ S, ¬ q ∣ a (n+1)) ∧ ∃ p ∈ S, p ∣ a (n+1)+a (n+2)) :
    ∃ B : ℕ, ∀ z > B, Nat.primeFactors z = S → ∃ n : ℕ, a (n+3) = z := by
  let M := {m : ℕ | 0 < m ∧ m.primeFactors = S ∧ ¬∃ i : ℕ, a (i+1) = m}
  have hf : M.Finite := by
    by_contra hi
    obtain ⟨T,hT,hc⟩ := Set.Infinite.exists_subset_card_eq hi S.card
    exact (few_exceptions hS hits T (fun _ h => hT h)).ne hc
  obtain ⟨B,hB⟩ := hf.bddAbove
  refine ⟨B+2,fun z hz hs => ?_⟩
  have hit : ∃ i : ℕ, a (i+1) = z := by
    by_contra hn
    have : z ≤ B := hB (show z ∈ M from ⟨by omega,hs,hn⟩)
    omega
  obtain ⟨i,hi⟩ := hit
  match i with
  | 0 => change 1 = z at hi; omega
  | 1 => change 2 = z at hi; omega
  | n+2 => exact ⟨n,hi⟩

-- Count integers supported on any fixed set of primes by their exponents.
lemma small_box {I S : Finset ℕ} (B : ℕ) (f : ℕ → ℕ) (hinj : Function.Injective f)
    (h : ∀ i ∈ I, 0 < f i ∧ f i < 2^B ∧ (f i).primeFactors ⊆ S) :
    I.card ≤ B ^ S.card := by
  classical
  have he : ∀ i : I, ∀ p : S, (f i).factorization p < B := by
    intro i p
    obtain ⟨ht,hu,_⟩ := h i i.property
    by_cases hp : Nat.Prime p.val
    · by_contra! hv
      have hd := (hp.pow_dvd_iff_le_factorization ht.ne').mpr hv
      exact hu.not_ge ((Nat.pow_le_pow_left hp.two_le B).trans (Nat.le_of_dvd ht hd))
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      by_contra! hw
      rw [show B = 0 by omega,pow_zero] at hu
      omega
  let F : I → S → Fin B := fun i p => ⟨(f i).factorization p,he i p⟩
  have hi : Function.Injective F := by
    intro i j eq
    apply Subtype.ext
    apply hinj
    apply Nat.eq_of_factorization_eq (h i i.property).1.ne' (h j j.property).1.ne'
    intro p
    by_cases hp : p ∈ S
    · exact congrArg Fin.val (congrFun eq ⟨p,hp⟩)
    · have hz : ∀ k ∈ I, (f k).factorization p = 0 := by
        intro k hk
        by_contra hne
        exact hp ((h k hk).2.2 (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]))
      rw [hz i i.property,hz j j.property]
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective F hi

lemma faces {I S : Finset ℕ} (B : ℕ) (f : ℕ → ℕ) (hinj : Function.Injective f)
    (h : ∀ i ∈ I, 0 < f i ∧ f i < 2^B ∧ ∃ p ∈ S, (f i).primeFactors ⊆ S.erase p) :
    I.card ≤ S.card * B ^ (S.card-1) := by
  classical
  let T (p : ℕ) := I.filter fun i => (f i).primeFactors ⊆ S.erase p
  have sub : I ⊆ S.biUnion T := by
    intro i hi
    obtain ⟨p,hp,hh⟩ := (h i hi).2.2
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨hi,hh⟩⟩
  calc
    _ ≤ (S.biUnion T).card := Finset.card_le_card sub
    _ ≤ ∑ p ∈ S, (T p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ S, B^(S.card-1) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [← Finset.card_erase_of_mem hp]
      apply small_box B f hinj
      intro i hi
      obtain ⟨hi',hh⟩ := Finset.mem_filter.mp hi
      exact ⟨(h i hi').1,(h i hi').2.1,hh⟩
    _ = _ := by simp

-- Give each prime an exponent from L through 2*L-1.
lemma large_box {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (ne : S.Nonempty)
    (L : ℕ) (hl : 0 < L) :
    ∃ T : Finset ℕ, T.card = L^S.card ∧
      ∀ z ∈ T, L < z ∧ z ≤ (∏ q ∈ S, q)^(2*L) ∧ Nat.primeFactors z = S := by
  classical
  let e (v : S → Fin L) (p : ℕ) := if h : p ∈ S then L + (v ⟨p,h⟩).val else 0
  let E (v : S → Fin L) := Finsupp.onFinset S (e v) (by
    intro p hp
    by_contra hn
    exact hp (by simp [e,hn]))
  have es (v : S → Fin L) : (E v).support = S := by
    ext p
    by_cases hp : p ∈ S <;> simp [E,e,hp,hl.ne']
  let Z (v : S → Fin L) := (E v).prod fun p k => p^k
  have fac (v : S → Fin L) : (Z v).factorization = E v :=
    Nat.prod_pow_factorization_eq_self (by rw [es]; exact hS)
  have inj : Function.Injective Z := by
    intro u v huv
    have hc : E u = E v := by rw [← fac,← fac,huv]
    funext p
    apply Fin.ext
    have eq := DFunLike.congr_fun hc p.val
    simpa [E,e,p.property] using eq
  refine ⟨Finset.univ.image Z,by rw [Finset.card_image_of_injective _ inj]; simp,?_⟩
  intro z hz
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hz
  refine ⟨?_,?_,by rw [← Nat.support_factorization,fac,es]⟩
  · obtain ⟨p,hp⟩ := ne
    have hn : Z v ≠ 0 := by
      intro he
      have hs := es v
      rw [← fac,he] at hs
      simp at hs
      have : p ∈ (∅ : Finset ℕ) := hs.symm ▸ hp
      exact Finset.notMem_empty p this
    have hd : p^L ∣ Z v := by
      apply ((hS p hp).pow_dvd_iff_le_factorization hn).mpr
      rw [fac]
      simp [E,e,hp]
    exact (Nat.lt_pow_self (hS p hp).one_lt).trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
  · unfold Z Finsupp.prod
    rw [es, ← Finset.prod_pow]
    apply Finset.prod_le_prod'
    intro q hq
    apply Nat.pow_le_pow_right (hS q hq).pos
    change e v q ≤ _
    simp only [e,dif_pos hq]
    have := (v ⟨q,hq⟩).isLt
    omega

lemma height {X b L C y : ℕ} (hb : 1 < b) (hl : L = Nat.log b X) (hpos : 0 < L)
    (hy : y ≤ X^C) (m : ℕ) : m + y < 2^((2*b*C+m+1)*L) := by
  have hx : X ≤ 2^(2*b*L) := by
    calc
      X ≤ b^(L+1) := by rw [hl]; exact (Nat.lt_pow_succ_log_self hb X).le
      _ ≤ (2^b)^(2*L) :=
        (Nat.pow_le_pow_right (by omega : 0 < b) (show L+1 ≤ 2*L by omega)).trans
          (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = _ := by rw [← pow_mul]; ring_nf
  let d := 2*b*C*L+m
  have h1 : m < 2^d :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by unfold d; omega))
  have h2 : y ≤ 2^d := by
    apply hy.trans
    apply (Nat.pow_le_pow_left hx C).trans
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold d
    exact le_of_eq_of_le (by ring : 2*b*L*C = 2*b*C*L) (Nat.le_add_right _ _)
  have h3 : d+1 ≤ (2*b*C+m+1)*L := by
    unfold d
    nlinarith
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) h3)
  rw [pow_succ]
  omega

lemma dimensions {r L D K : ℕ} (hr : 0 < r) (hl : K*r*D^(r-1) < L) :
    K*r*(D*L)^(r-1) < L^r := by
  have hp : 0 < L := by omega
  calc
    K*r*(D*L)^(r-1) = K*r*D^(r-1)*L^(r-1) := by rw [mul_pow]; simp only [mul_assoc]
    _ < L*L^(r-1) := Nat.mul_lt_mul_of_pos_right hl (pow_pos hp _)
    _ = L^r := by rw [mul_comm,← pow_succ,Nat.sub_add_cancel hr]

-- For a missed m, polynomially bounded predecessors can account for
-- only a vanishing fraction of the support, by the loss of one exponent.
lemma fill {S : Finset ℕ} (hS : ∀ q ∈ S, Nat.Prime q) (ne : S.Nonempty)
    (growth : ∃ C K : ℕ, ∀ B N : ℕ, ∃ X ≥ N, ∃ I : Finset ℕ,
      ((Finset.Ioc B X).filter fun z => z.primeFactors = S).card ≤ K * I.card ∧
      ∀ i ∈ I, B < a (i+3) ∧ a (i+3) ≤ X ∧ (a (i+3)).primeFactors = S ∧ a (i+2) ≤ X^C)
    {m : ℕ} (hm : 0 < m) (hs : m.primeFactors = S) :
    ∃ i : ℕ, a (i+1) = m := by
  classical
  by_contra hmiss
  obtain ⟨C,K,hC⟩ := growth
  let b := (∏ q ∈ S, q)^2
  have hb : 1 < b := by
    apply Nat.one_lt_pow (by decide)
    obtain ⟨p,hp⟩ := ne
    exact (hS p hp).one_lt.trans_le (Nat.le_of_dvd (Finset.prod_pos (fun q h => (hS q h).pos))
      (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp))
  let D := 2*b*C+m+1
  obtain ⟨X,hX,I,frac,below⟩ := hC m (b^(K*S.card*D^(S.card-1)+m+1))
  let L := Nat.log b X
  have hl : K*S.card*D^(S.card-1)+m+1 ≤ L := Nat.le_log_of_pow_le hb hX
  have hp : 0 < L := by omega
  have hXL : (∏ q ∈ S, q)^(2*L) ≤ X := by
    rw [pow_mul]
    exact Nat.pow_log_le_self b (ne_of_gt ((pow_pos (by omega : 0 < b) _).trans_le hX))
  obtain ⟨T,hT,box⟩ := large_box hS ne L hp
  have hsubT : T ⊆ (Finset.Ioc m X).filter fun z => z.primeFactors = S := by
    intro z hz
    obtain ⟨hz1,hz2,hz3⟩ := box z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega,hz2.trans hXL⟩,hz3⟩
  have low := (Finset.card_le_card hsubT).trans frac
  rw [hT] at low
  let f := fun i : ℕ => m + a (i+2)
  have hinj : Function.Injective f := by
    intro u v he
    have h : u+1 = v+1 := inject (Nat.add_left_cancel he)
    omega
  have key : ∀ i ∈ I, 0 < f i ∧ f i < 2^(D*L) ∧
      ∃ p ∈ S, (f i).primeFactors ⊆ S.erase p := by
    intro i hi
    obtain ⟨z1,_,zs,hy⟩ := below i hi
    obtain ⟨p,hp',hd⟩ := root_of_step i
    have hx : ∀ q ∈ m.primeFactors, ¬ q ∣ a (i+1) := by
      rw [hs,← zs]
      exact fun _ h => off _ h
    have hpp : p ∈ m.primeFactors := by rwa [hs,← zs]
    have hsub := obstruction hm hmiss z1 hx hpp hd
    rw [hs] at hsub hpp
    exact ⟨Nat.add_pos_left hm _,height hb rfl hp hy m,p,hpp,hsub⟩
  have hu := low.trans (Nat.mul_le_mul_left K (faces (D*L) f hinj key))
  rw [← mul_assoc] at hu
  exact (dimensions (Finset.card_pos.mpr ne) (by omega : K*S.card*D^(S.card-1) < L)).not_ge hu

lemma stayApart {p : ℕ} (hp : p.Prime) (n : ℕ) (hn : p ∣ a (n+1)) : ¬p ∣ a (n+3) := by
  intro hd
  exact off n (Nat.mem_primeFactors.mpr ⟨hp,hd,(rule n).1.ne'⟩) hn

-- Starts of adjacent pairs both divisible by p are disjoint from their
-- one-place translates, since terms two apart are coprime.
lemma active (h : H1) {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (B : ℕ) :
    ∃ n ≥ B, ¬ p ∣ a (n+1) ∧ p ∣ a (n+1) + a (n+2) := by
  classical
  by_contra! hb
  obtain ⟨N,hN⟩ := h p hp h2 (2*B)
  let U := (Finset.range (N+1)).filter fun i => p ∣ a (i+1)
  let V := (Finset.range N).filter fun i => p ∣ a (i+1) + a (i+2)
  let T := V.filter fun i => B ≤ i
  have pair : ∀ i ∈ T, i < N ∧ p ∣ a (i+1) ∧ p ∣ a (i+2) := by
    intro i hi
    obtain ⟨hv,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hr,hd⟩ := Finset.mem_filter.mp hv
    have hx : p ∣ a (i+1) := by
      by_contra hx
      exact hb i hi' hx hd
    exact ⟨Finset.mem_range.mp hr,hx,(Nat.dvd_add_iff_right hx).mpr hd⟩
  have hdis : Disjoint T (T.image Nat.succ) := by
    apply Finset.disjoint_left.mpr
    intro i hi hmem
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hmem
    exact stayApart hp j (pair j hj).2.1 (pair _ hi).2.2
  have hsub : T ∪ T.image Nat.succ ⊆ U := by
    intro i hi
    apply Finset.mem_filter.mpr
    rcases Finset.mem_union.mp hi with hi|hi
    · exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (pair i hi).1),(pair i hi).2.1⟩
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact ⟨Finset.mem_range.mpr (Nat.succ_lt_succ (pair j hj).1),(pair j hj).2.2⟩
  have hcount := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdis,Finset.card_image_of_injective _ Nat.succ_injective] at hcount
  have hv : V ⊆ Finset.range B ∪ T := by
    intro i hi
    rcases lt_or_ge i B with hlt|hle
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,hle⟩)
  have hv' := (Finset.card_le_card hv).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hv'
  change U.card + 2*B < 2*V.card at hN
  omega

lemma allPowers (h1 : H1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ∃ i : ℕ, a (i+1) = p^k := by
  by_cases h : p = 2
  · rw [h]; exact twoPower k
  · exact powers hp (active h1 hp h) k

lemma singleton (h1 : H1) {p z : ℕ} (hp : p.Prime)
    (hz : 0 < z) (hs : z.primeFactors = {p}) : ∃ i : ℕ, a (i+1) = z := by
  have he : z = p ^ z.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hz.ne'
    intro q hq hd
    have hmem := Nat.mem_primeFactors.mpr ⟨hq,hd,hz.ne'⟩
    rwa [hs,Finset.mem_singleton] at hmem
  exact he.symm ▸ allPowers h1 hp z.primeFactorsList.length

-- Remove the largest prime, then lift the useful pairs of the smaller support.
lemma allSupports (h1 : H1) (h2 : H2) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∃ B : ℕ, ∀ z > B, Nat.primeFactors z = S → ∃ n : ℕ, a (n+3) = z := by
  induction S using Finset.induction_on_max with
  | empty =>
    refine ⟨1,fun z hz hs => ?_⟩
    rcases Nat.primeFactors_eq_empty.mp hs with h|h <;> omega
  | insert q S hlt ih =>
    have hq := hS q (Finset.mem_insert_self _ _)
    have hs : ∀ p ∈ S, Nat.Prime p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rcases S.eq_empty_or_nonempty with rfl|hne
    · refine ⟨2,fun z hz h => ?_⟩
      obtain ⟨i,hi⟩ := singleton h1 hq (by omega : 0 < z) h
      match i with
      | 0 => change 1 = z at hi; omega
      | 1 => change 2 = z at hi; omega
      | n+2 => exact ⟨n,hi⟩
    · apply saturated hS
      intro N
      obtain ⟨n,hn,he,hx⟩ := h2 S q hne hs hq hlt (ih hs) N
      obtain ⟨p,hp,hd⟩ := root_of_step n
      rw [he] at hp
      refine ⟨n,hn,?_,p,Finset.mem_insert_of_mem hp,hd⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact hx
      · exact off n (by rwa [he])

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a360209.main := by
  intro h1 h2 h3
  apply permutation
  intro m hm
  have hp : ∀ p ∈ m.primeFactors, Nat.Prime p := fun _ h => Nat.prime_of_mem_primeFactors h
  rcases m.primeFactors.eq_empty_or_nonempty with he|hne
  · have hu : m = 1 := (Nat.primeFactors_eq_empty.mp he).resolve_left hm.ne'
    subst m
    exact ⟨0,rfl⟩
  by_cases hs : m.primeFactors.card = 1
  · obtain ⟨p,hp'⟩ := Finset.card_eq_one.mp hs
    exact singleton h1 (hp p (by rw [hp']; simp)) hm hp'
  have hcard : 2 ≤ m.primeFactors.card := by
    have := Finset.card_pos.mpr hne
    omega
  have covered := allSupports h1 h2 _ hp
  exact fill hp hne (h3 _ hcard hp covered) hm rfl

end OMA.R_oeis_a360209_R2
