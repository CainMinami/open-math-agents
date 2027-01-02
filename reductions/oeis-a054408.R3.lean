import OMAStatements.S_oeis_a054408

-- Reduction oeis-a054408.R3 of A054408: a(n) = smallest positive integer not already in sequence such that the partial sum a(1)+...+a(n) is prime.
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a054408_R3

open OMA.S_oeis_a054408
open Finset
open scoped Classical

/- A finite sieve criterion for each even value.

If 2j is absent through T+1, each prime S_n+2j at j+1 ≤ n ≤ T
accounts for a distinct smaller even missing at time j+1. Together
with 2j itself, h such missing values cost at least 2h² above the
minimum prefix sum. This gives a threshold for the number of hits.

In one interval determined by that prefix, first sieve up to fourth
roots. Of the survivors, allow one third to be lost up to cube roots
and one half to be products of two larger primes. The remaining sixth
supplies the threshold. The three counting estimates remain open. -/

-- Write M for the larger of j and half the excess at step j+1.
-- Windows lengthen automatically if the prefix has many holes.
-- For x = S_n + 2j, Z counts the indices where the least prime
-- factor of x exceeds its fourth root.

/-- Lower bound for values with no prime factor at or below the fourth root. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ j : ℕ, 20 < j →
  let M := max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2)
  let Z := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    x < x.minFac ^ 4
  6 * M.sqrt ≤ Z.card

/-- Loss when extending the sieve from the fourth root to the cube root. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ j : ℕ, 20 < j →
  let M := max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2)
  let Z := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    x < x.minFac ^ 4
  let C := Z.filter fun n =>
    let x := partialSum a n + 2*j
    x.minFac ^ 3 ≤ x
  3 * C.card ≤ Z.card

/-- Upper bound for products of two primes, both above the cube root. -/
def H3 : Prop := ∀ a : ℕ → ℕ, IsGreedy a → ∀ j : ℕ, 20 < j →
  let M := max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2)
  let Z := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    x < x.minFac ^ 4
  let B := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x < p ^ 3 ∧ p*q = x
  2 * B.card ≤ Z.card

-- The extension and recursion follow @pat198707, A054408.R2,
-- crediting @lania980 and @shingokmg for existence.
lemma has_extension (a : ℕ → ℕ) (n : ℕ) : ∃ m, eligible a n m := by
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (2 * partialSum a n + 2)
  refine ⟨p - partialSum a n, by omega, ?_, ?_⟩
  · intro member
    obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp member
    have le : a i ≤ partialSum a n := Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) hi
    omega
  · rwa [show partialSum a n + (p - partialSum a n) = p by omega]

lemma exists_greedy : ∃ a : ℕ → ℕ, IsGreedy a := by
  classical
  choose nt hnt using fun (a : ℕ → ℕ) (n : ℕ) =>
    (⟨Nat.find (has_extension a n), Nat.find_spec (has_extension a n),
      fun m h => Nat.find_min' (has_extension a n) h⟩ :
      ∃ c, eligible a n c ∧ ∀ m, eligible a n m → c ≤ m)
  let stage : ℕ → ℕ → ℕ := fun n =>
    Nat.rec (fun _ => 0) (fun n s => Function.update s (n + 1) (nt s n)) n
  have stage_succ : ∀ n, stage (n + 1) = Function.update (stage n) (n + 1) (nt (stage n) n) :=
    fun n => rfl
  have agrees : ∀ n i, i ≤ n → stage n i = stage i i := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain rfl : i = 0 := by omega
      rfl
    | succ n ih =>
      intro i hi
      rcases eq_or_lt_of_le hi with h | h
      · rw [h]
      · rw [stage_succ, Function.update_of_ne (by omega)]
        exact ih i (by omega)
  refine ⟨fun i => stage i i, fun n => ?_⟩
  have eq : stage (n + 1) (n + 1) = nt (stage n) n := by
    rw [stage_succ]; simp
  have transfer : ∀ m, eligible (stage n) n m ↔ eligible (fun i => stage i i) n m := by
    intro m
    have sameSet : used (stage n) n = used (fun i => stage i i) n :=
      Finset.image_congr (fun i hi => agrees n i (Finset.mem_Icc.mp hi).2)
    have sameSum : partialSum (stage n) n = partialSum (fun i => stage i i) n :=
      Finset.sum_congr rfl (fun i hi => agrees n i (Finset.mem_Icc.mp hi).2)
    simp only [eligible, sameSet, sameSum]
  have e := hnt (stage n) n
  refine ⟨?_, ?_⟩
  · show eligible _ n (stage (n + 1) (n + 1))
    rw [eq]; exact (transfer _).mp e.1
  · intro m hm
    show stage (n + 1) (n + 1) ≤ m
    rw [eq]; exact e.2 m ((transfer m).mpr hm)

lemma sum_succ (a : ℕ → ℕ) (n : ℕ) :
    partialSum a (n+1) = partialSum a n + a (n+1) :=
  sum_Icc_succ_top (by omega) a

lemma first_two {a : ℕ → ℕ} (ha : IsGreedy a) : a 1 = 2 ∧ a 2 = 1 := by
  have zero : partialSum a 0 = 0 := by simp [partialSum]
  have h1 : a 1 = 2 := by
    have hl : 2 ≤ a 1 := by
      have hp := (ha 0).1.2.2
      rw [zero, zero_add] at hp
      exact hp.two_le
    exact le_antisymm ((ha 0).2 2 (by simp [eligible, zero, used, Nat.prime_two])) hl
  have h2 : a 2 ≤ 1 := (ha 1).2 1 (by
    simp [eligible, used, partialSum, h1]
    norm_num)
  exact ⟨h1, by have : 0 < a 2 := (ha 1).1.1; omega⟩

lemma odd_sum {a : ℕ → ℕ} (ha : IsGreedy a) {n : ℕ} (hn : 2 ≤ n) :
    3 ≤ partialSum a n ∧ partialSum a n % 2 = 1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := first_two ha
    have hs : partialSum a 2 = 3 := by
      rw [show 2 = 1 + 1 by rfl, sum_succ]
      simp [partialSum, h.1, h.2]
    omega
  | succ n _ ih =>
    rw [sum_succ]
    rcases (ha n).1.2.2.eq_two_or_odd with h | h <;> omega

lemma ordinary {a : ℕ → ℕ} (ha : IsGreedy a) {i : ℕ} (hi : 1 ≤ i) :
    a i = 1 ∨ 0 < a i ∧ 2 * (a i / 2) = a i := by
  obtain ⟨e1, e2⟩ := first_two ha
  by_cases hi2 : i ≤ 2
  · interval_cases i <;> omega
  obtain ⟨n,rfl⟩ : ∃ n, i = n + 1 := ⟨i-1, by omega⟩
  have hs := odd_sum ha (show 2 ≤ n by omega)
  have hp := (ha n).1.1
  rcases (ha n).1.2.2.eq_two_or_odd with h | h <;> omega

lemma half_inj {a : ℕ → ℕ} (ha : IsGreedy a) {i k : ℕ} (hi : 1 ≤ i) (hk : 1 ≤ k)
    (he : a i / 2 = a k / 2) : i = k := by
  have e : a i = a k := by
    have ci := ordinary ha hi
    have ck := ordinary ha hk
    omega
  rcases lt_trichotomy i k with h | h | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    exact False.elim ((ha m).1.2.1 (mem_image.mpr ⟨i, mem_Icc.mpr ⟨hi, by omega⟩, e⟩))
  · exact h
  · obtain ⟨m, rfl⟩ : ∃ m, i = m+1 := ⟨i-1, by omega⟩
    exact False.elim ((ha m).1.2.1 (mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, by omega⟩, e.symm⟩))

lemma triangle (s : Finset ℕ) :
    s.card * s.card ≤ 2 * (∑ i ∈ s, i) + s.card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases h : s.Nonempty
    · let m := s.max' h
      have hm : m ∈ s := s.max'_mem h
      have sub : s ⊆ range (m+1) := fun i hi =>
        mem_range.mpr (Nat.lt_succ_of_le (s.le_max' i hi))
      have hle : s.card ≤ m+1 := by simpa using card_le_card sub
      have prev := ih (s.erase m) (erase_ssubset hm)
      have ec := card_erase_add_one hm
      have es := sum_erase_add _ (fun i : ℕ => i) hm
      rw [← ec, ← es]
      nlinarith
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp

-- Reflect the omitted halves around j to bound their sum from above.
lemma reflected (F : Finset ℕ) {j : ℕ} (hF : ∀ i ∈ F, i ≤ j) :
    2 * (∑ i ∈ F, i) + F.card * F.card ≤ 2 * (F.card * j) + F.card := by
  have hinj : Set.InjOn (fun i => j - i) (F : Set ℕ) := by
    intro i hi k hk e
    have := hF i hi
    have := hF k hk
    dsimp at e
    omega
  have ht := triangle (F.image (fun i => j - i))
  rw [card_image_iff.mpr hinj, sum_image hinj] at ht
  have eq : (∑ i ∈ F, (j - i)) + (∑ i ∈ F, i) = F.card * j := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _i ∈ F, j := sum_congr rfl (fun i hi => Nat.sub_add_cancel (hF i hi))
      _ = _ := by simp
  omega

-- Quadratic hole estimate, after the counting idea of @para1lel (board 1387857)
-- and @lania980. The term 1 contributes a zero to the set of halves.
lemma missing_cost {a : ℕ → ℕ} (ha : IsGreedy a) {j : ℕ} (hj : 0 < j)
    (F : Finset ℕ) (hF : F ⊆ Icc 1 j)
    (hmiss : ∀ i ∈ F, 2*i ∉ used a (j+1)) :
    1 + j*(j+1) + 2*F.card*F.card ≤ partialSum a (j+1) := by
  let I := Icc 1 (j+1)
  let A := I.image fun i => a i / 2
  have hinj : Set.InjOn (fun i => a i / 2) (I : Set ℕ) :=
    fun _ hi _ hk => half_inj ha (mem_Icc.mp hi).1 (mem_Icc.mp hk).1
  have hc : A.card = j+1 := by
    unfold A I
    rw [card_image_iff.mpr hinj, Nat.card_Icc]
    omega
  have hs : 2 * (∑ v ∈ A, v) < partialSum a (j+1) := by
    unfold A
    rw [sum_image hinj, mul_sum]
    apply sum_lt_sum
    · intro i hi
      omega
    · refine ⟨2, mem_Icc.mpr ⟨by decide, by omega⟩, ?_⟩
      have := (first_two ha).2
      omega
  have hd : Disjoint A F := by
    apply disjoint_left.mpr
    intro x hx hxf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hpos := (mem_Icc.mp (hF hxf)).1
    have hterm := ordinary ha (mem_Icc.mp hi).1
    exact hmiss _ hxf (mem_image.mpr ⟨i,hi,by omega⟩)
  have h := triangle (A ∪ F)
  rw [card_union_of_disjoint hd, hc, sum_union hd] at h
  have hr := reflected F (j := j) (fun i hi => (mem_Icc.mp (hF hi)).2)
  nlinarith

-- Each prime opportunity after the checkpoint consumes a different earlier hole.
-- The still absent target itself is an extra hole.
lemma blocked_cost {a : ℕ → ℕ} (ha : IsGreedy a) {j T : ℕ} (hj : 0 < j)
    (hjT : j ≤ T) (miss : 2*j ∉ used a (T+1)) (W : Finset ℕ)
    (hw : W ⊆ Icc (j+1) T) (hp : ∀ n ∈ W, (partialSum a n + 2*j).Prime) :
    1 + j*(j+1) + 2*(W.card+1)*(W.card+1) ≤ partialSum a (j+1) := by
  have free : ∀ m ≤ T+1, 2*j ∉ used a m := by
    intro m hm h
    obtain ⟨i, hi, e⟩ := mem_image.mp h
    exact miss (mem_image.mpr ⟨i, mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans hm⟩, e⟩)
  let f (n : ℕ) := a (n+1)/2
  have hf : ∀ n ∈ W, f n ∈ Icc 1 j ∧ f n ≠ j ∧ 2*f n ∉ used a (j+1) := by
    intro n hn
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (hw hn)
    have hle := (ha n).2 (2*j) ⟨by omega, free n (by omega), hp n hn⟩
    have neq : a (n+1) ≠ 2*j := by
      intro e
      exact miss (mem_image.mpr ⟨n+1,mem_Icc.mpr ⟨by omega, by omega⟩,e⟩)
    have cur := odd_sum ha (show 2 ≤ n by omega)
    have nxt := odd_sum ha (show 2 ≤ n+1 by omega)
    rw [sum_succ] at nxt
    have pos := (ha n).1.1
    have e : 2*f n = a (n+1) := by unfold f; omega
    refine ⟨mem_Icc.mpr (by omega), by omega, ?_⟩
    rw [e]
    intro h
    obtain ⟨i, hi, eq⟩ := mem_image.mp h
    exact (ha n).1.2.1 (mem_image.mpr ⟨i,mem_Icc.mpr ⟨(mem_Icc.mp hi).1,
      (mem_Icc.mp hi).2.trans hlo⟩,eq⟩)
  have fi : Set.InjOn f (W : Set ℕ) := by
    intro n hn m hm e
    exact Nat.succ.inj (half_inj ha (i := n+1) (k := m+1) (by omega) (by omega) e)
  have fresh : j ∉ W.image f := by
    intro h
    obtain ⟨n,hn,en⟩ := mem_image.mp h
    exact (hf n hn).2.1 en
  have sub : insert j (W.image f) ⊆ Icc 1 j := by
    intro k hk
    rcases mem_insert.mp hk with rfl | hm
    · exact mem_Icc.mpr ⟨hj, le_rfl⟩
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      exact (hf n hn).1
  have holes : ∀ i ∈ insert j (W.image f), 2*i ∉ used a (j+1) := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hm
    · exact free _ (by omega)
    · obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
      exact (hf n hn).2.2
  have h := missing_cost ha hj _ sub holes
  rw [card_insert_of_notMem fresh, card_image_iff.mpr fi] at h
  exact h

-- At the cube-root cutoff all composite survivors are products of two
-- primes. The strict inequality excludes p^3 but allows squares p^2.
lemma rough_product {x : ℕ} (hx : 1 < x) (hr : x < x.minFac ^ 3)
    (hc : ¬ x.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x < p ^ 3 ∧ p*q = x := by
  let p := x.minFac
  let q := x / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have he : p*q = x := Nat.mul_div_cancel' (Nat.minFac_dvd x)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hc
  refine ⟨p,q,hp,?_,hpq,hr,he⟩
  by_contra hn
  have hq := hp.two_le.trans hpq
  have hd : q ∣ x := ⟨p, by rw [mul_comm, he]⟩
  have hle : p ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (show q ≠ 1 by omega)).two_le ((Nat.minFac_dvd q).trans hd)
  have hsq : p ^ 2 ≤ q := le_trans (Nat.pow_le_pow_left hle 2)
    (Nat.minFac_sq_le_self (by omega) hn)
  apply (not_le_of_gt hr)
  change p ^ 3 ≤ x
  calc
    p ^ 3 = p * p ^ 2 := by ring
    _ ≤ p*q := Nat.mul_le_mul_left _ hsq
    _ = x := he

lemma finite_hits {a : ℕ → ℕ} (ha : IsGreedy a) {j t T : ℕ} (hj : 0 < j)
    (hjT : j ≤ T) (hu : partialSum a (j+1) < 1 + j*(j+1) + 2*(t+1)*(t+1))
    (W : Finset ℕ) (hw : W ⊆ Icc (j+1) T)
    (hp : ∀ n ∈ W, (partialSum a n + 2*j).Prime) (hc : t ≤ W.card) :
    2*j ∈ used a (T+1) := by
  by_contra miss
  have hl := blocked_cost ha hj hjT miss W hw hp
  have hsq : t*t ≤ W.card*W.card := Nat.mul_le_mul hc hc
  nlinarith

-- Counting lemma, allowing arbitrary finite windows and bounds. C records
-- intermediate least factors, B counts products of two large primes.
lemma window_cover {a : ℕ → ℕ} (ha : IsGreedy a) {j t T : ℕ} (hj : 0 < j)
    (hjT : j ≤ T) (hu : partialSum a (j+1) < 1 + j*(j+1) + 2*(t+1)*(t+1))
    (Z C B : Finset ℕ) (hz : Z ⊆ Icc (j+1) T)
    (hc : ∀ n ∈ Z, (partialSum a n + 2*j).minFac ^ 3 ≤ partialSum a n + 2*j → n ∈ C)
    (hb : ∀ n ∈ Z, ∀ p q : ℕ, p.Prime → q.Prime → p ≤ q →
      partialSum a n + 2*j < p ^ 3 → p*q = partialSum a n + 2*j → n ∈ B)
    (hsize : t + C.card + B.card ≤ Z.card) : 2*j ∈ used a (T+1) := by
  let W := Z \ (C ∪ B)
  have hsub : W ⊆ Z := sdiff_subset
  apply finite_hits ha hj hjT hu W (hsub.trans hz)
  · intro n hn
    have hnz := hsub hn
    have out := (mem_sdiff.mp hn).2
    have hr : partialSum a n + 2*j < (partialSum a n + 2*j).minFac ^ 3 :=
      lt_of_not_ge (fun h => out (mem_union_left _ (hc n hnz h)))
    by_contra hcomp
    obtain ⟨p,q,hp,hq,hle,hcube,he⟩ := rough_product (by omega) hr hcomp
    exact out (mem_union_right _ (hb n hnz p q hp hq hle hcube he))
  · have he : W.card + (Z ∩ (C ∪ B)).card = Z.card :=
      card_sdiff_add_card_inter _ _
    have hl : (Z ∩ (C ∪ B)).card ≤ C.card + B.card :=
      (card_le_card inter_subset_right).trans (card_union_le _ _)
    omega

-- A short kernel certificate for the initial range. The fold carries the
-- running sum and a list of used values. Its final test fixes just the sum.
lemma checkpoint {a : ℕ → ℕ} (ha : IsGreedy a) : partialSum a 21 = 421 := by
  let ok (s : ℕ) (u : List ℕ) (c : ℕ) : Bool :=
    decide (0 < c ∧ c ∉ u ∧ (s+c).Prime)
  let test (xs : List ℕ) : ℕ → List ℕ → Bool :=
    xs.foldr (fun c next s u =>
      ok s u c && (List.range c).all (fun v => !(ok s u v)) &&
      next (s+c) (c::u)) (fun s _ => s == 421)
  have sound : ∀ (xs : List ℕ) (n s : ℕ) (u : List ℕ),
      partialSum a n = s → (∀ v, v ∈ used a n ↔ v ∈ u) →
      test xs s u = true → partialSum a (n + xs.length) = 421 := by
    intro xs
    induction xs with
    | nil =>
      intro n s u hs _ ht
      change (s == 421) = true at ht
      simpa [hs] using (show partialSum a n = 421 from hs.trans (eq_of_beq ht))
    | cons c xs ih =>
      intro n s u hs hu ht
      change (ok s u c && (List.range c).all (fun v => !(ok s u v)) &&
        test xs (s+c) (c::u)) = true at ht
      rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at ht
      obtain ⟨⟨hc,hmin⟩,hnext⟩ := ht
      have bridge (v : ℕ) : ok s u v = true ↔ eligible a n v := by
        simp [ok, eligible, hs, hu]
      have he : a (n+1) = c := by
        have le := (ha n).2 c ((bridge c).mp hc)
        by_contra hn
        have h := hmin (a (n+1)) (List.mem_range.mpr (by omega))
        rw [(bridge _).mpr (ha n).1] at h
        contradiction
      rw [List.length_cons, show n + (xs.length + 1) = n+1+xs.length by omega]
      apply ih (n+1) (s+c) (c::u) _ _ hnext
      · rw [sum_succ, hs, he]
      · intro v
        have hu' : used a (n+1) = insert c (used a n) := by
          unfold used
          rw [show Icc 1 (n+1) = insert (n+1) (Icc 1 n) by
            ext k; simp only [mem_insert, mem_Icc]; omega]
          rw [image_insert, he]
        rw [hu', mem_insert, List.mem_cons, hu]
  exact sound [2,1,4,6,10,8,12,16,14,24,30,22,18,26,34,36,20,28,38,40,32]
    0 0 [] (by simp [partialSum]) (by simp [used]) (by decide +kernel)

lemma small_covered {a : ℕ → ℕ} (ha : IsGreedy a) {j : ℕ} (hj : 0 < j) (hs : j ≤ 20) :
    2*j ∈ used a 21 := by
  by_contra miss
  have hc := missing_cost ha (by decide : 0 < 20) {j}
    (singleton_subset_iff.mpr (mem_Icc.mpr ⟨hj,hs⟩))
    (by simpa using miss)
  rw [card_singleton, checkpoint ha] at hc
  omega

-- An explicit deadline for each j, without any global bound on growth.
lemma deadline (h₁ : H1) (h₂ : H2) (h₃ : H3) {a : ℕ → ℕ} (ha : IsGreedy a)
    {j : ℕ} (hj : 20 < j) :
    2*j ∈ used a (8 * max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2) + 1) := by
  let M := max j ((partialSum a (j+1) - (1 + j*(j+1))) / 2)
  let Z := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    x < x.minFac ^ 4
  let C := Z.filter fun n =>
    let x := partialSum a n + 2*j
    x.minFac ^ 3 ≤ x
  let B := (Finset.Icc (j+1) (8*M)).filter fun n =>
    let x := partialSum a n + 2*j
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ x < p ^ 3 ∧ p*q = x
  have hZ : 6 * M.sqrt ≤ Z.card := h₁ a ha j hj
  have hC : 3 * C.card ≤ Z.card := h₂ a ha j hj
  have hB : 2 * B.card ≤ Z.card := h₃ a ha j hj
  have hjM : j ≤ M := le_max_left _ _
  have hu : partialSum a (j+1) < 1 + j*(j+1) + 2*(M.sqrt+1)*(M.sqrt+1) := by
    have hm : (partialSum a (j+1) - (1 + j*(j+1))) / 2 ≤ M := le_max_right _ _
    have hs : M < (M.sqrt+1)*(M.sqrt+1) := Nat.sqrt_lt.mp (by omega)
    rw [mul_assoc 2]
    omega
  refine window_cover ha (by omega : 0 < j) (T := 8*M) (by omega) hu Z C B
    (filter_subset _ _) ?_ ?_ (by omega)
  · exact fun n hn h => mem_filter.mpr ⟨hn,h⟩
  · exact fun n hn p q hp hq hl hc he =>
      mem_filter.mpr ⟨(mem_filter.mp hn).1, p, q, hp, hq, hl, hc, he⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a054408.main := by
  intro h₁ h₂ h₃
  obtain ⟨a, ha⟩ := exists_greedy
  refine ⟨a, ha, ?_⟩
  intro k hk hkpos
  obtain ⟨j,rfl⟩ := hk
  rw [← two_mul]
  have occurs : ∃ m, 2*j ∈ used a m := by
    by_cases hs : j ≤ 20
    · exact ⟨_, small_covered ha (by omega) hs⟩
    · exact ⟨_, deadline h₁ h₂ h₃ ha (by omega)⟩
  obtain ⟨m,hm⟩ := occurs
  obtain ⟨i,hi,e⟩ := mem_image.mp hm
  exact ⟨i,(mem_Icc.mp hi).1,e⟩

end OMA.R_oeis_a054408_R3

