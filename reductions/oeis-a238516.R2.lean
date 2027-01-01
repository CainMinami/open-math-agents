import OMAStatements.S_oeis_a238516

-- Credit: @antanairesis
/-! Six partition prime tests from OEIS A238516, comments (i) and (ii).
The finite calculation uses the smallest allowed part. A distinct partition
loses that part permanently when one copy is removed. -/

namespace OMA.R_oeis_a238516_R2
open OMA.S_oeis_a238516 Nat.Partition Finset

private lemma count_with_part {a n : ℕ} (ha : 1 ≤ a) (h : a ≤ n)
    (P : Nat.Partition n → Prop) (Q : Nat.Partition (n-a) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (compat : ∀ π, P ((partitionWithPartEquiv ha h).symm π).val ↔ Q π) :
    ((univ.filter P).filter (fun π => a ∈ π.parts)).card = (univ.filter Q).card := by
  classical
  rw [filter_filter]
  let e := partitionWithPartEquiv ha h
  refine card_bij' (fun π hπ => e ⟨π, (mem_filter.mp hπ).2.2⟩) (fun σ _ => (e.symm σ).val) ?_ ?_ ?_ ?_
  · intro π hπ
    refine mem_filter.mpr ⟨mem_univ _, (compat _).mp ?_⟩
    change P (e.symm (e _)).val
    rw [Equiv.symm_apply_apply]
    exact (mem_filter.mp hπ).2.1
  · intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, (compat _).mpr (mem_filter.mp hσ).2, (e.symm σ).property⟩
  · intro π hπ
    rw [Equiv.symm_apply_apply]
  · intro σ hσ
    exact e.apply_symm_apply σ

lemma part_table :
    ∃ f : Bool → ℕ → ℕ → ℕ,
      (∀ n, p n = f false 1 n) ∧ (∀ n, q n = f true 1 n) ∧
      (∀ d a, f d a 0 = 1) ∧
      (∀ d a n, 0 < n → n < a → f d a n = 0) ∧
      (∀ d a n, 1 ≤ a → a ≤ n →
        f d a n = f d (a+1) n + f d (if d then a+1 else a) (n-a)) := by
  classical
  let B (d : Bool) (a : ℕ) {n : ℕ} (π : Nat.Partition n) :=
    (∀ i ∈ π.parts, a ≤ i) ∧ (d = true → π.parts.Nodup)
  let f := fun d a n => (univ.filter (B d a (n := n))).card
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    unfold p
    change Fintype.card _ = (univ.filter (B false 1 (n := n))).card
    rw [← card_univ, filter_true_of_mem]
    intro π _
    exact ⟨fun i h => π.parts_pos h, by simp⟩
  · intro n
    unfold q f
    congr 1
    refine filter_congr fun π _ => ?_
    have h : ∀ i ∈ π.parts, 1 ≤ i := fun _ hi => π.parts_pos hi
    exact ⟨fun hπ => ⟨h, fun _ => hπ⟩, fun hπ => hπ.2 rfl⟩
  · intro d a
    unfold f
    rw [filter_true_of_mem, card_univ, Fintype.card_unique]
    intro π _
    simp [B]
  · intro d a n hn h
    unfold f
    rw [card_eq_zero, filter_eq_empty_iff]
    intro π _ hπ
    have e : π.parts = 0 := by
      refine Multiset.eq_zero_of_forall_notMem fun i hi => ?_
      exact h.not_ge ((hπ.1 _ hi).trans (le_of_mem_parts hi))
    have hn0 := π.parts_sum
    simp [e] at hn0
    omega
  intro d a n ha h
  unfold f
  rw [← card_filter_add_card_filter_not (s := univ.filter (B d a (n := n)))
      (fun π => a ∈ π.parts), add_comm]
  congr 1
  · rw [filter_filter]
    congr 1
    refine filter_congr fun π _ => ?_
    change ((∀ i ∈ π.parts, a ≤ i) ∧ _) ∧ a ∉ π.parts ↔ (∀ i ∈ π.parts, a+1 ≤ i) ∧ _
    grind
  refine count_with_part ha h _ _ ?_
  intro π
  simp only [B, partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons,
    Multiset.nodup_cons]
  cases d <;> grind

/-- A bounded triangular array is a certificate for both partition functions.
Both recursive calls lower the sum of the remainder and the number of allowed parts. -/
lemma verify_table (N : ℕ) (u : Bool → ℕ → ℕ → ℕ)
    (check : ∀ (d : Bool) (i j : Fin (N+1)),
      let a := i.val+1
      let n := j.val
      u d a n = if n = 0 then 1 else if n < a then 0 else
        u d (a+1) n + u d (if d then a+1 else a) (n-a)) :
    ∀ n ≤ N, p n = u false 1 n ∧ q n = u true 1 n := by
  obtain ⟨f, hp, hq, hzero, hlt, hrec⟩ := part_table
  suffices h : ∀ t d a n, 1 ≤ a → a ≤ N + 1 → n ≤ N → n + (N+1-a) ≤ t → f d a n = u d a n by
    intro n hn
    rw [hp, hq]
    exact ⟨h (2*N) false 1 n le_rfl (by omega) hn (by omega),
      h (2*N) true 1 n le_rfl (by omega) hn (by omega)⟩
  intro t
  induction t using Nat.strong_induction_on
  rename_i t ih
  intro d a n ha haN hnN ht
  have c := check d ⟨a-1, by omega⟩ ⟨n, by omega⟩
  simp only [Nat.sub_add_cancel ha] at c
  rw [c]
  split
  · subst n
    exact hzero _ _
  split
  · exact hlt _ _ _ (by omega) (by omega)
  rw [hrec d a n ha (by omega)]
  refine congrArg₂ Nat.add ?_ ?_
  · exact ih (t-1) (by omega) d (a+1) n (by omega) (by omega) hnN (by omega)
  split <;> exact ih (t-1) (by omega) d _ _ (by omega) (by omega) (by omega) (by omega)



/-- A small number with no prime divisor up to the chosen square-root bound
is prime. Reusing a few factorials suffices for all the finite tests. -/
private lemma trial_prime (x r : ℕ) (h : 2 ≤ x ∧ x < (r+1)^2 ∧ x.gcd r.factorial = 1) :
    x.Prime := by
  obtain ⟨hx, hlt, hg⟩ := h
  have hm : r < x.minFac := (Nat.coprime_factorial_iff (by omega : x ≠ 1)).mp hg
  by_contra hn
  have hlo := Nat.minFac_sq_le_self (by omega) hn
  exact (not_lt_of_ge (Nat.pow_le_pow_left hm 2)) (lt_of_le_of_lt hlo hlt)

/- The bounded verification uses each clause in its original order (indices 0 to 5).
The row of coefficients is encoded in base 2^20. We check the recurrence
on every entry before using the row. No assumption about digit carries is needed. -/
set_option maxHeartbeats 2800000 in
set_option maxRecDepth 5500 in
lemma initial (n : ℕ) (hn : n ≤ 50) (i : ℕ) (hi : i < 6)
    (h : (if i = 0 ∨ i = 4 then 1 else if i = 1 then 4 else if i = 2 then 5 else if i = 3 then 6 else 3) < n) :
    ∃ k, (if i = 2 then 3 else 0) < k ∧ k < n ∧
    (let x := if i < 4 then p n else q n
    let b := if i = 0 then p k + 1 else if i = 1 then p k - 1 else q k
    if i % 2 = 0 then x * b + 1 else x * b - 1).Prime := by
  let u := fun (d : Bool) (a n : ℕ) =>
    let base := 1048576
    let row := (List.range (51 - a)).foldl (fun acc i : ℕ =>
      let z := base ^ (50 - i)
      let factor := if d then z+1 else (z ^ (50/(50-i) + 1) - 1) / (z-1)
      (acc * factor) % base^51) 1
    (row / base^n) % base
  have ht := verify_table 50 u (by unfold u; decide +kernel)
  have hits : ∀ (j : Fin 51) (t : Fin 6),
      let n := j.val
      let i := t.val
      (if i = 0 ∨ i = 4 then 1 else if i = 1 then 4 else if i = 2 then 5 else if i = 3 then 6 else 3) < n →
      ∃ l : Fin n, let k := l.val
        (if i = 2 then 3 else 0) < k ∧
        let y := (let x := if i < 4 then u false 1 n else u true 1 n
          let b := if i = 0 then u false 1 k + 1 else if i = 1 then u false 1 k - 1 else u true 1 k
          if i % 2 = 0 then x * b + 1 else x * b - 1)
        let r := if y < 4 then 1 else if y < 16 then 3 else if y < 256 then 15
          else if y < 65536 then 255 else if y < 1000000 then 999 else 5840
        2 ≤ y ∧ y < (r+1)^2 ∧ y.gcd r.factorial = 1 := by
    unfold u
    decide +kernel
  obtain ⟨k, hk, htest⟩ := hits ⟨n, by omega⟩ ⟨i, hi⟩ h
  refine ⟨k.val, hk, k.isLt, ?_⟩
  have hkN : k.val ≤ 50 := le_trans k.isLt.le hn
  rw [(ht n hn).1, (ht n hn).2, (ht _ hkN).1, (ht _ hkN).2]
  exact trial_prime _ _ htest

/-- With 6m ≤ n there are m partitions into odd parts greater than one.
They consist of a suitable number of threes and one last odd part. -/
lemma no_ones {n m : ℕ} (hm : 6*m ≤ n) (F : ℕ → Prop) [DecidablePred F]
    (hf : ∀ a, ¬ Even a → F a) :
    m ≤ ((restricted n F).filter fun π => 1 ∉ π.parts).card := by
  let r (j : Fin m) := 2*j.val + (1 - n%2)
  let L (j : Fin m) := (n - 3*r j) ::ₘ Multiset.replicate (r j) 3
  have parts : ∀ j, ∀ i ∈ L j, 3 ≤ i ∧ ¬ Even i := by
    intro j i hi
    simp only [L, Multiset.mem_cons, Multiset.mem_replicate, r] at hi
    rw [Nat.even_iff]
    omega
  let π (j : Fin m) : Nat.Partition n :=
    ⟨L j, fun {i} hi => lt_of_lt_of_le (by decide : 0 < 3) (parts j i hi).1, by
      simp only [L, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, r]
      omega⟩
  rw [← Fintype.card_fin m, ← card_univ]
  refine card_le_card_of_injOn π ?_ ?_
  · intro j _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · exact fun i hi => hf i (parts j i hi).2
    · exact fun h => (by decide : ¬ 3 ≤ 1) (parts j _ h).1
  · intro j _ k _ h
    have hl := congrArg (fun t : Nat.Partition n => t.parts.card) h
    simp only [π, L, Multiset.card_cons, Multiset.card_replicate, r] at hl
    exact Fin.ext (by omega)

private lemma restricted_step {n m : ℕ} (hn : 1 ≤ n) (hm : 6*m ≤ n)
    (F : ℕ → Prop) [DecidablePred F] (hf : ∀ a, ¬ Even a → F a) :
    (restricted (n-1) F).card + m ≤ (restricted n F).card := by
  have h₁ : F 1 := hf 1 (by simp)
  have eq : ((restricted n F).filter fun π => 1 ∈ π.parts).card =
      (restricted (n-1) F).card := by
    refine count_with_part le_rfl hn _ _ ?_
    intro σ
    simp [h₁]
  rw [← card_filter_add_card_filter_not (s := restricted n F) (fun π => 1 ∈ π.parts), eq]
  exact Nat.add_le_add_left (no_ones hm F hf) _

lemma gap {k n m : ℕ} (hk : k < n) (hm : 6*m ≤ n)
    (F : ℕ → Prop) [DecidablePred F] (hf : ∀ a, ¬ Even a → F a) :
    (restricted k F).card + m ≤ (restricted n F).card := by
  have mono : Monotone (fun j => (restricted j F).card) := by
    refine monotone_nat_of_le_succ fun j => ?_
    simpa using restricted_step (n := j+1) (m := 0) (by omega) (by simp) F hf
  have h : (restricted k F).card ≤ (restricted (n-1) F).card := mono (by omega : k ≤ n-1)
  exact le_trans (Nat.add_le_add_right h _) (restricted_step (by omega) hm F hf)

lemma growth {k n : ℕ} (hk : k < n) (hn : 50 < n) :
    p k + 4 ≤ p n ∧ q k + 4 ≤ q n ∧ q k ≤ p k := by
  refine ⟨?_, ?_, ?_⟩
  · have hp := gap hk (m := 4) (by omega) (fun _ => True) (by simp)
    simpa [restricted, p] using hp
  · have hq := gap hk (m := 4) (by omega) (fun x => ¬ Even x) (by simp)
    change (odds k).card + 4 ≤ (odds n).card at hq
    rw [card_odds_eq_card_distincts, card_odds_eq_card_distincts] at hq
    exact hq
  · unfold q p
    rw [← card_univ]
    exact card_le_card (filter_subset _ _)

/-- A composite survivor is a product a b of two primes with a ≤ b < a².
In particular, equality of the factors is the only diagonal case. -/
lemma surviving_product {y : ℕ} (hy : 2 ≤ y)
    (hs : y < y.minFac ^ 3) (hc : ¬ y.Prime) :
    let a := y.minFac
    let b := y / a
    a.Prime ∧ b.Prime ∧ a ≤ b ∧ b < a^2 ∧ a*b = y := by
  let a := y.minFac
  let b := y / a
  have ha : a.Prime := Nat.minFac_prime (by omega)
  have hab : a*b = y := Nat.mul_div_cancel' (Nat.minFac_dvd y)
  have h₁ : a ≤ b := by
    have h : a^2 ≤ y := Nat.minFac_sq_le_self (by omega) hc
    exact le_of_not_gt fun hba => (not_lt_of_ge h) (by
      rw [← hab, sq]
      exact Nat.mul_lt_mul_of_pos_left hba ha.pos)
  have h₂ : b < a^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := a)
    rw [hab, ← pow_succ']
    exact hs
  have hb : 2 ≤ b := ha.two_le.trans h₁
  have hdiv : b ∣ y := ⟨a, hab.symm.trans (Nat.mul_comm _ _)⟩
  have hmin : a ≤ b.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : b ≠ 1)).two_le ((Nat.minFac_dvd b).trans hdiv)
  refine ⟨ha, ?_, h₁, h₂, hab⟩
  by_contra hn
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hmin 2).trans
    (Nat.minFac_sq_le_self (by omega) hn))) h₂

/-- A lower bound for the product on the sifted set forces a prime.
The distinct-factor products cancel. In the absence of a prime, at most
one square can remain, and even its root is below the threshold. -/
lemma force_prime (X : ℕ) (S : Finset ℕ) (hx : 3 ≤ X)
    (size : ∀ y ∈ S, y < (X-1)^2)
    (diag : ∀ r s : ℕ, r.Prime → s.Prime → r^2 ∈ S → s^2 ∈ S → r = s)
    (mass :
      let R := S.filter fun y => 2 ≤ y ∧ y < y.minFac^3
      let D := S.filter fun y =>
          let a := y.minFac
          let b := y / a
          2 ≤ y ∧ a < b ∧ b < a^2 ∧ b.Prime
      (X-1) * (∏ y ∈ D, y.minFac) ≤ ∏ y ∈ R, y.minFac) :
    ∃ y ∈ S, Nat.Prime y := by
  let R := S.filter fun y => 2 ≤ y ∧ y < y.minFac^3
  let D := S.filter fun y =>
    let a := y.minFac
    let b := y / a
    2 ≤ y ∧ a < b ∧ b < a^2 ∧ b.Prime
  change (X-1) * (∏ y ∈ D, y.minFac) ≤ ∏ y ∈ R, y.minFac at mass
  have sub : D ⊆ R := by
    intro y hy
    obtain ⟨hS, h₂, _, hlt, _⟩ := mem_filter.mp hy
    refine mem_filter.mpr ⟨hS, h₂, ?_⟩
    have h := Nat.mul_lt_mul_of_pos_left hlt (Nat.minFac_pos y)
    rw [Nat.mul_div_cancel' (Nat.minFac_dvd y), ← pow_succ'] at h
    exact h
  by_contra! hbad
  have sq_only : ∀ y ∈ R \ D, y ∈ S ∧ y.minFac.Prime ∧ y.minFac^2 = y := by
    intro y hy
    obtain ⟨hR, hD⟩ := mem_sdiff.mp hy
    obtain ⟨hS, h₂, h₃⟩ := mem_filter.mp hR
    obtain ⟨ha, hb, hab, hlt, he⟩ := surviving_product h₂ h₃ (hbad y hS)
    refine ⟨hS, ha, ?_⟩
    rcases hab.eq_or_lt with h | h
    · exact (sq _).trans ((congrArg (y.minFac * ·) h).trans he)
    · exact False.elim (hD (mem_filter.mpr ⟨hS, h₂, h, hlt, hb⟩))
  have one : (∏ y ∈ R \ D, y.minFac) < X-1 := by
    rcases (R \ D).eq_empty_or_nonempty with e | ⟨y, hy⟩
    · rw [e, prod_empty]
      omega
    obtain ⟨hS, hp, hsq⟩ := sq_only y hy
    have e : R \ D = {y} := by
      ext z
      rw [mem_singleton]
      constructor
      · intro hz
        obtain ⟨hzS, hzp, he⟩ := sq_only z hz
        have h := diag _ _ hzp hp (he.symm ▸ hzS) (hsq.symm ▸ hS)
        exact he.symm.trans ((congrArg (· ^ 2) h).trans hsq)
      · rintro rfl
        exact hy
    rw [e, prod_singleton]
    exact lt_of_not_ge fun h => (size y hS).not_ge (hsq ▸ Nat.pow_le_pow_left h 2)
  have hpos : 0 < ∏ y ∈ D, y.minFac := Finset.prod_pos fun y _ => Nat.minFac_pos y
  rw [← prod_sdiff (f := Nat.minFac) sub] at mass
  exact mass.not_gt (Nat.mul_lt_mul_of_pos_right one hpos)

/- In each row X is the outer partition count, and S is the set of values.
R keeps integers with no prime factor at most their cube root. D is the
set of products a*b of primes with a < b < a². Taking logarithms, the
three estimates compare the total log of the least prime factors on R
with its contribution on D plus log(X-1). Neither side uses a primality
test on the candidates themselves. The fourth problem is Diophantine. -/

/-- Ordinary partitions with shifted multipliers. -/
def H1 : Prop :=
  ∀ n : ℕ, 50 < n → ∀ plus : Bool,
    let X := p n
    let S := (Ioo 0 n).image fun k =>
      if plus then X * (p k + 1) + 1 else X * (p k - 1) - 1
    let R := S.filter fun y => 2 ≤ y ∧ y < y.minFac^3
    let D := S.filter fun y =>
        let a := y.minFac
        let b := y / a
        2 ≤ y ∧ a < b ∧ b < a^2 ∧ b.Prime
    (X-1) * (∏ y ∈ D, y.minFac) ≤ ∏ y ∈ R, y.minFac

/-- Ordinary partitions with distinct-part multipliers. -/
def H2 : Prop :=
  ∀ n : ℕ, 50 < n → ∀ plus : Bool,
    let X := p n
    let S := (Ioo (if plus then 3 else 0) n).image fun k =>
      if plus then X * q k + 1 else X * q k - 1
    let R := S.filter fun y => 2 ≤ y ∧ y < y.minFac^3
    let D := S.filter fun y =>
        let a := y.minFac
        let b := y / a
        2 ≤ y ∧ a < b ∧ b < a^2 ∧ b.Prime
    (X-1) * (∏ y ∈ D, y.minFac) ≤ ∏ y ∈ R, y.minFac

/-- Distinct partitions in both positions. -/
def H3 : Prop :=
  ∀ n : ℕ, 50 < n → ∀ plus : Bool,
    let X := q n
    let S := (Ioo 0 n).image fun k =>
      if plus then X * q k + 1 else X * q k - 1
    let R := S.filter fun y => 2 ≤ y ∧ y < y.minFac^3
    let D := S.filter fun y =>
        let a := y.minFac
        let b := y / a
        2 ≤ y ∧ a < b ∧ b < a^2 ∧ b.Prime
    (X-1) * (∏ y ∈ D, y.minFac) ≤ ∏ y ∈ R, y.minFac

/-- Exceptional rows only. Two distinct prime squares have to occur with
the indicated factorization or sum. Ruling out that event suffices. If it
does occur, only a square-root sieve in those rows is needed. -/
def H4 : Prop :=
  ∀ n : ℕ, 50 < n → ∀ i : ℕ, i < 6 →
    let X := if i < 4 then p n else q n
    let S := (Ioo (if i = 2 then 3 else 0) n).image fun k =>
      let x := if i < 4 then p n else q n
      let b := if i = 0 then p k + 1 else if i = 1 then p k - 1 else q k
      if i % 2 = 0 then x * b + 1 else x * b - 1
    ∀ r s : ℕ, r.Prime → s.Prime → r < s → s < X-1 → r^2 ∈ S → s^2 ∈ S →
      (s+r = X ∨ ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d*e = X ∧
        d ∣ s-r ∧ e ∣ s+r ∧ Nat.gcd d e ∣ 2) →
      ∃ z ∈ S, 2 ≤ z ∧ z < z.minFac^2

/-- Two distinct prime square roots in the same progression force a split of
the modulus, with no common odd factor on the two sides. -/
lemma split_modulus {r s X : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hrs : r < s) (hsx : s < X-1) (hx : X ∣ s^2 - r^2) :
    s+r = X ∨ ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d*e = X ∧
      d ∣ s-r ∧ e ∣ s+r ∧ Nat.gcd d e ∣ 2 := by
  rw [Nat.sq_sub_sq, Nat.mul_comm] at hx
  obtain ⟨d, e, hd, he, de⟩ := Nat.dvd_mul.mp hx
  by_cases hsum : s+r = X
  · exact Or.inl hsum
  have hd' : 1 < d := by
    have hn : d ≠ 1 := by
      intro hz
      rw [hz, one_mul] at de
      rw [de] at he
      exact hsum (Nat.eq_of_dvd_of_lt_two_mul (by omega) he (by omega))
    have hp := Nat.pos_of_dvd_of_pos hd (by omega)
    omega
  have he' : 1 < e := by
    have hn : e ≠ 1 := by
      intro hz
      rw [hz, mul_one] at de
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hp := Nat.pos_of_dvd_of_pos he (by omega)
    omega
  refine Or.inr ⟨d, e, hd', he', de, hd, he, ?_⟩
  have hcop : Nat.Coprime r (Nat.gcd d e) := by
    refine hr.coprime_iff_not_dvd.mpr fun h => ?_
    have hrdiv := (h.trans (Nat.gcd_dvd_left d e)).trans hd
    have hr' := (Nat.dvd_sub_iff_left hrs.le (dvd_refl r)).mp hrdiv
    exact hrs.ne' ((hs.dvd_iff_eq hr.ne_one).mp hr')
  have heq : s+r - (s-r) = 2*r := by omega
  have hdiv := Nat.dvd_sub ((Nat.gcd_dvd_right d e).trans he) ((Nat.gcd_dvd_left d e).trans hd)
  rw [heq] at hdiv
  exact hcop.symm.dvd_of_dvd_mul_right hdiv

private lemma collision {X : ℕ} {S : Finset ℕ} {plus : Prop} [Decidable plus]
    (size : ∀ y ∈ S, y < (X-1)^2)
    (row : ∀ y ∈ S, 2 ≤ y → X ∣ (if plus then y-1 else y+1))
    (hsieve : ∀ r s : ℕ, r.Prime → s.Prime → r < s → s < X-1 → r^2 ∈ S → s^2 ∈ S →
      (s+r = X ∨ ∃ d e : ℕ, 1 < d ∧ 1 < e ∧ d*e = X ∧
        d ∣ s-r ∧ e ∣ s+r ∧ Nat.gcd d e ∣ 2) →
      ∃ z ∈ S, 2 ≤ z ∧ z < z.minFac^2)
    (hbad : ¬ ∃ z ∈ S, Nat.Prime z)
    {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hrs : r < s)
    (hrS : r^2 ∈ S) (hsS : s^2 ∈ S) : False := by
  have hx : s < X-1 := lt_of_not_ge fun h => (size _ hsS).not_ge (Nat.pow_le_pow_left h 2)
  have hr2 : 2 ≤ r^2 := by nlinarith [hr.two_le]
  have hs2 : 2 ≤ s^2 := by nlinarith [hs.two_le]
  have hd : X ∣ s^2 - r^2 := by
    have hd := Nat.dvd_sub (row _ hsS hs2) (row _ hrS hr2)
    split at hd <;> convert hd using 1 <;> omega
  obtain ⟨z, hz, hz₂, hlt⟩ := hsieve r s hr hs hrs hx hrS hsS (split_modulus hr hs hrs hx hd)
  refine hbad ⟨z, hz, ?_⟩
  by_contra hn
  exact hlt.not_ge (Nat.minFac_sq_le_self (by omega) hn)

private lemma all_rows (h₁ : H1) (h₂ : H2) (h₃ : H3) (h₄ : H4)
    (n i : ℕ) (hi : i < 6)
    (h : (if i = 0 ∨ i = 4 then 1 else if i = 1 then 4 else if i = 2 then 5 else if i = 3 then 6 else 3) < n) :
    ∃ k, (if i = 2 then 3 else 0) < k ∧ k < n ∧
    (let x := if i < 4 then p n else q n
    let b := if i = 0 then p k + 1 else if i = 1 then p k - 1 else q k
    if i % 2 = 0 then x * b + 1 else x * b - 1).Prime := by
  by_cases hn : n ≤ 50
  · exact initial n hn i hi h
  have hn' := Nat.lt_of_not_ge hn
  let X := if i < 4 then p n else q n
  let Y (k : ℕ) :=
    let x := if i < 4 then p n else q n
    let b := if i = 0 then p k + 1 else if i = 1 then p k - 1 else q k
    if i % 2 = 0 then x * b + 1 else x * b - 1
  let S := (Ioo (if i = 2 then 3 else 0) n).image Y
  have hx : 3 ≤ X := by
    obtain ⟨hp, hq, _⟩ := growth (k := 0) (by omega) hn'
    unfold X
    split <;> omega
  have size : ∀ y ∈ S, y < (X-1)^2 := by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
    obtain ⟨hp, hq, hqp⟩ := growth (mem_Ioo.mp hk).2 hn'
    let b := if i = 0 then p k + 1 else if i = 1 then p k - 1 else q k
    have hb : b + 3 ≤ X := by
      unfold b X
      split_ifs <;> omega
    have hyb : Y k ≤ X * b + 1 := by
      change (if i % 2 = 0 then X * b + 1 else X * b - 1) ≤ _
      split <;> omega
    have he : X - 1 + 1 = X := by omega
    exact hyb.trans_lt (by nlinarith [Nat.mul_le_mul_left X hb])
  have mass :
      let R := S.filter fun y => 2 ≤ y ∧ y < y.minFac^3
      let D := S.filter fun y =>
          let a := y.minFac
          let b := y / a
          2 ≤ y ∧ a < b ∧ b < a^2 ∧ b.Prime
      (X-1) * (∏ y ∈ D, y.minFac) ≤ ∏ y ∈ R, y.minFac := by
    unfold S Y X
    interval_cases i
    · exact h₁ n hn' true
    · exact h₁ n hn' false
    · exact h₂ n hn' true
    · exact h₂ n hn' false
    · exact h₃ n hn' true
    · exact h₃ n hn' false
  have row : ∀ y ∈ S, 2 ≤ y → X ∣ (if i % 2 = 0 then y-1 else y+1) := by
    intro y hy hy₂
    obtain ⟨k, _, rfl⟩ := mem_image.mp hy
    let b := if i = 0 then p k + 1 else if i = 1 then p k - 1 else q k
    change 2 ≤ (if i % 2 = 0 then X*b + 1 else X*b - 1) at hy₂
    refine ⟨b, ?_⟩
    unfold Y
    dsimp only
    change (if i % 2 = 0 then (if i % 2 = 0 then X*b + 1 else X*b - 1) - 1
      else (if i % 2 = 0 then X*b + 1 else X*b - 1) + 1) = X*b
    split_ifs at hy₂ ⊢ <;> omega
  have hpS : ∃ z ∈ S, Nat.Prime z := by
    by_contra hbad
    refine hbad (force_prime X S hx size ?_ mass)
    intro r s hr hs hrS hsS
    rcases lt_trichotomy r s with hlt | he | hgt
    · exact False.elim (collision size row (h₄ n hn' i hi) hbad hr hs hlt hrS hsS)
    · exact he
    · exact False.elim (collision size row (h₄ n hn' i hi) hbad hs hr hgt hsS hrS)
  obtain ⟨y, hy, hp⟩ := hpS
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
  exact ⟨k, (mem_Ioo.mp hk).1, (mem_Ioo.mp hk).2, hp⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a238516.main := by
  intro h₁ h₂ h₃ h₄
  have row := all_rows h₁ h₂ h₃ h₄
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨k, hk, hkn, hpr⟩ := row n 0 (by decide) hn
    refine ⟨k, hk, hkn, ?_⟩
    change (p n * (p k + 1) + 1).Prime at hpr
    rwa [Nat.mul_comm]
  · intro n hn
    obtain ⟨k, hk, hkn, hpr⟩ := row n 1 (by decide) hn
    change (p n * (p k - 1) - 1).Prime at hpr
    have hpk : 2 ≤ p k := by
      by_contra! h
      have hz : p k - 1 = 0 := by omega
      simp [hz] at hpr
      exact Nat.not_prime_zero hpr
    refine ⟨k, hk, hkn, hpk, ?_⟩
    rwa [Nat.mul_comm]
  · exact fun n => row n 2 (by decide)
  · exact fun n => row n 3 (by decide)
  · exact fun n => row n 4 (by decide)
  · exact fun n => row n 5 (by decide)



end OMA.R_oeis_a238516_R2
