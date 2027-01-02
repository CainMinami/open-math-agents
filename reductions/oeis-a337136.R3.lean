import OMAStatements.S_oeis_a337136
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Nat.Log

/-!
# A337136 via unbounded prime terms and two closure properties

The prime terms are unbounded, unconditionally. Label each step by the least
prime dividing both the output and the preceding sum. Outputs for a fixed
label strictly increase. If all prime terms were below B, every block of
B+1 consecutive pairs would contain a term larger than both predecessors.
At such positions the preceding sum has only prime factors below B.
The two preceding labels and the sum determine the position uniquely.
This forces linearly many distinct triples, against the square-root bound
for smooth numbers with a fixed prime cutoff.

H1 asks only for the leading power of two of each prime term. Unboundedness
then gives arbitrarily large powers of two, hence every positive even term.
H2 asks for halving only at doubles of odd prime powers where the odd prime
does not divide the preceding sum. Otherwise the greedy rule already forces
the half to occur earlier. Prime powers suffice by the same greedy argument
as in oeis-a337136.R1.

Source: https://oeis.org/A337136
Credit: @darekkasan
-/

namespace OMA.R_oeis_a337136_R3
open Finset OMA.S_oeis_a337136

/-- If a prime occurs, so does the largest power of two at most that prime. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ i, 1 ≤ i → (a i).Prime →
  ∃ j, 1 ≤ j ∧ a j = 2 ^ Nat.log 2 (a i)

/-- Halving at the exceptional doubles of odd prime powers. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsA337136 a → ∀ p k n : ℕ, p.Prime → 2 < p →
  1 ≤ k → 3 ≤ n → a n = 2 * p^k → ¬ p ∣ a (n-2) + a (n-1) →
  ∃ j, 1 ≤ j ∧ a j = p^k

variable {a : ℕ → ℕ} {B n : ℕ}

lemma label_spec (ha : IsA337136 a) (hn : 3 ≤ n) :
    ((Nat.gcd (a n) (a (n - 2) + a (n - 1))).minFac).Prime ∧ (Nat.gcd (a n) (a (n - 2) + a (n - 1))).minFac ∣ a n ∧ (Nat.gcd (a n) (a (n - 2) + a (n - 1))).minFac ∣ (a (n - 2) + a (n - 1)) := by
  exact ⟨Nat.minFac_prime (ha.2.2 n hn).1.2.2,
    dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _),
    dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)⟩

/-- Every smaller positive multiple of a prime dividing the sum has appeared. -/
lemma earlier (ha : IsA337136 a) (hn : 3 ≤ n)
    {p m : ℕ} (hp : p.Prime) (hs : p ∣ (a (n - 2) + a (n - 1)))
    (hm : 1 ≤ m) (hd : p ∣ m) (hlt : m < a n) :
    ∃ i ∈ Ico 1 n, a i = m := by
  by_contra h
  have fresh : ∀ i ∈ Ico 1 n, a i ≠ m := fun i hi e => h ⟨i, hi, e⟩
  have elig : Nat.gcd m ((a (n - 2) + a (n - 1))) ≠ 1 := by
    intro e
    have d := Nat.dvd_gcd hd hs
    rw [e] at d
    exact hp.ne_one (Nat.eq_one_of_dvd_one d)
  exact (Nat.not_le_of_lt hlt) ((ha.2.2 n hn).2 ⟨hm, fresh, elig⟩)

lemma prime_bound (ha : IsA337136 a) (hb : ∀ i, 1 ≤ i → (a i).Prime → a i < B) (hn : 3 ≤ n)
    {p : ℕ} (hp : p.Prime) (hs : p ∣ (a (n - 2) + a (n - 1))) (hle : p ≤ a n) : p < B := by
  rcases hle.eq_or_lt with e | h
  · subst p
    exact hb n (by omega) hp
  · obtain ⟨i,hi,rfl⟩ := earlier ha hn hp hs hp.one_le (dvd_refl p) h
    exact hb i (mem_Ico.mp hi).1 hp

lemma label_lt (ha : IsA337136 a) (hb : ∀ i, 1 ≤ i → (a i).Prime → a i < B) (hn : 3 ≤ n) :
    (Nat.gcd (a n) (a (n - 2) + a (n - 1))).minFac < B := by
  obtain ⟨hp,hd,hs⟩ := label_spec ha hn
  exact prime_bound ha hb hn hp hs (Nat.le_of_dvd (ha.2.2 n hn).1.1 hd)

lemma increasing (ha : IsA337136 a) {i j : ℕ}
    (hi : 3 ≤ i) (hij : i < j) (e : (Nat.gcd (a i) (a (i - 2) + a (i - 1))).minFac = (Nat.gcd (a j) (a (j - 2) + a (j - 1))).minFac) : a i < a j := by
  have hj : 3 ≤ j := by omega
  obtain ⟨hp, _, hs⟩ := label_spec ha hi
  have hd := (label_spec ha hj).2.1
  rw [← e] at hd
  have fresh := (ha.2.2 j hj).1.2.1
  rcases lt_trichotomy (a i) (a j) with h | h | h
  · exact h
  · exact False.elim (fresh i (mem_Ico.mpr ⟨by omega, hij⟩) h)
  · obtain ⟨k, hk, he⟩ := earlier ha hi hp hs (ha.2.2 j hj).1.1 hd h
    obtain ⟨hk1,hki⟩ := mem_Ico.mp hk
    exact False.elim (fresh k (mem_Ico.mpr ⟨hk1, by omega⟩) he)

lemma term_le (ha : IsA337136 a) (hb : ∀ i, 1 ≤ i → (a i).Prime → a i < B) (hn : 3 ≤ n) :
    a n ≤ B * n := by
  obtain ⟨hp, _, hs⟩ := label_spec ha hn
  have h := label_lt ha hb hn
  by_contra! bad
  let f := fun i : ℕ => (Nat.gcd (a n) (a (n - 2) + a (n - 1))).minFac * (i + 1)
  have sub : (range n).image f ⊆ (Ico 1 n).image a := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have lt : f i < a n := lt_of_le_of_lt
      (Nat.mul_le_mul h.le (mem_range.mp hi)) bad
    have pos : 1 ≤ f i := Nat.mul_pos hp.pos (Nat.succ_pos _)
    obtain ⟨k,hk,hke⟩ := earlier ha hn hp hs pos (dvd_mul_right _ _) lt
    exact mem_image.mpr ⟨k,hk,hke⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Nat.succ.inj (Nat.mul_left_cancel hp.pos e)
  have c := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ inj, card_range, Nat.card_Ico] at c
  omega


/-- At a peak, each prime divisor of the sum occurs as an actual term. -/
lemma smooth_peak (ha : IsA337136 a) (hb : ∀ i, 1 ≤ i → (a i).Prime → a i < B)
    (hn : 5 ≤ n) (hk : (a (n - 2) < a n ∧ a (n - 1) < a n)) : (a (n - 2) + a (n - 1)) ∈ Nat.smoothNumbers B := by
  rw [Nat.mem_smoothNumbers']
  intro p hp hs
  apply prime_bound ha hb (show 3 ≤ n by omega) hp hs
  obtain ⟨hq, hd, hqS⟩ := label_spec ha (show 3 ≤ n by omega)
  rcases eq_or_ne p ((Nat.gcd (a n) (a (n - 2) + a (n - 1))).minFac) with e | e
  · rw [e]
    exact Nat.le_of_dvd (ha.2.2 n (by omega)).1.1 hd
  · have ds := ((Nat.coprime_primes hp hq).mpr e).mul_dvd_of_dvd_of_dvd hs hqS
    have lt : (a (n - 2) + a (n - 1)) < 2 * a n := by
      obtain ⟨h1,h2⟩ := hk
      omega
    have pos : 0 < (a (n - 2) + a (n - 1)) := by
      have hprev := (ha.2.2 (n-1) (by omega)).1.1
      omega
    have mul := (Nat.mul_le_mul_left p hq.two_le).trans (Nat.le_of_dvd pos ds)
    omega

/-- In any block of B+1 disjoint consecutive pairs the pair maxima cannot
be nonincreasing, since two maxima have the same label. -/
lemma peak_in_block (ha : IsA337136 a) (hb : ∀ i, 1 ≤ i → (a i).Prime → a i < B)
    (t : ℕ) (ht : 3 ≤ t) :
    ∃ j, t + 2 ≤ j ∧ j < t + (2 * B + 2) ∧ (a (j - 2) < a j ∧ a (j - 1) < a j) := by
  have pick : ∀ i : ℕ, ∃ m : ℕ, t + 2*i ≤ m ∧ m ≤ t + 2*i + 1 ∧
      a (t + 2*i) ≤ a m ∧ a (t + 2*i + 1) ≤ a m := by
    intro i
    rcases le_total (a (t+2*i)) (a (t+2*i+1)) with h | h
    · exact ⟨t+2*i+1, by omega, le_rfl, h, le_rfl⟩
    · exact ⟨t+2*i, le_rfl, by omega, le_rfl, h⟩
  choose m hm using pick
  have pigeon : #(range B) < #(range (B+1)) := by simp
  have map : Set.MapsTo (fun i => (Nat.gcd (a (m i)) (a ((m i) - 2) + a ((m i) - 1))).minFac) (range (B+1)) (range B) := by
    intro i _
    exact mem_range.mpr (label_lt ha hb (show 3 ≤ m i from by have := (hm i).1; omega))
  obtain ⟨i,hi,j,hj,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to pigeon map
  by_contra h
  have step : ∀ l : ℕ, l < B → a (m (l+1)) ≤ a (m l) := by
    intro l hl
    let u := t + 2*l
    have h₀ : a u ≤ a (m l) := (hm l).2.2.1
    have h₁ : a (u+1) ≤ a (m l) := (hm l).2.2.2
    have h₂ : a (u+2) ≤ a (m l) := by
      by_contra! hh
      refine h ⟨u+2, by unfold u; omega, by unfold u; omega, ?_⟩
      rw [show u+2-2 = u by omega, show u+2-1 = u+1 by omega]
      omega
    have h₃ : a (u+3) ≤ a (m l) := by
      by_contra! hh
      refine h ⟨u+3, by unfold u; omega, by unfold u; omega, ?_⟩
      rw [show u+3-2 = u+1 by omega, show u+3-1 = u+2 by omega]
      omega
    have hm' := hm (l+1)
    rcases (show m (l+1) = u+2 ∨ m (l+1) = u+3 by unfold u; omega) with e | e
    · rw [e]; exact h₂
    · rw [e]; exact h₃
  have neg : ∀ x y : ℕ, x < y → y ≤ B → (Nat.gcd (a (m x)) (a ((m x) - 2) + a ((m x) - 1))).minFac ≠ (Nat.gcd (a (m y)) (a ((m y) - 2) + a ((m y) - 1))).minFac := by
    intro x y hxy hy eq
    have hx := hm x
    have hy' := hm y
    have strict := increasing ha (show 3 ≤ m x from by omega)
      (show m x < m y from by omega) eq
    have weak : ∀ z, x ≤ z → z ≤ B → a (m z) ≤ a (m x) := by
      intro z hz
      induction z, hz using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ z _ ih =>
        intro hzB
        exact (step z hzB).trans (ih (by omega))
    exact (Nat.not_le_of_lt strict) (weak y hxy.le hy)
  rcases lt_or_gt_of_ne hne with l | l
  · exact neg i j l (Nat.le_of_lt_succ (mem_range.mp hj)) he
  · exact neg j i l (Nat.le_of_lt_succ (mem_range.mp hi)) he.symm

/-- For two fixed labels, the sum of the corresponding consecutive terms
increases with their position. -/
lemma code_inj (ha : IsA337136 a) {i j : ℕ} (hi : 5 ≤ i) (hij : i < j)
    (h1 : (Nat.gcd (a (i-2)) (a ((i-2) - 2) + a ((i-2) - 1))).minFac = (Nat.gcd (a (j-2)) (a ((j-2) - 2) + a ((j-2) - 1))).minFac) (h2 : (Nat.gcd (a (i-1)) (a ((i-1) - 2) + a ((i-1) - 1))).minFac = (Nat.gcd (a (j-1)) (a ((j-1) - 2) + a ((j-1) - 1))).minFac)
    (hs : (a (i - 2) + a (i - 1)) = (a (j - 2) + a (j - 1))) : False := by
  have l := increasing ha (by omega) (by omega) h1
  have r := increasing ha (by omega) (by omega) h2
  omega

lemma count_blocks (ha : IsA337136 a) (hb : ∀ i, 1 ≤ i → (a i).Prime → a i < B) (M : ℕ) :
    M ≤ B * B * 2 ^ #(Nat.primesBelow B) * (2 * B * (2*B+5) * (M+1)).sqrt := by
  let W := 2 * B + 2
  let X := 2 * B * (2*B+5) * (M+1)
  have blocks : ∀ i : ℕ, ∃ n, 3 + W*i + 2 ≤ n ∧ n < 3 + W*i + W ∧ (a (n - 2) < a n ∧ a (n - 1) < a n) :=
    fun i => peak_in_block ha hb (3 + W*i) (by omega)
  choose k hk using blocks
  have low : ∀ i, 5 ≤ k i := by
    intro i
    have := (hk i).1
    omega
  have ord : StrictMono k := by
    intro i j hij
    have hmul : W*(i+1) ≤ W*j := Nat.mul_le_mul_left W hij
    rw [Nat.mul_succ] at hmul
    have := (hk i).2.1
    have := (hk j).1
    omega
  have high : ∀ i < M, (a ((k i) - 2) + a ((k i) - 1)) ≤ X := by
    intro i hi
    have hmul : W*(i+1) ≤ W*M := Nat.mul_le_mul_left W hi
    rw [Nat.mul_succ] at hmul
    have size : k i ≤ (2*B+5)*(M+1) := by
      have h := (hk i).2.1
      have eq : (2*B+5)*(M+1) = W*M + 3*M + W + 3 := by unfold W; ring
      omega
    have h₁ := term_le ha hb (show 3 ≤ k i - 2 by have := low i; omega)
    have h₂ := term_le ha hb (show 3 ≤ k i - 1 by have := low i; omega)
    calc
      (a ((k i) - 2) + a ((k i) - 1)) ≤ B * (k i) + B * (k i) :=
        Nat.add_le_add (h₁.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
          (h₂.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
      _ = 2 * B * (k i) := by ring
      _ ≤ 2 * B * ((2*B+5)*(M+1)) := Nat.mul_le_mul_left _ size
      _ = X := by unfold X; ring
  let f (i : ℕ) := ((Nat.gcd (a (k i - 2)) (a ((k i - 2) - 2) + a ((k i - 2) - 1))).minFac, (Nat.gcd (a (k i - 1)) (a ((k i - 1) - 2) + a ((k i - 1) - 1))).minFac, (a ((k i) - 2) + a ((k i) - 1)))
  let T := (range B) ×ˢ ((range B) ×ˢ (Nat.smoothNumbersUpTo X B))
  have maps : Set.MapsTo f (range M) T := by
    intro i hi
    have h5 := low i
    exact mem_product.mpr ⟨mem_range.mpr (label_lt ha hb (by omega)), mem_product.mpr
      ⟨mem_range.mpr (label_lt ha hb (by omega)), Nat.mem_smoothNumbersUpTo.mpr
        ⟨high i (mem_range.mp hi), smooth_peak ha hb h5 (hk i).2.2⟩⟩⟩
  have inj : Set.InjOn f (range M) := by
    intro i _ j _ he
    unfold f at he
    simp only [Prod.mk.injEq] at he
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (code_inj ha (low i) (ord h) he.1 he.2.1 he.2.2)
    · exact h
    · exact False.elim (code_inj ha (low j) (ord h) he.1.symm he.2.1.symm he.2.2.symm)
  have card := card_le_card_of_injOn f maps inj
  simp only [T, card_range, card_product] at card
  calc
    M ≤ B * (B * #(Nat.smoothNumbersUpTo X B)) := card
    _ ≤ B * (B * (2 ^ #(Nat.primesBelow B) * X.sqrt)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.smoothNumbersUpTo_card_le X B))
    _ = _ := by unfold X; ring

lemma growth_contradiction (C K : ℕ)
    (h : ∀ M : ℕ, M ≤ C * (K * (M+1)).sqrt) : False := by
  let M := 2*C^2*K+1
  have hp : 0 < M := Nat.succ_pos _
  have e : M^2 < M^2 := calc
    M^2 ≤ (C * (K * (M+1)).sqrt)^2 := Nat.pow_le_pow_left (h M) 2
    _ = C^2 * (K * (M+1)).sqrt^2 := mul_pow _ _ _
    _ ≤ C^2 * (K * (M+1)) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ ≤ C^2 * (K * (2*M)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2*C^2*K*M := by ring
    _ < M*M := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hp
    _ = M^2 := by ring
  exact Nat.lt_irrefl _ e

/-- The prime terms of every A337136 sequence are unbounded. -/
theorem unbounded_prime_terms (ha : IsA337136 a) (L : ℕ) :
    ∃ n, 1 ≤ n ∧ L < a n ∧ (a n).Prime := by
  by_contra! h
  have hb : ∀ i, 1 ≤ i → (a i).Prime → a i < L+1 := by
    intro i hi hp
    by_contra! bad
    exact h i hi (by omega) hp
  exact growth_contradiction _ _ (count_blocks ha hb)

lemma forced_multiple (ha : IsA337136 a) {p k m : ℕ} (hp : p.Prime)
    (hm : 1 ≤ m) (hd : p ∣ m) (hlt : m < p^k) (hbig : 2 < p^k)
    (hit : ∃ i, 1 ≤ i ∧ a i = p^k) : ∃ i, 1 ≤ i ∧ a i = m := by
  obtain ⟨i,hi,he⟩ := hit
  have hi3 : 3 ≤ i := by
    have h1 := ha.1
    have h2 := ha.2.1
    by_cases e : i = 1
    · subst i; omega
    by_cases e' : i = 2
    · subst i; omega
    omega
  have hs : p ∣ a (i-2) + a (i-1) := by
    by_contra h
    have hg := (ha.2.2 i hi3).1.2.2
    rw [he] at hg
    exact hg ((hp.coprime_iff_not_dvd.mpr h).pow_left k)
  obtain ⟨j,hj,ej⟩ := earlier ha hi3 hp hs hm hd (he.symm ▸ hlt)
  exact ⟨j,(mem_Ico.mp hj).1,ej⟩

lemma all_even (ha : IsA337136 a) (h₁ : H1) {m : ℕ} (hm : 1 ≤ m)
    (hd : 2 ∣ m) : ∃ j, 1 ≤ j ∧ a j = m := by
  obtain ⟨i,hi,hl,hp⟩ := unbounded_prime_terms ha (2*m+4)
  have bound := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (a i)
  rw [pow_succ] at bound
  exact forced_multiple ha Nat.prime_two hm hd
    (show m < 2 ^ Nat.log 2 (a i) by omega) (by omega) (h₁ a ha i hi hp)

lemma odd_power (ha : IsA337136 a) (h₁ : H1) (h₂ : H2)
    {p k : ℕ} (hp : p.Prime) (ho : 2 < p) (hk : 1 ≤ k) (hb : 2 < p^k) :
    ∃ j, 1 ≤ j ∧ a j = p^k := by
  obtain ⟨i,hi,he⟩ := all_even ha h₁ (show 1 ≤ 2 * p^k by omega) (dvd_mul_right _ _)
  have hi3 : 3 ≤ i := by
    have hfirst := ha.1
    have hsecond := ha.2.1
    by_cases e : i = 1
    · subst i; omega
    by_cases e' : i = 2
    · subst i; omega
    omega
  by_cases hs : p ∣ a (i-2) + a (i-1)
  · have hd : p ∣ p^k := dvd_pow_self p (by omega)
    obtain ⟨j,hj,ej⟩ := earlier ha hi3 hp hs (show 1 ≤ p^k by omega) hd (by omega)
    exact ⟨j,(mem_Ico.mp hj).1,ej⟩
  · exact h₂ a ha p k i hp ho hk hi3 he hs

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337136.main := by
  intro h₁ h₂ a ha m hm
  by_cases e : m = 1
  · exact ⟨1, by decide, ha.1.trans e.symm⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd e
  by_cases ep : p = 2
  · subst p
    exact all_even ha h₁ hm hd
  have ho : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm ep)
  let k := (Nat.log p (m+2)).succ
  have lt : m+2 < p^k := Nat.lt_pow_succ_log_self hp.one_lt _
  have hb : 2 < p^k := by omega
  exact forced_multiple ha hp hm hd (show m < p^k by omega) hb
    (odd_power ha h₁ h₂ hp ho (Nat.succ_pos _) hb)

end OMA.R_oeis_a337136_R3
