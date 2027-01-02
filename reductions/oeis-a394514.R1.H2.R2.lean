import OMAReductions.R_oeis_a394514_R1

-- Reduction oeis-a394514.R1.H2.R2 of step oeis-a394514.R1.H2
-- Credit: @HoganV

/-!
# Delayed primes and the cost of an omission in A394514

Look at consecutive triples `q,y,z` starting at an index `i` with `q` prime
and `2q < i`. Suppose `p ∣ y` and a positive multiple `m` of `p` is still
missing. A rise forces `z ≤ m` by the fallback rule. If `z < q`, either
`z` is a composite below half its index, or `q*z ∣ y`. In the latter case
`z² < y`, so a large prime `z` forces an unusually large composite `y`.

The finite estimate below charges each triple to a distinct output. A
single exceptional composite index can pay for at most one output, even
though consecutive triples overlap. Neither hypothesis refers to rises,
missing values, or first occurrences of multiples.
-/

namespace OMA.R_oeis_a394514_R1_H2_R2

open OMA.S_oeis_a394514

-- Prefix lemmas by @faddat.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddabf7d6557c6a7644110b53d04b044add840dd/proofs/oeis-a394514.R1.H1.lean#L18-L95 (via LTS Wiki)

lemma next_spec (L : List ℕ) (hq : 2 ≤ L.getD 0 0) :
    next L ∉ L ∧ 2 ≤ next L := by
  unfold next
  simp only
  split_ifs with hg
  · have h := Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)) rfl hg
    refine ⟨h.2.1, ?_⟩
    have h1 := h.2.2
    have h2 := Nat.gcd_le_left (L.getD 0 0) h.1
    omega
  · set q := L.getD 0 0
    set p := L.getD 1 0
    have hne : ({m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      refine ⟨q * (p + L.sum + 1), ?_, ?_, ?_⟩
      · have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · intro hm
        have := List.le_sum_of_mem hm
        have : p + L.sum + 1 ≤ q * (p + L.sum + 1) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · rw [Nat.gcd_mul_right_left]; omega
    obtain ⟨hp, hL, h1⟩ := Nat.sInf_mem hne
    refine ⟨hL, ?_⟩
    have h0 : 0 < sInf {m : ℕ | p < m ∧ m ∉ L ∧ 1 < Nat.gcd m q} := by omega
    have h2 := Nat.gcd_le_left q h0
    omega

lemma inv (k : ℕ) : (terms k).Nodup ∧ (∀ z ∈ terms k, 1 ≤ z) ∧ 2 ≤ (terms k).getD 0 0 ∧
    (terms k).length = k + 2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨n1, n2⟩ := next_spec (terms k) h3
    show (next (terms k) :: terms k).Nodup ∧ (∀ z ∈ next (terms k) :: terms k, 1 ≤ z) ∧
      2 ≤ (next (terms k) :: terms k).getD 0 0 ∧ (next (terms k) :: terms k).length = k + 1 + 2
    refine ⟨List.nodup_cons.mpr ⟨n1, h1⟩, ?_, by simpa using n2, by simp [h4]⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · omega
    · exact h2 z hz

lemma rev_stable (k : ℕ) : ∀ j, ∀ i, i < k + 2 →
    (terms (k + j)).reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  intro j
  induction j with
  | zero => intro i _; rfl
  | succ j ih =>
    intro i hi
    show (next (terms (k + j)) :: terms (k + j)).reverse.getD i 0 = _
    rw [List.reverse_cons, List.getD_append _ _ _ _ (by rw [List.length_reverse, (inv _).2.2.2]; omega)]
    exact ih i hi

lemma a_eq (n M : ℕ) (h : n ≤ M) : a n = (terms M).reverse.getD (n - 1) 0 := by
  unfold a
  have := rev_stable n (M - n) (n - 1) (by omega)
  rw [Nat.add_sub_cancel' h] at this
  exact this.symm

lemma prefix_facts : OMA.R_oeis_a394514_R1.H1 := by
  refine ⟨fun n hn => ?_, fun i hi j hj h => ?_⟩
  · show 1 ≤ OMA.S_oeis_a394514.a n
    rw [a_eq n n le_rfl]
    have hl := (inv n).2.2.2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)]
    exact (inv n).2.1 _ (List.mem_reverse.mp (List.getElem_mem _))
  · simp only [Set.mem_ofPred_eq] at hi hj
    rw [a_eq i (max i j) (le_max_left _ _), a_eq j (max i j) (le_max_right _ _)] at h
    have hl := (inv (max i j)).2.2.2
    have hnd := List.nodup_reverse.mpr (inv (max i j)).1
    rw [List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega)] at h
    have := (List.Nodup.getElem_inj_iff hnd).mp h
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4ddabf7d6557c6a7644110b53d04b044add840dd/reductions/oeis-a394514.R1.H2.R1.lean#L88-L150 (via LTS Wiki)

lemma column_prev_mem (n : ℕ) : (terms n).getD 1 0 ∈ terms n := by
  have hl := (inv n).2.2.2
  rw [List.getD_eq_getElem _ _ (by omega)]
  exact List.getElem_mem _

lemma column_next_gcd (n : ℕ) : 1 < Nat.gcd (next (terms n)) ((terms n).getD 0 0) := by
  unfold next
  simp only
  split_ifs with hg
  · exact (Nat.findGreatest_of_ne_zero
      (P := fun m => 0 < m ∧ m ∉ terms n ∧ 1 < Nat.gcd m ((terms n).getD 0 0))
      rfl hg).2.2
  · let q := (terms n).getD 0 0
    let x := (terms n).getD 1 0
    have hq : 2 ≤ q := (inv n).2.2.1
    have hne : ({m : ℕ | x < m ∧ m ∉ terms n ∧ 1 < Nat.gcd m q} : Set ℕ).Nonempty := by
      have hlarge : x + (terms n).sum + 1 ≤ q * (x + (terms n).sum + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      refine ⟨q * (x + (terms n).sum + 1), ?_, ?_, ?_⟩
      · omega
      · intro hm
        have hsum := List.le_sum_of_mem hm
        omega
      · rw [Nat.gcd_mul_right_left]
        omega
    exact (Nat.sInf_mem hne).2.2

lemma column_rise_le (n m : ℕ) (hrise : (terms n).getD 1 0 < next (terms n))
    (hmpos : 0 < m) (hmunused : m ∉ terms n)
    (hgcd : 1 < Nat.gcd m ((terms n).getD 0 0)) : next (terms n) ≤ m := by
  unfold next at hrise ⊢
  simp only at hrise ⊢
  split_ifs with hg
  · rw [if_pos hg] at hrise
    have hbound := Nat.findGreatest_le
      (P := fun j => 0 < j ∧ j ∉ terms n ∧ 1 < Nat.gcd j ((terms n).getD 0 0))
      ((terms n).getD 1 0 - 1)
    omega
  · by_cases hm : (terms n).getD 1 0 < m
    · exact Nat.sInf_le
        (s := {j : ℕ | (terms n).getD 1 0 < j ∧ j ∉ terms n ∧
          1 < Nat.gcd j ((terms n).getD 0 0)}) ⟨hm, hmunused, hgcd⟩
    · have hne : m ≠ (terms n).getD 1 0 := by
        intro he
        apply hmunused
        rw [he]
        exact column_prev_mem n
      have hmb : m ≤ (terms n).getD 1 0 - 1 := by omega
      have hz : Nat.findGreatest
          (fun j => 0 < j ∧ j ∉ terms n ∧ 1 < Nat.gcd j ((terms n).getD 0 0))
          ((terms n).getD 1 0 - 1) = 0 := by
        simpa only [ne_eq, not_not] using hg
      exact ((Nat.findGreatest_eq_zero_iff.mp hz) hmpos hmb ⟨hmpos, hmunused, hgcd⟩).elim

/-- At most square-root many composite outliers in any prefix. -/
def H1 : Prop := ∃ C : ℕ, ∀ N : ℕ,
    ((Finset.Icc 2 N).filter fun j =>
      ¬ (a j).Prime ∧ (2 * a j < j ∨ 4 * j < a j)).card ≤ C * N.sqrt

/-- For each fixed prime, its frequency as a factor immediately after
a delayed prime is not bounded by any constant times the square root. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → ∀ C : ℕ, ∃ N : ℕ, 1 ≤ N ∧
    C * N.sqrt < ((Finset.Icc 2 N).filter fun i =>
      i + 2 ≤ N ∧ (a i).Prime ∧ 2 * a i < i ∧ p ∣ a (i + 1)).card

lemma pos {i : ℕ} (hi : 1 ≤ i) : 0 < a i := prefix_facts.1 hi

lemma inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j :=
  prefix_facts.2 hi hj h

lemma read_prefix {n k : ℕ} (hk : k < n + 2) :
    a (k + 1) = (terms n).reverse.getD k 0 := by
  rw [a_eq (k+1) (n+2) (by omega), Nat.add_sub_cancel, rev_stable n 2 k hk]

lemma head_eq (n : ℕ) : a (n + 2) = (terms n).getD 0 0 := by
  have hl := (inv n).2.2.2
  rw [read_prefix (n := n) (k := n+1) (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

lemma at_index {i : ℕ} (hi : 2 ≤ i) :
    a i = (terms (i-2)).getD 0 0 ∧ a (i-1) = (terms (i-2)).getD 1 0 ∧
    a (i+1) = next (terms (i-2)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [add_comm 2, Nat.add_sub_cancel]
  refine ⟨head_eq n, ?_, head_eq (n+1)⟩
  have hl := (inv n).2.2.2
  rw [show n+2-1 = n+1 by omega, read_prefix (n := n) (by omega),
    List.getD_eq_getElem _ _ (by rw [List.length_reverse]; omega),
    List.getElem_reverse, List.getD_eq_getElem _ _ (by omega)]
  congr 1
  omega

lemma free {i m : ℕ} (hi : 2 ≤ i) (h : ∀ j, 1 ≤ j → j ≤ i → a j ≠ m) :
    m ∉ terms (i - 2) := by
  intro hm
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hm)
  have hk' : k < i - 2 + 2 := by simpa [List.length_reverse, (inv _).2.2.2] using hk
  apply h (k+1) (by omega) (by omega)
  rw [read_prefix hk', List.getD_eq_getElem _ _ hk]
  exact he

lemma adjacent {i : ℕ} (hi : 2 ≤ i) : 1 < Nat.gcd (a (i+1)) (a i) := by
  obtain ⟨h, _, hn⟩ := at_index hi
  rw [hn, h]
  exact column_next_gcd _

lemma prime_right {i : ℕ} (hi : 2 ≤ i) (hq : (a i).Prime) : a i ∣ a (i+1) := by
  apply hq.dvd_iff_not_coprime.mpr
  intro h
  exact (adjacent hi).ne h.symm.gcd_eq_one.symm

/-- Two prime endpoints force a multiplicative, rather than additive, cost. -/
lemma bridge {i : ℕ} (hi : 2 ≤ i) (hq : (a i).Prime) (hz : (a (i+2)).Prime) :
    a i * a (i+2) ∣ a (i+1) := by
  have hne : a i ≠ a (i+2) := fun e => by
    have := inj (by omega) (by omega) e
    omega
  apply ((Nat.coprime_primes hq hz).mpr hne).mul_dvd_of_dvd_of_dvd (prime_right hi hq)
  apply hz.dvd_iff_not_coprime.mpr
  intro h
  exact (adjacent (i := i+1) (by omega)).ne h.gcd_eq_one.symm

lemma composite_right {i : ℕ} (hi : 2 ≤ i) (hq : (a i).Prime) : ¬(a (i+1)).Prime := by
  intro hy
  have he := (Nat.prime_dvd_prime_iff_eq hq hy).mp (prime_right hi hq)
  have := inj (by omega) (by omega) he
  omega

/-- Every unused admissible value below the comparison term forces a drop
at least as high as that value. -/
lemma lower_choice {i v : ℕ} (hi : 2 ≤ i) (hv : 0 < v) (hlt : v < a (i-1))
    (hu : ∀ j, 1 ≤ j → j ≤ i → a j ≠ v) (hg : 1 < Nat.gcd v (a i)) :
    v ≤ a (i+1) ∧ a (i+1) < a (i-1) := by
  obtain ⟨h, hp, hn⟩ := at_index hi
  rw [h] at hg
  rw [hp] at hlt
  rw [hn, hp]
  let L := terms (i-2)
  let P := fun m => 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0)
  have hb : v ≤ L.getD 1 0 - 1 := Nat.le_sub_one_of_lt hlt
  have he := Nat.le_findGreatest (P := P) hb ⟨hv, free hi hu, hg⟩
  have hnz : Nat.findGreatest P (L.getD 1 0 - 1) ≠ 0 := (hv.trans_le he).ne'
  change v ≤ next L ∧ next L < L.getD 1 0
  unfold next
  simp only
  rw [if_pos hnz]
  exact ⟨he, lt_of_le_of_lt (Nat.findGreatest_le _) (Nat.sub_lt (hv.trans hlt) (by decide))⟩

/-- A local test for the counted transitions: if the incoming multiple
is `(b+1)q` and `bq` is unused, the outgoing multiple is exactly `bq`. -/
lemma previous_multiplier {i b : ℕ} (hi : 2 ≤ i) (hq : (a i).Prime) (hb : 0 < b)
    (hx : a (i-1) = (b+1) * a i) (hu : ∀ j, 1 ≤ j → j ≤ i → a j ≠ b * a i) :
    a (i+1) = b * a i := by
  have hlt : b * a i < a (i-1) := by
    rw [hx]
    exact (Nat.mul_lt_mul_right hq.pos).mpr (by omega)
  have hg : 1 < Nat.gcd (b * a i) (a i) := by rw [Nat.gcd_mul_left_left]; exact hq.one_lt
  obtain ⟨hlo, hhi⟩ := lower_choice hi (Nat.mul_pos hb hq.pos) hlt hu hg
  obtain ⟨c, hc⟩ := prime_right hi hq
  rw [hx, hc, mul_comm (a i)] at hhi
  have hcb := (Nat.mul_lt_mul_right hq.pos).mp hhi
  apply le_antisymm _ hlo
  rw [hc, mul_comm]
  exact Nat.mul_le_mul_right _ (by omega)

lemma rise_bound {i p m : ℕ} (hi : 2 ≤ i) (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) (hpy : p ∣ a (i+1)) (hr : a i < a (i+2))
    (hu : ∀ j, 1 ≤ j → j ≤ i+1 → a j ≠ m) : a (i+2) ≤ m := by
  have hg := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm)
    (Nat.dvd_gcd hpm hpy))
  have hi' : 2 ≤ i+1 := by omega
  obtain ⟨h, hprev, hn⟩ := at_index hi'
  rw [Nat.add_sub_cancel] at hprev
  rw [h] at hg
  rw [hprev, hn] at hr
  rw [hn]
  exact column_rise_le _ _ hr hm (free hi' hu) hg

/-- Charge every large output to a composite index. A large prime drop
forces both a large absolute value and a large cofactor in the middle. -/
lemma charge {i p m B : ℕ} (hi : 2 ≤ i) (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) (hq : (a i).Prime) (hd : 2 * a i < i) (hpy : p ∣ a (i+1))
    (hu : ∀ j, 1 ≤ j → j ≤ i+1 → a j ≠ m) (hz : max m B < a (i+2)) :
    (¬(a (i+2)).Prime ∧ 2 * a (i+2) < i+2) ∨
    (¬(a (i+1)).Prime ∧ (B+1)*(B+1) ≤ a (i+1) ∧ a i * B < a (i+1)) := by
  have hdrop : a (i+2) ≤ a i := by
    by_contra! hr
    have := rise_bound hi hp hm hpm hpy hr hu
    omega
  by_cases h : (a (i+2)).Prime
  · have hb := Nat.le_of_dvd (pos (i := i+1) (by omega)) (bridge hi hq h)
    refine Or.inr ⟨composite_right hi hq, ?_, ?_⟩
    · exact (Nat.mul_le_mul (by omega : B+1 ≤ a i) (by omega : B+1 ≤ a (i+2))).trans hb
    · exact ((Nat.mul_lt_mul_left hq.pos).mpr (by omega : B < a (i+2))).trans_le hb
  · exact Or.inl ⟨h, by omega⟩

/-- A finite certificate usable with arbitrary samples `S` and exceptional
indices `E`. Index `j` pays for `a(j+1)` if preceded by a prime, for `a j`
otherwise. Thus one exceptional index cannot pay for two different triples. -/
lemma coverage {p m B N : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (S E : Finset ℕ)
    (hs : ∀ i ∈ S, 2 ≤ i ∧ i+2 ≤ N ∧ (a i).Prime ∧ 2 * a i < i ∧ p ∣ a (i+1))
    (low : ∀ j, 2 ≤ j → j ≤ N → ¬(a j).Prime → 2 * a j < j → j ∈ E)
    (high : ∀ i ∈ S, ¬(a (i+1)).Prime → (B+1)*(B+1) ≤ a (i+1) →
      a i * B < a (i+1) → i+1 ∈ E)
    (many : max m B + E.card < S.card) : ∃ j, 1 ≤ j ∧ j ≤ N ∧ a j = m := by
  by_contra! hmiss
  let f := fun j : ℕ => if (a (j-1)).Prime then a (j+1) else a j
  have hcount : S.card ≤ (Finset.Icc 1 (max m B) ∪ E.image f).card := by
    apply Finset.card_le_card_of_injOn (fun i => a (i+2))
    · intro i hi
      obtain ⟨h2, hn, hq, hd, hpy⟩ := hs i hi
      apply Finset.mem_union.mpr
      by_cases hz : a (i+2) ≤ max m B
      · exact Or.inl (Finset.mem_Icc.mpr ⟨pos (by omega), hz⟩)
      have hu : ∀ j, 1 ≤ j → j ≤ i+1 → a j ≠ m :=
        fun j hj hj' => hmiss j hj (by omega)
      right
      apply Finset.mem_image.mpr
      rcases charge h2 hp hm hpm hq hd hpy hu (lt_of_not_ge hz) with ⟨hc, hl⟩ | ⟨hc, hh, hb⟩
      · refine ⟨i+2, low _ (by omega) hn hc hl, ?_⟩
        simp only [f, show i+2-1 = i+1 by omega, if_neg (composite_right h2 hq)]
      · refine ⟨i+1, high i hi hc hh hb, ?_⟩
        simp only [f, Nat.add_sub_cancel, if_pos hq]
    · intro i _ j _ h
      exact Nat.add_right_cancel (inj (by omega) (by omega) h)
  have hle := hcount.trans (Finset.card_union_le _ _)
  rw [Nat.card_Icc] at hle
  have him : (E.image f).card ≤ E.card := Finset.card_image_le
  omega

/-- A fixed cofactor cap eliminates the need for *any* upper growth
assumption on composites. The sample can, for example, be constructed
from incoming multipliers by `previous_multiplier`. -/
lemma bounded_cofactor {p m B N : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (S : Finset ℕ)
    (hs : ∀ i ∈ S, 2 ≤ i ∧ i+2 ≤ N ∧ (a i).Prime ∧ 2 * a i < i ∧
      p ∣ a (i+1) ∧ a (i+1) ≤ a i * B)
    (many : max m B + ((Finset.Icc 2 N).filter fun j =>
      ¬ (a j).Prime ∧ 2 * a j < j).card < S.card) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ a j = m := by
  refine coverage hp hm hpm S _ ?_ ?_ ?_ many
  · intro i hi
    obtain ⟨h2, hn, hq, hd, hy, _⟩ := hs i hi
    exact ⟨h2, hn, hq, hd, hy⟩
  · intro j hj hn hc hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hn⟩, hc, hl⟩
  · intro i hi _ _ hb
    exact (hb.not_ge (hs i hi).2.2.2.2.2).elim

/-- A prefix with sufficiently many delayed prime transitions covers
every positive multiple of `p` up to the indicated threshold. -/
lemma band_coverage {p m N : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : p ∣ m)
    (many : max m (4*N).sqrt + ((Finset.Icc 2 N).filter fun j =>
      ¬ (a j).Prime ∧ (2 * a j < j ∨ 4 * j < a j)).card <
      ((Finset.Icc 2 N).filter fun i =>
        i+2 ≤ N ∧ (a i).Prime ∧ 2 * a i < i ∧ p ∣ a (i+1)).card) :
    ∃ j, 1 ≤ j ∧ j ≤ N ∧ a j = m := by
  refine coverage hp hm hpm _ _ ?_ ?_ ?_ many
  · intro i hi
    obtain ⟨hi, he⟩ := Finset.mem_filter.mp hi
    exact ⟨(Finset.mem_Icc.mp hi).1, he⟩
  · intro j hj hn hc hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj, hn⟩, hc, Or.inl hl⟩
  · intro i hi hc hh _
    obtain ⟨h, hn, _⟩ := Finset.mem_filter.mp hi
    have hi2 := (Finset.mem_Icc.mp h).1
    have hlarge := (Nat.lt_succ_sqrt (4*N)).trans_le hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hc, Or.inr (by omega)⟩

lemma sqrt_four (N : ℕ) : (4*N).sqrt ≤ 2 * N.sqrt + 1 := by
  have h := Nat.lt_succ_sqrt N
  have hl : (4*N).sqrt < 2 * (N.sqrt+1) := by
    apply Nat.sqrt_lt.mpr
    calc
      4*N < 4 * ((N.sqrt+1)*(N.sqrt+1)) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = 2 * (N.sqrt+1) * (2 * (N.sqrt+1)) := by ring
  omega

theorem main : H1 → H2 → OMA.R_oeis_a394514_R1.H2 := by
  rintro ⟨C, hC⟩ hfreq m hm
  change 1 ≤ m at hm
  by_cases h1 : m = 1
  · have first : a 1 = 1 := read_prefix (n := 0) (k := 0) (by decide)
    exact ⟨1, show 1 ≤ 1 from le_rfl, first.trans h1.symm⟩
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨N, hN, hmany⟩ := hfreq p hp (m + 3 + C)
  have hlo := Nat.le_mul_of_pos_right m (Nat.sqrt_pos.mpr hN)
  have hs := sqrt_four N
  rw [Nat.add_mul, Nat.add_mul] at hmany
  obtain ⟨i, hi, _, he⟩ := band_coverage (N := N) hp hm hd (by
    have := hC N
    have := Nat.sqrt_pos.mpr hN
    omega)
  exact ⟨i, hi, he⟩

end OMA.R_oeis_a394514_R1_H2_R2
