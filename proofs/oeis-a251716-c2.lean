import OMAStatements.S_oeis_a251716_c2

/-!
The permutation argument follows Theorem 1 of Applegate, Havermann,
Selcoe, Shevelev, Sloane and Zumkeller, *The Yellowstone Permutation*
(https://arxiv.org/abs/1501.01669). We then use multiples of six to
produce repeated entries arbitrarily far out in A251716.
-/

namespace Yellowstone
open OMA.S_oeis_a251716_c2 Filter

private def Eligible (n x : ℕ) : Prop :=
  0 < x ∧ (∀ i < n, a i ≠ x) ∧
    Nat.Coprime x (a (n - 1)) ∧ ¬ Nat.Coprime x (a (n - 2))

private theorem initial {n : ℕ} (hn : n ≤ 3) : a n = n := by
  rw [a.eq_1, dif_neg (by omega)]

private theorem greedy {n : ℕ} (hn : 3 < n) :
    a n = sInf {x | Eligible n x} := by
  rw [a.eq_1, dif_pos hn]
  rfl

private theorem least {n x : ℕ} (hn : 3 < n) (hx : Eligible n x) : a n ≤ x := by
  rw [greedy hn]
  exact Nat.sInf_le hx

private noncomputable def bound (n : ℕ) := (Finset.range n).sup a

private theorem bounded {i n : ℕ} (hi : i < n) : a i ≤ bound n :=
  Finset.le_sup (Finset.mem_range.mpr hi)

-- Existence at every step, with the invariants needed to continue the recursion.
private theorem valid (n : ℕ) :
    (∀ i < n, a i ≠ a n) ∧
    (1 < n → 1 < a n ∧ Nat.Coprime (a n) (a (n - 1))) ∧
    (3 < n → ¬ Nat.Coprime (a n) (a (n - 2))) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 3
    · refine ⟨fun i hi => ?_, fun h => ?_, by omega⟩
      · rw [initial (by omega : i ≤ 3), initial hn]
        omega
      · rw [initial hn, initial (by omega : n - 1 ≤ 3)]
        interval_cases n <;> decide
    have old : 1 < a (n - 2) :=
      ((ih (n - 2) (by omega)).2.1 (by omega)).1
    have adj : Nat.Coprime (a (n - 2)) (a (n - 1)) := by
      have h := ((ih (n - 1) (by omega)).2.1 (by omega)).2.symm
      exact h
    have prev : 0 < a (n - 1) := by
      have := ((ih (n - 1) (by omega)).2.1 (by omega)).1
      omega
    obtain ⟨q, hq, prime⟩ := Nat.exists_infinite_primes (bound n + 1)
    have cp : Nat.Coprime q (a (n - 1)) := by
      apply prime.coprime_iff_not_dvd.mpr
      intro hd
      have := (Nat.le_of_dvd prev hd).trans (bounded (by omega : n - 1 < n))
      omega
    have cand : Eligible n (q * a (n - 2)) := by
      refine ⟨Nat.mul_pos prime.pos (by omega), ?_, cp.mul_left adj,
        Nat.not_coprime_of_dvd_of_dvd old (dvd_mul_left _ _) (dvd_refl _)⟩
      intro i hi
      have := bounded hi
      have hle := Nat.le_mul_of_pos_right q (by omega : 0 < a (n - 2))
      omega
    have chosen : Eligible n (a n) := by
      rw [greedy (by omega : 3 < n)]
      exact Nat.sInf_mem (s := {x | Eligible n x}) ⟨_, cand⟩
    obtain ⟨hp, hf, hc, hs⟩ := chosen
    have h1 := hf 1 (by omega)
    rw [initial (by decide : 1 ≤ 3)] at h1
    exact ⟨hf, fun _ => ⟨by omega, hc⟩, fun _ => hs⟩

private theorem inj : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with h | h | h
  · exact ((valid j).1 i h he).elim
  · exact h
  · exact ((valid i).1 j h he.symm).elim

private theorem grows (b : ℕ) : ∃ N, ∀ n ≥ N, b < a n := by
  have ht : Tendsto a atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  exact eventually_atTop.mp (ht.eventually (eventually_gt_atTop b))

private theorem shared {n : ℕ} (h : 3 < n) :
    ∃ r, Nat.Prime r ∧ r ∣ a n ∧ r ∣ a (n - 2) :=
  Nat.Prime.not_coprime_iff_dvd.mp ((valid n).2.2 h)

private theorem prevCoprime {n r : ℕ} (h : 3 < n) (hr : r ∣ a n) :
    Nat.Coprime r (a (n - 1)) :=
  Nat.Coprime.of_dvd_left hr (((valid n).2.1 (by omega)).2)

-- Some prime larger than any prescribed bound divides a positive-index term.
private theorem largePrime (B : ℕ) :
    ∃ q, B < q ∧ Nat.Prime q ∧ ∃ i, 1 ≤ i ∧ q ∣ a i := by
  obtain ⟨p, hp, pp⟩ := Nat.exists_infinite_primes (B + 1)
  by_cases seen : ∃ i, 1 ≤ i ∧ p ∣ a i
  · exact ⟨p, hp, pp, seen⟩
  have absent : ∀ i, 1 ≤ i → ¬ p ∣ a i := fun i hi d => seen ⟨i, hi, d⟩
  obtain ⟨N, g⟩ := grows (p * p)
  let n := N + 4
  have hn : 3 < n := by unfold n; omega
  have big := g n (by unfold n; omega)
  obtain ⟨r, pr, dr, old⟩ := shared hn
  by_cases hr : B < r
  · exact ⟨r, hr, pr, n, by omega, dr⟩
  have cand : Eligible n (r * p) := by
    refine ⟨Nat.mul_pos pr.pos pp.pos, ?_, (prevCoprime hn dr).mul_left
      (pp.coprime_iff_not_dvd.mpr (absent _ (by omega))),
      Nat.not_coprime_of_dvd_of_dvd pr.one_lt (dvd_mul_right _ _) old⟩
    intro i _ eq
    by_cases hi : i = 0
    · subst i
      rw [initial (by decide : 0 ≤ 3)] at eq
      exact (Nat.mul_pos pr.pos pp.pos).ne' eq.symm
    exact absent i (by omega) (eq.symm ▸ dvd_mul_left p r)
  exact (big.not_ge ((least hn cand).trans (Nat.mul_le_mul_right p (by omega)))).elim

-- At the first multiple of a sufficiently large new prime q we could
-- replace q by a smaller power of p if multiples of p had stopped.
private theorem multiples {p : ℕ} (pp : Nat.Prime p) (N : ℕ) :
    ∃ i, N ≤ i ∧ p ∣ a i := by
  classical
  by_contra no
  have absent : ∀ i, N ≤ i → ¬ p ∣ a i := fun i hi d => no ⟨i, hi, d⟩
  let L := N + 4
  let t := p ^ (bound L + 1)
  have ht : bound L < t := by
    exact lt_trans (Nat.lt_succ_self _) (lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left pp.two_le _))
  have dt : p ∣ t := dvd_pow_self p (Nat.succ_ne_zero _)
  obtain ⟨q, hq, pq, seen⟩ := largePrime t
  let n := Nat.find seen
  obtain ⟨hn, dq⟩ : 1 ≤ n ∧ q ∣ a n := Nat.find_spec seen
  have pos : 0 < a n := by
    by_cases h : n = 1
    · rw [h, initial (by decide : 1 ≤ 3)]
      decide
    exact lt_trans Nat.zero_lt_one (((valid n).2.1 (by omega)).1)
  have late : L ≤ n := by
    by_contra! h
    have := (Nat.le_of_dvd pos dq).trans (bounded h)
    omega
  have h3 : 3 < n := by unfold L at late; omega
  obtain ⟨r, pr, dr, old⟩ := shared h3
  have ne : r ≠ q := by
    intro e
    apply Nat.find_min seen (show n - 2 < n by omega)
    exact ⟨by omega, e ▸ old⟩
  have prod : r * q ∣ a n :=
    ((Nat.coprime_primes pr pq).mpr ne).mul_dvd_of_dvd_of_dvd dr dq
  have cand : Eligible n (r * t) := by
    have cp := pp.coprime_iff_not_dvd.mpr (absent (n - 1) (by unfold L at late; omega))
    refine ⟨Nat.mul_pos pr.pos (by omega), ?_, (prevCoprime h3 dr).mul_left
      (cp.pow_left _), Nat.not_coprime_of_dvd_of_dvd pr.one_lt (dvd_mul_right _ _) old⟩
    intro i _ eq
    by_cases small : i < L
    · have := bounded small
      have := Nat.le_mul_of_pos_left t pr.pos
      omega
    apply absent i (by unfold L at small; omega)
    rw [eq]
    exact dvd_mul_of_dvd_right dt _
  have small := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hq pr.pos) (Nat.le_of_dvd pos prod)
  exact small.not_ge (least h3 cand)

-- When x is missing, a transition from sharing a factor with x to
-- being coprime to x forces the next term to be at most x.
private theorem transition {x i : ℕ} (hx : 0 < x) (miss : ∀ j, a j ≠ x)
    (hi : 1 < i) (hs : ¬ Nat.Coprime x (a i))
    (hc : Nat.Coprime x (a (i + 1))) : a (i + 2) ≤ x :=
  least (by omega : 3 < i + 2) ⟨hx, fun j _ => miss j, hc, hs⟩

private theorem primeOccurs {p : ℕ} (pp : Nat.Prime p) : ∃ i, a i = p := by
  by_contra! miss
  obtain ⟨N, g⟩ := grows p
  obtain ⟨i, hi, d⟩ := multiples pp (N + 2)
  have hc : Nat.Coprime p (a (i + 1)) :=
    Nat.Coprime.of_dvd_left d (((valid (i + 1)).2.1 (by omega)).2.symm)
  exact (g (i + 2) (by omega)).not_ge
    (transition pp.pos miss (by omega) (mt pp.coprime_iff_not_dvd.mp (not_not.mpr d)) hc)

private theorem occurs {x : ℕ} (hx : 1 ≤ x) : ∃ i, a i = x := by
  by_cases h1 : x = 1
  · exact ⟨1, (initial (by decide : 1 ≤ 3)).trans h1.symm⟩
  by_contra! miss
  obtain ⟨N, g⟩ := grows x
  obtain ⟨p, pp, dp⟩ := Nat.exists_prime_and_dvd h1
  obtain ⟨i, hi, di⟩ := multiples pp (N + 2)
  have persist : ∀ j ≥ i, ¬ Nat.Coprime x (a j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact Nat.not_coprime_of_dvd_of_dvd pp.one_lt dp di
    | succ j hj ih =>
      intro hc
      exact (g (j + 2) (by omega)).not_ge (transition hx miss (by omega) ih hc)
  obtain ⟨q, hq, pq⟩ := Nat.exists_infinite_primes (bound i + x + 1)
  obtain ⟨j, eq⟩ := primeOccurs pq
  have late : i ≤ j := by
    by_contra! hj
    have := bounded hj
    omega
  apply persist j late
  rw [eq]
  exact (pq.coprime_iff_not_dvd.mpr (fun d => by
    have := Nat.le_of_dvd hx d
    omega)).symm

theorem permutation (m : ℕ) (hm : 1 ≤ m) : ∃! i : ℕ, 1 ≤ i ∧ a i = m := by
  obtain ⟨i, eq⟩ := occurs hm
  have hi : 1 ≤ i := by
    by_contra! h
    rw [initial (by omega : i ≤ 3)] at eq
    omega
  exact ⟨i, ⟨hi, eq⟩, fun j hj => inj (hj.2.trans eq.symm)⟩

-- Nat.count counts strictly earlier hits, so adding one gives the OEIS column.
private theorem inRow {i n : ℕ} (hi : 1 ≤ i)
    (d : Nat.nth Nat.Prime (n - 1) ∣ a i) : ∃ k, T n (k + 1) = i := by
  classical
  let P := fun j => 1 ≤ j ∧ Nat.nth Nat.Prime (n - 1) ∣ a j
  exact ⟨Nat.count P i, Nat.nth_count (p := P) (n := i) ⟨hi, d⟩⟩

private theorem different (k l : ℕ) :
    k * (k + 1) / 2 + (k + 1) ≠ (l + 1) * (l + 2) / 2 + (l + 1) := by
  by_cases h : k ≤ l
  · have hle : k * (k + 1) ≤ l * (l + 1) := Nat.mul_le_mul h (Nat.succ_le_succ h)
    have e : (l + 1) * (l + 2) = l * (l + 1) + 2 * (l + 1) := by ring
    omega
  · have hle := Nat.mul_le_mul (show l + 1 ≤ k by omega) (show l + 2 ≤ k + 1 by omega)
    omega

theorem duplicates (B : ℕ) :
    ∃ i, B < i ∧ 1 < i ∧ ¬ (∃! j, 1 ≤ j ∧ occursAt i j) := by
  let b := bound (B + 2) + 1
  obtain ⟨i, ⟨hi, eq⟩, _⟩ := permutation (6 * b) (by unfold b; omega)
  have late : B + 2 ≤ i := by
    by_contra! h
    have := bounded h
    unfold b at eq
    omega
  obtain ⟨k, hk⟩ := inRow (n := 1) hi (by
    rw [show 1 - 1 = (0 : ℕ) by decide, Nat.nth_prime_zero_eq_two, eq]
    exact dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _)
  obtain ⟨l, hl⟩ := inRow (n := 2) hi (by
    rw [show 2 - 1 = (1 : ℕ) by decide, Nat.nth_prime_one_eq_three, eq]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ 6) _)
  refine ⟨i, by omega, by omega, fun unique => different k l (unique.unique ?_ ?_)⟩
  · refine ⟨by omega, 1, k + 1, by omega, by omega, ?_, hk⟩
    rw [show 1 + (k + 1) - 2 = k by omega, show 1 + (k + 1) - 1 = k + 1 by omega]
  · refine ⟨by omega, 2, l + 1, by omega, by omega, ?_, hl⟩
    rw [show 2 + (l + 1) - 2 = l + 1 by omega, show 2 + (l + 1) - 1 = l + 2 by omega]

end Yellowstone

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a251716_c2.main) := by
  intro conjecture
  obtain ⟨i, _, hi, repeatEntry⟩ := Yellowstone.duplicates 100
  exact repeatEntry (conjecture.mp Yellowstone.permutation i hi)
