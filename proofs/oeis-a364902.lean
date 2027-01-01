import OMAStatements.S_oeis_a364902
import Mathlib

namespace OMA.A364902Proof

open OMA.S_oeis_a364902

/-- The candidate set at the index `N`, given the list `l` of the earlier terms. -/
def S (l : List ℕ) (N : ℕ) : Set ℕ :=
  {v : ℕ | v ∉ l ∧ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
    (v = p * l.getD (k2 N - 1) 0 ∨ v = p * l.getD (k3 N - 1) 0)}

theorem mem_S {l : List ℕ} {N v : ℕ} :
    v ∈ S l N ↔ v ∉ l ∧ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧
      (v = p * l.getD (k2 N - 1) 0 ∨ v = p * l.getD (k3 N - 1) 0) := Iff.rfl

-- Basic facts on the list

theorem pre_succ (n : ℕ) : pre (n + 1) = pre n ++
    [if k2 (n + 1) = 0 ∨ k3 (n + 1) = 0 then n + 1 else sInf (S (pre n) (n + 1))] := rfl

theorem length_pre (n : ℕ) : (pre n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ, List.length_append, ih, List.length_singleton]

theorem a_succ (n : ℕ) : a (n + 1) =
    if k2 (n + 1) = 0 ∨ k3 (n + 1) = 0 then n + 1 else sInf (S (pre n) (n + 1)) := by
  rw [show a (n + 1) = (pre (n + 1)).getLastD 0 from rfl, pre_succ, List.getLastD_concat]

theorem pre_eq_map (n : ℕ) : pre n = (List.range n).map (fun i => a (i + 1)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pre_succ, List.range_succ, List.map_append, ← ih]
    simp only [List.map_cons, List.map_nil]
    rw [a_succ]

theorem mem_pre (n k : ℕ) : k ∈ pre n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = k := by
  rw [pre_eq_map, List.mem_map]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [List.mem_range] at hi
    exact ⟨i + 1, by omega, by omega, rfl⟩
  · rintro ⟨j, hj1, hj2, rfl⟩
    refine ⟨j - 1, List.mem_range.mpr (by omega), ?_⟩
    show a (j - 1 + 1) = a j
    rw [Nat.sub_add_cancel hj1]

theorem getD_pre (n k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ n) : (pre n).getD (k - 1) 0 = a k := by
  rw [List.getD_eq_getElem?_getD, pre_eq_map, List.getElem?_map,
    List.getElem?_range (show k - 1 < n by omega)]
  show a (k - 1 + 1) = a k
  rw [Nat.sub_add_cancel hk1]

-- The indices

theorem k2_lt (N : ℕ) (hN : 1 ≤ N) : k2 N < N := by
  have h := Nat.two_pow_pos (Nat.log 2 N)
  unfold k2
  omega

theorem k3_lt (N : ℕ) (hN : 1 ≤ N) : k3 N < N := by
  have h : 0 < 3 ^ Nat.log 3 N := Nat.pow_pos (by norm_num)
  unfold k3
  omega

theorem forced_pow (N : ℕ) (hN : 1 ≤ N) (hF : k2 N = 0 ∨ k3 N = 0) :
    N = 2 ^ Nat.log 2 N ∨ N = 3 ^ Nat.log 3 N := by
  have h2 := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have h3 := Nat.pow_log_le_self 3 (show N ≠ 0 by omega)
  unfold k2 k3 at hF
  omega

theorem k2_two_pow (e : ℕ) : k2 (2 ^ e) = 0 := by
  unfold k2
  rw [Nat.log_pow (show 1 < 2 by norm_num)]
  exact Nat.sub_self _

theorem k3_three_pow (e : ℕ) : k3 (3 ^ e) = 0 := by
  unfold k3
  rw [Nat.log_pow (show 1 < 3 by norm_num)]
  exact Nat.sub_self _

theorem child_k2 (k x : ℕ) (hk : k < 2 ^ x) : k2 (2 ^ x + k) = k := by
  have hlog : Nat.log 2 (2 ^ x + k) = x := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · omega
    · rw [pow_succ]
      omega
  unfold k2
  rw [hlog]
  omega

theorem three_dvd_of_k3 (N : ℕ) (hN : 2 ≤ N) (h : k3 N = 0) : 3 ∣ N := by
  have hle := Nat.pow_log_le_self 3 (show N ≠ 0 by omega)
  have heq : 3 ^ Nat.log 3 N = N := by
    unfold k3 at h
    omega
  rcases Nat.eq_zero_or_pos (Nat.log 3 N) with h0 | hpos
  · rw [h0, pow_zero] at heq
    omega
  · rw [← heq]
    exact dvd_pow_self 3 (by omega)

-- Divisibility facts

theorem dvd_of_eq' {x y : ℕ} (h : x = y) : x ∣ y := by
  subst h
  exact dvd_refl _

theorem not3_pow2 (x : ℕ) : ¬ 3 ∣ 2 ^ x := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h
  omega

theorem not2_pow3 (x : ℕ) : ¬ 2 ∣ 3 ^ x := by
  intro h
  have := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
  omega

theorem not6_pow2 (x : ℕ) : ¬ 6 ∣ 2 ^ x := fun h => not3_pow2 x (Nat.dvd_trans (by norm_num) h)

theorem not6_pow3 (x : ℕ) : ¬ 6 ∣ 3 ^ x := fun h => not2_pow3 x (Nat.dvd_trans (by norm_num) h)

theorem no_big2 (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (x : ℕ) (h : q ∣ 2 ^ x) : False := by
  have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h)
  omega

theorem no_big3 (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) (x : ℕ) (h : q ∣ 3 ^ x) : False := by
  have := Nat.le_of_dvd (by norm_num) (hq.dvd_of_dvd_pow h)
  omega

theorem not6_mul (p A : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (hA : ¬ 6 ∣ A) : ¬ 6 ∣ p * A := by
  intro h
  have h2 : 2 ∣ p * A := Nat.dvd_trans (by norm_num) h
  have h3 : 3 ∣ p * A := Nat.dvd_trans (by norm_num) h
  rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2 with h2p | h2A
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h2p
    omega
  rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3 with h3p | h3A
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
    omega
  exact hA (by omega)

theorem unit_of_prime (p A : ℕ) (h5 : 5 ≤ p) (h : (p * A).Prime) : A = 1 := by
  rcases Nat.prime_mul_iff.mp h with h' | h'
  · exact h'.2
  · omega

-- The two kinds of steps

theorem S_nonempty (l : List ℕ) (N : ℕ) (hA : 1 ≤ l.getD (k2 N - 1) 0) : (S l N).Nonempty := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (l.sum + 5)
  refine ⟨p * l.getD (k2 N - 1) 0, mem_S.mpr ⟨?_, p, hp, by omega, Or.inl rfl⟩⟩
  intro hmem
  have h1 := List.le_sum_of_mem hmem
  have h2 : p ≤ p * l.getD (k2 N - 1) 0 := Nat.le_mul_of_pos_right p hA
  omega

theorem step_forced (N : ℕ) (hN : 1 ≤ N) (hF : k2 N = 0 ∨ k3 N = 0) : a N = N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [a_succ, if_pos hF]

theorem step_free (N : ℕ) (hN : 1 ≤ N) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) :
    a N = sInf (S (pre (N - 1)) N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [a_succ, if_neg hF, Nat.add_sub_cancel]

theorem k2_pos (N : ℕ) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) : 1 ≤ k2 N := by
  have : k2 N ≠ 0 := fun h => hF (Or.inl h)
  omega

theorem k3_pos (N : ℕ) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) : 1 ≤ k3 N := by
  have : k3 N ≠ 0 := fun h => hF (Or.inr h)
  omega

theorem getD2 (N : ℕ) (hN : 1 ≤ N) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) :
    (pre (N - 1)).getD (k2 N - 1) 0 = a (k2 N) := by
  have := k2_lt N hN
  exact getD_pre (N - 1) (k2 N) (k2_pos N hF) (by omega)

theorem getD3 (N : ℕ) (hN : 1 ≤ N) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) :
    (pre (N - 1)).getD (k3 N - 1) 0 = a (k3 N) := by
  have := k3_lt N hN
  exact getD_pre (N - 1) (k3 N) (k3_pos N hF) (by omega)

theorem free_val' (N : ℕ) (hN : 1 ≤ N) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) (hA : 1 ≤ a (k2 N)) :
    a N ∉ pre (N - 1) ∧ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (a N = p * a (k2 N) ∨ a N = p * a (k3 N)) := by
  have e2 := getD2 N hN hF
  have e3 := getD3 N hN hF
  have hne : (S (pre (N - 1)) N).Nonempty := S_nonempty _ _ (by rw [e2]; exact hA)
  have hmem := Nat.sInf_mem hne
  rw [← step_free N hN hF, mem_S, e2, e3] at hmem
  exact hmem

theorem free_le (N : ℕ) (hN : 1 ≤ N) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) (v p : ℕ) (hp : p.Prime)
    (h5 : 5 ≤ p) (hv : v ∉ pre (N - 1)) (hvp : v = p * a (k2 N) ∨ v = p * a (k3 N)) : a N ≤ v := by
  rw [step_free N hN hF]
  apply Nat.sInf_le
  rw [mem_S, getD2 N hN hF, getD3 N hN hF]
  exact ⟨hv, p, hp, h5, hvp⟩

-- (1) Every term is positive and not divisible by 6

theorem good : ∀ N : ℕ, 1 ≤ N → 1 ≤ a N ∧ ¬ 6 ∣ a N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    by_cases hF : k2 N = 0 ∨ k3 N = 0
    · rw [step_forced N hN hF]
      refine ⟨hN, ?_⟩
      rcases forced_pow N hN hF with h | h
      · rw [h]
        exact not6_pow2 _
      · rw [h]
        exact not6_pow3 _
    · have g2 := ih (k2 N) (k2_lt N hN) (k2_pos N hF)
      have g3 := ih (k3 N) (k3_lt N hN) (k3_pos N hF)
      obtain ⟨_, p, hp, h5, hv⟩ := free_val' N hN hF g2.1
      rcases hv with hv | hv
      · rw [hv]
        exact ⟨le_trans g2.1 (Nat.le_mul_of_pos_left _ hp.pos), not6_mul p _ hp h5 g2.2⟩
      · rw [hv]
        exact ⟨le_trans g3.1 (Nat.le_mul_of_pos_left _ hp.pos), not6_mul p _ hp h5 g3.2⟩

theorem free_val (N : ℕ) (hN : 1 ≤ N) (hF : ¬ (k2 N = 0 ∨ k3 N = 0)) :
    a N ∉ pre (N - 1) ∧ ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ (a N = p * a (k2 N) ∨ a N = p * a (k3 N)) :=
  free_val' N hN hF (good (k2 N) (k2_pos N hF)).1

-- (2) Injectivity

theorem a_ne (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
  intro h
  have hj : 1 ≤ j := by omega
  by_cases hFj : k2 j = 0 ∨ k3 j = 0
  · have haj := step_forced j hj hFj
    by_cases hFi : k2 i = 0 ∨ k3 i = 0
    · have hai := step_forced i hi hFi
      omega
    · obtain ⟨_, p, hp, h5, hv⟩ := free_val i hi hFi
      have hdvd : p ∣ a i := by
        rcases hv with hv | hv
        · rw [hv]
          exact dvd_mul_right _ _
        · rw [hv]
          exact dvd_mul_right _ _
      rw [h, haj] at hdvd
      rcases forced_pow j hj hFj with hpow | hpow
      · rw [hpow] at hdvd
        exact no_big2 p hp h5 _ hdvd
      · rw [hpow] at hdvd
        exact no_big3 p hp h5 _ hdvd
  · apply (free_val j hj hFj).1
    rw [mem_pre]
    exact ⟨i, hi, by omega, h⟩

theorem a_inj (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j) (h : a i = a j) : i = j := by
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (a_ne i j hi hlt)
  · exact heq
  · exact absurd h.symm (a_ne j i hj hgt)

open Filter

-- If p * a k never occurs, each sufficiently late dyadic child of k
-- must be forced. Two successive ones cannot both be divisible by 3.
theorem closed_mul (k : ℕ) (hk : 1 ≤ k) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∃ n, 1 ≤ n ∧ a n = p * a k := by
  by_contra miss
  have inj : Function.Injective (fun n => a (n+1)) :=
    fun i j h => Nat.succ.inj (a_inj _ _ (by omega) (by omega) h)
  have lim := inj.tendsto_cofinite
  rw [Nat.cofinite_eq_atTop] at lim
  obtain ⟨B,hB⟩ := eventually_atTop.1 (lim.eventually (eventually_gt_atTop (p * a k)))
  have forced (e : ℕ) (he : B + k ≤ e) : 3 ∣ 2^e + k := by
    have big : e < 2^e := Nat.lt_two_pow_self
    have child := child_k2 k e (by omega)
    apply three_dvd_of_k3 _ (by omega)
    by_contra h
    have late : p * a k < a (2^e + k) := by
      simpa only [Nat.sub_add_cancel (show 1 ≤ 2^e+k by omega)] using
        hB (2^e + k - 1) (by omega)
    apply late.not_ge
    refine free_le _ (by omega) (by omega) _ p hp h5 ?_ (Or.inl (by rw [child]))
    intro mem
    obtain ⟨i,hi,_,eq⟩ := (mem_pre _ _).mp mem
    exact miss ⟨i,hi,eq⟩
  have u := forced (B+k) le_rfl
  have v := forced (B+k+1) (by omega)
  rw [pow_succ] at v
  exact not3_pow2 (B+k) (by omega)


theorem a_two_pow (e : ℕ) : a (2 ^ e) = 2 ^ e :=
  step_forced _ Nat.one_le_two_pow (Or.inl (k2_two_pow e))

theorem a_three_pow (e : ℕ) : a (3 ^ e) = 3 ^ e :=
  step_forced _ (Nat.one_le_pow _ _ (by norm_num)) (Or.inr (k3_three_pow e))

-- Any value already attained can be multiplied by any factor coprime to 6.
theorem extend_range (z : ℕ) (hz : 1 ≤ z) (az : a z = z) (r : ℕ)
    (h2 : ¬ 2 ∣ r) (h3 : ¬ 3 ∣ r) : ∃ n, 1 ≤ n ∧ a n = z * r := by
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    by_cases hr : r = 1
    · exact ⟨z, hz, by rw [hr, mul_one, az]⟩
    obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd hr
    have large : 5 ≤ p := by
      by_contra! h
      have := hp.two_le
      have : p ≠ 4 := by rintro rfl; norm_num at hp
      rcases (show p = 2 ∨ p = 3 by omega) with rfl | rfl <;> contradiction
    obtain ⟨s,rfl⟩ := d
    have hs : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at h2)
    obtain ⟨k,hk,eq⟩ := ih s (by nlinarith)
      (fun h => h2 (dvd_mul_of_dvd_right h _)) (fun h => h3 (dvd_mul_of_dvd_right h _))
    obtain ⟨n,hn,en⟩ := closed_mul k hk p hp large
    exact ⟨n, hn, by rw [en, eq]; ring⟩

theorem surj (m : ℕ) (hm : 1 ≤ m) (h6 : ¬ 6 ∣ m) : ∃ n, 1 ≤ n ∧ a n = m := by
  by_cases h : 3 ∣ m
  · obtain ⟨e,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) 3 (by decide)
    apply extend_range (3^e) (by exact Nat.one_le_pow _ _ (by decide)) (a_three_pow e) r _ hr
    intro d
    have : 2 ∣ 3^e * r := dvd_mul_of_dvd_right d _
    omega
  · obtain ⟨e,r,hr,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show m ≠ 0 by omega) 2 (by decide)
    exact extend_range _ Nat.one_le_two_pow (a_two_pow e) r hr
      (fun d => h (dvd_mul_of_dvd_right d _))


-- (6) Primes in order

theorem a_one : a 1 = 1 := by
  have h := a_two_pow 0
  rw [pow_zero] at h
  exact h

theorem a_two : a 2 = 2 := by
  have h := a_two_pow 1
  rw [pow_one] at h
  exact h

theorem a_three : a 3 = 3 := by
  have h := a_three_pow 1
  rw [pow_one] at h
  exact h

theorem prime_min (i : ℕ) (hi : 1 ≤ i) (hpr : (a i).Prime) (h5 : 5 ≤ a i) (q : ℕ) (hq : q.Prime)
    (hq5 : 5 ≤ q) (hqn : q ∉ pre (i - 1)) : a i ≤ q := by
  have hF : ¬ (k2 i = 0 ∨ k3 i = 0) := by
    intro hF
    have hai := step_forced i hi hF
    rcases forced_pow i hi hF with h | h
    · exact no_big2 (a i) hpr h5 _ (dvd_of_eq' (hai.trans h))
    · exact no_big3 (a i) hpr h5 _ (dvd_of_eq' (hai.trans h))
  obtain ⟨_, p, hp, hp5, hv⟩ := free_val i hi hF
  rcases hv with hv | hv
  · have h1 : a (k2 i) = 1 := unit_of_prime p _ hp5 (by rw [← hv]; exact hpr)
    apply free_le i hi hF q q hq hq5 hqn
    left
    rw [h1, mul_one]
  · have h1 : a (k3 i) = 1 := unit_of_prime p _ hp5 (by rw [← hv]; exact hpr)
    apply free_le i hi hF q q hq hq5 hqn
    right
    rw [h1, mul_one]

theorem primes_order (i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hpi : (a i).Prime) (hpj : (a j).Prime) :
    a i < a j := by
  have hj : 1 ≤ j := by omega
  have hne := a_ne i j hi hij
  have h2i := hpi.two_le
  have h2j := hpj.two_le
  have fixed (n : ℕ) (hn : 1 ≤ n) (h : n ≤ 3) : a n = n := by
    interval_cases n
    · exact a_one
    · exact a_two
    · exact a_three
  by_cases small : a j ≤ 3
  · have eq := a_inj j (a j) hj (by omega) (fixed _ (by omega) small).symm
    rw [fixed i hi (by omega)]
    omega
  have large : 5 ≤ a j := by
    have : a j ≠ 4 := fun e => (by norm_num : ¬ Nat.Prime 4) (e ▸ hpj)
    omega
  by_cases big : 5 ≤ a i
  · apply lt_of_le_of_ne _ hne
    apply prime_min i hi hpi big _ hpj large
    intro mem
    obtain ⟨k,hk,hkj,eq⟩ := (mem_pre _ _).mp mem
    exact a_ne k j hk (by omega) eq
  · omega

end OMA.A364902Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a364902.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact OMA.A364902Proof.good
  · exact OMA.A364902Proof.a_inj
  · exact OMA.A364902Proof.surj
  · exact OMA.A364902Proof.primes_order

