import OMAStatements.S_oeis_a326390_c2
-- Problem: oeis-a326390-c2
-- Upstream: open-math-agents statements/oeis-a326390-c2.lean (declaration OMA.S_oeis_a326390_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
We transfer `kept` and `entry` from `Fin (m + 1)` to `ZMod (m + 1)` where `finRotate` is `(· + 1)`:
1. For `n ≥ 3`, double-counting kept edges and using negation and swap symmetries shows each edge
   is kept by `2 * n! / (n - 1)` permutations, yielding `mean n = 2 / (n - 1) + 2 → 2`.
2. For `n > 3`, permutations with `kept p = n - 2` split into two opposite-direction isometric runs
   of lengths `≥ 2`, bijecting with `ZMod n × ZMod n × Fin (n - 3)` (`n^2 * (n - 3)`).
3. For `n > 4`, marked pairs `(p, b₀)` with `kept p = n - 3` and `b₀` broken count `3 * T(n, n - 3)`
   and biject with `ZMod n × ZMod n × Bool × T3` of size `2 * n^2 * (n - 4) * (2n - 7)`, giving
   `(entry n (n - 3) : ℚ) = 4/3 n^4 - 10 n^3 + 56/3 n^2`.
-/

namespace OMA.P1

open OMA.S_oeis_a326390_c2 Filter Topology

-- Bridge to ZMod (m + 1)

private abbrev isFwd {m : ℕ} (p : Equiv.Perm (ZMod (m + 1))) (i : ZMod (m + 1)) : Prop :=
  p (i + 1) = p i + 1

private abbrev isBwd {m : ℕ} (p : Equiv.Perm (ZMod (m + 1))) (i : ZMod (m + 1)) : Prop :=
  p (i + 1) = p i - 1

private abbrev isKept {m : ℕ} (p : Equiv.Perm (ZMod (m + 1))) (i : ZMod (m + 1)) : Prop :=
  isFwd p i ∨ isBwd p i

private def keptZ {m : ℕ} (p : Equiv.Perm (ZMod (m + 1))) : ℕ :=
  (Finset.univ.filter (fun i : ZMod (m + 1) => isKept p i)).card

private def entryZ (m k : ℕ) : ℕ :=
  (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => keptZ p = k)).card

private def finZEquiv (m : ℕ) : Fin (m + 1) ≃ ZMod (m + 1) :=
  (ZMod.finEquiv (m + 1)).toEquiv

private lemma finZEquiv_val {m : ℕ} (i : Fin (m + 1)) : (finZEquiv m i).val = i.val := rfl

private lemma finZEquiv_finRotate {m : ℕ} (i : Fin (m + 1)) :
    finZEquiv m (finRotate (m + 1) i) = finZEquiv m i + 1 := by
  by_cases hm0 : m = 0
  · subst hm0
    apply ZMod.val_injective
    have h1 : (finZEquiv 0 (finRotate (0 + 1) i)).val < 1 := ZMod.val_lt _
    have h2 : (finZEquiv 0 i + 1).val < 1 := ZMod.val_lt _
    omega
  · apply ZMod.val_injective
    have : Fact (1 < m + 1) := ⟨by omega⟩
    rw [finZEquiv_val, ZMod.val_add, finZEquiv_val, ZMod.val_one (m + 1)]
    have hsucc : finRotate (m + 1) i = i + 1 := finRotate_apply i
    rw [hsucc, Fin.val_add]
    have h1 : (1 : Fin (m + 1)).val = 1 := by
      rw [Fin.val_one' (m + 1)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [h1]

private lemma kept_eq_keptZ {m : ℕ} (p : Equiv.Perm (Fin (m + 1))) :
    kept p = keptZ ((finZEquiv m).symm.trans (p.trans (finZEquiv m))) := by
  unfold kept keptZ
  let e := finZEquiv m
  let q : Equiv.Perm (ZMod (m + 1)) := e.symm.trans (p.trans e)
  have hq_apply : ∀ x : Fin (m + 1), q (e x) = e (p x) := fun x => by simp [q]
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    change isKept q (e i)
    have hrot : e (finRotate (m + 1) i) = e i + 1 := finZEquiv_finRotate i
    unfold isKept isFwd isBwd
    rw [← hrot, hq_apply (finRotate (m + 1) i), hq_apply i]
    rcases hi with h | h
    · left; rw [h, finZEquiv_finRotate]
    · right
      have h' : e (p i) = e (p (finRotate (m + 1) i)) + 1 := by
        rw [h, finZEquiv_finRotate]
      linear_combination -h'
  · intro i₁ _ i₂ _ h; exact e.injective h
  · intro j hj
    refine ⟨e.symm j, ?_, e.apply_symm_apply j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    change isKept q j at hj
    have hrot : e (finRotate (m + 1) (e.symm j)) = j + 1 := by
      rw [finZEquiv_finRotate, e.apply_symm_apply]
    have hq1 : q (j + 1) = e (p (finRotate (m + 1) (e.symm j))) := by
      rw [← hrot, hq_apply]
    have hq0 : q j = e (p (e.symm j)) := by
      conv_lhs => rw [← e.apply_symm_apply j]
      exact hq_apply (e.symm j)
    unfold isKept isFwd isBwd at hj
    rw [hq1, hq0] at hj
    rcases hj with h | h
    · left; apply e.injective; rw [finZEquiv_finRotate]; exact h
    · right; apply e.injective; rw [finZEquiv_finRotate]; linear_combination -h

private lemma entry_succ_eq_entryZ (m k : ℕ) : entry (m + 1) k = entryZ m k := by
  unfold entry entryZ
  let e := finZEquiv m
  let conj : Equiv.Perm (Fin (m + 1)) ≃ Equiv.Perm (ZMod (m + 1)) :=
    { toFun := fun p => e.symm.trans (p.trans e)
      invFun := fun q => e.trans (q.trans e.symm)
      left_inv := fun p => by ext x; simp
      right_inv := fun q => by ext x; simp }
  refine Finset.card_bij (fun p _ => conj p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    change keptZ (e.symm.trans (p.trans e)) = k
    rw [← kept_eq_keptZ p]
    exact hp
  · intro p₁ _ p₂ _ h; exact conj.injective h
  · intro q hq
    refine ⟨conj.symm q, ?_, conj.apply_symm_apply q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [kept_eq_keptZ (conj.symm q)]
    have hconj : (finZEquiv m).symm.trans ((conj.symm q).trans (finZEquiv m)) = q := by
      ext x; simp [conj, e]
    rw [hconj]
    exact hq

private lemma one_ne_neg_one_zmod {m : ℕ} (hm : 2 ≤ m) :
    (1 : ZMod (m + 1)) ≠ -1 := by
  intro h
  have h2 : (2 : ZMod (m + 1)) = 0 := by
    calc (2 : ZMod (m + 1)) = 1 + 1 := by ring
      _ = 1 + (-1) := by rw [← h]
      _ = 0 := add_neg_cancel 1
  have hdvd : (m + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (m + 1)).mp (by simpa using h2)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma two_ne_zero_zmod {m : ℕ} (hm : 2 ≤ m) :
    (2 : ZMod (m + 1)) ≠ 0 := by
  intro h
  have hdvd : (m + 1) ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (m + 1)).mp (by simpa using h)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

private lemma one_ne_zero_zmod {m : ℕ} (hm : 2 ≤ m) :
    (1 : ZMod (m + 1)) ≠ 0 := by
  intro h
  have hdvd : (m + 1) ∣ 1 := (ZMod.natCast_eq_zero_iff 1 (m + 1)).mp (by simpa using h)
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

-- ==================== PART 1: MEAN ====================

private lemma sum_kept_eq_part1 {m : ℕ} (hm : 2 ≤ m) :
    (∑ k ∈ Finset.range (m + 1 + 1), k * entryZ m k) * m =
      2 * (m + 1) * (m + 1).factorial := by
  have hsum_eq : ∑ k ∈ Finset.range (m + 1 + 1), k * entryZ m k =
      ∑ p : Equiv.Perm (ZMod (m + 1)), keptZ p := by
    calc ∑ k ∈ Finset.range (m + 1 + 1), k * entryZ m k
        = ∑ k ∈ Finset.range (m + 1 + 1), ∑ _p ∈ Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => keptZ p = k), k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [entryZ, mul_comm]
      _ = ∑ k ∈ Finset.range (m + 1 + 1), ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => keptZ p = k), keptZ p := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
          exact (Finset.mem_filter.mp hp).2.symm
      _ = ∑ p : Equiv.Perm (ZMod (m + 1)), keptZ p := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext p
            simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]
            refine ⟨keptZ p, ?_, rfl⟩
            have hle : keptZ p ≤ m + 1 := by
              unfold keptZ
              calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (ZMod (m + 1))).card :=
                    Finset.card_filter_le _ _
                _ = m + 1 := by simp [ZMod.card]
            omega
          · intro a _ b _ hab
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro p hpa hpb
            exact hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
  rw [hsum_eq]
  have hswap : ∑ p : Equiv.Perm (ZMod (m + 1)), keptZ p =
      ∑ i : ZMod (m + 1), (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isKept p i)).card := by
    simp_rw [keptZ, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hswap]
  have hper_i : ∀ i : ZMod (m + 1),
      (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isKept p i)).card * m =
        2 * (m + 1).factorial := by
    intro i
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i))
        (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isBwd p i)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have hf : p (i + 1) = p i + 1 := (Finset.mem_filter.mp h1).2
      have hb : p (i + 1) = p i - 1 := (Finset.mem_filter.mp h2).2
      have h12 : (1 : ZMod (m + 1)) = -1 := by
        have := hf.symm.trans hb
        linear_combination this
      exact one_ne_neg_one_zmod hm h12
    have hunion : Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isKept p i) =
        Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i) ∪
        Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isBwd p i) := by
      ext p; simp
    rw [hunion, Finset.card_union_of_disjoint hdisj]
    have heq_fb : (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isBwd p i)).card =
        (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i)).card := by
      refine Finset.card_bij (fun p _ => p.trans (Equiv.neg (ZMod (m + 1)))) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        change -(p (i + 1)) = -(p i) + 1
        have h' : p (i + 1) = p i - 1 := hp
        rw [h']; ring
      · intro p₁ _ p₂ _ h
        ext x
        have := congr_arg (fun q : Equiv.Perm (ZMod (m + 1)) => -(q x)) h
        simpa using this
      · intro q hq
        refine ⟨q.trans (Equiv.neg (ZMod (m + 1))), ?_, by ext x; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        change -(q (i + 1)) = -(q i) - 1
        have h' : q (i + 1) = q i + 1 := hq
        rw [h']; ring
    rw [heq_fb, ← two_mul, mul_assoc]
    congr 1
    have hdiff_eq : ∀ d : ZMod (m + 1), d ≠ 0 →
        (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p (i + 1) - p i = d)).card =
        (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i)).card := by
      intro d hd
      have hsplit : ∀ c : ZMod (m + 1),
          (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p (i + 1) - p i = c)).card =
          ∑ a : ZMod (m + 1), (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p i = a ∧ p (i + 1) = a + c)).card := by
        intro c
        rw [← Finset.card_biUnion]
        · congr 1
          ext p
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · intro h; exact ⟨p i, rfl, by linear_combination h⟩
          · rintro ⟨a, ha1, ha2⟩; rw [ha1, ha2]; ring
        · intro a _ b _ hab
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact hab ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hfwd_eq : Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i) =
          Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p (i + 1) - p i = 1) := by
        ext p; simp [sub_eq_iff_eq_add']
      rw [hfwd_eq, hsplit d, hsplit 1]
      refine Finset.sum_congr rfl fun a _ => ?_
      let sw := Equiv.swap (a + d) (a + 1)
      have hsw_a : sw a = a := by
        apply Equiv.swap_apply_of_ne_of_ne
        · intro h; exact hd (by linear_combination -h)
        · intro h; exact one_ne_zero_zmod hm (by linear_combination -h)
      refine Finset.card_bij (fun p _ => p.trans sw) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hp ⊢
        exact ⟨by rw [hp.1, hsw_a], by rw [hp.2]; exact Equiv.swap_apply_left _ _⟩
      · intro p₁ _ p₂ _ h
        ext x
        have := congr_arg (fun q : Equiv.Perm (ZMod (m + 1)) => sw (q x)) h
        simpa [sw] using this
      · intro q hq
        refine ⟨q.trans sw, ?_, by ext x; simp [sw]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply] at hq ⊢
        exact ⟨by rw [hq.1, hsw_a], by rw [hq.2]; exact Equiv.swap_apply_right _ _⟩
    have hall : (Finset.univ : Finset (Equiv.Perm (ZMod (m + 1)))).card =
        ∑ d ∈ (Finset.univ : Finset (ZMod (m + 1))).erase 0,
          (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p (i + 1) - p i = d)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext p
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_filter,
          true_and, true_iff]
        refine ⟨p (i + 1) - p i, ⟨?_, trivial⟩, rfl⟩
        intro h0
        have heq : p (i + 1) = p i := sub_eq_zero.mp h0
        have hi : i + 1 = i := p.injective heq
        exact one_ne_zero_zmod hm (by linear_combination hi)
      · intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsum_d : ∑ d ∈ (Finset.univ : Finset (ZMod (m + 1))).erase 0,
        (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p (i + 1) - p i = d)).card =
        m * (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i)).card := by
      calc ∑ d ∈ (Finset.univ : Finset (ZMod (m + 1))).erase 0,
              (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => p (i + 1) - p i = d)).card
          = ∑ _d ∈ (Finset.univ : Finset (ZMod (m + 1))).erase 0,
              (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i)).card :=
            Finset.sum_congr rfl fun d hd => hdiff_eq d (Finset.ne_of_mem_erase hd)
        _ = ((Finset.univ : Finset (ZMod (m + 1))).erase 0).card *
              (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i)).card := by
            rw [Finset.sum_const, smul_eq_mul]
        _ = m * (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isFwd p i)).card := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
            simp
    rw [← hall, Finset.card_univ, Fintype.card_perm, ZMod.card] at hsum_d
    linarith
  rw [Finset.sum_mul]
  calc ∑ i : ZMod (m + 1), (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => isKept p i)).card * m
      = ∑ _i : ZMod (m + 1), 2 * (m + 1).factorial := Finset.sum_congr rfl fun i _ => hper_i i
    _ = (m + 1) * (2 * (m + 1).factorial) := by
        rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
    _ = 2 * (m + 1) * (m + 1).factorial := by ring

private lemma part1_mean : (∀ n : ℕ, 3 ≤ n → mean n = 2 / ((n : ℝ) - 1) + 2) ∧ Tendsto mean atTop (𝓝 2) := by
  have hmean : ∀ n : ℕ, 3 ≤ n → mean n = 2 / ((n : ℝ) - 1) + 2 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hm : 2 ≤ m := by omega
    have hnat := sum_kept_eq_part1 hm
    have hreal : (∑ k ∈ Finset.range (m + 1 + 1), (k : ℝ) * (entry (m + 1) k : ℝ)) * (m : ℝ) =
        2 * ((m : ℝ) + 1) * ((m + 1).factorial : ℝ) := by
      simp_rw [entry_succ_eq_entryZ]
      have hcast : ((∑ k ∈ Finset.range (m + 1 + 1), k * entryZ m k) * m : ℝ) =
          ((2 * (m + 1) * (m + 1).factorial : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    unfold mean
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hfac0 : ((m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub]
    field_simp
    linarith
  refine ⟨hmean, ?_⟩
  have hev : mean =ᶠ[atTop] fun n : ℕ => 2 / ((n : ℝ) - 1) + 2 := by
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    exact hmean n hn
  rw [tendsto_congr' hev]
  have h1 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using h1.add tendsto_const_nhds

-- ==================== RUNS & ARC LEMMAS ====================

private lemma run_fwd {m : ℕ} (hm : 2 ≤ m) (p : Equiv.Perm (ZMod (m + 1)))
    (u : ZMod (m + 1)) (ℓ : ℕ)
    (hkept : ∀ t < ℓ - 1, isKept p (u + (t : ZMod (m + 1))))
    (h0 : 2 ≤ ℓ → isFwd p u) :
    ∀ t < ℓ, p (u + (t : ZMod (m + 1))) = p u + (t : ZMod (m + 1)) := by
  have hstep : ∀ t < ℓ - 1, isFwd p (u + (t : ZMod (m + 1))) := by
    intro t ht
    induction t with
    | zero => simpa using h0 (by omega)
    | succ s ihs =>
      have hprev : isFwd p (u + (s : ZMod (m + 1))) := ihs (by omega)
      rcases hkept (s + 1) ht with hf | hb
      · exact hf
      · exfalso
        have h1 : p (u + ((s : ℕ) : ZMod (m + 1)) + 1) = p (u + (s : ZMod (m + 1))) + 1 := hprev
        have h2 : p (u + (((s + 1 : ℕ) : ZMod (m + 1))) + 1) =
            p (u + ((s + 1 : ℕ) : ZMod (m + 1))) - 1 := hb
        have hadd : u + ((s + 1 : ℕ) : ZMod (m + 1)) = u + (s : ZMod (m + 1)) + 1 := by
          push_cast; ring
        rw [hadd] at h2
        rw [h1] at h2
        have heq : p (u + (s : ZMod (m + 1)) + 1 + 1) = p (u + (s : ZMod (m + 1))) := by
          linear_combination h2
        have hinj := p.injective heq
        exact two_ne_zero_zmod hm (by linear_combination hinj)
  intro t ht
  induction t with
  | zero => simp
  | succ t ih =>
    have hadd : u + ((t + 1 : ℕ) : ZMod (m + 1)) = u + (t : ZMod (m + 1)) + 1 := by
      push_cast; ring
    rw [hadd, hstep t (by omega), ih (by omega)]
    push_cast; ring

private lemma run_bwd {m : ℕ} (hm : 2 ≤ m) (p : Equiv.Perm (ZMod (m + 1)))
    (u : ZMod (m + 1)) (ℓ : ℕ)
    (hkept : ∀ t < ℓ - 1, isKept p (u + (t : ZMod (m + 1))))
    (h0 : 2 ≤ ℓ → isBwd p u) :
    ∀ t < ℓ, p (u + (t : ZMod (m + 1))) = p u - (t : ZMod (m + 1)) := by
  intro t ht
  let q := p.trans (Equiv.neg (ZMod (m + 1)))
  have hkept_q : ∀ s < ℓ - 1, isKept q (u + (s : ZMod (m + 1))) := by
    intro s hs
    rcases hkept s hs with hf | hb
    · right; simp only [q, isBwd, Equiv.trans_apply, Equiv.neg_apply]; rw [hf]; ring
    · left; simp only [q, isFwd, Equiv.trans_apply, Equiv.neg_apply]; rw [hb]; ring
  have h0_q : 2 ≤ ℓ → isFwd q u := by
    intro h2
    simp only [q, isFwd, Equiv.trans_apply, Equiv.neg_apply]
    rw [h0 h2]; ring
  have hq := run_fwd hm q u ℓ hkept_q h0_q t ht
  simp only [q, Equiv.trans_apply, Equiv.neg_apply] at hq
  linear_combination -hq

private lemma run_dir {m : ℕ} (hm : 2 ≤ m) (p : Equiv.Perm (ZMod (m + 1)))
    (u : ZMod (m + 1)) (ℓ : ℕ)
    (hkept : ∀ t < ℓ - 1, isKept p (u + (t : ZMod (m + 1)))) :
    (∀ t < ℓ, p (u + (t : ZMod (m + 1))) = p u + (t : ZMod (m + 1))) ∨
    (∀ t < ℓ, p (u + (t : ZMod (m + 1))) = p u - (t : ZMod (m + 1))) := by
  by_cases h2 : 2 ≤ ℓ
  · rcases hkept 0 (by omega) with hf | hb
    · left; exact run_fwd hm p u ℓ hkept (fun _ => by simpa using hf)
    · right; exact run_bwd hm p u ℓ hkept (fun _ => by simpa using hb)
  · left
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0; simp

private lemma zmod_add_nat_val {m : ℕ} (x : ZMod (m + 1)) (k : ℕ) (hk : k < m + 1) :
    ((x + (k : ZMod (m + 1))) - x).val = k := by
  have : x + (k : ZMod (m + 1)) - x = (k : ZMod (m + 1)) := by ring
  rw [this, ZMod.val_natCast_of_lt hk]

private lemma zmod_eq_add_val {m : ℕ} (u x : ZMod (m + 1)) :
    u + ((x - u).val : ZMod (m + 1)) = x := by
  rw [ZMod.natCast_zmod_val]
  ring

private lemma disjoint_arc_two {m : ℕ} (w₁ w₂ : ZMod (m + 1)) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = m + 1)
    (hdisj : ∀ s < a, ∀ t < b, w₁ + (s : ZMod (m + 1)) ≠ w₂ + (t : ZMod (m + 1))) :
    w₂ = w₁ + (a : ZMod (m + 1)) := by
  set k := (w₂ - w₁).val
  have hklt : k < m + 1 := ZMod.val_lt _
  have hw2 : w₂ = w₁ + (k : ZMod (m + 1)) := (zmod_eq_add_val w₁ w₂).symm
  have hge : a ≤ k := by
    by_contra hlt
    push Not at hlt
    exact hdisj k hlt 0 (by omega) (by rw [hw2]; simp)
  have hle : k ≤ a := by
    by_contra hgt
    push Not at hgt
    have ht : m + 1 - k < b := by omega
    apply hdisj 0 (by omega) (m + 1 - k) ht
    rw [hw2]
    have hcast : (k : ZMod (m + 1)) + ((m + 1 - k : ℕ) : ZMod (m + 1)) = 0 := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega : k ≤ m + 1), ZMod.natCast_self]
    linear_combination -hcast
  have hka : k = a := by omega
  rw [hw2, hka]

-- ==================== PART 2: entry n (n - 2) = n^2 * (n - 3) ====================

private def mk2Fun {m : ℕ} (u v : ZMod (m + 1)) (a : ℕ) (x : ZMod (m + 1)) : ZMod (m + 1) :=
  let t := (x - u).val
  if t < a then v + (t : ZMod (m + 1)) else v - ((t - a + 1 : ℕ) : ZMod (m + 1))

private def mk2Inv {m : ℕ} (u v : ZMod (m + 1)) (a : ℕ) (y : ZMod (m + 1)) : ZMod (m + 1) :=
  let s := (y - v).val
  if s < a then u + (s : ZMod (m + 1)) else u + ((a + (m - s) : ℕ) : ZMod (m + 1))

private def mk2 {m : ℕ} (u v : ZMod (m + 1)) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ m) :
    Equiv.Perm (ZMod (m + 1)) where
  toFun := mk2Fun u v a
  invFun := mk2Inv u v a
  left_inv x := by
    dsimp only [mk2Fun, mk2Inv]
    set t := (x - u).val
    have htlt : t < m + 1 := ZMod.val_lt _
    by_cases h1 : t < a
    · rw [if_pos h1, zmod_add_nat_val v t htlt, if_pos h1]
      exact zmod_eq_add_val u x
    · rw [if_neg h1]
      have hs : (v - ((t - a + 1 : ℕ) : ZMod (m + 1)) - v).val = m + 1 - (t - a + 1) := by
        have hsub : v - ((t - a + 1 : ℕ) : ZMod (m + 1)) - v =
            ((m + 1 - (t - a + 1) : ℕ) : ZMod (m + 1)) := by
          have h1' : (m + 1 - (t - a + 1)) + (t - a + 1) = m + 1 := by omega
          have hcast : ((m + 1 - (t - a + 1) : ℕ) : ZMod (m + 1)) + ((t - a + 1 : ℕ) : ZMod (m + 1)) = 0 := by
            rw [← Nat.cast_add, h1', ZMod.natCast_self]
          linear_combination -hcast
        rw [hsub, ZMod.val_natCast_of_lt (by omega)]
      rw [hs, if_neg (by omega : ¬ (m + 1 - (t - a + 1) < a))]
      have heq : a + (m - (m + 1 - (t - a + 1))) = t := by omega
      rw [heq]
      exact zmod_eq_add_val u x
  right_inv y := by
    dsimp only [mk2Fun, mk2Inv]
    set s := (y - v).val
    have hslt : s < m + 1 := ZMod.val_lt _
    by_cases h1 : s < a
    · rw [if_pos h1, zmod_add_nat_val u s hslt, if_pos h1]
      exact zmod_eq_add_val v y
    · rw [if_neg h1]
      have ht_lt : a + (m - s) < m + 1 := by omega
      rw [zmod_add_nat_val u (a + (m - s)) ht_lt, if_neg (by omega : ¬ (a + (m - s) < a))]
      have hsub : v - ((a + (m - s) - a + 1 : ℕ) : ZMod (m + 1)) = v + (s : ZMod (m + 1)) := by
        have h1' : (a + (m - s) - a + 1) + s = m + 1 := by omega
        have hcast : ((a + (m - s) - a + 1 : ℕ) : ZMod (m + 1)) + (s : ZMod (m + 1)) = 0 := by
          rw [← Nat.cast_add, h1', ZMod.natCast_self]
        linear_combination -hcast
      rw [hsub]
      exact zmod_eq_add_val v y

private lemma mk2_apply_val {m : ℕ} (u v : ZMod (m + 1)) (a : ℕ) (ha1 : 1 ≤ a) (ha2 : a ≤ m)
    (t : ℕ) (ht : t < m + 1) :
    mk2 u v a ha1 ha2 (u + (t : ZMod (m + 1))) =
      if t < a then v + (t : ZMod (m + 1)) else v - ((t - a + 1 : ℕ) : ZMod (m + 1)) := by
  simp only [mk2, Equiv.coe_fn_mk, mk2Fun, zmod_add_nat_val u t ht]

private lemma mk2_isFwd_iff {m : ℕ} (hm : 3 ≤ m) (u v : ZMod (m + 1)) (a : ℕ)
    (ha1 : 2 ≤ a) (ha2 : a ≤ m - 1) (x : ZMod (m + 1)) :
    isFwd (mk2 u v a (by omega) (by omega)) x ↔ (x - u).val < a - 1 := by
  set t := (x - u).val
  have htlt : t < m + 1 := ZMod.val_lt _
  have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
  rw [hx]
  unfold isFwd
  rw [mk2_apply_val u v a _ _ t htlt]
  by_cases h1 : t < a - 1
  · have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((t + 1 : ℕ) : ZMod (m + 1)) := by push_cast; ring
    rw [hadd, mk2_apply_val u v a _ _ (t + 1) (by omega),
      if_pos (by omega : t + 1 < a), if_pos (by omega : t < a)]
    simp only [h1, iff_true]
    push_cast; ring
  · simp only [h1, iff_false]
    by_cases h2 : t = a - 1
    · have ht1 : t + 1 = a := by omega
      have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((a : ℕ) : ZMod (m + 1)) := by
        rw [← ht1]; push_cast; ring
      rw [hadd, mk2_apply_val u v a _ _ a (by omega),
        if_neg (by omega : ¬ a < a), if_pos (by omega : t < a)]
      intro heq
      have hsub : v - ((a - a + 1 : ℕ) : ZMod (m + 1)) = v - 1 := by simp
      rw [hsub] at heq
      have hzero : ((a + 1 : ℕ) : ZMod (m + 1)) = 0 := by
        have : (a : ZMod (m + 1)) = (t : ZMod (m + 1)) + 1 := by rw [← ht1]; push_cast; ring
        push_cast; linear_combination -heq + this
      have hdvd := (ZMod.natCast_eq_zero_iff (a + 1) (m + 1)).mp hzero
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · by_cases h3 : t < m
      · have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((t + 1 : ℕ) : ZMod (m + 1)) := by push_cast; ring
        rw [hadd, mk2_apply_val u v a _ _ (t + 1) (by omega),
          if_neg (by omega : ¬ t + 1 < a), if_neg (by omega : ¬ t < a)]
        intro heq
        have hsub : ((t + 1 - a + 1 : ℕ) : ZMod (m + 1)) = ((t - a + 1 : ℕ) : ZMod (m + 1)) + 1 := by
          rw [show t + 1 - a + 1 = (t - a + 1) + 1 by omega]; push_cast; ring
        rw [hsub] at heq
        have h2' : (2 : ZMod (m + 1)) = 0 := by linear_combination -heq
        exact two_ne_zero_zmod (by omega) h2'
      · have htm : t = m := by omega
        have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((0 : ℕ) : ZMod (m + 1)) := by
          rw [htm]
          have : ((m : ZMod (m + 1)) + 1) = 0 := by
            have := ZMod.natCast_self (m + 1); push_cast at this; exact this
          linear_combination this
        rw [hadd, mk2_apply_val u v a _ _ 0 (by omega),
          if_pos (by omega : 0 < a), if_neg (by omega : ¬ t < a)]
        intro heq
        rw [htm] at heq
        have hcast : ((m - a + 1 : ℕ) : ZMod (m + 1)) + (a : ZMod (m + 1)) = 0 := by
          rw [← Nat.cast_add, show m - a + 1 + a = m + 1 by omega, ZMod.natCast_self]
        have ha1' : ((a + 1 : ℕ) : ZMod (m + 1)) = 0 := by
          push_cast; linear_combination -heq + hcast
        have hdvd := (ZMod.natCast_eq_zero_iff (a + 1) (m + 1)).mp ha1'
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega

private lemma mk2_isBwd_iff {m : ℕ} (hm : 3 ≤ m) (u v : ZMod (m + 1)) (a : ℕ)
    (ha1 : 2 ≤ a) (ha2 : a ≤ m - 1) (x : ZMod (m + 1)) :
    isBwd (mk2 u v a (by omega) (by omega)) x ↔ a ≤ (x - u).val ∧ (x - u).val < m := by
  set t := (x - u).val
  have htlt : t < m + 1 := ZMod.val_lt _
  have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
  rw [hx]
  unfold isBwd
  rw [mk2_apply_val u v a _ _ t htlt]
  by_cases h1 : a ≤ t ∧ t < m
  · have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((t + 1 : ℕ) : ZMod (m + 1)) := by push_cast; ring
    rw [hadd, mk2_apply_val u v a _ _ (t + 1) (by omega),
      if_neg (by omega : ¬ t + 1 < a), if_neg (by omega : ¬ t < a)]
    have hsub : ((t + 1 - a + 1 : ℕ) : ZMod (m + 1)) = ((t - a + 1 : ℕ) : ZMod (m + 1)) + 1 := by
      rw [show t + 1 - a + 1 = (t - a + 1) + 1 by omega]; push_cast; ring
    rw [hsub]
    constructor
    · intro _; exact h1
    · intro _; ring
  · simp only [h1, iff_false]
    by_cases h2 : t < a - 1
    · have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((t + 1 : ℕ) : ZMod (m + 1)) := by push_cast; ring
      rw [hadd, mk2_apply_val u v a _ _ (t + 1) (by omega),
        if_pos (by omega : t + 1 < a), if_pos (by omega : t < a)]
      intro heq
      have h2' : (2 : ZMod (m + 1)) = 0 := by push_cast at heq; linear_combination heq
      exact two_ne_zero_zmod (by omega) h2'
    · by_cases h3 : t = a - 1
      · have ht1 : t + 1 = a := by omega
        have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((a : ℕ) : ZMod (m + 1)) := by
          rw [← ht1]; push_cast; ring
        rw [hadd, mk2_apply_val u v a _ _ a (by omega),
          if_neg (by omega : ¬ a < a), if_pos (by omega : t < a)]
        intro heq
        have hsub : v - ((a - a + 1 : ℕ) : ZMod (m + 1)) = v - 1 := by simp
        rw [hsub, h3] at heq
        have ha1' : ((a - 1 : ℕ) : ZMod (m + 1)) = 0 := by linear_combination -heq
        have hdvd := (ZMod.natCast_eq_zero_iff (a - 1) (m + 1)).mp ha1'
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · have htm : t = m := by omega
        have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((0 : ℕ) : ZMod (m + 1)) := by
          rw [htm]
          have : ((m : ZMod (m + 1)) + 1) = 0 := by
            have := ZMod.natCast_self (m + 1); push_cast at this; exact this
          linear_combination this
        rw [hadd, mk2_apply_val u v a _ _ 0 (by omega),
          if_pos (by omega : 0 < a), if_neg (by omega : ¬ t < a)]
        intro heq
        rw [htm] at heq
        have hcast : ((m - a + 1 : ℕ) : ZMod (m + 1)) + (a : ZMod (m + 1)) = 0 := by
          rw [← Nat.cast_add, show m - a + 1 + a = m + 1 by omega, ZMod.natCast_self]
        have ha1' : ((a - 1 : ℕ) : ZMod (m + 1)) = 0 := by
          have ha_cast : (a : ZMod (m + 1)) = ((a - 1 : ℕ) : ZMod (m + 1)) + 1 := by
            conv_lhs => rw [show a = a - 1 + 1 by omega]
            push_cast; ring
          linear_combination -heq + hcast - ha_cast
        have hdvd := (ZMod.natCast_eq_zero_iff (a - 1) (m + 1)).mp ha1'
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega

private lemma mk2_keptZ {m : ℕ} (hm : 3 ≤ m) (u v : ZMod (m + 1)) (a : ℕ)
    (ha1 : 2 ≤ a) (ha2 : a ≤ m - 1) :
    keptZ (mk2 u v a (by omega) (by omega)) = m - 1 := by
  unfold keptZ
  have hfilter : Finset.univ.filter (fun x : ZMod (m + 1) => isKept (mk2 u v a (by omega) (by omega)) x) =
      ((Finset.univ : Finset (ZMod (m + 1))).erase (u + ((a - 1 : ℕ) : ZMod (m + 1)))).erase (u + (m : ZMod (m + 1))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, isKept,
      mk2_isFwd_iff hm u v a ha1 ha2, mk2_isBwd_iff hm u v a ha1 ha2]
    set t := (x - u).val
    have htlt : t < m + 1 := ZMod.val_lt _
    have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
    have hne1 : x ≠ u + ((a - 1 : ℕ) : ZMod (m + 1)) ↔ t ≠ a - 1 := by
      constructor
      · intro h he; apply h; rw [hx, he]
      · intro h he; apply h
        have hval := congr_arg (fun z : ZMod (m + 1) => (z - u).val) he
        rw [zmod_add_nat_val u (a - 1) (by omega)] at hval
        exact hval
    have hne2 : x ≠ u + (m : ZMod (m + 1)) ↔ t ≠ m := by
      constructor
      · intro h he; apply h; rw [hx, he]
      · intro h he; apply h
        have hval := congr_arg (fun z : ZMod (m + 1) => (z - u).val) he
        rw [zmod_add_nat_val u m (by omega)] at hval
        exact hval
    rw [hne1, hne2]
    omega
  rw [hfilter]
  have hne : u + (m : ZMod (m + 1)) ≠ u + ((a - 1 : ℕ) : ZMod (m + 1)) := by
    intro h
    have := congr_arg (fun z : ZMod (m + 1) => (z - u).val) h
    rw [zmod_add_nat_val u m (by omega), zmod_add_nat_val u (a - 1) (by omega)] at this
    omega
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

private lemma part2_entry (n : ℕ) (hn : 3 < n) : entry n (n - 2) = n ^ 2 * (n - 3) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 3 ≤ m := by omega
  have hn2 : m + 1 - 2 = m - 1 := by omega
  have hn3 : m + 1 - 3 = m - 2 := by omega
  rw [hn2, hn3, entry_succ_eq_entryZ]
  unfold entryZ
  have hcard : (Finset.univ : Finset (ZMod (m + 1) × ZMod (m + 1) × Fin (m - 2))).card =
      (m + 1) ^ 2 * (m - 2) := by
    simp [ZMod.card, sq, mul_assoc]
  rw [← hcard]
  symm
  refine Finset.card_bij
    (fun (q : ZMod (m + 1) × ZMod (m + 1) × Fin (m - 2)) _ =>
      mk2 q.1 q.2.1 (q.2.2.val + 2) (by omega) (by have := q.2.2.isLt; omega)) ?_ ?_ ?_
  · intro q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact mk2_keptZ hm q.1 q.2.1 (q.2.2.val + 2) (by omega) (by have := q.2.2.isLt; omega)
  · intro q₁ _ q₂ _ h
    rcases q₁ with ⟨u₁, v₁, k₁⟩
    rcases q₂ with ⟨u₂, v₂, k₂⟩
    dsimp only at h
    have hfwd_card : ∀ (u v : ZMod (m + 1)) (k : Fin (m - 2)),
        (Finset.univ.filter (fun x : ZMod (m + 1) => isFwd (mk2 u v (k.val + 2) (by omega) (by have := k.isLt; omega)) x)).card =
          k.val + 1 := by
      intro u v k
      have hfilt : Finset.univ.filter (fun x : ZMod (m + 1) => isFwd (mk2 u v (k.val + 2) (by omega) (by have := k.isLt; omega)) x) =
          (Finset.range (k.val + 1)).image (fun t : ℕ => u + (t : ZMod (m + 1))) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
          mk2_isFwd_iff hm u v (k.val + 2) (by omega) (by have := k.isLt; omega)]
        constructor
        · intro hlt
          exact ⟨(x - u).val, by omega, zmod_eq_add_val u x⟩
        · rintro ⟨t, ht, rfl⟩
          rw [zmod_add_nat_val u t (by have := k.isLt; omega)]
          omega
      rw [hfilt, Finset.card_image_of_injOn, Finset.card_range]
      intro t₁ ht₁ t₂ ht₂ heq
      simp only [Finset.coe_range, Set.mem_Iio] at ht₁ ht₂
      have := congr_arg (fun z : ZMod (m + 1) => (z - u).val) heq
      rw [zmod_add_nat_val u t₁ (by have := k.isLt; omega),
        zmod_add_nat_val u t₂ (by have := k.isLt; omega)] at this
      exact this
    have hk : k₁ = k₂ := by
      have hc1 := hfwd_card u₁ v₁ k₁
      have hc2 := hfwd_card u₂ v₂ k₂
      rw [h] at hc1
      exact Fin.ext (by omega)
    subst hk
    have hu_char : ∀ (u v x : ZMod (m + 1)),
        (isFwd (mk2 u v (k₁.val + 2) (by omega) (by have := k₁.isLt; omega)) x ∧
         ¬ isFwd (mk2 u v (k₁.val + 2) (by omega) (by have := k₁.isLt; omega)) (x - 1)) ↔ x = u := by
      intro u v x
      rw [mk2_isFwd_iff hm u v (k₁.val + 2) (by omega) (by have := k₁.isLt; omega),
        mk2_isFwd_iff hm u v (k₁.val + 2) (by omega) (by have := k₁.isLt; omega)]
      set t := (x - u).val
      have htlt : t < m + 1 := ZMod.val_lt _
      have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
      constructor
      · rintro ⟨h1, h2⟩
        by_contra hne
        have ht0 : t ≠ 0 := by
          intro ht0; apply hne; rw [hx, ht0]; simp
        have hsub : x - 1 - u = ((t - 1 : ℕ) : ZMod (m + 1)) := by
          rw [hx]
          have : (t : ZMod (m + 1)) = ((t - 1 : ℕ) : ZMod (m + 1)) + 1 := by
            conv_lhs => rw [show t = t - 1 + 1 by omega]
            push_cast; ring
          linear_combination this
        rw [hsub, ZMod.val_natCast_of_lt (by omega)] at h2
        omega
      · intro hxu
        subst hxu
        have h0 : t = 0 := by simp [t]
        have hm1 : (x - 1 - x).val = m := by
          have : x - 1 - x = (m : ZMod (m + 1)) := by
            have := ZMod.natCast_self (m + 1)
            push_cast at this; linear_combination -this
          rw [this, ZMod.val_natCast_of_lt (by omega)]
        rw [h0, hm1]
        have := k₁.isLt
        omega
    have hu : u₁ = u₂ := by
      have h1 := (hu_char u₁ v₁ u₁).mpr rfl
      rw [h] at h1
      exact (hu_char u₂ v₂ u₁).mp h1
    subst hu
    have hv : v₁ = v₂ := by
      have h1 := congr_arg (fun q : Equiv.Perm (ZMod (m + 1)) => q u₁) h
      have heval : ∀ v : ZMod (m + 1), mk2 u₁ v (k₁.val + 2) (by omega) (by have := k₁.isLt; omega) u₁ = v := by
        intro v
        have := mk2_apply_val u₁ v (k₁.val + 2) (by omega) (by have := k₁.isLt; omega) 0 (by omega)
        simpa using this
      rw [heval v₁, heval v₂] at h1
      exact h1
    subst hv
    rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    let B : Finset (ZMod (m + 1)) := Finset.univ.filter (fun i => ¬ isKept p i)
    have hB_card : B.card = 2 := by
      have hadd : (Finset.univ.filter (fun i : ZMod (m + 1) => isKept p i)).card +
          (Finset.univ.filter (fun i : ZMod (m + 1) => ¬ isKept p i)).card =
          (Finset.univ : Finset (ZMod (m + 1))).card :=
        Finset.card_filter_add_card_filter_not _
      unfold keptZ at hp
      rw [hp, Finset.card_univ, ZMod.card] at hadd
      dsimp only [B]; omega
    obtain ⟨b₁, b₂, hbne, hBeq⟩ := Finset.card_eq_two.mp hB_card
    have hb1_mem : b₁ ∈ B := by rw [hBeq]; simp
    have hb2_mem : b₂ ∈ B := by rw [hBeq]; simp
    have hb1_not : ¬ isKept p b₁ := (Finset.mem_filter.mp hb1_mem).2
    have hb2_not : ¬ isKept p b₂ := (Finset.mem_filter.mp hb2_mem).2
    have hkept_other : ∀ x : ZMod (m + 1), x ≠ b₁ → x ≠ b₂ → isKept p x := by
      intro x hx1 hx2
      by_contra hnot
      have hmem : x ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
      rw [hBeq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl <;> contradiction
    let u₁ : ZMod (m + 1) := b₂ + 1
    let u₂ : ZMod (m + 1) := b₁ + 1
    let a : ℕ := (b₁ - b₂).val
    have ha_pos : 1 ≤ a := by
      have h0 : b₁ - b₂ ≠ 0 := sub_ne_zero.mpr hbne
      have : a ≠ 0 := fun h => h0 (by rw [← ZMod.natCast_zmod_val (b₁ - b₂)]; simp [a] at h; rw [h]; simp)
      omega
    have ha_le : a ≤ m := by have := ZMod.val_lt (b₁ - b₂); omega
    let b : ℕ := m + 1 - a
    have hb_pos : 1 ≤ b := by omega
    have hu2_eq : u₂ = u₁ + (a : ZMod (m + 1)) := by
      dsimp only [u₁, u₂, a]
      rw [ZMod.natCast_zmod_val]
      ring
    have hu1_eq : u₁ = u₂ + (b : ZMod (m + 1)) := by
      rw [hu2_eq]
      have hcast : (a : ZMod (m + 1)) + (b : ZMod (m + 1)) = 0 := by
        rw [← Nat.cast_add, show a + b = m + 1 by omega, ZMod.natCast_self]
      linear_combination -hcast
    have harc1_kept : ∀ t < a - 1, isKept p (u₁ + (t : ZMod (m + 1))) := by
      intro t ht
      apply hkept_other
      · intro heq
        have h1 : b₁ - b₂ = ((t + 1 : ℕ) : ZMod (m + 1)) := by
          dsimp only [u₁] at heq; push_cast; linear_combination -heq
        have := congr_arg ZMod.val h1
        rw [ZMod.val_natCast_of_lt (by omega)] at this
        change a = t + 1 at this
        omega
      · intro heq
        have h1 : ((t + 1 : ℕ) : ZMod (m + 1)) = 0 := by
          dsimp only [u₁] at heq; push_cast; linear_combination heq
        have hdvd := (ZMod.natCast_eq_zero_iff (t + 1) (m + 1)).mp h1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have harc2_kept : ∀ t < b - 1, isKept p (u₂ + (t : ZMod (m + 1))) := by
      intro t ht
      apply hkept_other
      · intro heq
        have h1 : ((t + 1 : ℕ) : ZMod (m + 1)) = 0 := by
          dsimp only [u₂] at heq; push_cast; linear_combination heq
        have hdvd := (ZMod.natCast_eq_zero_iff (t + 1) (m + 1)).mp h1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      · intro heq
        have h1 : b₂ - b₁ = ((t + 1 : ℕ) : ZMod (m + 1)) := by
          dsimp only [u₂] at heq; push_cast; linear_combination -heq
        have hcast : (a : ZMod (m + 1)) + ((t + 1 : ℕ) : ZMod (m + 1)) = 0 := by
          rw [← h1]; dsimp only [a]; rw [ZMod.natCast_zmod_val]; ring
        rw [← Nat.cast_add] at hcast
        have hdvd := (ZMod.natCast_eq_zero_iff (a + (t + 1)) (m + 1)).mp hcast
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
    have hdisj_arcs : ∀ s < a, ∀ t < b, p (u₁ + (s : ZMod (m + 1))) ≠ p (u₂ + (t : ZMod (m + 1))) := by
      intro s hs t ht heq
      have hinj := p.injective heq
      rw [hu2_eq] at hinj
      have h1 : ((a + t : ℕ) : ZMod (m + 1)) = (s : ZMod (m + 1)) := by
        push_cast; linear_combination -hinj
      have h2 := congr_arg ZMod.val h1
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h2
      omega
    have hcase_fb : ∀ (u₁' u₂' : ZMod (m + 1)) (a' b' : ℕ) (ha'1 : 1 ≤ a') (hb'1 : 1 ≤ b')
        (hab' : a' + b' = m + 1) (hu2' : u₂' = u₁' + (a' : ZMod (m + 1)))
        (hb1'_not : ¬ isKept p (u₁' + ((a' - 1 : ℕ) : ZMod (m + 1))))
        (hb2'_not : ¬ isKept p (u₂' + ((b' - 1 : ℕ) : ZMod (m + 1))))
        (hdisj' : ∀ s < a', ∀ t < b', p (u₁' + (s : ZMod (m + 1))) ≠ p (u₂' + (t : ZMod (m + 1))))
        (h1 : ∀ s < a', p (u₁' + (s : ZMod (m + 1))) = p u₁' + (s : ZMod (m + 1)))
        (h2 : ∀ t < b', p (u₂' + (t : ZMod (m + 1))) = p u₂' - (t : ZMod (m + 1))),
        ∃ q : ZMod (m + 1) × ZMod (m + 1) × Fin (m - 2),
          mk2 q.1 q.2.1 (q.2.2.val + 2) (by omega) (by have := q.2.2.isLt; omega) = p := by
      intro u₁' u₂' a' b' ha'1 hb'1 hab' hu2' hb1'_not _hb2'_not hdisj' h1 h2
      have hdisj_img : ∀ s < a', ∀ r < b',
          p u₁' + (s : ZMod (m + 1)) ≠ (p u₂' - ((b' - 1 : ℕ) : ZMod (m + 1))) + (r : ZMod (m + 1)) := by
        intro s hs r hr
        have hrew : (p u₂' - ((b' - 1 : ℕ) : ZMod (m + 1))) + (r : ZMod (m + 1)) =
            p u₂' - ((b' - 1 - r : ℕ) : ZMod (m + 1)) := by
          have : ((b' - 1 : ℕ) : ZMod (m + 1)) = ((b' - 1 - r : ℕ) : ZMod (m + 1)) + (r : ZMod (m + 1)) := by
            rw [← Nat.cast_add, show b' - 1 - r + r = b' - 1 by omega]
          linear_combination -this
        rw [hrew, ← h1 s hs, ← h2 (b' - 1 - r) (by omega)]
        exact hdisj' s hs (b' - 1 - r) (by omega)
      have hstart := disjoint_arc_two (p u₁') (p u₂' - ((b' - 1 : ℕ) : ZMod (m + 1))) a' b' ha'1 hb'1 hab' hdisj_img
      have hpu2 : p u₂' = p u₁' - 1 := by
        have hcast : (a' : ZMod (m + 1)) + ((b' - 1 : ℕ) : ZMod (m + 1)) = -1 := by
          have h0 : ((a' + (b' - 1) + 1 : ℕ) : ZMod (m + 1)) = 0 := by
            rw [show a' + (b' - 1) + 1 = m + 1 by omega, ZMod.natCast_self]
          push_cast at h0
          linear_combination h0
        linear_combination hstart + hcast
      have ha'2 : 2 ≤ a' := by
        by_contra hlt
        have ha1 : a' = 1 := by omega
        apply hb1'_not
        right
        simp only [isBwd, ha1, Nat.sub_self, Nat.cast_zero, add_zero]
        have hu2_1 : u₁' + 1 = u₂' := by rw [hu2', ha1]; simp
        rw [hu2_1, hpu2]
      have hb'2 : 2 ≤ b' := by
        by_contra hlt
        have hb1 : b' = 1 := by omega
        apply hb1'_not
        left
        simp only [isFwd]
        have hadd : u₁' + ((a' - 1 : ℕ) : ZMod (m + 1)) + 1 = u₂' := by
          rw [hu2']
          have : (a' : ZMod (m + 1)) = ((a' - 1 : ℕ) : ZMod (m + 1)) + 1 := by
            conv_lhs => rw [show a' = a' - 1 + 1 by omega]
            push_cast; ring
          linear_combination -this
        rw [hadd, h1 (a' - 1) (by omega), hpu2]
        have h0 : ((a' - 1 : ℕ) : ZMod (m + 1)) + 1 + 1 = 0 := by
          have h' : ((a' - 1 + 1 + 1 : ℕ) : ZMod (m + 1)) = 0 := by
            rw [show a' - 1 + 1 + 1 = m + 1 by omega, ZMod.natCast_self]
          push_cast at h'; exact h'
        linear_combination -h0
      refine ⟨(u₁', p u₁', ⟨a' - 2, by omega⟩), ?_⟩
      ext x
      set t := (x - u₁').val
      have htlt : t < m + 1 := ZMod.val_lt _
      have hx : x = u₁' + (t : ZMod (m + 1)) := (zmod_eq_add_val u₁' x).symm
      rw [hx]
      have ha_eq : a' - 2 + 2 = a' := by omega
      simp only [ha_eq]
      rw [mk2_apply_val u₁' (p u₁') a' (by omega) (by omega) t htlt]
      split_ifs with ht
      · exact (h1 t ht).symm
      · have hrew : u₁' + (t : ZMod (m + 1)) = u₂' + ((t - a' : ℕ) : ZMod (m + 1)) := by
          rw [hu2']
          have : (t : ZMod (m + 1)) = (a' : ZMod (m + 1)) + ((t - a' : ℕ) : ZMod (m + 1)) := by
            rw [← Nat.cast_add, show a' + (t - a') = t by omega]
          linear_combination this
        rw [hrew, h2 (t - a') (by omega), hpu2]
        push_cast; ring
    have hb1_eq : b₁ = u₁ + ((a - 1 : ℕ) : ZMod (m + 1)) := by
      have : u₁ + ((a - 1 : ℕ) : ZMod (m + 1)) + 1 = u₂ := by
        rw [hu2_eq]
        have : (a : ZMod (m + 1)) = ((a - 1 : ℕ) : ZMod (m + 1)) + 1 := by
          conv_lhs => rw [show a = a - 1 + 1 by omega]
          push_cast; ring
        linear_combination -this
      dsimp only [u₂] at this
      linear_combination -this
    have hb2_eq : b₂ = u₂ + ((b - 1 : ℕ) : ZMod (m + 1)) := by
      have : u₂ + ((b - 1 : ℕ) : ZMod (m + 1)) + 1 = u₁ := by
        rw [hu1_eq]
        have : (b : ZMod (m + 1)) = ((b - 1 : ℕ) : ZMod (m + 1)) + 1 := by
          conv_lhs => rw [show b = b - 1 + 1 by omega]
          push_cast; ring
        linear_combination -this
      dsimp only [u₁] at this
      linear_combination -this
    rcases run_dir (by omega) p u₁ a harc1_kept with h1f | h1b <;>
    rcases run_dir (by omega) p u₂ b harc2_kept with h2f | h2b
    · exfalso
      have hdisj_img : ∀ s < a, ∀ t < b, p u₁ + (s : ZMod (m + 1)) ≠ p u₂ + (t : ZMod (m + 1)) := by
        intro s hs t ht; rw [← h1f s hs, ← h2f t ht]; exact hdisj_arcs s hs t ht
      have hpu2 := disjoint_arc_two (p u₁) (p u₂) a b ha_pos hb_pos (by omega) hdisj_img
      apply hb1_not
      left
      simp only [isFwd]
      have hadd : b₁ + 1 = u₂ := rfl
      rw [hadd, hb1_eq, h1f (a - 1) (by omega), hpu2]
      have : (a : ZMod (m + 1)) = ((a - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show a = a - 1 + 1 by omega]
        push_cast; ring
      linear_combination this
    · obtain ⟨q, hq⟩ := hcase_fb u₁ u₂ a b ha_pos hb_pos (by omega) hu2_eq
        (hb1_eq ▸ hb1_not) (hb2_eq ▸ hb2_not) hdisj_arcs h1f h2b
      exact ⟨q, Finset.mem_univ _, hq⟩
    · have hdisj_swap : ∀ s < b, ∀ t < a, p (u₂ + (s : ZMod (m + 1))) ≠ p (u₁ + (t : ZMod (m + 1))) :=
        fun s hs t ht h => hdisj_arcs t ht s hs h.symm
      obtain ⟨q, hq⟩ := hcase_fb u₂ u₁ b a hb_pos ha_pos (by omega) hu1_eq
        (hb2_eq ▸ hb2_not) (hb1_eq ▸ hb1_not) hdisj_swap h2f h1b
      exact ⟨q, Finset.mem_univ _, hq⟩
    · exfalso
      have hdisj_img : ∀ s < a, ∀ r < b,
          (p u₁ - ((a - 1 : ℕ) : ZMod (m + 1))) + (s : ZMod (m + 1)) ≠
          (p u₂ - ((b - 1 : ℕ) : ZMod (m + 1))) + (r : ZMod (m + 1)) := by
        intro s hs r hr
        have hrew1 : (p u₁ - ((a - 1 : ℕ) : ZMod (m + 1))) + (s : ZMod (m + 1)) =
            p u₁ - ((a - 1 - s : ℕ) : ZMod (m + 1)) := by
          have : ((a - 1 : ℕ) : ZMod (m + 1)) = ((a - 1 - s : ℕ) : ZMod (m + 1)) + (s : ZMod (m + 1)) := by
            rw [← Nat.cast_add, show a - 1 - s + s = a - 1 by omega]
          linear_combination -this
        have hrew2 : (p u₂ - ((b - 1 : ℕ) : ZMod (m + 1))) + (r : ZMod (m + 1)) =
            p u₂ - ((b - 1 - r : ℕ) : ZMod (m + 1)) := by
          have : ((b - 1 : ℕ) : ZMod (m + 1)) = ((b - 1 - r : ℕ) : ZMod (m + 1)) + (r : ZMod (m + 1)) := by
            rw [← Nat.cast_add, show b - 1 - r + r = b - 1 by omega]
          linear_combination -this
        rw [hrew1, hrew2, ← h1b (a - 1 - s) (by omega), ← h2b (b - 1 - r) (by omega)]
        exact hdisj_arcs (a - 1 - s) (by omega) (b - 1 - r) (by omega)
      have hstart := disjoint_arc_two (p u₁ - ((a - 1 : ℕ) : ZMod (m + 1)))
        (p u₂ - ((b - 1 : ℕ) : ZMod (m + 1))) a b ha_pos hb_pos (by omega) hdisj_img
      apply hb1_not
      right
      simp only [isBwd]
      have hadd : b₁ + 1 = u₂ := rfl
      rw [hadd, hb1_eq, h1b (a - 1) (by omega)]
      have hcast : (a : ZMod (m + 1)) + ((b - 1 : ℕ) : ZMod (m + 1)) = -1 := by
        have h0 : ((a + (b - 1) + 1 : ℕ) : ZMod (m + 1)) = 0 := by
          rw [show a + (b - 1) + 1 = m + 1 by omega, ZMod.natCast_self]
        push_cast at h0; linear_combination h0
      linear_combination hstart + hcast

-- ==================== PART 3: entry n (n - 3) ====================

private lemma disjoint_arc_three {m : ℕ} (w₀ w₁ w₂ : ZMod (m + 1)) (l₀ l₁ l₂ : ℕ)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hsum : l₀ + l₁ + l₂ = m + 1)
    (h01 : ∀ s < l₀, ∀ t < l₁, w₀ + (s : ZMod (m + 1)) ≠ w₁ + (t : ZMod (m + 1)))
    (h02 : ∀ s < l₀, ∀ t < l₂, w₀ + (s : ZMod (m + 1)) ≠ w₂ + (t : ZMod (m + 1)))
    (h12 : ∀ s < l₁, ∀ t < l₂, w₁ + (s : ZMod (m + 1)) ≠ w₂ + (t : ZMod (m + 1))) :
    (w₁ = w₀ + (l₀ : ZMod (m + 1)) ∧ w₂ = w₀ + ((l₀ + l₁ : ℕ) : ZMod (m + 1))) ∨
    (w₂ = w₀ + (l₀ : ZMod (m + 1)) ∧ w₁ = w₀ + ((l₀ + l₂ : ℕ) : ZMod (m + 1))) := by
  let S₀ : Finset (ZMod (m + 1)) := (Finset.range l₀).image (fun t : ℕ => w₀ + (t : ZMod (m + 1)))
  let S₁ : Finset (ZMod (m + 1)) := (Finset.range l₁).image (fun t : ℕ => w₁ + (t : ZMod (m + 1)))
  let S₂ : Finset (ZMod (m + 1)) := (Finset.range l₂).image (fun t : ℕ => w₂ + (t : ZMod (m + 1)))
  have hcard_arc : ∀ (w : ZMod (m + 1)) (l : ℕ), l ≤ m + 1 →
      ((Finset.range l).image (fun t : ℕ => w + (t : ZMod (m + 1)))).card = l := by
    intro w l hl
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb heq
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hval := congr_arg (fun z : ZMod (m + 1) => (z - w).val) heq
    rw [zmod_add_nat_val w a (by omega), zmod_add_nat_val w b (by omega)] at hval
    exact hval
  have hD01 : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro z hz0 hz1
    rcases Finset.mem_image.mp hz0 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hz1 with ⟨t, ht, hEq⟩
    exact h01 s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) hEq.symm
  have hD02 : Disjoint S₀ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    rcases Finset.mem_image.mp hz0 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨t, ht, hEq⟩
    exact h02 s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) hEq.symm
  have hD12 : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp hz2 with ⟨t, ht, hEq⟩
    exact h12 s (Finset.mem_range.mp hs) t (Finset.mem_range.mp ht) hEq.symm
  have huniv : S₀ ∪ S₁ ∪ S₂ = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
      Finset.card_union_of_disjoint hD01, hcard_arc w₀ l₀ (by omega),
      hcard_arc w₁ l₁ (by omega), hcard_arc w₂ l₂ (by omega), ZMod.card]
    exact hsum
  have hmem : w₀ + (l₀ : ZMod (m + 1)) ∈ S₀ ∪ S₁ ∪ S₂ := by rw [huniv]; exact Finset.mem_univ _
  have hnot0 : w₀ + (l₀ : ZMod (m + 1)) ∉ S₀ := by
    intro h
    rcases Finset.mem_image.mp h with ⟨s, hs, hEq⟩
    have hs' := Finset.mem_range.mp hs
    have hval := congr_arg (fun z : ZMod (m + 1) => (z - w₀).val) hEq
    rw [zmod_add_nat_val w₀ s (by omega), zmod_add_nat_val w₀ l₀ (by omega)] at hval
    omega
  simp only [Finset.mem_union] at hmem
  rcases hmem with (h0 | h1) | h2
  · exact absurd h0 hnot0
  · left
    rcases Finset.mem_image.mp h1 with ⟨j, hj, hEq⟩
    have hjlt := Finset.mem_range.mp hj
    have hj0 : j = 0 := by
      by_contra hne
      apply h01 (l₀ - 1) (by omega) (j - 1) (by omega)
      have h1' : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
        push_cast; ring
      have h2' : (j : ZMod (m + 1)) = ((j - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show j = j - 1 + 1 by omega]
        push_cast; ring
      linear_combination -hEq - h1' + h2'
    have hw1 : w₁ = w₀ + (l₀ : ZMod (m + 1)) := by subst hj0; simpa using hEq
    refine ⟨hw1, ?_⟩
    apply disjoint_arc_two w₀ w₂ (l₀ + l₁) l₂ (by omega) hl₂ hsum
    intro s hs t ht
    by_cases hsl : s < l₀
    · exact h02 s hsl t ht
    · have hrew : w₀ + (s : ZMod (m + 1)) = w₁ + ((s - l₀ : ℕ) : ZMod (m + 1)) := by
        rw [hw1]
        have : (s : ZMod (m + 1)) = (l₀ : ZMod (m + 1)) + ((s - l₀ : ℕ) : ZMod (m + 1)) := by
          rw [← Nat.cast_add, show l₀ + (s - l₀) = s by omega]
        linear_combination this
      rw [hrew]
      exact h12 (s - l₀) (by omega) t ht
  · right
    rcases Finset.mem_image.mp h2 with ⟨j, hj, hEq⟩
    have hjlt := Finset.mem_range.mp hj
    have hj0 : j = 0 := by
      by_contra hne
      apply h02 (l₀ - 1) (by omega) (j - 1) (by omega)
      have h1' : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
        push_cast; ring
      have h2' : (j : ZMod (m + 1)) = ((j - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show j = j - 1 + 1 by omega]
        push_cast; ring
      linear_combination -hEq - h1' + h2'
    have hw2 : w₂ = w₀ + (l₀ : ZMod (m + 1)) := by subst hj0; simpa using hEq
    refine ⟨hw2, ?_⟩
    apply disjoint_arc_two w₀ w₁ (l₀ + l₂) l₁ (by omega) hl₁ (by omega)
    intro s hs t ht
    by_cases hsl : s < l₀
    · exact h01 s hsl t ht
    · have hrew : w₀ + (s : ZMod (m + 1)) = w₂ + ((s - l₀ : ℕ) : ZMod (m + 1)) := by
        rw [hw2]
        have : (s : ZMod (m + 1)) = (l₀ : ZMod (m + 1)) + ((s - l₀ : ℕ) : ZMod (m + 1)) := by
          rw [← Nat.cast_add, show l₀ + (s - l₀) = s by omega]
        linear_combination this
      rw [hrew]
      exact (h12 t ht (s - l₀) (by omega)).symm

private def mk3FwdFun {m : ℕ} (u w : ZMod (m + 1)) (l₀ l₁ : ℕ) (s₀ s₁ s₂ : Bool)
    (x : ZMod (m + 1)) : ZMod (m + 1) :=
  let t := (x - u).val
  if t < l₀ then
    if s₀ then w + (t : ZMod (m + 1)) else w + ((l₀ - 1 - t : ℕ) : ZMod (m + 1))
  else if t < l₀ + l₁ then
    if s₁ then w + (t : ZMod (m + 1)) else w + ((2 * l₀ + l₁ - 1 - t : ℕ) : ZMod (m + 1))
  else
    if s₂ then w + (t : ZMod (m + 1)) else w + ((l₀ + l₁ + m - t : ℕ) : ZMod (m + 1))

private lemma mk3FwdFun_inv {m : ℕ} (u w : ZMod (m + 1)) (l₀ l₁ : ℕ) (s₀ s₁ s₂ : Bool)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl01 : l₀ + l₁ ≤ m) (x : ZMod (m + 1)) :
    mk3FwdFun w u l₀ l₁ s₀ s₁ s₂ (mk3FwdFun u w l₀ l₁ s₀ s₁ s₂ x) = x := by
  dsimp only [mk3FwdFun]
  set t := (x - u).val
  have htlt : t < m + 1 := ZMod.val_lt _
  by_cases h1 : t < l₀
  · rw [if_pos h1]
    cases s₀
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [zmod_add_nat_val w (l₀ - 1 - t) (by omega), if_pos (by omega)]
      have heq : l₀ - 1 - (l₀ - 1 - t) = t := by omega
      rw [heq]; exact zmod_eq_add_val u x
    · simp only [↓reduceIte]
      rw [zmod_add_nat_val w t htlt, if_pos h1]
      exact zmod_eq_add_val u x
  · rw [if_neg h1]
    by_cases h2 : t < l₀ + l₁
    · rw [if_pos h2]
      cases s₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [zmod_add_nat_val w (2 * l₀ + l₁ - 1 - t) (by omega),
          if_neg (by omega), if_pos (by omega)]
        have heq : 2 * l₀ + l₁ - 1 - (2 * l₀ + l₁ - 1 - t) = t := by omega
        rw [heq]; exact zmod_eq_add_val u x
      · simp only [↓reduceIte]
        rw [zmod_add_nat_val w t htlt, if_neg h1, if_pos h2]
        exact zmod_eq_add_val u x
    · rw [if_neg h2]
      cases s₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [zmod_add_nat_val w (l₀ + l₁ + m - t) (by omega),
          if_neg (by omega), if_neg (by omega)]
        have heq : l₀ + l₁ + m - (l₀ + l₁ + m - t) = t := by omega
        rw [heq]; exact zmod_eq_add_val u x
      · simp only [↓reduceIte]
        rw [zmod_add_nat_val w t htlt, if_neg h1, if_neg h2]
        exact zmod_eq_add_val u x

private def mk3Fwd {m : ℕ} (u w : ZMod (m + 1)) (l₀ l₁ : ℕ) (s₀ s₁ s₂ : Bool)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl01 : l₀ + l₁ ≤ m) : Equiv.Perm (ZMod (m + 1)) where
  toFun := mk3FwdFun u w l₀ l₁ s₀ s₁ s₂
  invFun := mk3FwdFun w u l₀ l₁ s₀ s₁ s₂
  left_inv := mk3FwdFun_inv u w l₀ l₁ s₀ s₁ s₂ hl₀ hl₁ hl01
  right_inv := mk3FwdFun_inv w u l₀ l₁ s₀ s₁ s₂ hl₀ hl₁ hl01

private def mk3 {m : ℕ} (u w : ZMod (m + 1)) (l₀ l₁ : ℕ) (s₀ s₁ s₂ rev : Bool)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl01 : l₀ + l₁ ≤ m) : Equiv.Perm (ZMod (m + 1)) :=
  if rev then (mk3Fwd u w l₀ l₁ s₀ s₁ s₂ hl₀ hl₁ hl01).trans (Equiv.neg _)
  else mk3Fwd u w l₀ l₁ s₀ s₁ s₂ hl₀ hl₁ hl01

private def valid3 (m l₀ l₁ : ℕ) (s₀ s₁ s₂ : Bool) : Prop :=
  let l₂ := m + 1 - l₀ - l₁
  1 ≤ l₀ ∧ 1 ≤ l₁ ∧ l₀ + l₁ ≤ m ∧
  (l₀ = 1 → s₀ = false) ∧ (l₁ = 1 → s₁ = false) ∧ (l₂ = 1 → s₂ = false) ∧
  ¬ ((s₀ = true ∨ l₀ = 1) ∧ (s₁ = true ∨ l₁ = 1)) ∧
  ¬ ((s₁ = true ∨ l₁ = 1) ∧ (s₂ = true ∨ l₂ = 1)) ∧
  ¬ ((s₂ = true ∨ l₂ = 1) ∧ (s₀ = true ∨ l₀ = 1))

private instance (m l₀ l₁ : ℕ) (s₀ s₁ s₂ : Bool) : Decidable (valid3 m l₀ l₁ s₀ s₁ s₂) := by
  unfold valid3; infer_instance

private lemma mk3Fwd_apply_val {m : ℕ} (u w : ZMod (m + 1)) (l₀ l₁ : ℕ) (s₀ s₁ s₂ : Bool)
    (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl01 : l₀ + l₁ ≤ m) (t : ℕ) (ht : t < m + 1) :
    mk3Fwd u w l₀ l₁ s₀ s₁ s₂ hl₀ hl₁ hl01 (u + (t : ZMod (m + 1))) =
      if t < l₀ then
        if s₀ then w + (t : ZMod (m + 1)) else w + ((l₀ - 1 - t : ℕ) : ZMod (m + 1))
      else if t < l₀ + l₁ then
        if s₁ then w + (t : ZMod (m + 1)) else w + ((2 * l₀ + l₁ - 1 - t : ℕ) : ZMod (m + 1))
      else
        if s₂ then w + (t : ZMod (m + 1)) else w + ((l₀ + l₁ + m - t : ℕ) : ZMod (m + 1)) := by
  simp only [mk3Fwd, Equiv.coe_fn_mk, mk3FwdFun, zmod_add_nat_val u t ht]

private lemma zmod_diff_ne_pm_one {m : ℕ} (d : ℕ) (h1 : 2 ≤ d) (h2 : d ≤ m - 1) :
    (d : ZMod (m + 1)) ≠ 1 ∧ (d : ZMod (m + 1)) ≠ -1 := by
  constructor
  · intro h
    have hsub : ((d - 1 : ℕ) : ZMod (m + 1)) = 0 := by
      have : (d : ZMod (m + 1)) = ((d - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show d = d - 1 + 1 by omega]
        push_cast; ring
      linear_combination h - this
    have hdvd := (ZMod.natCast_eq_zero_iff (d - 1) (m + 1)).mp hsub
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · intro h
    have hadd : ((d + 1 : ℕ) : ZMod (m + 1)) = 0 := by
      push_cast; linear_combination h
    have hdvd := (ZMod.natCast_eq_zero_iff (d + 1) (m + 1)).mp hadd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma mk3Fwd_isKept_iff {m : ℕ} (hm : 4 ≤ m) (u w : ZMod (m + 1)) (l₀ l₁ : ℕ)
    (s₀ s₁ s₂ : Bool) (hv : valid3 m l₀ l₁ s₀ s₁ s₂) (x : ZMod (m + 1)) :
    isKept (mk3Fwd u w l₀ l₁ s₀ s₁ s₂ hv.1 hv.2.1 hv.2.2.1) x ↔
      (x - u).val ≠ l₀ - 1 ∧ (x - u).val ≠ l₀ + l₁ - 1 ∧ (x - u).val ≠ m := by
  rcases hv with ⟨hl₀, hl₁, hl01, hs0_1, hs1_1, hs2_1, h01, h12, h20⟩
  set l₂ := m + 1 - l₀ - l₁
  set t := (x - u).val
  have htlt : t < m + 1 := ZMod.val_lt _
  have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
  rw [hx]
  let p := mk3Fwd u w l₀ l₁ s₀ s₁ s₂ hl₀ hl₁ hl01
  change isKept p (u + (t : ZMod (m + 1))) ↔ t ≠ l₀ - 1 ∧ t ≠ l₀ + l₁ - 1 ∧ t ≠ m
  by_cases hb1 : t = l₀ - 1
  · rw [hb1]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    have hadd : u + ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 = u + (l₀ : ZMod (m + 1)) := by
      have : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
        push_cast; ring
      linear_combination -this
    have hp1 : p (u + ((l₀ - 1 : ℕ) : ZMod (m + 1))) =
        w + ((if s₀ then l₀ - 1 else 0 : ℕ) : ZMod (m + 1)) := by
      dsimp only [p]; rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega), if_pos (by omega)]
      cases s₀ <;> simp
    have hp2 : p (u + ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1) =
        w + ((if s₁ then l₀ else l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) := by
      rw [hadd]; dsimp only [p]
      rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega)]
      cases s₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        congr 2; omega
      · simp
    set a₁ : ℕ := if s₀ then l₀ - 1 else 0
    set a₂ : ℕ := if s₁ then l₀ else l₀ + l₁ - 1
    have ha12_ge2 : 2 ≤ a₂ - a₁ := by
      dsimp only [a₁, a₂]
      cases s₀ <;> cases s₁ <;>
        simp only [Bool.false_eq_true, ↓reduceIte, false_or, true_or, true_and, and_true,
          not_and, not_true_eq_false] at h01 ⊢
      · by_cases h : l₀ = 1
        · have := h01 h; omega
        · omega
      · omega
      · omega
    have ha12_le : a₂ - a₁ ≤ m - 1 := by
      dsimp only [a₁, a₂]
      cases s₀ <;> cases s₁ <;> simp <;> omega
    have ha1_le_a2 : a₁ ≤ a₂ := by
      dsimp only [a₁, a₂]
      cases s₀ <;> cases s₁ <;> simp <;> omega
    have hne := zmod_diff_ne_pm_one (m := m) (a₂ - a₁) ha12_ge2 ha12_le
    have hdiff : ((a₂ - a₁ : ℕ) : ZMod (m + 1)) = (a₂ : ZMod (m + 1)) - (a₁ : ZMod (m + 1)) := by
      rw [Nat.cast_sub ha1_le_a2]
    rintro (hf | hb)
    · unfold isFwd at hf; rw [hp1, hp2] at hf
      exact hne.1 (by rw [hdiff]; linear_combination hf)
    · unfold isBwd at hb; rw [hp1, hp2] at hb
      exact hne.2 (by rw [hdiff]; linear_combination hb)
  · by_cases hb2 : t = l₀ + l₁ - 1
    · rw [hb2]
      simp only [ne_eq, not_true_eq_false, false_and, and_false, iff_false]
      have hadd : u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1 = u + ((l₀ + l₁ : ℕ) : ZMod (m + 1)) := by
        have : ((l₀ + l₁ : ℕ) : ZMod (m + 1)) = ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
          conv_lhs => rw [show l₀ + l₁ = l₀ + l₁ - 1 + 1 by omega]
          push_cast; ring
        linear_combination -this
      have hp1 : p (u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1))) =
          w + ((if s₁ then l₀ + l₁ - 1 else l₀ : ℕ) : ZMod (m + 1)) := by
        dsimp only [p]
        rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega)]
        cases s₁
        · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
        · simp
      have hp2 : p (u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1) =
          w + ((if s₂ then l₀ + l₁ else m : ℕ) : ZMod (m + 1)) := by
        rw [hadd]; dsimp only [p]
        rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
        cases s₂
        · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
        · simp
      set a₁ : ℕ := if s₁ then l₀ + l₁ - 1 else l₀
      set a₂ : ℕ := if s₂ then l₀ + l₁ else m
      have ha12_ge2 : 2 ≤ a₂ - a₁ := by
        dsimp only [a₁, a₂, l₂] at h12 ⊢
        cases s₁ <;> cases s₂ <;>
          simp only [Bool.false_eq_true, ↓reduceIte, false_or, true_or, true_and, and_true,
            not_and, not_true_eq_false] at h12 ⊢
        · by_cases h : l₁ = 1
          · have := h12 h; omega
          · omega
        · omega
        · omega
      have ha12_le : a₂ - a₁ ≤ m - 1 := by
        dsimp only [a₁, a₂]
        cases s₁ <;> cases s₂ <;> simp <;> omega
      have ha1_le_a2 : a₁ ≤ a₂ := by
        dsimp only [a₁, a₂]
        cases s₁ <;> cases s₂ <;> simp <;> omega
      have hne := zmod_diff_ne_pm_one (m := m) (a₂ - a₁) ha12_ge2 ha12_le
      have hdiff : ((a₂ - a₁ : ℕ) : ZMod (m + 1)) = (a₂ : ZMod (m + 1)) - (a₁ : ZMod (m + 1)) := by
        rw [Nat.cast_sub ha1_le_a2]
      rintro (hf | hb)
      · unfold isFwd at hf; rw [hp1, hp2] at hf
        exact hne.1 (by rw [hdiff]; linear_combination hf)
      · unfold isBwd at hb; rw [hp1, hp2] at hb
        exact hne.2 (by rw [hdiff]; linear_combination hb)
    · by_cases hb3 : t = m
      · rw [hb3]
        simp only [ne_eq, not_true_eq_false, and_false, iff_false]
        have hadd : u + (m : ZMod (m + 1)) + 1 = u + ((0 : ℕ) : ZMod (m + 1)) := by
          have : (m : ZMod (m + 1)) + 1 = 0 := by
            have := ZMod.natCast_self (m + 1); push_cast at this; exact this
          linear_combination this
        have hp1 : p (u + (m : ZMod (m + 1))) =
            w + ((if s₂ then m else l₀ + l₁ : ℕ) : ZMod (m + 1)) := by
          dsimp only [p]
          rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega), if_neg (by omega), if_neg (by omega)]
          cases s₂
          · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
          · simp
        have hp2 : p (u + (m : ZMod (m + 1)) + 1) =
            w + ((if s₀ then 0 else l₀ - 1 : ℕ) : ZMod (m + 1)) := by
          rw [hadd]; dsimp only [p]
          rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega), if_pos (by omega)]
          cases s₀ <;> simp
        set a₁ : ℕ := if s₂ then m else l₀ + l₁
        set a₂ : ℕ := if s₀ then 0 else l₀ - 1
        have ha12_ge2 : 2 ≤ m + 1 + a₂ - a₁ := by
          dsimp only [a₁, a₂, l₂] at h20 ⊢
          cases s₂ <;> cases s₀ <;>
            simp only [Bool.false_eq_true, ↓reduceIte, false_or, true_or, true_and, and_true,
              not_and, not_true_eq_false] at h20 ⊢
          · by_cases h : m + 1 - l₀ - l₁ = 1
            · have := h20 h; omega
            · omega
          · omega
          · omega
        have ha12_le : m + 1 + a₂ - a₁ ≤ m - 1 := by
          dsimp only [a₁, a₂]
          cases s₂ <;> cases s₀ <;> simp <;> omega
        have ha1_le : a₁ ≤ m + 1 + a₂ := by
          dsimp only [a₁, a₂]
          cases s₂ <;> cases s₀ <;> simp <;> omega
        have hne := zmod_diff_ne_pm_one (m := m) (m + 1 + a₂ - a₁) ha12_ge2 ha12_le
        have hdiff : ((m + 1 + a₂ - a₁ : ℕ) : ZMod (m + 1)) = (a₂ : ZMod (m + 1)) - (a₁ : ZMod (m + 1)) := by
          rw [Nat.cast_sub ha1_le, Nat.cast_add, ZMod.natCast_self, zero_add]
        rintro (hf | hb)
        · unfold isFwd at hf; rw [hp1, hp2] at hf
          exact hne.1 (by rw [hdiff]; linear_combination hf)
        · unfold isBwd at hb; rw [hp1, hp2] at hb
          exact hne.2 (by rw [hdiff]; linear_combination hb)
      · -- Internal edge!
        simp only [hb1, hb2, hb3, ne_eq, not_false_eq_true, and_self, iff_true]
        have hadd : u + (t : ZMod (m + 1)) + 1 = u + ((t + 1 : ℕ) : ZMod (m + 1)) := by push_cast; ring
        by_cases h1 : t < l₀
        · have ht1 : t + 1 < l₀ := by omega
          cases hs0 : s₀
          · right; unfold isBwd; rw [hadd]; dsimp only [p]
            rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
              mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
              if_pos h1, if_pos ht1, hs0]
            simp only [Bool.false_eq_true, ↓reduceIte]
            have : ((l₀ - 1 - t : ℕ) : ZMod (m + 1)) = ((l₀ - 1 - (t + 1) : ℕ) : ZMod (m + 1)) + 1 := by
              conv_lhs => rw [show l₀ - 1 - t = l₀ - 1 - (t + 1) + 1 by omega]
              push_cast; ring
            linear_combination -this
          · left; unfold isFwd; rw [hadd]; dsimp only [p]
            rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
              mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
              if_pos h1, if_pos ht1, hs0]
            simp only [↓reduceIte]; push_cast; ring
        · by_cases h2 : t < l₀ + l₁
          · have ht1 : t + 1 < l₀ + l₁ := by omega
            cases hs1 : s₁
            · right; unfold isBwd; rw [hadd]; dsimp only [p]
              rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                if_neg h1, if_pos h2, if_neg (by omega : ¬ t + 1 < l₀), if_pos ht1, hs1]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have : ((2 * l₀ + l₁ - 1 - t : ℕ) : ZMod (m + 1)) =
                  ((2 * l₀ + l₁ - 1 - (t + 1) : ℕ) : ZMod (m + 1)) + 1 := by
                conv_lhs => rw [show 2 * l₀ + l₁ - 1 - t = 2 * l₀ + l₁ - 1 - (t + 1) + 1 by omega]
                push_cast; ring
              linear_combination -this
            · left; unfold isFwd; rw [hadd]; dsimp only [p]
              rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                if_neg h1, if_pos h2, if_neg (by omega : ¬ t + 1 < l₀), if_pos ht1, hs1]
              simp only [↓reduceIte]; push_cast; ring
          · cases hs2 : s₂
            · right; unfold isBwd; rw [hadd]; dsimp only [p]
              rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                if_neg h1, if_neg h2, if_neg (by omega : ¬ t + 1 < l₀),
                if_neg (by omega : ¬ t + 1 < l₀ + l₁), hs2]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have : ((l₀ + l₁ + m - t : ℕ) : ZMod (m + 1)) =
                  ((l₀ + l₁ + m - (t + 1) : ℕ) : ZMod (m + 1)) + 1 := by
                conv_lhs => rw [show l₀ + l₁ + m - t = l₀ + l₁ + m - (t + 1) + 1 by omega]
                push_cast; ring
              linear_combination -this
            · left; unfold isFwd; rw [hadd]; dsimp only [p]
              rw [mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                mk3Fwd_apply_val _ _ _ _ _ _ _ _ _ _ _ (by omega),
                if_neg h1, if_neg h2, if_neg (by omega : ¬ t + 1 < l₀),
                if_neg (by omega : ¬ t + 1 < l₀ + l₁), hs2]
              simp only [↓reduceIte]; push_cast; ring

private lemma isKept_trans_neg {m : ℕ} (p : Equiv.Perm (ZMod (m + 1))) (x : ZMod (m + 1)) :
    isKept (p.trans (Equiv.neg _)) x ↔ isKept p x := by
  unfold isKept isFwd isBwd
  simp only [Equiv.trans_apply, Equiv.neg_apply]
  constructor
  · rintro (h | h)
    · right; linear_combination -h
    · left; linear_combination -h
  · rintro (h | h)
    · right; linear_combination -h
    · left; linear_combination -h

private lemma mk3_isKept_iff {m : ℕ} (hm : 4 ≤ m) (u w : ZMod (m + 1)) (l₀ l₁ : ℕ)
    (s₀ s₁ s₂ rev : Bool) (hv : valid3 m l₀ l₁ s₀ s₁ s₂) (x : ZMod (m + 1)) :
    isKept (mk3 u w l₀ l₁ s₀ s₁ s₂ rev hv.1 hv.2.1 hv.2.2.1) x ↔
      (x - u).val ≠ l₀ - 1 ∧ (x - u).val ≠ l₀ + l₁ - 1 ∧ (x - u).val ≠ m := by
  unfold mk3
  cases rev
  · exact mk3Fwd_isKept_iff hm u w l₀ l₁ s₀ s₁ s₂ hv x
  · rw [if_pos rfl, isKept_trans_neg]
    exact mk3Fwd_isKept_iff hm u w l₀ l₁ s₀ s₁ s₂ hv x

private lemma mk3_keptZ {m : ℕ} (hm : 4 ≤ m) (u w : ZMod (m + 1)) (l₀ l₁ : ℕ)
    (s₀ s₁ s₂ rev : Bool) (hv : valid3 m l₀ l₁ s₀ s₁ s₂) :
    keptZ (mk3 u w l₀ l₁ s₀ s₁ s₂ rev hv.1 hv.2.1 hv.2.2.1) = m - 2 := by
  unfold keptZ
  have hl₀ := hv.1; have hl₁ := hv.2.1; have hl01 := hv.2.2.1
  let e1 := u + ((l₀ - 1 : ℕ) : ZMod (m + 1))
  let e2 := u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1))
  let e3 := u + (m : ZMod (m + 1))
  have hfilt : Finset.univ.filter (fun x : ZMod (m + 1) =>
      isKept (mk3 u w l₀ l₁ s₀ s₁ s₂ rev hl₀ hl₁ hl01) x) =
      (((Finset.univ : Finset (ZMod (m + 1))).erase e1).erase e2).erase e3 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      mk3_isKept_iff hm u w l₀ l₁ s₀ s₁ s₂ rev hv]
    set t := (x - u).val
    have htlt : t < m + 1 := ZMod.val_lt _
    have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
    have hne : ∀ (k : ℕ), k < m + 1 → (x ≠ u + (k : ZMod (m + 1)) ↔ t ≠ k) := by
      intro k hk
      constructor
      · intro h he; apply h; rw [hx, he]
      · intro h he; apply h
        have hval := congr_arg (fun z : ZMod (m + 1) => (z - u).val) he
        rw [zmod_add_nat_val u k hk] at hval; exact hval
    rw [hne (l₀ - 1) (by omega), hne (l₀ + l₁ - 1) (by omega), hne m (by omega)]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h2, h1⟩, fun ⟨h3, h2, h1⟩ => ⟨h1, h2, h3⟩⟩
  rw [hfilt]
  have h21 : e2 ≠ e1 := by
    intro h
    have := congr_arg (fun z : ZMod (m + 1) => (z - u).val) h
    rw [zmod_add_nat_val u (l₀ + l₁ - 1) (by omega), zmod_add_nat_val u (l₀ - 1) (by omega)] at this
    omega
  have h31 : e3 ≠ e1 := by
    intro h
    have := congr_arg (fun z : ZMod (m + 1) => (z - u).val) h
    rw [zmod_add_nat_val u m (by omega), zmod_add_nat_val u (l₀ - 1) (by omega)] at this
    omega
  have h32 : e3 ≠ e2 := by
    intro h
    have := congr_arg (fun z : ZMod (m + 1) => (z - u).val) h
    rw [zmod_add_nat_val u m (by omega), zmod_add_nat_val u (l₀ + l₁ - 1) (by omega)] at this
    omega
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h32, Finset.mem_erase.mpr ⟨h31, Finset.mem_univ _⟩⟩),
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h21, Finset.mem_univ _⟩),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  omega

private def T3 (m : ℕ) : Finset (Fin (m + 1) × Fin (m + 1) × Bool × Bool × Bool) :=
  Finset.univ.filter fun q => valid3 m q.1.val q.2.1.val q.2.2.1 q.2.2.2.1 q.2.2.2.2

private lemma card_valid3_bools (m l₀ l₁ : ℕ) (hl₀ : 1 ≤ l₀) (hl₁ : 1 ≤ l₁) (hl01 : l₀ + l₁ ≤ m) :
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter fun s => valid3 m l₀ l₁ s.1 s.2.1 s.2.2).card =
      if l₀ = 1 then
        if 2 ≤ l₁ ∧ l₁ ≤ m - 2 then 1 else 0
      else if l₁ = 1 then
        if l₀ ≤ m - 2 then 1 else 0
      else if l₀ + l₁ = m then
        1
      else
        4 := by
  have h1 : ∀ a b c : Bool,
      ((Finset.univ : Finset (Bool × Bool × Bool)).filter fun s =>
        (a = true → s.1 = false) ∧ (b = true → s.2.1 = false) ∧ (c = true → s.2.2 = false) ∧
        ¬ ((s.1 = true ∨ a = true) ∧ (s.2.1 = true ∨ b = true)) ∧
        ¬ ((s.2.1 = true ∨ b = true) ∧ (s.2.2 = true ∨ c = true)) ∧
        ¬ ((s.2.2 = true ∨ c = true) ∧ (s.1 = true ∨ a = true))).card =
      if a then (if b || c then 0 else 1)
      else if b then (if c then 0 else 1)
      else if c then 1
      else 4 := by decide
  have hspec := h1 (decide (l₀ = 1)) (decide (l₁ = 1)) (decide (m + 1 - l₀ - l₁ = 1))
  have heq : (Finset.univ.filter fun s : Bool × Bool × Bool => valid3 m l₀ l₁ s.1 s.2.1 s.2.2) =
      Finset.univ.filter fun s : Bool × Bool × Bool =>
        (decide (l₀ = 1) = true → s.1 = false) ∧ (decide (l₁ = 1) = true → s.2.1 = false) ∧
        (decide (m + 1 - l₀ - l₁ = 1) = true → s.2.2 = false) ∧
        ¬ ((s.1 = true ∨ decide (l₀ = 1) = true) ∧ (s.2.1 = true ∨ decide (l₁ = 1) = true)) ∧
        ¬ ((s.2.1 = true ∨ decide (l₁ = 1) = true) ∧ (s.2.2 = true ∨ decide (m + 1 - l₀ - l₁ = 1) = true)) ∧
        ¬ ((s.2.2 = true ∨ decide (m + 1 - l₀ - l₁ = 1) = true) ∧ (s.1 = true ∨ decide (l₀ = 1) = true)) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, valid3, decide_eq_true_eq,
      hl₀, hl₁, hl01]
  rw [heq, hspec]
  by_cases ha : l₀ = 1 <;> by_cases hb : l₁ = 1 <;> by_cases hc : m + 1 - l₀ - l₁ = 1 <;>
    simp [ha, hb, hc] <;> (try split_ifs) <;> omega

private lemma card_T3 {m : ℕ} (hm : 4 ≤ m) :
    (T3 m).card = (m - 3) * (2 * m - 5) := by
  unfold T3
  rw [Finset.card_filter]
  -- Rewrite sum over Fin (m+1) × Fin (m+1) × Bool^3
  let f : ℕ → ℕ → ℕ := fun l₀ l₁ =>
    ((Finset.univ : Finset (Bool × Bool × Bool)).filter fun s => valid3 m l₀ l₁ s.1 s.2.1 s.2.2).card
  have hsum_eq : ∑ q : Fin (m + 1) × Fin (m + 1) × Bool × Bool × Bool,
      (if valid3 m q.1.val q.2.1.val q.2.2.1 q.2.2.2.1 q.2.2.2.2 then 1 else 0) =
      ∑ l₀ ∈ Finset.range (m + 1), ∑ l₁ ∈ Finset.range (m + 1), f l₀ l₁ := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ a : Fin (m + 1),
        ∑ p : Fin (m + 1) × Bool × Bool × Bool,
          (if valid3 m a.val p.1.val p.2.1 p.2.2.1 p.2.2.2 then 1 else 0) =
        ∑ l₁ ∈ Finset.range (m + 1), f a.val l₁ := by
      intro a
      rw [Fintype.sum_prod_type]
      calc ∑ x : Fin (m + 1), ∑ y : Bool × Bool × Bool,
              (if valid3 m a.val x.val y.1 y.2.1 y.2.2 then 1 else 0)
          = ∑ x : Fin (m + 1), f a.val x.val := by
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [f, Finset.card_filter]
        _ = ∑ l₁ ∈ Finset.range (m + 1), f a.val l₁ :=
            Fin.sum_univ_eq_sum_range (fun l₁ => f a.val l₁) (m + 1)
    simp_rw [h1]
    exact Fin.sum_univ_eq_sum_range (fun l₀ => ∑ l₁ ∈ Finset.range (m + 1), f l₀ l₁) (m + 1)
  rw [hsum_eq]
  have hf_zero : ∀ l₀ l₁, ¬ (1 ≤ l₀ ∧ 1 ≤ l₁ ∧ l₀ + l₁ ≤ m) → f l₀ l₁ = 0 := by
    intro l₀ l₁ hnot
    dsimp only [f]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s _ hv
    exact hnot ⟨hv.1, hv.2.1, hv.2.2.1⟩
  have hrow1 : ∑ l₁ ∈ Finset.range (m + 1), f 1 l₁ = m - 3 := by
    have hsplit : ∑ l₁ ∈ Finset.range (m + 1), f 1 l₁ =
        ∑ l₁ ∈ Finset.Icc 2 (m - 2), 1 := by
      rw [← Finset.sum_subset (show Finset.Icc 2 (m - 2) ⊆ Finset.range (m + 1) by
            intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega)]
      · refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
        simp only [Finset.mem_Icc] at hl₁
        dsimp only [f]
        rw [card_valid3_bools m 1 l₁ (by omega) (by omega) (by omega)]
        simp [hl₁.1, hl₁.2]
      · intro l₁ hl₁ hnot
        simp only [Finset.mem_Icc] at hnot
        by_cases hvalid : 1 ≤ 1 ∧ 1 ≤ l₁ ∧ 1 + l₁ ≤ m
        · dsimp only [f]
          rw [card_valid3_bools m 1 l₁ hvalid.1 hvalid.2.1 hvalid.2.2]
          simp [hnot]
        · exact hf_zero 1 l₁ hvalid
    rw [hsplit, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
    omega
  have hrow_mid : ∀ l₀, 2 ≤ l₀ → l₀ ≤ m - 2 →
      ∑ l₁ ∈ Finset.range (m + 1), f l₀ l₁ = 2 + 4 * (m - 2 - l₀) := by
    intro l₀ hl₀1 hl₀2
    have hsub : Finset.Icc 1 (m - l₀) ⊆ Finset.range (m + 1) := by
      intro x hx; simp only [Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega
    rw [← Finset.sum_subset hsub]
    · have hdecomp : Finset.Icc 1 (m - l₀) =
          insert 1 (insert (m - l₀) (Finset.Icc 2 (m - l₀ - 1))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hdecomp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
      have h1 : f l₀ 1 = 1 := by
        dsimp only [f]
        rw [card_valid3_bools m l₀ 1 (by omega) (by omega) (by omega)]
        have : l₀ ≠ 1 := by omega
        simp [this, hl₀2]
      have h2 : f l₀ (m - l₀) = 1 := by
        dsimp only [f]
        rw [card_valid3_bools m l₀ (m - l₀) (by omega) (by omega) (by omega)]
        have : l₀ ≠ 1 := by omega
        have : m - l₀ ≠ 1 := by omega
        have : l₀ + (m - l₀) = m := by omega
        simp [*]
      have h3 : ∑ l₁ ∈ Finset.Icc 2 (m - l₀ - 1), f l₀ l₁ = 4 * (m - 2 - l₀) := by
        have hcongr : ∑ l₁ ∈ Finset.Icc 2 (m - l₀ - 1), f l₀ l₁ =
            ∑ _l₁ ∈ Finset.Icc 2 (m - l₀ - 1), 4 := by
          refine Finset.sum_congr rfl fun l₁ hl₁ => ?_
          simp only [Finset.mem_Icc] at hl₁
          dsimp only [f]
          rw [card_valid3_bools m l₀ l₁ (by omega) (by omega) (by omega)]
          have : l₀ ≠ 1 := by omega
          have : l₁ ≠ 1 := by omega
          have : l₀ + l₁ ≠ m := by omega
          simp [*]
        rw [hcongr, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_comm]
        congr 1; omega
      rw [h1, h2, h3]; omega
    · intro l₁ _ hnot
      simp only [Finset.mem_Icc] at hnot
      exact hf_zero l₀ l₁ (by omega)
  have hrow_zero : ∀ l₀ ∈ Finset.range (m + 1), l₀ ∉ insert 1 (Finset.Icc 2 (m - 2)) →
      ∑ l₁ ∈ Finset.range (m + 1), f l₀ l₁ = 0 := by
    intro l₀ hl₀ hnot
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc] at hl₀ hnot
    refine Finset.sum_eq_zero fun l₁ _ => ?_
    by_cases hvalid : 1 ≤ l₀ ∧ 1 ≤ l₁ ∧ l₀ + l₁ ≤ m
    · dsimp only [f]
      rw [card_valid3_bools m l₀ l₁ hvalid.1 hvalid.2.1 hvalid.2.2]
      have : l₀ = m - 1 := by omega
      have : l₁ = 1 := by omega
      have hne : l₀ ≠ 1 := by omega
      have hgt : ¬ l₀ ≤ m - 2 := by omega
      simp [hne, ‹l₁ = 1›, hgt]
    · exact hf_zero l₀ l₁ hvalid
  rw [← Finset.sum_subset (show insert 1 (Finset.Icc 2 (m - 2)) ⊆ Finset.range (m + 1) by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_Icc, Finset.mem_range] at hx ⊢; omega) hrow_zero]
  rw [Finset.sum_insert (by simp)]
  rw [hrow1]
  have hsum_mid : ∑ l₀ ∈ Finset.Icc 2 (m - 2), ∑ l₁ ∈ Finset.range (m + 1), f l₀ l₁ =
      ∑ k ∈ Finset.range (m - 3), (2 + 4 * k) := by
    have hcongr : ∑ l₀ ∈ Finset.Icc 2 (m - 2), ∑ l₁ ∈ Finset.range (m + 1), f l₀ l₁ =
        ∑ l₀ ∈ Finset.Icc 2 (m - 2), (2 + 4 * (m - 2 - l₀)) :=
      Finset.sum_congr rfl fun l₀ hl₀ => hrow_mid l₀ (Finset.mem_Icc.mp hl₀).1 (Finset.mem_Icc.mp hl₀).2
    rw [hcongr]
    refine Finset.sum_bij (fun l₀ _ => m - 2 - l₀) ?_ ?_ ?_ ?_
    · intro l₀ hl₀; simp only [Finset.mem_Icc, Finset.mem_range] at hl₀ ⊢; omega
    · intro a ha b hb heq; simp only [Finset.mem_Icc] at ha hb; omega
    · intro k hk; simp only [Finset.mem_range] at hk
      exact ⟨m - 2 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hsum_mid, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.mul_sum]
  have htri : 2 * ∑ k ∈ Finset.range (m - 3), k = (m - 3) * (m - 4) := by
    have h := Finset.sum_range_id_mul_two (m - 3)
    have : m - 3 - 1 = m - 4 := by omega
    rw [this] at h
    linarith
  have h4 : 4 * ∑ k ∈ Finset.range (m - 3), k = 2 * ((m - 3) * (m - 4)) := by omega
  rw [h4]
  zify [show 3 ≤ m by omega, show 4 ≤ m by omega, show 5 ≤ 2 * m by omega]
  ring


private lemma part3_inj {m : ℕ} (hm : 4 ≤ m)
    (u₁ w₁ u₂ w₂ : ZMod (m + 1)) (rev₁ rev₂ : Bool)
    (l0₁ l1₁ l0₂ l1₂ : Fin (m + 1)) (s0₁ s1₁ s2₁ s0₂ s1₂ s2₂ : Bool)
    (hv₁ : valid3 m l0₁.val l1₁.val s0₁ s1₁ s2₁)
    (hv₂ : valid3 m l0₂.val l1₂.val s0₂ s1₂ s2₂)
    (hp_eq : mk3 u₁ w₁ l0₁.val l1₁.val s0₁ s1₁ s2₁ rev₁ hv₁.1 hv₁.2.1 hv₁.2.2.1 =
             mk3 u₂ w₂ l0₂.val l1₂.val s0₂ s1₂ s2₂ rev₂ hv₂.1 hv₂.2.1 hv₂.2.2.1)
    (hb_eq : u₁ - 1 = u₂ - 1) :
    ((u₁, w₁, rev₁), (l0₁, l1₁, s0₁, s1₁, s2₁)) =
    ((u₂, w₂, rev₂), (l0₂, l1₂, s0₂, s1₂, s2₂)) := by
  have hm2 : 2 ≤ m := by omega
  have hu : u₁ = u₂ := by linear_combination hb_eq
  subst hu
  have hbr : ∀ t < m + 1,
      (t = l0₁.val - 1 ∨ t = l0₁.val + l1₁.val - 1 ∨ t = m) ↔
      (t = l0₂.val - 1 ∨ t = l0₂.val + l1₂.val - 1 ∨ t = m) := by
    intro t ht
    have h1 := mk3_isKept_iff hm u₁ w₁ l0₁.val l1₁.val s0₁ s1₁ s2₁ rev₁ hv₁ (u₁ + (t : ZMod (m + 1)))
    have h2 := mk3_isKept_iff hm u₁ w₂ l0₂.val l1₂.val s0₂ s1₂ s2₂ rev₂ hv₂ (u₁ + (t : ZMod (m + 1)))
    rw [hp_eq] at h1
    rw [zmod_add_nat_val u₁ t ht] at h1 h2
    have hiff := h1.symm.trans h2
    have hnot := not_congr hiff
    push Not at hnot
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> (have := hnot.mp (by omega); omega),
           fun h => by rcases h with rfl | rfl | rfl <;> (have := hnot.mpr (by omega); omega)⟩
  have hl0_eq : l0₁ = l0₂ := by
    have h1l0 := hv₁.1; have h1l1 := hv₁.2.1; have h101 := hv₁.2.2.1
    have h2l0 := hv₂.1; have h2l1 := hv₂.2.1; have h201 := hv₂.2.2.1
    have ha := (hbr (l0₁.val - 1) (by omega)).mp (Or.inl rfl)
    have hb := (hbr (l0₂.val - 1) (by omega)).mpr (Or.inl rfl)
    exact Fin.ext (by omega)
  subst hl0_eq
  have hl1_eq : l1₁ = l1₂ := by
    have h1l0 := hv₁.1; have h1l1 := hv₁.2.1; have h101 := hv₁.2.2.1
    have h2l0 := hv₂.1; have h2l1 := hv₂.2.1; have h201 := hv₂.2.2.1
    have ha := (hbr (l0₁.val + l1₁.val - 1) (by omega)).mp (Or.inr (Or.inl rfl))
    have hb := (hbr (l0₁.val + l1₂.val - 1) (by omega)).mpr (Or.inr (Or.inl rfl))
    exact Fin.ext (by omega)
  subst hl1_eq
  have hrev_char : ∀ (w : ZMod (m + 1)) (s0 s1 s2 rev : Bool)
      (hv : valid3 m l0₁.val l1₁.val s0 s1 s2),
      (∃ s < l0₁.val, ∃ t < l1₁.val,
        mk3 u₁ w l0₁.val l1₁.val s0 s1 s2 rev hv.1 hv.2.1 hv.2.2.1 (u₁ + ((l0₁.val + t : ℕ) : ZMod (m + 1))) =
        mk3 u₁ w l0₁.val l1₁.val s0 s1 s2 rev hv.1 hv.2.1 hv.2.2.1 (u₁ + (s : ZMod (m + 1))) + 1) ↔
      rev = false := by
    intro w s0 s1 s2 rev hv
    have hl₀ := hv.1; have hl₁ := hv.2.1; have hl01 := hv.2.2.1
    cases rev
    · simp only [iff_true]
      let a0 : ℕ := if s0 then l0₁.val - 1 else 0
      let b0 : ℕ := if s1 then 0 else l1₁.val - 1
      have ha0_lt : a0 < l0₁.val := by dsimp only [a0]; cases s0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hb0_lt : b0 < l1₁.val := by dsimp only [b0]; cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      refine ⟨a0, ha0_lt, b0, hb0_lt, ?_⟩
      unfold mk3; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0 s1 s2 hl₀ hl₁ hl01 (l0₁.val + b0) (by omega),
        mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0 s1 s2 hl₀ hl₁ hl01 a0 (by omega),
        if_pos ha0_lt, if_neg (by omega : ¬ l0₁.val + b0 < l0₁.val), if_pos (by omega : l0₁.val + b0 < l0₁.val + l1₁.val)]
      have hcast : (l0₁.val : ZMod (m + 1)) = ((l0₁.val - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l0₁.val = l0₁.val - 1 + 1 by omega]
        push_cast; ring
      dsimp only [a0, b0]
      cases s0 <;> cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero, Nat.sub_zero]
      · rw [show 2 * l0₁.val + l1₁.val - 1 - (l0₁.val + (l1₁.val - 1)) = l0₁.val by omega]
        linear_combination hcast
      · linear_combination hcast
      · rw [show 2 * l0₁.val + l1₁.val - 1 - (l0₁.val + (l1₁.val - 1)) = l0₁.val by omega]
        linear_combination hcast
      · linear_combination hcast
    · simp only [Bool.true_eq_false, iff_false]
      rintro ⟨s, hs, t, ht, heq⟩
      unfold mk3 at heq; simp only [↓reduceIte, Equiv.trans_apply, Equiv.neg_apply] at heq
      rw [mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0 s1 s2 hl₀ hl₁ hl01 (l0₁.val + t) (by omega),
        mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0 s1 s2 hl₀ hl₁ hl01 s (by omega),
        if_pos hs, if_neg (by omega : ¬ l0₁.val + t < l0₁.val), if_pos (by omega)] at heq
      set a : ℕ := if s0 then s else l0₁.val - 1 - s
      set b : ℕ := if s1 then l0₁.val + t else 2 * l0₁.val + l1₁.val - 1 - (l0₁.val + t)
      have ha_lt : a < l0₁.val := by dsimp only [a]; cases s0 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hb_ge : l0₁.val ≤ b := by dsimp only [b]; cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hb_lt : b < l0₁.val + l1₁.val := by dsimp only [b]; cases s1 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      have hab : -(w + (b : ZMod (m + 1))) = -(w + (a : ZMod (m + 1))) + 1 := by
        dsimp only [a, b]; cases s0 <;> cases s1 <;> simpa only [Bool.false_eq_true, ↓reduceIte] using heq
      have hzero : ((b - a + 1 : ℕ) : ZMod (m + 1)) = 0 := by
        have hsub : ((b - a : ℕ) : ZMod (m + 1)) = (b : ZMod (m + 1)) - (a : ZMod (m + 1)) :=
          Nat.cast_sub (by omega)
        push_cast; linear_combination hsub - hab
      have hdvd := (ZMod.natCast_eq_zero_iff (b - a + 1) (m + 1)).mp hzero
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  have hrev : rev₁ = rev₂ := by
    have h1 := hrev_char w₁ s0₁ s1₁ s2₁ rev₁ hv₁
    have h2 := hrev_char w₂ s0₂ s1₂ s2₂ rev₂ hv₂
    rw [hp_eq] at h1
    have hiff := h1.symm.trans h2
    cases rev₁ <;> cases rev₂ <;> simp at hiff ⊢
  subst hrev
  have hfwd_eq : mk3Fwd u₁ w₁ l0₁.val l1₁.val s0₁ s1₁ s2₁ hv₁.1 hv₁.2.1 hv₁.2.2.1 =
      mk3Fwd u₁ w₂ l0₁.val l1₁.val s0₂ s1₂ s2₂ hv₂.1 hv₂.2.1 hv₂.2.2.1 := by
    unfold mk3 at hp_eq
    cases rev₁
    · simpa using hp_eq
    · simp only [↓reduceIte] at hp_eq
      ext x
      have := congr_arg (fun q : Equiv.Perm (ZMod (m + 1)) => -(q x)) hp_eq
      simpa using this
  have hs0_eq : s0₁ = s0₂ := by
    by_cases h1 : l0₁.val = 1
    · rw [hv₁.2.2.2.1 h1, hv₂.2.2.2.1 h1]
    · have hchar : ∀ (w : ZMod (m + 1)) (s0 s1 s2 : Bool) (hv : valid3 m l0₁.val l1₁.val s0 s1 s2),
          isFwd (mk3Fwd u₁ w l0₁.val l1₁.val s0 s1 s2 hv.1 hv.2.1 hv.2.2.1) u₁ ↔ s0 = true := by
        intro w s0 s1 s2 hv
        have hl₀ := hv.1; have hl₁ := hv.2.1; have hl01 := hv.2.2.1
        unfold isFwd
        have h0 := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0 s1 s2 hl₀ hl₁ hl01 0 (by omega)
        have h1' := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0 s1 s2 hl₀ hl₁ hl01 1 (by omega)
        simp only [Nat.cast_zero, add_zero, Nat.cast_one] at h0 h1'
        rw [h0, h1', if_pos (by omega : 0 < l0₁.val), if_pos (by omega : 1 < l0₁.val)]
        cases s0
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero, iff_false]
          intro heq
          have : ((l0₁.val - 1 : ℕ) : ZMod (m + 1)) = ((l0₁.val - 1 - 1 : ℕ) : ZMod (m + 1)) + 1 := by
            conv_lhs => rw [show l0₁.val - 1 = l0₁.val - 1 - 1 + 1 by omega]
            push_cast; ring
          exact two_ne_zero_zmod hm2 (by linear_combination -heq - this)
        · simp
      have hc1 := hchar w₁ s0₁ s1₁ s2₁ hv₁
      have hc2 := hchar w₂ s0₂ s1₂ s2₂ hv₂
      rw [hfwd_eq] at hc1
      have hiff := hc1.symm.trans hc2
      cases s0₁ <;> cases s0₂ <;> simp at hiff ⊢
  subst hs0_eq
  have hs1_eq : s1₁ = s1₂ := by
    by_cases h1 : l1₁.val = 1
    · rw [hv₁.2.2.2.2.1 h1, hv₂.2.2.2.2.1 h1]
    · have hchar : ∀ (w : ZMod (m + 1)) (s1 s2 : Bool) (hv : valid3 m l0₁.val l1₁.val s0₁ s1 s2),
          isFwd (mk3Fwd u₁ w l0₁.val l1₁.val s0₁ s1 s2 hv.1 hv.2.1 hv.2.2.1) (u₁ + (l0₁.val : ZMod (m + 1))) ↔ s1 = true := by
        intro w s1 s2 hv
        have hl₀ := hv.1; have hl₁ := hv.2.1; have hl01 := hv.2.2.1
        unfold isFwd
        have hadd : u₁ + (l0₁.val : ZMod (m + 1)) + 1 = u₁ + ((l0₁.val + 1 : ℕ) : ZMod (m + 1)) := by
          push_cast; ring
        have h0 := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0₁ s1 s2 hl₀ hl₁ hl01 l0₁.val (by omega)
        have h1' := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0₁ s1 s2 hl₀ hl₁ hl01 (l0₁.val + 1) (by omega)
        rw [hadd, h0, h1',
          if_neg (by omega : ¬ l0₁.val + 1 < l0₁.val), if_pos (by omega : l0₁.val + 1 < l0₁.val + l1₁.val),
          if_neg (by omega : ¬ l0₁.val < l0₁.val), if_pos (by omega : l0₁.val < l0₁.val + l1₁.val)]
        cases s1
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
          intro heq
          have : ((2 * l0₁.val + l1₁.val - 1 - l0₁.val : ℕ) : ZMod (m + 1)) =
              ((2 * l0₁.val + l1₁.val - 1 - (l0₁.val + 1) : ℕ) : ZMod (m + 1)) + 1 := by
            conv_lhs => rw [show 2 * l0₁.val + l1₁.val - 1 - l0₁.val =
                2 * l0₁.val + l1₁.val - 1 - (l0₁.val + 1) + 1 by omega]
            push_cast; ring
          exact two_ne_zero_zmod hm2 (by linear_combination -heq - this)
        · simp only [↓reduceIte, iff_true]; push_cast; ring
      have hc1 := hchar w₁ s1₁ s2₁ hv₁
      have hc2 := hchar w₂ s1₂ s2₂ hv₂
      rw [hfwd_eq] at hc1
      have hiff := hc1.symm.trans hc2
      cases s1₁ <;> cases s1₂ <;> simp at hiff ⊢
  subst hs1_eq
  have hs2_eq : s2₁ = s2₂ := by
    by_cases h1 : m + 1 - l0₁.val - l1₁.val = 1
    · rw [hv₁.2.2.2.2.2.1 h1, hv₂.2.2.2.2.2.1 h1]
    · have hchar : ∀ (w : ZMod (m + 1)) (s2 : Bool) (hv : valid3 m l0₁.val l1₁.val s0₁ s1₁ s2),
          isFwd (mk3Fwd u₁ w l0₁.val l1₁.val s0₁ s1₁ s2 hv.1 hv.2.1 hv.2.2.1)
            (u₁ + ((l0₁.val + l1₁.val : ℕ) : ZMod (m + 1))) ↔ s2 = true := by
        intro w s2 hv
        have hl₀ := hv.1; have hl₁ := hv.2.1; have hl01 := hv.2.2.1
        unfold isFwd
        have hadd : u₁ + ((l0₁.val + l1₁.val : ℕ) : ZMod (m + 1)) + 1 =
            u₁ + ((l0₁.val + l1₁.val + 1 : ℕ) : ZMod (m + 1)) := by
          push_cast; ring
        have h0 := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0₁ s1₁ s2 hl₀ hl₁ hl01 (l0₁.val + l1₁.val) (by omega)
        have h1' := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0₁ s1₁ s2 hl₀ hl₁ hl01 (l0₁.val + l1₁.val + 1) (by omega)
        rw [hadd, h0, h1',
          if_neg (by omega : ¬ l0₁.val + l1₁.val + 1 < l0₁.val),
          if_neg (by omega : ¬ l0₁.val + l1₁.val + 1 < l0₁.val + l1₁.val),
          if_neg (by omega : ¬ l0₁.val + l1₁.val < l0₁.val),
          if_neg (by omega : ¬ l0₁.val + l1₁.val < l0₁.val + l1₁.val)]
        cases s2
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
          intro heq
          have : ((l0₁.val + l1₁.val + m - (l0₁.val + l1₁.val) : ℕ) : ZMod (m + 1)) =
              ((l0₁.val + l1₁.val + m - (l0₁.val + l1₁.val + 1) : ℕ) : ZMod (m + 1)) + 1 := by
            conv_lhs => rw [show l0₁.val + l1₁.val + m - (l0₁.val + l1₁.val) =
                l0₁.val + l1₁.val + m - (l0₁.val + l1₁.val + 1) + 1 by omega]
            push_cast; ring
          exact two_ne_zero_zmod hm2 (by linear_combination -heq - this)
        · simp only [↓reduceIte, iff_true]; push_cast; ring
      have hc1 := hchar w₁ s2₁ hv₁
      have hc2 := hchar w₂ s2₂ hv₂
      rw [hfwd_eq] at hc1
      have hiff := hc1.symm.trans hc2
      cases s2₁ <;> cases s2₂ <;> simp at hiff ⊢
  subst hs2_eq
  have hw_eq : w₁ = w₂ := by
    have h0 := congr_arg (fun q : Equiv.Perm (ZMod (m + 1)) => q u₁) hfwd_eq
    have hev : ∀ w : ZMod (m + 1),
        mk3Fwd u₁ w l0₁.val l1₁.val s0₁ s1₁ s2₁ hv₁.1 hv₁.2.1 hv₁.2.2.1 u₁ =
        if s0₁ then w else w + ((l0₁.val - 1 : ℕ) : ZMod (m + 1)) := by
      intro w
      have := mk3Fwd_apply_val u₁ w l0₁.val l1₁.val s0₁ s1₁ s2₁ hv₁.1 hv₁.2.1 hv₁.2.2.1 0 (by omega)
      simp only [Nat.cast_zero, add_zero, if_pos (by have := hv₁.1; omega : 0 < l0₁.val),
        Nat.sub_zero] at this
      exact this
    rw [hev w₁, hev w₂] at h0
    cases s0₁
    · simp only [Bool.false_eq_true, ↓reduceIte] at h0; linear_combination h0
    · simpa using h0
  subst hw_eq
  rfl

private lemma part3_from_arcs {m : ℕ} (u w : ZMod (m + 1)) (l₀ l₁ : ℕ)
    (hl0_pos : 1 ≤ l₀) (hl1_pos : 1 ≤ l₁) (hl01_le : l₀ + l₁ ≤ m)
    (q : Equiv.Perm (ZMod (m + 1)))
    (hq_b1 : ¬ isKept q (u + ((l₀ - 1 : ℕ) : ZMod (m + 1))))
    (hq_b2 : ¬ isKept q (u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1))))
    (hq_b0 : ¬ isKept q (u + (m : ZMod (m + 1))))
    (s₀ s₁ s₂ : Bool)
    (hs0_1 : l₀ = 1 → s₀ = false) (hs1_1 : l₁ = 1 → s₁ = false)
    (hs2_1 : m + 1 - l₀ - l₁ = 1 → s₂ = false)
    (hA0 : ∀ t < l₀, q (u + (t : ZMod (m + 1))) =
      if s₀ then w + (t : ZMod (m + 1)) else w + ((l₀ - 1 - t : ℕ) : ZMod (m + 1)))
    (hA1 : ∀ j < l₁, q (u + ((l₀ + j : ℕ) : ZMod (m + 1))) =
      if s₁ then w + ((l₀ + j : ℕ) : ZMod (m + 1)) else w + ((l₀ + l₁ - 1 - j : ℕ) : ZMod (m + 1)))
    (hA2 : ∀ j < m + 1 - l₀ - l₁, q (u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1))) =
      if s₂ then w + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) else w + ((m - j : ℕ) : ZMod (m + 1))) :
    ∃ hv : valid3 m l₀ l₁ s₀ s₁ s₂,
      mk3Fwd u w l₀ l₁ s₀ s₁ s₂ hv.1 hv.2.1 hv.2.2.1 = q := by
  set l₂ := m + 1 - l₀ - l₁
  have hv : valid3 m l₀ l₁ s₀ s₁ s₂ := by
    refine ⟨hl0_pos, hl1_pos, hl01_le, hs0_1, hs1_1, hs2_1, ?_, ?_, ?_⟩
    · rintro ⟨ha, hb⟩
      apply hq_b1; left; unfold isFwd
      have hadd : u + ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 = u + ((l₀ + 0 : ℕ) : ZMod (m + 1)) := by
        have : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
          conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
          push_cast; ring
        simp only [add_zero]; linear_combination -this
      rw [hadd, hA0 (l₀ - 1) (by omega), hA1 0 (by omega)]
      have h1' : (if s₀ then w + ((l₀ - 1 : ℕ) : ZMod (m + 1)) else w + ((l₀ - 1 - (l₀ - 1) : ℕ) : ZMod (m + 1))) =
          w + ((l₀ - 1 : ℕ) : ZMod (m + 1)) := by
        rcases ha with rfl | h1
        · simp
        · simp [h1]
      have h2' : (if s₁ then w + ((l₀ + 0 : ℕ) : ZMod (m + 1)) else w + ((l₀ + l₁ - 1 - 0 : ℕ) : ZMod (m + 1))) =
          w + (l₀ : ZMod (m + 1)) := by
        rcases hb with rfl | h1
        · simp
        · simp [h1]
      rw [h1', h2']
      have : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
        push_cast; ring
      linear_combination this
    · rintro ⟨ha, hb⟩
      apply hq_b2; left; unfold isFwd
      have hadd : u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1 = u + ((l₀ + l₁ + 0 : ℕ) : ZMod (m + 1)) := by
        have : ((l₀ + l₁ : ℕ) : ZMod (m + 1)) = ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
          conv_lhs => rw [show l₀ + l₁ = l₀ + l₁ - 1 + 1 by omega]
          push_cast; ring
        simp only [add_zero]; linear_combination -this
      have hrew : u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) = u + ((l₀ + (l₁ - 1) : ℕ) : ZMod (m + 1)) := by
        congr 2; omega
      rw [hadd, hrew, hA1 (l₁ - 1) (by omega), hA2 0 (by omega)]
      have h1' : (if s₁ then w + ((l₀ + (l₁ - 1) : ℕ) : ZMod (m + 1)) else w + ((l₀ + l₁ - 1 - (l₁ - 1) : ℕ) : ZMod (m + 1))) =
          w + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) := by
        rcases ha with rfl | h1
        · simp only [↓reduceIte]; congr 2; omega
        · simp [h1]
      have h2' : (if s₂ then w + ((l₀ + l₁ + 0 : ℕ) : ZMod (m + 1)) else w + ((m - 0 : ℕ) : ZMod (m + 1))) =
          w + ((l₀ + l₁ : ℕ) : ZMod (m + 1)) := by
        rcases hb with rfl | h1
        · simp
        · have hm_eq : m = l₀ + l₁ := by omega
          simp [hm_eq]
      rw [h1', h2']
      have : ((l₀ + l₁ : ℕ) : ZMod (m + 1)) = ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ + l₁ = l₀ + l₁ - 1 + 1 by omega]
        push_cast; ring
      linear_combination this
    · rintro ⟨ha, hb⟩
      apply hq_b0; left; unfold isFwd
      have hadd : u + (m : ZMod (m + 1)) + 1 = u + ((0 : ℕ) : ZMod (m + 1)) := by
        have h0 : (m : ZMod (m + 1)) + 1 = 0 := by
          have := ZMod.natCast_self (m + 1); push_cast at this; exact this
        linear_combination h0
      have hrew : u + (m : ZMod (m + 1)) = u + ((l₀ + l₁ + (l₂ - 1) : ℕ) : ZMod (m + 1)) := by
        congr 2; omega
      rw [hadd, hrew, hA2 (l₂ - 1) (by omega), hA0 0 (by omega)]
      have h1' : (if s₂ then w + ((l₀ + l₁ + (l₂ - 1) : ℕ) : ZMod (m + 1)) else w + ((m - (l₂ - 1) : ℕ) : ZMod (m + 1))) =
          w + (m : ZMod (m + 1)) := by
        rcases ha with rfl | h1
        · simp only [↓reduceIte]; congr 2; omega
        · have hl2_eq : l₂ = 1 := h1
          rw [hs2_1 h1]
          simp [hl2_eq]
      have h2' : (if s₀ then w + ((0 : ℕ) : ZMod (m + 1)) else w + ((l₀ - 1 - 0 : ℕ) : ZMod (m + 1))) = w := by
        rcases hb with rfl | h1
        · simp
        · simp [h1]
      rw [h1', h2']
      have h0 : (m : ZMod (m + 1)) + 1 = 0 := by
        have := ZMod.natCast_self (m + 1); push_cast at this; exact this
      linear_combination -h0
  refine ⟨hv, ?_⟩
  ext x
  set t := (x - u).val
  have htlt : t < m + 1 := ZMod.val_lt _
  have hx : x = u + (t : ZMod (m + 1)) := (zmod_eq_add_val u x).symm
  rw [hx, mk3Fwd_apply_val u w l₀ l₁ s₀ s₁ s₂ hl0_pos hl1_pos hl01_le t htlt]
  by_cases h1 : t < l₀
  · rw [if_pos h1, hA0 t h1]
  · rw [if_neg h1]
    by_cases h2 : t < l₀ + l₁
    · rw [if_pos h2]
      have hrew : u + (t : ZMod (m + 1)) = u + ((l₀ + (t - l₀) : ℕ) : ZMod (m + 1)) := by
        congr 2; omega
      rw [hrew, hA1 (t - l₀) (by omega)]
      cases s₁
      · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
      · simp only [↓reduceIte]; congr 2; omega
    · rw [if_neg h2]
      have hrew : u + (t : ZMod (m + 1)) = u + ((l₀ + l₁ + (t - l₀ - l₁) : ℕ) : ZMod (m + 1)) := by
        congr 2; omega
      rw [hrew, hA2 (t - l₀ - l₁) (by omega)]
      cases s₂
      · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
      · simp only [↓reduceIte]; congr 2; omega

private lemma part3_surj {m : ℕ} (hm : 4 ≤ m) (p : Equiv.Perm (ZMod (m + 1))) (b₀ : ZMod (m + 1))
    (hp_kept : keptZ p = m - 2) (hb0_not : ¬ isKept p b₀) :
    ∃ (u w : ZMod (m + 1)) (rev : Bool) (l₀ l₁ : Fin (m + 1)) (s₀ s₁ s₂ : Bool)
      (hv : valid3 m l₀.val l₁.val s₀ s₁ s₂),
      mk3 u w l₀.val l₁.val s₀ s₁ s₂ rev hv.1 hv.2.1 hv.2.2.1 = p ∧ u - 1 = b₀ := by
  let B : Finset (ZMod (m + 1)) := Finset.univ.filter (fun i => ¬ isKept p i)
  have hB_card : B.card = 3 := by
    have hadd : (Finset.univ.filter (fun i : ZMod (m + 1) => isKept p i)).card +
        (Finset.univ.filter (fun i : ZMod (m + 1) => ¬ isKept p i)).card =
        (Finset.univ : Finset (ZMod (m + 1))).card :=
      Finset.card_filter_add_card_filter_not _
    unfold keptZ at hp_kept
    rw [hp_kept, Finset.card_univ, ZMod.card] at hadd
    dsimp only [B]; omega
  have hb0_mem : b₀ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb0_not⟩
  have herase_card : (B.erase b₀).card = 2 := by
    rw [Finset.card_erase_of_mem hb0_mem, hB_card]
  obtain ⟨c₁, c₂, hcne, hBeq'⟩ := Finset.card_eq_two.mp herase_card
  have hc1_mem : c₁ ∈ B.erase b₀ := by rw [hBeq']; simp
  have hc2_mem : c₂ ∈ B.erase b₀ := by rw [hBeq']; simp
  have hc1_ne0 : c₁ ≠ b₀ := Finset.ne_of_mem_erase hc1_mem
  have hc2_ne0 : c₂ ≠ b₀ := Finset.ne_of_mem_erase hc2_mem
  have hval_ne : (c₁ - b₀).val ≠ (c₂ - b₀).val := by
    intro h
    have h' : c₁ - b₀ = c₂ - b₀ := ZMod.val_injective _ h
    exact hcne (by linear_combination h')
  let b₁ : ZMod (m + 1) := if (c₁ - b₀).val < (c₂ - b₀).val then c₁ else c₂
  let b₂ : ZMod (m + 1) := if (c₁ - b₀).val < (c₂ - b₀).val then c₂ else c₁
  have hb12_lt : (b₁ - b₀).val < (b₂ - b₀).val := by
    dsimp only [b₁, b₂]; split_ifs <;> omega
  have hb1_ne0 : b₁ ≠ b₀ := by dsimp only [b₁]; split_ifs <;> assumption
  have hb1_not : ¬ isKept p b₁ := by
    have hm1 : b₁ ∈ B := by
      dsimp only [b₁]; split_ifs
      · exact Finset.mem_of_mem_erase hc1_mem
      · exact Finset.mem_of_mem_erase hc2_mem
    exact (Finset.mem_filter.mp hm1).2
  have hb2_not : ¬ isKept p b₂ := by
    have hm2 : b₂ ∈ B := by
      dsimp only [b₂]; split_ifs
      · exact Finset.mem_of_mem_erase hc2_mem
      · exact Finset.mem_of_mem_erase hc1_mem
    exact (Finset.mem_filter.mp hm2).2
  have hkept_other : ∀ x : ZMod (m + 1), x ≠ b₀ → x ≠ b₁ → x ≠ b₂ → isKept p x := by
    intro x hx0 hx1 hx2
    by_contra hnot
    have hmem : x ∈ B.erase b₀ := Finset.mem_erase.mpr ⟨hx0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩⟩
    rw [hBeq'] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    dsimp only [b₁, b₂] at hx1 hx2
    split_ifs at hx1 hx2 <;> rcases hmem with rfl | rfl <;> contradiction
  let u : ZMod (m + 1) := b₀ + 1
  let l₀ : ℕ := (b₁ - b₀).val
  let l₁ : ℕ := (b₂ - b₀).val - l₀
  let l₂ : ℕ := m + 1 - l₀ - l₁
  have hl0_pos : 1 ≤ l₀ := by
    have hne0 : b₁ - b₀ ≠ 0 := sub_ne_zero.mpr hb1_ne0
    have : l₀ ≠ 0 := fun h => hne0 (by rw [← ZMod.natCast_zmod_val (b₁ - b₀)]; change ((l₀ : ℕ) : ZMod (m + 1)) = 0; rw [h]; simp)
    omega
  have hl1_pos : 1 ≤ l₁ := by dsimp only [l₀, l₁]; omega
  have hl01_le : l₀ + l₁ ≤ m := by
    have := ZMod.val_lt (b₂ - b₀)
    dsimp only [l₀, l₁]; omega
  have hl2_pos : 1 ≤ l₂ := by dsimp only [l₂]; omega
  have hb1_val : b₁ = u + ((l₀ - 1 : ℕ) : ZMod (m + 1)) := by
    have h1 : (l₀ : ZMod (m + 1)) = b₁ - b₀ := ZMod.natCast_zmod_val _
    have h2 : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
      conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
      push_cast; ring
    dsimp only [u]; linear_combination -h1 + h2
  have hb2_val : b₂ = u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) := by
    have h1 : ((l₀ + l₁ : ℕ) : ZMod (m + 1)) = b₂ - b₀ := by
      rw [show l₀ + l₁ = (b₂ - b₀).val by omega, ZMod.natCast_zmod_val]
    have h2 : ((l₀ + l₁ : ℕ) : ZMod (m + 1)) = ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
      conv_lhs => rw [show l₀ + l₁ = l₀ + l₁ - 1 + 1 by omega]
      push_cast; ring
    dsimp only [u]; linear_combination -h1 + h2
  have hb0_val : b₀ = u + (m : ZMod (m + 1)) := by
    have h0 : (m : ZMod (m + 1)) + 1 = 0 := by
      have := ZMod.natCast_self (m + 1); push_cast at this; exact this
    dsimp only [u]; linear_combination -h0
  have hkept_t : ∀ t < m + 1, t ≠ l₀ - 1 → t ≠ l₀ + l₁ - 1 → t ≠ m →
      isKept p (u + (t : ZMod (m + 1))) := by
    intro t ht h1 h2 h3
    apply hkept_other
    · intro heq; rw [hb0_val] at heq
      have hv := congr_arg (fun z : ZMod (m + 1) => (z - u).val) heq
      rw [zmod_add_nat_val u t ht, zmod_add_nat_val u m (by omega)] at hv; omega
    · intro heq; rw [hb1_val] at heq
      have hv := congr_arg (fun z : ZMod (m + 1) => (z - u).val) heq
      rw [zmod_add_nat_val u t ht, zmod_add_nat_val u (l₀ - 1) (by omega)] at hv; omega
    · intro heq; rw [hb2_val] at heq
      have hv := congr_arg (fun z : ZMod (m + 1) => (z - u).val) heq
      rw [zmod_add_nat_val u t ht, zmod_add_nat_val u (l₀ + l₁ - 1) (by omega)] at hv; omega
  have get_arc : ∀ (base : ZMod (m + 1)) (len : ℕ), 1 ≤ len →
      (∀ j < len - 1, isKept p (base + (j : ZMod (m + 1)))) →
      ∃ (w : ZMod (m + 1)) (s : Bool), (len = 1 → s = false) ∧
        ∀ j < len, p (base + (j : ZMod (m + 1))) =
          if s then w + (j : ZMod (m + 1)) else w + ((len - 1 - j : ℕ) : ZMod (m + 1)) := by
    intro base len hlen hk
    by_cases h1 : len = 1
    · subst h1
      refine ⟨p base, false, fun _ => rfl, ?_⟩
      intro j hj; have hj0 : j = 0 := by omega
      subst hj0; simp
    · rcases run_dir (by omega) p base len hk with hf | hb
      · refine ⟨p base, true, fun h => absurd h h1, ?_⟩
        intro j hj; simp [hf j hj]
      · refine ⟨p base - ((len - 1 : ℕ) : ZMod (m + 1)), false, fun h => absurd h h1, ?_⟩
        intro j hj
        simp only [Bool.false_eq_true, ↓reduceIte, hb j hj]
        have : ((len - 1 : ℕ) : ZMod (m + 1)) = ((len - 1 - j : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
          rw [← Nat.cast_add, show len - 1 - j + j = len - 1 by omega]
        linear_combination this
  obtain ⟨w₀, s₀, hs0_1, hA0⟩ := get_arc u l₀ hl0_pos (fun j hj => hkept_t j (by omega) (by omega) (by omega) (by omega))
  obtain ⟨w₁, s₁, hs1_1, hA1⟩ := get_arc (u + (l₀ : ZMod (m + 1))) l₁ hl1_pos (fun j hj => by
    have hadd : u + (l₀ : ZMod (m + 1)) + (j : ZMod (m + 1)) = u + ((l₀ + j : ℕ) : ZMod (m + 1)) := by
      push_cast; ring
    rw [hadd]; exact hkept_t (l₀ + j) (by omega) (by omega) (by omega) (by omega))
  obtain ⟨w₂, s₂, hs2_1, hA2⟩ := get_arc (u + ((l₀ + l₁ : ℕ) : ZMod (m + 1))) l₂ hl2_pos (fun j hj => by
    have hadd : u + ((l₀ + l₁ : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) =
        u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) := by push_cast; ring
    rw [hadd]; exact hkept_t (l₀ + l₁ + j) (by omega) (by omega) (by omega) (by omega))
  have pre0 : ∀ r < l₀, ∃ t < l₀, p (u + (t : ZMod (m + 1))) = w₀ + (r : ZMod (m + 1)) := by
    intro r hr
    let t : ℕ := if s₀ then r else l₀ - 1 - r
    have ht : t < l₀ := by dsimp only [t]; cases s₀ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ⟨t, ht, ?_⟩
    rw [hA0 t ht]
    dsimp only [t]; cases s₀
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
    · simp
  have pre1 : ∀ r < l₁, ∃ j < l₁, p (u + ((l₀ + j : ℕ) : ZMod (m + 1))) = w₁ + (r : ZMod (m + 1)) := by
    intro r hr
    let j : ℕ := if s₁ then r else l₁ - 1 - r
    have hj : j < l₁ := by dsimp only [j]; cases s₁ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ⟨j, hj, ?_⟩
    have hadd : u + ((l₀ + j : ℕ) : ZMod (m + 1)) = u + (l₀ : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
      push_cast; ring
    rw [hadd, hA1 j hj]
    dsimp only [j]; cases s₁
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
    · simp
  have pre2 : ∀ r < l₂, ∃ j < l₂, p (u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1))) = w₂ + (r : ZMod (m + 1)) := by
    intro r hr
    let j : ℕ := if s₂ then r else l₂ - 1 - r
    have hj : j < l₂ := by dsimp only [j]; cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    refine ⟨j, hj, ?_⟩
    have hadd : u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) = u + ((l₀ + l₁ : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
      push_cast; ring
    rw [hadd, hA2 j hj]
    dsimp only [j]; cases s₂
    · simp only [Bool.false_eq_true, ↓reduceIte]; congr 2; omega
    · simp
  have hdisj_u : ∀ a < m + 1, ∀ b < m + 1, a ≠ b →
      p (u + (a : ZMod (m + 1))) ≠ p (u + (b : ZMod (m + 1))) := by
    intro a ha b hb hne heq
    have hinj := p.injective heq
    have hv := congr_arg (fun z : ZMod (m + 1) => (z - u).val) hinj
    rw [zmod_add_nat_val u a ha, zmod_add_nat_val u b hb] at hv
    exact hne hv
  have h01 : ∀ r < l₀, ∀ r' < l₁, w₀ + (r : ZMod (m + 1)) ≠ w₁ + (r' : ZMod (m + 1)) := by
    intro r hr r' hr'
    obtain ⟨t, ht, hqt⟩ := pre0 r hr
    obtain ⟨j, hj, hqj⟩ := pre1 r' hr'
    rw [← hqt, ← hqj]; exact hdisj_u t (by omega) (l₀ + j) (by omega) (by omega)
  have h02 : ∀ r < l₀, ∀ r' < l₂, w₀ + (r : ZMod (m + 1)) ≠ w₂ + (r' : ZMod (m + 1)) := by
    intro r hr r' hr'
    obtain ⟨t, ht, hqt⟩ := pre0 r hr
    obtain ⟨j, hj, hqj⟩ := pre2 r' hr'
    rw [← hqt, ← hqj]; exact hdisj_u t (by omega) (l₀ + l₁ + j) (by omega) (by omega)
  have h12 : ∀ r < l₁, ∀ r' < l₂, w₁ + (r : ZMod (m + 1)) ≠ w₂ + (r' : ZMod (m + 1)) := by
    intro r hr r' hr'
    obtain ⟨j, hj, hqj⟩ := pre1 r hr
    obtain ⟨k, hk, hqk⟩ := pre2 r' hr'
    rw [← hqj, ← hqk]; exact hdisj_u (l₀ + j) (by omega) (l₀ + l₁ + k) (by omega) (by omega)
  have hpb1 : ¬ isKept p (u + ((l₀ - 1 : ℕ) : ZMod (m + 1))) := hb1_val ▸ hb1_not
  have hpb2 : ¬ isKept p (u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1))) := hb2_val ▸ hb2_not
  have hpb0 : ¬ isKept p (u + (m : ZMod (m + 1))) := hb0_val ▸ hb0_not
  have hu_sub : u - 1 = b₀ := by dsimp only [u]; ring
  rcases disjoint_arc_three w₀ w₁ w₂ l₀ l₁ l₂ hl0_pos hl1_pos hl2_pos (by dsimp only [l₂]; omega) h01 h02 h12 with
    ⟨hw1, hw2⟩ | ⟨hw2, hw1⟩
  · have hA1' : ∀ j < l₁, p (u + ((l₀ + j : ℕ) : ZMod (m + 1))) =
        if s₁ then w₀ + ((l₀ + j : ℕ) : ZMod (m + 1)) else w₀ + ((l₀ + l₁ - 1 - j : ℕ) : ZMod (m + 1)) := by
      intro j hj
      have hadd : u + ((l₀ + j : ℕ) : ZMod (m + 1)) = u + (l₀ : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
        push_cast; ring
      rw [hadd, hA1 j hj, hw1]
      cases s₁
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : ((l₀ + l₁ - 1 - j : ℕ) : ZMod (m + 1)) = (l₀ : ZMod (m + 1)) + ((l₁ - 1 - j : ℕ) : ZMod (m + 1)) := by
          rw [← Nat.cast_add, show l₀ + (l₁ - 1 - j) = l₀ + l₁ - 1 - j by omega]
        linear_combination -this
      · simp only [↓reduceIte]; push_cast; ring
    have hA2' : ∀ j < l₂, p (u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1))) =
        if s₂ then w₀ + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) else w₀ + ((m - j : ℕ) : ZMod (m + 1)) := by
      intro j hj
      have hadd : u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) = u + ((l₀ + l₁ : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
        push_cast; ring
      rw [hadd, hA2 j hj, hw2]
      cases s₂
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have : ((m - j : ℕ) : ZMod (m + 1)) = ((l₀ + l₁ : ℕ) : ZMod (m + 1)) + ((l₂ - 1 - j : ℕ) : ZMod (m + 1)) := by
          rw [← Nat.cast_add]; congr 1; dsimp only [l₂]; omega
        linear_combination -this
      · simp only [↓reduceIte]; push_cast; ring
    obtain ⟨hv, hmk⟩ := part3_from_arcs u w₀ l₀ l₁ hl0_pos hl1_pos hl01_le p hpb1 hpb2 hpb0
      s₀ s₁ s₂ hs0_1 hs1_1 hs2_1 hA0 hA1' hA2'
    exact ⟨u, w₀, false, ⟨l₀, by omega⟩, ⟨l₁, by omega⟩, s₀, s₁, s₂, hv, hmk, hu_sub⟩
  · let q' := p.trans (Equiv.neg _)
    let w' := -w₀ - ((l₀ - 1 : ℕ) : ZMod (m + 1))
    let s₀' := if l₀ = 1 then false else !s₀
    let s₁' := if l₁ = 1 then false else !s₁
    let s₂' := if l₂ = 1 then false else !s₂
    have hq'_b1 : ¬ isKept q' (u + ((l₀ - 1 : ℕ) : ZMod (m + 1))) := by
      rw [isKept_trans_neg]; exact hpb1
    have hq'_b2 : ¬ isKept q' (u + ((l₀ + l₁ - 1 : ℕ) : ZMod (m + 1))) := by
      rw [isKept_trans_neg]; exact hpb2
    have hq'_b0 : ¬ isKept q' (u + (m : ZMod (m + 1))) := by
      rw [isKept_trans_neg]; exact hpb0
    have hA0' : ∀ t < l₀, q' (u + (t : ZMod (m + 1))) =
        if s₀' then w' + (t : ZMod (m + 1)) else w' + ((l₀ - 1 - t : ℕ) : ZMod (m + 1)) := by
      intro t ht
      simp only [q', Equiv.trans_apply, Equiv.neg_apply, hA0 t ht]
      by_cases hl : l₀ = 1
      · have ht0 : t = 0 := by omega
        subst ht0; simp [s₀', w', hl, hs0_1 hl]
      · simp only [s₀', hl, ↓reduceIte, w']
        have hcast : ((l₀ - 1 : ℕ) : ZMod (m + 1)) = ((l₀ - 1 - t : ℕ) : ZMod (m + 1)) + (t : ZMod (m + 1)) := by
          rw [← Nat.cast_add, show l₀ - 1 - t + t = l₀ - 1 by omega]
        cases s₀
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]; linear_combination hcast
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]; linear_combination hcast
    have hA1' : ∀ j < l₁, q' (u + ((l₀ + j : ℕ) : ZMod (m + 1))) =
        if s₁' then w' + ((l₀ + j : ℕ) : ZMod (m + 1)) else w' + ((l₀ + l₁ - 1 - j : ℕ) : ZMod (m + 1)) := by
      intro j hj
      have hadd : u + ((l₀ + j : ℕ) : ZMod (m + 1)) = u + (l₀ : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
        push_cast; ring
      simp only [q', Equiv.trans_apply, Equiv.neg_apply, hadd, hA1 j hj, hw1]
      have htot : ((l₀ + l₂ : ℕ) : ZMod (m + 1)) + (l₁ : ZMod (m + 1)) = 0 := by
        rw [← Nat.cast_add, show l₀ + l₂ + l₁ = m + 1 by dsimp only [l₂]; omega, ZMod.natCast_self]
      have hcast0 : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
        push_cast; ring
      by_cases hl : l₁ = 1
      · have hj0 : j = 0 := by omega
        subst hj0
        simp only [s₁', hl, ↓reduceIte, hs1_1 hl, Bool.false_eq_true, Nat.sub_self, Nat.sub_zero,
          Nat.cast_zero, add_zero, w']
        have h1' : (l₁ : ZMod (m + 1)) = 1 := by rw [hl]; simp
        have hl0_eq : ((l₀ + 1 - 1 : ℕ) : ZMod (m + 1)) = (l₀ : ZMod (m + 1)) := by congr 1
        rw [hl0_eq]
        linear_combination -htot + h1' - hcast0
      · simp only [s₁', hl, ↓reduceIte, w']
        have hcast1 : ((l₀ + l₁ - 1 - j : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) =
            ((l₀ - 1 : ℕ) : ZMod (m + 1)) + (l₁ : ZMod (m + 1)) := by
          rw [← Nat.cast_add, ← Nat.cast_add]; congr 1; omega
        have hcast2 : ((l₁ - 1 - j : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) + 1 = (l₁ : ZMod (m + 1)) := by
          have : (l₁ - 1 - j) + j + 1 = l₁ := by omega
          have hc : (((l₁ - 1 - j) + j + 1 : ℕ) : ZMod (m + 1)) = (l₁ : ZMod (m + 1)) := by rw [this]
          push_cast at hc; exact hc
        cases s₁
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          push_cast at htot ⊢
          linear_combination -htot - hcast2 - hcast0
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          linear_combination -htot - hcast1
    have hA2' : ∀ j < l₂, q' (u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1))) =
        if s₂' then w' + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) else w' + ((m - j : ℕ) : ZMod (m + 1)) := by
      intro j hj
      have hadd : u + ((l₀ + l₁ + j : ℕ) : ZMod (m + 1)) = u + ((l₀ + l₁ : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) := by
        push_cast; ring
      simp only [q', Equiv.trans_apply, Equiv.neg_apply, hadd, hA2 j hj, hw2]
      have htot : ((l₀ + l₁ + l₂ : ℕ) : ZMod (m + 1)) = 0 := by
        rw [show l₀ + l₁ + l₂ = m + 1 by dsimp only [l₂]; omega, ZMod.natCast_self]
      have hm1 : (m : ZMod (m + 1)) + 1 = 0 := by
        have := ZMod.natCast_self (m + 1); push_cast at this; exact this
      have hcast0 : (l₀ : ZMod (m + 1)) = ((l₀ - 1 : ℕ) : ZMod (m + 1)) + 1 := by
        conv_lhs => rw [show l₀ = l₀ - 1 + 1 by omega]
        push_cast; ring
      by_cases hl : l₂ = 1
      · have hj0 : j = 0 := by omega
        subst hj0
        simp only [s₂', hl, ↓reduceIte, hs2_1 hl, Bool.false_eq_true, Nat.sub_self, Nat.sub_zero,
          Nat.cast_zero, add_zero, w']
        linear_combination -hm1 - hcast0
      · simp only [s₂', hl, ↓reduceIte, w']
        have hcast1 : ((m - j : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) = (m : ZMod (m + 1)) := by
          rw [← Nat.cast_add, show m - j + j = m by omega]
        have hcast2 : ((l₂ - 1 - j : ℕ) : ZMod (m + 1)) + (j : ZMod (m + 1)) + 1 = (l₂ : ZMod (m + 1)) := by
          have : (l₂ - 1 - j) + j + 1 = l₂ := by omega
          have hc : (((l₂ - 1 - j) + j + 1 : ℕ) : ZMod (m + 1)) = (l₂ : ZMod (m + 1)) := by rw [this]
          push_cast at hc; exact hc
        cases s₂
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          push_cast at htot ⊢
          linear_combination -htot - hcast2 - hcast0
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
          linear_combination -hcast1 - hm1 - hcast0
    obtain ⟨hv, hmk⟩ := part3_from_arcs u w' l₀ l₁ hl0_pos hl1_pos hl01_le q' hq'_b1 hq'_b2 hq'_b0
      s₀' s₁' s₂' (fun h => by simp [s₀', h]) (fun h => by simp [s₁', h])
      (fun h => by dsimp only [s₂', l₂]; rw [if_pos h])
      hA0' hA1' hA2'
    refine ⟨u, w', true, ⟨l₀, by omega⟩, ⟨l₁, by omega⟩, s₀', s₁', s₂', hv, ?_, hu_sub⟩
    unfold mk3; simp only [↓reduceIte, hmk]
    ext x; simp [q']

private lemma part3_entry (n : ℕ) (hn : 4 < n) :
    (entry n (n - 3) : ℚ) =
      4 / 3 * (n : ℚ) ^ 4 - 10 * (n : ℚ) ^ 3 + 56 / 3 * (n : ℚ) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hm : 4 ≤ m := by omega
  have hn3 : m + 1 - 3 = m - 2 := by omega
  rw [hn3, entry_succ_eq_entryZ]
  suffices hnat : 3 * entryZ m (m - 2) = 2 * (m + 1) ^ 2 * (m - 3) * (2 * m - 5) by
    have hq : (3 : ℚ) * (entryZ m (m - 2) : ℚ) =
        (2 * (m + 1) ^ 2 * (m - 3) * (2 * m - 5) : ℕ) := by exact_mod_cast hnat
    have hcast1 : ((m - 3 : ℕ) : ℚ) = (m : ℚ) - 3 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hcast2 : ((2 * m - 5 : ℕ) : ℚ) = 2 * (m : ℚ) - 5 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast [hcast1, hcast2] at hq ⊢
    linarith
  let M : Finset (Equiv.Perm (ZMod (m + 1)) × ZMod (m + 1)) :=
    Finset.univ.filter fun q => keptZ q.1 = m - 2 ∧ ¬ isKept q.1 q.2
  have hM_eq : M.card = 3 * entryZ m (m - 2) := by
    have hbi : M = (Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => keptZ p = m - 2)).biUnion
        (fun p => (Finset.univ.filter (fun b : ZMod (m + 1) => ¬ isKept p b)).image (fun b => (p, b))) := by
      ext ⟨p, b⟩
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨hk, hnk⟩; exact ⟨p, hk, b, hnk, rfl⟩
      · rintro ⟨p', hk, b', hnk, heq⟩; rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact ⟨hk, hnk⟩
    rw [hbi, Finset.card_biUnion]
    · have hconst : ∀ p ∈ Finset.univ.filter (fun p : Equiv.Perm (ZMod (m + 1)) => keptZ p = m - 2),
          ((Finset.univ.filter (fun b : ZMod (m + 1) => ¬ isKept p b)).image (fun b => (p, b))).card = 3 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
        have hadd : (Finset.univ.filter (fun i : ZMod (m + 1) => isKept p i)).card +
            (Finset.univ.filter (fun i : ZMod (m + 1) => ¬ isKept p i)).card =
            (Finset.univ : Finset (ZMod (m + 1))).card :=
          Finset.card_filter_add_card_filter_not _
        unfold keptZ at hp
        rw [hp, Finset.card_univ, ZMod.card] at hadd
        omega
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
      rfl
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
  rw [← hM_eq]
  let Dom := (Finset.univ : Finset (ZMod (m + 1) × ZMod (m + 1) × Bool)) ×ˢ T3 m
  have hDom_card : Dom.card = 2 * (m + 1) ^ 2 * (m - 3) * (2 * m - 5) := by
    dsimp only [Dom]
    rw [Finset.card_product, card_T3 hm]
    simp only [Finset.card_univ, Fintype.card_prod, ZMod.card, Fintype.card_bool]
    ring
  rw [← hDom_card]
  symm
  refine Finset.card_bij
    (fun q hq =>
      have hv : valid3 m q.2.1.val q.2.2.1.val q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 :=
        (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
      (mk3 q.1.1 q.1.2.1 q.2.1.val q.2.2.1.val q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 q.1.2.2
        hv.1 hv.2.1 hv.2.2.1, q.1.1 - 1)) ?_ ?_ ?_
  · intro q hq
    have hv : valid3 m q.2.1.val q.2.2.1.val q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hq).2).2
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨mk3_keptZ hm _ _ _ _ _ _ _ _ hv, ?_⟩
    rw [mk3_isKept_iff hm _ _ _ _ _ _ _ _ hv]
    have hval : (q.1.1 - 1 - q.1.1).val = m := by
      have : q.1.1 - 1 - q.1.1 = (m : ZMod (m + 1)) := by
        have := ZMod.natCast_self (m + 1); push_cast at this; linear_combination -this
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    rw [hval]
    omega
  · intro q₁ hq₁ q₂ hq₂ heq
    have hv₁ : valid3 m q₁.2.1.val q₁.2.2.1.val q₁.2.2.2.1 q₁.2.2.2.2.1 q₁.2.2.2.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hq₁).2).2
    have hv₂ : valid3 m q₂.2.1.val q₂.2.2.1.val q₂.2.2.2.1 q₂.2.2.2.2.1 q₂.2.2.2.2.2 :=
      (Finset.mem_filter.mp (Finset.mem_product.mp hq₂).2).2
    rcases q₁ with ⟨⟨u₁, w₁, rev₁⟩, ⟨l0₁, l1₁, s0₁, s1₁, s2₁⟩⟩
    rcases q₂ with ⟨⟨u₂, w₂, rev₂⟩, ⟨l0₂, l1₂, s0₂, s1₂, s2₂⟩⟩
    dsimp only at hv₁ hv₂ heq
    rcases Prod.mk.inj heq with ⟨hp_eq, hb_eq⟩
    exact part3_inj hm u₁ w₁ u₂ w₂ rev₁ rev₂ l0₁ l1₁ l0₂ l1₂ s0₁ s1₁ s2₁ s0₂ s1₂ s2₂ hv₁ hv₂ hp_eq hb_eq
  · intro ⟨p, b₀⟩ hM
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨u, w, rev, l₀, l₁, s₀, s₁, s₂, hv, hmk, hub⟩ := part3_surj hm p b₀ hM.1 hM.2
    refine ⟨((u, w, rev), (l₀, l₁, s₀, s₁, s₂)), ?_, Prod.ext hmk hub⟩
    simp only [Dom, T3, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter]
    exact hv

theorem sol_aux :
    ((∀ n : ℕ, 3 ≤ n → mean n = 2 / ((n : ℝ) - 1) + 2) ∧ Tendsto mean atTop (𝓝 2)) ∧
    (∀ n : ℕ, 3 < n → entry n (n - 2) = n ^ 2 * (n - 3)) ∧
    (∀ n : ℕ, 4 < n → (entry n (n - 3) : ℚ) =
      4 / 3 * (n : ℚ) ^ 4 - 10 * (n : ℚ) ^ 3 + 56 / 3 * (n : ℚ) ^ 2) :=
  ⟨part1_mean, part2_entry, part3_entry⟩

end OMA.P1

theorem OMA.solution : type_of% @OMA.S_oeis_a326390_c2.main := OMA.P1.sol_aux
