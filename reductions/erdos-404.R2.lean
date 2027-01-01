import OMAStatements.S_erdos_404

-- Credit: @Qwert-ly

/-!
# Erdős 404 via factorial blocks at the prime seven

At a multiple N of seven, put k = v₇(N). The last b indices before N form a
block starting at a = N - b, where b is seven for k ≤ 2 and 7k otherwise.
After removing a! the weights start at one and each successive weight is
obtained by multiplying by the next index. The modulus needed for this block
is exactly 7 raised to k + v₇((b - 1)!).

H1 lists the four finite coverage tests. The start x ranges over residues
with x + b divisible by 7^k, giving respectively 1, 1, 49 and 343 starts.
Each test can be checked by adjoining a translate of the current residue
set for each weight in turn. H2 asks for coverage at larger valuations.

We glue the blocks by strong induction, starting from 1! + 3! = 7.
A convergent subsequence of the indicator functions then supplies the
infinite support, whose increasing enumeration gives the desired sequence.
-/

namespace OMA.R_erdos_404_R2

open Filter

private def width (k : ℕ) : ℕ := if k ≤ 2 then 7 else 7 * k

private def Covers (a b q : ℕ) : Prop :=
  ∀ r ∈ Finset.range q, ∃ s ∈ (Finset.range b).powerset,
    (∑ i ∈ s, (a + 1).ascFactorial i) ≡ r [MOD q]

private def Solution (N : ℕ) : Prop :=
  ∃ s : Finset ℕ, s ⊆ Finset.Ico 1 N ∧ 1 ∈ s ∧
    7 ^ padicValNat 7 N.factorial ∣ ∑ i ∈ s, i.factorial

private lemma width_bounds {N : ℕ} (hN : 7 < N) (hk : 1 ≤ padicValNat 7 N) :
    let k := padicValNat 7 N
    0 < width k ∧ 7 ∣ width k ∧ width k < N ∧ width k ≤ 7 ^ k := by
  have growth : ∀ k : ℕ, 2 ≤ k → 7 * k < 7 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ]
      omega
  dsimp only
  unfold width
  split
  · refine ⟨by decide, dvd_refl _, hN, ?_⟩
    have h := Nat.pow_le_pow_right (by decide : 0 < 7) hk
    rw [pow_one] at h
    exact h
  · have h := growth (padicValNat 7 N) (by omega)
    exact ⟨by omega, dvd_mul_right _ _, h.trans_le
      (Nat.le_of_dvd (by omega : 0 < N) pow_padicValNat_dvd), h.le⟩

-- Reflection about N preserves valuation for offsets below 7^k.
private lemma reflect_val {N i : ℕ} (hi : 0 < i) (hiN : i < N)
    (hpow : i < 7 ^ padicValNat 7 N) :
    padicValNat 7 (N - i) = padicValNat 7 i := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hlt : padicValNat 7 i < padicValNat 7 N := by
    by_contra! h
    exact (not_le.mpr hpow) (Nat.le_of_dvd hi ((padicValNat_dvd_iff_le hi.ne').mpr h))
  have hdiv : ∀ j ≤ padicValNat 7 N, 7 ^ j ∣ N - i ↔ 7 ^ j ∣ i := by
    intro j hj
    have hd : 7 ^ j ∣ N := (pow_dvd_pow 7 hj).trans pow_padicValNat_dvd
    rw [← Nat.sub_add_cancel hiN.le] at hd
    exact ⟨fun h => (Nat.dvd_add_right h).mp hd, fun h => (Nat.dvd_add_left h).mp hd⟩
  have hne : N - i ≠ 0 := by omega
  apply le_antisymm
  · by_contra! h
    exact pow_succ_padicValNat_not_dvd (p := 7) hi.ne'
      ((hdiv _ hlt).mp ((padicValNat_dvd_iff_le hne).mpr h))
  · exact (padicValNat_dvd_iff_le hne).mp ((hdiv _ hlt.le).mpr pow_padicValNat_dvd)

private lemma factorial_step {n : ℕ} (hn : 0 < n) :
    padicValNat 7 n.factorial =
      padicValNat 7 n + padicValNat 7 (n - 1).factorial := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have he : n.factorial = n * (n - 1).factorial := by
    cases n with
    | zero => omega
    | succ n => exact Nat.factorial_succ n
  rw [he, padicValNat.mul hn.ne' (Nat.factorial_ne_zero _)]

-- Peel off N, then the d factors immediately below it.
private lemma factorial_gap {N : ℕ} (d : ℕ) (hd : d < N)
    (hp : d < 7 ^ padicValNat 7 N) :
    padicValNat 7 N.factorial = padicValNat 7 (N - (d + 1)).factorial +
      (padicValNat 7 N + padicValNat 7 d.factorial) := by
  induction d with
  | zero =>
    rw [factorial_step hd, Nat.factorial_zero, padicValNat_one_right, add_zero, add_comm]
  | succ d ih =>
    have prev := ih (by omega) (by omega)
    have step := factorial_step (show 0 < N - (d + 1) by omega)
    rw [reflect_val (Nat.succ_pos d) hd hp, Nat.sub_sub] at step
    rw [prev, step, factorial_step (Nat.succ_pos d)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ac_rfl

private lemma small_factorial {n : ℕ} (hn : n < 49) :
    padicValNat 7 n.factorial = n / 7 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h : ¬7 ∣ (n / 7).factorial := by
    rw [Nat.prime_seven.dvd_factorial]
    omega
  rw [← padicValNat_mul_div_factorial (p := 7) n, padicValNat_factorial_mul,
    padicValNat.eq_zero_of_not_dvd h, zero_add]

private lemma covers_lift {a b q : ℕ} (h : Covers (a % q) b q) : Covers a b q := by
  have hw : ∀ i, (a + 1).ascFactorial i ≡ (a % q + 1).ascFactorial i [MOD q] := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
      exact (((Nat.mod_modEq a q).symm.add_right 1).add_right i).mul ih
  intro r hr
  obtain ⟨s, hs, he⟩ := h r hr
  refine ⟨s, hs, Nat.ModEq.trans ?_ he⟩
  exact Nat.ModEq.sum fun i _ => hw i

-- Divide out the old precision. The remaining coefficient of the block
-- is a unit, so there is exactly one residue we need to represent.
private lemma cancel_block {a b e u : ℕ}
    (hu : 7 ^ padicValNat 7 a.factorial ∣ u) (hc : Covers a b (7 ^ e)) :
    ∃ s : Finset ℕ, s ⊆ Finset.range b ∧
      7 ^ (padicValNat 7 a.factorial + e) ∣
        u + a.factorial * ∑ i ∈ s, (a + 1).ascFactorial i := by
  obtain ⟨c, rfl⟩ := hu
  let v := a.factorial.divMaxPow 7
  have hv : Nat.Coprime v (7 ^ e) :=
    (Nat.prime_seven.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_divMaxPow (by decide : 1 < 7) (Nat.factorial_ne_zero a))).symm.pow_right e
  let z : ZMod (7 ^ e) := (v : ZMod (7 ^ e))⁻¹ * (-(c : ZMod (7 ^ e)))
  obtain ⟨s, hs, he⟩ := hc z.val (Finset.mem_range.mpr z.val_lt)
  let w := ∑ i ∈ s, (a + 1).ascFactorial i
  have hw : (w : ZMod (7 ^ e)) = z :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).trans (ZMod.natCast_zmod_val z)
  have hd : 7 ^ e ∣ c + v * w := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, hw]
    unfold z
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one v hv, one_mul, add_neg_cancel]
  refine ⟨s, Finset.mem_powerset.mp hs, ?_⟩
  have h := Nat.mul_dvd_mul_left (7 ^ padicValNat 7 a.factorial) hd
  rw [mul_add, ← mul_assoc, show 7 ^ padicValNat 7 a.factorial * v = a.factorial from
    Nat.pow_padicValNat_mul_divMaxPow 7 a.factorial, ← pow_add] at h
  exact h

private lemma extend_solution {a N e : ℕ} (ha : 0 < a) (haN : a < N)
    (hgap : padicValNat 7 N.factorial = padicValNat 7 a.factorial + e)
    (hc : Covers a (N - a) (7 ^ e)) (hold : Solution a) : Solution N := by
  obtain ⟨s, hs, h1, hd⟩ := hold
  obtain ⟨t, ht, hnew⟩ := cancel_block hd hc
  let f : ℕ → ℕ := fun i => a + i
  have hf : Function.Injective f := fun _ _ h => Nat.add_left_cancel h
  have hmem : ∀ j ∈ t.image f, a ≤ j ∧ j < N := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have := Finset.mem_range.mp (ht hi)
    unfold f
    omega
  have hdis : Disjoint s (t.image f) := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    exact (not_lt.mpr (hmem j hj').1) (Finset.mem_Ico.mp (hs hj)).2
  refine ⟨s ∪ t.image f, ?_, Finset.mem_union_left _ h1, ?_⟩
  · intro j hj
    apply Finset.mem_Ico.mpr
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp (hs hj)
      exact ⟨hl, hu.trans haN⟩
    · obtain ⟨hl, hu⟩ := hmem j hj
      exact ⟨ha.trans_le hl, hu⟩
  · rw [hgap, Finset.sum_union hdis, Finset.sum_image hf.injOn]
    rw [Finset.mul_sum] at hnew
    simp only [Nat.factorial_mul_ascFactorial] at hnew
    exact hnew

private lemma first_solution : Solution 7 := by
  refine ⟨{1, 3}, ?_, by decide, ?_⟩
  · decide
  · rw [small_factorial (by decide : 7 < 49)]
    decide

private lemma factorial_tail {t i : ℕ} (hi : 7 * t ≤ i) : 7 ^ t ∣ i.factorial := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  refine dvd_trans ?_ (Nat.factorial_dvd_factorial hi)
  rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
  exact Nat.le_add_left _ _

-- Agreement on any fixed finite set can be required simultaneously with
-- arbitrarily high divisibility, even though the solutions need not be nested.
private def Approximable (P : ℕ → Prop) : Prop :=
  ∀ (I : Finset ℕ) (t : ℕ), ∃ s : Finset ℕ,
    (∀ i ∈ I, i ∈ s ↔ P i) ∧ 7 ^ t ∣ ∑ i ∈ s, i.factorial

private lemma limit_support (h : ∀ t : ℕ, Solution (7 * (t + 1))) :
    ∃ P : ℕ → Prop, P 1 ∧ ¬P 0 ∧ Approximable P := by
  unfold Solution at h
  choose s hs h1 hd using h
  let x : ℕ → ℕ → Bool := fun t i => decide (i ∈ s t)
  obtain ⟨y, φ, hφ, hy⟩ := CompactSpace.tendsto_subseq x
  let P : ℕ → Prop := fun i => y i = true
  have he (i : ℕ) : ∀ᶠ n in atTop, i ∈ s (φ n) ↔ P i := by
    have hi := tendsto_pi_nhds.mp hy i
    rw [nhds_discrete, tendsto_pure] at hi
    refine hi.mono fun n hn => ?_
    change decide (i ∈ s (φ n)) = y i at hn
    change i ∈ s (φ n) ↔ y i = true
    rw [← hn, decide_eq_true_eq]
  refine ⟨P, ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := (he 1).exists
    exact hn.mp (h1 (φ n))
  · intro h0
    obtain ⟨n, hn⟩ := (he 0).exists
    exact (Nat.not_succ_le_zero 0) (Finset.mem_Ico.mp (hs (φ n) (hn.mpr h0))).1
  · intro I t
    have hall : ∀ᶠ n in atTop, ∀ i ∈ I, i ∈ s (φ n) ↔ P i :=
      (eventually_all_finset I).mpr fun i _ => he i
    obtain ⟨n, hm, hn⟩ := (hall.and (eventually_ge_atTop t)).exists
    refine ⟨s (φ n), hm, dvd_trans (pow_dvd_pow 7 ?_) (hd (φ n))⟩
    let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
    rw [padicValNat_factorial_mul]
    exact (hn.trans (hφ.id_le n)).trans ((Nat.le_succ _).trans (Nat.le_add_left _ _))

private lemma support_dvd {P : ℕ → Prop} (hp : Approximable P) (t : ℕ)
    (s : Finset ℕ) (hs : ∀ i ∈ s, P i) (hfull : ∀ i < 7 * t, P i → i ∈ s) :
    7 ^ t ∣ ∑ i ∈ s, i.factorial := by
  obtain ⟨u, hu, hd⟩ := hp (s ∪ Finset.range (7 * t)) t
  have hsub : s ⊆ u := fun i hi => (hu i (Finset.mem_union_left _ hi)).mpr (hs i hi)
  have htail : 7 ^ t ∣ ∑ i ∈ u \ s, i.factorial := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hiu, his⟩ := Finset.mem_sdiff.mp hi
    apply factorial_tail
    by_contra! hlt
    exact his (hfull i hlt ((hu i (Finset.mem_union_right _ (Finset.mem_range.mpr hlt))).mp hiu))
  rw [← Finset.sum_sdiff hsub] at hd
  exact (Nat.dvd_add_right htail).mp hd

private lemma infinite_support {P : ℕ → Prop} (h1 : P 1) (hp : Approximable P) :
    (Set.ofPred P).Infinite := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  intro hf
  have hm : ∀ i, i ∈ hf.toFinset ↔ P i := fun _ => hf.mem_toFinset
  have hpos : 0 < ∑ i ∈ hf.toFinset, i.factorial :=
    Finset.sum_pos (fun i _ => Nat.factorial_pos i) ⟨1, (hm 1).mpr h1⟩
  apply pow_succ_padicValNat_not_dvd (p := 7) hpos.ne'
  exact support_dvd hp _ hf.toFinset (fun i hi => (hm i).mp hi)
    (fun i _ hi => (hm i).mpr hi)

private lemma enumeration_limit {P : ℕ → Prop} (hp : Approximable P)
    (hinf : (Set.ofPred P).Infinite) :
    Tendsto (fun k : ℕ => padicValNat 7
      (∑ i ∈ Finset.range (k + 1), (Nat.nth P i).factorial)) atTop atTop := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hmono := Nat.nth_strictMono hinf
  apply tendsto_atTop.mpr
  intro t
  refine (eventually_ge_atTop (7 * t)).mono fun k hk => ?_
  let s := (Finset.range (k + 1)).image (Nat.nth P)
  have hs : ∀ i ∈ s, P i := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Nat.nth_mem_of_infinite hinf j
  have hfull : ∀ i < 7 * t, P i → i ∈ s := by
    intro i hi hpi
    obtain ⟨j, rfl⟩ := Nat.subset_range_nth (p := P) hpi
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((hmono.id_le j).trans (hi.le.trans hk))))
  have hd := support_dvd hp t s hs hfull
  unfold s at hd
  rw [Finset.sum_image hmono.injective.injOn] at hd
  have hpos : 0 < ∑ i ∈ Finset.range (k + 1), (Nat.nth P i).factorial :=
    Finset.sum_pos (fun _ _ => Nat.factorial_pos _) ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  exact (padicValNat_dvd_iff_le hpos.ne').mp hd

def H1 : Prop :=
  let test := fun (k b q : ℕ) =>
    ∀ x ∈ Finset.range q, 7 ^ k ∣ x + b →
      ∀ r ∈ Finset.range q, ∃ s ∈ (Finset.range b).powerset,
        (∑ i ∈ s, (x + 1).ascFactorial i) ≡ r [MOD q]
  test 1 7 7 ∧ test 2 7 49 ∧ test 3 21 16807 ∧ test 4 28 823543

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ N : ℕ, 0 < N → padicValNat 7 N = k →
    let b := 7 * k
    let a := N - b
    let q := 7 ^ (k + padicValNat 7 (b - 1).factorial)
    ∀ r ∈ Finset.range q, ∃ s ∈ (Finset.range b).powerset,
      (∑ i ∈ s, (a + 1).ascFactorial i) ≡ r [MOD q]

theorem main : H1 → H2 → type_of% @OMA.S_erdos_404.main := by
  intro hsmall hlarge
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have small (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) :
      let b := width k
      let q := 7 ^ (k + padicValNat 7 (b - 1).factorial)
      ∀ x ∈ Finset.range q, 7 ^ k ∣ x + b → Covers x b q := by
    have hb : width k - 1 < 49 := by
      unfold width
      split <;> omega
    dsimp only
    rw [small_factorial hb]
    interval_cases k
    · exact hsmall.1
    · exact hsmall.2.1
    · exact hsmall.2.2.1
    · exact hsmall.2.2.2
  have tower (N : ℕ) (hN : 0 < N) (hd : 7 ∣ N) : Solution N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      rcases (Nat.le_of_dvd hN hd).eq_or_lt with he | hgt
      · rw [← he]
        exact first_solution
      let k := padicValNat 7 N
      have hk : 1 ≤ k := one_le_padicValNat_of_dvd hN.ne' hd
      let b := width k
      obtain ⟨hb, hb7, hbN, hbp⟩ := width_bounds hgt hk
      let a := N - b
      have hab : a + b = N := Nat.sub_add_cancel hbN.le
      have ha : 0 < a := Nat.sub_pos_of_lt hbN
      have haN : a < N := Nat.sub_lt hN hb
      have ha7 : 7 ∣ a := by
        apply (Nat.dvd_add_left hb7).mp
        rw [hab]
        exact hd
      let e := k + padicValNat 7 (b - 1).factorial
      have hgap : padicValNat 7 N.factorial = padicValNat 7 a.factorial + e := by
        have h := factorial_gap (N := N) (b - 1) (by omega)
          ((Nat.sub_lt hb (Nat.succ_pos 0)).trans_le hbp)
        rw [Nat.sub_add_cancel hb] at h
        exact h
      have hc : Covers a b (7 ^ e) := by
        by_cases hk' : k ≤ 4
        · have hx : a % (7 ^ e) ∈ Finset.range (7 ^ e) :=
            Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
          refine covers_lift (small k hk hk' _ hx ?_)
          have hm := (Nat.mod_modEq a (7 ^ e)).add_right b
          apply (hm.dvd_iff (pow_dvd_pow 7 (show k ≤ e from Nat.le_add_right _ _))).mpr
          rw [hab]
          exact pow_padicValNat_dvd
        · have hk5 : 5 ≤ k := by omega
          have hwidth : b = 7 * k := by
            change width k = 7 * k
            unfold width
            exact if_neg (by omega)
          unfold a e
          rw [hwidth]
          exact hlarge k hk5 N hN rfl
      refine extend_solution ha haN hgap ?_ (ih a haN ha ha7)
      rw [show N - a = b by omega]
      exact hc
  obtain ⟨P, h1, h0, hp⟩ := limit_support fun t =>
    tower (7 * (t + 1)) (by positivity) (dvd_mul_right _ _)
  have hinf := infinite_support h1 hp
  refine ⟨7, Nat.prime_seven, Nat.nth P, Nat.nth_strictMono hinf, ?_,
    enumeration_limit hp hinf⟩
  exact Nat.one_le_iff_ne_zero.mpr fun he =>
    h0 (he ▸ Nat.nth_mem_of_infinite hinf 0)

end OMA.R_erdos_404_R2
