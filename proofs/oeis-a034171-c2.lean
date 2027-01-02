import OMAStatements.S_oeis_a034171_c2
import Mathlib

namespace OMA.S_oeis_a034171_c2

open scoped BigOperators

private def P (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (3 * k + 1)

private lemma P_pos (n : ℕ) : 0 < P n :=
  Finset.prod_pos fun _ _ => Nat.succ_pos _

private lemma padicValNat_three_factorial_lt (n : ℕ) (hn : 1 ≤ n) :
    padicValNat 3 n.factorial ≤ n - 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hmul : ∀ m : ℕ, 2 * padicValNat 3 m.factorial ≤ m := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      by_cases hm : m < 3
      · interval_cases m
        · simp [Nat.factorial]
        · simp [Nat.factorial]
        · simp [Nat.factorial, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 2)]
      · set q := m / 3
        have hq_lt : q < m := by omega
        have hih := ih q hq_lt
        have hfac : padicValNat 3 m.factorial = q + padicValNat 3 q.factorial := by
          have h3q : padicValNat 3 (3 * q).factorial = q + padicValNat 3 q.factorial := by
            clear hih hq_lt
            induction q with
            | zero => simp
            | succ q ihq =>
              have hstep : (3 * (q + 1)).factorial =
                  (3 * q).factorial * ((3 * q + 1) * (3 * q + 2) * (3 * (q + 1))) := by
                rw [show 3 * (q + 1) = 3 * q + 3 by omega, Nat.factorial_succ, Nat.factorial_succ,
                    Nat.factorial_succ]
                ring
              rw [hstep,
                padicValNat.mul (Nat.factorial_ne_zero _) (by positivity),
                padicValNat.mul (by positivity) (by positivity),
                padicValNat.mul (by positivity) (by positivity),
                padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 3 * q + 1),
                padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 3 * q + 2),
                padicValNat.mul (by decide) (Nat.succ_ne_zero q),
                padicValNat.self (by decide : 1 < 3), ihq, Nat.factorial_succ,
                padicValNat.mul (Nat.succ_ne_zero q) (Nat.factorial_ne_zero q)]
              omega
          have hstep_rem : ∀ r, r < 3 → padicValNat 3 (3 * q + r).factorial = padicValNat 3 (3 * q).factorial := by
            intro r hr
            interval_cases r
            · simp
            · rw [show 3 * q + 1 = (3 * q).succ by omega, Nat.factorial_succ,
                padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
                padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 3 * q + 1), zero_add]
            · rw [show 3 * q + 2 = (3 * q + 1).succ by omega, Nat.factorial_succ,
                padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
                padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 3 * q + 2), zero_add,
                show 3 * q + 1 = (3 * q).succ by omega, Nat.factorial_succ,
                padicValNat.mul (by omega) (Nat.factorial_ne_zero _),
                padicValNat.eq_zero_of_not_dvd (by omega : ¬ 3 ∣ 3 * q + 1), zero_add]
          rw [← h3q, show m = 3 * q + m % 3 by exact (Nat.div_add_mod m 3).symm]
          exact hstep_rem (m % 3) (Nat.mod_lt m (by decide))
        omega
  have := hmul n
  have h1 : padicValNat 3 n.factorial ≤ n / 2 := by omega
  omega

private lemma dvd_count_three_mul_add_one (q e n : ℕ) (hq : q.Prime) (hq3 : q ≠ 3) :
    n / q ^ e ≤ ((Finset.range n).filter (fun k => q ^ e ∣ 3 * k + 1)).card := by
  set M := q ^ e
  have hM_pos : 0 < M := pow_pos hq.pos e
  have hcop : Nat.Coprime 3 M := (hq.coprime_iff_not_dvd.mpr fun h =>
    hq3 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h)).symm.pow_right e
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  have hex : ∃ r < M, M ∣ 3 * r + 1 := by
    let u3 : (ZMod M)ˣ := ZMod.unitOfCoprime 3 hcop
    let inv3 : ZMod M := ((u3⁻¹ : (ZMod M)ˣ) : ZMod M)
    let x : ZMod M := -inv3
    refine ⟨x.val, x.val_lt, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val]
    have hmul : (3 : ZMod M) * inv3 = 1 := by
      exact_mod_cast Units.mul_inv u3
    simp only [x, mul_neg, hmul, neg_add_cancel]
  rcases hex with ⟨r, hr_lt, hr_dvd⟩
  have hsub : (Finset.range (n / M)).image (fun j => r + j * M) ⊆
      (Finset.range n).filter (fun k => M ∣ 3 * k + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, ?_⟩
    · have : (j + 1) * M ≤ (n / M) * M := Nat.mul_le_mul_right M hj
      have : (n / M) * M ≤ n := Nat.div_mul_le_self n M
      nlinarith
    · rw [show 3 * (r + j * M) + 1 = (3 * r + 1) + (3 * j) * M by ring]
      exact dvd_add hr_dvd (dvd_mul_left M _)
  have hinj : Function.Injective (fun j : ℕ => r + j * M) := by
    intro a b hab
    dsimp only at hab
    have : a * M = b * M := by omega
    exact Nat.eq_of_mul_eq_mul_right hM_pos this
  calc n / M = ((Finset.range (n / M)).image (fun j => r + j * M)).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    _ ≤ ((Finset.range n).filter (fun k => M ∣ 3 * k + 1)).card := Finset.card_le_card hsub

private lemma padicValNat_prod_eq_sum {p : ℕ} [Fact p.Prime] {α : Type*}
    (s : Finset α) (f : α → ℕ) (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat p (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat p (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      padicValNat.mul (hf a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hf x (Finset.mem_insert_of_mem hx)]

private lemma padicValNat_factorial_le_P (q n : ℕ) (hq : q.Prime) (hq3 : q ≠ 3) :
    padicValNat q n.factorial ≤ padicValNat q (P n) := by
  have : Fact q.Prime := ⟨hq⟩
  have hfac : padicValNat q n.factorial = ∑ e ∈ Finset.Ico 1 (n + 1), n / q ^ e := by
    have hlog : Nat.log q n < n + 1 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hlt : n < q ^ (n + 1) := lt_trans (Nat.lt_pow_self hq.one_lt)
          (Nat.pow_lt_pow_right hq.one_lt (Nat.lt_succ_self n))
        exact Nat.log_lt_of_lt_pow hn0 hlt
    exact padicValNat_factorial (p := q) (n := n) hlog
  have hP_val : ∑ e ∈ Finset.Ico 1 (n + 1),
      ((Finset.range n).filter (fun k => q ^ e ∣ 3 * k + 1)).card ≤ padicValNat q (P n) := by
    unfold P
    rw [padicValNat_prod_eq_sum _ _ fun k _ => Nat.succ_ne_zero _]
    have hsum_swap : ∑ e ∈ Finset.Ico 1 (n + 1),
        ((Finset.range n).filter (fun k => q ^ e ∣ 3 * k + 1)).card =
        ∑ k ∈ Finset.range n,
          ((Finset.Ico 1 (n + 1)).filter (fun e => q ^ e ∣ 3 * k + 1)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hsum_swap]
    apply Finset.sum_le_sum
    intro k _
    have hsub : (Finset.Ico 1 (n + 1)).filter (fun e => q ^ e ∣ 3 * k + 1) ⊆
        Finset.Icc 1 (padicValNat q (3 * k + 1)) := by
      intro e he
      rw [Finset.mem_filter, Finset.mem_Ico] at he
      rw [Finset.mem_Icc]
      refine ⟨he.1.1, ?_⟩
      exact (padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mp he.2
    calc ((Finset.Ico 1 (n + 1)).filter (fun e => q ^ e ∣ 3 * k + 1)).card
        ≤ (Finset.Icc 1 (padicValNat q (3 * k + 1))).card := Finset.card_le_card hsub
      _ = padicValNat q (3 * k + 1) := by simp
  rw [hfac]
  exact (Finset.sum_le_sum fun e _ => dvd_count_three_mul_add_one q e n hq hq3).trans hP_val

private lemma factorial_dvd_num (n : ℕ) (hn : 1 ≤ n) :
    n.factorial ∣ 3 ^ (n - 1) * P n := by
  have hne1 : n.factorial ≠ 0 := Nat.factorial_ne_zero n
  have hne2 : 3 ^ (n - 1) * P n ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) (P_pos n).ne'
  rw [← Nat.factorization_le_iff_dvd hne1 hne2]
  intro q
  by_cases hq : q.Prime
  · have : Fact q.Prime := ⟨hq⟩
    rw [Nat.factorization_def _ hq, Nat.factorization_def _ hq,
        padicValNat.mul (pow_ne_zero _ (by decide)) (P_pos n).ne']
    by_cases hq3 : q = 3
    · subst hq3
      rw [padicValNat.prime_pow]
      have := padicValNat_three_factorial_lt n hn
      omega
    · have := padicValNat_factorial_le_P q n hq hq3
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]

private lemma a_mul_factorial (n : ℕ) (hn : 1 ≤ n) :
    a n * n.factorial = 3 ^ (n - 1) * P n := by
  unfold a entry P
  rw [Nat.sub_add_cancel hn]
  exact Nat.div_mul_cancel (factorial_dvd_num n hn)

private lemma a_pos (n : ℕ) (hn : 1 ≤ n) : 0 < a n := by
  have h := a_mul_factorial n hn
  have hpos : 0 < 3 ^ (n - 1) * P n := mul_pos (pow_pos (by decide) _) (P_pos n)
  rw [← h] at hpos
  exact Nat.pos_of_mul_pos_right hpos

private lemma p_ge_seven {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3]) : 7 ≤ p := by
  have h2 := hp.two_le
  have hne2 : p ≠ 2 := by intro h; subst h; exact absurd hmod (by decide)
  have hne3 : p ≠ 3 := by intro h; subst h; exact absurd hmod (by decide)
  have hne4 : p ≠ 4 := by intro h; subst h; exact absurd hp (by decide)
  have hne5 : p ≠ 5 := by intro h; subst h; exact absurd hmod (by decide)
  have hne6 : p ≠ 6 := by intro h; subst h; exact absurd hp (by decide)
  omega

private lemma sum_inv_zmod_eq_zero {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by decide) hd
    omega
  have hinv_sum : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, (2 * x)⁻¹ =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ := by
    apply Finset.sum_bij (fun x _ => 2 * x)
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx ⊢
      exact mul_ne_zero h2 hx
    · intro a _ b _ hab
      exact mul_left_cancel₀ h2 hab
    · intro b hb
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb
      refine ⟨2⁻¹ * b, ?_, by simp [mul_assoc, h2]⟩
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact mul_ne_zero (inv_ne_zero h2) hb
    · intro _ _; rfl
  have hhalf : (2 : ZMod p)⁻¹ * ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ := by
    rw [Finset.mul_sum]
    convert hinv_sum using 1
    apply Finset.sum_congr rfl
    intro x _
    rw [mul_inv_rev, mul_comm]
  have hne1 : (2 : ZMod p)⁻¹ ≠ 1 := by
    intro h1
    have : (2 : ZMod p) = 1 := inv_eq_one.mp h1
    have : (1 : ZMod p) = 0 := by linear_combination this
    exact one_ne_zero this
  have hsub : ((2 : ZMod p)⁻¹ - 1) * ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ = 0 := by
    linear_combination hhalf
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne1)

private lemma prod_linear_mod_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (s : Finset ℕ) (f : ℕ → ℕ) (c : ℕ)
    (hbij : ∀ r ∈ s, (f r : ZMod p) ≠ 0)
    (hsum0 : ∑ r ∈ s, ((f r : ZMod p))⁻¹ = 0) :
    (∏ r ∈ s, ((f r + c * p : ℕ) : ZMod (p ^ 2))) = ∏ r ∈ s, (f r : ZMod (p ^ 2)) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have haux : ∀ (t : Finset ℕ), (∀ r ∈ t, (f r : ZMod p) ≠ 0) →
      (∏ r ∈ t, ((f r : ZMod (p ^ 2)) + (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) =
      (∏ r ∈ t, (f r : ZMod (p ^ 2))) +
        (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          ∑ r ∈ t, ∏ j ∈ t.erase r, (f j : ZMod (p ^ 2)) := by
    intro t ht
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        ih (fun r hr => ht r (Finset.mem_insert_of_mem hr))]
      have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← sq, ← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 2)
      have hsum_ins : ∑ r ∈ insert a t, ∏ j ∈ (insert a t).erase r, (f j : ZMod (p ^ 2)) =
          (∏ j ∈ t, (f j : ZMod (p ^ 2))) +
          (f a : ZMod (p ^ 2)) * ∑ r ∈ t, ∏ j ∈ t.erase r, (f j : ZMod (p ^ 2)) := by
        rw [Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro r hr
        have hne : a ≠ r := fun h => ha (h ▸ hr)
        rw [Finset.erase_insert_of_ne hne, Finset.prod_insert (by simp [ha])]
      rw [hsum_ins]
      ring_nf
      linear_combination (c : ZMod (p ^ 2)) ^ 2 * (∑ r ∈ t, ∏ j ∈ t.erase r, (f j : ZMod (p ^ 2))) * hp2
  have hcast : (∏ r ∈ s, ((f r + c * p : ℕ) : ZMod (p ^ 2))) =
      ∏ r ∈ s, ((f r : ZMod (p ^ 2)) + (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
    apply Finset.prod_congr rfl; intro r _; push_cast; rfl
  rw [hcast, haux s hbij]
  have hdiv : p ∣ (∑ r ∈ s, ∏ j ∈ s.erase r, (f j : ℕ)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    have hprod_ne : (∏ j ∈ s, (f j : ZMod p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr hbij
    have hmul : (∑ r ∈ s, ∏ j ∈ s.erase r, (f j : ZMod p)) =
        (∏ j ∈ s, (f j : ZMod p)) * ∑ r ∈ s, ((f r : ZMod p))⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      rw [← Finset.mul_prod_erase s (fun j => (f j : ZMod p)) hr]
      have hne := hbij r hr
      field_simp [hne]
    rw [hmul, hsum0, mul_zero]
  rcases hdiv with ⟨w, hw⟩
  have hzero : (p : ZMod (p ^ 2)) * ∑ r ∈ s, ∏ j ∈ s.erase r, (f j : ZMod (p ^ 2)) = 0 := by
    have heq : (∑ r ∈ s, ∏ j ∈ s.erase r, (f j : ZMod (p ^ 2))) =
        ((∑ r ∈ s, ∏ j ∈ s.erase r, (f j : ℕ) : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
    rw [heq, hw]
    push_cast
    rw [show (p : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (w : ZMod (p ^ 2))) =
      ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (w : ZMod (p ^ 2)) by push_cast; ring, ZMod.natCast_self, zero_mul]
  rw [mul_assoc, hzero, mul_zero, add_zero]

private def numBlock (p q : ℕ) : ℕ :=
  ∏ r ∈ (Finset.range p).erase ((p - 1) / 3), (3 * (q * p + r) + 1)

private def denBlock (p q : ℕ) : ℕ :=
  ∏ r ∈ Finset.Ico 1 p, (q * p + r)

private lemma numBlock_mod_sq {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3]) (q : ℕ) :
    (numBlock p q : ZMod (p ^ 2)) = (numBlock p 0 : ZMod (p ^ 2)) := by
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  have : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set t := (p - 1) / 3
  have ht_eq : 3 * t + 1 = p := by
    have : p % 3 = 1 := hmod
    omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h0)
    omega
  have hne : ∀ r ∈ (Finset.range p).erase t, ((3 * r + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro r hr h0
    rw [Finset.mem_erase, Finset.mem_range] at hr
    have hd : p ∣ 3 * r + 1 := (ZMod.natCast_eq_zero_iff _ p).mp h0
    have hlt : 3 * r + 1 < 3 * p := by omega
    have hr1 : 3 * r + 1 = p ∨ 3 * r + 1 = 2 * p := by
      rcases hd with ⟨c, hc⟩
      have hc_lt : c < 3 := by nlinarith
      have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hc
      interval_cases c <;> [left; right] <;> omega
    rcases hr1 with h1 | h2 <;> omega
  have hbij : ∑ r ∈ (Finset.range p).erase t, (((3 * r + 1 : ℕ) : ZMod p))⁻¹ =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ := by
    apply Finset.sum_bij (fun r _ => ((3 * r + 1 : ℕ) : ZMod p))
    · intro r hr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact hne r hr
    · intro a ha b hb hab
      rw [Finset.mem_erase, Finset.mem_range] at ha hb
      have h3ab : (3 : ZMod p) * (a : ZMod p) = (3 : ZMod p) * (b : ZMod p) := by
        push_cast at hab; linear_combination hab
      have hab' : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ h3_ne h3ab
      have := congr_arg ZMod.val hab'
      simpa [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] using this
    · intro x hx
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
      let y : ZMod p := (3 : ZMod p)⁻¹ * (x - 1)
      refine ⟨y.val, ?_, ?_⟩
      · rw [Finset.mem_erase, Finset.mem_range]
        refine ⟨?_, y.val_lt⟩
        intro hyt
        have hx0 : x = 0 := by
          have : ((3 * y.val + 1 : ℕ) : ZMod p) = (p : ZMod p) := by rw [hyt, ht_eq]
          rw [ZMod.natCast_self] at this
          push_cast at this
          rw [ZMod.natCast_zmod_val] at this
          dsimp [y] at this
          have hmul : (3 : ZMod p) * ((3 : ZMod p)⁻¹ * (x - 1)) = x - 1 := by simp [h3_ne]
          rw [hmul, sub_add_cancel] at this
          exact this
        exact hx hx0
      · push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp [y]
        simp [h3_ne]
    · intro _ _; rfl
  have hsum0 : ∑ r ∈ (Finset.range p).erase t, (((3 * r + 1 : ℕ) : ZMod p))⁻¹ = 0 :=
    hbij.trans (sum_inv_zmod_eq_zero hp (by omega))
  unfold numBlock
  have hrew : (∏ r ∈ (Finset.range p).erase t, ((3 * (q * p + r) + 1 : ℕ) : ZMod (p ^ 2))) =
      ∏ r ∈ (Finset.range p).erase t, (((3 * r + 1) + (3 * q) * p : ℕ) : ZMod (p ^ 2)) := by
    apply Finset.prod_congr rfl; intro r _; congr 1; ring
  have hcast1 : ((∏ r ∈ (Finset.range p).erase t, (3 * (q * p + r) + 1) : ℕ) : ZMod (p ^ 2)) =
      ∏ r ∈ (Finset.range p).erase t, ((3 * (q * p + r) + 1 : ℕ) : ZMod (p ^ 2)) := by push_cast; rfl
  have hcast2 : ((∏ r ∈ (Finset.range p).erase t, (3 * (0 * p + r) + 1) : ℕ) : ZMod (p ^ 2)) =
      ∏ r ∈ (Finset.range p).erase t, ((3 * r + 1 : ℕ) : ZMod (p ^ 2)) := by simp
  rw [hcast1, hrew, hcast2]
  exact prod_linear_mod_sq hp (by omega) _ (fun r => 3 * r + 1) (3 * q) hne hsum0

private lemma denBlock_mod_sq {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (q : ℕ) :
    (denBlock p q : ZMod (p ^ 2)) = (denBlock p 0 : ZMod (p ^ 2)) := by
  have : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hne : ∀ r ∈ Finset.Ico 1 p, (r : ZMod p) ≠ 0 := by
    intro r hr h0
    rw [Finset.mem_Ico] at hr
    have := Nat.le_of_dvd hr.1 ((ZMod.natCast_eq_zero_iff r p).mp h0)
    omega
  have hsum0 : ∑ r ∈ Finset.Ico 1 p, ((r : ZMod p))⁻¹ = 0 := by
    have hbij : ∑ r ∈ Finset.Ico 1 p, ((r : ZMod p))⁻¹ =
        ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x⁻¹ := by
      refine Finset.sum_bij (fun (r : ℕ) _ => (r : ZMod p)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro r hr; simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact hne r hr
      · intro a ha b hb hab
        rw [Finset.mem_Ico] at ha hb
        have := congr_arg ZMod.val hab
        simpa [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] using this
      · intro x hx
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hx
        refine ⟨x.val, Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero fun h0 => hx (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero]), x.val_lt⟩, ZMod.natCast_zmod_val x⟩
    exact hbij.trans (sum_inv_zmod_eq_zero hp hp5)
  unfold denBlock
  have hcast1 : ((∏ r ∈ Finset.Ico 1 p, (q * p + r) : ℕ) : ZMod (p ^ 2)) =
      ∏ r ∈ Finset.Ico 1 p, ((r + q * p : ℕ) : ZMod (p ^ 2)) := by
    push_cast; apply Finset.prod_congr rfl; intro r _; ring
  have hcast2 : ((∏ r ∈ Finset.Ico 1 p, (0 * p + r) : ℕ) : ZMod (p ^ 2)) =
      ∏ r ∈ Finset.Ico 1 p, (r : ZMod (p ^ 2)) := by simp
  rw [hcast1, hcast2]
  exact prod_linear_mod_sq hp hp5 _ id q hne hsum0

private lemma P_mul_p {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3]) (n : ℕ) :
    P (p * n) = p ^ n * P n * ∏ q ∈ Finset.range n, numBlock p q := by
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  set t := (p - 1) / 3
  have ht_lt : t < p := by omega
  have ht_eq : 3 * t + 1 = p := by have : p % 3 = 1 := hmod; omega
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hsplit : P (p * (n + 1)) = P (p * n) * ∏ r ∈ Finset.range p, (3 * (n * p + r) + 1) := by
      unfold P
      rw [show p * (n + 1) = p * n + p by ring, Finset.prod_range_add]
      congr 1
      apply Finset.prod_congr rfl
      intro r _
      ring
    rw [hsplit, ih, Finset.prod_range_succ]
    have hP_succ : P (n + 1) = P n * (3 * n + 1) := by unfold P; rw [Finset.prod_range_succ]
    rw [hP_succ]
    have hblk : ∏ r ∈ Finset.range p, (3 * (n * p + r) + 1) =
        p * (3 * n + 1) * numBlock p n := by
      unfold numBlock
      rw [← Finset.mul_prod_erase (Finset.range p) (fun r => 3 * (n * p + r) + 1) (Finset.mem_range.mpr ht_lt)]
      congr 1
      nlinarith
    rw [hblk, pow_succ]
    ring

private lemma factorial_mul_p {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (p * n).factorial = p ^ n * n.factorial * ∏ q ∈ Finset.range n, denBlock p q := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (p * (n + 1)).factorial =
        (p * n).factorial * ∏ r ∈ Finset.Ico 1 (p + 1), (n * p + r) := by
      have : ∀ k, (p * n + k).factorial = (p * n).factorial * ∏ r ∈ Finset.Ico 1 (k + 1), (n * p + r) := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [show p * n + (k + 1) = (p * n + k) + 1 by omega, Nat.factorial_succ, ihk,
            Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1)]
          ring
      simpa [show p * (n + 1) = p * n + p by ring] using this p
    rw [hsplit, ih, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    have hblk : ∏ r ∈ Finset.Ico 1 (p + 1), (n * p + r) =
        p * (n + 1) * denBlock p n := by
      unfold denBlock
      rw [Finset.prod_Ico_succ_top hp]
      ring
    rw [hblk]
    ring

private lemma a_mul_p_eq {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3]) {n : ℕ} (hn : 1 ≤ n) :
    a (p * n) * (denBlock p 0) ^ n ≡ a n * (3 ^ (p - 1) * numBlock p 0) ^ n [MOD p ^ 2] := by
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  have h1 : a (p * n) * (p * n).factorial = 3 ^ (p * n - 1) * P (p * n) :=
    a_mul_factorial (p * n) (Nat.mul_pos hp.pos hn)
  rw [factorial_mul_p (by omega) n, P_mul_p hp hmod n] at h1
  have h2 : a n * n.factorial = 3 ^ (n - 1) * P n := a_mul_factorial n hn
  have hpow3 : 3 ^ (p * n - 1) = 3 ^ ((p - 1) * n) * 3 ^ (n - 1) := by
    rw [← pow_add]; congr 1
    have h1 : (p - 1) * n + n = p * n := by
      calc (p - 1) * n + n = (p - 1 + 1) * n := by ring
        _ = p * n := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have hnat : a (p * n) * (∏ q ∈ Finset.range n, denBlock p q) =
      a n * 3 ^ ((p - 1) * n) * ∏ q ∈ Finset.range n, numBlock p q := by
    have hpos : 0 < p ^ n * n.factorial := mul_pos (pow_pos hp.pos n) (Nat.factorial_pos n)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc p ^ n * n.factorial * (a (p * n) * ∏ q ∈ Finset.range n, denBlock p q)
        = a (p * n) * (p ^ n * n.factorial * ∏ q ∈ Finset.range n, denBlock p q) := by ring
      _ = 3 ^ (p * n - 1) * (p ^ n * P n * ∏ q ∈ Finset.range n, numBlock p q) := h1
      _ = p ^ n * (3 ^ (n - 1) * P n) * (3 ^ ((p - 1) * n) * ∏ q ∈ Finset.range n, numBlock p q) := by
          rw [hpow3]; ring
      _ = p ^ n * (a n * n.factorial) * (3 ^ ((p - 1) * n) * ∏ q ∈ Finset.range n, numBlock p q) := by
          rw [← h2]
      _ = p ^ n * n.factorial * (a n * 3 ^ ((p - 1) * n) * ∏ q ∈ Finset.range n, numBlock p q) := by
          ring
  rw [← ZMod.natCast_eq_natCast_iff]
  have hcast := congr_arg (fun x : ℕ => (x : ZMod (p ^ 2))) hnat
  push_cast at hcast
  have hden_eq : (∏ q ∈ Finset.range n, (denBlock p q : ZMod (p ^ 2))) = (denBlock p 0 : ZMod (p ^ 2)) ^ n := by
    calc ∏ q ∈ Finset.range n, (denBlock p q : ZMod (p ^ 2))
        = ∏ _q ∈ Finset.range n, (denBlock p 0 : ZMod (p ^ 2)) :=
          Finset.prod_congr rfl fun q _ => denBlock_mod_sq hp (by omega) q
      _ = (denBlock p 0 : ZMod (p ^ 2)) ^ n := by simp
  have hnum_eq : (∏ q ∈ Finset.range n, (numBlock p q : ZMod (p ^ 2))) = (numBlock p 0 : ZMod (p ^ 2)) ^ n := by
    calc ∏ q ∈ Finset.range n, (numBlock p q : ZMod (p ^ 2))
        = ∏ _q ∈ Finset.range n, (numBlock p 0 : ZMod (p ^ 2)) :=
          Finset.prod_congr rfl fun q _ => numBlock_mod_sq hp hmod q
      _ = (numBlock p 0 : ZMod (p ^ 2)) ^ n := by simp
  rw [hden_eq, hnum_eq] at hcast
  push_cast
  calc (a (p * n) : ZMod (p ^ 2)) * (denBlock p 0 : ZMod (p ^ 2)) ^ n
      = (a n : ZMod (p ^ 2)) * (3 : ZMod (p ^ 2)) ^ ((p - 1) * n) * (numBlock p 0 : ZMod (p ^ 2)) ^ n := hcast
    _ = (a n : ZMod (p ^ 2)) * ((3 : ZMod (p ^ 2)) ^ (p - 1) * (numBlock p 0 : ZMod (p ^ 2))) ^ n := by
        rw [mul_pow, ← pow_mul]; ring

private lemma numBlock_zero_mod_p {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3]) :
    (numBlock p 0 : ZMod p) = (denBlock p 0 : ZMod p) := by
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  have : Fact p.Prime := ⟨hp⟩
  set t := (p - 1) / 3
  have ht_eq : 3 * t + 1 = p := by have : p % 3 = 1 := hmod; omega
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h0; have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h0); omega
  unfold numBlock denBlock
  push_cast
  apply Finset.prod_bij (fun r _ => ((3 * r + 1 : ℕ) : ZMod p).val)
  · intro r hr
    rw [Finset.mem_erase, Finset.mem_range] at hr
    rw [Finset.mem_Ico]
    refine ⟨Nat.pos_of_ne_zero ?_, ((3 * r + 1 : ℕ) : ZMod p).val_lt⟩
    intro h0
    have hd : p ∣ 3 * r + 1 := (ZMod.natCast_eq_zero_iff _ p).mp (by
      rw [← ZMod.natCast_zmod_val ((3 * r + 1 : ℕ) : ZMod p), h0, Nat.cast_zero])
    rcases hd with ⟨c, hc⟩
    have hc_lt : c < 3 := by nlinarith
    have hc_pos : 0 < c := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hc
    interval_cases c
    · apply hr.1; omega
    · omega
  · intro a ha b hb hab
    rw [Finset.mem_erase, Finset.mem_range] at ha hb
    have hz : ((3 * a + 1 : ℕ) : ZMod p) = ((3 * b + 1 : ℕ) : ZMod p) := by
      rw [← ZMod.natCast_zmod_val ((3 * a + 1 : ℕ) : ZMod p),
          ← ZMod.natCast_zmod_val ((3 * b + 1 : ℕ) : ZMod p), hab]
    push_cast at hz
    have hab' : (a : ZMod p) = (b : ZMod p) := mul_left_cancel₀ h3_ne (by linear_combination hz)
    have := congr_arg ZMod.val hab'
    simpa [ZMod.val_natCast_of_lt ha.2, ZMod.val_natCast_of_lt hb.2] using this
  · intro b hb
    rw [Finset.mem_Ico] at hb
    let y : ZMod p := (3 : ZMod p)⁻¹ * ((b : ZMod p) - 1)
    have hval : ((3 * y.val + 1 : ℕ) : ZMod p) = (b : ZMod p) := by
      push_cast; rw [ZMod.natCast_zmod_val]; dsimp [y]; simp [h3_ne]
    refine ⟨y.val, ?_, ?_⟩
    · rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨?_, y.val_lt⟩
      intro hyt
      rw [hyt, ht_eq, ZMod.natCast_self] at hval
      have := Nat.le_of_dvd hb.1 ((ZMod.natCast_eq_zero_iff b p).mp hval.symm)
      omega
    · rw [hval, ZMod.val_natCast_of_lt hb.2]
  · intro r _
    simp

private lemma padicValNat_le_of_dvd {p a b : ℕ} [Fact p.Prime] (hb : b ≠ 0) (h : a ∣ b) :
    padicValNat p a ≤ padicValNat p b := by
  by_cases ha : a = 0
  · subst ha; simp at h; exact absurd h hb
  · have hfact := (Nat.factorization_le_iff_dvd ha hb).mpr h p
    simpa [Nat.factorization_def _ Fact.out] using hfact

private lemma p_dvd_a_of_mod_gt {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3])
    {n : ℕ} (hgt : (p - 1) / 3 < n % p) : p ∣ a n := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  set t := (p - 1) / 3
  set m := n / p
  have hn_pos : 1 ≤ n := by
    have : 0 < n % p := by omega
    have := Nat.div_add_mod n p
    omega
  have ht_eq : 3 * t + 1 = p := by have : p % 3 = 1 := hmod; omega
  have h1 := a_mul_factorial n hn_pos
  have hvp_eq := congr_arg (padicValNat p) h1
  rw [padicValNat.mul (a_pos n hn_pos).ne' (Nat.factorial_ne_zero n),
      padicValNat.mul (pow_ne_zero _ (by decide)) (P_pos n).ne'] at hvp_eq
  have hvp3 : padicValNat p (3 ^ (n - 1)) = 0 := by
    apply padicValNat.eq_zero_of_not_dvd
    intro hd
    have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd)
    omega
  rw [hvp3, zero_add] at hvp_eq
  have hvp_fac : padicValNat p n.factorial = m + padicValNat p m.factorial := by
    have hmul : padicValNat p (m * p).factorial = m + padicValNat p m.factorial := by
      rw [mul_comm, factorial_mul_p (by omega) m]
      have hden_ne : (∏ q ∈ Finset.range m, denBlock p q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ => Finset.prod_ne_zero_iff.mpr fun r hr => by
          rw [Finset.mem_Ico] at hr; omega
      rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero m)) hden_ne,
        padicValNat.mul (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero m),
        padicValNat.prime_pow]
      have hden0 : padicValNat p (∏ q ∈ Finset.range m, denBlock p q) = 0 := by
        apply padicValNat.eq_zero_of_not_dvd
        intro hd
        rw [← ZMod.natCast_eq_zero_iff] at hd
        push_cast at hd
        rcases Finset.prod_eq_zero_iff.mp hd with ⟨q, _, hq⟩
        unfold denBlock at hq
        push_cast at hq
        rcases Finset.prod_eq_zero_iff.mp hq with ⟨r, hr, hr0⟩
        rw [Finset.mem_Ico] at hr
        have hpr : p ∣ r := by
          simp only [ZMod.natCast_self, mul_zero, zero_add] at hr0
          exact (ZMod.natCast_eq_zero_iff r p).mp hr0
        exact absurd (Nat.le_of_dvd hr.1 hpr) (by omega)
      rw [hden0]; omega
    rw [← hmul]
    have hstep : ∀ k, k < p → padicValNat p (m * p + k).factorial = padicValNat p (m * p).factorial := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show m * p + (k + 1) = (m * p + k) + 1 by omega, Nat.factorial_succ,
          padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
          padicValNat.eq_zero_of_not_dvd (by
            intro hd
            have : p ∣ k + 1 := (Nat.dvd_add_right (dvd_mul_left p m)).mp hd
            exact absurd (Nat.le_of_dvd (Nat.succ_pos k) this) (by omega)),
          zero_add, ih (by omega)]
    rw [show n = m * p + n % p by rw [mul_comm, Nat.div_add_mod]]
    exact hstep (n % p) (Nat.mod_lt n hp.pos)
  have hvp_P : m + 1 + padicValNat p (m + 1).factorial ≤ padicValNat p (P n) := by
    have hdvd_P : P (p * m + t + 1) ∣ P n := by
      unfold P
      have hle' : p * m + t + 1 ≤ n := by
        have h := Nat.div_add_mod n p
        change p * m + n % p = n at h
        omega
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.range_mono hle')
    have hmul_dvd : p ^ (m + 1) * P (m + 1) ∣ P (p * m + t + 1) := by
      unfold P
      have hsub : (Finset.range (m + 1)).image (fun i => i * p + t) ⊆ Finset.range (p * m + t + 1) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi ⊢
        nlinarith
      have hinj : Function.Injective (fun i : ℕ => i * p + t) := by
        intro a b hab
        dsimp only at hab
        exact Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
      have hprod_eq : ∏ k ∈ (Finset.range (m + 1)).image (fun i => i * p + t), (3 * k + 1) =
          p ^ (m + 1) * ∏ i ∈ Finset.range (m + 1), (3 * i + 1) := by
        rw [Finset.prod_image (fun a _ b _ h => hinj h)]
        rw [show p ^ (m + 1) = ∏ _i ∈ Finset.range (m + 1), p by simp, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl; intro i _; nlinarith
      rw [← hprod_eq]
      exact Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hfull := hmul_dvd.trans hdvd_P
    have hvp_le := padicValNat_le_of_dvd (p := p) (P_pos n).ne' hfull
    rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (P_pos (m + 1)).ne', padicValNat.prime_pow] at hvp_le
    have hfp := padicValNat_factorial_le_P p (m + 1) hp (by intro h; subst h; omega)
    omega
  have hfm_le : padicValNat p m.factorial ≤ padicValNat p (m + 1).factorial :=
    padicValNat_le_of_dvd (p := p) (Nat.factorial_ne_zero _) (Nat.factorial_dvd_factorial (Nat.le_succ m))
  have hge1 : 1 ≤ padicValNat p (a n) := by omega
  simpa using (padicValNat_dvd_iff_le (a_pos n hn_pos).ne').mpr hge1

private lemma p_dvd_a_of_not_excluded {p : ℕ} (hp : p.Prime) (hmod : p ≡ 1 [MOD 3])
    {n : ℕ} (hn : 1 ≤ n) (hndvd : ¬ p ∣ n) (hnex : ¬ excluded p n) : p ∣ a n := by
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  have : Fact p.Prime := ⟨hp⟩
  set t := (p - 1) / 3
  set k := n % p
  set m := n / p
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  by_cases hkt : t < k
  · exact p_dvd_a_of_mod_gt hp hmod hkt
  · push Not at hkt
    have hmp_gt : t < m % p := by
      by_contra hle
      push Not at hle
      apply hnex
      refine ⟨m % p, k, hle, hk_pos, hkt, ?_⟩
      change n % (p ^ 2) = (m % p * p + k) % (p ^ 2)
      have h1 : n = (m / p) * p ^ 2 + (m % p * p + k) := by
        have hm := Nat.div_add_mod m p
        have hnn := Nat.div_add_mod n p
        change p * m + k = n at hnn
        nlinarith
      rw [h1, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
    have hm_pos : 1 ≤ m := by
      have : 0 < m % p := by omega
      have := Nat.div_add_mod m p
      omega
    have hpm : p ∣ a m := p_dvd_a_of_mod_gt hp hmod hmp_gt
    have hvp_am : 1 ≤ padicValNat p (a m) :=
      (padicValNat_dvd_iff_le (a_pos m hm_pos).ne').mp (by simpa using hpm)
    have h1 := a_mul_factorial n hn
    have hvp_n := congr_arg (padicValNat p) h1
    rw [padicValNat.mul (a_pos n hn).ne' (Nat.factorial_ne_zero n),
        padicValNat.mul (pow_ne_zero _ (by decide)) (P_pos n).ne'] at hvp_n
    have h2 := a_mul_factorial m hm_pos
    have hvp_m := congr_arg (padicValNat p) h2
    rw [padicValNat.mul (a_pos m hm_pos).ne' (Nat.factorial_ne_zero m),
        padicValNat.mul (pow_ne_zero _ (by decide)) (P_pos m).ne'] at hvp_m
    have hvp3 : ∀ r, padicValNat p (3 ^ r) = 0 := fun r =>
      padicValNat.eq_zero_of_not_dvd fun hd => by
        have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd); omega
    rw [hvp3, zero_add] at hvp_n hvp_m
    have hvp_fac : padicValNat p n.factorial = m + padicValNat p m.factorial := by
      have hmul : padicValNat p (m * p).factorial = m + padicValNat p m.factorial := by
        rw [mul_comm, factorial_mul_p (by omega) m]
        have hden_ne : (∏ q ∈ Finset.range m, denBlock p q) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun q _ => Finset.prod_ne_zero_iff.mpr fun r hr => by
            rw [Finset.mem_Ico] at hr; omega
        rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero m)) hden_ne,
          padicValNat.mul (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero m),
          padicValNat.prime_pow]
        have hden0 : padicValNat p (∏ q ∈ Finset.range m, denBlock p q) = 0 := by
          apply padicValNat.eq_zero_of_not_dvd
          intro hd
          rw [← ZMod.natCast_eq_zero_iff] at hd
          push_cast at hd
          rcases Finset.prod_eq_zero_iff.mp hd with ⟨q, _, hq⟩
          unfold denBlock at hq
          push_cast at hq
          rcases Finset.prod_eq_zero_iff.mp hq with ⟨r, hr, hr0⟩
          rw [Finset.mem_Ico] at hr
          have hpr : p ∣ r := by
            simp only [ZMod.natCast_self, mul_zero, zero_add] at hr0
            exact (ZMod.natCast_eq_zero_iff r p).mp hr0
          exact absurd (Nat.le_of_dvd hr.1 hpr) (by omega)
        rw [hden0]; omega
      rw [← hmul]
      have hstep : ∀ j, j < p → padicValNat p (m * p + j).factorial = padicValNat p (m * p).factorial := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show m * p + (j + 1) = (m * p + j) + 1 by omega, Nat.factorial_succ,
            padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _),
            padicValNat.eq_zero_of_not_dvd (by
              intro hd
              exact absurd (Nat.le_of_dvd (Nat.succ_pos j) ((Nat.dvd_add_right (dvd_mul_left p m)).mp hd)) (by omega)),
            zero_add, ih (by omega)]
      rw [show n = m * p + k by rw [mul_comm, Nat.div_add_mod]]
      exact hstep k (Nat.mod_lt n hp.pos)
    have hvp_P : m + padicValNat p (P m) ≤ padicValNat p (P n) := by
      have hdvd : P (p * m) ∣ P n := Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.range_mono (Nat.mul_div_le n p))
      have hle := padicValNat_le_of_dvd (p := p) (P_pos n).ne' hdvd
      rw [P_mul_p hp hmod m] at hle
      have hnum_ne : (∏ q ∈ Finset.range m, numBlock p q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q _ => Finset.prod_ne_zero_iff.mpr fun r _ => Nat.succ_ne_zero _
      rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (P_pos m).ne') hnum_ne,
        padicValNat.mul (pow_ne_zero _ hp.ne_zero) (P_pos m).ne', padicValNat.prime_pow] at hle
      omega
    have hge1 : 1 ≤ padicValNat p (a n) := by omega
    simpa using (padicValNat_dvd_iff_le (a_pos n hn).ne').mpr hge1

private theorem sol_main :
    ∀ p n : ℕ, p.Prime → p ≡ 1 [MOD 3] → 0 < n → ¬ excluded p n →
      a (p * n) ≡ a n [MOD p ^ 2] := by
  intro p n hp hmod hn hnex
  have hp7 : 7 ≤ p := p_ge_seven hp hmod
  have : Fact p.Prime := ⟨hp⟩
  have hcong := a_mul_p_eq hp hmod hn
  have hcop_den : Nat.Coprime (denBlock p 0) (p ^ 2) := by
    apply Nat.Coprime.pow_right 2
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    unfold denBlock at hd
    rw [← ZMod.natCast_eq_zero_iff] at hd
    push_cast at hd
    rcases Finset.prod_eq_zero_iff.mp hd with ⟨r, hr, h0⟩
    rw [Finset.mem_Ico] at hr
    simp only [zero_mul, zero_add] at h0
    exact absurd (Nat.le_of_dvd hr.1 ((ZMod.natCast_eq_zero_iff r p).mp h0)) (by omega)
  have hratio_mod_p : 3 ^ (p - 1) * numBlock p 0 ≡ denBlock p 0 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one (by
      intro h0
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h0)
      omega), one_mul]
    exact numBlock_zero_mod_p hp hmod
  have hd_unit : IsUnit (denBlock p 0 : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hcop_den
  rcases hd_unit with ⟨u, hu⟩
  set c : ZMod (p ^ 2) := (3 ^ (p - 1) * numBlock p 0 : ZMod (p ^ 2)) * (u⁻¹ : ZMod (p ^ 2))
  have hc_sub : ∃ w : ZMod (p ^ 2), c = 1 + (p : ZMod (p ^ 2)) * w := by
    have hp_eq : (p : ℤ) ∣ (3 ^ (p - 1) * numBlock p 0 : ℤ) - (denBlock p 0 : ℤ) := by
      have hsub := (Int.natCast_modEq_iff.mpr hratio_mod_p).symm.dvd
      simpa [Nat.cast_mul, Nat.cast_pow] using hsub
    rcases hp_eq with ⟨k, hk⟩
    have h1 : (3 ^ (p - 1) * numBlock p 0 : ZMod (p ^ 2)) - (denBlock p 0 : ZMod (p ^ 2)) =
        (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
      have := congr_arg (fun z : ℤ => (z : ZMod (p ^ 2))) hk
      push_cast at this
      exact this
    refine ⟨(k : ZMod (p ^ 2)) * (u⁻¹ : ZMod (p ^ 2)), ?_⟩
    have : c - 1 = ((3 ^ (p - 1) * numBlock p 0 : ZMod (p ^ 2)) - (denBlock p 0 : ZMod (p ^ 2))) * (u⁻¹ : ZMod (p ^ 2)) := by
      dsimp [c]
      rw [← hu]
      simp [sub_mul]
    rw [h1, mul_assoc] at this
    linear_combination this
  rcases hc_sub with ⟨w, hw⟩
  have hcpow_all : ∀ k : ℕ, (1 + (p : ZMod (p ^ 2)) * w) ^ k =
      1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * w := by
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      rw [← sq, ← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 2)
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ (1 + (p : ZMod (p ^ 2)) * w) m, ih]
      push_cast
      linear_combination (m : ZMod (p ^ 2)) * w * w * hp2
  have hcpow : c ^ n = 1 + (n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * w := by
    rw [hw]; exact hcpow_all n
  have hrel : (a (p * n) : ZMod (p ^ 2)) = (a n : ZMod (p ^ 2)) * c ^ n := by
    have hcast : (a (p * n) : ZMod (p ^ 2)) * ((u : ZMod (p ^ 2)) ^ n) =
        (a n : ZMod (p ^ 2)) * ((3 ^ (p - 1) * numBlock p 0 : ZMod (p ^ 2)) ^ n) := by
      have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
      push_cast at h
      rw [hu]
      exact h
    have hmul := congr_arg (fun z : ZMod (p ^ 2) => z * (((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) ^ n)) hcast
    have hcancel : (u : ZMod (p ^ 2)) * ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) = 1 := by
      exact_mod_cast Units.mul_inv u
    rw [mul_assoc, ← mul_pow, hcancel, one_pow, mul_one, mul_assoc, ← mul_pow] at hmul
    simpa [c] using hmul
  rw [← ZMod.natCast_eq_natCast_iff, hrel, hcpow]
  by_cases hdn : p ∣ n
  · rcases hdn with ⟨q, rfl⟩
    have hzero : ((p * q : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      push_cast
      rw [show (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
        ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) by push_cast; ring, ZMod.natCast_self, zero_mul]
    rw [hzero, zero_mul, add_zero, mul_one]
  · have hda : p ∣ a n := p_dvd_a_of_not_excluded hp hmod hn hdn hnex
    rcases hda with ⟨q, hq⟩
    rw [hq]
    push_cast
    have hzero : (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) *
        ((n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * w) = 0 := by
      rw [show (p : ZMod (p ^ 2)) * (q : ZMod (p ^ 2)) *
          ((n : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * w) =
          ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * ((q : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) * w) by push_cast; ring,
          ZMod.natCast_self, zero_mul]
    rw [mul_add, mul_one, hzero, add_zero]

end OMA.S_oeis_a034171_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a034171_c2.main :=
  OMA.S_oeis_a034171_c2.sol_main