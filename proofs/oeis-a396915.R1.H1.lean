-- Credit: @CainMinami
import OMAReductions.R_oeis_a396915_R1

namespace OeisA396915H1

open Filter Finset BigOperators ArithmeticFunction

/-- The quadratic polynomial `44 n^2 + 16 n + 1`. -/
def qf (n : ℕ) : ℕ := 44 * n ^ 2 + 16 * n + 1

/-- Roots of `qf` modulo `p` as residues in `[0, p)`. -/
def rootsNat (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter fun r => p ∣ qf r

/-- Number of roots of `qf` modulo `p`. -/
def rho (p : ℕ) : ℕ := (rootsNat p).card

/-- Quadratic character modulo 5. -/
def chi5 (n : ℕ) : ℤ :=
  if n % 5 = 0 then 0 else if n % 5 = 1 ∨ n % 5 = 4 then 1 else -1

lemma chi5_mul (a b : ℕ) : chi5 (a * b) = chi5 a * chi5 b := by
  unfold chi5
  have h : (a * b) % 5 = ((a % 5) * (b % 5)) % 5 := Nat.mul_mod a b 5
  rw [h]
  have ha : a % 5 < 5 := Nat.mod_lt a (by decide)
  have hb : b % 5 < 5 := Nat.mod_lt b (by decide)
  interval_cases (a % 5) <;> interval_cases (b % 5) <;> decide

lemma chi5_abs_le_one (n : ℕ) : |(chi5 n : ℝ)| ≤ 1 := by
  unfold chi5
  split_ifs <;> norm_num

lemma rho_two : rho 2 = 0 := by decide
lemma rho_five : rho 5 = 1 := by decide
lemma rho_eleven : rho 11 = 1 := by decide

lemma rootsNat_card_eq_zmod (p : ℕ) [NeZero p] :
    rho p = (Finset.univ.filter fun r : ZMod p => (44 : ZMod p) * r ^ 2 + 16 * r + 1 = 0).card := by
  unfold rho rootsNat
  refine Finset.card_bij (fun r _ => (r : ZMod p)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hr ⊢
    have h0 : ((qf r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (qf r) p).mpr hr.2
    unfold qf at h0
    push_cast at h0
    exact h0
  · intro r1 hr1 r2 hr2 h
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hmod := (ZMod.natCast_eq_natCast_iff' r1 r2 p).mp h
    rw [Nat.mod_eq_of_lt hr1.1, Nat.mod_eq_of_lt hr2.1] at hmod
    exact hmod
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨y.val, ?_, ZMod.natCast_zmod_val y⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt y, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    unfold qf
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact hy

lemma leg5_1 : @legendreSym 5 ⟨by decide⟩ 1 = 1 := by decide
lemma leg5_2 : @legendreSym 5 ⟨by decide⟩ 2 = -1 := by decide
lemma leg5_3 : @legendreSym 5 ⟨by decide⟩ 3 = -1 := by decide
lemma leg5_4 : @legendreSym 5 ⟨by decide⟩ 4 = 1 := by decide

lemma legendreSym_five_eq_chi5 [Fact (Nat.Prime 5)] (p : ℕ) (hp : p.Prime) (hp5 : p ≠ 5) :
    legendreSym 5 (p : ℤ) = chi5 p := by
  have hmod : legendreSym 5 (p : ℤ) = legendreSym 5 ((p % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod 5 (p : ℤ)]
    have : (p : ℤ) % (5 : ℕ) = ((p % 5 : ℕ) : ℤ) := by omega
    rw [this]
  rw [hmod]
  have hlt : p % 5 < 5 := Nat.mod_lt p (by decide)
  have hne0 : p % 5 ≠ 0 := by
    intro h0
    rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5
    · omega
    · exact hp5 h5.symm
  unfold chi5
  interval_cases h : p % 5
  · omega
  · convert leg5_1 <;> decide
  · convert leg5_2 <;> decide
  · convert leg5_3 <;> decide
  · convert leg5_4 <;> decide

lemma rho_eq_one_add_chi5 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5) (hp11 : p ≠ 11) :
    (rho p : ℤ) = 1 + chi5 p := by
  classical
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h11_ne : (11 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp h
    rcases (by decide : Nat.Prime 11).eq_one_or_self_of_dvd p hd with h1 | h2
    · exact absurd h1 hp.ne_one
    · exact hp11 h2
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    rcases Nat.prime_two.eq_one_or_self_of_dvd p hd with h1 | h2
    · exact absurd h1 hp.ne_one
    · exact hp2 h2
  have h5_ne : (5 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (ZMod.natCast_eq_zero_iff 5 p).mp h
    rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hd with h1 | h2
    · exact absurd h1 hp.ne_one
    · exact hp5 h2
  have h22_ne : (22 : ZMod p) ≠ 0 := by
    have : (22 : ZMod p) = 2 * 11 := by norm_num
    rw [this]
    exact mul_ne_zero h2_ne h11_ne
  have hcard : rho p = (Finset.univ.filter fun y : ZMod p => y ^ 2 = 5).card := by
    rw [rootsNat_card_eq_zmod p]
    refine Finset.card_bij (fun r _ => (22 : ZMod p) * r + 4) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have h1 : (11 : ZMod p) * (44 * r ^ 2 + 16 * r + 1) = (22 * r + 4) ^ 2 - 5 := by ring
      rw [hr, mul_zero] at h1
      exact sub_eq_zero.mp h1.symm
    · intro r1 _ r2 _ h
      have hsub : (22 : ZMod p) * (r1 - r2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp hsub with h22 | hdiff
      · exact absurd h22 h22_ne
      · exact sub_eq_zero.mp hdiff
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨(22 : ZMod p)⁻¹ * (y - 4), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h22y : (22 : ZMod p) * ((22 : ZMod p)⁻¹ * (y - 4)) + 4 = y := by
          rw [← mul_assoc, mul_inv_cancel₀ h22_ne, one_mul, sub_add_cancel]
        have h1 : (11 : ZMod p) * (44 * ((22 : ZMod p)⁻¹ * (y - 4)) ^ 2 +
            16 * ((22 : ZMod p)⁻¹ * (y - 4)) + 1) =
            (22 * ((22 : ZMod p)⁻¹ * (y - 4)) + 4) ^ 2 - 5 := by ring
        rw [h22y, hy, sub_self] at h1
        rcases mul_eq_zero.mp h1 with h11 | h0
        · exact absurd h11 h11_ne
        · exact h0
      · rw [← mul_assoc, mul_inv_cancel₀ h22_ne, one_mul, sub_add_cancel]
  have hqr := legendreSym.quadratic_reciprocity hp2 (by decide : (5 : ℕ) ≠ 2) hp5
  have hpow : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
    have : p / 2 * (5 / 2) = 2 * (p / 2) := by omega
    rw [this, pow_mul]
    norm_num
  rw [hpow] at hqr
  have hleg5 : legendreSym 5 (p : ℤ) = chi5 p := legendreSym_five_eq_chi5 p hp hp5
  have hlegp : legendreSym p (5 : ℤ) = chi5 p := by
    rw [hleg5] at hqr
    have hqr' : chi5 p * legendreSym p (5 : ℤ) = 1 := by simpa using hqr
    have hchi_sq : chi5 p * chi5 p = 1 := by
      have hne0 : p % 5 ≠ 0 := by
        intro h0
        rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h0) with h1 | h5
        · omega
        · exact hp5 h5.symm
      unfold chi5
      split_ifs <;> simp_all
    calc legendreSym p (5 : ℤ) = (chi5 p * chi5 p) * legendreSym p (5 : ℤ) := by rw [hchi_sq, one_mul]
      _ = chi5 p * (chi5 p * legendreSym p (5 : ℤ)) := by ring
      _ = chi5 p * 1 := by rw [hqr']
      _ = chi5 p := mul_one _
  rw [hcard]
  by_cases hsq : IsSquare (5 : ZMod p)
  · have hleg1 : legendreSym p (5 : ℤ) = 1 :=
      (legendreSym.eq_one_iff p (by simpa using h5_ne)).mpr (by simpa using hsq)
    have hchi1 : chi5 p = 1 := hlegp.symm.trans hleg1
    rw [hchi1]
    rcases hsq with ⟨a, ha⟩
    have ha_sq : a ^ 2 = 5 := by rw [sq, ← ha]
    have ha_ne : a ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by decide)] at ha_sq
      exact h5_ne ha_sq.symm
    have hne : a ≠ -a := by
      intro h
      have h2a : (2 : ZMod p) * a = 0 := by
        calc (2 : ZMod p) * a = a + a := two_mul a
          _ = a + (-a) := by rw [← h]
          _ = 0 := add_neg_cancel a
      rcases mul_eq_zero.mp h2a with h2 | ha0
      · exact h2_ne h2
      · exact ha_ne ha0
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 5) = {a, -a} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      rw [← ha_sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hne]
    norm_num
  · have hlegm1 : legendreSym p (5 : ℤ) = -1 :=
      (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsq)
    have hchim1 : chi5 p = -1 := hlegp.symm.trans hlegm1
    rw [hchim1]
    have hset : (Finset.univ.filter fun y : ZMod p => y ^ 2 = 5) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hy
      exact hsq ⟨y, by rw [← sq, hy]⟩
    rw [hset, Finset.card_empty]
    norm_num

lemma rho_le_two (p : ℕ) (hp : p.Prime) : rho p ≤ 2 := by
  by_cases h2 : p = 2
  · subst h2; rw [rho_two]; decide
  by_cases h5 : p = 5
  · subst h5; rw [rho_five]; decide
  by_cases h11 : p = 11
  · subst h11; rw [rho_eleven]; decide
  have h := rho_eq_one_add_chi5 p hp h2 h5 h11
  have hc : chi5 p ≤ 1 := by unfold chi5; split_ifs <;> norm_num
  omega

lemma rho_lt_self (p : ℕ) (hp : p.Prime) : rho p < p := by
  by_cases h2 : p = 2
  · subst h2; rw [rho_two]; decide
  by_cases h3 : p = 3
  · subst h3
    have h := rho_eq_one_add_chi5 3 hp (by decide) (by decide) (by decide)
    have : chi5 3 = -1 := by decide
    omega
  have hle := rho_le_two p hp
  have hp4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp (by decide)
  have hp2 : 2 ≤ p := hp.two_le
  omega

lemma card_Icc_filter_zmod_eq (N K : ℕ) (hK : 0 < K) (a : ZMod K) :
    let c := ((Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod K) = a).card
    |(c : ℝ) - (N : ℝ) / K| ≤ 1 := by
  intro c
  set q := N / K
  set r := N % K
  have hN : N = q * K + r := by
    have h1 : K * q + r = N := Nat.div_add_mod N K
    rw [Nat.mul_comm] at h1
    exact h1.symm
  have hr : r < K := Nat.mod_lt N hK
  have : NeZero K := ⟨hK.ne'⟩
  set a0 := if a.val = 0 then K else a.val
  have ha0_pos : 1 ≤ a0 := by dsimp [a0]; split_ifs <;> omega
  have ha0_le : a0 ≤ K := by
    dsimp [a0]; split_ifs
    · exact le_rfl
    · exact (ZMod.val_lt a).le
  have ha0_cast : (a0 : ZMod K) = a := by
    dsimp [a0]; split_ifs with h
    · rw [ZMod.natCast_self]
      exact ((ZMod.val_eq_zero a).mp h).symm
    · exact ZMod.natCast_zmod_val a
  have hiff : ∀ n : ℕ, (n : ZMod K) = a ↔ n % K = a0 % K := by
    intro n
    rw [← ha0_cast, ZMod.natCast_eq_natCast_iff']
  have hlow : q ≤ c := by
    have hsub : (Finset.range q).image (fun j => j * K + a0) ⊆
        (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod K) = a) := by
      intro n hn
      rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩
      rw [Finset.mem_range] at hj
      rw [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · have : (j + 1) * K ≤ q * K := Nat.mul_le_mul_right K hj
        nlinarith
      · rw [hiff, Nat.mul_add_mod_self_right]
    have hinj : Set.InjOn (fun j => j * K + a0) (Finset.range q : Set ℕ) := by
      intro j1 _ j2 _ h
      dsimp only at h
      have h1 : j1 * K = j2 * K := by omega
      exact Nat.eq_of_mul_eq_mul_right hK h1
    calc q = (Finset.range q).card := (Finset.card_range q).symm
      _ = ((Finset.range q).image (fun j => j * K + a0)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ c := Finset.card_le_card hsub
  have hhigh : c ≤ q + 1 := by
    have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ZMod K) = a) ⊆
        (Finset.range (q + 1)).image (fun j => j * K + a0) := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rw [hiff] at hn
      have ha0_mod : a0 % K = if a0 = K then 0 else a0 := by
        split_ifs with h
        · rw [h, Nat.mod_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hn_ge : a0 ≤ n := by
        by_contra hlt
        push Not at hlt
        have : n % K = n := Nat.mod_eq_of_lt (by omega)
        rw [this, ha0_mod] at hn
        split_ifs at hn <;> omega
      have hdvd : K ∣ (n - a0) := by
        have hme : a0 ≡ n [MOD K] := hn.2.symm
        exact (Nat.modEq_iff_dvd' hn_ge).mp hme
      rcases hdvd with ⟨j, hj⟩
      have hnj : n = j * K + a0 := by
        have hmul : K * j = j * K := Nat.mul_comm K j
        omega
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, hnj.symm⟩
      by_contra hge
      push Not at hge
      have : (q + 1) * K ≤ j * K := Nat.mul_le_mul_right K hge
      nlinarith
    calc c ≤ ((Finset.range (q + 1)).image (fun j => j * K + a0)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (q + 1)).card := Finset.card_image_le
      _ = q + 1 := Finset.card_range (q + 1)
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hq_le : (q : ℝ) ≤ (N : ℝ) / K := by
    rw [le_div_iff₀ hKpos]
    exact_mod_cast Nat.div_mul_le_self N K
  have hdiv_lt : (N : ℝ) / K < (q : ℝ) + 1 := by
    rw [div_lt_iff₀ hKpos]
    have : N < (q + 1) * K := by nlinarith
    exact_mod_cast this
  have hc_low : (q : ℝ) ≤ c := by exact_mod_cast hlow
  have hc_high : (c : ℝ) ≤ q + 1 := by exact_mod_cast hhigh
  rw [abs_le]
  constructor <;> linarith

/-- CRT counting for `n ∈ [1, N]` with `n ≡ r (mod M)` and `∀ p ∈ S, p ∣ qf n`. -/
lemma card_Icc_filter_crt (N M r : ℕ) (hM : 0 < M) (S : Finset ℕ)
    (hSp : ∀ p ∈ S, p.Prime) (hScop : ∀ p ∈ S, p.Coprime M) :
    let A := ((Finset.Icc 1 N).filter fun n => n % M = r % M ∧ ∀ p ∈ S, p ∣ qf n).card
    |(A : ℝ) - ((N : ℝ) / M) * ∏ p ∈ S, ((rho p : ℝ) / p)| ≤ ∏ p ∈ S, (rho p : ℝ) := by
  classical
  intro A
  set d := ∏ p ∈ S, p
  have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hSp p hp).pos
  have hcrt : ∀ (T : Finset ℕ), (∀ p ∈ T, p.Prime) → (∀ p ∈ T, p.Coprime M) →
      let dT := ∏ p ∈ T, p
      ∃ G : Finset (ZMod (M * dT)),
        G.card = ∏ p ∈ T, rho p ∧
        ∀ n : ℕ, ((n : ZMod (M * dT)) ∈ G ↔ n % M = r % M ∧ ∀ p ∈ T, p ∣ qf n) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ _
      dsimp only
      rw [Finset.prod_empty, mul_one, Finset.prod_empty]
      refine ⟨{(r : ZMod M)}, Finset.card_singleton _, fun n => ?_⟩
      simp only [Finset.mem_singleton, Finset.notMem_empty, false_implies, implies_true, and_true]
      exact ZMod.natCast_eq_natCast_iff' n r M
    | @insert q T hq ih =>
      intro hTp hTcop
      dsimp only
      rw [Finset.prod_insert hq, Finset.prod_insert hq]
      have hTp' : ∀ p ∈ T, p.Prime := fun p hp => hTp p (Finset.mem_insert_of_mem hp)
      have hTcop' : ∀ p ∈ T, p.Coprime M := fun p hp => hTcop p (Finset.mem_insert_of_mem hp)
      obtain ⟨GT, hGT_card, hGT_iff⟩ := ih hTp' hTcop'
      have hq_prime : q.Prime := hTp q (Finset.mem_insert_self q T)
      have : NeZero q := ⟨hq_prime.ne_zero⟩
      have hq_cop_M : q.Coprime M := hTcop q (Finset.mem_insert_self q T)
      have hq_cop_dT : q.Coprime (∏ p ∈ T, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes hq_prime (hTp' p hp)).mpr (fun heq => hq (heq ▸ hp))
      have hcop : (M * ∏ p ∈ T, p).Coprime q := hq_cop_M.symm.mul_left hq_cop_dT.symm
      have hmul_eq : M * (q * ∏ p ∈ T, p) = (M * ∏ p ∈ T, p) * q := by ring
      let e1 : ZMod (M * (q * ∏ p ∈ T, p)) ≃+* ZMod ((M * ∏ p ∈ T, p) * q) :=
        ZMod.ringEquivCongr hmul_eq
      let e2 : ZMod ((M * ∏ p ∈ T, p) * q) ≃+* ZMod (M * ∏ p ∈ T, p) × ZMod q :=
        ZMod.chineseRemainder hcop
      let e := e1.trans e2
      let rq : Finset (ZMod q) := Finset.univ.filter fun x : ZMod q =>
        (44 : ZMod q) * x ^ 2 + 16 * x + 1 = 0
      let G := (GT ×ˢ rq).map e.symm.toEquiv.toEmbedding
      refine ⟨G, ?_, fun n => ?_⟩
      · rw [Finset.card_map, Finset.card_product, hGT_card, ← rootsNat_card_eq_zmod q]
        ring
      · have he_nat : e (n : ZMod (M * (q * ∏ p ∈ T, p))) = ((n : ZMod (M * ∏ p ∈ T, p)), (n : ZMod q)) := by
          change e2 (e1 (n : ZMod (M * (q * ∏ p ∈ T, p)))) = _
          rw [map_natCast, map_natCast]
          rfl
        have hmem : (n : ZMod (M * (q * ∏ p ∈ T, p))) ∈ G ↔
            e (n : ZMod (M * (q * ∏ p ∈ T, p))) ∈ GT ×ˢ rq := by
          simp only [G, Finset.mem_map, RingEquiv.toEquiv_eq_coe, Equiv.toEmbedding_apply,
            EquivLike.coe_coe]
          constructor
          · rintro ⟨x, hx, hxeq⟩
            rw [← hxeq, e.apply_symm_apply]
            exact hx
          · intro hx
            exact ⟨e (n : ZMod (M * (q * ∏ p ∈ T, p))), hx, e.symm_apply_apply _⟩
        have hrq_iff : (n : ZMod q) ∈ rq ↔ q ∣ qf n := by
          simp only [rq, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← ZMod.natCast_eq_zero_iff]
          unfold qf
          push_cast
          rfl
        rw [hmem, he_nat, Finset.mem_product, hGT_iff, hrq_iff]
        simp only [Finset.mem_insert, forall_eq_or_imp]
        tauto
  obtain ⟨G, hG_card, hG_iff⟩ := hcrt S hSp hScop
  have hpart : A = ∑ a ∈ G, ((Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod (M * d)) = a).card := by
    have hEq : (Finset.Icc 1 N).filter (fun n => n % M = r % M ∧ ∀ p ∈ S, p ∣ qf n) =
        G.biUnion (fun a => (Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod (M * d)) = a) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨hn, hcond⟩
        exact ⟨(n : ZMod (M * d)), (hG_iff n).mpr hcond, hn, rfl⟩
      · rintro ⟨a, ha, hn, hna⟩
        exact ⟨hn, (hG_iff n).mp (hna ▸ ha)⟩
    have hdisj : Set.PairwiseDisjoint (G : Set (ZMod (M * d)))
        (fun a => (Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod (M * d)) = a) := by
      intro a1 _ a2 _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      simp only [Finset.mem_filter] at hn1 hn2
      exact hne (hn1.2.symm.trans hn2.2)
    change ((Finset.Icc 1 N).filter _).card = _
    rw [hEq, Finset.card_biUnion hdisj]
  have hMd_pos : 0 < M * d := Nat.mul_pos hM hd_pos
  have hmain : ((N : ℝ) / M) * ∏ p ∈ S, ((rho p : ℝ) / p) =
      ∑ _a ∈ G, ((N : ℝ) / ((M * d : ℕ) : ℝ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hG_card, Finset.prod_div_distrib]
    push_cast
    rw [show (∏ p ∈ S, (p : ℝ)) = (d : ℝ) by simp [d]]
    ring
  rw [hpart, hmain]
  push_cast
  rw [← Finset.sum_sub_distrib]
  have hstep : |∑ a ∈ G, ((((Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod (M * d)) = a).card : ℝ) -
      (N : ℝ) / ((M * d : ℕ) : ℝ))| ≤ ∏ p ∈ S, (rho p : ℝ) := by
    calc |∑ a ∈ G, ((((Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod (M * d)) = a).card : ℝ) -
            (N : ℝ) / ((M * d : ℕ) : ℝ))|
        ≤ ∑ a ∈ G, |((((Finset.Icc 1 N).filter fun n : ℕ => (n : ZMod (M * d)) = a).card : ℝ) -
            (N : ℝ) / ((M * d : ℕ) : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ G, (1 : ℝ) := Finset.sum_le_sum fun a _ =>
            card_Icc_filter_zmod_eq N (M * d) hMd_pos a
      _ = (G.card : ℝ) := by simp
      _ = ∏ p ∈ S, (rho p : ℝ) := by rw [hG_card]; push_cast; rfl
  simpa only [Nat.cast_mul] using hstep

-- ============================================================================
-- MODULE 2: Elementary Mertens 1st theorem + chi5 Mertens cancellation
-- ============================================================================

lemma sum_log_Icc_bounds (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - n ≤ ∑ k ∈ Finset.Icc 1 n, Real.log k ∧
    ∑ k ∈ Finset.Icc 1 n, Real.log k ≤ (n : ℝ) * Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hsum : ∑ k ∈ Finset.Icc 1 (m + 1), Real.log k =
        (∑ k ∈ Finset.Icc 1 m, Real.log k) + Real.log (m + 1 : ℕ) := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      ring
    rw [hsum]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    constructor
    · have hlog : (m : ℝ) * (Real.log (m + 1 : ℕ) - Real.log m) ≤ 1 := by
        rw [← Real.log_div hm1_pos.ne' hm_pos.ne']
        have h1 : Real.log (((m + 1 : ℕ) : ℝ) / m) ≤ ((m + 1 : ℕ) : ℝ) / m - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
        have h2 : (m : ℝ) * (((m + 1 : ℕ) : ℝ) / m - 1) = 1 := by
          push_cast; field_simp; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hm_pos.le]
      push_cast at hlog ⊢
      linarith [ih.1]
    · have hle : Real.log m ≤ Real.log (m + 1 : ℕ) :=
        Real.log_le_log hm_pos (by exact_mod_cast Nat.le_succ m)
      have hmul : (m : ℝ) * Real.log m ≤ (m : ℝ) * Real.log (m + 1 : ℕ) :=
        mul_le_mul_of_nonneg_left hle hm_pos.le
      push_cast at hmul ⊢
      linarith [ih.2]

lemma sum_vonMangoldt_Icc_le (n : ℕ) :
    ∑ d ∈ Finset.Icc 1 n, Λ d ≤ 6 * (n : ℝ) := by
  have h1 : ∑ d ∈ Finset.Icc 1 n, Λ d = Chebyshev.psi n := by
    rw [Chebyshev.psi]
    have hfl : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
    rw [hfl]
    congr 1
  rw [h1]
  have hpsi := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

lemma sum_mul_log_eq (g : ℕ → ℝ) (hg : ∀ a b, g (a * b) = g a * g b) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k * Real.log k =
      ∑ d ∈ Finset.Icc 1 n, g d * Λ d * ∑ m ∈ Finset.Icc 1 (n / d), g m := by
  have hL : ∑ k ∈ Finset.Icc 1 n, g k * Real.log k =
      ∑ k ∈ Finset.Icc 1 n, ∑ d ∈ k.divisors, g k * Λ d := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  rw [hL, Finset.sum_sigma']
  have hR : ∑ d ∈ Finset.Icc 1 n, g d * Λ d * ∑ m ∈ Finset.Icc 1 (n / d), g m =
      ∑ p ∈ (Finset.Icc 1 n).sigma (fun d => Finset.Icc 1 (n / d)), g p.1 * Λ p.1 * g p.2 := by
    have h1 : ∑ d ∈ Finset.Icc 1 n, g d * Λ d * ∑ m ∈ Finset.Icc 1 (n / d), g m =
        ∑ d ∈ Finset.Icc 1 n, ∑ m ∈ Finset.Icc 1 (n / d), g d * Λ d * g m :=
      Finset.sum_congr rfl fun d _ => Finset.mul_sum _ _ _
    rw [h1, Finset.sum_sigma']
  rw [hR]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkn⟩, hdvd, hk0⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
    have hd_le_k : d ≤ k := Nat.le_of_dvd (by omega) hdvd
    refine ⟨⟨hd_pos, hd_le_k.trans hkn⟩, ?_, Nat.div_le_div_right hkn⟩
    exact Nat.div_pos hd_le_k hd_pos
  · rintro ⟨k1, d1⟩ hp1 ⟨k2, d2⟩ hp2 heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hd, hdiv⟩
    subst hd
    have hk1 : d1 * (k1 / d1) = k1 := Nat.mul_div_cancel' hp1.2.1
    have hk2 : d1 * (k2 / d1) = k2 := Nat.mul_div_cancel' hp2.2.1
    have : k1 = k2 := by rw [← hk1, ← hk2, hdiv]
    subst this; rfl
  · rintro ⟨d, m⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hd1, hdn⟩, ⟨hm1, hmd⟩⟩
    have hdm_le : d * m ≤ n := by
      calc d * m ≤ d * (n / d) := Nat.mul_le_mul_left d hmd
        _ ≤ n := Nat.mul_div_le n d
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨by nlinarith, hdm_le⟩, dvd_mul_right d m, by nlinarith⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      exact Nat.mul_div_cancel_left m (by omega)
  · rintro ⟨k, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    have hk : d * (k / d) = k := Nat.mul_div_cancel' hp.2.1
    conv_lhs => rw [← hk, hg]
    ring

lemma sum_mul_log_div_eq (g : ℕ → ℝ) (hg : ∀ a b, g (a * b) = g a * g b) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k * Real.log k / k =
      ∑ d ∈ Finset.Icc 1 n, (g d * Λ d / d) * ∑ m ∈ Finset.Icc 1 (n / d), g m / m := by
  have hg' : ∀ a b, (if a * b = 0 then (0 : ℝ) else g (a * b) / (a * b : ℕ)) =
      (if a = 0 then 0 else g a / a) * (if b = 0 then 0 else g b / b) := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    have hab : a * b ≠ 0 := mul_ne_zero ha hb
    simp only [ha, hb, hab, ↓reduceIte, hg, Nat.cast_mul]
    ring
  have h := sum_mul_log_eq (fun k => if k = 0 then 0 else g k / k) hg' n
  have hL : ∑ k ∈ Finset.Icc 1 n, (if k = 0 then 0 else g k / k) * Real.log k =
      ∑ k ∈ Finset.Icc 1 n, g k * Real.log k / k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
    simp [hk0]; ring
  have hR : ∑ d ∈ Finset.Icc 1 n, (if d = 0 then 0 else g d / d) * Λ d *
      ∑ m ∈ Finset.Icc 1 (n / d), (if m = 0 then 0 else g m / m) =
      ∑ d ∈ Finset.Icc 1 n, (g d * Λ d / d) * ∑ m ∈ Finset.Icc 1 (n / d), g m / m := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := by rw [Finset.mem_Icc] at hd; omega
    simp only [hd0, ↓reduceIte]
    have hm : ∑ m ∈ Finset.Icc 1 (n / d), (if m = 0 then 0 else g m / m) =
        ∑ m ∈ Finset.Icc 1 (n / d), g m / m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by rw [Finset.mem_Icc] at hm; omega
      simp [hm0]
    rw [hm]; ring
  rw [← hL, ← hR]
  exact h

lemma mertens_vonMangoldt (n : ℕ) (hn : 1 ≤ n) :
    |∑ d ∈ Finset.Icc 1 n, Λ d / d - Real.log n| ≤ 7 := by
  have h1 := sum_mul_log_eq (fun _ => 1) (fun _ _ => by ring) n
  simp only [one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
    Nat.add_sub_cancel] at h1
  have hdiff : |(∑ k ∈ Finset.Icc 1 n, Real.log k) - (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d| ≤
      6 * (n : ℝ) := by
    rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc |∑ d ∈ Finset.Icc 1 n, (Λ d * (n / d : ℕ) - (n : ℝ) * (Λ d / d))|
        ≤ ∑ d ∈ Finset.Icc 1 n, |Λ d * (n / d : ℕ) - (n : ℝ) * (Λ d / d)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 n, Λ d := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
          have hL0 : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          have hq1 : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := by
            rw [le_div_iff₀ hd_pos]; exact_mod_cast Nat.div_mul_le_self n d
          have hq2 : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
            have : n < (n / d + 1) * d := by
              have hlt := Nat.mod_lt n (by omega : 0 < d)
              have hdm := Nat.div_add_mod n d
              nlinarith
            have hcast : (n : ℝ) < ((n / d : ℕ) + 1) * d := by exact_mod_cast this
            rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]
            linarith
          have heq : Λ d * (n / d : ℕ) - (n : ℝ) * (Λ d / d) =
              Λ d * (((n / d : ℕ) : ℝ) - (n : ℝ) / d) := by ring
          rw [heq, abs_mul, abs_of_nonneg hL0]
          have habs : |((n / d : ℕ) : ℝ) - (n : ℝ) / d| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith
          nlinarith
      _ ≤ 6 * (n : ℝ) := sum_vonMangoldt_Icc_le n
  have hlog := sum_log_Icc_bounds n hn
  have hlog_abs : |(∑ k ∈ Finset.Icc 1 n, Real.log k) - (n : ℝ) * Real.log n| ≤ n := by
    rw [abs_le]; constructor <;> linarith
  have htri : |(n : ℝ) * (∑ d ∈ Finset.Icc 1 n, Λ d / d - Real.log n)| ≤ 7 * (n : ℝ) := by
    have heq : (n : ℝ) * (∑ d ∈ Finset.Icc 1 n, Λ d / d - Real.log n) =
        ((∑ k ∈ Finset.Icc 1 n, Real.log k) - (n : ℝ) * Real.log n) -
        ((∑ k ∈ Finset.Icc 1 n, Real.log k) - (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d) := by ring
    rw [heq]
    calc _ ≤ |(∑ k ∈ Finset.Icc 1 n, Real.log k) - (n : ℝ) * Real.log n| +
             |(∑ k ∈ Finset.Icc 1 n, Real.log k) - (n : ℝ) * ∑ d ∈ Finset.Icc 1 n, Λ d / d| :=
          abs_sub _ _
      _ ≤ (n : ℝ) + 6 * (n : ℝ) := add_le_add hlog_abs hdiff
      _ = 7 * (n : ℝ) := by ring
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [abs_mul, abs_of_pos hn_pos] at htri
  nlinarith

/-- Helper: `log p / (p * (p - 1)) ≤ 4 * (1/√(p-1) - 1/√p)` for `p ≥ 2`. -/
lemma log_div_mul_sub_one_le_sqrt_tel (p : ℕ) (hp2 : 2 ≤ p) :
    Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      4 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < p := by linarith
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hsp_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
  have hspm_pos : 0 < Real.sqrt (p - 1 : ℕ) :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p - 1))
  have hpm_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  have hsq_p : (Real.sqrt p) ^ 2 = p := Real.sq_sqrt hp_pos.le
  have hsq_pm : (Real.sqrt (p - 1 : ℕ)) ^ 2 = (p : ℝ) - 1 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg _), hpm_cast]
  have hlog_sqrt : Real.log p ≤ 2 * (Real.sqrt p - 1) := by
    calc Real.log p = Real.log ((Real.sqrt p) ^ 2) := by rw [hsq_p]
      _ = 2 * Real.log (Real.sqrt p) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt p - 1) := by linarith [Real.log_le_sub_one_of_pos hsp_pos]
  have hsp_ge1 : 1 ≤ Real.sqrt p := by
    rw [Real.le_sqrt (by norm_num) hp_pos.le]; linarith
  have hstep1 : Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / ((p : ℝ) * Real.sqrt p) := by
    rw [div_le_div_iff₀ (mul_pos hp_pos hp1_pos) (mul_pos hp_pos hsp_pos)]
    have h1 : Real.log p * Real.sqrt p ≤ 2 * (Real.sqrt p - 1) * Real.sqrt p :=
      mul_le_mul_of_nonneg_right hlog_sqrt hsp_pos.le
    have h2 : 2 * (Real.sqrt p - 1) * Real.sqrt p ≤ 2 * ((p : ℝ) - 1) := by nlinarith
    have h3 : Real.log p * Real.sqrt p ≤ 2 * ((p : ℝ) - 1) := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_left h3 hp_pos.le
    linarith
  have hdiff_sq : Real.sqrt p - Real.sqrt (p - 1 : ℕ) =
      1 / (Real.sqrt p + Real.sqrt (p - 1 : ℕ)) := by
    rw [eq_div_iff (by positivity)]
    nlinarith
  have hstep2 : 2 / ((p : ℝ) * Real.sqrt p) ≤
      4 * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
    have hrew : 1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p =
        (Real.sqrt p - Real.sqrt (p - 1 : ℕ)) / (Real.sqrt (p - 1 : ℕ) * Real.sqrt p) := by
      field_simp
    rw [hrew, hdiff_sq]
    have hle_s : Real.sqrt (p - 1 : ℕ) ≤ Real.sqrt p :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)
    have hprod : Real.sqrt (p - 1 : ℕ) * (Real.sqrt p + Real.sqrt (p - 1 : ℕ)) ≤ 2 * p := by
      nlinarith
    rw [div_div, mul_comm (Real.sqrt p + Real.sqrt (p - 1 : ℕ)),
      mul_div_assoc', div_le_div_iff₀ (mul_pos hp_pos hsp_pos) (by positivity)]
    nlinarith
  exact hstep1.trans hstep2

lemma sum_sqrt_tel_le_one (n : ℕ) :
    ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) ≤ 1 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hexact : ∀ r : ℕ, 1 ≤ r →
      ∑ m ∈ Finset.Icc 2 r, (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) =
      1 - 1 / Real.sqrt r := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ s hs ihs =>
      have hsp : Finset.Icc 2 (s + 1) = insert (s + 1) (Finset.Icc 2 s) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp), ihs]
      simp only [Nat.add_sub_cancel]; ring
  rw [hexact n (by omega)]
  have : (0 : ℝ) ≤ 1 / Real.sqrt n := by positivity
  linarith

/-- Prime powers `p^k` (`k ≥ 2`) contribute at most `4` to `∑ Λ d / d`. -/
lemma sum_vonMangoldt_nonprime_div_le (n : ℕ) :
    ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d ≤ 4 := by
  classical
  have hsub : ((Finset.Icc 1 n).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)) ⊆
      (((Finset.Icc 2 n).filter Nat.Prime) ×ˢ (Finset.Icc 2 n)).image (fun pk => pk.1 ^ pk.2) := by
    intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdn⟩, hnp, hpp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk_pos, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      simp only [pow_one] at hnp
      exact hnp hp
    have hp_le : p ≤ n := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
        _ ≤ n := hdn
    have hk_le : k ≤ n := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have h2p : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      omega
    refine Finset.mem_image.mpr ⟨(p, k), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨⟨hp.two_le, hp_le⟩, hp⟩, ⟨hk2, hk_le⟩⟩
  have h1 : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime ∧ IsPrimePow d), Λ d / d := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases hnp : ¬ d.Prime
    · by_cases hpp : IsPrimePow d
      · simp [hnp, hpp]
      · have h0 : Λ d = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
        simp [hnp, hpp, h0]
    · simp [hnp]
  rw [h1]
  have h2 : ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime ∧ IsPrimePow d), Λ d / d ≤
      ∑ pk ∈ ((Finset.Icc 2 n).filter Nat.Prime) ×ˢ (Finset.Icc 2 n), Λ (pk.1 ^ pk.2) / (pk.1 ^ pk.2 : ℕ) := by
    calc _ ≤ ∑ d ∈ (((Finset.Icc 2 n).filter Nat.Prime) ×ˢ (Finset.Icc 2 n)).image
              (fun pk => pk.1 ^ pk.2), Λ d / d :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d))
      _ ≤ _ := Finset.sum_image_le_of_nonneg (fun pk _ =>
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
  have h3 : ∑ pk ∈ ((Finset.Icc 2 n).filter Nat.Prime) ×ˢ (Finset.Icc 2 n),
      Λ (pk.1 ^ pk.2) / (pk.1 ^ pk.2 : ℕ) ≤
      ∑ m ∈ Finset.Icc 2 n, (4 : ℝ) * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
    rw [Finset.sum_product]
    calc ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, ∑ k ∈ Finset.Icc 2 n,
            Λ (p ^ k) / (p ^ k : ℕ)
        ≤ ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
            (4 : ℝ) * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [Finset.mem_filter, Finset.mem_Icc] at hp
          rcases hp with ⟨⟨hp2, _⟩, hp_prime⟩
          have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp2
          have hp_pos : (0 : ℝ) < p := by linarith
          have h1mp_pos : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
            have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp_ge2
            linarith
          have hgeom : ∑ k ∈ Finset.Icc 2 n, Λ (p ^ k) / (p ^ k : ℕ) ≤
              Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := by
            have hrewrite : ∀ k ∈ Finset.Icc 2 n,
                Λ (p ^ k) / (p ^ k : ℕ) = Real.log p * ((1 / (p : ℝ)) ^ k) := by
              intro k hk
              rw [Finset.mem_Icc] at hk
              rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
                ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
              push_cast
              rw [one_div, inv_pow, div_eq_mul_inv]
            rw [Finset.sum_congr rfl hrewrite, ← Finset.mul_sum]
            have hgp : ∑ k ∈ Finset.Icc 2 n, (1 / (p : ℝ)) ^ k ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
              have hsub2 : Finset.Icc 2 n ⊆ (Finset.range (n + 1)).image (fun j => j + 2) := by
                intro k hk
                rw [Finset.mem_Icc] at hk
                exact Finset.mem_image.mpr ⟨k - 2, Finset.mem_range.mpr (by omega), by omega⟩
              calc ∑ k ∈ Finset.Icc 2 n, (1 / (p : ℝ)) ^ k
                  ≤ ∑ k ∈ (Finset.range (n + 1)).image (fun j => j + 2), (1 / (p : ℝ)) ^ k :=
                    Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)
                _ = ∑ j ∈ Finset.range (n + 1), (1 / (p : ℝ)) ^ (j + 2) := by
                    rw [Finset.sum_image (fun a _ b _ h => by omega)]
                _ = (1 / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (n + 1), (1 / (p : ℝ)) ^ j := by
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun j _ => by ring
                _ = (1 / (p : ℝ)) ^ 2 * ((1 - (1 / (p : ℝ)) ^ (n + 1)) / (1 - 1 / (p : ℝ))) := by
                    rw [geom_sum_eq (ne_of_lt (by linarith : 1 / (p : ℝ) < 1))]
                    congr 1
                    rw [← neg_div_neg_eq]
                    congr 1 <;> ring
                _ ≤ (1 / (p : ℝ)) ^ 2 * (1 / (1 - 1 / (p : ℝ))) := by
                    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                    refine div_le_div_of_nonneg_right ?_ h1mp_pos.le
                    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / p) (n + 1)]
                _ = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by field_simp
            have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
            calc Real.log p * ∑ k ∈ Finset.Icc 2 n, (1 / (p : ℝ)) ^ k
                ≤ Real.log p * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := mul_le_mul_of_nonneg_left hgp hlog_nn
              _ = Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) := mul_one_div _ _
          exact hgeom.trans (log_div_mul_sub_one_le_sqrt_tel p hp2)
      _ ≤ ∑ m ∈ Finset.Icc 2 n, (4 : ℝ) * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => ?_
          rw [Finset.mem_Icc] at hm
          have hle : Real.sqrt (m - 1 : ℕ) ≤ Real.sqrt m :=
            Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
          have hpos : 0 < Real.sqrt (m - 1 : ℕ) :=
            Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m - 1))
          linarith [one_div_le_one_div_of_le hpos hle]
  have h4 : ∑ m ∈ Finset.Icc 2 n, (4 : ℝ) * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) ≤ 4 := by
    rw [← Finset.mul_sum]
    linarith [sum_sqrt_tel_le_one n]
  exact h2.trans (h3.trans h4)

lemma mertens_primes (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p - Real.log n| ≤ 11 := by
  have hsplit : ∑ d ∈ Finset.Icc 1 n, Λ d / d =
      (∑ d ∈ (Finset.Icc 1 n).filter Nat.Prime, Λ d / d) +
      (∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hprime : ∑ d ∈ (Finset.Icc 1 n).filter Nat.Prime, Λ d / d =
      ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log p / p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  have hnonneg : 0 ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d :=
    Finset.sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hnp := sum_vonMangoldt_nonprime_div_le n
  have hm := mertens_vonMangoldt n hn
  rw [hsplit, hprime] at hm
  rw [abs_le] at hm ⊢
  constructor <;> linarith

-- Dirichlet chi5 partial sum bounds (pure finite telescoping, ZERO infinite series!)
noncomputable def S_chi (m : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 m, (chi5 j : ℝ) / j

noncomputable def block_chi (k : ℕ) : ℝ :=
  1 / (5 * k + 1 : ℝ) - 1 / (5 * k + 2 : ℝ) - 1 / (5 * k + 3 : ℝ) + 1 / (5 * k + 4 : ℝ)

lemma block_chi_pos (k : ℕ) : 0 < block_chi k := by
  unfold block_chi
  have h1 : 1 / (5 * k + 1 : ℝ) - 1 / (5 * k + 2 : ℝ) =
      1 / ((5 * k + 1 : ℝ) * (5 * k + 2 : ℝ)) := by field_simp; ring
  have h2 : 1 / (5 * k + 3 : ℝ) - 1 / (5 * k + 4 : ℝ) =
      1 / ((5 * k + 3 : ℝ) * (5 * k + 4 : ℝ)) := by field_simp; ring
  have hrew : 1 / (5 * k + 1 : ℝ) - 1 / (5 * k + 2 : ℝ) - 1 / (5 * k + 3 : ℝ) + 1 / (5 * k + 4 : ℝ) =
      (1 / (5 * k + 1 : ℝ) - 1 / (5 * k + 2 : ℝ)) - (1 / (5 * k + 3 : ℝ) - 1 / (5 * k + 4 : ℝ)) := by ring
  rw [hrew, h1, h2, sub_pos]
  gcongr <;> linarith

lemma block_chi_le_tel (k : ℕ) :
    block_chi k ≤ 1 / (5 * k + 1 : ℝ) - 1 / (5 * (k + 1 : ℕ) + 1 : ℝ) := by
  unfold block_chi
  have h1 : 1 / (5 * k + 1 : ℝ) - 1 / (5 * k + 2 : ℝ) =
      1 / ((5 * k + 1 : ℝ) * (5 * k + 2 : ℝ)) := by field_simp; ring
  have h2 : 0 < 1 / (5 * k + 3 : ℝ) - 1 / (5 * k + 4 : ℝ) := by
    rw [sub_pos]; gcongr; linarith
  have htel : 1 / (5 * k + 1 : ℝ) - 1 / (5 * (k + 1 : ℕ) + 1 : ℝ) =
      5 / ((5 * k + 1 : ℝ) * (5 * k + 6 : ℝ)) := by
    push_cast; field_simp; ring
  rw [htel]
  have hcmp : 1 / ((5 * k + 1 : ℝ) * (5 * k + 2 : ℝ)) ≤
      5 / ((5 * k + 1 : ℝ) * (5 * k + 6 : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

lemma chi5_five_mul_add (k : ℕ) :
    chi5 (5 * k + 1) = 1 ∧ chi5 (5 * k + 2) = -1 ∧ chi5 (5 * k + 3) = -1 ∧
    chi5 (5 * k + 4) = 1 ∧ chi5 (5 * k + 5) = 0 := by
  unfold chi5
  have h1 : (5 * k + 1) % 5 = 1 := by omega
  have h2 : (5 * k + 2) % 5 = 2 := by omega
  have h3 : (5 * k + 3) % 5 = 3 := by omega
  have h4 : (5 * k + 4) % 5 = 4 := by omega
  have h5 : (5 * k + 5) % 5 = 0 := by omega
  simp [h1, h2, h3, h4, h5]

lemma S_chi_five_mul (K : ℕ) : S_chi (5 * K) = ∑ k ∈ Finset.range K, block_chi k := by
  induction K with
  | zero => simp [S_chi]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold S_chi
    have hsplit : Finset.Icc 1 (5 * (k + 1)) =
        Finset.Icc 1 (5 * k) ∪ {5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (5 * k))
        {5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have h5 : ∑ j ∈ ({5 * k + 1, 5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} : Finset ℕ),
        (chi5 j : ℝ) / j = block_chi k := by
      have hm1 : 5 * k + 1 ∉ ({5 * k + 2, 5 * k + 3, 5 * k + 4, 5 * k + 5} : Finset ℕ) := by simp
      have hm2 : 5 * k + 2 ∉ ({5 * k + 3, 5 * k + 4, 5 * k + 5} : Finset ℕ) := by simp
      have hm3 : 5 * k + 3 ∉ ({5 * k + 4, 5 * k + 5} : Finset ℕ) := by simp
      have hm4 : 5 * k + 4 ∉ ({5 * k + 5} : Finset ℕ) := by simp
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
        Finset.sum_insert hm4, Finset.sum_singleton]
      rcases chi5_five_mul_add k with ⟨hc1, hc2, hc3, hc4, hc5⟩
      rw [hc1, hc2, hc3, hc4, hc5]
      unfold block_chi
      push_cast
      ring
    rw [h5]

lemma S_chi_five_mul_ge (n : ℕ) (hn : 1 ≤ n) : (5 / 12 : ℝ) ≤ S_chi (5 * n) := by
  rw [S_chi_five_mul]
  have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hle : block_chi 0 ≤ ∑ k ∈ Finset.range n, block_chi k :=
    Finset.single_le_sum (fun k _ => (block_chi_pos k).le) h0
  have hb0 : block_chi 0 = 5 / 12 := by unfold block_chi; norm_num
  linarith

lemma sum_Ico_tel (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ s hs ihs =>
    have hsp : Finset.Ico a (s + 1) = insert s (Finset.Ico a s) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp), ihs]; ring

lemma S_chi_sub_bound (m n : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    |S_chi m - S_chi (5 * n)| ≤ 25 / (m : ℝ) := by
  set K := m / 5
  have hK_le : K ≤ n := by omega
  have h1 : |S_chi m - S_chi (5 * K)| ≤ 4 / (5 * K + 1 : ℝ) := by
    unfold S_chi
    have hsplit : Finset.Icc 1 m = Finset.Icc 1 (5 * K) ∪ Finset.Ioc (5 * K) m := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (5 * K)) (Finset.Ioc (5 * K) m) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    calc |∑ j ∈ Finset.Ioc (5 * K) m, (chi5 j : ℝ) / j|
        ≤ ∑ j ∈ Finset.Ioc (5 * K) m, |(chi5 j : ℝ) / j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Ioc (5 * K) m, (1 / (5 * K + 1 : ℝ)) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Ioc] at hj
          have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [abs_div, abs_of_pos hj_pos]
          calc |(chi5 j : ℝ)| / j ≤ 1 / j :=
                div_le_div_of_nonneg_right (chi5_abs_le_one j) (Nat.cast_nonneg j)
            _ ≤ 1 / (5 * K + 1 : ℝ) :=
                one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (by omega : 5 * K + 1 ≤ j))
      _ = ((Finset.Ioc (5 * K) m).card : ℝ) * (1 / (5 * K + 1 : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * (1 / (5 * K + 1 : ℝ)) := by
          have hcard : (Finset.Ioc (5 * K) m).card ≤ 4 := by rw [Nat.card_Ioc]; omega
          have : ((Finset.Ioc (5 * K) m).card : ℝ) ≤ 4 := by exact_mod_cast hcard
          nlinarith [show (0 : ℝ) ≤ 1 / (5 * K + 1 : ℝ) by positivity]
      _ = 4 / (5 * K + 1 : ℝ) := by ring
  have h2 : |S_chi (5 * n) - S_chi (5 * K)| ≤ 1 / (5 * K + 1 : ℝ) := by
    rw [S_chi_five_mul, S_chi_five_mul]
    have hsplit : Finset.range n = Finset.range K ∪ Finset.Ico K n := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K n) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
    have hnn : 0 ≤ ∑ k ∈ Finset.Ico K n, block_chi k :=
      Finset.sum_nonneg fun k _ => (block_chi_pos k).le
    rw [abs_of_nonneg hnn]
    calc ∑ k ∈ Finset.Ico K n, block_chi k
        ≤ ∑ k ∈ Finset.Ico K n, (1 / (5 * (k : ℝ) + 1) - 1 / (5 * ((k + 1 : ℕ) : ℝ) + 1)) :=
          Finset.sum_le_sum fun k _ => block_chi_le_tel k
      _ = 1 / (5 * (K : ℝ) + 1) - 1 / (5 * (n : ℝ) + 1) :=
          sum_Ico_tel (fun k => 1 / (5 * (k : ℝ) + 1)) K n hK_le
      _ ≤ 1 / (5 * K + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (5 * (n : ℝ) + 1) by positivity]
  have h5K : 5 / (5 * K + 1 : ℝ) ≤ 25 / (m : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr hm)]
    have : (m : ℝ) ≤ 5 * (5 * K + 1 : ℝ) := by
      have : m ≤ 5 * (5 * K + 1) := by omega
      exact_mod_cast this
    linarith
  have hsum5 : 4 / (5 * K + 1 : ℝ) + 1 / (5 * K + 1 : ℝ) = 5 / (5 * K + 1 : ℝ) := by ring
  have htri : |S_chi m - S_chi (5 * n)| ≤ |S_chi m - S_chi (5 * K)| + |S_chi (5 * n) - S_chi (5 * K)| := by
    have : S_chi m - S_chi (5 * n) = (S_chi m - S_chi (5 * K)) - (S_chi (5 * n) - S_chi (5 * K)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

lemma log_div_antitone {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b) :
    Real.log b / b ≤ Real.log a / a := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  rw [div_le_div_iff₀ hb_pos ha_pos]
  have hlog3 : 1 ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by decide)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hloga : 1 ≤ Real.log a := hlog3.trans (Real.log_le_log (by norm_num) ha)
  have hba : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hba
  have h1 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left hba ha_pos.le
    have heq : a * (b / a - 1) = b - a := by field_simp
    linarith
  nlinarith

lemma sum_Ioc_five_chi5_log (K : ℕ) (hK : 1 ≤ K) :
    ∑ j ∈ Finset.Ioc 5 (5 * K), (chi5 j : ℝ) * Real.log j / j =
      ∑ k ∈ Finset.Ico 1 K,
        (Real.log (5 * k + 1 : ℕ) / (5 * k + 1 : ℕ) - Real.log (5 * k + 2 : ℕ) / (5 * k + 2 : ℕ) -
         Real.log (5 * k + 3 : ℕ) / (5 * k + 3 : ℕ) + Real.log (5 * k + 4 : ℕ) / (5 * k + 4 : ℕ)) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ s hs ihs =>
    have hsp1 : Finset.Ioc 5 (5 * (s + 1)) =
        Finset.Ioc 5 (5 * s) ∪ {5 * s + 1, 5 * s + 2, 5 * s + 3, 5 * s + 4, 5 * s + 5} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdj : Disjoint (Finset.Ioc 5 (5 * s))
        {5 * s + 1, 5 * s + 2, 5 * s + 3, 5 * s + 4, 5 * s + 5} := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Ioc] at hx1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx2; omega
    have hsp2 : Finset.Ico 1 (s + 1) = insert s (Finset.Ico 1 s) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have h5 : ∑ j ∈ ({5 * s + 1, 5 * s + 2, 5 * s + 3, 5 * s + 4, 5 * s + 5} : Finset ℕ),
        (chi5 j : ℝ) * Real.log j / j =
        Real.log (5 * s + 1 : ℕ) / (5 * s + 1 : ℕ) - Real.log (5 * s + 2 : ℕ) / (5 * s + 2 : ℕ) -
        Real.log (5 * s + 3 : ℕ) / (5 * s + 3 : ℕ) + Real.log (5 * s + 4 : ℕ) / (5 * s + 4 : ℕ) := by
      have hm1 : 5 * s + 1 ∉ ({5 * s + 2, 5 * s + 3, 5 * s + 4, 5 * s + 5} : Finset ℕ) := by simp
      have hm2 : 5 * s + 2 ∉ ({5 * s + 3, 5 * s + 4, 5 * s + 5} : Finset ℕ) := by simp
      have hm3 : 5 * s + 3 ∉ ({5 * s + 4, 5 * s + 5} : Finset ℕ) := by simp
      have hm4 : 5 * s + 4 ∉ ({5 * s + 5} : Finset ℕ) := by simp
      rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
        Finset.sum_insert hm4, Finset.sum_singleton]
      rcases chi5_five_mul_add s with ⟨hc1, hc2, hc3, hc4, hc5⟩
      rw [hc1, hc2, hc3, hc4, hc5]
      simp only [Int.cast_one, Int.cast_neg, Int.cast_zero]
      ring
    rw [hsp1, Finset.sum_union hdj, ihs, h5, hsp2, Finset.sum_insert (by simp)]
    ring

lemma sum_chi5_log_div_bound (n : ℕ) :
    |∑ j ∈ Finset.Icc 1 n, (chi5 j : ℝ) * Real.log j / j| ≤ 10 := by
  set K := n / 5
  have h1 : ∀ j : ℕ, 1 ≤ j → |(chi5 j : ℝ) * Real.log j / j| ≤ 1 := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    rw [abs_div, abs_mul, abs_of_pos hj_pos]
    have hlog_le : |Real.log j| ≤ j := by
      rw [abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hj))]
      linarith [Real.log_le_sub_one_of_pos hj_pos]
    have hmul : |(chi5 j : ℝ)| * |Real.log j| ≤ 1 * (j : ℝ) :=
      mul_le_mul (chi5_abs_le_one j) hlog_le (abs_nonneg _) zero_le_one
    rw [div_le_one hj_pos]
    linarith
  by_cases hK : K = 0
  · have hn4 : n ≤ 4 := by omega
    calc |∑ j ∈ Finset.Icc 1 n, (chi5 j : ℝ) * Real.log j / j|
        ≤ ∑ j ∈ Finset.Icc 1 n, |(chi5 j : ℝ) * Real.log j / j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun j hj =>
            h1 j (Finset.mem_Icc.mp hj).1
      _ = ((Finset.Icc 1 n).card : ℝ) := by simp
      _ ≤ 10 := by
          have : (Finset.Icc 1 n).card ≤ 4 := by rw [Nat.card_Icc]; omega
          have : ((Finset.Icc 1 n).card : ℝ) ≤ 4 := by exact_mod_cast this
          linarith
  · have hK1 : 1 ≤ K := by omega
    have hsplit : Finset.Icc 1 n = (Finset.Icc 1 5 ∪ Finset.Ioc 5 (5 * K)) ∪ Finset.Ioc (5 * K) n := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hd1 : Disjoint (Finset.Icc 1 5) (Finset.Ioc 5 (5 * K)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    have hd2 : Disjoint (Finset.Icc 1 5 ∪ Finset.Ioc 5 (5 * K)) (Finset.Ioc (5 * K) n) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1]
    have hhead : |∑ j ∈ Finset.Icc 1 5, (chi5 j : ℝ) * Real.log j / j| ≤ 5 := by
      calc _ ≤ ∑ j ∈ Finset.Icc 1 5, |(chi5 j : ℝ) * Real.log j / j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Icc 1 5, (1 : ℝ) := Finset.sum_le_sum fun j hj => h1 j (Finset.mem_Icc.mp hj).1
        _ = 5 := by simp
    have htail : |∑ j ∈ Finset.Ioc (5 * K) n, (chi5 j : ℝ) * Real.log j / j| ≤ 4 := by
      calc _ ≤ ∑ j ∈ Finset.Ioc (5 * K) n, |(chi5 j : ℝ) * Real.log j / j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.Ioc (5 * K) n, (1 : ℝ) := Finset.sum_le_sum fun j hj => by
              rw [Finset.mem_Ioc] at hj; exact h1 j (by omega)
        _ = ((Finset.Ioc (5 * K) n).card : ℝ) := by simp
        _ ≤ 4 := by
            have : (Finset.Ioc (5 * K) n).card ≤ 4 := by rw [Nat.card_Ioc]; omega
            exact_mod_cast this
    let g : ℕ → ℝ := fun j => Real.log j / j
    have hmid : |∑ j ∈ Finset.Ioc 5 (5 * K), (chi5 j : ℝ) * Real.log j / j| ≤ 1 := by
      rw [sum_Ioc_five_chi5_log K hK1]
      calc |∑ k ∈ Finset.Ico 1 K, (g (5 * k + 1) - g (5 * k + 2) - g (5 * k + 3) + g (5 * k + 4))|
          ≤ ∑ k ∈ Finset.Ico 1 K, |g (5 * k + 1) - g (5 * k + 2) - g (5 * k + 3) + g (5 * k + 4)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico 1 K, (g (5 * k + 1) - g (5 * (k + 1) + 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            have hg12 : g (5 * k + 2) ≤ g (5 * k + 1) :=
              log_div_antitone (by exact_mod_cast (by omega : 3 ≤ 5 * k + 1))
                (by exact_mod_cast (by omega : 5 * k + 1 ≤ 5 * k + 2))
            have hg23 : g (5 * k + 3) ≤ g (5 * k + 2) :=
              log_div_antitone (by exact_mod_cast (by omega : 3 ≤ 5 * k + 2))
                (by exact_mod_cast (by omega : 5 * k + 2 ≤ 5 * k + 3))
            have hg34 : g (5 * k + 4) ≤ g (5 * k + 3) :=
              log_div_antitone (by exact_mod_cast (by omega : 3 ≤ 5 * k + 3))
                (by exact_mod_cast (by omega : 5 * k + 3 ≤ 5 * k + 4))
            have hg46 : g (5 * (k + 1) + 1) ≤ g (5 * k + 4) :=
              log_div_antitone (by exact_mod_cast (by omega : 3 ≤ 5 * k + 4))
                (by exact_mod_cast (by omega : 5 * k + 4 ≤ 5 * (k + 1) + 1))
            rw [abs_le]; constructor <;> linarith
        _ = g (5 * 1 + 1) - g (5 * K + 1) :=
            sum_Ico_tel (fun k => g (5 * k + 1)) 1 K hK1
        _ ≤ 1 := by
            have hg6 : g 6 ≤ 1 := by
              have := h1 6 (by omega)
              have hc6 : chi5 6 = 1 := by decide
              rw [hc6] at this
              simp only [Int.cast_one, one_mul] at this
              exact (abs_le.mp this).2
            have hgK : 0 ≤ g (5 * K + 1) :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 5 * K + 1))) (by positivity)
            linarith
    have htri1 := abs_add_le
      ((∑ j ∈ Finset.Icc 1 5, (chi5 j : ℝ) * Real.log j / j) +
       (∑ j ∈ Finset.Ioc 5 (5 * K), (chi5 j : ℝ) * Real.log j / j))
      (∑ j ∈ Finset.Ioc (5 * K) n, (chi5 j : ℝ) * Real.log j / j)
    have htri2 := abs_add_le
      (∑ j ∈ Finset.Icc 1 5, (chi5 j : ℝ) * Real.log j / j)
      (∑ j ∈ Finset.Ioc 5 (5 * K), (chi5 j : ℝ) * Real.log j / j)
    linarith

lemma mertens_chi5_primes (n : ℕ) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (chi5 p : ℝ) * Real.log p / p| ≤ 775 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hn1 : 1 ≤ n := by omega
  have hmul : ∀ a b, (chi5 (a * b) : ℝ) = (chi5 a : ℝ) * (chi5 b : ℝ) := by
    intro a b; exact_mod_cast chi5_mul a b
  have hid := sum_mul_log_div_eq (fun k => (chi5 k : ℝ)) hmul n
  have hrew : ∑ d ∈ Finset.Icc 1 n, ((chi5 d : ℝ) * Λ d / d) * S_chi (n / d) =
      S_chi (5 * n) * (∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d) +
      ∑ d ∈ Finset.Icc 1 n, ((chi5 d : ℝ) * Λ d / d) * (S_chi (n / d) - S_chi (5 * n)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hid' : ∑ k ∈ Finset.Icc 1 n, (chi5 k : ℝ) * Real.log k / k =
      S_chi (5 * n) * (∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d) +
      ∑ d ∈ Finset.Icc 1 n, ((chi5 d : ℝ) * Λ d / d) * (S_chi (n / d) - S_chi (5 * n)) := by
    rw [← hrew]
    exact hid
  have herr : |∑ d ∈ Finset.Icc 1 n, ((chi5 d : ℝ) * Λ d / d) * (S_chi (n / d) - S_chi (5 * n))| ≤ 300 := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 n, |((chi5 d : ℝ) * Λ d / d) * (S_chi (n / d) - S_chi (5 * n))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 n, (50 / (n : ℝ)) * Λ d := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mem_Icc] at hd
          have hd_pos : 0 < d := by omega
          have hnd_pos : 1 ≤ n / d := Nat.div_pos hd.2 hd_pos
          have hnd_le : n / d ≤ n := Nat.div_le_self n d
          have hS := S_chi_sub_bound (n / d) n hnd_pos hnd_le
          have hnd_ge : (n : ℝ) ≤ 2 * (d : ℝ) * ((n / d : ℕ) : ℝ) := by
            have h1 : n < (n / d + 1) * d := by
              have := Nat.div_add_mod n d
              have := Nat.mod_lt n hd_pos
              nlinarith
            have h2 : n / d + 1 ≤ 2 * (n / d) := by omega
            have h3 : n ≤ 2 * d * (n / d) := by nlinarith
            exact_mod_cast h3
          have h25 : 25 / ((n / d : ℕ) : ℝ) ≤ 50 * (d : ℝ) / (n : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hnd_pos) (Nat.cast_pos.mpr hn1)]
            linarith
          have hL0 : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hL0, abs_of_pos hd_rpos]
          have h1 : |(chi5 d : ℝ)| * Λ d / d ≤ Λ d / d := by
            have := mul_le_mul_of_nonneg_right (chi5_abs_le_one d) hL0
            simpa only [one_mul] using div_le_div_of_nonneg_right this (Nat.cast_nonneg d)
          have h2 : Λ d / d * (50 * (d : ℝ) / (n : ℝ)) = (50 / (n : ℝ)) * Λ d := by
            field_simp [hd_rpos.ne']
          calc |(chi5 d : ℝ)| * Λ d / d * |S_chi (n / d) - S_chi (5 * n)|
              ≤ (Λ d / d) * (25 / ((n / d : ℕ) : ℝ)) :=
                mul_le_mul h1 hS (abs_nonneg _) (div_nonneg hL0 (Nat.cast_nonneg d))
            _ ≤ (Λ d / d) * (50 * (d : ℝ) / (n : ℝ)) :=
                mul_le_mul_of_nonneg_left h25 (div_nonneg hL0 (Nat.cast_nonneg d))
            _ = (50 / (n : ℝ)) * Λ d := h2
      _ = (50 / (n : ℝ)) * ∑ d ∈ Finset.Icc 1 n, Λ d := (Finset.mul_sum _ _ _).symm
      _ ≤ (50 / (n : ℝ)) * (6 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_Icc_le n) (by positivity)
      _ = 300 := by field_simp [Nat.cast_ne_zero.mpr hn]; ring
  have hLHS := sum_chi5_log_div_bound n
  have hS_ge := S_chi_five_mul_ge n hn1
  have hprod : S_chi (5 * n) * |∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d| ≤ 310 := by
    have hmain : S_chi (5 * n) * (∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d) =
        (∑ k ∈ Finset.Icc 1 n, (chi5 k : ℝ) * Real.log k / k) -
        (∑ d ∈ Finset.Icc 1 n, ((chi5 d : ℝ) * Λ d / d) * (S_chi (n / d) - S_chi (5 * n))) := by
      linarith
    have habs : |S_chi (5 * n) * (∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d)| ≤ 310 := by
      rw [hmain]
      calc _ ≤ |∑ k ∈ Finset.Icc 1 n, (chi5 k : ℝ) * Real.log k / k| +
               |∑ d ∈ Finset.Icc 1 n, ((chi5 d : ℝ) * Λ d / d) * (S_chi (n / d) - S_chi (5 * n))| :=
            abs_sub _ _
        _ ≤ 10 + 300 := add_le_add hLHS herr
        _ = 310 := by norm_num
    rwa [abs_mul, abs_of_pos (by linarith)] at habs
  have hvon : |∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d| ≤ 744 := by
    nlinarith [abs_nonneg (∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d)]
  have hsplit : ∑ d ∈ Finset.Icc 1 n, (chi5 d : ℝ) * Λ d / d =
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (chi5 p : ℝ) * Real.log p / p) +
      (∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), (chi5 d : ℝ) * Λ d / d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) Nat.Prime]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.2]
  have hnp : |∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), (chi5 d : ℝ) * Λ d / d| ≤ 4 := by
    calc _ ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), |(chi5 d : ℝ) * Λ d / d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), Λ d / d := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
          rw [abs_div, abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            abs_of_nonneg hd_nn]
          have hmul : |(chi5 d : ℝ)| * Λ d ≤ 1 * Λ d :=
            mul_le_mul_of_nonneg_right (chi5_abs_le_one d) ArithmeticFunction.vonMangoldt_nonneg
          simpa only [one_mul] using div_le_div_of_nonneg_right hmul hd_nn
      _ ≤ 4 := sum_vonMangoldt_nonprime_div_le n
  rw [hsplit] at hvon
  have htri : |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (chi5 p : ℝ) * Real.log p / p| ≤
      |(∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (chi5 p : ℝ) * Real.log p / p) +
       (∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), (chi5 d : ℝ) * Λ d / d)| +
      |∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), (chi5 d : ℝ) * Λ d / d| := by
    have := abs_sub
      ((∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (chi5 p : ℝ) * Real.log p / p) +
       (∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), (chi5 d : ℝ) * Λ d / d))
      (∑ d ∈ (Finset.Icc 1 n).filter (fun d => ¬ d.Prime), (chi5 d : ℝ) * Λ d / d)
    simpa only [add_sub_cancel_right] using this
  linarith

/-- Selberg weight `h(p) = rho(p) / (p - rho(p))`. -/
noncomputable def hVal (p : ℕ) : ℝ := (rho p : ℝ) / ((p : ℝ) - (rho p : ℝ))

lemma hVal_nonneg (p : ℕ) (hp : p.Prime) : 0 ≤ hVal p := by
  unfold hVal
  have hlt : (rho p : ℝ) < p := by exact_mod_cast rho_lt_self p hp
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

lemma mertens_rho (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (rho p : ℝ) * Real.log p / p - Real.log n| ≤ 800 := by
  let S := (Finset.Icc 1 n).filter Nat.Prime
  have hdiff : |∑ p ∈ S, ((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p| ≤ 10 := by
    have hzero : ∑ p ∈ S, |((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p| =
        ∑ p ∈ S ∩ ({2, 5, 11} : Finset ℕ),
          |((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p| := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
      have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
      have hnot3 : p ∉ ({2, 5, 11} : Finset ℕ) := fun h3 => hnot (Finset.mem_inter.mpr ⟨hp, h3⟩)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot3
      have heq := rho_eq_one_add_chi5 p hp_prime hnot3.1 hnot3.2.1 hnot3.2.2
      have heqR : (rho p : ℝ) = 1 + (chi5 p : ℝ) := by exact_mod_cast heq
      simp [heqR]
    calc |∑ p ∈ S, ((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p|
        ≤ ∑ p ∈ S, |((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ p ∈ S ∩ ({2, 5, 11} : Finset ℕ),
            |((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p| := hzero
      _ ≤ ∑ p ∈ ({2, 5, 11} : Finset ℕ),
            |((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p| :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => abs_nonneg _)
      _ ≤ 10 := by
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
          have h2 : rho 2 = 0 := rho_two
          have h5 : rho 5 = 1 := rho_five
          have h11 : rho 11 = 1 := rho_eleven
          have hc2 : chi5 2 = -1 := by decide
          have hc5 : chi5 5 = 0 := by decide
          have hc11 : chi5 11 = 1 := by decide
          rw [h2, h5, h11, hc2, hc5, hc11]
          have hlog11 : 0 ≤ Real.log 11 ∧ Real.log 11 ≤ 11 := by
            constructor
            · exact Real.log_nonneg (by norm_num)
            · linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11)]
          norm_num
          rw [neg_div, abs_neg, abs_of_nonneg (div_nonneg hlog11.1 (by norm_num))]
          linarith
  have hsum_add : ∑ p ∈ S, (rho p : ℝ) * Real.log p / p =
      (∑ p ∈ S, ((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p) +
      (∑ p ∈ S, Real.log p / p) +
      (∑ p ∈ S, (chi5 p : ℝ) * Real.log p / p) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by ring
  have hdecomp : (∑ p ∈ S, (rho p : ℝ) * Real.log p / p) - Real.log n =
      (∑ p ∈ S, ((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p) +
      ((∑ p ∈ S, Real.log p / p) - Real.log n) +
      (∑ p ∈ S, (chi5 p : ℝ) * Real.log p / p) := by
    linarith [hsum_add]
  change |(∑ p ∈ S, (rho p : ℝ) * Real.log p / p) - Real.log n| ≤ 800
  rw [hdecomp]
  have h1 : |(∑ p ∈ S, Real.log p / p) - Real.log n| ≤ 11 := mertens_primes n hn
  have h2 : |∑ p ∈ S, (chi5 p : ℝ) * Real.log p / p| ≤ 775 := mertens_chi5_primes n
  have t1 := abs_add_le
    ((∑ p ∈ S, ((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p) +
     ((∑ p ∈ S, Real.log p / p) - Real.log n))
    (∑ p ∈ S, (chi5 p : ℝ) * Real.log p / p)
  have t2 := abs_add_le
    (∑ p ∈ S, ((rho p : ℝ) - (1 + (chi5 p : ℝ))) * Real.log p / p)
    ((∑ p ∈ S, Real.log p / p) - Real.log n)
  linarith

lemma mertens_hVal (n : ℕ) (hn : 1 ≤ n) :
    |∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, hVal p * Real.log p - Real.log n| ≤ 850 := by
  have hdiff : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (hVal p - (rho p : ℝ) / p) * Real.log p ≤ 40 := by
    have hle : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (hVal p - (rho p : ℝ) / p) * Real.log p ≤
        ∑ m ∈ Finset.Icc 2 n, (32 : ℝ) * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
      calc ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (hVal p - (rho p : ℝ) / p) * Real.log p
          = ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime, (hVal p - (rho p : ℝ) / p) * Real.log p := by
            congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_Icc]
            exact ⟨fun ⟨⟨_, h2⟩, hp⟩ => ⟨⟨hp.two_le, h2⟩, hp⟩, fun ⟨⟨h1, h2⟩, hp⟩ => ⟨⟨by omega, h2⟩, hp⟩⟩
        _ ≤ ∑ p ∈ (Finset.Icc 2 n).filter Nat.Prime,
              (32 : ℝ) * (1 / Real.sqrt (p - 1 : ℕ) - 1 / Real.sqrt p) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mem_filter, Finset.mem_Icc] at hp
            rcases hp with ⟨⟨hp2, _⟩, hp_prime⟩
            by_cases hr0 : rho p = 0
            · unfold hVal; rw [hr0]
              simp only [Nat.cast_zero, zero_div, sub_self, zero_mul]
              have hle_s : Real.sqrt (p - 1 : ℕ) ≤ Real.sqrt p :=
                Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le p 1)
              have hpos : 0 < Real.sqrt (p - 1 : ℕ) :=
                Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p - 1))
              linarith [one_div_le_one_div_of_le hpos hle_s]
            · have hp5 : 5 ≤ p := by
                by_contra hlt
                interval_cases p
                · rw [rho_two] at hr0; exact hr0 rfl
                · have := rho_eq_one_add_chi5 3 hp_prime (by decide) (by decide) (by decide)
                  have : chi5 3 = -1 := by decide
                  omega
                · exact absurd hp_prime (by decide)
              have hp_ge5 : (5 : ℝ) ≤ p := by exact_mod_cast hp5
              have hp_pos : (0 : ℝ) < p := by linarith
              have hr_le : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_le_two p hp_prime
              have hsub_ge : ((p : ℝ) - 1) / 2 ≤ (p : ℝ) - rho p := by linarith
              have hdiff_eq : hVal p - (rho p : ℝ) / p =
                  (rho p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - rho p)) := by
                unfold hVal
                have hne1 : (p : ℝ) - rho p ≠ 0 := by linarith
                field_simp [hp_pos.ne', hne1]; ring
              rw [hdiff_eq]
              have hstep0 : (rho p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - rho p)) * Real.log p ≤
                  8 * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
                have hlog_nn : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp_prime.one_le)
                have h1 : (rho p : ℝ) ^ 2 ≤ 4 := by nlinarith [Nat.cast_nonneg (α := ℝ) (rho p)]
                have h2 : (p : ℝ) * (((p : ℝ) - 1) / 2) ≤ (p : ℝ) * ((p : ℝ) - rho p) :=
                  mul_le_mul_of_nonneg_left hsub_ge hp_pos.le
                have h3 : (rho p : ℝ) ^ 2 / ((p : ℝ) * ((p : ℝ) - rho p)) ≤
                    4 / ((p : ℝ) * (((p : ℝ) - 1) / 2)) :=
                  div_le_div₀ (by norm_num) h1 (by nlinarith) h2
                have h4 : 4 / ((p : ℝ) * (((p : ℝ) - 1) / 2)) = 8 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                  field_simp; ring
                rw [h4] at h3
                calc _ ≤ 8 / ((p : ℝ) * ((p : ℝ) - 1)) * Real.log p :=
                      mul_le_mul_of_nonneg_right h3 hlog_nn
                  _ = 8 * (Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by ring
              have htel := log_div_mul_sub_one_le_sqrt_tel p hp2
              linarith
        _ ≤ ∑ m ∈ Finset.Icc 2 n, (32 : ℝ) * (1 / Real.sqrt (m - 1 : ℕ) - 1 / Real.sqrt m) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m hm _ => ?_
            rw [Finset.mem_Icc] at hm
            have hle_s : Real.sqrt (m - 1 : ℕ) ≤ Real.sqrt m :=
              Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
            have hpos : 0 < Real.sqrt (m - 1 : ℕ) :=
              Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m - 1))
            linarith [one_div_le_one_div_of_le hpos hle_s]
    rw [← Finset.mul_sum] at hle
    linarith [sum_sqrt_tel_le_one n]
  have hdiff_nn : 0 ≤ ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      (hVal p - (rho p : ℝ) / p) * Real.log p := by
    refine Finset.sum_nonneg fun p hp => ?_
    rw [Finset.mem_filter] at hp
    have hlt : (rho p : ℝ) < p := by exact_mod_cast rho_lt_self p hp.2
    have hle : (rho p : ℝ) / p ≤ hVal p := by
      unfold hVal
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith)
        (by linarith [Nat.cast_nonneg (α := ℝ) (rho p)])
    exact mul_nonneg (by linarith) (Real.log_nonneg (by exact_mod_cast hp.2.one_le))
  have hm := mertens_rho n hn
  have hsum_eq : (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, hVal p * Real.log p) - Real.log n =
      ((∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (rho p : ℝ) * Real.log p / p) - Real.log n) +
      (∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (hVal p - (rho p : ℝ) / p) * Real.log p) := by
    have : ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
        ((rho p : ℝ) * Real.log p / p + (hVal p - (rho p : ℝ) / p) * Real.log p) =
        ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, hVal p * Real.log p := by
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [← this, Finset.sum_add_distrib]; ring
  rw [hsum_eq]
  rw [abs_le] at hm ⊢
  constructor <;> linarith


-- ============================================================================
-- MODULE 3: Sifting product V(n), telescoping, partial summation, V-ratios
-- ============================================================================

/-- Sifting product `V(n) = ∏_{p ≤ n prime} (1 - rho p / p)`. -/
noncomputable def V (n : ℕ) : ℝ :=
  ∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (1 - (rho p : ℝ) / p)

lemma one_sub_rho_div_pos (p : ℕ) (hp : p.Prime) : 0 < 1 - (rho p : ℝ) / p := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlt : (rho p : ℝ) < p := by exact_mod_cast rho_lt_self p hp
  have : (rho p : ℝ) / p < 1 := (div_lt_one hp_pos).mpr hlt
  linarith

lemma one_sub_rho_div_le_one (p : ℕ) : 1 - (rho p : ℝ) / p ≤ 1 := by
  have : (0 : ℝ) ≤ (rho p : ℝ) / p := by positivity
  linarith

lemma V_pos (n : ℕ) : 0 < V n :=
  Finset.prod_pos fun p hp => one_sub_rho_div_pos p (Finset.mem_filter.mp hp).2

lemma V_le_one (n : ℕ) : V n ≤ 1 :=
  Finset.prod_le_one (fun p hp => (one_sub_rho_div_pos p (Finset.mem_filter.mp hp).2).le)
    (fun p _ => one_sub_rho_div_le_one p)

lemma V_succ (n : ℕ) :
    V (n + 1) = if (n + 1).Prime then V n * (1 - (rho (n + 1) : ℝ) / (n + 1 : ℕ)) else V n := by
  unfold V
  have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hsplit, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.prod_insert (by simp)]
    ring
  · rfl

lemma V_antitone {a b : ℕ} (hab : a ≤ b) : V b ≤ V a := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ s hs ih =>
    rw [V_succ]
    split_ifs with hp
    · calc V s * (1 - (rho (s + 1) : ℝ) / (s + 1 : ℕ))
          ≤ V s * 1 := mul_le_mul_of_nonneg_left (one_sub_rho_div_le_one (s + 1)) (V_pos s).le
        _ = V s := mul_one _
        _ ≤ V a := ih
    · exact ih

/-- Exact telescoping identity for `V a - V b`. -/
lemma V_sub_V_eq_sum (a b : ℕ) (hab : a ≤ b) :
    V a - V b = ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, ((rho p : ℝ) / p) * V (p - 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ s hs ih =>
    have hsplit : Finset.Ioc a (s + 1) = insert (s + 1) (Finset.Ioc a s) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hsplit, Finset.filter_insert, V_succ]
    split_ifs with hp
    · rw [Finset.sum_insert (by simp), ← ih]
      simp only [Nat.add_sub_cancel]
      ring
    · exact ih

/-- Discrete Abel summation identity on `Ioc a b`. -/
lemma abel_sum_Ioc (M f : ℕ → ℝ) (a b : ℕ) (hab : a < b) :
    ∑ k ∈ Finset.Ioc a b, (M k - M (k - 1)) * f k =
      M b * f b - M a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, M k * (f k - f (k + 1)) := by
  induction b, hab using Nat.le_induction with
  | base =>
    have h1 : Finset.Ioc a (a + 1) = {a + 1} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    rw [h1, Finset.sum_singleton]
    simp only [Nat.add_sub_cancel, Finset.Ico_self, Finset.sum_empty, add_zero]
    ring
  | succ s hs ih =>
    have hsp1 : Finset.Ioc a (s + 1) = insert (s + 1) (Finset.Ioc a s) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hsp2 : Finset.Ico (a + 1) (s + 1) = insert s (Finset.Ico (a + 1) s) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsp1, Finset.sum_insert (by simp), ih, hsp2, Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel]
    ring

lemma log_three_ge_one : (1 : ℝ) ≤ Real.log 3 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by decide)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma sum_rho_div_Ioc (a b : ℕ) (ha : 3 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho p : ℝ) / p -
      Real.log (Real.log b / Real.log a)| ≤ 1601 / Real.log a := by
  have ha_pos : 0 < Real.log a := by
    have : (1 : ℝ) ≤ Real.log a :=
      log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
    linarith
  by_cases heq : a = b
  · subst heq
    simp [div_self ha_pos.ne']
    positivity
  have hab_lt : a < b := by omega
  let M : ℕ → ℝ := fun k => ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, (rho p : ℝ) * Real.log p / p
  let f : ℕ → ℝ := fun k => 1 / Real.log k
  have hM_diff : ∀ k : ℕ, 1 ≤ k →
      M k - M (k - 1) = if k.Prime then (rho k : ℝ) * Real.log k / k else 0 := by
    intro k hk
    dsimp [M]
    have hsp : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k ∉ (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hsp, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.sum_insert hnot]; ring
    · simp
  have hsum_eq : ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho p : ℝ) / p =
      ∑ k ∈ Finset.Ioc a b, (M k - M (k - 1)) * f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Ioc] at hk
    rw [hM_diff k (by omega)]
    split_ifs with hp
    · have hlog_ne : Real.log k ≠ 0 := by
        have : (1 : ℝ) ≤ Real.log k :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
        linarith
      dsimp [f]; field_simp [hlog_ne]
    · simp
  rw [hsum_eq, abel_sum_Ioc M f a b hab_lt]
  let E : ℕ → ℝ := fun k => M k - Real.log k
  have hE_bound : ∀ k : ℕ, 1 ≤ k → |E k| ≤ 800 := fun k hk => mertens_rho k hk
  have hsplit_main : M b * f b - M a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, M k * (f k - f (k + 1)) =
      (∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) +
      (E b * f b - E a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))) := by
    have hMb : M b = Real.log b + E b := by dsimp [E]; ring
    have hMa : M a = Real.log a + E a := by dsimp [E]; ring
    have hMk : ∀ k, M k = Real.log k + E k := fun k => by dsimp [E]; ring
    have hlogb_ne : Real.log b ≠ 0 := by
      have : (1 : ℝ) ≤ Real.log b :=
        log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ b)))
      linarith
    have hloga1_ne : Real.log (a + 1 : ℕ) ≠ 0 := by
      have : (1 : ℝ) ≤ Real.log (a + 1 : ℕ) :=
        log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ a + 1)))
      linarith
    have hIco_split : Finset.Ico a b = insert a (Finset.Ico (a + 1) b) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco_split, Finset.sum_insert (by simp)]
    have hsum_rew : ∑ k ∈ Finset.Ico (a + 1) b, M k * (f k - f (k + 1)) =
        (∑ k ∈ Finset.Ico (a + 1) b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) +
        (∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hlk_ne : Real.log k ≠ 0 := by
        have : (1 : ℝ) ≤ Real.log k :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
        linarith
      have hlk1_ne : Real.log (k + 1 : ℕ) ≠ 0 := by
        have : (1 : ℝ) ≤ Real.log (k + 1 : ℕ) :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k + 1)))
        linarith
      rw [hMk k]
      dsimp [f]
      field_simp [hlk_ne, hlk1_ne]
    rw [hsum_rew, hMb, hMa]
    dsimp [f]
    have htop : Real.log b * (1 / Real.log b) - Real.log a * (1 / Real.log (a + 1 : ℕ)) =
        (Real.log (a + 1 : ℕ) - Real.log a) / Real.log (a + 1 : ℕ) := by
      field_simp [hlogb_ne, hloga1_ne]
    linarith
  rw [hsplit_main]
  -- Bound the E part by 1600 / log a
  have hE_part : |E b * f b - E a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))| ≤
      1600 / Real.log a := by
    have hfb_nn : 0 ≤ f b := by dsimp [f]; positivity
    have hfa1_nn : 0 ≤ f (a + 1) := by dsimp [f]; positivity
    have hf_anti : ∀ k ∈ Finset.Ico (a + 1) b, 0 ≤ f k - f (k + 1) := by
      intro k hk
      rw [Finset.mem_Ico] at hk
      dsimp [f]
      have hlk_pos : 0 < Real.log k := by
        have : (1 : ℝ) ≤ Real.log k :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
        linarith
      have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
      linarith [one_div_le_one_div_of_le hlk_pos hle]
    have hsumE : |∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))| ≤ 800 * (f (a + 1) - f b) := by
      calc |∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))|
          ≤ ∑ k ∈ Finset.Ico (a + 1) b, |E k * (f k - f (k + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ Finset.Ico (a + 1) b, 800 * (f k - f (k + 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [abs_mul, abs_of_nonneg (hf_anti k hk)]
            exact mul_le_mul_of_nonneg_right (hE_bound k (by rw [Finset.mem_Ico] at hk; omega)) (hf_anti k hk)
        _ = 800 * ∑ k ∈ Finset.Ico (a + 1) b, (f k - f (k + 1)) := (Finset.mul_sum _ _ _).symm
        _ = 800 * (f (a + 1) - f b) := by rw [sum_Ico_tel f (a + 1) b hab_lt]
    have hEb : |E b * f b| ≤ 800 * f b := by
      rw [abs_mul, abs_of_nonneg hfb_nn]
      exact mul_le_mul_of_nonneg_right (hE_bound b (by omega)) hfb_nn
    have hEa : |E a * f (a + 1)| ≤ 800 * f (a + 1) := by
      rw [abs_mul, abs_of_nonneg hfa1_nn]
      exact mul_le_mul_of_nonneg_right (hE_bound a (by omega)) hfa1_nn
    have hfa1_le : f (a + 1) ≤ 1 / Real.log a := by
      dsimp [f]
      exact one_div_le_one_div_of_le ha_pos (Real.log_le_log (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.le_succ a))
    have t1 := abs_add_le (E b * f b - E a * f (a + 1)) (∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1)))
    have t2 := abs_sub (E b * f b) (E a * f (a + 1))
    have h1600 : 800 * (1 / Real.log a) + 800 * (1 / Real.log a) = 1600 / Real.log a := by ring
    linarith
  -- Bound the main log-log sum
  have hL_part : |∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) -
      Real.log (Real.log b / Real.log a)| ≤ 1 / Real.log a := by
    have hb_pos : 0 < Real.log b := ha_pos.trans_le (Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast hab))
    have hlog_div : Real.log (Real.log b / Real.log a) = Real.log (Real.log b) - Real.log (Real.log a) :=
      Real.log_div hb_pos.ne' ha_pos.ne'
    have htel_ll : Real.log (Real.log b) - Real.log (Real.log a) =
        ∑ k ∈ Finset.Ico a b, (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) := by
      have := sum_Ico_tel (fun k => -Real.log (Real.log k)) a b hab
      simp only [sub_neg_eq_add] at this
      have h2 : ∑ k ∈ Finset.Ico a b, (Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) =
          ∑ k ∈ Finset.Ico a b, (-Real.log (Real.log k) + Real.log (Real.log (k + 1 : ℕ))) :=
        Finset.sum_congr rfl fun k _ => by ring
      rw [h2, this]; ring
    have hup : ∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) ≤
        Real.log (Real.log b / Real.log a) := by
      rw [hlog_div, htel_ll]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hv_pos : 0 < Real.log k := by
        have : (1 : ℝ) ≤ Real.log k :=
          log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
        linarith
      have hu_pos : 0 < Real.log (k + 1 : ℕ) :=
        hv_pos.trans_le (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k))
      have h1 := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
      rw [Real.log_div hv_pos.ne' hu_pos.ne'] at h1
      have h2 : (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) =
          1 - Real.log k / Real.log (k + 1 : ℕ) := by field_simp [hu_pos.ne']
      linarith
    have hlo : Real.log (Real.log b / Real.log a) -
        ∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) ≤
        1 / Real.log a := by
      rw [hlog_div, htel_ll, ← Finset.sum_sub_distrib]
      calc ∑ k ∈ Finset.Ico a b,
              ((Real.log (Real.log (k + 1 : ℕ)) - Real.log (Real.log k)) -
               (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ))
          ≤ ∑ k ∈ Finset.Ico a b, (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [Finset.mem_Ico] at hk
            have hv_pos : 0 < Real.log k := by
              have : (1 : ℝ) ≤ Real.log k :=
                log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ k)))
              linarith
            have hu_pos : 0 < Real.log (k + 1 : ℕ) :=
              hv_pos.trans_le (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k))
            have h1 := Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos)
            rw [Real.log_div hu_pos.ne' hv_pos.ne'] at h1
            have hdiff_le1 : Real.log (k + 1 : ℕ) - Real.log k ≤ 1 := by
              have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
              have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
              rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
              have hle := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
              have hsub : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by push_cast; field_simp; ring
              have hinv : 1 / (k : ℝ) ≤ 1 := by
                rw [div_le_one hk_pos]; exact_mod_cast (by omega : 1 ≤ k)
              linarith
            have hdiff_nn : 0 ≤ 1 / Real.log k - 1 / Real.log (k + 1 : ℕ) := by
              have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.le_succ k)
              linarith [one_div_le_one_div_of_le hv_pos hle]
            have halg : Real.log (k + 1 : ℕ) / Real.log k - 1 -
                (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ) =
                (Real.log (k + 1 : ℕ) - Real.log k) * (1 / Real.log k - 1 / Real.log (k + 1 : ℕ)) := by
              field_simp [hv_pos.ne', hu_pos.ne']
            nlinarith
        _ = 1 / Real.log a - 1 / Real.log b := sum_Ico_tel (fun k => 1 / Real.log k) a b hab
        _ ≤ 1 / Real.log a := by linarith [show (0 : ℝ) ≤ 1 / Real.log b by positivity]
    rw [abs_le]; constructor <;> linarith
  have hcomb : (∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) +
      (E b * f b - E a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))) -
      Real.log (Real.log b / Real.log a) =
      ((∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) -
       Real.log (Real.log b / Real.log a)) +
      (E b * f b - E a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1))) := by ring
  rw [hcomb]
  have htri := abs_add_le
    ((∑ k ∈ Finset.Ico a b, (Real.log (k + 1 : ℕ) - Real.log k) / Real.log (k + 1 : ℕ)) -
     Real.log (Real.log b / Real.log a))
    (E b * f b - E a * f (a + 1) + ∑ k ∈ Finset.Ico (a + 1) b, E k * (f k - f (k + 1)))
  have h1601 : 1 / Real.log a + 1600 / Real.log a = 1601 / Real.log a := by ring
  linarith

lemma log_V_div_V_bound (a b : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) :
    |Real.log (V a / V b) - Real.log (Real.log b / Real.log a)| ≤ 1610 / Real.log a := by
  have ha_pos : 0 < Real.log a := by
    have : (1 : ℝ) ≤ Real.log a :=
      log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ a)))
    linarith
  have hV_ratio : V a / V b = ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - (rho p : ℝ) / p)⁻¹ := by
    unfold V
    have hsp : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    rw [hsp, Finset.filter_union, Finset.prod_union hdj, Finset.prod_inv_distrib]
    have hVa_ne : (∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 - (rho p : ℝ) / p)) ≠ 0 := (V_pos a).ne'
    have hIoc_ne : (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - (rho p : ℝ) / p)) ≠ 0 :=
      (Finset.prod_pos fun p hp => one_sub_rho_div_pos p (Finset.mem_filter.mp hp).2).ne'
    field_simp [hVa_ne, hIoc_ne]
  have hlog_V : Real.log (V a / V b) =
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (-Real.log (1 - (rho p : ℝ) / p)) := by
    rw [hV_ratio, Real.log_prod]
    · refine Finset.sum_congr rfl fun p _ => Real.log_inv _
    · intro p hp
      exact inv_ne_zero (one_sub_rho_div_pos p (Finset.mem_filter.mp hp).2).ne'
  -- 0 ≤ (-log(1 - x) - x) ≤ 2 * x^2 for 0 ≤ x ≤ 1/2
  have herr_sum : 0 ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
      (-Real.log (1 - (rho p : ℝ) / p) - (rho p : ℝ) / p) ∧
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
      (-Real.log (1 - (rho p : ℝ) / p) - (rho p : ℝ) / p) ≤ 8 / Real.log a := by
    constructor
    · refine Finset.sum_nonneg fun p hp => ?_
      have hpos := one_sub_rho_div_pos p (Finset.mem_filter.mp hp).2
      linarith [Real.log_le_sub_one_of_pos hpos]
    · calc ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime,
              (-Real.log (1 - (rho p : ℝ) / p) - (rho p : ℝ) / p)
          ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, 8 * (1 / (p - 1 : ℕ) - 1 / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [Finset.mem_filter, Finset.mem_Ioc] at hp
            rcases hp with ⟨⟨hpa, _⟩, hp_prime⟩
            set x : ℝ := (rho p : ℝ) / p
            have hx_nn : 0 ≤ x := by positivity
            have hp_ge6 : (6 : ℝ) ≤ p := by exact_mod_cast (by omega : 6 ≤ p)
            have hx_le : x ≤ 1 / 2 := by
              have hrl : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_le_two p hp_prime
              rw [div_le_iff₀ (by linarith : (0 : ℝ) < p)]; linarith
            have h1mx_pos : 0 < 1 - x := by linarith
            have hlog_ub : -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
              have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx_pos)
              rw [Real.log_inv] at h1
              have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1mx_pos.ne']; ring
              have h3 : x / (1 - x) - x = x ^ 2 / (1 - x) := by field_simp [h1mx_pos.ne']; ring
              have h4 : x ^ 2 / (1 - x) ≤ 2 * x ^ 2 := by
                rw [div_le_iff₀ h1mx_pos]; nlinarith
              linarith
            have hx2_le : 2 * x ^ 2 ≤ 8 * (1 / (p - 1 : ℕ) - 1 / (p : ℝ)) := by
              have hrl : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_le_two p hp_prime
              have hpm : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
                rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
              rw [hpm]
              have hdiff : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / (((p : ℝ) - 1) * p) := by
                field_simp [(by linarith : (p : ℝ) - 1 ≠ 0), (by linarith : (p : ℝ) ≠ 0)]; ring
              rw [hdiff]
              have hxsq : x ^ 2 ≤ 4 / ((p : ℝ) ^ 2) := by
                dsimp [x]; rw [div_pow]
                exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
              have hinv : 1 / ((p : ℝ) ^ 2) ≤ 1 / (((p : ℝ) - 1) * p) :=
                one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
              have h48 : 2 * (4 / ((p : ℝ) ^ 2)) = 8 * (1 / ((p : ℝ) ^ 2)) := by ring
              linarith
            linarith
        _ ≤ ∑ k ∈ Finset.Ioc a b, 8 * (1 / (k - 1 : ℕ) - 1 / (k : ℝ)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k hk _ => ?_
            rw [Finset.mem_Ioc] at hk
            have hk_pos : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
            have hle : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
            linarith [one_div_le_one_div_of_le hk_pos hle]
        _ = 8 * (1 / (a : ℝ) - 1 / (b : ℝ)) := by
            rw [← Finset.mul_sum]
            congr 1
            have htel : ∑ k ∈ Finset.Ioc a b, (1 / (k - 1 : ℕ) - 1 / (k : ℝ)) =
                ∑ k ∈ Finset.Ico a b, (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
              · intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Ico]; omega
              · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Ioc] at hk1 hk2; omega
              · intro j hj; rw [Finset.mem_Ico] at hj
                exact ⟨j + 1, Finset.mem_Ioc.mpr (by omega), by omega⟩
              · intro k hk; rw [Finset.mem_Ioc] at hk
                have : k - 1 + 1 = k := by omega
                rw [this]
            rw [htel, sum_Ico_tel (fun k => 1 / (k : ℝ)) a b hab]
        _ ≤ 8 / Real.log a := by
            have ha_rpos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
            have hlog_le : Real.log a ≤ a := by linarith [Real.log_le_sub_one_of_pos ha_rpos]
            have h1 : 1 / (a : ℝ) ≤ 1 / Real.log a := one_div_le_one_div_of_le ha_pos hlog_le
            have h2 : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
            have h8 : 8 * (1 / Real.log a) = 8 / Real.log a := by ring
            linarith
  have hm := sum_rho_div_Ioc a b (by omega) hab
  have heq : Real.log (V a / V b) - Real.log (Real.log b / Real.log a) =
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho p : ℝ) / p - Real.log (Real.log b / Real.log a)) +
      (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (-Real.log (1 - (rho p : ℝ) / p) - (rho p : ℝ) / p)) := by
    have hadd : (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (rho p : ℝ) / p) +
        (∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (-Real.log (1 - (rho p : ℝ) / p) - (rho p : ℝ) / p)) =
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (-Real.log (1 - (rho p : ℝ) / p)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlog_V]; linarith
  rw [heq]
  have h1610 : 1601 / Real.log a + 8 / Real.log a ≤ 1610 / Real.log a := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) ha_pos.le
  have h1601_le : 1601 / Real.log a ≤ 1610 / Real.log a :=
    div_le_div_of_nonneg_right (by norm_num) ha_pos.le
  rw [abs_le] at hm ⊢
  constructor <;> linarith [herr_sum.1, herr_sum.2]

lemma V_div_V_bounds (a b : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) :
    Real.exp (-1610 / Real.log a) * (Real.log b / Real.log a) ≤ V a / V b ∧
    V a / V b ≤ Real.exp (1610 / Real.log a) * (Real.log b / Real.log a) := by
  have h := log_V_div_V_bound a b ha hab
  rw [abs_le] at h
  have ha_pos : 0 < Real.log a := by
    have : (1 : ℝ) ≤ Real.log a :=
      log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ a)))
    linarith
  have hb_pos : 0 < Real.log b := ha_pos.trans_le (Real.log_le_log (Nat.cast_pos.mpr (by omega))
    (by exact_mod_cast hab))
  have hV_pos : 0 < V a / V b := div_pos (V_pos a) (V_pos b)
  have hlog_pos : 0 < Real.log b / Real.log a := div_pos hb_pos ha_pos
  constructor
  · have h1 : Real.exp (-1610 / Real.log a + Real.log (Real.log b / Real.log a)) ≤
        Real.exp (Real.log (V a / V b)) :=
      Real.exp_le_exp.mpr (by rw [neg_div]; linarith)
    rw [Real.exp_add, Real.exp_log hlog_pos, Real.exp_log hV_pos] at h1
    exact h1
  · have h2 : Real.exp (Real.log (V a / V b)) ≤
        Real.exp (1610 / Real.log a + Real.log (Real.log b / Real.log a)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_add, Real.exp_log hlog_pos, Real.exp_log hV_pos] at h2
    exact h2

lemma V_ge_const_div_log (n : ℕ) (hn : 5 ≤ n) :
    V 5 * Real.exp (-1610 / Real.log 5) * Real.log 5 / Real.log n ≤ V n := by
  have hup := (V_div_V_bounds 5 n le_rfl hn).2
  have hVn_pos : 0 < V n := V_pos n
  have hlogn_pos : 0 < Real.log n := by
    have : (1 : ℝ) ≤ Real.log n :=
      log_three_ge_one.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ n)))
    linarith
  have hlog5_pos : 0 < Real.log 5 := by
    have : (1 : ℝ) ≤ Real.log 5 :=
      log_three_ge_one.trans (Real.log_le_log (by norm_num) (by norm_num))
    linarith
  rw [div_le_iff₀ hVn_pos] at hup
  rw [div_le_iff₀ hlogn_pos]
  have hexp_mul : Real.exp (-1610 / Real.log 5) * Real.exp (1610 / Real.log 5) = 1 := by
    rw [← Real.exp_add, show -1610 / Real.log 5 + 1610 / Real.log 5 = 0 by ring, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hup (Real.exp_pos (-1610 / Real.log 5)).le
  have hmul2 := mul_le_mul_of_nonneg_right hmul hlog5_pos.le
  have hLHS : Real.exp (-1610 / Real.log 5) * V 5 * Real.log 5 =
      V 5 * Real.exp (-1610 / Real.log 5) * Real.log 5 := by ring
  have hRHS : Real.exp (-1610 / Real.log 5) *
      (Real.exp (1610 / Real.log 5) * (Real.log n / Real.log 5) * V n) * Real.log 5 =
      V n * Real.log n := by
    have : Real.exp (-1610 / Real.log 5) *
        (Real.exp (1610 / Real.log 5) * (Real.log n / Real.log 5) * V n) * Real.log 5 =
        (Real.exp (-1610 / Real.log 5) * Real.exp (1610 / Real.log 5)) *
        ((Real.log n / Real.log 5) * Real.log 5) * V n := by ring
    rw [this, hexp_mul, one_mul, div_mul_cancel₀ _ hlog5_pos.ne']
    ring
  linarith

lemma log_V_div_V_le_sum_hVal (a b : ℕ) (hab : a ≤ b) :
    Real.log (V a / V b) ≤ ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, hVal p := by
  have hV_ratio : V a / V b = ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 + hVal p) := by
    unfold V
    have hsp : Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdj : Disjoint ((Finset.Icc 1 a).filter Nat.Prime) ((Finset.Ioc a b).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at hx1 hx2; omega
    rw [hsp, Finset.filter_union, Finset.prod_union hdj]
    have hVa_ne : (∏ p ∈ (Finset.Icc 1 a).filter Nat.Prime, (1 - (rho p : ℝ) / p)) ≠ 0 := (V_pos a).ne'
    have hIoc_ne : (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - (rho p : ℝ) / p)) ≠ 0 :=
      (Finset.prod_pos fun p hp => one_sub_rho_div_pos p (Finset.mem_filter.mp hp).2).ne'
    have hinv : (∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 - (rho p : ℝ) / p))⁻¹ =
        ∏ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 + hVal p) := by
      rw [← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp_prime := (Finset.mem_filter.mp hp).2
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      have hlt : (rho p : ℝ) < p := by exact_mod_cast rho_lt_self p hp_prime
      unfold hVal
      field_simp [hp_pos.ne', (by linarith : (p : ℝ) - rho p ≠ 0)]
      ring
    rw [← hinv]
    field_simp [hVa_ne, hIoc_ne]
  rw [hV_ratio, Real.log_prod]
  · refine Finset.sum_le_sum fun p hp => ?_
    have hnn := hVal_nonneg p (Finset.mem_filter.mp hp).2
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + hVal p)]
  · intro p hp
    linarith [hVal_nonneg p (Finset.mem_filter.mp hp).2]

lemma sum_hVal_Ioc_ge (a b : ℕ) (ha : 5 ≤ a) (hab : a ≤ b) :
    Real.log (Real.log b / Real.log a) - 1610 / Real.log a ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, hVal p := by
  have h1 := log_V_div_V_bound a b ha hab
  rw [abs_le] at h1
  linarith [log_V_div_V_le_sum_hVal a b hab]

-- ============================================================================
-- MODULE 4: Brun's pure sieve at z_0
-- ============================================================================

lemma sum_alt_choose (k m : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) =
      (-1 : ℝ) ^ m * (Nat.choose (k - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, ih]
    have hpascal : Nat.choose k (s + 1) = Nat.choose (k - 1) s + Nat.choose (k - 1) (s + 1) := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      exact Nat.choose_succ_succ (k - 1) s
    rw [hpascal]
    push_cast
    ring

lemma bonferroni_lower (B : Finset ℕ) (r : ℕ) :
    ∑ S ∈ B.powerset.filter (fun S => S.card ≤ 2 * r + 1), (-1 : ℝ) ^ S.card ≤
      if B = ∅ then 1 else 0 := by
  classical
  by_cases hB : B = ∅
  · subst hB
    have : (∅ : Finset ℕ).powerset.filter (fun S => S.card ≤ 2 * r + 1) = {∅} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_empty, Finset.mem_singleton, and_iff_left_iff_imp]; rintro rfl; simp
    rw [this]; simp
  · simp only [hB, ↓reduceIte]
    have hcard_pos : 1 ≤ B.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hB)
    have hpart : B.powerset.filter (fun S => S.card ≤ 2 * r + 1) =
        (Finset.range (2 * r + 2)).biUnion (fun j => B.powersetCard j) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_powersetCard]
      constructor
      · intro ⟨hsub, hle⟩; exact ⟨S.card, by omega, hsub, rfl⟩
      · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, by omega⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 2) : Set ℕ)
        (fun j => B.powersetCard j) := by
      intro i _ j _ hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro S hSi hSj
      rw [Finset.mem_powersetCard] at hSi hSj
      exact hij (hSi.2.symm.trans hSj.2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hinner : ∑ j ∈ Finset.range (2 * r + 2), ∑ S ∈ B.powersetCard j, (-1 : ℝ) ^ S.card =
        ∑ j ∈ Finset.range (2 * r + 2), (-1 : ℝ) ^ j * (Nat.choose B.card j : ℝ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hconst : ∀ S ∈ B.powersetCard j, (-1 : ℝ) ^ S.card = (-1 : ℝ) ^ j := by
        intro S hS; rw [(Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    rw [hinner, sum_alt_choose B.card (2 * r + 1) hcard_pos]
    have hodd : (-1 : ℝ) ^ (2 * r + 1) = -1 := by
      rw [pow_succ, pow_mul]; norm_num
    rw [hodd]
    have : (0 : ℝ) ≤ (Nat.choose (B.card - 1) (2 * r + 1) : ℝ) := Nat.cast_nonneg _
    linarith

/-- Number of `n ∈ [1, N]` with no prime factor `≤ z` dividing `qf n`. -/
noncomputable def siftCount (N z : ℕ) : ℕ :=
  by classical exact ((Finset.Icc 1 N).filter fun n => ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime, ¬ p ∣ qf n).card

lemma brun_pure_lower (N z0 r : ℕ) :
    (N : ℝ) * V z0 -
      (N : ℝ) * (∏ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (1 + 2 * ((rho p : ℝ) / p))) /
        (2 : ℝ) ^ (2 * r + 2) -
      (2 * (z0 : ℝ) + 1) ^ (2 * r + 1) ≤ (siftCount N z0 : ℝ) := by
  classical
  let T := (Finset.Icc 1 z0).filter Nat.Prime
  let Small := T.powerset.filter (fun S => S.card ≤ 2 * r + 1)
  -- Step 1: Bonferroni lower bound summed over n ∈ Icc 1 N
  have hbonf : ∑ S ∈ Small, (-1 : ℝ) ^ S.card *
      (((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) ≤ (siftCount N z0 : ℝ) := by
    have hRHS : (siftCount N z0 : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, if (T.filter fun p => p ∣ qf n) = ∅ then (1 : ℝ) else 0 := by
      unfold siftCount
      rw [Finset.sum_boole]
      norm_cast
      congr 1
      ext n
      simp only [T, Finset.mem_filter, Finset.filter_eq_empty_iff]
    have hLHS : ∑ S ∈ Small, (-1 : ℝ) ^ S.card *
        (((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) =
        ∑ n ∈ Finset.Icc 1 N,
          ∑ S ∈ (T.filter fun p => p ∣ qf n).powerset.filter (fun S => S.card ≤ 2 * r + 1),
            (-1 : ℝ) ^ S.card := by
      have h1 : ∀ S ∈ Small, (-1 : ℝ) ^ S.card *
          (((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) =
          ∑ n ∈ Finset.Icc 1 N, if ∀ p ∈ S, p ∣ qf n then (-1 : ℝ) ^ S.card else 0 := by
        intro S _
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← Finset.sum_filter]
      congr 1
      ext S
      simp only [Small, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun x hx => ⟨h1 hx, h3 x hx⟩, h2⟩,
             fun ⟨h1, h2⟩ => ⟨⟨fun x hx => (h1 hx).1, h2⟩, fun x hx => (h1 hx).2⟩⟩
    rw [hLHS, hRHS]
    exact Finset.sum_le_sum fun n _ => bonferroni_lower (T.filter fun p => p ∣ qf n) r
  -- Step 2: Substitute CRT counting for M = 1
  have hcrt_err : |∑ S ∈ Small, (-1 : ℝ) ^ S.card *
      ((((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) -
        (N : ℝ) * ∏ p ∈ S, ((rho p : ℝ) / p))| ≤ (2 * (z0 : ℝ) + 1) ^ (2 * r + 1) := by
    calc _ ≤ ∑ S ∈ Small, |(-1 : ℝ) ^ S.card *
              ((((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) -
                (N : ℝ) * ∏ p ∈ S, ((rho p : ℝ) / p))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ Small, (2 : ℝ) ^ S.card := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hST : S ⊆ T := (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1)
          have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hST hp)).2
          have hScop : ∀ p ∈ S, p.Coprime 1 := fun p _ => Nat.coprime_one_right p
          have hc := card_Icc_filter_crt N 1 0 (by decide) S hSp hScop
          simp only [Nat.mod_one, true_and, Nat.cast_one, div_one] at hc
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          calc _ ≤ ∏ p ∈ S, (rho p : ℝ) := hc
            _ ≤ ∏ _p ∈ S, (2 : ℝ) := Finset.prod_le_prod (fun p _ => Nat.cast_nonneg _)
                  (fun p hp => by exact_mod_cast rho_le_two p (hSp p hp))
            _ = (2 : ℝ) ^ S.card := by rw [Finset.prod_const]
      _ ≤ (2 * (z0 : ℝ) + 1) ^ (2 * r + 1) := by
          -- Group Small by j = S.card ∈ range (2*r + 2)
          have hpart : Small = (Finset.range (2 * r + 2)).biUnion (fun j => T.powersetCard j) := by
            ext S
            simp only [Small, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
              Finset.mem_range, Finset.mem_powersetCard]
            constructor
            · intro ⟨hsub, hle⟩; exact ⟨S.card, by omega, hsub, rfl⟩
            · rintro ⟨j, hj, hsub, rfl⟩; exact ⟨hsub, by omega⟩
          have hdisj : Set.PairwiseDisjoint (Finset.range (2 * r + 2) : Set ℕ)
              (fun j => T.powersetCard j) := by
            intro i _ j _ hij; show Disjoint _ _; rw [Finset.disjoint_left]
            intro S hSi hSj; rw [Finset.mem_powersetCard] at hSi hSj
            exact hij (hSi.2.symm.trans hSj.2)
          rw [hpart, Finset.sum_biUnion hdisj]
          have hT_le : (T.card : ℝ) ≤ z0 := by
            have h1 : T.card ≤ (Finset.Icc 1 z0).card := Finset.card_le_card (Finset.filter_subset _ _)
            rw [Nat.card_Icc] at h1
            exact_mod_cast (by omega : T.card ≤ z0)
          calc ∑ j ∈ Finset.range (2 * r + 2), ∑ S ∈ T.powersetCard j, (2 : ℝ) ^ S.card
              = ∑ j ∈ Finset.range (2 * r + 2), (Nat.choose T.card j : ℝ) * (2 : ℝ) ^ j := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hc : ∀ S ∈ T.powersetCard j, (2 : ℝ) ^ S.card = (2 : ℝ) ^ j := fun S hS => by
                  rw [(Finset.mem_powersetCard.mp hS).2]
                rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range (2 * r + 2),
                  (Nat.choose (2 * r + 1) j : ℝ) * (2 * (z0 : ℝ)) ^ j := by
                refine Finset.sum_le_sum fun j hj => ?_
                rw [Finset.mem_range] at hj
                have hch_pos : (1 : ℝ) ≤ (Nat.choose (2 * r + 1) j : ℝ) := by
                  exact_mod_cast Nat.choose_pos (by omega : j ≤ 2 * r + 1)
                have hchoose_le : (Nat.choose T.card j : ℝ) ≤ (T.card : ℝ) ^ j := by
                  have hnat : Nat.choose T.card j ≤ T.card ^ j := by
                    calc Nat.choose T.card j ≤ T.card.descFactorial j := by
                          rw [Nat.choose_eq_descFactorial_div_factorial]
                          exact Nat.div_le_self _ _
                      _ ≤ T.card ^ j := Nat.descFactorial_le_pow T.card j
                  exact_mod_cast hnat
                have hpow_le : (T.card : ℝ) ^ j ≤ (z0 : ℝ) ^ j :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hT_le j
                calc (Nat.choose T.card j : ℝ) * (2 : ℝ) ^ j
                    ≤ (z0 : ℝ) ^ j * (2 : ℝ) ^ j :=
                      mul_le_mul_of_nonneg_right (hchoose_le.trans hpow_le) (by positivity)
                  _ = 1 * (2 * (z0 : ℝ)) ^ j := by rw [mul_pow]; ring
                  _ ≤ (Nat.choose (2 * r + 1) j : ℝ) * (2 * (z0 : ℝ)) ^ j :=
                      mul_le_mul_of_nonneg_right hch_pos (by positivity)
            _ = (2 * (z0 : ℝ) + 1) ^ (2 * r + 1) := by
                rw [add_pow]
                refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
  -- Step 3: Bound the Brun tail |V z0 - ∑_{S ∈ Small} (-1)^|S| ∏ g| ≤ (∏ (1 + 2g)) / 2^(2r+2)
  have htail : |V z0 - ∑ S ∈ Small, (-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)| ≤
      (∏ p ∈ T, (1 + 2 * ((rho p : ℝ) / p))) / (2 : ℝ) ^ (2 * r + 2) := by
    have hV_exp : V z0 = ∑ S ∈ T.powerset, (-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p) := by
      unfold V
      have h1 : ∏ p ∈ T, (1 - (rho p : ℝ) / p) = ∏ p ∈ T, (1 + (-((rho p : ℝ) / p))) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [h1, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_neg]
    have hsplit : T.powerset = Small ∪ T.powerset.filter (fun S => ¬ S.card ≤ 2 * r + 1) := by
      ext S; simp only [Small, Finset.mem_union, Finset.mem_filter]; tauto
    have hdj : Disjoint Small (T.powerset.filter (fun S => ¬ S.card ≤ 2 * r + 1)) := by
      rw [Finset.disjoint_left]; intro S h1 h2
      simp only [Small, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
    rw [hV_exp, hsplit, Finset.sum_union hdj, add_sub_cancel_left]
    have hprod2 : ∏ p ∈ T, (1 + 2 * ((rho p : ℝ) / p)) =
        ∑ S ∈ T.powerset, (2 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    rw [hprod2, Finset.sum_div]
    calc |∑ S ∈ T.powerset.filter (fun S => ¬ S.card ≤ 2 * r + 1),
            (-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)|
        ≤ ∑ S ∈ T.powerset.filter (fun S => ¬ S.card ≤ 2 * r + 1),
            |(-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ S ∈ T.powerset.filter (fun S => ¬ S.card ≤ 2 * r + 1),
            ((2 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)) / (2 : ℝ) ^ (2 * r + 2) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hge : 2 * r + 2 ≤ S.card := by
            have := (Finset.mem_filter.mp hS).2; omega
          have hprod_nn : 0 ≤ ∏ p ∈ S, ((rho p : ℝ) / p) :=
            Finset.prod_nonneg fun p _ => by positivity
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hprod_nn]
          rw [le_div_iff₀ (by positivity)]
          have h2le : (2 : ℝ) ^ (2 * r + 2) ≤ (2 : ℝ) ^ S.card :=
            pow_le_pow_right₀ (by norm_num) hge
          nlinarith
      _ ≤ ∑ S ∈ T.powerset,
            ((2 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)) / (2 : ℝ) ^ (2 * r + 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun S _ _ => by
            exact div_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
              (by positivity))
  -- Combine Step 1, Step 2, Step 3!
  have halg : ∑ S ∈ Small, (-1 : ℝ) ^ S.card *
      (((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) =
      (N : ℝ) * V z0 -
      (N : ℝ) * (V z0 - ∑ S ∈ Small, (-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)) +
      ∑ S ∈ Small, (-1 : ℝ) ^ S.card *
        ((((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) -
          (N : ℝ) * ∏ p ∈ S, ((rho p : ℝ) / p)) := by
    have h1 : ∀ S ∈ Small, (-1 : ℝ) ^ S.card *
        ((((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) -
          (N : ℝ) * ∏ p ∈ S, ((rho p : ℝ) / p)) =
        (-1 : ℝ) ^ S.card * (((Finset.Icc 1 N).filter fun n => ∀ p ∈ S, p ∣ qf n).card : ℝ) -
        (N : ℝ) * ((-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)) := fun S _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [halg] at hbonf
  have h1 := (abs_le.mp hcrt_err).1
  have h2 := (abs_le.mp htail).2
  have hN_nn : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hmul : (N : ℝ) * (V z0 - ∑ S ∈ Small, (-1 : ℝ) ^ S.card * ∏ p ∈ S, ((rho p : ℝ) / p)) ≤
      (N : ℝ) * ((∏ p ∈ T, (1 + 2 * ((rho p : ℝ) / p))) / (2 : ℝ) ^ (2 * r + 2)) :=
    mul_le_mul_of_nonneg_left h2 hN_nn
  rw [← mul_div_assoc] at hmul
  linarith

lemma prod_one_add_two_rho_le (z0 : ℕ) (hz : 5 ≤ z0) :
    ∏ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (1 + 2 * ((rho p : ℝ) / p)) ≤
      Real.exp 3300 * (Real.log z0) ^ 2 := by
  have h1 : ∏ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (1 + 2 * ((rho p : ℝ) / p)) ≤
      Real.exp (2 * ∑ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (rho p : ℝ) / p) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    linarith [Real.add_one_le_exp (2 * ((rho p : ℝ) / p))]
  -- Split Icc 1 z0 = Icc 1 5 ∪ Ioc 5 z0
  have hsp : Finset.Icc 1 z0 = Finset.Icc 1 5 ∪ Finset.Ioc 5 z0 := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdj : Disjoint ((Finset.Icc 1 5).filter Nat.Prime) ((Finset.Ioc 5 z0).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hhead : ∑ p ∈ (Finset.Icc 1 5).filter Nat.Prime, (rho p : ℝ) / p ≤ 5 := by
    calc _ ≤ ∑ _p ∈ (Finset.Icc 1 5).filter Nat.Prime, (1 : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hlt := rho_lt_self p (Finset.mem_filter.mp hp).2
          have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Finset.mem_filter.mp hp).2.pos
          rw [div_le_one hp_pos]; exact_mod_cast hlt.le
      _ ≤ 5 := by
          have : ((Finset.Icc 1 5).filter Nat.Prime).card ≤ 5 := by
            calc _ ≤ (Finset.Icc 1 5).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = 5 := by decide
          simp; exact_mod_cast this
  have htail := (abs_le.mp (sum_rho_div_Ioc 5 z0 (by omega) hz)).2
  have hlog5_ge1 : (1 : ℝ) ≤ Real.log 5 :=
    log_three_ge_one.trans (Real.log_le_log (by norm_num) (by norm_num))
  have hlogz_pos : 0 < Real.log z0 :=
    (by linarith : (0 : ℝ) < Real.log 5).trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hz))
  have hlog_div : Real.log (Real.log z0 / Real.log 5) ≤ Real.log (Real.log z0) := by
    rw [Real.log_div hlogz_pos.ne' (by linarith)]
    linarith [Real.log_nonneg hlog5_ge1]
  have h1601 : 1601 / Real.log 5 ≤ 1601 := div_le_self (by norm_num) hlog5_ge1
  have htail' : ∑ p ∈ (Finset.Ioc 5 z0).filter Nat.Prime, (rho p : ℝ) / p - Real.log (Real.log z0 / Real.log 5) ≤ 1601 / Real.log 5 := by
    simpa only [Nat.cast_ofNat] using htail
  have hsum_le : 2 * ∑ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (rho p : ℝ) / p ≤
      3300 + 2 * Real.log (Real.log z0) := by
    rw [hsp, Finset.filter_union, Finset.sum_union hdj]
    linarith
  calc ∏ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (1 + 2 * ((rho p : ℝ) / p))
      ≤ Real.exp (2 * ∑ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (rho p : ℝ) / p) := h1
    _ ≤ Real.exp (3300 + 2 * Real.log (Real.log z0)) := Real.exp_le_exp.mpr hsum_le
    _ = Real.exp 3300 * Real.exp (2 * Real.log (Real.log z0)) := Real.exp_add _ _
    _ = Real.exp 3300 * (Real.log z0) ^ 2 := by
        congr 1
        rw [show (2 : ℝ) * Real.log (Real.log z0) = Real.log ((Real.log z0) ^ 2) by
          rw [Real.log_pow]; norm_num, Real.exp_log (pow_pos hlogz_pos 2)]


-- ============================================================================
-- MODULE 5: Selberg's Λ² Upper-Bound Sieve
-- ============================================================================

/-- Primes `≤ y` with `rho q > 0`. -/
def QPrimes (y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 y).filter fun q => q.Prime ∧ 0 < rho q

/-- Density `g(q) = rho q / q`. -/
noncomputable def gVal (q : ℕ) : ℝ := (rho q : ℝ) / q

/-- Downward-closed Selberg support family `{S ⊆ QPrimes y | ∏ q ∈ S, q ≤ D}`. -/
noncomputable def selbergFamily (y : ℕ) (D : ℝ) : Finset (Finset ℕ) :=
  by classical exact (QPrimes y).powerset.filter fun S => (∏ q ∈ S, (q : ℝ)) ≤ D

/-- Selberg denominator `G(y, D) = ∑_{S ∈ selbergFamily y D} ∏_{q ∈ S} hVal q`. -/
noncomputable def selbergG (y : ℕ) (D : ℝ) : ℝ :=
  ∑ S ∈ selbergFamily y D, ∏ q ∈ S, hVal q

lemma gVal_pos {y q : ℕ} (hq : q ∈ QPrimes y) : 0 < gVal q := by
  rw [QPrimes, Finset.mem_filter] at hq
  unfold gVal
  exact div_pos (Nat.cast_pos.mpr hq.2.2) (Nat.cast_pos.mpr hq.2.1.pos)

lemma hVal_pos {y q : ℕ} (hq : q ∈ QPrimes y) : 0 < hVal q := by
  rw [QPrimes, Finset.mem_filter] at hq
  unfold hVal
  have hlt : (rho q : ℝ) < q := by exact_mod_cast rho_lt_self q hq.2.1
  exact div_pos (Nat.cast_pos.mpr hq.2.2) (by linarith)

lemma hVal_div_gVal {y q : ℕ} (hq : q ∈ QPrimes y) : hVal q / gVal q = 1 + hVal q := by
  rw [QPrimes, Finset.mem_filter] at hq
  have hp_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.2.1.pos
  have hr_pos : (0 : ℝ) < rho q := Nat.cast_pos.mpr hq.2.2
  have hlt : (rho q : ℝ) < q := by exact_mod_cast rho_lt_self q hq.2.1
  unfold hVal gVal
  field_simp [hp_pos.ne', hr_pos.ne', (by linarith : (q : ℝ) - rho q ≠ 0)]
  ring

lemma inv_gVal_eq_one_add_inv_hVal {y q : ℕ} (hq : q ∈ QPrimes y) :
    (gVal q)⁻¹ = 1 + (hVal q)⁻¹ := by
  rw [QPrimes, Finset.mem_filter] at hq
  have hp_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.2.1.pos
  have hr_pos : (0 : ℝ) < rho q := Nat.cast_pos.mpr hq.2.2
  have hlt : (rho q : ℝ) < q := by exact_mod_cast rho_lt_self q hq.2.1
  unfold hVal gVal
  field_simp [hp_pos.ne', hr_pos.ne', (by linarith : (q : ℝ) - rho q ≠ 0)]
  ring

lemma inv_V_eq_prod_QPrimes (y : ℕ) :
    (V y)⁻¹ = ∏ q ∈ QPrimes y, (1 + hVal q) := by
  have h1 : (V y)⁻¹ = ∏ q ∈ (Finset.Icc 1 y).filter Nat.Prime, (1 + hVal q) := by
    unfold V
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp_prime := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hlt : (rho p : ℝ) < p := by exact_mod_cast rho_lt_self p hp_prime
    unfold hVal
    field_simp [hp_pos.ne', (by linarith : (p : ℝ) - rho p ≠ 0)]
    ring
  rw [h1]
  symm
  refine Finset.prod_subset (fun q hq => ?_) (fun q hq hnot => ?_)
  · simp only [QPrimes, Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
  · simp only [Finset.mem_filter] at hq
    have hr0 : rho q = 0 := by
      by_contra hne
      exact hnot (Finset.mem_filter.mpr ⟨hq.1, hq.2, Nat.pos_of_ne_zero hne⟩)
    unfold hVal; simp [hr0]

lemma inv_V_eq_sum_powerset (y : ℕ) :
    (V y)⁻¹ = ∑ S ∈ (QPrimes y).powerset, ∏ q ∈ S, hVal q := by
  rw [inv_V_eq_prod_QPrimes, Finset.prod_one_add]

lemma selbergG_ge_one (y : ℕ) (D : ℝ) (hD : 1 ≤ D) : 1 ≤ selbergG y D := by
  classical
  unfold selbergG
  have hmem : (∅ : Finset ℕ) ∈ selbergFamily y D := by
    unfold selbergFamily
    simp [hD]
  have hnn : ∀ S ∈ selbergFamily y D, 0 ≤ ∏ q ∈ S, hVal q := by
    intro S hS
    unfold selbergFamily at hS
    have hsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    exact Finset.prod_nonneg fun q hq => (hVal_pos (hsub hq)).le
  have hle := Finset.single_le_sum hnn hmem
  simpa using hle

lemma selbergG_mul_V_le_one (y : ℕ) (D : ℝ) : selbergG y D * V y ≤ 1 := by
  classical
  have hG_le : selbergG y D ≤ (V y)⁻¹ := by
    rw [inv_V_eq_sum_powerset]
    unfold selbergG selbergFamily
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ => ?_
    have hsub := Finset.mem_powerset.mp hS
    exact Finset.prod_nonneg fun q hq => (hVal_pos (hsub hq)).le
  have hVpos := V_pos y
  calc selbergG y D * V y ≤ (V y)⁻¹ * V y := mul_le_mul_of_nonneg_right hG_le hVpos.le
    _ = 1 := inv_mul_cancel₀ hVpos.ne'

lemma prod_ge_one_of_forall_ge_one (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ x ∈ S, 1 ≤ f x) :
    1 ≤ ∏ x ∈ S, f x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a T)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    nlinarith

lemma selbergFamily_downward {y : ℕ} {D : ℝ} {S T : Finset ℕ}
    (hT : T ∈ selbergFamily y D) (hST : S ⊆ T) : S ∈ selbergFamily y D := by
  classical
  unfold selbergFamily at hT ⊢
  rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
  refine ⟨hST.trans hT.1, ?_⟩
  have hprod_le : ∏ q ∈ S, (q : ℝ) ≤ ∏ q ∈ T, (q : ℝ) := by
    have hT_eq : ∏ q ∈ T, (q : ℝ) = (∏ q ∈ S, (q : ℝ)) * (∏ q ∈ T \ S, (q : ℝ)) := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset hST]
      exact Finset.prod_union disjoint_sdiff_self_right
    have hge1 : 1 ≤ ∏ q ∈ T \ S, (q : ℝ) := prod_ge_one_of_forall_ge_one (T \ S) _ fun q hq => by
      have hq_mem := hT.1 (Finset.mem_sdiff.mp hq).1
      rw [QPrimes, Finset.mem_filter] at hq_mem
      exact_mod_cast hq_mem.2.1.one_le
    have hnn : 0 ≤ ∏ q ∈ S, (q : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  exact hprod_le.trans hT.2

/-- Sum of `1 / a` for `1 ≤ a ≤ M` is at most `Real.log M + 1`. -/
lemma harmonic_le_log_add_one (M : ℕ) (hM : 1 ≤ M) :
    ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) ≤ Real.log M + 1 := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hsp : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp)]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hstep : 1 / ((m + 1 : ℕ) : ℝ) ≤ Real.log (m + 1 : ℕ) - Real.log m := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at h1
      have h2 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma primeFactors_prod_primes (S : Finset ℕ) (hSp : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    have hqp : q.Prime := hSp q (Finset.mem_insert_self q T)
    have hTp : ∀ r ∈ T, r.Prime := fun r hr => hSp r (Finset.mem_insert_of_mem hr)
    have hT_ne : ∏ r ∈ T, r ≠ 0 := (Finset.prod_pos fun r hr => (hTp r hr).pos).ne'
    rw [Finset.prod_insert hq, Nat.primeFactors_mul hqp.ne_zero hT_ne, hqp.primeFactors, ih hTp]
    ext x; simp

lemma sum_selbergFamily_rho_le (y : ℕ) (D : ℝ) (hD : 1 ≤ D) :
    ∑ S ∈ selbergFamily y D, ∏ q ∈ S, (rho q : ℝ) ≤ D * (Real.log D + 1) := by
  classical
  set M := Nat.floor D
  have hM_pos : 1 ≤ M := Nat.le_floor (by exact_mod_cast hD)
  have hM_le_D : (M : ℝ) ≤ D := Nat.floor_le (by linarith)
  have hlog_le : Real.log M ≤ Real.log D := Real.log_le_log (Nat.cast_pos.mpr hM_pos) hM_le_D
  -- Map S ∈ selbergFamily y D injectively to d = ∏ q ∈ S, q ∈ Icc 1 M, with ∏ rho q ≤ 2^|S| ≤ d.divisors.card
  have hstep1 : ∑ S ∈ selbergFamily y D, ∏ q ∈ S, (rho q : ℝ) ≤
      ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) := by
    have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) (selbergFamily y D : Set (Finset ℕ)) := by
      intro S1 hS1 S2 hS2 heq
      have h1 : ∀ q ∈ S1, q.Prime := fun q hq =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1) hq)).2.1
      have h2 : ∀ q ∈ S2, q.Prime := fun q hq =>
        (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1) hq)).2.1
      have := congrArg Nat.primeFactors heq
      rwa [primeFactors_prod_primes S1 h1, primeFactors_prod_primes S2 h2] at this
    have hmaps : (selbergFamily y D).image (fun S => ∏ q ∈ S, q) ⊆ Finset.Icc 1 M := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨S, hS, rfl⟩
      rw [Finset.mem_Icc]
      have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
      have hSprod : (∏ q ∈ S, (q : ℝ)) ≤ D := (Finset.mem_filter.mp hS).2
      have hSp : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp (hSsub hq)).2.1
      refine ⟨Finset.prod_pos fun q hq => (hSp q hq).pos, ?_⟩
      refine Nat.le_floor ?_
      simpa only [Nat.cast_prod] using hSprod
    calc ∑ S ∈ selbergFamily y D, ∏ q ∈ S, (rho q : ℝ)
        ≤ ∑ S ∈ selbergFamily y D, (((∏ q ∈ S, q).divisors.card : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun S hS => ?_
          have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
          have hSp : ∀ q ∈ S, q.Prime := fun q hq => (Finset.mem_filter.mp (hSsub hq)).2.1
          have hrho2 : ∏ q ∈ S, (rho q : ℝ) ≤ (2 : ℝ) ^ S.card := by
            calc _ ≤ ∏ _q ∈ S, (2 : ℝ) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _)
                      (fun q hq => by exact_mod_cast rho_le_two q (hSp q hq))
              _ = (2 : ℝ) ^ S.card := Finset.prod_const _
          have h2_le_div : 2 ^ S.card ≤ (∏ q ∈ S, q).divisors.card := by
            have hpow_sub : S.powerset.image (fun T => ∏ q ∈ T, q) ⊆ (∏ q ∈ S, q).divisors := by
              intro m hm
              rcases Finset.mem_image.mp hm with ⟨T, hT, rfl⟩
              rw [Finset.mem_powerset] at hT
              rw [Nat.mem_divisors]
              exact ⟨Finset.prod_dvd_prod_of_subset T S id hT,
                (Finset.prod_pos fun q hq => (hSp q hq).pos).ne'⟩
            have hinjT : Set.InjOn (fun T : Finset ℕ => ∏ q ∈ T, q) (S.powerset : Set (Finset ℕ)) := by
              intro T1 hT1 T2 hT2 heq
              have hT1p : ∀ q ∈ T1, q.Prime := fun q hq => hSp q (Finset.mem_powerset.mp hT1 hq)
              have hT2p : ∀ q ∈ T2, q.Prime := fun q hq => hSp q (Finset.mem_powerset.mp hT2 hq)
              have := congrArg Nat.primeFactors heq
              rwa [primeFactors_prod_primes T1 hT1p, primeFactors_prod_primes T2 hT2p] at this
            calc 2 ^ S.card = S.powerset.card := (Finset.card_powerset S).symm
              _ = (S.powerset.image (fun T => ∏ q ∈ T, q)).card := (Finset.card_image_of_injOn hinjT).symm
              _ ≤ (∏ q ∈ S, q).divisors.card := Finset.card_le_card hpow_sub
          have h2_le_divR : (2 : ℝ) ^ S.card ≤ (((∏ q ∈ S, q).divisors.card : ℕ) : ℝ) := by
            exact_mod_cast h2_le_div
          exact hrho2.trans h2_le_divR
      _ = ∑ d ∈ (selbergFamily y D).image (fun S => ∏ q ∈ S, q), ((d.divisors.card : ℕ) : ℝ) := by
          symm
          exact Finset.sum_image (f := fun d : ℕ => ((d.divisors.card : ℕ) : ℝ))
            (fun S1 hS1 S2 hS2 h => hinj hS1 hS2 h)
      _ ≤ ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => Nat.cast_nonneg _)
  -- Step 2: ∑_{d=1}^M d.divisors.card = ∑_{a=1}^M (M / a) ≤ M * (log M + 1) ≤ D * (log D + 1)
  have hstep2 : ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) ≤ (M : ℝ) * (Real.log M + 1) := by
    have hswap : ∑ d ∈ Finset.Icc 1 M, d.divisors.card = ∑ a ∈ Finset.Icc 1 M, M / a := by
      have hL : ∑ d ∈ Finset.Icc 1 M, d.divisors.card =
          ∑ p ∈ (Finset.Icc 1 M).sigma (fun d => d.divisors), (1 : ℕ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun d _ => by simp
      have hR : ∑ a ∈ Finset.Icc 1 M, M / a =
          ∑ p ∈ (Finset.Icc 1 M).sigma (fun a => Finset.Icc 1 (M / a)), (1 : ℕ) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun a _ => by simp
      rw [hL, hR]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · rintro ⟨d, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
        rcases hp with ⟨⟨hd1, hdM⟩, ha_dvd, hd0⟩
        have ha_pos : 1 ≤ a := Nat.pos_of_dvd_of_pos ha_dvd (by omega)
        have ha_le : a ≤ d := Nat.le_of_dvd (by omega) ha_dvd
        exact ⟨⟨ha_pos, ha_le.trans hdM⟩, Nat.div_pos ha_le ha_pos, Nat.div_le_div_right hdM⟩
      · rintro ⟨d1, a1⟩ hp1 ⟨d2, a2⟩ hp2 heq
        simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp1 hp2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        rcases heq with ⟨ha, hdiv⟩
        subst ha
        have hd1 : a1 * (d1 / a1) = d1 := Nat.mul_div_cancel' hp1.2.1
        have hd2 : a1 * (d2 / a1) = d2 := Nat.mul_div_cancel' hp2.2.1
        have : d1 = d2 := by rw [← hd1, ← hd2, hdiv]
        subst this; rfl
      · rintro ⟨a, m⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
        rcases hp with ⟨⟨ha1, haM⟩, ⟨hm1, hmM⟩⟩
        have ham : a * m ≤ M := (Nat.mul_le_mul_left a hmM).trans (Nat.mul_div_le M a)
        refine ⟨⟨a * m, a⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
          exact ⟨⟨by nlinarith, ham⟩, dvd_mul_right a m, by nlinarith⟩
        · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
          exact Nat.mul_div_cancel_left m (by omega)
      · intro _ _; rfl
    have hswapR : ∑ d ∈ Finset.Icc 1 M, ((d.divisors.card : ℕ) : ℝ) =
        ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ) := by exact_mod_cast hswap
    rw [hswapR]
    calc ∑ a ∈ Finset.Icc 1 M, ((M / a : ℕ) : ℝ)
        ≤ ∑ a ∈ Finset.Icc 1 M, (M : ℝ) * (1 / (a : ℝ)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          rw [Finset.mem_Icc] at ha
          have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
          rw [mul_one_div, le_div_iff₀ ha_pos]
          exact_mod_cast Nat.div_mul_le_self M a
      _ = (M : ℝ) * ∑ a ∈ Finset.Icc 1 M, (1 / (a : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * (Real.log M + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one M hM_pos) (Nat.cast_nonneg M)
  have hstep3 : (M : ℝ) * (Real.log M + 1) ≤ D * (Real.log D + 1) := by
    have hlogM_nn : 0 ≤ Real.log M + 1 := by
      have : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM_pos)
      linarith
    exact mul_le_mul hM_le_D (by linarith) hlogM_nn (by linarith)
  exact hstep1.trans (hstep2.trans hstep3)

/-- Count of `n ∈ [1, N]` with `p ∣ qf n` and no prime `< p` dividing `qf n`. -/
noncomputable def siftP (N p : ℕ) : ℕ :=
  by classical exact ((Finset.Icc 1 N).filter fun n =>
    p ∣ qf n ∧ ∀ q ∈ (Finset.Icc 1 (p - 1)).filter Nat.Prime, ¬ q ∣ qf n).card

/-- Selberg upper-bound sieve on `siftP N p` at level `D ≥ 1`. -/
lemma selberg_upper_p (N p : ℕ) (hp : p.Prime) (D : ℝ) (hD : 1 ≤ D) :
    (siftP N p : ℝ) ≤ (N : ℝ) * ((rho p : ℝ) / p) / selbergG (p - 1) D +
      (rho p : ℝ) * (D * (Real.log D + 1)) ^ 2 := by
  classical
  let y := p - 1
  let 𝒟 := selbergFamily y D
  let G := selbergG y D
  have hG_ge1 : 1 ≤ G := selbergG_ge_one y D hD
  have hG_pos : 0 < G := by linarith
  let lam : Finset ℕ → ℝ := fun S =>
    (-1 : ℝ) ^ S.card / ((∏ q ∈ S, gVal q) * G) *
      ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), ∏ q ∈ T, hVal q
  -- 1. lam ∅ = 1
  have hlam_empty : lam ∅ = 1 := by
    dsimp only [lam]
    simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_mul, Finset.empty_subset,
      Finset.filter_true]
    have : ∑ T ∈ 𝒟, ∏ q ∈ T, hVal q = G := rfl
    rw [this, one_div, inv_mul_cancel₀ hG_pos.ne']
  -- 2. |lam S| ≤ 1 for all S ∈ 𝒟
  have hlam_abs : ∀ S ∈ 𝒟, |lam S| ≤ 1 := by
    intro S hS
    have hSsub : S ⊆ QPrimes y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
    have hg_pos : 0 < ∏ q ∈ S, gVal q := Finset.prod_pos fun q hq => gVal_pos (hSsub hq)
    have hh_nn : 0 ≤ ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), ∏ q ∈ T, hVal q :=
      Finset.sum_nonneg fun T hT =>
        Finset.prod_nonneg fun q hq =>
          (hVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hT).1).1 hq)).le
    have habs_eq : |lam S| = (1 / ((∏ q ∈ S, gVal q) * G)) *
        ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), ∏ q ∈ T, hVal q := by
      dsimp only [lam]
      rw [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos (mul_pos hg_pos hG_pos), abs_of_nonneg hh_nn]
    rw [habs_eq, one_div_mul_eq_div, div_le_one (mul_pos hg_pos hG_pos)]
    -- Factor ∏_{q ∈ T} hVal q = (∏_{q ∈ S} hVal q) * (∏_{q ∈ T \ S} hVal q)
    let 𝒰 := (𝒟.filter (fun T => S ⊆ T)).image (fun T => T \ S)
    have hU_sum : ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), ∏ q ∈ T, hVal q =
        (∏ q ∈ S, hVal q) * ∑ U ∈ 𝒰, ∏ q ∈ U, hVal q := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun T _ => T \ S) ?_ ?_ ?_ ?_
      · intro T hT; exact Finset.mem_image.mpr ⟨T, hT, rfl⟩
      · intro T1 hT1 T2 hT2 heq
        have h1 : S ⊆ T1 := (Finset.mem_filter.mp hT1).2
        have h2 : S ⊆ T2 := (Finset.mem_filter.mp hT2).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
      · intro U hU
        rcases Finset.mem_image.mp hU with ⟨T, hT, rfl⟩
        exact ⟨T, hT, rfl⟩
      · intro T hT
        have hST : S ⊆ T := (Finset.mem_filter.mp hT).2
        conv_lhs => rw [← Finset.union_sdiff_of_subset hST]
        exact Finset.prod_union disjoint_sdiff_self_right
    have hratio : (∏ q ∈ S, hVal q) / (∏ q ∈ S, gVal q) =
        ∑ W ∈ S.powerset, ∏ q ∈ W, hVal q := by
      rw [← Finset.prod_div_distrib]
      have hcongr : ∏ q ∈ S, (hVal q / gVal q) = ∏ q ∈ S, (1 + hVal q) :=
        Finset.prod_congr rfl fun q hq => hVal_div_gVal (hSsub hq)
      rw [hcongr, Finset.prod_one_add]
    have hprod_le_G : (∑ W ∈ S.powerset, ∏ q ∈ W, hVal q) * (∑ U ∈ 𝒰, ∏ q ∈ U, hVal q) ≤ G := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hmaps : (S.powerset ×ˢ 𝒰).image (fun p => p.1 ∪ p.2) ⊆ 𝒟 := by
        intro M hM
        rcases Finset.mem_image.mp hM with ⟨⟨W, U⟩, hWU, rfl⟩
        rw [Finset.mem_product, Finset.mem_powerset] at hWU
        rcases Finset.mem_image.mp hWU.2 with ⟨T, hT, rfl⟩
        rw [Finset.mem_filter] at hT
        have hsubT : W ∪ (T \ S) ⊆ T :=
          Finset.union_subset (hWU.1.trans hT.2) Finset.sdiff_subset
        exact selbergFamily_downward hT.1 hsubT
      have hinj : Set.InjOn (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2)
          ((S.powerset ×ˢ 𝒰 : Finset _) : Set _) := by
        rintro ⟨W1, U1⟩ h1 ⟨W2, U2⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powerset] at h1 h2
        rcases Finset.mem_image.mp h1.2 with ⟨T1, _, rfl⟩
        rcases Finset.mem_image.mp h2.2 with ⟨T2, _, rfl⟩
        dsimp only at heq
        have hW : W1 = W2 := by
          have := congrArg (fun X => X ∩ S) heq
          simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h1.1,
            Finset.inter_eq_left.mpr h2.1, Finset.sdiff_inter_self, Finset.union_empty] at this
          exact this
        have hU : T1 \ S = T2 \ S := by
          have := congrArg (fun X => X \ S) heq
          simp only [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.mpr h1.1,
            Finset.sdiff_eq_empty_iff_subset.mpr h2.1, Finset.empty_union,
            Finset.sdiff_idem] at this
          exact this
        exact Prod.ext hW hU
      have hterm : ∀ p ∈ S.powerset ×ˢ 𝒰,
          (∏ q ∈ p.1, hVal q) * (∏ q ∈ p.2, hVal q) = ∏ q ∈ p.1 ∪ p.2, hVal q := by
        rintro ⟨W, U⟩ hWU
        rw [Finset.mem_product, Finset.mem_powerset] at hWU
        rcases Finset.mem_image.mp hWU.2 with ⟨T, _, rfl⟩
        have hdj : Disjoint W (T \ S) :=
          Disjoint.mono_left hWU.1 disjoint_sdiff_self_right
        exact (Finset.prod_union hdj).symm
      rw [Finset.sum_congr rfl hterm]
      have himg : ∑ M ∈ (S.powerset ×ˢ 𝒰).image (fun p => p.1 ∪ p.2), ∏ q ∈ M, hVal q =
          ∑ p ∈ S.powerset ×ˢ 𝒰, ∏ q ∈ p.1 ∪ p.2, hVal q :=
        Finset.sum_image (f := fun M : Finset ℕ => ∏ q ∈ M, hVal q) (fun a ha b hb h => hinj ha hb h)
      rw [← himg]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps fun M hM _ =>
        Finset.prod_nonneg fun q hq =>
          (hVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hM).1 hq)).le
    have hmul : (∏ q ∈ S, hVal q) * ∑ U ∈ 𝒰, ∏ q ∈ U, hVal q =
        (∏ q ∈ S, gVal q) * ((∑ W ∈ S.powerset, ∏ q ∈ W, hVal q) * ∑ U ∈ 𝒰, ∏ q ∈ U, hVal q) := by
      rw [← hratio]; field_simp [hg_pos.ne']
    rw [hU_sum, hmul]
    exact mul_le_mul_of_nonneg_left hprod_le_G hg_pos.le
  -- 3. Quadratic form evaluation: ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 * ∏_{S1 ∪ S2} gVal = 1 / G
  have hquad : ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 * ∏ q ∈ S1 ∪ S2, gVal q = 1 / G := by
    -- Inner sum y_K = ∑_{S ∈ 𝒟, K ⊆ S} lam S * ∏_{q ∈ S} gVal q = (-1)^|K| * (∏_{q ∈ K} hVal q) / G
    have hyK : ∀ K ∈ 𝒟, ∑ S ∈ 𝒟.filter (fun S => K ⊆ S), lam S * ∏ q ∈ S, gVal q =
        (-1 : ℝ) ^ K.card * (∏ q ∈ K, hVal q) / G := by
      intro K hK
      have hsimp : ∑ S ∈ 𝒟.filter (fun S => K ⊆ S), lam S * ∏ q ∈ S, gVal q =
          (1 / G) * ∑ S ∈ 𝒟.filter (fun S => K ⊆ S),
            ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), (-1 : ℝ) ^ S.card * ∏ q ∈ T, hVal q := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS => ?_
        have hS𝒟 : S ∈ 𝒟 := (Finset.mem_filter.mp hS).1
        have hg_pos : 0 < ∏ q ∈ S, gVal q :=
          Finset.prod_pos fun q hq => gVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hS𝒟).1 hq)
        dsimp only [lam]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        field_simp [hg_pos.ne', hG_pos.ne']
      rw [hsimp]
      -- Swap sums over S and T:
      have hswap : ∑ S ∈ 𝒟.filter (fun S => K ⊆ S),
          ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), (-1 : ℝ) ^ S.card * ∏ q ∈ T, hVal q =
          ∑ T ∈ 𝒟.filter (fun T => K ⊆ T),
            (∏ q ∈ T, hVal q) * ∑ S ∈ (T \ K).powerset, (-1 : ℝ) ^ (K.card + S.card) := by
        have h1 : ∀ S ∈ 𝒟.filter (fun S => K ⊆ S),
            ∑ T ∈ 𝒟.filter (fun T => S ⊆ T), (-1 : ℝ) ^ S.card * ∏ q ∈ T, hVal q =
            ∑ T ∈ 𝒟.filter (fun T => K ⊆ T),
              if S ⊆ T then (-1 : ℝ) ^ S.card * ∏ q ∈ T, hVal q else 0 := by
          intro S hS
          have hKS : K ⊆ S := (Finset.mem_filter.mp hS).2
          rw [← Finset.sum_filter]
          congr 1; ext T; simp only [Finset.mem_filter]
          exact ⟨fun ⟨hT, hST⟩ => ⟨⟨hT, hKS.trans hST⟩, hST⟩, fun ⟨⟨hT, _⟩, hST⟩ => ⟨hT, hST⟩⟩
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [← Finset.sum_filter]
        have hT𝒟 : T ∈ 𝒟 := (Finset.mem_filter.mp hT).1
        have hKT : K ⊆ T := (Finset.mem_filter.mp hT).2
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S \ K) ?_ ?_ ?_ ?_
        · intro S hS
          simp only [Finset.mem_filter] at hS
          exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff hS.2 le_rfl)
        · intro S1 hS1 S2 hS2 heq
          simp only [Finset.mem_filter] at hS1 hS2
          rw [← Finset.union_sdiff_of_subset hS1.1.2, ← Finset.union_sdiff_of_subset hS2.1.2, heq]
        · intro U hU
          rw [Finset.mem_powerset] at hU
          have hsubT : K ∪ U ⊆ T := Finset.union_subset hKT (hU.trans Finset.sdiff_subset)
          have hKU𝒟 : K ∪ U ∈ 𝒟 := selbergFamily_downward hT𝒟 hsubT
          have hdj : Disjoint U K := Disjoint.mono_left hU disjoint_sdiff_self_left
          refine ⟨K ∪ U, ?_, ?_⟩
          · simp only [Finset.mem_filter]
            exact ⟨⟨hKU𝒟, Finset.subset_union_left⟩, hsubT⟩
          · rw [Finset.union_sdiff_distrib, Finset.sdiff_self, Finset.empty_union,
              Finset.sdiff_eq_self_of_disjoint hdj]
        · intro S hS
          simp only [Finset.mem_filter] at hS
          have hcard : S.card = K.card + (S \ K).card := by
            have := Finset.card_sdiff_add_card_eq_card hS.1.2
            omega
          rw [hcard]; ring
      rw [hswap]
      -- Inner sum over U ∈ (T \ K).powerset of (-1)^(K.card + U.card) vanishes unless T = K!
      have hinner : ∀ T ∈ 𝒟.filter (fun T => K ⊆ T),
          (∏ q ∈ T, hVal q) * ∑ U ∈ (T \ K).powerset, (-1 : ℝ) ^ (K.card + U.card) =
          if T = K then (-1 : ℝ) ^ K.card * ∏ q ∈ K, hVal q else 0 := by
        intro T hT
        have hKT : K ⊆ T := (Finset.mem_filter.mp hT).2
        have hpow : ∑ U ∈ (T \ K).powerset, (-1 : ℝ) ^ (K.card + U.card) =
            (-1 : ℝ) ^ K.card * ∑ U ∈ (T \ K).powerset, (-1 : ℝ) ^ U.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U _ => by rw [pow_add]
        have hprod0 : ∑ U ∈ (T \ K).powerset, (-1 : ℝ) ^ U.card =
            if T \ K = ∅ then 1 else 0 := by
          have h1 : ∑ U ∈ (T \ K).powerset, (-1 : ℝ) ^ U.card =
              ∏ _q ∈ (T \ K), (1 + (-1 : ℝ)) := by
            rw [Finset.prod_one_add]
            refine Finset.sum_congr rfl fun U _ => by rw [Finset.prod_const]
          rw [h1]
          split_ifs with hempty
          · rw [hempty, Finset.prod_empty]
          · simp only [add_neg_cancel, Finset.prod_const, zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hempty))]
        rw [hpow, hprod0]
        by_cases hTK : T = K
        · subst hTK; simp; ring
        · have hne : T \ K ≠ ∅ := by
            intro hempty
            have hsub : T ⊆ K := Finset.sdiff_eq_empty_iff_subset.mp hempty
            exact hTK (Finset.Subset.antisymm hsub hKT)
          simp [hTK, hne]
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
      have hKmem : K ∈ 𝒟.filter (fun T => K ⊆ T) := Finset.mem_filter.mpr ⟨hK, le_rfl⟩
      simp only [hKmem, ↓reduceIte]
      ring
    -- Now diagonalize the quadratic form!
    have hdiag : ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 * ∏ q ∈ S1 ∪ S2, gVal q =
        ∑ K ∈ 𝒟, (1 / ∏ q ∈ K, hVal q) *
          (∑ S ∈ 𝒟.filter (fun S => K ⊆ S), lam S * ∏ q ∈ S, gVal q) ^ 2 := by
      have hterm : ∀ S1 ∈ 𝒟, ∀ S2 ∈ 𝒟,
          lam S1 * lam S2 * ∏ q ∈ S1 ∪ S2, gVal q =
          ∑ K ∈ 𝒟, if K ⊆ S1 ∧ K ⊆ S2 then
            (1 / ∏ q ∈ K, hVal q) * (lam S1 * ∏ q ∈ S1, gVal q) * (lam S2 * ∏ q ∈ S2, gVal q)
          else 0 := by
        intro S1 hS1 S2 hS2
        have hS1sub : S1 ⊆ QPrimes y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1
        have hS2sub : S2 ⊆ QPrimes y := Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1
        have hinter_pos : 0 < ∏ q ∈ S1 ∩ S2, gVal q :=
          Finset.prod_pos fun q hq => gVal_pos (hS1sub (Finset.mem_inter.mp hq).1)
        have hunion : ∏ q ∈ S1 ∪ S2, gVal q =
            (∏ q ∈ S1, gVal q) * (∏ q ∈ S2, gVal q) * (∏ q ∈ S1 ∩ S2, gVal q)⁻¹ := by
          have h := Finset.prod_union_inter (s₁ := S1) (s₂ := S2) (f := gVal)
          field_simp [hinter_pos.ne']
          linarith
        have hinv_inter : (∏ q ∈ S1 ∩ S2, gVal q)⁻¹ =
            ∑ K ∈ (S1 ∩ S2).powerset, (1 / ∏ q ∈ K, hVal q) := by
          rw [← Finset.prod_inv_distrib]
          have hcongr : ∏ q ∈ S1 ∩ S2, (gVal q)⁻¹ = ∏ q ∈ S1 ∩ S2, (1 + (hVal q)⁻¹) :=
            Finset.prod_congr rfl fun q hq =>
              inv_gVal_eq_one_add_inv_hVal (hS1sub (Finset.mem_inter.mp hq).1)
          rw [hcongr, Finset.prod_one_add]
          refine Finset.sum_congr rfl fun K _ => by rw [Finset.prod_inv_distrib, one_div]
        rw [hunion, hinv_inter, Finset.mul_sum, ← Finset.sum_filter]
        have hfilt : 𝒟.filter (fun K => K ⊆ S1 ∧ K ⊆ S2) = (S1 ∩ S2).powerset := by
          ext K
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_inter_iff]
          exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
                 fun ⟨h1, h2⟩ => ⟨selbergFamily_downward hS1 h1, h1, h2⟩⟩
        rw [hfilt, Finset.mul_sum]
        refine Finset.sum_congr rfl fun K _ => by ring
      have h1 : ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 * ∏ q ∈ S1 ∪ S2, gVal q =
          ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, ∑ K ∈ 𝒟,
            if K ⊆ S1 ∧ K ⊆ S2 then
              (1 / ∏ q ∈ K, hVal q) * (lam S1 * ∏ q ∈ S1, gVal q) * (lam S2 * ∏ q ∈ S2, gVal q)
            else 0 :=
        Finset.sum_congr rfl fun S1 hS1 => Finset.sum_congr rfl fun S2 hS2 => hterm S1 hS1 S2 hS2
      rw [h1]
      trans (∑ S1 ∈ 𝒟, ∑ K ∈ 𝒟, ∑ S2 ∈ 𝒟,
        if K ⊆ S1 ∧ K ⊆ S2 then
          (1 / ∏ q ∈ K, hVal q) * (lam S1 * ∏ q ∈ S1, gVal q) * (lam S2 * ∏ q ∈ S2, gVal q)
        else 0)
      · refine Finset.sum_congr rfl fun S1 _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun S1 _ => ?_
      by_cases h1 : K ⊆ S1
      · simp only [h1, true_and, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S2 _ => ?_
        by_cases h2 : K ⊆ S2
        · simp only [h2, ↓reduceIte]; ring
        · simp [h2]
      · simp [h1]
    rw [hdiag]
    have hplug : ∑ K ∈ 𝒟, (1 / ∏ q ∈ K, hVal q) *
        (∑ S ∈ 𝒟.filter (fun S => K ⊆ S), lam S * ∏ q ∈ S, gVal q) ^ 2 =
        ∑ K ∈ 𝒟, (∏ q ∈ K, hVal q) / G ^ 2 := by
      refine Finset.sum_congr rfl fun K hK => ?_
      rw [hyK K hK]
      have hh_pos : 0 < ∏ q ∈ K, hVal q :=
        Finset.prod_pos fun q hq => hVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hK).1 hq)
      have hsq1 : ((-1 : ℝ) ^ K.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hnum : ((-1 : ℝ) ^ K.card * (∏ q ∈ K, hVal q) / G) ^ 2 =
          (∏ q ∈ K, hVal q) ^ 2 / G ^ 2 := by
        rw [div_pow, mul_pow, hsq1, one_mul]
      rw [hnum]
      field_simp [hh_pos.ne', hG_pos.ne']
    rw [hplug, ← Finset.sum_div]
    have hsumG : ∑ K ∈ 𝒟, ∏ q ∈ K, hVal q = G := rfl
    rw [hsumG]
    field_simp [hG_pos.ne']
  -- 4. Apply to each residue class r ∈ rootsNat p!
  have hper_r : ∀ r ∈ rootsNat p,
      (((Finset.Icc 1 N).filter fun n =>
        n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n).card : ℝ) ≤
      (N : ℝ) / p / G + (D * (Real.log D + 1)) ^ 2 := by
    intro r _
    -- Pointwise square bound
    have hpt : (((Finset.Icc 1 N).filter fun n =>
        n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n).card : ℝ) ≤
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % p = r % p),
          (∑ S ∈ 𝒟.filter (fun S => ∀ q ∈ S, q ∣ qf n), lam S) ^ 2 := by
      have hLHS : (((Finset.Icc 1 N).filter fun n =>
          n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n).card : ℝ) =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % p = r % p),
            if ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n then (1 : ℝ) else 0 := by
        have hboole := @Finset.sum_boole ℕ ℝ _ (fun n => ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n)
          (Classical.decPred _) ((Finset.Icc 1 N).filter (fun n => n % p = r % p))
        have hboole' : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % p = r % p),
            if ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n then (1 : ℝ) else 0) =
            ((((Finset.Icc 1 N).filter (fun n => n % p = r % p)).filter
              (fun n => ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n)).card : ℝ) := by
          convert hboole using 2
        rw [hboole']
        norm_cast
        congr 1
        ext n
        simp only [Finset.mem_filter]
        tauto
      rw [hLHS]
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs with hclean
      · have hfilt : 𝒟.filter (fun S => ∀ q ∈ S, q ∣ qf n) = {∅} := by
          ext S
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · intro ⟨hS𝒟, hdvd⟩
            rw [Finset.eq_empty_iff_forall_notMem]
            intro q hq
            have hqQ := Finset.mem_powerset.mp (Finset.mem_filter.mp hS𝒟).1 hq
            rw [QPrimes, Finset.mem_filter] at hqQ
            exact hclean q (Finset.mem_filter.mpr ⟨hqQ.1, hqQ.2.1⟩) (hdvd q hq)
          · rintro rfl
            exact ⟨by unfold 𝒟 selbergFamily; simp [hD], fun _ hq => absurd hq (Finset.notMem_empty _)⟩
        rw [hfilt, Finset.sum_singleton, hlam_empty]; norm_num
      · exact sq_nonneg _
    -- Expand square and swap sums
    have hexp : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % p = r % p),
        (∑ S ∈ 𝒟.filter (fun S => ∀ q ∈ S, q ∣ qf n), lam S) ^ 2 =
        ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 *
          (((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) := by
      have h1 : ∀ n ∈ (Finset.Icc 1 N).filter (fun n => n % p = r % p),
          (∑ S ∈ 𝒟.filter (fun S => ∀ q ∈ S, q ∣ qf n), lam S) ^ 2 =
          ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, if ∀ q ∈ S1 ∪ S2, q ∣ qf n then lam S1 * lam S2 else 0 := by
        intro n _
        rw [sq, Finset.sum_mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun S1 _ => ?_
        by_cases h1 : ∀ q ∈ S1, q ∣ qf n
        · rw [if_pos h1]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun S2 _ => ?_
          by_cases h2 : ∀ q ∈ S2, q ∣ qf n
          · have h12 : ∀ q ∈ S1 ∪ S2, q ∣ qf n := fun q hq =>
              (Finset.mem_union.mp hq).elim (h1 q) (h2 q)
            rw [if_pos h2, if_pos h12]
          · have h12 : ¬ ∀ q ∈ S1 ∪ S2, q ∣ qf n := fun hall =>
              h2 fun q hq => hall q (Finset.mem_union_right S1 hq)
            rw [if_neg h2, if_neg h12]
        · rw [if_neg h1]
          symm
          refine Finset.sum_eq_zero fun S2 _ => ?_
          have h12 : ¬ ∀ q ∈ S1 ∪ S2, q ∣ qf n := fun hall =>
            h1 fun q hq => hall q (Finset.mem_union_left S2 hq)
          rw [if_neg h12]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun S1 _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S2 _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfilt : ((Finset.Icc 1 N).filter fun n => n % p = r % p).filter
          (fun n => ∀ q ∈ S1 ∪ S2, q ∣ qf n) =
          (Finset.Icc 1 N).filter (fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n) := by
        ext n; simp only [Finset.mem_filter]; tauto
      rw [hfilt]; ring
    -- Apply CRT counting + hquad + hlam_abs + divisor sum bound!
    have hcrt_bound : ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 *
        (((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) ≤
        (N : ℝ) / p / G + (D * (Real.log D + 1)) ^ 2 := by
      have hdecomp : ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 *
          (((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) =
          ((N : ℝ) / p) * (∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 * ∏ q ∈ S1 ∪ S2, gVal q) +
          ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 *
            ((((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) -
              ((N : ℝ) / p) * ∏ q ∈ S1 ∪ S2, gVal q) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun S2 _ => by ring
      rw [hdecomp, hquad]
      have hmain : (N : ℝ) / p * (1 / G) = (N : ℝ) / p / G := by ring
      rw [hmain]
      have herr : ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, lam S1 * lam S2 *
          ((((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) -
            ((N : ℝ) / p) * ∏ q ∈ S1 ∪ S2, gVal q) ≤ (D * (Real.log D + 1)) ^ 2 := by
        calc _ ≤ ∑ S1 ∈ 𝒟, ∑ S2 ∈ 𝒟, (∏ q ∈ S1, (rho q : ℝ)) * (∏ q ∈ S2, (rho q : ℝ)) := by
              refine Finset.sum_le_sum fun S1 hS1 => Finset.sum_le_sum fun S2 hS2 => ?_
              have hS1sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS1).1
              have hS2sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS2).1
              have hSp : ∀ q ∈ S1 ∪ S2, q.Prime := fun q hq => by
                rcases Finset.mem_union.mp hq with hq1 | hq2
                · exact (Finset.mem_filter.mp (hS1sub hq1)).2.1
                · exact (Finset.mem_filter.mp (hS2sub hq2)).2.1
              have hScop : ∀ q ∈ S1 ∪ S2, q.Coprime p := fun q hq => by
                have hq_le : q ≤ p - 1 := by
                  rcases Finset.mem_union.mp hq with hq1 | hq2
                  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS1sub hq1)).1).2
                  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (hS2sub hq2)).1).2
                have := hp.two_le; exact (Nat.coprime_primes (hSp q hq) hp).mpr (by omega)
              have hc := card_Icc_filter_crt N p r hp.pos (S1 ∪ S2) hSp hScop
              have hprod_le : ∏ q ∈ S1 ∪ S2, (rho q : ℝ) ≤
                  (∏ q ∈ S1, (rho q : ℝ)) * (∏ q ∈ S2, (rho q : ℝ)) := by
                have h := Finset.prod_union_inter (s₁ := S1) (s₂ := S2) (f := fun q => (rho q : ℝ))
                have hge1 : 1 ≤ ∏ q ∈ S1 ∩ S2, (rho q : ℝ) :=
                  prod_ge_one_of_forall_ge_one (S1 ∩ S2) _ fun q hq => by
                    have hq1 := hS1sub (Finset.mem_inter.mp hq).1
                    have hpos := (Finset.mem_filter.mp hq1).2.2
                    exact_mod_cast hpos
                have hnn : 0 ≤ ∏ q ∈ S1 ∪ S2, (rho q : ℝ) :=
                  Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
                nlinarith
              have hlam12 : |lam S1 * lam S2| ≤ 1 := by
                rw [abs_mul]
                exact mul_le_one₀ (hlam_abs S1 hS1) (abs_nonneg _) (hlam_abs S2 hS2)
              calc lam S1 * lam S2 *
                    ((((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) -
                      ((N : ℝ) / p) * ∏ q ∈ S1 ∪ S2, gVal q)
                  ≤ |lam S1 * lam S2 *
                    ((((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) -
                      ((N : ℝ) / p) * ∏ q ∈ S1 ∪ S2, gVal q)| := le_abs_self _
                _ = |lam S1 * lam S2| *
                    |(((Finset.Icc 1 N).filter fun n => n % p = r % p ∧ ∀ q ∈ S1 ∪ S2, q ∣ qf n).card : ℝ) -
                      ((N : ℝ) / p) * ∏ q ∈ S1 ∪ S2, gVal q| := abs_mul _ _
                _ ≤ 1 * (∏ q ∈ S1 ∪ S2, (rho q : ℝ)) :=
                    mul_le_mul hlam12 hc (abs_nonneg _) zero_le_one
                _ ≤ (∏ q ∈ S1, (rho q : ℝ)) * (∏ q ∈ S2, (rho q : ℝ)) := by linarith
          _ = (∑ S ∈ 𝒟, ∏ q ∈ S, (rho q : ℝ)) ^ 2 := by rw [sq, Finset.sum_mul_sum]
          _ ≤ (D * (Real.log D + 1)) ^ 2 := by
              have hsum_nn : 0 ≤ ∑ S ∈ 𝒟, ∏ q ∈ S, (rho q : ℝ) :=
                Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
              have hbd := sum_selbergFamily_rho_le y D hD
              exact pow_le_pow_left₀ hsum_nn hbd 2
      linarith
    exact hpt.trans (hexp ▸ hcrt_bound)
  -- 5. Partition siftP N p over r ∈ rootsNat p!
  have hpart : siftP N p = ∑ r ∈ rootsNat p,
      ((Finset.Icc 1 N).filter fun n =>
        n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n).card := by
    have hEq : (Finset.Icc 1 N).filter (fun n => p ∣ qf n ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n) =
        (rootsNat p).biUnion (fun r => (Finset.Icc 1 N).filter fun n =>
          n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_biUnion, rootsNat, Finset.mem_range]
      constructor
      · intro ⟨hn, hdvd, hclean⟩
        have hmod_dvd : p ∣ qf (n % p) := by
          have : qf n ≡ qf (n % p) [MOD p] := by
            unfold qf
            have hnm : n ≡ n % p [MOD p] := (Nat.mod_modEq n p).symm
            exact (((hnm.pow 2).mul_left 44).add (hnm.mul_left 16)).add_right 1
          exact (Nat.ModEq.dvd_iff this dvd_rfl).mp hdvd
        exact ⟨n % p, ⟨Nat.mod_lt n hp.pos, hmod_dvd⟩, hn, (Nat.mod_mod n p).symm, hclean⟩
      · rintro ⟨r, ⟨hr_lt, hr_dvd⟩, hn, hmod, hclean⟩
        have hdvd : p ∣ qf n := by
          have hnm : n ≡ r [MOD p] := hmod
          have hqf : qf n ≡ qf r [MOD p] := by
            unfold qf
            exact (((hnm.pow 2).mul_left 44).add (hnm.mul_left 16)).add_right 1
          exact (Nat.ModEq.dvd_iff hqf dvd_rfl).mpr hr_dvd
        exact ⟨hn, hdvd, hclean⟩
    have hdisj : Set.PairwiseDisjoint (rootsNat p : Set ℕ)
        (fun r => (Finset.Icc 1 N).filter fun n =>
          n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n) := by
      intro r1 hr1 r2 hr2 hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have h1' : n % p = r1 % p := ((Finset.mem_filter (p := fun n => n % p = r1 % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n)).mp (by convert hn1)).2.1
      have h2' : n % p = r2 % p := ((Finset.mem_filter (p := fun n => n % p = r2 % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n)).mp (by convert hn2)).2.1
      have h1 : r1 < p := (Finset.mem_range.mp (Finset.mem_filter.mp hr1).1)
      have h2 : r2 < p := (Finset.mem_range.mp (Finset.mem_filter.mp hr2).1)
      have hmod : r1 % p = r2 % p := h1'.symm.trans h2'
      rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hmod
      exact hne hmod
    unfold siftP
    have hcard_eq : ((Finset.Icc 1 N).filter fun n =>
        p ∣ qf n ∧ ∀ q ∈ (Finset.Icc 1 (p - 1)).filter Nat.Prime, ¬ q ∣ qf n).card =
        ((Finset.Icc 1 N).filter fun n =>
          p ∣ qf n ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n).card := by
      congr 1
    rw [hcard_eq, hEq, Finset.card_biUnion hdisj]
  rw [hpart]
  push_cast
  calc ∑ r ∈ rootsNat p, (((Finset.Icc 1 N).filter fun n =>
          n % p = r % p ∧ ∀ q ∈ (Finset.Icc 1 y).filter Nat.Prime, ¬ q ∣ qf n).card : ℝ)
      ≤ ∑ _r ∈ rootsNat p, ((N : ℝ) / p / G + (D * (Real.log D + 1)) ^ 2) :=
        Finset.sum_le_sum fun r hr => hper_r r hr
    _ = (rho p : ℝ) * ((N : ℝ) / p / G + (D * (Real.log D + 1)) ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]; rfl
    _ = (N : ℝ) * ((rho p : ℝ) / p) / G + (rho p : ℝ) * (D * (Real.log D + 1)) ^ 2 := by ring

-- ============================================================================
-- MODULE 6: Rankin's trick (k-piece convexity) + 0+1 prime lower bound
-- ============================================================================

lemma exp_sub_one_div_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (Real.exp x - 1) / x ≤ (Real.exp y - 1) / y := by
  have hy : 0 < y := hx.trans_le hxy
  set t := x / y
  have ht0 : 0 ≤ t := div_nonneg hx.le hy.le
  have ht1 : t ≤ 1 := (div_le_one hy).mpr hxy
  have hconv := convexOn_exp.2 (Set.mem_univ y) (Set.mem_univ (0 : ℝ)) ht0 (by linarith) (by ring : t + (1 - t) = 1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
  have hty : t * y = x := div_mul_cancel₀ x hy.ne'
  rw [hty] at hconv
  rw [div_le_div_iff₀ hx hy]
  have h1 : Real.exp x - 1 ≤ t * (Real.exp y - 1) := by linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hy.le
  have h3 : y * (t * (Real.exp y - 1)) = x * (Real.exp y - 1) := by
    rw [← mul_assoc]
    have : y * t = x := by dsimp [t]; field_simp [hy.ne']
    rw [this]
  linarith

/-- k-piece convexity Rankin bound on `selbergG y D * V y`. -/
lemma rankin_lower (y : ℕ) (hy : 2 ≤ y) (D : ℝ) (hD : 1 ≤ D) (c : ℝ) (hc : 0 < c)
    (k : ℕ) (hk : 1 ≤ k) :
    1 - Real.exp (-c * (Real.log D / Real.log y) +
        (∑ j ∈ Finset.Icc 1 k, (Real.exp (c * (j : ℝ) / k) - 1) / j) +
        (1701 * (k : ℝ) ^ 2 * Real.exp c) / Real.log y) ≤
      selbergG y D * V y := by
  classical
  have hy_pos : (0 : ℝ) < y := by positivity
  have hlogy_pos : 0 < Real.log y := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hD_pos : 0 < D := by linarith
  set η := c / Real.log y
  have hη_pos : 0 < η := div_pos hc hlogy_pos
  -- Step 1: 1 - selbergG y D * V y ≤ exp(-c * log D / log y + ∑_{q ∈ QPrimes y} hVal q * (q^η - 1))
  have hstep1 : 1 - selbergG y D * V y ≤
      Real.exp (-c * (Real.log D / Real.log y) +
        ∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1)) := by
    have hVpos : 0 < V y := V_pos y
    have hdiff : 1 - selbergG y D * V y =
        V y * ∑ S ∈ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)),
          ∏ q ∈ S, hVal q := by
      have hsplit : (QPrimes y).powerset =
          selbergFamily y D ∪ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)) := by
        ext S
        unfold selbergFamily
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hS
          by_cases hle : (∏ q ∈ S, (q : ℝ)) ≤ D
          · exact Or.inl ⟨hS, hle⟩
          · exact Or.inr ⟨hS, lt_of_not_ge hle⟩
        · rintro (⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
      have hdj : Disjoint (selbergFamily y D)
          ((QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ))) := by
        rw [Finset.disjoint_left]; intro S h1 h2
        unfold selbergFamily at h1
        rw [Finset.mem_filter] at h1 h2
        linarith
      have hinv := inv_V_eq_sum_powerset y
      rw [hsplit, Finset.sum_union hdj] at hinv
      have hG : ∑ S ∈ selbergFamily y D, ∏ q ∈ S, hVal q = selbergG y D := rfl
      rw [hG] at hinv
      have hmul : V y * (V y)⁻¹ = V y * (selbergG y D + ∑ S ∈ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)), ∏ q ∈ S, hVal q) := congrArg (fun x => V y * x) hinv
      rw [mul_inv_cancel₀ hVpos.ne', mul_add] at hmul
      linarith
    rw [hdiff]
    have htail_le : ∑ S ∈ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)),
          ∏ q ∈ S, hVal q ≤
        D ^ (-η) * ∏ q ∈ QPrimes y, (1 + hVal q * (q : ℝ) ^ η) := by
      rw [Finset.prod_one_add, Finset.mul_sum]
      calc ∑ S ∈ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)),
              ∏ q ∈ S, hVal q
          ≤ ∑ S ∈ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)),
              D ^ (-η) * ∏ q ∈ S, (hVal q * (q : ℝ) ^ η) := by
            refine Finset.sum_le_sum fun S hS => ?_
            rw [Finset.mem_filter, Finset.mem_powerset] at hS
            have hprod_pos : 0 < ∏ q ∈ S, (q : ℝ) :=
              Finset.prod_pos fun q hq => Nat.cast_pos.mpr (Finset.mem_filter.mp (hS.1 hq)).2.1.pos
            have h1 : (1 : ℝ) ≤ D ^ (-η) * (∏ q ∈ S, (q : ℝ)) ^ η := by
              have hDpow : D ^ η ≤ (∏ q ∈ S, (q : ℝ)) ^ η :=
                Real.rpow_le_rpow hD_pos.le hS.2.le hη_pos.le
              have hinv : D ^ (-η) * D ^ η = 1 := by
                rw [← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero]
              have hnn : 0 ≤ D ^ (-η) := Real.rpow_nonneg hD_pos.le _
              nlinarith [mul_le_mul_of_nonneg_left hDpow hnn]
            have hprod_rpow : (∏ q ∈ S, (q : ℝ)) ^ η = ∏ q ∈ S, (q : ℝ) ^ η :=
              (Real.finsetProd_rpow S (fun q => (q : ℝ)) (fun q _ => Nat.cast_nonneg q) η).symm
            rw [Finset.prod_mul_distrib, ← hprod_rpow]
            have hh_nn : 0 ≤ ∏ q ∈ S, hVal q :=
              Finset.prod_nonneg fun q hq => (hVal_pos (hS.1 hq)).le
            nlinarith
        _ ≤ ∑ S ∈ (QPrimes y).powerset, D ^ (-η) * ∏ q ∈ S, (hVal q * (q : ℝ) ^ η) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun S hS _ =>
              mul_nonneg (Real.rpow_nonneg hD_pos.le _)
                (Finset.prod_nonneg fun q hq =>
                  mul_nonneg (hVal_pos (Finset.mem_powerset.mp hS hq)).le
                    (Real.rpow_nonneg (Nat.cast_nonneg q) _))
    have hD_exp : D ^ (-η) = Real.exp (-c * (Real.log D / Real.log y)) := by
      rw [Real.rpow_def_of_pos hD_pos]
      congr 1; dsimp [η]; ring
    have hprod_bound : V y * ∏ q ∈ QPrimes y, (1 + hVal q * (q : ℝ) ^ η) ≤
        Real.exp (∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1)) := by
      have hVinv : V y = (∏ q ∈ QPrimes y, (1 + hVal q))⁻¹ := by
        rw [← inv_V_eq_prod_QPrimes, inv_inv]
      rw [hVinv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib, Real.exp_sum]
      refine Finset.prod_le_prod (fun q hq => ?_) (fun q hq => ?_)
      · have hhp := hVal_pos hq
        exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by positivity)
      · have hhp := hVal_pos hq
        have hq_ge1 : (1 : ℝ) ≤ q := by
          exact_mod_cast (Finset.mem_filter.mp hq).2.1.one_le
        have hqpow_ge1 : 1 ≤ (q : ℝ) ^ η := Real.one_le_rpow hq_ge1 hη_pos.le
        have hfrac : (1 + hVal q)⁻¹ * (1 + hVal q * (q : ℝ) ^ η) ≤ 1 + hVal q * ((q : ℝ) ^ η - 1) := by
          rw [inv_mul_eq_div, div_le_iff₀ (by linarith : 0 < 1 + hVal q)]
          have hsq : 0 ≤ hVal q * hVal q * ((q : ℝ) ^ η - 1) :=
            mul_nonneg (mul_nonneg hhp.le hhp.le) (by linarith)
          linarith
        exact hfrac.trans (by linarith [Real.add_one_le_exp (hVal q * ((q : ℝ) ^ η - 1))])
    calc V y * ∑ S ∈ (QPrimes y).powerset.filter (fun S : Finset ℕ => D < ∏ q ∈ S, (q : ℝ)), ∏ q ∈ S, hVal q
        ≤ V y * (D ^ (-η) * ∏ q ∈ QPrimes y, (1 + hVal q * (q : ℝ) ^ η)) :=
          mul_le_mul_of_nonneg_left htail_le hVpos.le
      _ = D ^ (-η) * (V y * ∏ q ∈ QPrimes y, (1 + hVal q * (q : ℝ) ^ η)) := by ring
      _ ≤ Real.exp (-c * (Real.log D / Real.log y)) *
            Real.exp (∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1)) := by
          rw [hD_exp]
          exact mul_le_mul_of_nonneg_left hprod_bound (Real.exp_pos _).le
      _ = Real.exp (-c * (Real.log D / Real.log y) +
            ∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1)) := (Real.exp_add _ _).symm
  -- Step 2: Bound ∑_{q ∈ QPrimes y} hVal q * (q^η - 1) via k subintervals a_j = ⌊exp((j/k)*log y)⌋₊
  have hstep2 : ∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1) ≤
      (∑ j ∈ Finset.Icc 1 k, (Real.exp (c * (j : ℝ) / k) - 1) / j) +
      (1701 * (k : ℝ) ^ 2 * Real.exp c) / Real.log y := by
    let cut : ℕ → ℕ := fun j => Nat.floor (Real.exp ((j : ℝ) / k * Real.log y))
    have hcut0 : cut 0 = 1 := by simp [cut]
    have hcutk : cut k = y := by
      dsimp [cut]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_self hk_ne, one_mul, Real.exp_log hy_pos, Nat.floor_natCast]
    have hcut_mono : ∀ i j, i ≤ j → cut i ≤ cut j := fun i j hij =>
      Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by exact_mod_cast hij) (Nat.cast_nonneg k)) hlogy_pos.le))
    have hcut_pos : ∀ j, 1 ≤ cut j := fun j => by
      rw [← hcut0]; exact hcut_mono 0 j (Nat.zero_le j)
    -- Cover QPrimes y by disjoint union of (Ioc (cut (j-1)) (cut j)).filter Nat.Prime
    have hcover : QPrimes y ⊆ (Finset.Icc 1 k).biUnion
        (fun j => (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime) := by
      intro q hq
      rw [QPrimes, Finset.mem_filter, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨_, hqy⟩, hqp, _⟩
      have hq2 : 1 < q := hqp.one_lt
      -- Take smallest j ∈ Icc 1 k with q ≤ cut j
      have hex' : ∃ j, 1 ≤ j ∧ j ≤ k ∧ q ≤ cut j := ⟨k, hk, le_rfl, hcutk ▸ hqy⟩
      let j := Nat.find hex'
      have hj_spec : 1 ≤ j ∧ j ≤ k ∧ q ≤ cut j := Nat.find_spec hex'
      have hj_gt : cut (j - 1) < q := by
        by_cases hj1 : j = 1
        · rw [hj1]; simp [hcut0]; exact hq2
        · by_contra hle
          push Not at hle
          have hlt := Nat.find_min hex' (show j - 1 < j by omega)
          exact hlt ⟨by omega, by omega, hle⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj_spec.1, hj_spec.2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hj_gt, hj_spec.2.2⟩, hqp⟩⟩
    have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 k : Set ℕ)
        (fun j => (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime) := by
      intro i hi j hj hij
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hqi hqj
      rw [Finset.mem_filter, Finset.mem_Ioc] at hqi hqj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : cut i ≤ cut (j - 1) := hcut_mono i (j - 1) (by omega)
        omega
      · have : cut j ≤ cut (i - 1) := hcut_mono j (i - 1) (by omega)
        omega
    have hnn_term : ∀ q : ℕ, q.Prime → 0 ≤ hVal q * ((q : ℝ) ^ η - 1) := fun q hqp => by
      have h1 : 1 ≤ (q : ℝ) ^ η := Real.one_le_rpow (by exact_mod_cast hqp.one_le) hη_pos.le
      exact mul_nonneg (hVal_nonneg q hqp) (by linarith)
    calc ∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1)
        ≤ ∑ q ∈ (Finset.Icc 1 k).biUnion
            (fun j => (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime),
            hVal q * ((q : ℝ) ^ η - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun q hq _ => by
            rcases Finset.mem_biUnion.mp hq with ⟨_, _, hq'⟩
            exact hnn_term q (Finset.mem_filter.mp hq').2
      _ = ∑ j ∈ Finset.Icc 1 k, ∑ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime,
            hVal q * ((q : ℝ) ^ η - 1) := Finset.sum_biUnion hdisj
      _ ≤ ∑ j ∈ Finset.Icc 1 k,
            ((Real.exp (c * (j : ℝ) / k) - 1) / j + (1701 * (k : ℝ) * Real.exp c) / Real.log y) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj.1
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
          have hcj_pos : 0 < c * (j : ℝ) / k := by positivity
          -- Each q in bucket j has c * log q / log y ≤ c * j / k
          have hper_q : ∀ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime,
              hVal q * ((q : ℝ) ^ η - 1) ≤
              ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y)) * (hVal q * Real.log q) := by
            intro q hq
            rw [Finset.mem_filter, Finset.mem_Ioc] at hq
            have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.2.pos
            have hlogq_pos : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq.2.one_lt)
            have hq_le_exp : (q : ℝ) ≤ Real.exp ((j : ℝ) / k * Real.log y) :=
              (by exact_mod_cast hq.1.2 : (q : ℝ) ≤ cut j).trans (Nat.floor_le (Real.exp_pos _).le)
            have hlogq_le : Real.log q ≤ (j : ℝ) / k * Real.log y := by
              rw [← Real.log_exp ((j : ℝ) / k * Real.log y)]
              exact Real.log_le_log hq_pos hq_le_exp
            have hx_le : c * Real.log q / Real.log y ≤ c * (j : ℝ) / k := by
              rw [div_le_iff₀ hlogy_pos]
              have := mul_le_mul_of_nonneg_left hlogq_le hc.le
              linarith [show c * ((j : ℝ) / k * Real.log y) = c * (j : ℝ) / k * Real.log y by ring]
            have hmono := exp_sub_one_div_mono (by positivity : 0 < c * Real.log q / Real.log y) hx_le
            have hq_rpow : (q : ℝ) ^ η = Real.exp (c * Real.log q / Real.log y) := by
              rw [Real.rpow_def_of_pos hq_pos]; congr 1; dsimp [η]; ring
            rw [hq_rpow]
            have hsub_le : Real.exp (c * Real.log q / Real.log y) - 1 ≤
                ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y)) * Real.log q := by
              have hmul := mul_le_mul_of_nonneg_right hmono (by positivity : 0 ≤ c * Real.log q / Real.log y)
              rw [div_mul_cancel₀ _ (by positivity : c * Real.log q / Real.log y ≠ 0)] at hmul
              have halg : (Real.exp (c * (j : ℝ) / k) - 1) / (c * (j : ℝ) / k) *
                  (c * Real.log q / Real.log y) =
                  ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y)) * Real.log q := by
                field_simp [hc.ne', hj_pos.ne', hk_pos.ne', hlogy_pos.ne']
              linarith
            have hh_nn := hVal_nonneg q hq.2
            have hmul := mul_le_mul_of_nonneg_left hsub_le hh_nn
            linarith
          have hsum_hlog : ∑ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime,
              hVal q * Real.log q ≤ (1 / (k : ℝ)) * Real.log y + 1701 := by
            have hsp : (Finset.Icc 1 (cut j)).filter Nat.Prime =
                (Finset.Icc 1 (cut (j - 1))).filter Nat.Prime ∪
                (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime := by
              have hle := hcut_mono (j - 1) j (Nat.sub_le j 1)
              have hpos0 := hcut_pos (j - 1)
              ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
              by_cases hp : q.Prime
              · simp only [hp, and_true]; omega
              · simp [hp]
            have hdj2 : Disjoint ((Finset.Icc 1 (cut (j - 1))).filter Nat.Prime)
                ((Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime) := by
              rw [Finset.disjoint_left]; intro q h1 h2
              simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
            have hdiff_eq : ∑ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime, hVal q * Real.log q =
                (∑ q ∈ (Finset.Icc 1 (cut j)).filter Nat.Prime, hVal q * Real.log q) -
                (∑ q ∈ (Finset.Icc 1 (cut (j - 1))).filter Nat.Prime, hVal q * Real.log q) := by
              rw [hsp, Finset.sum_union hdj2]; ring
            rw [hdiff_eq]
            have hm1 := (abs_le.mp (mertens_hVal (cut j) (hcut_pos j))).2
            have hm2 := (abs_le.mp (mertens_hVal (cut (j - 1)) (hcut_pos (j - 1)))).1
            have hlog_hi : Real.log (cut j) ≤ (j : ℝ) / k * Real.log y := by
              rw [← Real.log_exp ((j : ℝ) / k * Real.log y)]
              exact Real.log_le_log (Nat.cast_pos.mpr (hcut_pos j)) (Nat.floor_le (Real.exp_pos _).le)
            have hlog_lo : ((j - 1 : ℕ) : ℝ) / k * Real.log y - 1 ≤ Real.log (cut (j - 1)) := by
              set x := Real.exp (((j - 1 : ℕ) : ℝ) / k * Real.log y)
              have hx1 : 1 ≤ x := Real.one_le_exp (by positivity)
              have hfl_ge : x / 2 ≤ (cut (j - 1) : ℝ) := by
                have hlt : x < (cut (j - 1) : ℝ) + 1 := Nat.lt_floor_add_one x
                have h1 : (1 : ℝ) ≤ (cut (j - 1) : ℝ) := by exact_mod_cast hcut_pos (j - 1)
                linarith
              have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
              have hlogx : Real.log (x / 2) ≤ Real.log (cut (j - 1)) :=
                Real.log_le_log (by positivity) hfl_ge
              rw [Real.log_div (by positivity) (by norm_num), Real.log_exp] at hlogx
              linarith
            have hsub_j : (j : ℝ) / k * Real.log y - ((j - 1 : ℕ) : ℝ) / k * Real.log y =
                (1 / (k : ℝ)) * Real.log y := by
              rw [Nat.cast_sub hj.1]; push_cast; ring
            linarith
          have hcoeff_nn : 0 ≤ (Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y) := by
            have : 1 ≤ Real.exp (c * (j : ℝ) / k) := Real.one_le_exp hcj_pos.le
            exact div_nonneg (by linarith) (by positivity)
          calc ∑ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime,
                  hVal q * ((q : ℝ) ^ η - 1)
              ≤ ∑ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime,
                  ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y)) *
                  (hVal q * Real.log q) := Finset.sum_le_sum hper_q
            _ = ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y)) *
                  ∑ q ∈ (Finset.Ioc (cut (j - 1)) (cut j)).filter Nat.Prime, hVal q * Real.log q :=
                (Finset.mul_sum _ _ _).symm
            _ ≤ ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k * Real.log y)) *
                  ((1 / (k : ℝ)) * Real.log y + 1701) :=
                mul_le_mul_of_nonneg_left hsum_hlog hcoeff_nn
            _ = (Real.exp (c * (j : ℝ) / k) - 1) / j +
                  1701 * ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k)) / Real.log y := by
                field_simp [hj_pos.ne', hk_pos.ne', hlogy_pos.ne']
            _ ≤ (Real.exp (c * (j : ℝ) / k) - 1) / j + (1701 * (k : ℝ) * Real.exp c) / Real.log y := by
                have hexp_le : Real.exp (c * (j : ℝ) / k) - 1 ≤ Real.exp c := by
                  have hle : c * (j : ℝ) / k ≤ c := by
                    rw [div_le_iff₀ hk_pos]
                    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj.2) hc.le
                  linarith [Real.exp_le_exp.mpr hle]
                have hjk_ge : 1 / (k : ℝ) ≤ (j : ℝ) / k :=
                  div_le_div_of_nonneg_right (by exact_mod_cast hj.1) hk_pos.le
                have hquot : (Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k) ≤ (k : ℝ) * Real.exp c := by
                  rw [div_le_iff₀ (by positivity)]
                  have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
                  have h2 : (k : ℝ) * Real.exp c * ((j : ℝ) / k) = (j : ℝ) * Real.exp c := by
                    field_simp [hk_pos.ne']
                  rw [h2]
                  have : Real.exp c ≤ (j : ℝ) * Real.exp c := by nlinarith [Real.exp_pos c]
                  linarith
                have hmul1701 : 1701 * ((Real.exp (c * (j : ℝ) / k) - 1) / ((j : ℝ) / k)) / Real.log y ≤
                    (1701 * (k : ℝ) * Real.exp c) / Real.log y := by
                  rw [show 1701 * (k : ℝ) * Real.exp c = 1701 * ((k : ℝ) * Real.exp c) by ring]
                  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquot (by norm_num)) hlogy_pos.le
                linarith
      _ = (∑ j ∈ Finset.Icc 1 k, (Real.exp (c * (j : ℝ) / k) - 1) / j) +
            (1701 * (k : ℝ) ^ 2 * Real.exp c) / Real.log y := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          congr 1; ring
  have hexp_mono : Real.exp (-c * (Real.log D / Real.log y) + ∑ q ∈ QPrimes y, hVal q * ((q : ℝ) ^ η - 1)) ≤
      Real.exp (-c * (Real.log D / Real.log y) +
        (∑ j ∈ Finset.Icc 1 k, (Real.exp (c * (j : ℝ) / k) - 1) / j) +
        (1701 * (k : ℝ) ^ 2 * Real.exp c) / Real.log y) := by
    refine Real.exp_le_exp.mpr ?_
    linarith
  linarith

/-- 0-prime + 1-prime decomposition lower bound on `selbergG (p - 1) D`. -/
lemma selbergG_zero_one_prime (y p : ℕ) (hyp : y ≤ p - 1) (D : ℝ) :
    selbergG y D +
      ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime, hVal q * selbergG y (D / q) ≤
      selbergG (p - 1) D := by
  classical
  let Qmid := (Finset.Ioc y (p - 1)).filter fun q => q.Prime ∧ 0 < rho q
  have hQmid_sum : ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime, hVal q * selbergG y (D / q) =
      ∑ q ∈ Qmid, hVal q * selbergG y (D / q) := by
    symm
    refine Finset.sum_subset (fun q hq => ?_) (fun q hq hnot => ?_)
    · simp only [Qmid, Finset.mem_filter] at hq ⊢; exact ⟨hq.1, hq.2.1⟩
    · simp only [Finset.mem_filter] at hq
      have hr0 : rho q = 0 := by
        by_contra hne
        exact hnot (Finset.mem_filter.mpr ⟨hq.1, hq.2, Nat.pos_of_ne_zero hne⟩)
      unfold hVal; simp [hr0]
  rw [hQmid_sum]
  let F0 := selbergFamily y D
  let F1 : ℕ → Finset (Finset ℕ) := fun q => (selbergFamily y (D / q)).image (insert q)
  have hF0_sub : F0 ⊆ selbergFamily (p - 1) D := by
    intro S hS
    dsimp only [F0] at hS
    unfold selbergFamily at hS ⊢
    rw [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    refine ⟨hS.1.trans fun r hr => ?_, hS.2⟩
    simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
    exact ⟨⟨hr.1.1, hr.1.2.trans hyp⟩, hr.2⟩
  have hF1_sub : ∀ q ∈ Qmid, F1 q ⊆ selbergFamily (p - 1) D := by
    intro q hq S hS
    rcases Finset.mem_image.mp hS with ⟨T, hT, rfl⟩
    have hq_mem : q ∈ QPrimes (p - 1) := by
      simp only [Qmid, QPrimes, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hq ⊢
      exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
    have hq_not_T : q ∉ T := by
      intro hmem
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hmem
      simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at h1
      simp only [Qmid, Finset.mem_filter, Finset.mem_Ioc] at hq
      omega
    unfold selbergFamily at hT ⊢
    rw [Finset.mem_filter, Finset.mem_powerset] at hT ⊢
    refine ⟨Finset.insert_subset hq_mem (hT.1.trans fun r hr => ?_), ?_⟩
    · simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at hr ⊢
      exact ⟨⟨hr.1.1, hr.1.2.trans hyp⟩, hr.2⟩
    · rw [Finset.prod_insert hq_not_T]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (Finset.mem_filter.mp hq).2.1.pos
      have hmul := mul_le_mul_of_nonneg_left hT.2 hq_pos.le
      rwa [mul_div_cancel₀ D hq_pos.ne'] at hmul
  have hdisj_F1 : Set.PairwiseDisjoint (Qmid : Set ℕ) F1 := by
    intro q1 hq1 q2 hq2 hne
    show Disjoint _ _
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    rcases Finset.mem_image.mp hS1 with ⟨T1, hT1, rfl⟩
    rcases Finset.mem_image.mp hS2 with ⟨T2, hT2, heq⟩
    have hq2_mem : q2 ∈ insert q1 T1 := heq ▸ Finset.mem_insert_self q2 T2
    rcases Finset.mem_insert.mp hq2_mem with rfl | hq2T1
    · exact hne rfl
    · have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1 hq2T1
      simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at h1
      have hq2' : q2 ∈ Qmid := hq2
      simp only [Qmid, Finset.mem_filter, Finset.mem_Ioc] at hq2'
      omega
  have hdisj_01 : Disjoint F0 (Qmid.biUnion F1) := by
    rw [Finset.disjoint_left]
    intro S hS0 hS1
    rcases Finset.mem_biUnion.mp hS1 with ⟨q, hq, hSq⟩
    rcases Finset.mem_image.mp hSq with ⟨T, _, rfl⟩
    have hq0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hS0).1 (Finset.mem_insert_self q T)
    simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at hq0
    simp only [Qmid, Finset.mem_filter, Finset.mem_Ioc] at hq
    omega
  have hF1_val : ∀ q ∈ Qmid, ∑ S ∈ F1 q, ∏ r ∈ S, hVal r = hVal q * selbergG y (D / q) := by
    intro q hq
    have hinj : Set.InjOn (insert q) (selbergFamily y (D / q) : Set (Finset ℕ)) := by
      intro T1 hT1 T2 hT2 heq
      have hq1 : q ∉ T1 := fun hm => by
        have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT1).1 hm
        simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at h1
        simp only [Qmid, Finset.mem_filter, Finset.mem_Ioc] at hq; omega
      have hq2 : q ∉ T2 := fun hm => by
        have h2 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT2).1 hm
        simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at h2
        simp only [Qmid, Finset.mem_filter, Finset.mem_Ioc] at hq; omega
      have := congrArg (fun X => X.erase q) heq
      simpa only [Finset.erase_insert hq1, Finset.erase_insert hq2] using this
    unfold F1 selbergG
    rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT => ?_
    have hqT : q ∉ T := fun hm => by
      have h1 := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hm
      simp only [QPrimes, Finset.mem_filter, Finset.mem_Icc] at h1
      simp only [Qmid, Finset.mem_filter, Finset.mem_Ioc] at hq; omega
    exact Finset.prod_insert hqT
  have hunion_sub : F0 ∪ Qmid.biUnion F1 ⊆ selbergFamily (p - 1) D :=
    Finset.union_subset hF0_sub (Finset.biUnion_subset.mpr hF1_sub)
  calc selbergG y D + ∑ q ∈ Qmid, hVal q * selbergG y (D / q)
      = (∑ S ∈ F0, ∏ r ∈ S, hVal r) + ∑ q ∈ Qmid, ∑ S ∈ F1 q, ∏ r ∈ S, hVal r := by
        rw [Finset.sum_congr rfl hF1_val]; rfl
    _ = ∑ S ∈ F0 ∪ Qmid.biUnion F1, ∏ r ∈ S, hVal r := by
        rw [Finset.sum_union hdisj_01, Finset.sum_biUnion hdisj_F1]
    _ ≤ selbergG (p - 1) D :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion_sub fun S hS _ =>
          Finset.prod_nonneg fun r hr =>
            (hVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hr)).le


-- ============================================================================
-- MODULE 7a: Pure-Nat Fixed-Point Certificate (scale 10000) & Soundness
-- ============================================================================

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma ceilDiv_sound (a b : ℕ) (hb : 0 < b) : (a : ℝ) / b ≤ (ceilDiv a b : ℝ) := by
  unfold ceilDiv
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  rw [div_le_iff₀ hb_pos]
  have h1 : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
  have h2 : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have h3 : a ≤ ((a + b - 1) / b) * b := by
    have hmul : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
    omega
  exact_mod_cast h3

lemma nat_div_le_real_div (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  by_cases hb : b = 0
  · subst hb; simp
  · have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)
    rw [le_div_iff₀ hb_pos]
    exact_mod_cast Nat.div_mul_le_self a b

lemma foldl_add_range_eq_sum (f : ℕ → ℕ) (n : ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  have hgen : ∀ (m a : ℕ), (List.range m).foldl (fun acc i => acc + f i) a =
      a + ∑ i ∈ Finset.range m, f i := by
    intro m
    induction m with
    | zero => intro a; simp
    | succ k ih =>
      intro a
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        Finset.sum_range_succ]
      omega
  simpa using hgen n 0

def expUB1_N (q : ℕ) : ℕ :=
  let s := (List.range 7).foldl (fun acc i =>
    acc + ceilDiv (10000 * q ^ i) (10000 ^ i * Nat.factorial i)) 0
  s + ceilDiv (10000 * q ^ 7 * 8) (10000 ^ 7 * Nat.factorial 7 * 7)

lemma expUB1_N_sound (q : ℕ) (hq : q ≤ 10000) :
    Real.exp ((q : ℝ) / 10000) ≤ (expUB1_N q : ℝ) / 10000 := by
  have hq0 : (0 : ℝ) ≤ (q : ℝ) / 10000 := by positivity
  have hq1 : (q : ℝ) / 10000 ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact_mod_cast hq
  have hb := Real.exp_bound' hq0 hq1 (n := 7) (by decide)
  unfold expUB1_N
  rw [foldl_add_range_eq_sum]
  push_cast
  rw [add_div, Finset.sum_div]
  have hsum_le : ∑ i ∈ Finset.range 7, ((q : ℝ) / 10000) ^ i / (Nat.factorial i : ℝ) ≤
      ∑ i ∈ Finset.range 7,
        (ceilDiv (10000 * q ^ i) (10000 ^ i * Nat.factorial i) : ℝ) / 10000 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hden_pos : 0 < 10000 ^ i * Nat.factorial i :=
      Nat.mul_pos (pow_pos (by decide) i) (Nat.factorial_pos i)
    have hc := ceilDiv_sound (10000 * q ^ i) (10000 ^ i * Nat.factorial i) hden_pos
    have hEq : ((q : ℝ) / 10000) ^ i / (Nat.factorial i : ℝ) =
        (((10000 * q ^ i : ℕ) : ℝ) / ((10000 ^ i * Nat.factorial i : ℕ) : ℝ)) / 10000 := by
      push_cast; rw [div_pow]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)]
    rw [hEq]
    exact div_le_div_of_nonneg_right hc (by norm_num)
  have hrem_le : ((q : ℝ) / 10000) ^ 7 * ((7 : ℕ) + 1) / ((Nat.factorial 7 : ℝ) * (7 : ℕ)) ≤
      (ceilDiv (10000 * q ^ 7 * 8) (10000 ^ 7 * Nat.factorial 7 * 7) : ℝ) / 10000 := by
    have hden_pos : 0 < 10000 ^ 7 * Nat.factorial 7 * 7 := by decide
    have hc := ceilDiv_sound (10000 * q ^ 7 * 8) (10000 ^ 7 * Nat.factorial 7 * 7) hden_pos
    have hEq : ((q : ℝ) / 10000) ^ 7 * ((7 : ℕ) + 1) / ((Nat.factorial 7 : ℝ) * (7 : ℕ)) =
        (((10000 * q ^ 7 * 8 : ℕ) : ℝ) / ((10000 ^ 7 * Nat.factorial 7 * 7 : ℕ) : ℝ)) / 10000 := by
      push_cast; rw [div_pow]; field_simp; ring
    rw [hEq]
    exact div_le_div_of_nonneg_right hc (by norm_num)
  linarith

def expUB4_N (q : ℕ) : ℕ :=
  let u := expUB1_N (ceilDiv q 4)
  let u2 := ceilDiv (u * u) 10000
  ceilDiv (u2 * u2) 10000

lemma expUB4_N_sound (q : ℕ) (hq : q ≤ 40000) :
    Real.exp ((q : ℝ) / 10000) ≤ (expUB4_N q : ℝ) / 10000 := by
  have hq4 : ceilDiv q 4 ≤ 10000 := by unfold ceilDiv; omega
  have hq_le : (q : ℝ) / 40000 ≤ (ceilDiv q 4 : ℝ) / 10000 := by
    have hc := ceilDiv_sound q 4 (by decide)
    have : (q : ℝ) / 40000 = ((q : ℝ) / 4) / 10000 := by ring
    rw [this]; exact div_le_div_of_nonneg_right hc (by norm_num)
  let u := expUB1_N (ceilDiv q 4)
  let u2 := ceilDiv (u * u) 10000
  have hu : Real.exp ((q : ℝ) / 40000) ≤ (u : ℝ) / 10000 :=
    (Real.exp_le_exp.mpr hq_le).trans (expUB1_N_sound (ceilDiv q 4) hq4)
  have hu2 : ((u : ℝ) / 10000) ^ 2 ≤ (u2 : ℝ) / 10000 := by
    have hc := ceilDiv_sound (u * u) 10000 (by decide)
    have heq : ((u : ℝ) / 10000) ^ 2 = (((u * u : ℕ) : ℝ) / 10000) / 10000 := by
      push_cast; ring
    rw [heq]; exact div_le_div_of_nonneg_right hc (by norm_num)
  have hu4 : ((u2 : ℝ) / 10000) ^ 2 ≤ (expUB4_N q : ℝ) / 10000 := by
    have hc := ceilDiv_sound (u2 * u2) 10000 (by decide)
    have heq : ((u2 : ℝ) / 10000) ^ 2 = (((u2 * u2 : ℕ) : ℝ) / 10000) / 10000 := by
      push_cast; ring
    rw [heq]; exact div_le_div_of_nonneg_right hc (by norm_num)
  have hpow : Real.exp ((q : ℝ) / 10000) = ((Real.exp ((q : ℝ) / 40000)) ^ 2) ^ 2 := by
    rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; ring
  rw [hpow]
  have hsq1 : (Real.exp ((q : ℝ) / 40000)) ^ 2 ≤ (u2 : ℝ) / 10000 :=
    (pow_le_pow_left₀ (Real.exp_pos _).le hu 2).trans hu2
  exact (pow_le_pow_left₀ (by positivity) hsq1 2).trans hu4

def EqRaw_N (c : ℕ) : ℕ :=
  ((List.range 10).foldl (fun acc j0 =>
    let j := j0 + 1
    let e := expUB4_N (ceilDiv (c * j) 10)
    acc + ceilDiv (e - 10000) j) 0) + 100

lemma EqRaw_N_sound (c : ℕ) (hc : c ≤ 40000) :
    (∑ j ∈ Finset.Icc (1 : ℕ) 10, (Real.exp (((c : ℝ) / 10000) * (j : ℝ) / 10) - 1) / j) + 1 / 100 ≤
      (EqRaw_N c : ℝ) / 10000 := by
  unfold EqRaw_N
  rw [foldl_add_range_eq_sum]
  push_cast
  rw [add_div, Finset.sum_div]
  have h100 : (100 : ℝ) / 10000 = 1 / 100 := by norm_num
  rw [h100]
  have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 10, (Real.exp (((c : ℝ) / 10000) * (j : ℝ) / 10) - 1) / j ≤
      ∑ j0 ∈ Finset.range 10,
        (ceilDiv (expUB4_N (ceilDiv (c * (j0 + 1)) 10) - 10000) (j0 + 1) : ℝ) / 10000 := by
    have hbij : ∑ j ∈ Finset.Icc (1 : ℕ) 10, (Real.exp (((c : ℝ) / 10000) * (j : ℝ) / 10) - 1) / j =
        ∑ j0 ∈ Finset.range 10, (Real.exp (((c : ℝ) / 10000) * ((j0 + 1 : ℕ) : ℝ) / 10) - 1) / (j0 + 1 : ℕ) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
      · intro j1 h1 j2 h2 h; rw [Finset.mem_Icc] at h1 h2; omega
      · intro j0 hj0; rw [Finset.mem_range] at hj0
        exact ⟨j0 + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro j hj; rw [Finset.mem_Icc] at hj; have hj1 : j - 1 + 1 = j := by omega
        rw [hj1]
    rw [hbij]
    refine Finset.sum_le_sum fun j0 hj0 => ?_
    rw [Finset.mem_range] at hj0
    set j := j0 + 1
    have hj_le10 : j ≤ 10 := by omega
    have hcj_le : ceilDiv (c * j) 10 ≤ 40000 := by
      unfold ceilDiv
      have : c * j ≤ 40000 * 10 := Nat.mul_le_mul hc hj_le10
      omega
    have harg_le : ((c : ℝ) / 10000) * (j : ℝ) / 10 ≤ (ceilDiv (c * j) 10 : ℝ) / 10000 := by
      have hcd := ceilDiv_sound (c * j) 10 (by decide)
      have heq : ((c : ℝ) / 10000) * (j : ℝ) / 10 = (((c * j : ℕ) : ℝ) / 10) / 10000 := by
        push_cast; ring
      rw [heq]; exact div_le_div_of_nonneg_right hcd (by norm_num)
    have hexp := (Real.exp_le_exp.mpr harg_le).trans (expUB4_N_sound (ceilDiv (c * j) 10) hcj_le)
    have he_ge : 10000 ≤ expUB4_N (ceilDiv (c * j) 10) := by
      have h1 : (1 : ℝ) ≤ Real.exp (((c : ℝ) / 10000) * (j : ℝ) / 10) := Real.one_le_exp (by positivity)
      have h2 : (10000 : ℝ) ≤ (expUB4_N (ceilDiv (c * j) 10) : ℝ) := by linarith
      exact_mod_cast h2
    have hsub : Real.exp (((c : ℝ) / 10000) * (j : ℝ) / 10) - 1 ≤
        ((expUB4_N (ceilDiv (c * j) 10) - 10000 : ℕ) : ℝ) / 10000 := by
      rw [Nat.cast_sub he_ge]; push_cast; linarith
    have hcd2 := ceilDiv_sound (expUB4_N (ceilDiv (c * j) 10) - 10000) j (by omega)
    calc (Real.exp (((c : ℝ) / 10000) * (j : ℝ) / 10) - 1) / j
        ≤ (((expUB4_N (ceilDiv (c * j) 10) - 10000 : ℕ) : ℝ) / 10000) / j :=
          div_le_div_of_nonneg_right hsub (Nat.cast_nonneg j)
      _ = (((expUB4_N (ceilDiv (c * j) 10) - 10000 : ℕ) : ℝ) / j) / 10000 := by ring
      _ ≤ (ceilDiv (expUB4_N (ceilDiv (c * j) 10) - 10000) j : ℝ) / 10000 :=
          div_le_div_of_nonneg_right hcd2 (by norm_num)
  linarith

def EqPairs_N : List (ℕ × ℕ) :=
  [(6000, 7330), (10000, 13730), (14000, 21980), (18000, 32720), (22000, 46880)]

lemma EqPairs_N_valid : ∀ p ∈ EqPairs_N, 0 < p.1 ∧ p.1 ≤ 22000 ∧ EqRaw_N p.1 ≤ p.2 := by
  decide

lemma EqRaw_N_two_lt : EqRaw_N 20000 < 40000 := by
  decide

def expLB_N_aux (y n : ℕ) : ℕ × ℕ :=
  (List.range n).foldl (fun (acc, term) i =>
    if i = 0 then (10000, 10000)
    else let t := (term * y) / (10000 * i); (acc + t, t)) (0, 0)

def expLB_N (y : ℕ) : ℕ := (expLB_N_aux y 9).1

lemma expLB_N_aux_sound (y n : ℕ) (hn : 1 ≤ n) :
    10000 ≤ (expLB_N_aux y n).1 ∧
    ((expLB_N_aux y n).2 : ℝ) / 10000 ≤ ((y : ℝ) / 10000) ^ (n - 1) / (Nat.factorial (n - 1) : ℝ) ∧
    ((expLB_N_aux y n).1 : ℝ) / 10000 ≤
      ∑ i ∈ Finset.range n, ((y : ℝ) / 10000) ^ i / (Nat.factorial i : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [expLB_N_aux]
  | succ m hm ih =>
    have hstep : expLB_N_aux y (m + 1) =
        let p := expLB_N_aux y m
        let t := (p.2 * y) / (10000 * m)
        (p.1 + t, t) := by
      unfold expLB_N_aux
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hm0 : m ≠ 0 := by omega
      simp [hm0]
    rw [hstep]
    rcases ih with ⟨h1, h2, h3⟩
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have ht_le : ((((expLB_N_aux y m).2 * y) / (10000 * m) : ℕ) : ℝ) / 10000 ≤
        ((y : ℝ) / 10000) ^ m / (Nat.factorial m : ℝ) := by
      have hd := nat_div_le_real_div ((expLB_N_aux y m).2 * y) (10000 * m)
      have hfac : (Nat.factorial m : ℝ) = (m : ℝ) * (Nat.factorial (m - 1) : ℝ) := by
        have hm_eq : m = (m - 1) + 1 := by omega
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_eq.symm
        conv_lhs => rw [hm_eq, Nat.factorial_succ]
        push_cast; rw [hm_cast]
      have hpow : ((y : ℝ) / 10000) ^ m = ((y : ℝ) / 10000) ^ (m - 1) * ((y : ℝ) / 10000) := by
        have : m = (m - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      calc ((((expLB_N_aux y m).2 * y) / (10000 * m) : ℕ) : ℝ) / 10000
          ≤ ((((expLB_N_aux y m).2 * y : ℕ) : ℝ) / ((10000 * m : ℕ) : ℝ)) / 10000 :=
            div_le_div_of_nonneg_right hd (by norm_num)
        _ = (((expLB_N_aux y m).2 : ℝ) / 10000) * (((y : ℝ) / 10000) / m) := by
            push_cast; field_simp [hm_pos.ne']
        _ ≤ (((y : ℝ) / 10000) ^ (m - 1) / (Nat.factorial (m - 1) : ℝ)) * (((y : ℝ) / 10000) / m) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((y : ℝ) / 10000) ^ m / (Nat.factorial m : ℝ) := by
            rw [hpow, hfac]
            field_simp [hm_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - 1))]
    refine ⟨h1.trans (Nat.le_add_right _ _), ?_, ?_⟩
    · simpa only [Nat.add_sub_cancel] using ht_le
    · rw [Finset.sum_range_succ]
      push_cast; rw [add_div]
      linarith

lemma expLB_N_sound (y : ℕ) :
    10000 ≤ expLB_N y ∧ (expLB_N y : ℝ) / 10000 ≤ Real.exp ((y : ℝ) / 10000) := by
  have h := expLB_N_aux_sound y 9 (by decide)
  exact ⟨h.1, h.2.2.trans (Real.sum_le_exp_of_nonneg (by positivity) 9)⟩

def expNegUB_N (y : ℤ) : ℕ :=
  if 0 < y then ceilDiv 100000000 (expLB_N y.toNat) else 10000

lemma expNegUB_N_sound (y : ℤ) :
    min 1 (Real.exp (-((y : ℝ) / 10000))) ≤ (expNegUB_N y : ℝ) / 10000 := by
  unfold expNegUB_N
  split_ifs with hy
  · have hy_eq : (y.toNat : ℝ) = (y : ℝ) := by
      have : (y.toNat : ℤ) = y := Int.toNat_of_nonneg hy.le
      exact_mod_cast this
    have hLB := expLB_N_sound y.toNat
    have hLB_pos : 0 < expLB_N y.toNat := by omega
    have hLB_rpos : (0 : ℝ) < (expLB_N y.toNat : ℝ) / 10000 := by positivity
    have hinv : Real.exp (-((y : ℝ) / 10000)) ≤ 1 / ((expLB_N y.toNat : ℝ) / 10000) := by
      rw [Real.exp_neg, one_div, ← hy_eq]
      exact inv_anti₀ hLB_rpos hLB.2
    have hcd := ceilDiv_sound 100000000 (expLB_N y.toNat) hLB_pos
    have heq : 1 / ((expLB_N y.toNat : ℝ) / 10000) = ((100000000 : ℝ) / (expLB_N y.toNat : ℝ)) / 10000 := by
      field_simp [Nat.cast_ne_zero.mpr hLB_pos.ne']; ring
    rw [heq] at hinv
    exact (min_le_right _ _).trans (hinv.trans (div_le_div_of_nonneg_right (by simpa using hcd) (by norm_num)))
  · norm_num

def Rq_N (s : ℕ) : ℕ :=
  EqPairs_N.foldl (fun acc ce =>
    min acc (expNegUB_N ((((ce.1 * s) / 10000 : ℕ) : ℤ) - (ce.2 : ℤ)))) 10000

lemma Rq_N_le_10000 (s : ℕ) : Rq_N s ≤ 10000 := by
  have h : ∀ (L : List (ℕ × ℕ)) (a : ℕ), a ≤ 10000 →
      L.foldl (fun acc ce => min acc (expNegUB_N ((((ce.1 * s) / 10000 : ℕ) : ℤ) - (ce.2 : ℤ)))) a ≤ 10000 := by
    intro L
    induction L with
    | nil => intro a ha; exact ha
    | cons ce rest ih =>
      intro a ha
      simp only [List.foldl_cons]
      exact ih _ ((min_le_left _ _).trans ha)
  exact h EqPairs_N 10000 le_rfl

lemma one_sub_Rq_N_le (y : ℕ) (hy : 2 ≤ y) (hlogy : (2 : ℝ) * 10 ^ 8 ≤ Real.log y)
    (D : ℝ) (hD : 1 ≤ D) (s : ℕ) (hs : (s : ℝ) / 10000 ≤ Real.log D / Real.log y) :
    ((10000 - Rq_N s : ℕ) : ℝ) / 10000 ≤ selbergG y D * V y := by
  have hGV_nn : 0 ≤ selbergG y D * V y :=
    mul_nonneg ((selbergG_ge_one y D hD).trans' zero_le_one) (V_pos y).le
  have hsub_eq : ((10000 - Rq_N s : ℕ) : ℝ) / 10000 = 1 - (Rq_N s : ℝ) / 10000 := by
    rw [Nat.cast_sub (Rq_N_le_10000 s)]; push_cast; ring
  rw [hsub_eq]
  have hfold : ∀ (L : List (ℕ × ℕ)) (acc : ℕ),
      (∀ p ∈ L, 0 < p.1 ∧ p.1 ≤ 22000 ∧ EqRaw_N p.1 ≤ p.2) →
      1 - (acc : ℝ) / 10000 ≤ selbergG y D * V y →
      1 - ((L.foldl (fun a ce =>
        min a (expNegUB_N ((((ce.1 * s) / 10000 : ℕ) : ℤ) - (ce.2 : ℤ)))) acc : ℕ) : ℝ) / 10000 ≤
        selbergG y D * V y := by
    intro L
    induction L with
    | nil => intro acc _ hacc; exact hacc
    | cons ce rest ih =>
      intro acc hL hacc
      simp only [List.foldl_cons]
      refine ih _ (fun p hp => hL p (List.mem_cons_of_mem ce hp)) ?_
      have hce := hL ce List.mem_cons_self
      have hc_pos : (0 : ℝ) < (ce.1 : ℝ) / 10000 := by
        have : 0 < ce.1 := hce.1; positivity
      have hrank := rankin_lower y hy D hD ((ce.1 : ℝ) / 10000) hc_pos 10 (by decide)
      have hEq_s := EqRaw_N_sound ce.1 (by omega)
      have hEq_le : (EqRaw_N ce.1 : ℝ) / 10000 ≤ (ce.2 : ℝ) / 10000 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hce.2.2) (by norm_num)
      have herr_ub : (1701 * (10 : ℝ) ^ 2 * Real.exp ((ce.1 : ℝ) / 10000)) / Real.log y ≤ 1 / 100 := by
        have hexp_le : Real.exp ((ce.1 : ℝ) / 10000) ≤ 10 := by
          have h1 : (ce.1 : ℝ) / 10000 ≤ (22000 : ℝ) / 10000 :=
            div_le_div_of_nonneg_right (by exact_mod_cast hce.2.1) (by norm_num)
          have h2 := (Real.exp_le_exp.mpr h1).trans (expUB4_N_sound 22000 (by decide))
          have h3 : expUB4_N 22000 ≤ 100000 := by decide
          have h3R : (expUB4_N 22000 : ℝ) / 10000 ≤ 10 := by
            rw [div_le_iff₀ (by norm_num)]; exact_mod_cast h3
          exact h2.trans h3R
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have hcs_le : ((((ce.1 * s) / 10000 : ℕ) : ℝ) / 10000) ≤
          ((ce.1 : ℝ) / 10000) * (Real.log D / Real.log y) := by
        have hd := nat_div_le_real_div (ce.1 * s) 10000
        calc ((((ce.1 * s) / 10000 : ℕ) : ℝ) / 10000)
            ≤ ((((ce.1 * s : ℕ) : ℝ) / 10000) / 10000) := div_le_div_of_nonneg_right hd (by norm_num)
          _ = ((ce.1 : ℝ) / 10000) * ((s : ℝ) / 10000) := by push_cast; ring
          _ ≤ ((ce.1 : ℝ) / 10000) * (Real.log D / Real.log y) :=
              mul_le_mul_of_nonneg_left hs hc_pos.le
      set yZ : ℤ := (((ce.1 * s) / 10000 : ℕ) : ℤ) - (ce.2 : ℤ)
      have hexp_le : Real.exp (-((ce.1 : ℝ) / 10000) * (Real.log D / Real.log y) +
          (∑ j ∈ Finset.Icc (1 : ℕ) 10, (Real.exp (((ce.1 : ℝ) / 10000) * (j : ℝ) / 10) - 1) / j) +
          (1701 * (10 : ℝ) ^ 2 * Real.exp ((ce.1 : ℝ) / 10000)) / Real.log y) ≤
          Real.exp (-((yZ : ℝ) / 10000)) := by
        refine Real.exp_le_exp.mpr ?_
        have hyZ : (yZ : ℝ) / 10000 = (((ce.1 * s) / 10000 : ℕ) : ℝ) / 10000 - (ce.2 : ℝ) / 10000 := by
          dsimp only [yZ]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; ring
        rw [hyZ]
        linarith
      have hneg_ub := expNegUB_N_sound yZ
      have hmin_le : 1 - (expNegUB_N yZ : ℝ) / 10000 ≤ selbergG y D * V y := by
        rcases min_cases (1 : ℝ) (Real.exp (-((yZ : ℝ) / 10000))) with ⟨heq, _⟩ | ⟨heq, _⟩
        · rw [heq] at hneg_ub; linarith
        · rw [heq] at hneg_ub; linarith
      rw [Nat.cast_min]
      rcases min_cases (acc : ℝ) (expNegUB_N yZ : ℝ) with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [heq]; exact hacc
      · rw [heq]; exact hmin_le
  unfold Rq_N
  refine hfold EqPairs_N 10000 EqPairs_N_valid ?_
  norm_num; exact hGV_nn

lemma two_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hf_cont : ContinuousOn f (Set.Ici 1) := by
    refine ContinuousOn.sub ?_ ?_
    · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht)
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have : (1 : ℝ) ≤ t := ht; linarith
  have hf_deriv : ∀ t ∈ interior (Set.Ici (1 : ℝ)), 0 ≤ deriv f t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := lt_trans zero_lt_one ht
    have ht1_pos : 0 < t + 1 := by linarith
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht_pos.ne'
    have hd2 : HasDerivAt (fun u : ℝ => 2 * (u - 1) / (u + 1))
        ((2 * 1 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2) t := by
      have ha : HasDerivAt (fun u : ℝ => 2 * (u - 1)) (2 * 1) t :=
        ((hasDerivAt_id t).sub_const 1).const_mul 2
      have hb : HasDerivAt (fun u : ℝ => u + 1) 1 t := (hasDerivAt_id t).add_const 1
      exact ha.div hb ht1_pos.ne'
    have hdf : HasDerivAt f (t⁻¹ - (2 * 1 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2) t :=
      hd1.sub hd2
    rw [hdf.deriv]
    have heq : t⁻¹ - (2 * 1 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 =
        (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
      field_simp [ht_pos.ne', ht1_pos.ne']; ring
    rw [heq]
    positivity
  have hmono : MonotoneOn f (Set.Ici 1) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 1) hf_cont
      (fun t ht => by
        rw [interior_Ici] at ht
        have ht_pos : 0 < t := lt_trans zero_lt_one ht
        have ht1_pos : 0 < t + 1 := by linarith
        exact ((Real.hasDerivAt_log ht_pos.ne').sub
          ((((hasDerivAt_id t).sub_const 1).const_mul 2).div
            ((hasDerivAt_id t).add_const 1) ht1_pos.ne')).differentiableAt.differentiableWithinAt)
      hf_deriv
  have h0 : f 1 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  dsimp only [f] at h0
  simp only [Real.log_one, sub_self, mul_zero, zero_div] at h0
  linarith

def logLB_N (a b : ℕ) : ℕ := (20000 * (b - a)) / (b + a)

lemma logLB_N_sound (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) :
    (logLB_N a b : ℝ) / 10000 ≤ Real.log ((b : ℝ) / a) := by
  unfold logLB_N
  have hd := nat_div_le_real_div (20000 * (b - a)) (b + a)
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hba_ge1 : (1 : ℝ) ≤ (b : ℝ) / a := (one_le_div ha_pos).mpr (by exact_mod_cast hab)
  have h2 := two_sub_div_add_le_log hba_ge1
  have halg : (((20000 * (b - a) : ℕ) : ℝ) / ((b + a : ℕ) : ℝ)) / 10000 =
      2 * ((b : ℝ) / a - 1) / ((b : ℝ) / a + 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hab, Nat.cast_add]
    field_simp [ha_pos.ne', (by positivity : (b : ℝ) + a ≠ 0)]
    ring
  calc ((20000 * (b - a) / (b + a) : ℕ) : ℝ) / 10000
      ≤ (((20000 * (b - a) : ℕ) : ℝ) / ((b + a : ℕ) : ℝ)) / 10000 :=
        div_le_div_of_nonneg_right hd (by norm_num)
    _ = 2 * ((b : ℝ) / a - 1) / ((b : ℝ) / a + 1) := halg
    _ ≤ Real.log ((b : ℝ) / a) := h2

def sig01_N (t α : ℕ) : ℕ :=
  let hi := min 9900 (t - ceilDiv (6 * α) 5)
  let term0 := 10000 - Rq_N ((t * 10000) / α)
  let term1 :=
    if α < hi then
      let step := (hi - α) / 8
      (List.range 8).foldl (fun acc i =>
        let a := α + i * step
        let b := α + (i + 1) * step
        let r := 10000 - Rq_N (((t - b) * 10000) / α)
        let l := logLB_N a b - 20
        acc + (r * l) / 10000) 0
    else 0
  (99 * α * (term0 + term1)) / 1000000

def sigBucket_N (t α : ℕ) : ℕ :=
  if α = 0 then 10000 - Rq_N t else sig01_N t α

def buckets_N : List (ℕ × ℕ × ℕ) :=
  [(18, 19, 2000), (19, 20, 2500), (20, 21, 2500), (21, 22, 2500),
   (22, 23, 3000), (23, 24, 3000), (24, 25, 3000), (25, 26, 3000),
   (26, 27, 4000), (27, 28, 4000), (28, 29, 4000), (29, 30, 4000),
   (30, 33, 5000), (33, 36, 5000), (36, 39, 6000), (39, 42, 6000),
   (42, 45, 0), (45, 48, 0), (48, 60, 0), (60, 72, 0), (72, 84, 0)]

def mainBound_N : ℕ :=
  buckets_N.foldl (fun acc x =>
    let t := ((x.1 - 6) * 10000) / 12 - 100
    let s := sigBucket_N t x.2.2
    acc + ceilDiv (10000 * (x.2.1 - x.1) * (10000 - s)) (18 * s)) 0

lemma buckets_N_valid : ∀ x ∈ buckets_N,
    18 ≤ x.1 ∧ x.1 < x.2.1 ∧ x.2.1 ≤ 84 ∧
    (x.2.2 = 0 ∨ (2000 ≤ x.2.2 ∧ x.2.2 ≤ 6000)) ∧
    3000 ≤ sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2 ∧
    sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2 ≤ 10000 := by
  decide

lemma mainBound_N_lt : mainBound_N < 8700 := by
  decide

lemma floor_exp_log_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.log x - 1 ≤ Real.log (Nat.floor x) ∧ Real.log (Nat.floor x) ≤ Real.log x := by
  have hfl_pos : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
  have hfl_rpos : (0 : ℝ) < Nat.floor x := Nat.cast_pos.mpr hfl_pos
  constructor
  · have hx_lt : x < (Nat.floor x : ℝ) + 1 := Nat.lt_floor_add_one x
    have hfl_ge : x / 2 ≤ (Nat.floor x : ℝ) := by
      have : (1 : ℝ) ≤ Nat.floor x := by exact_mod_cast hfl_pos
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.log (x / 2) ≤ Real.log (Nat.floor x) := Real.log_le_log (by linarith) hfl_ge
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    linarith
  · exact Real.log_le_log hfl_rpos (Nat.floor_le (by linarith))

lemma mul_div_10000_le (r l : ℕ) :
    (((r * l / 10000 : ℕ) : ℝ) / 10000) ≤ ((r : ℝ) / 10000) * ((l : ℝ) / 10000) := by
  have hd := nat_div_le_real_div (r * l) 10000
  calc (((r * l / 10000 : ℕ) : ℝ) / 10000)
      ≤ ((((r * l : ℕ) : ℝ) / 10000) / 10000) := div_le_div_of_nonneg_right hd (by norm_num)
    _ = ((r : ℝ) / 10000) * ((l : ℝ) / 10000) := by rw [Nat.cast_mul]; ring

lemma sigBucket_N_le_selbergG_mul_V (p : ℕ) (hp : p.Prime)
    (hlogp : (10 : ℝ) ^ 10 ≤ Real.log p)
    (D : ℝ) (hD : 1 ≤ D) (t α : ℕ)
    (ht : (t : ℝ) / 10000 ≤ Real.log D / Real.log p)
    (hα : α = 0 ∨ (2000 ≤ α ∧ α ≤ 6000)) :
    (sigBucket_N t α : ℝ) / 10000 ≤ selbergG (p - 1) D * V (p - 1) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hlogp_pos : 0 < Real.log p := by linarith
  have hp1_ge5 : 5 ≤ p - 1 := by
    by_contra hlt
    have hp5 : p ≤ 5 := by omega
    have hlog5 : Real.log p ≤ 5 := by
      have : (p : ℝ) ≤ 5 := by exact_mod_cast hp5
      linarith [Real.log_le_sub_one_of_pos hp_pos]
    linarith
  have hlogpm_ge : Real.log p - 1 ≤ Real.log (p - 1 : ℕ) := by
    have hpm_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le]; simp
    have hge_half : (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
      rw [hpm_cast]
      have : (6 : ℝ) ≤ p := by exact_mod_cast (by omega : 6 ≤ p)
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := Real.log_le_log (by linarith) hge_half
    rw [Real.log_div hp_pos.ne' (by norm_num)] at h1
    linarith
  have hlogpm_pos : 0 < Real.log (p - 1 : ℕ) := by linarith
  have hlogpm_le : Real.log (p - 1 : ℕ) ≤ Real.log p :=
    Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le p 1)
  unfold sigBucket_N
  rcases hα with rfl | ⟨hα_lo, hα_hi⟩
  · simp only [↓reduceIte]
    have ht_le : (t : ℝ) / 10000 ≤ Real.log D / Real.log (p - 1 : ℕ) :=
      ht.trans (div_le_div_of_nonneg_left (Real.log_nonneg hD) hlogpm_pos hlogpm_le)
    exact one_sub_Rq_N_le (p - 1) (by omega) (by linarith) D hD t ht_le
  · have hα_ne : α ≠ 0 := by omega
    simp only [hα_ne, ↓reduceIte]
    set αR : ℝ := (α : ℝ) / 10000
    have hα_loR : (1 / 5 : ℝ) ≤ αR := by
      dsimp [αR]; rw [le_div_iff₀ (by norm_num)]
      have : (2000 : ℝ) ≤ α := by exact_mod_cast hα_lo
      linarith
    have hα_hiR : αR ≤ 3 / 5 := by
      dsimp [αR]; rw [div_le_iff₀ (by norm_num)]
      have : (α : ℝ) ≤ 6000 := by exact_mod_cast hα_hi
      linarith
    have hα_pos : 0 < αR := by linarith
    let y : ℕ := Nat.floor (Real.exp (αR * Real.log p))
    have hexp_α_ge : (1 : ℝ) ≤ Real.exp (αR * Real.log p) := Real.one_le_exp (by positivity)
    have hlogy_bds := floor_exp_log_bounds hexp_α_ge
    rw [Real.log_exp] at hlogy_bds
    have hlogy_ge : (10 : ℝ) ^ 9 ≤ Real.log y := by dsimp [y]; nlinarith
    have hy_ge5 : 5 ≤ y := by
      by_contra hlt
      have hy4 : (y : ℝ) ≤ 4 := by exact_mod_cast (by omega : y ≤ 4)
      have hy_pos : (0 : ℝ) < y := Nat.cast_pos.mpr (Nat.le_floor (by exact_mod_cast hexp_α_ge))
      have hlog4 : Real.log y ≤ 4 := by linarith [Real.log_le_sub_one_of_pos hy_pos]
      linarith
    have hcut_le_pm : ∀ β : ℝ, β ≤ 99 / 100 → Nat.floor (Real.exp (β * Real.log p)) ≤ p - 1 := by
      intro β hβ
      have h1 : Real.exp (β * Real.log p) ≤ (p : ℝ) / 2 := by
        have hdiff : β * Real.log p ≤ Real.log p - 1 := by nlinarith
        have h2 : Real.exp (β * Real.log p) ≤ Real.exp (Real.log p - 1) := Real.exp_le_exp.mpr hdiff
        rw [Real.exp_sub, Real.exp_log hp_pos] at h2
        have he2 : (2 : ℝ) ≤ Real.exp 1 := by
          have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 2
          simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
        exact h2.trans (div_le_div_of_nonneg_left hp_pos.le (by norm_num) he2)
      have hfl : (Nat.floor (Real.exp (β * Real.log p)) : ℝ) ≤ (p : ℝ) / 2 :=
        (Nat.floor_le (Real.exp_pos _).le).trans h1
      have hp6 : (6 : ℝ) ≤ p := by exact_mod_cast (by omega : 6 ≤ p)
      have hnat : (Nat.floor (Real.exp (β * Real.log p)) : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hp.one_le]; simp; linarith
      exact_mod_cast hnat
    have hy_le_pm : y ≤ p - 1 := hcut_le_pm αR (by linarith)
    -- Step 1: V (p - 1) / V y ≥ (99 / 100) * αR
    have hVratio : (99 / 100 : ℝ) * αR ≤ V (p - 1) / V y := by
      have hVp_le : V p ≤ V (p - 1) := V_antitone (Nat.sub_le p 1)
      have hVy_pos : 0 < V y := V_pos y
      have hVp_pos : 0 < V p := V_pos p
      have hup := (V_div_V_bounds y p hy_ge5 (hy_le_pm.trans (Nat.sub_le p 1))).2
      have hexp_err : Real.exp (1610 / Real.log y) ≤ 1001 / 1000 := by
        have hx : 1610 / Real.log y ≤ 1 / 10000 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h1 : Real.exp (1610 / Real.log y) ≤ Real.exp (1 / 10000) := Real.exp_le_exp.mpr hx
        have h2 := Real.exp_bound' (x := 1 / 10000) (by norm_num) (by norm_num) (n := 2) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h2
        linarith
      have hlog_ratio : Real.log p / Real.log y ≤ (1001 / 1000) / αR := by
        rw [div_le_div_iff₀ (by linarith) hα_pos]
        have : αR * Real.log p - 1 ≤ Real.log y := hlogy_bds.1
        nlinarith
      have hVyp_le : V y / V p ≤ (1001 / 1000) * ((1001 / 1000) / αR) :=
        hup.trans (mul_le_mul hexp_err hlog_ratio (div_nonneg hlogp_pos.le (by linarith)) (by norm_num))
      have hinv : (V y / V p)⁻¹ = V p / V y := by field_simp [hVp_pos.ne', hVy_pos.ne']
      have h1 : ((1001 / 1000) * ((1001 / 1000) / αR))⁻¹ ≤ V p / V y := by
        rw [← hinv]; exact inv_anti₀ (div_pos hVy_pos hVp_pos) hVyp_le
      have h2 : (99 / 100 : ℝ) * αR ≤ ((1001 / 1000) * ((1001 / 1000) / αR))⁻¹ := by
        have : ((1001 / 1000 : ℝ) * ((1001 / 1000) / αR))⁻¹ = (1000000 / 1002001 : ℝ) * αR := by
          field_simp [hα_pos.ne']; ring
        rw [this]; nlinarith
      exact (h2.trans h1).trans (div_le_div_of_nonneg_right hVp_le hVy_pos.le)
    -- Step 2: 0-prime term
    have hterm0 : ((10000 - Rq_N ((t * 10000) / α) : ℕ) : ℝ) / 10000 ≤ selbergG y D * V y := by
      have hs : (((t * 10000) / α : ℕ) : ℝ) / 10000 ≤ Real.log D / Real.log y := by
        have hlogy_pos : 0 < Real.log y := by linarith
        have hlogD_nn : 0 ≤ Real.log D := Real.log_nonneg hD
        have hd := nat_div_le_real_div (t * 10000) α
        calc (((t * 10000) / α : ℕ) : ℝ) / 10000
            ≤ (((t * 10000 : ℕ) : ℝ) / α) / 10000 := div_le_div_of_nonneg_right hd (by norm_num)
          _ = ((t : ℝ) / 10000) / αR := by dsimp [αR]; push_cast; field_simp [hα_pos.ne']
          _ ≤ (Real.log D / Real.log p) / αR := div_le_div_of_nonneg_right ht hα_pos.le
          _ = Real.log D / (αR * Real.log p) := by field_simp [hα_pos.ne', hlogp_pos.ne']
          _ ≤ Real.log D / Real.log y := div_le_div_of_nonneg_left hlogD_nn hlogy_pos hlogy_bds.2
      exact one_sub_Rq_N_le y (by omega) (by linarith) D hD ((t * 10000) / α) hs
    -- Step 3: 1-prime term
    let hi : ℕ := min 9900 (t - ceilDiv (6 * α) 5)
    let term1 : ℕ :=
      if α < hi then
        let step := (hi - α) / 8
        (List.range 8).foldl (fun acc i =>
          let a := α + i * step
          let b := α + (i + 1) * step
          let r := 10000 - Rq_N (((t - b) * 10000) / α)
          let l := logLB_N a b - 20
          acc + (r * l) / 10000) 0
      else 0
    have hterm1 : (term1 : ℝ) / 10000 ≤
        ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime, hVal q * (selbergG y (D / q) * V y) := by
      have hsum_nn : 0 ≤ ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
          hVal q * (selbergG y (D / q) * V y) := by
        refine Finset.sum_nonneg fun q hq => ?_
        have hh := hVal_nonneg q (Finset.mem_filter.mp hq).2
        have hG_nn : 0 ≤ selbergG y (D / q) := by
          unfold selbergG
          exact Finset.sum_nonneg fun S hS =>
            Finset.prod_nonneg fun r hr =>
              (hVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hr)).le
        exact mul_nonneg hh (mul_nonneg hG_nn (V_pos y).le)
      dsimp only [term1]
      split_ifs with hhi
      · let step : ℕ := (hi - α) / 8
        rw [foldl_add_range_eq_sum, Nat.cast_sum, Finset.sum_div]
        by_cases hstep0 : step = 0
        · -- If step = 0, a = b so logLB_N a b = 0, sum = 0 ≤ hsum_nn

          have hzero' : ∑ i ∈ Finset.range 8,
              ((((10000 - Rq_N (((t - (α + (i + 1) * step)) * 10000) / α)) *
                (logLB_N (α + i * step) (α + (i + 1) * step) - 20) / 10000 : ℕ) : ℝ) / 10000) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [hstep0, logLB_N]
          rw [hzero']; exact hsum_nn
        have hstep_pos : 0 < step := Nat.pos_of_ne_zero hstep0
        let cutQ : ℕ → ℕ := fun i => Nat.floor (Real.exp (((α + i * step : ℕ) : ℝ) / 10000 * Real.log p))
        have hcutQ0 : cutQ 0 = y := by simp [cutQ, y, αR]
        have hcutQ8 : cutQ 8 ≤ p - 1 := by
          have h8 : α + 8 * step ≤ hi := by
            have : 8 * step ≤ hi - α := Nat.mul_div_le (hi - α) 8
            omega
          have hhi_le : hi ≤ 9900 := Nat.min_le_left _ _
          have hβ : ((α + 8 * step : ℕ) : ℝ) / 10000 ≤ 99 / 100 := by
            rw [div_le_iff₀ (by norm_num)]
            have : ((α + 8 * step : ℕ) : ℝ) ≤ 9900 := by exact_mod_cast (h8.trans hhi_le)
            linarith
          exact hcut_le_pm _ hβ
        have hcutQ_mono : ∀ i j, i ≤ j → cutQ i ≤ cutQ j := fun i j hij =>
          Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left (Nat.mul_le_mul_right step hij) α)
              (by norm_num)) hlogp_pos.le))
        have hsub_u : (Finset.range 8).biUnion
            (fun i => (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime) ⊆
            (Finset.Ioc y (p - 1)).filter Nat.Prime := by
          intro q hq
          rcases Finset.mem_biUnion.mp hq with ⟨i, hi8, hqi⟩
          rw [Finset.mem_range] at hi8
          rw [Finset.mem_filter, Finset.mem_Ioc] at hqi ⊢
          have h1 : y ≤ cutQ i := hcutQ0 ▸ hcutQ_mono 0 i (Nat.zero_le i)
          have h2 : cutQ (i + 1) ≤ p - 1 := (hcutQ_mono (i + 1) 8 (by omega)).trans hcutQ8
          exact ⟨⟨by omega, by omega⟩, hqi.2⟩
        have hdisj_u : Set.PairwiseDisjoint (Finset.range 8 : Set ℕ)
            (fun i => (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime) := by
          intro i _ j _ hij
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro q hqi hqj
          rw [Finset.mem_filter, Finset.mem_Ioc] at hqi hqj
          rcases lt_or_gt_of_ne hij with hlt | hgt
          · have := hcutQ_mono (i + 1) j (by omega); omega
          · have := hcutQ_mono (j + 1) i (by omega); omega
        calc ∑ i ∈ Finset.range 8,
              ((((10000 - Rq_N (((t - (α + (i + 1) * step)) * 10000) / α)) *
                (logLB_N (α + i * step) (α + (i + 1) * step) - 20) / 10000 : ℕ) : ℝ) / 10000)
            ≤ ∑ i ∈ Finset.range 8,
                ∑ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime,
                  hVal q * (selbergG y (D / q) * V y) := by
              refine Finset.sum_le_sum fun i hi8 => ?_
              rw [Finset.mem_range] at hi8
              set a : ℕ := α + i * step
              set b : ℕ := α + (i + 1) * step
              have hab : a < b := by dsimp [a, b]; nlinarith
              have hb_le_hi : b ≤ hi := by
                have h1 : (i + 1) * step ≤ 8 * step := Nat.mul_le_mul_right step (by omega)
                have h2 : 8 * step ≤ hi - α := Nat.mul_div_le (hi - α) 8
                omega
              have hhi_le_t : hi ≤ t - ceilDiv (6 * α) 5 := Nat.min_le_right _ _
              have hb_lt_t : b < t := by
                have hce : 0 < ceilDiv (6 * α) 5 := by unfold ceilDiv; omega
                omega
              have hper_q : ∀ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime,
                  ((10000 - Rq_N (((t - b) * 10000) / α) : ℕ) : ℝ) / 10000 ≤
                    selbergG y (D / q) * V y := by
                intro q hq
                rw [Finset.mem_filter, Finset.mem_Ioc] at hq
                have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.2.pos
                have hq_le : (q : ℝ) ≤ Real.exp ((b : ℝ) / 10000 * Real.log p) :=
                  (by exact_mod_cast hq.1.2 : (q : ℝ) ≤ cutQ (i + 1)).trans (Nat.floor_le (Real.exp_pos _).le)
                have hlogq_le : Real.log q ≤ (b : ℝ) / 10000 * Real.log p := by
                  rw [← Real.log_exp ((b : ℝ) / 10000 * Real.log p)]
                  exact Real.log_le_log hq_pos hq_le
                have hlogDq : ((t - b : ℕ) : ℝ) / 10000 * Real.log p ≤ Real.log (D / q) := by
                  rw [Real.log_div (by linarith) hq_pos.ne', Nat.cast_sub hb_lt_t.le]
                  have hlogD : (t : ℝ) / 10000 * Real.log p ≤ Real.log D := (le_div_iff₀ hlogp_pos).mp ht
                  linarith
                have hDq_ge1 : 1 ≤ D / q := by
                  rw [← Real.log_nonneg_iff (div_pos (by linarith) hq_pos)]
                  have : (0 : ℝ) ≤ ((t - b : ℕ) : ℝ) / 10000 * Real.log p := by positivity
                  linarith
                have hs : (((t - b) * 10000 / α : ℕ) : ℝ) / 10000 ≤ Real.log (D / q) / Real.log y := by
                  have hlogy_pos : 0 < Real.log y := by linarith
                  have hd := nat_div_le_real_div ((t - b) * 10000) α
                  calc (((t - b) * 10000 / α : ℕ) : ℝ) / 10000
                      ≤ ((((t - b) * 10000 : ℕ) : ℝ) / α) / 10000 :=
                        div_le_div_of_nonneg_right hd (by norm_num)
                    _ = (((t - b : ℕ) : ℝ) / 10000 * Real.log p) / (αR * Real.log p) := by
                        dsimp [αR]; push_cast; field_simp [hα_pos.ne', hlogp_pos.ne']
                    _ ≤ Real.log (D / q) / (αR * Real.log p) :=
                        div_le_div_of_nonneg_right hlogDq (by positivity)
                    _ ≤ Real.log (D / q) / Real.log y :=
                        div_le_div_of_nonneg_left (Real.log_nonneg hDq_ge1) hlogy_pos hlogy_bds.2
                exact one_sub_Rq_N_le y (by omega) (by linarith) (D / q) hDq_ge1 (((t - b) * 10000) / α) hs
              have hsum_h : ((logLB_N a b - 20 : ℕ) : ℝ) / 10000 ≤
                  ∑ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime, hVal q := by
                by_cases h20 : logLB_N a b ≤ 20
                · have : logLB_N a b - 20 = 0 := Nat.sub_eq_zero_of_le h20
                  rw [this]; simp only [Nat.cast_zero, zero_div]
                  exact Finset.sum_nonneg fun q hq => hVal_nonneg q (Finset.mem_filter.mp hq).2
                push Not at h20
                rw [Nat.cast_sub h20.le]; push_cast
                have ha_pos : 0 < a := by omega
                have hci_ge5 : 5 ≤ cutQ i := hy_ge5.trans (hcutQ0 ▸ hcutQ_mono 0 i (Nat.zero_le i))
                have hci_le : cutQ i ≤ cutQ (i + 1) := hcutQ_mono i (i + 1) (Nat.le_succ i)
                have hsh := sum_hVal_Ioc_ge (cutQ i) (cutQ (i + 1)) hci_ge5 hci_le
                have hbds_a := floor_exp_log_bounds (Real.one_le_exp (by positivity : 0 ≤ (a : ℝ) / 10000 * Real.log p))
                have hbds_b := floor_exp_log_bounds (Real.one_le_exp (by positivity : 0 ≤ (b : ℝ) / 10000 * Real.log p))
                rw [Real.log_exp] at hbds_a hbds_b
                have hlog_ci_ge : (10 : ℝ) ^ 9 ≤ Real.log (cutQ i) :=
                  hlogy_ge.trans (Real.log_le_log (by positivity)
                    (by exact_mod_cast (hcutQ0 ▸ hcutQ_mono 0 i (Nat.zero_le i))))
                have hlogLB := logLB_N_sound a b ha_pos hab.le
                have hquot_ge : ((b : ℝ) / a) * (1 - 1 / 10 ^ 8) ≤
                    Real.log (cutQ (i + 1)) / Real.log (cutQ i) := by
                  have hlog_ci_pos : 0 < Real.log (cutQ i) := by linarith
                  rw [le_div_iff₀ hlog_ci_pos]
                  have ha_rpos : (0 : ℝ) < a := Nat.cast_pos.mpr ha_pos
                  have hb_ge : (1 / 5 : ℝ) ≤ (b : ℝ) / 10000 := by
                    have : (2000 : ℝ) ≤ b := by exact_mod_cast (by omega : 2000 ≤ b)
                    rw [le_div_iff₀ (by norm_num)]; linarith
                  have hmul : ((b : ℝ) / a) * (1 - 1 / 10 ^ 8) * Real.log (cutQ i) ≤
                      ((b : ℝ) / a) * (1 - 1 / 10 ^ 8) * ((a : ℝ) / 10000 * Real.log p) :=
                    mul_le_mul_of_nonneg_left hbds_a.2 (by positivity)
                  have halg : ((b : ℝ) / a) * (1 - 1 / 10 ^ 8) * ((a : ℝ) / 10000 * Real.log p) =
                      (b : ℝ) / 10000 * Real.log p - ((b : ℝ) / 10000) * Real.log p / 10 ^ 8 := by
                    field_simp [ha_rpos.ne']
                  have hlog_b : (b : ℝ) / 10000 * Real.log p - 1 ≤ Real.log (cutQ (i + 1)) := hbds_b.1
                  have hge1 : 1 ≤ ((b : ℝ) / 10000) * Real.log p / 10 ^ 8 := by
                    have hprod : (2 : ℝ) * 10 ^ 9 ≤ ((b : ℝ) / 10000) * Real.log p := by
                      have hmul2 := mul_le_mul hb_ge hlogp (by norm_num) (by linarith only [hb_ge])
                      linarith only [hmul2]
                    linarith only [hprod]
                  linarith only [hmul, halg, hlog_b, hge1]
                have hlog_quot : Real.log ((b : ℝ) / a) - 1 / 1000 ≤
                    Real.log (Real.log (cutQ (i + 1)) / Real.log (cutQ i)) := by
                  have h1 : Real.log (((b : ℝ) / a) * (1 - 1 / 10 ^ 8)) ≤
                      Real.log (Real.log (cutQ (i + 1)) / Real.log (cutQ i)) :=
                    Real.log_le_log (by positivity) hquot_ge
                  rw [Real.log_mul (by positivity) (by norm_num)] at h1
                  have hlog_eps : -1 / 1000 ≤ Real.log (1 - 1 / 10 ^ 8 : ℝ) := by
                    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (by norm_num : (0 : ℝ) < 1 - 1 / 10 ^ 8))
                    rw [Real.log_inv] at h; linarith only [h]
                  linarith only [h1, hlog_eps]
                have herr1610 : 1610 / Real.log (cutQ i) ≤ 1 / 1000 := by
                  rw [div_le_div_iff₀ (by linarith only [hlog_ci_ge]) (by norm_num)]
                  linarith only [hlog_ci_ge]
                have hsub20 : ((logLB_N a b : ℝ) - 20) / 10000 = (logLB_N a b : ℝ) / 10000 - 1 / 500 := by ring
                rw [hsub20]
                linarith only [hsh, hlogLB, hlog_quot, herr1610]
              have hstep_i : (((10000 - Rq_N (((t - b) * 10000) / α)) * (logLB_N a b - 20) / 10000 : ℕ) : ℝ) / 10000 ≤
                  ∑ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime,
                    hVal q * (selbergG y (D / q) * V y) := by
                refine (mul_div_10000_le _ _).trans ?_
                calc (((10000 - Rq_N (((t - b) * 10000) / α) : ℕ) : ℝ) / 10000) *
                      (((logLB_N a b - 20 : ℕ) : ℝ) / 10000)
                    ≤ (((10000 - Rq_N (((t - b) * 10000) / α) : ℕ) : ℝ) / 10000) *
                        ∑ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime, hVal q :=
                      mul_le_mul_of_nonneg_left hsum_h (div_nonneg (Nat.cast_nonneg _) (by norm_num))
                  _ = ∑ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime,
                        hVal q * (((10000 - Rq_N (((t - b) * 10000) / α) : ℕ) : ℝ) / 10000) := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => mul_comm _ _
                  _ ≤ ∑ q ∈ (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime,
                        hVal q * (selbergG y (D / q) * V y) :=
                      Finset.sum_le_sum fun q hq =>
                        mul_le_mul_of_nonneg_left (hper_q q hq) (hVal_nonneg q (Finset.mem_filter.mp hq).2)
              exact hstep_i

          _ = ∑ q ∈ (Finset.range 8).biUnion
                (fun i => (Finset.Ioc (cutQ i) (cutQ (i + 1))).filter Nat.Prime),
                hVal q * (selbergG y (D / q) * V y) := (Finset.sum_biUnion hdisj_u).symm
          _ ≤ ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
                hVal q * (selbergG y (D / q) * V y) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun q hq _ => by
                have hh := hVal_nonneg q (Finset.mem_filter.mp hq).2
                have hG_nn : 0 ≤ selbergG y (D / q) := by
                  unfold selbergG
                  exact Finset.sum_nonneg fun S hS =>
                    Finset.prod_nonneg fun r hr =>
                      (hVal_pos (Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1 hr)).le
                exact mul_nonneg hh (mul_nonneg hG_nn (V_pos y).le)
      · simp only [Nat.cast_zero, zero_div]; exact hsum_nn
    -- Step 4: Combine via selbergG_zero_one_prime!
    have hdecomp := selbergG_zero_one_prime y p hy_le_pm D
    have hVy_pos : 0 < V y := V_pos y
    have hVpm_pos : 0 < V (p - 1) := V_pos (p - 1)
    have hsig_le : (sig01_N t α : ℝ) / 10000 ≤
        ((99 / 100 : ℝ) * αR) *
          (((10000 - Rq_N ((t * 10000) / α) : ℕ) : ℝ) / 10000 + (term1 : ℝ) / 10000) := by
      unfold sig01_N
      change (((99 * α * ((10000 - Rq_N ((t * 10000) / α)) + term1)) / 1000000 : ℕ) : ℝ) / 10000 ≤ _
      generalize (10000 - Rq_N ((t * 10000) / α)) = t0N
      generalize term1 = t1N
      have hd := nat_div_le_real_div (99 * α * (t0N + t1N)) 1000000
      calc (((99 * α * (t0N + t1N)) / 1000000 : ℕ) : ℝ) / 10000
          ≤ ((((99 * α * (t0N + t1N) : ℕ) : ℝ) / 1000000) / 10000) :=
            div_le_div_of_nonneg_right hd (by norm_num)
        _ = ((99 / 100 : ℝ) * αR) * (((t0N : ℝ) / 10000) + ((t1N : ℝ) / 10000)) := by
            dsimp [αR]; push_cast; ring
    have hmul_V : (V (p - 1) / V y) *
        (selbergG y D * V y + ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
          hVal q * (selbergG y (D / q) * V y)) =
        (selbergG y D + ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
          hVal q * selbergG y (D / q)) * V (p - 1) := by
      have hpull : ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
          hVal q * (selbergG y (D / q) * V y) =
          (∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime, hVal q * selbergG y (D / q)) * V y := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull, ← add_mul]; field_simp [hVy_pos.ne']
    calc (sig01_N t α : ℝ) / 10000
        ≤ ((99 / 100 : ℝ) * αR) *
            (((10000 - Rq_N ((t * 10000) / α) : ℕ) : ℝ) / 10000 + (term1 : ℝ) / 10000) := hsig_le
      _ ≤ (V (p - 1) / V y) *
            (selbergG y D * V y + ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
              hVal q * (selbergG y (D / q) * V y)) :=
          mul_le_mul hVratio (add_le_add hterm0 hterm1) (add_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) (div_nonneg (Nat.cast_nonneg _) (by norm_num))) (div_nonneg hVpm_pos.le hVy_pos.le)
      _ = (selbergG y D + ∑ q ∈ (Finset.Ioc y (p - 1)).filter Nat.Prime,
            hVal q * selbergG y (D / q)) * V (p - 1) := hmul_V
      _ ≤ selbergG (p - 1) D * V (p - 1) :=
          mul_le_mul_of_nonneg_right hdecomp hVpm_pos.le


-- ============================================================================
-- MODULE 7b: 1-Step Buchstab, Main Buckets, Dyadic Tail, and Final Theorem
-- ============================================================================

/-- 1-step Buchstab inequality: `siftCount N z0 - ∑_{z0 < p ≤ z} siftP N p ≤ siftCount N z`. -/
lemma buchstab_one_step (N z0 z : ℕ) (_hz : z0 ≤ z) :
    (siftCount N z0 : ℝ) - ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (siftP N p : ℝ) ≤
      (siftCount N z : ℝ) := by
  classical
  let A0 := (Finset.Icc 1 N).filter fun n => ∀ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, ¬ p ∣ qf n
  let Az := (Finset.Icc 1 N).filter fun n => ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime, ¬ p ∣ qf n
  let Ap : ℕ → Finset ℕ := fun p => (Finset.Icc 1 N).filter fun n =>
    p ∣ qf n ∧ ∀ q ∈ (Finset.Icc 1 (p - 1)).filter Nat.Prime, ¬ q ∣ qf n
  have hcover : A0 ⊆ Az ∪ ((Finset.Ioc z0 z).filter Nat.Prime).biUnion Ap := by
    intro n hn
    simp only [A0, Finset.mem_filter] at hn
    by_cases hclean : ∀ p ∈ (Finset.Icc 1 z).filter Nat.Prime, ¬ p ∣ qf n
    · refine Finset.mem_union_left _ ?_
      simp only [Az, Finset.mem_filter]
      exact ⟨hn.1, fun p ⟨hp1, hp2⟩ => hclean p (Finset.mem_filter.mpr ⟨hp1, hp2⟩)⟩
    · refine Finset.mem_union_right _ ?_
      push Not at hclean
      rcases hclean with ⟨p0, hp0_mem, hp0_dvd⟩
      rw [Finset.mem_filter, Finset.mem_Icc] at hp0_mem
      have hex : ∃ p, p.Prime ∧ p ≤ z ∧ p ∣ qf n := ⟨p0, hp0_mem.2, hp0_mem.1.2, hp0_dvd⟩
      let p := Nat.find hex
      have hp_spec : p.Prime ∧ p ≤ z ∧ p ∣ qf n := Nat.find_spec hex
      have hp_gt : z0 < p := by
        by_contra hle
        push Not at hle
        exact hn.2 p ⟨Finset.mem_Icc.mpr ⟨hp_spec.1.one_le, hle⟩, hp_spec.1⟩ hp_spec.2.2
      have hp_min : ∀ q ∈ (Finset.Icc 1 (p - 1)).filter Nat.Prime, ¬ q ∣ qf n := by
        intro q hq hqdvd
        rw [Finset.mem_filter, Finset.mem_Icc] at hq
        have hq_lt : q < p := by have := hp_spec.1.two_le; omega
        exact Nat.find_min hex hq_lt ⟨hq.2, by omega, hqdvd⟩
      refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt, hp_spec.2.1⟩, hp_spec.1⟩, ?_⟩
      simp only [Ap, Finset.mem_filter]
      exact ⟨hn.1, hp_spec.2.2, fun q ⟨hq1, hq2⟩ => hp_min q (Finset.mem_filter.mpr ⟨hq1, hq2⟩)⟩
  have hcard : A0.card ≤ Az.card + ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (Ap p).card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left Finset.card_biUnion_le _))
  have hA0 : A0.card = siftCount N z0 := by
    unfold siftCount; congr 1
  have hAz : Az.card = siftCount N z := by
    unfold siftCount; congr 1
  have hAp : ∀ p, (Ap p).card = siftP N p := fun p => by
    unfold siftP; congr 1
  rw [hA0, hAz] at hcard
  have hsum_eq : ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (Ap p).card =
      ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, siftP N p :=
    Finset.sum_congr rfl fun p _ => hAp p
  rw [hsum_eq] at hcard
  have hcardR : (siftCount N z0 : ℝ) ≤ (siftCount N z : ℝ) +
      ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (siftP N p : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- Exact equivalence between `siftCount N (⌊N^{1/3}⌋₊)` and the cube-root rough set. -/
lemma siftCount_eq_rough_card (N : ℕ) (hN : 1 ≤ N) :
    siftCount N (Nat.floor (Real.exp (Real.log N / 3))) =
      (by classical exact ((Finset.Icc 1 N).filter fun n =>
        ∀ p ∈ (qf n).primeFactors, N < p ^ 3).card) := by
  classical
  unfold siftCount
  congr 1
  ext n
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  have hqf_ne : qf n ≠ 0 := by unfold qf; omega
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hiff_cut : ∀ p : ℕ, 1 ≤ p → (p ≤ Nat.floor (Real.exp (Real.log N / 3)) ↔ p ^ 3 ≤ N) := by
    intro p hp1
    rw [Nat.le_floor_iff (Real.exp_pos _).le]
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp1
    constructor
    · intro hle
      have h3 : (p : ℝ) ^ 3 ≤ (Real.exp (Real.log N / 3)) ^ 3 := pow_le_pow_left₀ hp_pos.le hle 3
      rw [← Real.exp_nat_mul] at h3
      have hmul : (3 : ℕ) * (Real.log N / 3) = Real.log N := by push_cast; ring
      rw [hmul, Real.exp_log hN_pos] at h3
      exact_mod_cast h3
    · intro hle
      have h3 : (p : ℝ) ^ 3 ≤ (N : ℝ) := by exact_mod_cast hle
      have hlog : Real.log ((p : ℝ) ^ 3) ≤ Real.log N := Real.log_le_log (pow_pos hp_pos 3) h3
      rw [Real.log_pow] at hlog
      have hlogp : Real.log p ≤ Real.log N / 3 := by push_cast at hlog; linarith
      calc (p : ℝ) = Real.exp (Real.log p) := (Real.exp_log hp_pos).symm
        _ ≤ Real.exp (Real.log N / 3) := Real.exp_le_exp.mpr hlogp
  constructor
  · intro h p hp_fac
    rw [Nat.mem_primeFactors] at hp_fac
    by_contra hle
    push Not at hle
    have hp_cut := (hiff_cut p hp_fac.1.one_le).mpr hle
    exact h p ⟨Finset.mem_Icc.mpr ⟨hp_fac.1.one_le, hp_cut⟩, hp_fac.1⟩ hp_fac.2.1
  · intro h p hp_mem hdvd
    rw [Finset.mem_Icc] at hp_mem
    have hlt := h p (Nat.mem_primeFactors.mpr ⟨hp_mem.2, hdvd, hqf_ne⟩)
    have hle := (hiff_cut p hp_mem.1.1).mp hp_mem.1.2
    omega

/-- Combine Buchstab + Brun + Selberg into the excess-sum lower bound. -/
lemma buchstab_brun_selberg_lower (N z0 z r : ℕ) (hz : z0 ≤ z)
    (Dp : ℕ → ℝ) (hDp : ∀ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, 1 ≤ Dp p) :
    (N : ℝ) * V z -
      (N : ℝ) * (∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
        ((rho p : ℝ) / p) * V (p - 1) * (1 / (selbergG (p - 1) (Dp p) * V (p - 1)) - 1)) -
      (N : ℝ) * (∏ p ∈ (Finset.Icc 1 z0).filter Nat.Prime, (1 + 2 * ((rho p : ℝ) / p))) /
        (2 : ℝ) ^ (2 * r + 2) -
      (2 * (z0 : ℝ) + 1) ^ (2 * r + 1) -
      (∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
        (rho p : ℝ) * (Dp p * (Real.log (Dp p) + 1)) ^ 2) ≤
      (siftCount N z : ℝ) := by
  have hbuch := buchstab_one_step N z0 z hz
  have hbrun := brun_pure_lower N z0 r
  have hsel : ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (siftP N p : ℝ) ≤
      (∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
        (N : ℝ) * ((rho p : ℝ) / p) / selbergG (p - 1) (Dp p)) +
      (∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
        (rho p : ℝ) * (Dp p * (Real.log (Dp p) + 1)) ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      selberg_upper_p N p (Finset.mem_filter.mp hp).2 (Dp p) (hDp p hp)
  have htel := V_sub_V_eq_sum z0 z hz
  have hmain_id : (N : ℝ) * V z0 -
      ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
        (N : ℝ) * ((rho p : ℝ) / p) / selbergG (p - 1) (Dp p) =
      (N : ℝ) * V z -
      (N : ℝ) * ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
        ((rho p : ℝ) / p) * V (p - 1) * (1 / (selbergG (p - 1) (Dp p) * V (p - 1)) - 1) := by
    have hV0 : V z0 = V z + ∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, ((rho p : ℝ) / p) * V (p - 1) := by
      linarith
    rw [hV0, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hsub : (∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (N : ℝ) * (((rho p : ℝ) / p) * V (p - 1))) -
        (∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime, (N : ℝ) * ((rho p : ℝ) / p) / selbergG (p - 1) (Dp p)) =
        -(∑ p ∈ (Finset.Ioc z0 z).filter Nat.Prime,
          (N : ℝ) * (((rho p : ℝ) / p) * V (p - 1) * (1 / (selbergG (p - 1) (Dp p) * V (p - 1)) - 1))) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hG_pos : 0 < selbergG (p - 1) (Dp p) := by linarith [selbergG_ge_one (p - 1) (Dp p) (hDp p hp)]
      have hV_pos : 0 < V (p - 1) := V_pos (p - 1)
      field_simp [hG_pos.ne', hV_pos.ne']
      ring
    linarith
  linarith

-- Helper: log x ≤ 4 * √(√x) for x ≥ 1
lemma log_le_four_sqrt_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
  have hpow : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
    have h1 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt hs1.le
    have h2 : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx0.le
    calc (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [h1]
      _ = x := h2
  calc Real.log x = Real.log ((Real.sqrt (Real.sqrt x)) ^ 4) := by rw [hpow]
    _ = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by rw [Real.log_pow]; norm_num
    _ ≤ 4 * (Real.sqrt (Real.sqrt x) - 1) := by linarith [Real.log_le_sub_one_of_pos hs2]
    _ ≤ 4 * Real.sqrt (Real.sqrt x) := by linarith

-- Helper: log x ≤ 2 * √x for x ≥ 1
lemma log_le_two_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  calc Real.log x = Real.log ((Real.sqrt x) ^ 2) := by rw [Real.sq_sqrt hx0.le]
    _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
    _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos hs]
    _ ≤ 2 * Real.sqrt x := by linarith

-- Helper: buckets_N chain covers (cutV N 84, cutV N 18]
lemma list_chain_cover {f : ℕ → ℕ} (_hf_anti : ∀ a b, a ≤ b → f b ≤ f a)
    (L : List (ℕ × ℕ × ℕ)) (a0 b0 : ℕ)
    (hchain : ∀ (p : ℕ), f b0 < p → p ≤ f a0 → ∃ x ∈ L, f x.2.1 < p ∧ p ≤ f x.1)
    (g : ℕ → ℝ) (hg_nn : ∀ p, 0 ≤ g p) :
    ∑ p ∈ (Finset.Ioc (f b0) (f a0)).filter Nat.Prime, g p ≤
      (L.map fun x => ∑ p ∈ (Finset.Ioc (f x.2.1) (f x.1)).filter Nat.Prime, g p).sum := by
  have h1 : ∀ (M : List (ℕ × ℕ × ℕ)) (S : Finset ℕ),
      (∀ p ∈ S, ∃ x ∈ M, p ∈ (Finset.Ioc (f x.2.1) (f x.1)).filter Nat.Prime) →
      ∑ p ∈ S, g p ≤ (M.map fun x => ∑ p ∈ (Finset.Ioc (f x.2.1) (f x.1)).filter Nat.Prime, g p).sum := by
    intro M
    induction M with
    | nil =>
      intro S hS
      have hSE : S = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp; rcases hS p hp with ⟨x, hx, _⟩; exact List.not_mem_nil hx
      simp [hSE]
    | cons x rest ih =>
      intro S hS
      classical
      let B := (Finset.Ioc (f x.2.1) (f x.1)).filter Nat.Prime
      have hsp : S = (S ∩ B) ∪ (S \ B) := by ext p; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hdj : Disjoint (S ∩ B) (S \ B) := Finset.disjoint_left.mpr fun p h1 h2 =>
        (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
      rw [hsp, Finset.sum_union hdj, List.map_cons, List.sum_cons]
      have hleft : ∑ p ∈ S ∩ B, g p ≤ ∑ p ∈ B, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ => hg_nn p
      have hright : ∑ p ∈ S \ B, g p ≤
          (rest.map fun y => ∑ p ∈ (Finset.Ioc (f y.2.1) (f y.1)).filter Nat.Prime, g p).sum := by
        refine ih (S \ B) fun p hp => ?_
        rw [Finset.mem_sdiff] at hp
        rcases hS p hp.1 with ⟨y, hy, hpB⟩
        rcases List.mem_cons.mp hy with rfl | hyr
        · exact absurd hpB hp.2
        · exact ⟨y, hyr, hpB⟩
      linarith
  refine h1 L ((Finset.Ioc (f b0) (f a0)).filter Nat.Prime) fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  rcases hchain p hp.1.1 hp.1.2 with ⟨x, hx, h1, h2⟩
  exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp.2⟩⟩

/-- Adjacency chain check for a list of intervals covering `[18, 84]`. -/
def isChain : List (ℕ × ℕ × ℕ) → ℕ → ℕ → Bool
  | [], a, b => decide (a = b)
  | x :: rest, a, b => decide (x.1 = a) && isChain rest x.2.1 b

lemma buckets_N_isChain : isChain buckets_N 18 84 = true := by
  decide

lemma isChain_cover {f : ℕ → ℕ} (L : List (ℕ × ℕ × ℕ)) (a b : ℕ)
    (hc : isChain L a b = true) (p : ℕ) (hlo : f b < p) (hhi : p ≤ f a) :
    ∃ x ∈ L, f x.2.1 < p ∧ p ≤ f x.1 := by
  induction L generalizing a with
  | nil =>
    simp only [isChain, decide_eq_true_eq] at hc
    subst hc; omega
  | cons x rest ih =>
    simp only [isChain, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨rfl, hrest⟩
    by_cases hmid : f x.2.1 < p
    · exact ⟨x, List.mem_cons_self, hmid, hhi⟩
    · push Not at hmid
      rcases ih x.2.1 hrest hmid with ⟨y, hy, h1, h2⟩
      exact ⟨y, List.mem_cons_of_mem x hy, h1, h2⟩

-- Helper: foldl add on List equals map-sum
lemma foldl_add_list_eq_sum {α : Type*} (L : List α) (f : α → ℕ) :
    L.foldl (fun acc x => acc + f x) 0 = (L.map f).sum := by
  have hgen : ∀ (M : List α) (a : ℕ), M.foldl (fun acc x => acc + f x) a = a + (M.map f).sum := by
    intro M
    induction M with
    | nil => intro a; simp
    | cons x rest ih =>
      intro a
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      omega
  simpa using hgen L 0

-- Helper: exp(9) ≥ 4000 and exp(13) ≥ 4
lemma exp_nine_ge : (4000 : ℝ) ≤ Real.exp 9 := by
  have h3 : (19 : ℝ) ≤ Real.exp 3 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3) 8
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hpow : Real.exp 9 = (Real.exp 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  have h19 : (19 : ℝ) ^ 3 ≤ (Real.exp 3) ^ 3 := pow_le_pow_left₀ (by norm_num) h3 3
  linarith [show (4000 : ℝ) ≤ (19 : ℝ) ^ 3 by norm_num]

lemma exp_thirteen_ge : (4 : ℝ) ≤ Real.exp 13 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13) 2
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have h := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 4) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_three_le_two : Real.log 3 ≤ 2 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

-- Top-level parameter definitions (never unfolded accidentally by linarith/whnf!)
noncomputable def cutV (N v6 : ℕ) : ℕ :=
  Nat.floor (Real.exp (6 * Real.log N / (v6 : ℝ)))

noncomputable def rParam (N : ℕ) : ℕ :=
  Nat.ceil (5 * Real.log (Real.log N))

noncomputable def z0Param (N : ℕ) : ℕ :=
  Nat.floor (Real.exp (Real.log N / (3 * (2 * (rParam N : ℝ) + 2))))

noncomputable def DpParam (N p : ℕ) : ℝ :=
  Real.sqrt ((N : ℝ) / p) / (Real.log N) ^ 3

noncomputable def excParam (N p : ℕ) : ℝ :=
  ((rho p : ℝ) / p) * V (p - 1) * (1 / (selbergG (p - 1) (DpParam N p) * V (p - 1)) - 1)

lemma cutV_anti (N : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : cutV N b ≤ cutV N a := by
  unfold cutV
  have hL_nn : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  exact Nat.floor_mono (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr ha) (by exact_mod_cast hab)))

lemma cutV_18_eq (N : ℕ) : cutV N 18 = Nat.floor (Real.exp (Real.log N / 3)) := by
  unfold cutV; congr 2; push_cast; ring

/-- Basic parameter estimates whenever `10 ^ 28 ≤ Real.log N`. -/
lemma largeN_params (N : ℕ) (hL : (10 : ℝ) ^ 28 ≤ Real.log N) :
    let L := Real.log N
    10 ≤ N ∧
    (10 : ℝ) ^ 14 ≤ Real.sqrt L ∧
    (10 : ℝ) ^ 7 ≤ Real.sqrt (Real.sqrt L) ∧
    Real.log L ≤ 4 * Real.sqrt (Real.sqrt L) ∧
    28 ≤ Real.log L ∧
    5 * Real.log L ≤ (rParam N : ℝ) ∧
    (rParam N : ℝ) < 5 * Real.log L + 1 ∧
    (10 : ℝ) ^ 15 ≤ Real.log (z0Param N) ∧
    Real.sqrt L * Real.sqrt (Real.sqrt L) / 125 ≤ Real.log (z0Param N) ∧
    Real.log (z0Param N) ≤ L / (3 * (2 * (rParam N : ℝ) + 2)) ∧
    5 ≤ z0Param N ∧
    z0Param N ≤ cutV N 84 ∧
    cutV N 84 ≤ cutV N 18 ∧
    L / 3 - 1 ≤ Real.log (cutV N 18) ∧
    Real.log (cutV N 18) ≤ L / 3 := by
  intro L
  have hL_pos : 0 < L := by linarith
  have hN_ge10 : 10 ≤ N := by
    by_contra hlt
    have h9 : (N : ℝ) ≤ 9 := by exact_mod_cast (by omega : N ≤ 9)
    have hle : Real.log N ≤ 9 := by
      by_cases h0 : N = 0
      · subst h0; simp
      · linarith [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    linarith
  have hsqrtL_ge14 : (10 : ℝ) ^ 14 ≤ Real.sqrt L := by
    rw [Real.le_sqrt (by positivity) hL_pos.le]; nlinarith
  have hssL_ge7 : (10 : ℝ) ^ 7 ≤ Real.sqrt (Real.sqrt L) := by
    rw [Real.le_sqrt (by positivity) (Real.sqrt_nonneg L)]
    linarith [show ((10 : ℝ) ^ 7) ^ 2 = (10 : ℝ) ^ 14 by norm_num]
  have hlogL_le : Real.log L ≤ 4 * Real.sqrt (Real.sqrt L) := log_le_four_sqrt_sqrt (by linarith)
  have hlogL_ge28 : 28 ≤ Real.log L := by
    have h1 : (28 : ℝ) ≤ Real.log ((3 : ℝ) ^ 28) := by
      rw [Real.log_pow]; push_cast; linarith [log_three_ge_one]
    have h2 : (3 : ℝ) ^ 28 ≤ (10 : ℝ) ^ 28 := by gcongr; norm_num
    exact h1.trans (Real.log_le_log (by positivity) (h2.trans hL))
  have hr_ge : 5 * Real.log L ≤ (rParam N : ℝ) := Nat.le_ceil _
  have hr_lt : (rParam N : ℝ) < 5 * Real.log L + 1 := Nat.ceil_lt_add_one (by linarith)
  have hdenom_pos : 0 < 3 * (2 * (rParam N : ℝ) + 2) := by positivity
  have hdenom_le : 3 * (2 * (rParam N : ℝ) + 2) ≤ 124 * Real.sqrt (Real.sqrt L) := by linarith
  have hdenom_ge : 840 ≤ 3 * (2 * (rParam N : ℝ) + 2) := by linarith
  have harg_z0_ge : Real.sqrt L * Real.sqrt (Real.sqrt L) / 124 ≤ L / (3 * (2 * (rParam N : ℝ) + 2)) := by
    rw [div_le_div_iff₀ (by norm_num) hdenom_pos]
    have h2 := mul_le_mul_of_nonneg_left hdenom_le (by positivity : 0 ≤ Real.sqrt L * Real.sqrt (Real.sqrt L))
    have hsq : Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L) = Real.sqrt L :=
      Real.mul_self_sqrt (Real.sqrt_nonneg L)
    have hsq2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have h3 : Real.sqrt L * Real.sqrt (Real.sqrt L) * (124 * Real.sqrt (Real.sqrt L)) = 124 * L := by
      calc _ = 124 * (Real.sqrt L * (Real.sqrt (Real.sqrt L) * Real.sqrt (Real.sqrt L))) := by ring
        _ = 124 * (Real.sqrt L * Real.sqrt L) := by rw [hsq]
        _ = 124 * L := by rw [hsq2]
    linarith
  have hprod21 : (10 : ℝ) ^ 21 ≤ Real.sqrt L * Real.sqrt (Real.sqrt L) := by
    have := mul_le_mul hsqrtL_ge14 hssL_ge7 (by positivity) (by positivity)
    linarith [show (10 : ℝ) ^ 14 * (10 : ℝ) ^ 7 = (10 : ℝ) ^ 21 by norm_num]
  have hlogz0_bds := floor_exp_log_bounds (Real.one_le_exp (by positivity : 0 ≤ L / (3 * (2 * (rParam N : ℝ) + 2))))
  rw [Real.log_exp] at hlogz0_bds
  change L / (3 * (2 * (rParam N : ℝ) + 2)) - 1 ≤ Real.log (z0Param N) ∧
      Real.log (z0Param N) ≤ L / (3 * (2 * (rParam N : ℝ) + 2)) at hlogz0_bds
  have hlogz0_ge15 : (10 : ℝ) ^ 15 ≤ Real.log (z0Param N) := by linarith
  have hlogz0_ge_sqrt : Real.sqrt L * Real.sqrt (Real.sqrt L) / 125 ≤ Real.log (z0Param N) := by linarith
  have hz0_ge5 : 5 ≤ z0Param N := by
    by_contra hlt
    have h4 : (z0Param N : ℝ) ≤ 4 := by exact_mod_cast (by omega : z0Param N ≤ 4)
    have hpos : (0 : ℝ) < z0Param N := Nat.cast_pos.mpr (Nat.le_floor
      (by exact_mod_cast Real.one_le_exp (by positivity : 0 ≤ L / (3 * (2 * (rParam N : ℝ) + 2)))))
    linarith [Real.log_le_sub_one_of_pos hpos]
  have hz0_le_cut84 : z0Param N ≤ cutV N 84 := by
    unfold z0Param cutV
    refine Nat.floor_mono (Real.exp_le_exp.mpr ?_)
    rw [div_le_div_iff₀ hdenom_pos (by norm_num)]
    push_cast; nlinarith
  have hcut84_le_18 : cutV N 84 ≤ cutV N 18 := cutV_anti N (by decide) (by decide)
  have hlogz_bds := floor_exp_log_bounds (Real.one_le_exp (by positivity : 0 ≤ L / 3))
  rw [Real.log_exp, ← cutV_18_eq N] at hlogz_bds
  exact ⟨hN_ge10, hsqrtL_ge14, hssL_ge7, hlogL_le, hlogL_ge28, hr_ge, hr_lt,
    hlogz0_ge15, hlogz0_ge_sqrt, hlogz0_bds.2, hz0_ge5, hz0_le_cut84, hcut84_le_18,
    hlogz_bds.1, hlogz_bds.2⟩

/-- Properties of `DpParam N p` for primes `p ∈ (z0Param N, cutV N 18]`. -/
lemma DpParam_props (N : ℕ) (hL : (10 : ℝ) ^ 28 ≤ Real.log N)
    {p : ℕ} (hp : p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime) :
    1 ≤ DpParam N p ∧ DpParam N p ≤ N ∧ (10 : ℝ) ^ 10 ≤ Real.log p ∧
    (Real.log N / Real.log p - 1) / 2 - 1 / 100 ≤ Real.log (DpParam N p) / Real.log p := by
  obtain ⟨hN10, hsqrtL, hssL, hlogL_le, _, _, _, hlogz0_ge15, hlogz0_ge_s, _, _, _, _, _, hlogz_hi⟩ :=
    largeN_params N hL
  set L := Real.log N
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.2.pos
  have hlogp_ge15 : (10 : ℝ) ^ 15 ≤ Real.log p :=
    hlogz0_ge15.trans (Real.log_le_log (by positivity) (by exact_mod_cast hp.1.1.le))
  have hlogp_pos : 0 < Real.log p := by linarith
  have hlogp_le : Real.log p ≤ L / 3 :=
    (Real.log_le_log hp_pos (by exact_mod_cast hp.1.2)).trans hlogz_hi
  have hlogDp_eq : Real.log (DpParam N p) = (L - Real.log p) / 2 - 3 * Real.log L := by
    unfold DpParam
    rw [Real.log_div (Real.sqrt_pos.mpr (div_pos hN_pos hp_pos)).ne' (pow_pos hL_pos 3).ne',
      Real.log_sqrt (div_nonneg hN_pos.le hp_pos.le), Real.log_div hN_pos.ne' hp_pos.ne',
      Real.log_pow]
    push_cast; ring
  have hlogDp_pos : 0 < Real.log (DpParam N p) := by
    have h1 : 3 * Real.log L ≤ 12 * Real.sqrt (Real.sqrt L) := by linarith
    have h2 : Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by
      rw [Real.sqrt_le_left (Real.sqrt_nonneg L)]
      nlinarith [Real.mul_self_sqrt hL_pos.le]
    have h3 : 12 * Real.sqrt L ≤ L / 10 := by
      nlinarith [Real.mul_self_sqrt hL_pos.le]
    linarith
  have hDp_ge1 : 1 ≤ DpParam N p := by
    unfold DpParam at hlogDp_pos ⊢
    rw [← Real.log_nonneg_iff (div_pos (Real.sqrt_pos.mpr (div_pos hN_pos hp_pos)) (pow_pos hL_pos 3))]
    exact hlogDp_pos.le
  have hDp_le_N : DpParam N p ≤ N := by
    unfold DpParam
    have hsqrt_le : Real.sqrt ((N : ℝ) / p) ≤ N := by
      rw [Real.sqrt_le_left hN_pos.le]
      have h1 : (N : ℝ) / p ≤ N := div_le_self hN_pos.le (by exact_mod_cast hp.2.one_le)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
      nlinarith
    exact (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))).trans hsqrt_le
  have herr_ratio : 3 * Real.log L / Real.log p ≤ 1 / 100 := by
    have hlogp_ge_s : Real.sqrt L * Real.sqrt (Real.sqrt L) / 125 ≤ Real.log p :=
      hlogz0_ge_s.trans (Real.log_le_log (by positivity) (by exact_mod_cast hp.1.1.le))
    rw [div_le_iff₀ hlogp_pos]
    have h2 : (150000 : ℝ) ≤ Real.sqrt L := by linarith only [hsqrtL]
    have h3 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (Real.sqrt L))
    linarith only [h3, hlogL_le, hlogp_ge_s]
  refine ⟨hDp_ge1, hDp_le_N, by linarith, ?_⟩
  rw [hlogDp_eq]
  have halg : ((L - Real.log p) / 2 - 3 * Real.log L) / Real.log p =
      (L / Real.log p - 1) / 2 - 3 * Real.log L / Real.log p := by
    field_simp [hlogp_pos.ne']
  rw [halg]
  linarith

lemma excParam_nonneg (N : ℕ) (hL : (10 : ℝ) ^ 28 ≤ Real.log N)
    {p : ℕ} (hp : p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime) :
    0 ≤ excParam N p := by
  have hG_pos : 0 < selbergG (p - 1) (DpParam N p) := by
    linarith [selbergG_ge_one (p - 1) (DpParam N p) (DpParam_props N hL hp).1]
  have hle1 : selbergG (p - 1) (DpParam N p) * V (p - 1) ≤ 1 := selbergG_mul_V_le_one _ _
  have hge1 : 1 ≤ 1 / (selbergG (p - 1) (DpParam N p) * V (p - 1)) :=
    (one_le_div (mul_pos hG_pos (V_pos (p - 1)))).mpr hle1
  unfold excParam
  exact mul_nonneg (mul_nonneg (by positivity) (V_pos (p - 1)).le) (by linarith)

/-- Part A: Main 21-bucket excess bound `≤ (88 / 100) * V (cutV N 18)`. -/
lemma excess_main_le (N : ℕ) (hL : (10 : ℝ) ^ 28 ≤ Real.log N) :
    ∑ p ∈ (Finset.Ioc (cutV N 84) (cutV N 18)).filter Nat.Prime, excParam N p ≤
      (88 / 100 : ℝ) * V (cutV N 18) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hz0_ge5, hz0_le_cut84, _, hlogz_lo, hlogz_hi⟩ :=
    largeN_params N hL
  set L := Real.log N
  have hVz_pos : 0 < V (cutV N 18) := V_pos _
  -- V (cutV N v6) / V (cutV N 18) ≈ v6 / 18
  have hVcut_bds : ∀ v6 : ℕ, 18 ≤ v6 → v6 ≤ 84 →
      ((v6 : ℝ) / 18 - 1 / 10 ^ 6) * V (cutV N 18) ≤ V (cutV N v6) ∧
      V (cutV N v6) ≤ ((v6 : ℝ) / 18 + 1 / 10 ^ 6) * V (cutV N 18) := by
    intro v6 hv18 hv84
    have hv_pos : (0 : ℝ) < v6 := by positivity
    have hcut_le_z : cutV N v6 ≤ cutV N 18 := cutV_anti N (by decide) hv18
    have hcut_ge5 : 5 ≤ cutV N v6 := hz0_ge5.trans (hz0_le_cut84.trans (cutV_anti N (by omega) hv84))
    have hbds := floor_exp_log_bounds (Real.one_le_exp (by positivity : 0 ≤ 6 * L / (v6 : ℝ)))
    rw [Real.log_exp] at hbds
    change 6 * L / (v6 : ℝ) - 1 ≤ Real.log (cutV N v6) ∧ Real.log (cutV N v6) ≤ 6 * L / (v6 : ℝ) at hbds
    have hlogc_ge : L / 15 ≤ Real.log (cutV N v6) := by
      have h1 : 6 * L / (84 : ℝ) ≤ 6 * L / (v6 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hv_pos (by exact_mod_cast hv84)
      linarith
    have hlogc_pos : 0 < Real.log (cutV N v6) := by linarith
    have hVb := V_div_V_bounds (cutV N v6) (cutV N 18) hcut_ge5 hcut_le_z
    have h1610 : 1610 / Real.log (cutV N v6) ≤ 1 / 10 ^ 12 := by
      rw [div_le_div_iff₀ hlogc_pos (by norm_num)]; linarith
    have hexp_hi : Real.exp (1610 / Real.log (cutV N v6)) ≤ 1 + 1 / 10 ^ 10 := by
      have h1 := Real.exp_le_exp.mpr h1610
      have h2 := Real.exp_bound' (x := 1 / 10 ^ 12) (by norm_num) (by norm_num) (n := 2) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2; linarith
    have hexp_lo : 1 - 1 / 10 ^ 10 ≤ Real.exp (-1610 / Real.log (cutV N v6)) := by
      have h1 := Real.add_one_le_exp (-1610 / Real.log (cutV N v6))
      rw [neg_div] at h1 ⊢; linarith
    have hlog_hi : Real.log (cutV N 18) / Real.log (cutV N v6) ≤ (v6 : ℝ) / 18 + 1 / 10 ^ 10 := by
      rw [div_le_iff₀ hlogc_pos]
      have h1 : (v6 : ℝ) / 18 * (6 * L / (v6 : ℝ) - 1) = L / 3 - (v6 : ℝ) / 18 := by
        field_simp [hv_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left hbds.1 (by positivity : (0 : ℝ) ≤ (v6 : ℝ) / 18)
      have h3 : (v6 : ℝ) ≤ 84 := by exact_mod_cast hv84
      linarith
    have hlog_lo : (v6 : ℝ) / 18 - 1 / 10 ^ 10 ≤ Real.log (cutV N 18) / Real.log (cutV N v6) := by
      rw [le_div_iff₀ hlogc_pos]
      have h1 := mul_le_mul_of_nonneg_left hbds.2 (by positivity : (0 : ℝ) ≤ (v6 : ℝ) / 18)
      have h2 : (v6 : ℝ) / 18 * (6 * L / (v6 : ℝ)) = L / 3 := by field_simp [hv_pos.ne']; ring
      linarith
    have hv_le84 : (v6 : ℝ) / 18 ≤ 5 := by
      have h3 : (v6 : ℝ) ≤ 84 := by exact_mod_cast hv84
      linarith
    constructor
    · rw [← le_div_iff₀ hVz_pos]
      have hmul := mul_le_mul hexp_lo hlog_lo (by
        have h3 : (18 : ℝ) ≤ v6 := by exact_mod_cast hv18
        linarith) (by positivity)
      have h1 : (v6 : ℝ) / 18 - 1 / 10 ^ 6 ≤ (1 - 1 / 10 ^ 10) * ((v6 : ℝ) / 18 - 1 / 10 ^ 10) := by
        nlinarith
      exact (h1.trans hmul).trans hVb.1
    · rw [← div_le_iff₀ hVz_pos]
      have hmul := mul_le_mul hexp_hi hlog_hi (div_nonneg (by linarith) hlogc_pos.le) (by norm_num)
      have h1 : (1 + 1 / 10 ^ 10) * ((v6 : ℝ) / 18 + 1 / 10 ^ 10) ≤ (v6 : ℝ) / 18 + 1 / 10 ^ 6 := by
        nlinarith
      exact hVb.2.trans (hmul.trans h1)
  have hper_bucket : ∀ x ∈ buckets_N,
      ∑ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime, excParam N p ≤
        (((ceilDiv (10000 * (x.2.1 - x.1) *
            (10000 - sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2))
          (18 * sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2) : ℕ) : ℝ) / 10000 +
          6 / 10 ^ 6) * V (cutV N 18) := by
    intro x hx
    rcases buckets_N_valid x hx with ⟨h18, hlt, h84, hα, hs_ge, hs_le⟩
    set tN := ((x.1 - 6) * 10000) / 12 - 100
    set sN := sigBucket_N tN x.2.2
    have hs_pos : (0 : ℝ) < sN := by exact_mod_cast (by omega : 0 < sN)
    have hpt : ∀ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime,
        excParam N p ≤ (((10000 - sN : ℕ) : ℝ) / sN) * (((rho p : ℝ) / p) * V (p - 1)) := by
      intro p hp
      have hp_mem : p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
        have h1 : z0Param N ≤ cutV N x.2.1 := hz0_le_cut84.trans (cutV_anti N (by omega) h84)
        have h2 : cutV N x.1 ≤ cutV N 18 := cutV_anti N (by decide) h18
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      have hDp := DpParam_props N hL hp_mem
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.2.pos
      have hlogp_pos : 0 < Real.log p := by linarith [hDp.2.2.1]
      have hlogp_le : Real.log p ≤ 6 * L / (x.1 : ℝ) := by
        rw [← Real.log_exp (6 * L / (x.1 : ℝ))]
        exact Real.log_le_log hp_pos ((by exact_mod_cast hp.1.2 : (p : ℝ) ≤ cutV N x.1).trans
          (Nat.floor_le (Real.exp_pos _).le))
      have hv_le : (x.1 : ℝ) / 6 ≤ L / Real.log p := by
        have hx1_pos : (0 : ℝ) < x.1 := by positivity
        rw [div_le_div_iff₀ (by norm_num) hlogp_pos]
        have hmul := mul_le_mul_of_nonneg_left hlogp_le hx1_pos.le
        have halg : (x.1 : ℝ) * (6 * L / (x.1 : ℝ)) = 6 * L := by field_simp [hx1_pos.ne']
        linarith
      have htN_le : (tN : ℝ) / 10000 ≤ Real.log (DpParam N p) / Real.log p := by
        have hsub_ge : 100 ≤ ((x.1 - 6) * 10000) / 12 := by omega
        have hd := nat_div_le_real_div ((x.1 - 6) * 10000) 12
        have h1 : (tN : ℝ) / 10000 ≤ ((x.1 : ℝ) / 6 - 1) / 2 - 1 / 100 := by
          dsimp [tN]; rw [Nat.cast_sub hsub_ge]
          have h2 : (((x.1 - 6) * 10000 / 12 : ℕ) : ℝ) ≤ (((x.1 - 6) * 10000 : ℕ) : ℝ) / 12 := hd
          rw [Nat.cast_mul, Nat.cast_sub (by omega : 6 ≤ x.1)] at h2
          push_cast at h2 ⊢; linarith
        linarith [hDp.2.2.2]
      have hsig := sigBucket_N_le_selbergG_mul_V p hp.2 hDp.2.2.1 (DpParam N p) hDp.1 tN x.2.2 htN_le hα
      have hinv : 1 / (selbergG (p - 1) (DpParam N p) * V (p - 1)) - 1 ≤ ((10000 - sN : ℕ) : ℝ) / sN := by
        have h1 : 1 / (selbergG (p - 1) (DpParam N p) * V (p - 1)) ≤ 1 / ((sN : ℝ) / 10000) :=
          one_div_le_one_div_of_le (by positivity) hsig
        rw [Nat.cast_sub hs_le]
        have h2 : 1 / ((sN : ℝ) / 10000) - 1 = (10000 - (sN : ℝ)) / sN := by field_simp [hs_pos.ne']
        push_cast; linarith
      unfold excParam
      have hmul := mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (rho p : ℝ) / p) (V_pos (p - 1)).le)
      linarith
    have hcut_le : cutV N x.2.1 ≤ cutV N x.1 := cutV_anti N (by omega) hlt.le
    have hVdiff : V (cutV N x.2.1) - V (cutV N x.1) ≤
        (((x.2.1 - x.1 : ℕ) : ℝ) / 18 + 2 / 10 ^ 6) * V (cutV N 18) := by
      have hb1 := (hVcut_bds x.2.1 (by omega) h84).2
      have hb2 := (hVcut_bds x.1 h18 (by omega)).1
      rw [Nat.cast_sub hlt.le]
      have h1 : ((x.2.1 : ℝ) / 18 + 1 / 10 ^ 6) * V (cutV N 18) -
          ((x.1 : ℝ) / 18 - 1 / 10 ^ 6) * V (cutV N 18) =
          (((x.2.1 : ℝ) - x.1) / 18 + 2 / 10 ^ 6) * V (cutV N 18) := by ring
      linarith
    have hfrac_le3 : ((10000 - sN : ℕ) : ℝ) / sN ≤ 3 := by
      rw [div_le_iff₀ hs_pos, Nat.cast_sub hs_le]
      have : (3000 : ℝ) ≤ sN := by exact_mod_cast hs_ge
      push_cast; linarith
    have hcd := ceilDiv_sound (10000 * (x.2.1 - x.1) * (10000 - sN)) (18 * sN) (by omega)
    have hcd' : (((x.2.1 - x.1 : ℕ) : ℝ) / 18) * (((10000 - sN : ℕ) : ℝ) / sN) ≤
        (ceilDiv (10000 * (x.2.1 - x.1) * (10000 - sN)) (18 * sN) : ℝ) / 10000 := by
      have heq : (((x.2.1 - x.1 : ℕ) : ℝ) / 18) * (((10000 - sN : ℕ) : ℝ) / sN) =
          (((10000 * (x.2.1 - x.1) * (10000 - sN) : ℕ) : ℝ) / ((18 * sN : ℕ) : ℝ)) / 10000 := by
        push_cast; field_simp [hs_pos.ne']
      rw [heq]; exact div_le_div_of_nonneg_right hcd (by norm_num)
    calc ∑ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime, excParam N p
        ≤ ∑ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime,
            (((10000 - sN : ℕ) : ℝ) / sN) * (((rho p : ℝ) / p) * V (p - 1)) :=
          Finset.sum_le_sum hpt
      _ = (((10000 - sN : ℕ) : ℝ) / sN) *
            ∑ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime, ((rho p : ℝ) / p) * V (p - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ = (((10000 - sN : ℕ) : ℝ) / sN) * (V (cutV N x.2.1) - V (cutV N x.1)) := by
          rw [V_sub_V_eq_sum _ _ hcut_le]
      _ ≤ (((10000 - sN : ℕ) : ℝ) / sN) *
            ((((x.2.1 - x.1 : ℕ) : ℝ) / 18 + 2 / 10 ^ 6) * V (cutV N 18)) :=
          mul_le_mul_of_nonneg_left hVdiff (by positivity)
      _ ≤ (((ceilDiv (10000 * (x.2.1 - x.1) * (10000 - sN)) (18 * sN) : ℕ) : ℝ) / 10000 +
            6 / 10 ^ 6) * V (cutV N 18) := by
          have h1 : (((10000 - sN : ℕ) : ℝ) / sN) * (((x.2.1 - x.1 : ℕ) : ℝ) / 18 + 2 / 10 ^ 6) ≤
              (ceilDiv (10000 * (x.2.1 - x.1) * (10000 - sN)) (18 * sN) : ℝ) / 10000 + 6 / 10 ^ 6 := by
            have hmul6 : (((10000 - sN : ℕ) : ℝ) / sN) * (2 / 10 ^ 6) ≤ 6 / 10 ^ 6 := by nlinarith
            nlinarith
          have h2 := mul_le_mul_of_nonneg_right h1 hVz_pos.le
          linarith
  have hcov_sum : ∑ p ∈ (Finset.Ioc (cutV N 84) (cutV N 18)).filter Nat.Prime, excParam N p ≤
      (buckets_N.map fun x => ∑ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime, excParam N p).sum := by
    let gCut : ℕ → ℕ := fun k => if k = 0 then cutV N 1 else cutV N k
    have hgCut_anti : ∀ a b : ℕ, a ≤ b → gCut b ≤ gCut a := by
      intro a b hab
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · subst hb; exact le_rfl
        · dsimp [gCut]; simp [hb]; exact cutV_anti N (by decide) (Nat.pos_of_ne_zero hb)
      · have hb : b ≠ 0 := by omega
        dsimp [gCut]; simp [ha, hb]; exact cutV_anti N (Nat.pos_of_ne_zero ha) hab
    have hge := list_chain_cover (f := gCut) hgCut_anti
      buckets_N 18 84 (isChain_cover buckets_N 18 84 buckets_N_isChain)
      (fun p => if p ∈ Finset.Ioc (z0Param N) (cutV N 18) ∧ p.Prime then excParam N p else 0)
      (fun p => by
        split_ifs with hp
        · exact excParam_nonneg N hL (Finset.mem_filter.mpr hp)
        · exact le_rfl)
    have hL_eq : ∑ p ∈ (Finset.Ioc (gCut 84) (gCut 18)).filter Nat.Prime,
        (if p ∈ Finset.Ioc (z0Param N) (cutV N 18) ∧ p.Prime then excParam N p else 0) =
        ∑ p ∈ (Finset.Ioc (cutV N 84) (cutV N 18)).filter Nat.Prime, excParam N p := by
      have h84_eq : gCut 84 = cutV N 84 := rfl
      have h18_eq : gCut 18 = cutV N 18 := rfl
      rw [h84_eq, h18_eq]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hmem : p ∈ Finset.Ioc (z0Param N) (cutV N 18) ∧ p.Prime :=
        ⟨Finset.mem_Ioc.mpr ⟨by omega, hp.1.2⟩, hp.2⟩
      simp [hmem]
    have hR_eq : (buckets_N.map fun x =>
        ∑ p ∈ (Finset.Ioc (gCut x.2.1) (gCut x.1)).filter Nat.Prime,
          (if p ∈ Finset.Ioc (z0Param N) (cutV N 18) ∧ p.Prime then excParam N p else 0)) =
        (buckets_N.map fun x =>
          ∑ p ∈ (Finset.Ioc (cutV N x.2.1) (cutV N x.1)).filter Nat.Prime, excParam N p) := by
      refine List.map_congr_left fun x hx => ?_
      have hv := buckets_N_valid x hx
      have hx1_ne : x.1 ≠ 0 := by omega
      have hx2_ne : x.2.1 ≠ 0 := by omega
      have hg1 : gCut x.1 = cutV N x.1 := by dsimp [gCut]; simp [hx1_ne]
      have hg2 : gCut x.2.1 = cutV N x.2.1 := by dsimp [gCut]; simp [hx2_ne]
      rw [hg1, hg2]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have h1 : z0Param N ≤ cutV N x.2.1 := hz0_le_cut84.trans (cutV_anti N (by omega) hv.2.2.1)
      have h2 : cutV N x.1 ≤ cutV N 18 := cutV_anti N (by decide) hv.1
      have hmem : p ∈ Finset.Ioc (z0Param N) (cutV N 18) ∧ p.Prime :=
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hp.2⟩
      simp [hmem]
    rw [hL_eq, hR_eq] at hge
    exact hge
  have hlist_le : ∀ (M : List (ℕ × ℕ × ℕ)) (f1 f2 : ℕ × ℕ × ℕ → ℝ),
      (∀ x ∈ M, f1 x ≤ f2 x) → (M.map f1).sum ≤ (M.map f2).sum := by
    intro M f1 f2 h
    induction M with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
  have hsum_le := hlist_le buckets_N _ _ hper_bucket
  have hRHS_eq : (buckets_N.map fun x =>
      (((ceilDiv (10000 * (x.2.1 - x.1) *
          (10000 - sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2))
        (18 * sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2) : ℕ) : ℝ) / 10000 +
        6 / 10 ^ 6) * V (cutV N 18)).sum =
      ((mainBound_N : ℝ) / 10000 + (buckets_N.length : ℝ) * (6 / 10 ^ 6)) * V (cutV N 18) := by
    have hfold : mainBound_N = (buckets_N.map fun x =>
        ceilDiv (10000 * (x.2.1 - x.1) *
          (10000 - sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2))
          (18 * sigBucket_N (((x.1 - 6) * 10000) / 12 - 100) x.2.2)).sum := by
      unfold mainBound_N; exact foldl_add_list_eq_sum _ _
    rw [hfold]
    clear hfold hper_bucket hcov_sum hsum_le hlist_le hVcut_bds
    induction buckets_N with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [ih]; ring
  have hmain_lt : (mainBound_N : ℝ) / 10000 < 87 / 100 := by
    rw [div_lt_iff₀ (by norm_num)]
    have : (mainBound_N : ℝ) < 8700 := by exact_mod_cast mainBound_N_lt
    linarith
  have hlen : (buckets_N.length : ℝ) = 21 := by norm_num [buckets_N]
  have hcomb : ((mainBound_N : ℝ) / 10000 + (buckets_N.length : ℝ) * (6 / 10 ^ 6)) * V (cutV N 18) ≤
      (88 / 100 : ℝ) * V (cutV N 18) := by
    rw [hlen]; exact mul_le_mul_of_nonneg_right (by linarith) hVz_pos.le
  exact hcov_sum.trans (hsum_le.trans (hRHS_eq ▸ hcomb))

lemma exp_eight_ge : (2000 : ℝ) ≤ Real.exp 8 := by
  have h2 : (7 : ℝ) ≤ Real.exp 2 := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have h8 : Real.exp 8 = (Real.exp 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h8]
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7) h2 4
  norm_num at hpow; linarith

/-- Part B: Dyadic tail excess bound `≤ (4 / 100) * V (cutV N 18)`. -/
lemma excess_tail_le (N : ℕ) (hL : (10 : ℝ) ^ 28 ≤ Real.log N) :
    ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 84)).filter Nat.Prime, excParam N p ≤
      (4 / 100 : ℝ) * V (cutV N 18) := by
  obtain ⟨hN10, _, _, _, _, _, _, hlogz0_ge15, _, _, hz0_ge5, hz0_le_cut84, hcut84_le_18, hlogz_lo, hlogz_hi⟩ :=
    largeN_params N hL
  set L := Real.log N
  have hN_pos : (0 : ℝ) < N := by positivity
  have hVz_pos : 0 < V (cutV N 18) := V_pos _
  let dyad : ℕ → ℕ := fun j => max (z0Param N) (cutV N (84 * 2 ^ j))
  have hdyad0 : dyad 0 = cutV N 84 := by dsimp [dyad]; simp [max_eq_right hz0_le_cut84]
  have hdyadN : dyad N = z0Param N := by
    dsimp [dyad]
    refine max_eq_left ?_
    have h2N : N < 2 ^ N := Nat.lt_two_pow_self
    have hL_le_N : L ≤ N := by linarith [Real.log_le_sub_one_of_pos hN_pos]
    have harg_le1 : 6 * L / ((84 * 2 ^ N : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h2NR : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast h2N.le
      push_cast; linarith
    have hexp3 : Real.exp (6 * L / ((84 * 2 ^ N : ℕ) : ℝ)) ≤ 3 := by
      have h1 := Real.exp_le_exp.mpr harg_le1
      have h2 := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 4) (by decide)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h2; linarith
    have hfl3 : cutV N (84 * 2 ^ N) ≤ 3 := by
      have hlt4 : (cutV N (84 * 2 ^ N) : ℝ) < 4 := by
        unfold cutV
        have := Nat.floor_le (Real.exp_pos (6 * L / ((84 * 2 ^ N : ℕ) : ℝ))).le
        linarith
      have : cutV N (84 * 2 ^ N) < 4 := by exact_mod_cast hlt4
      omega
    omega
  have hcov_dyad : (Finset.Ioc (z0Param N) (cutV N 84)).filter Nat.Prime ⊆
      (Finset.range N).biUnion fun j => (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hstep : ∀ m : ℕ, dyad m < p → p ≤ dyad 0 → ∃ j < m, dyad (j + 1) < p ∧ p ≤ dyad j := by
      intro m
      induction m with
      | zero => intro h1 h2; omega
      | succ k ih =>
        intro hlo hhi
        by_cases hk : dyad k < p
        · rcases ih hk hhi with ⟨j, hj, h1, h2⟩; exact ⟨j, by omega, h1, h2⟩
        · push Not at hk; exact ⟨k, Nat.lt_succ_self k, hlo, hk⟩
    rcases hstep N (hdyadN ▸ hp.1.1) (hdyad0 ▸ hp.1.2) with ⟨j, hj, h1, h2⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, hp.2⟩⟩
  have hexp8_inv : Real.exp (-8) ≤ 1 / 2000 := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) exp_eight_ge
  have hexp12_inv : Real.exp (-12) ≤ 1 / 4 := by
    have h12 : (4 : ℝ) ≤ Real.exp 12 :=
      (by norm_num : (4 : ℝ) ≤ 2000).trans (exp_eight_ge.trans (Real.exp_le_exp.mpr (by norm_num)))
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h12
  have hper_dyad : ∀ j ∈ Finset.range N,
      ∑ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime, excParam N p ≤
        40 * Real.exp (-8) * (1 / 2 : ℝ) ^ j * V (cutV N 18) := by
    intro j _
    by_cases hempty : dyad (j + 1) ≥ dyad j
    · have hE : (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [hE, Finset.sum_empty]; positivity
    push Not at hempty
    have hhi_eq : dyad j = cutV N (84 * 2 ^ j) := by
      have hlo_ge : z0Param N ≤ dyad (j + 1) := le_max_left _ _
      dsimp [dyad] at hempty ⊢; exact max_eq_right (by omega)
    have hpt : ∀ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime,
        excParam N p ≤ (2 * Real.exp (-8) * (Real.exp (-12)) ^ j) * (((rho p : ℝ) / p) * V (p - 1)) := by
      intro p hp
      have hp_mem : p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime := by
        rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
        have h1 : z0Param N ≤ dyad (j + 1) := le_max_left _ _
        have h2 : dyad j ≤ cutV N 18 := by
          rw [hhi_eq]; exact cutV_anti N (by decide) (by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega)
        exact ⟨⟨by omega, by omega⟩, hp.2⟩
      have hDp := DpParam_props N hL hp_mem
      rw [Finset.mem_filter, Finset.mem_Ioc] at hp
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.2.pos
      have hlogp_pos : 0 < Real.log p := by linarith [hDp.2.2.1]
      have hlogp_le : Real.log p ≤ 6 * L / ((84 * 2 ^ j : ℕ) : ℝ) := by
        rw [← Real.log_exp (6 * L / ((84 * 2 ^ j : ℕ) : ℝ))]
        have hp_le : (p : ℝ) ≤ cutV N (84 * 2 ^ j) := by rw [← hhi_eq]; exact_mod_cast hp.1.2
        exact Real.log_le_log hp_pos (hp_le.trans (Nat.floor_le (Real.exp_pos _).le))
      have hv_ge : 14 * (2 : ℝ) ^ j ≤ L / Real.log p := by
        rw [le_div_iff₀ hlogp_pos]
        have h1 : ((84 * 2 ^ j : ℕ) : ℝ) = 6 * (14 * (2 : ℝ) ^ j) := by push_cast; ring
        rw [h1] at hlogp_le
        have hmul := mul_le_mul_of_nonneg_left hlogp_le (by positivity : (0 : ℝ) ≤ 14 * (2 : ℝ) ^ j)
        have halg : (14 * (2 : ℝ) ^ j) * (6 * L / (6 * (14 * (2 : ℝ) ^ j))) = L := by
          field_simp [show (14 * (2 : ℝ) ^ j) ≠ 0 by positivity]
        linarith
      have hpm_ge2 : 2 ≤ p - 1 := by
        by_contra hlt
        have hp2 : (p : ℝ) ≤ 2 := by exact_mod_cast (by omega : p ≤ 2)
        linarith [Real.log_le_sub_one_of_pos hp_pos, hDp.2.2.1]
      have hlogpm_ge : Real.log p - 1 ≤ Real.log (p - 1 : ℕ) := by
        have hp6 : (6 : ℝ) ≤ p := by
          by_contra hlt; push Not at hlt
          linarith [Real.log_le_sub_one_of_pos hp_pos, hDp.2.2.1]
        have hpm_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.2.one_le]; simp
        have h1 := Real.log_le_log (by linarith) (show (p : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) by rw [hpm_cast]; linarith)
        rw [Real.log_div hp_pos.ne' (by norm_num)] at h1
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hlogpm_le : Real.log (p - 1 : ℕ) ≤ Real.log p :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast Nat.sub_le p 1)
      have htp_ge : (64 / 10 : ℝ) * (2 : ℝ) ^ j ≤ Real.log (DpParam N p) / Real.log (p - 1 : ℕ) := by
        have h1 : (64 / 10 : ℝ) * (2 : ℝ) ^ j ≤ (L / Real.log p - 1) / 2 - 1 / 100 := by
          have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
          linarith
        have h2 : Real.log (DpParam N p) / Real.log p ≤ Real.log (DpParam N p) / Real.log (p - 1 : ℕ) :=
          div_le_div_of_nonneg_left (Real.log_nonneg hDp.1) (by linarith) hlogpm_le
        linarith [hDp.2.2.2]
      have hrank := rankin_lower (p - 1) hpm_ge2 (DpParam N p) hDp.1 2 (by norm_num) 10 (by decide)
      have hE2 := EqRaw_N_sound 20000 (by decide)
      have h20 : ((20000 : ℕ) : ℝ) / 10000 = 2 := by norm_num
      rw [h20] at hE2
      have hE2_lt : (EqRaw_N 20000 : ℝ) / 10000 ≤ 4 := by
        rw [div_le_iff₀ (by norm_num)]; exact_mod_cast EqRaw_N_two_lt.le
      have herr2 : (1701 * (10 : ℝ) ^ 2 * Real.exp 2) / Real.log (p - 1 : ℕ) ≤ 1 / 100 := by
        have hexp2 : Real.exp 2 ≤ 10 := by
          have h1 := expUB4_N_sound 20000 (by decide); rw [h20] at h1
          have h2 : expUB4_N 20000 ≤ 100000 := by decide
          have h2R : (expUB4_N 20000 : ℝ) / 10000 ≤ 10 := by
            rw [div_le_iff₀ (by norm_num)]; exact_mod_cast h2
          exact h1.trans h2R
        rw [div_le_iff₀ (by linarith only [hDp.2.2.1, hlogpm_ge])]
        have hmul := mul_le_mul_of_nonneg_left hexp2 (by norm_num : (0 : ℝ) ≤ 1701 * (10 : ℝ) ^ 2)
        linarith only [hmul, hDp.2.2.1, hlogpm_ge]
      have h2j_ge : (j : ℝ) + 1 ≤ (2 : ℝ) ^ j := by
        have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
        exact_mod_cast this
      have hexp_tail : Real.exp (-2 * (Real.log (DpParam N p) / Real.log (p - 1 : ℕ)) +
          (∑ i ∈ Finset.Icc (1 : ℕ) 10, (Real.exp (2 * (i : ℝ) / 10) - 1) / i) +
          (1701 * (10 : ℝ) ^ 2 * Real.exp 2) / Real.log (p - 1 : ℕ)) ≤
          Real.exp (-8) * (Real.exp (-12)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        linarith only [htp_ge, hE2, hE2_lt, herr2, h2j_ge]
      have hR_le_half : Real.exp (-8) * (Real.exp (-12)) ^ j ≤ 1 / 2 := by
        have h2 : (Real.exp (-12)) ^ j ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by norm_num))
        have hmul := mul_le_mul hexp8_inv h2 (pow_nonneg (Real.exp_pos _).le j) (by norm_num)
        linarith only [hmul]
      have hGV_ge : 1 - Real.exp (-8) * (Real.exp (-12)) ^ j ≤
          selbergG (p - 1) (DpParam N p) * V (p - 1) := by
        have hrank' : 1 - Real.exp (-2 * (Real.log (DpParam N p) / Real.log (p - 1 : ℕ)) +
            (∑ i ∈ Finset.Icc (1 : ℕ) 10, (Real.exp (2 * (i : ℝ) / 10) - 1) / i) +
            (1701 * (10 : ℝ) ^ 2 * Real.exp 2) / Real.log (p - 1 : ℕ)) ≤
            selbergG (p - 1) (DpParam N p) * V (p - 1) := by
          simpa using hrank
        linarith only [hrank', hexp_tail]
      have hinv : 1 / (selbergG (p - 1) (DpParam N p) * V (p - 1)) - 1 ≤
          2 * Real.exp (-8) * (Real.exp (-12)) ^ j := by
        set r0 := Real.exp (-8) * (Real.exp (-12)) ^ j
        have hr0_nn : 0 ≤ r0 := mul_nonneg (Real.exp_pos _).le (pow_nonneg (Real.exp_pos _).le j)
        have h1 : 1 / (selbergG (p - 1) (DpParam N p) * V (p - 1)) ≤ 1 / (1 - r0) :=
          one_div_le_one_div_of_le (by linarith only [hR_le_half]) hGV_ge
        have h2 : 1 / (1 - r0) - 1 ≤ 2 * r0 := by
          rw [sub_le_iff_le_add, div_le_iff₀ (by linarith only [hR_le_half])]
          have hsq : 0 ≤ r0 * (1 - 2 * r0) := mul_nonneg hr0_nn (by linarith only [hR_le_half])
          have halg : (1 + 2 * r0) * (1 - r0) = 1 + r0 * (1 - 2 * r0) := by ring
          linarith only [hsq, halg]
        have hr0_eq : 2 * r0 = 2 * Real.exp (-8) * (Real.exp (-12)) ^ j := by dsimp [r0]; ring
        linarith only [h1, h2, hr0_eq]
      unfold excParam
      have hmul := mul_le_mul_of_nonneg_left hinv
        (mul_nonneg (div_nonneg (Nat.cast_nonneg (rho p)) hp_pos.le) (V_pos (p - 1)).le)
      linarith only [hmul]
    have hVlo : V (dyad (j + 1)) ≤ 20 * (2 : ℝ) ^ j * V (cutV N 18) := by
      have hlo_ge5 : 5 ≤ dyad (j + 1) := hz0_ge5.trans (le_max_left _ _)
      have hlo_le_z : dyad (j + 1) ≤ cutV N 18 := by
        have : dyad (j + 1) ≤ dyad j := hempty.le
        rw [hhi_eq] at this
        exact this.trans (cutV_anti N (by decide) (by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega))
      have hloglo_ge15 : (10 : ℝ) ^ 15 ≤ Real.log (dyad (j + 1)) :=
        hlogz0_ge15.trans (Real.log_le_log (by positivity) (by exact_mod_cast le_max_left (z0Param N) _))
      have hloglo_ge : L / (56 * (2 : ℝ) ^ j) ≤ Real.log (dyad (j + 1)) := by
        by_cases hbig : 2 ≤ 6 * L / ((84 * 2 ^ (j + 1) : ℕ) : ℝ)
        · have hb := floor_exp_log_bounds (Real.one_le_exp (by linarith : 0 ≤ 6 * L / ((84 * 2 ^ (j + 1) : ℕ) : ℝ)))
          rw [Real.log_exp] at hb
          have h1 : Real.log (cutV N (84 * 2 ^ (j + 1))) ≤ Real.log (dyad (j + 1)) :=
            Real.log_le_log (Nat.cast_pos.mpr (Nat.le_floor
              (by exact_mod_cast Real.one_le_exp (by linarith : 0 ≤ 6 * L / ((84 * 2 ^ (j + 1) : ℕ) : ℝ)))))
              (by exact_mod_cast le_max_right (z0Param N) _)
          unfold cutV at h1
          have halg : 6 * L / ((84 * 2 ^ (j + 1) : ℕ) : ℝ) / 2 = L / (56 * (2 : ℝ) ^ j) := by
            push_cast; rw [pow_succ]; field_simp; ring
          linarith
        · push Not at hbig
          have halg : 6 * L / ((84 * 2 ^ (j + 1) : ℕ) : ℝ) = 2 * (L / (56 * (2 : ℝ) ^ j)) := by
            push_cast; rw [pow_succ]; field_simp; ring
          linarith
      have hVb := (V_div_V_bounds (dyad (j + 1)) (cutV N 18) hlo_ge5 hlo_le_z).2
      have hexp_le : Real.exp (1610 / Real.log (dyad (j + 1))) ≤ 105 / 100 := by
        have h1 : 1610 / Real.log (dyad (j + 1)) ≤ 1 / 100 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        have h2 := Real.exp_bound' (x := 1 / 100) (by norm_num) (by norm_num) (n := 3) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h2
        exact (Real.exp_le_exp.mpr h1).trans (by linarith)
      have hratio : Real.log (cutV N 18) / Real.log (dyad (j + 1)) ≤ 19 * (2 : ℝ) ^ j := by
        rw [div_le_iff₀ (by linarith)]
        have h1 : 19 * (2 : ℝ) ^ j * (L / (56 * (2 : ℝ) ^ j)) = 19 / 56 * L := by
          field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity]
        have h2 := mul_le_mul_of_nonneg_left hloglo_ge (by positivity : (0 : ℝ) ≤ 19 * (2 : ℝ) ^ j)
        linarith
      rw [div_le_iff₀ hVz_pos] at hVb
      have hmul := mul_le_mul hexp_le hratio (div_nonneg (by linarith) (by linarith)) (by norm_num)
      have h20 : (105 / 100 : ℝ) * (19 * (2 : ℝ) ^ j) ≤ 20 * (2 : ℝ) ^ j := by
        have h2j_nn : (0 : ℝ) ≤ (2 : ℝ) ^ j := by positivity
        linarith
      have hmul' : Real.exp (1610 / Real.log (dyad (j + 1))) * (Real.log (cutV N 18) / Real.log (dyad (j + 1))) ≤
          20 * (2 : ℝ) ^ j := hmul.trans h20
      exact hVb.trans (mul_le_mul_of_nonneg_right hmul' hVz_pos.le)
    have hVdiff_le : V (dyad (j + 1)) - V (dyad j) ≤ V (dyad (j + 1)) := by linarith [V_pos (dyad j)]
    have h2exp : (2 : ℝ) * Real.exp (-12) ≤ 1 / 2 := by linarith [hexp12_inv]
    calc ∑ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime, excParam N p
        ≤ ∑ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime,
            (2 * Real.exp (-8) * (Real.exp (-12)) ^ j) * (((rho p : ℝ) / p) * V (p - 1)) :=
          Finset.sum_le_sum hpt
      _ = (2 * Real.exp (-8) * (Real.exp (-12)) ^ j) *
            ∑ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime, ((rho p : ℝ) / p) * V (p - 1) :=
          (Finset.mul_sum _ _ _).symm
      _ = (2 * Real.exp (-8) * (Real.exp (-12)) ^ j) * (V (dyad (j + 1)) - V (dyad j)) := by
          rw [V_sub_V_eq_sum _ _ hempty.le]
      _ ≤ (2 * Real.exp (-8) * (Real.exp (-12)) ^ j) * (20 * (2 : ℝ) ^ j * V (cutV N 18)) :=
          mul_le_mul_of_nonneg_left (hVdiff_le.trans hVlo) (by positivity)
      _ = 40 * Real.exp (-8) * (2 * Real.exp (-12)) ^ j * V (cutV N 18) := by rw [mul_pow]; ring
      _ ≤ 40 * Real.exp (-8) * (1 / 2 : ℝ) ^ j * V (cutV N 18) := by
          have hpow := pow_le_pow_left₀ (by positivity) h2exp j
          have h1 := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ 40 * Real.exp (-8))
          exact mul_le_mul_of_nonneg_right h1 hVz_pos.le
  have hgeom_half : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := by
    rw [geom_sum_eq (by norm_num)]
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
    have hsim : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ N := by ring
    linarith
  have hmem_dyad : ∀ j p, p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime →
      p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime := by
    intro j p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    have h1 : z0Param N ≤ dyad (j + 1) := le_max_left _ _
    have h2 : dyad j ≤ cutV N 18 := by
      by_cases hle : cutV N (84 * 2 ^ j) ≤ z0Param N
      · dsimp [dyad]; rw [max_eq_left hle]; exact hz0_le_cut84.trans hcut84_le_18
      · dsimp [dyad]; rw [max_eq_right (le_of_not_ge hle)]
        exact cutV_anti N (by decide) (by have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega)
    exact ⟨⟨by omega, by omega⟩, hp.2⟩
  have hbiUnion_le : ∀ m : ℕ,
      ∑ p ∈ (Finset.range m).biUnion (fun j => (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime),
        excParam N p ≤
      ∑ j ∈ Finset.range m,
        ∑ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime, excParam N p := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert Finset.notMem_range_self]
      have hinter_nn : 0 ≤ ∑ p ∈ ((Finset.Ioc (dyad (k + 1)) (dyad k)).filter Nat.Prime) ∩
          ((Finset.range k).biUnion (fun j => (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime)),
            excParam N p := by
        refine Finset.sum_nonneg fun p hp => ?_
        exact excParam_nonneg N hL (hmem_dyad k p (Finset.mem_inter.mp hp).1)
      have hui := Finset.sum_union_inter
        (s₁ := (Finset.Ioc (dyad (k + 1)) (dyad k)).filter Nat.Prime)
        (s₂ := (Finset.range k).biUnion (fun j => (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime))
        (f := excParam N)
      linarith
  calc ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 84)).filter Nat.Prime, excParam N p
      ≤ ∑ p ∈ (Finset.range N).biUnion
          (fun j => (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime), excParam N p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov_dyad fun p hp _ => by
          rcases Finset.mem_biUnion.mp hp with ⟨j, _, hpj⟩
          exact excParam_nonneg N hL (hmem_dyad j p hpj)
    _ ≤ ∑ j ∈ Finset.range N,
          ∑ p ∈ (Finset.Ioc (dyad (j + 1)) (dyad j)).filter Nat.Prime, excParam N p :=
        hbiUnion_le N
    _ ≤ ∑ j ∈ Finset.range N, (40 * Real.exp (-8) * (1 / 2 : ℝ) ^ j * V (cutV N 18)) :=
        Finset.sum_le_sum hper_dyad
    _ = (40 * Real.exp (-8) * V (cutV N 18)) * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (40 * Real.exp (-8) * V (cutV N 18)) * 2 := mul_le_mul_of_nonneg_left hgeom_half (by positivity)
    _ ≤ (4 / 100 : ℝ) * V (cutV N 18) := by
        have h1 : 40 * Real.exp (-8) * 2 ≤ 4 / 100 := by linarith [hexp8_inv]
        have h2 := mul_le_mul_of_nonneg_right h1 hVz_pos.le
        linarith

lemma err_brun_tail_le (cV : ℝ) (hcV_pos : 0 < cV) (N : ℕ)
    (hL : (10 : ℝ) ^ 28 ≤ Real.log N)
    (hL_cV : 2000 * Real.exp 3300 / cV ≤ Real.log N)
    (hNVz_ge : cV * (N : ℝ) / Real.log N ≤ (N : ℝ) * V (cutV N 18)) :
    (N : ℝ) * (∏ p ∈ (Finset.Icc 1 (z0Param N)).filter Nat.Prime,
      (1 + 2 * ((rho p : ℝ) / p))) / (2 : ℝ) ^ (2 * rParam N + 2) ≤
      (1 / 100 : ℝ) * ((N : ℝ) * V (cutV N 18)) := by
  obtain ⟨hN10, _, _, _, hlogL_ge28, hr_ge, _, _, _, hlogz0_hi, hz0_ge5, _, _, _, _⟩ :=
    largeN_params N hL
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hprod := prod_one_add_two_rho_le (z0Param N) hz0_ge5
  have hlogz0_le_L : Real.log (z0Param N) ≤ L :=
    hlogz0_hi.trans (div_le_self hL_pos.le (by linarith))
  have h2pow : L ^ 5 ≤ (2 : ℝ) ^ (2 * rParam N + 2) := by
    have h1 : 5 * Real.log L ≤ ((2 * rParam N + 2 : ℕ) : ℝ) * Real.log 2 := by
      have h2r : 10 * Real.log L ≤ ((2 * rParam N + 2 : ℕ) : ℝ) := by
        push_cast; linarith only [hr_ge]
      have hmul := mul_le_mul h2r log_two_ge_half (by norm_num) (by linarith only [hlogL_ge28, h2r])
      linarith only [hmul]
    have h2 := Real.exp_le_exp.mpr h1
    rw [show (5 : ℝ) * Real.log L = Real.log (L ^ 5) by rw [Real.log_pow]; norm_num,
      Real.exp_log (pow_pos hL_pos 5), Real.exp_nat_mul, Real.exp_log (by norm_num)] at h2
    exact h2
  have hlogz0_nn : 0 ≤ Real.log (z0Param N) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ z0Param N))
  have hnum_le : (N : ℝ) * (∏ p ∈ (Finset.Icc 1 (z0Param N)).filter Nat.Prime,
      (1 + 2 * ((rho p : ℝ) / p))) ≤ (N : ℝ) * (Real.exp 3300 * L ^ 2) :=
    mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hlogz0_nn hlogz0_le_L 2) (Real.exp_pos _).le)) hN_pos.le
  have hstep1 : (N : ℝ) * (∏ p ∈ (Finset.Icc 1 (z0Param N)).filter Nat.Prime,
      (1 + 2 * ((rho p : ℝ) / p))) / (2 : ℝ) ^ (2 * rParam N + 2) ≤ Real.exp 3300 * (N : ℝ) / L ^ 3 := by
    calc _ ≤ (N : ℝ) * (Real.exp 3300 * L ^ 2) / L ^ 5 :=
          div_le_div₀ (by positivity) hnum_le (pow_pos hL_pos 5) h2pow
      _ = Real.exp 3300 * (N : ℝ) / L ^ 3 := by field_simp [hL_pos.ne']
  have hstep2 : Real.exp 3300 * (N : ℝ) / L ^ 3 ≤ (1 / 100 : ℝ) * (cV * (N : ℝ) / L) := by
    have hL2 : 100 * Real.exp 3300 ≤ cV * L ^ 2 := by
      have h1 : 2000 * Real.exp 3300 ≤ L * cV := (div_le_iff₀ hcV_pos).mp hL_cV
      have hL1 : (1 : ℝ) ≤ L := by linarith only [hL]
      have h2 : L * cV ≤ (L * cV) * L := le_mul_of_one_le_right (mul_nonneg hL_pos.le hcV_pos.le) hL1
      have h3 : (L * cV) * L = cV * L ^ 2 := by ring
      have hpos : (0 : ℝ) < Real.exp 3300 := Real.exp_pos 3300
      linarith only [h1, h2, h3, hpos]
    rw [show (1 / 100 : ℝ) * (cV * (N : ℝ) / L) = (cV * L ^ 2) * (N : ℝ) / (100 * L ^ 3) by
      field_simp [hL_pos.ne']]
    rw [div_le_div_iff₀ (pow_pos hL_pos 3) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hL2 (mul_nonneg hN_pos.le (pow_nonneg hL_pos.le 3))
    linarith only [hmul]
  exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hNVz_ge (by norm_num)))

lemma err_brun_rem_le (cV : ℝ) (hcV_pos : 0 < cV) (N : ℕ)
    (hL : (10 : ℝ) ^ 28 ≤ Real.log N)
    (hL_cV : 2000 / cV ≤ Real.log N)
    (hNVz_ge : cV * (N : ℝ) / Real.log N ≤ (N : ℝ) * V (cutV N 18)) :
    (2 * (z0Param N : ℝ) + 1) ^ (2 * rParam N + 1) ≤
      (1 / 100 : ℝ) * ((N : ℝ) * V (cutV N 18)) := by
  obtain ⟨hN10, hsqrtL, _, hlogL_le, hlogL_ge28, _, hr_lt, _, _, _, hz0_ge5, _, _, _, _⟩ :=
    largeN_params N hL
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hz0_ge1 : (1 : ℝ) ≤ z0Param N := by exact_mod_cast (by omega : 1 ≤ z0Param N)
  have hbase : 2 * (z0Param N : ℝ) + 1 ≤ 3 * Real.exp (L / (3 * (2 * (rParam N : ℝ) + 2))) := by
    have hfl : (z0Param N : ℝ) ≤ Real.exp (L / (3 * (2 * (rParam N : ℝ) + 2))) :=
      Nat.floor_le (Real.exp_pos _).le
    linarith only [hz0_ge1, hfl]
  have hpow_le : (2 * (z0Param N : ℝ) + 1) ^ (2 * rParam N + 1) ≤
      (3 * Real.exp (L / (3 * (2 * (rParam N : ℝ) + 2)))) ^ (2 * rParam N + 2) :=
    (pow_le_pow_left₀ (by positivity) hbase _).trans
      (pow_le_pow_right₀ (by linarith [Real.one_le_exp (by positivity : 0 ≤ L / (3 * (2 * (rParam N : ℝ) + 2)))])
        (Nat.le_succ _))
  have hexp_eq : (3 * Real.exp (L / (3 * (2 * (rParam N : ℝ) + 2)))) ^ (2 * rParam N + 2) =
      Real.exp (((2 * rParam N + 2 : ℕ) : ℝ) * Real.log 3 + L / 3) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    have h3 : (3 : ℝ) ^ (2 * rParam N + 2) = Real.exp (((2 * rParam N + 2 : ℕ) : ℝ) * Real.log 3) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have harg : ((2 * rParam N + 2 : ℕ) : ℝ) * (L / (3 * (2 * (rParam N : ℝ) + 2))) = L / 3 := by
      push_cast; field_simp [show (2 * (rParam N : ℝ) + 2) ≠ 0 by positivity]
    rw [h3, harg, ← Real.exp_add]
  have hexp_le_half : Real.exp (((2 * rParam N + 2 : ℕ) : ℝ) * Real.log 3 + L / 3) ≤ Real.exp (L / 2) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : ((2 * rParam N + 2 : ℕ) : ℝ) * Real.log 3 ≤ 22 * Real.log L := by
      have h2r : ((2 * rParam N + 2 : ℕ) : ℝ) ≤ 11 * Real.log L := by
        push_cast; linarith only [hr_lt, hlogL_ge28]
      have hmul := mul_le_mul h2r log_three_le_two (Real.log_nonneg (by norm_num)) (by linarith only [hlogL_ge28])
      linarith only [hmul]
    have hss_le_s : Real.sqrt (Real.sqrt L) ≤ Real.sqrt L := by
      rw [Real.sqrt_le_left (Real.sqrt_nonneg L)]
      have hsq1 := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.sqrt L by linarith only [hsqrtL]) (Real.sqrt_nonneg L)
      linarith only [hsq1]
    have h3 : 88 * Real.sqrt (Real.sqrt L) ≤ L / 6 := by
      have hsq := mul_le_mul_of_nonneg_left hsqrtL (Real.sqrt_nonneg L)
      have hL_eq : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
      have h4 : (10 : ℝ) ^ 14 * Real.sqrt L ≤ L := by linarith only [hsq, hL_eq]
      linarith only [h4, hss_le_s, hsqrtL]
    linarith only [h1, hlogL_le, h3]
  have hhalf_le : Real.exp (L / 2) ≤ (1 / 100 : ℝ) * (cV * (N : ℝ) / L) := by
    have hN_eq : (N : ℝ) = Real.exp (L / 2) * Real.exp (L / 2) := by
      rw [← Real.exp_add, show L / 2 + L / 2 = L by ring, Real.exp_log hN_pos]
    have hexp_lb : L ^ 2 / 8 ≤ Real.exp (L / 2) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ L / 2) 3
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hL_cV' : 100 * L / cV ≤ L ^ 2 / 8 := by
      have h1 : 2000 ≤ L * cV := (div_le_iff₀ hcV_pos).mp hL_cV
      rw [div_le_iff₀ hcV_pos]
      have h2 := mul_le_mul_of_nonneg_left h1 hL_pos.le
      have h3 : L * (L * cV) = L ^ 2 * cV := by ring
      linarith only [h2, h3, hL_pos]
    have hstep : 100 * L ≤ Real.exp (L / 2) * cV := (div_le_iff₀ hcV_pos).mp (hL_cV'.trans hexp_lb)
    rw [hN_eq]
    have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (L / 2)).le
    rw [show (1 / 100 : ℝ) * (cV * (Real.exp (L / 2) * Real.exp (L / 2)) / L) =
      Real.exp (L / 2) * (Real.exp (L / 2) * cV) / (100 * L) by ring]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hmul]
  exact hpow_le.trans (hexp_eq ▸ hexp_le_half.trans (hhalf_le.trans (mul_le_mul_of_nonneg_left hNVz_ge (by norm_num))))

lemma err_selberg_le (cV : ℝ) (hcV_pos : 0 < cV) (N : ℕ)
    (hL : (10 : ℝ) ^ 28 ≤ Real.log N)
    (hL_cV : 2000 / cV ≤ Real.log N)
    (hNVz_ge : cV * (N : ℝ) / Real.log N ≤ (N : ℝ) * V (cutV N 18)) :
    ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime,
      (rho p : ℝ) * (DpParam N p * (Real.log (DpParam N p) + 1)) ^ 2 ≤
      (1 / 100 : ℝ) * ((N : ℝ) * V (cutV N 18)) := by
  obtain ⟨hN10, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := largeN_params N hL
  set L : ℝ := Real.log N
  have hL_pos : 0 < L := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  have hsubN : (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime ⊆ Finset.Icc 1 N := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Ioc] at hp; rw [Finset.mem_Icc]
    have hz_le_N : cutV N 18 ≤ N := by
      have h1 : (cutV N 18 : ℝ) ≤ Real.exp (L / 3) := by
        rw [cutV_18_eq]; exact Nat.floor_le (Real.exp_pos _).le
      have h2 : Real.exp (L / 3) ≤ N := by
        rw [← Real.exp_log hN_pos]; exact Real.exp_le_exp.mpr (by linarith)
      exact_mod_cast (h1.trans h2)
    exact ⟨hp.2.one_le, hp.1.2.trans hz_le_N⟩
  have hstep1 : ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime,
      (rho p : ℝ) * (DpParam N p * (Real.log (DpParam N p) + 1)) ^ 2 ≤
      8 * ((N : ℝ) / L ^ 4) * ∑ a ∈ Finset.Icc 1 N, (1 / (a : ℝ)) := by
    calc _ ≤ ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime,
              8 * ((N : ℝ) / L ^ 4) * (1 / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hDp := DpParam_props N hL hp
          have hp_prime := (Finset.mem_filter.mp hp).2
          have hrho : (rho p : ℝ) ≤ 2 := by exact_mod_cast rho_le_two p hp_prime
          have hlog_le : Real.log (DpParam N p) + 1 ≤ 2 * L := by
            have h1 := Real.log_le_log (by linarith [hDp.1]) hDp.2.1; linarith
          have hDp_sq : (DpParam N p) ^ 2 = ((N : ℝ) / p) / L ^ 6 := by
            unfold DpParam; rw [div_pow, Real.sq_sqrt (div_nonneg hN_pos.le (Nat.cast_nonneg p)), ← pow_mul]
          have hsq_le : (DpParam N p * (Real.log (DpParam N p) + 1)) ^ 2 ≤
              (4 * L ^ 2) * (((N : ℝ) / p) / L ^ 6) := by
            rw [mul_pow, hDp_sq]
            have h1 := pow_le_pow_left₀ (by linarith [Real.log_nonneg hDp.1]) hlog_le 2
            have h2 : (2 * L) ^ 2 = 4 * L ^ 2 := by ring
            have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg (div_nonneg hN_pos.le (Nat.cast_nonneg p)) (pow_nonneg hL_pos.le 6))
            linarith only [h2, h3]
          have hmul := mul_le_mul hrho hsq_le (sq_nonneg _) (by norm_num)
          have halg : 2 * ((4 * L ^ 2) * (((N : ℝ) / p) / L ^ 6)) =
              8 * ((N : ℝ) / L ^ 4) * (1 / (p : ℝ)) := by
            field_simp [hL_pos.ne', (Nat.cast_pos.mpr hp_prime.pos).ne']; norm_num
          linarith only [hmul, halg]
      _ ≤ ∑ a ∈ Finset.Icc 1 N, 8 * ((N : ℝ) / L ^ 4) * (1 / (a : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubN fun _ _ _ => by positivity
      _ = 8 * ((N : ℝ) / L ^ 4) * ∑ a ∈ Finset.Icc 1 N, (1 / (a : ℝ)) := (Finset.mul_sum _ _ _).symm
  have hharm := harmonic_le_log_add_one N (by omega)
  have hstep2 : 8 * ((N : ℝ) / L ^ 4) * (L + 1) ≤ 16 * (N : ℝ) / L ^ 3 := by
    have h1 : L + 1 ≤ 2 * L := by linarith only [hL]
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * ((N : ℝ) / L ^ 4))
    have h3 : 8 * ((N : ℝ) / L ^ 4) * (2 * L) = 16 * (N : ℝ) / L ^ 3 := by field_simp [hL_pos.ne']; norm_num
    linarith only [h2, h3]
  have hstep3 : 16 * (N : ℝ) / L ^ 3 ≤ (1 / 100 : ℝ) * (cV * (N : ℝ) / L) := by
    have hL2 : 1600 ≤ cV * L ^ 2 := by
      have h1 : 2000 ≤ L * cV := (div_le_iff₀ hcV_pos).mp hL_cV
      have hL1 : (1 : ℝ) ≤ L := by linarith only [hL]
      have h2 : L * cV ≤ (L * cV) * L := le_mul_of_one_le_right (mul_nonneg hL_pos.le hcV_pos.le) hL1
      have h3 : (L * cV) * L = cV * L ^ 2 := by ring
      linarith only [h1, h2, h3]
    rw [show (1 / 100 : ℝ) * (cV * (N : ℝ) / L) = (cV * L ^ 2) * (N : ℝ) / (100 * L ^ 3) by
      field_simp [hL_pos.ne']]
    rw [div_le_div_iff₀ (pow_pos hL_pos 3) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hL2 (mul_nonneg hN_pos.le (pow_nonneg hL_pos.le 3))
    linarith only [hmul]
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hharm (by positivity)).trans
    (hstep2.trans (hstep3.trans (mul_le_mul_of_nonneg_left hNVz_ge (by norm_num)))))

/-- Main quantitative lower bound for sufficiently large `N`. -/
lemma siftCount_cube_root_lower :
    ∃ cV : ℝ, 0 < cV ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      (1 / 20 : ℝ) * cV * (N : ℝ) / Real.log N ≤
        (siftCount N (Nat.floor (Real.exp (Real.log N / 3))) : ℝ) := by
  let cV : ℝ := V 5 * Real.exp (-1610 / Real.log 5) * Real.log 5
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hcV_pos : 0 < cV := mul_pos (mul_pos (V_pos 5) (Real.exp_pos _)) hlog5_pos
  let L0 : ℝ := max ((10 : ℝ) ^ 28) (2000 * Real.exp 3300 / cV + 2000 / cV + 100)
  let N0 : ℕ := Nat.ceil (Real.exp L0) + 10
  refine ⟨cV, hcV_pos, N0, fun N hN => ?_⟩
  have hN_ge_exp : Real.exp L0 ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp L0) ≤ N))
  have hL_ge_L0 : L0 ≤ Real.log N := by
    rw [← Real.log_exp L0]; exact Real.log_le_log (Real.exp_pos _) hN_ge_exp
  have hL : (10 : ℝ) ^ 28 ≤ Real.log N := (le_max_left _ _).trans hL_ge_L0
  have hL_ge_cV : 2000 * Real.exp 3300 / cV + 2000 / cV + 100 ≤ Real.log N :=
    (le_max_right _ _).trans hL_ge_L0
  obtain ⟨hN10, _, _, _, _, _, _, _, _, _, hz0_ge5, hz0_le_cut84, hcut84_le_18, _, hlogz_hi⟩ :=
    largeN_params N hL
  have hL_pos : 0 < Real.log N := by linarith only [hL]
  have hN_pos : (0 : ℝ) < N := by positivity
  have hz0_le_z : z0Param N ≤ cutV N 18 := hz0_le_cut84.trans hcut84_le_18
  have hz_ge5 : 5 ≤ cutV N 18 := hz0_ge5.trans hz0_le_z
  have hVz_ge : cV / Real.log N ≤ V (cutV N 18) := by
    have h1 := V_ge_const_div_log (cutV N 18) hz_ge5
    have hlogz_pos : 0 < Real.log (cutV N 18) := Real.log_pos (by exact_mod_cast (by omega : 1 < cutV N 18))
    have h2 : cV / Real.log N ≤ cV / Real.log (cutV N 18) :=
      div_le_div_of_nonneg_left hcV_pos.le hlogz_pos (by linarith only [hlogz_hi, hL_pos])
    exact h2.trans h1
  have hNVz_ge : cV * (N : ℝ) / Real.log N ≤ (N : ℝ) * V (cutV N 18) := by
    have h := mul_le_mul_of_nonneg_left hVz_ge hN_pos.le
    have heq : (N : ℝ) * (cV / Real.log N) = cV * (N : ℝ) / Real.log N := by ring
    linarith only [h, heq]
  -- Total excess ≤ 0.92 * V (cutV N 18)
  have htot_exc : ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime, excParam N p ≤
      (92 / 100 : ℝ) * V (cutV N 18) := by
    have hsplit : (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime =
        (Finset.Ioc (z0Param N) (cutV N 84)).filter Nat.Prime ∪
        (Finset.Ioc (cutV N 84) (cutV N 18)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc]
      by_cases hp : p.Prime
      · simp only [hp, and_true]; omega
      · simp only [hp, and_false, or_self]
    have hdisj : Disjoint ((Finset.Ioc (z0Param N) (cutV N 84)).filter Nat.Prime)
        ((Finset.Ioc (cutV N 84) (cutV N 18)).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      rw [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hA := excess_main_le N hL
    have hB := excess_tail_le N hL
    linarith only [hA, hB]
  have hL_cV1 : 2000 * Real.exp 3300 / cV ≤ Real.log N := by
    have hpos : (0 : ℝ) < 2000 / cV := div_pos (by norm_num) hcV_pos
    linarith only [hL_ge_cV, hpos]
  have hL_cV2 : 2000 / cV ≤ Real.log N := by
    have hpos : (0 : ℝ) < 2000 * Real.exp 3300 / cV := div_pos (mul_pos (by norm_num) (Real.exp_pos _)) hcV_pos
    linarith only [hL_ge_cV, hpos]
  have herr_brun_tail := err_brun_tail_le cV hcV_pos N hL hL_cV1 hNVz_ge
  have herr_brun_rem := err_brun_rem_le cV hcV_pos N hL hL_cV2 hNVz_ge
  have herr_selberg := err_selberg_le cV hcV_pos N hL hL_cV2 hNVz_ge
  -- Combine all parts!
  have hmain := buchstab_brun_selberg_lower N (z0Param N) (cutV N 18) (rParam N) hz0_le_z
    (DpParam N) (fun p hp => (DpParam_props N hL hp).1)
  have hN_exc : (N : ℝ) * ∑ p ∈ (Finset.Ioc (z0Param N) (cutV N 18)).filter Nat.Prime, excParam N p ≤
      (92 / 100 : ℝ) * ((N : ℝ) * V (cutV N 18)) := by
    have h := mul_le_mul_of_nonneg_left htot_exc hN_pos.le
    linarith only [h]
  have hfinal : (1 / 20 : ℝ) * ((N : ℝ) * V (cutV N 18)) ≤ (siftCount N (cutV N 18) : ℝ) := by
    unfold excParam at hN_exc
    linarith only [hmain, hN_exc, herr_brun_tail, herr_brun_rem, herr_selberg]
  rw [← cutV_18_eq N]
  have hmul : (1 / 20 : ℝ) * cV * (N : ℝ) / Real.log N ≤ (1 / 20 : ℝ) * ((N : ℝ) * V (cutV N 18)) := by
    have h := mul_le_mul_of_nonneg_left hNVz_ge (by norm_num : (0 : ℝ) ≤ 1 / 20)
    have heq : (1 / 20 : ℝ) * cV * (N : ℝ) / Real.log N = (1 / 20 : ℝ) * (cV * (N : ℝ) / Real.log N) := by ring
    linarith only [h, heq]
  exact hmul.trans hfinal

end OeisA396915H1

open Filter OeisA396915H1 in
theorem OMA.solution : OMA.R_oeis_a396915_R1.H1 := by
  unfold OMA.R_oeis_a396915_R1.H1
  rw [tendsto_atTop_atTop]
  obtain ⟨cV, hcV_pos, N0, hbound⟩ := siftCount_cube_root_lower
  intro M
  let N1 : ℕ := max (max N0 2) (Nat.ceil ((40 * (M : ℝ) / cV) ^ 2) + 1)
  refine ⟨N1, fun N hN => ?_⟩
  have hN_ge_N0 : N0 ≤ N := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hN
  have hN_ge2 : 2 ≤ N := (le_trans (le_max_right _ _) (le_max_left _ _)).trans hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hcard_eq : (by classical exact ((Finset.Icc 1 N).filter fun n =>
      ∀ p ∈ (44 * n ^ 2 + 16 * n + 1).primeFactors, N < p ^ 3).card) =
      siftCount N (Nat.floor (Real.exp (Real.log N / 3))) :=
    (siftCount_eq_rough_card N (by omega)).symm
  have hM_le_sift : M ≤ siftCount N (Nat.floor (Real.exp (Real.log N / 3))) := by
    have hb := hbound N hN_ge_N0
    have hlogN_le : Real.log N ≤ 2 * Real.sqrt N := log_le_two_sqrt (by exact_mod_cast (by omega : 1 ≤ N))
    have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN_pos
    have hN_div_log : (1 / 20 : ℝ) * cV * (N : ℝ) / Real.log N ≥ (cV / 40) * Real.sqrt N := by
      have h1 : (N : ℝ) / (2 * Real.sqrt N) ≤ (N : ℝ) / Real.log N :=
        div_le_div_of_nonneg_left hN_pos.le hlogN_pos hlogN_le
      have h2 : (N : ℝ) / (2 * Real.sqrt N) = Real.sqrt N / 2 := by
        rw [div_eq_div_iff (by positivity) (by norm_num)]
        have := Real.mul_self_sqrt hN_pos.le
        nlinarith
      have h3 : (1 / 20 : ℝ) * cV * ((N : ℝ) / (2 * Real.sqrt N)) ≤
          (1 / 20 : ℝ) * cV * ((N : ℝ) / Real.log N) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rw [h2] at h3
      linarith [show (1 / 20 : ℝ) * cV * (Real.sqrt N / 2) = (cV / 40) * Real.sqrt N by ring,
                show (1 / 20 : ℝ) * cV * ((N : ℝ) / Real.log N) = (1 / 20 : ℝ) * cV * (N : ℝ) / Real.log N by ring]
    have hM_le_sqrt : (M : ℝ) ≤ (cV / 40) * Real.sqrt N := by
      have hN_ge_ceil : (40 * (M : ℝ) / cV) ^ 2 ≤ (N : ℝ) := by
        have h1 : Nat.ceil ((40 * (M : ℝ) / cV) ^ 2) ≤ N :=
          le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN)
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have h1 : 40 * (M : ℝ) / cV ≤ Real.sqrt N := by
        rw [Real.le_sqrt (by positivity) hN_pos.le]; exact hN_ge_ceil
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ cV / 40)
      have h3 : (cV / 40) * (40 * (M : ℝ) / cV) = (M : ℝ) := by field_simp [hcV_pos.ne']
      linarith
    have hM_leR : (M : ℝ) ≤ (siftCount N (Nat.floor (Real.exp (Real.log N / 3))) : ℝ) :=
      hM_le_sqrt.trans (hN_div_log.trans hb)
    exact_mod_cast hM_leR
  refine hM_le_sift.trans_eq ?_
  exact hcard_eq.symm
