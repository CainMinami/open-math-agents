import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-! The order-3 central-commutator branch of the residual prism case: an explicit Theta(16) in the prism on Q itself. -/

-- PROVENANCE by Marcellus
-- Proof of step Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1
-- Assumes the residual prism hypotheses, ord(a) = ord(b) = 3, and that c = [a,b] commutes with a and with b.
-- Then c is central of order 3, every element of Q is uniquely a^i b^j c^k, and the Heisenberg Theta(16)
-- (l = 4, θ = true) embeds in the prism Cayley graph on Bool × Q via the identity quotient.

open scoped Classical

namespace Erdos64PrismH3H1

private abbrev M := Bool × Fin 3 × Fin 3 × Fin 3

private def u0 : Bool → M
  | false => (false, 0, 0, 0)
  | true  => (false, 0, 0, 1)

private def w0_0 : M := (false, 0, 0, 0)
private def w0_1 : M := (true, 0, 0, 0)
private def w0_2 : M := (true, 0, 2, 0)
private def w0_3 : M := (true, 0, 1, 0)
private def w0_4 : M := (false, 0, 1, 0)
private def w0_5 : M := (false, 1, 1, 0)
private def w0_6 : M := (false, 2, 1, 0)
private def w0_7 : M := (true, 2, 1, 0)
private def w0_8 : M := (true, 2, 0, 2)
private def w0_9 : M := (true, 2, 2, 1)
private def w0_10 : M := (false, 2, 2, 1)
private def w0_11 : M := (false, 1, 2, 1)
private def w0_12 : M := (false, 0, 2, 1)
private def w0_13 : M := (true, 0, 2, 1)
private def w0_14 : M := (true, 0, 1, 1)
private def w0_15 : M := (true, 0, 0, 1)
private def w0_16 : M := (false, 0, 0, 1)
private def w1_0 : M := (false, 0, 0, 0)
private def w1_1 : M := (false, 1, 0, 0)
private def w1_2 : M := (true, 1, 0, 0)
private def w1_3 : M := (true, 1, 1, 2)
private def w1_4 : M := (false, 1, 1, 2)
private def w1_5 : M := (false, 2, 1, 2)
private def w1_6 : M := (false, 0, 1, 2)
private def w1_7 : M := (true, 0, 1, 2)
private def w1_8 : M := (true, 0, 2, 2)
private def w1_9 : M := (false, 0, 2, 2)
private def w1_10 : M := (false, 2, 2, 2)
private def w1_11 : M := (false, 1, 2, 2)
private def w1_12 : M := (true, 1, 2, 2)
private def w1_13 : M := (true, 1, 1, 0)
private def w1_14 : M := (true, 1, 0, 1)
private def w1_15 : M := (false, 1, 0, 1)
private def w1_16 : M := (false, 0, 0, 1)
private def w2_0 : M := (false, 0, 0, 0)
private def w2_1 : M := (false, 2, 0, 0)
private def w2_2 : M := (true, 2, 0, 0)
private def w2_3 : M := (true, 2, 1, 1)
private def w2_4 : M := (false, 2, 1, 1)
private def w2_5 : M := (false, 1, 1, 1)
private def w2_6 : M := (true, 1, 1, 1)
private def w2_7 : M := (true, 1, 0, 2)
private def w2_8 : M := (true, 1, 2, 0)
private def w2_9 : M := (false, 1, 2, 0)
private def w2_10 : M := (false, 0, 2, 0)
private def w2_11 : M := (false, 2, 2, 0)
private def w2_12 : M := (true, 2, 2, 0)
private def w2_13 : M := (true, 2, 1, 2)
private def w2_14 : M := (true, 2, 0, 1)
private def w2_15 : M := (false, 2, 0, 1)
private def w2_16 : M := (false, 0, 0, 1)

private def w0 : Fin 3 → ℕ → M

  | 0, 0 => w0_0
  | 0, 1 => w0_1
  | 0, 2 => w0_2
  | 0, 3 => w0_3
  | 0, 4 => w0_4
  | 0, 5 => w0_5
  | 0, 6 => w0_6
  | 0, 7 => w0_7
  | 0, 8 => w0_8
  | 0, 9 => w0_9
  | 0, 10 => w0_10
  | 0, 11 => w0_11
  | 0, 12 => w0_12
  | 0, 13 => w0_13
  | 0, 14 => w0_14
  | 0, 15 => w0_15
  | 0, 16 => w0_16
  | 1, 0 => w1_0
  | 1, 1 => w1_1
  | 1, 2 => w1_2
  | 1, 3 => w1_3
  | 1, 4 => w1_4
  | 1, 5 => w1_5
  | 1, 6 => w1_6
  | 1, 7 => w1_7
  | 1, 8 => w1_8
  | 1, 9 => w1_9
  | 1, 10 => w1_10
  | 1, 11 => w1_11
  | 1, 12 => w1_12
  | 1, 13 => w1_13
  | 1, 14 => w1_14
  | 1, 15 => w1_15
  | 1, 16 => w1_16
  | 2, 0 => w2_0
  | 2, 1 => w2_1
  | 2, 2 => w2_2
  | 2, 3 => w2_3
  | 2, 4 => w2_4
  | 2, 5 => w2_5
  | 2, 6 => w2_6
  | 2, 7 => w2_7
  | 2, 8 => w2_8
  | 2, 9 => w2_9
  | 2, 10 => w2_10
  | 2, 11 => w2_11
  | 2, 12 => w2_12
  | 2, 13 => w2_13
  | 2, 14 => w2_14
  | 2, 15 => w2_15
  | 2, 16 => w2_16
  | _, _ => (false, 0, 0, 0)

private def adj0 (u v : M) : Bool :=
  (u.1 != v.1 && u.2.1 == v.2.1 && u.2.2.1 == v.2.2.1 && u.2.2.2 == v.2.2.2) ||
  (u.1 == false && v.1 == false && (
      (v.2.1.val == (u.2.1.val + 1) % 3 && v.2.2.1 == u.2.2.1 && v.2.2.2 == u.2.2.2) ||
      (u.2.1.val == (v.2.1.val + 1) % 3 && v.2.2.1 == u.2.2.1 && v.2.2.2 == u.2.2.2))) ||
  (u.1 == true && v.1 == true && (
      (v.2.2.1.val == (u.2.2.1.val + 1) % 3 && v.2.1 == u.2.1 &&
        v.2.2.2.val == (u.2.2.2.val + 3 - u.2.1.val) % 3) ||
      (u.2.2.1.val == (v.2.2.1.val + 1) % 3 && v.2.1 == u.2.1 &&
        u.2.2.2.val == (v.2.2.2.val + 3 - v.2.1.val) % 3)))



private lemma u0_inj : Function.Injective u0 := by
  intro x y h
  cases x <;> cases y <;> simp [u0] at h ⊢

private lemma w0_start : ∀ e : Fin 3, w0 e 0 = u0 false := by decide
private lemma w0_end : ∀ e : Fin 3, w0 e 16 = u0 true := by decide
private lemma w0_adj : ∀ (e : Fin 3) (i : Fin 16), adj0 (w0 e i.val) (w0 e (i.val + 1)) = true := by decide
private lemma w0_ne_u0 : ∀ (e : Fin 3) (i : Fin 16), 0 < i.val → ∀ t : Bool, w0 e i.val ≠ u0 t := by decide
private lemma w0_inj : ∀ (e : Fin 3) (i : Fin 16), 0 < i.val →
    ∀ (d : Fin 3) (j : Fin 16), 0 < j.val → w0 e i.val = w0 d j.val → e = d ∧ i = j := by decide

end Erdos64PrismH3H1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro Q _ _ a b hgen hodd hnc hmet hmon _hnot1 _hnot2 hord
  rcases hord with ⟨ha3, hb3, hca, hcb⟩
  let c : Q := a * b * a⁻¹ * b⁻¹
  have hc_ne : c ≠ 1 := by
    intro h
    apply hnc
    -- c = 1 implies a*b = b*a
    have : a * b * a⁻¹ * b⁻¹ = 1 := h
    have h1 : a * b * a⁻¹ = b := by
      calc a * b * a⁻¹ = a * b * a⁻¹ * b⁻¹ * b := by group
        _ = 1 * b := by rw [this]
        _ = b := by group
    have h2 : a * b = b * a := by
      calc a * b = a * b * a⁻¹ * a := by group
        _ = b * a := by rw [h1]
    exact h2
  have ha_pow : a ^ 3 = 1 := by
    rw [← ha3]
    exact pow_orderOf_eq_one a
  have hb_pow : b ^ 3 = 1 := by
    rw [← hb3]
    exact pow_orderOf_eq_one b
  have hca' : Commute c a := hca
  have hcb' : Commute c b := hcb
  -- c commutes with every element, since it commutes with the generators
  have hc_central : ∀ g : Q, Commute c g := by
    intro g
    have hmem : g ∈ Subgroup.closure ({a, b} : Set Q) := by
      rw [hgen]; exact Subgroup.mem_top g
    refine Subgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => hx.mul_right hy) (fun x _ hx => hx.inv_right) hmem
    · rcases hx with hx | hx
      · simpa [hx] using hca'
      · simp at hx; simpa [hx] using hcb'
    · exact Commute.one_right c
  -- conjugation relation a * b * a⁻¹ = c * b
  have hconj_ab : a * b * a⁻¹ = c * b := by
    dsimp [c]
    group
  have hba : b * a = a * b * c⁻¹ := by
    have hcdef : c = a * b * a⁻¹ * b⁻¹ := rfl
    calc b * a = c⁻¹ * (c * b * a) := by group
      _ = c⁻¹ * (a * b * a⁻¹ * b⁻¹ * b * a) := by rw [hcdef]
      _ = c⁻¹ * (a * b) := by group
      _ = a * b * c⁻¹ := by
        have := (hc_central (a * b)).inv_left
        -- c⁻¹ * (a*b) = (a*b) * c⁻¹
        rw [this.eq]
  -- continued below
  have hcomm_a : ∀ n : ℕ, a ^ n * b = c ^ n * b * a ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc a ^ (n + 1) * b = a ^ n * (a * b) := by group
        _ = a ^ n * (c * b * a) := by
          congr 1
          dsimp [c]
          group
        _ = c * (a ^ n * b) * a := by
          have hcc : Commute (a ^ n) c := (hc_central (a ^ n)).symm
          calc a ^ n * (c * b * a) = (a ^ n * c) * b * a := by group
            _ = (c * a ^ n) * b * a := by rw [hcc.eq]
            _ = c * (a ^ n * b) * a := by group
        _ = c * (c ^ n * b * a ^ n) * a := by rw [ih]
        _ = c ^ (n + 1) * b * a ^ (n + 1) := by
          rw [pow_succ']
          group
  have hc3 : c ^ 3 = 1 := by
    have h := hcomm_a 3
    rw [ha_pow] at h
    -- 1 * b = c^3 * b * 1
    have hb : b = c ^ 3 * b := by simpa using h
    exact mul_right_cancel (hb.symm.trans (one_mul b).symm)
  have hc_ord : orderOf c = 3 := by
    have hdvd : orderOf c ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hc3
    have hne : orderOf c ≠ 1 := by
      intro h
      exact hc_ne (orderOf_eq_one_iff.mp h)
    have hpos : 0 < orderOf c := Nat.pos_of_dvd_of_pos hdvd (by decide)
    have hle : orderOf c ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    interval_cases orderOf c <;> simp_all
  -- left multiplication by b shifts the b-exponent and twists by c
  have hb_ai : ∀ i : ℕ, b * a ^ i = a ^ i * b * c⁻¹ ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc b * a ^ (i + 1) = (b * a ^ i) * a := by group
        _ = (a ^ i * b * c⁻¹ ^ i) * a := by rw [ih]
        _ = a ^ i * (b * a) * c⁻¹ ^ i := by
          have hci : Commute (c⁻¹ ^ i) a := ((hc_central a).inv_left).pow_left i
          rw [show (a ^ i * b * c⁻¹ ^ i) * a = a ^ i * b * (c⁻¹ ^ i * a) by group]
          rw [hci.eq]
          group
        _ = a ^ i * (a * b * c⁻¹) * c⁻¹ ^ i := by rw [hba]
        _ = a ^ (i + 1) * b * c⁻¹ ^ (i + 1) := by
          have : Commute c⁻¹ b := (hc_central b).inv_left
          rw [pow_succ]
          group
  
  let nf : ℕ → ℕ → ℕ → Q := fun i j k => a ^ i * b ^ j * c ^ k
  have ha_inv : a⁻¹ = a ^ 2 := by
    have : a ^ 2 * a = 1 := by
      rw [← pow_succ]
      exact ha_pow
    exact inv_eq_of_mul_eq_one_left this
  have hb_inv : b⁻¹ = b ^ 2 := by
    have : b ^ 2 * b = 1 := by
      rw [← pow_succ]
      exact hb_pow
    exact inv_eq_of_mul_eq_one_left this
  have hc_inv : c⁻¹ = c ^ 2 := by
    have : c ^ 2 * c = 1 := by
      rw [← pow_succ]
      exact hc3
    exact inv_eq_of_mul_eq_one_left this
  have hnf_a : ∀ i j k : ℕ, nf i j k * a = nf (i + 1) j (k + 2 * j) := by
    intro i j k
    -- a^i b^j c^k * a = a^i b^j a * c^k = a^i a b^j c^{-j} c^k
    have hbj_a : b ^ j * a = a * b ^ j * c⁻¹ ^ j := by
      -- symmetric to hb_ai? derive from b^j a
      induction j with
      | zero => simp
      | succ j ih =>
        calc b ^ (j + 1) * a = b * (b ^ j * a) := by group
          _ = b * (a * b ^ j * c⁻¹ ^ j) := by rw [ih]
          _ = (b * a) * b ^ j * c⁻¹ ^ j := by group
          _ = (a * b * c⁻¹) * b ^ j * c⁻¹ ^ j := by rw [hba]
          _ = a * b ^ (j + 1) * c⁻¹ ^ (j + 1) := by
            have hcb1 : Commute c⁻¹ b := (hc_central b).inv_left
            have hcj : Commute c⁻¹ (b ^ j) := hcb1.pow_right j
            calc (a * b * c⁻¹) * b ^ j * c⁻¹ ^ j
                = a * b * (c⁻¹ * b ^ j) * c⁻¹ ^ j := by group
              _ = a * b * (b ^ j * c⁻¹) * c⁻¹ ^ j := by rw [hcj.eq]
              _ = a * (b * b ^ j) * (c⁻¹ * c⁻¹ ^ j) := by group
              _ = a * b ^ (j + 1) * c⁻¹ ^ (j + 1) := by
                rw [pow_succ', pow_succ']
    dsimp [nf]
    calc a ^ i * b ^ j * c ^ k * a = a ^ i * b ^ j * (c ^ k * a) := by group
      _ = a ^ i * b ^ j * (a * c ^ k) := by
        have : Commute (c ^ k) a := (hc_central a).pow_left k
        rw [this.eq]
      _ = a ^ i * (b ^ j * a) * c ^ k := by group
      _ = a ^ i * (a * b ^ j * c⁻¹ ^ j) * c ^ k := by rw [hbj_a]
      _ = a ^ (i + 1) * b ^ j * (c⁻¹ ^ j * c ^ k) := by group
      _ = a ^ (i + 1) * b ^ j * c ^ (k + 2 * j) := by
        congr 1
        rw [hc_inv, ← pow_mul, ← pow_add]
        -- c^(2*j) * c^k = c^(k+2*j)
        rw [Nat.mul_comm 2 j, Nat.add_comm]
  
  have hnf_b : ∀ i j k : ℕ, nf i j k * b = nf i (j + 1) k := by
    intro i j k
    dsimp [nf]
    calc a ^ i * b ^ j * c ^ k * b = a ^ i * b ^ j * (c ^ k * b) := by group
      _ = a ^ i * b ^ j * (b * c ^ k) := by
        have : Commute (c ^ k) b := (hc_central b).pow_left k
        rw [this.eq]
      _ = a ^ i * b ^ (j + 1) * c ^ k := by group
  have hnf_c : ∀ i j k : ℕ, nf i j k * c = nf i j (k + 1) := by
    intro i j k
    dsimp [nf]
    group

  have ha_mod : ∀ n : ℕ, a ^ n = a ^ (n % 3) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, ha_pow, one_pow, one_mul]
  have hb_mod : ∀ n : ℕ, b ^ n = b ^ (n % 3) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, hb_pow, one_pow, one_mul]
  have hc_mod : ∀ n : ℕ, c ^ n = c ^ (n % 3) := by
    intro n
    conv_lhs => rw [← Nat.div_add_mod n 3]
    rw [pow_add, pow_mul, hc3, one_pow, one_mul]
  have hnf_mod : ∀ i j k : ℕ, nf i j k = nf (i % 3) (j % 3) (k % 3) := by
    intro i j k
    dsimp [nf]
    rw [← ha_mod i, ← hb_mod j, ← hc_mod k]
  have hnf_a2 : ∀ i j k : ℕ, nf i j k * a⁻¹ = nf (i + 2) j (k + 4 * j) := by
    intro i j k
    rw [ha_inv]
    calc nf i j k * a ^ 2 = nf i j k * a * a := by simp [nf, pow_two, mul_assoc]
      _ = nf (i + 1) j (k + 2 * j) * a := by rw [hnf_a]
      _ = nf (i + 1 + 1) j (k + 2 * j + 2 * j) := by rw [hnf_a]
      _ = nf (i + 2) j (k + 4 * j) := by ring_nf
  have hnf_b2 : ∀ i j k : ℕ, nf i j k * b⁻¹ = nf i (j + 2) k := by
    intro i j k
    rw [hb_inv]
    calc nf i j k * b ^ 2 = nf i j k * b * b := by simp [nf, pow_two, mul_assoc]
      _ = nf i (j + 1) k * b := by rw [hnf_b]
      _ = nf i (j + 1 + 1) k := by rw [hnf_b]
      _ = nf i (j + 2) k := by ring_nf

  have hpow_a : ∀ n i j k : ℕ, nf i j k * a ^ n = nf (i + n) j (k + 2 * j * n) := by
    intro n
    induction n with
    | zero => intro i j k; simp
    | succ n ih =>
      intro i j k
      calc nf i j k * a ^ (n + 1) = nf i j k * a ^ n * a := by group
        _ = nf (i + n) j (k + 2 * j * n) * a := by rw [ih]
        _ = nf (i + n + 1) j (k + 2 * j * n + 2 * j) := by rw [hnf_a]
        _ = nf (i + (n + 1)) j (k + 2 * j * (n + 1)) := by ring_nf
  have hpow_b : ∀ n i j k : ℕ, nf i j k * b ^ n = nf i (j + n) k := by
    intro n
    induction n with
    | zero => intro i j k; simp
    | succ n ih =>
      intro i j k
      calc nf i j k * b ^ (n + 1) = nf i j k * b ^ n * b := by group
        _ = nf i (j + n) k * b := by rw [ih]
        _ = nf i (j + n + 1) k := by rw [hnf_b]
        _ = nf i (j + (n + 1)) k := by ring_nf
  have hpow_c : ∀ n i j k : ℕ, nf i j k * c ^ n = nf i j (k + n) := by
    intro n
    induction n with
    | zero => intro i j k; simp
    | succ n ih =>
      intro i j k
      calc nf i j k * c ^ (n + 1) = nf i j k * c ^ n * c := by group
        _ = nf i j (k + n) * c := by rw [ih]
        _ = nf i j (k + n + 1) := by rw [hnf_c]
        _ = nf i j (k + (n + 1)) := by ring_nf
  have hnf_mul : ∀ i j k i' j' k' : ℕ,
      nf i j k * nf i' j' k' = nf (i + i') (j + j') (k + k' + 2 * j * i') := by
    intro i j k i' j' k'
    calc nf i j k * nf i' j' k'
        = nf i j k * a ^ i' * b ^ j' * c ^ k' := by dsimp [nf]; group
      _ = nf (i + i') j (k + 2 * j * i') * b ^ j' * c ^ k' := by rw [hpow_a]
      _ = nf (i + i') (j + j') (k + 2 * j * i') * c ^ k' := by rw [hpow_b]
      _ = nf (i + i') (j + j') (k + 2 * j * i' + k') := by rw [hpow_c]
      _ = nf (i + i') (j + j') (k + k' + 2 * j * i') := by ring_nf

  -- every element is a normal form
  have hcover : ∀ g : Q, ∃ i j k : ℕ, g = nf i j k := by
    intro g
    have hmem : g ∈ Subgroup.closure ({a, b} : Set Q) := by
      rw [hgen]; exact Subgroup.mem_top g
    refine Subgroup.closure_induction (fun x hx => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun x _ hx => ?_) hmem
    · rcases hx with hx | hx
      · refine ⟨1, 0, 0, ?_⟩
        simp [nf, hx]
      · simp at hx
        refine ⟨0, 1, 0, ?_⟩
        simp [nf, hx]
    · exact ⟨0, 0, 0, by simp [nf]⟩
    · rcases hx with ⟨i, j, k, rfl⟩
      rcases hy with ⟨i', j', k', rfl⟩
      -- multiply by a^i' then b^j' then c^k'
      have hpow_a : ∀ n i j k : ℕ, nf i j k * a ^ n = nf (i + n) j (k + 2 * j * n) := by
        intro n
        induction n with
        | zero => intro i j k; simp
        | succ n ih =>
          intro i j k
          calc nf i j k * a ^ (n + 1) = nf i j k * a ^ n * a := by group
            _ = nf (i + n) j (k + 2 * j * n) * a := by rw [ih]
            _ = nf (i + n + 1) j (k + 2 * j * n + 2 * j) := by rw [hnf_a]
            _ = nf (i + (n + 1)) j (k + 2 * j * (n + 1)) := by ring_nf
      have hpow_b : ∀ n i j k : ℕ, nf i j k * b ^ n = nf i (j + n) k := by
        intro n
        induction n with
        | zero => intro i j k; simp
        | succ n ih =>
          intro i j k
          calc nf i j k * b ^ (n + 1) = nf i j k * b ^ n * b := by group
            _ = nf i (j + n) k * b := by rw [ih]
            _ = nf i (j + n + 1) k := by rw [hnf_b]
            _ = nf i (j + (n + 1)) k := by ring_nf
      have hpow_c : ∀ n i j k : ℕ, nf i j k * c ^ n = nf i j (k + n) := by
        intro n
        induction n with
        | zero => intro i j k; simp
        | succ n ih =>
          intro i j k
          calc nf i j k * c ^ (n + 1) = nf i j k * c ^ n * c := by group
            _ = nf i j (k + n) * c := by rw [ih]
            _ = nf i j (k + n + 1) := by rw [hnf_c]
            _ = nf i j (k + (n + 1)) := by ring_nf
      refine ⟨i + i', j + j', k + k' + 2 * j * i', ?_⟩
      calc nf i j k * nf i' j' k'
          = nf i j k * a ^ i' * b ^ j' * c ^ k' := by dsimp [nf]; group
        _ = nf (i + i') j (k + 2 * j * i') * b ^ j' * c ^ k' := by rw [hpow_a]
        _ = nf (i + i') (j + j') (k + 2 * j * i') * c ^ k' := by rw [hpow_b]
        _ = nf (i + i') (j + j') (k + 2 * j * i' + k') := by rw [hpow_c]
        _ = nf (i + i') (j + j') (k + k' + 2 * j * i') := by ring_nf
    · rcases hx with ⟨i, j, k, rfl⟩
      let i' := (3 - i % 3) % 3
      let j' := (3 - j % 3) % 3
      let k' := (2 * (i % 3) * (j % 3) + (3 - k % 3)) % 3
      refine ⟨i', j', k', ?_⟩
      apply inv_eq_of_mul_eq_one_right
      rw [hnf_mul]
      -- reduce to identity
      rw [hnf_mod]
      have hi : (i + i') % 3 = 0 := by
        dsimp [i']
        omega
      have hj : (j + j') % 3 = 0 := by
        dsimp [j']
        omega
      have hk : (k + k' + 2 * j * i') % 3 = 0 := by
        dsimp [i', j', k']
        have hi3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
        have hj3 : j % 3 < 3 := Nat.mod_lt _ (by decide)
        have hk3 : k % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases hii : i % 3 <;> interval_cases hjj : j % 3 <;> interval_cases hkk : k % 3 <;> simp [hii, hjj, hkk] <;> omega
      rw [hi, hj, hk]
      simp [nf]
  have hab_conj : a * b * a⁻¹ = c * b := hconj_ab
  have hconj_bj : ∀ j : ℕ, a * b ^ j * a⁻¹ = c ^ j * b ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc a * b ^ (j + 1) * a⁻¹ = (a * b ^ j * a⁻¹) * (a * b * a⁻¹) := by group
        _ = (c ^ j * b ^ j) * (c * b) := by rw [ih, hab_conj]
        _ = c ^ (j + 1) * b ^ (j + 1) := by
          have : Commute c (b ^ j) := (hc_central (b ^ j))
          -- c^j * b^j * c * b = c^j * c * b^j * b
          calc (c ^ j * b ^ j) * (c * b) = c ^ j * (b ^ j * c) * b := by group
            _ = c ^ j * (c * b ^ j) * b := by rw [((hc_central (b ^ j)).symm).eq]
            _ = c ^ (j + 1) * b ^ (j + 1) := by rw [pow_succ, pow_succ]; group
  have hconj_a : ∀ i j k : ℕ, a * nf i j k * a⁻¹ = nf i j (k + j) := by
    intro i j k
    dsimp [nf]
    calc a * (a ^ i * b ^ j * c ^ k) * a⁻¹
        = a ^ i * (a * b ^ j * a⁻¹) * (a * c ^ k * a⁻¹) := by group
      _ = a ^ i * (c ^ j * b ^ j) * c ^ k := by
        rw [hconj_bj]
        have : a * c ^ k * a⁻¹ = c ^ k := by
          have hck : Commute c (a) := hc_central a
          have : Commute (c ^ k) a := (hc_central a).pow_left k
          calc a * c ^ k * a⁻¹ = c ^ k * a * a⁻¹ := by rw [← this.eq]
            _ = c ^ k := by group
        rw [this]
      _ = a ^ i * c ^ j * b ^ j * c ^ k := by group
      _ = a ^ i * b ^ j * c ^ j * c ^ k := by
        have : Commute (c ^ j) (b ^ j) := (hc_central (b ^ j)).pow_left j
        rw [show a ^ i * c ^ j * b ^ j * c ^ k = a ^ i * (c ^ j * b ^ j) * c ^ k by group]
        rw [this.eq]
        group
      _ = a ^ i * b ^ j * (c ^ j * c ^ k) := by group
      _ = a ^ i * b ^ j * c ^ (j + k) := by rw [← pow_add]
      _ = a ^ i * b ^ j * c ^ (k + j) := by rw [Nat.add_comm]
  
  have hba_conj : b * a * b⁻¹ = a * c⁻¹ := by
    calc b * a * b⁻¹ = (a * b * c⁻¹) * b⁻¹ := by rw [hba]
      _ = a * c⁻¹ := by
        have : Commute c⁻¹ b := (hc_central b).inv_left
        calc (a * b * c⁻¹) * b⁻¹ = a * b * (c⁻¹ * b⁻¹) := by group
          _ = a * b * (b⁻¹ * c⁻¹) := by rw [this.inv_right.eq]
          _ = a * c⁻¹ := by group
  have hconj_ai : ∀ i : ℕ, b * a ^ i * b⁻¹ = a ^ i * c⁻¹ ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      calc b * a ^ (i + 1) * b⁻¹ = (b * a ^ i * b⁻¹) * (b * a * b⁻¹) := by group
        _ = (a ^ i * c⁻¹ ^ i) * (a * c⁻¹) := by rw [ih, hba_conj]
        _ = a ^ (i + 1) * c⁻¹ ^ (i + 1) := by
          have : Commute (c⁻¹ ^ i) a := ((hc_central a).inv_left).pow_left i
          calc (a ^ i * c⁻¹ ^ i) * (a * c⁻¹) = a ^ i * (c⁻¹ ^ i * a) * c⁻¹ := by group
            _ = a ^ i * (a * c⁻¹ ^ i) * c⁻¹ := by rw [this.eq]
            _ = a ^ (i + 1) * (c⁻¹ ^ i * c⁻¹) := by group
            _ = a ^ (i + 1) * c⁻¹ ^ (i + 1) := by rw [← pow_succ]
  have huniq1 : ∀ i j k : ℕ, nf i j k = 1 → j % 3 = 0 := by
    intro i j k h
    have h' : a * nf i j k * a⁻¹ = 1 := by rw [h]; group
    rw [hconj_a] at h'
    -- nf i j (k+j) = 1 = nf i j k
    have heq : nf i j (k + j) = nf i j k := by rw [h', h]
    dsimp [nf] at heq
    have hcj : c ^ (k + j) = c ^ k := by
      exact mul_left_cancel heq
    have : c ^ j = 1 := by
      have := congrArg (fun t => (c ^ k)⁻¹ * t) hcj
      -- c^k * c^j = c^k
      have hpow : c ^ (k + j) = c ^ k * c ^ j := pow_add c k j
      rw [hpow] at hcj
      exact mul_left_cancel (hcj.trans (mul_one _).symm)
    have hdvd : 3 ∣ j := by
      rw [← hc_ord]
      exact orderOf_dvd_iff_pow_eq_one.mpr this
    exact Nat.mod_eq_zero_of_dvd hdvd
  
  have huniq_i : ∀ i j k : ℕ, nf i j k = 1 → i % 3 = 0 := by
    intro i j k h
    have h' : b * nf i j k * b⁻¹ = 1 := by rw [h]; group
    have hconj_b : b * nf i j k * b⁻¹ = nf i j k * c⁻¹ ^ i := by
      dsimp [nf]
      calc b * (a ^ i * b ^ j * c ^ k) * b⁻¹
          = (b * a ^ i * b⁻¹) * (b * b ^ j * b⁻¹) * (b * c ^ k * b⁻¹) := by group
        _ = (a ^ i * c⁻¹ ^ i) * b ^ j * c ^ k := by
          rw [hconj_ai]
          have hb : b * b ^ j * b⁻¹ = b ^ j := by group
          have hc : b * c ^ k * b⁻¹ = c ^ k := by
            have : Commute (c ^ k) b := (hc_central b).pow_left k
            calc b * c ^ k * b⁻¹ = c ^ k * b * b⁻¹ := by rw [← this.eq]
              _ = c ^ k := by group
          rw [hb, hc]
        _ = a ^ i * (c⁻¹ ^ i * b ^ j) * c ^ k := by group
        _ = a ^ i * (b ^ j * c⁻¹ ^ i) * c ^ k := by
          have : Commute (c⁻¹ ^ i) (b ^ j) := ((hc_central b).inv_left).pow_left i |>.pow_right j
          rw [this.eq]
        _ = (a ^ i * b ^ j * c ^ k) * c⁻¹ ^ i := by
          have hcm : Commute (c⁻¹ ^ i) (c ^ k) := ((hc_central (c ^ k)).inv_left).pow_left i
          calc a ^ i * (b ^ j * c⁻¹ ^ i) * c ^ k
              = a ^ i * b ^ j * (c⁻¹ ^ i * c ^ k) := by group
            _ = a ^ i * b ^ j * (c ^ k * c⁻¹ ^ i) := by rw [hcm.eq]
            _ = (a ^ i * b ^ j * c ^ k) * c⁻¹ ^ i := by group
    rw [hconj_b] at h'
    -- nf * c^{-i} = 1 and nf = 1 so c^{-i}=1
    rw [h] at h'
    have hci : c⁻¹ ^ i = 1 := by simpa using h'
    have hci' : c ^ i = 1 := by
      have : (c ^ i)⁻¹ = 1 := by
        rw [← inv_pow]
        exact hci
      exact inv_eq_one.mp this
    have hdvd : 3 ∣ i := by
      rw [← hc_ord]
      exact orderOf_dvd_iff_pow_eq_one.mpr hci'
    exact Nat.mod_eq_zero_of_dvd hdvd
  have huniq_k : ∀ i j k : ℕ, nf i j k = 1 → i % 3 = 0 → j % 3 = 0 → k % 3 = 0 := by
    intro i j k h hi hj
    have hmod : nf i j k = nf 0 0 (k % 3) := by
      rw [hnf_mod, hi, hj]
    rw [hmod] at h
    have hck : c ^ (k % 3) = 1 := by simpa [nf] using h
    have hdvd : 3 ∣ k % 3 := by
      rw [← hc_ord]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      simpa [hc_ord] using hck
    exact Nat.eq_zero_of_dvd_of_lt hdvd (Nat.mod_lt _ (by decide))
  have hnf_eq : ∀ i j k i' j' k' : ℕ, nf i j k = nf i' j' k' →
      i % 3 = i' % 3 ∧ j % 3 = j' % 3 ∧ k % 3 = k' % 3 := by
    intro i j k i' j' k' h
    -- multiply by inverse of right side
    let ii := (3 - i' % 3) % 3
    let jj := (3 - j' % 3) % 3
    let kk := (2 * (i' % 3) * (j' % 3) + (3 - k' % 3)) % 3
    have hinv : nf i' j' k' * nf ii jj kk = 1 := by
      rw [hnf_mul, hnf_mod]
      have hi : (i' + ii) % 3 = 0 := by dsimp [ii]; omega
      have hj : (j' + jj) % 3 = 0 := by dsimp [jj]; omega
      have hk : (k' + kk + 2 * j' * ii) % 3 = 0 := by
        dsimp [ii, jj, kk]
        have hi3 : i' % 3 < 3 := Nat.mod_lt _ (by decide)
        have hj3 : j' % 3 < 3 := Nat.mod_lt _ (by decide)
        have hk3 : k' % 3 < 3 := Nat.mod_lt _ (by decide)
        interval_cases hii : i' % 3 <;> interval_cases hjj : j' % 3 <;> interval_cases hkk : k' % 3 <;>
          simp [hii, hjj, hkk] <;> omega
      rw [hi, hj, hk]
      simp [nf]
    have hprod : nf i j k * nf ii jj kk = 1 := by rw [h, hinv]
    rw [hnf_mul] at hprod
    have hj0 := huniq1 _ _ _ hprod
    have hi0 := huniq_i _ _ _ hprod
    have hk0 := huniq_k _ _ _ hprod hi0 hj0
    -- (j + jj) % 3 = 0 means j % 3 = j' % 3
    constructor
    · have : (i + ii) % 3 = 0 := hi0
      dsimp [ii] at this
      omega
    constructor
    · have : (j + jj) % 3 = 0 := hj0
      dsimp [jj] at this
      omega
    · -- k relation
      have : (k + kk + 2 * j * ii) % 3 = 0 := hk0
      dsimp [ii, jj, kk] at this
      have hi3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
      have hj3 : j % 3 < 3 := Nat.mod_lt _ (by decide)
      have hk3 : k % 3 < 3 := Nat.mod_lt _ (by decide)
      have hi3' : i' % 3 < 3 := Nat.mod_lt _ (by decide)
      have hj3' : j' % 3 < 3 := Nat.mod_lt _ (by decide)
      have hk3' : k' % 3 < 3 := Nat.mod_lt _ (by decide)
      have hij : i % 3 = i' % 3 := by
        have : (i + ii) % 3 = 0 := hi0
        dsimp [ii] at this
        omega
      have hjj : j % 3 = j' % 3 := by
        have : (j + jj) % 3 = 0 := hj0
        dsimp [jj] at this
        omega
      have htwist : (2 * j * ii) % 3 = (2 * (j' % 3) * ii) % 3 := by
        calc (2 * j * ii) % 3
            = ((2 * j) % 3 * (ii % 3)) % 3 := Nat.mul_mod _ _ _
          _ = ((2 * (j % 3)) % 3 * (ii % 3)) % 3 := by rw [Nat.mul_mod 2 j]
          _ = ((2 * (j' % 3)) % 3 * (ii % 3)) % 3 := by rw [hjj]
          _ = (2 * (j' % 3) * ii) % 3 := by
            rw [← Nat.mul_mod (2 * (j' % 3)) ii]
      have hkrel : (k % 3 + kk % 3 + (2 * (j' % 3) * ii) % 3) % 3 = 0 := by
        have hsum : (k + kk + 2 * j * ii) % 3 = (k % 3 + kk % 3 + (2 * j * ii) % 3) % 3 := by
          simp [Nat.add_mod]
        rw [hsum, htwist] at this
        exact this
      dsimp [ii, kk] at hkrel
      have hi'cases : i' % 3 = 0 ∨ i' % 3 = 1 ∨ i' % 3 = 2 := by omega
      have hj'cases : j' % 3 = 0 ∨ j' % 3 = 1 ∨ j' % 3 = 2 := by omega
      have hk'cases : k' % 3 = 0 ∨ k' % 3 = 1 ∨ k' % 3 = 2 := by omega
      have hkcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases hi'cases with hi'c | hi'c | hi'c <;>
        rcases hj'cases with hj'c | hj'c | hj'c <;>
        rcases hk'cases with hk'c | hk'c | hk'c <;>
        rcases hkcases with hkc | hkc | hkc <;>
        simp [hi'c, hj'c, hk'c, hkc] at hkrel ⊢
  
  let φ : Erdos64PrismH3H1.M → Bool × Q := fun p =>
    (p.1, nf p.2.1.val p.2.2.1.val p.2.2.2.val)
  have hφ : Function.Injective φ := by
    rintro ⟨s1, i1, j1, k1⟩ ⟨s2, i2, j2, k2⟩ h
    have hs : s1 = s2 := congrArg Prod.fst h
    have hnf : nf i1.val j1.val k1.val = nf i2.val j2.val k2.val := congrArg Prod.snd h
    obtain ⟨hi, hj, hk⟩ := hnf_eq _ _ _ _ _ _ hnf
    have hi' : i1 = i2 := Fin.ext (by
      have h1 : i1.val < 3 := i1.isLt
      have h2 : i2.val < 3 := i2.isLt
      omega)
    have hj' : j1 = j2 := Fin.ext (by
      have h1 : j1.val < 3 := j1.isLt
      have h2 : j2.val < 3 := j2.isLt
      omega)
    have hk' : k1 = k2 := Fin.ext (by
      have h1 : k1.val < 3 := k1.isLt
      have h2 : k2.val < 3 := k2.isLt
      omega)
    subst hs; subst hi'; subst hj'; subst hk'; rfl
  have ha_ne : a ≠ 1 := by
    intro h; rw [h, orderOf_one] at ha3; omega
  have hb_ne : b ≠ 1 := by
    intro h; rw [h, orderOf_one] at hb3; omega
  have hleft_a : ∀ i j k : ℕ, a * nf i j k = nf (i + 1) j k := by
    intro i j k
    dsimp [nf]
    rw [pow_succ']
    group
  have hcinv_pow : ∀ i : ℕ, c⁻¹ ^ i = c ^ (2 * i) := by
    intro i
    rw [hc_inv, ← pow_mul]
  have hleft_b : ∀ i j k : ℕ, b * nf i j k = nf i (j + 1) (k + 2 * i) := by
    intro i j k
    dsimp [nf]
    calc b * (a ^ i * b ^ j * c ^ k)
        = (b * a ^ i) * b ^ j * c ^ k := by group
      _ = (a ^ i * b * c⁻¹ ^ i) * b ^ j * c ^ k := by rw [hb_ai]
      _ = a ^ i * b ^ (j + 1) * (c⁻¹ ^ i * c ^ k) := by
        have hcbj : Commute (c⁻¹ ^ i) (b ^ j) := ((hc_central (b ^ j)).inv_left).pow_left i
        rw [pow_succ']
        calc (a ^ i * b * c⁻¹ ^ i) * b ^ j * c ^ k
            = a ^ i * b * (c⁻¹ ^ i * b ^ j) * c ^ k := by group
          _ = a ^ i * b * (b ^ j * c⁻¹ ^ i) * c ^ k := by rw [hcbj.eq]
          _ = a ^ i * (b * b ^ j) * (c⁻¹ ^ i * c ^ k) := by group
      _ = a ^ i * b ^ (j + 1) * c ^ (k + 2 * i) := by
        rw [hcinv_pow, ← pow_add]
        congr 2
        omega
  let G := SimpleGraph.fromRel (fun u v : Bool × Q =>
    (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
    (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))
  have hadj_v : ∀ g : Q, G.Adj (false, g) (true, g) := fun g =>
    ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hadj_a : ∀ g : Q, G.Adj (false, g) (false, a * g) := fun g =>
    ⟨fun h => ha_ne (by
      have := congrArg Prod.snd h
      have hg : g = a * g := congrArg Prod.snd h
      exact mul_right_cancel (hg.symm.trans (one_mul g).symm)), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hadj_b : ∀ g : Q, G.Adj (true, g) (true, b * g) := fun g =>
    ⟨fun h => hb_ne (by
      have := congrArg Prod.snd h
      have hg : g = b * g := congrArg Prod.snd h
      exact mul_right_cancel (hg.symm.trans (one_mul g).symm)), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hstep_a : ∀ i j k : ℕ, nf ((i + 1) % 3) j k = a * nf i j k := by
    intro i j k
    rw [hleft_a]
    calc nf ((i + 1) % 3) j k
        = nf (((i + 1) % 3) % 3) (j % 3) (k % 3) := hnf_mod _ _ _
      _ = nf ((i + 1) % 3) (j % 3) (k % 3) := by rw [Nat.mod_mod]
      _ = nf (i + 1) j k := (hnf_mod (i + 1) j k).symm
  have hstep_b : ∀ i j k : ℕ,
      nf i ((j + 1) % 3) ((k + 2 * i) % 3) = b * nf i j k := by
    intro i j k
    rw [hleft_b]
    calc nf i ((j + 1) % 3) ((k + 2 * i) % 3)
        = nf (i % 3) (((j + 1) % 3) % 3) (((k + 2 * i) % 3) % 3) := hnf_mod _ _ _
      _ = nf (i % 3) ((j + 1) % 3) ((k + 2 * i) % 3) := by rw [Nat.mod_mod, Nat.mod_mod]
      _ = nf i (j + 1) (k + 2 * i) := (hnf_mod i (j + 1) (k + 2 * i)).symm
  have hmod_sub : ∀ k i : ℕ, (k + 3 - i % 3) % 3 = (k + 2 * (i % 3)) % 3 := by
    intro k i
    have : i % 3 < 3 := Nat.mod_lt _ (by decide)
    interval_cases h : i % 3 <;> omega
  have hfin : ∀ x y : Fin 3, x.val = y.val → x = y := fun x y h => Fin.ext h
  have hφ_adj : ∀ u v : Erdos64PrismH3H1.M,
      Erdos64PrismH3H1.adj0 u v = true → G.Adj (φ u) (φ v) := by
    rintro ⟨s1, i1, j1, k1⟩ ⟨s2, i2, j2, k2⟩ h
    simp only [Erdos64PrismH3H1.adj0, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne,
      beq_iff_eq] at h
    rcases h with ((⟨⟨⟨hs, hi⟩, hj⟩, hk⟩ | ⟨⟨hs1, hs2⟩, hstep⟩) | ⟨⟨hs1, hs2⟩, hstep⟩)
    · have hi' : i1 = i2 := hi
      have hj' : j1 = j2 := hj
      have hk' : k1 = k2 := hk
      subst hi'; subst hj'; subst hk'
      cases s1 <;> cases s2
      · exact absurd rfl hs
      · exact hadj_v _
      · exact (hadj_v _).symm
      · exact absurd rfl hs
    · subst hs1; subst hs2
      rcases hstep with ⟨⟨hi, hj⟩, hk⟩ | ⟨⟨hi, hj⟩, hk⟩
      · have hj' : j2 = j1 := hj
        have hk' : k2 = k1 := hk
        subst hj'; subst hk'
        dsimp [φ]
        have hi' : i2.val = (i1.val + 1) % 3 := hi
        rw [hi', hstep_a]
        exact hadj_a _
      · have hj' : j2 = j1 := hj
        have hk' : k2 = k1 := hk
        subst hj'; subst hk'
        dsimp [φ]
        have hi' : i1.val = (i2.val + 1) % 3 := hi
        rw [hi', hstep_a]
        exact (hadj_a _).symm
    · subst hs1; subst hs2
      rcases hstep with ⟨⟨hj, hi⟩, hk⟩ | ⟨⟨hj, hi⟩, hk⟩
      · dsimp [φ]
        rw [show i2 = i1 from hi]
        have hjv : j2.val = (j1.val + 1) % 3 := hj
        have hkv : k2.val = (k1.val + 3 - i1.val) % 3 := hk
        have hi_lt : i1.val < 3 := i1.isLt
        have hkv' : k2.val = (k1.val + 2 * i1.val) % 3 := by
          rw [hkv]
          have := hmod_sub k1.val i1.val
          simpa [Nat.mod_eq_of_lt hi_lt] using this
        rw [hjv, hkv', hstep_b]
        exact hadj_b _
      · dsimp [φ]
        rw [show i2 = i1 from hi]
        have hjv : j1.val = (j2.val + 1) % 3 := hj
        have hkv : k1.val = (k2.val + 3 - i2.val) % 3 := hk
        have hi_lt : i2.val < 3 := i2.isLt
        have hkv' : k1.val = (k2.val + 2 * i2.val) % 3 := by
          rw [hkv]
          have := hmod_sub k2.val i2.val
          simpa [Nat.mod_eq_of_lt hi_lt] using this
        rw [hjv, hkv', show i2 = i1 from hi, hstep_b]
        exact (hadj_b _).symm
  refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, true,
    fun t => φ (Erdos64PrismH3H1.u0 t),
    fun e i => φ (Erdos64PrismH3H1.w0 e i),
    Function.surjective_id, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp Erdos64PrismH3H1.u0_inj
  · intro e
    have hs := Erdos64PrismH3H1.w0_start e
    have hidx : (![false, false, !true] e) = false := by
      fin_cases e <;> rfl
    rw [hidx]
    exact congrArg φ hs
  · intro e
    have hs := Erdos64PrismH3H1.w0_end e
    have hidx : (![true, true, true] e) = true := by
      fin_cases e <;> rfl
    rw [hidx]
    exact congrArg φ hs
  · intro e i hi
    exact hφ_adj _ _ (Erdos64PrismH3H1.w0_adj e ⟨i, hi⟩)
  · intro e i hi1 hi2 t h
    exact Erdos64PrismH3H1.w0_ne_u0 e ⟨i, hi2⟩ hi1 t (hφ h)
  · intro e i hi1 hi2 d j hj1 hj2 h
    have ⟨he, hij⟩ := Erdos64PrismH3H1.w0_inj e ⟨i, hi2⟩ hi1 d ⟨j, hj2⟩ hj1 (hφ h)
    exact ⟨he, congrArg Fin.val hij⟩
