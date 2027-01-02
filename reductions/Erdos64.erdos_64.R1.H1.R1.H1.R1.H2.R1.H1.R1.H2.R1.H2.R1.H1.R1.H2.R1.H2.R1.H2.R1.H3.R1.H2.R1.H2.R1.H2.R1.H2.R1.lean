import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Non-trivial reduction of the residual odd-order metabelian prism branch
Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.

Closes inline:
1. All six infinite families where one generator lies in the commutator subgroup and the other has
   abelianization order 7 <= m <= 17 (m in {7, 9, 11, 13, 15, 17}), via a uniform 47-vertex
   width-7 Dumbbell(16) (l = 4, theta = false) directly in Bool x Q.
2. All cyclic abelianization cases of order 13 (every nonzero k in {2..11}) together with
   C_11 (k in {5, 6}), C_9 (orderOf = 9, i.e. k in {2, 4, 5, 7}), and C_7 (k in {2, 5}), via
   explicit Theta(4) and Theta(8) embeddings in Bool x Abelianization Q.

Splits the remaining small-order residual into:
- H1: one generator in commutator Q, the other of abelianization order 3 or 5.
- H2: both generators nontrivial in abelianization Q, orders <= 11, excluding the closed cyclic pairs.
-/

namespace OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

private lemma swap_prism {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    (h : ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool)
      (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f a else f b) * u.2))).Adj (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j)) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool)
      (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j) := by
  obtain ⟨A, instG, instF, f, l, θ, U, W, hsurj, hl2, hl5, hl90, hUinj, hW0, hWl, hWadj, hWavoid, hWdisj⟩ := h
  let flip : Bool × A → Bool × A := fun u => (!u.1, u.2)
  have hflip_inj : Function.Injective flip := fun ⟨b1, x1⟩ ⟨b2, x2⟩ heq => by
    simp only [flip, Prod.mk.injEq, Bool.not_inj_iff] at heq
    exact Prod.ext heq.1 heq.2
  refine ⟨A, instG, instF, f, l, θ, fun c => flip (U c), fun e i => flip (W e i),
    hsurj, hl2, hl5, hl90, hflip_inj.comp hUinj,
    fun e => congrArg flip (hW0 e), fun e => congrArg flip (hWl e), ?_,
    fun e i hi1 hi2 c heq => hWavoid e i hi1 hi2 c (hflip_inj heq),
    fun e i hi1 hi2 d j hj1 hj2 heq => hWdisj e i hi1 hi2 d j hj1 hj2 (hflip_inj heq)⟩
  intro e i hi
  obtain ⟨hne, hrel⟩ := hWadj e i hi
  refine ⟨fun heq => hne (hflip_inj heq), ?_⟩
  rcases hrel with (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
  · right; left; exact ⟨by simp [flip, h2], by simp [flip, h1], by simpa [flip] using h3.symm⟩
  · left; right
    refine ⟨by simp [flip, h1], ?_⟩
    cases hb : (W e i).1 <;> simp [flip, hb] at h2 ⊢ <;> exact h2
  · left; left; exact ⟨by simp [flip, h2], by simp [flip, h1], by simpa [flip] using h3.symm⟩
  · right; right
    refine ⟨by simp [flip, h1], ?_⟩
    cases hb : (W e (i + 1)).1 <;> simp [flip, hb] at h2 ⊢ <;> exact h2

private lemma commutator_comm {Q : Type} [Group Q]
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    {x y : Q} (hx : x ∈ commutator Q) (hy : y ∈ commutator Q) : Commute x y := by
  have hgen : ∀ g ∈ commutator Q, ∀ u v : Q, Commute g (u * v * u⁻¹ * v⁻¹) := by
    intro g hg u v
    rw [commutator_eq_closure] at hg
    induction hg using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with ⟨s, t, rfl⟩
      exact hmet s t u v
    | one => exact Commute.one_left _
    | mul z1 z2 _ _ ih1 ih2 => exact ih1.mul_left ih2
    | inv z _ ih => exact ih.inv_left
  rw [commutator_eq_closure] at hy
  induction hy using Subgroup.closure_induction with
  | mem z hz =>
    rcases hz with ⟨u, v, rfl⟩
    exact hgen x hx u v
  | one => exact Commute.one_right _
  | mul z1 z2 _ _ ih1 ih2 => exact ih1.mul_right ih2
  | inv z _ ih => exact ih.inv_right

private lemma odd_orderOf {Q : Type} [Group Q] [Fintype Q]
    (hodd : Odd (Nat.card Q)) (x : Q) : Odd (orderOf x) := by
  have hdvd : orderOf x ∣ Nat.card Q := orderOf_dvd_natCard x
  exact hodd.of_dvd_nat hdvd

private lemma odd_orderOf_quot {Q : Type} [Group Q] [Fintype Q]
    (hodd : Odd (Nat.card Q)) (x : Q) :
    Odd (orderOf (QuotientGroup.mk' (commutator Q) x)) := by
  have hdvd1 : orderOf (QuotientGroup.mk' (commutator Q) x) ∣ orderOf x :=
    orderOf_map_dvd (QuotientGroup.mk' (commutator Q)) x
  exact (odd_orderOf hodd x).of_dvd_nat hdvd1

private lemma build_base_c16 {Q : Type} [Group Q] [Fintype Q] (a b : Q)
    (hodd : Odd (Nat.card Q)) (hnc : ¬ Commute a b)
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    (ha7 : 7 ≤ orderOf (QuotientGroup.mk' (commutator Q) a))
    (hb1 : QuotientGroup.mk' (commutator Q) b = 1) :
    ∃ (c0 : Fin 17 → Bool × Q) (c0r : Fin 17 → ℕ),
      c0 0 = (false, 1) ∧ c0 ⟨15, by decide⟩ = (false, a) ∧ c0 ⟨16, by decide⟩ = (false, 1) ∧
      (∀ i : Fin 17, c0r i ≤ 1) ∧
      (∀ i : Fin 17, QuotientGroup.mk' (commutator Q) (c0 i).2 = (QuotientGroup.mk' (commutator Q) a) ^ (c0r i)) ∧
      (∀ i : Fin 16, (SimpleGraph.fromRel (fun u v : Bool × Q =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (c0 i.castSucc) (c0 i.succ)) ∧
      (∀ i j : Fin 16, c0 i.castSucc = c0 j.castSucc → i = j) := by
  let q := QuotientGroup.mk' (commutator Q)
  have hb_mem : b ∈ commutator Q := (QuotientGroup.eq_one_iff b).mp hb1
  have haib_mem : a⁻¹ * b * a ∈ commutator Q := by
    rw [← QuotientGroup.eq_one_iff]
    change q (a⁻¹ * b * a) = 1
    simp [q, map_mul, map_inv, hb1]
  have hcomm_b_c : Commute b (a⁻¹ * b * a) := commutator_comm hmet hb_mem haib_mem
  have hb_ne1 : b ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_right a)
  have ha_ne1 : a ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_left b)
  have hab_ne_inv : a * b * a⁻¹ ≠ b⁻¹ := by
    intro h
    have hsq : a ^ 2 * b * (a ^ 2)⁻¹ = b := by
      calc a ^ 2 * b * (a ^ 2)⁻¹
          = a * (a * b * a⁻¹) * a⁻¹ := by simp only [sq, mul_inv_rev, mul_assoc]
        _ = a * b⁻¹ * a⁻¹ := by rw [h]
        _ = (a * b * a⁻¹)⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
        _ = (b⁻¹)⁻¹ := by rw [h]
        _ = b := inv_inv b
    have hcomm_sq : Commute (a ^ 2) b := by
      change a ^ 2 * b = b * a ^ 2
      calc a ^ 2 * b = (a ^ 2 * b * (a ^ 2)⁻¹) * a ^ 2 := by simp only [inv_mul_cancel_right]
        _ = b * a ^ 2 := by rw [hsq]
    obtain ⟨k, hk⟩ := odd_orderOf hodd a
    have ha_pow : (a ^ 2) ^ (k + 1) = a := by
      rw [← pow_mul, show 2 * (k + 1) = orderOf a + 1 by omega, pow_succ', pow_orderOf_eq_one, mul_one]
    exact hnc (ha_pow ▸ hcomm_sq.pow_left (k + 1))
  have hc_ne1 : a⁻¹ * b * a ≠ 1 := fun h => hb_ne1 (by
    calc b = a * (a⁻¹ * b * a) * a⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
      _ = a * 1 * a⁻¹ := by rw [h]
      _ = 1 := by simp)
  have hc_ne_b : a⁻¹ * b * a ≠ b := fun h => hnc (by
    change a * b = b * a
    calc a * b = a * (a⁻¹ * b * a) := by rw [h]
      _ = b * a := by simp only [mul_assoc, mul_inv_cancel_left])
  have hcb_ne1 : a⁻¹ * b * a * b ≠ 1 := fun h => hab_ne_inv (by
    have h1 : a⁻¹ * b * a = b⁻¹ := eq_inv_of_mul_eq_one_left h
    calc a * b * a⁻¹ = (a * b⁻¹ * a⁻¹)⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = (a * (a⁻¹ * b * a) * a⁻¹)⁻¹ := by rw [h1]
      _ = b⁻¹ := by simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one])
  have hbd_ne1 : b * (a * b * a⁻¹) ≠ 1 := fun h => hab_ne_inv (eq_inv_of_mul_eq_one_right h)
  let c0 : Fin 17 → Bool × Q := ![
    (false, 1), (true, 1), (true, b), (false, b),
    (false, a * b), (true, a * b), (true, b * (a * b)), (false, b * (a * b)),
    (false, a⁻¹ * (b * (a * b))), (true, a⁻¹ * (b * (a * b))), (true, a⁻¹ * b * a), (false, a⁻¹ * b * a),
    (false, b * a), (true, b * a), (true, a), (false, a), (false, 1)
  ]
  let c0r : Fin 17 → ℕ := ![0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0]
  have hc0_q : ∀ i : Fin 17, q (c0 i).2 = (q a) ^ (c0r i) := by
    intro i; fin_cases i <;> simp [c0, c0r, q, map_mul, map_inv, hb1]
  have hqa_inj : ∀ i j : ℕ, i < 7 → j < 7 → (q a) ^ i = (q a) ^ j → i = j := fun i j hi hj h =>
    pow_injOn_Iio_orderOf (lt_of_lt_of_le hi ha7) (lt_of_lt_of_le hj ha7) h
  have hc0_adj : ∀ i : Fin 16, (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (c0 i.castSucc) (c0 i.succ) := by
    intro i
    fin_cases i
    · refine ⟨by simp [c0], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => hb_ne1 (by simpa [c0] using (congrArg Prod.snd h).symm),
        Or.inl (Or.inr ⟨rfl, by simp [c0]⟩)⟩
    · refine ⟨by simp [c0], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => ha_ne1 (by simpa [c0] using (congrArg Prod.snd h)),
        Or.inl (Or.inr ⟨rfl, by simp [c0]⟩)⟩
    · refine ⟨by simp [c0], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => hb_ne1 (by simpa [c0] using (congrArg Prod.snd h)),
        Or.inl (Or.inr ⟨rfl, by simp [c0]⟩)⟩
    · refine ⟨by simp [c0], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => ha_ne1 (by
        have h' : b * (a * b) = a⁻¹ * (b * (a * b)) := congrArg Prod.snd h
        have h1 : a * (b * (a * b)) = 1 * (b * (a * b)) := by
          calc a * (b * (a * b)) = a * (a⁻¹ * (b * (a * b))) := by rw [← h']
            _ = b * (a * b) := mul_inv_cancel_left a _
            _ = 1 * (b * (a * b)) := (one_mul _).symm
        exact mul_right_cancel h1),
        Or.inr (Or.inr ⟨rfl, by dsimp [c0]; exact (mul_inv_cancel_left a _).symm⟩)⟩
    · refine ⟨by simp [c0], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · have hstep : b * (a⁻¹ * b * a) = a⁻¹ * (b * (a * b)) := by
        calc b * (a⁻¹ * b * a) = (a⁻¹ * b * a) * b := hcomm_b_c.eq
          _ = a⁻¹ * (b * (a * b)) := by simp only [mul_assoc]
      refine ⟨fun h => hb_ne1 (by
        have h' : a⁻¹ * (b * (a * b)) = a⁻¹ * b * a := congrArg Prod.snd h
        have h1 : b * (a⁻¹ * b * a) = 1 * (a⁻¹ * b * a) := by rw [hstep, h', one_mul]
        exact mul_right_cancel h1),
        Or.inr (Or.inr ⟨rfl, by dsimp [c0]; exact hstep.symm⟩)⟩
    · refine ⟨by simp [c0], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => ha_ne1 (by
        have h' : a⁻¹ * b * a = b * a := congrArg Prod.snd h
        have h1 : a * (b * a) = 1 * (b * a) := by
          calc a * (b * a) = a * (a⁻¹ * b * a) := by rw [← h']
            _ = b * a := by simp only [mul_assoc, mul_inv_cancel_left]
            _ = 1 * (b * a) := (one_mul _).symm
        exact mul_right_cancel h1),
        Or.inl (Or.inr ⟨rfl, by dsimp [c0]; simp only [mul_assoc, mul_inv_cancel_left]⟩)⟩
    · refine ⟨by simp [c0], Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => hb_ne1 (by
        have h' : b * a = 1 * a := (congrArg Prod.snd h).trans (one_mul a).symm
        exact mul_right_cancel h'),
        Or.inr (Or.inr ⟨rfl, by simp [c0]⟩)⟩
    · refine ⟨by simp [c0], Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
    · refine ⟨fun h => ha_ne1 (by simpa [c0] using congrArg Prod.snd h),
        Or.inr (Or.inr ⟨rfl, by simp [c0]⟩)⟩
  have h4a : Function.Injective (![(1 : Q), b, a⁻¹ * (b * (a * b)), a⁻¹ * b * a] : Fin 4 → Q) := by
    have heq_cb : a⁻¹ * (b * (a * b)) = a⁻¹ * b * a * b := by simp only [mul_assoc]
    intro x y hxy
    fin_cases x <;> fin_cases y <;> dsimp at hxy
    · rfl
    · exact (hb_ne1 hxy.symm).elim
    · exact (hcb_ne1 (heq_cb ▸ hxy.symm)).elim
    · exact (hc_ne1 hxy.symm).elim
    · exact (hb_ne1 hxy).elim
    · rfl
    · rw [heq_cb] at hxy; exact (hc_ne1 (mul_right_cancel (hxy.symm.trans (one_mul b).symm))).elim
    · exact (hc_ne_b hxy.symm).elim
    · exact (hcb_ne1 (heq_cb ▸ hxy)).elim
    · rw [heq_cb] at hxy; exact (hc_ne1 (mul_right_cancel (hxy.trans (one_mul b).symm))).elim
    · rfl
    · rw [heq_cb] at hxy; exact (hb_ne1 (mul_left_cancel (hxy.trans (mul_one _).symm))).elim
    · exact (hc_ne1 hxy).elim
    · exact (hc_ne_b hxy).elim
    · rw [heq_cb] at hxy; exact (hb_ne1 (mul_left_cancel (hxy.symm.trans (mul_one _).symm))).elim
    · rfl
  have h4b : Function.Injective (![a * b, b * (a * b), b * a, a] : Fin 4 → Q) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;> dsimp at hxy
    · rfl
    · exact (hb_ne1 (mul_right_cancel (hxy.symm.trans (one_mul _).symm))).elim
    · exact (hnc hxy).elim
    · exact (hb_ne1 (mul_left_cancel (hxy.trans (mul_one a).symm))).elim
    · exact (hb_ne1 (mul_right_cancel (hxy.trans (one_mul _).symm))).elim
    · rfl
    · exact (hb_ne1 (mul_left_cancel ((mul_left_cancel hxy).trans (mul_one a).symm))).elim
    · have h1 : b * (a * b * a⁻¹) = 1 := by
        calc b * (a * b * a⁻¹) = (b * (a * b)) * a⁻¹ := by simp only [mul_assoc]
          _ = a * a⁻¹ := by rw [hxy]
          _ = 1 := mul_inv_cancel a
      exact (hbd_ne1 h1).elim
    · exact (hnc hxy.symm).elim
    · exact (hb_ne1 (mul_left_cancel ((mul_left_cancel hxy.symm).trans (mul_one a).symm))).elim
    · rfl
    · exact (hb_ne1 (mul_right_cancel (hxy.trans (one_mul a).symm))).elim
    · exact (hb_ne1 (mul_left_cancel (hxy.symm.trans (mul_one a).symm))).elim
    · have h1 : b * (a * b * a⁻¹) = 1 := by
        calc b * (a * b * a⁻¹) = (b * (a * b)) * a⁻¹ := by simp only [mul_assoc]
          _ = a * a⁻¹ := by rw [← hxy]
          _ = 1 := mul_inv_cancel a
      exact (hbd_ne1 h1).elim
    · exact (hb_ne1 (mul_right_cancel (hxy.symm.trans (one_mul a).symm))).elim
    · rfl
  let c0slot : Fin 16 → Fin 4 := ![0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 3, 3, 2, 2, 3, 3]
  have hc0_val : ∀ i : Fin 16,
      (c0 i.castSucc).2 = if c0r i.castSucc = 0
        then (![(1 : Q), b, a⁻¹ * (b * (a * b)), a⁻¹ * b * a] : Fin 4 → Q) (c0slot i)
        else (![a * b, b * (a * b), b * a, a] : Fin 4 → Q) (c0slot i) := by
    intro i; fin_cases i <;> rfl
  have hc0_key_inj : ∀ i j : Fin 16,
      (c0 i.castSucc).1 = (c0 j.castSucc).1 → c0r i.castSucc = c0r j.castSucc → c0slot i = c0slot j → i = j := by
    have hk : ∀ i j : Fin 16,
        (![false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false] : Fin 16 → Bool) i =
        (![false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false] : Fin 16 → Bool) j →
        (![0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1] : Fin 16 → ℕ) i =
        (![0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1] : Fin 16 → ℕ) j →
        c0slot i = c0slot j → i = j := by decide
    intro i j h1 h2 h3
    apply hk i j _ _ h3
    · have hf : ∀ k : Fin 16, (c0 k.castSucc).1 =
        (![false,true,true,false,false,true,true,false,false,true,true,false,false,true,true,false] : Fin 16 → Bool) k := by
        intro k; fin_cases k <;> rfl
      rw [← hf i, ← hf j]; exact h1
    · have hr : ∀ k : Fin 16, c0r k.castSucc =
        (![0,0,0,0,1,1,1,1,0,0,0,0,1,1,1,1] : Fin 16 → ℕ) k := by
        intro k; fin_cases k <;> rfl
      rw [← hr i, ← hr j]; exact h2
  have hc0_inj : ∀ i j : Fin 16, c0 i.castSucc = c0 j.castSucc → i = j := by
    intro i j hij
    have hlay := congrArg Prod.fst hij
    have hval := congrArg Prod.snd hij
    have hqeq : (q a) ^ (c0r i.castSucc) = (q a) ^ (c0r j.castSucc) := by
      rw [← hc0_q i.castSucc, ← hc0_q j.castSucc, hval]
    have hreq : c0r i.castSucc = c0r j.castSucc :=
      hqa_inj _ _ (by fin_cases i <;> decide) (by fin_cases j <;> decide) hqeq
    have hslot : c0slot i = c0slot j := by
      rw [hc0_val i, hc0_val j, hreq] at hval
      split_ifs at hval
      · exact h4a hval
      · exact h4b hval
    exact hc0_key_inj i j hlay hreq hslot
  exact ⟨c0, c0r, rfl, rfl, rfl, fun i => by fin_cases i <;> decide, hc0_q, hc0_adj, hc0_inj⟩

private lemma solve_family2_ge7 {Q : Type} [Group Q] [Fintype Q] (a b : Q)
    (hodd : Odd (Nat.card Q)) (hnc : ¬ Commute a b)
    (hmet : ∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹))
    (ha7 : 7 ≤ orderOf (QuotientGroup.mk' (commutator Q) a))
    (hb1 : QuotientGroup.mk' (commutator Q) b = 1) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool)
      (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j) := by
  let q := QuotientGroup.mk' (commutator Q)
  obtain ⟨c0, c0r, hc0_0, hc0_15, hc0_16, hc0r_le1, hc0_q, hc0_adj, hc0_inj⟩ :=
    build_base_c16 a b hodd hnc hmet ha7 hb1
  have hb_ne1 : b ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_right a)
  have ha_ne1 : a ≠ 1 := fun h => hnc (by rw [h]; exact Commute.one_left b)
  have hb2_ne1 : b ^ 2 ≠ 1 := by
    intro h
    have hdvd : orderOf b ∣ 2 := orderOf_dvd_of_pow_eq_one h
    have hbo : Odd (orderOf b) := odd_orderOf hodd b
    have h1 : orderOf b = 1 := by
      rcases hbo with ⟨k, hk⟩
      have hle : orderOf b ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact hb_ne1 (orderOf_eq_one_iff.mp h1)
  have hqa_inj : ∀ i j : ℕ, i < 7 → j < 7 → (q a) ^ i = (q a) ^ j → i = j := fun i j hi hj h =>
    pow_injOn_Iio_orderOf (lt_of_lt_of_le hi ha7) (lt_of_lt_of_le hj ha7) h
  let x2 : Q := a ^ 2
  let x3 : Q := a * (b ^ 2 * x2)
  let x4 : Q := a * (b ^ 2 * x3)
  let g1 : Q := a * (b ^ 2 * x4)
  have hqx2 : q x2 = (q a) ^ 2 := by simp [x2, q, map_pow]
  have hqx3 : q x3 = (q a) ^ 3 := by
    calc q x3 = q a * (q b ^ 2 * q x2) := by simp [x3, q, map_mul, map_pow]
      _ = q a * q a ^ 2 := by rw [hb1, one_pow, one_mul, hqx2]
      _ = q a ^ 3 := (pow_succ' (q a) 2).symm
  have hqx4 : q x4 = (q a) ^ 4 := by
    calc q x4 = q a * (q b ^ 2 * q x3) := by simp [x4, q, map_mul, map_pow]
      _ = q a * q a ^ 3 := by rw [hb1, one_pow, one_mul, hqx3]
      _ = q a ^ 4 := (pow_succ' (q a) 3).symm
  have hqg1 : q g1 = (q a) ^ 5 := by
    calc q g1 = q a * (q b ^ 2 * q x4) := by simp [g1, q, map_mul, map_pow]
      _ = q a * q a ^ 4 := by rw [hb1, one_pow, one_mul, hqx4]
      _ = q a ^ 5 := (pow_succ' (q a) 4).symm
  let w0 : Fin 17 → Bool × Q := ![
    (false, a),
    (false, x2), (true, x2), (true, b * x2), (true, b ^ 2 * x2), (false, b ^ 2 * x2),
    (false, x3), (true, x3), (true, b * x3), (true, b ^ 2 * x3), (false, b ^ 2 * x3),
    (false, x4), (true, x4), (true, b * x4), (true, b ^ 2 * x4), (false, b ^ 2 * x4),
    (false, g1)
  ]
  let w0r : Fin 17 → ℕ := ![1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5]
  have hw0_q : ∀ i : Fin 17, q (w0 i).2 = (q a) ^ (w0r i) := by
    intro i
    fin_cases i <;> simp [w0, w0r, hqx2, hqx3, hqx4, hqg1, q, map_mul, map_pow, hb1]
  have hadj_a : ∀ z : Q, (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (false, z) (false, a * z) := fun z =>
    ⟨fun h => ha_ne1 (mul_right_cancel ((congrArg Prod.snd h).symm.trans (one_mul z).symm)),
     Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hadj_b : ∀ z : Q, (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (true, z) (true, b * z) := fun z =>
    ⟨fun h => hb_ne1 (mul_right_cancel ((congrArg Prod.snd h).symm.trans (one_mul z).symm)),
     Or.inl (Or.inr ⟨rfl, rfl⟩)⟩
  have hadj_ft : ∀ z : Q, (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (false, z) (true, z) := fun z =>
    ⟨by simp, Or.inl (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hadj_tf : ∀ z : Q, (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (true, z) (false, z) := fun z =>
    ⟨by simp, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  have hw0_adj : ∀ i : Fin 16, (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (w0 i.castSucc) (w0 i.succ) := by
    intro i
    fin_cases i
    · change (SimpleGraph.fromRel _).Adj (false, a) (false, a ^ 2)
      rw [sq]; exact hadj_a a
    · exact hadj_ft x2
    · exact hadj_b x2
    · change (SimpleGraph.fromRel _).Adj (true, b * x2) (true, b ^ 2 * x2)
      rw [sq, mul_assoc]; exact hadj_b (b * x2)
    · exact hadj_tf (b ^ 2 * x2)
    · exact hadj_a (b ^ 2 * x2)
    · exact hadj_ft x3
    · exact hadj_b x3
    · change (SimpleGraph.fromRel _).Adj (true, b * x3) (true, b ^ 2 * x3)
      rw [sq, mul_assoc]; exact hadj_b (b * x3)
    · exact hadj_tf (b ^ 2 * x3)
    · exact hadj_a (b ^ 2 * x3)
    · exact hadj_ft x4
    · exact hadj_b x4
    · change (SimpleGraph.fromRel _).Adj (true, b * x4) (true, b ^ 2 * x4)
      rw [sq, mul_assoc]; exact hadj_b (b * x4)
    · exact hadj_tf (b ^ 2 * x4)
    · exact hadj_a (b ^ 2 * x4)
  let w0slot : Fin 17 → Fin 3 := ![0, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 0, 0, 1, 2, 2, 0]
  have hw0_val : ∀ i : Fin 17,
      (w0 i).2 = b ^ (w0slot i).val *
        (if w0r i = 1 then a else if w0r i = 2 then x2 else if w0r i = 3 then x3 else if w0r i = 4 then x4 else g1) := by
    intro i; fin_cases i <;> simp [w0, w0r, w0slot]
  have h3b_inj : ∀ s t : Fin 3, b ^ s.val = b ^ t.val → s = t := by
    intro s t hst
    fin_cases s <;> fin_cases t
    · rfl
    · exact (hb_ne1 (by simpa using hst.symm)).elim
    · exact (hb2_ne1 (by simpa using hst.symm)).elim
    · exact (hb_ne1 (by simpa using hst)).elim
    · rfl
    · exact (hb_ne1 (mul_left_cancel ((by simpa [sq] using hst.symm : b * b = b).trans (mul_one b).symm))).elim
    · exact (hb2_ne1 (by simpa using hst)).elim
    · exact (hb_ne1 (mul_left_cancel ((by simpa [sq] using hst : b * b = b).trans (mul_one b).symm))).elim
    · rfl
  have hw0_key_inj : ∀ i j : Fin 17,
      (w0 i).1 = (w0 j).1 → w0r i = w0r j → w0slot i = w0slot j → i = j := by
    have hk : ∀ i j : Fin 17,
        (![false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false] : Fin 17 → Bool) i =
        (![false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false] : Fin 17 → Bool) j →
        w0r i = w0r j → w0slot i = w0slot j → i = j := by decide
    intro i j h1 h2 h3
    apply hk i j _ h2 h3
    have hf : ∀ k : Fin 17, (w0 k).1 =
      (![false,false,true,true,true,false,false,true,true,true,false,false,true,true,true,false,false] : Fin 17 → Bool) k := by
      intro k; fin_cases k <;> rfl
    rw [← hf i, ← hf j]; exact h1
  have hw0_inj : ∀ i j : Fin 17, w0 i = w0 j → i = j := by
    intro i j hij
    have hlay := congrArg Prod.fst hij
    have hval := congrArg Prod.snd hij
    have hqeq : (q a) ^ (w0r i) = (q a) ^ (w0r j) := by rw [← hw0_q i, ← hw0_q j, hval]
    have hreq : w0r i = w0r j :=
      hqa_inj _ _ (by fin_cases i <;> decide) (by fin_cases j <;> decide) hqeq
    rw [hw0_val i, hw0_val j, hreq] at hval
    have hslot : w0slot i = w0slot j := h3b_inj _ _ (mul_right_cancel hval)
    exact hw0_key_inj i j hlay hreq hslot
  let U : Bool → Bool × Q := fun c => if c then (false, g1) else (false, a)
  let W : Fin 3 → ℕ → Bool × Q := fun e i =>
    match e with
    | ⟨0, _⟩ => if h : i < 17 then w0 ⟨i, h⟩ else (false, g1)
    | ⟨1, _⟩ => if i = 0 ∨ i = 16 then (false, a) else c0 ⟨(i + 15) % 16, by omega⟩
    | ⟨2, _⟩ => if h : i < 17 then ((c0 ⟨i, h⟩).1, (c0 ⟨i, h⟩).2 * g1) else (false, g1)
  have hw0r_mid : ∀ i : Fin 17, 0 < i.val → i.val < 16 → 2 ≤ w0r i ∧ w0r i ≤ 4 := by decide
  have hcoset : ∀ e i, 0 < i → i < 16 →
      (e = 0 → ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ q (W e i).2 = (q a) ^ r) ∧
      (e = 1 → ∃ r, r ≤ 1 ∧ q (W e i).2 = (q a) ^ r) ∧
      (e = 2 → ∃ r, 5 ≤ r ∧ r ≤ 6 ∧ q (W e i).2 = (q a) ^ r) := by
    intro e i hi1 hi2
    refine ⟨fun he => ?_, fun he => ?_, fun he => ?_⟩
    · subst he
      have hmid := hw0r_mid ⟨i, by omega⟩ hi1 hi2
      exact ⟨w0r ⟨i, by omega⟩, hmid.1, hmid.2,
        by simp only [W, show i < 17 by omega, ↓reduceDIte]; exact hw0_q ⟨i, by omega⟩⟩
    · subst he
      have hne016 : ¬ (i = 0 ∨ i = 16) := by omega
      exact ⟨c0r ⟨(i + 15) % 16, by omega⟩, hc0r_le1 _,
        by simp only [W, hne016, ↓reduceIte]; exact hc0_q ⟨(i + 15) % 16, by omega⟩⟩
    · subst he
      refine ⟨c0r ⟨i, by omega⟩ + 5, by omega, by have := hc0r_le1 ⟨i, by omega⟩; omega, ?_⟩
      simp only [W, show i < 17 by omega, ↓reduceDIte]
      rw [map_mul, hc0_q ⟨i, by omega⟩, hqg1, ← pow_add]
  refine ⟨Q, inferInstance, inferInstance, MonoidHom.id Q, 4, false, U, W,
    Function.surjective_id, by decide, by decide, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 heq
    cases c1 <;> cases c2
    · rfl
    · exfalso
      have hval := congrArg Prod.snd heq
      simp only [U, Bool.false_eq_true, ↓reduceIte] at hval
      have hqeq : (q a) ^ 1 = (q a) ^ 5 := by simpa [hqg1] using congrArg q hval
      exact absurd (hqa_inj 1 5 (by decide) (by decide) hqeq) (by decide)
    · exfalso
      have hval := congrArg Prod.snd heq
      simp only [U, Bool.false_eq_true, ↓reduceIte] at hval
      have hqeq : (q a) ^ 5 = (q a) ^ 1 := by simpa [hqg1] using congrArg q hval
      exact absurd (hqa_inj 5 1 (by decide) (by decide) hqeq) (by decide)
    · rfl
  · intro e; fin_cases e <;> simp [W, U, w0, hc0_0]
  · intro e; fin_cases e
    · simp [W, U, w0]
    · simp [W, U]
    · change W 2 16 = U true
      simp only [W, U, show 16 < 17 by decide, ↓reduceDIte, ↓reduceIte]
      rw [hc0_16]; simp
  · intro e i hi
    have hi16 : i < 16 := hi
    change (SimpleGraph.fromRel (fun u v : Bool × Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj (W e i) (W e (i + 1))
    fin_cases e
    · simp only [W, show i < 17 by omega, show i + 1 < 17 by omega, ↓reduceDIte]
      exact hw0_adj ⟨i, hi16⟩
    · by_cases h0 : i = 0
      · subst h0
        have hw00 : W 1 0 = c0 (Fin.castSucc ⟨15, by decide⟩) := by simp only [W, true_or, ↓reduceIte]; exact hc0_15.symm
        have hw01 : W 1 1 = c0 (Fin.succ ⟨15, by decide⟩) := by
          simp only [W, show ¬ (1 = 0 ∨ 1 = 16) by decide, ↓reduceIte]
          change c0 0 = c0 ⟨16, by decide⟩
          rw [hc0_0, hc0_16]
        rw [hw00, hw01]
        exact hc0_adj ⟨15, by decide⟩
      · by_cases h15 : i = 15
        · subst h15
          have hw15 : W 1 15 = c0 (Fin.castSucc ⟨14, by decide⟩) := by
            simp only [W, show ¬ (15 = 0 ∨ 15 = 16) by decide, ↓reduceIte]; rfl
          have hw16 : W 1 16 = c0 (Fin.succ ⟨14, by decide⟩) := by
            simp only [W, or_true, ↓reduceIte]; exact hc0_15.symm
          rw [hw15, hw16]
          exact hc0_adj ⟨14, by decide⟩
        · have hne1 : ¬ (i = 0 ∨ i = 16) := by omega
          have hne2 : ¬ (i + 1 = 0 ∨ i + 1 = 16) := by omega
          simp only [W, hne1, hne2, ↓reduceIte]
          have hmod1 : (i + 15) % 16 = i - 1 := by omega
          have hmod2 : (i + 1 + 15) % 16 = i := by omega
          have hstep := hc0_adj ⟨i - 1, by omega⟩
          convert hstep using 2 <;> apply Fin.ext <;> simp [hmod1, hmod2]; omega
    · simp only [W, show i < 17 by omega, show i + 1 < 17 by omega, ↓reduceDIte]
      change (SimpleGraph.fromRel (fun u v : Bool × Q =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then b else a) * u.2))).Adj
        ((c0 (Fin.castSucc ⟨i, hi16⟩)).1, (c0 (Fin.castSucc ⟨i, hi16⟩)).2 * g1)
        ((c0 (Fin.succ ⟨i, hi16⟩)).1, (c0 (Fin.succ ⟨i, hi16⟩)).2 * g1)
      obtain ⟨hne, hrel⟩ := hc0_adj ⟨i, hi16⟩
      refine ⟨fun heq => hne (by
        have h1 := congrArg Prod.fst heq
        have h2 := mul_right_cancel (congrArg Prod.snd heq)
        exact Prod.ext h1 h2), ?_⟩
      rcases hrel with (⟨h1, h2, h3⟩ | ⟨h1, h2⟩) | (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨h1, h2, congrArg (· * g1) h3⟩)
      · exact Or.inl (Or.inr ⟨h1, by rw [h2, mul_assoc]⟩)
      · exact Or.inr (Or.inl ⟨h1, h2, congrArg (· * g1) h3⟩)
      · exact Or.inr (Or.inr ⟨h1, by rw [h2, mul_assoc]⟩)
  · intro e i hi1 hi2 c heq
    have hi16 : i < 16 := hi2
    fin_cases e
    · obtain ⟨r, hr2, hr4, hqr⟩ := (hcoset 0 i hi1 hi16).1 rfl
      cases c
      · have hqeq : (q a) ^ r = (q a) ^ 1 := by
          rw [← hqr, congrArg (fun u => q u.2) heq]; simp [U]
        have := hqa_inj r 1 (by omega) (by decide) hqeq; omega
      · have hqeq : (q a) ^ r = (q a) ^ 5 := by
          rw [← hqr, congrArg (fun u => q u.2) heq]; simp [U, hqg1]
        have := hqa_inj r 5 (by omega) (by decide) hqeq; omega
    · cases c
      · have hne016 : ¬ (i = 0 ∨ i = 16) := by omega
        simp only [W, U, hne016, ↓reduceIte, Bool.false_eq_true] at heq
        have h15 : c0 (Fin.castSucc ⟨(i + 15) % 16, by omega⟩) = c0 (Fin.castSucc ⟨15, by decide⟩) :=
          heq.trans hc0_15.symm
        have heqi := hc0_inj ⟨(i + 15) % 16, by omega⟩ ⟨15, by decide⟩ h15
        have : (i + 15) % 16 = 15 := congrArg Fin.val heqi
        omega
      · obtain ⟨r, hr1, hqr⟩ := (hcoset 1 i hi1 hi16).2.1 rfl
        have hqeq : (q a) ^ r = (q a) ^ 5 := by
          rw [← hqr, congrArg (fun u => q u.2) heq]; simp [U, hqg1]
        have := hqa_inj r 5 (by omega) (by decide) hqeq; omega
    · cases c
      · obtain ⟨r, hr5, hr6, hqr⟩ := (hcoset 2 i hi1 hi16).2.2 rfl
        have hqeq : (q a) ^ r = (q a) ^ 1 := by
          rw [← hqr, congrArg (fun u => q u.2) heq]; simp [U]
        have := hqa_inj r 1 (by omega) (by decide) hqeq; omega
      · simp only [W, U, show i < 17 by omega, ↓reduceDIte, ↓reduceIte] at heq
        have h1 : (c0 (Fin.castSucc ⟨i, hi16⟩)).1 = false := congrArg Prod.fst heq
        have h2 : (c0 (Fin.castSucc ⟨i, hi16⟩)).2 = 1 :=
          mul_right_cancel ((congrArg Prod.snd heq).trans (one_mul g1).symm)
        have h0eq : c0 (Fin.castSucc ⟨i, hi16⟩) = c0 (0 : Fin 16).castSucc := by
          rw [Fin.castSucc_zero, hc0_0]; exact Prod.ext h1 h2
        have heqi := hc0_inj ⟨i, hi16⟩ 0 h0eq
        have : i = 0 := congrArg Fin.val heqi
        omega
  · intro e i hi1 hi2 d j hj1 hj2 heq
    have hi16 : i < 16 := hi2
    have hj16 : j < 16 := hj2
    by_cases hed : e = d
    · subst hed
      refine ⟨rfl, ?_⟩
      fin_cases e
      · simp only [W, show i < 17 by omega, show j < 17 by omega, ↓reduceDIte] at heq
        exact congrArg Fin.val (hw0_inj ⟨i, by omega⟩ ⟨j, by omega⟩ heq)
      · have hne1 : ¬ (i = 0 ∨ i = 16) := by omega
        have hne2 : ¬ (j = 0 ∨ j = 16) := by omega
        simp only [W, hne1, hne2, ↓reduceIte] at heq
        have hfin := hc0_inj ⟨(i + 15) % 16, by omega⟩ ⟨(j + 15) % 16, by omega⟩ heq
        have hmod : (i + 15) % 16 = (j + 15) % 16 := congrArg Fin.val hfin
        omega
      · simp only [W, show i < 17 by omega, show j < 17 by omega, ↓reduceDIte] at heq
        have h1 := congrArg Prod.fst heq
        have h2 := mul_right_cancel (congrArg Prod.snd heq)
        have hfin := hc0_inj ⟨i, hi16⟩ ⟨j, hj16⟩ (Prod.ext h1 h2)
        exact congrArg Fin.val hfin
    · exfalso
      have hqeq : q (W e i).2 = q (W d j).2 := congrArg (fun u => q u.2) heq
      fin_cases e <;> fin_cases d
      · exact hed rfl
      · obtain ⟨r1, h1a, h1b, hq1⟩ := (hcoset 0 i hi1 hi16).1 rfl
        obtain ⟨r2, h2b, hq2⟩ := (hcoset 1 j hj1 hj16).2.1 rfl
        rw [hq1, hq2] at hqeq; have := hqa_inj r1 r2 (by omega) (by omega) hqeq; omega
      · obtain ⟨r1, h1a, h1b, hq1⟩ := (hcoset 0 i hi1 hi16).1 rfl
        obtain ⟨r2, h2a, h2b, hq2⟩ := (hcoset 2 j hj1 hj16).2.2 rfl
        rw [hq1, hq2] at hqeq; have := hqa_inj r1 r2 (by omega) (by omega) hqeq; omega
      · obtain ⟨r1, h1b, hq1⟩ := (hcoset 1 i hi1 hi16).2.1 rfl
        obtain ⟨r2, h2a, h2b, hq2⟩ := (hcoset 0 j hj1 hj16).1 rfl
        rw [hq1, hq2] at hqeq; have := hqa_inj r1 r2 (by omega) (by omega) hqeq; omega
      · exact hed rfl
      · obtain ⟨r1, h1b, hq1⟩ := (hcoset 1 i hi1 hi16).2.1 rfl
        obtain ⟨r2, h2a, h2b, hq2⟩ := (hcoset 2 j hj1 hj16).2.2 rfl
        rw [hq1, hq2] at hqeq; have := hqa_inj r1 r2 (by omega) (by omega) hqeq; omega
      · obtain ⟨r1, h1a, h1b, hq1⟩ := (hcoset 2 i hi1 hi16).2.2 rfl
        obtain ⟨r2, h2a, h2b, hq2⟩ := (hcoset 0 j hj1 hj16).1 rfl
        rw [hq1, hq2] at hqeq; have := hqa_inj r1 r2 (by omega) (by omega) hqeq; omega
      · obtain ⟨r1, h1a, h1b, hq1⟩ := (hcoset 2 i hi1 hi16).2.2 rfl
        obtain ⟨r2, h2b, hq2⟩ := (hcoset 1 j hj1 hj16).2.1 rfl
        rw [hq1, hq2] at hqeq; have := hqa_inj r1 r2 (by omega) (by omega) hqeq; omega
      · exact hed rfl

private lemma lift_cyclic_theta {Q : Type} [Group Q] [Fintype Q] {a b : Q}
    {m k l : ℕ} (hl2 : 2 ≤ l) (hl4 : l ≤ 4)
    (hm : orderOf (QuotientGroup.mk' (commutator Q) a) = m)
    (hb : QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ k ∨
          QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ (m - k))
    (hk0 : 0 < k) (hkm : k < m)
    (u0 u1 : Bool × ℕ) (tbl : Fin 3 → Fin (2 ^ l + 1) → Bool × ℕ)
    (hu0 : u0.2 < m) (hu1 : u1.2 < m) (hune : u0 ≠ u1)
    (hstart : ∀ e : Fin 3, tbl e 0 = u0)
    (hend : ∀ e : Fin 3, tbl e (Fin.last (2 ^ l)) = u1)
    (hbd : ∀ (e : Fin 3) (i : Fin (2 ^ l + 1)), (tbl e i).2 < m)
    (hadj : ∀ (e : Fin 3) (i : Fin (2 ^ l)),
      ((tbl e i.castSucc).1 ≠ (tbl e i.succ).1 ∧ (tbl e i.castSucc).2 = (tbl e i.succ).2) ∨
      ((tbl e i.castSucc).1 = false ∧ (tbl e i.succ).1 = false ∧
        (((tbl e i.castSucc).2 + 1) % m = (tbl e i.succ).2 ∨ ((tbl e i.succ).2 + 1) % m = (tbl e i.castSucc).2)) ∨
      ((tbl e i.castSucc).1 = true ∧ (tbl e i.succ).1 = true ∧
        (((tbl e i.castSucc).2 + k) % m = (tbl e i.succ).2 ∨ ((tbl e i.succ).2 + k) % m = (tbl e i.castSucc).2)))
    (havoid : ∀ (e : Fin 3) (i : Fin (2 ^ l)), 0 < i.val →
      tbl e i.castSucc ≠ u0 ∧ tbl e i.castSucc ≠ u1)
    (hdisj : ∀ (e d : Fin 3) (i j : Fin (2 ^ l)), 0 < i.val → 0 < j.val →
      tbl e i.castSucc = tbl d j.castSucc → e = d ∧ i = j) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l' : ℕ) (θ : Bool)
      (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l' ∧ l' ≤ 5 ∧ (l' = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l') = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2^l' → (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2^l' → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2^l' → ∀ d j, 0 < j → j < 2^l' → W e i = W d j → e = d ∧ i = j) := by
  classical
  let f : Q →* Abelianization Q := Abelianization.of
  have hsurj : Function.Surjective f := QuotientGroup.mk'_surjective (commutator Q)
  let _ : Fintype (Abelianization Q) := Fintype.ofSurjective f hsurj
  have hfa_ord : orderOf (f a) = m := hm
  have hpow_m : (f a) ^ m = 1 := hfa_ord ▸ pow_orderOf_eq_one (f a)
  have hpow_mod : ∀ n : ℕ, (f a) ^ (n % m) = (f a) ^ n := fun n => by
    conv_rhs => rw [← Nat.div_add_mod n m]
    rw [pow_add, pow_mul, hpow_m, one_pow, one_mul]
  have hpow_inj : ∀ i j : ℕ, i < m → j < m → (f a) ^ i = (f a) ^ j → i = j := fun i j hi hj h =>
    pow_injOn_Iio_orderOf (hfa_ord.symm ▸ hi) (hfa_ord.symm ▸ hj) h
  let lift : Bool × ℕ → Bool × Abelianization Q := fun s => (s.1, (f a) ^ s.2)
  have hlift_inj : ∀ s t : Bool × ℕ, s.2 < m → t.2 < m → lift s = lift t → s = t := by
    rintro ⟨s1, s2⟩ ⟨t1, t2⟩ hs ht heq
    have h1 : s1 = t1 := congrArg Prod.fst heq
    have h2 : (f a) ^ s2 = (f a) ^ t2 := congrArg Prod.snd heq
    exact Prod.ext h1 (hpow_inj s2 t2 hs ht h2)
  have hstep_b : ∀ x y : ℕ, (x + k) % m = y →
      (f a) ^ y = f b * (f a) ^ x ∨ (f a) ^ x = f b * (f a) ^ y := by
    intro x y hxy
    have hmul : (f a) ^ y = (f a) ^ k * (f a) ^ x := by
      rw [← hxy, hpow_mod, add_comm, pow_add]
    rcases hb with hbk | hbm
    · left; rw [hmul]; exact congrArg (· * (f a) ^ x) hbk.symm
    · right
      have hinv : (f a) ^ (m - k) * (f a) ^ k = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hkm.le, hpow_m]
      calc (f a) ^ x = 1 * (f a) ^ x := (one_mul _).symm
        _ = ((f a) ^ (m - k) * (f a) ^ k) * (f a) ^ x := by rw [hinv]
        _ = (f a) ^ (m - k) * ((f a) ^ k * (f a) ^ x) := mul_assoc _ _ _
        _ = f b * (f a) ^ y := by rw [← hmul]; exact congrArg (· * (f a) ^ y) hbm.symm
  let U : Bool → Bool × Abelianization Q := fun c => if c then lift u1 else lift u0
  let W : Fin 3 → ℕ → Bool × Abelianization Q := fun e i =>
    if h : i < 2 ^ l + 1 then lift (tbl e ⟨i, h⟩) else lift u1
  refine ⟨Abelianization Q, inferInstance, inferInstance, f, l, true, U, W,
    hsurj, hl2, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 heq
    cases c1 <;> cases c2
    · rfl
    · exact (hune (hlift_inj u0 u1 hu0 hu1 heq)).elim
    · exact (hune (hlift_inj u0 u1 hu0 hu1 heq.symm)).elim
    · rfl
  · intro e
    have h0 : 0 < 2 ^ l + 1 := by positivity
    simp only [W, h0, ↓reduceDIte]
    have hst : tbl e ⟨0, h0⟩ = u0 := hstart e
    rw [hst]
    fin_cases e <;> rfl
  · intro e
    have hl' : 2 ^ l < 2 ^ l + 1 := by omega
    simp only [W, hl', ↓reduceDIte]
    have hen : tbl e ⟨2 ^ l, hl'⟩ = u1 := hend e
    rw [hen]
    fin_cases e <;> rfl
  · intro e i hi
    simp only [W, show i < 2 ^ l + 1 by omega, show i + 1 < 2 ^ l + 1 by omega, ↓reduceDIte]
    let iFin : Fin (2 ^ l) := ⟨i, hi⟩
    have hp_lt := hbd e iFin.castSucc
    have hr_lt := hbd e iFin.succ
    have hstep := hadj e iFin
    set p := tbl e iFin.castSucc
    set r := tbl e iFin.succ
    change (SimpleGraph.fromRel (fun u v : Bool × Abelianization Q =>
      (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
      (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (lift p) (lift r)
    have hne : lift p ≠ lift r := by
      intro heq
      have hpr := hlift_inj p r hp_lt hr_lt heq
      rcases hstep with ⟨h1, _⟩ | ⟨_, _, h1 | h1⟩ | ⟨_, _, h1 | h1⟩
      · exact h1 (congrArg Prod.fst hpr)
      · rw [congrArg Prod.snd hpr] at h1
        have h1' : (f a) ^ (r.2 + 1) = (f a) ^ r.2 := by rw [← hpow_mod (r.2 + 1), h1]
        have ha1 : f a = 1 := by
          have : f a * (f a) ^ r.2 = 1 * (f a) ^ r.2 := by simpa [pow_succ'] using h1'
          exact mul_right_cancel this
        rw [ha1, orderOf_one] at hfa_ord; omega
      · rw [congrArg Prod.snd hpr] at h1
        have h1' : (f a) ^ (r.2 + 1) = (f a) ^ r.2 := by rw [← hpow_mod (r.2 + 1), h1]
        have ha1 : f a = 1 := by
          have : f a * (f a) ^ r.2 = 1 * (f a) ^ r.2 := by simpa [pow_succ'] using h1'
          exact mul_right_cancel this
        rw [ha1, orderOf_one] at hfa_ord; omega
      · rw [congrArg Prod.snd hpr] at h1
        have h1'' : (f a) ^ (r.2 + k) = (f a) ^ r.2 := by rw [← hpow_mod (r.2 + k), h1]
        have hfk : (f a) ^ k = 1 := by
          have : (f a) ^ k * (f a) ^ r.2 = 1 * (f a) ^ r.2 := by simpa [pow_add, add_comm] using h1''
          exact mul_right_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hfk
        rw [hfa_ord] at hdvd
        have hle := Nat.le_of_dvd hk0 hdvd
        omega
      · rw [congrArg Prod.snd hpr] at h1
        have h1'' : (f a) ^ (r.2 + k) = (f a) ^ r.2 := by rw [← hpow_mod (r.2 + k), h1]
        have hfk : (f a) ^ k = 1 := by
          have : (f a) ^ k * (f a) ^ r.2 = 1 * (f a) ^ r.2 := by simpa [pow_add, add_comm] using h1''
          exact mul_right_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hfk
        rw [hfa_ord] at hdvd
        have hle := Nat.le_of_dvd hk0 hdvd
        omega
    refine ⟨hne, ?_⟩
    rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩ | ⟨h1, h2, h3 | h3⟩
    · cases hp1 : p.1
      · cases hr1 : r.1
        · exact (h1 (hp1.trans hr1.symm)).elim
        · exact Or.inl (Or.inl ⟨hp1, hr1, by simp only [lift, h2]⟩)
      · cases hr1 : r.1
        · exact Or.inr (Or.inl ⟨hr1, hp1, by simp only [lift, h2]⟩)
        · exact (h1 (hp1.trans hr1.symm)).elim
    · left; right
      refine ⟨by simp only [lift, h1, h2], ?_⟩
      simp only [lift, h1, Bool.false_eq_true, ↓reduceIte]
      rw [← h3, hpow_mod, pow_succ']
    · right; right
      refine ⟨by simp only [lift, h1, h2], ?_⟩
      simp only [lift, h2, Bool.false_eq_true, ↓reduceIte]
      rw [← h3, hpow_mod, pow_succ']
    · rcases hstep_b p.2 r.2 h3 with hmul | hmul
      · left; right; exact ⟨by simp only [lift, h1, h2], by simp only [lift, h1, ↓reduceIte, hmul]⟩
      · right; right; exact ⟨by simp only [lift, h1, h2], by simp only [lift, h2, ↓reduceIte, hmul]⟩
    · rcases hstep_b r.2 p.2 h3 with hmul | hmul
      · right; right; exact ⟨by simp only [lift, h1, h2], by simp only [lift, h2, ↓reduceIte, hmul]⟩
      · left; right; exact ⟨by simp only [lift, h1, h2], by simp only [lift, h1, ↓reduceIte, hmul]⟩
  · intro e i hi1 hi2 c heq
    simp only [W, show i < 2 ^ l + 1 by omega, ↓reduceDIte] at heq
    cases c
    · exact (havoid e ⟨i, hi2⟩ hi1).1 (hlift_inj _ _ (hbd e ⟨i, by omega⟩) hu0 heq)
    · exact (havoid e ⟨i, hi2⟩ hi1).2 (hlift_inj _ _ (hbd e ⟨i, by omega⟩) hu1 heq)
  · intro e i hi1 hi2 d j hj1 hj2 heq
    simp only [W, show i < 2 ^ l + 1 by omega, show j < 2 ^ l + 1 by omega, ↓reduceDIte] at heq
    have htbl := hlift_inj _ _ (hbd e ⟨i, by omega⟩) (hbd d ⟨j, by omega⟩) heq
    obtain ⟨he, hij⟩ := hdisj e d ⟨i, hi2⟩ ⟨j, hj2⟩ hi1 hj1 htbl
    exact ⟨he, congrArg Fin.val hij⟩

private lemma solve_cyclic_abelian {Q : Type} [Group Q] [Fintype Q] (a b : Q)
    {m k : ℕ} (hm : orderOf (QuotientGroup.mk' (commutator Q) a) = m)
    (hb : QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ k ∨
          QuotientGroup.mk' (commutator Q) b = (QuotientGroup.mk' (commutator Q) a) ^ (m - k))
    (hcase : (m = 7 ∧ k = 2) ∨ (m = 9 ∧ k = 2) ∨ (m = 9 ∧ k = 4) ∨ (m = 11 ∧ k = 5) ∨
             (m = 13 ∧ (k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6))) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool)
      (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
      Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
      (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
      (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A =>
        (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨
        (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
      (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j) := by
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩
  · exact lift_cyclic_theta (m := 7) (k := 2) (l := 2) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 3)
      ![![(false,0),(true,0),(true,2),(false,2),(false,3)],
        ![(false,0),(false,6),(false,5),(false,4),(false,3)],
        ![(false,0),(false,1),(true,1),(true,3),(false,3)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide)
  · exact lift_cyclic_theta (m := 9) (k := 2) (l := 2) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (true, 3)
      ![![(false,0),(true,0),(true,7),(true,5),(true,3)],
        ![(false,0),(false,8),(true,8),(true,1),(true,3)],
        ![(false,0),(false,1),(false,2),(false,3),(true,3)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide)
  · exact lift_cyclic_theta (m := 9) (k := 4) (l := 2) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 4)
      ![![(false,0),(true,0),(true,5),(false,5),(false,4)],
        ![(false,0),(false,8),(true,8),(true,4),(false,4)],
        ![(false,0),(false,1),(false,2),(false,3),(false,4)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide)
  · exact lift_cyclic_theta (m := 11) (k := 5) (l := 2) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 4)
      ![![(false,0),(true,0),(true,5),(false,5),(false,4)],
        ![(false,0),(false,10),(true,10),(true,4),(false,4)],
        ![(false,0),(false,1),(false,2),(false,3),(false,4)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide)
  · exact lift_cyclic_theta (m := 13) (k := 2) (l := 3) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 6)
      ![![(false,0),(true,0),(true,2),(false,2),(false,3),(false,4),(true,4),(true,6),(false,6)],
        ![(false,0),(false,12),(false,11),(true,11),(true,9),(true,7),(true,5),(false,5),(false,6)],
        ![(false,0),(false,1),(true,1),(true,12),(true,10),(true,8),(false,8),(false,7),(false,6)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact lift_cyclic_theta (m := 13) (k := 3) (l := 3) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 3)
      ![![(false,0),(true,0),(true,10),(true,7),(false,7),(false,6),(false,5),(false,4),(false,3)],
        ![(false,0),(false,12),(false,11),(false,10),(false,9),(true,9),(true,6),(true,3),(false,3)],
        ![(false,0),(false,1),(true,1),(true,11),(true,8),(true,5),(true,2),(false,2),(false,3)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact lift_cyclic_theta (m := 13) (k := 4) (l := 3) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 5)
      ![![(false,0),(true,0),(true,4),(true,8),(true,12),(true,3),(false,3),(false,4),(false,5)],
        ![(false,0),(false,12),(false,11),(false,10),(false,9),(false,8),(false,7),(false,6),(false,5)],
        ![(false,0),(false,1),(false,2),(true,2),(true,6),(true,10),(true,1),(true,5),(false,5)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact lift_cyclic_theta (m := 13) (k := 5) (l := 2) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 4)
      ![![(false,0),(true,0),(true,5),(false,5),(false,4)],
        ![(false,0),(false,12),(true,12),(true,4),(false,4)],
        ![(false,0),(false,1),(false,2),(false,3),(false,4)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide)
  · exact lift_cyclic_theta (m := 13) (k := 6) (l := 3) (by decide) (by decide) hm hb (by decide) (by decide)
      (false, 0) (false, 5)
      ![![(false,0),(true,0),(true,7),(true,1),(true,8),(false,8),(false,7),(false,6),(false,5)],
        ![(false,0),(false,12),(false,11),(false,10),(true,10),(true,4),(true,11),(true,5),(false,5)],
        ![(false,0),(false,1),(false,2),(true,2),(true,9),(true,3),(false,3),(false,4),(false,5)]]
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

private lemma mem_zpowers_nat {G : Type*} [Group G] {x y : G} {m : ℕ}
    (hm : orderOf x = m) (hm0 : 0 < m) (hy : y ∈ Subgroup.zpowers x) :
    ∃ k < m, y = x ^ k := by
  obtain ⟨z, hz⟩ := hy
  have hpow_m : x ^ m = 1 := hm ▸ pow_orderOf_eq_one x
  have hzpow_m : x ^ (m : ℤ) = 1 := by exact_mod_cast hpow_m
  let r : ℕ := (z % (m : ℤ)).toNat
  have hrm : r < m := by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
    have h2 : z % (m : ℤ) < (m : ℤ) := Int.emod_lt_of_pos z (by omega)
    omega
  refine ⟨r, hrm, ?_⟩
  have hdiv : z = (m : ℤ) * (z / (m : ℤ)) + (r : ℤ) := by
    have h1 : 0 ≤ z % (m : ℤ) := Int.emod_nonneg z (by omega)
    have h2 := Int.mul_ediv_add_emod z (m : ℤ)
    have h3 : (r : ℤ) = z % (m : ℤ) := Int.toNat_of_nonneg h1
    omega
  calc y = x ^ z := hz.symm
    _ = x ^ ((m : ℤ) * (z / (m : ℤ)) + (r : ℤ)) := congrArg (x ^ ·) hdiv
    _ = (x ^ (m : ℤ)) ^ (z / (m : ℤ)) * x ^ (r : ℤ) := by rw [zpow_add, zpow_mul]
    _ = x ^ r := by rw [hzpow_m, one_zpow, one_mul, zpow_natCast]

def H1 : Prop :=
∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
  let q := QuotientGroup.mk' (commutator Q)
  Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
  (∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹)) →
  (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
  ¬ (orderOf a = 3 ∧ orderOf b = 3 ∧ Commute (a*b*a⁻¹*b⁻¹) a ∧ Commute (a*b*a⁻¹*b⁻¹) b) →
  Nat.card Q ≠ 21 →
  (((orderOf (q a) = 3 ∨ orderOf (q a) = 5) ∧ q b = 1) ∨
   ((orderOf (q b) = 3 ∨ orderOf (q b) = 5) ∧ q a = 1)) →
  ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
    Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
    (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A => (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨ (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j)

def H2 : Prop :=
∀ (Q : Type) [Group Q] [Fintype Q] (a b : Q),
  let q := QuotientGroup.mk' (commutator Q)
  Subgroup.closure ({a,b} : Set Q) = ⊤ → Odd (Nat.card Q) → ¬ Commute a b →
  (∀ u v w z : Q, Commute (u*v*u⁻¹*v⁻¹) (w*z*w⁻¹*z⁻¹)) →
  (∀ N : Subgroup Q, N.Normal → N ≠ ⊥ → a*b*a⁻¹*b⁻¹ ∈ N) →
  ¬ ((5 ≤ orderOf (q a) ∧ q b ∉ Subgroup.zpowers (q a)) ∨ (5 ≤ orderOf (q b) ∧ q a ∉ Subgroup.zpowers (q b))) →
  ¬ ((q b = q a ∨ q b = (q a)⁻¹) ∧ 7 ≤ orderOf (q a)) →
  ¬ (orderOf a = 3 ∧ orderOf b = 3 ∧ Commute (a*b*a⁻¹*b⁻¹) a ∧ Commute (a*b*a⁻¹*b⁻¹) b) →
  Nat.card Q ≠ 21 →
  q a ≠ 1 → q b ≠ 1 → orderOf (q a) ≤ 11 → orderOf (q b) ≤ 11 →
  ¬ (orderOf (q a) = 11 ∧ (q b = (q a) ^ 5 ∨ q b = (q a) ^ 6)) →
  ¬ (orderOf (q b) = 11 ∧ (q a = (q b) ^ 5 ∨ q a = (q b) ^ 6)) →
  ¬ (orderOf (q a) = 9 ∧ orderOf (q b) = 9) →
  ¬ (orderOf (q a) = 7 ∧ (q b = (q a) ^ 2 ∨ q b = (q a) ^ 5)) →
  ¬ (orderOf (q b) = 7 ∧ (q a = (q b) ^ 2 ∨ q a = (q b) ^ 5)) →
  ∃ (A : Type) (_ : Group A) (_ : Fintype A) (f : Q →* A) (l : ℕ) (θ : Bool) (U : Bool → Bool × A) (W : Fin 3 → ℕ → Bool × A),
    Function.Surjective f ∧ 2 ≤ l ∧ l ≤ 5 ∧ (l = 5 → 90 ≤ Nat.card A) ∧ Function.Injective U ∧
    (∀ e, W e 0 = U (![false,false,!θ] e)) ∧ (∀ e, W e (2^l) = U (![true,θ,true] e)) ∧
    (∀ e i, i < 2^l → (SimpleGraph.fromRel (fun u v : Bool × A => (u.1 = false ∧ v.1 = true ∧ v.2 = u.2) ∨ (u.1 = v.1 ∧ v.2 = (if u.1 then f b else f a) * u.2))).Adj (W e i) (W e (i+1))) ∧
    (∀ e i, 0 < i → i < 2^l → ∀ c, W e i ≠ U c) ∧
    (∀ e i, 0 < i → i < 2^l → ∀ d j, 0 < j → j < 2^l → W e i = W d j → e = d ∧ i = j)

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 Q _ _ a b
  dsimp only
  intro hgen hodd hnc hmet hmon hnot1 hnot2 hnot3 hne21 hnot15 hnot19
  set q := QuotientGroup.mk' (commutator Q)
  have ho_a : Odd (orderOf (q a)) := odd_orderOf_quot hodd a
  have ho_b : Odd (orderOf (q b)) := odd_orderOf_quot hodd b
  have hnot_both1 : ¬ (q a = 1 ∧ q b = 1) := by
    rintro ⟨ha1, hb1⟩
    exact hnc (commutator_comm hmet ((QuotientGroup.eq_one_iff a).mp ha1) ((QuotientGroup.eq_one_iff b).mp hb1))
  by_cases hb1 : q b = 1
  · have ha1 : q a ≠ 1 := fun h => hnot_both1 ⟨h, hb1⟩
    have ha3 : 3 ≤ orderOf (q a) := by
      have hne1 : orderOf (q a) ≠ 1 := fun h => ha1 (orderOf_eq_one_iff.mp h)
      rcases ho_a with ⟨k, hk⟩; omega
    by_cases ha7 : 7 ≤ orderOf (q a)
    · exact solve_family2_ge7 a b hodd hnc hmet ha7 hb1
    · have ha35 : orderOf (q a) = 3 ∨ orderOf (q a) = 5 := by rcases ho_a with ⟨k, hk⟩; omega
      exact h1 Q a b hgen hodd hnc hmet hmon hnot3 hne21 (Or.inl ⟨ha35, hb1⟩)
  · by_cases ha1 : q a = 1
    · have hb3 : 3 ≤ orderOf (q b) := by
        have hne1 : orderOf (q b) ≠ 1 := fun h => hb1 (orderOf_eq_one_iff.mp h)
        rcases ho_b with ⟨k, hk⟩; omega
      by_cases hb7 : 7 ≤ orderOf (q b)
      · exact swap_prism (solve_family2_ge7 b a hodd (fun h => hnc h.symm) hmet hb7 ha1)
      · have hb35 : orderOf (q b) = 3 ∨ orderOf (q b) = 5 := by rcases ho_b with ⟨k, hk⟩; omega
        exact h1 Q a b hgen hodd hnc hmet hmon hnot3 hne21 (Or.inr ⟨hb35, ha1⟩)
    · have ha_lt15 : orderOf (q a) < 15 := by
        by_contra hge; exact hnot15 (Or.inl ⟨by omega, hb1⟩)
      have hb_lt15 : orderOf (q b) < 15 := by
        by_contra hge; exact hnot15 (Or.inr ⟨by omega, ha1⟩)
      by_cases ha13 : orderOf (q a) = 13
      · have hmem : q b ∈ Subgroup.zpowers (q a) := by
          by_contra hnm; exact hnot1 (Or.inl ⟨by omega, hnm⟩)
        obtain ⟨k, hk13, hbk⟩ := mem_zpowers_nat ha13 (by decide) hmem
        have hk_ne0 : k ≠ 0 := by intro hk0; subst hk0; simp at hbk; exact hb1 hbk
        have hk_ne1 : k ≠ 1 := by intro hk1; subst hk1; simp at hbk; exact hnot2 ⟨Or.inl hbk, by omega⟩
        have hk_ne12 : k ≠ 12 := by
          intro hk12; subst hk12
          have hinv : (q a) ^ 12 = (q a)⁻¹ := by
            apply eq_inv_of_mul_eq_one_left
            rw [← pow_succ, show 12 + 1 = 13 by decide, ← ha13, pow_orderOf_eq_one]
          exact hnot2 ⟨Or.inr (hbk.trans hinv), by omega⟩
        interval_cases k
        · exact absurd rfl hk_ne0
        · exact absurd rfl hk_ne1
        · exact solve_cyclic_abelian a b ha13 (Or.inl hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inl hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inl hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inl hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inl hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inr hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inr hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inr hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inr hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩))))
        · exact solve_cyclic_abelian a b ha13 (Or.inr hbk) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩))))
        · exact absurd rfl hk_ne12
      · by_cases hb13 : orderOf (q b) = 13
        · have hmem : q a ∈ Subgroup.zpowers (q b) := by
            by_contra hnm; exact hnot1 (Or.inr ⟨by omega, hnm⟩)
          obtain ⟨k, hk13, hak⟩ := mem_zpowers_nat hb13 (by decide) hmem
          have hk_ne0 : k ≠ 0 := by intro hk0; subst hk0; simp at hak; exact ha1 hak
          have hk_ne1 : k ≠ 1 := by
            intro hk1; subst hk1; simp at hak
            exact hnot2 ⟨Or.inl hak.symm, by rw [hak, hb13]; decide⟩
          have hk_ne12 : k ≠ 12 := by
            intro hk12; subst hk12
            have hinv : (q b) ^ 12 = (q b)⁻¹ := by
              apply eq_inv_of_mul_eq_one_left
              rw [← pow_succ, show 12 + 1 = 13 by decide, ← hb13, pow_orderOf_eq_one]
            have hqa_inv : q a = (q b)⁻¹ := hak.trans hinv
            have hqb_inv : q b = (q a)⁻¹ := by rw [hqa_inv, inv_inv]
            exact hnot2 ⟨Or.inr hqb_inv, by rw [hqa_inv, orderOf_inv, hb13]; decide⟩
          interval_cases k
          · exact absurd rfl hk_ne0
          · exact absurd rfl hk_ne1
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inl hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inl hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inl hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inl hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inl hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inr hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inr hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inr hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl rfl))⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inr hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩)))))
          · exact swap_prism (solve_cyclic_abelian b a hb13 (Or.inr hak) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))))
          · exact absurd rfl hk_ne12
        · have ha_le11 : orderOf (q a) ≤ 11 := by rcases ho_a with ⟨k, hk⟩; omega
          have hb_le11 : orderOf (q b) ≤ 11 := by rcases ho_b with ⟨k, hk⟩; omega
          by_cases h11a : orderOf (q a) = 11 ∧ (q b = (q a) ^ 5 ∨ q b = (q a) ^ 6)
          · exact solve_cyclic_abelian a b h11a.1 h11a.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
          · by_cases h11b : orderOf (q b) = 11 ∧ (q a = (q b) ^ 5 ∨ q a = (q b) ^ 6)
            · exact swap_prism (solve_cyclic_abelian b a h11b.1 h11b.2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
            · by_cases h9 : orderOf (q a) = 9 ∧ orderOf (q b) = 9
              · have hmem : q b ∈ Subgroup.zpowers (q a) := by
                  by_contra hnm; exact hnot1 (Or.inl ⟨by omega, hnm⟩)
                obtain ⟨k, hk9, hbk⟩ := mem_zpowers_nat h9.1 (by decide) hmem
                have hk_ne0 : k ≠ 0 := by intro hk0; subst hk0; simp at hbk; exact hb1 hbk
                have hk_ne1 : k ≠ 1 := by intro hk1; subst hk1; simp at hbk; exact hnot2 ⟨Or.inl hbk, by omega⟩
                have hk_ne3 : k ≠ 3 := by
                  intro hk3; subst hk3
                  have h3 : (q b) ^ 3 = 1 := by
                    rw [hbk, ← pow_mul, show 3 * 3 = 9 by decide, ← h9.1, pow_orderOf_eq_one]
                  have hdvd := orderOf_dvd_of_pow_eq_one h3
                  rw [h9.2] at hdvd; exact absurd hdvd (by decide)
                have hk_ne6 : k ≠ 6 := by
                  intro hk6; subst hk6
                  have h3 : (q b) ^ 3 = 1 := by
                    rw [hbk, ← pow_mul, show 6 * 3 = 9 * 2 by decide, pow_mul, ← h9.1, pow_orderOf_eq_one, one_pow]
                  have hdvd := orderOf_dvd_of_pow_eq_one h3
                  rw [h9.2] at hdvd; exact absurd hdvd (by decide)
                have hk_ne8 : k ≠ 8 := by
                  intro hk8; subst hk8
                  have hinv : (q a) ^ 8 = (q a)⁻¹ := by
                    apply eq_inv_of_mul_eq_one_left
                    rw [← pow_succ, show 8 + 1 = 9 by decide, ← h9.1, pow_orderOf_eq_one]
                  exact hnot2 ⟨Or.inr (hbk.trans hinv), by omega⟩
                interval_cases k
                · exact absurd rfl hk_ne0
                · exact absurd rfl hk_ne1
                · exact solve_cyclic_abelian a b h9.1 (Or.inl hbk) (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact absurd rfl hk_ne3
                · exact solve_cyclic_abelian a b h9.1 (Or.inl hbk) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                · exact solve_cyclic_abelian a b h9.1 (Or.inr hbk) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
                · exact absurd rfl hk_ne6
                · exact solve_cyclic_abelian a b h9.1 (Or.inr hbk) (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · exact absurd rfl hk_ne8
              · by_cases h7a : orderOf (q a) = 7 ∧ (q b = (q a) ^ 2 ∨ q b = (q a) ^ 5)
                · exact solve_cyclic_abelian a b h7a.1 h7a.2 (Or.inl ⟨rfl, rfl⟩)
                · by_cases h7b : orderOf (q b) = 7 ∧ (q a = (q b) ^ 2 ∨ q a = (q b) ^ 5)
                  · exact swap_prism (solve_cyclic_abelian b a h7b.1 h7b.2 (Or.inl ⟨rfl, rfl⟩))
                  · exact h2 Q a b hgen hodd hnc hmet hmon hnot1 hnot2 hnot3 hne21
                      ha1 hb1 ha_le11 hb_le11 h11a h11b h9 h7a h7b

end OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
