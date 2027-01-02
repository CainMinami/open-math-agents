import OMAStatements.S_mo_260286
import Mathlib

-- Credit: @jsnider3

namespace OMAmo260286
open OMA.S_mo_260286 Finset
open scoped Classical

lemma cardW (n : ℕ) : Fintype.card (Word n) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => exact Fintype.card_sum.trans (by simp [ih, pow_succ, mul_two])

variable {p : ℝ} {n : ℕ}

lemma kn (hp : 0 ≤ p) (h1 : p ≤ 1) (t s : Word n) : 0 ≤ channel p n t s := by
  induction n with
  | zero => simp [channel]
  | succ n ih => cases t <;> cases s <;> simp only [channel] <;> exact mul_nonneg (by linarith) (ih ..)

lemma kd (t : Word n) : channel p n t t = p^n := by
  induction n with
  | zero => simp [channel]
  | succ n ih => cases t <;> simp [channel, ih, pow_succ']

lemma kbound (hp : 1/2 < p) (h1 : p ≤ 1) (t s : Word n) :
    channel p n t s ≤ p^n ∧ (t ≠ s → channel p n t s < p^n) := by
  have h0 : 0 < p := by linarith
  induction n with
  | zero => cases t; cases s; simp [channel]
  | succ n ih =>
    rw [pow_succ']
    cases t <;> cases s <;> rename_i t s <;> simp only [channel]
    all_goals first
      | exact ⟨mul_le_mul_of_nonneg_left (ih t s).1 h0.le, fun h =>
          mul_lt_mul_of_pos_left ((ih t s).2 (by simpa using h)) h0⟩
      | have h := (mul_le_mul_of_nonneg_left (ih t s).1 (sub_nonneg.2 h1)).trans_lt
          (mul_lt_mul_of_pos_right (show 1-p < p by linarith) (pow_pos h0 n))
        exact ⟨h.le, fun _ => h⟩

lemma tri (hp : 1/2 < p) (h1 : p ≤ 1) (b t s : Word n) :
    channel p n b t * channel p n t s ≤ p^n * channel p n b s := by
  have h0 : 0 ≤ p := by linarith
  induction n with
  | zero => simp [channel]
  | succ n ih =>
    cases b <;> cases t <;> cases s <;>
      simp only [channel, pow_succ'] <;>
      rw [mul_mul_mul_comm, mul_mul_mul_comm p (p^n)] <;>
      refine mul_le_mul ?_ (ih ..) (mul_nonneg (kn h0 h1 ..) (kn h0 h1 ..)) ?_ <;>
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]

lemma rows (b : Word n) : ∑ s, channel p n b s = 1 := by
  induction n with
  | zero => simp [Word, channel]
  | succ n ih =>
    cases b <;> rw [Fintype.sum_sum_type] <;> simp [channel, ← mul_sum, ih]

def shift : (n : ℕ) → Word n → Word n → Word n
  | 0, _, _ => ()
  | n+1, .inl b, .inl t | n+1, .inr b, .inr t => .inl (shift n b t)
  | n+1, .inl b, .inr t | n+1, .inr b, .inl t => .inr (shift n b t)

lemma shift_inv (b t : Word n) : shift n b (shift n b t) = t ∧ shift n b t = shift n t b := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih => cases b <;> cases t <;> simp [shift, ih]

lemma shifted (b t : Word n) : channel p n (zero n) (shift n b t) = channel p n b t := by
  induction n with
  | zero => rfl
  | succ n ih => cases b <;> cases t <;> simp [shift, zero, channel, ih]

def transW (b : Word n) : Word n ≃ Word n :=
  ⟨shift n b, shift n b, fun t => (shift_inv b t).1, fun t => (shift_inv b t).1⟩

lemma massSum (A B : Finset (Word n)) :
    menuMass (n := n+1) p (A.disjSum B) = p*menuMass p A + (1-p)*menuMass p B := by
  simp [menuMass, sum_disjSum, zero, channel, mul_sum]

lemma concentrate (hp : 1/2 < p) (h1 : p ≤ 1) (f : Word n → ℝ)
    (hf : ∀ x y, (∀ t, (1-p)*channel p n t x ≤ p*channel p n t y) → (1-p)*f x ≤ p*f y)
    (C : Finset (Word n)) :
    ∃ B : Finset (Word n), B.card = C.card ∧ ∑ x ∈ C, f x ≤ menuMass p B * ∑ x, f x := by
  induction n with
  | zero =>
    refine ⟨C, rfl, ?_⟩
    obtain rfl | h := C.eq_empty_or_nonempty
    · simp [menuMass]
    · simp [h.eq_univ, menuMass, Word, channel]
  | succ n ih =>
    have h0 : 0 ≤ p := by linarith
    have key (c u v : ℝ) (hc : 0 ≤ c) (h : (1-p)*u ≤ p*v) : (1-p)*(c*u) ≤ p*(c*v) := by
      simpa only [mul_left_comm] using mul_le_mul_of_nonneg_left h hc
    obtain ⟨A,hA,eA⟩ := ih (fun x => f (.inl x)) (fun x y h => hf _ _ fun t => by
      cases t <;> simp only [channel] <;> exact key _ _ _ (by linarith) (h _)) C.toLeft
    obtain ⟨B,hB,eB⟩ := ih (fun x => f (.inr x)) (fun x y h => hf _ _ fun t => by
      cases t <;> simp only [channel] <;> exact key _ _ _ (by linarith) (h _)) C.toRight
    have hx (x : Word n) : (1-p)*f (.inl x) ≤ p*f (.inr x) ∧ (1-p)*f (.inr x) ≤ p*f (.inl x) := by
      constructor <;> apply hf <;> intro t <;> cases t <;> simp only [channel, ← mul_assoc] <;>
        apply mul_le_mul_of_nonneg_right _ (kn h0 h1 ..) <;> nlinarith
    have hl := sum_le_sum (s := univ) fun x _ => (hx x).1
    have hr := sum_le_sum (s := univ) fun x _ => (hx x).2
    simp only [← mul_sum] at hl hr
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight, Fintype.sum_sum_type]
    rcases le_total (menuMass p B) (menuMass p A) with h | h
    · refine ⟨A.disjSum B, by simp [hA,hB,card_toLeft_add_card_toRight], ?_⟩
      rw [massSum]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hl)]
    · refine ⟨B.disjSum A, by simp [hA,hB,add_comm,card_toLeft_add_card_toRight], ?_⟩
      rw [massSum]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hr)]

lemma totalDiag {a} {w : MenuWeight n} (hw : IsMenuLaw a w) :
    ∑ C, ∑ s, w C s * p^n = p^n := by
  rw [sum_comm]
  simp [← sum_mul, hw.uniform, cardW]

lemma errsplit {a} {w : MenuWeight n} (hw : IsMenuLaw a w) (g : Decoder n) : gradingError p w g =
    (∑ C, ∑ s, w C (g C s) * channel p n (g C s) s) - p^n +
      ∑ C, ∑ s, if g C s = s then 0 else 2*(w C s*p^n) := by
  nth_rw 1 [← totalDiag (p := p) hw]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun C _ => sum_congr rfl fun s _ => ?_
  split_ifs with h
  · simp [h, kd]
  · rw [Fintype.sum_eq_add s (g C s) (Ne.symm h) fun t e => if_neg (by simp [e.1.symm, e.2.symm])]
    simp [h, Ne.symm h, kd]; ring

lemma lower {H : Finset (Word n)} (hh : Heaviest p H) (hm : 0 < menuMass p H) (hp : 1/2 < p)
    (h1 : p ≤ 1) {w : MenuWeight n} (hw : IsMenuLaw H.card w) {g : Decoder n} (hg : MenuMAP p w g) :
    p^n / menuMass p H - p^n ≤ gradingError p w g := by
  have h0 : 0 ≤ p := by linarith
  rw [errsplit hw]
  refine le_add_of_le_of_nonneg (sub_le_sub_right ((div_le_iff₀ hm).2 ?_) _)
    (sum_nonneg fun C _ => sum_nonneg fun s _ => by have := hw.nonneg C s; split_ifs <;> positivity)
  rw [mul_comm, mul_sum, ← totalDiag (p := p) hw]
  refine sum_le_sum fun C _ => ?_
  by_cases hc : C.card = H.card
  · obtain ⟨B,hB,he⟩ := concentrate hp h1 (fun s => w C (g C s) * channel p n (g C s) s) (fun x y h => by
      linear_combination mul_le_mul_of_nonneg_left (h (g C x)) (hw.nonneg C (g C x))
        + mul_le_mul_of_nonneg_left (hg C y (g C x)) h0) C
    exact (sum_subset (subset_univ C) fun s _ hs => by rw [hw.support C s hs, zero_mul]).symm.trans_le
      ((sum_le_sum fun s _ => by simpa [kd] using hg C s s).trans (he.trans (mul_le_mul_of_nonneg_right
        (hh B (hB.trans hc)) (sum_nonneg fun s _ => mul_nonneg (hw.nonneg ..) (kn h0 h1 ..)))))
  · simp [hw.size C hc]

lemma approximate (H : Finset (Word n)) (hm : 0 < menuMass p H) (hp : 1/2 < p) (h1 : p ≤ 1)
    (R : MenuWeight n → Decoder n) (hR : ∀ w, IsMenuLaw H.card w → MenuMAP p w (R w)) (x : ℝ)
    (hx : ∀ w, IsMenuLaw H.card w → x ≤ gradingError p w (R w)) : x ≤ p^n / menuMass p H - p^n := by
  let N : ℝ := Fintype.card (Word n)
  let m := menuMass p H
  have : Nonempty (Word n) := ⟨zero n⟩
  have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
  have hp0 : 0 < p := by linarith
  have hk := kn (n := n) hp0.le h1
  have hf : ContinuousAt (fun d => p^n*(1+N*d)/(m+H.card*d) - p^n) 0 := by
    fun_prop (disch := simp [m, hm.ne'])
  refine (ge_of_tendsto (hf.continuousWithinAt (s := .Ioi 0))
    (eventually_mem_nhdsWithin.mono fun d (hd : 0 < d) => ?_)).trans_eq (by simp [m])
  let D := N * (m + H.card*d)
  have hD : 0 < D := mul_pos hN (by positivity)
  let M (b : Word n) := H.map (transW b).toEmbedding
  let U (b t : Word n) := if t ∈ M b then channel p n b t + d else 0
  let S (C : Finset (Word n)) := univ.filter (fun b => M b = C)
  let w : MenuWeight n := fun C t => (∑ b ∈ S C, U b t) / D
  have hw : IsMenuLaw H.card w := by
    constructor
    · intro C t
      exact div_nonneg (sum_nonneg fun b _ => by dsimp only [U]; split <;> linarith [hk b t]) hD.le
    · intro C t ht
      have h (b) (hb : b ∈ S C) : U b t = 0 := if_neg ((mem_filter.1 hb).2 ▸ ht)
      simp [w,sum_eq_zero h]
    · intro C hc t
      have e : S C = ∅ := filter_eq_empty_iff.2 fun b _ h => hc (by simp [← h, M])
      simp [w,e]
    · intro t
      have hu : ∑ b, U b t = m + H.card*d := by
        calc
          _ = ∑ x, if x ∈ H then channel p n (zero n) x + d else 0 :=
            Fintype.sum_equiv (transW t) _ _ fun b => by simp [U, M, transW, shifted, (shift_inv t b).2]
          _ = _ := by simp [sum_add_distrib,menuMass,m]
      simp only [w, S, ← sum_div, sum_fiberwise, hu]
      exact div_mul_cancel_right₀ (by positivity) _
  refine (hx w hw).trans ?_
  have hg : MenuMAP p w (R w) := hR w hw
  have ws (C) (t s : Word n) : w C t * channel p n t s =
      (∑ b ∈ S C, U b t * channel p n t s) / D := by
    rw [← sum_mul]; exact div_mul_eq_mul_div ..
  have ub (b t s : Word n) : U b t * channel p n t s ≤ p^n*(channel p n b s + d) := by
    dsimp only [U]
    split
    · linear_combination tri hp h1 b t s + d * (kbound hp h1 t s).1
    · have := hk b s; rw [zero_mul]; positivity
  have fixes (C s) (h : R w C s ≠ s) : w C s = 0 := by
    refine (hw.nonneg C s).antisymm' (not_lt.1 fun hpos => ?_)
    have hs : s ∈ C := by_contra fun h => hpos.ne' (hw.support C s h)
    have hS : (S C).Nonempty := nonempty_iff_ne_empty.2 fun h => by simp [w,h] at hpos
    refine (hg C s s).not_gt ?_
    rw [ws,ws]
    refine div_lt_div_of_pos_right (sum_lt_sum_of_nonempty hS fun b hb => ?_) hD
    have : s ∈ M b := (mem_filter.1 hb).2 ▸ hs
    simp only [U, if_pos this, kd]
    split
    · linear_combination tri hp h1 b (R w C s) s + d * (kbound hp h1 _ _).2 h
    · have := hk b s; rw [zero_mul]; positivity
  rw [errsplit hw]
  refine (add_le_of_nonpos_right (sum_nonpos fun C _ => sum_nonpos fun s _ =>
    (ite_eq_left_iff.2 fun h => by simp [fixes C s h]).le)).trans (sub_le_sub_right ?_ _)
  rw [← mul_div_mul_left _ _ hN.ne']
  refine (sum_le_sum fun C _ => sum_le_sum fun s _ => (ws ..).trans_le (div_le_div_of_nonneg_right
    (sum_le_sum fun b _ => ub ..) hD.le)).trans_eq ?_
  rw [sum_comm]; simp only [S, ← sum_div, sum_fiberwise]; rw [sum_comm]
  simp [← mul_sum, sum_add_distrib, rows, N, D]

end OMAmo260286

open OMA.S_mo_260286 Finset OMAmo260286 in
theorem OMA.solution : type_of% @OMA.S_mo_260286.main := by
  classical
  intro n a p ha hb hp h1
  have hp0 : 0 < p := by linarith
  obtain ⟨B,hz,_,hB⟩ := exists_subsuperset_card_eq (subset_univ {zero n}) (n := a)
    (by simpa) (by simpa [cardW])
  obtain ⟨H,hH,hmax⟩ := (powersetCard a univ).exists_max_image (menuMass p) ⟨B, by simpa⟩
  have hc : H.card = a := (mem_powersetCard.1 hH).2
  have he : Heaviest p H := fun C h => hmax C (by simp [h,hc])
  have hm : 0 < menuMass p H := (sum_pos' (fun x _ => kn hp0.le h1 _ x)
    ⟨zero n, hz (by simp), by rw [kd]; positivity⟩).trans_le (he B (hB.trans hc.symm))
  refine ⟨H,hc,he,?_⟩
  subst hc
  intro R hR
  refine ⟨?_, fun x hx => approximate H hm hp h1 R hR x fun w hw => hx ⟨w,hw,rfl⟩⟩
  rintro x ⟨w,hw,rfl⟩
  exact lower he hm hp h1 hw (hR w hw)
