import OMAStatements.S_oeis_a233123_c2
import Mathlib

namespace A233123P
open PowerSeries OMA.S_oeis_a233123_c2

/-! The former edition's definitions (statements/oeis-a233123.lean, formalization credited to
@KoaOkano), copied word for word, with its `a` renamed `pa`. -/

abbrev Color := Fin 6
abbrev Row := Color × Color
def colors : List Color := [0,1,2,3,4,5]
def rows : List Row := colors.flatMap fun l => colors.map fun r => (l,r)
def compatible (x y : Color) : Bool := x != y && x.val+y.val != 5
def usesTwo (r : Row) : Bool := r.1 == 2 || r.2 == 2
def legal (seen : Bool) (prev r : Row) : Bool :=
  compatible r.1 r.2 && compatible prev.1 r.1 && compatible prev.2 r.2 &&
    (seen || r.1 != 3) && (seen || r.1 == 2 || r.2 != 3)
def nextRows (seen : Bool) (r : Row) := rows.filter (legal seen r)
def count : ℕ → Row → Bool → ℕ
  | 0, _, _ => 1
  | k+1, r, seen =>
    ((nextRows seen r).map fun s => count k s (seen || usesTwo s)).sum
def pa : ℕ → ℕ
  | 0 => 0
  | n+1 => count n (0,1) false

/-! The three formulas for the recursion: the proof below (through `parentClaim`) is copied from
the former edition's merged proof proofs/oeis-a233123.lean upstream, with its `a`
renamed `pa` (two option lines of that file are not needed here). -/

def oldR (r : Row) : Bool :=
  compatible r.1 r.2 && r.1 != 2 && r.2 != 2 && r.1 != 3 && r.2 != 3

lemma cnext (seen : Bool) (r s : Row) (hs : s ∈ nextRows seen r) :
    compatible s.1 s.2 = true := by
  have h := (List.mem_filter.mp hs).2; simp only [legal, Bool.and_eq_true_iff] at h; tauto

lemma deg : ∀ r : Row, compatible r.1 r.2 = true → (nextRows true r).length = 12 := by
  decide +kernel

lemma rdeg : ∀ r : Row, oldR r = true →
    ((nextRows false r).filter usesTwo).length = 4 ∧
    ((nextRows false r).filter (fun s => !(usesTwo s))).length = 4 ∧
    ∀ s ∈ nextRows false r, usesTwo s = false → oldR s = true := by
  decide +kernel

lemma sumG {α : Type} (xs : List α) (f : α → ℕ) (p : α → Bool) (u v : ℕ)
    (h : ∀ x ∈ xs, f x = if p x then u else v) :
    (xs.map f).sum = (xs.filter p).length * u + (xs.filter (fun x => !(p x))).length * v := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hh := h x (by simp)
    have ht := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    cases e : p x <;> simp [e, hh, ht, Nat.succ_mul] <;> omega

lemma free (k : ℕ) (r : Row) (hr : compatible r.1 r.2 = true) : count k r true = 12 ^ k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    rw [count]; simp only [Bool.true_or]
    simpa [deg r hr, pow_succ, Nat.mul_comm] using
      sumG (nextRows true r) (fun s => count k s true) (fun _ => true) (12 ^ k) 0
        fun s hs => ih s (cnext true r s hs)

def lim : ℕ → ℕ
  | 0 => 1
  | n + 1 => 4 * 12 ^ n + 4 * lim n

lemma limC (k : ℕ) (r : Row) (hr : oldR r = true) : count k r false = lim k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih =>
    obtain ⟨nR, oR, kp⟩ := rdeg r hr
    rw [count]; simp only [Bool.false_or]
    simpa only [lim, nR, oR] using sumG (nextRows false r) (fun s => count k s (usesTwo s)) usesTwo
      (12 ^ k) (lim k) fun s hs => by
        cases e : usesTwo s with
        | false => simpa using ih s (kp s hs e)
        | true => simpa using free k s (cnext false r s hs)

lemma half (n : ℕ) : 2 * pa (n + 1) = 12 ^ n + 4 ^ n := by
  change 2 * count n (0, 1) false = _
  rw [limC n (0, 1) (by decide)]
  induction n with
  | zero => decide
  | succ n ih => simp only [lim, pow_succ]; omega

lemma recA (n : ℕ) : pa (n + 3) + 48 * pa (n + 1) = 16 * pa (n + 2) := by
  have h₀ := half n
  have h₁ : 2 * pa (n + 2) = 12 ^ n * 12 + 4 ^ n * 4 := by simpa [pow_succ] using half (n + 1)
  have h₂ : 2 * pa (n + 3) = 12 ^ n * 12 * 12 + 4 ^ n * 4 * 4 := by simpa [pow_succ] using half (n + 2)
  omega

theorem parentClaim :
    (∀ n : ℕ, pa (n+3)+48*pa (n+1)=16*pa (n+2)) ∧
    ((1-4*X)*(1-12*X)*(PowerSeries.mk (fun n => (pa n : ℚ))) = X*(1-8*X)) ∧
    ∀ n : ℕ, 6*pa (n+1) = 4^n*(3^(n+1)+3) := by
  refine ⟨recA, ?_, fun n => ?_⟩
  · let F : ℚ⟦X⟧ := PowerSeries.mk fun n => (pa n : ℚ)
    have h : F - C (16 : ℚ) * (F * X) + C (48 : ℚ) * ((F * X) * X) = X - C (8 : ℚ) * X ^ 2 := by
      ext k
      by_cases hk : k ≤ 2
      · interval_cases k <;> norm_num [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow,
          coeff_zero_eq_constantCoeff, show pa 0 = 0 from rfl, show pa 1 = 1 by decide,
          show pa 2 = 8 by decide]
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
        simp [F, coeff_C_mul, coeff_succ_mul_X, coeff_X, coeff_X_pow]
        have : (pa (j + 3) : ℚ) + 48 * pa (j + 1) = 16 * pa (j + 2) := by exact_mod_cast recA j
        linarith
    change (1 - 4 * X) * (1 - 12 * X) * F = _
    simp only [map_ofNat] at h; linear_combination h
  · calc _ = 3 * (2 * pa (n + 1)) := by ring
      _ = _ := by rw [half, show (12 : ℕ) = 4 * 3 by decide, mul_pow, pow_succ]; ring

/-! New here: the recursion counts the arrays of the entry's name. -/

/-- Rows after the start row `g 0` form a legal chain; `seen` records a 2 up to row `g 0`. -/
def P (k : ℕ) (seen : Bool) (g : Fin (k+1) → Row) : Prop :=
  ∀ i : Fin k, legal (seen || decide (∃ i' : Fin k, i' < i ∧ usesTwo (g i'.succ) = true))
    (g i.castSucc) (g i.succ) = true

lemma mem_rows : ∀ s : Row, s ∈ rows := by decide

lemma rows_nodup : rows.Nodup := by decide

lemma sum_rows (p : Row → Bool) (F : Row → ℕ) :
    ∑ s, (if p s = true then F s else 0) = ((rows.filter p).map F).sum := by
  rw [← Finset.sum_filter, ← List.sum_toFinset F (rows_nodup.filter p)]
  congr 1
  ext s
  simp [mem_rows s]

lemma key (k : ℕ) (seen : Bool) (r s : Row) (g : Fin k → Row) :
    P (k+1) seen (Fin.cons r (Fin.cons s g)) ↔
      legal seen r s = true ∧ P k (seen || usesTwo s) (Fin.cons s g) := by
  unfold P
  rw [Fin.forall_fin_succ]
  apply and_congr
  · simp
  · apply forall_congr'
    intro j
    have e1 : (Fin.cons r (Fin.cons s g) : Fin (k+2) → Row) j.succ.castSucc =
        (Fin.cons s g : Fin (k+1) → Row) j.castSucc := by
      rw [← Fin.succ_castSucc, Fin.cons_succ]
    have e2 : (Fin.cons r (Fin.cons s g) : Fin (k+2) → Row) j.succ.succ =
        (Fin.cons s g : Fin (k+1) → Row) j.succ := by
      rw [Fin.cons_succ]
    have e3 : (∃ i' : Fin (k+1), i' < j.succ ∧
          usesTwo ((Fin.cons r (Fin.cons s g) : Fin (k+2) → Row) i'.succ) = true) ↔
        (usesTwo s = true ∨ ∃ i' : Fin k, i' < j ∧
          usesTwo ((Fin.cons s g : Fin (k+1) → Row) i'.succ) = true) := by
      rw [Fin.exists_fin_succ]
      simp [Fin.succ_pos, Fin.succ_lt_succ_iff]
    rw [e1, e2, decide_eq_decide.mpr e3, Bool.decide_or, Bool.or_assoc]
    simp

lemma card_P (k : ℕ) : ∀ (r : Row) (seen : Bool),
    Nat.card {f : Fin k → Row // P k seen (Fin.cons r f)} = count k r seen := by
  induction k with
  | zero =>
    intro r seen
    have : ∀ f : Fin 0 → Row, P 0 seen (Fin.cons r f) := fun f i => i.elim0
    simp [this, count]
  | succ k ih =>
    intro r seen
    have e : {f : Fin (k+1) → Row // P (k+1) seen (Fin.cons r f)} ≃
        {p : Row × (Fin k → Row) // legal seen r p.1 = true ∧
          P k (seen || usesTwo p.1) (Fin.cons p.1 p.2)} :=
      (Equiv.subtypeEquiv (Fin.consEquiv (fun _ => Row)) (fun p => by
        rw [← key]; rfl)).symm
    rw [Nat.card_congr (e.trans (Equiv.subtypeProdEquivSigmaSubtype
      (fun s g => legal seen r s = true ∧ P k (seen || usesTwo s) (Fin.cons s g)))),
      Nat.card_sigma, count, nextRows, ← sum_rows]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : legal seen r s = true
    · simp only [hs, true_and, if_true]; exact ih s _
    · simp [hs]

lemma compat_iff (u v : Fin 6) : compatible u v = true ↔ ¬ Clash u v := by
  unfold compatible Clash
  revert u v; decide

lemma legal_iff (seen : Bool) (p r : Row) : legal seen p r = true ↔
    (¬ Clash r.1 r.2 ∧ ¬ Clash p.1 r.1 ∧ ¬ Clash p.2 r.2) ∧
    (r.1 = 3 → seen = true) ∧ (r.2 = 3 → seen = true ∨ r.1 = 2) := by
  simp only [legal, Bool.and_eq_true, Bool.or_eq_true, compat_iff, bne_iff_ne, ne_eq, beq_iff_eq]
  tauto

lemma fin2 (j : Fin 2) : j = 0 ∨ j = 1 := by
  rcases j with ⟨_ | _ | _, h⟩
  · left; rfl
  · right; rfl
  · omega

lemma goodIff {n : ℕ} (x : Fin (n+1) → Fin 2 → Fin 6) :
    Good x ↔ (x 0 0 = 0 ∧ x 0 1 = 1) ∧ P n false (fun i => (x i 0, x i 1)) := by
  have hP : P n false (fun i => (x i 0, x i 1)) ↔ ∀ i : Fin n,
      (¬ Clash (x i.succ 0) (x i.succ 1) ∧ ¬ Clash (x i.castSucc 0) (x i.succ 0) ∧
        ¬ Clash (x i.castSucc 1) (x i.succ 1)) ∧
      (x i.succ 0 = 3 → ∃ i' : Fin n, i' < i ∧ (x i'.succ 0 = 2 ∨ x i'.succ 1 = 2)) ∧
      (x i.succ 1 = 3 → (∃ i' : Fin n, i' < i ∧ (x i'.succ 0 = 2 ∨ x i'.succ 1 = 2)) ∨
        x i.succ 0 = 2) := by
    unfold P
    refine forall_congr' fun i => ?_
    rw [legal_iff]
    simp [usesTwo]
  rw [hP]
  constructor
  · rintro ⟨hA, hB, ⟨_, hC⟩, hD, hE⟩
    have h00 : x 0 0 = 0 := hC
    have h01 : x 0 1 = 1 := by
      by_contra hne
      have hc := hA 0
      rw [h00] at hc
      have hv : x 0 1 = 2 ∨ x 0 1 = 3 ∨ x 0 1 = 4 := by
        revert hc hne; generalize x 0 1 = v; unfold Clash; revert v; decide
      obtain ⟨i', j', hlt, hv'⟩ := hD 0 1 hv
      have hj := j'.isLt
      have hi : i' = 0 := Fin.ext (by simp [pos] at hlt ⊢; omega)
      have hj' : j' = 0 := Fin.ext (by simp [pos] at hlt ⊢; omega)
      subst hi hj'
      rw [h00] at hv'; exact absurd hv' (by decide)
    have row0 : ∀ j' : Fin 2, x 0 j' ≠ 2 ∧ x 0 j' ≠ 3 := by
      intro j'; rcases fin2 j' with rfl | rfl
      · rw [h00]; decide
      · rw [h01]; decide
    have back : ∀ (i : Fin n) (i' : Fin (n+1)) (j' : Fin 2), x i' j' = 2 →
        pos i' j' < pos i.succ 0 → ∃ i'' : Fin n, i'' < i ∧ (x i''.succ 0 = 2 ∨ x i''.succ 1 = 2) := by
      intro i i' j' hv hlt
      have hi' : i' ≠ 0 := by rintro rfl; exact (row0 j').1 hv
      obtain ⟨i'', rfl⟩ := Fin.exists_succ_eq.mpr hi'
      have hj := j'.isLt
      refine ⟨i'', ?_, ?_⟩
      · simp [pos] at hlt; rw [Fin.lt_def]; omega
      · rcases fin2 j' with rfl | rfl
        · left; exact hv
        · right; exact hv
    refine ⟨⟨h00, h01⟩, fun i => ⟨⟨hA i.succ, hB _ _ (by simp) 0, hB _ _ (by simp) 1⟩, ?_, ?_⟩⟩
    · intro h3
      obtain ⟨i', j', hlt, hv⟩ := hE i.succ 0 h3
      exact back i i' j' hv hlt
    · intro h3
      obtain ⟨i', j', hlt, hv⟩ := hE i.succ 1 h3
      by_cases hrow : i' = i.succ
      · subst hrow; right
        have hj := j'.isLt
        have : j' = 0 := Fin.ext (by simp [pos] at hlt; omega)
        subst this; exact hv
      · left
        have hne : (i' : ℕ) ≠ (i.succ : ℕ) := fun h => hrow (Fin.ext h)
        have hj := j'.isLt
        refine back i i' j' hv ?_
        simp [pos] at hlt hne ⊢; omega
  · rintro ⟨⟨h00, h01⟩, hR⟩
    have row0 : ∀ j' : Fin 2, x 0 j' ≠ 2 ∧ x 0 j' ≠ 3 ∧ x 0 j' ≠ 4 := by
      intro j'; rcases fin2 j' with rfl | rfl
      · rw [h00]; decide
      · rw [h01]; decide
    refine ⟨?_, ?_, ⟨Nat.succ_pos n, h00⟩, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun k => (hR k).1.1) i
      rw [h00, h01]; unfold Clash; decide
    · intro i i' h j
      have hi' : i' ≠ 0 := by rintro rfl; simp at h
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi'
      have : i = k.castSucc := Fin.ext (by simp at h ⊢; omega)
      subst this
      rcases fin2 j with rfl | rfl
      · exact (hR k).1.2.1
      · exact (hR k).1.2.2
    · intro i j hv
      refine ⟨0, 1, ?_, h01⟩
      have hi : i ≠ 0 := by
        rintro rfl
        obtain ⟨h2, h3, h4⟩ := row0 j
        rcases hv with hv | hv | hv <;> contradiction
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
      simp [pos]; omega
    · intro i j hv
      have hi : i ≠ 0 := by rintro rfl; exact (row0 j).2.1 hv
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hi
      have earlier : (∃ i' : Fin n, i' < k ∧ (x i'.succ 0 = 2 ∨ x i'.succ 1 = 2)) →
          ∃ (i' : Fin (n+1)) (j' : Fin 2), pos i' j' < pos k.succ j ∧ x i' j' = 2 := by
        rintro ⟨i', hlt, h2 | h2⟩
        · refine ⟨i'.succ, 0, ?_, h2⟩
          rw [Fin.lt_def] at hlt; simp [pos]; omega
        · refine ⟨i'.succ, 1, ?_, h2⟩
          rw [Fin.lt_def] at hlt; simp [pos]; omega
      rcases fin2 j with rfl | rfl
      · exact earlier ((hR k).2.1 hv)
      · rcases (hR k).2.2 hv with h | h
        · exact earlier h
        · exact ⟨k.succ, 0, by simp [pos], h⟩

lemma a_eq (n : ℕ) : a n = pa n := by
  cases n with
  | zero =>
    have : IsEmpty {x : Fin 0 → Fin 2 → Fin 6 // Good x} :=
      ⟨fun x => by obtain ⟨h, _⟩ := (x.2).2.2.1; exact absurd h (lt_irrefl 0)⟩
    simp [a, pa]
  | succ n =>
    have e1 : {x : Fin (n+1) → Fin 2 → Fin 6 // Good x} ≃
        {f : Fin (n+1) → Row // f 0 = (0, 1) ∧ P n false f} :=
      Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv (Fin 6)))
        (fun x => by
          have he : (Equiv.arrowCongr (Equiv.refl _) (finTwoArrowEquiv (Fin 6))) x =
              fun i => (x i 0, x i 1) := rfl
          rw [goodIff, he]; simp [Prod.ext_iff])
    have e2 : {f : Fin (n+1) → Row // f 0 = (0, 1) ∧ P n false f} ≃
        {g : Fin n → Row // P n false (Fin.cons (0, 1) g)} :=
      { toFun := fun f => ⟨Fin.tail f.1, by
          have h := f.2.2; rw [← Fin.cons_self_tail f.1, f.2.1] at h; exact h⟩
        invFun := fun g => ⟨Fin.cons (0, 1) g.1, by simp, g.2⟩
        left_inv := by
          rintro ⟨f, h0, hP⟩
          apply Subtype.ext
          simp only
          rw [← h0]; exact Fin.cons_self_tail f
        right_inv := fun g => by
          apply Subtype.ext
          simp }
    rw [a, Nat.card_congr (e1.trans e2), card_P]
    rfl

end A233123P

theorem OMA.solution : type_of% @OMA.S_oeis_a233123_c2.main := by
  have e : OMA.S_oeis_a233123_c2.a = A233123P.pa := funext A233123P.a_eq
  rw [e]
  exact A233123P.parentClaim
