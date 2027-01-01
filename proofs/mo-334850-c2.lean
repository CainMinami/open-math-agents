import OMAStatements.S_mo_334850_c2
open OMA.S_mo_334850_c2
namespace BellProof

def f : ℕ → ℕ → ℤ
  | 0, _ => 1
  | n+1, k => k * f n k - f n (k+1)

lemma expand (n t : ℕ) :
    ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^k * n.stirlingSecond k * f t k =
      f (t+n) 0 := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [show t + n.succ = t+1+n by omega, ← ih (t+1)]
    have shift :
        ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^(k+1) * n.stirlingSecond (k+1) *
          ((k+1 : ℤ) * f t (k+1)) =
        ∑ k ∈ Finset.range (n+1), (-1 : ℤ)^k * n.stirlingSecond k *
          ((k : ℤ) * f t k) := by
      let g := fun k : ℕ => (-1 : ℤ)^k * n.stirlingSecond k * ((k : ℤ) * f t k)
      have aux := (Finset.sum_range_succ' g (n+1)).symm.trans (Finset.sum_range_succ g (n+1))
      simpa [g, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)] using aux
    simp only [f, mul_sub, Finset.sum_sub_distrib]
    rw [← shift, ← Finset.sum_sub_distrib, Finset.sum_range_succ']
    simp only [Nat.stirlingSecond_succ_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl
    intro k _
    rw [Nat.stirlingSecond_succ_succ, pow_succ]
    push_cast
    ring

lemma bell (n : ℕ) : Bpm n = f n 0 := by
  simpa [Bpm, f] using expand n 0

/- The r-th row represents the r-th forward difference in k with step 2,
divided by 2^r. Its integral recurrence lets us lift periods uniformly. -/
abbrev Table := ℕ → ℕ → ℕ → ℤ

def A : Table
  | 0, r, _ => if r = 0 then 1 else 0
  | n+1, r, k => k * A n r k - A n r (k+1) + r * A n (r-1) (k+2)

structure Good (a : Table) : Prop where
  step : ∀ n r k, a (n+1) r k = k * a n r k - a n r (k+1) + r * a n (r-1) (k+2)
  shift : ∀ n r k, a n r (k+2) - a n r k = 2 * a n (r+1) k

lemma goodA : Good A := by
  refine ⟨fun n r k => by rw [A], ?_⟩
  intro n
  induction n with
  | zero => intro r k; simp [A]
  | succ n ih =>
    intro r k
    simp only [A, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
    cases r with
    | zero =>
      simp only [Nat.cast_zero, zero_add, zero_mul, add_zero]
      linear_combination (k : ℤ) * ih 0 k - ih 0 (k+1)
    | succ r =>
      simp only [Nat.succ_sub_one, Nat.cast_succ]
      linear_combination (k : ℤ) * ih (r+1) k - ih (r+1) (k+1) + ((r : ℤ)+1) * ih r (k+2)

lemma row0 (n k : ℕ) : A n 0 k = f n k := by
  induction n generalizing k with
  | zero => simp [A, f]
  | succ n ih => simp [A, f, ih]

def D (h : ℕ) (a : Table) : Table := fun n r k => a (n+h) r k - a n r k

lemma Good.diff {a : Table} (ha : Good a) (h : ℕ) : Good (D h a) := by
  constructor
  · intro n r k
    unfold D
    rw [show n+1+h = n+h+1 by omega, ha.step (n+h), ha.step n]
    ring
  · intro n r k
    unfold D
    linear_combination ha.shift (n+h) r k - ha.shift n r k

def Div (d : ℤ) (a : Table) : Prop := ∀ n r k, d ∣ a n r k

lemma Div.diff {d : ℤ} {a : Table} (hd : Div d a) (h : ℕ) : Div d (D h a) :=
  fun n r k => dvd_sub (hd (n+h) r k) (hd n r k)

lemma twice {d x : ℤ} (hx : d ∣ x) : 2*d ∣ 2*x := mul_dvd_mul_left 2 hx

/- When the preceding row contributes zero modulo 2d, the time recurrence
reduces to the Fibonacci recurrence modulo 2d, hence has period three. -/
lemma period3 {a : Table} {d : ℤ} (ha : Good a) (hd : Div d a) (r : ℕ)
    (low : ∀ n k, 2*d ∣ (r : ℤ) * a n (r-1) k) (n k : ℕ) :
    2*d ∣ D 3 a n r k := by
  have fib (t : ℕ) : 2*d ∣ a (t+2) r k - a (t+1) r k - a t r k := by
    have he : (2 : ℤ) ∣ k * ((k : ℤ) - 1) := by
      rcases Int.even_or_odd k with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact dvd_mul_of_dvd_left ⟨u, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨u, by omega⟩ _
    have s := twice (hd t (r+1) k)
    rw [← ha.shift] at s
    convert dvd_add (dvd_sub (dvd_add (mul_dvd_mul he (hd t r k)) s)
      (dvd_mul_of_dvd_right (twice (hd t r (k+1))) (k : ℤ)))
      (dvd_add (dvd_sub (dvd_mul_of_dvd_right (low t (k+2)) ((k : ℤ)-1))
        (low t (k+1+2))) (low (t+1) (k+2))) using 1 <;> try rfl
    rw [ha.step (t+1), ha.step t r k, ha.step t r (k+1)]
    push_cast
    ring
  convert dvd_add (dvd_add (fib (n+1)) (fib n)) (twice (hd (n+1) r k)) using 1 <;> try rfl
  unfold D
  ring

lemma doubleD (a : Table) (h n r k : ℕ) :
    D (2*h) a n r k = D h (D h a) n r k + 2 * D h a n r k := by
  unfold D
  rw [show n+2*h = n+h+h by omega]
  ring

lemma period6 {a : Table} {d : ℤ} (ha : Good a) (hd : Div d a) :
    Div (2*d) (D 6 a) := by
  intro n r k
  have evenRow (j : ℕ) (hj : Even j) (t x : ℕ) : 2*d ∣ D 3 a t j x := by
    apply period3 ha hd
    intro u y
    exact mul_dvd_mul (by obtain ⟨v, hv⟩ := hj; exact ⟨v, by omega⟩) (hd u (j-1) y)
  change 2*d ∣ D (2*3) a n r k
  rw [doubleD]
  refine dvd_add (period3 (ha.diff 3) (hd.diff 3) r ?_ n k) (twice (hd.diff 3 n r k))
  intro t x
  rcases Nat.even_or_odd r with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact mul_dvd_mul (by exact ⟨v, by omega⟩) (hd.diff 3 t (r-1) x)
  · exact dvd_mul_of_dvd_right (evenRow (r-1) ⟨v, by omega⟩ t x) _

def Gain (h e : ℕ) : Prop := ∀ {a : Table} {d : ℤ}, Good a → Div d a →
  Div (2^e*d) (D h a)

lemma Gain.double {h e : ℕ} (g : Gain h e) (he : 1 ≤ e) : Gain (2*h) (e+1) := by
  intro a d ha hd n r k
  have hd' := g ha hd
  rw [doubleD, pow_succ', mul_assoc]
  apply dvd_add _ (twice (hd' n r k))
  exact dvd_trans (mul_dvd_mul_right (by simpa using pow_dvd_pow (2 : ℤ) he) _)
    (g (ha.diff h) hd' n r k)

def H (m : ℕ) := 24 * 2^m

lemma gain (m : ℕ) : Gain (H m) (m+3) := by
  induction m with
  | zero =>
    have g : Gain 6 1 := by
      intro a d ha hd
      simpa only [pow_one] using period6 ha hd
    have g12 : Gain 12 2 := g.double (by decide)
    intro a d ha hd
    exact g12.double (by decide) ha hd
  | succ m ih =>
    rw [show H (m+1) = 2 * H m by unfold H; ring]
    exact ih.double (by omega)

lemma third (m n : ℕ) : (2 : ℤ)^(3*m+9) ∣ D (H m) (D (H m) (D (H m) A)) n 0 0 := by
  have base : Div 1 A := fun _ _ _ => one_dvd _
  have h1 := gain m goodA base
  have h2 := gain m (goodA.diff _) h1
  have h3 := gain m ((goodA.diff _).diff _) h2
  have e := h3 n 0 0
  rw [mul_one, ← pow_add, ← pow_add, show m+3+(m+3+(m+3)) = 3*m+9 by omega] at e
  exact e

def X (i : ℕ) := 24*i+14
def first (m i : ℕ) := D (H m) A (X i) 0 0
def second (m i : ℕ) := D (H m) (D (H m) A) (X i) 0 0

set_option maxHeartbeats 1200000 in
lemma initial : first 0 0 % 128 = 32 ∧ second 0 0 % 256 = 128 ∧ f 38 0 % 64 = 0 := by
  unfold first second D
  simp only [row0]
  decide +kernel

lemma second_zero (i : ℕ) : second 0 i % 256 = 128 := by
  induction i with
  | zero => exact initial.2.1
  | succ i ih =>
    have ht := third 0 (X i)
    change (512 : ℤ) ∣ D (H 0) (D (H 0) A) (X i + H 0) 0 0 - second 0 i at ht
    rw [show X i + H 0 = X (i+1) by unfold X H; ring] at ht
    change (512 : ℤ) ∣ second 0 (i+1) - second 0 i at ht
    omega

lemma first_zero (i : ℕ) : first 0 i % 128 = 32 := by
  induction i with
  | zero => exact initial.1
  | succ i ih =>
    have hs := second_zero i
    change (D (H 0) A (X i + H 0) 0 0 - first 0 i) % 256 = 128 at hs
    rw [show X i + H 0 = X (i+1) by unfold X H; ring] at hs
    change (first 0 (i+1) - first 0 i) % 256 = 128 at hs
    omega

/- Under doubling the second difference is four times the old one,
up to two third-difference terms. The extra bit at m = 0 thus persists. -/
lemma second_bound (m i : ℕ) : (2 : ℤ)^(2*m+7) ∣ second m i := by
  induction m with
  | zero =>
    change (128 : ℤ) ∣ second 0 i
    have := second_zero i
    omega
  | succ m ih =>
    let h := H m
    let b := D h (D h A)
    have he : second (m+1) i =
        D h b (X i + h) 0 0 + 3 * D h b (X i) 0 0 + 4 * second m i := by
      unfold second
      rw [show H (m+1) = 2*h by unfold h H; ring]
      change D (2*h) (D (2*h) A) (X i) 0 0 = _ + _ + 4 * b (X i) 0 0
      unfold b D
      rw [show 2*h = h+h by omega]
      simp only [← Nat.add_assoc]
      ring
    rw [he]
    have ht (n : ℕ) : (2 : ℤ)^(2*(m+1)+7) ∣ D h b n 0 0 :=
      dvd_trans (pow_dvd_pow _ (by omega : 2*(m+1)+7 ≤ 3*m+9)) (third m n)
    refine dvd_add (dvd_add (ht _) (dvd_mul_of_dvd_right (ht _) _)) ?_
    rw [show 2*(m+1)+7 = 2+(2*m+7) by omega, pow_add]
    exact mul_dvd_mul (by norm_num) ih

lemma first_double (m i : ℕ) : first (m+1) i = second m i + 2 * first m i := by
  unfold first
  rw [show H (m+1) = 2*H m by unfold H; ring]
  exact doubleD A _ _ _ _

lemma refined (m i : ℕ) (hm : 0 < m) :
    (2 : ℤ)^(m+7) ∣ first m i - 3 * 2^(m+5) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [first_double]
    by_cases hz : m = 0
    · subst m
      have h1 := first_zero i
      have h2 := second_zero i
      change (256 : ℤ) ∣ second 0 i + 2 * first 0 i - 192
      omega
    have hs := dvd_trans (pow_dvd_pow (2 : ℤ) (by omega : m+1+7 ≤ 2*m+7))
      (second_bound m i)
    rw [show second m i + 2 * first m i - 3 * 2^(m+1+5) =
      second m i + 2 * (first m i - 3 * 2^(m+5)) by ring]
    apply dvd_add hs
    rw [show m+1+7 = m+7+1 by omega, pow_succ']
    exact twice (ih (by omega))

def B (i : ℕ) := Bpm (24*i+14)

lemma strong (m i : ℕ) (hm : 0 < m) :
    Bpm (24*2^m + 24*i+14) ≡ B i + 3 * 2^(m+5) [ZMOD 2^(m+7)] := by
  apply Int.ModEq.symm
  rw [Int.modEq_iff_dvd]
  have hr := refined m i hm
  unfold first D at hr
  simp only [row0, ← bell, X, H] at hr
  unfold B
  rw [show 24*2^m+24*i+14 = 24*i+14+24*2^m by omega, ← sub_sub]
  exact hr

lemma weak (m i : ℕ) (hm : 0 < m) :
    Bpm (24*2^m + 24*i+14) ≡ B i + 2^(m+5) [ZMOD 2^(m+6)] := by
  refine ((strong m i hm).of_dvd (pow_dvd_pow _ (by omega : m+6 ≤ m+7))).trans ?_
  rw [Int.modEq_iff_dvd]
  exact ⟨-1, by ring⟩

lemma parity {x M : ℤ} (hM : M ≠ 0) :
    M*2 ∣ x+M ↔ M ∣ x ∧ ¬ M*2 ∣ x := by
  by_cases hx : M ∣ x
  · obtain ⟨z, rfl⟩ := hx
    rw [← mul_add_one, mul_dvd_mul_iff_left hM, mul_dvd_mul_iff_left hM]
    exact ⟨fun h => ⟨dvd_mul_right _ _, by omega⟩, fun h => by omega⟩
  · have hn : ¬ M*2 ∣ x+M := by
      intro h
      exact hx ((dvd_add_left (dvd_refl M)).mp (dvd_trans (dvd_mul_right M 2) h))
    simp [hx, hn]

lemma upper (m i : ℕ) (hm : 0 < m) :
    (2 : ℤ)^(m+1+5) ∣ B (i+2^m) ↔ (2 : ℤ)^(m+5) ∣ B i ∧ ¬ (2 : ℤ)^(m+1+5) ∣ B i := by
  have hw : B (i+2^m) ≡ B i + 2^(m+5) [ZMOD 2^(m+1+5)] := by
    unfold B
    rw [show 24*(i+2^m)+14 = 24*2^m+24*i+14 by ring]
    exact weak m i hm
  rw [hw.dvd_iff, show m+1+5 = m+5+1 by omega, pow_succ]
  exact parity (by positivity)

/- At level m exactly one index in the full residue interval passes
the divisibility threshold. The two lifts exchange parity after division. -/
lemma unique (m : ℕ) (hm : 0 < m) :
    ∃ y : ℕ, 0 < y ∧ y < 2^m ∧
      ∀ i : ℕ, i < 2^m → ((2 : ℤ)^(m+5) ∣ B i ↔ i = y) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hz : m = 0
    · subst m
      refine ⟨1, by decide, by decide, ?_⟩
      intro i hi
      change i < 2 at hi
      interval_cases i
      · change (64 : ℤ) ∣ Bpm 14 ↔ (0 : ℕ) = 1
        rw [bell]
        decide +kernel
      · change (64 : ℤ) ∣ Bpm 38 ↔ (1 : ℕ) = 1
        rw [bell, Int.dvd_iff_emod_eq_zero]
        exact iff_of_true initial.2.2 rfl
    have hpos : 0 < m := by omega
    obtain ⟨y, hy, hy', key⟩ := ih hpos
    let P := fun i => (2 : ℤ)^(m+1+5) ∣ B i
    have lo (i : ℕ) (hi : i < 2^m) : P i ↔ i = y ∧ P y := by
      constructor
      · intro h
        have eq := (key i hi).mp (dvd_trans (pow_dvd_pow _ (by omega : m+5 ≤ m+1+5)) h)
        exact ⟨eq, eq ▸ h⟩
      · rintro ⟨rfl, h⟩
        exact h
    have up (i : ℕ) (hi : i < 2^m) : P (i+2^m) ↔ i = y ∧ ¬ P y := by
      unfold P
      rw [upper m i hpos, key i hi]
      constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl,h⟩
    rw [pow_succ]
    refine ⟨if P y then y else y+2^m, by split <;> omega, by split <;> omega, ?_⟩
    intro i hi
    change P i ↔ _
    by_cases hil : i < 2^m
    · rw [lo i hil]
      by_cases hp : P y
      · rw [if_pos hp, and_iff_left hp]
      · rw [if_neg hp]
        exact iff_of_false (fun h => hp h.2) (by omega)
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 2^m := ⟨i-2^m, by omega⟩
      rw [up j (by omega)]
      by_cases hp : P y
      · rw [if_pos hp]
        exact iff_of_false (fun h => h.2 hp) (by omega)
      · rw [if_neg hp, and_iff_left hp, Nat.add_right_cancel_iff]

end BellProof

open BellProof

theorem OMA.solution : type_of% @OMA.S_mo_334850_c2.main := by
  intro m hm
  refine ⟨?_, fun i => strong m i hm⟩
  obtain ⟨y, hy, hy', key⟩ := BellProof.unique m hm
  refine ⟨y, Finset.mem_Icc.mpr ⟨hy, by omega⟩, ?_, weak m y hm⟩
  intro i hi hne
  have hlt := (Finset.mem_Icc.mp hi).2
  exact ⟨m+5, (key y hy').mpr rfl, fun h => hne ((key i (by omega)).mp h)⟩
