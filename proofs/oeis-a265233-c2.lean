import OMAStatements.S_oeis_a265233_c2

/-!
# A265233: proof of Mathar's recurrence for n >= 4

1. For n >= 1 every array without the ordering condition is a relabelling of exactly one ordered
   array, so 6 a(n) is the number U(n) of arrays without that condition.
2. The column weights add up to (x+y)(y+z)(z+x) + 4xyz, so U(n) = Sum_k C(n,k) 4^(n-k) f(k) with
   the Franel numbers f(k) = Sum_j C(k,j)^3.
3. Franel's recurrence is proved by a telescoping certificate and carried through the binomial
   transform.
-/

namespace OMA.P_oeis_a265233_c2

open Finset OMA.S_oeis_a265233_c2

/-! ### Franel numbers -/

def f (k : ℕ) : ℚ := ∑ j ∈ range (k + 1), (k.choose j : ℚ) ^ 3

lemma f_ext (k N : ℕ) (h : k + 1 ≤ N) : f k = ∑ j ∈ range N, (k.choose j : ℚ) ^ 3 := by
  unfold f
  refine sum_subset (range_subset_range.2 h) fun j _ hj => ?_
  have : k < j := by simpa [Nat.lt_succ_iff] using hj
  simp [Nat.choose_eq_zero_of_lt this]

def q (m j : ℚ) : ℚ := -4 - 22 * m - 32 * m ^ 2 - 14 * m ^ 3 + (12 + 39 * m + 27 * m ^ 2) * j
  - (12 + 18 * m) * j ^ 2 + 4 * j ^ 3

def H (m : ℕ) : ℕ → ℚ
  | 0 => 0
  | j + 1 => q m (j + 1) * (m.choose j : ℚ) ^ 3

lemma cert (k j : ℕ) (hj : j ≤ k + 2) :
    ((k : ℚ) + 1) * (k + 2) ^ 2 * ((k + 2).choose j : ℚ) ^ 3
      - (7 * ((k : ℚ) + 1) ^ 2 + 7 * (k + 1) + 2) * (k + 1) * ((k + 1).choose j : ℚ) ^ 3
      - 8 * ((k : ℚ) + 1) ^ 3 * (k.choose j : ℚ) ^ 3 = H (k + 1) (j + 1) - H (k + 1) j := by
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℚ) + 2 ≠ 0 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℚ, s = ((k + 2).choose j : ℚ) / (k + 2) := ⟨_, rfl⟩
  have e2 : ((k + 2).choose j : ℚ) = (k + 2) * s := by rw [hs]; field_simp
  have e1 : ((k + 1).choose j : ℚ) = (k + 2 - j) * s := by
    have h := Nat.choose_mul_succ_eq (k + 1) j
    have h' : ((k + 1).choose j : ℚ) * (k + 1 + 1) = (k + 2).choose j * ((k + 2 : ℕ) - j : ℚ) := by
      rw [← Nat.cast_sub hj]; exact_mod_cast h
    push_cast at h'
    rw [e2] at h'
    apply mul_right_cancel₀ hk2
    linear_combination h'
  have e0 : (k.choose j : ℚ) * (k + 1) = (k + 1 - j) * ((k + 2 - j) * s) := by
    rcases Nat.lt_or_ge (k + 1) j with h | h
    · have : j = k + 2 := by omega
      subst this
      rw [Nat.choose_eq_zero_of_lt (by omega)]; push_cast; ring
    · have h1 := Nat.choose_mul_succ_eq k j
      have h' : (k.choose j : ℚ) * (k + 1) = (k + 1).choose j * ((k + 1 : ℕ) - j : ℚ) := by
        rw [← Nat.cast_sub h]; exact_mod_cast h1
      rw [e1] at h'; push_cast at h'
      linear_combination h'
  have e0' : ((k : ℚ) + 1) ^ 3 * (k.choose j : ℚ) ^ 3 = ((k + 1 - j) * ((k + 2 - j) * s)) ^ 3 := by
    rw [← e0]; ring
  have eH : H (k + 1) j = q (k + 1) j * (j * s) ^ 3 := by
    cases j with
    | zero => simp [H]
    | succ i =>
      have h := Nat.add_one_mul_choose_eq (k + 1) i
      have h' : ((k : ℚ) + 1 + 1) * (k + 1).choose i = (k + 2).choose (i + 1) * (i + 1) := by
        exact_mod_cast h
      have : ((k + 1).choose i : ℚ) = (i + 1) * s := by
        apply mul_left_cancel₀ hk2
        rw [e2] at h'
        linear_combination h'
      simp only [H]
      rw [this]; push_cast; ring
  rw [eH, show 8 * ((k : ℚ) + 1) ^ 3 * (k.choose j : ℚ) ^ 3
    = 8 * (((k : ℚ) + 1) ^ 3 * (k.choose j : ℚ) ^ 3) by ring, e0']
  simp only [H]
  rw [e1, e2]
  unfold q
  push_cast
  ring

lemma franel (k : ℕ) : ((k : ℚ) + 2) ^ 2 * f (k + 2) =
    (7 * ((k : ℚ) + 1) ^ 2 + 7 * (k + 1) + 2) * f (k + 1) + 8 * ((k : ℚ) + 1) ^ 2 * f k := by
  have h := sum_range_sub (H (k + 1)) (k + 3)
  rw [← sum_congr rfl fun j hj => cert k j (by have := mem_range.1 hj; omega)] at h
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← f_ext (k + 2) (k + 3) le_rfl, ← f_ext (k + 1) (k + 3) (by omega),
    ← f_ext k (k + 3) (by omega)] at h
  have h0 : H (k + 1) (k + 3) = 0 := by
    simp [H, Nat.choose_eq_zero_of_lt (show k + 1 < k + 2 by omega)]
  rw [h0] at h
  have hk : (k : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ hk
  simp only [H] at h
  linear_combination h

/-! ### Binomial transform -/

def B (g : ℕ → ℚ) (n : ℕ) : ℚ := ∑ k ∈ range (n + 1), (n.choose k : ℚ) * 4 ^ (n - k) * g k

lemma B_shift (g : ℕ → ℚ) (n : ℕ) : B (fun k => g (k + 1)) n = B g (n + 1) - 4 * B g n := by
  have h1 : B g (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℚ) * 4 ^ (n - k) * g (k + 1)
      + ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℚ) * 4 ^ (n - k) * g (k + 1)
      + 4 ^ (n + 1) * g 0 := by
    unfold B
    rw [sum_range_succ', ← sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ', Nat.add_sub_add_right]; push_cast; ring
    · simp
  have h2 : 4 * B g n = ∑ k ∈ range (n + 1), (n.choose (k + 1) : ℚ) * 4 ^ (n - k) * g (k + 1)
      + 4 ^ (n + 1) * g 0 := by
    unfold B
    rw [sum_range_succ', sum_range_succ (fun k => (n.choose (k + 1) : ℚ) * 4 ^ (n - k) * g (k + 1)),
      mul_add, mul_sum]
    congr 1
    · rw [Nat.choose_succ_self]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun k hk => ?_
      have hk' := mem_range.1 hk
      rw [show n - k = n - (k + 1) + 1 by omega, pow_succ]; ring
    · simp [pow_succ]; ring
  rw [h1, h2]; unfold B; ring

lemma B_mul (g : ℕ → ℚ) (n : ℕ) :
    B (fun k => k * g k) (n + 1) = (n + 1) * B (fun k => g (k + 1)) n := by
  unfold B
  rw [sum_range_succ', mul_sum]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine sum_congr rfl fun k _ => ?_
  have h : ((n : ℚ) + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  rw [Nat.add_sub_add_right]; push_cast
  linear_combination (-(4 : ℚ) ^ (n - k) * g (k + 1)) * h

def hh (k : ℕ) : ℚ := k * f (k - 1)

lemma franel' (k : ℕ) : ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) * f (k + 1)) =
    7 * (k * (k * f k)) + 7 * (k * f k) + 2 * f k + 8 * (k * hh k) := by
  cases k with
  | zero => simp [f, hh, sum_range_succ]; norm_num
  | succ k =>
    have := franel k
    simp only [hh, Nat.add_sub_cancel]
    push_cast
    linear_combination this

lemma B_rec (N : ℕ) : ((N : ℚ) + 3) ^ 2 * B f (N + 3)
    + (-19 * ((N : ℚ) + 3) ^ 2 + 19 * (N + 3) - 6) * B f (N + 2)
    + 96 * ((N : ℚ) + 2) ^ 2 * B f (N + 1) - 144 * ((N : ℚ) + 2) * (N + 1) * B f N = 0 := by
  have v : ∀ n : ℕ, B (fun k => k * f k) (n + 1) = (n + 1) * (B f (n + 1) - 4 * B f n) := by
    intro n; rw [B_mul, B_shift]
  have w : ∀ n : ℕ, B (fun k => k * (k * f k)) (n + 1) =
      (n + 1) * (B (fun k => k * f k) (n + 1) - 4 * B (fun k => k * f k) n) := by
    intro n; rw [B_mul (fun k => k * f k), B_shift (fun k => k * f k)]
  have y : ∀ n : ℕ, B hh (n + 1) = (n + 1) * B f n := by
    intro n
    have := B_mul (fun k => f (k - 1)) n
    simp only [Nat.add_sub_cancel] at this
    exact this
  have z : ∀ n : ℕ, B (fun k => k * hh k) (n + 1) = (n + 1) * (B hh (n + 1) - 4 * B hh n) := by
    intro n; rw [B_mul, B_shift]
  have key := B_shift (fun k => k * (k * f k)) (N + 2)
  have lin : B (fun k => ((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) * f (k + 1))) (N + 2) =
      7 * B (fun k => k * (k * f k)) (N + 2) + 7 * B (fun k => k * f k) (N + 2) + 2 * B f (N + 2)
        + 8 * B (fun k => k * hh k) (N + 2) := by
    unfold B
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [franel']; ring
  rw [lin] at key
  have w3 := w (N + 2)
  have w2 := w (N + 1)
  have v3 := v (N + 2)
  have v2 := v (N + 1)
  have v1 := v N
  have z2 := z (N + 1)
  have y2 := y (N + 1)
  have y1 := y N
  simp only [show N + 2 + 1 = N + 3 by ring, show N + 1 + 1 = N + 2 by ring] at *
  rw [w3, w2, z2, v3, v2, v1, y2, y1] at key
  push_cast at key
  linear_combination -key

/-! ### Counting arrays without the ordering condition -/

def Free (n : ℕ) (A : Fin 3 → Fin n → Fin 3) : Prop :=
  (∀ v : Fin 3, (univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card = n) ∧
  (∀ (r : Fin 2) (j : Fin n), A r.castSucc j ≠ A r.succ j)

instance (n : ℕ) : DecidablePred (Free n) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

def U (n : ℕ) : ℕ := Fintype.card {A : Fin 3 → Fin n → Fin 3 // Free n A}

def cols : Finset (Fin 3 → Fin 3) := univ.filter fun c => ∀ r : Fin 2, c r.castSucc ≠ c r.succ

open MvPolynomial in
lemma col_sum : ∑ c ∈ cols, ∏ r, (X (c r) : MvPolynomial (Fin 3) ℚ) =
    (X 0 + X 1) * (X 1 + X 2) * (X 2 + X 0) + 4 * (X 0 * X 1 * X 2) := by
  have : cols = {![0,1,0], ![0,1,2], ![0,2,0], ![0,2,1], ![1,0,1], ![1,0,2], ![1,2,0], ![1,2,1],
      ![2,0,1], ![2,0,2], ![2,1,0], ![2,1,2]} := by decide
  rw [this]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp only [Fin.prod_univ_three, Matrix.cons_val]
  ring

noncomputable def tgt (n : ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => n

noncomputable def cnt {n : ℕ} (x : Fin n → Fin 3 → Fin 3) : Fin 3 →₀ ℕ :=
  ∑ j, ∑ r, Finsupp.single (x j r) 1

lemma cnt_apply {n : ℕ} (x : Fin n → Fin 3 → Fin 3) (v : Fin 3) :
    cnt x v = (univ.filter fun p : Fin 3 × Fin n => x p.2 p.1 = v).card := by
  unfold cnt
  rw [card_filter, Fintype.sum_prod_type_right]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

open MvPolynomial in
lemma U_coeff (n : ℕ) : (U n : ℚ) = coeff (tgt n)
    (((X 0 + X 1) * (X 1 + X 2) * (X 2 + X 0) + 4 * (X 0 * X 1 * X 2) :
      MvPolynomial (Fin 3) ℚ) ^ n) := by
  rw [← col_sum]
  have hp : (∑ c ∈ cols, ∏ r, (X (c r) : MvPolynomial (Fin 3) ℚ)) ^ n =
      ∏ _j : Fin n, ∑ c ∈ cols, ∏ r, (X (c r) : MvPolynomial (Fin 3) ℚ) := by simp
  rw [hp, prod_univ_sum, coeff_sum]
  have hm : ∀ x : Fin n → Fin 3 → Fin 3, ∏ j, ∏ r, (X (x j r) : MvPolynomial (Fin 3) ℚ) =
      monomial (cnt x) 1 := by
    intro x
    unfold cnt
    rw [monomial_sum_one]
    refine prod_congr rfl fun j _ => ?_
    rw [monomial_sum_one]
    rfl
  simp only [hm, coeff_monomial]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  congr 1
  unfold U
  rw [Fintype.card_subtype]
  refine card_bij' (fun A _ => fun j r => A r j) (fun x _ => fun r j => x j r) ?_ ?_ ?_ ?_
  · intro A hA
    have hA' : Free n A := by simpa using hA
    rw [mem_filter, Fintype.mem_piFinset]
    refine ⟨fun j => by simpa [cols] using fun r => hA'.2 r j, ?_⟩
    ext v
    rw [cnt_apply]
    exact hA'.1 v
  · intro x hx
    rw [mem_filter, Fintype.mem_piFinset] at hx
    rw [mem_filter]
    refine ⟨mem_univ _, fun v => ?_, fun r j => ?_⟩
    · have := DFunLike.congr_fun hx.2 v
      rw [cnt_apply] at this
      exact this
    · have := hx.1 j
      simp only [cols, mem_filter] at this
      exact this.2 r
  · intro A _; rfl
  · intro x _; rfl

open MvPolynomial in
lemma mono3 (a b c : ℕ) : (X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) ℚ) =
    monomial (Finsupp.equivFunOnFinite.symm ![a, b, c]) 1 := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, monomial_mul]
  have h : Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c =
      Finsupp.equivFunOnFinite.symm ![a, b, c] := by
    ext i; fin_cases i <;> simp
  rw [h]; simp

lemma tgt_iff (a b c n : ℕ) :
    Finsupp.equivFunOnFinite.symm ![a, b, c] = tgt n ↔ a = n ∧ b = n ∧ c = n := by
  unfold tgt
  rw [Equiv.apply_eq_iff_eq, funext_iff]
  simp [Fin.forall_fin_succ]

open MvPolynomial in
lemma U_eq (n : ℕ) : (U n : ℚ) = B f n := by
  rw [U_coeff, add_pow, coeff_sum]
  unfold B
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ n := by have := mem_range.1 hk; omega
  have ex : ((X 0 + X 1) * (X 1 + X 2) * (X 2 + X 0) : MvPolynomial (Fin 3) ℚ) ^ k *
      (4 * (X 0 * X 1 * X 2)) ^ (n - k) * (n.choose k : MvPolynomial (Fin 3) ℚ) =
      ∑ a ∈ range (k + 1), ∑ c ∈ range (k + 1), ∑ b ∈ range (k + 1),
        C ((n.choose k : ℚ) * 4 ^ (n - k) * (k.choose a * k.choose b * k.choose c)) *
          monomial (Finsupp.equivFunOnFinite.symm
            ![a + (k - c) + (n - k), (k - a) + b + (n - k), (k - b) + c + (n - k)]) 1 := by
    rw [mul_pow, mul_pow, add_pow, add_pow, add_pow, sum_mul_sum, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_mul, sum_mul, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    rw [← mono3]
    simp only [map_mul, map_pow, map_natCast, map_ofNat]
    ring
  rw [ex]
  simp only [coeff_sum, coeff_C_mul, coeff_monomial, tgt_iff]
  unfold f
  rw [mul_sum]
  refine sum_congr rfl fun a ha => ?_
  have ha' : a ≤ k := by have := mem_range.1 ha; omega
  rw [sum_eq_single a, sum_eq_single a]
  · rw [if_pos (by omega)]; ring
  · intro c hc hne
    have hc' : c ≤ k := by have := mem_range.1 hc; omega
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd ha h
  · intro b hb hne
    have hb' : b ≤ k := by have := mem_range.1 hb; omega
    refine sum_eq_zero fun c hc => ?_
    have hc' : c ≤ k := by have := mem_range.1 hc; omega
    rw [if_neg (by omega), mul_zero]
  · intro h; exact absurd ha h

/-! ### Relabelling -/

def pos {n : ℕ} (p : Fin 3 × Fin n) : ℕ := (p.1 : ℕ) * n + p.2

lemma pos_inj {n : ℕ} {p p' : Fin 3 × Fin n} (h : pos p = pos p') : p = p' := by
  obtain ⟨r, j⟩ := p
  obtain ⟨r', j'⟩ := p'
  simp only [pos] at h
  have hj := j.2
  have hj' := j'.2
  have hn : 0 < n := by omega
  have h1 : (r : ℕ) = r' := by
    have a1 : ((r : ℕ) * n + j) / n = r := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj, add_zero]
    have a2 : ((r' : ℕ) * n + j') / n = r' := by
      rw [mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt hj', add_zero]
    rw [← a1, ← a2, h]
  have h2 : (j : ℕ) = j' := by rw [h1] at h; omega
  rw [Prod.mk.injEq]
  exact ⟨Fin.ext h1, Fin.ext h2⟩

noncomputable def tau {n : ℕ} (A : Fin 3 → Fin n → Fin 3) (v : Fin 3) : ℕ :=
  sInf {t | ∃ p : Fin 3 × Fin n, pos p = t ∧ A p.1 p.2 = v}

def Onto {n : ℕ} (A : Fin 3 → Fin n → Fin 3) : Prop := ∀ v, ∃ p : Fin 3 × Fin n, A p.1 p.2 = v

lemma tau_spec {n : ℕ} {A : Fin 3 → Fin n → Fin 3} (h : Onto A) (v : Fin 3) :
    ∃ p : Fin 3 × Fin n, pos p = tau A v ∧ A p.1 p.2 = v := by
  obtain ⟨p, hp⟩ := h v
  exact Nat.sInf_mem (s := {t | ∃ p : Fin 3 × Fin n, pos p = t ∧ A p.1 p.2 = v}) ⟨_, p, rfl, hp⟩

lemma tau_le {n : ℕ} {A : Fin 3 → Fin n → Fin 3} (p : Fin 3 × Fin n) :
    tau A (A p.1 p.2) ≤ pos p := Nat.sInf_le ⟨p, rfl, rfl⟩

lemma tau_inj {n : ℕ} {A : Fin 3 → Fin n → Fin 3} (h : Onto A) : Function.Injective (tau A) := by
  intro u v huv
  obtain ⟨p, hp, hu⟩ := tau_spec h u
  obtain ⟨p', hp', hv⟩ := tau_spec h v
  have : p = p' := pos_inj (by rw [hp, hp', huv])
  rw [← hu, ← hv, this]

def Ordered (n : ℕ) (A : Fin 3 → Fin n → Fin 3) : Prop :=
  ∀ (r : Fin 3) (j : Fin n), (A r j : ℕ) ≤
    (univ.filter fun p : Fin 3 × Fin n =>
      (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j).sup fun p => (A p.1 p.2 : ℕ) + 1

lemma ordered_iff {n : ℕ} {A : Fin 3 → Fin n → Fin 3} (h : Onto A) :
    Ordered n A ↔ StrictMono (tau A) := by
  constructor
  · intro ho
    have step : ∀ t : ℕ, ∀ p : Fin 3 × Fin n, pos p = t → ∀ w : Fin 3, w ≤ A p.1 p.2 →
        ∃ p' : Fin 3 × Fin n, pos p' ≤ t ∧ A p'.1 p'.2 = w := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro p hp w hw
        rcases hw.eq_or_lt with e | l
        · exact ⟨p, hp.le, e.symm⟩
        · have h1 := ho p.1 p.2
          have l' : (w : ℕ) < A p.1 p.2 := l
          obtain ⟨b, hb, hb'⟩ := (Finset.lt_sup_iff).1 (lt_of_lt_of_le l' h1)
          have hb2 : pos b < pos p := (mem_filter.1 hb).2
          obtain ⟨p', h2, h3⟩ := ih (pos b) (by omega) b rfl w (by
            show (w : ℕ) ≤ A b.1 b.2
            omega)
          exact ⟨p', by omega, h3⟩
    intro u v huv
    obtain ⟨p, hp, hv⟩ := tau_spec h v
    obtain ⟨p', h1, h2⟩ := step _ p rfl u (by rw [hv]; exact huv.le)
    have h3 := tau_le (A := A) p'
    rw [h2] at h3
    exact lt_of_le_of_ne (by omega) fun e => huv.ne (tau_inj h e)
  · intro hm r j
    rcases Nat.eq_zero_or_pos (A r j : ℕ) with h0 | h0
    · omega
    · have hlt : (A r j : ℕ) - 1 < 3 := by have := (A r j).2; omega
      obtain ⟨p, hp, hv⟩ := tau_spec h ⟨(A r j : ℕ) - 1, hlt⟩
      have h1 : tau A ⟨(A r j : ℕ) - 1, hlt⟩ < tau A (A r j) :=
        hm (show (A r j : ℕ) - 1 < A r j by omega)
      have h2 := tau_le (A := A) (r, j)
      have h3 : pos p < pos (r, j) := by
        simp only at h2
        omega
      have h4 := Finset.le_sup (f := fun p : Fin 3 × Fin n => (A p.1 p.2 : ℕ) + 1)
        (mem_filter.2 ⟨mem_univ p, h3⟩ : p ∈ univ.filter fun p : Fin 3 × Fin n =>
          (p.1 : ℕ) * n + p.2 < (r : ℕ) * n + j)
      refine le_trans ?_ h4
      have h5 : (A p.1 p.2 : ℕ) = (A r j : ℕ) - 1 := by rw [hv]
      show (A r j : ℕ) ≤ (A p.1 p.2 : ℕ) + 1
      omega

lemma onto_of_free {n : ℕ} (hn : 1 ≤ n) {A : Fin 3 → Fin n → Fin 3} (h : Free n A) : Onto A := by
  intro v
  have h1 := h.1 v
  obtain ⟨p, hp⟩ := card_pos.1 (by rw [h1]; omega :
    0 < (univ.filter fun p : Fin 3 × Fin n => A p.1 p.2 = v).card)
  exact ⟨p, (mem_filter.1 hp).2⟩

def rel {n : ℕ} (s : Equiv.Perm (Fin 3)) (A : Fin 3 → Fin n → Fin 3) : Fin 3 → Fin n → Fin 3 :=
  fun r j => s (A r j)

lemma rel_free {n : ℕ} (s : Equiv.Perm (Fin 3)) {A : Fin 3 → Fin n → Fin 3} (h : Free n A) :
    Free n (rel s A) := by
  refine ⟨fun v => ?_, fun r j e => h.2 r j (s.injective e)⟩
  refine Eq.trans ?_ (h.1 (s.symm v))
  congr 1
  ext p
  constructor
  · intro hp
    exact mem_filter.2 ⟨mem_univ _, (Equiv.eq_symm_apply s).2 (mem_filter.1 hp).2⟩
  · intro hp
    exact mem_filter.2 ⟨mem_univ _, (Equiv.eq_symm_apply s).1 (mem_filter.1 hp).2⟩

lemma tau_rel {n : ℕ} (s : Equiv.Perm (Fin 3)) (A : Fin 3 → Fin n → Fin 3) (v : Fin 3) :
    tau (rel s A) (s v) = tau A v := by
  unfold tau rel
  simp

lemma valid_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin 3 → Fin n → Fin 3) :
    Valid n A ↔ Free n A ∧ StrictMono (tau A) := by
  constructor
  · intro h
    have hf : Free n A := ⟨h.1, h.2.1⟩
    exact ⟨hf, (ordered_iff (onto_of_free hn hf)).1 h.2.2⟩
  · intro h
    exact ⟨h.1.1, h.1.2, (ordered_iff (onto_of_free hn h.1)).2 h.2⟩

lemma six (n : ℕ) (hn : 1 ≤ n) : U n = 6 * a n := by
  classical
  have e : Equiv.Perm (Fin 3) × {A : Fin 3 → Fin n → Fin 3 // Valid n A} ≃
      {A : Fin 3 → Fin n → Fin 3 // Free n A} := by
    refine Equiv.ofBijective
      (fun x => ⟨rel x.1 x.2.1, rel_free x.1 ((valid_iff hn _).1 x.2.2).1⟩) ⟨?_, ?_⟩
    · rintro ⟨s, A, hA⟩ ⟨s', A', hA'⟩ h
      have h1 : rel s A = rel s' A' := congrArg Subtype.val h
      have m1 := ((valid_iff hn _).1 hA).2
      have m2 := ((valid_iff hn _).1 hA').2
      have i1 := tau_inj (onto_of_free hn (rel_free s ((valid_iff hn _).1 hA).1))
      have c1 : tau (rel s A) ∘ s = tau A := funext fun v => tau_rel s A v
      have c2 : tau (rel s A) ∘ s' = tau A' := by rw [h1]; exact funext fun v => tau_rel s' A' v
      have c3 : tau (rel s A) ∘ s = tau (rel s A) ∘ s' :=
        Tuple.unique_monotone (by rw [c1]; exact m1.monotone) (by rw [c2]; exact m2.monotone)
      have hs : s = s' := Equiv.ext fun v => i1 (congrFun c3 v)
      subst hs
      have hAA : A = A' := by
        funext r j
        exact s.injective (congrFun (congrFun h1 r) j)
      subst hAA
      rfl
    · rintro ⟨A, hA⟩
      let s := Tuple.sort (tau A)
      have hf := rel_free s.symm hA
      have hm : StrictMono (tau (rel s.symm A)) := by
        have h1 : tau (rel s.symm A) = tau A ∘ s := by
          funext v
          have := tau_rel s.symm A (s v)
          simpa using this
        rw [h1]
        exact (Tuple.monotone_sort (tau A)).strictMono_of_injective
          ((tau_inj (onto_of_free hn hA)).comp s.injective)
      refine ⟨(s, ⟨rel s.symm A, (valid_iff hn _).2 ⟨hf, hm⟩⟩), ?_⟩
      apply Subtype.ext
      funext r j
      simp [rel]
  have h := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] at h
  unfold U a
  rw [← h]
  rfl

end OMA.P_oeis_a265233_c2

open OMA.S_oeis_a265233_c2 OMA.P_oeis_a265233_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a265233_c2.main := by
  intro n hn
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  have h := B_rec N
  have e : ∀ m : ℕ, 1 ≤ m → B f m = 6 * (a m : ℚ) := by
    intro m hm; rw [← U_eq, six m hm]; push_cast; ring
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at h
  rw [show N + 3 - 1 = N + 2 by omega, show N + 3 - 2 = N + 1 by omega, Nat.add_sub_cancel]
  rw [← @Int.cast_inj ℚ]
  push_cast
  linear_combination h / 6
