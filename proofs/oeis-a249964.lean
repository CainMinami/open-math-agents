import OMAStatements.S_oeis_a249964

/-!
A249964 by the threshold-chain idea of @Salofe's proof of A250064 (PR #23285).
Conjecture: Colin Barker (2017); registered statement: @VashaTS.
An array is the chain of its upper threshold sets `{p | v < x p}`, and the window condition only compares
consecutive sets (`key`). So the number of arrays is a polynomial of degree 9 in `n` (`z`), and the kernel
computes its differences at `0` (`dk`).
-/

namespace OMA.A249964

open OMA.S_oeis_a249964 PowerSeries Classical fwdDiff
open Finset hiding mk

/-- Upper threshold set. -/
def B (x : Fin 9 → ℕ) (v : ℕ) : Finset (Fin 9) := {p | v < x p}

/-- Number of elements of `T` in window `i`. -/
def cnt (i : ℕ) (T : Finset (Fin 9)) : ℕ := #{p ∈ T | i ≤ p.val ∧ p.val < i + 6}

/-- Two consecutive upper threshold sets `V ⊆ U` are allowed. -/
def K (V U : Finset (Fin 9)) : Prop := ∀ i < 4, 5 ≤ cnt i U → 4 ≤ cnt i V

/-- Maps into `0..n` with support `U` whose consecutive threshold sets are allowed. -/
noncomputable def F (U : Finset (Fin 9)) (n : ℕ) : ℕ :=
  #{x ∈ Fintype.piFinset fun _ : Fin 9 => range (n + 1) | B x 0 = U ∧ ∀ v, K (B x (v + 1)) (B x v)}

/-- "max over two = min over the rest = v" in terms of the two threshold counts at `v`. -/
lemma win (y : Fin 6 → ℕ) (v : ℕ) :
    (∃ S ∈ (univ : Finset (Fin 6)).powersetCard 2, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
      (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v) ↔
    ¬ (5 ≤ #{t | v ≤ y t} → 4 ≤ #{t | v < y t}) := by
  constructor
  · rintro ⟨S, hS, h1, ⟨t, ht, e⟩, h2, u, hu, e'⟩
    have hc : #Sᶜ = 4 := by simp [card_compl, (mem_powersetCard.1 hS).2]
    have h3 : #(insert t Sᶜ) ≤ #{t | v ≤ y t} := card_le_card fun s hs => by
      have := h2 s
      grind [mem_compl]
    have h4 : #{t | v < y t} ≤ #(Sᶜ.erase u) := card_le_card fun s hs => by
      have := h1 s
      grind [mem_compl]
    rw [card_insert_of_notMem (by simpa)] at h3
    rw [card_erase_of_mem (by simpa)] at h4
    omega
  · intro h
    obtain ⟨R, h1, h2, h3⟩ := exists_subsuperset_card_eq (n := 4)
      (show ({t | v < y t} : Finset _) ⊆ ({t | v ≤ y t} : Finset _) from fun t => by grind [mem_compl])
      (by omega) (by omega)
    obtain ⟨s, hs⟩ := exists_mem_notMem_of_card_lt_card (by omega : #R < #{t | v ≤ y t})
    obtain ⟨t, ht⟩ := exists_mem_notMem_of_card_lt_card (by omega : #{t | v < y t} < #R)
    exact ⟨Rᶜ, by simp [mem_powersetCard, card_compl, h3], by grind [mem_compl], ⟨s, by grind [mem_compl]⟩, by grind [mem_compl],
      t, by grind [mem_compl]⟩

/-- The condition of the statement, with the common value `v` and the pair as a set. -/
lemma pair (y : Fin 6 → ℕ) : MaxPairEqMinRest y ↔
    ∃ v, ∃ S ∈ (univ : Finset (Fin 6)).powersetCard 2, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
      (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    have hc : 0 < #({i, j}ᶜ : Finset (Fin 6)) := by rw [card_compl, card_pair hij]; decide
    obtain ⟨u, hu, e⟩ := exists_mem_eq_inf _ (card_pos.1 hc) fun k => (y k : WithTop ℕ)
    have le (t) (ht : t ∉ ({i, j} : Finset (Fin 6))) : y u ≤ y t :=
      WithTop.coe_le_coe.1 (e.symm.trans_le (inf_le (mem_compl.2 ht)))
    have h : max (y i) (y j) = y u := WithTop.coe_injective (h.trans e)
    exact ⟨y u, {i, j}, by simp [mem_powersetCard, card_pair hij], by grind, by grind, le, u, mem_compl.1 hu, rfl⟩
  · rintro ⟨v, S, hS, h1, ⟨t, ht, e⟩, h2, u, hu, e'⟩
    obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hS).2
    refine ⟨i, j, hij, ?_⟩
    rw [show max (y i) (y j) = v by grind]
    exact le_antisymm (Finset.le_inf fun k hk => WithTop.coe_le_coe.2 (h2 k (mem_compl.1 hk)))
      (e' ▸ inf_le (mem_compl.2 hu))

/-- Window positions `i + t` counted as positions `p`. -/
lemma wc {n : ℕ} (x : Fin 9 → Fin (n + 1)) (i : Fin 4) (q : ℕ → Prop) [DecidablePred q] :
    #{t | q (window x i t)} = cnt i {p | q (x p)} := by
  refine card_bij (fun t _ => ⟨i + t, by omega⟩) (fun t ht => ?_) (fun s _ t _ h => ?_) fun p hp => ?_
  · simpa [window] using (mem_filter.1 ht).2
  · simpa [Fin.ext_iff] using h
  · simp only [mem_filter, mem_univ, true_and] at hp
    have e : (⟨i + (p - i), by omega⟩ : Fin 9) = p := Fin.ext (by simp; omega)
    exact ⟨⟨p - i, by omega⟩, mem_filter.2 ⟨mem_univ _, by simpa [window, e] using hp.1⟩, e⟩

lemma key {n : ℕ} (x : Fin 9 → Fin (n + 1)) : (∀ s, ¬ MaxPairEqMinRest (window x s)) ↔
    ∀ v, K (B (fun p => x p + 1) (v + 1)) (B (fun p => x p + 1) v) := by
  have e (v) (s : Fin 4) := (win (window x s) v).trans (by rw [wc x s (v ≤ ·), wc x s (v < ·)])
  simp only [pair, K, B, Nat.lt_succ_iff, Nat.succ_lt_succ_iff]
  constructor
  · intro h v i hi
    by_contra hc
    exact h ⟨i, by omega⟩ ⟨v, (e v ⟨i, by omega⟩).2 hc⟩
  · rintro h s ⟨v, H⟩
    exact (e v s).1 H (h v s (by omega))

lemma a_eq (n : ℕ) : a n = F univ (n + 1) := by
  rw [a, F]
  refine card_bij (fun x _ p => (x p : ℕ) + 1) (fun x hx => ?_) (fun x _ y _ h => ?_) fun y hy => ?_
  · simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_range] at hx ⊢
    exact ⟨fun p => by omega, by ext; simp [B], (key x).1 hx⟩
  · exact funext fun p => Fin.ext (by simpa using congrFun h p)
  · simp only [mem_filter, Fintype.mem_piFinset, mem_range] at hy
    have h0 (p) : 0 < y p := by simpa [B] using hy.2.1.ge (mem_univ p)
    have e : (fun p => y p - 1 + 1) = y := funext fun p => Nat.sub_add_cancel (h0 p)
    refine ⟨fun p => ⟨y p - 1, by have := hy.1 p; omega⟩, ?_, e⟩
    simp only [mem_filter, mem_univ, true_and]
    refine (key _).2 fun v => ?_
    have := hy.2.2 v
    rw [← e] at this
    exact this

/-- Strip one level: `x ↦ x - 1`. -/
lemma f_succ (U : Finset (Fin 9)) (n : ℕ) :
    F U (n + 1) = ∑ V ∈ U.powerset with K V U, F V n := by
  rw [F, card_eq_sum_card_fiberwise (f := (B · 1)) (t := {V ∈ U.powerset | K V U})]
  · refine sum_congr rfl fun V hV => ?_
    rw [mem_filter, mem_powerset] at hV
    have b1 (x v) : B (fun p => x p - 1) v = B x (v + 1) := by ext; simp [B]; omega
    have b2 (y v) (h : B y 0 = V) : B (fun p => if p ∈ U then y p + 1 else 0) (v + 1) = B y v := by
      ext p
      have : 0 < y p → p ∈ U := fun hp => hV.1 (h ▸ by simpa [B])
      by_cases p ∈ U <;> simp_all [B]
    have b3 (y : Fin 9 → ℕ) : B (fun p => if p ∈ U then y p + 1 else 0) 0 = U := by
      ext p
      by_cases h : p ∈ U <;> simp [B, h]
    refine card_nbij' (fun x p => x p - 1) (fun y p => if p ∈ U then y p + 1 else 0) ?_ ?_ ?_ ?_ <;>
      intro x hx <;>
      simp only [coe_filter, mem_filter, Set.mem_setOf_eq, Fintype.mem_piFinset, mem_range] at hx ⊢
    · simp only [b1]
      exact ⟨fun p => by have := hx.1.1 p; omega, hx.2, fun v => hx.1.2.2 (v + 1)⟩
    · refine ⟨⟨fun p => by have := hx.1 p; split_ifs <;> omega, b3 x, ?_⟩, by rw [b2 x 0 hx.2.1, hx.2.1]⟩
      rintro (_ | v)
      · rw [b2 x 0 hx.2.1, b3, hx.2.1]
        exact hV.2
      · rw [b2 x _ hx.2.1, b2 x _ hx.2.1]
        exact hx.2.2 v
    · funext p
      have : p ∈ U ↔ 0 < x p := by rw [← hx.1.2.1]; simp [B]
      split_ifs <;> grind
    · funext p
      have : p ∈ V ↔ 0 < x p := by rw [← hx.2.1]; simp [B]
      have := @hV.1 p
      split_ifs <;> grind
  · intro x hx
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_powerset] at hx ⊢
    exact ⟨hx.2.1 ▸ fun p => by simp [B]; omega, hx.2.1 ▸ hx.2.2 0⟩

/-- No window nearly full: no condition is left. -/
lemma closed (U : Finset (Fin 9)) (n : ℕ) (h : n = 0 ∨ ∀ i < 4, cnt i U < 5) :
    F U n = n ^ #U := by
  have : F U n = #(Fintype.piFinset fun p => if p ∈ U then Icc 1 n else {0}) := by
    refine congrArg card (ext fun x => ?_)
    simp only [mem_filter, Fintype.mem_piFinset, mem_range]
    constructor
    · rintro ⟨h1, rfl, -⟩ p
      have := h1 p
      by_cases hp : 0 < x p <;> simp [B, hp] <;> omega
    · intro hx
      have hx (p) : p ∈ U ∧ 1 ≤ x p ∧ x p ≤ n ∨ p ∉ U ∧ x p = 0 := by
        have := hx p
        split_ifs at this <;> simp_all
      refine ⟨fun p => by grind, by ext p; have := hx p; simp [B]; grind, fun v i hi h6 => ?_⟩
      have hs : cnt i (B x v) ≤ cnt i U := card_le_card (filter_subset_filter _ fun p hp => by
        have := hx p; simp [B] at hp; grind)
      obtain rfl | h := h
      · have : B x v = ∅ := by ext p; have := hx p; simp [B]; omega
        simp [this, cnt] at h6
      · have := h i hi
        omega
  rw [this, Fintype.card_piFinset]
  simp [apply_ite card, prod_ite, filter_mem_eq_inter]

lemma van : ∀ (k : ℕ) (U : Finset (Fin 9)), #U < k → (Δ_[1])^[k] (fun n => (F U n : ℚ)) = 0
  | k + 1, U, h => by
    have : Δ_[1] (fun n => (F U n : ℚ)) = ∑ V ∈ U.powerset.erase U with K V U, fun n => (F V n : ℚ) := by
      funext n
      have hU : K U U := fun _ _ _ => by omega
      simp only [fwdDiff, f_succ, sum_filter, ← add_sum_erase _ _ (mem_powerset_self U), if_pos hU,
        Finset.sum_apply, ite_apply, Pi.zero_apply, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
        add_sub_cancel_left]
    rw [Function.iterate_succ_apply, this, fwdDiff_iter_finsetSum]
    refine sum_eq_zero fun V hV => van k V ?_
    simp only [mem_filter, mem_erase, mem_powerset] at hV
    have := card_lt_card (hV.1.2.ssubset_of_ne hV.1.1)
    omega

/-! The kernel program: sublists of `0..8`. -/

def cl (i : ℕ) (l : List (Fin 9)) : ℕ := l.countP fun p => i ≤ p.val ∧ p.val < i + 6

/-- The nearly full windows. -/
def W (l : List (Fin 9)) : List ℕ := (List.range 4).filter fun i => Nat.ble 5 (cl i l)

/-- Concatenation of `f s` over the sublists `s`. -/
def sub : List (Fin 9) → (List (Fin 9) → List (List (Fin 9))) → List (List (Fin 9))
  | [], f => f []
  | a :: l, f => sub l f ++ sub l fun s => f (a :: s)

def L (l : List (Fin 9)) : List (List (Fin 9)) :=
  sub l fun s => bif (W l).all fun i => Nat.ble 4 (cl i s) then [s] else []

def h : ℕ → List (Fin 9) → ℕ
  | 0, l => 0 ^ l.length
  | n + 1, l => bif (W l).isEmpty then (n + 1) ^ l.length else ((L l).map (h n)).sum

lemma sub_sum (g : List (Fin 9) → ℕ) : ∀ (l : List (Fin 9)) (f) (G : Finset (Fin 9) → ℕ), l.Nodup →
    (∀ s, s.Sublist l → ((f s).map g).sum = G s.toFinset) →
    ((sub l f).map g).sum = ∑ T ∈ l.toFinset.powerset, G T
  | [], f, G, _, H => by simpa [sub] using H [] .slnil
  | a :: l, f, G, hl, H => by
    rw [List.nodup_cons] at hl
    rw [List.toFinset_cons, sum_powerset_insert (by simpa using hl.1),
      ← sub_sum g l f G hl.2 fun s hs => H s (hs.cons a),
      ← sub_sum g l (fun s => f (a :: s)) (fun T => G (insert a T)) hl.2 fun s hs => by
        simpa using H _ (hs.cons₂ a), sub, List.map_append, List.sum_append]

lemma h_eq : ∀ (n : ℕ) (l : List (Fin 9)), l.Nodup → h n l = F l.toFinset n
  | 0, l, hl => by rw [closed _ 0 (.inl rfl), List.toFinset_card_of_nodup hl, h]
  | n + 1, l, hl => by
    have cc (i) {s : List (Fin 9)} (hs : s.Nodup) : cnt i s.toFinset = cl i s := hs.card_eq_countP
    rw [h]
    cases hW : (W l).isEmpty
    · rw [cond_false, f_succ, sum_filter, L]
      refine sub_sum (h n) l _ _ hl fun s hs => ?_
      have hs := hs.nodup hl
      have hK : ((W l).all fun i => Nat.ble 4 (cl i s)) = true ↔ K s.toFinset l.toFinset := by
        simp [W, K, cc _ hl, cc _ hs, or_iff_not_imp_left]
      by_cases c : K s.toFinset l.toFinset
      · simp [hK.2 c, c, h_eq n s hs]
      · simp [c, mt hK.1 c]
    · rw [cond_true, closed _ _ (.inr fun i hi => ?_), List.toFinset_card_of_nodup hl]
      rw [cc _ hl]
      simpa [W, hi] using (List.filter_eq_nil_iff.1 (List.isEmpty_iff.1 hW)) i (by simpa)

lemma a_h (n : ℕ) : a n = h (n + 1) [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  rw [a_eq, h_eq _ _ (by decide)]
  congr

def D : List ℤ := [0, 15, 1563, 32850, 261172, 1011974, 2121232, 2458584, 1482336, 362880]

/-- The differences of `a` at `0`; the only large computation. -/
lemma dk : ∀ k < 10, ∑ j ∈ range (k + 1), (-1 : ℤ) ^ (k - j) * k.choose j *
    h (j + 1) [0, 1, 2, 3, 4, 5, 6, 7, 8] = D.getD k 0 := by
  decide +kernel

lemma z : (Δ_[1])^[10] (fun n => (a n : ℚ)) = 0 := by
  have : (fun n => (a n : ℚ)) = ∑ V ∈ univ.powerset with K V univ, fun n => (F V n : ℚ) := by
    funext n
    simp only [a_eq, f_succ, Finset.sum_apply, Nat.cast_sum]
  rw [this, fwdDiff_iter_finsetSum]
  exact sum_eq_zero fun V _ => van 10 V (by have := card_le_univ V; simp at this; omega)

lemma d (k : ℕ) (hk : k < 10) : (Δ_[1])^[k] (fun n => (a n : ℚ)) 0 = D.getD k 0 := by
  rw [fwdDiff_iter_eq_sum_shift, ← dk k hk]
  simp only [a_h, zsmul_eq_mul, smul_eq_mul, mul_one, zero_add, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast]

lemma E (m : ℕ) (hm : m ≤ 10) : mk (fun n => (a n : ℚ)) * (1 - X) ^ 10 =
    ∑ k ∈ range m, C ((Δ_[1])^[k] (fun n => (a n : ℚ)) 0) * X ^ k * (1 - X) ^ (9 - k) +
      X ^ m * (1 - X) ^ (10 - m) * mk ((Δ_[1])^[m] fun n => (a n : ℚ)) := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    have st (g : ℕ → ℚ) : mk g * (1 - X) = C (g 0) + X * mk (Δ_[1] g) := by
      ext (_ | n) <;> simp [mul_sub, coeff_succ_mul_X, coeff_succ_X_mul, coeff_succ_C, fwdDiff]
    rw [ih (by omega), sum_range_succ, Function.iterate_succ_apply',
      show 10 - m = 9 - m + 1 by omega, show 10 - (m + 1) = 9 - m by omega]
    linear_combination X ^ m * (1 - X) ^ (9 - m) * st ((Δ_[1])^[m] fun n => (a n : ℚ))

end OMA.A249964

open OMA.A249964 PowerSeries in
open Finset hiding mk in
theorem OMA.solution : type_of% @OMA.S_oeis_a249964.main := by
  constructor
  · refine mul_left_cancel₀ (X_ne_zero (R := ℚ)) ?_
    rw [← mul_assoc, show X * mk (fun k => (S_oeis_a249964.a (k + 1) : ℚ)) = mk fun n => (S_oeis_a249964.a n : ℚ) from
      PowerSeries.ext fun n => by cases n; exacts [by simpa [D] using (d 0 (by simp)).symm, by simp [coeff_succ_X_mul]],
      E 10 le_rfl, z, sum_congr rfl fun k hk => by rw [d k (mem_range.1 hk)],
      show mk (0 : ℕ → ℚ) = 0 from PowerSeries.ext fun n => by simp]
    simp [sum_range_succ, D]
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 11 := ⟨n - 11, by omega⟩
    have := congrFun z (m + 1)
    rw [fwdDiff_iter_eq_sum_shift] at this
    rw [← Int.cast_inj (α := ℚ)]
    simp [sum_range_succ, Nat.choose, add_assoc] at this ⊢
    linarith
