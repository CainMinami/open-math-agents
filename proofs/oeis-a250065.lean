import OMAStatements.S_oeis_a250065

/-!
A250065 by the threshold-chain idea of @Salofe's proof of A250064 (PR #23285).
Conjecture: Colin Barker (2017); registered statement: @VashaTS.
An array is the chain of its upper threshold sets `{p | v < x p}`, and the window condition only compares
consecutive sets (`key`). So the number of arrays is a polynomial of degree 12 in `n` (`z`), and the kernel
counts strict chains, which are its differences at `0` (`dN`, `dk`).
-/

namespace OMA.A250065

open OMA.S_oeis_a250065 PowerSeries Classical fwdDiff
open Finset hiding mk

/-- Upper threshold set. -/
def B (x : Fin 12 → ℕ) (v : ℕ) : Finset (Fin 12) := {p | v < x p}

/-- Number of elements of `T` in window `i`. -/
def cnt (i : ℕ) (T : Finset (Fin 12)) : ℕ := #{p ∈ T | i ≤ p.val ∧ p.val < i + 7}

/-- Two consecutive upper threshold sets `V ⊆ U` are allowed. -/
def K (V U : Finset (Fin 12)) : Prop := ∀ i < 6, 6 ≤ cnt i U → 5 ≤ cnt i V

/-- Maps into `0..n` with support `U` whose consecutive threshold sets are allowed. -/
noncomputable def F (U : Finset (Fin 12)) (n : ℕ) : ℕ :=
  #{x ∈ Fintype.piFinset fun _ : Fin 12 => range (n + 1) | B x 0 = U ∧ ∀ v, K (B x (v + 1)) (B x v)}

/-- "max over two = min over the rest = v" in terms of the two threshold counts at `v`. -/
lemma win (y : Fin 7 → ℕ) (v : ℕ) :
    (∃ S ∈ (univ : Finset (Fin 7)).powersetCard 2, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
      (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v) ↔
    ¬ (6 ≤ #{t | v ≤ y t} → 5 ≤ #{t | v < y t}) := by
  constructor
  · rintro ⟨S, hS, h1, ⟨t, ht, e⟩, h2, u, hu, e'⟩
    have hc : #Sᶜ = 5 := by simp [card_compl, (mem_powersetCard.1 hS).2]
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
    obtain ⟨R, h1, h2, h3⟩ := exists_subsuperset_card_eq (n := 5)
      (show ({t | v < y t} : Finset _) ⊆ ({t | v ≤ y t} : Finset _) from fun t => by grind [mem_compl])
      (by omega) (by omega)
    obtain ⟨s, hs⟩ := exists_mem_notMem_of_card_lt_card (by omega : #R < #{t | v ≤ y t})
    obtain ⟨t, ht⟩ := exists_mem_notMem_of_card_lt_card (by omega : #{t | v < y t} < #R)
    exact ⟨Rᶜ, by simp [mem_powersetCard, card_compl, h3], by grind [mem_compl], ⟨s, by grind [mem_compl]⟩, by grind [mem_compl],
      t, by grind [mem_compl]⟩

/-- The condition of the statement, with the common value `v` and the pair as a set. -/
lemma pair (y : Fin 7 → ℕ) : MaxPairEqMinRest y ↔
    ∃ v, ∃ S ∈ (univ : Finset (Fin 7)).powersetCard 2, (∀ t ∈ S, y t ≤ v) ∧ (∃ t ∈ S, y t = v) ∧
      (∀ t ∉ S, v ≤ y t) ∧ ∃ t ∉ S, y t = v := by
  constructor
  · rintro ⟨i, j, hij, h⟩
    have hc : 0 < #({i, j}ᶜ : Finset (Fin 7)) := by rw [card_compl, card_pair hij]; decide
    obtain ⟨u, hu, e⟩ := exists_mem_eq_inf _ (card_pos.1 hc) fun k => (y k : WithTop ℕ)
    have le (t) (ht : t ∉ ({i, j} : Finset (Fin 7))) : y u ≤ y t :=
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
lemma wc (q : Fin 12 → Prop) [DecidablePred q] {i : ℕ} (hi : i < 6) :
    #{t : Fin 7 | q ⟨i + t, by omega⟩} = cnt i {p | q p} := by
  refine card_bij (fun t _ => ⟨i + t, by omega⟩) (fun t ht => ?_) (fun s _ t _ h => ?_) fun p hp => ?_
  · simpa using (mem_filter.1 ht).2
  · simpa [Fin.ext_iff] using h
  · simp only [mem_filter, mem_univ, true_and] at hp
    have e : i + (p - i) = p := by omega
    exact ⟨⟨p - i, by omega⟩, mem_filter.2 ⟨mem_univ _, by simpa [e] using hp.1⟩, Fin.ext e⟩

lemma key {n : ℕ} (x : Fin 12 → Fin (n + 1)) : (∀ s, ¬ MaxPairEqMinRest (window x s)) ↔
    ∀ v, K (B (fun p => x p + 1) (v + 1)) (B (fun p => x p + 1) v) := by
  have e (v) (s : Fin 6) := (win (window x s) v).trans (by
    rw [show #{t | v ≤ window x s t} = _ from wc (fun p => v ≤ (x p : ℕ)) s.2,
      show #{t | v < window x s t} = _ from wc (fun p => v < (x p : ℕ)) s.2])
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
lemma f_succ (U : Finset (Fin 12)) (n : ℕ) :
    F U (n + 1) = ∑ V ∈ U.powerset with K V U, F V n := by
  rw [F, card_eq_sum_card_fiberwise (f := (B · 1)) (t := {V ∈ U.powerset | K V U})]
  · refine sum_congr rfl fun V hV => ?_
    rw [mem_filter, mem_powerset] at hV
    have b1 (x v) : B (fun p => x p - 1) v = B x (v + 1) := by ext; simp [B]; omega
    have b2 (y v) (h : B y 0 = V) : B (fun p => if p ∈ U then y p + 1 else 0) (v + 1) = B y v := by
      ext p
      have : 0 < y p → p ∈ U := fun hp => hV.1 (h ▸ by simpa [B])
      by_cases p ∈ U <;> simp_all [B]
    have b3 (y : Fin 12 → ℕ) : B (fun p => if p ∈ U then y p + 1 else 0) 0 = U := by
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

lemma F_zero (U : Finset (Fin 12)) : F U 0 = if U = ∅ then 1 else 0 := by
  have h (v : ℕ) : B 0 v = ∅ := by simp [B]
  rw [F, show (Fintype.piFinset fun _ : Fin 12 => range (0 + 1)) = {0} from ext fun x => by simp [funext_iff],
    filter_singleton]
  simp only [h, show K ∅ ∅ from fun _ _ _ => by omega, implies_true, and_true, eq_comm (a := (∅ : Finset (Fin 12)))]
  split_ifs <;> rfl

lemma dF (U : Finset (Fin 12)) :
    Δ_[1] (fun n => (F U n : ℚ)) = ∑ V ∈ U.powerset.erase U with K V U, fun n => (F V n : ℚ) := by
  funext n
  have hU : K U U := fun _ _ _ => by omega
  simp only [fwdDiff, f_succ, sum_filter, ← add_sum_erase _ _ (mem_powerset_self U), if_pos hU,
    Finset.sum_apply, ite_apply, Pi.zero_apply, Nat.cast_add, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero,
    add_sub_cancel_left]

lemma van : ∀ (k : ℕ) (U : Finset (Fin 12)), #U < k → (Δ_[1])^[k] (fun n => (F U n : ℚ)) = 0
  | k + 1, U, h => by
    rw [Function.iterate_succ_apply, dF, fwdDiff_iter_finsetSum]
    refine sum_eq_zero fun V hV => van k V ?_
    simp only [mem_filter, mem_erase, mem_powerset] at hV
    have := card_lt_card (hV.1.2.ssubset_of_ne hV.1.1)
    omega

/-- Number of strict allowed chains of length `k` from `U` down to `∅`. -/
noncomputable def N : ℕ → Finset (Fin 12) → ℕ
  | 0, U => if U = ∅ then 1 else 0
  | k + 1, U => ∑ V ∈ U.powerset.erase U with K V U, N k V

lemma dN : ∀ (k : ℕ) (U : Finset (Fin 12)), (Δ_[1])^[k] (fun n => (F U n : ℚ)) 0 = N k U
  | 0, U => by simp [F_zero, N]
  | k + 1, U => by
    rw [Function.iterate_succ_apply, dF, fwdDiff_iter_finsetSum, Finset.sum_apply, N, Nat.cast_sum]
    exact sum_congr rfl fun V _ => dN k V

lemma N_le : ∀ (k : ℕ) (U : Finset (Fin 12)), N k U ≤ 2 ^ (12 * k)
  | 0, U => by rw [N]; split_ifs <;> simp
  | k + 1, U => by
    have h : #{V ∈ U.powerset.erase U | K V U} ≤ 2 ^ 12 :=
      ((card_filter_le _ _).trans (card_le_card ((erase_subset _ _).trans (subset_univ _)))).trans (by simp)
    rw [N, mul_add, mul_one, pow_add, mul_comm]
    exact (sum_le_card_nsmul _ _ _ fun V _ => N_le k V).trans (Nat.mul_le_mul_right _ h)

/-- All `N k U` in one number, as digits in base `b`. -/
def b : ℕ := 2 ^ 168

noncomputable def G (U : Finset (Fin 12)) : ℕ := ∑ k ∈ range 14, b ^ k * N k U

lemma dig {b : ℕ} (hb : 0 < b) : ∀ (n k : ℕ) (g : ℕ → ℕ), (∀ i < n, g i < b) → k < n →
    (∑ i ∈ range n, b ^ i * g i) / b ^ k % b = g k
  | n + 1, k, g, h, hk => by
    have e : ∑ i ∈ range (n + 1), b ^ i * g i = b * (∑ i ∈ range n, b ^ i * g (i + 1)) + g 0 := by
      rw [sum_range_succ', mul_sum, pow_zero, one_mul]
      exact congrArg (· + _) (sum_congr rfl fun i _ => by ring)
    have h0 := h 0 (by omega)
    rw [e]
    cases k with
    | zero => rw [pow_zero, Nat.div_one, Nat.mul_add_mod, Nat.mod_eq_of_lt h0]
    | succ k =>
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div hb, Nat.div_eq_of_lt h0, add_zero]
      exact dig hb n k _ (fun i hi => h _ (by omega)) (by omega)

lemma G_eq (U : Finset (Fin 12)) :
    G U = (if U = ∅ then 1 else 0) + b * ∑ V ∈ U.powerset.erase U with K V U, G V := by
  have h : N 14 U = 0 := by
    have := congrFun (van 14 U (by have := card_le_univ U; simp at this; omega)) 0
    rw [dN] at this
    rw [Pi.zero_apply] at this
    exact_mod_cast this
  have e : ∑ k ∈ range 15, b ^ k * N k U = G U := by rw [sum_range_succ, h, mul_zero, add_zero, G]
  rw [← e, sum_range_succ', add_comm, pow_zero, one_mul, N]
  simp only [G, N, mul_sum]
  rw [sum_comm]
  exact congrArg _ (sum_congr rfl fun V _ => sum_congr rfl fun k _ => by ring)

/-- `N k U` if no window is nearly full; it depends only on `c = #U`. -/
def T : ℕ → ℕ → ℕ
  | 0, c => 0 ^ c
  | k + 1, c => ∑ i ∈ range c, c.choose i * T k i

lemma N_T : ∀ (k : ℕ) (U : Finset (Fin 12)), (∀ i < 6, cnt i U < 6) → N k U = T k #U
  | 0, U, _ => by simp [N, T, zero_pow_eq]
  | k + 1, U, h => by
    have hs (V) (hV : V ∈ U.powerset) : N k V = T k #V :=
      N_T k V fun i hi => (card_le_card (filter_subset_filter _ (mem_powerset.1 hV))).trans_lt (h i hi)
    have := sum_powerset_apply_card (T k) (x := U)
    rw [sum_range_succ, Nat.choose_self, one_smul, ← add_sum_erase _ _ (mem_powerset_self U), add_comm,
      Nat.add_right_cancel_iff] at this
    rw [N, T, filter_true_of_mem fun V _ i hi h6 => absurd (h i hi) (by omega)]
    simpa using (sum_congr rfl fun V hV => hs V (mem_of_mem_erase hV)).trans this

/-! The kernel program. A set is given by the mask `m` of the missing positions. -/

def s (m : ℕ) : Finset (Fin 12) := {p | m.testBit p = false}

/-- Clears the lowest bit. -/
def q (x : ℕ) : ℕ := x &&& (x - 1)

/-- Missing positions of window `i`. -/
def w (m i : ℕ) : ℕ := (m >>> i) % 2 ^ 7

/-- The nearly full windows. -/
def f (m : ℕ) : List ℕ := (List.range 6).filter fun i => Nat.beq (q (w m i)) 0

def ok (J : List ℕ) (m : ℕ) : Bool := J.all fun i => Nat.beq (q (q (w m i))) 0

/-- `fo` and `foL` evaluate the argument first, so that the kernel sees equal calls as equal terms. -/
def fo {α : Type} (g : ℕ → α) : ℕ → α
  | 0 => g 0
  | n + 1 => g (n + 1)

def foL {α : Type} : (List ℕ → α) → List ℕ → α
  | g, [] => g []
  | g, y :: l => fo (fun y => foL (fun l => g (y :: l)) l) y

/-- Sum over the allowed ways to remove one or more of the positions below `k`; `k` is the largest one. -/
def S (a : ℕ → ℕ → ℕ) (J : List ℕ) (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => S a J m k + bif m.testBit k then 0 else fo (fun m => bif ok J m then a k m else 0) (m ||| 2 ^ k)

/-- The sum of `G` over the allowed sets (windows `J`) that differ from `s m` only below `k`; `c = #(s m)`. -/
def A : ℕ → List ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | c + 1, J, k, m => foL (fun I => bif I.isEmpty then ∑ j ∈ range 14, b ^ j * T j (c + 1) else
      b * S (fun k m => A c I k m) I m 12) (f m) + S (fun k m => A c J k m) J m k

lemma fo_eq {α : Type} (g : ℕ → α) (n : ℕ) : fo g n = g n := by cases n <;> rfl

lemma foL_eq {α : Type} : ∀ (g : List ℕ → α) (l : List ℕ), foL g l = g l
  | g, [] => rfl
  | g, y :: l => by rw [foL, fo_eq, foL_eq]

lemma pc : ∀ x < 2 ^ 7, (q x = 0 ↔ 6 ≤ #{t : Fin 7 | x.testBit t = false}) ∧
    (q (q x) = 0 ↔ 5 ≤ #{t : Fin 7 | x.testBit t = false}) := by
  decide +kernel

lemma cw (m : ℕ) {i : ℕ} (hi : i < 6) : (q (w m i) = 0 ↔ 6 ≤ cnt i (s m)) ∧ (q (q (w m i)) = 0 ↔ 5 ≤ cnt i (s m)) := by
  have h (t : Fin 7) : (w m i).testBit t = m.testBit (i + t) := by simp [w, Nat.testBit_mod_two_pow, -Nat.reducePow]
  have e : #{t : Fin 7 | (w m i).testBit t = false} = cnt i (s m) :=
    (congrArg card (filter_congr fun t _ => Iff.of_eq (congrArg (· = false) (h t)))).trans
      (wc (fun p => m.testBit p = false) hi)
  exact e ▸ pc (w m i) (Nat.mod_lt _ (by simp))

/-- The sets in `A`. -/
def R (J : List ℕ) (k m : ℕ) : Finset (Finset (Fin 12)) :=
  {V ∈ (s m).powerset | (∀ i ∈ J, 5 ≤ cnt i V) ∧ ∀ p ∈ s m, k ≤ p.val → p ∈ V}

lemma S_eq {a : ℕ → ℕ → ℕ} {J : List ℕ} (hJ : ∀ i ∈ J, i < 6) {c m : ℕ} (hc : #(s m) = c + 1) (hm : ∀ i ∈ J, 5 ≤ cnt i (s m))
    (ha : ∀ k ≤ 12, ∀ m, #(s m) = c → (∀ i ∈ J, 5 ≤ cnt i (s m)) → a k m = ∑ V ∈ R J k m, G V) :
    ∀ k ≤ 12, G (s m) + S a J m k = ∑ V ∈ R J k m, G V
  | 0, _ => by
    have : R J 0 m = {s m} := by
      ext V
      simp only [R, mem_filter, mem_powerset, mem_singleton, zero_le, true_implies]
      exact ⟨fun h => h.1.antisymm h.2.2, by rintro rfl; exact ⟨Subset.rfl, hm, fun _ => id⟩⟩
    simp [this, S]
  | k + 1, hk => by
    have hR : {V ∈ R J (k + 1) m | (⟨k, hk⟩ : Fin 12) ∈ V ∨ m.testBit k} = R J k m := by
      ext V
      simp only [R, mem_filter, mem_powerset]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        refine ⟨h1, h2, fun p hp hkp => ?_⟩
        obtain h | h := hkp.eq_or_lt
        · obtain rfl : p = ⟨k, hk⟩ := Fin.ext h.symm
          exact h4.resolve_right (by simpa [s] using hp)
        · exact h3 p hp h
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2, fun p hp h => h3 p hp (by omega)⟩, ?_⟩
        by_cases h : m.testBit k
        · exact .inr h
        · exact .inl (h3 _ (by simpa [s] using h) le_rfl)
    rw [S, ← add_assoc, S_eq hJ hc hm ha k (by omega),
      ← sum_filter_add_sum_filter_not (R J (k + 1) m) fun V => (⟨k, hk⟩ : Fin 12) ∈ V ∨ m.testBit k, hR, fo_eq]
    congr 1
    by_cases h : m.testBit k
    · simp [h]
    have hs : s (m ||| 2 ^ k) = (s m).erase ⟨k, hk⟩ := by
      ext p
      simp only [s, mem_filter, mem_univ, true_and, mem_erase, Nat.testBit_or, Nat.testBit_two_pow,
        Bool.or_eq_false_iff, decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
      exact ⟨fun h => ⟨fun e => h.2 e.symm, h.1⟩, fun h => ⟨h.2, fun e => h.1 e.symm⟩⟩
    have hR' : {V ∈ R J (k + 1) m | ¬ ((⟨k, hk⟩ : Fin 12) ∈ V ∨ m.testBit k)} = R J k (m ||| 2 ^ k) := by
      ext V
      simp only [R, mem_filter, mem_powerset, hs, subset_erase, h, or_false, mem_erase, Bool.false_eq_true]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, fun p hp hkp => h3 p hp.2 (hkp.lt_of_ne fun e => hp.1 (Fin.ext e.symm))⟩
      · rintro ⟨⟨h1, h4⟩, h2, h3⟩
        exact ⟨⟨h1, h2, fun p hp hkp => h3 p ⟨fun e => by simp [e] at hkp, hp⟩ (by omega)⟩, h4⟩
    have hk' : ok J (m ||| 2 ^ k) = true ↔ ∀ i ∈ J, 5 ≤ cnt i (s (m ||| 2 ^ k)) := by
      simp only [ok, List.all_eq_true, Nat.beq_eq]
      exact forall₂_congr fun i hi => (cw _ (hJ i hi)).2
    rw [hR', Bool.eq_false_iff.2 h, cond_false]
    cases ho : ok J (m ||| 2 ^ k)
    · refine (sum_eq_zero fun V hV => ?_).symm
      simp only [R, mem_filter, mem_powerset] at hV
      rw [hk'.2 fun i hi => (hV.2.1 i hi).trans (card_le_card (filter_subset_filter _ hV.1))] at ho
      cases ho
    · refine ha k (by omega) _ ?_ (hk'.1 ho)
      rw [hs, card_erase_of_mem (by simpa [s] using h), hc, Nat.add_sub_cancel]

lemma A_eq : ∀ (c : ℕ) {J : List ℕ}, (∀ i ∈ J, i < 6) → ∀ k ≤ 12, ∀ m, #(s m) = c →
    (∀ i ∈ J, 5 ≤ cnt i (s m)) → A c J k m = ∑ V ∈ R J k m, G V
  | 0, J, _, k, _, m, hc, hm => by
    rw [card_eq_zero] at hc
    have : R J k m = {∅} := by
      ext V
      simp only [R, hc, mem_filter, powerset_empty, mem_singleton] at hm ⊢
      exact ⟨fun h => h.1, fun h => by simpa [h] using hm⟩
    rw [this, sum_singleton, G_eq]
    simp [A]
  | c + 1, J, hJ, k, hk, m, hc, hm => by
    rw [← S_eq hJ hc hm (A_eq c hJ) k hk, A, foL_eq]
    refine congrArg₂ (· + ·) ?_ rfl
    have hf (i) : i ∈ f m ↔ i < 6 ∧ 6 ≤ cnt i (s m) := by
      simp only [f, List.mem_filter, List.mem_range, Nat.beq_eq]
      exact and_congr_right fun hi => (cw m hi).1
    cases hI : (f m).isEmpty
    · have h1 := S_eq (fun i hi => ((hf i).1 hi).1) hc (fun i hi => by have := ((hf i).1 hi).2; omega)
        (A_eq c fun i hi => ((hf i).1 hi).1) 12 le_rfl
      have h2 : R (f m) 12 m = {V ∈ (s m).powerset | K V (s m)} := filter_congr fun V _ => by
        simp only [hf, K]
        exact ⟨fun h i hi h6 => h.1 i ⟨hi, h6⟩, fun h => ⟨fun i hi => h i hi.1 hi.2, fun p _ hp => by omega⟩⟩
      rw [h2, sum_filter, ← add_sum_erase _ _ (mem_powerset_self _), if_pos (show K (s m) (s m) from fun _ _ _ => by omega),
        Nat.add_left_cancel_iff, ← sum_filter] at h1
      rw [cond_false, h1, G_eq (s m), if_neg (fun h => by simp [h] at hc), zero_add]
    · rw [cond_true, G]
      refine sum_congr rfl fun j _ => ?_
      rw [N_T j _ fun i hi => ?_, hc]
      by_contra h
      have := (hf i).2 ⟨hi, by omega⟩
      simp [List.isEmpty_iff.1 hI] at this

def D : List ℕ := [0, 21, 12242, 878275, 19251904, 189987830, 1015306708, 3231243688, 6410078880, 8004272880, 6117823200, 2615091840, 479001600]

/-- The differences of `a` at `0`; the only large computation. -/
lemma dk : ∀ k < 13, A 12 [] 0 0 / b ^ k % b + A 12 [] 0 0 / b ^ (k + 1) % b = D.getD k 0 := by
  decide +kernel

lemma N_A (k : ℕ) (hk : k < 14) : A 12 [] 0 0 / b ^ k % b = N k univ := by
  have hs : s 0 = univ := by simp [s]
  have h1 : A 12 [] 0 0 = G univ := by
    have : R [] 0 0 = {univ} := by
      ext V
      simp [R, hs, eq_univ_iff_forall]
    rw [A_eq 12 (by simp) 0 (by omega) 0 (by simp [hs]) (by simp), this, sum_singleton]
  rw [h1, G, dig (by simp [b]) _ k _ (fun i hi => (N_le i _).trans_lt ?_) hk]
  exact Nat.pow_lt_pow_right (by simp) (by omega)

lemma aF : (fun n => (a n : ℚ)) = (fun n => (F univ n : ℚ)) + Δ_[1] fun n => (F univ n : ℚ) := by
  funext n
  simp [a_eq, fwdDiff]

lemma z : (Δ_[1])^[13] (fun n => (a n : ℚ)) = 0 := by
  rw [aF, fwdDiff_iter_add, ← Function.iterate_succ_apply, van _ _ (by simp), van _ _ (by simp), add_zero]

lemma d (k : ℕ) (hk : k < 13) : (Δ_[1])^[k] (fun n => (a n : ℚ)) 0 = D.getD k 0 := by
  rw [aF, fwdDiff_iter_add, ← Function.iterate_succ_apply, Pi.add_apply, dN, dN, ← dk k hk, N_A k (by omega),
    N_A (k + 1) (by omega), Nat.cast_add]

lemma E (m : ℕ) (hm : m ≤ 13) : mk (fun n => (a n : ℚ)) * (1 - X) ^ 13 =
    ∑ k ∈ range m, C ((Δ_[1])^[k] (fun n => (a n : ℚ)) 0) * X ^ k * (1 - X) ^ (12 - k) +
      X ^ m * (1 - X) ^ (13 - m) * mk ((Δ_[1])^[m] fun n => (a n : ℚ)) := by
  induction m with
  | zero => simp [mul_comm]
  | succ m ih =>
    have st (g : ℕ → ℚ) : mk g * (1 - X) = C (g 0) + X * mk (Δ_[1] g) := by
      ext (_ | n) <;> simp [mul_sub, coeff_succ_mul_X, coeff_succ_X_mul, coeff_succ_C, fwdDiff]
    rw [ih (by omega), sum_range_succ, Function.iterate_succ_apply',
      show 13 - m = 12 - m + 1 by omega, show 13 - (m + 1) = 12 - m by omega]
    linear_combination X ^ m * (1 - X) ^ (12 - m) * st ((Δ_[1])^[m] fun n => (a n : ℚ))

end OMA.A250065

open OMA.A250065 PowerSeries in
open Finset hiding mk in
theorem OMA.solution : type_of% @OMA.S_oeis_a250065.main := by
  constructor
  · rw [show (fun n => if n = 0 then (0 : ℚ) else (S_oeis_a250065.a n : ℚ)) = fun n => (S_oeis_a250065.a n : ℚ) from
      funext fun n => by split_ifs with c; exacts [by simpa [D, c] using (d 0 (by simp)).symm, rfl],
      E 13 le_rfl, z, sum_congr rfl fun k hk => by rw [d k (mem_range.1 hk)],
      show mk (0 : ℕ → ℚ) = 0 from PowerSeries.ext fun n => by simp]
    simp [sum_range_succ, D]
    ring
  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have := congrFun z (m + 1)
    rw [fwdDiff_iter_eq_sum_shift] at this
    rw [← Int.cast_inj (α := ℚ)]
    simp [sum_range_succ, Nat.choose, add_assoc] at this ⊢
    linarith
