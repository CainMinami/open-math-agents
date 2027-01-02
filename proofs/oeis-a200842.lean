import OMAStatements.S_oeis_a200842

/-!
OEIS A200842 (R. H. Hardin, Nov 23 2011): Number of 0..n arrays x(0..6) of 7 elements without any two consecutive increases or two consecutive decreases.
Conjectures from Colin Barker, Oct 14 2017: G.f.: x*(128 + 441*x + 74*x^2 - 151*x^3 + 74*x^4 - 29*x^5 + 8*x^6 - x^7) / (1 - x)^8. a(n) = 8*a(n-1) - 28*a(n-2) + 56*a(n-3) - 70*a(n-4) + 56*a(n-5) - 28*a(n-6) + 8*a(n-7) - a(n-8) for n>8.

Proof. An array over Fin N is the increasing enumeration of its j-element value set composed with
a surjection onto Fin j, and the condition only compares entries, so it holds for the array exactly
when it holds for the surjection (`rank_decomp`): a(n) = sum_j C(n + 1, j) c_j, with c_j the number
of valid surjections Fin 7 -> Fin j. The same identity with Fin q in place of Fin (n + 1) gives
b_q = sum_j C(q, j) c_j for the number b_q of valid arrays over Fin q; the two-entry recurrence
computed by the kernel gives b_1..b_7, and triangular elimination gives the c_j
(`c_vals`). So a(n) is an explicit polynomial of degree 7 (`a_poly`), and the g.f. and the
recurrence follow by comparing coefficients.
-/

namespace OMA.S_oeis_a200842

open PowerSeries Finset


section engine

/-- The window condition: R holds on every three consecutive entries. -/
def Win (R : ℕ → ℕ → ℕ → Prop) {L : ℕ} (y : Fin L → ℕ) : Prop :=
  ∀ i j k : Fin L, j.val = i.val + 1 → k.val = i.val + 2 → R (y i) (y j) (y k)

instance instWin (R : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (R a b c)] {L : ℕ} :
    DecidablePred (Win R (L := L)) := fun y => by unfold Win; infer_instance

/-- An order embedding Fin j ↪o Fin N extended to a strictly increasing map of ℕ. -/
def ext {j N : ℕ} (e : Fin j ↪o Fin N) (k : ℕ) : ℕ := if h : k < j then (e ⟨k, h⟩ : ℕ) else N + k

lemma ext_mono {j N : ℕ} (e : Fin j ↪o Fin N) : StrictMono (ext e) := by
  intro x y hxy
  unfold ext
  split_ifs with hx hy hy
  · exact e.strictMono (show (⟨x, hx⟩ : Fin j) < ⟨y, hy⟩ from hxy)
  · have := (e ⟨x, hx⟩).isLt
    omega
  · omega
  · omega

lemma ext_apply {j N : ℕ} (e : Fin j ↪o Fin N) (r : Fin j) : ext e r = (e r : ℕ) := by
  simp [ext]

/-- The arrays over Fin j that take every value and satisfy P. -/
def surjCount {L : ℕ} (P : (Fin L → ℕ) → Prop) [DecidablePred P] (j : ℕ) : ℕ :=
  ((univ : Finset (Fin L → Fin j)).filter
    (fun r : Fin L → Fin j => Function.Surjective r ∧ P (fun i => (r i : ℕ)))).card

lemma fiber_card {L : ℕ} (P : (Fin L → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ f : ℕ → ℕ, StrictMono f → ∀ y : Fin L → ℕ, P (f ∘ y) ↔ P y)
    {N : ℕ} (S : Finset (Fin N)) :
    ((univ : Finset (Fin L → Fin N)).filter
      (fun x => P (fun i => (x i : ℕ)) ∧ univ.image x = S)).card = surjCount P S.card := by
  unfold surjCount
  symm
  set e := S.orderEmbOfFin rfl with he
  have comp (r : Fin L → Fin S.card) :
      P (fun i => (e (r i) : ℕ)) ↔ P (fun i => (r i : ℕ)) := by
    simpa [Function.comp_def, ext_apply] using hP (ext e) (ext_mono e) (fun i => (r i : ℕ))
  refine card_bij (fun r _ => e ∘ r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    refine ⟨(comp r).mpr hr.2, Finset.coe_injective ?_⟩
    rw [coe_image, coe_univ, Set.image_univ, hr.1.range_comp, he, S.range_orderEmbOfFin rfl]
  · exact fun _ _ _ _ h => funext fun i => e.injective (congrFun h i)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨hp, himg⟩ := hx
    have hmem : ∀ i, x i ∈ S := fun i => by
      rw [← himg]
      exact mem_image_of_mem x (mem_univ i)
    set r : Fin L → Fin S.card := fun i => (S.orderIsoOfFin rfl).symm ⟨x i, hmem i⟩ with hr
    have hxr : ∀ i, e (r i) = x i := by
      intro i
      rw [he, ← S.coe_orderIsoOfFin_apply rfl, hr]
      simp
    refine ⟨r, ?_, funext hxr⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro k
      have hk : e k ∈ univ.image x := by
        rw [himg]
        exact S.orderEmbOfFin_mem rfl k
      obtain ⟨i, -, hi⟩ := mem_image.mp hk
      exact ⟨i, e.injective (by rw [hxr, hi])⟩
    · apply (comp r).mp
      simp only [hxr]
      exact hp

/-- Counting arrays by their value sets: an array over Fin N is the increasing enumeration of a
j-element value set composed with a surjection onto Fin j. -/
theorem rank_decomp {L : ℕ} (P : (Fin L → ℕ) → Prop) [DecidablePred P]
    (hP : ∀ f : ℕ → ℕ, StrictMono f → ∀ y : Fin L → ℕ, P (f ∘ y) ↔ P y) (N : ℕ) :
    ((univ : Finset (Fin L → Fin N)).filter (fun x => P (fun i => (x i : ℕ)))).card =
      ∑ j ∈ range (L + 1), N.choose j * surjCount P j := by
  set T : Finset (Finset (Fin N)) := univ.filter (fun S => S.card ≤ L) with hT
  rw [card_eq_sum_card_fiberwise (f := fun x => univ.image x) (t := T)]
  · simp_rw [filter_filter, fiber_card P hP]
    have hm : ∀ S ∈ T, S.card ∈ range (L + 1) := by simp [hT]
    rw [← sum_fiberwise_of_maps_to hm (fun S => surjCount P S.card)]
    refine sum_congr rfl (fun j hj => ?_)
    have hc : ∀ S ∈ T.filter (fun S => S.card = j), surjCount P S.card = surjCount P j :=
      fun S hS => by rw [(mem_filter.mp hS).2]
    rw [sum_congr rfl hc, sum_const, smul_eq_mul]
    congr 1
    have hset : T.filter (fun S => S.card = j) = powersetCard j univ := by
      ext S
      simp only [hT, mem_filter, mem_univ, true_and, mem_powersetCard_univ]
      have := mem_range.mp hj
      omega
    rw [hset, card_powersetCard, card_univ, Fintype.card_fin]
  · intro x _
    simp only [hT, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    simpa using (card_image_le (s := univ) (f := x))

variable (R : ℕ → ℕ → ℕ → Prop)

lemma Win_cons {m : ℕ} (x : ℕ) (y : Fin (m + 2) → ℕ) :
    Win R (Fin.cons x y : Fin (m + 3) → ℕ) ↔ R x (y 0) (y 1) ∧ Win R y := by
  constructor
  · intro h
    refine ⟨?_, fun i j k hj hk => ?_⟩
    · simpa only [Fin.cons_zero, Fin.cons_succ] using h 0 (0 : Fin (m + 2)).succ (1 : Fin (m + 2)).succ (by simp) (by simp)
    · simpa using h i.succ j.succ k.succ (by simp; omega) (by simp; omega)
  · rintro ⟨h₀, h⟩ i j k hj hk
    cases i using Fin.cases with
    | zero =>
      obtain rfl : j = (0 : Fin (m + 2)).succ := Fin.ext (by simpa using hj)
      obtain rfl : k = (1 : Fin (m + 2)).succ := Fin.ext (by rw [Fin.val_succ]; simpa using hk)
      simpa only [Fin.cons_zero, Fin.cons_succ] using h₀
    | succ i =>
      cases j using Fin.cases <;> cases k using Fin.cases <;> simp at hj hk ⊢
      all_goals first | omega | exact h _ _ _ (by omega) (by omega)

lemma val_cons {m q : ℕ} (u : Fin q) (s : Fin (m + 1) → Fin q) :
    (fun i => ((Fin.cons u s : Fin (m + 2) → Fin q) i : ℕ)) =
      (Fin.cons (u : ℕ) (fun i => (s i : ℕ)) : Fin (m + 2) → ℕ) := by
  funext i
  cases i using Fin.cases <;> simp

variable [∀ a b c, Decidable (R a b c)]

/-- Arrays of length m + 2 over Fin q that start with u, v and satisfy the window condition. -/
def V (q m : ℕ) (u v : Fin q) : ℕ :=
  ((univ : Finset (Fin (m + 2) → Fin q)).filter
    (fun t => t 0 = u ∧ t 1 = v ∧ Win R (fun i => (t i : ℕ)))).card

lemma V_zero (q : ℕ) (u v : Fin q) : V R q 0 u v = 1 := by
  unfold V
  rw [card_eq_one]
  refine ⟨![u, v], ?_⟩
  ext t
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · rintro ⟨h0, h1, -⟩
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  · rintro rfl
    refine ⟨rfl, rfl, ?_⟩
    intro i j k _ hk
    exact absurd k.isLt (by omega)

lemma V_succ (q m : ℕ) (u v : Fin q) :
    V R q (m + 1) u v = ∑ w : Fin q, if R u v w then V R q m v w else 0 := by
  unfold V
  rw [card_eq_sum_card_fiberwise (f := fun t => Fin.tail t 1) (t := univ) (by simp)]
  refine sum_congr rfl (fun w _ => ?_)
  rw [filter_filter]
  split_ifs with hw
  · refine card_bij' (fun t _ => Fin.tail t) (fun s _ => Fin.cons u s) ?_ ?_ ?_ ?_
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht ⊢
      obtain ⟨⟨h0, h1, hW⟩, h2⟩ := ht
      have e : t = Fin.cons u (Fin.tail t) := by
        rw [← h0]
        exact (Fin.cons_self_tail t).symm
      rw [e, val_cons, Win_cons] at hW
      exact ⟨h1, h2, hW.2⟩
    · intro s hs
      simp only [mem_filter, mem_univ, true_and] at hs ⊢
      obtain ⟨h0, h1, hW⟩ := hs
      refine ⟨⟨rfl, by rw [Fin.cons_one]; exact h0, ?_⟩, by simpa using h1⟩
      rw [val_cons, Win_cons]
      refine ⟨?_, hW⟩
      rw [h0, h1]
      exact hw
    · intro t ht
      simp only [mem_filter, mem_univ, true_and] at ht
      rw [← ht.1.1]
      exact Fin.cons_self_tail t
    · intro s _
      simp
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro t - ⟨⟨h0, h1, hW⟩, h2⟩
    have e : t = Fin.cons u (Fin.tail t) := by
      rw [← h0]
      exact (Fin.cons_self_tail t).symm
    rw [e, val_cons, Win_cons] at hW
    apply hw
    have h3 := hW.1
    rw [show Fin.tail t 0 = v from h1, h2] at h3
    exact h3

lemma b_eq (q m : ℕ) :
    ((univ : Finset (Fin (m + 2) → Fin q)).filter (fun x => Win R (fun i => (x i : ℕ)))).card =
      ∑ u : Fin q, ∑ v : Fin q, V R q m u v := by
  rw [card_eq_sum_card_fiberwise (f := fun t => (t 0, t 1)) (t := univ) (by simp)]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  refine sum_congr rfl (fun u _ => sum_congr rfl (fun v _ => ?_))
  unfold V
  rw [filter_filter]
  congr 1
  refine filter_congr (fun t _ => ?_)
  simp only [Prod.mk.injEq]
  tauto

omit [∀ a b c, Decidable (R a b c)] in
lemma win_inv_of (hR : ∀ f : ℕ → ℕ, StrictMono f → ∀ x y z, R (f x) (f y) (f z) ↔ R x y z)
    {L : ℕ} : ∀ f : ℕ → ℕ, StrictMono f → ∀ y : Fin L → ℕ, Win R (f ∘ y) ↔ Win R y := by
  intro f hf y
  unfold Win
  simp only [Function.comp_apply, hR f hf]

end engine

lemma choose_q (m j : ℕ) :
    ((m.choose j : ℕ) : ℚ) = (∏ i ∈ range j, ((m : ℚ) - i)) / (j.factorial : ℚ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

/-- The condition on three consecutive entries. -/
def Rel (x y z : ℕ) : Prop := ¬ (x < y ∧ y < z) ∧ ¬ (x > y ∧ y > z)

instance (x y z : ℕ) : Decidable (Rel x y z) := by unfold Rel; infer_instance

lemma rel_inv : ∀ f : ℕ → ℕ, StrictMono f → ∀ x y z, Rel (f x) (f y) (f z) ↔ Rel x y z := by
  intro f hf x y z
  simp only [Rel, gt_iff_lt, hf.lt_iff_lt]

lemma win_inv : ∀ f : ℕ → ℕ, StrictMono f → ∀ y : Fin 7 → ℕ, Win Rel (f ∘ y) ↔ Win Rel y :=
  win_inv_of Rel rel_inv

/-- The count over Fin q. -/
def bc (q : ℕ) : ℕ :=
  ((univ : Finset (Fin 7 → Fin q)).filter (fun x => Win Rel (fun i => (x i : ℕ)))).card

/-- Fix the first two values and extend by one legal value at a time. -/
def walk (q : ℕ) : ℕ → Fin q → Fin q → ℕ
  | 0, _, _ => 1
  | m + 1, u, v => ∑ w : Fin q, if Rel u v w then walk q m v w else 0

lemma eval_bc (q : ℕ) : bc q = ∑ u : Fin q, ∑ v : Fin q, walk q 5 u v := by
  have h (m : ℕ) (u v : Fin q) : V Rel q m u v = walk q m u v := by
    induction m generalizing u v with
    | zero => exact V_zero Rel q u v
    | succ m ih => rw [V_succ, walk]; simp_rw [ih]
  rw [bc, b_eq Rel q 5]
  simp_rw [h]

/-- The triangular system for the c_j, over an arbitrary function (kept apart from surjCount, whose
values the kernel would otherwise compute when it compares terms). -/
lemma solve (s : ℕ → ℕ)
    (e0 : 0 = ∑ j ∈ range 8, (0 : ℕ).choose j * s j)
    (e1 : 1 = ∑ j ∈ range 8, (1 : ℕ).choose j * s j)
    (e2 : 128 = ∑ j ∈ range 8, (2 : ℕ).choose j * s j)
    (e3 : 1465 = ∑ j ∈ range 8, (3 : ℕ).choose j * s j)
    (e4 : 8210 = ∑ j ∈ range 8, (4 : ℕ).choose j * s j)
    (e5 : 31677 = ∑ j ∈ range 8, (5 : ℕ).choose j * s j)
    (e6 : 96690 = ∑ j ∈ range 8, (6 : ℕ).choose j * s j)
    (e7 : 250913 = ∑ j ∈ range 8, (7 : ℕ).choose j * s j) :
    s 0 = 0 ∧ s 1 = 1 ∧ s 2 = 126 ∧ s 3 = 1084 ∧ s 4 = 3114 ∧ s 5 = 4002 ∧ s 6 = 2392 ∧ s 7 = 544 := by
  norm_num [sum_range_succ, Nat.choose] at *
  omega

lemma c_vals : surjCount (Win Rel (L := 7)) 0 = 0 ∧ surjCount (Win Rel (L := 7)) 1 = 1 ∧ surjCount (Win Rel (L := 7)) 2 = 126 ∧ surjCount (Win Rel (L := 7)) 3 = 1084 ∧ surjCount (Win Rel (L := 7)) 4 = 3114 ∧ surjCount (Win Rel (L := 7)) 5 = 4002 ∧ surjCount (Win Rel (L := 7)) 6 = 2392 ∧ surjCount (Win Rel (L := 7)) 7 = 544 := by
  have e (q : ℕ) : bc q = ∑ j ∈ range 8, q.choose j * surjCount (Win Rel (L := 7)) j :=
    rank_decomp _ win_inv q
  refine solve _ (Eq.trans ?_ (e 0)) (Eq.trans ?_ (e 1)) (Eq.trans ?_ (e 2)) (Eq.trans ?_ (e 3)) (Eq.trans ?_ (e 4)) (Eq.trans ?_ (e 5)) (Eq.trans ?_ (e 6)) (Eq.trans ?_ (e 7))
  all_goals rw [eval_bc]; decide +kernel

lemma a_sum (n : ℕ) : (a n : ℚ) = ∑ j ∈ range 8, (((n + 1).choose j : ℕ) : ℚ) *
    (surjCount (Win Rel (L := 7)) j : ℚ) := by
  have h := rank_decomp (Win Rel (L := 7)) win_inv (n + 1)
  have ha : a n = ((univ : Finset (Fin 7 → Fin (n + 1))).filter
      (fun x => Win Rel (fun i => (x i : ℕ)))).card := by
    unfold a
    exact congrArg Finset.card (filter_congr (fun x _ => Iff.rfl))
  rw [ha, h]
  simp only [Nat.cast_sum, Nat.cast_mul]

/-- a(n) as a polynomial in n. -/
lemma a_poly (n : ℕ) : (a n : ℚ) = 1 + (333 / 35) * (n : ℚ) + (1361 / 45) * (n : ℚ) ^ 2 + (7807 / 180) * (n : ℚ) ^ 3 + (557 / 18) * (n : ℚ) ^ 4 + (1981 / 180) * (n : ℚ) ^ 5 + (163 / 90) * (n : ℚ) ^ 6 + (34 / 315) * (n : ℚ) ^ 7 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩ := c_vals
  rw [a_sum]
  simp only [sum_range_succ, sum_range_zero, choose_q, prod_range_succ, prod_range_zero,
    c0, c1, c2, c3, c4, c5, c6, c7, Nat.factorial]
  push_cast
  ring

end OMA.S_oeis_a200842

open OMA.S_oeis_a200842 PowerSeries in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a200842.main := by
  have h := a_poly
  generalize a = f at h ⊢
  constructor
  · ring_nf
    ext (_|_|_|_|_|_|_|_|_|n) <;>
      simp (disch := omega) [coeff_X, coeff_X_pow, coeff_mul_X_pow', -eq_intCast, ← map_ofNat C, h] <;> ring
  · intro n hn
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    qify
    simp (disch := omega) [h]
    ring
