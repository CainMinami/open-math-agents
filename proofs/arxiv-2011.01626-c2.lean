import OMAStatements.S_arxiv_2011_01626_c2
import Mathlib

open OMA.S_arxiv_2011_01626_c2

namespace MultiTuran

variable {n : ℕ}

lemma mem_pairs {S : Finset (Fin n)} {x y : Fin n} :
    s(x, y) ∈ pairs S ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y := by
  simp [pairs, Finset.mem_filter, and_assoc]

lemma pairs_insert {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) :
    pairs (insert u S) = S.image (fun x => s(u, x)) ∪ pairs S := by
  ext e
  induction e with
  | _ x y =>
    rw [mem_pairs, Finset.mem_union, mem_pairs, Finset.mem_image]
    simp only [Finset.mem_insert, Sym2.eq_iff]
    constructor
    · rintro ⟨rfl | hx, rfl | hy, hne⟩
      · exact absurd rfl hne
      · exact Or.inl ⟨y, hy, Or.inl ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨x, hx, Or.inr ⟨rfl, rfl⟩⟩
      · exact Or.inr ⟨hx, hy, hne⟩
    · rintro (⟨z, hz, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨hx, hy, hne⟩)
      · exact ⟨Or.inl rfl, Or.inr hz, fun h => hu (h ▸ hz)⟩
      · exact ⟨Or.inr hz, Or.inl rfl, fun h => hu (h ▸ hz)⟩
      · exact ⟨Or.inr hx, Or.inr hy, hne⟩

lemma pairs_disj {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) :
    Disjoint (S.image (fun x => s(u, x))) (pairs S) := by
  rw [Finset.disjoint_left]
  intro e he he'
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 he
  exact hu (mem_pairs.1 he').1

lemma mk_inj (u : Fin n) : Function.Injective (fun x => s(u, x)) := by
  intro x y h
  have h' := Sym2.eq_iff.1 h
  rcases h' with ⟨_, h⟩ | ⟨h1, h2⟩
  · exact h
  · rw [h2, ← h1]

lemma prod_insert (w : Sym2 (Fin n) → ℕ) {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) :
    ∏ e ∈ pairs (insert u S), w e = (∏ x ∈ S, w s(u, x)) * ∏ e ∈ pairs S, w e := by
  rw [pairs_insert hu, Finset.prod_union (pairs_disj hu), Finset.prod_image]
  exact fun x _ y _ h => mk_inj u h

lemma sum_insert (w : Sym2 (Fin n) → ℕ) {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S) :
    ∑ e ∈ pairs (insert u S), w e = (∑ x ∈ S, w s(u, x)) + ∑ e ∈ pairs S, w e := by
  rw [pairs_insert hu, Finset.sum_union (pairs_disj hu), Finset.sum_image]
  exact fun x _ y _ h => mk_inj u h

lemma prod_two (w : Sym2 (Fin n) → ℕ) {S : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (hu : u ∉ S) (hv : v ∉ S) :
    ∏ e ∈ pairs (insert u (insert v S)), w e =
      w s(u, v) * (∏ x ∈ S, w s(u, x) * w s(v, x)) * ∏ e ∈ pairs S, w e := by
  rw [prod_insert w (by simp [huv, hu]), prod_insert w hv, Finset.prod_insert hv,
    Finset.prod_mul_distrib]
  ring

lemma card_pairs (S : Finset (Fin n)) : (pairs S).card = S.card.choose 2 := by
  induction S using Finset.induction_on with
  | empty => simp [pairs]
  | insert u S hu ih =>
    have := sum_insert (fun _ => 1) hu
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
    rw [this, ih, Finset.card_insert_of_notMem hu, Nat.choose_succ_succ' S.card 1,
      Nat.choose_one_right]

/-! The construction satisfies the constraint. -/

lemma pairs_map {m : ℕ} (f : Fin m ↪ Fin n) :
    pairs (Finset.univ.map f) = (pairs Finset.univ).image (Sym2.map f) := by
  ext e
  induction e with
  | _ x y =>
    rw [mem_pairs, Finset.mem_image]
    constructor
    · rintro ⟨hx, hy, hne⟩
      obtain ⟨x', _, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨y', _, rfl⟩ := Finset.mem_map.1 hy
      exact ⟨s(x', y'), mem_pairs.2 ⟨Finset.mem_univ _, Finset.mem_univ _,
        fun h => hne (by rw [h])⟩, rfl⟩
    · rintro ⟨e, he, h⟩
      induction e with
      | _ x' y' =>
        have hne := (mem_pairs.1 he).2.2
        rw [Sym2.map_mk] at h
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by simp, by simp, fun h => hne (f.injective h)⟩
        · exact ⟨by simp, by simp, fun h => hne (f.injective h).symm⟩

lemma lower (r d a s n : ℕ) (c : Fin n → Fin r) :
    IsNSQ s (maxSum r d a s) (construction a d c) := by
  intro S hS
  obtain ⟨f, hf⟩ : ∃ f : Fin s ↪ Fin n, ∀ i, f i = S.orderEmbOfFin hS i :=
    ⟨(S.orderEmbOfFin hS).toEmbedding, fun _ => rfl⟩
  have hmap : Finset.univ.map f = S := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, hf]
    have := Finset.range_orderEmbOfFin S hS
    have h2 : x ∈ Set.range (S.orderEmbOfFin hS) ↔ x ∈ S := by rw [this]; exact Finset.mem_coe
    exact h2
  rw [← hmap, pairs_map, Finset.sum_image (fun x _ y _ h => Sym2.map.injective f.injective h)]
  have : ∀ e, construction a d c (Sym2.map f e) = construction a d (fun i => c (f i)) e := by
    intro e
    induction e with
    | _ x y => rfl
  simp only [this]
  exact Finset.le_sup (f := fun c : Fin s → Fin r =>
    ∑ e ∈ pairs Finset.univ, construction a d c e) (Finset.mem_univ _)

/-! The case `r = 1`. -/

lemma step_up (w : Sym2 (Fin n) → ℕ) (b m : ℕ) (hm : 2 ≤ m)
    (h : IsNSQ m (b * m.choose 2) w) : IsNSQ (m + 1) (b * (m + 1).choose 2) w := by
  intro T hT
  have h1 : ∑ v ∈ T, ∑ e ∈ pairs (T.erase v), w e = (m - 1) * ∑ e ∈ pairs T, w e := by
    have e1 : ∀ v ∈ T, ∑ e ∈ pairs (T.erase v), w e
        = ∑ e ∈ pairs T, if v ∉ e then w e else 0 := by
      intro v _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext e
      induction e with
      | _ x y =>
        rw [mem_pairs, Finset.mem_filter, mem_pairs]
        simp only [Finset.mem_erase, Sym2.mem_iff]
        tauto
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    induction e with
    | _ x y =>
      obtain ⟨hx, hy, hne⟩ := mem_pairs.1 he
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      congr 1
      have : T.filter (fun v => ¬ v ∈ s(x, y)) = (T.erase x).erase y := by
        ext v; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_erase]; tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hy⟩),
        Finset.card_erase_of_mem hx, hT]
      omega
  have h2 : ∑ v ∈ T, ∑ e ∈ pairs (T.erase v), w e ≤ (m + 1) * (b * m.choose 2) := by
    calc _ ≤ ∑ _v ∈ T, b * m.choose 2 := Finset.sum_le_sum fun v hv =>
          h _ (by rw [Finset.card_erase_of_mem hv, hT]; rfl)
      _ = _ := by rw [Finset.sum_const, hT, smul_eq_mul]
  rw [h1] at h2
  have h3 : (m + 1) * m.choose 2 = (m - 1) * (m + 1).choose 2 := by
    have a1 := Nat.add_one_mul_choose_eq m 1
    have a2 := Nat.choose_succ_right_eq m 1
    rw [Nat.choose_one_right] at a1 a2
    have a3 : (m + 1) * m * (m - 1) = (m + 1).choose 2 * 2 * (m - 1) := by rw [a1]
    have a4 : (m + 1) * (m.choose 2 * 2) = (m + 1) * (m * (m - 1)) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, a2]
    nlinarith
  have h4 : (m - 1) * ∑ e ∈ pairs T, w e ≤ (m - 1) * (b * (m + 1).choose 2) := by
    calc _ ≤ _ := h2
      _ = b * ((m + 1) * m.choose 2) := by ring
      _ = _ := by rw [h3]; ring
  exact Nat.le_of_mul_le_mul_left h4 (by omega)

lemma amgm {ι : Type} (T : Finset ι) (w : ι → ℕ) (b : ℕ) (hb : 1 ≤ b)
    (h : ∑ i ∈ T, w i ≤ b * T.card) : ∏ i ∈ T, w i ≤ b ^ T.card := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h1 : ∀ i ∈ T, (w i : ℝ) ≤ b * Real.exp (w i / b - 1) := by
    intro i _
    have := Real.add_one_le_exp ((w i : ℝ) / b - 1)
    calc (w i : ℝ) = b * (w i / b - 1 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hb'.le
  have h2 : ((∏ i ∈ T, w i : ℕ) : ℝ) ≤ (b : ℝ) ^ T.card := by
    push_cast
    calc ∏ i ∈ T, (w i : ℝ) ≤ ∏ i ∈ T, (b * Real.exp (w i / b - 1)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) h1
      _ = (b : ℝ) ^ T.card * Real.exp (∑ i ∈ T, ((w i : ℝ) / b - 1)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Real.exp_sum]
      _ ≤ (b : ℝ) ^ T.card * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [Real.exp_le_one_iff, Finset.sum_sub_distrib, ← Finset.sum_div]
          have h' : (∑ i ∈ T, (w i : ℝ)) ≤ b * T.card := by exact_mod_cast h
          have : (∑ i ∈ T, (w i : ℝ)) / b ≤ T.card := by
            rw [div_le_iff₀ hb']; linarith
          simpa using this
      _ = _ := mul_one _
  exact_mod_cast h2

lemma constr_one (a d : ℕ) (c : Fin n → Fin 1) (e : Sym2 (Fin n)) :
    construction a d c e = a - d := by
  induction e with
  | _ x y => simp [construction, Subsingleton.elim (c x) (c y)]

lemma case_one (a d s n : ℕ) (hd : d < a) (hs : 2 ≤ s) (hn : s ≤ n) :
    ConjectureHolds 1 d a s n := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Fin 1))
      ⟨fun _ => 0, Finset.mem_univ _⟩ (fun c => edgeProduct (construction a d c))
    exact ⟨_, lower 1 d a s n c, hc⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hsum : maxSum 1 d a s = (a - d) * s.choose 2 := by
      unfold maxSum
      simp only [constr_one, Finset.sum_const, card_pairs, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      rw [Finset.sup_const ⟨fun _ => 0, Finset.mem_univ _⟩, mul_comm]
    rw [hsum] at hw
    have hall : ∀ m, s ≤ m → IsNSQ m ((a - d) * m.choose 2) w := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact hw
      | succ m hm ih => exact step_up w _ m (by omega) ih
    have h1 := hall n hn Finset.univ (by simp)
    have hcard : (pairs (Finset.univ : Finset (Fin n))).card = n.choose 2 := by
      rw [card_pairs]; simp
    rw [← hcard] at h1
    have h2 := amgm _ _ _ (by omega) h1
    refine le_trans h2 ?_
    have h3 : (a - d) ^ (pairs (Finset.univ : Finset (Fin n))).card
        = edgeProduct (construction a d (fun _ : Fin n => (0 : Fin 1))) := by
      unfold edgeProduct
      simp only [constr_one, Finset.prod_const]
    rw [h3]
    exact Finset.le_sup (f := fun c : Fin n → Fin 1 => edgeProduct (construction a d c))
      (Finset.mem_univ _)

/-! The case `r = 2`, `d = 0`, `s = 3`. -/

lemma mul_bound {a x y : ℕ} (h : x + y ≤ 2 * a + 1) : x * y ≤ a * (a + 1) := by
  rcases Nat.le_total x y with hxy | hxy
  · have hx : x ≤ a := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
    have : y ≤ x + 2 * t + 1 := by omega
    nlinarith [Nat.mul_le_mul_left x this]
  · have hx : y ≤ a := by omega
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hx
    have : x ≤ y + 2 * t + 1 := by omega
    nlinarith [Nat.mul_le_mul_right y this]

lemma triple_bound {a m x y : ℕ} (hm : a + 1 ≤ m) (h : m + x + y ≤ 3 * a + 2) :
    m * (x * y) ≤ (a + 1) * (a * (a + 1)) := by
  rcases Nat.eq_or_lt_of_le hm with h1 | h1
  · subst h1
    exact Nat.mul_le_mul_left _ (mul_bound (by omega))
  · have hm2 : a + 2 ≤ m := h1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
    have h2 : x + y + k ≤ 2 * a := by omega
    zify at h2 ⊢
    have hk : (0 : ℤ) ≤ k := by positivity
    have hx : (0 : ℤ) ≤ x := by positivity
    have hy : (0 : ℤ) ≤ y := by positivity
    have ha : (0 : ℤ) ≤ a := by positivity
    have h3 : 4 * ((x : ℤ) * y) ≤ (2 * a - k) ^ 2 := by
      have e1 : 4 * ((x : ℤ) * y) ≤ (x + y) ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
      have e2 : ((x : ℤ) + y) ^ 2 ≤ (2 * a - k) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); linarith
      linarith
    have h4 : ((a : ℤ) + 2 + k) * (4 * (x * y)) ≤ (a + 2 + k) * (2 * a - k) ^ 2 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : ((a : ℤ) + 2 + k) * (2 * a - k) ^ 2 ≤ 4 * ((a + 1) * (a * (a + 1))) := by
      have hk2 : (k : ℤ) ≤ 2 * a := by linarith
      have e1 : (k : ℤ) ^ 2 * k ≤ k ^ 2 * (2 * a) := mul_le_mul_of_nonneg_left hk2 (by positivity)
      have e2 : (k : ℤ) * k ≤ k * (2 * a) := mul_le_mul_of_nonneg_left hk2 hk
      have e3 : (0 : ℤ) ≤ a * k ^ 2 := by positivity
      have e4 : (0 : ℤ) ≤ a * k := by positivity
      nlinarith
    linarith

lemma constr_diff (a : ℕ) (c : Fin n → Fin 2) {x y : Fin n} (h : c x ≠ c y) :
    construction a 0 c s(x, y) = a + 1 := by simp [construction, h]

lemma constr_same (a : ℕ) (c : Fin n → Fin 2) {x y : Fin n} (h : c x = c y) :
    construction a 0 c s(x, y) = a := by simp [construction, h]

lemma constr_ge (a : ℕ) (c : Fin n → Fin 2) (e : Sym2 (Fin n)) : a ≤ construction a 0 c e := by
  induction e with
  | _ x y =>
    by_cases h : c x = c y
    · rw [constr_same a c h]
    · rw [constr_diff a c h]; omega

lemma constr_congr (a : ℕ) (c c' : Fin n → Fin 2) (S : Finset (Fin n))
    (h : ∀ x ∈ S, c x = c' x) :
    ∏ e ∈ pairs S, construction a 0 c e = ∏ e ∈ pairs S, construction a 0 c' e := by
  refine Finset.prod_congr rfl fun e he => ?_
  induction e with
  | _ x y =>
    obtain ⟨hx, hy, _⟩ := mem_pairs.1 he
    simp [construction, h x hx, h y hy]

/-- Adding two vertices of different colours multiplies the product by a fixed amount. -/
lemma constr_two (a : ℕ) (c : Fin n → Fin 2) {S : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (hu : u ∉ S) (hv : v ∉ S) : ∃ c' : Fin n → Fin 2,
    ∏ e ∈ pairs (insert u (insert v S)), construction a 0 c' e =
      (a + 1) * (a * (a + 1)) ^ S.card * ∏ e ∈ pairs S, construction a 0 c e := by
  let c' : Fin n → Fin 2 := fun x => if x = u then 0 else if x = v then 1 else c x
  have cu : c' u = 0 := by simp [c']
  have cv : c' v = 1 := by simp [c', huv.symm]
  have cS : ∀ x ∈ S, c' x = c x := by
    intro x hx
    have h1 : x ≠ u := fun h => hu (h ▸ hx)
    have h2 : x ≠ v := fun h => hv (h ▸ hx)
    simp [c', h1, h2]
  refine ⟨c', ?_⟩
  rw [prod_two _ huv hu hv, constr_congr a c' c S cS, constr_diff a c' (by rw [cu, cv]; decide)]
  congr 2
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun x _ => ?_
  rcases (by omega : c' x = 0 ∨ c' x = 1) with h | h
  · rw [constr_same a c' (by rw [cu, h]), constr_diff a c' (by rw [cv, h]; decide)]
  · rw [constr_diff a c' (by rw [cu, h]; decide), constr_same a c' (by rw [cv, h])]; ring

lemma main_two (a : ℕ) (w : Sym2 (Fin n) → ℕ) (hw : IsNSQ 3 (3 * a + 2) w) :
    ∀ (m : ℕ) (T : Finset (Fin n)), T.card = m → m ≠ 2 → ∃ c : Fin n → Fin 2,
      ∏ e ∈ pairs T, w e ≤ ∏ e ∈ pairs T, construction a 0 c e := by
  have htri : ∀ u v x : Fin n, u ≠ v → u ≠ x → v ≠ x →
      w s(u, v) + w s(u, x) + w s(v, x) ≤ 3 * a + 2 := by
    intro u v x h1 h2 h3
    have h := hw (insert u (insert v {x})) (by
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3])]; simp)
    rw [sum_insert w (by simp [h1, h2]), sum_insert w (by simp [h3]),
      Finset.sum_insert (by simp [h3])] at h
    have : pairs ({x} : Finset (Fin n)) = ∅ := by
      rw [← Finset.card_eq_zero, card_pairs]; rfl
    simp [this] at h
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro T hT hm
    by_cases hsmall : ∀ e ∈ pairs T, w e ≤ a
    · exact ⟨fun _ => 0, Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        fun e he => (hsmall e he).trans (constr_ge a _ e)⟩
    push Not at hsmall
    obtain ⟨e0, he0, hbig⟩ := hsmall
    obtain ⟨e, he, hmax⟩ := Finset.exists_max_image (pairs T) w ⟨e0, he0⟩
    have hbig' : a + 1 ≤ w e := Nat.succ_le_of_lt (hbig.trans_le (hmax e0 he0))
    induction e with
    | _ u v =>
    obtain ⟨hu, hv, huv⟩ := mem_pairs.1 he
    obtain ⟨S, hS⟩ : ∃ S, S = (T.erase u).erase v := ⟨_, rfl⟩
    have huS : u ∉ S := by simp [hS]
    have hvS : v ∉ S := by simp [hS]
    have hTS : T = insert u (insert v S) := by
      rw [hS, Finset.insert_erase (Finset.mem_erase.2 ⟨huv.symm, hv⟩), Finset.insert_erase hu]
    have hcard : S.card + 2 = m := by
      rw [← hT, hTS, Finset.card_insert_of_notMem (by simp [huv, huS]),
        Finset.card_insert_of_notMem hvS]
    have hx : ∀ x ∈ S, w s(u, v) + w s(u, x) + w s(v, x) ≤ 3 * a + 2 := fun x hxS =>
      htri u v x huv (fun h => huS (h ▸ hxS)) (fun h => hvS (h ▸ hxS))
    have hprod : ∀ x ∈ S, w s(u, x) * w s(v, x) ≤ a * (a + 1) := fun x hxS =>
      mul_bound (by have := hx x hxS; omega)
    have h3 : ∀ x ∈ S, w s(u, v) * (w s(u, x) * w s(v, x)) ≤ (a + 1) * (a * (a + 1)) :=
      fun x hxS => triple_bound hbig' (hx x hxS)
    obtain ⟨z, hz⟩ : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    by_cases h2 : S.card = 2
    · obtain ⟨y, hy⟩ : ∃ y, S.erase z = {y} := by
        rw [← Finset.card_eq_one, Finset.card_erase_of_mem hz, h2]
      have hyS : y ∈ S := Finset.mem_of_mem_erase (by rw [hy]; simp : y ∈ S.erase z)
      have hyz : z ≠ y := by
        have : y ∈ S.erase z := by rw [hy]; simp
        exact (Finset.ne_of_mem_erase this).symm
      have hSe : S = insert z {y} := by rw [← hy, Finset.insert_erase hz]
      have hpy : pairs ({y} : Finset (Fin n)) = ∅ := by
        rw [← Finset.card_eq_zero, card_pairs]; rfl
      have hpS : ∀ f : Sym2 (Fin n) → ℕ, ∏ e ∈ pairs S, f e = f s(z, y) := by
        intro f
        rw [hSe, prod_insert f (by simp [hyz]), hpy]; simp
      obtain ⟨c', hc'⟩ := constr_two a (fun x => if x = z then 0 else 1) huv huS hvS
      refine ⟨c', ?_⟩
      rw [hTS, hc', prod_two w huv huS hvS, hpS, hpS, constr_diff a _ (by simp [hyz.symm]), h2]
      have hzy : w s(z, y) ≤ w s(u, v) := hmax _ (mem_pairs.2 ⟨by rw [hTS]; simp [hz],
        by rw [hTS]; simp [hyS], hyz⟩)
      have e1 : ∏ x ∈ S, w s(u, x) * w s(v, x)
          = (w s(u, z) * w s(v, z)) * (w s(u, y) * w s(v, y)) := by
        rw [hSe, Finset.prod_insert (by simp [hyz]), Finset.prod_singleton]
      rw [e1]
      calc w s(u, v) * ((w s(u, z) * w s(v, z)) * (w s(u, y) * w s(v, y))) * w s(z, y)
          = (w s(u, v) * (w s(u, z) * w s(v, z))) * (w s(z, y) * (w s(u, y) * w s(v, y))) := by
            ring
        _ ≤ ((a + 1) * (a * (a + 1))) * ((a + 1) * (a * (a + 1))) :=
            Nat.mul_le_mul (h3 z hz) ((Nat.mul_le_mul_right _ hzy).trans (h3 y hyS))
        _ = _ := by ring
    · obtain ⟨c, hc⟩ := ih S.card (by omega) S rfl h2
      obtain ⟨c', hc'⟩ := constr_two a c huv huS hvS
      refine ⟨c', ?_⟩
      rw [hTS, hc', prod_two w huv huS hvS]
      refine Nat.mul_le_mul ?_ hc
      rw [← Finset.mul_prod_erase S _ hz, ← mul_assoc]
      have hk : S.card = (S.erase z).card + 1 := by
        rw [Finset.card_erase_of_mem hz]; have := Finset.card_pos.2 ⟨z, hz⟩; omega
      rw [hk, pow_succ']
      rw [← mul_assoc (a + 1)]
      refine Nat.mul_le_mul (h3 z hz) ?_
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun x hxS =>
        hprod x (Finset.mem_of_mem_erase hxS)

lemma maxSum_two (a : ℕ) : maxSum 2 0 a 3 ≤ 3 * a + 2 := by
  refine Finset.sup_le fun c _ => ?_
  have h : pairs (Finset.univ : Finset (Fin 3)) = {s(0, 1), s(0, 2), s(1, 2)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hle : ∀ x y : Fin 3, construction a 0 c s(x, y) ≤ a + 1 := by
    intro x y
    by_cases h : c x = c y
    · rw [constr_same a c h]; omega
    · rw [constr_diff a c h]
  have h1 := hle 0 1
  have h2 := hle 0 2
  have h3 := hle 1 2
  by_cases e1 : c 0 = c 1
  · rw [constr_same a c e1] at *; omega
  · by_cases e2 : c 0 = c 2
    · rw [constr_same a c e2] at *; omega
    · have e3 : c 1 = c 2 := by omega
      rw [constr_same a c e3] at *; omega

lemma case_two (a n : ℕ) (hn : 3 ≤ n) : ConjectureHolds 2 0 a 3 n := by
  refine ⟨?_, ?_⟩
  · obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n → Fin 2))
      ⟨fun _ => 0, Finset.mem_univ _⟩ (fun c => edgeProduct (construction a 0 c))
    exact ⟨_, lower 2 0 a 3 n c, hc⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨c, hc⟩ := main_two a w (fun S hS => (hw S hS).trans (maxSum_two a)) n Finset.univ
      (by simp) (by omega)
    exact hc.trans (Finset.le_sup (f := fun c : Fin n → Fin 2 => edgeProduct (construction a 0 c))
      (Finset.mem_univ _))

end MultiTuran

open MultiTuran in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_01626_c2.main := by
  exact ⟨lower, fun a d s n _ hd hs hn => case_one a d s n hd hs hn,
    fun a n _ hn => case_two a n hn⟩
