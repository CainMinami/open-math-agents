import OMAStatements.S_mo_392310_c2

namespace OMA.S_mo_392310_c2

variable {I : Instance}

private lemma empty_of_blocked (h : blocked I) : lattice I = ∅ := by
  obtain ⟨i, hi, hb⟩ := h
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hb.not_ge (by simpa [hi] using hx i)

private lemma zero_dim (hn : I.n = 0) (h : ¬ blocked I) :
    lattice I = {0} := by
  have : IsEmpty (Fin I.n) := by rw [hn]; infer_instance
  ext x
  constructor
  · intro _
    exact Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)
  · intro _ i
    have hb : I.b i ≤ 0 := le_of_not_gt fun hi =>
      h ⟨i, fun j => isEmptyElim j, hi⟩
    simpa using hb

/- 没有矛盾零行时，以各右端上取整之和为起点，沿全一方向逐步增加。 -/
private lemma infinite_of_unblocked (hn : 0 < I.n)
    (ha : ∀ i j, I.A i j = 0 ∨ I.A i j = 1) (h : ¬ blocked I) :
    (lattice I).Infinite := by
  let B := ∑ i, ⌈I.b i⌉₊
  let f : ℕ → Fin I.n → ℤ := fun k _ => ↑(B + k)
  have hf : Function.Injective f := by
    intro k l he
    have he' := congrFun he ⟨0, hn⟩
    simpa [f] using he'
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨k, rfl⟩ i
  have hnneg (j : Fin I.n) : 0 ≤ (I.A i j : ℝ) * (f k j : ℝ) := by
    rcases ha i j with hj | hj <;> simp [hj, f]
    positivity
  by_cases hi : 0 < I.b i
  · obtain ⟨j, hj⟩ : ∃ j, I.A i j ≠ 0 := by
      by_contra! hz
      exact h ⟨i, hz, hi⟩
    have hb : ⌈I.b i⌉₊ ≤ B :=
      Finset.single_le_sum (f := fun l => ⌈I.b l⌉₊)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    refine le_trans ?_ (Finset.single_le_sum (fun l _ => hnneg l) (Finset.mem_univ j))
    rw [(ha i j).resolve_left hj, Int.cast_one, one_mul]
    apply (Nat.le_ceil (I.b i)).trans
    change (⌈I.b i⌉₊ : ℝ) ≤ (((B + k : ℕ) : ℤ) : ℝ)
    exact_mod_cast hb.trans (Nat.le_add_right B k)
  · exact (le_of_not_gt hi).trans (Finset.sum_nonneg fun j _ => hnneg j)

private lemma exact_count (s : Finset (Fin I.n → ℤ)) (hs : lattice I = ↑s)
    (v : Bool) : correct I v ↔ s.card % 2 = v.toNat := by
  constructor
  · rintro ⟨t, ht, hv⟩
    have : t = s := Finset.coe_injective (ht.trans hs)
    rwa [← this]
  · exact fun hv => ⟨s, hs.symm, hv⟩

private lemma parity_iff (ha : ∀ i j, I.A i j = 0 ∨ I.A i j = 1) (v : Bool) :
    correct I v ↔ (blocked I ∧ v = false) ∨ (I.n = 0 ∧ ¬ blocked I ∧ v = true) := by
  by_cases h : blocked I
  · rw [exact_count ∅ (by simpa using empty_of_blocked h)]
    cases v <;> simp [h]
  by_cases hn : I.n = 0
  · rw [exact_count {0} (by simpa using zero_dim hn h)]
    cases v <;> simp [h, hn]
  · have hinf := infinite_of_unblocked (Nat.pos_of_ne_zero hn) ha h
    simp only [h, hn, false_and, or_self, iff_false]
    rintro ⟨s, hs, _⟩
    exact hinf (hs ▸ s.finite_toSet)

open Turing

private lemma poly_of_blocked {D : Set Instance} (e : Instance → List Bool)
    (h : ∀ I ∈ D, blocked I) : polyTime D e := by
  let M : TM0.Machine (Option Bool) (Fin 2) :=
    fun q _ => if q = 0 then some (1, .write (some false)) else none
  refine ⟨1, M, 1, ?_⟩
  intro I hi
  refine ⟨1, by simp, ⟨1, (Tape.mk₁ ((e I).map some)).write (some false)⟩,
    rfl, rfl, false, rfl, ∅, ?_, rfl⟩
  simp [empty_of_blocked (h I hi)]

private lemma nc_of_blocked {D : Set Instance} (e : Instance → List Bool)
    (h : ∀ I ∈ D, blocked I) : ncOne D e := by
  refine ⟨fun _ => .const false, 1, fun _ => Nat.zero_le _, ?_⟩
  intro I hi
  exact ⟨∅, by simp [empty_of_blocked (h I hi)], rfl⟩

private lemma criteria {D : Set Instance} (e : Instance → List Bool)
    (ha : ∀ I ∈ D, ∀ i j, I.A i j = 0 ∨ I.A i j = 1)
    (hn : ∀ I ∈ D, 0 < I.n) :
    (polyTime D e ↔ ∀ I ∈ D, blocked I) ∧
    (ncOne D e ↔ ∀ I ∈ D, blocked I) := by
  have need (I) (hi : I ∈ D) (v) (hv : correct I v) : blocked I :=
    ((parity_iff (ha I hi) v).mp hv).elim And.left
      (fun b => ((hn I hi).ne' b.1).elim)
  refine ⟨⟨?_, poly_of_blocked e⟩, ⟨?_, nc_of_blocked e⟩⟩
  · rintro ⟨_, _, _, run⟩ I hi
    obtain ⟨_, _, _, _, _, v, _, hv⟩ := run I hi
    exact need I hi v hv
  · rintro ⟨_, _, _, run⟩ I hi
    exact need I hi _ (run I hi)

/- 任意行数下重复约束 xⱼ ≥ 1。若行数为零，区域为整个空间。 -/
private def rows {n : ℕ} (m : ℕ) (j : Fin n) : Instance :=
  ⟨m, n, Matrix.of (fun _ k => if k = j then 1 else 0), fun _ => 1⟩

private lemma rows_tu {n : ℕ} (m : ℕ) (j : Fin n) :
    (rows m j).A.IsTotallyUnimodular := by
  intro k f g _ _
  match k with
  | 0 => exact ⟨1, by simp⟩
  | 1 =>
    change Fin 1 → Fin n at g
    rw [Matrix.det_fin_one]
    change (∃ s : SignType, s.cast = (if g 0 = j then (1 : ℤ) else 0))
    by_cases h : g 0 = j
    · exact ⟨1, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩
  | k + 2 =>
    refine ⟨0, ?_⟩
    rw [SignType.coe_zero, eq_comm]
    exact Matrix.det_zero_of_row_eq (show (0 : Fin (k + 2)) ≠ 1 by simp) rfl

private lemma rows_region {n : ℕ} (m : ℕ) (j : Fin n) (x : Fin n → ℝ) :
    x ∈ region (rows m j) ↔ ∀ _ : Fin m, 1 ≤ x j := by
  change (∀ _ : Fin m, 1 ≤ ∑ k : Fin n, ((if k = j then 1 else 0 : ℤ) : ℝ) * x k) ↔ _
  simp [ite_mul]

private lemma rows_integral {n : ℕ} (m : ℕ) (j : Fin n) :
    integralPolyhedron (rows m j) := by
  apply Set.Subset.antisymm
  · intro x hx
    have h := (rows_region m j x).mp hx
    let t : Fin n → Set ℝ := fun k =>
      {z | ∃ a : ℤ, (a : ℝ) = z ∧ (k = j → ∀ _ : Fin m, 1 ≤ a)}
    refine convexHull_mono (s := Set.univ.pi t) ?_ ?_
    · intro y hy
      have hy' (k : Fin n) : ∃ a : ℤ, (a : ℝ) = y k ∧
          (k = j → ∀ _ : Fin m, 1 ≤ a) := hy k (Set.mem_univ k)
      choose z hz hbound using hy'
      refine ⟨z, (rows_region m j _).mpr ?_, funext hz⟩
      intro i
      exact_mod_cast hbound j rfl i
    · apply mem_convexHull_pi
      intro k _
      have hf : (⌊x k⌋ : ℝ) ∈ t k := by
        refine ⟨_, rfl, ?_⟩
        rintro rfl i
        exact Int.le_floor.mpr (by simpa using h i)
      have hc : (⌈x k⌉ : ℝ) ∈ t k := by
        refine ⟨_, rfl, ?_⟩
        rintro rfl i
        exact_mod_cast (h i).trans (Int.le_ceil _)
      apply segment_subset_convexHull hf hc
      rw [segment_eq_Icc ((Int.floor_le _).trans (Int.le_ceil _))]
      exact ⟨Int.floor_le _, Int.le_ceil _⟩
  · apply convexHull_min
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro x hx y hy a b ha hb hab
      apply (rows_region m j _).mpr
      intro i
      calc
        (1 : ℝ) = a * 1 + b * 1 := by simpa using hab.symm
        _ ≤ a * x j + b * y j :=
          add_le_add (mul_le_mul_of_nonneg_left ((rows_region m j x).mp hx i) ha)
            (mul_le_mul_of_nonneg_left ((rows_region m j y).mp hy i) hb)

private lemma obstruction (p : Polynomial ℕ) (literal integral tu : Bool)
    {n : ℕ} (j : Fin n) (hs : literal = true → n ≤ 8) :
    ∃ I ∈ inputs p literal integral tu, I.n = n ∧ I.m = p.eval n ∧
      ∀ v, ¬ correct I v := by
  let m := p.eval n
  have ha : ∀ i k, (rows m j).A i k = 0 ∨ (rows m j).A i k = 1 := by
    intro i k
    change Fin n at k
    change (if k = j then (1 : ℤ) else 0) = 0 ∨ (if k = j then (1 : ℤ) else 0) = 1
    split <;> simp
  refine ⟨rows m j, ⟨le_rfl, ha, by simp [rows], ?_,
    fun _ => rows_integral m j, fun _ => rows_tu m j⟩, rfl, rfl, ?_⟩
  · intro i
    cases literal
    · change (Finset.univ.filter fun k : Fin n =>
        (if k = j then (1 : ℤ) else 0) ≠ 0).card ≤ 8
      refine le_trans (Finset.card_le_card (t := {j}) ?_) (by simp)
      intro k hk
      simpa using hk
    · apply (Finset.card_filter_le _ _).trans
      change (Finset.univ : Finset (Fin n)).card ≤ 8
      simpa using hs rfl
  · intro v hv
    have hb : ¬ blocked (rows m j) := by
      rintro ⟨i, hi, _⟩
      have hz := hi j
      change (if j = j then (1 : ℤ) else 0) = 0 at hz
      simp at hz
    rcases (parity_iff ha v).mp hv with h | h
    · exact hb h.1
    · exact (Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt j.isLt)) h.1

end OMA.S_mo_392310_c2

open OMA.S_mo_392310_c2

theorem OMA.solution : type_of% @OMA.S_mo_392310_c2.main := by
  intro p literal integral tu e S
  obtain ⟨I, hi, _, _, bad⟩ := obstruction p literal integral tu (0 : Fin 1)
    (fun _ => by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨_, _, _, run⟩
    obtain ⟨_, _, _, _, _, v, _, hv⟩ := run I hi
    exact bad v hv
  · rintro ⟨_, _, _, run⟩
    exact bad _ (run I hi)
  · intro J hj
    exact parity_iff hj.2.1
  · intro D hd hn
    exact criteria e (fun _ h => (hd h).2.1) hn
