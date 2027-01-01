import OMAStatements.S_arxiv_1812_03714_c2

namespace OMA.P_1812

open Matrix BigOperators
open scoped ComplexOrder
open OMA.S_arxiv_1812_03714_c2

/-! ### Part 1: Finite posets and `PropCaractMeetSemiLattice` -/

lemma finset_glb_of_pair_glb {S : Type} [PartialOrder S]
    (hpair : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) :
    ∀ T : Finset S, T.Nonempty → ∃ m, IsGLB (T : Set S) m := by
  classical
  intro T hT
  induction hcard : T.card generalizing T with
  | zero =>
    exact absurd (Finset.card_eq_zero.mp hcard) hT.ne_empty
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨x, ?_⟩
      simp [isGLB_singleton]
    | succ m =>
      obtain ⟨x, hx⟩ := hT
      set T' := T.erase x
      have hcard' : T'.card = m + 1 := by
        simp only [T', Finset.card_erase_of_mem hx, hcard]; omega
      have hT' : T'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨m', hm'⟩ := ih T' hT' hcard'
      obtain ⟨g, hg⟩ := hpair x m'
      refine ⟨g, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_coe] at hy
        by_cases hyx : y = x
        · subst hyx; exact hg.1 (by simp)
        · have hy' : y ∈ (T' : Set S) := by
            simp only [T', Finset.mem_coe, Finset.mem_erase]
            exact ⟨hyx, hy⟩
          exact (hg.1 (by simp)).trans (hm'.1 hy')
      · intro z hz
        apply hg.2
        rintro w (rfl | rfl)
        · exact hz (by simpa using hx)
        · apply hm'.2
          intro y hy
          simp only [T', Finset.mem_coe, Finset.mem_erase] at hy
          exact hz (Finset.mem_coe.mpr hy.2)

lemma finset_lub_of_pair_lub_ub {S : Type} [PartialOrder S]
    (hpair : ∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) :
    ∀ T : Finset S, T.Nonempty → (upperBounds (T : Set S)).Nonempty → ∃ j, IsLUB (T : Set S) j := by
  classical
  intro T hT hub
  induction hcard : T.card generalizing T with
  | zero =>
    exact absurd (Finset.card_eq_zero.mp hcard) hT.ne_empty
  | succ k ih =>
    cases k with
    | zero =>
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
      refine ⟨x, ?_⟩
      simp [isLUB_singleton]
    | succ m =>
      obtain ⟨x, hx⟩ := hT
      obtain ⟨u, hu⟩ := hub
      set T' := T.erase x
      have hcard' : T'.card = m + 1 := by
        simp only [T', Finset.card_erase_of_mem hx, hcard]; omega
      have hT' : T'.Nonempty := Finset.card_pos.mp (by omega)
      have hub' : (upperBounds (T' : Set S)).Nonempty := by
        refine ⟨u, fun y hy => hu ?_⟩
        simp only [T', Finset.mem_coe, Finset.mem_erase] at hy
        exact Finset.mem_coe.mpr hy.2
      obtain ⟨j', hj'⟩ := ih T' hT' hub' hcard'
      have hx_le_u : x ≤ u := hu (Finset.mem_coe.mpr hx)
      have hj'_le_u : j' ≤ u := hj'.2 (fun y hy => by
        simp only [T', Finset.mem_coe, Finset.mem_erase] at hy
        exact hu (Finset.mem_coe.mpr hy.2))
      have hne : upperBounds ({x, j'} : Set S) ≠ ∅ := by
        intro hemp
        have hmem : u ∈ upperBounds ({x, j'} : Set S) := by
          rintro w (rfl | rfl) <;> assumption
        rw [hemp] at hmem; exact hmem
      obtain ⟨j, hj⟩ := (hpair x j').resolve_right hne
      refine ⟨j, ?_, ?_⟩
      · intro y hy
        simp only [Finset.mem_coe] at hy
        by_cases hyx : y = x
        · subst hyx; exact hj.1 (by simp)
        · have hy' : y ∈ (T' : Set S) := by
            simp only [T', Finset.mem_coe, Finset.mem_erase]
            exact ⟨hyx, hy⟩
          exact (hj'.1 hy').trans (hj.1 (by simp))
      · intro z hz
        apply hj.2
        rintro w (rfl | rfl)
        · exact hz (Finset.mem_coe.mpr hx)
        · apply hj'.2
          intro y hy
          simp only [T', Finset.mem_coe, Finset.mem_erase] at hy
          exact hz (Finset.mem_coe.mpr hy.2)

lemma meet_semilattice_iff_finset (S : Type) [Fintype S] [PartialOrder S] :
    (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
      (∀ T : Finset S, T.Nonempty → ∃ m, IsGLB (T : Set S) m) := by
  constructor
  · exact finset_glb_of_pair_glb
  · intro h f g
    classical
    obtain ⟨m, hm⟩ := h {f, g} ⟨f, by simp⟩
    exact ⟨m, by simpa using hm⟩

lemma join_semilattice_iff_finset' (S : Type) [Fintype S] [PartialOrder S] :
    (∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j) ↔
      (∀ T : Finset S, T.Nonempty → ∃ j, IsLUB (T : Set S) j) := by
  classical
  constructor
  · intro h T hT
    induction hcard : T.card generalizing T with
    | zero => exact absurd (Finset.card_eq_zero.mp hcard) hT.ne_empty
    | succ k ih =>
      cases k with
      | zero =>
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hcard
        exact ⟨x, by simpa using isLUB_singleton (a := x)⟩
      | succ m =>
        obtain ⟨x, hx⟩ := hT
        set T' := T.erase x
        have hcard' : T'.card = m + 1 := by
          simp only [T', Finset.card_erase_of_mem hx, hcard]; omega
        obtain ⟨j', hj'⟩ := ih T' (Finset.card_pos.mp (by omega)) hcard'
        obtain ⟨j, hj⟩ := h x j'
        refine ⟨j, ?_, ?_⟩
        · intro y hy
          simp only [Finset.mem_coe] at hy
          by_cases hyx : y = x
          · subst hyx; exact hj.1 (by simp)
          · have hy' : y ∈ (T' : Set S) := by
              simp only [T', Finset.mem_coe, Finset.mem_erase]; exact ⟨hyx, hy⟩
            exact (hj'.1 hy').trans (hj.1 (by simp))
        · intro z hz
          apply hj.2
          rintro w (rfl | rfl)
          · exact hz (Finset.mem_coe.mpr hx)
          · apply hj'.2
            intro y hy
            simp only [T', Finset.mem_coe, Finset.mem_erase] at hy
            exact hz (Finset.mem_coe.mpr hy.2)
  · intro h f g
    classical
    obtain ⟨j, hj⟩ := h {f, g} ⟨f, by simp⟩
    exact ⟨j, by simpa using hj⟩

lemma prop_caract_fwd (S : Type) [Fintype S] [PartialOrder S]
    (hm : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) :
    ∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅ := by
  classical
  intro f g
  set A : Finset S := Finset.univ.filter (fun h => f ≤ h ∧ g ≤ h)
  by_cases hA : A.Nonempty
  · left
    obtain ⟨j, hj⟩ := finset_glb_of_pair_glb hm A hA
    refine ⟨j, ?_, ?_⟩
    · rintro w (rfl | rfl)
      · exact hj.2 (fun h hh => (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2.1)
      · exact hj.2 (fun h hh => (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2.2)
    · intro z hz
      apply hj.1
      simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz (by simp), hz (by simp)⟩
  · right
    ext h
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hh
    apply hA
    refine ⟨h, ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hh (by simp), hh (by simp)⟩

lemma prop_caract_iff (S : Type) [Fintype S] [PartialOrder S] :
    (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
      ((∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) ∧
        (∀ f g : S, (lowerBounds ({f, g} : Set S)).Nonempty)) := by
  classical
  constructor
  · intro hm
    refine ⟨prop_caract_fwd S hm, fun f g => ?_⟩
    obtain ⟨m, hm'⟩ := hm f g
    exact ⟨m, hm'.1⟩
  · rintro ⟨hpair, hlb⟩ f g
    set B : Finset S := Finset.univ.filter (fun h => h ≤ f ∧ h ≤ g)
    obtain ⟨l, hl⟩ := hlb f g
    have hB : B.Nonempty := ⟨l, by
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hl (by simp), hl (by simp)⟩⟩
    have hub : (upperBounds (B : Set S)).Nonempty := ⟨f, fun h hh =>
      (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2.1⟩
    obtain ⟨m, hm⟩ := finset_lub_of_pair_lub_ub hpair B hB hub
    refine ⟨m, ?_, ?_⟩
    · rintro w (rfl | rfl)
      · exact hm.2 (fun h hh => (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2.1)
      · exact hm.2 (fun h hh => (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2.2)
    · intro z hz
      apply hm.1
      simp only [B, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hz (by simp), hz (by simp)⟩

lemma prop_caract_orderBot (S : Type) [Fintype S] [PartialOrder S] [OrderBot S] :
    (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
      (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅) := by
  rw [prop_caract_iff]
  refine ⟨fun h => h.1, fun h => ⟨h, fun f g => ⟨⊥, ?_⟩⟩⟩
  rintro w (rfl | rfl) <;> exact bot_le

lemma parent_disproof :
    ¬ (∀ (S : Type) [Fintype S] [PartialOrder S],
      (∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m) ↔
        (∀ f g : S, (∃ j, IsLUB ({f, g} : Set S) j) ∨ upperBounds ({f, g} : Set S) = ∅)) := by
  intro hall
  let po : PartialOrder Bool :=
    { le := Eq
      lt := fun _ _ => False
      le_refl := fun _ => rfl
      le_trans := fun _ _ _ h1 h2 => h1.trans h2
      le_antisymm := fun _ _ h1 _ => h1
      lt_iff_le_not_ge := fun a b => by
        simp only [false_iff, not_and, not_not]
        intro h; exact h.symm }
  have hrhs : ∀ f g : Bool,
      (∃ j, @IsLUB Bool po.toLE ({f, g} : Set Bool) j) ∨
        @upperBounds Bool po.toLE ({f, g} : Set Bool) = ∅ := by
    intro f g
    by_cases h : f = g
    · subst h; left; refine ⟨f, ?_, ?_⟩
      · rintro w (rfl | rfl) <;> exact rfl
      · intro z hz; exact hz (by simp)
    · right; ext w
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hw
      have h1 : f = w := hw (by simp)
      have h2 : g = w := hw (by simp)
      exact h (h1.trans h2.symm)
  obtain ⟨m, hm⟩ := (@hall Bool _ po).mpr hrhs false true
  have h1 : m = false := hm.1 (by simp)
  have h2 : m = true := hm.1 (by simp)
  exact Bool.false_ne_true (h1.symm.trans h2)

lemma lemma_semilattice_lattice (S : Type) [Fintype S] [PartialOrder S]
    (hm : ∀ f g : S, ∃ m, IsGLB ({f, g} : Set S) m)
    (ht : ∃ t : S, IsLUB (Set.univ : Set S) t) :
    ∀ f g : S, ∃ j, IsLUB ({f, g} : Set S) j := by
  obtain ⟨t, ht'⟩ := ht
  intro f g
  rcases prop_caract_fwd S hm f g with h | hemp
  · exact h
  · exfalso
    have hmem : t ∈ upperBounds ({f, g} : Set S) := by
      rintro w (rfl | rfl) <;> exact ht'.1 (Set.mem_univ _)
    rw [hemp] at hmem; exact hmem

/-! ### Part 2: `G(de, e, n)` is unitary and has cardinality `d^n * e^(n-1) * n!` -/

private lemma complex_star_eq_inv_of_pow_eq_one {z : ℂ} {k : ℕ} (hk : 1 ≤ k) (hz : z ^ k = 1) :
    star z = z⁻¹ := by
  have hnorm : ‖z‖ = 1 := by
    have hp : ‖z‖ ^ k = 1 := by rw [← norm_pow, hz, norm_one]
    have hnn : 0 ≤ ‖z‖ := norm_nonneg z
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : ‖z‖ ^ k < 1 := pow_lt_one₀ hnn hlt (by omega)
      linarith
    · have : 1 < ‖z‖ ^ k := one_lt_pow₀ hgt (by omega)
      linarith
  have hns : (‖z‖ : ℂ) ^ 2 = 1 := by rw [hnorm]; norm_num
  have hmul : z * star z = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hne : z ≠ 0 := fun h => by rw [h, zero_mul] at hmul; exact zero_ne_one hmul
  exact eq_inv_of_mul_eq_one_right hmul

lemma gSub_unitary (d e n : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (g : gSub d e n) :
    g.val.val * (g.val.val).conjTranspose = 1 := by
  obtain ⟨π, v, hv, _, hg⟩ := g.property
  rw [hg]
  ext i k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    mul_ite, ite_mul, zero_mul, mul_zero, apply_ite star, star_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.one_apply]
  have hde : 1 ≤ d * e := Nat.mul_pos hd he
  by_cases h : i = k
  · subst h
    simp only [↓reduceIte]
    rw [complex_star_eq_inv_of_pow_eq_one hde (hv i)]
    have hne : v i ≠ 0 := fun hz => by
      have := hv i; rw [hz, zero_pow (by omega)] at this; exact zero_ne_one this
    exact mul_inv_cancel₀ hne
  · simp [h, π.injective.ne h]

private lemma gSub_rep_unique {n : ℕ} {π₁ π₂ : Equiv.Perm (Fin n)} {v₁ v₂ : Fin n → ℂ}
    (h1 : ∀ i, v₁ i ≠ 0)
    (heq : Matrix.of (fun i j => if π₁ i = j then v₁ i else 0) =
           Matrix.of (fun i j => if π₂ i = j then v₂ i else 0)) :
    π₁ = π₂ ∧ v₁ = v₂ := by
  have hentry : ∀ i j, (if π₁ i = j then v₁ i else 0) = (if π₂ i = j then v₂ i else 0) :=
    fun i j => congrFun (congrFun heq i) j
  have hπ : π₁ = π₂ := by
    ext i
    have h := hentry i (π₁ i)
    simp only [↓reduceIte] at h
    by_contra hne
    have : π₂ i ≠ π₁ i := fun he => hne (congrArg Fin.val he.symm)
    rw [if_neg this] at h
    exact h1 i h
  subst hπ
  refine ⟨rfl, ?_⟩
  ext i
  have h := hentry i (π₁ i)
  simpa using h

private lemma card_roots_of_unity (k : ℕ) (hk : 1 ≤ k) :
    Nat.card {z : ℂ // z ^ k = 1} = k := by
  haveI : NeZero k := ⟨by omega⟩
  have hprim : IsPrimitiveRoot (zeta k) k := by
    unfold zeta
    simpa [mul_comm, mul_assoc] using Complex.isPrimitiveRoot_exp k (by omega)
  let e : ZMod k ≃ {z : ℂ // z ^ k = 1} :=
    { toFun := fun a => ⟨zeta k ^ a.val, by
        rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]⟩
      invFun := fun z =>
        letI := Classical.decEq ℂ
        ((Finset.range k).filter (fun m => zeta k ^ m = z.val)).min' (by
          have : ∃ m ∈ Finset.range k, zeta k ^ m = z.val := by
            have := hprim.eq_pow_of_pow_eq_one z.property
            obtain ⟨m, hlt, hm⟩ := this
            exact ⟨m, Finset.mem_range.mpr hlt, hm⟩
          obtain ⟨m, hm1, hm2⟩ := this
          exact ⟨m, Finset.mem_filter.mpr ⟨hm1, hm2⟩⟩)
      left_inv := fun a => by
        letI := Classical.decEq ℂ
        set S := (Finset.range k).filter (fun m => zeta k ^ m = zeta k ^ a.val)
        have hmin_mem : S.min' (by
            exact ⟨a.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr a.val_lt, rfl⟩⟩) ∈ S :=
          Finset.min'_mem _ _
        have hlt : (S.min' _ ) < k := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1
        have hp : zeta k ^ (S.min' _) = zeta k ^ a.val := (Finset.mem_filter.mp hmin_mem).2
        have hmeq : S.min' _ = a.val :=
          hprim.pow_inj hlt a.val_lt hp
        simp [S, hmeq]
      right_inv := fun z => by
        letI := Classical.decEq ℂ
        ext
        set S := (Finset.range k).filter (fun m => zeta k ^ m = z.val)
        have hne : S.Nonempty := by
          obtain ⟨m, hlt, hm⟩ := hprim.eq_pow_of_pow_eq_one z.property
          exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hm⟩⟩
        have hmin_mem : S.min' hne ∈ S := Finset.min'_mem _ hne
        have hlt : S.min' hne < k := Finset.mem_range.mp (Finset.mem_filter.mp hmin_mem).1
        have hval : ((S.min' hne : ZMod k).val) = S.min' hne := ZMod.val_natCast_of_lt hlt
        dsimp only
        rw [hval]
        exact (Finset.mem_filter.mp hmin_mem).2 }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, ZMod.card]

lemma gSub_card (d e n : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) (hn : 1 ≤ n) :
    Nat.card (gSub d e n) = d ^ n * e ^ (n - 1) * n.factorial := by
  have hde : 1 ≤ d * e := Nat.mul_pos hd he
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let Rde := {z : ℂ // z ^ (d * e) = 1}
  let Rd := {z : ℂ // z ^ d = 1}
  have hne_de : ∀ z : Rde, z.val ≠ 0 := fun z h => by
    have := z.property; rw [h, zero_pow (by omega)] at this; exact zero_ne_one this
  have hne_d : ∀ z : Rd, z.val ≠ 0 := fun z h => by
    have := z.property; rw [h, zero_pow (by omega)] at this; exact zero_ne_one this
  let toGL : Equiv.Perm (Fin (m + 1)) × (Fin m → Rde) × Rd → gSub d e (m + 1) :=
    fun ⟨π, u, w⟩ =>
      let v : Fin (m + 1) → ℂ := Fin.cons (w.val * (∏ i : Fin m, (u i).val)⁻¹) (fun i => (u i).val)
      have hv_pow : ∀ i, v i ^ (d * e) = 1 := by
        intro i
        refine Fin.cases ?_ ?_ i
        · simp only [v, Fin.cons_zero, mul_pow, inv_pow]
          have hw : w.val ^ (d * e) = 1 := by rw [pow_mul, w.property, one_pow]
          have hp : (∏ j : Fin m, (u j).val) ^ (d * e) = 1 := by
            rw [← Finset.prod_pow]
            exact Finset.prod_eq_one fun j _ => (u j).property
          rw [hw, hp, inv_one, mul_one]
        · intro j; simp only [v, Fin.cons_succ]; exact (u j).property
      have hv_prod : ∏ i : Fin (m + 1), v i = w.val := by
        rw [Fin.prod_univ_succ]
        simp only [v, Fin.cons_zero, Fin.cons_succ]
        have hp_ne : ∏ j : Fin m, (u j).val ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ => hne_de (u j)
        rw [mul_assoc, inv_mul_cancel₀ hp_ne, mul_one]
      have hv_ne : ∀ i, v i ≠ 0 := fun i h => by
        have := hv_pow i; rw [h, zero_pow (by omega)] at this; exact zero_ne_one this
      let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j => if π i = j then v i else 0
      let Mi : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
        Matrix.of fun i j => if π.symm i = j then (v (π.symm i))⁻¹ else 0
      have hMMi : M * Mi = 1 := by
        ext i k
        simp only [M, Mi, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (π i)]
        · simp only [↓reduceIte, Equiv.symm_apply_apply]
          by_cases h : i = k
          · subst h; simp [mul_inv_cancel₀ (hv_ne i)]
          · simp [h]
        · intro j _ hj; simp [hj.symm]
        · simp
      have hMiM : Mi * M = 1 := by
        ext i k
        simp only [M, Mi, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (π.symm i)]
        · simp only [↓reduceIte, Equiv.apply_symm_apply]
          by_cases h : i = k
          · subst h; simp [inv_mul_cancel₀ (hv_ne (π.symm i))]
          · simp [h]
        · intro j _ hj; simp [hj.symm]
        · simp
      ⟨⟨M, Mi, hMMi, hMiM⟩, ⟨π, v, hv_pow, by rw [hv_prod]; exact w.property, rfl⟩⟩
  have hbij : Function.Bijective toGL := by
    constructor
    · rintro ⟨π₁, u₁, w₁⟩ ⟨π₂, u₂, w₂⟩ heq
      have hM : (toGL (π₁, u₁, w₁)).val.val = (toGL (π₂, u₂, w₂)).val.val :=
        congrArg (fun x => x.val.val) heq
      have hv1_ne : ∀ i : Fin (m + 1),
          (Fin.cons (α := fun _ => ℂ) (w₁.val * (∏ j : Fin m, (u₁ j).val)⁻¹)
            (fun j => (u₁ j).val) i) ≠ 0 := by
        intro i; refine Fin.cases ?_ ?_ i
        · simp only [Fin.cons_zero]
          exact mul_ne_zero (hne_d w₁)
            (inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hne_de (u₁ j)))
        · intro j; simp only [Fin.cons_succ]; exact hne_de (u₁ j)
      obtain ⟨hπ, hv⟩ := gSub_rep_unique hv1_ne hM
      have hu : u₁ = u₂ := by
        ext j
        have := congrFun hv j.succ
        simpa using this
      have hw : w₁ = w₂ := by
        ext
        have h0 := congrFun hv 0
        simp only [Fin.cons_zero] at h0
        have hp : ∏ j : Fin m, (u₁ j).val = ∏ j : Fin m, (u₂ j).val := by rw [hu]
        rw [hp] at h0
        have hp_ne : (∏ j : Fin m, (u₂ j).val)⁻¹ ≠ 0 :=
          inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hne_de (u₂ j))
        exact mul_right_cancel₀ hp_ne h0
      subst hπ; subst hu; subst hw; rfl
    · rintro ⟨g, ⟨π, v, hv, hp, hg⟩⟩
      let u : Fin m → Rde := fun j => ⟨v j.succ, hv j.succ⟩
      let w : Rd := ⟨∏ i : Fin (m + 1), v i, hp⟩
      refine ⟨(π, u, w), ?_⟩
      apply Subtype.ext; apply Units.ext
      change Matrix.of _ = g.val
      rw [hg]; ext i j
      simp only [Matrix.of_apply]
      congr 1
      refine Fin.cases ?_ ?_ i
      · simp only [Fin.cons_zero, w, u]
        rw [Fin.prod_univ_succ]
        have hp_ne : ∏ k : Fin m, v k.succ ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k _ => fun hz => by
            have := hv k.succ; rw [hz, zero_pow (by omega)] at this; exact zero_ne_one this
        rw [mul_assoc, mul_inv_cancel₀ hp_ne, mul_one]
      · intro k; simp [u]
  rw [← Nat.card_congr (Equiv.ofBijective toGL hbij)]
  rw [Nat.card_prod, Nat.card_prod, Nat.card_pi]
  have hRde : Nat.card Rde = d * e := card_roots_of_unity (d * e) hde
  have hRd : Nat.card Rd = d := card_roots_of_unity d hd
  have hP : Nat.card (Equiv.Perm (Fin (m + 1))) = (m + 1).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  simp only [hP, hRde, hRd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show m + 1 - 1 = m by omega, mul_pow, show d ^ (m + 1) = d ^ m * d by rw [pow_succ]]
  ring

/-! ### Part 3: Corran-Picantin matrices, relations, generation, and transpose anti-involution -/

private lemma zeta_pow_eq_one {e : ℕ} (he : 1 ≤ e) : zeta e ^ e = 1 := by
  unfold zeta
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))) e := by
    simpa [mul_comm, mul_assoc] using Complex.isPrimitiveRoot_exp e (by omega)
  exact hprim.pow_eq_one

private lemma zeta_zpow_mod {e : ℕ} (he : 1 ≤ e) (a b : ℤ) (h : (a : ZMod e) = (b : ZMod e)) :
    zeta e ^ a = zeta e ^ b := by
  have hdvd : (e : ℤ) ∣ (a - b) := (ZMod.intCast_eq_intCast_iff_dvd_sub b a e).mp h.symm
  obtain ⟨q, hq⟩ := hdvd
  have hne : zeta e ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
  have ha : a = b + (e : ℤ) * q := by linarith
  rw [ha, zpow_add₀ hne, _root_.zpow_mul, zpow_natCast, zeta_pow_eq_one he, _root_.one_zpow, mul_one]

private lemma zeta_zpow_zmod_val {e : ℕ} (he : 1 ≤ e) (i : ZMod e) :
    zeta e ^ (-(i.val : ℤ)) = zeta e ^ ((-i).val : ℤ) := by
  haveI : NeZero e := ⟨by omega⟩
  apply zeta_zpow_mod he
  simp [ZMod.natCast_zmod_val]

private lemma zeta_zpow_neg_zmod_val {e : ℕ} (he : 1 ≤ e) (i : ZMod e) :
    zeta e ^ (i.val : ℤ) = zeta e ^ (-((-i).val : ℤ)) := by
  haveI : NeZero e := ⟨by omega⟩
  apply zeta_zpow_mod he
  simp [ZMod.natCast_zmod_val]

private lemma monom_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (v₁ v₂ : Fin n → ℂ) :
    Matrix.of (fun r c : Fin n => if π₁ r = c then v₁ r else 0) *
      Matrix.of (fun r c : Fin n => if π₂ r = c then v₂ r else 0) =
    Matrix.of (fun r c : Fin n => if (π₁.trans π₂) r = c then v₁ r * v₂ (π₁ r) else 0) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (π₁ r)]
  · by_cases h : π₂ (π₁ r) = c <;> simp [h]
  · intro j _ hj; simp [hj.symm]
  · simp

private lemma cpT_eq_monomial (e n : ℕ) (hn : 2 ≤ n) (i : ZMod e) :
    cpT e n i = Matrix.of (fun r c : Fin n =>
      if Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ r = c then
        (if r.val = 0 then zeta e ^ (-(i.val : ℤ))
         else if r.val = 1 then zeta e ^ (i.val : ℤ)
         else 1)
      else 0) := by
  ext r c
  simp only [cpT, Matrix.of_apply]
  by_cases hr0 : r.val = 0
  · have hr : r = ⟨0, by omega⟩ := Fin.ext hr0
    rw [hr]
    simp only [true_and, ↓reduceIte, show ¬ (0 : ℕ) = 1 by omega, show ¬ 2 ≤ (0 : ℕ) by omega,
      Equiv.swap_apply_left]
    by_cases hc1 : c.val = 1
    · have hc : c = ⟨1, by omega⟩ := Fin.ext hc1; simp [hc]
    · have hc : (⟨1, by omega⟩ : Fin n) ≠ c := fun h => hc1 (by rw [← h]); simp [hc1, hc]
  · by_cases hr1 : r.val = 1
    · have hr : r = ⟨1, by omega⟩ := Fin.ext hr1
      rw [hr]
      simp only [show ¬ (1 : ℕ) = 0 by omega, false_and, true_and, ↓reduceIte,
        show ¬ 2 ≤ (1 : ℕ) by omega, Equiv.swap_apply_right]
      by_cases hc0 : c.val = 0
      · have hc : c = ⟨0, by omega⟩ := Fin.ext hc0; simp [hc]
      · have hc : (⟨0, by omega⟩ : Fin n) ≠ c := fun h => hc0 (by rw [← h]); simp [hc0, hc]
    · have hne0 : r ≠ ⟨0, by omega⟩ := fun h => hr0 (by rw [h])
      have hne1 : r ≠ ⟨1, by omega⟩ := fun h => hr1 (by rw [h])
      simp [hr0, hr1, show 2 ≤ r.val by omega, Equiv.swap_apply_of_ne_of_ne hne0 hne1]

private lemma cpT_mem (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) (i : ZMod e) :
    isGenMonomial 1 e n (cpT e n i) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let v : Fin n → ℂ := fun r =>
    if r.val = 0 then zeta e ^ (-(i.val : ℤ))
    else if r.val = 1 then zeta e ^ (i.val : ℤ)
    else 1
  refine ⟨Equiv.swap i0 i1, v, ?_, ?_, cpT_eq_monomial e n hn i⟩
  · intro r
    simp only [one_mul, v]
    have hp1 : ∀ m : ℤ, (zeta e ^ m) ^ e = 1 := fun m => by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        zeta_pow_eq_one he, _root_.one_zpow]
    split_ifs
    · exact hp1 _
    · exact hp1 _
    · simp
  · rw [pow_one]
    have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
    have hpair : ∏ r : Fin n, v r = v i0 * v i1 := by
      have hsub : ({i0, i1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hsub]
      · rw [Finset.prod_pair h01]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have h0 : r.val ≠ 0 := fun h => hr.1 (Fin.ext h)
        have h1 : r.val ≠ 1 := fun h => hr.2 (Fin.ext h)
        simp [v, h0, h1]
    rw [hpair]
    simp only [v, i0, i1, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega]
    have hne : zeta e ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
    rw [← zpow_add₀ hne]; simp

private lemma cpS_mem (e n : ℕ) (j : Fin (n - 2)) :
    isGenMonomial 1 e n (cpS n j) := by
  let a : Fin n := ⟨j.val + 1, by omega⟩
  let b : Fin n := ⟨j.val + 2, by omega⟩
  refine ⟨Equiv.swap a b, fun _ => 1, by simp, by simp, rfl⟩

private lemma cpT_mul_cpT (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) (i j : ZMod e) :
    cpT e n i * cpT e n j =
      Matrix.of (fun r c =>
        if r = c then
          if r.val = 0 then zeta e ^ ((j.val : ℤ) - (i.val : ℤ))
          else if r.val = 1 then zeta e ^ ((i.val : ℤ) - (j.val : ℤ))
          else 1
        else 0) := by
  have hne : zeta e ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
  ext r c
  rw [Matrix.mul_apply, Matrix.of_apply]
  by_cases hr0 : r.val = 0
  · let i1 : Fin n := ⟨1, by omega⟩
    rw [Finset.sum_eq_single i1]
    · simp only [cpT, Matrix.of_apply, hr0, i1, true_and, ↓reduceIte,
        show ¬ (1 : ℕ) = 0 by omega, false_and, show ¬ 2 ≤ (1 : ℕ) by omega]
      by_cases hc0 : c.val = 0
      · have hrc : r = c := Fin.ext (hr0.trans hc0.symm)
        simp only [hrc, hc0, ↓reduceIte, ← zpow_add₀ hne]; congr 1; ring
      · have hrc : r ≠ c := fun h => hc0 (by rw [← h, hr0])
        simp [hrc, hc0]
    · intro k _ hk
      have hk1 : k.val ≠ 1 := fun h => hk (Fin.ext h)
      simp [cpT, hr0, hk1]
    · simp
  · by_cases hr1 : r.val = 1
    · let i0 : Fin n := ⟨0, by omega⟩
      rw [Finset.sum_eq_single i0]
      · simp only [cpT, Matrix.of_apply, hr1, i0, show ¬ (1 : ℕ) = 0 by omega,
          false_and, true_and, ↓reduceIte, show ¬ 2 ≤ (0 : ℕ) by omega]
        by_cases hc1 : c.val = 1
        · have hrc : r = c := Fin.ext (hr1.trans hc1.symm)
          simp only [hrc, hc1, ↓reduceIte, show ¬ (1 : ℕ) = 0 by omega, ← zpow_add₀ hne]; ring_nf
        · have hrc : r ≠ c := fun h => hc1 (by rw [← h, hr1])
          simp [hrc, hc1]
      · intro k _ hk
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        simp [cpT, hr1, hk0]
      · simp
    · have hge2 : 2 ≤ r.val := by omega
      rw [Finset.sum_eq_single r]
      · simp [cpT, hr0, hr1, hge2]
      · intro k _ hk
        simp [cpT, hr0, hr1, hge2, hk.symm]
      · simp

private lemma cpT_rel1 (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) (i j : ZMod e) :
    cpT e n i * cpT e n (i - 1) = cpT e n j * cpT e n (j - 1) := by
  haveI : NeZero e := ⟨by omega⟩
  rw [cpT_mul_cpT e n he hn, cpT_mul_cpT e n he hn]
  have h1 : ∀ a : ZMod e, zeta e ^ (((a - 1).val : ℤ) - (a.val : ℤ)) = zeta e ^ (-1 : ℤ) := by
    intro a; apply zeta_zpow_mod he; simp [ZMod.natCast_zmod_val]
  have h2 : ∀ a : ZMod e, zeta e ^ ((a.val : ℤ) - ((a - 1).val : ℤ)) = zeta e ^ (1 : ℤ) := by
    intro a; apply zeta_zpow_mod he; simp [ZMod.natCast_zmod_val]
  ext r c; simp only [Matrix.of_apply, h1, h2]

private lemma cpT_sq (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) (i : ZMod e) :
    cpT e n i ^ 2 = 1 := by
  rw [sq, cpT_mul_cpT e n he hn]
  ext r c
  simp only [Matrix.of_apply, sub_self, zpow_zero, Matrix.one_apply]
  split_ifs <;> rfl

private lemma cpS_eq_perm {n : ℕ} (j : Fin (n - 2)) :
    cpS n j = Matrix.of (fun r c : Fin n =>
      if Equiv.swap (⟨j.val + 1, by omega⟩ : Fin n) (⟨j.val + 2, by omega⟩ : Fin n) r = c
      then (1 : ℂ) else 0) := rfl

private lemma permMat_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) :
    Matrix.of (fun r c : Fin n => if π₁ r = c then (1 : ℂ) else 0) *
      Matrix.of (fun r c : Fin n => if π₂ r = c then (1 : ℂ) else 0) =
    Matrix.of (fun r c : Fin n => if (π₁.trans π₂) r = c then (1 : ℂ) else 0) := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.of_apply, Equiv.trans_apply]
  rw [Finset.sum_eq_single (π₁ r)]
  · by_cases h : π₂ (π₁ r) = c <;> simp [h]
  · intro j _ hj; simp [hj.symm]
  · simp

private lemma permMat_one {n : ℕ} :
    Matrix.of (fun r c : Fin n => if (Equiv.refl (Fin n)) r = c then (1 : ℂ) else 0) = 1 := by
  ext r c; simp [Matrix.one_apply]; rfl

private lemma cpS_sq (n : ℕ) (j : Fin (n - 2)) : cpS n j ^ 2 = 1 := by
  rw [sq, cpS_eq_perm, permMat_mul, ← permMat_one]
  congr 1; ext r c
  simp only [Equiv.trans_apply, Equiv.swap_apply_self, Equiv.refl_apply]
  by_cases h : r = c <;> simp [h]

private lemma cpT_rel2 (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) (i : ZMod e) (h : 0 < n - 2) :
    cpT e n i * cpS n ⟨0, h⟩ * cpT e n i = cpS n ⟨0, h⟩ * cpT e n i * cpS n ⟨0, h⟩ := by
  have hne : zeta e ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let s := Equiv.swap i1 i2
  let t := Equiv.swap i0 i1
  let v : Fin n → ℂ := fun r =>
    if r.val = 0 then zeta e ^ (-(i.val : ℤ))
    else if r.val = 1 then zeta e ^ (i.val : ℤ)
    else 1
  have h01 : i0 ≠ i1 := fun he => by have := congrArg Fin.val he; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := fun he => by have := congrArg Fin.val he; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := fun he => by have := congrArg Fin.val he; dsimp [i1, i2] at this; omega
  have hT : cpT e n i = Matrix.of (fun r c => if t r = c then v r else 0) :=
    cpT_eq_monomial e n hn i
  have hS : cpS n ⟨0, h⟩ = Matrix.of (fun r c => if s r = c then (1 : ℂ) else 0) := rfl
  rw [hT, hS, monom_mul, monom_mul, monom_mul, monom_mul]
  congr 1; ext r c
  simp only [Equiv.trans_apply, mul_one, one_mul]
  have hperm : t (s (t r)) = s (t (s r)) := by
    by_cases h0 : r = i0
    · rw [h0]; simp [t, s, Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    · by_cases h1 : r = i1
      · rw [h1]; simp [t, s, Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
      · by_cases h2 : r = i2
        · rw [h2]; simp [t, s, Equiv.swap_apply_of_ne_of_ne, h01, h02, h12, h01.symm, h02.symm, h12.symm]
        · simp [t, s, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]
  have hwt : v r * v (s (t r)) = v (s r) := by
    have hs0 : s i0 = i0 := Equiv.swap_apply_of_ne_of_ne h01 h02
    have hs1 : s i1 = i2 := Equiv.swap_apply_left i1 i2
    have hs2 : s i2 = i1 := Equiv.swap_apply_right i1 i2
    have ht0 : t i0 = i1 := Equiv.swap_apply_left i0 i1
    have ht1 : t i1 = i0 := Equiv.swap_apply_right i0 i1
    have ht2 : t i2 = i2 := Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm
    by_cases h0 : r = i0
    · rw [h0, ht0, hs1, hs0]; simp [v, i0, i2]
    · by_cases h1 : r = i1
      · rw [h1, ht1, hs0, hs1]; simp [v, i0, i1, i2]; exact mul_inv_cancel₀ (pow_ne_zero _ hne)
      · by_cases h2 : r = i2
        · rw [h2, ht2, hs2]; simp [v, i1, i2]
        · have hx0 : r.val ≠ 0 := fun he => h0 (Fin.ext he)
          have hx1 : r.val ≠ 1 := fun he => h1 (Fin.ext he)
          simp [t, s, v, hx0, hx1, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2]
  rw [hperm]
  by_cases heq : s (t (s r)) = c
  · simp [heq, hwt]
  · simp [heq]

private lemma cpT_rel3 (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) (i : ZMod e) (j : Fin (n - 2))
    (hj : 1 ≤ j.val) :
    cpS n j * cpT e n i = cpT e n i * cpS n j := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let a : Fin n := ⟨j.val + 1, by omega⟩
  let b : Fin n := ⟨j.val + 2, by omega⟩
  let s := Equiv.swap a b
  let t := Equiv.swap i0 i1
  let v : Fin n → ℂ := fun r =>
    if r.val = 0 then zeta e ^ (-(i.val : ℤ))
    else if r.val = 1 then zeta e ^ (i.val : ℤ)
    else 1
  have h0a : i0 ≠ a := fun h => by have := congrArg Fin.val h; dsimp [i0, a] at this; omega
  have h0b : i0 ≠ b := fun h => by have := congrArg Fin.val h; dsimp [i0, b] at this; omega
  have h1a : i1 ≠ a := fun h => by have := congrArg Fin.val h; dsimp [i1, a] at this; omega
  have h1b : i1 ≠ b := fun h => by have := congrArg Fin.val h; dsimp [i1, b] at this; omega
  have hT : cpT e n i = Matrix.of (fun r c => if t r = c then v r else 0) :=
    cpT_eq_monomial e n hn i
  rw [hT, cpS_eq_perm, monom_mul, monom_mul]
  congr 1; ext r c
  simp only [Equiv.trans_apply, mul_one, one_mul]
  have hst : t (s r) = s (t r) := by
    by_cases hr0 : r = i0
    · rw [hr0]; simp [t, s, Equiv.swap_apply_of_ne_of_ne, h0a, h0b, h1a, h1b]
    · by_cases hr1 : r = i1
      · rw [hr1]; simp [t, s, Equiv.swap_apply_of_ne_of_ne, h0a, h0b, h1a, h1b]
      · have hs0 : s r ≠ i0 := fun h => by
          have := congrArg s h
          simp only [s, Equiv.swap_apply_self] at this
          rw [Equiv.swap_apply_of_ne_of_ne h0a h0b] at this
          exact hr0 this
        have hs1 : s r ≠ i1 := fun h => by
          have := congrArg s h
          simp only [s, Equiv.swap_apply_self] at this
          rw [Equiv.swap_apply_of_ne_of_ne h1a h1b] at this
          exact hr1 this
        simp [t, Equiv.swap_apply_of_ne_of_ne hs0 hs1, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
  have hvs : v (s r) = v r := by
    have hj0 : j.val ≠ 0 := by omega
    by_cases ha : r = a
    · rw [ha]; simp [s, v, a, b, hj0]
    · by_cases hb : r = b
      · rw [hb]; simp [s, v, a, b, hj0]
      · simp [s, Equiv.swap_apply_of_ne_of_ne ha hb]
  rw [hst, hvs]

private lemma cpS_rel4 (n : ℕ) (j : Fin (n - 2)) (hj : j.val + 1 < n - 2) :
    cpS n j * cpS n ⟨j.val + 1, hj⟩ * cpS n j =
      cpS n ⟨j.val + 1, hj⟩ * cpS n j * cpS n ⟨j.val + 1, hj⟩ := by
  simp only [cpS_eq_perm, permMat_mul]
  congr 1; ext r c
  congr 1; apply congrArg (· = c)
  simp only [Equiv.trans_apply]
  set a : Fin n := ⟨j.val + 1, by omega⟩
  set b : Fin n := ⟨j.val + 2, by omega⟩
  set d : Fin n := ⟨j.val + 3, by omega⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have had : a ≠ d := fun h => by have := congrArg Fin.val h; dsimp [a, d] at this; omega
  have hbd : b ≠ d := fun h => by have := congrArg Fin.val h; dsimp [b, d] at this; omega
  change (Equiv.swap a b) ((Equiv.swap b d) ((Equiv.swap a b) r)) =
    (Equiv.swap b d) ((Equiv.swap a b) ((Equiv.swap b d) r))
  by_cases hra : r = a
  · rw [hra]; simp [Equiv.swap_apply_of_ne_of_ne, hab, had, hbd, hbd.symm, had.symm, hab.symm]
  · by_cases hrb : r = b
    · rw [hrb]; simp [Equiv.swap_apply_of_ne_of_ne, hab, had, hbd, hbd.symm, had.symm, hab.symm]
    · by_cases hrd : r = d
      · rw [hrd]; simp [Equiv.swap_apply_of_ne_of_ne, hab, had, hbd, hbd.symm, had.symm, hab.symm]
      · simp [Equiv.swap_apply_of_ne_of_ne, hra, hrb, hrd]

private lemma cpS_rel5 (n : ℕ) (j₁ j₂ : Fin (n - 2))
    (h : j₁.val + 1 < j₂.val ∨ j₂.val + 1 < j₁.val) :
    cpS n j₁ * cpS n j₂ = cpS n j₂ * cpS n j₁ := by
  simp only [cpS_eq_perm, permMat_mul]
  congr 1; ext r c
  congr 1; apply congrArg (· = c)
  simp only [Equiv.trans_apply]
  set a : Fin n := ⟨j₁.val + 1, by omega⟩
  set b : Fin n := ⟨j₁.val + 2, by omega⟩
  set d : Fin n := ⟨j₂.val + 1, by omega⟩
  set f : Fin n := ⟨j₂.val + 2, by omega⟩
  have h1 : a ≠ d := fun he => by have := congrArg Fin.val he; dsimp [a, d] at this; omega
  have h2 : a ≠ f := fun he => by have := congrArg Fin.val he; dsimp [a, f] at this; omega
  have h3 : b ≠ d := fun he => by have := congrArg Fin.val he; dsimp [b, d] at this; omega
  have h4 : b ≠ f := fun he => by have := congrArg Fin.val he; dsimp [b, f] at this; omega
  by_cases hra : r = a
  · rw [hra]; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
  · by_cases hrb : r = b
    · rw [hrb]; simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
    · by_cases hrd : r = d
      · rw [hrd]; simp [Equiv.swap_apply_of_ne_of_ne, h1.symm, h2.symm, h3.symm, h4.symm]
      · by_cases hrf : r = f
        · rw [hrf]; simp [Equiv.swap_apply_of_ne_of_ne, h1.symm, h2.symm, h3.symm, h4.symm]
        · simp [Equiv.swap_apply_of_ne_of_ne, hra, hrb, hrd, hrf]

private lemma cpT_transpose (e n : ℕ) (he : 1 ≤ e) (i : ZMod e) :
    (cpT e n i).transpose = cpT e n (-i) := by
  ext r c
  simp only [Matrix.transpose_apply, cpT, Matrix.of_apply]
  by_cases h01 : r.val = 0 ∧ c.val = 1
  · simp [h01, zeta_zpow_neg_zmod_val he i]
  · by_cases h10 : r.val = 1 ∧ c.val = 0
    · simp [h10, zeta_zpow_zmod_val he i]
    · have h01' : ¬ (c.val = 0 ∧ r.val = 1) := fun ⟨hc, hr⟩ => h10 ⟨hr, hc⟩
      have h10' : ¬ (c.val = 1 ∧ r.val = 0) := fun ⟨hc, hr⟩ => h01 ⟨hr, hc⟩
      simp only [h01, h10, h01', h10', ↓reduceIte]
      by_cases hrc : r = c
      · subst hrc; simp
      · have hcr : c ≠ r := Ne.symm hrc; simp [hrc, hcr]

private lemma cpS_transpose (n : ℕ) (j : Fin (n - 2)) :
    (cpS n j).transpose = cpS n j := by
  ext r c
  simp only [Matrix.transpose_apply, cpS, Matrix.of_apply]
  have hiff :
      (Equiv.swap (⟨j.val + 1, by omega⟩ : Fin n) (⟨j.val + 2, by omega⟩ : Fin n) c = r) ↔
      (Equiv.swap (⟨j.val + 1, by omega⟩ : Fin n) (⟨j.val + 2, by omega⟩ : Fin n) r = c) := by
    constructor
    · intro h; rw [← h, Equiv.swap_apply_self]
    · intro h; rw [← h, Equiv.swap_apply_self]
  simp [hiff]

private lemma transpose_mem_gSub (e n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : isGenMonomial 1 e n M) : isGenMonomial 1 e n M.transpose := by
  obtain ⟨π, v, hv, hp, rfl⟩ := hM
  refine ⟨π.symm, fun i => v (π.symm i), fun i => hv (π.symm i), ?_, ?_⟩
  · rwa [Equiv.prod_comp π.symm v]
  · ext r c
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have hiff : (π c = r) ↔ (π.symm r = c) := by
      constructor
      · intro h; rw [← h, Equiv.symm_apply_apply]
      · intro h; rw [← h, Equiv.apply_symm_apply]
    by_cases h : π.symm r = c
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]

private def gl_of_sq_eq_one {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hsq : M ^ 2 = 1) :
    Matrix.GeneralLinearGroup (Fin n) ℂ :=
  ⟨M, M, by rwa [← sq], by rwa [← sq]⟩

private lemma cp_closure_eq_gSub (e n : ℕ) (he : 1 ≤ e) (hn : 2 ≤ n) :
    Subgroup.closure
      {g : Matrix.GeneralLinearGroup (Fin n) ℂ |
        (∃ i : ZMod e, g.val = cpT e n i) ∨ (∃ j : Fin (n - 2), g.val = cpS n j)} =
      gSub 1 e n := by
  set S : Set (Matrix.GeneralLinearGroup (Fin n) ℂ) :=
    {g | (∃ i : ZMod e, g.val = cpT e n i) ∨ (∃ j : Fin (n - 2), g.val = cpS n j)}
  set H := Subgroup.closure S
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro g (⟨i, hi⟩ | ⟨j, hj⟩)
    · change isGenMonomial 1 e n g.val; rw [hi]; exact cpT_mem e n he hn i
    · change isGenMonomial 1 e n g.val; rw [hj]; exact cpS_mem e n j
  · -- Helper: any permutation matrix belongs to H
    have hperm_mem : ∀ π : Equiv.Perm (Fin n),
        ∃ g ∈ H, g.val = Matrix.of (fun r c => if π r = c then (1 : ℂ) else 0) := by
      have hadj : ∀ (k : ℕ) (hk : k + 1 < n),
          ∃ g ∈ H, g.val = Matrix.of (fun r c =>
            if Equiv.swap (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ r = c then (1 : ℂ) else 0) := by
        intro k hk
        cases k with
        | zero =>
          refine ⟨gl_of_sq_eq_one (cpT e n 0) (cpT_sq e n he hn 0),
            Subgroup.subset_closure (Or.inl ⟨0, rfl⟩), ?_⟩
          change cpT e n 0 = _
          rw [cpT_eq_monomial e n hn 0]
          ext r c; simp only [Matrix.of_apply, ZMod.val_zero, Nat.cast_zero, neg_zero, zpow_zero]
          split_ifs <;> rfl
        | succ m =>
          refine ⟨gl_of_sq_eq_one (cpS n ⟨m, by omega⟩) (cpS_sq n ⟨m, by omega⟩),
            Subgroup.subset_closure (Or.inr ⟨⟨m, by omega⟩, rfl⟩), rfl⟩
      have hswap_lt : ∀ (a b : ℕ) (ha : a < b) (hb : b < n),
          ∃ g ∈ H, g.val = Matrix.of (fun r c =>
            if Equiv.swap (⟨a, by omega⟩ : Fin n) ⟨b, hb⟩ r = c then (1 : ℂ) else 0) := by
        intro a b ha hb
        induction hdiff : b - a generalizing a b with
        | zero => omega
        | succ d ih =>
          cases d with
          | zero =>
            have : b = a + 1 := by omega
            subst this; exact hadj a hb
          | succ d' =>
            obtain ⟨g1, hg1, hv1⟩ := hadj a (by omega)
            obtain ⟨g2, hg2, hv2⟩ := ih (a + 1) b (by omega) hb (by omega)
            refine ⟨g1 * g2 * g1, H.mul_mem (H.mul_mem hg1 hg2) hg1, ?_⟩
            change g1.val * g2.val * g1.val = _
            rw [hv1, hv2, permMat_mul, permMat_mul]
            congr 1; ext r c; congr 1; apply congrArg (· = c)
            simp only [Equiv.trans_apply]
            set x : Fin n := ⟨a, by omega⟩
            set y : Fin n := ⟨a + 1, by omega⟩
            set z : Fin n := ⟨b, hb⟩
            have hxy : x ≠ y := fun h => by have := congrArg Fin.val h; dsimp [x, y] at this; omega
            have hxz : x ≠ z := fun h => by have := congrArg Fin.val h; dsimp [x, z] at this; omega
            have hyz : y ≠ z := fun h => by have := congrArg Fin.val h; dsimp [y, z] at this; omega
            by_cases hrx : r = x
            · subst hrx; simp [Equiv.swap_apply_of_ne_of_ne, hxy, hxz, hyz, hyz.symm, hxz.symm, hxy.symm]
            · by_cases hry : r = y
              · subst hry; simp [Equiv.swap_apply_of_ne_of_ne, hxy, hxz, hyz, hyz.symm, hxz.symm, hxy.symm]
              · by_cases hrz : r = z
                · subst hrz; simp [Equiv.swap_apply_of_ne_of_ne, hxy, hxz, hyz, hyz.symm, hxz.symm, hxy.symm]
                · simp [Equiv.swap_apply_of_ne_of_ne, hrx, hry, hrz]
      have hswap : ∀ (a b : Fin n),
          ∃ g ∈ H, g.val = Matrix.of (fun r c => if Equiv.swap a b r = c then (1 : ℂ) else 0) := by
        intro a b
        rcases lt_trichotomy a.val b.val with hlt | heq | hgt
        · exact hswap_lt a.val b.val hlt b.isLt
        · have : a = b := Fin.ext heq; subst this
          exact ⟨1, H.one_mem, by ext r c; simp [Matrix.one_apply, eq_comm]⟩
        · obtain ⟨g, hg, hv⟩ := hswap_lt b.val a.val hgt a.isLt
          exact ⟨g, hg, by rw [hv]; congr 1; ext r c; simp [Equiv.swap_comm]⟩
      intro π
      induction π using Equiv.Perm.swap_induction_on with
      | one =>
        exact ⟨1, H.one_mem, by ext r c; simp [Matrix.one_apply]; rfl⟩
      | swap_mul f x y hxy ih =>
        obtain ⟨g1, hg1, hv1⟩ := hswap x y
        obtain ⟨g2, hg2, hv2⟩ := ih
        refine ⟨g2 * g1, H.mul_mem hg2 hg1, ?_⟩
        change g2.val * g1.val = _
        rw [hv2, hv1, permMat_mul]
        rfl
    -- Helper: diagonal pair matrix diag(ζ_e^k at r, ζ_e^{-k} at 0, 1 elsewhere) is in H
    have hdiag_pair : ∀ (a : Fin n) (ha : 1 ≤ a.val) (k : ZMod e),
        ∃ g ∈ H, g.val = Matrix.of (fun r c =>
          if r = c then
            if r = a then zeta e ^ (k.val : ℤ)
            else if r.val = 0 then zeta e ^ (-(k.val : ℤ))
            else 1
          else 0) := by
      intro a ha k
      have h0 : ∃ g0 ∈ H, g0.val = Matrix.of (fun r c : Fin n =>
          if r = c then
            if r.val = 1 then zeta e ^ (k.val : ℤ)
            else if r.val = 0 then zeta e ^ (-(k.val : ℤ))
            else 1
          else 0) := by
        refine ⟨gl_of_sq_eq_one (cpT e n k) (cpT_sq e n he hn k) *
          gl_of_sq_eq_one (cpT e n 0) (cpT_sq e n he hn 0),
          H.mul_mem (Subgroup.subset_closure (Or.inl ⟨k, rfl⟩))
            (Subgroup.subset_closure (Or.inl ⟨0, rfl⟩)), ?_⟩
        change cpT e n k * cpT e n 0 = _
        rw [cpT_mul_cpT e n he hn k 0]
        ext r c; simp only [Matrix.of_apply, ZMod.val_zero, Nat.cast_zero, zero_sub, sub_zero]
        by_cases hrc : r = c
        · subst hrc
          by_cases hr0 : r.val = 0
          · simp [hr0]
          · by_cases hr1 : r.val = 1
            · simp [hr0, hr1]
            · simp [hr0, hr1]
        · simp [hrc]
      by_cases ha1 : a.val = 1
      · obtain ⟨g0, hg0, hv0⟩ := h0
        refine ⟨g0, hg0, ?_⟩
        rw [hv0]; ext r c; simp only [Matrix.of_apply]
        by_cases hrc : r = c
        · subst hrc
          have hra : (r = a) ↔ (r.val = 1) := by
            constructor
            · intro h; rw [h, ha1]
            · intro h; exact Fin.ext (h.trans ha1.symm)
          simp [hra]
        · simp [hrc]
      · let i1 : Fin n := ⟨1, by omega⟩
        let π := Equiv.swap i1 a
        obtain ⟨gp, hgp, hvp⟩ := hperm_mem π
        obtain ⟨g0, hg0, hv0⟩ := h0
        refine ⟨gp * g0 * gp, H.mul_mem (H.mul_mem hgp hg0) hgp, ?_⟩
        change gp.val * g0.val * gp.val = _
        rw [hvp, hv0]
        have h1 :
            Matrix.of (fun r c : Fin n => if π r = c then (1 : ℂ) else 0) *
              Matrix.of (fun r c : Fin n => if (Equiv.refl (Fin n)) r = c then
                (if r.val = 1 then zeta e ^ (k.val : ℤ)
                 else if r.val = 0 then zeta e ^ (-(k.val : ℤ))
                 else 1) else 0) *
              Matrix.of (fun r c : Fin n => if π r = c then (1 : ℂ) else 0) =
            Matrix.of (fun r c : Fin n => if π (π r) = c then
              (if (π r).val = 1 then zeta e ^ (k.val : ℤ)
               else if (π r).val = 0 then zeta e ^ (-(k.val : ℤ))
               else 1) else 0) := by
          rw [monom_mul, monom_mul]; congr 1; ext r c; simp [Equiv.trans_apply]
        change Matrix.of (fun r c : Fin n => if π r = c then (1 : ℂ) else 0) *
            Matrix.of (fun r c : Fin n => if (Equiv.refl (Fin n)) r = c then
              (if r.val = 1 then zeta e ^ (k.val : ℤ)
               else if r.val = 0 then zeta e ^ (-(k.val : ℤ))
               else 1) else 0) *
            Matrix.of (fun r c : Fin n => if π r = c then (1 : ℂ) else 0) = _
        rw [h1]; ext r c
        simp only [Matrix.of_apply, show π (π r) = r from Equiv.swap_apply_self i1 a r]
        by_cases hrc : r = c
        · subst hrc
          have h1 : (π r).val = 1 ↔ r = a := by
            constructor
            · intro h
              have : π r = i1 := Fin.ext h
              have := congrArg π this
              simpa [π] using this
            · intro h; subst h; simp [π, i1]
          have h0' : (π r).val = 0 ↔ r.val = 0 := by
            have h1_ne0 : i1 ≠ ⟨0, by omega⟩ := fun he => by
              have := congrArg Fin.val he; dsimp only [i1] at this; omega
            have ha_ne0 : a ≠ ⟨0, by omega⟩ := fun he => by
              have := congrArg Fin.val he; dsimp only at this; omega
            have hfix : π ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne h1_ne0.symm ha_ne0.symm
            constructor
            · intro h
              have hinv := congrArg π (Fin.ext h : π r = ⟨0, by omega⟩)
              rw [Equiv.swap_apply_self, hfix] at hinv
              rw [hinv]
            · intro h
              have hr0 : r = ⟨0, by omega⟩ := Fin.ext h
              rw [hr0, hfix]
          simp [h1, h0']
        · simp [hrc]
    -- Show every element g ∈ gSub 1 e n lies in H
    haveI : NeZero e := ⟨by omega⟩
    have hprim : IsPrimitiveRoot (zeta e) e := by
      unfold zeta; simpa [mul_comm, mul_assoc] using Complex.isPrimitiveRoot_exp e (by omega)
    rintro g ⟨π, v, hv, hp, hg⟩
    rw [pow_one] at hp
    simp only [one_mul] at hv
    have hexp : ∀ r : Fin n, ∃ k : ZMod e, v r = zeta e ^ (k.val : ℤ) := by
      intro r
      obtain ⟨m, hlt, hm⟩ := hprim.eq_pow_of_pow_eq_one (hv r)
      exact ⟨(m : ZMod e), by rw [ZMod.val_natCast_of_lt hlt, zpow_natCast]; exact hm.symm⟩
    choose k hk using hexp
    have hdiag_mem : ∀ (s : Finset (Fin n)), (∀ r ∈ s, 1 ≤ r.val) →
        ∃ gd ∈ H, gd.val = Matrix.of (fun r c =>
          if r = c then
            if r ∈ s then zeta e ^ ((k r).val : ℤ)
            else if r.val = 0 then zeta e ^ (-(∑ x ∈ s, ((k x).val : ℤ)))
            else 1
          else 0) := by
      intro s hs
      classical
      induction s using Finset.induction_on with
      | empty =>
        exact ⟨1, H.one_mem, by ext r c; simp [Matrix.one_apply, eq_comm]⟩
      | @insert a s ha ih =>
        obtain ⟨g1, hg1, hv1⟩ := hdiag_pair a (hs a (Finset.mem_insert_self a s)) (k a)
        obtain ⟨g2, hg2, hv2⟩ := ih (fun r hr => hs r (Finset.mem_insert_of_mem hr))
        refine ⟨g1 * g2, H.mul_mem hg1 hg2, ?_⟩
        change g1.val * g2.val = _
        rw [hv1, hv2]
        have hne : zeta e ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
        have hm := monom_mul (Equiv.refl (Fin n)) (Equiv.refl (Fin n))
          (fun r => if r = a then zeta e ^ ((k a).val : ℤ)
                    else if r.val = 0 then zeta e ^ (-((k a).val : ℤ)) else 1)
          (fun r => if r ∈ s then zeta e ^ ((k r).val : ℤ)
                    else if r.val = 0 then zeta e ^ (-(∑ x ∈ s, ((k x).val : ℤ))) else 1)
        change Matrix.of (fun r c : Fin n => if (Equiv.refl (Fin n)) r = c then
              (if r = a then zeta e ^ ((k a).val : ℤ)
               else if r.val = 0 then zeta e ^ (-((k a).val : ℤ)) else 1) else 0) *
            Matrix.of (fun r c : Fin n => if (Equiv.refl (Fin n)) r = c then
              (if r ∈ s then zeta e ^ ((k r).val : ℤ)
               else if r.val = 0 then zeta e ^ (-(∑ x ∈ s, ((k x).val : ℤ))) else 1) else 0) = _
        rw [hm]
        ext r c
        simp only [Matrix.of_apply, Equiv.refl_apply]
        by_cases hrc : r = c
        · subst hrc
          simp only [↓reduceIte, Finset.mem_insert, Finset.sum_insert ha]
          by_cases hra : r = a
          · subst hra
            have h0 : r.val ≠ 0 := by have := hs r (Finset.mem_insert_self r s); omega
            simp [ha, h0]
          · by_cases hrs : r ∈ s
            · have h0 : r.val ≠ 0 := by have := hs r (Finset.mem_insert_of_mem hrs); omega
              simp [hra, hrs, h0]
            · by_cases hr0 : r.val = 0
              · simp only [hra, hrs, hr0, false_or, Equiv.trans_apply, Equiv.refl_apply, ↓reduceIte,
                  ← zpow_add₀ hne, neg_add]
              · simp [hra, hrs, hr0]
        · simp [hrc]
    let rest : Finset (Fin n) := Finset.univ.erase ⟨0, by omega⟩
    obtain ⟨gd, hgd, hvd⟩ := hdiag_mem rest (fun r hr => by
      have : r ≠ ⟨0, by omega⟩ := (Finset.mem_erase.mp hr).1
      have : r.val ≠ 0 := fun h => this (Fin.ext h)
      omega)
    have hgd_eq : gd.val = Matrix.of (fun r c => if r = c then v r else 0) := by
      rw [hvd]; ext r c; simp only [Matrix.of_apply]
      by_cases hrc : r = c
      · subst hrc
        by_cases hr0 : r.val = 0
        · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
          have hnot : r ∉ rest := by simp [rest, hr_eq]
          simp only [↓reduceIte, hnot, hr0]
          have hprod : v r * ∏ x ∈ rest, v x = 1 := by
            rw [← hp, hr_eq]
            exact Finset.mul_prod_erase Finset.univ v (Finset.mem_univ _)
          have hne_z : zeta e ≠ 0 := by unfold zeta; exact Complex.exp_ne_zero _
          have hsum_pow : ∏ x ∈ rest, v x = zeta e ^ (∑ x ∈ rest, ((k x).val : ℤ)) := by
            rw [Finset.prod_congr rfl (fun x _ => hk x)]
            clear hprod
            induction rest using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hne_z, ih]
          rw [hsum_pow] at hprod
          have hneg : zeta e ^ (-(∑ x ∈ rest, ((k x).val : ℤ))) =
              (zeta e ^ (∑ x ∈ rest, ((k x).val : ℤ)))⁻¹ := zpow_neg _ _
          rw [hneg]
          exact (eq_inv_of_mul_eq_one_left hprod).symm
        · have hmem : r ∈ rest := by
            simp only [rest, Finset.mem_erase, Finset.mem_univ, and_true]
            exact fun h => hr0 (by rw [h])
          simp [hmem, hk r]
      · simp [hrc]
    obtain ⟨gp, hgp, hvp⟩ := hperm_mem π
    have hg_eq : g = gd * gp := by
      apply Units.ext
      change g.val = gd.val * gp.val
      rw [hg, hgd_eq, hvp]
      ext i j
      simp only [Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · by_cases h : π i = j <;> simp [h]
      · intro k _ hk; simp [hk.symm]
      · simp
    rw [hg_eq]
    exact H.mul_mem hgd hgp

end OMA.P_1812

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_03714_c2.main := by
  refine ⟨OMA.P_1812.parent_disproof,
    OMA.P_1812.prop_caract_fwd,
    OMA.P_1812.prop_caract_iff,
    OMA.P_1812.prop_caract_orderBot,
    OMA.P_1812.meet_semilattice_iff_finset,
    OMA.P_1812.join_semilattice_iff_finset',
    OMA.P_1812.lemma_semilattice_lattice,
    fun d e n hd he hn => ⟨OMA.P_1812.gSub_unitary d e n hd he, OMA.P_1812.gSub_card d e n hd he hn⟩,
    fun e n he hn =>
      ⟨OMA.P_1812.cpT_mem e n he hn,
       OMA.P_1812.cpS_mem e n,
       OMA.P_1812.cpT_rel1 e n he hn,
       OMA.P_1812.cpT_rel2 e n he hn,
       OMA.P_1812.cpT_rel3 e n he hn,
       OMA.P_1812.cpS_rel4 n,
       OMA.P_1812.cpS_rel5 n,
       OMA.P_1812.cpT_sq e n he hn,
       OMA.P_1812.cpS_sq n,
       OMA.P_1812.cp_closure_eq_gSub e n he hn,
       OMA.P_1812.transpose_mem_gSub e n,
       OMA.P_1812.cpT_transpose e n he,
       OMA.P_1812.cpS_transpose n⟩⟩
