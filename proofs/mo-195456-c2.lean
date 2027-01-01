import OMAStatements.S_mo_195456_c2

namespace OMA.S_mo_195456_c2
section Roots
variable {G R : Type} [Group G] {u : RootMaps G R}

private theorem word_mem (H : Subgroup G) (l : List R) (z : R → ℂ)
    (h : ∀ r ∈ l, (u r).range ≤ H) : word u l z ∈ H := by
  induction l with
  | nil => simp [word]
  | cons r l ih =>
    rw [word, List.map_cons, List.prod_cons]
    exact H.mul_mem (h r (by simp) ⟨_, rfl⟩) (ih fun i hi => h i (by simp [hi]))

private theorem conj_word (H : Subgroup G) (w : G) (l : List R) (z : R → ℂ)
    (h : ∀ r ∈ l, ∀ x, w⁻¹ * u r x * w ∈ H) :
    w⁻¹ * word u l z * w ∈ H := by
  induction l with
  | nil => simp [word]
  | cons r l ih =>
    change w⁻¹ * (u r _ * word u l z) * w ∈ H
    rw [show ∀ a b : G, w⁻¹ * (a * b) * w = (w⁻¹ * a * w) * (w⁻¹ * b * w) by
      intros; group]
    exact H.mul_mem (h r (by simp) _) (ih fun i hi => h i (by simp [hi]))

private theorem root_bijection (u : RootMaps G R) (B T Q N : Subgroup G) (w : G)
    (c : RootData u B T Q N w) :
    Set.BijOn (fun z => (QuotientGroup.mk (word u (surviving c) z * w) : G ⧸ Q))
      {z | ∀ r, r ∉ surviving c → z r = 0} (cell B Q w) := by
  classical
  let p := fun r => !(c.positive (c.invAct r) || c.levi (c.invAct r))
  let L := surviving c
  let D := c.positives.filter fun r => !(p r)
  have hs : L.Sublist c.positives := List.filter_sublist
  have hn (z : R → ℂ) : w⁻¹ * word u L z * w ∈ N := by
    apply conj_word
    intro r hr x
    have hp : p r = true := (List.mem_filter.mp hr).2
    exact c.opposite (c.invAct r) (by simpa only [p, Bool.not_eq_true'] using hp) (c.transport r x)
  refine ⟨?_, ?_, ?_⟩
  · intro z _
    exact ⟨word u L z, word_mem B L z (fun r hr => c.inside r (hs.subset hr)), rfl⟩
  · intro z hz y hy he
    have hq : (word u L z * w)⁻¹ * (word u L y * w) ∈ Q := QuotientGroup.eq.mp he
    have hN : (word u L z * w)⁻¹ * (word u L y * w) ∈ N := by
      convert N.mul_mem (N.inv_mem (hn z)) (hn y) using 1
      group
    have hw : word u L z = word u L y :=
      mul_right_cancel (inv_mul_eq_one.mp (Subgroup.disjoint_def.mp c.disjoint hN hq))
    funext r
    by_cases hr : r ∈ L
    · exact c.unique L hs z y hw r hr
    · exact (hz r hr).trans (hy r hr).symm
  · rintro x ⟨b, hb, rfl⟩
    obtain ⟨z, t, ht, rfl⟩ := c.factor (L ++ D) (List.filter_append_perm p _) b hb
    let y := fun r => if r ∈ L then z r else 0
    have he : word u L y = word u L z := by
      unfold word
      congr 1
      apply List.map_congr_left
      intro r hr
      simp [y, hr]
    have hd : w⁻¹ * word u D z * w ∈ Q := by
      apply conj_word
      intro r hr x
      have hp : (!p r) = true := (List.mem_filter.mp hr).2
      exact (c.parabolic _).mpr (by simpa only [p, Bool.not_not] using hp) (c.transport r x)
    refine ⟨y, fun r hr => if_neg hr, ?_⟩
    change (QuotientGroup.mk (word u L y * w) : G ⧸ Q) = _
    rw [he, QuotientGroup.eq]
    have happ : word u (L ++ D) z = word u L z * word u D z := by simp [word]
    rw [happ]
    convert Q.mul_mem hd (c.b_le (c.t_le (c.torus t ht))) using 1
    group
end Roots

open Submodule Module
variable {n : ℕ}

private theorem jump_iff (P : Submodule ℂ (Vec n)) (r : Fin n) :
    jump P r ↔ ∃ x ∈ P, x r ≠ 0 ∧ ∀ i, i < r → x i = 0 := by
  let S := span ℂ (coord P '' Set.Iio r)
  have h (x : P) : x ∈ S.dualCoannihilator ↔ ∀ i, i < r → x.val i = 0 := by
    rw [mem_dualCoannihilator]
    constructor
    · intro hx i hi
      exact hx _ (subset_span ⟨i, hi, rfl⟩)
    · intro hx f hf
      have hs : S ≤ LinearMap.ker (Module.Dual.eval ℂ P x) := by
        apply span_le.mpr
        rintro _ ⟨i, hi, rfl⟩
        exact hx i hi
      exact hs hf
  change coord P r ∉ S ↔ _
  have he : coord P r ∈ S ↔ ∀ x : P, x ∈ S.dualCoannihilator → x.val r = 0 := by
    exact (show coord P r ∈ S ↔ coord P r ∈ S.dualCoannihilator.dualAnnihilator by
      rw [Subspace.dualCoannihilator_dualAnnihilator_eq]).trans (mem_dualAnnihilator _)
  rw [he]
  constructor
  · intro hn
    push Not at hn
    obtain ⟨x, hx, hne⟩ := hn
    exact ⟨x, x.property, hne, (h x).mp hx⟩
  · rintro ⟨x, hx, hne, hz⟩ hall
    exact hne (hall ⟨x, hx⟩ ((h _).mpr hz))

/- A pivot vector at each required step gives a triangular basis. -/
private def profile (b : Fin n → ℕ) (F : Flags n) : Prop :=
  Monotone F ∧ ∀ k, finrank ℂ (F k) = Fintype.card {j // b j ≤ k}

private def pivots (upper : Bool) (b : Fin n → ℕ) (p : Perm n) (F : Flags n) : Prop :=
  ∀ j, ∃ x ∈ F (b j), x (p j) ≠ 0 ∧ ∀ i, (if upper then p j < i else i < p j) → x i = 0

private theorem flag_profile {A : Mat n} (ha : A.det = 1) (b : Fin n → ℕ) (p : Perm n) :
    profile b (flag b p A) := by
  constructor
  · intro k l h
    apply span_mono
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨j.val, le_trans j.property h⟩, rfl⟩
  · intro k
    have hli := Matrix.linearIndependent_cols_of_det_ne_zero (show A.det ≠ 0 by simp [ha])
    exact finrank_span_eq_card (hli.comp (fun j : {j // b j ≤ k} => p j.val)
      (p.injective.comp Subtype.val_injective))

private theorem triangular_det (upper : Bool) (A : Mat n)
    (ha : if upper then A.IsUpperTriangular else A.IsLowerTriangular) :
    A.det = ∏ i, A i i := by
  cases upper
  · exact Matrix.det_of_isLowerTriangular A ha
  · exact Matrix.det_of_isUpperTriangular ha

private theorem orbit_data {upper : Bool} {b : Fin n → ℕ} {p : Perm n} {F : Flags n}
    (h : F ∈ orbit upper b p) : profile b F ∧ pivots upper b p F := by
  obtain ⟨A, hd, ht, rfl⟩ := h
  refine ⟨flag_profile hd b p, fun j => ⟨A.col (p j), ?_, ?_, ?_⟩⟩
  · exact subset_span ⟨⟨j, le_rfl⟩, rfl⟩
  · intro hz
    have he : (∏ i, A i i) = 0 := Finset.prod_eq_zero (Finset.mem_univ (p j)) hz
    exact one_ne_zero (hd.symm.trans ((triangular_det upper A ht).trans he))
  · intro i hi
    cases upper
    · exact (show A.IsLowerTriangular from ht) (i := i) (j := p j) hi
    · exact (show A.IsUpperTriangular from ht) (i := i) (j := p j) hi

private theorem build_matrix {upper : Bool} {b : Fin n → ℕ} {p : Perm n} {F : Flags n}
    (h : profile b F) (hp : pivots upper b p F) :
    ∃ A : Mat n, (if upper then A.IsUpperTriangular else A.IsLowerTriangular) ∧
      (∀ i, A i i = 1) ∧ flag b p A = F := by
  choose x hx hne hz using hp
  let y := fun j => (x j (p j))⁻¹ • x j
  let A : Mat n := Matrix.of fun i r => y (p.symm r) i
  have hcol (j : Fin n) : A.col (p j) = y j := by
    funext i
    change y (p.symm (p j)) i = _
    rw [p.symm_apply_apply]
  have hd (i : Fin n) : A i i = 1 := by
    obtain ⟨j, rfl⟩ := p.surjective i
    change A.col (p j) (p j) = 1
    rw [hcol]
    exact inv_mul_cancel₀ (hne j)
  have hzero (i r : Fin n) (hi : if upper then r < i else i < r) : A i r = 0 := by
    obtain ⟨j, rfl⟩ := p.surjective r
    change A.col (p j) i = 0
    rw [hcol]
    simp [y, hz j i hi]
  have ht : if upper then A.IsUpperTriangular else A.IsLowerTriangular := by
    cases upper
    · exact fun ⦃i r⦄ hir => hzero i r hir
    · exact fun ⦃i r⦄ hir => hzero i r hir
  have hdet : A.det = 1 := by rw [triangular_det upper A ht]; simp [hd]
  refine ⟨A, ht, hd, ?_⟩
  funext k
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j, rfl⟩
    change A.col (p j.val) ∈ F k
    rw [hcol]
    exact h.1 j.property ((F (b j.val)).smul_mem _ (hx j.val))
  · rw [h.2 k, (flag_profile hdet b p).2 k]

private theorem orbit_of_data {upper : Bool} {b : Fin n → ℕ} {p : Perm n} {F : Flags n}
    (h : profile b F) (hp : pivots upper b p F) : F ∈ orbit upper b p := by
  obtain ⟨A, ht, hd, he⟩ := build_matrix h hp
  exact ⟨A, by rw [triangular_det upper A ht]; simp [hd], ht, he⟩

private theorem signed_det {v w : Perm n} (h : bruhatLT v w) (U : Mat n)
    (hu : U.IsUpperTriangular) (hd : ∀ i, U i i = 1) : (signedRep w U).det = 1 := by
  cases n with
  | zero => exact (h.1 (by ext i; exact Fin.elim0 i)).elim
  | succ n =>
    let t : ℂ := ((Equiv.Perm.sign w : ℤ) : ℂ)
    let d : Fin (n+1) → ℂ := fun j => if j.val = 0 then t else 1
    have hprod : (∏ j, d j) = t := by
      rw [Finset.prod_eq_single (0 : Fin (n+1))]
      · rfl
      · intro i _ hi
        exact if_neg (fun he => hi (Fin.ext he))
      · simp
    have ht : t * t = 1 := by
      unfold t
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have hdet : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hu]; simp [hd]
    change (Matrix.of fun i j => d j * (U.submatrix id w) i j).det = 1
    rw [Matrix.det_mul_row, hprod, Matrix.det_permute', hdet, mul_one]
    exact ht

private theorem signed_flag (b : Fin n → ℕ) {v w : Perm n} (h : bruhatLT v w)
    (U : Mat n) (hu : U.IsUpperTriangular) (hd : ∀ i, U i i = 1) :
    flag b 1 (signedRep w U) = flag b w U := by
  have hdet : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hu]; simp [hd]
  funext k
  apply Submodule.eq_of_le_of_finrank_le
  · apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (flag b w U k).smul_mem
      (if j.val.val = 0 then ((Equiv.Perm.sign w : ℤ) : ℂ) else 1)
      (show U.col (w j.val) ∈ flag b w U k from subset_span ⟨j,rfl⟩)
  · rw [(flag_profile hdet b w).2 k, (flag_profile (signed_det h U hu hd) b 1).2 k]

private theorem matrix_form (b : Fin n → ℕ) (v w : Perm n) (hvw : bruhatLT v w) :
    orbit true b w ∩ orbit false b v =
      {F | ∃ U : Mat n, U.IsUpperTriangular ∧ (∀ i, U i i = 1) ∧
        (∀ j, jump (flag b w U (b j)) (v j)) ∧ flag b 1 (signedRep w U) = F} := by
  ext F
  constructor
  · rintro ⟨hw, hv⟩
    obtain ⟨h, hp⟩ := orbit_data hw
    obtain ⟨U, hu, hd, rfl⟩ := build_matrix h hp
    exact ⟨U, hu, hd, fun j => (jump_iff _ _).mpr ((orbit_data hv).2 j), signed_flag b hvw U hu hd⟩
  · rintro ⟨U, hu, hd, hj, he⟩
    rw [signed_flag b hvw U hu hd] at he
    subst F
    have hdet : U.det = 1 := by rw [Matrix.det_of_isUpperTriangular hu]; simp [hd]
    exact ⟨⟨U, hdet, hu, rfl⟩, orbit_of_data (flag_profile hdet b w)
      (fun j => (jump_iff _ _).mp (hj j))⟩

section Example

private theorem indices6 :
    minimalRep blocks6 v6 ∧ minimalRep blocks6 w6 ∧ bruhatLT v6 w6 := by
  unfold minimalRep bruhatLT
  decide +kernel

private theorem profile6 (F : Flags 6) :
    profile blocks6 F ↔ finrank ℂ (F 0) = 2 ∧ ∀ k, k ≠ 0 → F k = ⊤ := by
  have h0 : Fintype.card {j // blocks6 j ≤ 0} = 2 := by decide
  have hc (k : ℕ) (hk : k ≠ 0) : Fintype.card {j // blocks6 j ≤ k} = 6 := by
    have he (j : Fin 6) : blocks6 j ≤ k := by unfold blocks6; split <;> omega
    simp [Fintype.card_subtype, he]
  have ht : finrank ℂ (⊤ : Submodule ℂ (Vec 6)) = 6 := by simp [Vec]
  constructor
  · intro h
    refine ⟨(h.2 0).trans h0, fun k hk => ?_⟩
    apply Submodule.eq_of_le_of_finrank_le le_top
    rw [ht, h.2 k, hc k hk]
  · rintro ⟨hr, hall⟩
    constructor
    · intro k l hkl
      by_cases hl : l = 0
      · rw [show k = l by omega]
      · rw [hall l hl]; exact le_top
    · intro k
      by_cases hk : k = 0
      · subst k; rw [hr, h0]
      · rw [hall k hk, ht, hc k hk]

private def pivot6 (up : Bool) (P : Submodule ℂ (Vec 6)) (r : Fin 6) : Prop :=
  ∃ x ∈ P, x r ≠ 0 ∧ ∀ i, (if up then r < i else i < r) → x i = 0

private theorem pivots6 {F : Flags 6} (h : profile blocks6 F) (up : Bool) (p : Perm 6) :
    pivots up blocks6 p F ↔ pivot6 up (F 0) (p 0) ∧ pivot6 up (F 0) (p 1) := by
  constructor
  · intro hp; exact ⟨hp 0, hp 1⟩
  · rintro ⟨h0, h1⟩ j
    by_cases hj : j.val < 2
    · have he : j = 0 ∨ j = 1 := by omega
      rcases he with rfl | rfl
      · exact h0
      · exact h1
    · rw [((profile6 F).mp h).2 _ (by simp [blocks6, hj])]
      refine ⟨fun i => if i = p j then 1 else 0, mem_top, by simp, ?_⟩
      intro i hi
      exact if_neg (by intro he; subst i; simp at hi)

private def X (a b : ℂ) : Vec 6 := ![a,b,1,0,0,0]
private def Y (c d : ℂ) : Vec 6 := ![0,0,0,1,c,d]

private theorem rankXY (a b c d : ℂ) :
    finrank ℂ (span ℂ ({X a b, Y c d} : Set (Vec 6))) = 2 := by
  have hli : LinearIndependent ℂ ![X a b, Y c d] := by
    apply LinearIndependent.pair_iff.mpr
    intro s t h
    exact ⟨by simpa [X,Y] using congrFun h 2, by simpa [X,Y] using congrFun h 3⟩
  have he : Set.range ![X a b, Y c d] = ({X a b, Y c d} : Set (Vec 6)) := by
    ext x
    simp [or_comm]
  rw [← he, finrank_span_eq_card hli, Fintype.card_fin]

private theorem normalX {P : Submodule ℂ (Vec 6)} (h : pivot6 true P 2) :
    ∃ a b, X a b ∈ P := by
  obtain ⟨x, hx, hn, hz⟩ := h
  let t := (x 2)⁻¹
  refine ⟨t * x 0, t * x 1, ?_⟩
  have he : X (t * x 0) (t * x 1) = t • x := by
    funext i
    fin_cases i <;> simp [X, t, hz 3 (by decide), hz 4 (by decide), hz 5 (by decide),
      inv_mul_cancel₀ hn]
  rw [he]
  exact P.smul_mem _ hx

private theorem normalY {P : Submodule ℂ (Vec 6)} (h : pivot6 false P 3) :
    ∃ c d, Y c d ∈ P := by
  obtain ⟨y, hy, hn, hz⟩ := h
  let t := (y 3)⁻¹
  refine ⟨t * y 4, t * y 5, ?_⟩
  have he : Y (t * y 4) (t * y 5) = t • y := by
    funext i
    fin_cases i <;> simp [Y, t, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide),
      inv_mul_cancel₀ hn]
  rw [he]
  exact P.smul_mem _ hy

private theorem six_form :
    orbit true blocks6 w6 ∩ orbit false blocks6 v6 =
      {F | ∃ a b c d : ℂ, a ≠ 0 ∧ d ≠ 0 ∧ plane6 a b c d = F} := by
  have hw0 : w6 0 = 2 := by decide
  have hw1 : w6 1 = 5 := by decide
  have hv0 : v6 0 = 0 := by decide
  have hv1 : v6 1 = 3 := by decide
  ext F
  constructor
  · rintro ⟨hw, hv⟩
    obtain ⟨hf, hp⟩ := orbit_data hw
    have hu := (pivots6 hf true w6).mp hp
    have hl := (pivots6 hf false v6).mp (orbit_data hv).2
    rw [hw0, hw1] at hu
    rw [hv0, hv1] at hl
    obtain ⟨a, b, hx⟩ := normalX hu.1
    obtain ⟨c, d, hy⟩ := normalY hl.2
    obtain ⟨hr, ht⟩ := (profile6 F).mp hf
    have he : span ℂ ({X a b, Y c d} : Set (Vec 6)) = F 0 := by
      apply Submodule.eq_of_le_of_finrank_le
      · apply span_le.mpr
        intro z hz
        rcases Set.mem_insert_iff.mp hz with h | h
        · exact h.symm ▸ hx
        · exact (Set.mem_singleton_iff.mp h).symm ▸ hy
      · rw [hr, rankXY]
    refine ⟨a,b,c,d,?_,?_,?_⟩
    · obtain ⟨z, hz, hn, _⟩ := hl.1
      rw [← he, mem_span_pair] at hz
      obtain ⟨s,t,rfl⟩ := hz
      intro ha
      exact hn (by simp [X, Y, ha])
    · obtain ⟨z, hz, hn, _⟩ := hu.2
      rw [← he, mem_span_pair] at hz
      obtain ⟨s,t,rfl⟩ := hz
      intro hd
      exact hn (by simp [X, Y, hd])
    · funext k
      by_cases hk : k = 0
      · subst k; exact he
      · simp [plane6, hk, ht k hk]
  · rintro ⟨a,b,c,d,ha,hd,rfl⟩
    have hf : profile blocks6 (plane6 a b c d) := by
      apply (profile6 _).mpr
      exact ⟨rankXY a b c d, fun k hk => by simp [plane6, hk]⟩
    have hx : X a b ∈ plane6 a b c d 0 := subset_span (Set.mem_insert _ _)
    have hy : Y c d ∈ plane6 a b c d 0 := subset_span (Set.mem_insert_of_mem _ rfl)
    constructor
    · apply orbit_of_data hf
      rw [pivots6 hf, hw0, hw1]
      refine ⟨⟨X a b, hx, one_ne_zero, ?_⟩, ⟨Y c d, hy, hd, ?_⟩⟩
      · intro i hi
        change (2 : Fin 6) < i at hi
        fin_cases i <;> first | rfl | exact (absurd hi (by decide))
      · intro i hi
        change (5 : Fin 6) < i at hi
        omega
    · apply orbit_of_data hf
      rw [pivots6 hf, hv0, hv1]
      refine ⟨⟨X a b, hx, ha, ?_⟩, ⟨Y c d, hy, one_ne_zero, ?_⟩⟩
      · intro i hi
        change i < (0 : Fin 6) at hi
        omega
      · intro i hi
        change i < (3 : Fin 6) at hi
        fin_cases i <;> first | rfl | exact (absurd hi (by decide))

private theorem completion6 (a b c d : ℂ) :
    (rep6 a b c d).det = 1 ∧ flag blocks6 1 (rep6 a b c d) = plane6 a b c d := by
  let σ : Perm 6 := Equiv.swap 0 2 * Equiv.swap 1 3
  let τ : Perm 6 := Equiv.swap 3 5
  let A := rep6 a b c d
  let U := (A.submatrix id σ).submatrix τ τ
  have hs : Equiv.Perm.sign σ = 1 := by
    unfold σ
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    simp
  have hd : U.det = A.det := by
    unfold U
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_permute', hs]
    simp
  have htri : U.IsUpperTriangular := by
    intro i j h
    change j < i at h
    fin_cases i <;> fin_cases j <;> first | rfl | exact (absurd h (by decide))
  have hu (i : Fin 6) : U i i = 1 := by fin_cases i <;> rfl
  have hdet : A.det = 1 := by
    rw [← hd, Matrix.det_of_isUpperTriangular htri]
    simp [hu]
  refine ⟨hdet, ?_⟩
  obtain ⟨hr, ht⟩ := (profile6 _).mp (flag_profile hdet blocks6 1)
  funext k
  by_cases hk : k = 0
  · subst k
    change flag blocks6 1 A 0 = span ℂ ({X a b, Y c d} : Set (Vec 6))
    symm
    apply Submodule.eq_of_le_of_finrank_le
    · apply span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with h | h
      · rw [h]
        exact subset_span ⟨⟨0, by decide⟩, by funext i; fin_cases i <;> rfl⟩
      · rw [Set.mem_singleton_iff.mp h]
        exact subset_span ⟨⟨1, by decide⟩, by funext i; fin_cases i <;> rfl⟩
    · rw [hr, rankXY]
  · change flag blocks6 1 A k = _
    rw [ht k hk]
    simp [plane6, hk]
end Example
end OMA.S_mo_195456_c2

open OMA.S_mo_195456_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_195456_c2.main := by
  refine ⟨?_, ?_, indices6.1, indices6.2.1, indices6.2.2, six_form, completion6⟩
  · intro G R inst u B T Q N w c
    exact root_bijection u B T Q N w c
  · intro m b v w _ _ _ hvw
    exact ⟨signed_det hvw, matrix_form b v w hvw⟩
