import OMAStatements.S_mo_203462_c2

/-!
First take the general points at independent indeterminates. Given a nonzero
dependence, discard zero coefficients and let k and l be the numbers of
remaining general and arbitrary points. Pairing complementary degrees gives
H(a) + H(d-a) ≤ k+l for the Hilbert function of this support. Strict growth
until saturation and the generic lower bound on H imply k ≥ 3l.

The general columns together with the three partial derivatives at each
arbitrary point span a space of dimension at most k+3l-1 by Euler's identity
and the dependence. This space is proper since k+3l ≤ binom(d+2,2).
Differentiating the dependence puts the tangent directions at every general
point in this same space. They force its dimension to be at least 2k, a
contradiction. Finally an ultraproduct argument gives a nonempty basic open
set of good tuples over the original field.
-/

noncomputable section
namespace MixedPlane
open OMA.S_mo_203462_c2 Module Submodule Finset

variable {K : Type} [Field K] [CharZero K]
abbrev Pt (K : Type) := Fin 3 → K
abbrev Mon (d : ℕ) := Sym (Fin 3) d
abbrev V (K : Type) (d : ℕ) := Mon d → K
abbrev Der (K : Type) [Field K] [CharZero K] := Derivation ℚ K K

open KaehlerDifferential in
lemma extendDer (S T : Type) [CommRing S] [CommRing T]
    [Algebra ℚ S] [Algebra ℚ T] [Algebra S T] [IsScalarTower ℚ S T]
    [Algebra.FormallyEtale S T] (δ : Derivation ℚ S S) :
    ∃ E : Derivation ℚ T T, ∀ s, E (algebraMap S T s) = algebraMap S T (δ s) := by
  let b := isBaseChange_of_formallyEtale ℚ S T
  let f := (Algebra.linearMap S T).comp δ.liftKaehlerDifferential
  refine ⟨(b.lift f).compDer (D ℚ T), fun s => ?_⟩
  change b.lift f (D ℚ T (algebraMap S T s)) = _
  rw [← map_D ℚ ℚ S T, b.lift_eq]
  simp [f]

lemma transportDer {L : Type} [Field L] [CharZero L] (e : L ≃ₐ[ℚ] K) (δ : Der L) :
    ∃ E : Der K, ∀ x, E (e x) = e (δ x) := by
  let E : Der K :=
    { toLinearMap := e.toLinearMap.comp (δ.toLinearMap.comp e.symm.toLinearMap)
      map_one_eq_zero' := by simp
      leibniz' := by intro a b; simp [Derivation.leibniz] }
  exact ⟨E, fun x => by change e (δ (e.symm (e x))) = _; rw [e.symm_apply_apply]⟩

def rationalEquiv {F E ι : Type} [Field F] [Field E] [Algebra F E]
    {x : ι → E} (hx : AlgebraicIndependent F x) :
    FractionRing (MvPolynomial ι F) ≃+* ↥(IntermediateField.adjoin F (Set.range x)) :=
  hx.aevalEquivField.toRingEquiv

open MvPolynomial in
lemma coordinateDer {ι : Type} {x : ι → K} (hx : AlgebraicIndependent ℚ x) (i : ι) :
    ∃ E : Der K, E (x i) = 1 ∧ ∀ j, j ≠ i → E (x j) = 0 := by
  classical
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_superset
    (s := Set.range x) (R := ℚ) hx.to_subtype_range
  let u : ι → t := fun a => ⟨x a, ht (Set.mem_range_self a)⟩
  let P := MvPolynomial t ℚ
  let L := FractionRing P
  let B := IntermediateField.adjoin ℚ (Set.range ((↑) : t → K))
  have : Algebra.FormallyEtale P L :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors P)
  have : Algebra.IsAlgebraic B K := hb.isAlgebraic_field
  have : Algebra.FormallyEtale B K := Algebra.FormallyEtale.of_isSeparable _ _
  obtain ⟨δ, hδ⟩ := extendDer P L (pderiv (u i))
  let er := rationalEquiv hb.1
  let e : L ≃ₐ[ℚ] B := er.toRatAlgEquiv
  obtain ⟨δ', hδ'⟩ := transportDer e δ
  obtain ⟨E, hE⟩ := extendDer B K δ'
  have he (a : ι) : E (x a) =
      algebraMap B K (e (algebraMap P L (pderiv (u i) (X (u a))))) := by
    have hy : algebraMap B K (e (algebraMap P L (X (u a)))) = x a := by
      exact (hb.1.aevalEquivField_algebraMap_apply_coe (X (u a))).trans (aeval_X _ _)
    rw [← hy, hE, hδ', hδ]
  refine ⟨E, by simp [he], fun j hj => ?_⟩
  have hne : u j ≠ u i := fun h => hj (hx.injective (congrArg Subtype.val h))
  rw [he, pderiv_X_of_ne hne, map_zero, map_zero, map_zero]

def N (d : ℕ) := (d + 2).choose 2

lemma dimV (K : Type) [Field K] (d : ℕ) : finrank K (V K d) = N d := by
  rw [finrank_pi, Sym.card_sym_eq_choose, Fintype.card_fin, show 3 + d - 1 = d + 2 by omega,
    ← Nat.choose_symm (show d ≤ d + 2 by omega), show d + 2 - d = 2 by omega]
  rfl

-- A nonvanishing vector and the ability to separate any two entries suffice.
omit [CharZero K] in
lemma isolate {ι : Type} [Fintype ι] (S : Submodule K (ι → K))
    (P : (ι → K) → Prop) (v : ι → K) (hv : v ∈ S) (hp : P v) (hn : ∀ i, v i ≠ 0)
    (step : ∀ x ∈ S, P x → ∀ i j : ι, i ≠ j → x i ≠ 0 →
      ∃ y ∈ S, P y ∧ y i ≠ 0 ∧ y j = 0 ∧ ∀ k, x k = 0 → y k = 0) : S = ⊤ := by
  classical
  have h (i : ι) (s : Finset ι) (hi : i ∉ s) :
      ∃ x ∈ S, P x ∧ x i ≠ 0 ∧ ∀ j ∈ s, x j = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨v, hv, hp, hn i, by simp⟩
    | @insert j s _ ih =>
      rw [mem_insert, not_or] at hi
      obtain ⟨x, hx, px, xi, x0⟩ := ih hi.2
      obtain ⟨y, hy, py, yi, yj, yz⟩ := step x hx px i j hi.1 xi
      exact ⟨y, hy, py, yi, by simpa using And.intro yj (fun k hk => yz k (x0 k hk))⟩
  rw [eq_top_iff]
  intro f _
  have h' (i : ι) : Pi.single i (f i) ∈ S := by
    obtain ⟨x, hx, _, hi, hz⟩ := h i (univ.erase i) (notMem_erase i _)
    convert S.smul_mem (f i / x i) hx using 1
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    · simp [Pi.single_eq_of_ne hj, hz j (by simp [hj])]
  have hf : ∑ i, Pi.single i (f i) = f := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  exact hf ▸ S.sum_mem (fun i _ => h' i)


variable {d : ℕ} {I J : Type}

def cnt (s : Mon d) (j : Fin 3) := (s : Multiset (Fin 3)).count j

def weight (j : Fin 3) (v : V K d) : V K d := fun s => (cnt s j : K) * v s

def jet (d : ℕ) (p : Pt K) (j : Fin 3) : V K d := fun s =>
  (cnt s j : K) * p j ^ (cnt s j - 1) * ∏ k ∈ univ.erase j, p k ^ cnt s k

def dv {ι : Type} (δ : Der K) (x : ι → K) := fun t => δ (x t)

omit [CharZero K] in
lemma jet_mul (p : Pt K) (j : Fin 3) :
    p j • jet d p j = weight j (veronese d p) := by
  ext s
  change p j * ((cnt s j : K) * p j ^ (cnt s j - 1) * _) =
    (cnt s j : K) * ∏ k, p k ^ cnt s k
  rw [← mul_prod_erase _ _ (mem_univ j)]
  cases cnt s j with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring

omit [CharZero K] in
lemma euler (p : Pt K) :
    ∑ j, p j • jet d p j = (d : K) • veronese d p := by
  simp_rw [jet_mul]
  ext s
  have h : ∑ j, cnt s j = d :=
    (Multiset.sum_count_eq_card (m := (s : Multiset (Fin 3)))
      (s := univ) (fun _ _ => mem_univ _)).trans s.property
  simp only [Finset.sum_apply, weight, ← sum_mul, ← Nat.cast_sum, h, Pi.smul_apply, smul_eq_mul]

lemma dv_ver (δ : Der K) (p : Pt K) :
    dv δ (veronese d p) = ∑ j, δ (p j) • jet d p j := by
  ext s
  simp only [dv, veronese, Fin.prod_univ_three, Derivation.leibniz, Derivation.leibniz_pow,
    Finset.sum_apply, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, jet, cnt,
    show (univ : Finset (Fin 3)).erase 0 = {1, 2} by decide,
    show (univ : Finset (Fin 3)).erase 1 = {0, 2} by decide,
    show (univ : Finset (Fin 3)).erase 2 = {0, 1} by decide]
  simp [prod_insert]
  ring

lemma dv_cst {ι : Type} (δ : Der K) (x : ι → K) (c : K) :
    dv δ (c • x) = c • dv δ x + δ c • x := by
  ext j
  simp [dv, Derivation.leibniz, mul_comm]

lemma dv_span (δ : Der K) {ι : Type} (S : Submodule K (ι → K))
    {A : Set (ι → K)} (ha : A ⊆ S) (hd : ∀ x ∈ A, dv δ x ∈ S)
    {x} (h : x ∈ span K A) : dv δ x ∈ S := by
  induction h using Submodule.span_induction with
  | mem x hx => exact hd x hx
  | zero => rw [show dv δ (0 : ι → K) = 0 by ext; simp [dv]]; exact S.zero_mem
  | add x y _ _ h k =>
    have : dv δ (x + y) = dv δ x + dv δ y := by ext; simp [dv]
    rw [this]; exact S.add_mem h k
  | smul a x hx h =>
    rw [dv_cst]
    exact S.add_mem (S.smul_mem _ h) (S.smul_mem _ ((span_le.mpr ha) hx))

def Generic (z : I → Pt K) : Prop :=
  AlgebraicIndependent ℚ (Function.uncurry z)

lemma part {z : I → Pt K} (hz : Generic z) (i : I) (j : Fin 3) :
    ∃ δ : Der K, (∀ u : I, u ≠ i → ∀ k, δ (z u k) = 0) ∧
      ∀ d, dv δ (veronese d (z i)) = weight j (veronese d (z i)) := by
  obtain ⟨E, he, he'⟩ := coordinateDer hz (i,j)
  change E (z i j) = 1 at he
  refine ⟨z i j • E, ?_, fun d => ?_⟩
  · intro u hu k
    have : E (z u k) = 0 := he' (u,k) (by simp [hu])
    simp [this]
  rw [dv_ver, sum_eq_single j]
  · simp only [Derivation.coe_smul, Pi.smul_apply, he, smul_eq_mul, mul_one, jet_mul]
  · intro k _ hk
    have : E (z i k) = 0 := he' (i,k) (by simp [hk])
    simp [this]
  · simp

-- A stable subspace containing the column at a fresh indeterminate is full.
lemma stable_top (S : Submodule K (V K d)) (p : Pt K) (hp : ∀ j, p j ≠ 0)
    (hm : veronese d p ∈ S) (δ : Fin 3 → Der K)
    (hd : ∀ j, dv (δ j) (veronese d p) = weight j (veronese d p))
    (hs : ∀ j, ∀ x ∈ S, dv (δ j) x ∈ S) : S = ⊤ := by
  apply isolate S (fun x => ∀ j, dv (δ j) x = weight j x) _ hm hd
    (fun _ => prod_ne_zero_iff.mpr (fun j _ => pow_ne_zero _ (hp j)))
  intro x hx hdx s t hst hxs
  obtain ⟨j, hj⟩ : ∃ j, cnt s j ≠ cnt t j := by
    by_contra! he
    exact hst (Subtype.ext (Multiset.ext.mpr he))
  let y := weight j x - (cnt t j : K) • x
  have hy : y ∈ S := S.sub_mem (hdx j ▸ hs j x hx) (S.smul_mem _ hx)
  have hy' (u : Mon d) : y u = ((cnt u j : K) - cnt t j) * x u := by
    simp [y, weight, sub_mul]
  refine ⟨y, hy, ?_, ?_, by simp [hy'], fun u hu => by simp [hy', hu]⟩
  · intro k
    ext u
    have he : δ k (x u) = (cnt u k : K) * x u := congrFun (hdx k) u
    simp only [dv, weight, hy', Derivation.leibniz, map_sub, Derivation.map_natCast,
      he, smul_eq_mul]
    ring
  · rw [hy']
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hj)) hxs


/-- The points indexed by s contribute at least one dimension each, or two
when the logarithmic derivatives are included, in any proper subspace. -/
lemma gain {z : I → Pt K} (hz : Generic z) (tang : Bool) (s : Finset I)
    (S : Submodule K (V K d)) (hne : S ≠ ⊤)
    (hv : ∀ u ∈ s, veronese d (z u) ∈ S)
    (hw : tang = true → ∀ u ∈ s, ∀ j, weight j (veronese d (z u)) ∈ S) :
    (if tang then 2 else 1) * s.card ≤ finrank K S := by
  classical
  induction s using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i s hi ih =>
    let A : Set (V K d) := {x | ∃ u ∈ s, x = veronese d (z u) ∨
      (tang = true ∧ ∃ j, x = weight j (veronese d (z u)))}
    let P := span K A
    let v := veronese d (z i)
    let Q := span K (insert v A)
    have hAS : A ⊆ S := by
      rintro x ⟨u, hu, rfl | ⟨h, j, rfl⟩⟩
      · exact hv u (mem_insert_of_mem hu)
      · exact hw h u (mem_insert_of_mem hu) j
    have hPQ : P ≤ Q := span_mono (Set.subset_insert _ _)
    have hQS : Q ≤ S := span_le.mpr (Set.insert_subset (hv i (mem_insert_self ..)) hAS)
    have hP : P ≠ ⊤ := fun e => hne (top_unique (e ▸ hPQ.trans hQS))
    have h0 := ih P hP
      (fun u hu => subset_span (show veronese d (z u) ∈ A from ⟨u, hu, Or.inl rfl⟩))
      (fun h u hu j => subset_span (show weight j (veronese d (z u)) ∈ A from
        ⟨u, hu, Or.inr ⟨h, j, rfl⟩⟩))
    choose δ hδ he using fun j => part hz i j
    have hn (j) : z i j ≠ 0 := AlgebraicIndependent.ne_zero hz (i,j)
    have hd (j) (x) (hx : x ∈ A) : dv (δ j) x = 0 := by
      obtain ⟨u, hu, hx⟩ := hx
      have hz' : dv (δ j) (veronese d (z u)) = 0 := by
        rw [dv_ver]
        simp [hδ j u (show u ≠ i by rintro rfl; contradiction)]
      rcases hx with rfl | ⟨_, k, rfl⟩
      · exact hz'
      · ext m
        have hh : δ j (veronese d (z u) m) = 0 := congrFun hz' m
        simp [dv, weight, Derivation.leibniz, hh]
    have h1 : P < Q := by
      apply lt_of_le_of_ne hPQ
      intro e
      have hm : v ∈ P := e.symm ▸ (show v ∈ Q from subset_span (Set.mem_insert ..))
      apply hP
      apply stable_top P _ hn hm δ (fun j => he j d)
      intro j x hx
      exact dv_span _ P (A := A) subset_span (fun y hy => by rw [hd j y hy]; exact P.zero_mem) hx
    have h2 := finrank_lt_finrank_of_lt h1
    rw [card_insert_of_notMem hi]
    cases tang with
    | false =>
      have := finrank_mono hQS
      simp at h0 ⊢
      omega
    | true =>
      have h3 : Q < S := by
        apply lt_of_le_of_ne hQS
        intro e
        apply hne
        apply stable_top S _ hn (hv i (mem_insert_self ..)) δ (fun j => he j d)
        intro j x hx
        have hx' : x ∈ Q := e.symm ▸ hx
        apply dv_span _ S (A := insert v A) (span_le.mp hQS) _ hx'
        rintro y (rfl | hy)
        · rw [show dv (δ j) v = _ from he j d]
          exact hw rfl i (mem_insert_self ..) j
        · rw [hd j y hy]; exact S.zero_mem
      have := finrank_lt_finrank_of_lt h3
      simp at h0 ⊢
      omega


section Hilbert
variable {U : Type} (p : U → Pt K)

def rows (t : ℕ) : Submodule K (U → K) :=
  span K (Set.range fun s : Mon t => fun i => veronese t (p i) s)

def H (t : ℕ) := finrank K (rows p t)

omit [CharZero K] in
lemma ver_cons (x : Pt K) (s : Mon d) (j : Fin 3) :
    veronese (d+1) x (Sym.cons j s) = x j * veronese d x s := by
  simp only [veronese, Sym.coe_cons, Multiset.count_cons, pow_add, prod_mul_distrib]
  simp [mul_comm]

omit [CharZero K] in
lemma ver_append {a b : ℕ} (x : Pt K) (s : Mon a) (t : Mon b) :
    veronese (a+b) x (s.append t) = veronese a x s * veronese b x t := by
  simp [veronese, Sym.coe_append, Multiset.count_add, pow_add, prod_mul_distrib]

omit [CharZero K] in
lemma row_mul (t : ℕ) (x : U → K) (hx : x ∈ rows p t) (j : Fin 3) :
    (fun i => p i j * x i) ∈ rows p (t+1) := by
  unfold rows at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    apply subset_span
    exact ⟨Sym.cons j s, funext fun i => ver_cons (p i) s j⟩
  | zero =>
    simp only [Pi.zero_apply, mul_zero]
    exact (rows p _).zero_mem
  | add x y _ _ h k =>
    simpa only [Pi.add_apply, mul_add, ← Pi.add_def] using (rows p _).add_mem h k
  | smul a x _ h =>
    convert (rows p (t+1)).smul_mem a h using 1
    ext i
    simp [mul_left_comm]

omit [CharZero K] in
lemma row_lin (t : ℕ) (x : U → K) (hx : x ∈ rows p t) (f : Dual K (Pt K)) :
    (fun i => f (p i) * x i) ∈ rows p (t+1) := by
  classical
  have he (a : Pt K) : a = ∑ j, a j • Pi.single j (1 : K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  convert (rows p (t+1)).sum_mem (t := (univ : Finset (Fin 3)))
    (fun j _ => (rows p (t+1)).smul_mem (f (Pi.single j 1)) (row_mul p t x hx j)) using 1
  ext i
  conv_lhs => rw [he (p i)]
  simp [Finset.sum_apply, mul_comm, mul_assoc]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [CharZero K] in
lemma row_pow (t : ℕ) (f : Dual K (Pt K)) : (fun i => f (p i) ^ t) ∈ rows p t := by
  induction t with
  | zero =>
    apply subset_span
    refine ⟨Sym.nil, ?_⟩
    ext i
    simp [veronese, Sym.nil]
  | succ t ih =>
    simp only [pow_succ']
    exact row_lin p t _ ih f

omit [CharZero K] in
def scale (c : U → K) (hc : ∀ i, c i ≠ 0) : (U → K) ≃ₗ[K] (U → K) :=
  LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfUnit (Units.mk0 (c i) (hc i)))

variable [Fintype U]

lemma growth (hn : ∀ i, p i ≠ 0) (hs : ∀ i j, i ≠ j → ∀ c : K, p i ≠ c • p j)
    (t : ℕ) (h : H p (t+1) ≤ H p t) : H p t = Fintype.card U := by
  classical
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) p hn
  let e := scale (fun i => f (p i)) hf
  have he : (rows p t).map e.toLinearMap = rows p (t+1) := by
    apply eq_of_le_of_finrank_le
    · rintro _ ⟨x, hx, rfl⟩
      exact row_lin p t x hx f
    · rw [e.finrank_map_eq]
      exact h
  have ht : rows p t = ⊤ := by
    apply isolate (rows p t) (fun _ => True) _ (row_pow p t f) trivial
      (fun i => pow_ne_zero _ (hf i))
    intro x hx _ i j hij hxi
    obtain ⟨k, hk⟩ : ∃ k, p i k ≠ (f (p i) / f (p j)) * p j k := by
      by_contra! h'
      exact hs i j hij _ (funext h')
    have hm := row_mul p t x hx k
    rw [← he] at hm
    obtain ⟨y, hy, ey⟩ := hm
    have ey' (a) : f (p a) * y a = p a k * x a := congrFun ey a
    let c := p j k / f (p j)
    refine ⟨y - c • x, (rows p t).sub_mem hy ((rows p t).smul_mem c hx), trivial, ?_, ?_, ?_⟩
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ne_eq, sub_eq_zero]
      intro hu
      apply hk
      apply mul_right_cancel₀ hxi
      rw [← ey', hu]
      unfold c
      ring
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero]
      apply mul_left_cancel₀ (hf j)
      rw [ey']
      unfold c
      field_simp [hf j]
    · intro a ha
      have hya := ey' a
      simp [ha, hf a] at hya
      simp [ha, hya]
  rw [H, ht, finrank_top, finrank_pi]

variable [Fintype I] [Fintype J]

lemma lower {z : I → Pt K} (hz : Generic z) (w : J → Pt K) (t : ℕ) :
    min (Fintype.card I) (N t) ≤ H (Sum.elim z w) t := by
  let A : Matrix (Mon t) (I ⊕ J) K :=
    Matrix.of (fun s i => veronese t (Sum.elim z w i) s)
  change _ ≤ finrank K (span K (Set.range A.row))
  rw [← A.rank_eq_finrank_span_row, A.rank_eq_finrank_span_cols]
  by_cases h : span K (Set.range A.col) = ⊤
  · rw [h, finrank_top, dimV]
    exact min_le_right ..
  · apply le_trans (min_le_left ..)
    have hg := gain hz false univ _ h
      (fun i _ => subset_span (Set.mem_range_self (f := A.col) (Sum.inl i))) (by simp)
    simpa using hg


omit [CharZero K] in
lemma pairing (c : U → K) (hc : ∀ i, c i ≠ 0)
    (rel : ∑ i, c i • veronese d (p i) = 0)
    (a b : ℕ) (hab : a + b = d) :
    H p a + H p b ≤ Fintype.card U := by
  classical
  subst d
  let e := (scale c hc).trans (dotProductEquiv K U)
  have he : (rows p a).map e.toLinearMap ≤ (rows p b).dualAnnihilator := by
    rw [Submodule.map_le_iff_le_comap]
    apply span_le.mpr
    rintro _ ⟨s, rfl⟩
    let f := e (fun i => veronese a (p i) s)
    change f ∈ (rows p b).dualAnnihilator
    rw [mem_dualAnnihilator]
    suffices h : rows p b ≤ LinearMap.ker f from fun x hx => h hx
    apply span_le.mpr
    rintro _ ⟨t, rfl⟩
    change ∑ i, c i * veronese a (p i) s * veronese b (p i) t = 0
    have h := congrFun rel (s.append t)
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ver_append, Pi.zero_apply,
      mul_assoc] using h
  have h₁ := finrank_mono he
  rw [e.finrank_map_eq] at h₁
  have h₂ := Subspace.finrank_add_finrank_dualAnnihilator_eq (rows p b)
  rw [finrank_pi] at h₂
  unfold H
  omega

lemma grow_to (hn : ∀ i, p i ≠ 0) (hs : ∀ i j, i ≠ j → ∀ c : K, p i ≠ c • p j)
    {a b : ℕ} (hab : a ≤ b) (hlt : H p b < Fintype.card U) :
    H p a + (b-a) ≤ H p b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h : H p b < H p (b+1) := by
      by_contra! h
      have h' := growth p hn hs b h
      have hm : H p b ≤ H p (b+1) := by
        obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) p hn
        let e := scale (fun i => f (p i)) hf
        have he : (rows p b).map e.toLinearMap ≤ rows p (b+1) := by
          rintro _ ⟨x, hx, rfl⟩
          exact row_lin p b x hx f
        have h'' := finrank_mono he
        rw [e.finrank_map_eq] at h''
        exact h''
      omega
    specialize ih (lt_trans h hlt)
    omega

lemma hpos [Nonempty U] (hn : ∀ i, p i ≠ 0) (t : ℕ) : 0 < H p t := by
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := K) p hn
  obtain ⟨i⟩ := ‹Nonempty U›
  have h : (fun j => f (p j) ^ t) ≠ (0 : U → K) :=
    fun he => pow_ne_zero t (hf i) (congrFun he i)
  apply (finrank_pos_iff_of_free K (rows p t)).mpr
  constructor
  exact ⟨⟨_, row_pow p t f⟩, 0, fun he => h (congrArg Subtype.val he)⟩

end Hilbert

lemma twiceN (r : ℕ) : 2 * N r = (r+2)*(r+1) := by
  rw [N, Nat.choose_two_right, show r+2-1 = r+1 by omega]
  have h : 2 ∣ (r+2)*(r+1) := by
    rcases Nat.even_or_odd (r+1) with h | h
    · exact dvd_mul_of_dvd_right h.two_dvd _
    · exact dvd_mul_of_dvd_left (show Even (r+2) from h.add_one).two_dvd _
  exact Nat.mul_div_cancel' h

lemma N_half (r : ℕ) : r ≤ N (r/2) := by
  have h := twiceN (r/2)
  have hr : r ≤ 2*(r/2)+1 := by omega
  have h' : r/2 ≤ (r/2)*(r/2) := Nat.le_self_pow (by decide : 2 ≠ 0) _ |>.trans_eq (sq _)
  nlinarith

lemma N_complement (r : ℕ) :
    4 * r ≤ N (r/2) + N (r-r/2) + 4 := by
  have aux (a : ℕ) : 4*a ≤ N a + 2 := by
    have ha := twiceN a
    have h : 0 ≤ ((a : ℤ) - 2) * ((a : ℤ) - 3) := by
      by_cases he : a ≤ 2
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    zify at ha ⊢
    nlinarith
  have := aux (r/2)
  have := aux (r-r/2)
  omega


variable [Fintype I] [Fintype J]

/-- Pairing complementary degrees forces a dependence to use at least three
times as many general points as other points. -/
lemma support_bound {z : I → Pt K} (hz : Generic z) (w : J → Pt K)
    (hn : ∀ i, Sum.elim z w i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∀ c : K, Sum.elim z w i ≠ c • Sum.elim z w j)
    (hd : Fintype.card J < d) (c : I ⊕ J → K) (hc : ∀ i, c i ≠ 0)
    [Nonempty (I ⊕ J)] (rel : ∑ i, c i • veronese d (Sum.elim z w i) = 0) :
    3 * Fintype.card J ≤ Fintype.card I := by
  let p := Sum.elim z w
  let k := Fintype.card I
  let l := Fintype.card J
  have hh (a : ℕ) (ha : a ≤ d) : H p a + H p (d-a) ≤ k + l := by
    simpa only [Fintype.card_sum] using pairing p c hc rel a (d-a) (by omega)
  have lo (a : ℕ) : min k (N a) ≤ H p a := lower hz w a
  by_cases hk : k ≤ N (d/2)
  · let a := min (d/2) (k/2)
    have hka : k ≤ N a := by
      unfold a
      rcases le_total (d/2) (k/2) with h | h
      · rw [min_eq_left h]; exact hk
      · rw [min_eq_right h]; exact N_half k
    have h1 := lo a
    rw [min_eq_left hka] at h1
    have h2 := hh a (by omega)
    have h3 := hpos p hn a
    have h4 := grow_to p hn hs (a := a) (b := d-a) (by omega) (by
      rw [Fintype.card_sum]
      omega)
    omega
  · have h1 := hh (d/2) (by omega)
    have h2 := lo (d/2)
    have h3 := lo (d-d/2)
    have h4 := N_half d
    have h5 := N_complement d
    omega


/-- Differentiate the dependence. Moving one general point forces its tangent
directions into the span of the general columns and the jets at the other points. -/
lemma tangent_mem {z : I → Pt K} (hz : Generic z) (w : J → Pt K)
    (c : I ⊕ J → K) (hc : ∀ i, c i ≠ 0)
    (rel : ∑ i, c i • veronese d (Sum.elim z w i) = 0)
    (S : Submodule K (V K d))
    (hv : ∀ u, veronese d (Sum.elim z w u) ∈ S)
    (hj : ∀ u j, jet d (w u) j ∈ S) (i : I) (j : Fin 3) :
    weight j (veronese d (z i)) ∈ S := by
  classical
  obtain ⟨δ, hδ, he⟩ := part hz i j
  let p := Sum.elim z w
  have h : (∑ u, δ (c u) • veronese d (p u)) +
      ∑ u, c u • dv δ (veronese d (p u)) = 0 := by
    ext s
    have hh := congrArg δ (congrFun rel s)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz,
      sum_add_distrib, Pi.zero_apply, map_zero] at hh
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dv, Pi.zero_apply]
    rw [add_comm]
    simpa only [p, mul_comm] using hh
  replace h := eq_neg_of_add_eq_zero_left h
  have hm : (∑ u, c u • dv δ (veronese d (p u))) ∈ S := by
    rw [← neg_mem_iff, ← h]
    exact S.sum_mem (fun u _ => S.smul_mem _ (hv u))
  rw [Fintype.sum_sum_type] at hm
  have hm' : (∑ u : J, c (.inr u) • dv δ (veronese d (p (.inr u)))) ∈ S := by
    apply S.sum_mem
    intro u _
    rw [dv_ver]
    exact S.smul_mem _ (S.sum_mem (fun k _ => S.smul_mem _ (hj u k)))
  have hi := (S.add_mem_iff_left hm').mp hm
  rw [sum_eq_single i] at hi
  · change c (.inl i) • dv δ (veronese d (z i)) ∈ S at hi
    rwa [he, S.smul_mem_iff (hc _)] at hi
  · intro u _ hu
    simp [dv_ver, p, hδ u hu]
  · simp

lemma no_full_relation {z : I → Pt K} (hz : Generic z) (w : J → Pt K)
    (hn : ∀ i, Sum.elim z w i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∀ c : K, Sum.elim z w i ≠ c • Sum.elim z w j)
    (hd : Fintype.card J < d) (hN : Fintype.card I + 3 * Fintype.card J ≤ N d)
    (c : I ⊕ J → K) (hc : ∀ i, c i ≠ 0) [Nonempty (I ⊕ J)]
    (rel : ∑ i, c i • veronese d (Sum.elim z w i) = 0) : False := by
  have hb := support_bound hz w hn hs hd c hc rel
  have hnz : 0 < Fintype.card I := by
    have ht : 0 < Fintype.card (I ⊕ J) := Fintype.card_pos
    rw [Fintype.card_sum] at ht
    omega
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp hnz
  have hd' : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let B : I ⊕ (J × Fin 3) → V K d :=
    Sum.elim (fun u => veronese d (z u)) (fun v => jet d (w v.1) v.2)
  let S := span K (Set.range B)
  have hj (u : J) (j : Fin 3) : jet d (w u) j ∈ S :=
    subset_span (Set.mem_range_self (f := B) (.inr (u,j)))
  have hv (u) : veronese d (Sum.elim z w u) ∈ S := by
    cases u with
    | inl a => exact subset_span (Set.mem_range_self (f := B) (.inl a))
    | inr a =>
      apply (S.smul_mem_iff hd').mp
      rw [← euler]
      exact S.sum_mem (fun j _ => S.smul_mem _ (hj a j))
  have hdep : ¬ LinearIndependent K B := by
    let b : I ⊕ (J × Fin 3) → K :=
      Sum.elim (fun a => (d : K) * c (.inl a)) (fun v => c (.inr v.1) * w v.1 v.2)
    apply Fintype.not_linearIndependent_iff.mpr
    refine ⟨b, ?_, .inl i, mul_ne_zero hd' (hc _)⟩
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hw (u : J) : ∑ j, b (.inr (u,j)) • B (.inr (u,j)) =
        (d : K) • c (.inr u) • veronese d (w u) := by
      simp only [b, B, Sum.elim_inr, mul_smul, ← Finset.smul_sum, euler]
      rw [smul_comm]
    simp_rw [hw]
    rw [Fintype.sum_sum_type] at rel
    simpa only [b, B, Sum.elim_inl, Sum.elim_inr, mul_smul, smul_add,
      Finset.smul_sum, smul_zero] using congrArg (fun x => (d : K) • x) rel
  have hlt : finrank K S < Fintype.card I + 3 * Fintype.card J := by
    rw [linearIndependent_iff_card_eq_finrank_span] at hdep
    have h := lt_of_le_of_ne (finrank_range_le_card (R := K) B) (Ne.symm hdep)
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm] at h
    exact h
  have hne : S ≠ ⊤ := by
    intro h
    rw [h, finrank_top, dimV] at hlt
    omega
  have hg := gain hz true univ S hne (fun u _ => hv (.inl u))
    (fun _ u _ j => tangent_mem hz w c hc rel S hv hj u j)
  simp at hg
  omega


omit [CharZero K] in
lemma sum_support {T : Type} [AddCommMonoid T] [Module K T]
    (c : I → K) [DecidablePred fun i => c i ≠ 0] (v : I → T) :
    (∑ i : {i // c i ≠ 0}, c i.val • v i.val) = ∑ i, c i • v i := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i => c i ≠ 0) (fun i => c i • v i)]
  have h : ∀ i : {i // ¬ c i ≠ 0}, c i.val = 0 := fun i => not_ne_iff.mp i.property
  simp [h]

lemma generic_mixed {z : I → Pt K} (hz : Generic z) (w : J → Pt K)
    (hn : ∀ i, Sum.elim z w i ≠ 0)
    (hs : ∀ i j, i ≠ j → ∀ c : K, Sum.elim z w i ≠ c • Sum.elim z w j)
    (hd : Fintype.card J < d) (hN : Fintype.card I + 3 * Fintype.card J ≤ N d) :
    LinearIndependent K (fun i => veronese d (Sum.elim z w i)) := by
  classical
  by_contra h
  obtain ⟨c, rel, u, hu⟩ := Fintype.not_linearIndependent_iff.mp h
  let A := {i : I // c (.inl i) ≠ 0}
  let B := {i : J // c (.inr i) ≠ 0}
  let e : A ⊕ B → I ⊕ J := Sum.map Subtype.val Subtype.val
  have he : Function.Injective e :=
    Sum.map_injective.mpr ⟨Subtype.val_injective, Subtype.val_injective⟩
  let z' : A → Pt K := fun i => z i.val
  let w' : B → Pt K := fun i => w i.val
  have hep (v) : Sum.elim z' w' v = Sum.elim z w (e v) := by cases v <;> rfl
  have hz' : Generic z' := by
    apply AlgebraicIndependent.comp hz (fun a : A × Fin 3 => (a.1.val, a.2))
    rintro ⟨x, j⟩ ⟨y, k⟩ hxy
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (congrArg (fun t : I × Fin 3 => t.2) hxy)
  have : Nonempty (A ⊕ B) := by
    cases u with
    | inl i => exact ⟨.inl ⟨i, hu⟩⟩
    | inr i => exact ⟨.inr ⟨i, hu⟩⟩
  have ha : Fintype.card A ≤ Fintype.card I := Fintype.card_subtype_le _
  have hb : Fintype.card B ≤ Fintype.card J := Fintype.card_subtype_le _
  apply no_full_relation hz' w' (fun i => by rw [hep]; exact hn _)
    (fun i j hij a => by rw [hep, hep]; exact hs _ _ (he.ne hij) a)
    (d := d) (by omega) (by omega) (c ∘ e)
    (by rintro (i|i) <;> exact i.property)
  rw [Fintype.sum_sum_type] at rel ⊢
  exact (congrArg₂ (· + ·)
    (sum_support (fun i => c (.inl i)) (fun i => veronese d (z i)))
    (sum_support (fun i => c (.inr i)) (fun i => veronese d (w i)))).trans rel


section Specialize
open Filter MvPolynomial
open scoped Filter

/- A specialization argument by ultraproducts. If the bad tuples meet every
basic open, take an ultrafilter on them avoiding every nonzero rational
polynomial. The resulting generic tuple would retain a bad extension. -/

variable {α : Type} (u : Ultrafilter α)

abbrev Ultra (u : Ultrafilter α) (K : Type) := Germ (u : Filter α) K

omit [CharZero K] in
def constants (u : Ultrafilter α) (K : Type) [Field K] : K →+* Ultra u K :=
  (Germ.coeRingHom (u : Filter α)).comp (Pi.constRingHom α K)

local instance ultraZero (u : Ultrafilter α) (K : Type) [Field K] [CharZero K] :
    CharZero (Ultra u K) := charZero_of_injective_ringHom (constants u K).injective

def up {U : Type} (p : α → U → Pt K) (i : U) (j : Fin 3) : Ultra u K :=
  Germ.ofFun (fun a => p a i j)

lemma poly_up {σ : Type} (x : α → σ → K) (f : MvPolynomial σ ℚ) :
    aeval (fun i => (Germ.ofFun (fun a => x a i) : Ultra u K)) f =
      Germ.ofFun (fun a => aeval (x a) f) := by
  induction f using MvPolynomial.induction_on with
  | C q =>
    simp only [aeval_C]
    change algebraMap ℚ (Ultra u K) q = constants u K (algebraMap ℚ K q)
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, hp, aeval_X]
    rfl

lemma up_generic (z : α → I → Pt K)
    (hz : ∀ f : MvPolynomial (I × Fin 3) ℚ, f ≠ 0 →
      ∀ᶠ a in (u : Filter α), aeval (Function.uncurry (z a)) f ≠ 0) :
    Generic (up u z) := by
  apply algebraicIndependent_iff_injective_aeval.mpr
  rw [injective_iff_map_eq_zero]
  intro f hf
  by_contra h
  have he := poly_up u (fun a => Function.uncurry (z a)) f
  have hg : ∀ᶠ a in (u : Filter α), aeval (Function.uncurry (z a)) f = 0 :=
    (Germ.coe_eq (l := (u : Filter α)) (f := fun a => aeval (Function.uncurry (z a)) f) (g := fun _ => 0)).mp
      (he.symm.trans hf)
  obtain ⟨a, ha, ha'⟩ := (hg.and (hz f h)).exists
  exact ha' ha

omit [Field K] [CharZero K] in
lemma up_ne {x y : α → K} :
    (Germ.ofFun x : Ultra u K) ≠ Germ.ofFun y ↔ ∀ᶠ a in (u : Filter α), x a ≠ y a := by
  exact (not_congr Germ.coe_eq).trans Ultrafilter.eventually_not.symm

lemma configs (z : α → I → Pt K) (hz : Generic (up u z)) :
    ∀ᶠ a in (u : Filter α), configuration (z a) := by
  have h0 : ∀ᶠ a in (u : Filter α), ∀ i, z a i 0 ≠ 0 := by
    apply eventually_all.mpr
    intro i
    exact (up_ne u (x := fun a => z a i 0) (y := fun _ => 0)).mp
      (AlgebraicIndependent.ne_zero hz (i,0))
  have h1 : ∀ᶠ a in (u : Filter α), ∀ i j : I, i ≠ j →
      z a i 1 * z a j 0 ≠ z a i 0 * z a j 1 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases hij : i = j
    · simp [hij]
    simp only [ne_eq, hij, not_false_eq_true, true_implies]
    apply (up_ne u (x := fun a => z a i 1 * z a j 0) (y := fun a => z a i 0 * z a j 1)).mp
    change up u z i 1 * up u z j 0 ≠ up u z i 0 * up u z j 1
    intro he
    obtain ⟨δ,hδ,hδ'⟩ := coordinateDer hz (i,1)
    have hi : δ (up u z i 1) = 1 := hδ
    have hi' : δ (up u z i 0) = 0 := hδ' (i,0) (by simp)
    have hj (k) : δ (up u z j k) = 0 := hδ' (j,k) (by simp [Ne.symm hij])
    apply AlgebraicIndependent.ne_zero hz (j,0)
    simpa [Derivation.leibniz, hi, hi', hj] using congrArg δ he
  filter_upwards [h0, h1] with a ha hb
  constructor
  · intro i h; exact ha i (congrFun h 0)
  · intro i j hij c he
    apply hb i j hij
    rw [he]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring


omit [CharZero K] in
lemma up_config {U : Type} (p : α → U → Pt K)
    (hp : ∀ᶠ a in (u : Filter α), configuration (p a)) :
    configuration (up u p) := by
  constructor
  · intro i hi
    have he : ∀ᶠ a in (u : Filter α), ∀ k, p a i k = 0 := by
      apply eventually_all.mpr
      intro k
      exact (Germ.coe_eq (l := (u : Filter α)) (f := fun a => p a i k) (g := fun _ => 0)).mp (congrFun hi k)
    obtain ⟨a, ha, ha'⟩ := (hp.and he).exists
    exact ha.1 i (funext ha')
  · intro i j hij c
    induction c using Germ.inductionOn with
    | _ g =>
      intro h
      have he : ∀ᶠ a in (u : Filter α), ∀ k, p a i k = g a * p a j k := by
        apply eventually_all.mpr
        intro k
        exact (Germ.coe_eq (l := (u : Filter α)) (f := fun a => p a i k) (g := fun a => g a * p a j k)).mp
          (congrFun h k)
      obtain ⟨a, ha, ha'⟩ := (hp.and he).exists
      exact ha.2 i j hij (g a) (funext ha')

omit [CharZero K] in
lemma up_relation {U : Type} [Fintype U] (p : α → U → Pt K)
    (hp : ∀ᶠ a in (u : Filter α), ¬ LinearIndependent K (fun i => veronese d (p a i))) :
    ¬ LinearIndependent (Ultra u K) (fun i => veronese d (up u p i)) := by
  classical
  let R := (Germ.coeRingHom (u : Filter α) : (α → K) →+* Ultra u K)
  have aux (a) : ¬ LinearIndependent K (fun i => veronese d (p a i)) →
      ∃ c : U → K, ∑ i, c i • veronese d (p a i) = 0 ∧ ∃ i, c i ≠ 0 :=
    Fintype.not_linearIndependent_iff.mp
  choose! c hc using aux
  intro hl
  have hrel : ∑ i, R (fun a => c a i) • veronese d (up u p i) = 0 := by
    ext s
    let f : α → K := ∑ i, (fun a => c a i) *
      ∏ j, (fun a => p a i j) ^ cnt s j
    have he : R f = 0 := by
      apply (Germ.coe_eq (l := (u : Filter α)) (f := f) (g := fun _ => 0)).mpr
      filter_upwards [hp] with a ha
      have h := congrFun (hc a ha).1 s
      simpa only [f, Finset.sum_apply, Pi.mul_apply, Finset.prod_apply, Pi.pow_apply,
        cnt, veronese, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    simp only [f, map_sum, map_mul, map_prod, map_pow] at he
    simp only [Finset.sum_apply, veronese, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    exact he
  have h0 := Fintype.linearIndependent_iff.mp hl _ hrel
  have he : ∀ᶠ a in (u : Filter α), ∀ i, c a i = 0 := by
    apply eventually_all.mpr
    intro i
    exact (Germ.coe_eq (l := (u : Filter α)) (f := fun a => c a i) (g := fun _ => 0)).mp (h0 i)
  obtain ⟨a, ha, ha'⟩ := (hp.and he).exists
  obtain ⟨i, hi⟩ := (hc a ha).2
  exact hi (ha' i)


-- In characteristic zero each nonzero rational polynomial has a K-point
-- off its zero set, even when the variables form an empty family.
omit [Fintype I] in
lemma basic_nonempty {f : MvPolynomial (I × Fin 3) ℚ} (hf : f ≠ 0) :
    ∃ z : I → Pt K, aeval (Function.uncurry z) f ≠ 0 := by
  by_contra! h
  apply hf
  apply MvPolynomial.map_injective (algebraMap ℚ K) (algebraMap ℚ K).injective
  rw [map_zero]
  apply MvPolynomial.funext
  intro x
  rw [map_zero, ← eval₂_eq_eval_map]
  exact h (Function.curry x)

lemma avoid {σ : Type} (x : α → σ → K)
    (h : ∀ f : MvPolynomial σ ℚ, f ≠ 0 → ∃ a, aeval (x a) f ≠ 0) :
    ∃ v : Ultrafilter α, ∀ f : MvPolynomial σ ℚ, f ≠ 0 →
      ∀ᶠ a in (v : Filter α), aeval (x a) f ≠ 0 := by
  let T := {f : MvPolynomial σ ℚ // f ≠ 0}
  have : Nonempty T := ⟨⟨1, one_ne_zero⟩⟩
  let s : T → Set α := fun f => {a | aeval (x a) f.val ≠ 0}
  have hd : Directed (· ≥ ·) s := by
    intro f g
    refine ⟨⟨f.val * g.val, mul_ne_zero f.property g.property⟩, ?_, ?_⟩
    · intro a ha
      change aeval (x a) (f.val * g.val) ≠ 0 at ha
      rw [map_mul] at ha
      exact left_ne_zero_of_mul ha
    · intro a ha
      change aeval (x a) (f.val * g.val) ≠ 0 at ha
      rw [map_mul] at ha
      exact right_ne_zero_of_mul ha
  let L := ⨅ f, Filter.principal (s f)
  have hL : L.NeBot :=
    (hasBasis_iInf_principal hd).neBot_iff.mpr (fun {f} _ => h f.val f.property)
  refine ⟨Ultrafilter.of L, fun f hf => ?_⟩
  exact Ultrafilter.of_le L ((hasBasis_iInf_principal hd).mem_iff.mpr
    ⟨⟨f,hf⟩, trivial, Set.Subset.rfl⟩)

def Good (J : Type) (d : ℕ) (z : I → Pt K) : Prop :=
  configuration z ∧ ∀ w : J → Pt K, configuration (Sum.elim z w) →
    LinearIndependent K (fun i => veronese d (Sum.elim z w i))

lemma open_mixed (K I J : Type) [Field K] [CharZero K] [Fintype I] [Fintype J]
    (hd : Fintype.card J < d) (hN : Fintype.card I + 3 * Fintype.card J ≤ N d) :
    ∃ f : MvPolynomial (I × Fin 3) ℚ,
      (∃ z : I → Pt K, aeval (Function.uncurry z) f ≠ 0) ∧
      ∀ z : I → Pt K, aeval (Function.uncurry z) f ≠ 0 → Good J d z := by
  classical
  by_contra h
  let A := {z : I → Pt K // ¬ Good J d z}
  let z : A → I → Pt K := Subtype.val
  have hbad (f : MvPolynomial (I × Fin 3) ℚ) (hf : f ≠ 0) :
      ∃ a : A, aeval (Function.uncurry (z a)) f ≠ 0 := by
    by_contra! h'
    apply h
    refine ⟨f, basic_nonempty hf, fun y hy => ?_⟩
    by_contra hng
    exact hy (h' ⟨y,hng⟩)
  obtain ⟨v,hv⟩ := avoid (fun a => Function.uncurry (z a)) hbad
  have hz := up_generic v z hv
  have hconf := configs v z hz
  have hwit (a : A) : configuration (z a) → ∃ w : J → Pt K,
      configuration (Sum.elim (z a) w) ∧
      ¬ LinearIndependent K (fun i => veronese d (Sum.elim (z a) w i)) := by
    intro ha
    by_contra! h'
    exact a.property ⟨ha, h'⟩
  choose! w hw using hwit
  let p (a : A) := Sum.elim (z a) (w a)
  have hp : configuration (up v p) :=
    up_config v p (hconf.mono fun a ha => (hw a ha).1)
  have hfail : ¬ LinearIndependent (Ultra v K) (fun i => veronese d (up v p i)) :=
    up_relation v p (hconf.mono fun a ha => (hw a ha).2)
  have hep : up v p = Sum.elim (up v z) (up v w) := by
    funext i; cases i <;> rfl
  rw [hep] at hp hfail
  exact hfail (generic_mixed hz _ hp.1 hp.2 hd hN)

end Specialize
end MixedPlane
end

theorem OMA.solution : type_of% @OMA.S_mo_203462_c2.main := by
  intro K _ _ d n m _ hn hm
  exact MixedPlane.open_mixed K (Fin m) (Fin n) (d := d)
    (by simpa only [Fintype.card_fin] using hn)
    (by simpa only [Fintype.card_fin, MixedPlane.N] using hm)

