import OMAStatements.S_mo_373265_c2

/-!
取 H = ℓ²(ℕ)，D 为其闭单位球，E = ℓ¹(D)。把 H 的每个连续线性泛函限制到 D，
再通过 ℓ∞ 与 ℓ¹ 的配对得到等距嵌入 H* → E*。其伴随 T 由 Hahn–Banach 定理满射。

若有弱星连续右逆 g，对标准基在 H** 中的像 Yₙ，取 g(Yₙ) − g(0) 并与配对映射复合。
所得 μₙ 在 ℓ∞(D) 上逐点趋零，且在第 n 个坐标函数 Xₙ 上取值 1。
下文直接用切分和对角选取证明这两个条件不相容。
-/

open Filter Topology
open scoped ENNReal lp NNReal
noncomputable section
namespace Counterexample

abbrev B (I : Type) := lp (fun _ : I => ℝ) ∞
abbrev H := lp (fun _ : ℕ => ℝ) 2
abbrev D := {x : H // ‖x‖ ≤ 1}
abbrev E := lp (fun _ : D => ℝ) 1
abbrev Dual (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] := StrongDual ℝ X

private lemma mulBound : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ ((1 : ℝ≥0) : ℝ) := by
  exact ContinuousLinearMap.opNorm_mul_le ℝ ℝ

def pair : B D →L[ℝ] Dual E :=
  lp.dualPairing (𝕜 := ℝ) (E := fun _ : D => ℝ) (F := fun _ : D => ℝ)
    ∞ 1 (fun _ => ContinuousLinearMap.mul ℝ ℝ) (K := 1) (fun _ => mulBound)

private lemma pairNorm (x : B D) : ‖pair x‖ = ‖x‖ := by
  classical
  have h : ‖pair‖ ≤ 1 := lp.norm_dualPairing (𝕜 := ℝ) (E := fun _ : D => ℝ)
    (F := fun _ : D => ℝ) (p := ∞) (q := 1)
    (fun _ => ContinuousLinearMap.mul ℝ ℝ) (K := 1) (fun _ => mulBound)
  refine le_antisymm (by simpa using pair.le_of_opNorm_le h x) ?_
  apply lp.norm_le_of_forall_le (norm_nonneg _)
  intro i
  let e : E := lp.single 1 i 1
  have he : ‖e‖ = 1 := by simp [e, lp.norm_single]
  have hx : pair x e = x i := by
    change (∑' j, x j * e j) = x i
    rw [tsum_eq_single i]
    · simp [e]
    · intro j hj
      simp [e, Pi.single_eq_of_ne hj]
  simpa only [hx, he, mul_one] using (pair x).le_opNorm e

def embed : Dual H →ₗᵢ[ℝ] Dual E :=
  let A : Dual H →ₗ[ℝ] B D :=
    { toFun := fun f => ⟨fun d => f d.val, memℓp_infty ⟨‖f‖, by
        rintro _ ⟨d, rfl⟩
        exact (f.le_opNorm d.val).trans (mul_le_of_le_one_right (norm_nonneg _) d.property)⟩⟩
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  { toLinearMap := pair.toLinearMap.comp A
    norm_map' := by
      intro f
      change ‖pair (A f)‖ = _
      rw [pairNorm]
      refine le_antisymm (lp.norm_le_of_forall_le (norm_nonneg _) fun d =>
        (f.le_opNorm d.val).trans (mul_le_of_le_one_right (norm_nonneg _) d.property)) ?_
      apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
      intro x hx
      exact lp.norm_apply_le_norm (by simp) (A f) ⟨x, hx.le⟩ }

def T : Dual (Dual E) →L[ℝ] Dual (Dual H) :=
  (ContinuousLinearMap.compL ℝ (Dual H) (Dual E) ℝ).flip embed.toContinuousLinearMap

lemma onto : Function.Surjective T := by
  intro y
  obtain ⟨x, hx, _⟩ := exists_extension_norm_eq embed.range
    (y.comp embed.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨x, ?_⟩
  ext f
  change x (embed f) = y f
  exact (hx (embed.equivRange f)).trans (congrArg y (embed.equivRange.symm_apply_apply f))

def basis (n : ℕ) : H := lp.single 2 n 1
def Y (n : ℕ) : WeakDual ℝ (Dual H) := NormedSpace.inclusionInDoubleDual ℝ H (basis n)

lemma nullY : Tendsto Y atTop (𝓝 0) := by
  apply tendsto_iff_forall_eval_tendsto_topDualPairing.mpr
  intro f
  change Tendsto (fun n => f (basis n)) atTop (𝓝 0)
  obtain ⟨x, rfl⟩ := (InnerProductSpace.toDual ℝ H).surjective f
  have ht := (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) x).summable.tendsto_atTop_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [basis, InnerProductSpace.toDual_apply_apply, lp.inner_single_right,
    Real.inner_apply, lp.norm_single] using ht.norm

variable {I : Type}

def cut (s : Set I) (x : B I) : B I :=
  ⟨s.indicator x, (lp.memℓp x).mono' (fun i => by
    by_cases hi : i ∈ s <;> simp [hi])⟩

lemma cut_in {s : Set I} {i : I} (hi : i ∈ s) (x : B I) : cut s x i = x i :=
  Set.indicator_of_mem hi _

lemma cut_out {s : Set I} {i : I} (hi : i ∉ s) (x : B I) : cut s x i = 0 :=
  Set.indicator_of_notMem hi _

lemma cut_le (s : Set I) (x : B I) (i : I) : ‖cut s x i‖ ≤ ‖x i‖ := by
  by_cases h : i ∈ s
  · rw [cut_in h]
  · rw [cut_out h]; simp

lemma cut_sub (s t : Set I) (x : B I) :
    cut (s \ t) x = cut s x - cut (s ∩ t) x := by
  apply lp.ext
  funext i
  change cut (s \ t) x i = cut s x i - cut (s ∩ t) x i
  by_cases h : i ∈ s <;> by_cases k : i ∈ t <;>
    simp [cut, h, k]

lemma buildSeq {α : Type} (P : α → Prop) (R : ℕ → α → α → Prop)
    (init : ∃ a, P a) (step : ∀ n a, P a → ∃ b, P b ∧ R n a b) :
    ∃ u : ℕ → α, ∀ n, R n (u n) (u (n+1)) := by
  obtain ⟨a, ha⟩ := init
  have key : ∀ n, ∀ x : Subtype P, ∃ y : Subtype P, R n x.val y.val := by
    intro n x
    obtain ⟨y, hy, hr⟩ := step n x.val x.property
    exact ⟨⟨y, hy⟩, hr⟩
  choose f hf using key
  let u : ℕ → Subtype P := Nat.rec ⟨a, ha⟩ f
  exact ⟨fun n => (u n).val, fun n => hf n (u n)⟩

lemma sumBound (f : Dual (B I)) (v : ℕ → B I) (s : Finset ℕ)
    {a K : ℝ} (hk : 0 ≤ K) (hv : ∀ i, ∑ j ∈ s, ‖v j i‖ ≤ K)
    (hf : ∀ j ∈ s, a ≤ f (v j)) : s.card * a ≤ ‖f‖ * K := by
  have hb : ‖∑ j ∈ s, v j‖ ≤ K := by
    apply lp.norm_le_of_forall_le hk
    intro i
    rw [lp.coeFn_sum, Finset.sum_apply]
    exact (norm_sum_le _ _).trans (hv i)
  calc
    _ = ∑ _j ∈ s, a := by simp
    _ ≤ ∑ j ∈ s, f (v j) := Finset.sum_le_sum hf
    _ = f (∑ j ∈ s, v j) := (map_sum f v s).symm
    _ ≤ ‖f (∑ j ∈ s, v j)‖ := le_abs_self _
    _ ≤ _ := (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _))

def X (n : ℕ) : B D := ⟨fun d => d.val n, memℓp_infty ⟨1, by
  rintro _ ⟨d, rfl⟩
  exact (lp.norm_apply_le_norm (by norm_num) d.val n).trans d.property⟩⟩

lemma Xle (n : ℕ) (d : D) : ‖X n d‖ ≤ 1 :=
  (lp.norm_apply_le_norm (by norm_num) d.val n).trans d.property

def big (δ : ℝ) (n : ℕ) : Set D := {d | δ ≤ ‖X n d‖}

lemma overlap {δ : ℝ} (hδ : 0 < δ) (s : Finset ℕ) (A : Set D) (m : ℕ) (d : D) :
    ∑ n ∈ s, ‖cut (A ∩ big δ n) (X m) d‖ ≤ 1 / δ ^ 2 := by
  have h : ∑ n ∈ s, ‖X n d‖ ^ 2 ≤ ‖d.val‖ ^ 2 := by
    simpa [X] using lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) d.val s
  rw [le_div_iff₀ (by positivity), Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum (g := fun n => ‖X n d‖ ^ 2) ?_)
    (h.trans (by nlinarith [d.property, norm_nonneg d.val]))
  intro n _
  by_cases hd : d ∈ A ∩ big δ n
  · rw [cut_in hd]
    have hx : δ ≤ ‖X n d‖ := hd.2
    exact (mul_le_of_le_one_left (sq_nonneg _) (Xle m d)).trans (by gcongr)
  · rw [cut_out hd, norm_zero, zero_mul]; positivity

abbrev U : Ultrafilter ℕ := Ultrafilter.of atTop

/- 在自由超滤子 U 下保留严格大于 1/2 的下界。若每次切掉一个大坐标集
都会损失固定的正数，取有限多个这样的集合，由平方和估计和一致有界性得到矛盾。 -/
def Good (μ : ℕ → Dual (B D)) (A : Set D) :=
  ∃ a : ℝ, 1/2 < a ∧ ∀ᶠ n in (U : Filter ℕ), a < μ n (cut A (X n))

lemma selectCut (μ : ℕ → Dual (B D)) (C : ℝ) (hc : ∀ n, ‖μ n‖ ≤ C)
    {δ : ℝ} (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) (A : Set D)
    (S : Set ℕ) (hs : S.Infinite) :
    ∃ n ∈ S, ∀ᶠ m in (U : Filter ℕ), μ m (cut (A ∩ big δ n) (X m)) ≤ ε := by
  by_contra! h
  obtain ⟨k, hk⟩ := exists_nat_gt (C * (1 / δ ^ 2) / ε)
  obtain ⟨s, hsub, hcard⟩ := hs.exists_subset_card_eq k
  have hall : ∀ᶠ m in (U : Filter ℕ), ∀ n ∈ s, ε ≤ μ m (cut (A ∩ big δ n) (X m)) := by
    apply (eventually_all_finset s).mpr
    intro n hn
    have hh := h n (hsub hn)
    filter_upwards [hh] with m hm using hm.le
  obtain ⟨m, hm⟩ := hall.exists
  have hle := sumBound (μ m) (fun n => cut (A ∩ big δ n) (X m)) s
    (by positivity : 0 ≤ 1 / δ ^ 2) (overlap hδ s A m) hm
  rw [hcard] at hle
  exact (not_le_of_gt ((div_lt_iff₀ hε).mp hk)) (hle.trans
    (mul_le_mul_of_nonneg_right (hc m) (by positivity)))

lemma stepCut (μ : ℕ → Dual (B D)) (C : ℝ) (hc : ∀ n, ‖μ n‖ ≤ C)
    (k : ℕ) (A : Set D) (ha : Good μ A) :
    ∃ A' : Set D, Good μ A' ∧ A' ⊆ A ∧
      ∃ n ≥ k, 1/4 < μ n (cut (A \ A') (X n)) := by
  obtain ⟨a, ha, he⟩ := ha
  obtain ⟨b, hb, hba⟩ := exists_between ha
  have hc0 : 0 ≤ C := (norm_nonneg _).trans (hc 0)
  let δ := (1/4) / (C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hcd : C * δ ≤ 1/4 := by
    calc
      _ ≤ (C+1) * δ := by gcongr; linarith
      _ = _ := mul_div_cancel₀ _ (by positivity : C+1 ≠ 0)
  let S := {n : ℕ | k ≤ n ∧ a < μ n (cut A (X n))}
  have hs : S.Infinite := by
    intro hfin
    obtain ⟨m, hm⟩ := hfin.bddAbove
    obtain ⟨n, hn, hn', hn''⟩ := (he.and (((eventually_ge_atTop k).and
      (eventually_gt_atTop m)).filter_mono (Ultrafilter.of_le atTop))).exists
    exact hn''.not_ge (hm (show n ∈ S from ⟨hn', hn⟩))
  obtain ⟨n, ⟨hnk, hn⟩, hsmall⟩ := selectCut μ C hc hd (sub_pos.mpr hba) A S hs
  refine ⟨A \ big δ n, ⟨b, hb, ?_⟩, Set.sdiff_subset, n, hnk, ?_⟩
  · filter_upwards [he, hsmall] with m hm hm'
    rw [cut_sub, map_sub]
    linarith
  · have hnorm : ‖cut (A \ big δ n) (X n)‖ ≤ δ := by
      apply lp.norm_le_of_forall_le hd.le
      intro d
      by_cases h : d ∈ A \ big δ n
      · rw [cut_in h]
        exact le_of_not_ge h.2
      · rw [cut_out h, norm_zero]; exact hd.le
    have hh : μ n (cut (A \ big δ n) (X n)) ≤ 1/4 :=
      (le_abs_self _).trans (((μ n).le_of_opNorm_le (hc n) _).trans
        ((mul_le_mul_of_nonneg_left hnorm hc0).trans hcd))
    rw [cut_sub, map_sub] at hh
    rw [show A \ (A \ big δ n) = A ∩ big δ n by ext; simp]
    linarith

def part (p : I → ℕ) (v : B I) (S : Set ℕ) := cut (p ⁻¹' S) v

lemma part_add (p : I → ℕ) (v : B I) {S L : Set ℕ} (h : Disjoint S L) :
    part p v (S ∪ L) = part p v S + part p v L := by
  apply lp.ext
  funext i
  change cut (p ⁻¹' (S ∪ L)) v i = cut (p ⁻¹' S) v i + cut (p ⁻¹' L) v i
  by_cases hs : p i ∈ S
  · have hl := Set.disjoint_left.mp h hs
    simp [cut, hs, hl]
  · by_cases hl : p i ∈ L <;> simp [cut, hs, hl]

lemma partition {S : Set ℕ} (h : S.Infinite) :
    ∃ A : ℕ → Set ℕ, (∀ n, (A n).Infinite ∧ A n ⊆ S) ∧
      ∀ n m, n ≠ m → Disjoint (A n) (A m) := by
  let e := h.natEmbedding S
  let f := fun n k => (e (Nat.pair n k)).val
  refine ⟨fun n => Set.range (f n), fun n => ⟨Set.infinite_range_of_injective ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact (Nat.pair_eq_pair.mp (e.injective (Subtype.ext hij))).2
  · rintro _ ⟨i, rfl⟩
    exact (e _).property
  · intro n m hne
    apply Set.disjoint_left.mpr
    rintro _ ⟨i, rfl⟩ ⟨j, he⟩
    exact hne (Nat.pair_eq_pair.mp (e.injective (Subtype.ext he.symm))).1

/- 把无限指标集分成无穷多个无限块。若每块中都能选出负贡献过大的子集，
将有限多个子集的限制函数相加便会违背泛函有界性。 -/
lemma thin (p : I → ℕ) (v : B I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (f : Dual (B I)) {S : Set ℕ} (hs : S.Infinite) :
    ∃ A ⊆ S, A.Infinite ∧ ∀ L ⊆ A, -(1/16) ≤ f (part p v L) := by
  obtain ⟨A, ha, hd⟩ := partition hs
  by_contra! h
  choose L hl hbad using fun n => h (A n) (ha n).2 (ha n).1
  obtain ⟨k, hk⟩ := exists_nat_gt (16 * ‖f‖)
  let w := fun n => -part p v (L n)
  have hw : ∀ i, ∑ j ∈ Finset.range k, ‖w j i‖ ≤ 1 := by
    intro i
    have hz : ∀ j, p i ∉ A j → ‖w j i‖ = 0 := by
      intro j hj
      change ‖-(cut (p ⁻¹' L j) v i)‖ = 0
      rw [cut_out (show i ∉ p ⁻¹' L j from fun h' => hj (hl j h'))]
      simp
    by_cases hi : ∃ j ∈ Finset.range k, p i ∈ A j
    · obtain ⟨j, hj, hji⟩ := hi
      rw [Finset.sum_eq_single_of_mem j hj (fun l _ hlj =>
        hz l (Set.disjoint_left.mp (hd j l (Ne.symm hlj)) hji))]
      change ‖-(cut (p ⁻¹' L j) v i)‖ ≤ 1
      rw [norm_neg]
      exact (cut_le _ _ _).trans (hv i)
    · push Not at hi
      rw [Finset.sum_eq_zero (fun j hj => hz j (hi j hj))]
      norm_num
  have hb : ∀ j ∈ Finset.range k, 1/16 ≤ f (w j) := by
    intro j _
    unfold w
    rw [map_neg]
    linarith [hbad j]
  have hh := sumBound f w (Finset.range k) zero_le_one hw hb
  rw [Finset.card_range] at hh
  linarith

/- 每一步固定必选集 L，并缩小允许集 S，使 L ⊆ J ⊆ S 的每个 J
都保留本步的下界。取所有必选集的并就得到一个违反逐点收敛的测试函数。 -/
def Room (z : Set ℕ × Set ℕ) := z.1 ⊆ z.2 ∧ (z.2 \ z.1).Infinite

lemma diagonal (p : I → ℕ) (v : B I) (hv : ∀ i, ‖v i‖ ≤ 1)
    (μ : ℕ → Dual (B I)) (hμ : ∀ x, Tendsto (fun n => μ n x) atTop (𝓝 0))
    (hdiag : ∀ n, 1/4 < μ n (part p v {n})) : False := by
  let R := fun (k : ℕ) (z z' : Set ℕ × Set ℕ) =>
    z.1 ⊆ z'.1 ∧ z'.2 ⊆ z.2 ∧ z'.1 ⊆ z'.2 ∧
    ∃ n ≥ k, ∀ J, z'.1 ⊆ J → J ⊆ z'.2 → 1/8 < μ n (part p v J)
  have init : ∃ z, Room z :=
    ⟨(∅, Set.univ), Set.empty_subset _, by simpa using (Set.infinite_univ : (Set.univ : Set ℕ).Infinite)⟩
  have step : ∀ k z, Room z → ∃ z', Room z' ∧ R k z z' := by
    rintro k ⟨L, S⟩ ⟨(hls : L ⊆ S), (hs : (S \ L).Infinite)⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 ((hμ (part p v L)).eventually_const_lt
      (by norm_num : -(1/16 : ℝ) < 0))
    obtain ⟨n, ⟨hn, hnL⟩, hn'⟩ := hs.exists_gt (max k b)
    have hsn : ((S \ L) \ {n}).Infinite := hs.sdiff (Set.finite_singleton _)
    obtain ⟨A, ha, hi, hsmall⟩ := thin p v hv (μ n) hsn
    let M := L ∪ {n}
    have hma : Disjoint M A := by
      apply Set.disjoint_left.mpr
      rintro i (hil | hin) hia
      · exact (ha hia).1.2 hil
      · exact (ha hia).2 hin
    have hms : M ⊆ S := Set.union_subset hls (Set.singleton_subset_iff.mpr hn)
    have has : A ⊆ S := fun i hi' => (ha hi').1.1
    refine ⟨(M, M ∪ A), ⟨Set.subset_union_left, hi.mono ?_⟩, Set.subset_union_left,
      Set.union_subset hms has, Set.subset_union_left, n, by omega, ?_⟩
    · exact fun i hia => ⟨Or.inr hia, Set.disjoint_right.mp hma hia⟩
    intro J hMJ hJ
    have hsub : J \ M ⊆ A := fun i h => (hJ h.1).resolve_left h.2
    have eq : J = M ∪ (J \ M) := by
      ext i
      simp only [Set.mem_union, Set.mem_sdiff]
      exact ⟨fun h => or_iff_not_imp_left.mpr (fun h' => ⟨h, h'⟩),
        fun h => h.elim (fun h' => hMJ h') (fun h' => h'.1)⟩
    have hpart : part p v M = part p v L + part p v {n} :=
      part_add p v (Set.disjoint_singleton_right.mpr hnL)
    rw [eq, part_add p v Set.disjoint_sdiff_right, hpart, map_add, map_add]
    linarith [hb n (by omega), hdiag n, hsmall _ hsub]
  obtain ⟨z, hz⟩ := buildSeq Room R init step
  have hmono : Monotone (fun k => (z k).1) := monotone_nat_of_le_succ (fun k => (hz k).1)
  have hanti : Antitone (fun k => (z k).2) := antitone_nat_of_succ_le (fun k => (hz k).2.1)
  let J := ⋃ k, (z k).1
  obtain ⟨k, hk⟩ := eventually_atTop.1 ((hμ (part p v J)).eventually_lt_const
    (by norm_num : (0 : ℝ) < 1/8))
  obtain ⟨n, hn, hn'⟩ := (hz k).2.2.2
  apply (hk n hn).not_ge
  apply le_of_lt (hn' J (Set.subset_iUnion (fun i => (z i).1) (k+1)) ?_)
  apply Set.iUnion_subset
  intro j
  exact (hmono (show j ≤ max j k + 1 by omega)).trans
    ((hz (max j k)).2.2.1.trans (hanti (by omega : k+1 ≤ max j k + 1)))

/- 相邻两次保留集的差两两不交。用 p 标记这些差集，把相应的坐标函数拼成 v。 -/
lemma impossible (μ : ℕ → Dual (B D)) (hμ : ∀ x, Tendsto (fun n => μ n x) atTop (𝓝 0))
    (hx : ∀ n, μ n (X n) = 1) : False := by
  obtain ⟨C, hc⟩ := banach_steinhaus (g := μ) (by
    intro x
    obtain ⟨c, h⟩ := (hμ x).norm.bddAbove_range
    exact ⟨c, fun n => h (Set.mem_range_self n)⟩)
  have hi : ∃ A, Good μ A := by
    refine ⟨Set.univ, 3/4, by norm_num, Eventually.of_forall fun n => ?_⟩
    have he : cut Set.univ (X n) = X n :=
      lp.ext (funext fun _ => cut_in (Set.mem_univ _) _)
    rw [he, hx]
    norm_num
  obtain ⟨A, hA⟩ := buildSeq (Good μ)
    (fun k s t => t ⊆ s ∧ ∃ n ≥ k, 1/4 < μ n (cut (s \ t) (X n))) hi (stepCut μ C hc)
  have ha : Antitone A := antitone_nat_of_succ_le (fun k => (hA k).1)
  choose r hr hd using fun k => (hA k).2
  let S := fun k => A k \ A (k+1)
  have hp : ∀ d : D, ∃ j, ∀ k, d ∈ S k → j = k := by
    intro d
    by_cases h : ∃ k, d ∈ S k
    · obtain ⟨j, hj⟩ := h
      refine ⟨j, fun k hk => ?_⟩
      rcases lt_trichotomy j k with hlt|he|hgt
      · exact False.elim (hj.2 (ha hlt hk.1))
      · exact he
      · exact False.elim (hk.2 (ha hgt hj.1))
    · exact ⟨0, fun k hk => False.elim (h ⟨k, hk⟩)⟩
  choose p hp using hp
  let w := fun k => cut (S k) (X (r k))
  have hw : ∀ d : D, ‖w (p d) d‖ ≤ 1 := fun d =>
    (cut_le _ _ _).trans (Xle _ _)
  let v : B D := ⟨fun d => w (p d) d, memℓp_infty ⟨1, by
    rintro _ ⟨d, rfl⟩; exact hw d⟩⟩
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono hr tendsto_id
  apply diagonal p v hw (fun k => μ (r k)) (fun x => (hμ x).comp ht)
  intro k
  have he : part p v {k} = w k := by
    apply lp.ext
    funext d
    by_cases h : p d = k
    · rw [show (part p v {k}) d = v d from cut_in (show d ∈ p ⁻¹' ({k} : Set ℕ) from h) v]
      change w (p d) d = _
      rw [h]
    · exact (cut_out (show d ∉ p ⁻¹' ({k} : Set ℕ) from h) v).trans
        (cut_out (show d ∉ S k from fun hd' => h (hp d k hd')) _).symm
  rw [he]
  exact hd k

lemma weakT : Continuous (fun x : WeakDual ℝ (Dual E) => StrongDual.toWeakDual (T (WeakDual.toStrongDual x))) :=
  WeakDual.continuous_of_continuous_eval (fun f => WeakDual.eval_continuous (embed f))

lemma noSection (g : WeakDual ℝ (Dual H) → WeakDual ℝ (Dual E))
    (hg : Continuous g) (hr : ∀ y, T (g y) = y) : False := by
  let μ := fun n => ((g (Y n) : Dual (Dual E)) - (g 0 : Dual (Dual E))).comp pair
  apply impossible μ
  · intro x
    have ht := (((WeakDual.eval_continuous (pair x)).comp hg).tendsto 0).comp nullY
    have hs := ht.sub (tendsto_const_nhds (x := g 0 (pair x)))
    change Tendsto (fun n => g (Y n) (pair x) - g 0 (pair x)) atTop
      (𝓝 (g 0 (pair x) - g 0 (pair x))) at hs
    rw [sub_self] at hs
    exact hs
  · intro n
    let f : Dual H := lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n
    have he : pair (X n) = embed f := rfl
    change g (Y n) (pair (X n)) - g 0 (pair (X n)) = 1
    rw [he]
    change T (g (Y n)) f - T (g 0) f = 1
    rw [hr, hr]
    change (basis n) n - 0 = 1
    simp [basis]

end Counterexample

open Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373265_c2.main) := by
  intro h
  let : FirstCountableTopology (Dual (Dual E)) := by infer_instance
  let : FirstCountableTopology (Dual (Dual H)) := by infer_instance
  let : CompleteSpace (Dual (Dual E)) := by infer_instance
  let : CompleteSpace (Dual (Dual H)) := by infer_instance
  obtain ⟨g, hg, hr⟩ := h E H T onto weakT
  exact noSection g hg hr
