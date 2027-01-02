import OMAReductions.R_mo_499515_R2
import Mathlib

/-!
# Growth between the radii n and (1+ε)n in groups that are not virtually nilpotent, for ε ≥ 1/2

Let G be a group that is not virtually nilpotent, and let S be a finite symmetric generating set that contains 1. MathOverflow
question 499515 (Corentin B) asks whether for every ε > 0 the ratio |S^⌊(1+ε)n⌋| / |S^n| tends to infinity. This file proves
it for ε ≥ 1/2. The case ε < 1/2 is not treated.

Outline. Suppose that the ratio is at most K at arbitrarily large radii.
1. Tri, Good scales. Then |S^(3m)| ≤ C |S^m| for one constant C at arbitrarily large radii m, namely at m = n - 1 for these
   radii n. The step from n to n - 1 absorbs the rounding.
2. Scale. Then the number of disjoint translates in fixed multiples of these balls is bounded, also for the subgroups of G with
   the metric of G. Binary trees of words of linear length, with distinct values at each level, do not exist in the
   subgroups and quotients (the property Slow).
3. Escape, Cut. Let H be an infinite finitely generated subgroup of G. An argument with growing separated sets, used twice, finds arbitrarily large scales at which words of bounded relative length leave a larger ball. Cutoff functions
   at these scales change by a bounded amount under each fixed element of H, and under such a word they change by a large
   amount on a whole ball, also after averaging over balls.
4. Energy, Gram, Realize. The inner products of the differences, before and after averaging, have limits along an ultrafilter.
   They give two real Hilbert spaces with isometric actions of H, and averaging gives an equivariant linear map between them.
5. Compact, Spectral, Detect. A finite inequality shows that this map is compact. By the spectral theorem the second space is
   approximated by invariant subspaces of finite dimension. One of them carries an affine action of H with an infinite orbit,
   and this gives a linear image of H over the real numbers that is infinite.
6. Linear. By the argument for linear groups from the merged proof of Gromov's theorem, with Slow in place of polynomial
   growth, a subgroup of finite index in H has a homomorphism onto the integers.
7. Kernel, Descent. The kernel of this homomorphism is finitely generated, and the bound for its packing numbers on large balls
   is smaller by one. So after finitely many such steps the group that is reached is finite.
8. Period, Extend. Going back up, a finitely generated group that satisfies Slow and has a homomorphism onto the integers with a
   virtually nilpotent kernel is virtually nilpotent. This is an induction on the degree of growth of the kernel. Hence G is virtually nilpotent, a contradiction.

CREDIT
Related published results: E. Breuillard and M. Tointon, and R. Tessera and M. Tointon, proved that bounded doubling of a
ball of large radius implies virtual nilpotence and bounded tripling. The covering argument in step 1 follows Tessera and
Tointon; the counting of quotients is a form of the Balog-Szemeredi-Gowers argument; the popular translations follow T. Tao.
The namespace GromovPolynomialGrowth is copied from FormalConjecturesForMathlib (The Formal Conjectures Authors, Apache
License 2.0). The section that starts with "Excerpts from the Open Math Agents merged Gromov proof", and parts of Scale,
Gram, Realize, Linear, Kernel, Period, Extend and Descent, are copied or adapted from the merged proof of
GromovPolynomialGrowth.GromovPolynomialGrowthTheorem on this site (Apache License 2.0), whose own credits are kept there; it
follows B. Kleiner and uses parts by Pedro Bessa and Marcus Buffett. The other text: proof and Lean text by GPT-6.3 Astra;
corrections to some parts and assembly by Claude Opus 5.6.
-/

section
/- Definitions and lemmas on growth functions, copied from FormalConjecturesForMathlib.Algebra.Group.GrowthFunction
(cardAtTop from Order.Filter.atTopBot.Finset there),
Copyright 2026 The Formal Conjectures Authors, Apache License 2.0. One comment is corrected. -/
open Filter

namespace GromovPolynomialGrowth

variable {G : Type*} [Group G]

/-- The `CayleyBall` is the ball of radius `n` in the Cayley graph of a group `G` with generating
set `S`. -/
def CayleyBall (S : Set G) (n : ℕ) : Set G :=
  {g : G | ∃ (l : List G), l.length ≤ n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

theorem cayleyBall_zero (S : Set G) :
    CayleyBall S 0 = {1} := by
  simp [CayleyBall]

lemma cayleyBall_finite {S : Set G} (hS : S.Finite) (n : ℕ) : (CayleyBall S n).Finite := by
  have hu : (S ∪ (·)⁻¹ '' S).Finite := hS.union (by simpa using hS.preimage inv_injective.injOn)
  have hf (m : ℕ) : {f : Fin m → G | ∀ i, f i ∈ S ∨ (f i)⁻¹ ∈ S}.Finite := by
    simpa using Set.Finite.pi' fun _ ↦ hu
  have : {l : List G | l.length ≤ n ∧ ∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S}.Finite :=
    ((Set.finite_le_nat n).biUnion fun m _ ↦ (hf m).image List.ofFn).subset
      fun l ⟨hl, hlS⟩ ↦ Set.mem_biUnion hl ⟨fun i ↦ l[i], by aesop⟩
  exact (this.image List.prod).subset fun _ _ ↦ by aesop (add simp [CayleyBall])

/-- The `GrowthFunction` of a group `G` with respect to a set `S` counts the number of group
elements that can be reached by words of length at most `n` in `S` and the inverses, if the
number is finite; otherwise the value is 0. -/
noncomputable def GrowthFunction (S : Set G) (n : ℕ) : ℕ :=
  (CayleyBall S n).ncard

theorem growthFunction_zero (S : Set G) :
    GrowthFunction S 0 = 1 := by
  simp [GrowthFunction, CayleyBall]

/-- The identity is always in the Cayley ball. -/
lemma one_mem_cayleyBall (S : Set G) (n : ℕ) :
    1 ∈ CayleyBall S n := by
  simp only [CayleyBall, Set.mem_ofPred_eq]
  use ∅
  simp

/-- The Cayley ball is monotonic in its radius. -/
lemma cayleyBall_monotone (S : Set G) {m n : ℕ} (h : m ≤ n) :
    CayleyBall S m ⊆ CayleyBall S n := by
  simp only [CayleyBall, Set.ofPred_subset_ofPred, forall_exists_index, and_imp]
  exact fun g l lLength LSubS lProdG ↦ ⟨l, by linarith, LSubS, lProdG⟩

/-- Closure property: if `g ∈ CayleyBall S m` and `h ∈ CayleyBall S n`, then
`g * h ∈ CayleyBall S (m + n)`. -/
lemma cayleyBall_mul (S : Set G) {g h : G} {m n : ℕ}
    (hg : g ∈ CayleyBall S m) (hh : h ∈ CayleyBall S n) :
    g * h ∈ CayleyBall S (m + n) := by
  simp only [CayleyBall, Set.mem_ofPred_eq] at hg hh ⊢
  obtain ⟨lg, lgLength, lgSubS, lgProd⟩ := hg
  obtain ⟨lh, lhLength, lhSubS, lhProd⟩ := hh
  refine ⟨lg ++ lh, ?_, ?_, by simp [lhProd, lgProd]⟩
  · simp only [List.length_append]
    linarith
  · intro s sIn
    simp only [List.mem_append] at sIn
    cases sIn with
    | inl h => simp [lgSubS s h]
    | inr h => simp [lhSubS s h]

/-- If `g ∈ CayleyBall S n`, then `g⁻¹ ∈ CayleyBall S n`. -/
lemma cayleyBall_inv (S : Set G) {g : G} {n : ℕ}
    (hg : g ∈ CayleyBall S n) :
    g⁻¹ ∈ CayleyBall S n := by
  simp only [CayleyBall, Set.mem_ofPred_eq] at hg ⊢
  obtain ⟨lg, lgLength, lgSubS, lgProd⟩ := hg
  refine ⟨lg.reverse.map (·⁻¹), by simp [lgLength], ?_,
    by simp [List.prod_inv_reverse, lgProd.symm]⟩
  intro s sIn
  simp only [List.map_reverse, List.mem_reverse, List.mem_map, inv_involutive,
    Function.Involutive.exists_mem_and_apply_eq_iff] at sIn
  have := lgSubS s⁻¹ sIn
  simp only [inv_inv] at this
  exact this.symm

lemma mem_cayleyBall_one_of_mem {S : Set G} {g : G} (hg : g ∈ S) : g ∈ CayleyBall S 1 :=
  ⟨[g], by simp_all⟩

lemma exists_cayleyBall_mem_of_closure_eq_top {S : Set G} (h : Subgroup.closure S = ⊤) (g : G) :
    ∃ n, g ∈ CayleyBall S n := by
  induction h ▸ Subgroup.mem_top g using Subgroup.closure_induction with
  | mem => exact ⟨1, mem_cayleyBall_one_of_mem ‹_›⟩
  | one => exact ⟨0, one_mem_cayleyBall ..⟩
  | mul _ _ _ _ hg₁ hg₂ =>
    obtain ⟨n₁, hn₁⟩ := hg₁
    obtain ⟨n₂, hn₂⟩ := hg₂
    exact ⟨n₁ + n₂, cayleyBall_mul S hn₁ hn₂⟩
  | inv _ _ hg =>
    obtain ⟨n, hn⟩ := hg
    exact ⟨n, cayleyBall_inv S hn⟩

private theorem cardAtTop {α : Type*} [Infinite α] :
    atTop.Tendsto (Finset.card (α := α)) atTop := by
  classical
  apply tendsto_atTop_atTop_of_monotone Finset.card_mono fun n ↦ ?_
  obtain ⟨S, hS⟩ := (Set.infinite_univ (α := α)).exists_subset_card_eq n
  obtain ⟨g, hg⟩ := (Set.infinite_univ (α := α)).exists_notMem_finset S
  exact ⟨{g} ∪ S, by simp [Finset.card_insert_of_notMem hg.2, hS.2]⟩

/-- In an infinite group, the growth function with respect to a finite generating set is
unbounded. -/
theorem tendsto_atTop_growthFunction_of_infinite [Infinite G] {S : Set G} (hS : S.Finite)
    (h : Subgroup.closure S = ⊤) : atTop.Tendsto (GrowthFunction S) atTop := by
  delta GrowthFunction
  have (n : ℕ) : Fintype (CayleyBall S n) := (cayleyBall_finite hS n).fintype
  apply ((cardAtTop).comp (f := fun n ↦ (CayleyBall S n).toFinset) ?_).congr
    (by simp)
  apply tendsto_atTop_atTop_of_monotone fun _ _ ↦ by simpa using cayleyBall_monotone S
  intro A
  obtain rfl | hA := A.eq_empty_or_nonempty
  · aesop
  · choose n hn using fun (a : A) ↦ exists_cayleyBall_mem_of_closure_eq_top h a
    let N : ℕ := (Set.range n).toFinset.max' (by simp [hA])
    refine ⟨N, fun a ha ↦ ?_⟩
    simpa using cayleyBall_monotone S (Finset.le_max' _ _ (by aesop)) (hn ⟨a, ha⟩)

/-- A group has polynomial growth if there exists a finite generating set whose growth function is
bounded above by a polynomial. -/
def HasPolynomialGrowth (G : Type*) [Group G] : Prop :=
  ∃ (S : Set G), Set.Finite S ∧ Subgroup.closure S = ⊤ ∧
    ∃ (C : ℝ) (d : ℕ), C > 0 ∧
    ∀ n > 0, (GrowthFunction S n : ℝ) ≤ C * (n : ℝ) ^ d

end GromovPolynomialGrowth
end

section
/- Excerpts from the Open Math Agents merged Gromov proof, Apache-2.0.
   GROMOV.lean in the comments below means that file. Proofs retained, namespace changed to Gap,
   some private results made public. Its original overview and credits follow. The overview concerns
   that whole file, and only a part of it is used here. A few comments are corrected. -/
/-
# Gromov’s polynomial growth theorem

The converse follows from the nilpotent bound and finite-index rewriting.
For the forward direction, the file proves finite generation and a strict growth-degree
drop for integer-quotient kernels. Polynomial growth forces periodic conjugation
on a central element after passage to finite index, proving virtual nilpotence
for cyclic extensions of virtually nilpotent kernels. This yields Gromov’s equivalence
for finitely generated virtually solvable groups. The analytic estimates follow
Bruce Kleiner’s *A new proof of Gromov’s theorem on groups of polynomial growth*,
sections 2–3. The analytic lemmas include finite-domain Dirichlet extensions,
a Cayley-ball Caccioppoli inequality, and bounds on the ball Gram determinants.
Almost invariant ball indicators and the averaging Laplacian give a nonconstant
Lipschitz harmonic function on every infinite group of polynomial growth.
The two-scale covering and determinant argument proves finite dimensionality,
yielding a real linear representation with infinite image.
The matrix lemmas bound torsion eigenvalues over finitely generated fields,
reduce the invariant-block case to smaller dimensions, and treat the stabilizer
of an attracting eigenline. A complex or p-adic absolute value separates
two eigenvalues when their ratio has infinite order. On a suitable exterior
power, normalized powers converge to a rank-one projection. This gives the
virtual integer quotient needed for induction on the growth degree.

The nilpotent growth bound adapts Pedro Bessa’s proof of R1.H2 (open-math-agents
PR #3815). The finite-index rewriting follows Marcus Buffett’s proof of R1.H3
(PR #3642). Both source proofs are distributed under Apache-2.0.
-/

namespace Gap

open Algebra renaming EssFiniteType → 𝔐,ofId → 𝕵
open Algebra.IsIntegral renaming isIntegral → 𝓲
open Filter renaming eventually_gt_atTop → 𝓧,exists_lt_of_tendsto_atTop → ė
open Finite renaming of_injective → 𝓆,of_surjective → ĕ,of_summable_const → Ė
open Finset renaming mem_image → 𝒦,mul_sum → 𝒪,sum_le_sum → 𝒬,mem_univ → 𝒯,sum_add_distrib → 𝒲,mem_union_right → 𝒳,sum_le_sum_of_subset_of_nonneg → 𝒴,univ → 𝒵,mem_filter → 𝒶,sum_congr → 𝒹,mem_union_left → 𝒽,mem_union → 𝓇,card_image_of_injective → 𝓈,range → 𝓉,sum_sub_distrib → 𝓊,sum_comm → 𝓋,sum_nonneg → 𝓌,sum_const → 𝓎,card_pos → 𝓜,card_le_card → 𝓢,mem_singleton_self → 𝓩,prod_ne_zero_iff → 𝓮,mem_image_of_mem → 𝓯,sum_mul → 𝓵,single_le_sum → 𝓶,mem_product → 𝓺,sum_lt_sum → 𝓼,sum_filter → 𝓽,sum_eq_zero_iff_of_nonneg → 𝓿,sum_nbij' → 𝔁,sum_image → 𝔂,abs_sum_le_sum_abs → 𝔊,prod_lt_prod → 𝔛,prod_le_prod → 𝔜,prod_eq_zero → 𝔞,one_le_prod → 𝔡,mem_biUnion → 𝔢,mem_insert → 𝔨,sum_apply → 𝔬,mem_range → 𝔭,sum_range_succ' → 𝖏,sum_range_succ → 𝖐,sum_pi_single → 𝖑,sum_insert → 𝖒,sum_eq_zero → 𝖓,sum_eq_single_of_mem → 𝖔,sum_eq_single → 𝖕,sum_div → 𝖖,sum_attach → 𝖗,subset_union_left → 𝖘,prod_nonneg → 𝖙,prod_mul_prod_compl → 𝖚,prod_eq_multiset_prod → 𝖛,prod_congr → 𝖜,not_nonempty_iff_eq_empty → 𝖝,not_disjoint_iff → 𝖞,mem_singleton → 𝖟,mem_insert_of_mem → Ā,mem_erase → ā,mem_coe → Ă,insert_subset → ă,insert_eq_of_mem → Ą,induction_on → ą,image_subset_iff → Ć,filter_subset → ć,exists_ne_zero_of_sum_ne_zero → Ĉ,erase_val → ĉ,coe_insert → Ċ,coe_empty → ċ,card_range → Č,card_product → č,card_insert_of_notMem → Ď,card_image_le → ď,card_compl → Đ,card_biUnion → đ,card → Ē,add_mem_add → ē,abs_prod → Ĕ
open Fintype renaming card → 𝓔,card_fin → 𝔦,card_coe → 𝔧,linearCombination_apply → 𝕰,linearCombination → 𝕱,card_ne_zero → 𝕲
open Function renaming Surjective → 𝒜,Injective → 𝒥,surjInv_eq → 𝕭,surjInv → 𝕮,comp_apply → 𝕯
open Group renaming IsVirtuallyNilpotent → 𝒞,FG → 𝒢,IsNilpotent → 𝒩,nilpotent_of_mulEquiv → 𝓍,fg_iff → 𝓗,fg_of_surjective → 𝓱,nilpotencyClass → 𝔙,nilpotent_of_surjective → Ę,nilpotencyClass_zero_iff_subsingleton → ę,nilpotencyClass_quotient_center → Ě,isSolvable_of_comm → ě,fg_iff_subgroup_fg → Ĝ
open List renaming length_cons → 𝒻,prod_cons → 𝓁,mem_cons → 𝓅,length_append → 𝔫,prod_append → 𝔲,mem_append → 𝔵,ofFn → 𝕔,prod_nil → Ĥ,ofFn_injective → ĥ,mem_map → Ħ,mem_cons_of_mem → ħ,length_eq_zero_iff → Ĩ,cons → ĩ
open Matrix renaming toLinAlgEquiv' → 𝒿,charpoly_map → 𝓷,charpoly_natDegree_eq_dim → 𝓾,star_eq_conjTranspose → 𝔅,charpoly_toLin' → 𝔏,map_injective → 𝔘,det → 𝔟,of → 𝔩,det_apply → 𝔪,vecMul_diagonal → 𝕸,transpose_apply → 𝕹,trace_eq_sum_roots_charpoly → 𝕺,scalar_apply → 𝕻,scalar → 𝕼,one_apply → 𝕽,of_apply → 𝕾,mul_apply → 𝕿,mulVec_injective_iff_isUnit → 𝖀,mulVec → 𝖁,mem_spectrum_of_isRoot_charpoly → 𝖂,map_one → 𝖃,map_mul → 𝖄,ext_iff_trace_mul_right → 𝖅,det_transpose → 𝖆,det_of_isUpperTriangular → 𝖇,det_eq_prod_roots_charpoly → 𝖈,det_apply' → 𝖉,conjTranspose_eq_transpose_of_trivial → 𝖊,conjTranspose_apply → 𝖋,charpoly_of_isUpperTriangular → 𝖌,charpoly → 𝖍,charmatrix → 𝖎
open Matrix.GeneralLinearGroup renaming det → 𝒰,toLin' → 𝓦,map → 𝓪,toLin → 𝔔
open Multiset renaming induction_on → 𝓘,prod_cons → 𝓣,map_cons → 𝓨,mem_map → 𝓻,bind_singleton → 𝔉,card_cons → 𝔗,sum_cons → 𝕧,mem_cons_self → 𝕨,map → 𝕩,count_eq_zero → 𝕪,cons_erase → 𝕫,card_pos_iff_exists_mem → 𝕬
open MvPolynomial renaming aeval → 𝔎,cardinalMk_le_max_lift → 𝕒
open Nat renaming mul_le_mul_left → 𝒷,pow_le_pow_left → 𝒾,mul_le_mul → 𝓏,add_comm → 𝓑,add_assoc → 𝓒,cast_nonneg → 𝓓,one_le_pow → 𝓙,cast_add_one → 𝓛,mul_ne_zero → 𝓴,mul_pos → 𝓹,mul_succ → 𝔚,le_succ → 𝔣,cast_le → 𝔤,mul_le_mul_right → 𝔥,add_left_comm → 𝔱,card → 𝕀,cast_ofNat → 𝕂,find_spec → 𝕆,find_min' → 𝕊,cast_mul → 𝕌,card_fun → 𝕍,le_ceil → 𝕐
open Polynomial renaming mem_roots' → 𝓭,lifts_iff_coeff_lifts → 𝓸,X_sub_C_ne_zero → 𝔃,roots_X_sub_C → 𝔄,roots_prod → 𝔈,splits_iff_card_roots → 𝕖,rootSet_def → 𝕗,mem_roots → 𝕘,map_map → 𝕙,lifts_and_natDegree_eq_and_monic → 𝕚,lifts → 𝕛,isIntegral_coeff_of_dvd → 𝕜,eval_map → 𝕝,eq_C_of_natDegree_eq_zero → 𝕞,degree_ne_of_natDegree_ne → 𝕟,count_roots → 𝕠,coeff_map → 𝕡,aroots_def → 𝕢,aeval_map_algebraMap → 𝕣,aeval → 𝕤,X → 𝕥,C → 𝕦
open Real renaming log → 𝓀,exp → 𝓰,log_le_log → 𝓳,log_pow → 𝔀,exp_log → 𝔖,exp_le_exp → 𝔴,log_mul → 𝕃,exp_add → 𝕄,sqrt → 𝕓,sqrt_nonneg → ĝ,sq_sqrt → Ğ,one_lt_exp_iff → ğ,norm_eq_abs → Ġ,le_sqrt_of_sq_le → ġ,exp_pos → Ģ,exp_nat_mul → ģ
open Set renaming ncard_le_ncard → 𝒱,range → 𝒸,ncard_eq_toFinset_card → 𝓃,finite_singleton → 𝓐,finite_range → 𝓚,mem_image_of_mem → 𝓠,ncard_range_of_injective → 𝓥,mem_insert → 𝓫,disjoint_left → 𝓬,ncard_le_ncard_of_injOn → 𝔍,ncard_pos → 𝔑,singleton_subset_iff → 𝔒,ncard_image_le → 𝔮,mem_range_self → 𝔯,mem_ofPred_eq → 𝔰,union_subset → 𝔳,univ → 𝔾,ncard_prod → 𝕁
open Set.Finite renaming induction_on → 𝔇,mem_toFinset → 𝕕
open Set.powersetCard renaming ofFinEmbEquiv → 𝓂,mem_range_ofFinEmbEquiv_symm_iff_mem → 𝓖,exists_mem_notMem_iff_ne → 𝔸
open GromovPolynomialGrowth

universe u
variable {G : Type u} [Group G]

/-- A finite set of group elements has a uniform word-length bound. -/
theorem exists_radius {S : Set G} (hS : Subgroup.closure S = ⊤)
    {T : Set G} (hT : T.Finite) : ∃ k > 0, T ⊆ CayleyBall S k := by
  classical
  induction T, hT using 𝔇                       with
  | empty => exact ⟨1, by decide, Set.empty_subset _⟩
  | @insert a T _ _ ih =>
    obtain ⟨k, hk, h⟩ := ih
    obtain ⟨j, hj⟩ := exists_cayleyBall_mem_of_closure_eq_top hS a
    exact ⟨max k j, hk.trans_le (le_max_left ..), Set.insert_subset
      (cayleyBall_monotone S (le_max_right ..) hj)
      (h.trans (cayleyBall_monotone S (le_max_left ..)))⟩

private theorem word_bound {S : Set G} {k : ℕ} (l : List G)
    (h : ∀ a ∈ l, a ∈ CayleyBall S k) : l.prod ∈ CayleyBall S (k * l.length) := by
  induction l with
  | nil => simpa using one_mem_cayleyBall S 0
  | cons a l ih =>
    simpa [𝔚           , 𝓑           ] using
      cayleyBall_mul S (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem compare_balls {S T : Set G} {k : ℕ} (h : T ⊆ CayleyBall S k) (n : ℕ) :
    CayleyBall T n ⊆ CayleyBall S (k * n) := by
  rintro _ ⟨l, hl, ha, rfl⟩
  apply cayleyBall_monotone S (𝒷                   k hl)
  apply word_bound
  intro a hla
  rcases ha a hla with h' | h'
  · exact h h'
  · simpa using cayleyBall_inv S (h h')

/-- A common exponent, with the constant allowed to depend on the finite alphabet. -/
def GrowthAtMost (A : Type*) [Group A] (d : ℕ) : Prop :=
  ∀ T : Set A, T.Finite → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    (GrowthFunction T n : ℝ) ≤ C * (n : ℝ)^d

theorem exists_growth_degree (h : HasPolynomialGrowth G) : ∃ d, GrowthAtMost G d := by
  obtain ⟨S, hS, hgen, C, d, hC, hb⟩ := h
  refine ⟨d, fun T hT => ?_⟩
  obtain ⟨k, hk, h⟩ := exists_radius hgen hT
  refine ⟨C * (k : ℝ)^d, by positivity, fun n hn => ?_⟩
  have hcard : GrowthFunction T n ≤ GrowthFunction S (k*n) :=
    𝒱                  (compare_balls h n) (cayleyBall_finite hS _)
  calc
    (GrowthFunction T n : ℝ) ≤ GrowthFunction S (k*n) := by exact_mod_cast hcard
    _ ≤ _ := (hb _ (𝓹           hk hn)).trans_eq (by push_cast; ring)


theorem finite_case [Finite G] : HasPolynomialGrowth G ∧ 𝒞                          G := by
  refine ⟨⟨𝔾       , Set.finite_univ, by simp, (𝕀        G + 1 : ℝ), 0, by positivity, ?_⟩,
    ⟨⊥, inferInstance, inferInstance⟩⟩
  intro n _
  simpa only [pow_zero, mul_one] using
    (show (GrowthFunction (𝔾        : Set G) n : ℝ) ≤ 𝕀        G + 1 by
      exact_mod_cast ((Set.ncard_le_card (CayleyBall (𝔾        : Set G) n)).trans (𝔣           _)))

open scoped commutatorElement

private def delta {G : Type*} [Group G] (y u : G) : G := ⁅u⁻¹, y⁻¹⁆

private lemma mul_delta {G : Type*} [Group G] (y u : G) :
    y⁻¹ * u * y = u * delta y u := by
  unfold delta
  rw [commutatorElement_def]
  group

private lemma delta_mem_upperCentralSeries {G : Type*} [Group G] {k : ℕ} {y u : G}
    (hu : u ∈ Subgroup.upperCentralSeries G (k + 1)) :
    delta y u ∈ Subgroup.upperCentralSeries G k :=
  Subgroup.mem_upperCentralSeries_succ_iff.mp (inv_mem hu) y⁻¹

private lemma conj_succ_eq {G : Type*} [Group G] (y u : G) (t : ℕ) :
    (y⁻¹) ^ (t + 1) * u * y ^ (t + 1) =
      ((y⁻¹) ^ t * u * y ^ t) * ((y⁻¹) ^ t * delta y u * y ^ t) := by
  have hip : (y⁻¹) ^ t = (y ^ t)⁻¹ := by simp
  rw [pow_succ (y⁻¹) t, pow_succ' y t, hip]
  calc (y ^ t)⁻¹ * y⁻¹ * u * (y * y ^ t)
      = (y ^ t)⁻¹ * (y⁻¹ * u * y) * y ^ t := by group
    _ = (y ^ t)⁻¹ * (u * delta y u) * y ^ t := by rw [mul_delta y u]
    _ = ((y ^ t)⁻¹ * u * y ^ t) * ((y ^ t)⁻¹ * delta y u * y ^ t) := by group

private lemma conj_pow_word {G : Type*} [Group G] [DecidableEq G] (y : G) :
    ∀ (k : ℕ) (U : Finset G),
      (∀ u ∈ U, u ∈ Subgroup.upperCentralSeries G k) →
      ∃ W : Finset G,
        (∀ w ∈ W, w ∈ Subgroup.upperCentralSeries G (k - 1)) ∧
        ∀ u ∈ U, ∀ t : ℕ,
          ∃ l : List G,
            l.length ≤ t * (t + 1) ^ k ∧
            (∀ x ∈ l, x ∈ W) ∧
            (y⁻¹) ^ t * u * y ^ t = u * l.prod := by
  intro k
  induction k with
  | zero =>
    intro U hU
    refine ⟨∅, by simp, ?_⟩
    intro u hu t
    have hu0 : u ∈ Subgroup.upperCentralSeries G 0 := hU u hu
    rw [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hu0
    subst hu0
    refine ⟨[], by simp, by simp, ?_⟩
    have hip : (y⁻¹) ^ t = (y ^ t)⁻¹ := by simp
    rw [Ĥ            , hip]
    group
  | succ k ih =>
    intro U hU
    let U₁ : Finset G := U.image (delta y)
    have hU₁ : ∀ w ∈ U₁, w ∈ Subgroup.upperCentralSeries G k := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := 𝒦.mp                hw
      exact delta_mem_upperCentralSeries (hU u hu)
    obtain ⟨W₁, hW₁_mem, hW₁_conj⟩ := ih U₁ hU₁
    let W : Finset G := U₁ ∪ W₁
    have hW_mem : ∀ w ∈ W, w ∈ Subgroup.upperCentralSeries G k := by
      intro w hw
      rcases 𝓇.mp                hw with hw1 | hw2
      · exact hU₁ w hw1
      · exact Subgroup.upperCentralSeries_mono G (Nat.sub_le k 1) (hW₁_mem w hw2)
    refine ⟨W, hW_mem, ?_⟩
    intro u hu t
    induction t with
    | zero =>
      exact ⟨[], by simp, by simp, by simp⟩
    | succ t iht =>
      obtain ⟨l₁, hl₁_len, hl₁_mem, hl₁_prod⟩ := iht
      have hdu_mem : delta y u ∈ U₁ := 𝓯                       (delta y) hu
      obtain ⟨l₂, hl₂_len, hl₂_mem, hl₂_prod⟩ := hW₁_conj (delta y u) hdu_mem t
      refine ⟨l₁ ++ (delta y u :: l₂), ?_, ?_, ?_⟩
      · rw [𝔫                 , 𝒻               ]
        have h1_le : 1 ≤ (t + 1) ^ k := 𝓙              k (t + 1) (by omega)
        have hstep1 : l₁.length + (l₂.length + 1) ≤
            t * (t + 1) ^ (k + 1) + (t + 1) * (t + 1) ^ k := by
          have hexp1 : (t + 1) * (t + 1) ^ k = t * (t + 1) ^ k + 1 * (t + 1) ^ k := by ring
          omega
        have hstep2 : t * (t + 1) ^ (k + 1) + (t + 1) * (t + 1) ^ k =
            (t + 1) * (t + 1) ^ (k + 1) := by ring
        have hstep3 : (t + 1) * (t + 1) ^ (k + 1) ≤ (t + 1) * (t + 1 + 1) ^ (k + 1) :=
          𝒷                   (t + 1) (𝒾                   (by omega) (k + 1))
        omega
      · intro x hx
        rcases 𝔵.mp               hx with hx1 | hx2
        · exact hl₁_mem x hx1
        · rcases 𝓅.mp             hx2 with rfl | hx3
          · exact 𝒽                     W₁ hdu_mem
          · exact 𝒳                      U₁ (hl₂_mem x hx3)
      · rw [conj_succ_eq y u t, hl₁_prod, hl₂_prod, 𝔲               , 𝓁             ]
        group

private lemma pull_letter_front {G : Type*} [Group G] {y : G} {U₀ B : Finset G} {K : ℕ}
    (hcomm : ∀ z ∈ U₀, ∀ t : ℕ,
      ∃ wz : List G, wz.length ≤ (t + 1) ^ K ∧ (∀ x ∈ wz, x ∈ B) ∧ z * y ^ t = y ^ t * wz.prod) :
    ∀ l : List G, (∀ x ∈ l, x = y ∨ x ∈ U₀) →
      ∃ (t : ℕ) (w : List G),
        t ≤ l.length ∧
        w.length ≤ l.length * (l.length + 1) ^ K ∧
        (∀ x ∈ w, x ∈ B) ∧
        l.prod = y ^ t * w.prod := by
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨0, [], le_rfl, by simp, by simp, by simp⟩
  | cons a l' ih =>
    intro hl
    obtain ⟨t, w', ht_le, hw'_len, hw'_mem, hw'_prod⟩ :=
      ih (fun x hx => hl x (𝓅.mpr             (Or.inr hx)))
    rcases hl a (𝓅.mpr             (Or.inl rfl)) with rfl | haU
    · refine ⟨t + 1, w', ?_, ?_, hw'_mem, ?_⟩
      · simp only [𝒻               ]
        omega
      · simp only [𝒻               ]
        calc w'.length
            ≤ l'.length * (l'.length + 1) ^ K := hw'_len
          _ ≤ (l'.length + 1) * (l'.length + 1 + 1) ^ K :=
              𝓏              (by omega) (𝒾                   (by omega) K)
      · rw [𝓁             , hw'_prod, ← mul_assoc, ← pow_succ' a t]
    · obtain ⟨wa, hwa_len, hwa_mem, hwa_prod⟩ := hcomm a haU t
      refine ⟨t, wa ++ w', ?_, ?_, ?_, ?_⟩
      · simp only [𝒻               ]
        omega
      · simp only [𝒻               , 𝔫                 ]
        have hwa_le : wa.length ≤ (l'.length + 1 + 1) ^ K :=
          hwa_len.trans (𝒾                   (by omega) K)
        have hw'_le : w'.length ≤ l'.length * (l'.length + 1 + 1) ^ K :=
          hw'_len.trans (𝒷                   l'.length (𝒾                   (by omega) K))
        have hsum_eq : (l'.length + 1 + 1) ^ K + l'.length * (l'.length + 1 + 1) ^ K =
            (l'.length + 1) * (l'.length + 1 + 1) ^ K := by ring
        omega
      · intro x hx
        rcases 𝔵.mp               hx with hx1 | hx2
        · exact hwa_mem x hx1
        · exact hw'_mem x hx2
      · rw [𝓁             , hw'_prod, ← mul_assoc, hwa_prod, mul_assoc, 𝔲               ]

private def wordBall {G : Type*} [Group G] [DecidableEq G] (A : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n + 1 => wordBall A n ∪ (A ×ˢ wordBall A n).image (fun p => p.1 * p.2)

private lemma one_mem_wordBall {G : Type*} [Group G] [DecidableEq G] (A : Finset G) :
    ∀ n : ℕ, (1 : G) ∈ wordBall A n
  | 0 => 𝓩                         1
  | n + 1 => 𝒽                     _ (one_mem_wordBall A n)

private lemma mem_wordBall_iff {G : Type*} [Group G] [DecidableEq G] (A : Finset G) :
    ∀ (n : ℕ) (g : G),
      g ∈ wordBall A n ↔ ∃ l : List G, l.length ≤ n ∧ (∀ x ∈ l, x ∈ A) ∧ l.prod = g := by
  intro n
  induction n with
  | zero =>
    intro g
    constructor
    · intro hg
      rw [wordBall, 𝖟                   ] at hg
      exact ⟨[], le_rfl, by simp, hg.symm⟩
    · rintro ⟨l, hl_len, _, rfl⟩
      cases l with
      | nil => exact 𝓩                         1
      | cons _ _ => simp at hl_len
  | succ n ih =>
    intro g
    constructor
    · intro hg
      rw [wordBall] at hg
      rcases 𝓇.mp                hg with hg1 | hg2
      · obtain ⟨l, hl_len, hl_mem, hl_prod⟩ := (ih g).mp hg1
        exact ⟨l, Nat.le_succ_of_le hl_len, hl_mem, hl_prod⟩
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := 𝒦.mp                hg2
        obtain ⟨ha, hb⟩ := 𝓺.mp                  hab
        obtain ⟨l, hl_len, hl_mem, rfl⟩ := (ih b).mp hb
        refine ⟨a :: l, Nat.succ_le_succ hl_len, ?_, 𝓁             ⟩
        intro x hx
        rcases 𝓅.mp             hx with rfl | hxl
        · exact ha
        · exact hl_mem x hxl
    · rintro ⟨l, hl_len, hl_mem, rfl⟩
      cases l with
      | nil =>
        simpa using one_mem_wordBall A (n + 1)
      | cons a l' =>
        rw [wordBall]
        apply 𝒳                     
        apply 𝒦.mpr               
        refine ⟨(a, l'.prod), 𝓺.mpr                  ⟨hl_mem a (𝓅.mpr             (Or.inl rfl)), ?_⟩,
          𝓁.symm             ⟩
        apply (ih l'.prod).mpr
        refine ⟨l', ?_, fun x hx => hl_mem x (𝓅.mpr             (Or.inr hx)), rfl⟩
        simp only [𝒻               ] at hl_len
        omega

private lemma list_prod_eq_one {G : Type*} [Group G] :
    ∀ l : List G, (∀ x ∈ l, x = (1 : G)) → l.prod = 1
  | [], _ => rfl
  | a :: l, hl => by
    rw [𝓁             , hl a (𝓅.mpr             (Or.inl rfl)),
      list_prod_eq_one l (fun x hx => hl x (𝓅.mpr             (Or.inr hx))), mul_one]

private lemma wordBall_poly_upperCentralSeries {G : Type*} [Group G] [DecidableEq G] :
    ∀ (r : ℕ) (T : Finset G),
      (∀ x ∈ T, x ∈ Subgroup.upperCentralSeries G r) →
      ∃ C d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (wordBall T n).card ≤ C * n ^ d := by
  intro r
  induction r with
  | zero =>
    intro T hT
    refine ⟨1, 0, le_rfl, ?_⟩
    intro n _
    have hsub : wordBall T n ⊆ {1} := by
      intro g hg
      obtain ⟨l, _, hl_mem, rfl⟩ := (mem_wordBall_iff T n g).mp hg
      have hl1 : ∀ x ∈ l, x = (1 : G) := by
        intro x hx
        have hx0 := hT x (hl_mem x hx)
        rwa [Subgroup.upperCentralSeries_zero, Subgroup.mem_bot] at hx0
      rw [list_prod_eq_one l hl1]
      exact 𝓩                         1
    calc (wordBall T n).card
        ≤ ({1} : Finset G).card := 𝓢                   hsub
      _ = 1 * n ^ 0 := by simp
  | succ r ih_r =>
    have h_inner : ∀ s : Finset G,
        (∀ x ∈ s, x ∈ Subgroup.upperCentralSeries G (r + 1)) →
        ∀ V : Finset G, (∀ v ∈ V, v ∈ Subgroup.upperCentralSeries G r) →
        ∃ C d : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (wordBall (s ∪ V) n).card ≤ C * n ^ d := by
      intro s
      induction s using ą                   with
      | empty =>
        intro _ V hV
        simpa using ih_r V hV
      | insert y s' _ ih_s =>
        intro hs V hV
        have hs' : ∀ x ∈ s', x ∈ Subgroup.upperCentralSeries G (r + 1) :=
          fun x hx => hs x (Ā                        hx)
        let U₀ : Finset G := s' ∪ V
        have hU₀ : ∀ z ∈ U₀, z ∈ Subgroup.upperCentralSeries G (r + 1) := by
          intro z hz
          rcases 𝓇.mp                hz with hzs | hzv
          · exact hs' z hzs
          · exact Subgroup.upperCentralSeries_mono G (𝔣           r) (hV z hzv)
        obtain ⟨W, hW_mem, hW_conj⟩ := conj_pow_word y (r + 1) U₀ hU₀
        let V' : Finset G := V ∪ W
        have hV' : ∀ v ∈ V', v ∈ Subgroup.upperCentralSeries G r := by
          intro v hv
          rcases 𝓇.mp                hv with hvv | hvw
          · exact hV v hvv
          · exact hW_mem v hvw
        obtain ⟨C', d', hC'1, hBound'⟩ := ih_s hs' V' hV'
        let B : Finset G := s' ∪ V'
        let K : ℕ := r + 2
        have hcomm : ∀ z ∈ U₀, ∀ t : ℕ,
            ∃ wz : List G, wz.length ≤ (t + 1) ^ K ∧ (∀ x ∈ wz, x ∈ B) ∧
              z * y ^ t = y ^ t * wz.prod := by
          intro z hz t
          obtain ⟨lz, hlz_len, hlz_mem, hlz_prod⟩ := hW_conj z hz t
          refine ⟨z :: lz, ?_, ?_, ?_⟩
          · simp only [𝒻               ]
            have h1_le : 1 ≤ (t + 1) ^ (r + 1) := 𝓙              (r + 1) (t + 1) (by omega)
            have hexp : (t + 1) ^ K = t * (t + 1) ^ (r + 1) + 1 * (t + 1) ^ (r + 1) := by
              dsimp [K]
              ring
            omega
          · intro x hx
            rcases 𝓅.mp             hx with rfl | hxl
            · rcases 𝓇.mp                hz with hzs | hzv
              · exact 𝒽                     V' hzs
              · exact 𝒳                      s' (𝒽                     W hzv)
            · exact 𝒳                      s' (𝒳                      V (hlz_mem x hxl))
          · rw [𝓁             , ← hlz_prod]
            have hip : (y⁻¹) ^ t = (y ^ t)⁻¹ := by simp
            rw [hip]
            group
        let C : ℕ := 2 * C' * (2 ^ K) ^ d'
        let d : ℕ := (K + 1) * d' + 1
        have hC1 : 1 ≤ C := by
          dsimp [C]
          have hpow1 : 1 ≤ (2 ^ K) ^ d' :=
            𝓙              d' (2 ^ K) (𝓙              K 2 (by omega))
          exact 𝓹           (by omega) hpow1
        refine ⟨C, d, hC1, ?_⟩
        intro n hn
        let R_n : ℕ := 2 ^ K * n ^ (K + 1)
        have hRn1 : 1 ≤ R_n :=
          𝓹           (𝓙              K 2 (by omega)) (𝓙              (K + 1) n hn)
        have hsub : wordBall (insert y s' ∪ V) n ⊆
            (𝓉            (n + 1) ×ˢ wordBall B R_n).image (fun p => y ^ p.1 * p.2) := by
          intro g hg
          obtain ⟨l, hl_len, hl_mem, rfl⟩ := (mem_wordBall_iff _ n g).mp hg
          have hl_split : ∀ x ∈ l, x = y ∨ x ∈ U₀ := by
            intro x hx
            rcases 𝓇.mp                (hl_mem x hx) with hxs | hxv
            · rcases 𝔨.mp                 hxs with rfl | hxs'
              · exact Or.inl rfl
              · exact Or.inr (𝒽                     V hxs')
            · exact Or.inr (𝒳                      s' hxv)
          obtain ⟨t, w, ht_le, hw_len, hw_mem, hw_prod⟩ := pull_letter_front hcomm l hl_split
          rw [hw_prod]
          apply 𝒦.mpr               
          refine ⟨(t, w.prod), 𝓺.mpr                  ⟨𝔭.mpr                (by omega), ?_⟩, rfl⟩
          apply (mem_wordBall_iff B R_n w.prod).mpr
          refine ⟨w, ?_, hw_mem, rfl⟩
          have hw_le_n : w.length ≤ n * (n + 1) ^ K :=
            hw_len.trans (𝓏              hl_len (𝒾                   (by omega) K))
          have hn1_le : (n + 1) ^ K ≤ (2 * n) ^ K :=
            𝒾                   (by omega) K
          have h2n_eq : n * (2 * n) ^ K = R_n := by
            dsimp [R_n]
            rw [mul_pow 2 n K]
            ring
          exact hw_le_n.trans ((𝒷                   n hn1_le).trans h2n_eq.le)
        calc (wordBall (insert y s' ∪ V) n).card
            ≤ ((𝓉            (n + 1) ×ˢ wordBall B R_n).image (fun p => y ^ p.1 * p.2)).card :=
              𝓢                   hsub
          _ ≤ (𝓉            (n + 1) ×ˢ wordBall B R_n).card := ď                   
          _ = (n + 1) * (wordBall B R_n).card := by
              rw [č                  , Č                ]
          _ ≤ (2 * n) * (C' * R_n ^ d') :=
              𝓏              (by omega) (hBound' R_n hRn1)
          _ = C * n ^ d := by
              dsimp [C, d, R_n]
              rw [mul_pow (2 ^ K) (n ^ (K + 1)) d', ← pow_mul n (K + 1) d',
                pow_succ n ((K + 1) * d')]
              ring
    intro T hT
    simpa using h_inner T hT ∅ (by simp)

theorem polynomial_of_nilpotent (G : Type*) [Group G] [hfg : 𝒢        G]
    (hnil : 𝒩                 G) : HasPolynomialGrowth G := by
  classical
  obtain ⟨S, hS_cl, hS_fin⟩ := 𝓗.mp            hfg
  obtain ⟨c, hc_top⟩ := hnil.nilpotent'
  let S_fin : Finset G := hS_fin.toFinset
  let A₀ : Finset G := S_fin ∪ S_fin.image (·⁻¹)
  have hA₀_mem : ∀ x ∈ A₀, x ∈ Subgroup.upperCentralSeries G c := by
    intro x _
    rw [hc_top]
    exact Subgroup.mem_top x
  obtain ⟨C, d, hC1, hCard⟩ := wordBall_poly_upperCentralSeries c A₀ hA₀_mem
  have hC_pos : 0 < C := by omega
  refine ⟨S, hS_fin, hS_cl, (C : ℝ), d, by exact_mod_cast hC_pos, ?_⟩
  intro n hn
  have hsub : GromovPolynomialGrowth.CayleyBall S n ⊆ (wordBall A₀ n : Set G) := by
    intro g hg
    obtain ⟨l, hl_len, hl_S, rfl⟩ := hg
    rw [Ă             , mem_wordBall_iff]
    refine ⟨l, hl_len, ?_, rfl⟩
    intro x hx
    rcases hl_S x hx with hxS | hxinvS
    · exact 𝒽                     _ (hS_fin.mem_toFinset.mpr hxS)
    · apply 𝒳                     
      exact 𝒦.mpr                ⟨x⁻¹, hS_fin.mem_toFinset.mpr hxinvS, inv_inv x⟩
  have hncard : GromovPolynomialGrowth.GrowthFunction S n ≤ C * n ^ d := by
    calc GromovPolynomialGrowth.GrowthFunction S n
        = (GromovPolynomialGrowth.CayleyBall S n).ncard := rfl
      _ ≤ (wordBall A₀ n : Set G).ncard :=
          𝒱                  hsub (wordBall A₀ n).finite_toSet
      _ = (wordBall A₀ n).card := Set.ncard_coe_finset (wordBall A₀ n)
      _ ≤ C * n ^ d := hCard n (by omega)
  exact_mod_cast hncard



theorem ball_map {A B : Type*} [Group A] [Group B] (f : A →* B)
    {T : Set A} {S : Set B} (hf : ∀ t ∈ T, f t ∈ S) {n : ℕ} {b : A}
    (hb : b ∈ CayleyBall T n) : f b ∈ CayleyBall S n := by
  obtain ⟨l, hl, hs, rfl⟩ := hb
  refine ⟨l.map f, by simpa using hl, ?_, (map_list_prod f l).symm⟩
  intro a ha
  obtain ⟨b, hb, rfl⟩ := Ħ.mp            ha
  rcases hs b hb with h | h
  · exact Or.inl (hf _ h)
  · exact Or.inr (by simpa using hf _ h)

theorem subgroup_degree (H : Subgroup G) {d : ℕ} (h : GrowthAtMost G d) :
    GrowthAtMost H d := by
  intro T hT
  obtain ⟨C, hC, hb⟩ := h _ (hT.image H.subtype)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hh : GrowthFunction T n ≤ GrowthFunction (H.subtype '' T) n :=
    𝔍                           H.subtype
      (fun _ ha => ball_map _ (fun a ha => 𝓠                    H.subtype ha) ha)
      Subtype.val_injective.injOn (cayleyBall_finite (hT.image _) n)
  exact (𝔤.mpr           hh).trans (hb n hn)


theorem finite_of_degree_zero [𝒢        G] (h : GrowthAtMost G 0) : Finite G := by
  by_contra! hinf
  obtain ⟨S, hgen, hS⟩ := 𝓗.mp            (inferInstance : 𝒢        G)
  obtain ⟨C, _, hb⟩ := h S hS
  obtain ⟨n, hn, hgt⟩ := ė                                
    (tendsto_atTop_growthFunction_of_infinite hS hgen) 1 ⌈C⌉₊
  have hle : (GrowthFunction S n : ℝ) ≤ C := by simpa using hb n (by omega)
  exact (not_lt_of_ge (hle.trans (𝕐           C))) (by exact_mod_cast hgt)

theorem virtually_nilpotent_over_finite_index (H : Subgroup G) [H.FiniteIndex]
    (h : 𝒞                          H) : 𝒞                          G := by
  obtain ⟨N, hN, hi⟩ := h
  refine ⟨N.map H.subtype, 𝓍                          
    (N.equivMapOfInjective H.subtype H.subtype_injective), ⟨?_⟩⟩
  rw [Subgroup.index_map_subtype]
  exact 𝓴               hi.index_ne_zero H.index_ne_zero_of_finite


theorem lift_ball {A : Type*} [Group A] (f : G →* A) (S : Set G) (n : ℕ) :
    CayleyBall (f '' S) n ⊆ f '' CayleyBall S n := by
  have liftWord (l : List A) (hl : ∀ a ∈ l, a ∈ f '' S ∨ a⁻¹ ∈ f '' S) :
      ∃ b ∈ CayleyBall S l.length, f b = l.prod := by
    induction l with
    | nil => exact ⟨1, one_mem_cayleyBall .., by simp⟩
    | cons a l ih =>
      obtain ⟨b, hB, hb⟩ := ih (fun c hc => hl c (by simp [hc]))
      have hletter : ∃ x ∈ CayleyBall S 1, f x = a := by
        rcases hl a (by simp) with ⟨x,hx,hxa⟩ | ⟨x,hx,hxa⟩
        · exact ⟨x, mem_cayleyBall_one_of_mem hx, hxa⟩
        · exact ⟨x⁻¹, cayleyBall_inv S (mem_cayleyBall_one_of_mem hx), by simp [hxa]⟩
      obtain ⟨x, hx, hxa⟩ := hletter
      exact ⟨x*b, by simpa [𝓑           ] using cayleyBall_mul S hx hB, by simp [hxa, hb]⟩
  rintro _ ⟨l, hl, ha, rfl⟩
  obtain ⟨b, hB, he⟩ := liftWord l ha
  exact ⟨b, cayleyBall_monotone S hl hB, he⟩


/-- Killing an element of infinite order lowers the polynomial growth exponent.
Each short word downstairs has at least n+1 distinct lifts of length at most 2n. -/
theorem quotient_degree_drop {B : Type*} [Group B] (f : G →* B) (hf : 𝒜                   f)
    (z : G) (hz : f z = 1) (hinf : ¬ IsOfFinOrder z) {d : ℕ}
    (h : GrowthAtMost G (d+1)) : GrowthAtMost B d := by
  classical
  intro T hT
  let S := insert z (𝕮                hf '' T)
  have hS : S.Finite := (hT.image _).insert _
  have him : T ⊆ f '' S := by
    intro x hx
    exact ⟨_, Or.inr (𝓠                    _ hx), 𝕭                   hf x⟩
  obtain ⟨C, hC, hb⟩ := h S hS
  refine ⟨C * (2:ℝ)^(d+1), by positivity, fun n hn => ?_⟩
  have hlift (x : CayleyBall T n) : ∃ y ∈ CayleyBall S n, f y = x := by
    apply lift_ball f S n
    exact ball_map (MonoidHom.id B) (fun a ha => him ha) x.2
  choose lift hball hval using hlift
  let pack (p : Fin (n+1) × CayleyBall T n) : G := z^(p.1 : ℕ) * lift p.2
  have hp : 𝒥                  pack := by
    rintro ⟨i,x⟩ ⟨j,y⟩ he
    have hx : x = y := Subtype.ext (by simpa [pack, hz, hval] using congrArg f he)
    subst y
    exact Prod.ext (Fin.ext (injective_pow_iff_not_isOfFinOrder.mpr hinf (mul_right_cancel he))) rfl
  have hzB (i : ℕ) : z^i ∈ CayleyBall S i := by
    induction i with
    | zero => simpa using one_mem_cayleyBall S 0
    | succ i ih => simpa [pow_succ] using cayleyBall_mul S ih
                     (mem_cayleyBall_one_of_mem (𝓫              z _))
  have hmap : 𝒸         pack ⊆ CayleyBall S (2*n) := by
    rintro _ ⟨⟨i,x⟩,rfl⟩
    apply cayleyBall_monotone S (show (i:ℕ)+n ≤ 2*n by omega)
    exact cayleyBall_mul S (hzB _) (hball x)
  have hc := 𝒱                  hmap (cayleyBall_finite hS _)
  have hbound : (n+1) * GrowthFunction T n ≤ GrowthFunction S (2*n) := by
    simpa [𝓥                            hp, Nat.card_prod, Nat.card_coe_set_eq, GrowthFunction] using hc
  have hh := (show ((n:ℝ)+1) * GrowthFunction T n ≤ GrowthFunction S (2*n) by
    exact_mod_cast hbound).trans (hb _ (by omega))
  push_cast at hh
  rw [mul_pow, pow_succ (n:ℝ)] at hh
  apply (mul_le_mul_iff_of_pos_right (show (0:ℝ) < n by exact_mod_cast hn)).mp
  nlinarith [show (0:ℝ) ≤ GrowthFunction T n by positivity]


/-- An infinite finitely generated abelian image already supplies an integer quotient. -/
theorem integer_quotient_of_abelian_image {A : Type*} [CommGroup A] [𝒢        G]
    (f : G →* A) (hi : Infinite f.range) : ∃ q : G →* Multiplicative ℤ, 𝒜                   q := by
  have : 𝒢        f.range := 𝓱                      f.rangeRestrict_surjective
  obtain ⟨ι, J, _, _, p, hp, e, ⟨b⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod f.range
  have ⟨j⟩ : Nonempty J := by
    by_contra! hJ
    let (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
    have : Finite f.range := 𝓆                   b b.injective
    exact not_finite f.range
  let proj : f.range →* Multiplicative ℤ := {
    toFun := fun x => (b x).1 j
    map_one' := by simp
    map_mul' := by intro x y; simp }
  have hproj : 𝒜                   proj := by
    intro z
    use b.symm (fun _ => z, 1)
    change (b (b.symm _)).1 j = z
    rw [b.apply_symm_apply]
  exact ⟨proj.comp f.rangeRestrict, hproj.comp f.rangeRestrict_surjective⟩


/-- A finite-index subgroup of a finitely generated group contains a finite-index
characteristic subgroup. Intersect the kernels of all actions on its coset space. -/
theorem characteristic_refinement [𝒢        G] (N : Subgroup G) [N.FiniteIndex] :
    ∃ C : Subgroup G, C.Characteristic ∧ C.FiniteIndex ∧ C ≤ N := by
  classical
  let P := Equiv.Perm (G ⧸ N)
  obtain ⟨S, hgen, hS⟩ := 𝓗.mp            (inferInstance : 𝒢        G)
  let := hS.to_subtype
  have : Finite (G →* P) := 𝓆                  
    (fun (f : G →* P) (s : S) => f s) (by
      intro f g h
      exact MonoidHom.eq_of_eqOn_dense hgen fun x hx => congrFun h ⟨x, hx⟩)
  let C : Subgroup G := ⨅ f : G →* P, f.ker
  refine ⟨C, Subgroup.characteristic_iff_le_comap.mpr ?_,
    Subgroup.finiteIndex_iInf (fun f => inferInstanceAs f.ker.FiniteIndex), ?_⟩
  · intro e x hx
    exact Subgroup.mem_iInf.mpr fun f => (Subgroup.mem_iInf.mp hx (f.comp e.toMonoidHom))
  · exact (iInf_le (fun f : G →* P => f.ker) (MulAction.toPermHom G (G ⧸ N))).trans
      (N.normalCore_eq_ker ▸ N.normalCore_le)

/-- Restricting a split extension to a characteristic subgroup of finite index in
the kernel preserves the quotient and gives a subgroup of finite index upstairs. -/
theorem restrict_split_extension {B : Type*} [Group B] (f : G →* B)
    (s : B →* G) (hs : ∀ b, f (s b) = b)
    (C : Subgroup f.ker) [C.Characteristic] [C.FiniteIndex] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ 𝒜                   (f.comp H.subtype) ∧
      Nonempty ((f.comp H.subtype).ker ≃* C) := by
  let D := C.map f.ker.subtype
  have hD : D ≤ f.ker := by rintro _ ⟨a, _, rfl⟩; exact a.2
  let H := D ⊔ s.range
  have hd : D ≤ H := le_sup_left
  have hsH (b : B) : s b ∈ H := (show s.range ≤ H from le_sup_right) ⟨b, rfl⟩
  have hDH : (f.comp H.subtype).ker = D.subgroupOf H := by
    ext x
    change f (x : G) = 1 ↔ (x : G) ∈ D
    refine ⟨fun hx => ?_, fun hx => hD hx⟩
    obtain ⟨y, hy, _, ⟨b, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp x.2
    have hy' : f y = 1 := hD hy
    have hb : b = 1 := by simpa [← he, hy', hs] using hx
    simpa [← he, hb] using hy
  refine ⟨H, @Subgroup.finiteIndex_of_finite_quotient G _ H (by
    apply ĕ                    (fun q : f.ker ⧸ C => (QuotientGroup.mk (q.out : G) : G ⧸ H))
    intro q
    induction q using Quotient.inductionOn with
    | _ x =>
      let k : f.ker := ⟨x * (s (f x))⁻¹, by simp [MonoidHom.mem_ker, hs]⟩
      refine ⟨QuotientGroup.mk k, QuotientGroup.eq.mpr ?_⟩
      let r : f.ker := (QuotientGroup.mk k : f.ker ⧸ C).out
      have hr : r⁻¹ * k ∈ C := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
      have hm := H.mul_mem (hd (show ((r : G)⁻¹ * k) ∈ D from ⟨_, hr, rfl⟩)) (hsH (f x))
      simpa [k, mul_assoc] using hm), fun b => ⟨⟨s b, hsH b⟩, hs b⟩, ?_⟩
  rw [hDH]
  exact ⟨(Subgroup.subgroupOfEquivOfLe hd).trans
    (C.equivMapOfInjective f.ker.subtype f.ker.subtype_injective).symm⟩


variable {B : Type*} [Group B]

/-- If conjugation has finite image on the kernel of a map to a nilpotent group,
its centralizer is a finite-index nilpotent subgroup. -/
theorem virtually_nilpotent_of_finite_conjugation [𝒩                 B] (f : G →* B)
    [Finite (MulAut.conjNormal (H := f.ker)).range] : 𝒞                          G := by
  let H := (MulAut.conjNormal (H := f.ker)).ker
  refine ⟨H, Subgroup.isNilpotent_of_ker_le_center (f.comp H.subtype) ?_, inferInstance⟩
  intro x hx
  apply Subgroup.mem_center_iff.mpr
  intro y
  have hy : MulAut.conjNormal (H := f.ker) (y : G) = 1 := y.property
  have he := DFunLike.congr_fun hy (⟨x, hx⟩ : f.ker)
  apply Subtype.ext
  apply mul_inv_eq_iff_eq_mul.mp
  exact congrArg Subtype.val he


theorem nilpotent_of_injective {A B : Type*} [Group A] [Group B] [𝒩                 B]
    (f : A →* B) (hf : 𝒥                  f) : 𝒩                 A :=
  𝓍                           (MonoidHom.ofInjective hf).symm

/-- Virtual nilpotence lifts through a central kernel. -/
theorem virtually_nilpotent_of_central_kernel (f : G →* B) (hf : 𝒜                   f)
    (hc : f.ker ≤ Subgroup.center G) (hv : 𝒞                          B) :
    𝒞                          G := by
  obtain ⟨N, hn, hi⟩ := hv
  let H := N.comap f
  refine ⟨H, Subgroup.isNilpotent_of_ker_le_center (f.subgroupComap N) ?_, ⟨?_⟩⟩
  · intro x hx
    have hfx : f (x : G) = 1 := congrArg Subtype.val hx
    exact Subgroup.mem_center_iff.mpr fun y => Subtype.ext (Subgroup.mem_center_iff.mp (hc hfx) y)
  · rw [show H = N.comap f from rfl, N.index_comap_of_surjective hf]
    exact hi.index_ne_zero


/-- In an infinite solvable group the derived series cannot consist entirely of
finite-index subgroups. At the first infinite index the abelian quotient is infinite. -/
theorem virtual_integer_quotient_of_solvable [𝒢        G] [Infinite G] [Group.IsSolvable G] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, 𝒜                   f := by
  by_contra hnone
  have hidx (n : ℕ) : (derivedSeries G n).FiniteIndex := by
    induction n with
    | zero => rw [derivedSeries_zero]; infer_instance
    | succ n ih =>
      let H := derivedSeries G n
      let p : H →* Abelianization H := Abelianization.of
      have : Finite p.range := by
        by_contra! hi
        exact hnone ⟨H, ih, integer_quotient_of_abelian_image p hi⟩
      have hc : (commutator H).FiniteIndex := by
        rw [← Abelianization.ker_of H]
        exact Subgroup.finiteIndex_ker p
      refine ⟨?_⟩
      rw [derivedSeries_succ, ← Subgroup.map_subtype_commutator, Subgroup.index_map_subtype]
      exact 𝓴               hc.index_ne_zero ih.index_ne_zero
  obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := G)
  have hbot := hn ▸ hidx n
  have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex (⊥ : Subgroup G)).mpr
    ⟨inferInstance, hbot⟩
  exact not_finite G

theorem virtual_integer_quotient_of_virtually_solvable [𝒢        G] [Infinite G]
    (V : Subgroup G) [V.FiniteIndex] [Group.IsSolvable V] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, 𝒜                   f := by
  have : Infinite V := by
    by_contra! hfin
    have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex V).mpr ⟨hfin, inferInstance⟩
    exact not_finite G
  obtain ⟨H, hi, p, hp⟩ := virtual_integer_quotient_of_solvable (G := V)
  let e := H.equivMapOfInjective V.subtype V.subtype_injective
  refine ⟨H.map V.subtype, ⟨?_⟩, p.comp e.symm.toMonoidHom, hp.comp e.symm.surjective⟩
  rw [Subgroup.index_map_subtype]
  exact 𝓴               hi.index_ne_zero V.index_ne_zero_of_finite


private theorem central_power [𝒢        G] (x : G)
    (hx : QuotientGroup.mk' (Subgroup.center G) x ∈ Subgroup.center (G ⧸ Subgroup.center G))
    (tors : ∀ a ∈ Subgroup.center G, IsOfFinOrder a) :
    ∃ n : ℕ, 0 < n ∧ x^n ∈ Subgroup.center G := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have each (s : G) : ∃ n : ℕ, 0 < n ∧ Commute s (x^n) := by
    let a := s*x*s⁻¹*x⁻¹
    have ha : a ∈ Subgroup.center G := by
      apply (QuotientGroup.eq_one_iff _).mp
      change π (s*x*s⁻¹*x⁻¹) = 1
      have hh : π s * π x = π x * π s := Subgroup.mem_center_iff.mp hx _
      simp only [map_mul, map_inv, hh]
      group
    obtain ⟨n, hn, he⟩ := (tors a ha).exists_pow_eq_one
    refine ⟨n, hn, mul_inv_eq_iff_eq_mul.mp ?_⟩
    have hc : Commute a x := (Subgroup.mem_center_iff.mp ha x).symm
    rw [← conj_pow, show s*x*s⁻¹ = a*x by simp [a, mul_assoc], hc.mul_pow, he, one_mul]
  have common (S : Set G) (hs : S.Finite) : ∃ n : ℕ, 0 < n ∧ ∀ s ∈ S, Commute s (x^n) := by
    induction S, hs using 𝔇                       with
    | empty => exact ⟨1, by decide, by simp⟩
    | @insert a S _ _ ih =>
      obtain ⟨n, hn, hh⟩ := ih
      obtain ⟨m, hm, ha⟩ := each a
      refine ⟨m*n, 𝓹           hm hn, ?_⟩
      rintro s (rfl | hs)
      · rw [pow_mul]; exact ha.pow_right _
      · rw [Nat.mul_comm, pow_mul]; exact (hh _ hs).pow_right _
  obtain ⟨S, hgen, hs⟩ := 𝓗.mp            (inferInstance : 𝒢        G)
  obtain ⟨n, hn, hall⟩ := common S hs
  have htop : ⊤ ≤ Subgroup.centralizer ({x^n} : Set G) := by
    rw [← hgen, Subgroup.closure_le]
    intro s hs
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hall s hs).eq
  refine ⟨n, hn, Subgroup.mem_center_iff.mpr fun s => ?_⟩
  exact Subgroup.mem_centralizer_singleton_iff.mp (htop (Subgroup.mem_top s))

/-- An infinite finitely generated nilpotent group has an infinite-order central element. -/
theorem exists_infinite_order_center [𝒢        G] [Infinite G] [𝒩                 G] :
    ∃ x ∈ Subgroup.center G, ¬ IsOfFinOrder x := by
  suffices aux : ∀ c (A : Type u) [Group A] [𝒢        A] [Infinite A] [𝒩                 A],
      𝔙                     A ≤ c → ∃ x ∈ Subgroup.center A, ¬ IsOfFinOrder x by
    exact aux _ G le_rfl
  intro c
  induction c with
  | zero =>
    intro A _ _ _ _ hc
    have := ę.mp                                           (Nat.le_zero.mp hc)
    exact (not_finite A).elim
  | succ c ih =>
    intro A _ _ _ _ hc
    by_contra! hall
    let Z := Subgroup.center A
    cases finite_or_infinite (A ⧸ Z) with
    | inl hf =>
      have hZ : Z.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
      let : CommGroup Z := { Z.toGroup with
        mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.property a) }
      have : Finite Z := CommGroup.finite_of_fg_isMulTorsion Z fun x => by
        obtain ⟨n, hn, he⟩ := (hall x x.2).exists_pow_eq_one
        exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext he⟩
      have : Finite A := (Subgroup.finite_iff_finite_and_finiteIndex Z).mpr ⟨this, hZ⟩
      exact not_finite A
    | inr hi =>
      have hclass : 𝔙                     (A ⧸ Z) ≤ c := by
        rw [Ě                                    ]
        omega
      obtain ⟨y, hy, hinf⟩ := ih (A ⧸ Z) hclass
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective Z y
      obtain ⟨n, hn, hpow⟩ := central_power x hy hall
      obtain ⟨m, hm, he⟩ := ((hall _ hpow).of_pow hn.ne').exists_pow_eq_one
      exact hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, by rw [← map_pow, he, map_one]⟩)


theorem finite_index_center_of_period (f : G →* Multiplicative ℤ) (hf : 𝒜                   f)
    (t : G) (ht : f t = Multiplicative.ofAdd 1) (z : f.ker)
    (hz : z ∈ Subgroup.center f.ker) (hi : ¬ IsOfFinOrder (z : G))
    (m : ℕ) (hm : 0 < m) (hcomm : Commute (t^m) (z : G)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ y : H, y ∈ Subgroup.center H ∧
      f y = 1 ∧ ¬ IsOfFinOrder y := by
  let P := (powMonoidHom (α := Multiplicative ℤ) m).range
  have hP : P.FiniteIndex := Subgroup.finiteIndex_range_powMonoidHom_of_fg _ hm.ne'
  let H := P.comap f
  let s := zpowersHom G (t^m)
  have hs : f.comp s = powMonoidHom m := by
    apply (zpowersHom _).symm.injective
    simp [s, ht]
  have hzH : (z : G) ∈ H := by
    change f z.val ∈ P
    rw [show f z.val = 1 from z.2]
    exact P.one_mem
  refine ⟨H, ⟨by rw [show H = P.comap f from rfl, P.index_comap_of_surjective hf]; exact hP.index_ne_zero⟩,
    ⟨z, hzH⟩, Subgroup.mem_center_iff.mpr ?_, z.2, fun hy => hi (by
      obtain ⟨n, hn, he⟩ := hy.exists_pow_eq_one
      exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, congrArg Subtype.val he⟩)⟩
  intro a
  obtain ⟨b, hb⟩ := a.2
  have ha : (a : G)*(s b)⁻¹ ∈ f.ker := by
    change f (_ * _) = 1
    rw [map_mul, map_inv, show f (s b) = f a.val from (DFunLike.congr_fun hs b).trans hb]
    simp
  have hc : Commute ((a : G)*(s b)⁻¹) (z : G) := congrArg Subtype.val
    (Subgroup.mem_center_iff.mp hz ⟨_, ha⟩)
  have hb' : Commute (s b) (z : G) := hcomm.zpow_left b.toAdd
  exact Subtype.ext (by simpa [mul_assoc] using (hc.mul_left hb').eq)


open scoped MonoidAlgebra
/-- Burnside's density theorem in finite dimension, obtained from Schur's
lemma and Jacobson density over the commutant. -/
theorem span_irreducible_representation {K A V : Type*} [Field K] [IsAlgClosed K]
    [Monoid A] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : Representation K A V) [ρ.IsIrreducible] :
    Submodule.span K (𝒸         ρ) = ⊤ := by
  classical
  apply top_unique
  intro f _
  let E := Module.End K[A] ρ.asModule
  let F : ρ.asModule →ₗ[K] ρ.asModule := ρ.asModuleEquiv.symm.toLinearMap.comp
    (f.comp ρ.asModuleEquiv.toLinearMap)
  let F' : ρ.asModule →ₗ[E] ρ.asModule := {
    toFun := F
    map_add' := F.map_add
    map_smul' := by
      intro e x
      obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K
        (A := K[A]) (V := ρ.asModule)).surjective e
      change F (c • x) = c • F x
      exact F.map_smul c x }
  let b := Module.finBasis K ρ.asModule
  obtain ⟨r,hr⟩ := jacobson_density F' (𝒵.image           b)
  have h : ρ.asAlgebraHom r = f := by
    apply (b.map ρ.asModuleEquiv).ext
    intro i
    have hi := congrArg ρ.asModuleEquiv (hr (b i) (𝓯                       b (𝒯               i)))
    simpa [F', F, Representation.asModuleEquiv_map_smul] using hi.symm
  rw [← h]
  clear h hr
  induction r using MonoidAlgebra.induction_on with
  | of a => simpa using Submodule.subset_span (R := K) (𝔯                  a (f := ρ))
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul c a ha => simpa only [map_smul] using Submodule.smul_mem _ c ha

/-- If the matrices in a representation span the full matrix algebra, their
traces distinguish the matrices of the image after multiplication by finitely many
test matrices. A finite trace set then forces the matrix image to be finite. -/
theorem finite_matrix_image_of_finite_traces {K : Type*} [Field K] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (span : Submodule.span K (𝒸         fun g => (ρ g).val) = ⊤)
    (tr : (𝒸         fun g => (ρ g).val.trace).Finite) : Finite ρ.range := by
  classical
  let A (g : G) := (ρ g).val
  obtain ⟨t, hsub, _, ht, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (𝒸         A)
  choose rep hrep using fun x : t => hsub x.2
  let T := 𝒸         fun g => (A g).trace
  have : Finite T := tr.to_subtype
  let code (g : G) (x : t) : T := ⟨(A (g * rep x)).trace, ⟨_,rfl⟩⟩
  have entry (g : G) (x : t) : (code g x).val = (A g * x.val).trace := by
    change (A (g * rep x)).trace = _
    rw [show A (g * rep x) = A g * A (rep x) by simp [A],hrep]
  let encode (x : ρ.range) := code (Classical.choose x.2)
  apply 𝓆                   encode
  intro x y he
  let g := Classical.choose x.2
  let h := Classical.choose y.2
  have eq (z : Matrix (Fin n) (Fin n) K) (hz : z ∈ Submodule.span K (t : Set _)) :
      (A g * z).trace = (A h * z).trace := by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      simpa only [entry] using congrArg Subtype.val (congrFun (show code g = code h from he) ⟨z,hz⟩)
    | zero => simp
    | add a b _ _ ha hb => simp [mul_add,ha,hb]
    | smul c a _ ha => simp [ha]
  have mats : A g = A h := 𝖅.mpr                              (fun z =>
    eq z (by rw [ht,span]; trivial))
  apply Subtype.ext
  exact (Classical.choose_spec x.2).symm.trans ((Units.ext mats).trans (Classical.choose_spec y.2))

open scoped Pointwise in
/-- Over an algebraically closed field, a finite-dimensional irreducible
matrix representation with a finite set of possible eigenvalues has finite image. -/
theorem finite_irreducible_image_of_finite_spectrum {K G : Type*} [Field K] [IsAlgClosed K]
    [Group G] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) K)
    (irr : Representation.IsIrreducible <|
      𝒿.toMonoidHom.comp                     ((Units.coeHom _).comp ρ))
    (T : Finset K) (spec : ∀ g : G, ∀ z ∈ (ρ g).val.charpoly.roots, z ∈ T) : Finite ρ.range := by
  classical
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := 𝒿                    
  let π : Representation K G (Fin n → K) := e.toMonoidHom.comp ((Units.coeHom _).comp ρ)
  have : π.IsIrreducible := irr
  apply finite_matrix_image_of_finite_traces ρ
  · have full := span_irreducible_representation π
    apply top_unique
    intro m _
    have hm : e m ∈ Submodule.span K (𝒸         π) := by rw [full]; trivial
    have hh : ∀ p ∈ Submodule.span K (𝒸         π),
        e.symm p ∈ Submodule.span K (𝒸         fun g => (ρ g).val) := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem p hp =>
        obtain ⟨g,rfl⟩ := hp
        exact e.symm_apply_apply (ρ g).val ▸ Submodule.subset_span (𝔯                  g)
      | zero => simp
      | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
      | smul c x _ hx => simpa using Submodule.smul_mem _ c hx
    simpa using hh _ hm
  · apply (n • T).finite_toSet.subset
    rintro _ ⟨g,rfl⟩
    change (ρ g).val.trace ∈ n • T
    rw [𝕺                                 ]
    have sums (s : Multiset K) (hs : ∀ z ∈ s, z ∈ T) : s.sum ∈ s.card • T := by
      induction s using 𝓘                     with
      | empty => simp
      | cons z s ih =>
        simp only [𝕧                ,𝔗                 ,succ_nsmul']
        exact ē                  (hs z (by simp)) (ih fun a ha => hs a (by simp [ha]))
    have count := 𝕖.mp                                (IsAlgClosed.splits (ρ g).val.charpoly)
    simpa [count, 𝓾                               ] using sums _ (spec g)

/-- If an eigenvector orbit meets the complement of a hyperplane only on the
original line, distinct translates of the line are linearly independent.
Its stabilizer therefore has finite index. An infinite-order eigenvalue then
gives that stabilizer an integer quotient. -/
theorem virtual_integer_quotient_of_orbit_hyperplane [𝒢        G]
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : G →* V ≃ₗ[K] V) (v : V) (φ : V →ₗ[K] K) (hv : φ v ≠ 0)
    (line : ∀ x : G, φ (ρ x v) ≠ 0 → ∃ c : Kˣ, ρ x v = (c : K) • v)
    (g : G) (eigenvalue : Kˣ) (hg : ρ g v = (eigenvalue : K) • v) (horder : ¬ IsOfFinOrder eigenvalue) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, 𝒜                   f := by
  classical
  have hv₀ : v ≠ 0 := fun h => hv (by simp [h])
  let H : Subgroup G := {
    carrier := {x | ∃ c : Kˣ, ρ x v = (c : K) • v}
    one_mem' := ⟨1,by simp⟩
    mul_mem' := by
      rintro x y ⟨c,hc⟩ ⟨e,he⟩
      exact ⟨e*c,by simp [map_mul, he, hc, mul_smul]⟩
    inv_mem' := by
      rintro x ⟨c,hc⟩
      refine ⟨c⁻¹, (ρ x).injective ?_⟩
      simp [map_inv, hc, smul_smul] }
  let w (i : G ⧸ H) : V := ρ i.out v
  let p (i : G ⧸ H) : V →ₗ[K] K := φ.comp (ρ i.out⁻¹).toLinearMap
  have eval (i j : G ⧸ H) : p i (w j) = φ (ρ (i.out⁻¹ * j.out) v) := by
    simp [p,w]
  have diag (i : G ⧸ H) : p i (w i) ≠ 0 := by simpa [eval] using hv
  have off (i j : G ⧸ H) (hne : i ≠ j) : p i (w j) = 0 := by
    by_contra h
    rw [eval] at h
    have hm : i.out⁻¹ * j.out ∈ H := line _ h
    exact hne (by simpa only [QuotientGroup.out_eq'] using QuotientGroup.eq.mpr hm)
  have indep : LinearIndependent K w := by
    rw [linearIndependent_iff']
    intro s c he i hi
    have hh := congrArg (p i) he
    simp only [map_sum,map_smul,map_zero,smul_eq_mul] at hh
    rw [𝖔                           i hi (fun j _ hji => by rw [off i j hji.symm,mul_zero])] at hh
    exact (mul_eq_zero.mp hh).resolve_right (diag i)
  have : Finite (G ⧸ H) := indep.finite
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  choose char hchar using (fun x : H => show ∃ c : Kˣ, ρ x.val v = (c : K) • v from x.2)
  let χ : H →* Kˣ := {
    toFun := char
    map_one' := by
      apply Units.ext
      apply smul_left_injective K hv₀
      simpa using (hchar 1).symm
    map_mul' := by
      intro x y
      apply Units.ext
      apply smul_left_injective K hv₀
      change (char (x*y) : K) • v = _
      rw [← hchar]
      change ρ ((x : G)*(y : G)) v = ((char x : K)*(char y : K)) • v
      rw [map_mul, LinearEquiv.mul_apply, hchar y, map_smul, hchar x, smul_smul, mul_comm] }
  let t : H := ⟨g,eigenvalue,hg⟩
  have ht : χ t = eigenvalue := Units.ext (smul_left_injective K hv₀ ((hchar t).symm.trans hg))
  have hi : Infinite χ.range := by
    by_contra! hf
    obtain ⟨n,hn,hpow⟩ := (isOfFinOrder_of_finite (χ.rangeRestrict t)).exists_pow_eq_one
    apply horder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,?_⟩)
    rw [← ht]
    exact congrArg Subtype.val hpow
  exact ⟨H,inferInstance,integer_quotient_of_abelian_image χ hi⟩

/-- If a faithful group representation has finite images on an invariant
subspace and its quotient, their common kernel is abelian and of finite index. -/
theorem virtually_abelian_of_finite_block_images {G K V : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] (ρ : Representation K G V) (faith : 𝒥                  ρ)
    (W : Submodule K V) (hinv : ∀ g, W ≤ W.comap (ρ g))
    [Finite (ρ.subrepresentation W hinv).asGroupHom.range]
    [Finite (ρ.quotient W hinv).asGroupHom.range] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ a b : H, a*b = b*a := by
  let p := (ρ.subrepresentation W hinv).asGroupHom
  let q := (ρ.quotient W hinv).asGroupHom
  let H := p.ker ⊓ q.ker
  refine ⟨H, inferInstanceAs (p.ker ⊓ q.ker).FiniteIndex, ?_⟩
  have fixed (g : H) (w : V) (hw : w ∈ W) : ρ g.val w = w := by
    have h : p g.val = 1 := g.2.1
    exact congrArg (fun u : Units (Module.End K W) => (u.val ⟨w,hw⟩).val) h
  have diff (g : H) (v : V) : ρ g.val v - v ∈ W := by
    have h : q g.val = 1 := g.2.2
    apply (Submodule.Quotient.eq W).mp
    exact congrArg (fun u : Units (Module.End K (V ⧸ W)) => u.val (Submodule.Quotient.mk v)) h
  intro a b
  apply Subtype.ext
  apply faith
  ext v
  change ρ (a.val*b.val) v = ρ (b.val*a.val) v
  simp only [map_mul,Module.End.mul_apply]
  have hab := fixed a _ (diff b v)
  have hba := fixed b _ (diff a v)
  rw [map_sub] at hab hba
  rw [sub_eq_iff_eq_add] at hab hba
  rw [hab,hba]
  abel


section Eigenvalues
open Polynomial IntermediateField
open scoped IntermediateField
/-- Extending the ground field by finitely many algebraic elements can multiply the degree
bound by at most the degree of the extension. -/
private theorem minpoly_degree_tower_bound (K E Ω : Type*) [Field K] [Field E] [Field Ω]
    [Algebra K E] [Algebra K Ω] [Algebra E Ω] [IsScalarTower K E Ω]
    [FiniteDimensional K E] (z : Ω) (hz : IsIntegral K z) :
    (minpoly K z).natDegree ≤ Module.finrank K E * (minpoly E z).natDegree := by
  let L := E⟮z⟯
  let y : L := AdjoinSimple.gen E z
  let : FiniteDimensional E L := adjoin.finiteDimensional hz.tower_top
  let : FiniteDimensional K L := Module.Finite.trans E L
  have heq : minpoly K y = minpoly K z :=
    (minpoly.algHom_eq (L.val.restrictScalars K) Subtype.val_injective y).symm
  rw [← heq, ← adjoin.finrank hz.tower_top, Module.finrank_mul_finrank]
  exact minpoly.natDegree_le y

private theorem rational_function_constant (K : Type*) [Field K] (x : RatFunc K)
    (hx : IsIntegral K x) : x ∈ 𝒸         (algebraMap K (RatFunc K)) := by
  obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := K[X]))
  have hpi : IsIntegral K p :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom K K[X] (RatFunc K))
      (RatFunc.algebraMap_injective K)).mp (hp ▸ hx)
  have hd : p.natDegree = 0 := by
    by_contra hn
    exact p.transcendental hn (by simp [show p ≠ 0 from fun he => hn (by simp [he])]) hpi.isAlgebraic
  refine ⟨p.coeff 0, ?_⟩
  rw [← hp, 𝕞                                    hd]
  simp

/-- A transcendental simple extension preserves the minimal polynomial degree
of every element algebraic over the ground field. -/
private theorem minpoly_degree_transcendental (K Ω : Type*) [Field K] [Field Ω] [Algebra K Ω]
    (x z : Ω) (hx : Transcendental K x) (hz : IsIntegral K z) :
    (minpoly K z).natDegree = (minpoly K⟮x⟯ z).natDegree := by
  let E := K⟮x⟯
  let e := RatFunc.algEquivOfTranscendental x hx
  have hl : minpoly E z ∈ lifts (algebraMap K E) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    let c := (minpoly E z).coeff i
    have hc : IsIntegral K c := 𝕜                                  _ _
      (minpoly.monic hz) (minpoly.monic hz.tower_top) (minpoly.dvd_map_of_isScalarTower K E z) i
    obtain ⟨a,ha⟩ := rational_function_constant K _ (hc.map e.symm.toAlgHom)
    exact ⟨a, (e.commutes a).symm.trans ((congrArg e ha).trans (e.apply_symm_apply c))⟩
  rw [← minpoly.map_algebraMap hz hl, natDegree_map]

/-- A finitely generated field of coefficients gives a single degree bound
over the ground field for every algebraic element of bounded relative degree. -/
theorem fg_minpoly_degree_bound {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω]
    (K : IntermediateField F Ω) (hK : K.FG) :
    ∃ D : ℕ, ∀ z : Ω, IsIntegral F z →
      (minpoly F z).natDegree ≤ D * (minpoly K z).natDegree := by
  refine IntermediateField.induction_on_adjoin_fg (fun L => ∃ D : ℕ, ∀ z : Ω, IsIntegral F z →
    (minpoly F z).natDegree ≤ D * (minpoly L z).natDegree) ?_ ?_ K hK
  · exact ⟨_, fun z hz => minpoly_degree_tower_bound F _ Ω z hz⟩
  · intro K x ih
    obtain ⟨D,hD⟩ := ih
    by_cases hx : IsIntegral K x
    · let := adjoin.finiteDimensional hx
      refine ⟨D * Module.finrank K K⟮x⟯, fun z hz => ?_⟩
      have hh := 𝒷                   D (minpoly_degree_tower_bound K K⟮x⟯ Ω z hz.tower_top)
      rw [Nat.mul_assoc]
      exact (hD z hz).trans hh
    · refine ⟨D, fun z hz => ?_⟩
      have ht : Transcendental K x := fun h => hx h.isIntegral
      exact (hD z hz).trans_eq (congrArg (D * ·) (minpoly_degree_transcendental K Ω x z ht hz.tower_top))

private theorem totient_order_bound (n : ℕ) : n ≤ 2 * n.totient ^ 2 := by
  suffices H : ∀ a : ℕ, a ≤ 2 * a.totient ^ 2 ∧ (¬ 2 ∣ a → a ≤ a.totient ^ 2) from (H n).1
  refine induction_on_primes (motive := fun a => a ≤ 2 * a.totient^2 ∧
    (¬ 2 ∣ a → a ≤ a.totient^2)) (by simp) (by simp) ?_
  intro p a hp ha
  by_cases hd : p ∣ a
  · rw [Nat.totient_mul_of_prime_of_dvd hp hd, mul_pow]
    have hp2 : p ≤ p^2 := by nlinarith [hp.two_le]
    constructor
    · calc
        p*a ≤ p^2 * (2*a.totient^2) := 𝓏              hp2 ha.1
        _ = _ := by ring
    · intro h
      exact 𝓏              hp2 (ha.2 fun hh => h (dvd_mul_of_dvd_right hh _))
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd, mul_pow]
    by_cases h2 : p = 2
    · subst p
      simp only [Nat.reduceSub, one_pow, one_mul]
      exact ⟨𝒷                   2 (ha.2 hd), fun h => False.elim (h (dvd_mul_right ..))⟩
    · have h3 : 3 ≤ p := by have := hp.two_le; omega
      have hp2 : p ≤ (p-1)^2 := by
        nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega),
          𝒷                   (p-1) (show 2 ≤ p-1 by omega)]
      constructor
      · calc
          p*a ≤ (p-1)^2 * (2*a.totient^2) := 𝓏              hp2 ha.1
          _ = _ := by ring
      · intro h
        exact 𝓏              hp2 (ha.2 fun hh => h (dvd_mul_of_dvd_right hh _))

/-- Only finitely many roots of unity in a characteristic-zero field have
bounded degree over a fixed finitely generated field of coefficients. -/
theorem fg_finite_roots_of_unity {Ω : Type*} [Field Ω] [CharZero Ω]
    (K : IntermediateField ℚ Ω) (hK : K.FG) (n : ℕ) :
    ∃ T : Finset Ω, ∀ z : Ω, IsOfFinOrder z → (minpoly K z).natDegree ≤ n → z ∈ T := by
  classical
  obtain ⟨D,hD⟩ := fg_minpoly_degree_bound K hK
  refine ⟨(𝓉            (2*(D*n)^2+1)).biUnion (fun m => nthRootsFinset m (1 : Ω)), ?_⟩
  intro z hz hn
  have hm := orderOf_pos_iff.mpr hz
  have hp := IsPrimitiveRoot.orderOf z
  have hi : IsIntegral ℚ z := (hp.isIntegral hm).tower_top
  have ht : (orderOf z).totient ≤ D*n := by
    rw [← natDegree_cyclotomic (orderOf z) ℚ, cyclotomic_eq_minpoly_rat hp hm]
    exact (hD z hi).trans (𝒷                   D hn)
  apply 𝔢.mpr                 
  refine ⟨orderOf z, 𝔭.mpr                (Nat.lt_succ_of_le ?_),
    (mem_nthRootsFinset hm _).mpr (pow_orderOf_eq_one z)⟩
  exact (totient_order_bound _).trans (𝒷                   _ (𝒾                   ht 2))

private theorem fg_matrix_coefficients {G Ω : Type*} [Group G] [𝒢        G] [Field Ω]
    [CharZero Ω] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) Ω) :
    ∃ K : IntermediateField ℚ Ω, K.FG ∧ ∀ g i j, (ρ g).val i j ∈ K := by
  classical
  obtain ⟨S,hS,hSf⟩ := Monoid.fg_iff.mp (inferInstance : Monoid.FG G)
  let := hSf.fintype
  let t : S × Fin n × Fin n → Ω := fun a => (ρ a.1.val).val a.2.1 a.2.2
  let K := IntermediateField.adjoin ℚ (𝒸         t)
  have hK : K.FG := fg_adjoin_of_finite (𝓚                t)
  let P : Submonoid G :=
    { carrier := {g | ∀ i j, (ρ g).val i j ∈ K}
      one_mem' := by
        intro i j
        simp [𝕽               , apply_ite]
      mul_mem' := by
        intro a b ha hb i j
        simp only [map_mul, Units.val_mul, 𝕿               ]
        exact K.sum_mem fun k _ => K.mul_mem (ha i k) (hb k j) }
  have htop : ⊤ ≤ P := by
    rw [← hS, Submonoid.closure_le]
    exact fun g hg i j => IntermediateField.subset_adjoin ℚ _ ⟨(⟨g,hg⟩,i,j), rfl⟩
  exact ⟨K,hK,fun g => htop (show g ∈ ⊤ from trivial)⟩

/-- All torsion eigenvalues of a finitely generated matrix group belong to
one finite set, including when its generators have transcendental entries. -/
theorem finite_torsion_eigenvalues {G Ω : Type*} [Group G] [𝒢        G] [Field Ω]
    [CharZero Ω] {n : ℕ} (ρ : G →* Matrix.GeneralLinearGroup (Fin n) Ω) :
    ∃ T : Finset Ω, ∀ g : G, ∀ z ∈ (ρ g).val.charpoly.roots, IsOfFinOrder z → z ∈ T := by
  classical
  obtain ⟨K,hK,entries⟩ := fg_matrix_coefficients ρ
  obtain ⟨T,hT⟩ := fg_finite_roots_of_unity K hK n
  refine ⟨T, fun g z hz ht => hT z ht ?_⟩
  let A : Matrix (Fin n) (Fin n) K := fun i j => ⟨(ρ g).val i j, entries g i j⟩
  have hmap : A.map (algebraMap K Ω) = (ρ g).val := rfl
  have hroot := (𝓭.mp                     hz).2
  rw [← hmap, 𝓷                  , Polynomial.IsRoot.def, 𝕝                  ] at hroot
  have hdiv := minpoly.dvd K z (show aeval z A.charpoly = 0 from hroot)
  simpa [𝓾                               ] using natDegree_le_of_dvd hdiv A.charpoly_monic.ne_zero

/-- Torsion eigenvalue ratios and torsion determinant force every eigenvalue
to be torsion: multiply the ratios over all roots, counted with multiplicity. -/
theorem torsion_eigenvalue_of_torsion_ratios {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) Ω) (hd : IsOfFinOrder A.det)
    {z : Ω} (hz : z ∈ A.charpoly.roots)
    (hr : ∀ w ∈ A.charpoly.roots, IsOfFinOrder (z / w)) : IsOfFinOrder z := by
  have prod (s : Multiset Ω) (h : ∀ w ∈ s, IsOfFinOrder (z / w)) :
      IsOfFinOrder (z ^ s.card / s.prod) := by
    induction s using 𝓘                     with
    | empty => simp
    | cons w s ih =>
      have hw := h w (by simp)
      have hs := ih fun x hx => h x (by simp [hx])
      simpa only [𝔗                 , 𝓣                 , pow_succ', div_mul_div_comm] using
        hw.mul hs
  have hh := (prod _ hr).mul hd
  rw [← A.det_eq_prod_roots_charpoly, div_mul_cancel₀ _ hd.isUnit.ne_zero] at hh
  exact hh.of_pow (𝕬.mpr                                ⟨z,hz⟩).ne'

end Eigenvalues

/-- The irreducible torsion-ratio case has finite image when the determinant
has finite image. This bypasses the conjugation representation. -/
theorem finite_irreducible_image_of_torsion_ratios {K A : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] [Group A] [𝒢        A] {n : ℕ}
    (ρ : A →* Matrix.GeneralLinearGroup (Fin n) K)
    (irr : Representation.IsIrreducible <|
      𝒿.toMonoidHom.comp                     ((Units.coeHom _).comp ρ))
    [Finite (𝒰.comp                             ρ).range]
    (hr : ∀ g : A, ∀ z ∈ (ρ g).val.charpoly.roots, ∀ w ∈ (ρ g).val.charpoly.roots,
      IsOfFinOrder (z / w)) : Finite ρ.range := by
  obtain ⟨T,hT⟩ := finite_torsion_eigenvalues ρ
  apply finite_irreducible_image_of_finite_spectrum ρ irr T
  intro g z hz
  apply hT g z hz
  apply torsion_eigenvalue_of_torsion_ratios _ _ hz (hr g z hz)
  let d := 𝒰.comp                             ρ
  obtain ⟨m,hm,he⟩ := (isOfFinOrder_of_finite (d.rangeRestrict g)).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg
    (fun a : d.range => (a.val : Kˣ).val) he⟩

/-- Some subgroup of finite index maps onto the integers. The two lemmas below carry this
property from a quotient of a group, and from a subgroup of finite index, to the group. -/
def HasVirtualIntegerQuotient (A : Type*) [Group A] : Prop :=
  ∃ H : Subgroup A, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, 𝒜                   f

theorem virtual_integer_quotient_pullback {A : Type*} [Group A] (p : G →* A)
    (hp : 𝒜                   p) (h : HasVirtualIntegerQuotient A) : HasVirtualIntegerQuotient G := by
  obtain ⟨H,hH,f,hf⟩ := h
  refine ⟨H.comap p, ⟨?_⟩, f.comp (p.subgroupComap H),
    hf.comp (p.subgroupComap_surjective_of_surjective H hp)⟩
  rw [H.index_comap_of_surjective hp]
  exact hH.index_ne_zero

private theorem virtual_integer_quotient_over_finite_index (J : Subgroup G) [J.FiniteIndex]
    (h : HasVirtualIntegerQuotient J) : HasVirtualIntegerQuotient G := by
  obtain ⟨H,hi,p,hp⟩ := h
  let e := H.equivMapOfInjective J.subtype J.subtype_injective
  refine ⟨H.map J.subtype, ⟨?_⟩, p.comp e.symm.toMonoidHom, hp.comp e.symm.surjective⟩
  rw [Subgroup.index_map_subtype]
  exact 𝓴               hi.index_ne_zero J.index_ne_zero_of_finite

universe v

/-- For a faithful representation and a nonzero proper invariant subspace at finite index, the integer-quotient
problem passes to either smaller block as soon as that block is infinite.
When both blocks are finite the common kernel is abelian. -/
theorem virtual_integer_quotient_of_block_reduction [𝒢        G] [Infinite G]
    {K : Type*} {V : Type v} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (J : Subgroup G) [J.FiniteIndex] (ρ : Representation K J V) (hf : 𝒥                  ρ)
    (W : Submodule K V) (hbot : W ≠ ⊥) (htop : W ≠ ⊤) (hi : ∀ g, W ≤ W.comap (ρ g))
    (smaller : ∀ (U : Type v) [AddCommGroup U] [Module K U] [FiniteDimensional K U],
      Module.finrank K U < Module.finrank K V → ∀ π : Representation K J U,
        Infinite π.asGroupHom.range → HasVirtualIntegerQuotient π.asGroupHom.range) :
    HasVirtualIntegerQuotient G := by
  apply virtual_integer_quotient_over_finite_index J
  let p := (ρ.subrepresentation W hi).asGroupHom
  let q := (ρ.quotient W hi).asGroupHom
  have liftBlock {A : Type v} [Group A] (f : J →* A) (h : HasVirtualIntegerQuotient f.range) :
      HasVirtualIntegerQuotient J :=
    virtual_integer_quotient_pullback f.rangeRestrict f.rangeRestrict_surjective h
  cases finite_or_infinite p.range with
  | inr hp => exact liftBlock p (smaller W (Submodule.finrank_lt htop) _ hp)
  | inl hp =>
    cases finite_or_infinite q.range with
    | inr hq =>
      have hpos := Submodule.one_le_finrank_iff.mpr hbot
      have hdim := W.finrank_quotient_add_finrank
      exact liftBlock q (smaller (V ⧸ W) (by omega) _ hq)
    | inl hq =>
      obtain ⟨H,hH,hab⟩ := virtually_abelian_of_finite_block_images ρ hf W hi
      have : Group.IsSolvable H := ě                        hab
      have : Infinite J := by
        by_contra! hj
        have : Finite G := (Subgroup.finite_iff_finite_and_finiteIndex J).mpr ⟨hj,inferInstance⟩
        exact not_finite G
      exact virtual_integer_quotient_of_virtually_solvable H


section AbsoluteValues
open Polynomial IntermediateField
open scoped IntermediateField
private theorem countable_fg_coefficients {k E : Type*} [Field k] [Countable k] [Field E]
    [Algebra k E] (L : IntermediateField k E) (hL : L.FG) : Countable L := by
  classical
  obtain ⟨s,rfl⟩ := hL
  let ev (q : MvPolynomial s k × MvPolynomial s k) : E :=
    𝔎                  (fun t : s => t.val) q.1 / 𝔎                  (fun t : s => t.val) q.2
  let : Countable (MvPolynomial s k) := Cardinal.mk_le_aleph0_iff.mp
    (𝕒.trans                                   (by simp [Cardinal.mk_le_aleph0]))
  apply (Set.countable_range ev).mono
  intro x hx
  obtain ⟨f,g,h⟩ := (IntermediateField.mem_adjoin_iff k x).mp hx
  exact ⟨(f,g),h.symm⟩

private theorem embed_fg_field {k E F : Type*} [Field k] [Countable k] [Field E]
    [Algebra k E] [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
    (K : IntermediateField k E) (hK : K.FG) : Nonempty (K →ₐ[k] F) := by
  suffices H : Countable K ∧ Nonempty (K →ₐ[k] F) from H.2
  refine IntermediateField.induction_on_adjoin_fg (fun L => Countable L ∧ Nonempty (L →ₐ[k] F))
    ?_ ?_ K hK
  · exact ⟨countable_fg_coefficients _ fg_bot,⟨(𝕵            k F).comp (botEquiv k E).toAlgHom⟩⟩
  · intro L x ih
    obtain ⟨hL,⟨σ⟩⟩ := ih
    let : Algebra L F := σ.toRingHom.toAlgebra
    let : IsScalarTower k L F := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
    refine ⟨countable_fg_coefficients L⟮x⟯ (fg_adjoin_of_finite (𝓐                    x)),?_⟩
    suffices H : Nonempty (L⟮x⟯ →ₐ[L] F) from ⟨H.some.restrictScalars k⟩
    by_cases hx : IsAlgebraic L x
    · let := IntermediateField.isAlgebraic_adjoin_simple hx.isIntegral
      exact IntermediateField.nonempty_algHom_of_splits fun y =>
        ⟨𝓲                             y, IsAlgClosed.splits _⟩
    · obtain ⟨y,hy⟩ := ((Algebraic.countable L F).dense_compl F).nonempty
      let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans
        (RatFunc.algEquivOfTranscendental y hy)
      exact ⟨(L⟮y⟯).val.comp e.toAlgHom⟩

/-- An embedding of a countable field into a complete algebraically closed field with a
nontrivial norm extends over any finitely generated extension. -/
theorem extend_fg_embedding {k E F : Type*} [Field k] [Countable k] [Field E] [Algebra k E]
    [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F]
    (hE : (⊤ : IntermediateField k E).FG) (σ : k →+* F) :
    ∃ τ : E →+* F, ∀ x : k, τ (algebraMap k E x) = σ x := by
  let : Algebra k F := σ.toAlgebra
  obtain ⟨j⟩ := embed_fg_field (F := F) _ hE
  let τ := j.comp (IntermediateField.topEquiv (F := k) (E := E)).symm.toAlgHom
  exact ⟨τ.toRingHom,τ.commutes⟩

/-- At least one complex or nonarchimedean absolute value sees a nontorsion
nonzero element of a number field outside its closed unit ball. -/
theorem number_field_detects_nontorsion {K : Type} [Field K] [NumberField K] (x : K)
    (hx : x ≠ 0) (ht : ¬ IsOfFinOrder x) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (σ : K →+* F), 1 < ‖σ x‖ := by
  classical
  by_cases hi : IsIntegral ℤ x
  · refine ⟨ℂ,inferInstance,inferInstance,inferInstance,?_⟩
    by_contra! h
    obtain ⟨m,hm,he⟩ := NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hx hi h
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,he⟩)
  let P := minpoly ℚ x
  have hm : P.Monic := minpoly.monic (𝓲                             (R := ℚ) x)
  have hbad : ∃ i, (P.coeff i).den ≠ 1 := by
    by_contra! h
    have hl := (𝓸                                (f := algebraMap ℤ ℚ) P).mpr
      (fun i => ⟨(P.coeff i).num, (Rat.den_eq_one_iff _).mp (h i)⟩)
    obtain ⟨f,hf,_,hmon⟩ := 𝕚                                           hl hm
    exact hi ⟨f,hmon,by change 𝕤                x f = 0; rw [← 𝕣                               ℚ x,hf]; exact minpoly.aeval ℚ x⟩
  obtain ⟨i,hi⟩ := hbad
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd hi
  let : Fact p.Prime := ⟨hp⟩
  let F := PadicComplex p
  refine ⟨F,inferInstance,inferInstance,inferInstance,?_⟩
  by_contra! hall
  let B : Subring F :=
    { carrier := {y | ‖y‖ ≤ 1}
      zero_mem' := by simp
      one_mem' := by simp
      neg_mem' := by intro y h; simpa using h
      add_mem' := fun ha hb => (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
      mul_mem' := fun ha hb => by rw [𝔰                ,norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb }
  let Q := P.map (algebraMap ℚ F)
  have liftQ : Q ∈ 𝕛                B.subtype := by
    apply (IsAlgClosed.splits Q).mem_lift_of_roots_mem_range (hm.map _) B.subtype
    intro z hz
    have hh : z ∈ P.rootSet F := by simpa [𝕗                     ,𝕢                    ,Q] using hz
    rw [← NumberField.Embeddings.range_eval_eq_rootSet_minpoly K F x] at hh
    obtain ⟨φ,rfl⟩ := hh
    exact ⟨⟨φ x,hall φ⟩,rfl⟩
  obtain ⟨b,hb⟩ := (𝓸                                Q).mp liftQ i
  have bnd : ‖(algebraMap ℚ F) (P.coeff i)‖ ≤ 1 := by
    rw [← 𝕡                   , ← hb]
    exact b.property
  have eqn : (algebraMap ℚ F) (P.coeff i) = algebraMap ℚ_[p] F ((P.coeff i : ℚ) : ℚ_[p]) := by simp
  rw [eqn, norm_algebraMap'] at bnd
  exact (Rat.padicValuation_le_one_iff.mp ((Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp bnd)) hdiv

private theorem transport_transcendental {k E F : Type*} [Field k] [Field E] [Field F]
    [Algebra k E] [Algebra k F] (x : E) (z : F) (hx : Transcendental k x) (hz : Transcendental k z) :
    ∃ σ : k⟮x⟯ →+* F, σ (AdjoinSimple.gen k x) = z := by
  let e := (RatFunc.algEquivOfTranscendental x hx).symm.trans (RatFunc.algEquivOfTranscendental z hz)
  refine ⟨(k⟮z⟯).val.toRingHom.comp e.toRingEquiv.toRingHom,?_⟩
  change ((RatFunc.algEquivOfTranscendental z hz)
    ((RatFunc.algEquivOfTranscendental x hx).symm (AdjoinSimple.gen k x)) : F) = z
  rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]

/-- Every nontorsion nonzero element of a finitely generated characteristic-zero
field expands at an embedding into a complete algebraically closed normed field. -/
theorem fg_field_detects_nontorsion {K : Type} [Field K] [CharZero K]
    (hK : (⊤ : IntermediateField ℚ K).FG) (x : K) (hx : x ≠ 0) (ht : ¬IsOfFinOrder x) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (σ : K →+* F), 1 < ‖σ x‖ := by
  let L := ℚ⟮x⟯
  let y : L := AdjoinSimple.gen ℚ x
  have hL : (⊤ : IntermediateField L K).FG :=
    IntermediateField.FG.of_restrictScalars (K := ℚ) (by simpa using hK)
  let : Countable L := countable_fg_coefficients L (fg_adjoin_of_finite (𝓐                    x))
  suffices H : ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (σ : L →+* F), 1 < ‖σ y‖ by
    obtain ⟨F,_,_,_,σ,hs⟩ := H
    obtain ⟨j,hj⟩ := extend_fg_embedding hL σ
    exact ⟨F,inferInstance,inferInstance,inferInstance,j,(hj y).symm ▸ hs⟩
  by_cases h : IsAlgebraic ℚ x
  · let : FiniteDimensional ℚ L := adjoin.finiteDimensional h.isIntegral
    let : NumberField L := NumberField.of_module_finite ℚ L
    apply number_field_detects_nontorsion y (fun h => hx (congrArg Subtype.val h))
    intro hy
    obtain ⟨m,hm,he⟩ := hy.exists_pow_eq_one
    exact ht (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg Subtype.val he⟩)
  · obtain ⟨z,hz,hn⟩ := ((Algebraic.countable ℚ ℂ).dense_compl ℂ).exists_mem_open
      (U := {z : ℂ | 1 < ‖z‖}) (isOpen_lt continuous_const continuous_norm) (NormedField.exists_one_lt_norm ℂ)
    obtain ⟨σ,hσ⟩ := transport_transcendental x z h hz
    exact ⟨ℂ,inferInstance,inferInstance,inferInstance,σ,hσ.symm ▸ hn⟩

end AbsoluteValues

section CompoundMatrices
open Matrix Module
/-- A complete invariant flag for one endomorphism, constructed by restricting
to the kernel of a dual eigenvector and adjoining one last basis vector. -/
theorem triangular_basis {K : Type*} [Field K] [IsAlgClosed K] (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module K V] [FiniteDimensional K V],
    Module.finrank K V = n → ∀ T : Module.End K V, ∃ b : Module.Basis (Fin n) K V,
      (LinearMap.toMatrix b b T).IsUpperTriangular := by
  induction n with
  | zero =>
    intro V _ _ _ hn T
    exact ⟨Module.finBasisOfFinrankEq K V hn,fun i => Fin.elim0 i⟩
  | succ n ih =>
    intro V _ _ _ hn T
    have : Nontrivial (Module.Dual K V) := (Module.finrank_pos_iff (R := K)).mp (by simp [hn])
    obtain ⟨mu,hmu⟩ := Module.End.exists_eigenvalue T.dualMap
    obtain ⟨φ,hφ⟩ := hmu.exists_hasEigenvector
    obtain ⟨y,hy⟩ := LinearMap.surjective hφ.2 (1 : K)
    let W := φ.ker
    have dimW : Module.finrank K W = n := by
      have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hφ.2
      change Module.finrank K (LinearMap.ker φ) = n
      omega
    have hW (x : V) (hx : x ∈ W) : T x ∈ W := by
      change φ (T x) = 0
      have ht := LinearMap.congr_fun hφ.apply_eq_smul x
      simpa [LinearMap.dualMap_apply,show φ x = 0 from hx] using ht
    obtain ⟨b,hb⟩ := ih W dimW (T.restrict hW)
    have li (c : K) (x : V) (hx : x ∈ W) (he : c • y + x = 0) : c = 0 := by
      simpa [map_add,hy,show φ x = 0 from hx] using congrArg φ he
    have sp (x : V) : ∃ c : K, x+c • y ∈ W := ⟨-φ x,by change φ (x+_) = 0; simp [hy]⟩
    let B := Module.Basis.mkFinSnoc b y li sp
    have incl (i : Fin n) : B i.castSucc = (b i).val := by simp [B,Module.Basis.coe_mkFinSnoc]
    have repr (i : Fin n) : (B.coord i.castSucc).comp W.subtype = b.coord i := by
      apply b.ext
      intro j
      simp [Module.Basis.coord_apply,← incl, Finsupp.single_apply]
    have last : (B.coord (Fin.last n)).comp W.subtype = 0 := by
      apply b.ext
      intro j
      simp [Module.Basis.coord_apply,← incl]
    refine ⟨B,fun {i j} hj => ?_⟩
    induction j using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last i) hj)
    | cast j =>
      rw [LinearMap.toMatrix_apply,incl]
      let z := (T.restrict hW) (b j)
      change B.coord i z.val = 0
      induction i using Fin.lastCases with
      | last => exact LinearMap.congr_fun last z
      | cast i =>
        apply (LinearMap.congr_fun (repr i) z).trans
        simpa only [LinearMap.toMatrix_apply,Module.Basis.coord_apply,z] using hb (Fin.castSucc_lt_castSucc_iff.mp hj)

open Set.powersetCard
/-- The compound matrix is multiplicative because it represents the functorial
exterior power in the basis indexed by subsets. -/
noncomputable def compoundRepresentation {G K V : Type*} [Group G] [Field K]
    [AddCommGroup V] [Module K V] {n : ℕ} (b : Basis (Fin n) K V) (r : ℕ)
    (ρ : Representation K G V) : G →* Matrix (Set.powersetCard (Fin n) r) (Set.powersetCard (Fin n) r) K :=
  (LinearMap.toMatrixAlgEquiv (b.exteriorPower r)).toMonoidHom.comp
    { toFun := fun g => exteriorPower.map r (ρ g)
      map_one' := by rw [map_one]; exact exteriorPower.map_id
      map_mul' := fun g h => by rw [map_mul]; exact exteriorPower.map_comp (ρ h) (ρ g) }

theorem compound_entry {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) (r : ℕ) (ρ : Representation K G V) (g : G)
    (I J : Set.powersetCard (Fin n) r) :
    compoundRepresentation b r ρ g I J =
      ((LinearMap.toMatrix b b (ρ g)).submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm J)).det := by
  change LinearMap.toMatrixAlgEquiv (b.exteriorPower r) (exteriorPower.map r (ρ g)) I J = _
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rw [exteriorPower.basis_repr_apply,exteriorPower.basis_apply,
    exteriorPower.map_apply_ιMulti_family,exteriorPower.ιMulti_family,exteriorPower.ιMultiDual_apply_ιMulti]
  rw [← 𝖆                   ]
  apply congrArg 𝔟         
  ext i j
  simp [𝕹                     ,LinearMap.toMatrix_apply,Module.Basis.coord_apply]
/-- In the determinant expansion every off-diagonal permutation would have
to lower at least one weight and raise none. -/
private theorem det_of_strict_weight {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R] [IsDomain R]
    (A : Matrix I I R) (w : I → ℕ) (h : ∀ i j, i ≠ j → A i j ≠ 0 → w i < w j) :
    A.det = ∏ i, A i i := by
  classical
  rw [𝔪               ,𝖕                    1]
  · simp
  · intro σ _ hσ
    suffices he : (∏ i, A (σ i) i) = 0 by simp [he]
    by_contra hn
    have nz := 𝓮.mp                       hn
    have move : ∃ i, σ i ≠ i := by
      by_contra! hfix
      exact hσ (Equiv.ext hfix)
    obtain ⟨i,hi⟩ := move
    have le (j : I) (_ : j ∈ 𝒵          ) : w (σ j) ≤ w j := by
      by_cases hj : σ j = j
      · rw [hj]
      · exact (h _ _ hj (nz j (𝒯               _))).le
    have hh := 𝓼                 le ⟨i,𝒯               _,h _ _ hi (nz i (𝒯               _))⟩
    exact (not_lt_of_ge (Equiv.sum_comp σ w).ge) hh
  · simp

private theorem charpoly_of_strict_weight {I K : Type*} [Fintype I] [DecidableEq I] [Field K]
    (A : Matrix I I K) (w : I → ℕ) (h : ∀ i j, i ≠ j → A i j ≠ 0 → w i < w j) :
    A.charpoly = ∏ i, (𝕥            - 𝕦            (A i i)) := by
  rw [𝖍              ,det_of_strict_weight A.charmatrix w]
  · simp
  · intro i j hij hn
    apply h i j hij
    intro he
    exact hn (by simp [𝖎                ,𝕻                  ,hij,he])

private theorem compound_weight {K : Type*} [Field K] {n r : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (hA : A.IsUpperTriangular) (I J : Set.powersetCard (Fin n) r) (hIJ : I ≠ J)
    (hm : (A.submatrix (ofFinEmbEquiv.symm I) (ofFinEmbEquiv.symm J)).det ≠ 0) :
    (∑ i : Fin r, ((ofFinEmbEquiv.symm I i : Fin n) : ℕ)) <
      ∑ i : Fin r, ((ofFinEmbEquiv.symm J i : Fin n) : ℕ) := by
  classical
  let e := ofFinEmbEquiv.symm I
  let f := ofFinEmbEquiv.symm J
  rw [𝔪               ] at hm
  obtain ⟨σ,_,hn⟩ := Ĉ                                    hm
  have nz (i : Fin r) : A (e (σ i)) (f i) ≠ 0 := by
    intro hz
    apply hn
    have : (∏ j, A (e (σ j)) (f j)) = 0 := 𝔞                   (𝒯               i) hz
    change _ • (∏ j, A (e (σ j)) (f j)) = 0
    rw [this,smul_zero]
  have le (i : Fin r) : e (σ i) ≤ f i := le_of_not_gt fun h => nz i (hA h)
  have strict : ∃ i, e (σ i) < f i := by
    by_contra! hall
    have heq (i) := (le i).antisymm (hall i)
    apply hIJ
    ext x
    change x ∈ I ↔ x ∈ J
    rw [← mem_range_ofFinEmbEquiv_symm_iff_mem I,← mem_range_ofFinEmbEquiv_symm_iff_mem J]
    change x ∈ 𝒸         e ↔ x ∈ 𝒸         f
    constructor
    · rintro ⟨j,rfl⟩
      exact ⟨σ.symm j,by simpa using (heq (σ.symm j)).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨σ j,heq j⟩
  obtain ⟨i,hi⟩ := strict
  have hh := 𝓼                 (s := 𝒵          ) (f := fun j => (e (σ j)).val)
    (g := fun j => (f j).val) (fun j _ => le j) ⟨i,𝒯               _,hi⟩
  exact (Equiv.sum_comp σ (fun j => (e j).val)) ▸ hh

/-- For an upper triangular matrix, the characteristic roots of the compound are the products of the
diagonal entries over the selected subsets, with multiplicity. -/
theorem compound_roots {G K V : Type*} [Group G] [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (b : Basis (Fin n) K V) (r : ℕ) (ρ : Representation K G V) (g : G)
    (htri : (LinearMap.toMatrix b b (ρ g)).IsUpperTriangular) :
    (compoundRepresentation b r ρ g).charpoly.roots = 𝒵.val.map          
      (fun I : Set.powersetCard (Fin n) r => ∏ j : Fin r,
        (LinearMap.toMatrix b b (ρ g)) (ofFinEmbEquiv.symm I j) (ofFinEmbEquiv.symm I j)) := by
  classical
  let A := LinearMap.toMatrix b b (ρ g)
  let B := compoundRepresentation b r ρ g
  let w (I : Set.powersetCard (Fin n) r) := ∑ j : Fin r, ((ofFinEmbEquiv.symm I j : Fin n) : ℕ)
  have ch := charpoly_of_strict_weight B w (fun I J hIJ h => compound_weight A htri I J hIJ
    ((compound_entry b r ρ g I J) ▸ h))
  have diag (I : Set.powersetCard (Fin n) r) : B I I = ∏ j, A (ofFinEmbEquiv.symm I j) (ofFinEmbEquiv.symm I j) := by
    rw [show B I I = _ from compound_entry b r ρ g I I]
    apply 𝖇                              
    exact fun _ _ h => htri ((ofFinEmbEquiv.symm I).strictMono h)
  change B.charpoly.roots = _
  rw [ch,𝔈                    ]
  · simp only [𝔄                       ,𝔉                      ,diag,A]
  · exact 𝓮.mpr                       fun _ _ => 𝔃                          _

end CompoundMatrices

section SpectralLimit
open Filter Topology Polynomial Module
/-- Summing the first-order recurrence bounds every partial sum by the
initial value plus the sum of the forcing terms, divided by 1 - q. -/
private theorem summable_contracting_recurrence (a e : ℕ → ℝ) (q : ℝ)
    (hq : q < 1) (ha : ∀ n, 0 ≤ a n) (he : ∀ n, 0 ≤ e n) (hs : Summable e)
    (step : ∀ n, a (n+1) ≤ q*a n + e n) : Summable a := by
  apply summable_of_sum_range_le ha (c := (a 0 + ∑' n, e n)/(1-q))
  intro n
  have h := 𝒬                 (s := 𝓉            n) (fun i _ => step i)
  rw [𝒲                     , ← 𝒪             ] at h
  have hsums : (∑ i ∈ 𝓉            n, a (i+1)) + a 0 = (∑ i ∈ 𝓉            n, a i) + a n := by
    rw [← 𝖏                     , ← 𝖐                    ]
  have hb := hs.sum_le_tsum (𝓉            n) (fun i _ => he i)
  apply (le_div_iff₀ (by linarith : 0 < 1-q)).mpr
  linarith [ha n]

/-- If a product of linear factors annihilates a vector and all its roots
are smaller in norm than c, the norms of the normalized powers are summable. -/
private theorem summable_scaled_powers {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] (T : Module.End K V) (c : K) (hc : c ≠ 0)
    (s : Multiset K) (low : ∀ a ∈ s, ‖a‖ < ‖c‖) (x : V)
    (hx : (aeval T ((s.map fun a => X - C a).prod)) x = 0) :
    Summable (fun n : ℕ => ‖(c⁻¹)^n • (T^n) x‖) := by
  induction s using 𝓘                     generalizing x with
  | empty =>
    have h : x = 0 := by simpa using hx
    simp [h]
  | cons a s ih =>
    let y := T x - a • x
    have ann : (aeval T ((s.map fun b => X-C b).prod)) y = 0 := by
      rw [𝓨                , 𝓣                 , mul_comm, map_mul, Module.End.mul_apply] at hx
      simpa [y,Module.algebraMap_end_apply] using hx
    have sy := ih (fun b hb => low b (by simp [hb])) y ann
    let u (n : ℕ) := c⁻¹^n • (T^n) x
    let v (n : ℕ) := c⁻¹^n • (T^n) y
    have recur (n : ℕ) : u (n+1) = (a/c) • u n + c⁻¹ • v n := by
      simp only [u,v,y,pow_succ, Module.End.mul_apply, map_sub, map_smul,
        smul_sub, smul_smul,div_eq_mul_inv]
      module
    apply summable_contracting_recurrence (fun n => ‖u n‖) (fun n => ‖c⁻¹‖ * ‖v n‖) ‖a/c‖
    · rw [norm_div,div_lt_one (norm_pos_iff.mpr hc)]
      exact low _ (by simp)
    · exact fun _ => norm_nonneg _
    · exact fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    · exact sy.mul_left _
    · intro n
      rw [recur]
      simpa only [norm_smul] using norm_add_le ((a/c) • u n) (c⁻¹ • v n)

/-- Operator norm convergence follows from convergence on a finite basis. -/
private theorem tendsto_on_basis {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (A : ℕ → V →L[K] V) (P : V →L[K] V) (h : ∀ x : V, Tendsto (fun n => A n x) atTop (𝓝 (P x))) :
    Tendsto A atTop (𝓝 P) := by
  let b := Module.finBasis K V
  let f i := (b.coord i).toContinuousLinearMap
  have expand (T : V →L[K] V) : (∑ i, (f i).smulRight (T (b i))) = T := by
    ext x
    simp only [sum_apply,ContinuousLinearMap.smulRight_apply]
    change (∑ i, (b.repr x i) • T (b i)) = T x
    simpa only [map_sum,map_smul] using congrArg T (b.sum_repr x)
  have hi (i) := ((ContinuousLinearMap.smulRightL K V V (f i)).continuous.tendsto (P (b i))).comp (h (b i))
  have hh := tendsto_finsetSum 𝒵           (fun i _ => hi i)
  change Tendsto (fun n => ∑ i, (f i).smulRight (A n (b i))) atTop (𝓝 (∑ i, (f i).smulRight (P (b i)))) at hh
  simpa only [expand] using hh

/-- Normalized powers converge to a rank-one projection if exactly one root of
the characteristic polynomial has maximal modulus and
this root is simple and nonzero. -/
theorem limit_of_dominant_simple_root {K V : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [IsAlgClosed K] [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (T : Module.End K V) (c : K) (hc : c ≠ 0) (s : Multiset K)
    (hs : T.charpoly.roots = c ::ₘ s) (low : ∀ a ∈ s, ‖a‖ < ‖c‖) :
    ∃ (φ : V →L[K] K) (v : V), φ v = 1 ∧ T v = c • v ∧
      Tendsto (fun n : ℕ => (c⁻¹^n) • (LinearMap.toContinuousLinearMap (T^n : Module.End K V))) atTop (𝓝 (φ.smulRight v)) := by
  classical
  have hnot : c ∉ s := fun h => (lt_irrefl _) (low c h)
  have hroot : c ∈ T.charpoly.roots := hs ▸ 𝕨                      _ _
  have heig := (T.hasEigenvalue_iff_isRoot_charpoly c).mpr ((mem_roots T.charpoly_monic.ne_zero).mp hroot)
  obtain ⟨v,hv⟩ := heig.exists_hasEigenvector
  have hdim : Module.finrank K (T.eigenspace c) = 1 := by
    have h := T.finrank_eigenspace_le c
    rw [← 𝕠                     ,hs] at h
    have hp := Submodule.one_le_finrank_iff.mpr heig
    exact le_antisymm (by simpa [𝕪.mpr                      hnot] using h) hp
  let q : K[X] := (s.map fun a => X-C a).prod
  have eval_ne (t : Multiset K) (ht : c ∉ t) : ((t.map fun a => X-C a).prod).eval c ≠ 0 := by
    induction t using 𝓘                     with
    | empty => simp
    | cons a t ih =>
      simp only [𝓨                ,𝓣                 ,eval_mul,eval_sub,eval_X,eval_C]
      exact mul_ne_zero (sub_ne_zero.mpr (fun h => ht (by simp [h]))) (ih fun h => ht (by simp [h]))
  have hq : q.eval c ≠ 0 := eval_ne s hnot
  have fac : T.charpoly = (X-C c)*q := by
    rw [(IsAlgClosed.splits T.charpoly).eq_prod_roots_of_monic T.charpoly_monic,hs]
    simp only [𝓨                ,𝓣                 ,q]
  have inLine (x : V) : (aeval T q) x ∈ T.eigenspace c := by
    have h := T.aeval_self_charpoly
    rw [fac,map_mul] at h
    apply Module.End.mem_eigenspace_iff.mpr
    exact sub_eq_zero.mp (by simpa [Module.End.mul_apply,Module.algebraMap_end_apply]
      using LinearMap.congr_fun h x)
  obtain ⟨d,hd⟩ := Module.Projective.exists_dual_eq_one K hv.2
  let φ := ((q.eval c)⁻¹ • (d.comp (aeval T q))).toContinuousLinearMap
  have φval (x : V) : φ x = (q.eval c)⁻¹ * d ((aeval T q) x) := rfl
  have one : φ v = 1 := by
    simp only [φval, Module.End.aeval_apply_of_hasEigenvector hv, map_smul,hd,smul_eq_mul,mul_one]
    exact inv_mul_cancel₀ hq
  refine ⟨φ,v,one,hv.apply_eq_smul,tendsto_on_basis _ _ fun x => ?_⟩
  have hin := inLine x
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hdim hv.1 hv.2] at hin
  obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hin
  have ann : aeval T q (x - φ x • v) = 0 := by
    rw [map_sub,map_smul,Module.End.aeval_apply_of_hasEigenvector hv,φval,← ha,map_smul,hd]
    simp [smul_smul,hq,mul_comm]
  have hlim := (summable_scaled_powers T c hc s low _ ann).tendsto_atTop_zero
  have hlim' := tendsto_zero_iff_norm_tendsto_zero.mpr hlim
  have eqn (n : ℕ) : c⁻¹^n • (T^n) (x-φ x • v) = c⁻¹^n • (T^n) x - φ x • v := by
    rw [map_sub,map_smul,hv.pow_apply,smul_sub,smul_smul,smul_smul]
    congr 2
    rw [inv_pow]
    field_simp [hc]
  change Tendsto (fun n : ℕ => c⁻¹^n • (T^n) x) atTop (𝓝 (φ x • v))
  simpa only [eqn,sub_add_cancel,zero_add] using hlim'.add_const (φ x • v)

end SpectralLimit


/-- Re-embed the coefficient field of the group together with the given roots.
The group law and the two root identities survive the field change. -/
theorem transport_mixed_eigenvalues {G : Type*} [Group G] [𝒢        G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℂ) (g : G) (z w : ℂ)
    (hz : z ∈ (ρ g).val.charpoly.roots) (hw : w ∈ (ρ g).val.charpoly.roots)
    (hn : ¬ IsOfFinOrder (z/w)) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F) (_ : IsAlgClosed F)
      (π : G →* Matrix.GeneralLinearGroup (Fin n) F) (a b : F),
        a ∈ (π g).val.charpoly.roots ∧ b ∈ (π g).val.charpoly.roots ∧ ‖b‖ < ‖a‖ := by
  classical
  obtain ⟨K₀,hK₀,hentries⟩ := fg_matrix_coefficients ρ
  let K := K₀ ⊔ IntermediateField.adjoin ℚ ({z,w} : Set ℂ)
  have hK : K.FG := IntermediateField.fg_sup hK₀ (IntermediateField.fg_adjoin_of_finite (by simp))
  have hm {t : ℂ} (h : t ∈ ({z,w} : Set ℂ)) : t ∈ K :=
    (le_sup_right : IntermediateField.adjoin ℚ ({z,w} : Set ℂ) ≤ K) (IntermediateField.subset_adjoin ℚ _ h)
  let a : K := ⟨z,hm (by simp)⟩
  let b : K := ⟨w,hm (by simp)⟩
  let M (h : G) : Matrix (Fin n) (Fin n) K := fun i j =>
    ⟨(ρ h).val i j,(le_sup_left : K₀ ≤ K) (hentries h i j)⟩
  have mval (h : G) : (M h).map (algebraMap K ℂ) = (ρ h).val := rfl
  let p : G →* Matrix (Fin n) (Fin n) K :=
    { toFun := M
      map_one' := by
        apply 𝔘                    (algebraMap K ℂ).injective
        change (M 1).map (algebraMap K ℂ) = (1 : Matrix (Fin n) (Fin n) K).map (algebraMap K ℂ)
        rw [mval,map_one,Units.val_one,𝖃              _ (map_zero _) (map_one _)]
      map_mul' := fun h j => by
        apply 𝔘                    (algebraMap K ℂ).injective
        simp only [𝖄              (f := algebraMap K ℂ),mval,map_mul,Units.val_mul] }
  have nz (t : ℂ) (h : t ∈ (ρ g).val.charpoly.roots) : t ≠ 0 := by
    intro he
    have hz' := 𝖂                                      (𝓭.mp                     h).2
    rw [he, spectrum.zero_mem_iff] at hz'
    exact hz' (ρ g).isUnit
  have hnK : ¬ IsOfFinOrder (a/b) := by
    intro h
    obtain ⟨m,hm,hh⟩ := h.exists_pow_eq_one
    exact hn (isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,congrArg Subtype.val hh⟩)
  have topfg : (⊤ : IntermediateField ℚ K).FG := by
    apply IntermediateField.fg_top_iff.mpr
    have transfer (α β : Algebra ℚ K) (h : @𝔐                     ℚ K _ _ α) :
        @𝔐                     ℚ K _ _ β := (Subsingleton.elim α β) ▸ h
    exact transfer _ _ (IntermediateField.essFiniteType_iff.mpr hK)
  obtain ⟨F,_,_,_,σ,hs⟩ := fg_field_detects_nontorsion topfg (a/b)
    (div_ne_zero (fun h => nz z hz (congrArg Subtype.val h)) (fun h => nz w hw (congrArg Subtype.val h))) hnK
  let π := (𝓪                             σ).comp p.toHomUnits
  have pm : (π g).val = (M g).map σ := rfl
  have root (v : K) (h : v.val ∈ (ρ g).val.charpoly.roots) : σ v ∈ (π g).val.charpoly.roots := by
    rw [pm,𝓷                  ]
    apply (𝕘                    ((M g).charpoly_monic.map σ).ne_zero).mpr
    apply Polynomial.IsRoot.map
    rw [← mval g,𝓷                  ] at h
    exact (𝓭.mp                     h).2.of_map (algebraMap K ℂ).injective
  refine ⟨F,inferInstance,inferInstance,inferInstance,π,σ a,σ b,root a hz,root b hw,?_⟩
  have hnz : σ b ≠ 0 := (map_ne_zero σ).mpr fun h => nz w hw (congrArg Subtype.val h)
  rwa [map_div₀,norm_div,one_lt_div (norm_pos_iff.mpr hnz)] at hs

/-- Translating the functions themselves retains an infinite image as soon as
one function takes infinitely many values. -/
theorem representation_of_translates (W : Submodule ℝ (G → ℝ)) [Module.Finite ℝ W]
    (hW : ∀ g : G, ∀ f ∈ W, (fun x => f (x*g)) ∈ W)
    (f : W) (hf : (𝒸         f.val).Infinite) :
    ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ), Infinite ρ.range := by
  classical
  let shift (g : G) (v : W) : W := ⟨fun x => v.val (x*g), hW g v.val v.property⟩
  let action : G →* (W ≃ₗ[ℝ] W) := {
    toFun := fun g => {
      toFun := shift g
      invFun := shift g⁻¹
      left_inv := fun v => Subtype.ext (funext fun x => by simp [shift, mul_assoc])
      right_inv := fun v => Subtype.ext (funext fun x => by simp [shift, mul_assoc])
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    map_one' := by ext v x; change v.val (x*1) = _; rw [mul_one]; rfl
    map_mul' := by intro g h; ext v x; change v.val (x*(g*h)) = v.val ((x*g)*h); rw [mul_assoc] }
  let b := Module.finBasis ℝ W
  let e := (𝓦                                b).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ W)
  let ρ := e.symm.toMonoidHom.comp action
  refine ⟨_, ρ, ?_⟩
  by_contra! hfin
  let evalAtOne (M : ρ.range) := (e M.val f).val 1
  apply hf
  apply (𝓚                evalAtOne).subset
  rintro _ ⟨g,rfl⟩
  use ρ.rangeRestrict g
  change ((e (e.symm (action g))) f).val 1 = f.val g
  rw [e.apply_symm_apply]
  change f.val (1*g) = _
  rw [one_mul]

end Gap
end

section
/- Interfaces for the fixed-group implication from arbitrarily large tripling scales.
   All carriers, including Hilbert spaces, are in Type. The laws are only stated here and are proved below. -/
namespace Gap

open Filter GromovPolynomialGrowth
open scoped Pointwise

variable {G : Type} [Group G]

def Alphabet (T : Finset G) : Prop :=
  1 ∈ T ∧ (∀ x ∈ T, x⁻¹ ∈ T) ∧ Subgroup.closure (T : Set G) = ⊤

def Good [DecidableEq G] (S : Finset G) (C : ℕ) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, (S ^ (3 * n)).card ≤ C * (S ^ n).card

/-- The precise subexponential growth test used in the algebra. -/
def Slow (A : Type) [Group A] : Prop :=
  ∀ {S : Set A}, S.Finite → ∀ {k : ℕ}, 0 < k →
    (∀ n : ℕ, 2 ^ n ≤ GrowthFunction S (k * n)) → False

def Apart (B F : Finset G) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x⁻¹ * y ∈ B → x = y

/-- First index counts good radii, second index is the multiplier. -/
structure Scales (C : ℕ) (A : ℕ → ℕ → Finset G) : Prop where
  unit : ∀ i a, 1 ∈ A i a
  mono : ∀ i a b, a ≤ b → A i a ⊆ A i b
  inv : ∀ i a x, x ∈ A i a → x⁻¹ ∈ A i a
  mul : ∀ i a b x y, x ∈ A i a → y ∈ A i b → x * y ∈ A i (a + b)
  exhaust : ∀ x, ∀ᶠ i in atTop, x ∈ A i 1
  pack : ∀ i a F, F ⊆ A i a → Apart (A i 2) F → F.card ≤ C ^ a
  size : ∀ i a, (A i a).card ≤ C ^ a * (A i 2).card

/-- All pullbacks refer to the very same sequence. -/
def Supply (G : Type) [Group G] (C : ℕ) : Prop :=
  ∃ B : ℕ → ℕ → Finset G, ∀ (H : Type) [Group H] (e : H →* G),
    Function.Injective e → ∃ A : ℕ → ℕ → Finset H, Scales C A ∧
      ∀ i a x, x ∈ A i a ↔ e x ∈ B i a

def Transfer : Prop :=
  ∀ (A B : Type) [Group A] [Group B] (e : A →* B),
    (Function.Injective e → Slow B → Slow A) ∧
    (Function.Surjective e → Slow A → Slow B)

def ScaleLaw : Prop :=
  Transfer ∧ ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G) (C : ℕ),
    Alphabet S → 1 ≤ C → Good S C → Slow G ∧ Supply G C

def Escapes [DecidableEq G] (T : Finset G) (A : ℕ → ℕ → Finset G) : Prop :=
  ∃ J M : ℕ, 0 < M ∧ ∀ k : ℕ, ∃ i ≥ k, ∃ j ≤ J, ∃ R > k,
    T ^ (R - 1) ⊆ A i j ∧ ∃ h ∈ T ^ (M * R), h ∉ A i (j + 8)

def EscapeLaw : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] [Infinite G] (T : Finset G)
    (C : ℕ) (A : ℕ → ℕ → Finset G), Alphabet T → 1 ≤ C → Scales C A → Escapes T A

noncomputable def avg (A : Finset G) (v : G → ℝ) (x : G) : ℝ :=
  (∑ a ∈ A, v (x * a)) / A.card

def shift (y : G) (v : G → ℝ) (x : G) : ℝ := v (y⁻¹ * x)

def Inside (X : Finset G) (v : G → ℝ) : Prop :=
  ∀ x, x ∉ X → v x = 0

noncomputable def dot (A X : Finset G) (v w : G → ℝ) : ℝ :=
  (∑ x ∈ X, v x * w x) / A.card

/-- After averaging, f changes by at least R along a word of length at most M R, everywhere on A. Only fixed
translates have to fit in X eventually. -/
def Windows [DecidableEq G] (T : Finset G) : Prop :=
  ∃ (D : ℝ) (M : ℕ) (R : ℕ → ℕ) (A X : ℕ → Finset G) (f : ℕ → G → ℝ),
    0 < D ∧ 0 < M ∧
    (∀ i, i < R i ∧ (A i).Nonempty ∧ ((X i).card : ℝ) ≤ D * (A i).card) ∧
    (∀ i, ∃ h ∈ T ^ (M * R i), ∀ x ∈ A i,
      (R i : ℝ) ≤ avg (A i) (f i) x - shift h (avg (A i) (f i)) x) ∧
    (∀ y : G, ∃ L : ℝ, ∀ i x, |shift y (f i) x - f i x| ≤ L) ∧
    (∀ y : G, ∀ᶠ i in atTop, Inside (X i) (shift y (f i)) ∧
      Inside (X i) (shift y (avg (A i) (f i))))

def CutLaw : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (T : Finset G)
    (C : ℕ) (A : ℕ → ℕ → Finset G),
    Alphabet T → 1 ≤ C → Scales C A → Escapes T A → Windows T

/-- This polynomial inequality survives both limits and approximation by dense vectors. -/
def TraceBound {V : Type} (D : ℝ) (q p : V → V → ℝ) (k : ℕ) (v : Fin k → V) : Prop :=
  (∑ i, p (v i) (v i)) ^ 2 ≤ D ^ 2 * ∑ i, ∑ j, q (v i) (v j) ^ 2

def EnergyLaw : Prop :=
  ∀ (G : Type) [Group G] [DecidableEq G] (A X : Finset G), A.Nonempty →
    (∀ D : ℝ, 0 < D → (X.card : ℝ) ≤ D * A.card →
      ∀ (k : ℕ) (v : Fin k → G → ℝ), (∀ i, Inside X (v i)) →
        TraceBound D (dot A X) (fun u w => dot A X (avg A u) (avg A w)) k v) ∧
    (∀ (T : Finset G) (M R : ℕ), 0 < M → 0 < R → ∀ h ∈ T ^ (M * R),
      ∀ F : G → ℝ, (∀ a ∈ A, (R : ℝ) ≤ 2 * |shift h F a - F a|) →
        (∀ t ∈ T, Inside X (shift t F - F)) →
        ∃ t ∈ T, 1 ≤ (2 * (M : ℝ)) ^ 2 * dot A X (shift t F - F) (shift t F - F))

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- A symmetric bilinear form that is positive semidefinite. Invariance is not part of this definition. -/
structure Form (q : V → V → ℝ) : Prop where
  symm : ∀ x y, q y x = q x y
  pos : ∀ x, 0 ≤ q x x
  add : ∀ x y z, q (x + y) z = q x z + q y z
  smul : ∀ (r : ℝ) x y, q (r • x) y = r * q x y

def residual (π : G →* V ≃ₗ[ℝ] V) (b : G → V) (w : V) (t : G) : V :=
  b t - (π t w - w)

def Samples (T : Finset G) (π : G →* V ≃ₗ[ℝ] V) (b : G → V)
    (D c : ℝ) (q p : ℕ → V → V → ℝ) : Prop :=
  (∀ i, Form (q i) ∧ Form (p i)) ∧
  (∀ x y, ∃ L : ℝ, ∀ᶠ i in atTop, |q i x y| ≤ L ∧ |p i x y| ≤ L) ∧
  (∀ g x y, ∀ᶠ i in atTop, q i (π g x) (π g y) = q i x y ∧
    p i (π g x) (π g y) = p i x y) ∧
  (∀ k (v : Fin k → V), ∀ᶠ i in atTop, TraceBound D (q i) (p i) k v) ∧
  (∀ w, ∀ᶠ i in atTop, ∃ t ∈ T, 1 ≤ c * p i (residual π b w t) (residual π b w t))

def GramLaw : Prop :=
  EnergyLaw → ∀ (G : Type) [Group G] [DecidableEq G] (T : Finset G), Windows T →
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℝ V)
      (π : G →* V ≃ₗ[ℝ] V) (b : G → V) (D c : ℝ) (q p : ℕ → V → V → ℝ),
      (∀ g h, b (g * h) = b g + π g (b h)) ∧ 0 < D ∧ 0 < c ∧ Samples T π b D c q p

/-- Complete both forms using a common limit. The two maps share a domain. -/
def RealizeLaw : Prop :=
  ∀ (G : Type) [Group G] (T : Finset G) (V : Type) [AddCommGroup V] [Module ℝ V]
    (π : G →* V ≃ₗ[ℝ] V) (b : G → V) (D c : ℝ) (q p : ℕ → V → V → ℝ),
    Samples T π b D c q p →
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F) (_ : CompleteSpace F)
      (u : V →ₗ[ℝ] E) (v : V →ₗ[ℝ] F)
      (σ : G →* E ≃ₗᵢ[ℝ] E) (ρ : G →* F ≃ₗᵢ[ℝ] F),
      DenseRange u ∧ DenseRange v ∧
      (∀ g x, u (π g x) = σ g (u x)) ∧ (∀ g x, v (π g x) = ρ g (v x)) ∧
      (∀ k z, TraceBound D (fun x y => inner ℝ (u x) (u y))
        (fun x y => inner ℝ (v x) (v y)) k z) ∧
      ∀ w, ∃ t ∈ T, 1 ≤ c * ‖v (residual π b w t)‖ ^ 2

def CompactLaw : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (u : V →ₗ[ℝ] E) (v : V →ₗ[ℝ] F), DenseRange u → ∀ D : ℝ, 0 < D →
    (∀ k z, TraceBound D (fun x y => inner ℝ (u x) (u y))
      (fun x y => inner ℝ (v x) (v y)) k z) →
    ∃ U : E →L[ℝ] F, IsCompactOperator U ∧ ∀ x, U (u x) = v x

def Approx {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (ρ : G →* F ≃ₗᵢ[ℝ] F) : Prop :=
  ∀ (s : Finset F) (δ : ℝ), 0 < δ →
    ∃ W : Submodule ℝ F, Module.Finite ℝ W ∧ (∀ g x, x ∈ W → ρ g x ∈ W) ∧
      ∀ x ∈ s, ∃ y ∈ W, ‖x - y‖ < δ

def SpectralLaw : Prop :=
  ∀ (G : Type) [Group G]
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (σ : G →* E ≃ₗᵢ[ℝ] E) (ρ : G →* F ≃ₗᵢ[ℝ] F) (U : E →L[ℝ] F),
    IsCompactOperator U → DenseRange U → (∀ g x, U (σ g x) = ρ g (U x)) → Approx ρ

def ImageRep (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (ρ : G →* Matrix.GeneralLinearGroup (Fin n) ℝ), Infinite ρ.range

def DetectLaw : Prop :=
  ∀ (G : Type) [Group G] (T : Finset G)
    (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (ρ : G →* F ≃ₗᵢ[ℝ] F) (b : G → F) (c : ℝ),
    Approx ρ → (∀ g h, b (g * h) = b g + ρ g (b h)) → 0 < c →
    (∀ w, ∃ t ∈ T, 1 ≤ c * ‖b t - (ρ t w - w)‖ ^ 2) → ImageRep G

def LinearLaw : Prop :=
  Transfer → ∀ (G : Type) [Group G] [Group.FG G],
    Slow G → ImageRep G → HasVirtualIntegerQuotient G

def KernelLaw : Prop :=
  ∀ (G : Type) [Group G] [Group.FG G], Slow G →
    ∀ f : G →* Multiplicative ℤ, Function.Surjective f → Group.FG f.ker

def PeriodLaw : Prop :=
  ∀ (G : Type) [Group G], Slow G →
    ∀ (K : Subgroup G) [K.Normal] [Group.FG K] [Infinite K] [IsMulCommutative K] (t : G),
      ∃ x : K, ¬ IsOfFinOrder x ∧ ∃ m : ℕ, 0 < m ∧ MulAut.conjNormal (t ^ m) x = x

def ExtendLaw : Prop :=
  Transfer → KernelLaw → PeriodLaw →
    ∀ (G : Type) [Group G] [Group.FG G], Slow G →
      ∀ f : G →* Multiplicative ℤ, Function.Surjective f →
        Group.IsVirtuallyNilpotent f.ker → Group.IsVirtuallyNilpotent G

def DescentLaw : Prop :=
  Transfer → KernelLaw →
  (∀ (G : Type) [Group G] [Group.FG G], Slow G →
    ∀ f : G →* Multiplicative ℤ, Function.Surjective f →
      Group.IsVirtuallyNilpotent f.ker → Group.IsVirtuallyNilpotent G) →
  ∀ (C : ℕ), 1 ≤ C →
    (∀ (H : Type) [Group H] [DecidableEq H] [Infinite H] [Group.FG H] (T : Finset H)
      (A : ℕ → ℕ → Finset H), Slow H → Alphabet T → Scales C A → HasVirtualIntegerQuotient H) →
    ∀ (G : Type) [Group G] [Group.FG G], Slow G → Supply G C → Group.IsVirtuallyNilpotent G

end Gap
end

section
/-
# Growth of balls by a bounded factor between n and 3n/2 implies bounded tripling (discrete groups)

Let S be a finite symmetric set containing the identity in a group. R. Tessera and M. Tointon (Small doubling implies small
tripling for balls of large radius, Discrete Analysis 2025:9, Conjecture 1.5) conjecture, for locally compact groups, that
for each ε > 0 a bound |S^⌈(1+ε)n⌉| ≤ K |S^n| at one large n implies |S^(3n)| ≤ C |S^n|, with C depending only on K and ε.
They prove this for ε = 1. The namespace Tri below proves the bound for discrete groups and radii n and n + r with n ≤ 2r.
Groups that are not discrete, and ε < 1/2, are not treated.

CREDIT
Conjecture by R. Tessera and M. Tointon. The covering argument (Separate, Spread) follows section 3 of their article. The
counting of quotients (Sample, Prune, Labels) is a form of the Balog-Szemeredi-Gowers argument, and the popular translations
(Popular, Cover) follow T. Tao's work on sets of small doubling in groups. Proof and Lean text by GPT-6.3 Astra; assembly by
Claude Opus 5.6.
-/

namespace Gap

section
/- Seven finite counting problems. The same sampling and pruning results
are used for two different families of rows. All coefficients are natural. -/

namespace Tri

open scoped Pointwise

universe u

def quota (L : ℕ) : ℕ := 16 * (4 * L) ^ 2

def diffCoeff (L : ℕ) : ℕ := 8 * L * (quota L * L ^ 2) ^ 2

def stepCoeff (R : ℕ) : ℕ := quota R * R

def coverSize (P R : ℕ) : ℕ := stepCoeff R * P * (8 * R)

section Rows

variable {G : Type u} [DecidableEq G]

/-- Count ordered pairs. The threshold uses the original size N throughout. -/
def badCount (W : Finset G) (row : G → Finset G) (N L : ℕ) : ℕ :=
  ∑ x ∈ W, (W.filter fun z => quota L * (row x ∩ row z).card < N).card

/-- Possible intermediate left vertices, with the two codegrees bounded below. -/
def via (X : Finset G) (row : G → Finset G) (L : ℕ) (x y : G) : Finset G :=
  X.filter fun z =>
    X.card ≤ quota L * (row x ∩ row z).card ∧
    X.card ≤ quota L * (row y ∩ row z).card

end Rows

/-- Shared by Labels and Popular. Fibres need only meet a scaled threshold. -/
theorem fiberBound {α β : Type u} [DecidableEq α] (X : Finset α) (Y : Finset β)
    (f : β → α) (N q : ℕ)
    (h : ∀ x ∈ X, N ≤ q * (Y.filter fun y => f y = x).card) :
    X.card * N ≤ q * Y.card := by
  calc
    X.card * N = ∑ _ ∈ X, N := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ ∑ x ∈ X, q * (Y.filter fun y => f y = x).card := Finset.sum_le_sum h
    _ ≤ q * Y.card := by
      rw [← Finset.mul_sum, Finset.sum_card_fiberwise_eq_card_filter]
      exact Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))

section Products

variable {G : Type u} [Group G] [DecidableEq G]

def leftRow (Y : Finset G) (x : G) : Finset G :=
  Y.filter fun t => x⁻¹ * t ∈ Y

def rightRow (D : Finset G) (x : G) : Finset G :=
  (D⁻¹ * D).filter fun t => x * t ∈ D

def hits (A : Finset G) (g : G) : Finset G :=
  A.filter fun b => g * b ∈ A

def popular (A : Finset G) (N q : ℕ) : Finset G :=
  (A * A⁻¹).filter fun g => N ≤ q * (hits A g).card

theorem mem_popular {A : Finset G} {N q : ℕ} {g : G} (hN : 0 < N) :
    g ∈ popular A N q ↔ N ≤ q * (hits A g).card := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_, h⟩⟩
  have hp : 0 < (hits A g).card := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at h
    exact hN.not_ge h
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hp
  obtain ⟨hb', hgb⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_mul.mpr
    ⟨_, hgb, _, Finset.inv_mem_inv hb', mul_inv_cancel_right g b⟩

def separated (F V : Finset G) : Prop :=
  ∀ e ∈ F, ∀ f ∈ F, e ∈ ({f} : Finset G) * V ^ 4 → e = f

end Products

/-- Find a large subset with few bad pairs. The proof takes a column neighbourhood. -/
def SampleLaw : Prop :=
  ∀ {G : Type u} [DecidableEq G] (X Y : Finset G) (row : G → Finset G) (L : ℕ),
    0 < L → 0 < X.card → Y.card ≤ L * X.card →
    (∀ x ∈ X, row x ⊆ Y) → (∀ x ∈ X, X.card ≤ (row x).card) →
    ∃ W ⊆ X, X.card ≤ 4 * L * W.card ∧ 16 * badCount W row X.card L ≤ W.card ^ 2

/-- Discard left vertices with many bad partners. -/
def PruneLaw : Prop :=
  ∀ {G : Type u} [DecidableEq G] (X W : Finset G) (row : G → Finset G) (L : ℕ),
    W ⊆ X → X.card ≤ 4 * L * W.card → 16 * badCount W row X.card L ≤ W.card ^ 2 →
    ∃ D ⊆ X, X.card ≤ 8 * L * D.card ∧
      ∀ x ∈ D, ∀ y ∈ D, X.card ≤ 8 * L * (via X row L x y).card

/-- Bound D⁻¹ * D through two successive sets of popular quotients. -/
def LabelsLaw : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (X Y D : Finset G) (L : ℕ),
    0 < X.card → Y.card ≤ L * X.card →
    (∀ x ∈ D, ∀ y ∈ D, X.card ≤ 8 * L * (via X (leftRow Y) L x y).card) →
    (D⁻¹ * D).card ≤ diffCoeff L * X.card

/-- One good row in the second application gives many popular translations.
Each application of U on the left of D costs at most stepCoeff R. -/
def PopularLaw : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (D : Finset G) (R : ℕ) (x : G),
    0 < R → 0 < D.card → (D⁻¹ * D).card ≤ R * D.card → x ∈ D →
    D.card ≤ 8 * R * (via D (rightRow D) R x x).card →
    ∃ U : Finset G, 1 ∈ U ∧ U⁻¹ = U ∧ D.card ≤ 8 * R * U.card ∧
      ∀ A : Finset G, (A * U * D).card ≤ stepCoeff R * (A * D).card

/-- Turn the one-step bound into a cover and bounds at every power. -/
def CoverLaw : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (D U A : Finset G) (P R : ℕ),
    0 < D.card → 1 ∈ U → U⁻¹ = U → D.card ≤ 8 * R * U.card →
    (∀ B : Finset G, (B * U * D).card ≤ stepCoeff R * (B * D).card) →
    (A * D).card ≤ P * D.card →
    (∃ E : Finset G, E.card ≤ coverSize P R ∧ A ⊆ E * U ^ 2) ∧
      ∀ j : ℕ, (U ^ j).card ≤ stepCoeff R ^ j * D.card

/-- Merge nearby centres, enlarging the symmetric set at each deletion. -/
def SeparateLaw : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (A U E : Finset G) (k : ℕ),
    1 ∈ U → U⁻¹ = U → E.card ≤ k → A ⊆ E * U ^ 2 →
    ∃ F V : Finset G, F.card ≤ k ∧ 1 ∈ V ∧ V⁻¹ = V ∧
      V ⊆ U ^ (2 * 5 ^ k) ∧ A ⊆ F * V ∧ separated F V

/-- A separated cover of the shorter ball controls the target ball. -/
def SpreadLaw : Prop :=
  ∀ {G : Type u} [Group G] [DecidableEq G] (S F V : Finset G) (n r : ℕ),
    1 ∈ S → 1 ∈ V → V⁻¹ = V → n ≤ 2 * r → 2 * F.card ≤ r →
    S ^ r ⊆ F * V → separated F V →
    (S ^ (3 * n)).card ≤ F.card * (V ^ 25).card

end Tri
end

section
/- The seven parts give the bound for discrete groups. They are arguments here and are proved below. -/

namespace Tri

open MeasureTheory
open scoped Pointwise ENNReal

universe u

private def secondRatio (L : ℕ) := diffCoeff L * (8 * L)

private def centres (L : ℕ) := coverSize (L * (8 * L)) (secondRatio L)

private def tripling (L : ℕ) :=
  centres L * stepCoeff (secondRatio L) ^ ((2 * 5 ^ centres L) * 25)

section Finite

variable {G : Type u} [Group G] [DecidableEq G]

/-- For n ≤ 2r, the row of each x in S^n has at least as many elements as S^n. -/
private theorem midpoint (S : Finset G) (h1 : 1 ∈ S) (hi : S⁻¹ = S)
    (n r : ℕ) (hn : n ≤ 2 * r) (x : G) (hx : x ∈ S ^ n) :
    (S ^ n).card ≤ (leftRow (S ^ (n + r)) x).card := by
  have hx' := Finset.pow_subset_pow_right h1 hn hx
  rw [two_mul, pow_add] at hx'
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx'
  have hb' : b⁻¹ ∈ S ^ r := by
    have h := Finset.inv_mem_inv hb
    rwa [← inv_pow, hi] at h
  refine Finset.card_le_card_of_injOn (fun t => a * t) (fun t ht => ?_)
    (fun _ _ _ _ h => mul_left_cancel h)
  rw [Finset.mem_coe, leftRow, Finset.mem_filter, Nat.add_comm n r, pow_add]
  exact ⟨Finset.mul_mem_mul ha ht, by
    simpa only [mul_inv_rev, mul_assoc, inv_mul_cancel_left] using Finset.mul_mem_mul hb' ht⟩

omit [Group G] in
private theorem extract (sample : SampleLaw.{u}) (prune : PruneLaw.{u})
    (X Y : Finset G) (row : G → Finset G) (L : ℕ) (hL : 0 < L)
    (hX : 0 < X.card) (hY : Y.card ≤ L * X.card) (hs : ∀ x ∈ X, row x ⊆ Y)
    (hd : ∀ x ∈ X, X.card ≤ (row x).card) :
    ∃ D ⊆ X, 0 < D.card ∧ X.card ≤ 8 * L * D.card ∧
      ∀ x ∈ D, ∀ y ∈ D, X.card ≤ 8 * L * (via X row L x y).card := by
  obtain ⟨W, hw, hwc, hb⟩ := sample X Y row L hL hX hY hs hd
  obtain ⟨D, hD, hc, hv⟩ := prune X W row L hw hwc hb
  refine ⟨D, hD, ?_, hc, hv⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz, mul_zero] at hc
  exact hX.not_ge hc

private theorem secondDegree (D : Finset G) (x : G) (hx : x ∈ D) :
    D.card ≤ (rightRow D x).card := by
  refine Finset.card_le_card_of_injOn (fun t => x⁻¹ * t) (fun t ht => ?_)
    (fun _ _ _ _ h => mul_left_cancel h)
  exact Finset.mem_filter.mpr
    ⟨Finset.mul_mem_mul (Finset.inv_mem_inv hx) ht, by
      simpa only [Finset.mem_coe, mul_inv_cancel_left] using ht⟩

private theorem getCover (sample : SampleLaw.{u}) (prune : PruneLaw.{u})
    (labels : LabelsLaw.{u}) (popularStep : PopularLaw.{u}) (cover : CoverLaw.{u})
    (S : Finset G) (h1 : 1 ∈ S) (hi : S⁻¹ = S) (n r L : ℕ)
    (hL : 0 < L) (hn : n ≤ 2 * r) (hg : (S ^ (n + r)).card ≤ L * (S ^ n).card) :
    ∃ E U : Finset G, 1 ∈ U ∧ U⁻¹ = U ∧ E.card ≤ centres L ∧ S ^ r ⊆ E * U ^ 2 ∧
      ∀ j : ℕ, (U ^ j).card ≤ stepCoeff (secondRatio L) ^ j * (S ^ n).card := by
  have hX : 0 < (S ^ n).card := Finset.card_pos.mpr ⟨1, Finset.one_mem_pow h1⟩
  obtain ⟨D, hDX, hD, hsize, hv⟩ :=
    extract sample prune (S ^ n) (S ^ (n + r)) (leftRow (S ^ (n + r))) L hL hX hg
      (fun _ _ => Finset.filter_subset _ _) (midpoint S h1 hi n r hn)
  have hr : 0 < secondRatio L := by
    unfold secondRatio diffCoeff quota
    positivity
  have hdiff : (D⁻¹ * D).card ≤ secondRatio L * D.card := by
    rw [secondRatio, mul_assoc]
    exact (labels _ _ D L hX hg hv).trans (Nat.mul_le_mul_left _ hsize)
  obtain ⟨Z, hZD, hZ, _, hv'⟩ :=
    extract sample prune D (D⁻¹ * D) (rightRow D) (secondRatio L) hr hD hdiff
      (fun _ _ => Finset.filter_subset _ _) (secondDegree D)
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hZ
  obtain ⟨U, hu, hui, huc, hstep⟩ :=
    popularStep D _ x hr hD hdiff (hZD hx) (hv' x hx x hx)
  have had : (S ^ r * D).card ≤ L * (8 * L) * D.card := by
    have hsub : S ^ r * D ⊆ S ^ (n + r) := by
      rw [Nat.add_comm, pow_add]
      exact Finset.mul_subset_mul_left hDX
    rw [mul_assoc]
    exact (Finset.card_le_card hsub).trans (hg.trans (Nat.mul_le_mul_left _ hsize))
  obtain ⟨⟨E, he, hcov⟩, hp⟩ := cover D U (S ^ r) _ _ hD hu hui huc hstep had
  exact ⟨E, U, hu, hui, he, hcov, fun j =>
    (hp j).trans (Nat.mul_le_mul_left _ (Finset.card_le_card hDX))⟩

theorem finiteTripling (sample : SampleLaw.{u}) (prune : PruneLaw.{u})
    (labels : LabelsLaw.{u}) (popularStep : PopularLaw.{u}) (cover : CoverLaw.{u})
    (separate : SeparateLaw.{u}) (spread : SpreadLaw.{u})
    (S : Finset G) (h1 : 1 ∈ S) (hi : S⁻¹ = S) (n r L : ℕ)
    (hL : 0 < L) (hn : n ≤ 2 * r) (hlarge : 4 * centres L ≤ n)
    (hg : (S ^ (n + r)).card ≤ L * (S ^ n).card) :
    (S ^ (3 * n)).card ≤ tripling L * (S ^ n).card := by
  obtain ⟨E, U, hu, hui, he, hcov, hp⟩ :=
    getCover sample prune labels popularStep cover S h1 hi n r L hL hn hg
  obtain ⟨F, V, hf, hv, hvi, hsub, hcov', hsep⟩ :=
    separate (S ^ r) U E (centres L) hu hui he hcov
  have hr : 2 * F.card ≤ r := by omega
  have hpow := Finset.card_le_card (Finset.pow_subset_pow_left (n := 25) hsub)
  rw [← pow_mul] at hpow
  rw [tripling, mul_assoc]
  exact (spread S F V n r h1 hv hvi hn hr hcov' hsep).trans
    (Nat.mul_le_mul hf (hpow.trans (hp _)))

end Finite

end Tri
end

section
namespace Tri.Sample

open Tri
open scoped Pointwise

universe u

variable {G : Type u} [DecidableEq G]

private def column {α : Type u} (S : Finset α) (r : α → Finset G) (t : G) : Finset α :=
  S.filter fun x => t ∈ r x

-- Count incidences first for rows, then for intersections indexed by bad pairs.
private theorem sum_columns {α : Type u} (S : Finset α) (Y : Finset G) (r : α → Finset G)
    (hr : ∀ x ∈ S, r x ⊆ Y) :
    ∑ t ∈ Y, (column S r t).card = ∑ x ∈ S, (r x).card := by
  have h := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (s := S) (t := Y) (fun x t => t ∈ r x)
  refine h.symm.trans (Finset.sum_congr rfl fun x hx => ?_)
  rw [Finset.bipartiteAbove, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hr x hx)]

private def badPairs (X : Finset G) (row : G → Finset G) (N L : ℕ) : Finset (G × G) :=
  (X ×ˢ X).filter fun p => quota L * (row p.1 ∩ row p.2).card < N

private theorem count_column (X : Finset G) (row : G → Finset G) (N L : ℕ) (t : G) :
    badCount (column X row t) row N L =
      (column (badPairs X row N L) (fun p => row p.1 ∩ row p.2) t).card := by
  have h : column (badPairs X row N L) (fun p => row p.1 ∩ row p.2) t =
      badPairs (column X row t) row N L := by
    ext p
    simp only [column, badPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_inter,
      and_assoc, and_left_comm, and_comm]
  rw [h]
  simp only [badCount, badPairs, Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

private theorem sum_bad (X Y : Finset G) (row : G → Finset G) (L : ℕ)
    (hr : ∀ x ∈ X, row x ⊆ Y) :
    quota L * (∑ t ∈ Y, badCount (column X row t) row X.card L) ≤ X.card * X.card ^ 2 := by
  let B := badPairs X row X.card L
  let common := fun p : G × G => row p.1 ∩ row p.2
  have hB : B ⊆ X ×ˢ X := Finset.filter_subset _ _
  have hsub (p) (hp : p ∈ B) : common p ⊆ Y :=
    Finset.inter_subset_left.trans (hr p.1 (Finset.mem_product.mp (hB hp)).1)
  simp_rw [count_column]
  rw [sum_columns B Y common hsub, Finset.mul_sum]
  calc
    _ ≤ ∑ _ ∈ B, X.card :=
      Finset.sum_le_sum fun _ hp => Nat.le_of_lt (Finset.mem_filter.mp hp).2
    _ = B.card * X.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
    _ ≤ (X ×ˢ X).card * X.card := Nat.mul_le_mul_right _ (Finset.card_le_card hB)
    _ = X.card * X.card ^ 2 := by rw [Finset.card_product, sq, mul_assoc]

-- A linear score gives a single column meeting both bounds.
private theorem select_column {α : Type u} (Y : Finset α) (w b : α → ℕ) (N L : ℕ)
    (hL : 0 < L) (hN : 0 < N) (hY : Y.card ≤ L * N)
    (hw : N ^ 2 ≤ ∑ t ∈ Y, w t) (hb : quota L * (∑ t ∈ Y, b t) ≤ N * N ^ 2) :
    ∃ t ∈ Y, N ≤ 4 * L * w t ∧ 16 * b t ≤ w t ^ 2 := by
  have hsum : (∑ t ∈ Y, (N ^ 2 + quota L * b t)) < ∑ t ∈ Y, 4 * L * N * w t := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Nat.nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum]
    calc
      _ ≤ L * N * N ^ 2 + N * N ^ 2 := Nat.add_le_add (Nat.mul_le_mul_right _ hY) hb
      _ = (L + 1) * (N * N ^ 2) := by rw [add_mul, one_mul, mul_assoc L]
      _ < 4 * L * (N * N ^ 2) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos hN (Nat.pow_pos hN))
      _ = 4 * L * N * N ^ 2 := (mul_assoc _ _ _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hw
  obtain ⟨t, ht, h⟩ := Finset.exists_lt_of_sum_lt hsum
  have hsize : N ≤ 4 * L * w t := by
    apply Nat.le_of_mul_le_mul_right _ hN
    calc
      N * N = N ^ 2 := (sq N).symm
      _ ≤ 4 * L * N * w t := (Nat.le_add_right _ _).trans h.le
      _ = 4 * L * w t * N := by ac_rfl
  have hc : 0 < (4 * L) ^ 2 := Nat.pow_pos (by omega)
  refine ⟨t, ht, hsize, Nat.le_of_mul_le_mul_right ?_ hc⟩
  calc
    16 * b t * (4 * L) ^ 2 = quota L * b t := by unfold quota; ac_rfl
    _ ≤ 4 * L * N * w t := (Nat.le_add_left _ _).trans h.le
    _ ≤ 4 * L * (4 * L * w t) * w t := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsize)
    _ = w t ^ 2 * (4 * L) ^ 2 := by rw [sq, sq]; ac_rfl

theorem sample : Tri.SampleLaw.{u} := by
  intro G inst X Y row L hL hX hY hr hcard
  have hw : X.card ^ 2 ≤ ∑ t ∈ Y, (column X row t).card := by
    rw [sum_columns X Y row hr]
    calc
      _ = ∑ _ ∈ X, X.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, sq]
      _ ≤ _ := Finset.sum_le_sum hcard
  obtain ⟨t, _, ht⟩ := select_column Y (fun t => (column X row t).card)
    (fun t => badCount (column X row t) row X.card L) X.card L hL hX hY hw
    (sum_bad X Y row L hr)
  exact ⟨column X row t, Finset.filter_subset _ _, ht⟩

end Tri.Sample
end

section
namespace Tri.Prune

open Tri
open scoped Pointwise

universe u

private theorem discarded_bound {G : Type u} {W H : Finset G} (b : G → ℕ)
    (hHW : H ⊆ W) (hH : ∀ x ∈ H, W.card < 4 * b x)
    (hsum : 16 * (∑ x ∈ W, b x) ≤ W.card ^ 2) :
    4 * H.card ≤ W.card := by
  rcases Nat.eq_zero_or_pos W.card with hw | hw
  · have := Finset.card_le_card hHW
    omega
  -- Each discarded row contributes at least a quarter of W to the sum.
  have hcount : H.card * W.card ≤ 4 * (∑ x ∈ W, b x) := by
    calc
      H.card * W.card = ∑ _ ∈ H, W.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
      _ ≤ ∑ x ∈ H, 4 * b x := Finset.sum_le_sum fun x hx => (hH x hx).le
      _ ≤ ∑ x ∈ W, 4 * b x :=
        Finset.sum_le_sum_of_subset_of_nonneg hHW fun _ _ _ => Nat.zero_le _
      _ = _ := (Finset.mul_sum ..).symm
  apply Nat.le_of_mul_le_mul_right _ hw
  calc
    4 * H.card * W.card = 4 * (H.card * W.card) := Nat.mul_assoc ..
    _ ≤ 4 * (4 * (∑ x ∈ W, b x)) := Nat.mul_le_mul_left 4 hcount
    _ = 16 * (∑ x ∈ W, b x) := (Nat.mul_assoc 4 4 _).symm
    _ ≤ W.card * W.card := by rwa [← sq]

theorem prune : Tri.PruneLaw.{u} := by
  intro G _ X W row L hWX hsize hbad
  let B (x : G) := W.filter fun z => quota L * (row x ∩ row z).card < X.card
  let H := W.filter fun x => W.card < 4 * (B x).card
  have hHW : H ⊆ W := Finset.filter_subset _ _
  have scale (m : ℕ) (hm : W.card ≤ 2 * m) : X.card ≤ 8 * L * m := by
    calc
      X.card ≤ 4 * L * W.card := hsize
      _ ≤ 4 * L * (2 * m) := Nat.mul_le_mul_left _ hm
      _ = 8 * L * m := by
        rw [← mul_assoc, mul_right_comm 4 L 2]
        rfl
  refine ⟨W \ H, fun _ hx => hWX (Finset.mem_sdiff.mp hx).1, scale _ ?_, ?_⟩
  · have hH := discarded_bound (fun x => (B x).card) hHW
      (fun _ hx => (Finset.mem_filter.mp hx).2) hbad
    have := Finset.card_sdiff_add_card_eq_card hHW
    omega
  have small (x : G) (hx : x ∈ W \ H) : 4 * (B x).card ≤ W.card := by
    obtain ⟨hxW, hxH⟩ := Finset.mem_sdiff.mp hx
    exact le_of_not_gt fun h => hxH (Finset.mem_filter.mpr ⟨hxW, h⟩)
  intro x hx y hy
  apply scale
  -- Intermediate vertices can come from all of W, including discarded rows.
  have hsub : W \ (B x ∪ B y) ⊆ via X row L x y := by
    intro z hz
    obtain ⟨hzW, hzB⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_filter.mpr ⟨hWX hzW, le_of_not_gt ?_, le_of_not_gt ?_⟩
    · exact fun h => hzB (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨hzW, h⟩)))
    · exact fun h => hzB (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨hzW, h⟩)))
  have hx' := small x hx
  have hy' := small y hy
  have hu := Finset.card_union_le (B x) (B y)
  have hc := Finset.card_le_card_sdiff_add_card (s := W) (t := B x ∪ B y)
  have hv := Finset.card_le_card hsub
  omega

end Tri.Prune
end

section
namespace Tri.Labels

open Tri
open scoped Pointwise

universe u

variable {G : Type u} [Group G] [DecidableEq G]

private theorem card_popular {A : Finset G} {N J : ℕ} (q : ℕ)
    (hN : 0 < N) (hA : A.card ≤ J * N) :
    (popular A N q).card ≤ q * J ^ 2 * N := by
  refine Nat.le_of_mul_le_mul_right ?_ hN
  calc
    (popular A N q).card * N ≤ q * (A ×ˢ A).card := by
      refine fiberBound _ _ (fun p : G × G => p.1 * p.2⁻¹) N q ?_
      intro g hg
      refine ((mem_popular hN).mp hg).trans (Nat.mul_le_mul_left q ?_)
      -- Each hit gives a representation of g, with the hit as second coordinate.
      refine Finset.card_le_card_of_injOn (fun b => (g * b, b)) (fun b hb => ?_)
        (fun _ _ _ _ h => congrArg Prod.snd h)
      obtain ⟨hb', hgb⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hgb, hb'⟩, mul_inv_cancel_right g b⟩
    _ ≤ q * (J * N * (J * N)) := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul_left q (Nat.mul_le_mul hA hA)
    _ = q * J ^ 2 * N * N := by rw [sq]; ac_rfl

-- Common witnesses give distinct hits by left translation.
private theorem popular_of_common {A T : Finset G} {N q : ℕ} {x y : G}
    (hN : 0 < N) (hT : N ≤ q * T.card)
    (h : ∀ t ∈ T, x⁻¹ * t ∈ A ∧ y⁻¹ * t ∈ A) :
    x⁻¹ * y ∈ popular A N q := by
  apply (mem_popular hN).mpr
  refine hT.trans (Nat.mul_le_mul_left q ?_)
  refine Finset.card_le_card_of_injOn (fun t => y⁻¹ * t) (fun t ht => ?_)
    (fun _ _ _ _ he => mul_left_cancel he)
  obtain ⟨hx, hy⟩ := h t ht
  exact Finset.mem_filter.mpr ⟨hy, by simpa only [mul_assoc, mul_inv_cancel_left] using hx⟩

private theorem row_label {Y : Finset G} {N q : ℕ} {x z : G} (hN : 0 < N)
    (h : N ≤ q * (leftRow Y x ∩ leftRow Y z).card) :
    x⁻¹ * z ∈ popular Y N q := by
  refine popular_of_common hN h fun t ht => ?_
  obtain ⟨hx, hz⟩ := Finset.mem_inter.mp ht
  exact ⟨(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hz).2⟩

theorem labels : Tri.LabelsLaw.{u} := by
  intro G _ _ X Y D L hX hY hv
  let F := popular Y X.card (quota L)
  have hF : F.card ≤ quota L * L ^ 2 * X.card := card_popular _ hX hY
  have hsub : D⁻¹ * D ⊆ popular F X.card (8 * L) := by
    intro g hg
    obtain ⟨a, ha, y, hy, rfl⟩ := Finset.mem_mul.mp hg
    obtain ⟨x, hx, rfl⟩ := Finset.mem_inv.mp ha
    refine popular_of_common hX (hv x hx y hy) fun z hz => ?_
    obtain ⟨_, hxz, hyz⟩ := Finset.mem_filter.mp hz
    exact ⟨row_label hX hxz, row_label hX hyz⟩
  exact (Finset.card_le_card hsub).trans (card_popular (8 * L) hX hF)

end Tri.Labels
end

section
namespace Tri.Popular

open Tri
open scoped Pointwise

universe u

variable {G : Type u} [Group G] [DecidableEq G] {D : Finset G}

private theorem inv_popular (hD : 0 < D.card) {q : ℕ} {g : G}
    (hg : g ∈ popular D D.card q) : g⁻¹ ∈ popular D D.card q := by
  apply (mem_popular hD).mpr
  refine ((mem_popular hD).mp hg).trans (Nat.mul_le_mul_left q ?_)
  refine Finset.card_le_card_of_injOn (fun b => g * b) (fun b hb => ?_)
    (fun _ _ _ _ h => mul_left_cancel h)
  obtain ⟨hbD, hgb⟩ := Finset.mem_filter.mp hb
  exact Finset.mem_filter.mpr ⟨hgb, by rwa [inv_mul_cancel_left]⟩

-- A common column t gives the hit zt for the translation xz⁻¹.
private theorem via_le_popular (hD : 0 < D.card) (R : ℕ) (x : G) :
    (via D (rightRow D) R x x).card ≤ (popular D D.card (quota R)).card := by
  refine Finset.card_le_card_of_injOn (fun z => x * z⁻¹) (fun z hz => ?_)
    (fun _ _ _ _ h => inv_injective (mul_left_cancel h))
  apply (mem_popular hD).mpr
  have hrow := (Finset.mem_filter.mp hz).2.1
  refine hrow.trans (Nat.mul_le_mul_left _ ?_)
  refine Finset.card_le_card_of_injOn (fun t => z * t) (fun t ht => ?_)
    (fun _ _ _ _ h => mul_left_cancel h)
  obtain ⟨hx, hz'⟩ := Finset.mem_inter.mp ht
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').2, ?_⟩
  rw [mul_assoc, inv_mul_cancel_left]
  exact (Finset.mem_filter.mp hx).2

private theorem product_bound (hD : 0 < D.card) {R : ℕ}
    (hsize : (D⁻¹ * D).card ≤ R * D.card) (A : Finset G) :
    (A * popular D D.card (quota R) * D).card ≤ stepCoeff R * (A * D).card := by
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    _ ≤ quota R * ((A * D) ×ˢ (D⁻¹ * D)).card := by
      refine fiberBound _ _ (fun p => p.1 * p.2) _ _ ?_
      intro w hw
      obtain ⟨v, hv, d, hd, rfl⟩ := Finset.mem_mul.mp hw
      obtain ⟨a, ha, g, hg, rfl⟩ := Finset.mem_mul.mp hv
      -- Fix w = (ag)d. Each hit b gives a distinct pair with product w.
      refine ((mem_popular hD).mp hg).trans (Nat.mul_le_mul_left _ ?_)
      refine Finset.card_le_card_of_injOn (fun b => (a * (g * b), b⁻¹ * d)) ?_ ?_
      · intro b hb
        obtain ⟨hbD, hgb⟩ := Finset.mem_filter.mp hb
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mul_mem_mul ha hgb, Finset.mul_mem_mul (Finset.inv_mem_inv hbD) hd⟩, ?_⟩
        simp only [mul_assoc, mul_inv_cancel_left]
      · intro b _ c _ h
        exact mul_left_cancel (mul_left_cancel (congrArg Prod.fst h))
    _ = quota R * ((A * D).card * (D⁻¹ * D).card) := by rw [Finset.card_product]
    _ ≤ quota R * ((A * D).card * (R * D.card)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hsize)
    _ = stepCoeff R * (A * D).card * D.card := by unfold stepCoeff; ac_rfl

theorem popularStep : PopularLaw.{u} := by
  intro G _ _ D R x hR hD hsize _ hvia
  refine ⟨popular D D.card (quota R), ?_, ?_,
    hvia.trans (Nat.mul_le_mul_left _ (via_le_popular hD R x)), product_bound hD hsize⟩
  · apply (mem_popular hD).mpr
    have h : hits D 1 = D := by ext b; simp [hits]
    rw [h]
    have hq : 0 < quota R :=
      Nat.mul_pos (by decide) (Nat.pow_pos (Nat.mul_pos (by decide) hR))
    exact Nat.le_mul_of_pos_left _ hq
  · ext g
    rw [Finset.mem_inv']
    exact ⟨fun h => by simpa only [inv_inv] using inv_popular hD h, inv_popular hD⟩

end Tri.Popular
end

section
namespace Tri.Cover

open Tri
open scoped Pointwise

universe u

theorem cover : Tri.CoverLaw.{u} := by
  intro G _ _ D U A P R hD hOne hSymm hSize hStep hAD
  have hD' := Finset.card_pos.mp hD
  constructor
  · have hAU : (A * U).card ≤ coverSize P R * U.card := by
      calc
        (A * U).card ≤ (A * U * D).card := Finset.card_le_card_mul_right hD'
        _ ≤ stepCoeff R * (A * D).card := hStep A
        _ ≤ stepCoeff R * (P * D.card) := Nat.mul_le_mul_left _ hAD
        _ ≤ stepCoeff R * (P * (8 * R * U.card)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSize)
        _ = coverSize P R * U.card := by simp only [coverSize, Nat.mul_assoc]
    obtain ⟨E, _, hE, hCover⟩ :=
      Finset.ruzsa_covering_mul (A := A) (B := U) (K := (coverSize P R : ℝ))
        ⟨1, hOne⟩ (by exact_mod_cast hAU)
    rw [div_eq_mul_inv, hSymm, ← sq] at hCover
    exact ⟨E, by exact_mod_cast hE, hCover⟩
  · intro j
    -- Keep D on the right so the step bound applies at every power.
    refine (Finset.card_le_card_mul_right hD').trans ?_
    induction j with
    | zero => simp only [pow_zero, one_mul, le_refl]
    | succ j ih =>
      rw [pow_succ U, pow_succ' (stepCoeff R), Nat.mul_assoc]
      exact (hStep (U ^ j)).trans (Nat.mul_le_mul_left _ ih)

end Tri.Cover
end

section
namespace Tri.Separate

open Tri
open scoped Pointwise

universe u

variable {G : Type u} [Group G] [DecidableEq G]

-- The translate lost at e is covered by the enlarged translate at f.
private theorem erase_cover {E V : Finset G} {e f : G} (h1 : 1 ∈ V)
    (hf : f ∈ E) (hne : e ≠ f) (hnear : e ∈ ({f} : Finset G) * V ^ 4) :
    E * V ⊆ E.erase e * V ^ 5 := by
  intro x hx
  obtain ⟨a, ha, v, hv, rfl⟩ := Finset.mem_mul.mp hx
  by_cases h : a = e
  · subst a
    obtain ⟨b, hb, z, hz, he⟩ := Finset.mem_mul.mp hnear
    rw [Finset.mem_singleton.mp hb] at he
    have hzv : z * v ∈ V ^ (4 + 1) := by
      rw [pow_succ]
      exact Finset.mul_mem_mul hz hv
    refine Finset.mem_mul.mpr ⟨f, Finset.mem_erase.mpr ⟨hne.symm, hf⟩, z * v, hzv, ?_⟩
    rw [← mul_assoc, he]
  · exact Finset.mul_mem_mul (Finset.mem_erase.mpr ⟨h, ha⟩) (Finset.subset_pow h1 (by decide) hv)

private theorem shrink (A E V : Finset G) (k : ℕ) (h1 : 1 ∈ V) (hs : V⁻¹ = V)
    (hE : E.card ≤ k) (hA : A ⊆ E * V) :
    ∃ F W : Finset G, F.card ≤ k ∧ 1 ∈ W ∧ W⁻¹ = W ∧
      W ⊆ V ^ (5 ^ k) ∧ A ⊆ F * W ∧ separated F W := by
  induction k generalizing E V with
  | zero =>
    refine ⟨E, V, hE, h1, hs, by simp, hA, ?_⟩
    simp [separated, Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)]
  | succ k ih =>
    by_cases hsep : separated E V
    · exact ⟨E, V, hE, h1, hs, Finset.subset_pow h1 (pow_ne_zero _ (by decide)), hA, hsep⟩
    simp only [separated, not_forall] at hsep
    obtain ⟨e, he, f, hf, hnear, hne⟩ := hsep
    have hcard : (E.erase e).card ≤ k := by
      rw [Finset.card_erase_of_mem he]
      omega
    obtain ⟨F, W, hF, hW, hsym, hpow, hcov, hsep'⟩ :=
      ih (E.erase e) (V ^ 5) (Finset.one_mem_pow h1) (by rw [← inv_pow, hs])
        hcard (hA.trans (erase_cover h1 hf hne hnear))
    refine ⟨F, W, Nat.le_succ_of_le hF, hW, hsym, ?_, hcov, hsep'⟩
    rw [pow_succ' (5 : ℕ) k, pow_mul]
    exact hpow

theorem separate : Tri.SeparateLaw.{u} := by
  intro G _ _ A U E k h1 hs hE hA
  rw [pow_mul]
  exact shrink A E (U ^ 2) k (Finset.one_mem_pow h1) (by rw [← inv_pow, hs]) hE hA

end Tri.Separate
end

section
namespace Tri.Spread

open Tri
open scoped Pointwise

universe u

variable {G : Type u} [Group G] [DecidableEq G]
variable {S F V : Finset G} {i j r : ℕ}

private def active (S F V : Finset G) (j : ℕ) : Finset G :=
  F ∩ (S ^ j * V)

private theorem active_mono (hs : 1 ∈ S) (h : i ≤ j) :
    active S F V i ⊆ active S F V j :=
  Finset.inter_subset_inter_left
    (Finset.mul_subset_mul_right (Finset.pow_subset_pow_right hs h))

private theorem active_cover (hs : 1 ∈ S) (hv : V⁻¹ = V) (hc : S ^ r ⊆ F * V)
    (hj : j ≤ r) : S ^ j ⊆ active S F V j * V := by
  intro b hb
  obtain ⟨f, hf, v, hvMem, rfl⟩ := Finset.mem_mul.mp (hc (Finset.pow_subset_pow_right hs hj hb))
  have hinv : v⁻¹ ∈ V := hv ▸ Finset.inv_mem_inv hvMem
  exact Finset.mul_mem_mul (Finset.mem_inter.mpr
    ⟨hf, Finset.mem_mul.mpr ⟨_, hb, _, hinv, mul_inv_cancel_right f v⟩⟩) hvMem

private theorem exists_repeat (hs : 1 ∈ S) (h0 : S ^ 0 ⊆ active S F V 0 * V) :
    ∃ i < F.card, active S F V i = active S F V (i + 1) := by
  obtain ⟨f, hf, _⟩ := Finset.mem_mul.mp (h0 (Finset.one_mem_pow hs))
  by_contra h
  have grow (j : ℕ) (hj : j ≤ F.card) : j + 1 ≤ (active S F V j).card := by
    induction j with
    | zero => exact Finset.card_pos.mpr ⟨f, hf⟩
    | succ j ih =>
      have lt : (active S F V j).card < (active S F V (j + 1)).card := by
        apply lt_of_not_ge
        intro hle
        exact h ⟨j, hj, Finset.eq_of_subset_of_card_le (active_mono hs (Nat.le_succ j)) hle⟩
      exact (Nat.succ_le_succ (ih (Nat.le_of_succ_le hj))).trans lt
  exact (Nat.not_succ_le_self F.card)
    ((grow F.card le_rfl).trans (Finset.card_le_card Finset.inter_subset_left))

-- A block acting on active centres costs two factors of V.
private theorem move {A : Finset G} (h : A * S ^ i ⊆ active S F V i * V) :
    A * active S F V i ⊆ active S F V i * V ^ 2 := by
  calc
    _ ⊆ A * (S ^ i * V) := Finset.mul_subset_mul_left Finset.inter_subset_right
    _ = A * S ^ i * V := (mul_assoc _ _ _).symm
    _ ⊆ active S F V i * V * V := Finset.mul_subset_mul_right h
    _ = _ := by rw [sq, mul_assoc]

private theorem stabilize (hs : 1 ∈ S) (hc : ∀ j ≤ r, S ^ j ⊆ active S F V j * V)
    (sep : separated F V) (hi : i + 1 ≤ r)
    (heq : active S F V i = active S F V (i + 1)) (hj : j ≤ r) :
    active S F V j ⊆ active S F V i := by
  have step : S * active S F V i ⊆ active S F V i * V ^ 2 := by
    apply move
    rw [← pow_succ', heq]
    exact hc _ hi
  induction j with
  | zero => exact active_mono hs (Nat.zero_le i)
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have cover : S ^ j ⊆ active S F V i * V :=
      (hc j hj').trans (Finset.mul_subset_mul_right (ih hj'))
    have near : active S F V (j + 1) ⊆ active S F V i * V ^ 4 := by
      calc
        _ ⊆ S ^ (j + 1) * V := Finset.inter_subset_right
        _ = S * S ^ j * V := by rw [pow_succ']
        _ ⊆ S * (active S F V i * V) * V :=
          Finset.mul_subset_mul_right (Finset.mul_subset_mul_left cover)
        _ = S * active S F V i * V ^ 2 := by rw [sq, ← mul_assoc, ← mul_assoc]
        _ ⊆ active S F V i * V ^ 2 * V ^ 2 := Finset.mul_subset_mul_right step
        _ = _ := by rw [mul_assoc, ← pow_add]
    -- Separation forces each newly reached centre to be an old one.
    intro e he
    obtain ⟨f, hf, v, hvMem, hfv⟩ := Finset.mem_mul.mp (near he)
    have ef := sep e (Finset.mem_of_mem_inter_left he) f (Finset.mem_of_mem_inter_left hf)
      (Finset.mem_mul.mpr ⟨f, Finset.mem_singleton_self f, v, hvMem, hfv⟩)
    exact ef.symm ▸ hf

private theorem blocks {I : Finset G} {d : ℕ} (base : S ^ 0 ⊆ I * V)
    (step : S ^ d * I ⊆ I * V ^ 2) (m : ℕ) : S ^ (m * d) ⊆ I * V ^ (2 * m + 1) := by
  induction m with
  | zero => simpa using base
  | succ m ih =>
    calc
      _ = S ^ d * S ^ (m * d) := by rw [Nat.succ_mul, Nat.add_comm, pow_add]
      _ ⊆ S ^ d * (I * V ^ (2 * m + 1)) := Finset.mul_subset_mul_left ih
      _ = S ^ d * I * V ^ (2 * m + 1) := (mul_assoc _ _ _).symm
      _ ⊆ I * V ^ 2 * V ^ (2 * m + 1) := Finset.mul_subset_mul_right step
      _ = _ := by rw [mul_assoc, ← pow_add, show 2 + (2 * m + 1) = 2 * (m + 1) + 1 by omega]

theorem spread : Tri.SpreadLaw.{u} := by
  intro G _ _ S F V n r hs _ hv hn hr hc sep
  have cover (j : ℕ) (hj : j ≤ r) := active_cover hs hv hc hj
  obtain ⟨i, hi, heq⟩ := exists_repeat hs (cover 0 (Nat.zero_le r))
  have stable (j : ℕ) (hj : j ≤ r) : S ^ j ⊆ active S F V i * V :=
    (cover j hj).trans (Finset.mul_subset_mul_right (stabilize hs cover sep (by omega) heq hj))
  have step : S ^ (r - i) * active S F V i ⊆ active S F V i * V ^ 2 := by
    apply move
    rw [← pow_add, Nat.sub_add_cancel (show i ≤ r by omega)]
    exact stable r le_rfl
  have bound : S ^ (3 * n) ⊆ F * V ^ 25 := by
    calc
      _ ⊆ S ^ (12 * (r - i)) := Finset.pow_subset_pow_right hs (by omega)
      _ ⊆ active S F V i * V ^ 25 := blocks (stable 0 (Nat.zero_le r)) step 12
      _ ⊆ F * V ^ 25 := Finset.mul_subset_mul_right Finset.inter_subset_left
  exact (Finset.card_le_card bound).trans Finset.card_mul_le

end Tri.Spread
end

namespace Tri
open scoped Pointwise

/-- Finite tripling with the seven inputs discharged. -/
theorem bound (L : ℕ) (hL : 0 < L) :
    ∃ A C : ℕ, ∀ (G : Type) [Group G] [DecidableEq G] (S : Finset G),
      1 ∈ S → S⁻¹ = S → ∀ n r : ℕ, n ≤ 2 * r → A ≤ n →
      (S ^ (n + r)).card ≤ L * (S ^ n).card →
      (S ^ (3 * n)).card ≤ C * (S ^ n).card := by
  refine ⟨4 * centres L, tripling L, ?_⟩
  intro G _ _ S hs hi n r hn ha hg
  exact finiteTripling Sample.sample Prune.prune Labels.labels Popular.popularStep
    Cover.cover Separate.separate Spread.spread S hs hi n r L hL hn ha hg

end Tri
end Gap
end

section
/- How H1 follows from the fourteen laws stated above. They are arguments here and are proved in the sections below;
   OMA.solution at the end supplies all of them. -/
namespace Gap

open scoped Pointwise

private theorem imageFromSamples
    (realize : RealizeLaw) (compact : CompactLaw) (spectral : SpectralLaw) (detect : DetectLaw)
    {G : Type} [Group G] (T : Finset G) {V : Type} [AddCommGroup V] [Module ℝ V]
    (π : G →* V ≃ₗ[ℝ] V) (b : G → V) (D c : ℝ) (q p : ℕ → V → V → ℝ)
    (hb : ∀ g h, b (g * h) = b g + π g (b h)) (hD : 0 < D) (hc : 0 < c)
    (hs : Samples T π b D c q p) : ImageRep G := by
  classical
  obtain ⟨E, _, _, _, F, _, _, _, u, v, σ, ρ, hu, hv, hσ, hρ, tr, gap⟩ :=
    realize G T V π b D c q p hs
  obtain ⟨U, hU, he⟩ := compact V E F u v hu D hD tr
  have hd : DenseRange U := by
    apply DenseRange.of_comp (g := u)
    rwa [show U ∘ u = v from funext he]
  have intertwine (g : G) (x : E) : U (σ g x) = ρ g (U x) := by
    refine hu.induction_on (p := fun y => U (σ g y) = ρ g (U y)) x
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a
    rw [← hσ, he, he, hρ]
  let d (g : G) := v (b g)
  refine detect G T F ρ d c (spectral G E F σ ρ U hU hd intertwine) ?_ hc ?_
  · intro g h
    simp only [d, hb, map_add, hρ]
  · let B (t : G) := {w : F | 1 ≤ c * ‖d t - (ρ t w - w)‖ ^ 2}
    have hclosed : IsClosed (⋃ t ∈ T, B t) := by
      refine isClosed_biUnion_finset fun t _ => ?_
      exact isClosed_le (f := fun _ : F => (1 : ℝ))
        (g := fun w : F => c * ‖d t - (ρ t w - w)‖ ^ 2) continuous_const (by fun_prop)
    intro w
    have hw : w ∈ ⋃ t ∈ T, B t := by
      refine hv.induction_on (p := fun y => y ∈ ⋃ t ∈ T, B t) w hclosed ?_
      intro a
      obtain ⟨t, ht, ht'⟩ := gap a
      refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
      simpa only [B, Set.mem_ofPred_eq, d, residual, map_sub, hρ] using ht'
    obtain ⟨t, ht, ht'⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨t, ht, ht'⟩

/-- Bounded tripling at arbitrarily large radii implies virtual nilpotence. The laws that are used are arguments. -/
theorem fromTripling
    (scale : ScaleLaw) (escape : EscapeLaw) (cut : CutLaw) (energy : EnergyLaw)
    (gram : GramLaw) (realize : RealizeLaw) (compact : CompactLaw) (spectral : SpectralLaw)
    (detect : DetectLaw) (linear : LinearLaw) (kernel : KernelLaw) (period : PeriodLaw)
    (extend : ExtendLaw) (descent : DescentLaw)
    {G : Type} [Group G] [DecidableEq G] (S : Finset G) (C : ℕ)
    (hS : Alphabet S) (hC : 1 ≤ C) (good : Good S C) : Group.IsVirtuallyNilpotent G := by
  have : Group.FG G := Group.fg_iff.mpr ⟨S, hS.2.2, S.finite_toSet⟩
  obtain ⟨slow, supply⟩ := scale.2 G S C hS hC good
  refine descent scale.1 kernel (extend scale.1 kernel period) C hC ?_ G slow supply
  intro H _ _ _ _ T A hH hT hA
  have windows := cut H T C A hT hC hA (escape H T C A hT hC hA)
  obtain ⟨V, _, _, π, b, D, c, q, p, hb, hD, hc, hs⟩ := gram energy H T windows
  exact linear scale.1 H hH
    (imageFromSamples realize compact spectral detect T π b D c q p hb hD hc hs)

/-- Use m = n - 1 for both parities. Good scales need only be cofinal. -/
private theorem goodOfFailure {G : Type} [Group G] [DecidableEq G] (S : Finset G)
    (hS : Alphabet S) (K ε : ℝ) (hK : 1 ≤ K) (hε : 1 / 2 ≤ ε)
    (bad : ¬ ∃ N : ℕ, ∀ n ≥ N,
      K * ((S ^ n).card : ℝ) ≤ ((S ^ ⌊(1 + ε) * (n : ℝ)⌋₊).card : ℝ)) :
    ∃ C : ℕ, 1 ≤ C ∧ Good S C := by
  have hi : S⁻¹ = S := by
    ext x
    rw [Finset.mem_inv']
    exact ⟨fun hx => by simpa using hS.2.1 x⁻¹ hx, hS.2.1 x⟩
  let L := ⌈K⌉₊ * S.card
  have hceil : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have hk : 1 ≤ ⌈K⌉₊ := by exact_mod_cast hK.trans hceil
  have hl : 0 < L := Nat.mul_pos hk (Finset.card_pos.mpr ⟨1, hS.1⟩)
  obtain ⟨A, C, bound⟩ := Tri.bound L hl
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro N
  push Not at bad
  obtain ⟨n, hn, hbad⟩ := bad (N + A + 1)
  let m := n - 1
  let r := n / 2
  have hr : (2 : ℝ) * r ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * r ≤ n by omega)
  have hm : m + r ≤ ⌊(1 + ε) * (n : ℝ)⌋₊ := by
    have hm' : (m : ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    have hpos : 0 ≤ (1 + ε) * (n : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    apply (Nat.le_floor_iff hpos).2
    rw [Nat.cast_add]
    nlinarith [mul_le_mul_of_nonneg_right hε (Nat.cast_nonneg (α := ℝ) n)]
  have hsmall : (S ^ (m + r)).card ≤ ⌈K⌉₊ * (S ^ n).card := by
    have ha := Finset.card_le_card (Finset.pow_subset_pow_right hS.1 hm)
    have hb := hbad.le.trans (mul_le_mul_of_nonneg_right hceil
      (Nat.cast_nonneg (α := ℝ) (S ^ n).card))
    exact ha.trans (by exact_mod_cast hb)
  have hstep : (S ^ n).card ≤ S.card * (S ^ m).card := by
    rw [show n = m + 1 by omega, pow_succ']
    exact Finset.card_mul_le
  have hratio : (S ^ (m + r)).card ≤ L * (S ^ m).card := by
    unfold L
    rw [Nat.mul_assoc]
    exact hsmall.trans (Nat.mul_le_mul_left _ hstep)
  exact ⟨m, by omega, (bound G S hS.1 hi m r (by omega) (by omega) hratio).trans
    (Nat.mul_le_mul_right _ (le_max_right _ _))⟩

theorem target
    (scale : ScaleLaw) (escape : EscapeLaw) (cut : CutLaw) (energy : EnergyLaw)
    (gram : GramLaw) (realize : RealizeLaw) (compact : CompactLaw) (spectral : SpectralLaw)
    (detect : DetectLaw) (linear : LinearLaw) (kernel : KernelLaw) (period : PeriodLaw)
    (extend : ExtendLaw) (descent : DescentLaw) : OMA.R_mo_499515_R2.H1 := by
  intro G _ _ hG S h1 hi hgen K ε hK _ hε
  have hS : Alphabet S := ⟨h1, hi, hgen⟩
  by_contra bad
  obtain ⟨C, hC, good⟩ := goodOfFailure S hS K ε hK hε bad
  obtain ⟨N, hnil, hindex⟩ := fromTripling scale escape cut energy gram realize compact spectral
    detect linear kernel period extend descent S C hS hC good
  exact hG ⟨N, hindex, hnil⟩

end Gap
end

section
namespace Gap.ScalePf

open Gap Filter GromovPolynomialGrowth
open scoped Pointwise

-- Adapted from subgroup_degree and polynomial_of_surjection in GROMOV.lean
-- (Open Math Agents, Apache-2.0).
private theorem transferSlow : Transfer := by
  intro A B _ _ e
  constructor
  · intro he hB T hT k hk pack
    apply hB (hT.image e) hk
    intro n
    exact (pack n).trans (Set.ncard_le_ncard_of_injOn e
      (fun _ ha => ball_map e (fun _ ht => Set.mem_image_of_mem e ht) ha)
      he.injOn (cayleyBall_finite (hT.image e) (k * n)))
  · intro he hA T hT k hk pack
    let U := Function.surjInv he '' T
    have hU : U.Finite := hT.image _
    have hT' : e '' U = T := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        rw [Function.surjInv_eq he z]
        exact hz
      · intro hy
        exact ⟨_, Set.mem_image_of_mem _ hy, Function.surjInv_eq he y⟩
    apply hA hU hk
    intro n
    have h := pack n
    rw [← hT'] at h
    exact h.trans ((Set.ncard_le_ncard (lift_ball e U (k * n))
      ((cayleyBall_finite hU _).image e)).trans (Set.ncard_image_le (cayleyBall_finite hU _)))

variable {G H : Type} [Group G] [Group H] [DecidableEq G]
variable {S X : Finset G} {C : ℕ}

private theorem symmetric (hS : Alphabet S) (n : ℕ) : (S ^ n)⁻¹ = S ^ n := by
  have h : S⁻¹ = S := by
    ext x
    rw [Finset.mem_inv']
    exact ⟨fun hx => by simpa using hS.2.1 x⁻¹ hx, hS.2.1 x⟩
  rw [← inv_pow, h]

-- The induction starts with X itself, including when the radius is zero.
private theorem volume (h1 : 1 ∈ X) (hi : X⁻¹ = X) (ht : (X ^ 3).card ≤ C * X.card)
    (a : ℕ) : (X ^ (a + 1)).card ≤ C ^ a * X.card := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Finset.ruzsa_triangle_inequality_mulInv_mulInv_mulInv (X ^ a) X (X ^ 2)
    rw [← inv_pow, hi, ← pow_add, ← pow_succ X a, ← pow_succ X 2] at h
    refine Nat.le_of_mul_le_mul_right ?_ (Finset.card_pos.mpr ⟨1, h1⟩)
    exact (h.trans (Nat.mul_le_mul ih ht)).trans_eq (by rw [pow_succ C]; ac_rfl)

private theorem words (hS : Alphabet S) (m : ℕ) :
    CayleyBall (S : Set G) m ⊆ (↑(S ^ m) : Set G) := by
  rintro _ ⟨l, hl, ha, rfl⟩
  refine Finset.pow_subset_pow_right hS.1 hl ?_
  clear hl
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x ∈ S := by
      rcases ha x (by simp) with h | h
      · exact h
      · simpa using hS.2.1 x⁻¹ h
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact Finset.mul_mem_mul hx (ih fun y hy => ha y (List.mem_cons_of_mem _ hy))

private theorem growthBound (hS : Alphabet S) {T : Set G} {l : ℕ}
    (hl : T ⊆ CayleyBall (S : Set G) l) (m : ℕ) :
    GrowthFunction T m ≤ (S ^ (l * m)).card := by
  exact (Set.ncard_le_ncard ((compare_balls hl m).trans (words hS _))
    (S ^ (l * m)).finite_toSet).trans_eq (Set.ncard_coe_finset _)

private theorem slowOfGood (hS : Alphabet S) (good : Good S C) : Slow G := by
  intro T hT k _ pack
  obtain ⟨l, _, hl⟩ := exists_radius hS.2.2 hT
  -- Fix the multiplier before selecting the good radius.
  let b := S.card
  let a := l * k * (b + 1)
  obtain ⟨n, hn, ht⟩ := good (C ^ a)
  rw [pow_mul'] at ht
  have hvol := volume (Finset.one_mem_pow hS.1) (symmetric hS n) ht a
  have hbase : (S ^ n).card ≤ (2 ^ b) ^ n :=
    Finset.card_pow_le.trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have hC : C ^ a < 2 ^ n := hn.trans_lt Nat.lt_two_pow_self
  apply (pack ((b + 1) * n)).not_gt
  calc
    GrowthFunction T (k * ((b + 1) * n)) ≤ (S ^ (l * (k * ((b + 1) * n)))).card :=
      growthBound hS hl _
    _ = ((S ^ n) ^ a).card := by rw [← pow_mul']; simp only [a, Nat.mul_assoc]
    _ ≤ ((S ^ n) ^ (a + 1)).card := Finset.card_le_card
      (Finset.pow_subset_pow_right (Finset.one_mem_pow hS.1) (Nat.le_succ a))
    _ ≤ C ^ a * (2 ^ b) ^ n := hvol.trans (Nat.mul_le_mul_left _ hbase)
    _ < 2 ^ n * (2 ^ b) ^ n := Nat.mul_lt_mul_of_pos_right hC (by positivity)
    _ = 2 ^ ((b + 1) * n) := by rw [← mul_pow, pow_mul, pow_succ' 2 b]

private theorem packing (e : H →* G) (h1 : 1 ∈ X) (hi : X⁻¹ = X)
    (ht : (X ^ 3).card ≤ C * X.card) (a : ℕ) (F : Finset H)
    (hF : ∀ x ∈ F, e x ∈ X ^ a)
    (sep : ∀ x ∈ F, ∀ y ∈ F, e (x⁻¹ * y) ∈ X ^ 2 → x = y) :
    F.card ≤ C ^ a := by
  refine Nat.le_of_mul_le_mul_right ?_ (Finset.card_pos.mpr ⟨1, h1⟩)
  refine le_trans ?_ (volume h1 hi ht a)
  rw [← Finset.card_product, pow_succ]
  -- The translates e(x)X are disjoint for distinct centres.
  apply Finset.card_le_card_of_injOn (fun p : H × G => e p.1 * p.2)
  · rintro ⟨x, y⟩ hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    exact Finset.mul_mem_mul (hF x hx) hy
  · rintro ⟨x, y⟩ hp ⟨z, w⟩ hq h
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨hz, hw⟩ := Finset.mem_product.mp hq
    change e x * y = e z * w at h
    have he : (e x)⁻¹ * e z = y * w⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul]
      exact h.symm
    have hw' := Finset.inv_mem_inv hw
    rw [hi] at hw'
    have hxz := sep x hx z hz (by
      rw [map_mul, map_inv, he, sq]
      exact Finset.mul_mem_mul hy hw')
    subst z
    exact Prod.ext rfl (mul_left_cancel h)

private theorem sizeOfPacking (U D : Finset H) (h1 : 1 ∈ D)
    (hi : ∀ x ∈ D, x⁻¹ ∈ D) {p : ℕ}
    (bound : ∀ F ⊆ U, Apart D F → F.card ≤ p) : U.card ≤ p * D.card := by
  classical
  let L := U.powerset.filter (Apart D)
  have mem (F : Finset H) : F ∈ L ↔ F ⊆ U ∧ Apart D F := by
    simp only [L, Finset.mem_filter, Finset.mem_powerset]
  have hL : L.Nonempty := ⟨∅, (mem _).mpr ⟨Finset.empty_subset _, by simp [Apart]⟩⟩
  obtain ⟨F, hF, hmax⟩ := Finset.exists_max_image L Finset.card hL
  obtain ⟨hsub, hsep⟩ := (mem F).mp hF
  have cover : U ⊆ F * D := by
    intro x hx
    by_contra miss
    have far (y) (hy : y ∈ F) : y⁻¹ * x ∉ D := fun h =>
      miss (Finset.mem_mul.mpr ⟨y, hy, _, h, mul_inv_cancel_left y x⟩)
    have fresh : x ∉ F := fun h => far x h (by simpa using h1)
    have bigger : Apart D (insert x F) := by
      intro y hy z hz h
      rcases Finset.mem_insert.mp hy with rfl | hyF <;>
        rcases Finset.mem_insert.mp hz with rfl | hzF
      · rfl
      · exact (far z hzF (by simpa only [mul_inv_rev, inv_inv] using hi _ h)).elim
      · exact (far y hyF h).elim
      · exact hsep y hyF z hzF h
    have h := hmax _ ((mem _).mpr ⟨Finset.insert_subset hx hsub, bigger⟩)
    rw [Finset.card_insert_of_notMem fresh] at h
    exact (Nat.not_succ_le_self _) h
  exact (Finset.card_le_card cover).trans
    (Finset.card_mul_le.trans (Nat.mul_le_mul_right _ (bound F hsub hsep)))

private theorem pullbackScales (hS : Alphabet S) (n : ℕ → ℕ) (hn : ∀ i, i ≤ n i)
    (ht : ∀ i, ((S ^ n i) ^ 3).card ≤ C * (S ^ n i).card)
    (e : H →* G) (A : ℕ → ℕ → Finset H)
    (mem : ∀ i a x, x ∈ A i a ↔ e x ∈ (S ^ n i) ^ a) : Scales C A := by
  have unit (i a) : 1 ∈ A i a := by
    rw [mem, map_one]
    exact Finset.one_mem_pow (Finset.one_mem_pow hS.1)
  have inv (i a) (x) (hx : x ∈ A i a) : x⁻¹ ∈ A i a := by
    rw [mem, map_inv]
    have h := Finset.inv_mem_inv ((mem i a x).mp hx)
    rwa [← inv_pow, symmetric hS] at h
  have pack (i a) (F : Finset H) (sub : F ⊆ A i a) (sep : Apart (A i 2) F) :
      F.card ≤ C ^ a :=
    packing e (Finset.one_mem_pow hS.1) (symmetric hS (n i)) (ht i) a F
      (fun x hx => (mem i a x).mp (sub hx))
      (fun x hx y hy h => sep x hx y hy ((mem i 2 _).mpr h))
  refine ⟨unit, ?_, inv, ?_, ?_, pack, fun i a =>
    sizeOfPacking _ _ (unit i 2) (inv i 2) (pack i a)⟩
  · intro i a b hab x hx
    exact (mem i b x).mpr (Finset.pow_subset_pow_right (Finset.one_mem_pow hS.1)
      hab ((mem i a x).mp hx))
  · intro i a b x y hx hy
    rw [mem, map_mul, pow_add]
    exact Finset.mul_mem_mul ((mem i a x).mp hx) ((mem i b y).mp hy)
  · intro x
    obtain ⟨m, hm⟩ := exists_cayleyBall_mem_of_closure_eq_top hS.2.2 (e x)
    filter_upwards [eventually_ge_atTop m] with i hi
    rw [mem, pow_one]
    exact Finset.pow_subset_pow_right hS.1 (hi.trans (hn i)) (words hS m hm)

private theorem supplyOfGood (hS : Alphabet S) (good : Good S C) : Supply G C := by
  choose n hn ht using good
  let B (i a : ℕ) := (S ^ n i) ^ a
  refine ⟨B, ?_⟩
  intro H _ e he
  have fin (i a) := (B i a).finite_toSet.preimage he.injOn
  let A (i a) := (fin i a).toFinset
  have mem (i a x) : x ∈ A i a ↔ e x ∈ B i a := (fin i a).mem_toFinset
  refine ⟨A, pullbackScales hS n hn ?_ e A mem, mem⟩
  intro i
  rw [← pow_mul']
  exact ht i

theorem scale : ScaleLaw := by
  refine ⟨transferSlow, ?_⟩
  intro G _ _ S C hS _ good
  exact ⟨slowOfGood hS good, supplyOfGood hS good⟩

end Gap.ScalePf
end

section
namespace Gap.EscapePf

open Gap Filter
open scoped Pointwise

variable {G : Type} [Group G] [DecidableEq G]
variable {T B : Finset G} {C : ℕ} {A : ℕ → ℕ → Finset G}

private lemma enlarge {F : Finset G} {x : G}
    (hinv : ∀ y ∈ B, y⁻¹ ∈ B) (hF : Apart B F) (hx : x ∉ F * B) :
    Apart B (insert x F) := by
  have far : ∀ y ∈ F, y⁻¹ * x ∉ B := by
    intro y hy h
    exact hx (Finset.mem_mul.mpr ⟨y, hy, _, h, mul_inv_cancel_left y x⟩)
  intro y hy z hz h
  rcases Finset.mem_insert.mp hy with rfl | hyF <;>
    rcases Finset.mem_insert.mp hz with rfl | hzF
  · rfl
  · exact (far z hzF (by simpa only [mul_inv_rev, inv_inv] using hinv _ h)).elim
  · exact (far y hyF h).elim
  · exact hF y hyF z hzF h

-- Each failed cover lets us carry one more separated point to the next level.
private lemma cover {P : ℕ} (X : ℕ → Finset G) (hX : Monotone X)
    (h0 : 1 ∈ X 0) (h1 : 1 ∈ B) (hinv : ∀ y ∈ B, y⁻¹ ∈ B)
    (bound : ∀ F ⊆ X P, Apart B F → F.card ≤ P) :
    ∃ s < P, X (s + 1) ⊆ X s * B := by
  by_contra h
  have build (s : ℕ) (hs : s ≤ P) : ∃ F ⊆ X s, Apart B F ∧ s < F.card := by
    induction s with
    | zero =>
      refine ⟨{1}, Finset.singleton_subset_iff.mpr h0, ?_, by simp⟩
      intro x hx y hy _
      exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    | succ s ih =>
      obtain ⟨F, hF, ha, hc⟩ := ih (Nat.le_of_succ_le hs)
      obtain ⟨x, hx, hout⟩ := Finset.not_subset.mp (show ¬ X (s + 1) ⊆ X s * B from
        fun hsub => h ⟨s, hs, hsub⟩)
      have hfar : x ∉ F * B := fun hm => hout (Finset.mul_subset_mul_right hF hm)
      have hnew : x ∉ F := fun hm => hfar (Finset.mem_mul.mpr ⟨x, hm, 1, h1, mul_one x⟩)
      refine ⟨insert x F, Finset.insert_subset hx (hF.trans (hX (Nat.le_succ s))),
        enlarge hinv ha hfar, ?_⟩
      rw [Finset.card_insert_of_notMem hnew]
      exact Nat.succ_lt_succ hc
  obtain ⟨F, hF, ha, hc⟩ := build P le_rfl
  exact (bound F hF ha).not_gt hc

private lemma word_inv (hT : Alphabet T) {n : ℕ} {x : G} (hx : x ∈ T ^ n) :
    x⁻¹ ∈ T ^ n := by
  have h : T⁻¹ ⊆ T := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_inv.mp hy
    exact hT.2.1 z hz
  refine Finset.pow_subset_pow_left h ?_
  rw [inv_pow]
  exact Finset.inv_mem_inv hx

private lemma word (hT : Alphabet T) (x : G) : ∃ n : ℕ, x ∈ T ^ n := by
  have hx : x ∈ Subgroup.closure (T : Set G) := by rw [hT.2.2]; exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem y hy => exact ⟨1, by rw [pow_one]; exact hy⟩
  | one => exact ⟨0, Finset.one_mem_pow hT.1⟩
  | mul y z _ _ ih ik =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := ik
    exact ⟨m + n, by rw [pow_add]; exact Finset.mul_mem_mul hm hn⟩
  | inv y _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n, word_inv hT hn⟩

private lemma radii [Infinite G] (hT : Alphabet T) (hA : Scales C A) (i : ℕ) :
    ∃ r : ℕ → ℕ, Monotone r ∧ (∀ a, ¬ T ^ r a ⊆ A i a) ∧
      ∀ a l, l < r a → T ^ l ⊆ A i a := by
  have exits (a : ℕ) : ∃ n : ℕ, ¬ T ^ n ⊆ A i a := by
    obtain ⟨x, hx⟩ := (A i a).exists_notMem
    obtain ⟨n, hn⟩ := word hT x
    exact ⟨n, fun h => hx (h hn)⟩
  refine ⟨fun a => Nat.find (exits a), ?_, fun a => Nat.find_spec (exits a), ?_⟩
  · intro a b hab
    exact Nat.find_min' (exits a) (fun h => Nat.find_spec (exits b) (h.trans (hA.mono i a b hab)))
  · intro a l hl
    exact not_not.mp (Nat.find_min (exits a) hl)

-- The first cover shortens the correction u*t. The second shortens the prefix again.
private lemma reset (hT : Alphabet T) (hA : Scales C A) {i m n d : ℕ}
    (ht : T ⊆ A i 1)
    (hsmall : A i 5 ∩ T ^ (m + n) ⊆ T ^ d * A i 2)
    (hbig : T ^ (m + d) ⊆ T ^ m * A i 2) :
    T ^ n ⊆ T ^ m * A i 4 := by
  suffices ∀ l ≤ n, T ^ l ⊆ T ^ m * A i 4 from this n le_rfl
  intro l hl
  induction l with
  | zero =>
    rw [pow_zero]
    intro x hx
    rw [Finset.mem_one.mp hx]
    exact Finset.mem_mul.mpr ⟨1, Finset.one_mem_pow hT.1, 1, hA.unit i 4, one_mul 1⟩
  | succ l ih =>
    intro x hx
    have hx' := Finset.pow_subset_pow_right hT.1 hl hx
    rw [pow_succ] at hx
    obtain ⟨y, hy, t, ht', rfl⟩ := Finset.mem_mul.mp hx
    obtain ⟨p, hp, u, hu, rfl⟩ := Finset.mem_mul.mp (ih (Nat.le_of_succ_le hl) hy)
    have hlen : u * t ∈ T ^ (m + n) := by
      rw [pow_add]
      simpa only [mul_assoc, inv_mul_cancel_left] using
        Finset.mul_mem_mul (word_inv hT hp) hx'
    obtain ⟨v, hv, w, hw, he⟩ := Finset.mem_mul.mp
      (hsmall (Finset.mem_inter.mpr ⟨hA.mul i 4 1 u t hu (ht ht'), hlen⟩))
    have hpv : p * v ∈ T ^ (m + d) := by rw [pow_add]; exact Finset.mul_mem_mul hp hv
    obtain ⟨q, hq, z, hz, hqz⟩ := Finset.mem_mul.mp (hbig hpv)
    refine Finset.mem_mul.mpr ⟨q, hq, z * w, hA.mul i 2 2 z w hz hw, ?_⟩
    rw [← mul_assoc, hqz, mul_assoc, he, mul_assoc]

private lemma first_cover (hT : Alphabet T) (hA : Scales C A) (i : ℕ)
    {r : ℕ → ℕ} (hr : Monotone r) :
    ∃ b : ℕ, 2 ≤ b ∧ b + 24 ≤ 2 + 24 * C ^ 5 ∧
      A i 5 ∩ T ^ r (b + 24) ⊆ T ^ r b * A i 2 := by
  let X := fun s : ℕ => A i 5 ∩ T ^ r (2 + 24 * s)
  have hX : Monotone X := by
    intro s t h x hx
    obtain ⟨ha, ht⟩ := Finset.mem_inter.mp hx
    have hst : 2 + 24 * s ≤ 2 + 24 * t := by omega
    exact Finset.mem_inter.mpr ⟨ha, Finset.pow_subset_pow_right hT.1 (hr hst) ht⟩
  have h0 : 1 ∈ X 0 := Finset.mem_inter.mpr ⟨hA.unit i 5, Finset.one_mem_pow hT.1⟩
  obtain ⟨s, hs, hc⟩ := cover (P := C ^ 5) X hX h0 (hA.unit i 2) (hA.inv i 2)
    (fun F hF => hA.pack i 5 F (hF.trans Finset.inter_subset_left))
  refine ⟨2 + 24 * s, by omega, by omega, ?_⟩
  rw [show 2 + 24 * s + 24 = 2 + 24 * (s + 1) by omega]
  exact hc.trans (Finset.mul_subset_mul_right Finset.inter_subset_right)

private lemma second_cover (hT : Alphabet T) (hA : Scales C A) {i a d L : ℕ}
    (hL : C ^ a ≤ L) (hsub : T ^ (L * d) ⊆ A i a) :
    ∃ m ≤ L * d, T ^ (m + d) ⊆ T ^ m * A i 2 := by
  let X := fun s : ℕ => T ^ (s * d)
  have hX : Monotone X := fun _ _ h =>
    Finset.pow_subset_pow_right hT.1 (Nat.mul_le_mul_right d h)
  obtain ⟨s, hs, hc⟩ := cover (P := L) X hX (Finset.one_mem_pow hT.1)
    (hA.unit i 2) (hA.inv i 2) (fun F hF ha => (hA.pack i a F (hF.trans hsub) ha).trans hL)
  exact ⟨s * d, Nat.mul_le_mul_right d hs.le, by simpa only [X, Nat.add_mul, one_mul] using hc⟩

private lemma compare_radii (hT : Alphabet T) (hC : 1 ≤ C) (hA : Scales C A)
    {i J L : ℕ} (ht : T ⊆ A i 1) (hJ : 2 + 24 * C ^ 5 ≤ J) (hL : C ^ (J + 8) ≤ L)
    {r : ℕ → ℕ} (hr : Monotone r) (hout : ∀ a, ¬ T ^ r a ⊆ A i a)
    (hin : ∀ a l, l < r a → T ^ l ⊆ A i a) :
    ∃ j ≤ J, 2 ≤ j ∧ r (j + 8) ≤ (L + 1) * r j := by
  by_contra h
  have gap (a : ℕ) (ha : 2 ≤ a) (ha' : a ≤ J) : (L + 1) * r a < r (a + 8) :=
    lt_of_not_ge (fun he => h ⟨a, ha', ha, he⟩)
  obtain ⟨b, hb, hb', hc⟩ := first_cover hT hA i hr
  have hshort : T ^ (L * r b) ⊆ A i (b + 8) :=
    hin _ _ (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ L)) (gap b hb (by omega)))
  obtain ⟨m, hm, hmcover⟩ := second_cover hT hA
    ((Nat.pow_le_pow_right hC (show b + 8 ≤ J + 8 by omega)).trans hL) hshort
  have hlen : m + r (b + 16) ≤ r (b + 24) := by
    calc
      m + r (b + 16) ≤ L * r (b + 16) + r (b + 16) :=
        Nat.add_le_add_right (hm.trans (Nat.mul_le_mul_left L (hr (by omega)))) _
      _ = (L + 1) * r (b + 16) := (Nat.succ_mul _ _).symm
      _ ≤ r (b + 24) := (gap (b + 16) (by omega) (by omega)).le
  have hsmall : A i 5 ∩ T ^ (m + r (b + 16)) ⊆ T ^ r b * A i 2 := by
    intro x hx
    obtain ⟨ha, hw⟩ := Finset.mem_inter.mp hx
    exact hc (Finset.mem_inter.mpr ⟨ha, Finset.pow_subset_pow_right hT.1 hlen hw⟩)
  apply hout (b + 16)
  intro x hx
  obtain ⟨p, hp, u, hu, rfl⟩ := Finset.mem_mul.mp (reset hT hA ht hsmall hmcover hx)
  have hp' := hshort (Finset.pow_subset_pow_right hT.1 hm hp)
  exact hA.mono i (b + 8 + 4) (b + 16) (by omega) (hA.mul i (b + 8) 4 p u hp' hu)

theorem escape : EscapeLaw := by
  intro G _ _ _ T C A hT hC hA
  let J := 2 + 24 * C ^ 5
  let L := C ^ (J + 8)
  refine ⟨J, L + 1, Nat.succ_pos _, ?_⟩
  intro k
  have he (F : Finset G) : ∀ᶠ i in atTop, ∀ x ∈ F, x ∈ A i 1 :=
    (eventually_all_finset F).mpr (fun x _ => hA.exhaust x)
  obtain ⟨i, hi, ht, hk⟩ := ((eventually_ge_atTop k).and ((he T).and (he (T ^ k)))).exists
  obtain ⟨r, hr, hout, hin⟩ := radii hT hA i
  obtain ⟨j, hj, hj', hle⟩ := compare_radii hT hC hA (i := i) (J := J) (L := L)
    (fun {x} hx => ht x hx) le_rfl le_rfl hr hout hin
  have hR : k < r j := by
    apply lt_of_not_ge
    intro h
    exact hout j (fun {x} hx => hA.mono i 1 j (by omega)
      (hk x (Finset.pow_subset_pow_right hT.1 h hx)))
  obtain ⟨x, hx, hx'⟩ := Finset.not_subset.mp (hout (j + 8))
  exact ⟨i, hi, j, hj, r j, hR, hin j _ (by omega), x, Finset.pow_subset_pow_right hT.1 hle hx, hx'⟩

end Gap.EscapePf
end

section
namespace Gap.CutPf

open Gap Filter
open scoped Pointwise

variable {G : Type} [Group G] {T : Finset G}
variable {C : ℕ} {A : ℕ → ℕ → Finset G} {i j R : ℕ}

section
variable [DecidableEq G]

private theorem words (hT : Alphabet T) (y : G) :
    ∃ l : ℕ, y ∈ T ^ l ∧ y⁻¹ ∈ T ^ l := by
  have hy : y ∈ Subgroup.closure (T : Set G) := by rw [hT.2.2]; exact Subgroup.mem_top _
  induction hy using Subgroup.closure_induction with
  | mem x hx =>
    exact ⟨1, by rw [pow_one]; exact hx, by rw [pow_one]; exact hT.2.1 x hx⟩
  | one => exact ⟨0, by simp, by simp⟩
  | mul x z _ _ ihx ihz =>
    obtain ⟨m, hx, hx'⟩ := ihx
    obtain ⟨n, hz, hz'⟩ := ihz
    refine ⟨m + n, ?_, ?_⟩
    · rw [pow_add]
      exact Finset.mul_mem_mul hx hz
    · rw [mul_inv_rev, Nat.add_comm, pow_add]
      exact Finset.mul_mem_mul hz' hx'
  | inv x _ ih =>
    obtain ⟨m, hx, hx'⟩ := ih
    exact ⟨m, hx', by rw [inv_inv]; exact hx⟩

-- Distance to B with words acting on the left.
private theorem distance (hT : Alphabet T) {B : Finset G} (hB : 1 ∈ B) :
    ∃ d : G → ℕ, (∀ x, x ∈ T ^ d x * B) ∧ (∀ x ∈ B, d x = 0) ∧
      ∀ (l : ℕ) (y : G), y ∈ T ^ l → ∀ x, d (y * x) ≤ l + d x := by
  have reach (x : G) : ∃ n : ℕ, x ∈ T ^ n * B := by
    obtain ⟨n, hx, _⟩ := words hT x
    exact ⟨n, Finset.subset_mul_left _ hB hx⟩
  let d (x : G) := Nat.find (reach x)
  have hd (x : G) : x ∈ T ^ d x * B := Nat.find_spec (reach x)
  refine ⟨d, hd, ?_, ?_⟩
  · intro x hx
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (reach x) (m := 0) (by simpa using hx))
  · intro l y hy x
    apply Nat.find_min' (reach (y * x))
    rw [pow_add, mul_assoc]
    exact Finset.mul_mem_mul hy (hd x)

private theorem trunc_bound {a b l : ℕ} (R : ℕ) (hab : a ≤ l + b) (hba : b ≤ l + a) :
    |((R - a : ℕ) : ℝ) - ((R - b : ℕ) : ℝ)| ≤ l := by
  simp only [abs_sub_le_iff, sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
  omega

private theorem cutoff (hT : Alphabet T) (s : Scales C A) (small : T ^ (R - 1) ⊆ A i j) :
    ∃ f : G → ℝ, (∀ x ∈ A i 4, f x = R) ∧ Inside (A i (j + 4)) f ∧
      ∀ (l : ℕ) (y : G), y ∈ T ^ l → y⁻¹ ∈ T ^ l → ∀ x, |shift y f x - f x| ≤ l := by
  obtain ⟨d, hd, hz, triangle⟩ := distance hT (s.unit i 4)
  refine ⟨fun x => ((R - d x : ℕ) : ℝ), ?_, ?_, ?_⟩
  · intro x hx
    simp only [hz x hx, Nat.sub_zero]
  · intro x hx
    have h : R ≤ d x := by
      by_contra! hlt
      have hpow := Finset.pow_subset_pow_right hT.1 (show d x ≤ R - 1 by omega)
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp (hd x)
      exact hx (s.mul i j 4 u v (small (hpow hu)) hv)
    simp only [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
  · intro l y hy hy' x
    apply trunc_bound R (triangle l y⁻¹ hy' x)
    simpa only [mul_inv_cancel_left] using triangle l y hy (y⁻¹ * x)

end

variable {f : G → ℝ}

private theorem avg_inside (s : Scales C A) (hf : Inside (A i (j + 4)) f) :
    Inside (A i (j + 6)) (avg (A i 2) f) := by
  intro x hx
  unfold avg
  rw [Finset.sum_eq_zero, zero_div]
  intro a ha
  apply hf
  intro hxa
  apply hx
  have hm := s.mul i (j + 4) 2 _ _ hxa (s.inv i 2 a ha)
  rw [mul_inv_cancel_right] at hm
  exact hm

private theorem avg_height (s : Scales C A) (hf : ∀ x ∈ A i 4, f x = R)
    {x : G} (hx : x ∈ A i 2) : avg (A i 2) f x = R := by
  have hc : ((A i 2).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨x, hx⟩).ne'
  have he : (∑ a ∈ A i 2, f (x * a)) = ∑ _a ∈ A i 2, (R : ℝ) :=
    Finset.sum_congr rfl fun a ha => hf _ (s.mul i 2 2 x a hx ha)
  rw [avg, he, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hc]

-- A moving escape witness separates the average from its translate on A i 2.
private theorem displaced (s : Scales C A) {h : G} (hh : h ∉ A i (j + 8))
    (hf : ∀ x ∈ A i 4, f x = R) (hg : Inside (A i (j + 6)) (avg (A i 2) f))
    (x : G) (hx : x ∈ A i 2) :
    (R : ℝ) ≤ avg (A i 2) f x - shift h (avg (A i 2) f) x := by
  have hout : h⁻¹ * x ∉ A i (j + 6) := by
    intro hin
    apply hh
    have hm := s.mul i 2 (j + 6) _ _ hx (s.inv i (j + 6) _ hin)
    rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, show 2 + (j + 6) = j + 8 by omega] at hm
    exact hm
  exact le_of_eq (by rw [avg_height s hf hx, shift, hg _ hout, sub_zero])

private theorem shift_inside (s : Scales C A) {a b : ℕ} (hab : 1 + a ≤ b)
    {y : G} (hy : y ∈ A i 1) (hf : Inside (A i a) f) : Inside (A i b) (shift y f) := by
  intro x hx
  apply hf (y⁻¹ * x)
  intro hin
  apply hx
  have hm := s.mul i 1 a _ _ hy hin
  rw [mul_inv_cancel_left] at hm
  exact s.mono i _ _ hab hm

theorem cut : CutLaw := by
  intro G _ _ T C A hT hC s esc
  obtain ⟨J, M, hM, witnesses⟩ := esc
  choose i hi j hj R hR small h hword hout using witnesses
  choose f height support slope using fun k => cutoff hT s (small k)
  have havg (k : ℕ) := avg_inside s (support k)
  refine ⟨((C ^ (J + 7) : ℕ) : ℝ), M, R, fun k => A (i k) 2, fun k => A (i k) (J + 7),
    f, ?_, hM, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (pow_pos (show 0 < C from hC) (J + 7))
  · intro k
    refine ⟨hR k, ⟨1, s.unit (i k) 2⟩, ?_⟩
    exact_mod_cast s.size (i k) (J + 7)
  · intro k
    exact ⟨h k, hword k, displaced s (hout k) (height k) (havg k)⟩
  · intro y
    obtain ⟨l, hy, hy'⟩ := words hT y
    exact ⟨l, fun k => slope k l y hy hy'⟩
  · intro y
    have ht : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
    filter_upwards [ht.eventually (s.exhaust y)] with k hy
    have hjk := hj k
    exact ⟨shift_inside s (by omega) hy (support k), shift_inside s (by omega) hy (havg k)⟩

end Gap.CutPf
end

section
namespace Gap.EnergyPf

open Gap
open scoped Pointwise

variable {G : Type} [Group G] {A X : Finset G} {k : ℕ}

-- The translate can run outside X. Enlarge both domains to their union.
private lemma translated_sum (A : Finset G) (y : G) {u : G → ℝ}
    (hu : Inside X u) (hn : ∀ z, 0 ≤ u z) :
    ∑ a ∈ A, u (y * a) ≤ ∑ z ∈ X, u z := by
  classical
  let B := A.image (y * ·)
  calc
    _ = ∑ z ∈ B, u z := (Finset.sum_image (mul_right_injective y).injOn).symm
    _ ≤ ∑ z ∈ B ∪ X, u z :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun z _ _ => hn z)
    _ = _ := (Finset.sum_subset Finset.subset_union_right (fun z _ hz => hu z hz)).symm

private lemma avg_sq (hA : A.Nonempty) {w : G → ℝ} (hw : Inside X w) (y : G) :
    avg A w y ^ 2 ≤ dot A X w w := by
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have h := translated_sum A y (X := X) (u := fun z => w z ^ 2)
    (fun z hz => by simp [hw z hz]) (fun z => sq_nonneg _)
  rw [avg, div_pow, div_le_iff₀ (sq_pos_of_pos hm)]
  calc
    _ ≤ (A.card : ℝ) * ∑ a ∈ A, w (y * a) ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℝ) * ∑ z ∈ X, w z ^ 2 := mul_le_mul_of_nonneg_left h hm.le
    _ = _ := by
      simp only [dot, sq]
      rw [← mul_assoc, div_mul_cancel₀ _ hm.ne', mul_comm]

section
omit [Group G]

private lemma dot_comb (A X : Finset G) (u : Fin k → ℝ) (v : Fin k → G → ℝ)
    (w : G → ℝ) :
    dot A X (fun z => ∑ i, u i * v i z) w = ∑ i, u i * dot A X (v i) w := by
  simp only [dot, Finset.sum_mul, mul_assoc, Finset.sum_div, Finset.mul_sum, ← mul_div_assoc]
  rw [Finset.sum_comm]

private lemma dot_symm (A X : Finset G) (v w : G → ℝ) :
    dot A X v w = dot A X w v := by
  simp only [dot, mul_comm]

private lemma gram_expansion (A X : Finset G) (u : Fin k → ℝ) (v : Fin k → G → ℝ) :
    let w := fun z => ∑ i, u i * v i z
    dot A X w w = ∑ i, ∑ j, u i * u j * dot A X (v i) (v j) := by
  intro w
  rw [dot_comb A X u v w]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dot_symm, dot_comb A X u v (v i), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, dot_symm]

end

private lemma gram_cauchy (u : Fin k → ℝ) (q : Fin k → Fin k → ℝ) :
    (∑ i, ∑ j, u i * u j * q i j) ^ 2 ≤
      (∑ i, u i ^ 2) ^ 2 * ∑ i, ∑ j, q i j ^ 2 := by
  rw [sq (∑ i, u i ^ 2), Finset.sum_mul_sum]
  simpa only [Finset.sum_product, mul_pow] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ ×ˢ Finset.univ)
      (fun p : Fin k × Fin k => u p.1 * u p.2) (fun p => q p.1 p.2)

-- Evaluate the linear combination with coefficients given by the averages at x.
private lemma point_trace (hA : A.Nonempty) (v : Fin k → G → ℝ)
    (hv : ∀ i, Inside X (v i)) (x : G) :
    (∑ i, avg A (v i) x ^ 2) ^ 2 ≤ ∑ i, ∑ j, dot A X (v i) (v j) ^ 2 := by
  let u := fun i => avg A (v i) x
  let w := fun z => ∑ i, u i * v i z
  have hw : Inside X w := fun z hz =>
    Finset.sum_eq_zero fun i _ => by rw [hv i z hz, mul_zero]
  have he : avg A w x = ∑ i, u i ^ 2 := by
    change (∑ a ∈ A, ∑ i, u i * v i (x * a)) / A.card = ∑ i, u i ^ 2
    rw [Finset.sum_comm, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [← Finset.mul_sum, mul_div_assoc, sq, u, avg]
  have h := avg_sq hA hw x
  rw [he, gram_expansion A X u v] at h
  have hc := (pow_le_pow_left₀ (sq_nonneg _) h 2).trans
    (gram_cauchy u (fun i j => dot A X (v i) (v j)))
  change (∑ i, u i ^ 2) ^ 2 ≤ _
  rcases (sq_nonneg (∑ i, u i ^ 2)).eq_or_lt with hz | hp
  · rw [← hz]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [sq ((∑ i, u i ^ 2) ^ 2)] at hc
  exact (mul_le_mul_iff_right₀ hp).mp hc

omit [Group G] in
private lemma sum_trace (hA : A.Nonempty) {D Q : ℝ}
    (hD : (X.card : ℝ) ≤ D * A.card) (hQ : 0 ≤ Q)
    (s : G → ℝ) (hs : ∀ x, s x ^ 2 ≤ Q) :
    ((∑ x ∈ X, s x) / A.card) ^ 2 ≤ D ^ 2 * Q := by
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hm)]
  calc
    _ ≤ (X.card : ℝ) * ∑ x ∈ X, s x ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (X.card : ℝ) * ∑ _x ∈ X, Q :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hs x) (Nat.cast_nonneg _)
    _ = (X.card : ℝ) ^ 2 * Q := by rw [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]
    _ ≤ (D * A.card) ^ 2 * Q :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2) hQ
    _ = _ := by rw [mul_pow, mul_right_comm]

private lemma trace_bound (hA : A.Nonempty) {D : ℝ} (hD : (X.card : ℝ) ≤ D * A.card)
    (v : Fin k → G → ℝ) (hv : ∀ i, Inside X (v i)) :
    TraceBound D (dot A X) (fun u w => dot A X (avg A u) (avg A w)) k v := by
  have he : ∑ i, dot A X (avg A (v i)) (avg A (v i)) =
      (∑ x ∈ X, ∑ i, avg A (v i) x ^ 2) / A.card := by
    simp only [dot, sq, ← Finset.sum_div]
    rw [Finset.sum_comm]
  rw [TraceBound, he]
  exact sum_trace hA hD (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) _ (point_trace hA v hv)

private lemma small_step (hA : A.Nonempty) {v : G → ℝ} (hv : Inside X v)
    {c : ℝ} (h : c ^ 2 * dot A X v v < 1) (y : G) :
    c * (∑ a ∈ A, |v (y * a)|) < A.card := by
  have hm : 0 < (A.card : ℝ) := by exact_mod_cast hA.card_pos
  have ha : Inside X (fun z => |v z|) := fun z hz => by simp [hv z hz]
  have hs := avg_sq hA ha y
  have he : dot A X (fun z => |v z|) (fun z => |v z|) = dot A X v v := by
    simp only [dot, abs_mul_abs_self]
  rw [he] at hs
  rw [← div_lt_one hm, mul_div_assoc]
  apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
  rw [mul_pow, one_pow]
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg c)).trans_lt h

variable [DecidableEq G] {T : Finset G}

-- Appending t to x evaluates the new difference on x⁻¹A.
private lemma word_bound (A : Finset G) (F : G → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (step : ∀ t ∈ T, ∀ y : G,
      c * (∑ a ∈ A, |shift t F (y * a) - F (y * a)|) < A.card)
    (l : ℕ) (z : G) (hz : z ∈ T ^ l) :
    let d := c * (∑ a ∈ A, |shift z F a - F a|)
    d ≤ l * (A.card : ℝ) ∧ (0 < l → d < l * (A.card : ℝ)) := by
  induction l generalizing z with
  | zero =>
    rw [pow_zero, Finset.mem_one] at hz
    simp [hz, shift]
  | succ l ih =>
    rw [pow_succ, Finset.mem_mul] at hz
    obtain ⟨x, hx, t, ht, rfl⟩ := hz
    have h : c * (∑ a ∈ A, |shift (x * t) F a - F a|) < (↑(l + 1) : ℝ) * A.card := by
      calc
        _ ≤ c * ∑ a ∈ A, (|shift t F (x⁻¹ * a) - F (x⁻¹ * a)| +
            |shift x F a - F a|) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) hc
          simp only [shift, mul_inv_rev, mul_assoc]
          exact abs_sub_le _ _ _
        _ < A.card + (l : ℝ) * A.card := by
          rw [Finset.sum_add_distrib, mul_add]
          exact add_lt_add_of_lt_of_le (step t ht x⁻¹) (ih x hx).1
        _ = _ := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact ⟨h.le, fun _ => h⟩

private lemma gap_bound (hA : A.Nonempty) {M R : ℕ} (hM : 0 < M) (hR : 0 < R)
    {h : G} (hh : h ∈ T ^ (M * R)) (F : G → ℝ)
    (hl : ∀ a ∈ A, (R : ℝ) ≤ 2 * |shift h F a - F a|)
    (hs : ∀ t ∈ T, Inside X (shift t F - F)) :
    ∃ t ∈ T, 1 ≤ (2 * (M : ℝ)) ^ 2 * dot A X (shift t F - F) (shift t F - F) := by
  by_contra! hn
  have hw := word_bound A F (c := 2 * (M : ℝ)) (by positivity)
    (fun t ht => small_step hA (hs t ht) (hn t ht)) (M * R) h hh
  apply (hw.2 (Nat.mul_pos hM hR)).not_ge
  calc
    _ = (M : ℝ) * ∑ _a ∈ A, (R : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc, mul_comm (R : ℝ)]
    _ ≤ (M : ℝ) * ∑ a ∈ A, 2 * |shift h F a - F a| :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hl) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, ← mul_assoc, mul_comm (M : ℝ)]

theorem energy : EnergyLaw := by
  intro G _ _ A X hA
  constructor
  · intro D _ hD k v hv
    exact trace_bound hA hD v hv
  · intro T M R hM hR h hh F hl hs
    exact gap_bound hA hM hR hh F hl hs

end Gap.EnergyPf
end

section
namespace Gap.GramPf

open Gap Filter
open scoped Pointwise

noncomputable section

variable {G : Type} [Group G]

private def moveRows (g : G) (v : ℕ → G → ℝ) (i : ℕ) := shift g (v i)

private def diff (f : ℕ → G → ℝ) (g : G) := moveRows g f - f

private def space (f : ℕ → G → ℝ) :=
  Submodule.span ℝ (Set.range (diff f))

private lemma diff_mem (f : ℕ → G → ℝ) (g : G) : diff f g ∈ space f :=
  Submodule.subset_span (Set.mem_range_self (f := diff f) g)

private lemma move_diff (f : ℕ → G → ℝ) (g h : G) :
    moveRows g (diff f h) = diff f (g * h) - diff f g := by
  funext i x
  simp only [moveRows, diff, shift, Pi.sub_apply, mul_inv_rev, mul_assoc]
  abel

private lemma stable (f : ℕ → G → ℝ) (g : G) (v : ℕ → G → ℝ) (hv : v ∈ space f) :
    moveRows g v ∈ space f := by
  unfold space at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨h, rfl⟩ := hv
    rw [move_diff]
    exact (space f).sub_mem (diff_mem f _) (diff_mem f _)
  | zero => exact (space f).zero_mem
  | add _ _ _ _ ha hb => exact (space f).add_mem ha hb
  | smul c _ _ ha => exact (space f).smul_mem c ha

-- Restriction as in representation_of_translates above, with left shifts in every row.
private def action (f : ℕ → G → ℝ) : G →* (space f ≃ₗ[ℝ] space f) where
  toFun g := {
    toFun := fun v => ⟨moveRows g v.val, stable f g _ v.property⟩
    invFun := fun v => ⟨moveRows g⁻¹ v.val, stable f g⁻¹ _ v.property⟩
    left_inv := by
      intro v
      apply Subtype.ext
      funext i x
      simp [moveRows, shift]
    right_inv := by
      intro v
      apply Subtype.ext
      funext i x
      simp [moveRows, shift]
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v i x
    change v.val i ((1 : G)⁻¹ * x) = v.val i x
    simp
  map_mul' := by
    intro g h
    ext v i x
    change v.val i ((g * h)⁻¹ * x) = v.val i (h⁻¹ * (g⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

private def coc (f : ℕ → G → ℝ) (g : G) : space f := ⟨diff f g, diff_mem f g⟩

private lemma coc_mul (f : ℕ → G → ℝ) (g h : G) :
    coc f (g * h) = coc f g + action f g (coc f h) := by
  apply Subtype.ext
  change diff f (g * h) = diff f g + moveRows g (diff f h)
  rw [move_diff, add_comm, sub_add_cancel]

private def row (f : ℕ → G → ℝ) (i : ℕ) : space f →ₗ[ℝ] (G → ℝ) where
  toFun v := v.val i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mean (A : Finset G) : (G → ℝ) →ₗ[ℝ] (G → ℝ) where
  toFun := avg A
  map_add' v w := by
    funext x
    simp only [avg, Pi.add_apply, Finset.sum_add_distrib, add_div]
  map_smul' r v := by
    funext x
    simp only [avg, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum, mul_div_assoc]

private lemma mean_shift (A : Finset G) (g : G) (v : G → ℝ) :
    mean A (shift g v) = shift g (mean A v) := by
  funext x
  change avg A (shift g v) x = avg A v (g⁻¹ * x)
  simp only [avg, shift, mul_assoc]

omit [Group G] in
private lemma dot_form {V : Type} [AddCommGroup V] [Module ℝ V]
    (A X : Finset G) (u : V →ₗ[ℝ] (G → ℝ)) :
    Form (fun v w => dot A X (u v) (u w)) where
  symm v w := by simp only [dot, mul_comm]
  pos v := div_nonneg (Finset.sum_nonneg fun x _ => mul_self_nonneg (u v x)) (by positivity)
  add v w z := by simp only [dot, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, add_div]
  smul r v w := by
    simp only [dot, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [← Finset.mul_sum, mul_div_assoc]

private lemma bounded {f : ℕ → G → ℝ}
    (hb : ∀ y : G, ∃ L : ℝ, ∀ i x, |shift y (f i) x - f i x| ≤ L)
    (v : ℕ → G → ℝ) (hv : v ∈ space f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i x, |v i x| ≤ L := by
  unfold space at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨y, rfl⟩ := hv
    obtain ⟨L, h⟩ := hb y
    exact ⟨L, (abs_nonneg _).trans (h 0 1), h⟩
  | zero => exact ⟨0, le_rfl, by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨L, hL, hl⟩ := hv
    obtain ⟨K, hK, hk⟩ := hw
    exact ⟨L + K, add_nonneg hL hK, fun i x =>
      (abs_add_le (v i x) (w i x)).trans (add_le_add (hl i x) (hk i x))⟩
  | smul r v _ hv =>
    obtain ⟨L, hL, hl⟩ := hv
    refine ⟨|r| * L, mul_nonneg (abs_nonneg _) hL, fun i x => ?_⟩
    change |r * v i x| ≤ _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hl i x) (abs_nonneg _)

private lemma supported {f : ℕ → G → ℝ} {A X : ℕ → Finset G}
    (hs : ∀ y : G, ∀ᶠ i in atTop, Inside (X i) (shift y (f i)) ∧
      Inside (X i) (shift y (avg (A i) (f i))))
    (v : ℕ → G → ℝ) (hv : v ∈ space f) :
    ∀ᶠ i in atTop, Inside (X i) (v i) ∧ Inside (X i) (mean (A i) (v i)) := by
  unfold space at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨g, rfl⟩ := hv
    filter_upwards [hs g, hs 1] with i hg he
    have hid : ∀ u : G → ℝ, shift 1 u = u := by intro u; funext x; simp [shift]
    simp only [hid] at he
    change Inside (X i) (shift g (f i) - f i) ∧ Inside (X i) (mean (A i) (shift g (f i) - f i))
    rw [map_sub, mean_shift]
    constructor
    · intro x hx
      rw [Pi.sub_apply, hg.1 x hx, he.1 x hx, sub_self]
    · intro x hx
      change shift g (avg (A i) (f i)) x - avg (A i) (f i) x = 0
      rw [hg.2 x hx, he.2 x hx, sub_self]
  | zero => exact Eventually.of_forall fun i => by simp [Inside]
  | add v w _ _ hv hw =>
    filter_upwards [hv, hw] with i hv hw
    simp only [Pi.add_apply, map_add]
    exact ⟨fun x hx => by rw [Pi.add_apply, hv.1 x hx, hw.1 x hx, add_zero],
      fun x hx => by rw [Pi.add_apply, hv.2 x hx, hw.2 x hx, add_zero]⟩
  | smul r v _ hv =>
    filter_upwards [hv] with i hv
    simp only [Pi.smul_apply, map_smul]
    exact ⟨fun x hx => by rw [Pi.smul_apply, hv.1 x hx, smul_zero],
      fun x hx => by rw [Pi.smul_apply, hv.2 x hx, smul_zero]⟩

omit [Group G] in
private lemma sum_bound (S : Finset G) (u : G → ℝ) {L : ℝ} (h : ∀ x, |u x| ≤ L) :
    |∑ x ∈ S, u x| ≤ (S.card : ℝ) * L := by
  calc
    _ ≤ ∑ x ∈ S, |u x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ S, L := Finset.sum_le_sum fun x _ => h x
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma mean_bound {A : Finset G} (ha : A.Nonempty) {u : G → ℝ} {L : ℝ}
    (h : ∀ x, |u x| ≤ L) (x : G) : |mean A u x| ≤ L := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  change |(∑ a ∈ A, u (x * a)) / (A.card : ℝ)| ≤ L
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm L]
  exact sum_bound A (fun a => u (x * a)) fun a => h _

private lemma dot_bound {A X : Finset G} {D L K : ℝ} (ha : A.Nonempty)
    (hx : (X.card : ℝ) ≤ D * A.card) {u w : G → ℝ}
    (hl : 0 ≤ L) (hk : 0 ≤ K) (hu : ∀ x, |u x| ≤ L) (hw : ∀ x, |w x| ≤ K) :
    |dot A X u w| ≤ D * (L * K) := by
  have hp : (0 : ℝ) < A.card := by exact_mod_cast ha.card_pos
  rw [dot, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  calc
    _ ≤ (X.card : ℝ) * (L * K) := sum_bound X (fun x => u x * w x) fun x => by
      rw [abs_mul]
      exact mul_le_mul (hu x) (hw x) (abs_nonneg _) hl
    _ ≤ D * A.card * (L * K) := mul_le_mul_of_nonneg_right hx (mul_nonneg hl hk)
    _ = _ := mul_right_comm _ _ _

-- Only the first factor and its translate need to vanish off X.
private lemma dot_shift [DecidableEq G] (A X : Finset G) (g : G) (u w : G → ℝ)
    (hu : Inside X u) (hg : Inside X (shift g u)) :
    dot A X (shift g u) (shift g w) = dot A X u w := by
  let Y := X.image (fun x => g⁻¹ * x)
  unfold dot
  congr 1
  calc
    _ = ∑ x ∈ Y, u x * w x := by
      simp only [Y, Finset.sum_image (mul_right_injective g⁻¹).injOn, shift]
    _ = ∑ x ∈ Y ∪ X, u x * w x := by
      apply Finset.sum_subset Finset.subset_union_left
      intro x _ h
      have hn : g * x ∉ X := fun hx => h (Finset.mem_image.mpr ⟨g * x, hx, inv_mul_cancel_left g x⟩)
      have hz := hg _ hn
      rw [shift, inv_mul_cancel_left] at hz
      rw [hz, zero_mul]
    _ = _ := by
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ h
      rw [hu x h, zero_mul]

private lemma avg_residual (f : ℕ → G → ℝ) (w : space f) (t : G) (i : ℕ) (A : Finset G) :
    mean A (row f i (residual (action f) (coc f) w t)) =
      shift t (mean A (f i) - mean A (w.val i)) - (mean A (f i) - mean A (w.val i)) := by
  change mean A ((shift t (f i) - f i) - (shift t (w.val i) - w.val i)) = _
  rw [map_sub, map_sub, map_sub, mean_shift, mean_shift]
  funext x
  simp only [shift, Pi.sub_apply]
  abel

private lemma displacement {u v : G → ℝ} {R L : ℝ} {h a : G}
    (hd : R ≤ u a - shift h u a) (hb : ∀ x, |v x| ≤ L) (hr : 4 * L ≤ R) :
    R ≤ 2 * |shift h (u - v) a - (u - v) a| := by
  simp only [shift, Pi.sub_apply] at hd ⊢
  have hn := neg_le_abs (u (h⁻¹ * a) - v (h⁻¹ * a) - (u a - v a))
  linarith only [hn, hd, hr, (abs_le.mp (hb a)).2, (abs_le.mp (hb (h⁻¹ * a))).1]

-- The escape word may vary with i. Only the finitely many residuals require support.
private lemma gap [DecidableEq G] (energy : EnergyLaw) (T : Finset G)
    {M : ℕ} (hm : 0 < M) (R : ℕ → ℕ) (A X : ℕ → Finset G) (f : ℕ → G → ℝ)
    (hr : ∀ i, i < R i) (ha : ∀ i, (A i).Nonempty)
    (hd : ∀ i, ∃ h ∈ T ^ (M * R i), ∀ x ∈ A i,
      (R i : ℝ) ≤ avg (A i) (f i) x - shift h (avg (A i) (f i)) x)
    (hs : ∀ v : space f, ∀ᶠ i in atTop, Inside (X i) (mean (A i) (v.val i)))
    (w : space f) {L : ℝ} (hl : ∀ i x, |w.val i x| ≤ L) :
    ∀ᶠ i in atTop, ∃ t ∈ T, 1 ≤ (2 * (M : ℝ)) ^ 2 *
      dot (A i) (X i) (mean (A i) (row f i (residual (action f) (coc f) w t)))
        (mean (A i) (row f i (residual (action f) (coc f) w t))) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * L)
  have ht : ∀ᶠ i in atTop, ∀ t ∈ T,
      Inside (X i) (mean (A i) (row f i (residual (action f) (coc f) w t))) :=
    (eventually_all_finset T).mpr fun t _ => hs (residual (action f) (coc f) w t)
  filter_upwards [ht, eventually_ge_atTop n] with i hi hni
  have hR : 4 * L ≤ (R i : ℝ) := hn.le.trans (by exact_mod_cast hni.trans (hr i).le)
  obtain ⟨h, hh, hx⟩ := hd i
  simp only [avg_residual] at hi ⊢
  refine (energy G (A i) (X i) (ha i)).2 T M (R i) hm ((Nat.zero_le i).trans_lt (hr i)) h hh
    (mean (A i) (f i) - mean (A i) (w.val i)) ?_ hi
  exact fun x hxa => displacement (hx x hxa) (mean_bound (ha i) (hl i)) hR

theorem gram : GramLaw := by
  intro energy G _ _ T windows
  obtain ⟨D, M, R, A, X, f, hD, hM, hrow, hd, hb, hs⟩ := windows
  let q := fun i (v w : space f) => dot (A i) (X i) (v.val i) (w.val i)
  let p := fun i (v w : space f) =>
    dot (A i) (X i) (mean (A i) (v.val i)) (mean (A i) (w.val i))
  have supp (v : space f) := supported hs v.val v.property
  have ha (i) := (hrow i).2.1
  refine ⟨space f, inferInstance, inferInstance, action f, coc f, D, (2 * (M : ℝ)) ^ 2,
    q, p, coc_mul f, hD, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ⟨dot_form (A i) (X i) (row f i), dot_form (A i) (X i) ((mean (A i)).comp (row f i))⟩
  · intro v w
    obtain ⟨L, hL, hl⟩ := bounded hb v.val v.property
    obtain ⟨K, hK, hk⟩ := bounded hb w.val w.property
    refine ⟨D * (L * K), Eventually.of_forall fun i => ?_⟩
    exact ⟨dot_bound (ha i) (hrow i).2.2 hL hK (hl i) (hk i),
      dot_bound (ha i) (hrow i).2.2 hL hK (mean_bound (ha i) (hl i)) (mean_bound (ha i) (hk i))⟩
  · intro g v w
    filter_upwards [supp v, supp (action f g v)] with i hv hg
    refine ⟨dot_shift (A i) (X i) g (v.val i) (w.val i) hv.1 hg.1, ?_⟩
    change dot _ _ (mean (A i) (shift g (v.val i))) (mean (A i) (shift g (w.val i))) = _
    have hg' : Inside (X i) (mean (A i) (shift g (v.val i))) := hg.2
    rw [mean_shift] at hg'
    rw [mean_shift, mean_shift]
    exact dot_shift (A i) (X i) g _ _ hv.2 hg'
  · intro k v
    have hv : ∀ᶠ i in atTop, ∀ j, Inside (X i) ((v j).val i) :=
      eventually_all.mpr fun j => (supp (v j)).mono fun _ h => h.1
    filter_upwards [hv] with i hi
    exact (energy G (A i) (X i) (ha i)).1 D hD (hrow i).2.2 k (fun j => (v j).val i) hi
  · intro w
    obtain ⟨L, _, hl⟩ := bounded hb w.val w.property
    exact gap energy T hM R A X f (fun i => (hrow i).1) ha hd
      (fun v => (supp v).mono fun _ h => h.2) w hl

end

end Gap.GramPf
end

section
namespace Gap.RealizePf

open Gap Filter Topology

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℝ V]

-- Adapted from the pointwise limit in harmonic_of_approximate (GROMOV.lean).
private theorem scalarLimit (U : Ultrafilter ℕ) (f : ℕ → ℝ)
    (h : ∃ L : ℝ, ∀ᶠ i in (U : Filter ℕ), |f i| ≤ L) :
    ∃ a, Tendsto f U (𝓝 a) := by
  obtain ⟨L, hL⟩ := h
  have hmem : ∀ᶠ i in (U : Filter ℕ), f i ∈ Set.Icc (-L) L :=
    hL.mono fun _ hi => abs_le.mp hi
  obtain ⟨a, _, ha⟩ := (isCompact_Icc (a := -L) (b := L)).ultrafilter_le_nhds'
    (U.map f) hmem
  exact ⟨a, ha⟩

private theorem limitForm (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (π : G →* V ≃ₗ[ℝ] V) (q : ℕ → V → V → ℝ) (hq : ∀ i, Form (q i))
    (hb : ∀ x y, ∃ L : ℝ, ∀ᶠ i in atTop, |q i x y| ≤ L)
    (hi : ∀ g x y, ∀ᶠ i in atTop, q i (π g x) (π g y) = q i x y) :
    ∃ Q : V → V → ℝ, Form Q ∧ (∀ g x y, Q (π g x) (π g y) = Q x y) ∧
      ∀ x y, Tendsto (fun i => q i x y) U (𝓝 (Q x y)) := by
  have point (x y : V) : ∃ a, Tendsto (fun i => q i x y) U (𝓝 a) := by
    obtain ⟨L, hL⟩ := hb x y
    exact scalarLimit U _ ⟨L, hL.filter_mono hU⟩
  choose Q hQ using point
  refine ⟨Q, ⟨?_, ?_, ?_, ?_⟩, ?_, hQ⟩
  · exact fun x y => tendsto_nhds_unique_of_eventuallyEq (hQ y x) (hQ x y)
      (Eventually.of_forall fun i => (hq i).symm x y)
  · exact fun x => le_of_tendsto_of_tendsto' tendsto_const_nhds (hQ x x)
      (fun i => (hq i).pos x)
  · exact fun x y z => tendsto_nhds_unique_of_eventuallyEq (hQ (x + y) z)
      ((hQ x z).add (hQ y z)) (Eventually.of_forall fun i => (hq i).add x y z)
  · exact fun r x y => tendsto_nhds_unique_of_eventuallyEq (hQ (r • x) y)
      ((hQ x y).const_mul r) (Eventually.of_forall fun i => (hq i).smul r x y)
  · exact fun g x y => tendsto_nhds_unique_of_eventuallyEq (hQ (π g x) (π g y))
      (hQ x y) ((hi g x y).filter_mono hU)

private theorem limitTrace {W : Type} {l : Filter ℕ} [l.NeBot] {D : ℝ}
    {q p : ℕ → W → W → ℝ} {Q P : W → W → ℝ}
    (hQ : ∀ x y, Tendsto (fun i => q i x y) l (𝓝 (Q x y)))
    (hP : ∀ x y, Tendsto (fun i => p i x y) l (𝓝 (P x y)))
    {k : ℕ} {z : Fin k → W} (h : ∀ᶠ i in l, TraceBound D (q i) (p i) k z) :
    TraceBound D Q P k z := by
  exact le_of_tendsto_of_tendsto
    ((tendsto_finsetSum Finset.univ fun i _ => hP (z i) (z i)).pow 2)
    ((tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum Finset.univ fun j _ => (hQ (z i) (z j)).pow 2).const_mul (D ^ 2)) h

-- A witness can vary with the row. Strict failure at every t would hold simultaneously.
private theorem limitGap {W H : Type} {l : Filter ℕ} [l.NeBot] {c : ℝ}
    {p : ℕ → W → W → ℝ} {P : W → W → ℝ}
    (hP : ∀ x y, Tendsto (fun i => p i x y) l (𝓝 (P x y)))
    (T : Finset H) (r : H → W)
    (h : ∀ᶠ i in l, ∃ t ∈ T, 1 ≤ c * p i (r t) (r t)) :
    ∃ t ∈ T, 1 ≤ c * P (r t) (r t) := by
  by_contra! hlt
  have hall : ∀ᶠ i in l, ∀ t ∈ T, c * p i (r t) (r t) < 1 := by
    refine (eventually_all_finset T).mpr fun t ht => ?_
    exact ((hP (r t) (r t)).const_mul c).eventually_lt_const (hlt t ht)
  obtain ⟨i, ⟨t, ht, he⟩, hi⟩ := (h.and hall).exists
  exact (hi t ht).not_ge he

-- Keep the seminorm instance local to the completion of a single form.
private theorem completeForm (Q : V → V → ℝ) (hQ : Form Q) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (u : V →ₗ[ℝ] E), DenseRange u ∧ ∀ x y, inner ℝ (u x) (u y) = Q x y := by
  letI core : PreInnerProductSpace.Core ℝ V :=
    { inner := Q
      conj_inner_symm := hQ.symm
      re_inner_nonneg := hQ.pos
      add_left := hQ.add
      smul_left := fun x y r => hQ.smul r x y }
  letI : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore core
  let u := (UniformSpace.Completion.toComplₗᵢ : V →ₗᵢ[ℝ] UniformSpace.Completion V).toLinearMap
  exact ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance, u,
    UniformSpace.Completion.denseRange_coe, fun x y =>
      UniformSpace.Completion.inner_coe (𝕜 := ℝ) x y⟩

private theorem extendAction {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (π : G →* V ≃ₗ[ℝ] V) (u : V →ₗ[ℝ] E) (hu : DenseRange u)
    {Q : V → V → ℝ} (huQ : ∀ x y, inner ℝ (u x) (u y) = Q x y)
    (hi : ∀ g x y, Q (π g x) (π g y) = Q x y) :
    ∃ σ : G →* E ≃ₗᵢ[ℝ] E, ∀ g x, u (π g x) = σ g (u x) := by
  have hn (g : G) (x : V) : ‖u (π g x)‖ = ‖u x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, huQ, huQ, hi]
  let s (g : G) := (π g).extendOfIsometry u u hu hu (hn g)
  have hs (g : G) (x : V) : s g (u x) = u (π g x) :=
    (π g).extendOfIsometry_eq u u hu hu (hn g) x
  have uniq (A B : E ≃ₗᵢ[ℝ] E) (h : ∀ x, A (u x) = B (u x)) : A = B :=
    LinearIsometryEquiv.ext fun y => hu.induction_on (p := fun z => A z = B z) y
      (isClosed_eq A.continuous B.continuous) h
  refine ⟨{ toFun := s, map_one' := ?_, map_mul' := ?_ }, fun g x => (hs g x).symm⟩
  · refine uniq _ _ fun x => ?_
    change s 1 (u x) = u x
    simp only [hs, map_one, LinearEquiv.coe_one, id_eq]
  · intro g h
    refine uniq _ _ fun x => ?_
    change s (g * h) (u x) = s g (s h (u x))
    rw [hs, hs, hs, map_mul, LinearEquiv.mul_apply]

theorem realize : RealizeLaw := by
  intro G _ T V _ _ π b D c q p hs
  obtain ⟨hf, hb, hi, ht, hg⟩ := hs
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨Q, hQ, iQ, lQ⟩ := limitForm U hU π q (fun i => (hf i).1)
    (fun x y => (hb x y).imp fun _ h => h.mono fun _ e => e.1)
    (fun g x y => (hi g x y).mono fun _ e => e.1)
  obtain ⟨P, hP, iP, lP⟩ := limitForm U hU π p (fun i => (hf i).2)
    (fun x y => (hb x y).imp fun _ h => h.mono fun _ e => e.2)
    (fun g x y => (hi g x y).mono fun _ e => e.2)
  obtain ⟨E, _, _, _, u, hu, huQ⟩ := completeForm Q hQ
  obtain ⟨F, _, _, _, v, hv, hvP⟩ := completeForm P hP
  obtain ⟨σ, hσ⟩ := extendAction π u hu huQ iQ
  obtain ⟨ρ, hρ⟩ := extendAction π v hv hvP iP
  refine ⟨E, inferInstance, inferInstance, inferInstance,
    F, inferInstance, inferInstance, inferInstance, u, v, σ, ρ, hu, hv, hσ, hρ, ?_, ?_⟩
  · intro k z
    simp only [huQ, hvP]
    exact limitTrace lQ lP ((ht k z).filter_mono hU)
  · intro w
    obtain ⟨t, htT, h⟩ := limitGap lP T (residual π b w) ((hg w).filter_mono hU)
    exact ⟨t, htT, by rwa [← real_inner_self_eq_norm_sq, hvP]⟩

end Gap.RealizePf
end

section
namespace Gap.CompactPf

open Gap

variable {V : Type} [AddCommGroup V] [Module ℝ V]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {D η : ℝ}

private lemma singleton_bound (u : V →ₗ[ℝ] E) (v : V →ₗ[ℝ] F) (hD : 0 < D)
    (h : ∀ k z, TraceBound D (fun x y => inner ℝ (u x) (u y))
      (fun x y => inner ℝ (v x) (v y)) k z) (x : V) :
    ‖v x‖ ≤ Real.sqrt D * ‖u x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg D) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hD.le]
  apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))).mp
  rw [mul_pow]
  simpa [TraceBound, real_inner_self_eq_norm_sq] using h 1 (fun _ => x)

-- Extend the polynomial inequality before restricting to orthonormal families.
private lemma trace_dense (u : V →ₗ[ℝ] E) (v : V →ₗ[ℝ] F) (hu : DenseRange u)
    (U : E →L[ℝ] F) (hU : ∀ x, U (u x) = v x)
    (h : ∀ k z, TraceBound D (fun x y => inner ℝ (u x) (u y))
      (fun x y => inner ℝ (v x) (v y)) k z) (k : ℕ) (z : Fin k → E) :
    TraceBound D (inner ℝ) (fun x y => inner ℝ (U x) (U y)) k z := by
  have hd : DenseRange (fun w : Fin k → V => fun i => u (w i)) :=
    DenseRange.piMap (f := fun _ : Fin k => (u : V → E)) (fun _ => hu)
  refine hd.induction_on (p := TraceBound D (inner ℝ) (fun x y => inner ℝ (U x) (U y)) k)
    z ?_ ?_
  · unfold TraceBound
    apply isClosed_le <;> fun_prop
  · intro w
    simpa only [TraceBound, hU] using h k w

private lemma family_bound (U : E →L[ℝ] F) (hη : 0 < η) {k : ℕ} (z : Fin k → E)
    (hz : Orthonormal ℝ z) (hl : ∀ i, η < ‖U (z i)‖)
    (h : TraceBound D (inner ℝ) (fun x y => inner ℝ (U x) (U y)) k z) :
    ((k : ℝ) * η ^ 2) ^ 2 ≤ D ^ 2 * k := by
  have lower : (k : ℝ) * η ^ 2 ≤ ∑ i, ‖U (z i)‖ ^ 2 := by
    calc
      _ = ∑ _i : Fin k, η ^ 2 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (sq_le_sq₀ hη.le (norm_nonneg _)).mpr (hl i).le
  have gram : (∑ i, ∑ j, inner ℝ (z i) (z j) ^ 2) = (k : ℝ) := by
    simp [orthonormal_iff_ite.mp hz, ite_pow]
  unfold TraceBound at h
  simp only [real_inner_self_eq_norm_sq, gram] at h
  exact (pow_le_pow_left₀ (by positivity) lower 2).trans h

-- If no finite span suffices, prepend a fresh perpendicular unit vector at each step.
private lemma build_family (U : E →L[ℝ] F)
    (h : ∀ W : Submodule ℝ E, Module.Finite ℝ W →
      ∃ x : Wᗮ, ‖x‖ = 1 ∧ η < ‖U x‖) (k : ℕ) :
    ∃ z : Fin k → E, Orthonormal ℝ z ∧ ∀ i, η < ‖U (z i)‖ := by
  induction k with
  | zero => exact ⟨Fin.elim0, Orthonormal.of_isEmpty _, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨z, hz, hl⟩ := ih
    obtain ⟨x, hx, hUx⟩ := h (Submodule.span ℝ (Set.range z))
      (Module.Finite.span_of_finite ℝ (Set.finite_range z))
    refine ⟨Matrix.vecCons (x : E) z, orthonormal_vecCons_iff.mpr ⟨hx, ?_, hz⟩, ?_⟩
    · intro i
      exact Submodule.inner_left_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self i)) x.property
    · rw [Fin.forall_fin_succ]
      exact ⟨hUx, fun i => by rw [Matrix.cons_val_succ]; exact hl i⟩

private lemma small_complement (U : E →L[ℝ] F) (hη : 0 < η)
    (h : ∀ k z, TraceBound D (inner ℝ) (fun x y => inner ℝ (U x) (U y)) k z) :
    ∃ W : Submodule ℝ E, Module.Finite ℝ W ∧ ∀ x : Wᗮ, ‖x‖ = 1 → ‖U x‖ ≤ η := by
  by_contra! hbad
  obtain ⟨k, hk⟩ := exists_nat_gt (D ^ 2 / η ^ 4)
  have hk0 : 0 < (k : ℝ) := lt_of_le_of_lt (by positivity) hk
  obtain ⟨z, hz, hl⟩ := build_family U hbad k
  apply (family_bound U hη z hz hl (h k z)).not_gt
  calc
    D ^ 2 * k < ((k : ℝ) * η ^ 4) * k :=
      mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hk) hk0
    _ = ((k : ℝ) * η ^ 2) ^ 2 := by ring

private lemma projection_error (U : E →L[ℝ] F) (W : Submodule ℝ E) [Module.Finite ℝ W]
    (hη : 0 < η) (h : ∀ x : Wᗮ, ‖x‖ = 1 → ‖U x‖ ≤ η) :
    ‖U - U.comp W.starProjection‖ ≤ η := by
  have hr : ‖U.comp Wᗮ.subtypeL‖ ≤ η :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hη.le h
  apply ContinuousLinearMap.opNorm_le_bound _ hη.le
  intro x
  change ‖U x - U (W.starProjection x)‖ ≤ η * ‖x‖
  rw [← map_sub, ← Submodule.starProjection_orthogonal_val]
  exact (U.comp Wᗮ.subtypeL).le_of_opNorm_le_of_le hr
    (Wᗮ.norm_orthogonalProjectionOnto_apply_le x)

private lemma compact_of_trace [CompleteSpace F] (U : E →L[ℝ] F)
    (h : ∀ k z, TraceBound D (inner ℝ) (fun x y => inner ℝ (U x) (U y)) k z) :
    IsCompactOperator U := by
  have hc : IsClosed {T : E →L[ℝ] F | IsCompactOperator T} :=
    isClosed_setOfPred_isCompactOperator
  change U ∈ {T : E →L[ℝ] F | IsCompactOperator T}
  apply hc.closure_eq.subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨W, hW, hw⟩ := small_complement U (half_pos hε) h
  refine ⟨U.comp W.starProjection, ?_, ?_⟩
  · exact (isCompactOperator_of_locallyCompactSpace_dom W.orthogonalProjectionOnto).clm_comp
      (U.comp W.subtypeL)
  · rw [dist_eq_norm]
    exact (projection_error U W (half_pos hε) hw).trans_lt (half_lt_self hε)

theorem compact : CompactLaw := by
  intro V _ _ E _ _ _ F _ _ _ u v hu D hD h
  let U : E →L[ℝ] F := v.extendOfNorm u
  have hU : ∀ x, U (u x) = v x :=
    LinearMap.extendOfNorm_eq hu ⟨Real.sqrt D, singleton_bound u v hD h⟩
  exact ⟨U, compact_of_trace U (trace_dense u v hu U hU h), hU⟩

end Gap.CompactPf
end

section
namespace Gap.SpectralPf

open Gap ContinuousLinearMap
open scoped InnerProduct

variable {G : Type} [Group G]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {ρ : G →* F ≃ₗᵢ[ℝ] F}

private def FiniteInvariant (ρ : G →* F ≃ₗᵢ[ℝ] F) (W : Submodule ℝ F) : Prop :=
  Module.Finite ℝ W ∧ ∀ g x, x ∈ W → ρ g x ∈ W

private lemma finiteInvariant_bot (ρ : G →* F ≃ₗᵢ[ℝ] F) : FiniteInvariant ρ ⊥ := by
  refine ⟨inferInstance, fun g x hx => ?_⟩
  rw [Submodule.mem_bot] at hx ⊢
  rw [hx, map_zero]

private lemma finiteInvariant_sup {V W : Submodule ℝ F}
    (hV : FiniteInvariant ρ V) (hW : FiniteInvariant ρ W) :
    FiniteInvariant ρ (V ⊔ W) := by
  obtain ⟨hVf, hVi⟩ := hV
  obtain ⟨hWf, hWi⟩ := hW
  refine ⟨inferInstance, fun g x hx => ?_⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_, hVi g v hv, _, hWi g w hw, rfl⟩

-- A vector in the algebraic supremum only uses finitely many summands.
private lemma finite_container (S : ℝ → Submodule ℝ F) (hS : ∀ a, FiniteInvariant ρ (S a))
    {x : F} (hx : x ∈ ⨆ a, S a) :
    ∃ W : Submodule ℝ F, FiniteInvariant ρ W ∧ x ∈ W := by
  refine Submodule.iSup_induction S
    (motive := fun y => ∃ W : Submodule ℝ F, FiniteInvariant ρ W ∧ y ∈ W) hx
    (fun a y hy => ⟨S a, hS a, hy⟩) ⟨⊥, finiteInvariant_bot ρ, Submodule.zero_mem _⟩ ?_
  rintro y z ⟨V, hV, hy⟩ ⟨W, hW, hz⟩
  exact ⟨V ⊔ W, finiteInvariant_sup hV hW, Submodule.mem_sup.mpr ⟨y, hy, z, hz, rfl⟩⟩

private lemma approx_of_dense_iSup (S : ℝ → Submodule ℝ F)
    (hS : ∀ a, FiniteInvariant ρ (S a)) (hd : Dense (↑(⨆ a, S a) : Set F)) :
    Approx ρ := by
  classical
  intro s δ hδ
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊥, (finiteInvariant_bot ρ).1, (finiteInvariant_bot ρ).2, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨V, hVf, hVi, hV⟩ := ih
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) δ hδ
    obtain ⟨W, hW, hyW⟩ := finite_container S hS hy
    have h := finiteInvariant_sup (V := V) ⟨hVf, hVi⟩ hW
    refine ⟨V ⊔ W, h.1, h.2, ?_⟩
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨y, Submodule.mem_sup_right hyW, by rwa [dist_eq_norm] at hxy⟩
    · obtain ⟨v, hv, hzv⟩ := hV z hz
      exact ⟨v, Submodule.mem_sup_left hv, hzv⟩

variable [CompleteSpace E] [CompleteSpace F]

private lemma spectral_approx (P : F →L[ℝ] F) (hc : IsCompactOperator P)
    (hs : P.toLinearMap.IsSymmetric) (hk : P.toLinearMap.ker = ⊥)
    (he : ∀ g x, P (ρ g x) = ρ g (P x)) : Approx ρ := by
  apply approx_of_dense_iSup (Module.End.eigenspace P.toLinearMap)
  · intro a
    constructor
    · by_cases ha : a = 0
      · rw [ha, Module.End.eigenspace_zero, hk]
        infer_instance
      · exact ContinuousLinearMap.finite_dimensional_eigenspace hc a ha
    · intro g x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      change P x = a • x at hx
      change P (ρ g x) = a • ρ g x
      rw [he, hx, map_smul]
  · rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs

private lemma adjoint_intertwines {σ : G →* E ≃ₗᵢ[ℝ] E} {U : E →L[ℝ] F}
    (he : ∀ g x, U (σ g x) = ρ g (U x)) (g : G) (x : F) :
    (U†) (ρ g x) = σ g ((U†) x) := by
  apply ext_inner_right ℝ
  intro y
  obtain ⟨z, rfl⟩ := (σ g).surjective y
  rw [adjoint_inner_left, he, (ρ g).inner_map_map, (σ g).inner_map_map, adjoint_inner_left]

theorem spectral : SpectralLaw := by
  intro G _ E _ _ _ F _ _ _ σ ρ U hc hd he
  refine spectral_approx (U ∘L U†) (hc.comp_clm (U†)) ?_ ?_ ?_
  · apply IsSelfAdjoint.isSymmetric
    rw [isSelfAdjoint_iff', adjoint_comp, adjoint_adjoint]
  · -- The zero eigenspace is the orthogonal complement of the dense range.
    rw [ker_self_comp_adjoint, ← U.orthogonal_range, ← Submodule.topologicalClosure_eq_top_iff,
      ← Submodule.dense_iff_topologicalClosure_eq_top]
    exact hd
  · intro g x
    change U ((U†) (ρ g x)) = ρ g (U ((U†) x))
    rw [adjoint_intertwines he, he]

end Gap.SpectralPf
end

section
namespace Gap.DetectPf

open Gap

variable {G F : Type} [Group G] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private theorem project_action (ρ : G →* F ≃ₗᵢ[ℝ] F) (W : Submodule ℝ F)
    [Module.Finite ℝ W] (hW : ∀ g x, x ∈ W → ρ g x ∈ W) (g : G) (x : F) :
    W.starProjection (ρ g x) = ρ g (W.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hW g _ (W.starProjection_apply_mem x)) ?_
  intro y hy
  rw [← map_sub, LinearIsometryEquiv.inner_map_eq_flip]
  apply Submodule.starProjection_inner_eq_zero
  simpa only [map_inv, LinearIsometryEquiv.coe_inv] using hW g⁻¹ y hy

-- The negative of the orbit mean has the sign used in the gap hypothesis.
private theorem finite_coboundary (ρ : G →* F ≃ₗᵢ[ℝ] F) (d : G → F)
    (hd : ∀ g h, d (g * h) = d g + ρ g (d h)) (hf : (Set.range d).Finite) :
    ∃ w, ∀ g, ρ g w - w = d g := by
  classical
  let R := hf.toFinset
  have mem (x : F) : x ∈ R ↔ x ∈ Set.range d := hf.mem_toFinset
  have hR : R.Nonempty := ⟨d 1, (mem _).mpr (Set.mem_range_self _)⟩
  have hn : (R.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hR.card_pos.ne'
  let a := (R.card : ℝ)⁻¹ • ∑ x ∈ R, x
  refine ⟨-a, fun g => ?_⟩
  have perm : ∑ x ∈ R, (d g + ρ g x) = ∑ x ∈ R, x := by
    refine Finset.sum_nbij (fun x => d g + ρ g x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      obtain ⟨h, rfl⟩ := (mem _).mp hx
      exact (mem _).mpr ⟨g * h, hd g h⟩
    · exact fun _ _ _ _ he => (ρ g).injective (add_left_cancel he)
    · intro x hx
      obtain ⟨h, rfl⟩ := (mem _).mp hx
      refine ⟨d (g⁻¹ * h), (mem _).mpr (Set.mem_range_self _), ?_⟩
      change d g + ρ g (d (g⁻¹ * h)) = d h
      rw [← hd, mul_inv_cancel_left]
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    ← map_sum (ρ g) (fun x => x) R] at perm
  have fixed : d g + ρ g a = a := by
    unfold a
    rw [map_smul, ← inv_smul_smul₀ hn (d g), ← smul_add, perm]
  rw [map_neg, sub_neg_eq_add, neg_add_eq_sub]
  exact sub_eq_of_eq_add fixed.symm

omit [Group G] in
private theorem infinite_coordinate (W : Submodule ℝ F) [Module.Finite ℝ W]
    (d : G → F) (hm : ∀ g, d g ∈ W) (hi : (Set.range d).Infinite) :
    ∃ ℓ : F →ₗ[ℝ] ℝ, (Set.range fun g => ℓ (d g)).Infinite := by
  let e := (Module.finBasis ℝ W).equivFun
  let u := e.toLinearMap.comp W.orthogonalProjectionOnto.toLinearMap
  by_contra h
  have fin (i : Fin (Module.finrank ℝ W)) : (Set.range fun g => u (d g) i).Finite :=
    by_contra fun hn => h ⟨(LinearMap.proj i).comp u, hn⟩
  apply hi
  refine Set.Finite.of_injOn (f := u) ?_ ?_ (Set.Finite.pi' fin)
  · rintro _ ⟨g, rfl⟩ i
    exact ⟨g, rfl⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩ he
    have he' : W.starProjection (d g) = W.starProjection (d h) :=
      congrArg Subtype.val (e.injective he)
    rwa [Submodule.starProjection_eq_self_iff.mpr (hm g),
      Submodule.starProjection_eq_self_iff.mpr (hm h)] at he'

-- Right translates of a cocycle coordinate differ from it by matrix coefficients.
private theorem image_of_cocycle (ρ : G →* F ≃ₗᵢ[ℝ] F) (W : Submodule ℝ F)
    [Module.Finite ℝ W] (hW : ∀ g x, x ∈ W → ρ g x ∈ W) (d : G → F)
    (hm : ∀ g, d g ∈ W) (hd : ∀ g h, d (g * h) = d g + ρ g (d h))
    (hi : (Set.range d).Infinite) : ImageRep G := by
  obtain ⟨ℓ, hℓ⟩ := infinite_coordinate W d hm hi
  let f : G → ℝ := fun x => ℓ (d x)
  let L : W →ₗ[ℝ] (G → ℝ) := LinearMap.pi fun x =>
    ℓ.comp ((ρ x).toLinearEquiv.toLinearMap.comp W.subtype)
  let V := Submodule.span ℝ {f} ⊔ LinearMap.range L
  have hf : f ∈ V := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton _))
  refine representation_of_translates V ?_ ⟨f, hf⟩ hℓ
  intro g v hv
  obtain ⟨u, hu, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨y, rfl⟩ := hz
  let dg : W := ⟨d g, hm g⟩
  let gy : W := ⟨ρ g y, hW g _ y.property⟩
  refine Submodule.mem_sup.mpr ⟨r • f, Submodule.mem_span_singleton.mpr ⟨r, rfl⟩,
    L (r • dg + gy), ⟨_, rfl⟩, ?_⟩
  rw [L.map_add, L.map_smul]
  funext x
  change r • ℓ (d x) + (r • ℓ (ρ x (d g)) + ℓ (ρ x (ρ g y))) =
    r • ℓ (d (x * g)) + ℓ (ρ (x * g) y)
  simp only [hd x g, ℓ.map_add, smul_add, add_assoc, map_mul,
    LinearIsometryEquiv.coe_mul, Function.comp_apply]

theorem detect : DetectLaw := by
  classical
  intro G _ T F _ _ _ ρ b c happrox hb hc hgap
  obtain ⟨W, hfin, hW, hnear⟩ := happrox (T.image b) (Real.sqrt (1 / c)) (by positivity)
  let d : G → F := fun g => W.starProjection (b g)
  have hd (g h : G) : d (g * h) = d g + ρ g (d h) := by
    unfold d
    rw [hb, map_add, project_action ρ W hW]
  refine image_of_cocycle ρ W hW d (fun g => W.starProjection_apply_mem _) hd ?_
  intro hf
  obtain ⟨w, hw⟩ := finite_coboundary ρ d hd hf
  obtain ⟨t, ht, hlarge⟩ := hgap w
  obtain ⟨y, hy, hdist⟩ := hnear (b t) (Finset.mem_image_of_mem b ht)
  rw [hw] at hlarge
  apply (not_lt_of_ge hlarge)
  apply (lt_div_iff₀' hc).mp
  apply (Real.lt_sqrt (norm_nonneg _)).mp
  refine lt_of_le_of_lt ?_ hdist
  unfold d
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩ (⟨y, hy⟩ : W)

end Gap.DetectPf
end

section
/- Adapted from the same-named lemmas of the Open Math Agents merged Gromov
   proof (GROMOV.lean, Apache-2.0). See the excerpts section above for the original credits.
   The growth input here is only the exclusion of binary packings. -/

namespace Gap.LinearPf

open Gap GromovPolynomialGrowth
open Matrix.GeneralLinearGroup renaming det → 𝒰, toLin' → 𝓦, map → 𝓪, toLin → 𝔔
open Set.powersetCard renaming ofFinEmbEquiv → 𝓂, mem_range_ofFinEmbEquiv_symm_iff_mem → 𝓖,
  exists_mem_notMem_iff_ne → 𝔸

variable {G : Type} [Group G]

-- Positive words of length n give a packing at radius n.
private theorem no_positive_ping_pong {X : Type*} [MulAction G X] (hg : Slow G)
    (a : Bool → G) (U : Bool → Set X) (hdis : Disjoint (U false) (U true))
    (base : ∃ x b, x ∈ U b)
    (move : ∀ i j x, x ∈ U j → a i • x ∈ U i) : False := by
  classical
  obtain ⟨x, b, hx⟩ := base
  let word (l : List Bool) := (l.map a).prod
  have cons (i : Bool) (l : List Bool) : word (i :: l) = a i * word l := rfl
  have orbit (l : List Bool) : ∃ j, word l • x ∈ U j := by
    induction l with
    | nil => exact ⟨b, by simpa [word] using hx⟩
    | cons i l ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨i, by simpa [cons, mul_smul] using move i j _ hj⟩
  have first (i : Bool) (l : List Bool) : word (i :: l) • x ∈ U i := by
    obtain ⟨j, hj⟩ := orbit l
    simpa [cons, mul_smul] using move i j _ hj
  have uniqueWord (l k : List Bool) (hlen : l.length = k.length) (he : word l = word k) :
      l = k := by
    induction l generalizing k with
    | nil => simpa using hlen.symm
    | cons i l ih =>
      cases k with
      | nil => simp at hlen
      | cons j k =>
        have same : i = j := by
          have hi := first i l
          rw [he] at hi
          have hj := first j k
          cases i <;> cases j
          · rfl
          · exact (Set.disjoint_left.mp hdis hi hj).elim
          · exact (Set.disjoint_left.mp hdis hj hi).elim
          · rfl
        subst j
        exact congrArg (List.cons i) (ih k (by simpa using hlen) (mul_left_cancel he))
  let S := Set.range a
  have ball (l : List Bool) : word l ∈ CayleyBall S l.length := by
    induction l with
    | nil => exact one_mem_cayleyBall S 0
    | cons i l ih =>
      simpa [cons, Nat.add_comm] using cayleyBall_mul S
        (mem_cayleyBall_one_of_mem (show a i ∈ S from ⟨i, rfl⟩)) ih
  apply hg (S := S) (Set.finite_range _) (k := 1) (by decide)
  intro n
  let w (v : Fin n → Bool) := word (List.ofFn v)
  have inj : Function.Injective w := fun v z he => List.ofFn_injective (uniqueWord _ _ (by simp) he)
  have hs : Set.range w ⊆ CayleyBall S n := by
    rintro _ ⟨v, rfl⟩
    simpa [w] using ball (List.ofFn v)
  simpa [Set.ncard_range_of_injective inj, GrowthFunction, Nat.card_fun] using
    Set.ncard_le_ncard hs (cayleyBall_finite (Set.finite_range _) _)

open Filter Topology in
-- A second orbit line in the affine chart would give two ping-pong domains.
private theorem virtual_integer_quotient_of_rank_one_contraction [Group.FG G]
    (growth : Slow G) {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (ρ : G →* V ≃ₗ[K] V) (cont : ∀ g, Continuous (ρ g)) (φ : V →L[K] K)
    (v : V) (hv : φ v = 1)
    (contract : ∀ B ε : ℝ, 0 < ε → ∃ a : G, ∃ c : K, c ≠ 0 ∧
      ∀ w : V, φ w = 1 → ‖w‖ ≤ B → dist (c • ρ a w) v < ε)
    (g : G) (c₀ : Kˣ) (heig : ρ g v = (c₀ : K) • v) (horder : ¬ IsOfFinOrder c₀) :
    HasVirtualIntegerQuotient G := by
  classical
  apply virtual_integer_quotient_of_orbit_hyperplane ρ v φ.toLinearMap (by simp [hv]) _ g c₀ heig horder
  intro x hx
  change φ (ρ x v) ≠ 0 at hx
  by_contra notLine
  let chart (w : V) := (φ w)⁻¹ • w
  have hchart {w : V} (hw : φ w ≠ 0) : ContinuousAt chart w :=
    (φ.continuous.continuousAt.inv₀ hw).smul continuousAt_id
  have scale (c : K) (hc : c ≠ 0) (w : V) : chart (c • w) = chart w := by
    simp [chart, smul_smul, hc]
  let q := chart (ρ x v)
  have ne : v ≠ q := by
    intro h
    apply notLine
    refine ⟨Units.mk0 _ hx, ?_⟩
    change ρ x v = φ (ρ x v) • v
    calc
      _ = φ (ρ x v) • q := by simp [q, chart, smul_smul, hx]
      _ = _ := congrArg (fun z => φ (ρ x v) • z) h.symm
  let r := dist v q / 3
  have hr : 0 < r := div_pos (dist_pos.mpr ne) (by norm_num)
  let center (b : Bool) := if b then q else v
  let U (b : Bool) := {z : V | φ z ≠ 0 ∧ dist (chart z) (center b) < r}
  have dis : Disjoint (U false) (U true) := by
    apply Set.disjoint_left.mpr
    intro z hz hz'
    have h := dist_triangle v (chart z) q
    have h₁ : dist (chart z) v < r := hz.2
    have h₂ : dist (chart z) q < r := hz'.2
    rw [dist_comm v (chart z)] at h
    dsimp [r] at h₁ h₂
    linarith [dist_nonneg (x := v) (y := q)]
  have eventually_mem {w : V} (hw : φ w ≠ 0) (b : Bool) (he : chart w = center b) :
      ∀ᶠ z in 𝓝 w, z ∈ U b :=
    ((φ.continuous.continuousAt.eventually_ne hw).and
      ((hchart hw).preimage_mem_nhds (t := Metric.ball (center b) r)
        (by rw [he]; exact Metric.ball_mem_nhds _ hr)))
  have hv' : φ v ≠ 0 := hv ▸ one_ne_zero
  have h₀ := eventually_mem hv' false (by simp [chart, hv, center])
  have h₁ : ∀ᶠ z in 𝓝 v, ρ x z ∈ U true := (cont x).continuousAt (x := v) (eventually_mem hx true rfl)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (h₀.and h₁)
  let B := max ‖v‖ ‖q‖ + r
  obtain ⟨a, c, hc, ha⟩ := contract B ε hε
  let : MulAction G V := MulAction.compHom V ρ
  let gens (b : Bool) := if b then x * a else a
  apply no_positive_ping_pong growth gens U dis ⟨v, false, h₀.self_of_nhds⟩
  intro i j z hz
  have hz' : φ z ≠ 0 := hz.1
  have size : ‖chart z‖ ≤ B := by
    have hj := hz.2.le
    have hc' : ‖center j‖ ≤ max ‖v‖ ‖q‖ := by cases j <;> simp [center]
    have tri := dist_triangle (chart z) (center j) 0
    simp only [dist_zero_right] at tri
    change dist (chart z) (center j) ≤ r at hj
    dsimp [B]; linarith
  have hit := hsub (ha (chart z) (by simp [chart, hz']) size)
  let t := c * (φ z)⁻¹
  have ht : t ≠ 0 := mul_ne_zero hc (inv_ne_zero hz')
  have unscale (b : Bool) (w : V) (h : t • w ∈ U b) : w ∈ U b := by
    exact ⟨fun hw => h.1 (by simp [hw]), by simpa [scale t ht] using h.2⟩
  cases i
  · change ρ a z ∈ U false
    apply unscale
    simpa only [chart, map_smul, smul_smul, t] using hit.1
  · change ρ (x * a) z ∈ U true
    apply unscale
    have hhit : ρ x (c • ρ a (chart z)) ∈ U true := hit.2
    simpa only [chart, map_smul, smul_smul, t, map_mul, LinearEquiv.mul_apply] using hhit

open Filter Topology in
private theorem virtual_integer_quotient_of_rank_one_limit [Group.FG G]
    (growth : Slow G) {K V : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    (ρ : G →* V ≃ₗ[K] V) (cont : ∀ g, Continuous (ρ g)) (φ : V →L[K] K)
    (v : V) (hv : φ v = 1) (A : ℕ → V →L[K] V)
    (scaled : ∀ n, ∃ a : G, ∃ c : K, c ≠ 0 ∧ ∀ w : V, A n w = c • ρ a w)
    (limit : Tendsto A atTop (𝓝 (φ.smulRight v)))
    (g : G) (c₀ : Kˣ) (heig : ρ g v = (c₀ : K) • v) (horder : ¬ IsOfFinOrder c₀) :
    HasVirtualIntegerQuotient G := by
  apply virtual_integer_quotient_of_rank_one_contraction growth ρ cont φ v hv _ g c₀ heig horder
  intro B ε hε
  let M := max B 1
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right ..)
  have hev : ∀ᶠ n in atTop, dist (A n) (φ.smulRight v) < ε / M :=
    limit (Metric.ball_mem_nhds _ (div_pos hε hM))
  obtain ⟨n, hn⟩ := hev.exists
  change dist (A n) (φ.smulRight v) < ε / M at hn
  rw [dist_eq_norm] at hn
  obtain ⟨a, c, hc, hA⟩ := scaled n
  refine ⟨a, c, hc, fun w hw hB => ?_⟩
  have h := (A n - φ.smulRight v).le_opNorm_of_le (hB.trans (le_max_left B 1))
  have hh := h.trans_lt ((lt_div_iff₀ hM).mp hn)
  simpa [dist_eq_norm, hw, hA] using hh

-- From virtual_quotient_of_separated_roots. Select all entries of maximal norm.
private theorem dominant_product {F : Type*} [NontriviallyNormedField F] {n : ℕ}
    (v : Fin n → F) (prodNorm : (∏ i, ‖v i‖) = 1) (ia ib : Fin n) (hlt : ‖v ib‖ < ‖v ia‖) :
    ∃ (r : ℕ) (I : Set.powersetCard (Fin n) r),
      let root (s : Set.powersetCard (Fin n) r) := ∏ i : Fin r, v (𝓂.symm s i)
      1 < ‖root I‖ ∧ ∀ s, s ≠ I → ‖root s‖ < ‖root I‖ := by
  classical
  obtain ⟨j, _, hmax⟩ := Finset.univ.exists_max_image (fun i => ‖v i‖) ⟨ia, Finset.mem_univ _⟩
  let M := ‖v j‖
  have leM (i : Fin n) : ‖v i‖ ≤ M := hmax i (Finset.mem_univ _)
  have pos (i : Fin n) : 0 < ‖v i‖ := lt_of_le_of_ne (norm_nonneg _) (by
    intro h
    have := Finset.prod_eq_zero (f := fun j => ‖v j‖) (s := Finset.univ) (Finset.mem_univ i) h.symm
    linarith [prodNorm])
  have hM : 1 < M := by
    by_contra! h
    have lt := Finset.prod_lt_prod (s := Finset.univ) (fun i _ => pos i)
      (g := fun _ => (1 : ℝ)) (fun i _ => (leM i).trans h)
      ⟨ib, Finset.mem_univ _, hlt.trans_le ((leM ia).trans h)⟩
    simp [prodNorm] at lt
  let J := Finset.univ.filter (fun i => ‖v i‖ = M)
  let r := J.card
  let I : Set.powersetCard (Fin n) r := ⟨J, rfl⟩
  let root (s : Set.powersetCard (Fin n) r) := ∏ i : Fin r, v (𝓂.symm s i)
  have mem (s : Set.powersetCard (Fin n) r) (i : Fin r) :
      𝓂.symm s i ∈ s :=
    (𝓖 s _).mp ⟨_, rfl⟩
  have mainNorm : ‖root I‖ = M ^ r := by
    rw [show ‖root I‖ = _ from norm_prod ..]
    calc
      _ = ∏ _i : Fin r, M := Finset.prod_congr rfl fun i _ => (Finset.mem_filter.mp (mem I i)).2
      _ = _ := by simp
  have gt : 1 < ‖root I‖ := by
    rw [mainNorm]
    have hp : 0 < J.card := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    exact one_lt_pow₀ hM hp.ne'
  have low (s : Set.powersetCard (Fin n) r) (h : s ≠ I) : ‖root s‖ < ‖root I‖ := by
    obtain ⟨u, hus, hu⟩ := (𝔸 s I).mp h
    obtain ⟨i, rfl⟩ := (𝓖 s u).mpr hus
    rw [mainNorm, show ‖root s‖ = _ from norm_prod ..]
    have hi : ‖v (𝓂.symm s i)‖ < M :=
      (leM _).lt_of_ne fun h => hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simpa using Finset.prod_lt_prod (s := Finset.univ) (g := fun _ : Fin r => M)
      (fun i _ => pos (𝓂.symm s i)) (fun i _ => leM _)
      ⟨i, Finset.mem_univ _, hi⟩
  exact ⟨r, I, gt, low⟩

-- The normalized powers step of virtual_quotient_of_separated_roots.
private theorem quotient_of_dominant_root [Group.FG G] {F U : Type*}
    [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F]
    [NormedAddCommGroup U] [NormedSpace F U] [FiniteDimensional F U]
    (growth : Slow G) (β : G →* U ≃ₗ[F] U) (g : G) (c : F) (gt : 1 < ‖c‖)
    (rest : Multiset F) (hc : (β g).toLinearMap.charpoly.roots = c ::ₘ rest)
    (low : ∀ x ∈ rest, ‖x‖ < ‖c‖) : HasVirtualIntegerQuotient G := by
  let T : Module.End F U := (β g).toLinearMap
  have nz : c ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans gt)
  obtain ⟨φ, z, hz, heig, hlim⟩ := limit_of_dominant_simple_root T c nz rest hc low
  refine virtual_integer_quotient_of_rank_one_limit growth β
    (fun h => (β h).toLinearMap.continuous_of_finiteDimensional)
    φ z hz (fun t : ℕ => c⁻¹ ^ t • LinearMap.toContinuousLinearMap (T ^ t : Module.End F U))
    ?_ hlim g (Units.mk0 c nz) heig ?_
  · intro t
    exact ⟨g ^ t, c⁻¹ ^ t, pow_ne_zero _ (inv_ne_zero nz), fun w => by
      change c⁻¹ ^ t • ((T ^ t) w) = c⁻¹ ^ t • β (g ^ t) w
      rw [map_pow β, Module.End.pow_apply, LinearEquiv.pow_apply]
      rfl⟩
  · intro h
    exact gt.ne' ((Units.coeHom F).isOfFinOrder h).norm_eq_one

private theorem virtual_quotient_of_separated_roots {F : Type*} [Group.FG G]
    [NontriviallyNormedField F] [CompleteSpace F] [IsAlgClosed F] {n : ℕ}
    (growth : Slow G) (π : G →* Matrix.GeneralLinearGroup (Fin n) F)
    (g : G) (a b : F) (ha : a ∈ (π g).val.charpoly.roots) (hb : b ∈ (π g).val.charpoly.roots)
    (hl : ‖b‖ < ‖a‖) : HasVirtualIntegerQuotient G := by
  classical
  let D := 𝒰.comp π
  cases finite_or_infinite D.range with
  | inr hi =>
    obtain ⟨q, hq⟩ := integer_quotient_of_abelian_image D hi
    exact ⟨⊤, inferInstance, q.comp (⊤ : Subgroup G).subtype, hq.comp fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  | inl hfin =>
    let τ : Representation F G (Fin n → F) :=
      Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp π)
    obtain ⟨e, he⟩ := triangular_basis n (Fin n → F) (by simp) (τ g)
    let A := LinearMap.toMatrix e e (τ g)
    let v (i : Fin n) := A i i
    have charEq : A.charpoly = (π g).val.charpoly :=
      ((τ g).charpoly_toMatrix e).trans (Matrix.charpoly_toLin' _)
    have roots : (π g).val.charpoly.roots = Finset.univ.val.map v := by
      rw [← charEq, Matrix.charpoly_of_isUpperTriangular A he, Polynomial.roots_prod]
      · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, v]
      · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _
    obtain ⟨ia, _, hea⟩ := Multiset.mem_map.mp (roots ▸ ha)
    obtain ⟨ib, _, heb⟩ := Multiset.mem_map.mp (roots ▸ hb)
    have detNorm : ‖(π g).val.det‖ = 1 :=
      ((Units.coeHom F).comp D.range.subtype).isOfFinOrder
        (isOfFinOrder_of_finite (D.rangeRestrict g)) |>.norm_eq_one
    have prodNorm : (∏ i, ‖v i‖) = 1 := by
      rw [← norm_prod]
      simpa only [Matrix.det_eq_prod_roots_charpoly, roots, Finset.prod_eq_multiset_prod] using detNorm
    obtain ⟨r, I, gt, low⟩ := dominant_product v prodNorm ia ib (by rwa [heb, hea])
    let root (s : Set.powersetCard (Fin n) r) := ∏ i : Fin r, v (𝓂.symm s i)
    let B := compoundRepresentation e r τ
    let U := Set.powersetCard (Fin n) r → F
    let β := (LinearMap.GeneralLinearGroup.generalLinearEquiv F U).toMonoidHom.comp
      (𝔔.toMonoidHom.comp B.toHomUnits)
    let T : Module.End F U := (β g).toLinearMap
    have ch : T.charpoly = (B g).charpoly := Matrix.charpoly_toLin' _
    let rest := ((Finset.univ.erase I).val).map root
    have hc : T.charpoly.roots = root I ::ₘ rest := by
      rw [ch, compound_roots e r τ g he]
      simpa only [Multiset.map_cons, Finset.erase_val, rest] using
        congrArg (Multiset.map root) (Multiset.cons_erase (Finset.mem_univ I)).symm
    have hl' (x : F) (hx : x ∈ rest) : ‖x‖ < ‖root I‖ := by
      obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
      exact low s (Finset.mem_erase.mp hs).1
    exact quotient_of_dominant_root growth β g (root I) gt rest hc hl'

-- Descend to a smaller infinite block, or use the irreducible case.
private theorem linear_quotient_of_mixed_eigenvalues (transfer : Transfer)
    (mixed : ∀ (n : ℕ) (A : Type) [Group A] [Group.FG A] [Infinite A],
      Slow A → ∀ ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      Function.Injective ρ → ∀ g : A, ∀ z ∈ (ρ g).val.charpoly.roots,
        ∀ w ∈ (ρ g).val.charpoly.roots, ¬ IsOfFinOrder (z / w) → HasVirtualIntegerQuotient A) :
    ∀ (n : ℕ) (L : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℝ)), Group.FG L →
      Infinite L → Slow L → HasVirtualIntegerQuotient L := by
  classical
  have step (n : ℕ) : ∀ (A : Type) [Group A] [Group.FG A] [Infinite A],
      Slow A → ∀ ρ : A →* Matrix.GeneralLinearGroup (Fin n) ℂ,
      Function.Injective ρ → HasVirtualIntegerQuotient A := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A _ _ _ hg ρ faith
      let π : Representation ℂ A (Fin n → ℂ) :=
        Matrix.toLinAlgEquiv'.toMonoidHom.comp ((Units.coeHom _).comp ρ)
      have hπ : Function.Injective π := Matrix.toLinAlgEquiv'.injective.comp
        (Units.val_injective.comp faith)
      by_cases hred : ∃ W : Subrepresentation π, W ≠ ⊥ ∧ W ≠ ⊤
      · obtain ⟨W, h₀, h₁⟩ := hred
        let J := (⊤ : Subgroup A)
        let τ := π.comp J.subtype
        apply virtual_integer_quotient_of_block_reduction J τ (hπ.comp J.subtype_injective)
          W.toSubmodule (fun h => h₀ (Subrepresentation.toSubmodule_injective h))
          (fun h => h₁ (Subrepresentation.toSubmodule_injective h))
          (fun g _ hx => W.apply_mem_toSubmodule g.val hx)
        intro U _ _ _ hdim η hInf
        let p := η.asGroupHom
        have : Group.FG p.range := Group.fg_of_surjective p.rangeRestrict_surjective
        have hJ : Slow J := (transfer _ _ J.subtype).1 J.subtype_injective hg
        let e := 𝓦 (Module.finBasis ℂ U)
        exact ih (Module.finrank ℂ U) (by simpa using hdim) p.range
          ((transfer _ _ p.rangeRestrict).2 p.rangeRestrict_surjective hJ)
          (e.symm.toMonoidHom.comp p.range.subtype) (e.symm.injective.comp p.range.subtype_injective)
      · have hn : n ≠ 0 := by
          rintro rfl
          have : Finite A := Finite.of_injective ρ faith
          exact not_finite A
        let : NeZero n := ⟨hn⟩
        have : Nontrivial (Subrepresentation π) :=
          ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ (Fin n → ℂ)) (congrArg Subrepresentation.toSubmodule h)⟩
        have hirr : π.IsIrreducible := IsSimpleOrder.of_forall_eq_top fun W hb =>
          Classical.byContradiction fun ht => hred ⟨W, hb, ht⟩
        let det := 𝒰.comp ρ
        cases finite_or_infinite det.range with
        | inr hd =>
          obtain ⟨q, hq⟩ := integer_quotient_of_abelian_image det hd
          exact ⟨⊤, inferInstance, q.comp (⊤ : Subgroup A).subtype,
            hq.comp fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
        | inl hd =>
          by_contra H
          have torsion (g : A) (z : ℂ) (hz : z ∈ (ρ g).val.charpoly.roots) (w : ℂ)
              (hw : w ∈ (ρ g).val.charpoly.roots) : IsOfFinOrder (z / w) :=
            Classical.byContradiction fun h => H (mixed n A hg ρ faith g z hz w hw h)
          have := finite_irreducible_image_of_torsion_ratios ρ hirr torsion
          have : Finite A :=
            Finite.of_injective ρ.rangeRestrict (fun _ _ h => faith (congrArg Subtype.val h))
          exact not_finite A
  intro n L _ _ hg
  let p := (𝓪 Complex.ofRealHom).comp L.subtype
  apply step n L hg p
  intro a b hab
  apply Subtype.ext
  apply Units.ext
  ext i j
  apply Complex.ofReal_injective
  exact congrArg (fun m : Matrix.GeneralLinearGroup (Fin n) ℂ => m.val i j) hab

-- Mixed-root callback from GromovRootCopy.root_solution in GROMOV.lean.
theorem linear : LinearLaw := by
  intro transfer G _ _ growth
  rintro ⟨n, ρ, hInf⟩
  have hfg : Group.FG ρ.range := Group.fg_of_surjective ρ.rangeRestrict_surjective
  have hs : Slow ρ.range := (transfer _ _ ρ.rangeRestrict).2 ρ.rangeRestrict_surjective growth
  apply virtual_integer_quotient_pullback ρ.rangeRestrict ρ.rangeRestrict_surjective
  refine linear_quotient_of_mixed_eigenvalues transfer ?_ n ρ.range hfg hInf hs
  intro n A _ _ _ hg ρ _ g z hz w hw ht
  obtain ⟨F, _, _, _, π, a, b, ha, hb, hlt⟩ := transport_mixed_eigenvalues ρ g z w hz hw ht
  exact virtual_quotient_of_separated_roots hg π g a b ha hb hlt

end Gap.LinearPf
end

section
namespace Gap.KernelPf

open Gap GromovPolynomialGrowth

variable {G : Type} [Group G]

private def layers (t : G) (E : Set G) (n : ℕ) : Set G :=
  ⋃ i < n, MulAut.conj (t ^ i) '' E

private lemma layers_finite (t : G) {E : Set G} (hE : E.Finite) (n : ℕ) :
    (layers t E n).Finite :=
  (Set.finite_lt_nat n).biUnion fun _ _ => hE.image _

private lemma mem_layers {t e : G} {E : Set G} {i n : ℕ} (hi : i < n) (he : e ∈ E) :
    MulAut.conj (t ^ i) e ∈ layers t E n :=
  Set.mem_iUnion₂.mpr ⟨i, hi, e, he, rfl⟩

private lemma layers_step (t : G) (E : Set G) (n : ℕ) :
    Subgroup.closure (layers t E n) ≤ Subgroup.closure (layers t E (n+1)) := by
  apply Subgroup.closure_mono
  intro y hy
  obtain ⟨i, hi, hiy⟩ := Set.mem_iUnion₂.mp hy
  exact Set.mem_iUnion₂.mpr ⟨i, Nat.lt_succ_of_lt hi, hiy⟩

/- Adapted from exists_stable_slice in the Open Math Agents merged GROMOV.lean
   (Apache-2.0). Carry the final power of t to keep the word length linear. -/
private lemma pack (t : G) (E : Set G)
    (fresh : ∀ i : ℕ, ∃ e ∈ E, MulAut.conj (t ^ i) e ∉ Subgroup.closure (layers t E i))
    (n : ℕ) : ∃ P : Set G, P.Finite ∧ P ⊆ Subgroup.closure (layers t E n) ∧
      (∀ y ∈ P, y * t ^ n ∈ CayleyBall (insert t E) (2 * n)) ∧ P.ncard = 2 ^ n := by
  let S := insert t E
  let H (i : ℕ) := Subgroup.closure (layers t E i)
  induction n with
  | zero =>
    refine ⟨{1}, Set.finite_singleton _, Set.singleton_subset_iff.mpr (H 0).one_mem,
      ?_, by simp⟩
    rintro y (rfl : y = 1)
    simpa using one_mem_cayleyBall S 0
  | succ i ih =>
    obtain ⟨P, hP, hPH, hB, hc⟩ := ih
    obtain ⟨e, he, hx⟩ := fresh i
    let x := MulAut.conj (t ^ i) e
    let Q := (fun y => y * x) '' P
    have hQ : Q.Finite := hP.image _
    have hd : Disjoint P Q := by
      rw [Set.disjoint_left]
      rintro _ ha ⟨b, hb, rfl⟩
      have hm := (H i).mul_mem ((H i).inv_mem (hPH hb)) (hPH ha)
      have hx' : x ∈ H i := by simpa only [inv_mul_cancel_left] using hm
      exact hx hx'
    have hle : H i ≤ H (i+1) := layers_step t E i
    have ht : t ∈ CayleyBall S 1 := mem_cayleyBall_one_of_mem (Set.mem_insert t E)
    refine ⟨P ∪ Q, hP.union hQ, Set.union_subset (hPH.trans hle) ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (H (i+1)).mul_mem (hle (hPH hy))
        (Subgroup.subset_closure (mem_layers (Nat.lt_succ_self i) he))
    · rintro y (hy | ⟨a, ha, rfl⟩)
      · rw [pow_succ, ← mul_assoc]
        exact cayleyBall_monotone S (by omega : 2*i+1 ≤ 2*(i+1)) (cayleyBall_mul S (hB y hy) ht)
      · have he' : e ∈ CayleyBall S 1 := mem_cayleyBall_one_of_mem (Set.mem_insert_of_mem t he)
        rw [show a * x * t ^ (i+1) = a * t ^ i * e * t by
          simp [x, MulAut.conj_apply, pow_succ, mul_assoc]]
        have h1 := cayleyBall_mul S (hB a ha) he'
        have h2 := cayleyBall_mul S h1 ht
        exact cayleyBall_monotone S (by omega : 2*i+1+1 ≤ 2*(i+1)) h2
    · rw [Set.ncard_union_eq hd hP hQ, show Q.ncard = P.ncard from
        Set.ncard_image_of_injective _ (mul_left_injective x), hc, pow_succ, mul_two]

private lemma stable (h : Slow G) (t : G) {E : Set G} (hE : E.Finite) :
    ∃ n : ℕ, ∀ e ∈ E, MulAut.conj (t ^ n) e ∈ Subgroup.closure (layers t E n) := by
  by_contra! fresh
  apply h (hE.insert t) (by decide : 0 < 2)
  intro n
  obtain ⟨P, _, _, hB, hc⟩ := pack t E fresh n
  have hb : (fun y => y * t ^ n) '' P ⊆ CayleyBall (insert t E) (2*n) := by
    rintro _ ⟨y, hy, rfl⟩
    exact hB y hy
  rw [← hc, ← Set.ncard_image_of_injective P (mul_left_injective (t ^ n))]
  exact Set.ncard_le_ncard hb (cayleyBall_finite (hE.insert t) _)

-- The endpoint is redundant, so conjugate the shorter generating set.
private lemma one_side (h : Slow G) (t : G) {E : Set G} (hE : E.Finite) :
    ∃ n : ℕ, ∀ i : ℕ, ∀ e ∈ E, MulAut.conj (t ^ i) e ∈ Subgroup.closure (layers t E (n+1)) := by
  obtain ⟨n, hn⟩ := stable h t hE
  let H := Subgroup.closure (layers t E n)
  have upto (i : ℕ) (hi : i ≤ n) (e : G) (he : e ∈ E) : MulAut.conj (t ^ i) e ∈ H := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact hn e he
    · exact Subgroup.subset_closure (mem_layers hlt he)
  have step : H.map (MulAut.conj t).toMonoidHom ≤ H := by
    rw [show H = Subgroup.closure (layers t E n) from rfl, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨i, hi, e, he, rfl⟩ := Set.mem_iUnion₂.mp hy
    have hh := upto (i+1) hi e he
    rw [pow_succ', map_mul, MulAut.mul_apply] at hh
    exact hh
  refine ⟨n, fun i e he => layers_step t E n ?_⟩
  induction i with
  | zero => exact upto 0 (Nat.zero_le n) e he
  | succ i ih =>
    rw [pow_succ', map_mul, MulAut.mul_apply]
    exact step ⟨_, ih, rfl⟩

private lemma both_sides (h : Slow G) (t : G) {E : Set G} (hE : E.Finite)
    (K : Subgroup G) [K.Normal] (hK : E ⊆ K) :
    ∃ U : Set G, U.Finite ∧ E ⊆ U ∧ U ⊆ K ∧
      Subgroup.zpowers t ≤ Subgroup.normalizer (Subgroup.closure U) := by
  obtain ⟨n, hn⟩ := one_side h t hE
  obtain ⟨m, hm⟩ := one_side h t⁻¹ hE
  let U := layers t E (n+1) ∪ layers t⁻¹ E (m+1)
  let A := Subgroup.zpowers t
  have repr (x : G) (hx : x ∈ U) : ∃ a ∈ A, ∃ e ∈ E, MulAut.conj a e = x := by
    rcases hx with hx | hx
    · obtain ⟨i, _, he⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨_, Subgroup.npow_mem_zpowers t i, he⟩
    · obtain ⟨i, _, he⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨_, A.pow_mem (A.inv_mem (Subgroup.mem_zpowers t)) i, he⟩
  have all (a : G) (ha : a ∈ A) (e : G) (he : e ∈ E) :
      MulAut.conj a e ∈ Subgroup.closure U := by
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    cases z with
    | ofNat i =>
      rw [Int.ofNat_eq_natCast, zpow_natCast]
      exact Subgroup.closure_mono Set.subset_union_left (hn i e he)
    | negSucc i =>
      rw [zpow_negSucc, ← inv_pow]
      exact Subgroup.closure_mono Set.subset_union_right (hm (i+1) e he)
  refine ⟨U, (layers_finite t hE _).union (layers_finite t⁻¹ hE _), ?_, ?_,
    Subgroup.le_normalizer_closure_iff.mpr ?_⟩
  · intro e he
    exact Or.inl (by simpa using mem_layers (t := t) (Nat.zero_lt_succ n) he)
  · intro x hx
    obtain ⟨a, _, e, he, rfl⟩ := repr x hx
    exact Subgroup.Normal.conj_mem inferInstance e (hK he) a
  · intro a ha x hx
    obtain ⟨b, hb, e, he, rfl⟩ := repr x hx
    have hh := all (a*b) (A.mul_mem ha hb) e he
    rw [map_mul, MulAut.mul_apply] at hh
    exact hh

-- Section and quotient argument adapted from kernel_fg in the same GROMOV.lean.
theorem kernel : KernelLaw := by
  intro G _ _ h f hf
  obtain ⟨S, hgen, hS⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  let sectionHom := zpowersHom G t
  have hsec : f.comp sectionHom = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [sectionHom] using ht
  let error (s : G) := s⁻¹ * sectionHom (f s)
  have herr (s : G) : error s ∈ f.ker := by
    have hh : f (sectionHom (f s)) = f s := DFunLike.congr_fun hsec (f s)
    simp [error, MonoidHom.mem_ker, hh]
  obtain ⟨U, hU, hE, hK, htN⟩ := both_sides h t (hS.image error) f.ker
    (by rintro _ ⟨s, _, rfl⟩; exact herr s)
  let N := Subgroup.closure U
  have he (a : G) (ha : a ∈ S) : error a ∈ N :=
    Subgroup.subset_closure (hE (Set.mem_image_of_mem error ha))
  have hnormal : N.Normal := by
    apply Subgroup.normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    intro a ha
    have hs : sectionHom (f a) ∈ Subgroup.normalizer N :=
      htN (Subgroup.zpow_mem_zpowers t (f a).toAdd)
    have he' : error a ∈ Subgroup.normalizer N := Subgroup.le_normalizer (he a ha)
    have hh := Subgroup.mul_mem _ hs (Subgroup.inv_mem _ he')
    have h1 : sectionHom (f a) * (error a)⁻¹ = a := by
      dsimp only [error]
      rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    rw [h1] at hh
    exact hh
  let q := QuotientGroup.mk' N
  have heq : q = (q.comp sectionHom).comp f := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro a ha
    exact QuotientGroup.eq.mpr (he a ha)
  have hN : N = f.ker := by
    refine le_antisymm ((Subgroup.closure_le _).mpr hK) ?_
    intro a ha
    apply (QuotientGroup.eq_one_iff _).mp
    change q a = 1
    rw [heq, MonoidHom.comp_apply, show f a = 1 from ha, map_one]
  exact (Group.fg_iff_subgroup_fg _).mpr (f.ker.fg_iff.mpr ⟨U, hN, hU⟩)

end Gap.KernelPf
end

section
namespace Gap.PeriodPf

open Gap GromovPolynomialGrowth

variable {G : Type} [Group G]

/- Adapted from the five same-named lemmas in GROMOV.lean (Open Math Agents,
   Apache-2.0, credits in the excerpts section above). Slow supplies the binary packing obstruction
   directly in norm_lt_two_of_conjugation. -/
private theorem norm_lt_two_of_conjugation (h : Slow G)
    (K : Subgroup G) (t : G) (α : K →* K) (ha : ∀ x : K, (α x : G) = t*x*t⁻¹)
    (χ : K →* Multiplicative ℂ) (μ : ℂ)
    (he : ∀ x, (χ (α x)).toAdd = μ * (χ x).toAdd)
    (g : K) (hg : (χ g).toAdd ≠ 0) : ‖μ‖ < 2 := by
  classical
  by_contra! hμ
  let v := (χ g).toAdd
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr hg
  let digit (b : Bool) : K := if b then g else 1
  let a (b : Bool) := (χ (digit b)).toAdd
  have had (b c : Bool) : ‖a b - a c‖ ≤ ‖v‖ := by
    cases b <;> cases c <;> simp [a, digit, v]
  let S : Set G := {t, (g : G)}
  have hS : S.Finite := (Set.finite_singleton _).insert _
  let next (b : Bool) (x : K) := digit b * α x
  have eval (b : Bool) (x : K) : (χ (next b x)).toAdd = a b + μ * (χ x).toAdd := by
    simp [next, a, he]
  have bound (b : Bool) (n : ℕ) (x : K) (hx : (x : G) ∈ CayleyBall S n) :
      (next b x : G) ∈ CayleyBall S (n+3) := by
    have ht := mem_cayleyBall_one_of_mem (show t ∈ S from Set.mem_insert ..)
    have hd : (digit b : G) ∈ CayleyBall S 1 := by
      cases b
      · exact one_mem_cayleyBall ..
      · exact mem_cayleyBall_one_of_mem (by simp [digit, S])
    simpa [next, ha, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
      cayleyBall_mul S hd (cayleyBall_mul S (cayleyBall_mul S ht hx) (cayleyBall_inv S ht))
  -- Each new digit costs at most three letters and preserves separation.
  have pack (n : ℕ) : ∃ w : (Fin n → Bool) → K,
      (∀ i, (w i : G) ∈ CayleyBall S (3*n)) ∧
      ∀ i j, i ≠ j → ‖v‖ ≤ ‖(χ (w i)).toAdd - (χ (w j)).toAdd‖ := by
    induction n with
    | zero =>
      exact ⟨fun _ => 1, fun _ => one_mem_cayleyBall ..,
        fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
    | succ n ih =>
      obtain ⟨w, hball, hsep⟩ := ih
      refine ⟨fun i => next (i 0) (w (Fin.tail i)), fun i => ?_, fun i j hij => ?_⟩
      · simpa [Nat.mul_succ] using bound (i 0) _ _ (hball (Fin.tail i))
      simp only [eval]
      by_cases ht : Fin.tail i = Fin.tail j
      · have h0 : i 0 ≠ j 0 := by
          intro hh
          exact hij (funext fun k => Fin.cases hh (congrFun ht) k)
        rw [ht, add_sub_add_right_eq_sub]
        cases hi : i 0 <;> cases hj : j 0 <;> simp_all [a, digit, v]
      · let z := (χ (w (Fin.tail i))).toAdd
        let z' := (χ (w (Fin.tail j))).toAdd
        have hh : ‖v‖ ≤ ‖z-z'‖ := hsep _ _ ht
        have hm : 2 * ‖v‖ ≤ ‖μ * (z-z')‖ := by rw [norm_mul]; gcongr
        have hr : μ * (z-z') = ((a (i 0) + μ*z) - (a (j 0) + μ*z')) -
            (a (i 0) - a (j 0)) := by ring
        rw [hr] at hm
        change ‖v‖ ≤ ‖(a (i 0) + μ*z) - (a (j 0) + μ*z')‖
        have hh' := norm_sub_le ((a (i 0) + μ*z) - (a (j 0) + μ*z')) (a (i 0) - a (j 0))
        linarith [had (i 0) (j 0)]
  apply h hS (k := 3) (by decide)
  intro n
  obtain ⟨w, hb, hsep⟩ := pack n
  let p (i : Fin n → Bool) : G := w i
  have hp : Function.Injective p := by
    intro i j heq
    by_contra hne
    have hw : w i = w j := Subtype.ext heq
    simpa [hw, hv.not_ge] using hsep i j hne
  have hc := Set.ncard_le_ncard (show Set.range p ⊆ CayleyBall S (3*n) by
    rintro _ ⟨i,rfl⟩; exact hb i) (cayleyBall_finite hS _)
  simpa [Set.ncard_range_of_injective hp, GrowthFunction, Nat.card_fun] using hc

private theorem norm_le_one_of_conjugation (h : Slow G)
    (K : Subgroup G) [K.Normal] (t : G) (χ : K →* Multiplicative ℂ) (μ : ℂ)
    (he : ∀ x, (χ (MulAut.conjNormal t x)).toAdd = μ * (χ x).toAdd)
    (g : K) (hg : (χ g).toAdd ≠ 0) : ‖μ‖ ≤ 1 := by
  by_contra! hμ
  obtain ⟨k, _, hk⟩ := exists_nat_pow_near (by norm_num : (1:ℝ) ≤ 2) hμ
  have hpow (n : ℕ) (x : K) : (χ (MulAut.conjNormal (t^n) x)).toAdd = μ^n * (χ x).toAdd := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, MulAut.mul_apply, he, ih, pow_succ', mul_assoc]
  have hb := norm_lt_two_of_conjugation h K (t^(k+1)) (MulAut.conjNormal _).toMonoidHom
    (MulAut.conjNormal_apply _) χ _ (hpow _) g hg
  rw [norm_pow] at hb
  exact (not_lt_of_ge hk.le) hb

private theorem pow_eq_one_of_conjugation (h : Slow G)
    (K : Subgroup G) [K.Normal] [Group.FG K] (t : G)
    {F : Type*} [Field F] [NumberField F] (χ : K →* Multiplicative F) (μ : F)
    (he : ∀ x, (χ (MulAut.conjNormal t x)).toAdd = μ * (χ x).toAdd)
    (g : K) (hg : (χ g).toAdd ≠ 0) : ∃ n : ℕ, ∃ _ : 0 < n, μ^n = 1 := by
  -- The character image is a nonzero finitely generated lattice stable under μ.
  let L : Submodule ℤ F := χ.toAdditiveLeft.range.toIntSubmodule
  have hfg := AddGroup.fg_of_surjective χ.toAdditiveLeft.rangeRestrict_surjective
  have hL : L.FG := by
    apply (Submodule.fg_iff_addSubgroup_fg L).mpr
    exact (AddGroup.fg_iff_addSubgroup_fg _).mp hfg
  have hn : L ≠ ⊥ := by
    intro hh
    have hm : (χ g).toAdd ∈ L := ⟨g,rfl⟩
    rw [hh] at hm
    exact hg hm
  have hint : IsIntegral ℤ μ := isIntegral_of_smul_mem_submodule L hn hL μ (by
    rintro _ ⟨x,rfl⟩
    exact ⟨MulAut.conjNormal t x, he x⟩)
  refine NumberField.Embeddings.pow_eq_one_of_norm_le_one F ℂ ?_ hint ?_
  · intro hz
    have hh := he ((MulAut.conjNormal t).symm g)
    exact hg (by simpa [hz] using hh)
  · intro φ
    let ψ := φ.toAddMonoidHom.toMultiplicative.comp χ
    apply norm_le_one_of_conjugation h K t ψ _ ?_ g
    · exact fun hz => hg ((map_eq_zero φ).mp hz)
    · intro x
      change φ ((χ (MulAut.conjNormal t x)).toAdd) = φ μ * φ (χ x).toAdd
      rw [he, map_mul]

open Matrix in
private theorem periodic_lattice_vector (h : Slow G)
    (K : Subgroup G) [K.Normal] [Group.FG K] (t : G)
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    (q : K →* Multiplicative (ι → ℤ)) (hq : Function.Surjective q)
    (ha : ∀ x, (q (MulAut.conjNormal t x)).toAdd = M *ᵥ (q x).toAdd) :
    ∃ m : ℕ, 0 < m ∧ ∃ v : ι → ℤ, v ≠ 0 ∧ M^m *ᵥ v = v := by
  classical
  let p := M.charpoly.map (algebraMap ℤ ℚ)
  let F := p.SplittingField
  have : NumberField F := NumberField.of_module_finite ℚ F
  let f := Int.castRingHom F
  let A := M.map f
  have hchar : A.charpoly = p.map (algebraMap ℚ F) := by
    change (M.map f).charpoly = (M.charpoly.map (algebraMap ℤ ℚ)).map (algebraMap ℚ F)
    rw [charpoly_map, Polynomial.map_map]
    exact congrArg (fun φ : ℤ →+* F => M.charpoly.map φ) (Subsingleton.elim _ _)
  have hs : A.charpoly.Splits := hchar ▸ Polynomial.SplittingField.splits p
  obtain ⟨μ, hμ⟩ := hs.exists_eval_eq_zero (Polynomial.degree_ne_of_natDegree_ne (by
    rw [charpoly_natDegree_eq_dim]
    exact Fintype.card_ne_zero))
  rw [eval_charpoly] at hμ
  obtain ⟨w, hw, he⟩ := exists_vecMul_eq_zero_iff.mpr hμ
  have hwμ : w ᵥ* A = μ • w := by
    rw [vecMul_sub, sub_eq_zero] at he
    rw [← he]
    ext i
    simp [Matrix.scalar, Matrix.vecMul_diagonal, mul_comm]
  -- A left eigenvector gives a character on K via the free quotient.
  let χ : K →* Multiplicative F := {
    toFun := fun x => .ofAdd (w ⬝ᵥ (f ∘ (q x).toAdd))
    map_one' := by simp [dotProduct]
    map_mul' := by
      intro x y
      change _ = Multiplicative.ofAdd (_ + _)
      congr 1
      simp [dotProduct, mul_add, Finset.sum_add_distrib] }
  have hχ (x : K) : (χ (MulAut.conjNormal t x)).toAdd = μ * (χ x).toAdd := by
    change w ⬝ᵥ (f ∘ (q _).toAdd) = μ * (w ⬝ᵥ (f ∘ (q x).toAdd))
    rw [ha, show f ∘ (M *ᵥ (q x).toAdd) = A *ᵥ (f ∘ (q x).toAdd) from
      funext (f.map_mulVec M _), dotProduct_mulVec, hwμ, smul_dotProduct, smul_eq_mul]
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by simpa [funext_iff] using hw
  obtain ⟨g, hg⟩ := hq (.ofAdd (Pi.single i 1))
  have hnon : (χ g).toAdd ≠ 0 := by
    change w ⬝ᵥ (f ∘ (q g).toAdd) ≠ 0
    rw [hg]
    change w ⬝ᵥ (f ∘ Pi.single i (1:ℤ)) ≠ 0
    rw [show f ∘ (Pi.single i (1:ℤ)) = Pi.single i 1 by
      ext j
      by_cases hji : j = i <;> simp [hji, Function.comp_apply]]
    simpa using hi
  obtain ⟨m, hm, hroot⟩ := pow_eq_one_of_conjugation h K t χ μ hχ g hnon
  have hp (n : ℕ) : w ᵥ* A^n = μ^n • w := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← vecMul_vecMul, ih, smul_vecMul, hwμ, smul_smul, pow_succ]
  have hdet : (A^m - 1).det = 0 := exists_vecMul_eq_zero_iff.mp ⟨w, hw, by
    rw [vecMul_sub, hp, hroot, one_smul, vecMul_one, sub_self]⟩
  have hz : (M^m - 1).det = 0 := by
    apply (Int.cast_injective (α := F))
    change f _ = f 0
    simpa only [RingHom.map_det, map_sub, map_pow, map_one, map_zero,
      RingHom.mapMatrix_apply] using! hdet
  obtain ⟨v, hv, he⟩ := exists_mulVec_eq_zero_iff.mpr hz
  exact ⟨m, hm, v, hv, by simpa [sub_mulVec, sub_eq_zero] using he⟩

open Matrix in
private theorem periodic_element_of_abelian (h : Slow G)
    (K : Subgroup G) [K.Normal] [Group.FG K] [Infinite K] [IsMulCommutative K] (t : G) :
    ∃ x : K, ¬ IsOfFinOrder x ∧ ∃ m : ℕ, 0 < m ∧ MulAut.conjNormal (t^m) x = x := by
  classical
  let : CommGroup K := { K.toGroup with mul_comm := fun a b => mul_comm' a b }
  obtain ⟨ι, J, _, _, p, hp, k, ⟨e⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod K
  let T := (i : ι) → Multiplicative (ZMod (p i ^ k i))
  let (i : ι) : NeZero (p i ^ k i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  have : Nonempty J := by
    by_contra! hj
    have : Finite K := Finite.of_injective e e.injective
    exact not_finite K
  let Λ := Multiplicative (J → ℤ)
  let E : K ≃* Λ × T := e.trans ((MulEquiv.funMultiplicative J ℤ).symm.prodCongr (MulEquiv.refl T))
  let q := (MonoidHom.fst Λ T).comp E.toMonoidHom
  let s := E.symm.toMonoidHom.comp (MonoidHom.inl Λ T)
  have hqs (v : Λ) : q (s v) = v := by simp [q, s]
  let α := MulAut.conjNormal (H := K) t
  let D := Nat.card T
  have hD : D ≠ 0 := Nat.card_pos.ne'
  -- Raising to the order of the finite factor removes the choice of lift.
  have same {x y : K} (he : q x = q y) : x^D = y^D := by
    apply E.injective
    rw [map_pow, map_pow]
    apply Prod.ext
    · exact congrArg (·^D) he
    · exact pow_card_eq_one'.trans pow_card_eq_one'.symm
  let β := (q.comp α.toMonoidHom).comp s
  let L : (J → ℤ) →ₗ[ℤ] (J → ℤ) := (AddMonoidHom.toMultiplicative.symm β).toIntLinearMap
  let M := LinearMap.toMatrix' L
  have hα (x : K) : (q (α x)).toAdd = M *ᵥ (q x).toAdd := by
    rw [LinearMap.toMatrix'_mulVec]
    change q (α x) = q (α (s (q x)))
    apply pow_left_injective hD
    simpa only [map_pow] using congrArg (fun y => q (α y)) (same (hqs (q x)).symm)
  obtain ⟨m, hm, v, hv, hfix⟩ := periodic_lattice_vector h K t M q
    (fun v => ⟨s v, hqs v⟩) hα
  let x := s (.ofAdd v)
  have hx : q x ≠ 1 := by rw [hqs]; exact hv
  have hp' (n : ℕ) (y : K) : (q (MulAut.conjNormal (t^n) y)).toAdd = M^n *ᵥ (q y).toAdd := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ' t, map_mul, MulAut.mul_apply, hα, ih, pow_succ', ← mulVec_mulVec]
  have hqx : q (MulAut.conjNormal (t^m) x) = q x := by
    apply Multiplicative.toAdd.injective
    rw [hp', show q x = .ofAdd v from hqs _]
    exact hfix
  refine ⟨x^D, ?_, m, hm, by rw [map_pow, same hqx]⟩
  intro hfin
  obtain ⟨n, hn, he⟩ := (hfin.of_pow hD).exists_pow_eq_one
  exact hx ((pow_eq_one_iff_left hn.ne').mp (by simpa only [map_pow, map_one] using congrArg q he))

theorem period : PeriodLaw := by
  intro G _ h K _ _ _ _ t
  exact periodic_element_of_abelian h K t

end Gap.PeriodPf
end

section
/- Adaptations of the Open Math Agents merged Gromov proof (GROMOV.lean,
   Apache-2.0). See the excerpts section above for the original credits. -/
namespace Gap.ExtendPf

open Gap GromovPolynomialGrowth

variable {G : Type} [Group G]

-- From GROMOV.central_element_surjective. The two-generator subgroup gives
-- a finitely generated abelian kernel inside the original kernel's center.
private theorem central_element_surjective (transfer : Transfer) (kernel : KernelLaw)
    (period : PeriodLaw) [Group.FG G] (h : Slow G)
    (f : G →* Multiplicative ℤ) (hf : Function.Surjective f)
    [Group.IsNilpotent f.ker] [Infinite f.ker] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ y : H, y ∈ Subgroup.center H ∧
      f y = 1 ∧ ¬ IsOfFinOrder y := by
  classical
  have := kernel G h f hf
  obtain ⟨a, ha, hinf⟩ := exists_infinite_order_center (G := f.ker)
  obtain ⟨t, ht⟩ := hf (.ofAdd 1)
  let D := (Subgroup.center f.ker).map f.ker.subtype
  let S : Set G := {t, (a : G)}
  let U := Subgroup.closure S
  have hS : S.Finite := (Set.finite_singleton _).insert _
  let := hS.to_subtype
  have htU : t ∈ U := Subgroup.subset_closure (Set.mem_insert ..)
  have haU : (a : G) ∈ U := Subgroup.subset_closure (by simp [S])
  let u : U := ⟨t, htU⟩
  let p := f.comp U.subtype
  let s := zpowersHom G t
  have hs : f.comp s = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [s] using ht
  have hsec : p.comp (zpowersHom U u) = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [p, u] using ht
  have hsur : Function.Surjective p := fun b => ⟨_, DFunLike.congr_fun hsec b⟩
  have hu : U ≤ D ⊔ s.range := by
    apply (Subgroup.closure_le _).mpr
    rintro x (rfl | hx)
    · exact (show s.range ≤ D ⊔ s.range from le_sup_right)
        ⟨.ofAdd 1, by simp [s]⟩
    · obtain rfl : x = a.val := hx
      exact (show D ≤ D ⊔ s.range from le_sup_left) ⟨a, ha, rfl⟩
  let inc : p.ker →* f.ker := (U.subtype.comp p.ker.subtype).codRestrict _ fun x => x.2
  have central (x : p.ker) : inc x ∈ Subgroup.center f.ker := by
    obtain ⟨y, ⟨b, hb, rfl⟩, _, ⟨v, rfl⟩, he⟩ := Subgroup.mem_sup_of_normal_left.mp (hu x.val.2)
    have h1 : v = 1 := by
      have hh := congrArg f he
      simpa [show f b.val = 1 from b.2, show f (s v) = v from DFunLike.congr_fun hs v,
        show f (x.val : G) = 1 from x.2] using hh
    subst v
    have hh : b = inc x := Subtype.ext (by
      change (b : G) = (x.val : G)
      simpa using he)
    exact hh ▸ hb
  have inj : Function.Injective inc := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun a : f.ker => a.val) he))
  have : IsMulCommutative p.ker := ⟨⟨fun x y => inj (by
    rw [map_mul, map_mul]; exact Subgroup.mem_center_iff.mp (central y) _)⟩⟩
  let a' : p.ker := ⟨⟨a, haU⟩, a.2⟩
  have : Infinite p.ker := by
    by_contra! hfin
    exact hinf (inj.isOfFinOrder_iff.mpr (isOfFinOrder_of_finite a') :
      IsOfFinOrder (inc a'))
  have hU : Slow U := (transfer U G U.subtype).1 U.subtype_injective h
  have := kernel U hU p hsur
  obtain ⟨x, hxi, m, hm, hfix⟩ := period U hU p.ker u
  have hcomm : Commute (t^m) ((inc x : f.ker) : G) := mul_inv_eq_iff_eq_mul.mp
    (congrArg (fun y : p.ker => (y.val : G)) hfix)
  have hxi' : ¬ IsOfFinOrder ((inc x : f.ker) : G) :=
    fun hi => hxi ((f.ker.subtype_injective.comp inj).isOfFinOrder_iff.mp
      (show IsOfFinOrder ((f.ker.subtype.comp inc) x) from hi))
  exact finite_index_center_of_period f hf t ht _ (central x) hxi' m hm hcomm

-- subgroup_degree with an arbitrary injection in place of the subtype.
private theorem degree_of_injective {A : Type} [Group A] (e : A →* G)
    (he : Function.Injective e) {d : ℕ} (h : GrowthAtMost G d) : GrowthAtMost A d := by
  intro T hT
  obtain ⟨C, hC, hb⟩ := h _ (hT.image e)
  refine ⟨C, hC, fun n hn => ?_⟩
  have hh : GrowthFunction T n ≤ GrowthFunction (e '' T) n :=
    Set.ncard_le_ncard_of_injOn e
      (fun _ ha => ball_map e (fun a ha => Set.mem_image_of_mem e ha) ha)
      he.injOn (cayleyBall_finite (hT.image e) n)
  exact (Nat.cast_le.mpr hh).trans (hb n hn)

-- Adapted from GROMOV.extension_of_virtual_central_element. Restrict the
-- quotient map to the preimage of the new kernel before dropping the degree.
private theorem kernel_drop {d : ℕ} (p : G →* Multiplicative ℤ)
    [Group.IsNilpotent p.ker] (hd : GrowthAtMost p.ker (d + 1))
    (H : Subgroup G) {B : Type} [Group B] (π : H →* B) (hπ : Function.Surjective π)
    (q : B →* Multiplicative ℤ) (hcomp : ∀ x : H, q (π x) = p x)
    (z : H) (hz : π z = 1) (hi : ¬ IsOfFinOrder z) :
    Group.IsNilpotent q.ker ∧ GrowthAtMost q.ker d := by
  let K := q.ker.comap π
  let inc : K →* p.ker := (H.subtype.comp K.subtype).codRestrict p.ker
    fun x => (hcomp x.val).symm.trans x.2
  have inj : Function.Injective inc := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun a : p.ker => a.val) he))
  have : Group.IsNilpotent K := nilpotent_of_injective inc inj
  let r := π.subgroupComap q.ker
  have hr : Function.Surjective r := π.subgroupComap_surjective_of_surjective q.ker hπ
  let w : K := ⟨z, show q (π z) = 1 by rw [hz, map_one]⟩
  have hw : ¬ IsOfFinOrder w :=
    fun h => hi (K.subtype_injective.isOfFinOrder_iff.mpr h : IsOfFinOrder (K.subtype w))
  exact ⟨Group.nilpotent_of_surjective r hr,
    quotient_degree_drop r hr w (Subtype.ext hz) hw (degree_of_injective inc inj hd)⟩

-- From GROMOV.cyclic_extension. Restriction to finite index can shrink the image.
private theorem reduce_range {d : ℕ} (p : G →* Multiplicative ℤ)
    (hn : Group.IsNilpotent p.ker) (hd : GrowthAtMost p.ker d)
    (step : ∀ q : G →* Multiplicative ℤ, Function.Surjective q →
      Group.IsNilpotent q.ker → GrowthAtMost q.ker d → Group.IsVirtuallyNilpotent G) :
    Group.IsVirtuallyNilpotent G := by
  cases finite_or_infinite p.range with
  | inl hfin => exact ⟨p.ker, hn, Subgroup.finiteIndex_ker p⟩
  | inr hi =>
    let e := (intCyclicMulEquiv (G := p.range)).symm
    let q := e.toMonoidHom.comp p.rangeRestrict
    have hk : q.ker = p.ker := by ext; simp [q, MonoidHom.mem_ker]
    exact step q (e.surjective.comp p.rangeRestrict_surjective) (hk ▸ hn) (hk ▸ hd)

-- GROMOV.extension_of_virtual_central_element, inducting on the kernel alone.
private theorem by_degree (transfer : Transfer) (kernel : KernelLaw) (period : PeriodLaw)
    (d : ℕ) : ∀ (A : Type) [Group A] [Group.FG A], Slow A →
      ∀ p : A →* Multiplicative ℤ, Group.IsNilpotent p.ker →
        GrowthAtMost p.ker d → Group.IsVirtuallyNilpotent A := by
  induction d with
  | zero =>
    intro A _ _ h p hn hd
    apply reduce_range p hn hd
    intro q hq _ hdq
    have := kernel A h q hq
    have := finite_of_degree_zero hdq
    exact virtually_nilpotent_of_finite_conjugation q
  | succ d ih =>
    intro A _ _ h f hn hd
    apply reduce_range f hn hd
    intro p hp hnil hdeg
    cases finite_or_infinite p.ker with
    | inl hfin => exact virtually_nilpotent_of_finite_conjugation p
    | inr hinf =>
      obtain ⟨H, hH, z, hz, hpz, hi⟩ := central_element_surjective transfer kernel period h p hp
      let Z := Subgroup.zpowers z
      have hZ : Z ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hz
      have : Z.Normal := ⟨fun x hx y => by
        simpa [Subgroup.mem_center_iff.mp (hZ hx) y, mul_assoc] using hx⟩
      let π := QuotientGroup.mk' Z
      let pH := p.comp H.subtype
      let q := QuotientGroup.lift Z pH (Subgroup.zpowers_le.mpr hpz)
      have hπ := QuotientGroup.mk'_surjective Z
      obtain ⟨hnq, hdq⟩ := kernel_drop p hdeg H π hπ q (fun _ => rfl) z
        ((QuotientGroup.eq_one_iff z).mpr (Subgroup.mem_zpowers z)) hi
      have hsub : Slow H := (transfer H A H.subtype).1 H.subtype_injective h
      have hquot : Slow (H ⧸ Z) := (transfer H (H ⧸ Z) π).2 hπ hsub
      have : Group.FG (H ⧸ Z) := Group.fg_of_surjective hπ
      exact virtually_nilpotent_over_finite_index H (virtually_nilpotent_of_central_kernel π hπ
        (by simpa [π] using hZ) (ih (H ⧸ Z) hquot q hnq hdq))

-- From GROMOV.extension_of_nilpotent_kernel_case. Start the degree bound
-- on the nilpotent kernel obtained by characteristic refinement.
theorem extend : ExtendLaw := by
  intro transfer kernel period G _ _ hg f hf hv
  have := kernel G hg f hf
  obtain ⟨N, hn, hi⟩ := hv
  obtain ⟨C, hc, hci, hCN⟩ := characteristic_refinement N
  have : Group.IsNilpotent C := Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hCN)
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  let s := zpowersHom G t
  have hs : f.comp s = MonoidHom.id _ := by
    apply (zpowersHom _).symm.injective
    simpa [s] using ht
  obtain ⟨H, hI, hsur, ⟨e⟩⟩ := restrict_split_extension f s (DFunLike.congr_fun hs) C
  have hH : Slow H := (transfer H G H.subtype).1 H.subtype_injective hg
  let p := f.comp H.subtype
  have := kernel H hH p hsur
  have hp : Group.IsNilpotent p.ker := Group.nilpotent_of_mulEquiv e.symm
  obtain ⟨d, hd⟩ := exists_growth_degree (polynomial_of_nilpotent p.ker hp)
  exact virtually_nilpotent_over_finite_index H (by_degree transfer kernel period d H hH p hp hd)

end Gap.ExtendPf
end

section
namespace Gap.DescentPf

open Gap Filter
open scoped Pointwise

variable {H K : Type} [Group H] [Group K] {C : ℕ} {A : ℕ → ℕ → Finset H}

private lemma alphabet_exists (H : Type) [Group H] [Group.FG H] :
    ∃ T : Finset H, Alphabet T := by
  classical
  obtain ⟨_, S, _, hS⟩ := Group.fg_iff'.mp (inferInstance : Group.FG H)
  refine ⟨insert 1 (S ∪ S⁻¹), Finset.mem_insert_self .., ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · simp
    apply Finset.mem_insert_of_mem
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Finset.mem_union_right _ (Finset.inv_mem_inv hx)
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_inv.mp hx
      exact Finset.mem_union_left _ (by simpa using hy)
  · apply top_unique
    refine hS.ge.trans (Subgroup.closure_mono ?_)
    intro x hx
    exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)

private def Budget (A : ℕ → ℕ → Finset H) (p : ℕ) : Prop :=
  ∀ᶠ i in atTop, ∀ F ⊆ A i 3, Apart (A i 2) F → F.card ≤ p

private lemma budget_zero (hA : Scales C A) (h : Budget A 0) : False := by
  unfold Budget at h
  obtain ⟨i, hi⟩ := h.exists
  have one := hi {1} (Finset.singleton_subset_iff.mpr (hA.unit i 3)) (by
    intro x hx y hy _
    exact (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)
  simp at one

-- A single lift of 1 moves a maximizer past every quotient value in the smaller set.
private lemma escape (hA : Scales C A) (J : Subgroup H)
    (f : J →* Multiplicative ℤ) (hf : Function.Surjective f) :
    ∀ᶠ i in atTop, ∃ x ∈ A i 3, ∀ z : f.ker, (J.subtype (z : J))⁻¹ * x ∉ A i 2 := by
  obtain ⟨t, ht⟩ := hf (Multiplicative.ofAdd 1)
  filter_upwards [hA.exhaust (J.subtype t)] with i hi
  let Y := J.subtype ⁻¹' (A i 2 : Set H)
  have hY : Y.Finite := (A i 2).finite_toSet.preimage J.subtype_injective.injOn
  have h1 : (1 : J) ∈ Y := by
    change J.subtype 1 ∈ A i 2
    rw [map_one]
    exact hA.unit i 2
  obtain ⟨y, hy, hmax⟩ := Y.exists_max_image (fun u => (f u).toAdd) hY ⟨1, h1⟩
  refine ⟨J.subtype (y * t), ?_, ?_⟩
  · rw [map_mul]
    exact hA.mul i 2 1 _ _ hy hi
  · intro z hz
    have hmem : (z : J)⁻¹ * (y * t) ∈ Y := by
      change J.subtype _ ∈ A i 2
      rwa [map_mul, map_inv]
    have hle := hmax _ hmem
    have hz1 : f z = 1 := z.property
    simp only [map_mul, map_inv, hz1, inv_one, one_mul, ht, toAdd_mul, toAdd_ofAdd] at hle
    omega

private lemma apart_insert [DecidableEq H] (hA : Scales C A) {i : ℕ} {F : Finset H}
    (hF : Apart (A i 2) F) {x : H} (hx : ∀ z ∈ F, z⁻¹ * x ∉ A i 2) :
    x ∉ F ∧ Apart (A i 2) (insert x F) := by
  constructor
  · exact fun h => hx x h (by simpa using hA.unit i 2)
  · intro y hy z hz h
    rcases Finset.mem_insert.mp hy with rfl | hyF <;>
      rcases Finset.mem_insert.mp hz with rfl | hzF
    · rfl
    · exact (hx z hzF (by simpa using hA.inv i 2 _ h)).elim
    · exact (hx y hyF h).elim
    · exact hF y hyF z hzF h

-- Pullback at multiplier 2 preserves separation, and at 3 it preserves containment.
private lemma budget_drop (hA : Scales C A) {p : ℕ} (hp : Budget A (p + 1))
    (j : K →* H) (hj : Function.Injective j) {D : ℕ → ℕ → Finset K}
    (hd : ∀ i a z, z ∈ D i a ↔ j z ∈ A i a)
    (hex : ∀ᶠ i in atTop, ∃ x ∈ A i 3, ∀ z, (j z)⁻¹ * x ∉ A i 2) :
    Budget D p := by
  classical
  unfold Budget at hp ⊢
  filter_upwards [hp, hex] with i hi h
  obtain ⟨x, hx, hsep⟩ := h
  intro F hF hpair
  have hsub : F.image j ⊆ A i 3 := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    exact (hd i 3 z).mp (hF hz)
  have hap : Apart (A i 2) (F.image j) := by
    intro y hy w hw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    intro huv
    refine congrArg j (hpair u hu v hv ?_)
    exact (hd i 2 _).mpr (by rwa [map_mul, map_inv])
  obtain ⟨hnew, hins⟩ := apart_insert hA hap (x := x) (by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact hsep z)
  have hcard := hi _ (Finset.insert_subset hx hsub) hins
  rw [Finset.card_insert_of_notMem hnew, Finset.card_image_of_injective _ hj] at hcard
  exact Nat.le_of_succ_le_succ hcard

-- Adapted from GROMOV.lean, solution_of_cyclic_reduction, with a common ambient sequence.
theorem descent : DescentLaw := by
  classical
  intro transfer kernel extend C _ quotient G _ _ slow supply
  obtain ⟨B, pull⟩ := supply
  have step (p : ℕ) : ∀ (H : Type) [Group H] [Group.FG H] (e : H →* G),
      Function.Injective e → ∀ A : ℕ → ℕ → Finset H, Scales C A →
      (∀ i a z, z ∈ A i a ↔ e z ∈ B i a) → Budget A p → Group.IsVirtuallyNilpotent H := by
    induction p with
    | zero =>
      intro H _ _ e _ A hA _ hp
      exact (budget_zero hA hp).elim
    | succ p ih =>
      intro H _ _ e he A hA hB hp
      cases finite_or_infinite H with
      | inl hfin => exact finite_case.2
      | inr hinf =>
        have slowH : Slow H := (transfer H G e).1 he slow
        obtain ⟨T, hT⟩ := alphabet_exists H
        obtain ⟨J, hJ, f, hf⟩ := quotient H T A slowH hT hA
        have slowJ : Slow J := (transfer J H J.subtype).1 J.subtype_injective slowH
        haveI : Group.FG f.ker := kernel J slowJ f hf
        let j := J.subtype.comp f.ker.subtype
        have hj : Function.Injective j := J.subtype_injective.comp f.ker.subtype_injective
        obtain ⟨D, hD, hBD⟩ := pull f.ker (e.comp j) (he.comp hj)
        apply virtually_nilpotent_over_finite_index J
        apply extend J slowJ f hf
        refine ih f.ker (e.comp j) (he.comp hj) D hD hBD ?_
        exact budget_drop hA hp j hj (fun i a z =>
          (hBD i a z).trans (hB i a (j z)).symm) (escape hA J f hf)
  obtain ⟨A, hA, hB⟩ := pull G (MonoidHom.id G) Function.injective_id
  exact step (C ^ 3) G (MonoidHom.id G) Function.injective_id A hA hB
    (Eventually.of_forall fun i => hA.pack i 3)

end Gap.DescentPf
end

/-- If a finitely generated group is not virtually nilpotent and S is a finite symmetric generating set that contains 1, then for ε ≥ 1/2
the ratio of the sizes of the balls of radius (1+ε)n (rounded down) and n tends to infinity. -/
theorem OMA.solution : OMA.R_mo_499515_R2.H1 :=
  Gap.target Gap.ScalePf.scale Gap.EscapePf.escape Gap.CutPf.cut Gap.EnergyPf.energy Gap.GramPf.gram Gap.RealizePf.realize
    Gap.CompactPf.compact Gap.SpectralPf.spectral Gap.DetectPf.detect Gap.LinearPf.linear Gap.KernelPf.kernel Gap.PeriodPf.period
    Gap.ExtendPf.extend Gap.DescentPf.descent
