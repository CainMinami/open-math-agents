import OMAReductions.R_Erdos359_erdos_359_parts_i_R2
import Mathlib

-- Reduction Erdos359.erdos_359.parts.i.R2.H2.R2 of step Erdos359.erdos_359.parts.i.R2.H2
-- Credit: @vovakirdan

/-!
# An exact criterion for the Andrews asymptotic

Let C(n) count selected integers up to n, g(n)=C(n) log n/n and
D(n)=log log n. Let T(n) count proper consecutive intervals of sum
at most n, including repetitions.

For any strictly increasing positive integer sequence the proposed
asymptotic is equivalent to the following pair of tests:

* one-sided slow increase of g from i to n when sqrt(n) ≤ i ≤ n,
* T(n)/n asymptotic to log(2) D(n), with no density on the right.

The transfer is deterministic. The proper mean is within four of
a weighted sum of g over the square-root window. Its weights sum
to log 2 in the limit. Use a past window and then a future window
ending at the square to get both pointwise bounds from one-sided
control. The converse follows by squeezing the weighted sum between
its extrema and inverting the counting function.

The two tests remain open for the greedy sequence. Their individual
consequences are included. H1 alone upgrades the local Porubsky
bound to a pointwise upper bound and implies part (ii). H2 alone
gives the conjectured density along one cutoff per window.
-/

namespace OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R2

open Filter Topology Asymptotics Finset

/- Finite endpoint estimates and elementary log facts from our
earlier contribution for the block mean in PR 277638. -/
lemma offset_bound {A : ℕ → ℕ} (a : ∀ i, i+1 ≤ A i)
    {i j N : ℕ} (s : ∑ t ∈ Icc i j, A t ≤ N) : j-i < 2*N.sqrt ∨ j < i := by
  by_cases e : j < i
  · exact Or.inr e
  left
  by_contra! h
  let k := N.sqrt
  have b : i + 2*k ≤ j := by unfold k; omega
  apply (Nat.lt_succ_sqrt N).not_ge
  calc
    (k+1)*(k+1) = ∑ _t ∈ Icc (i+k) (i+2*k), (k+1) := by
      rw [sum_const,smul_eq_mul,Nat.card_Icc,show i+2*k+1-(i+k)=k+1 by omega]
    _ ≤ ∑ t ∈ Icc (i+k) (i+2*k), A t := by
      refine sum_le_sum fun t ht => ?_
      have ht' := (mem_Icc.mp ht).1
      exact le_trans (by omega) (a t)
    _ ≤ ∑ t ∈ Icc i j, A t := by
      apply sum_le_sum_of_subset
      intro t ht
      simp only [mem_Icc] at ht ⊢
      omega
    _ ≤ N := s

/-- Count by starting value. The only omitted starts are the
terms at most the square root, each with a short interval. -/
theorem by_start (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i) (N : ℕ) :
    let B := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N)
    let S := (range (N+1)).filter fun i => N.sqrt < A i ∧ A i ≤ N
    let C := (range (N+1)).filter fun i => A i ≤ N.sqrt
    B.card ≤ ∑ i ∈ S, N / A i + C.card * (2*N.sqrt) := by
  intro B S C
  let X : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun i => range (N/A i))
  let Y : Finset (Σ _ : ℕ, ℕ) := C.sigma (fun _ => range (2*N.sqrt))
  have p : X.card = ∑ i ∈ S, N / A i := by simp [X,card_sigma]
  have q : Y.card = C.card * (2*N.sqrt) := by simp [Y,card_sigma]
  rw [← p,← q]
  refine le_trans ?_ (card_union_le X Y)
  apply card_le_card_of_injOn (fun p => (⟨p.1,p.2-p.1⟩ : Σ _ : ℕ, ℕ))
  · rintro ⟨i,j⟩ h
    simp only [B,mem_coe,mem_filter,mem_product,mem_range] at h
    obtain ⟨⟨hi,hj⟩,ij,t⟩ := h
    by_cases small : A i ≤ N.sqrt
    · apply mem_union_right
      exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,small⟩,
        mem_range.mpr ((offset_bound a t).resolve_right (not_lt.mpr ij.le))⟩
    have H : (j-i+1) * A i ≤ N := by
      calc
        _ = ∑ _t ∈ Icc i j, A i := by
          rw [sum_const,smul_eq_mul,Nat.card_Icc,show j+1-i=j-i+1 by omega]
        _ ≤ ∑ t ∈ Icc i j, A t := sum_le_sum fun t ht => ha.monotone (mem_Icc.mp ht).1
        _ ≤ N := t
    have b : A i ≤ N :=
      (single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl,ij.le⟩)).trans t
    apply mem_union_left
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hi,lt_of_not_ge small,b⟩,
      mem_range.mpr ((Nat.le_div_iff_mul_le (lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge small))).mpr H)⟩
  · rintro ⟨i,j⟩ h ⟨u,v⟩ g eq
    have e : i = u := congrArg Sigma.fst eq
    have d : j-i = v-u := congrArg (fun p : Σ _ : ℕ, ℕ => p.2) eq
    have x : i < j := (mem_filter.mp h).2.1
    have y : u < v := (mem_filter.mp g).2.1
    exact Prod.ext e (show j=v by omega)

/-- Count by ending value. The error terms account for singletons
and for impossible starts before the first term. -/
theorem by_end (A : ℕ → ℕ) (ha : StrictMono A) (N : ℕ) :
    let B := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N)
    let S := (range (N+1)).filter fun i => N.sqrt < A i ∧ A i ≤ N
    ∑ i ∈ S, N/A i ≤ B.card + S.card + N := by
  intro B S
  let X : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun i => range (N/A i))
  let Y : Finset (Σ _ : ℕ, ℕ) := (range N.sqrt).sigma (fun _ => range N.sqrt)
  let F (p : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨p.2,p.2-p.1⟩
  let D (j : ℕ) : Σ _ : ℕ, ℕ := ⟨j,0⟩
  have sub : X ⊆ B.image F ∪ S.image D ∪ Y := by
    rintro ⟨j,l⟩ h
    obtain ⟨hs,hl⟩ := mem_sigma.mp h
    have H : l < N/A j := mem_range.mp hl
    have a : j < N+1 := mem_range.mp (mem_filter.mp hs).1
    have b : N.sqrt < A j := (mem_filter.mp hs).2.1
    by_cases large : j < l
    · have lt : N/A j < N.sqrt+1 := by
        apply (Nat.div_lt_iff_lt_mul (lt_of_le_of_lt (Nat.zero_le _) b)).mpr
        exact (Nat.lt_succ_sqrt N).trans_le (Nat.mul_le_mul_left _ b)
      apply mem_union_right
      exact mem_sigma.mpr ⟨mem_range.mpr (show j < N.sqrt by omega),
        mem_range.mpr (show l < N.sqrt by omega)⟩
    apply mem_union_left
    by_cases z : l = 0
    · subst l
      exact mem_union_right _ (mem_image_of_mem D hs)
    have mul : (l+1)*A j ≤ N := (Nat.le_div_iff_mul_le
      (lt_of_le_of_lt (Nat.zero_le _) b)).mp H
    have sum : ∑ t ∈ Icc (j-l) j, A t ≤ N := by
      calc
        _ ≤ ∑ _t ∈ Icc (j-l) j, A j := sum_le_sum fun t ht => ha.monotone (mem_Icc.mp ht).2
        _ = (l+1)*A j := by
          rw [sum_const,smul_eq_mul,Nat.card_Icc,show j+1-(j-l)=l+1 by omega]
        _ ≤ N := mul
    apply mem_union_left
    refine mem_image.mpr ⟨(j-l,j),?_,?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (show j-l < N+1 by omega),
        mem_range.mpr a⟩,show j-l < j by omega,sum⟩
    · simp [F,show j-(j-l)=l by omega]
  have p : X.card = ∑ i ∈ S, N/A i := by simp [X,card_sigma]
  have q : Y.card = N.sqrt*N.sqrt := by simp [Y,card_sigma]
  rw [← p]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
    (q.le.trans (Nat.sqrt_le N))))

lemma window_eq (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i) (N : ℕ) :
    let S := (range (N+1)).filter fun i => N.sqrt < A i ∧ A i ≤ N
    let w (n : ℕ) := (Set.range A).indicator (fun k : ℕ => (k:ℝ)⁻¹) n
    ∑ i ∈ S, (A i:ℝ)⁻¹ = ∑ n ∈ Ico N.sqrt N, w (n+1) := by
  classical
  intro S w
  let T := (Ico N.sqrt N).filter (fun n => n+1 ∈ Set.range A)
  have e : ∑ n ∈ T, (↑(n+1:ℕ):ℝ)⁻¹ = ∑ n ∈ Ico N.sqrt N, w (n+1) := by
    unfold T
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : n+1 ∈ Set.range A
    · simp [w,h]
    · simp [w,h]
  rw [← e]
  refine sum_bij (fun i _ => A i - 1) ?_ ?_ ?_ ?_
  · intro i hi
    have H := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,⟨i,by omega⟩⟩
  · intro i hi j hj eq
    have := a i
    have := a j
    exact ha.injective (by omega)
  · intro n hn
    obtain ⟨t,i,eq⟩ := mem_filter.mp hn
    have h := mem_Ico.mp t
    have := a i
    exact ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩,by omega⟩
  · intro i hi
    have := a i
    rw [show A i - 1 + 1 = A i by omega]

/-- The proper block count divided by N differs from a reciprocal
sum on the multiplicative window by at most three. -/
theorem finite_error (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (N : ℕ) (pos : 0 < N) :
    let B := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N)
    let w (n : ℕ) := (Set.range A).indicator (fun k : ℕ => (k:ℝ)⁻¹) n
    |(B.card:ℝ) / N - ∑ n ∈ Ico N.sqrt N, w (n+1)| ≤ 3 := by
  intro B w
  let S := (range (N+1)).filter fun i => N.sqrt < A i ∧ A i ≤ N
  let C := (range (N+1)).filter fun i => A i ≤ N.sqrt
  let U := ∑ i ∈ S, N/A i
  have c : C.card ≤ N.sqrt := by
    refine le_trans (card_le_card (t:=range N.sqrt) ?_) (card_range _).le
    intro i hi
    exact mem_range.mpr ((a i).trans (mem_filter.mp hi).2)
  have size : S.card ≤ N := by
    refine le_trans (card_le_card (t:=range N) ?_) (card_range _).le
    intro i hi
    exact mem_range.mpr ((a i).trans (mem_filter.mp hi).2.2)
  have upper : B.card ≤ U + 2*N := by
    apply (by_start A ha a N).trans
    apply Nat.add_le_add_left
    exact (Nat.mul_le_mul_right _ c).trans (by nlinarith [Nat.sqrt_le N])
  have lower : U ≤ B.card + S.card + N := by_end A ha N
  let V := ∑ i ∈ S, (A i:ℝ)⁻¹
  have mul : V * N = ∑ i ∈ S, (N:ℝ) / (A i:ℝ) := by
    unfold V
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by rw [mul_comm,div_eq_mul_inv]
  have ul : (U:ℝ) ≤ V * N := by
    rw [mul]
    unfold U
    rw [Nat.cast_sum]
    exact sum_le_sum fun _ _ => Nat.cast_div_le
  have lu : V * N ≤ (U:ℝ) + S.card := by
    rw [mul]
    calc
      _ ≤ ∑ i ∈ S, (↑(N/A i:ℕ) + 1:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        have ai : 0 < A i := by have := a i; omega
        have h := (Nat.div_lt_iff_lt_mul ai).mp (Nat.lt_succ_self (N/A i))
        apply (div_le_iff₀ (by exact_mod_cast ai : 0 < (A i:ℝ))).mpr
        exact_mod_cast h.le
      _ = (U:ℝ) + S.card := by simp [U,sum_add_distrib]
  have g : (B.card:ℝ) ≤ U + 2*(N:ℝ) := by exact_mod_cast upper
  have f : (U:ℝ) ≤ (B.card:ℝ) + S.card + N := by exact_mod_cast lower
  have sc : (S.card:ℝ) ≤ (N:ℝ) := by exact_mod_cast size
  have pn : (0:ℝ) < N := by exact_mod_cast pos
  have E : V = ∑ n ∈ Ico N.sqrt N, w (n+1) := window_eq A ha a N
  rw [← E,abs_le,le_sub_iff_add_le,sub_le_iff_le_add,le_div_iff₀ pn,div_le_iff₀ pn]
  constructor <;> linarith

lemma root_top : Tendsto Nat.sqrt atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop (b*b)] with n h
  exact Nat.le_sqrt.mpr h

lemma log_top : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma double_top : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
  Real.tendsto_log_atTop.comp log_top

lemma log_step (n : ℕ) (hn : 1 < n) :
    0 < Real.log n ∧ Real.log n < Real.log (↑(n+1:ℕ)) ∧
      Real.log (↑(n+1:ℕ)) ≤ Real.log 2 + Real.log n := by
  have a : (1:ℝ) < n := by exact_mod_cast hn
  have b : (0:ℝ) < n := by linarith
  refine ⟨Real.log_pos a,Real.log_lt_log b (by push_cast; linarith),?_⟩
  rw [← Real.log_mul (by norm_num) b.ne']
  exact Real.log_le_log (by positivity) (by push_cast; linarith)

lemma step_ratio :
    Tendsto (fun n : ℕ => Real.log n / Real.log (↑(n+1:ℕ))) atTop (𝓝 1) := by
  have t := (tendsto_add_atTop_iff_nat 1).mpr log_top
  have b := (tendsto_const_nhds (x:=(1:ℝ))).sub
    ((tendsto_const_nhds (x:=Real.log 2)).div_atTop t)
  rw [sub_zero] at b
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' b tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with n hn
    obtain ⟨a,c,d⟩ := log_step n hn
    change 1 - Real.log 2 / Real.log (↑(n+1:ℕ)) ≤ _
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (a.trans c)]
    linarith
  · filter_upwards [eventually_gt_atTop 1] with n hn
    obtain ⟨a,c,_⟩ := log_step n hn
    exact (div_le_one (a.trans c)).mpr c.le

theorem log_span :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    Tendsto (fun n => D n - D n.sqrt) atTop (𝓝 (Real.log 2)) ∧
      Tendsto (fun n : ℕ => D n.sqrt / D n) atTop (𝓝 1) := by
  intro L D
  have b := (tendsto_const_nhds (x:=(2:ℝ))).add
    ((tendsto_const_nhds (x:=2*Real.log 2)).div_atTop (log_top.comp root_top))
  rw [add_zero] at b
  have e : ∀ᶠ n : ℕ in atTop, 1 < n.sqrt := root_top.eventually (eventually_gt_atTop 1)
  have ratio : Tendsto (fun n : ℕ => L n / L n.sqrt) atTop (𝓝 2) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_
    · filter_upwards [e] with n hn
      have p := (log_step _ hn).1
      rw [le_div_iff₀ p]
      unfold L
      have h : (n.sqrt:ℝ)^2 ≤ n := by
        rw [sq]
        exact_mod_cast Nat.sqrt_le n
      have q := Real.log_le_log (by have : 0 < n.sqrt := (by omega); positivity) h
      rw [Real.log_pow] at q
      norm_num at q
      exact q
    · filter_upwards [e] with n hn
      obtain ⟨a,_,d⟩ := log_step _ hn
      have c : (n:ℝ) < (↑(n.sqrt+1:ℕ):ℝ)^2 := by exact_mod_cast Nat.lt_succ_sqrt' n
      have npos : 0 < n := by have := Nat.sqrt_le_self n; omega
      have h := Real.log_lt_log (by positivity) c
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      change L n / L n.sqrt ≤ 2 + 2 * Real.log 2 / L n.sqrt
      rw [div_le_iff₀ a, add_mul, div_mul_cancel₀ _ a.ne']
      unfold L
      linarith
  have span : Tendsto (fun n => D n - D n.sqrt) atTop (𝓝 (Real.log 2)) := by
    apply ((Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp ratio).congr'
    filter_upwards [e] with n hn
    have h := Nat.sqrt_le_self n
    exact Real.log_div (log_step n (by omega)).1.ne' (log_step _ hn).1.ne'
  refine ⟨span,?_⟩
  have u := (tendsto_const_nhds (x:=(1:ℝ))).sub (span.div_atTop double_top)
  rw [sub_zero] at u
  apply u.congr'
  filter_upwards [double_top.eventually_ne_atTop 0] with n hn
  change 1 - (D n - D n.sqrt) / D n = _
  have dn : D n ≠ 0 := hn
  field_simp
  ring

lemma log_piece {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    (y - x) / y ≤ Real.log y - Real.log x := by
  rw [sub_div,div_self b.ne',← Real.log_div b.ne' a.ne']
  simpa only [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos b a)

lemma count_eq (A : ℕ → ℕ) (a : ∀ i, i+1 ≤ A i) {N n : ℕ} (h : n ≤ N) :
    ((range (N+1)).filter fun i => A i ≤ n) =
    ((range (n+1)).filter fun i => A i ≤ n) := by
  ext i
  have := a i
  simp only [mem_filter,mem_range]
  omega

theorem capped_identity (A : ℕ → ℕ) (N m : ℕ) (hm : 0 < m) (mn : m ≤ N) :
    let C (n : ℕ) := (((range (N+1)).filter fun i => A i ≤ n).card : ℝ)
    let S := (range (N+1)).filter fun i => A i ≤ N
    ∑ i ∈ S, (↑(max m (A i)):ℝ)⁻¹ = C N / N + ∑ n ∈ Ico m N, C n / n / ((n:ℝ)+1) := by
  intro C S
  let G (i n : ℕ) : ℝ := if A i ≤ n then (↑(max m (A i)):ℝ)⁻¹ - (n:ℝ)⁻¹ else 0
  let F (n : ℕ) := ∑ i ∈ range (N+1), G i n
  have zero : F m = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases h : A i ≤ m
    · simp [G,h]
    · simp [G,h]
  have step (n) (hn : n ∈ Ico m N) : F (n+1)-F n = C n / n / ((n:ℝ)+1) := by
    have na := (mem_Ico.mp hn).1
    have p : 0 < (n:ℝ) := by exact_mod_cast hm.trans_le na
    calc
      _ = ∑ i ∈ (range (N+1)).filter (fun i => A i ≤ n),
          (1 / (n:ℝ) / ((n:ℝ)+1)) := by
        unfold F
        rw [← sum_sub_distrib,sum_filter]
        refine sum_congr rfl fun i _ => ?_
        by_cases h : A i ≤ n
        · simp only [G,if_pos h,if_pos (h.trans (Nat.le_succ n)),Nat.cast_add,Nat.cast_one]
          field_simp
          ring
        by_cases d : A i = n+1
        · simp only [G,d,if_pos le_rfl,max_eq_right (na.trans (Nat.le_succ n)),sub_self,
            if_neg (Nat.not_succ_le_self n)]
        · have e : ¬ A i ≤ n+1 := by omega
          simp [G,e,h]
      _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold C; ring
  have final : F N = (∑ i ∈ S, (↑(max m (A i)):ℝ)⁻¹) - C N / N := by
    change (∑ i ∈ range (N+1), if A i ≤ N then (↑(max m (A i)):ℝ)⁻¹ - (N:ℝ)⁻¹ else 0) = _
    rw [← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul]
    simp only [C,S,div_eq_mul_inv]
  have e := (sum_Ico_sub F mn).symm.trans (sum_congr rfl step)
  rw [zero,final] at e
  linarith

lemma log_product {x y a b : ℕ → ℝ} (tx : Tendsto x atTop atTop)
    (ty : Tendsto y atTop atTop) (ta : Tendsto a atTop atTop)
    (tb : Tendsto b atTop atTop)
    (lo : (fun i => Real.log (a i)) =o[atTop] (fun i => Real.log (y i)))
    (hi : (fun i => Real.log (b i)) =o[atTop] (fun i => Real.log (y i)))
    (h : x ~[atTop] (fun i => y i*a i/b i)) :
    (fun i => Real.log (x i)) ~[atTop] (fun i => Real.log (y i)) := by
  refine (h.log (h.tendsto_atTop tx)).trans ?_
  apply ((IsEquivalent.refl.add_isLittleO lo).sub_isLittleO hi).congr_left
  filter_upwards [ty.eventually_ne_atTop 0,ta.eventually_ne_atTop 0,
    tb.eventually_ne_atTop 0] with n p q r
  simp only [Pi.sub_apply,Pi.add_apply,Real.log_div (mul_ne_zero p q) r,Real.log_mul p q]

lemma transpose_asymptotic {x y a b c d : ℕ → ℝ}
    (h : x ~[atTop] (fun i => y i*a i/b i))
    (ha : a ~[atTop] c) (hb : b ~[atTop] d) (ta : Tendsto a atTop atTop)
    (tb : Tendsto b atTop atTop) :
    y ~[atTop] (fun i => x i*d i/c i) := by
  apply ((h.symm.mul hb).div ha).congr_left
  filter_upwards [ta.eventually_ne_atTop 0,tb.eventually_ne_atTop 0] with n p q
  change y n * a n / b n * b n / a n = y n
  field_simp

lemma invert_scales {x y : ℕ → ℝ} (tx : Tendsto x atTop atTop)
    (ty : Tendsto y atTop atTop) :
    let L := Real.log
    let D (t : ℝ) := L (L t)
    x ~[atTop] (fun i => y i * L (y i) / D (y i)) ↔
      y ~[atTop] (fun i => x i * D (x i) / L (x i)) := by
  intro L D
  have P {z : ℕ → ℝ} (t : Tendsto z atTop atTop) :
      Tendsto (fun i => L (z i)) atTop atTop ∧
      Tendsto (fun i => D (z i)) atTop atTop ∧
      (fun i => L (L (z i))) =o[atTop] (fun i => L (z i)) ∧
      (fun i => L (D (z i))) =o[atTop] (fun i => L (z i)) := by
    have l := Real.tendsto_log_atTop.comp t
    have d := Real.tendsto_log_atTop.comp l
    have lo := Real.isLittleO_log_id_atTop.comp_tendsto l
    exact ⟨l,d,lo,(Real.isLittleO_log_id_atTop.comp_tendsto d).trans lo⟩
  constructor
  · intro h
    obtain ⟨l,d,a,b⟩ := P ty
    have H := log_product tx ty l d a b h
    exact transpose_asymptotic h H.symm (H.log l).symm l d
  · intro h
    obtain ⟨l,d,a,b⟩ := P tx
    have H := log_product ty tx d l b a h
    exact transpose_asymptotic h (H.log l).symm H.symm d l

lemma order_count (A : ℕ → ℕ) (ha : StrictMono A) (k N : ℕ) :
    let C (n : ℕ) := ((range (n+1)).filter fun i => A i ≤ n).card
    A k ≤ N ↔ k < C N := by
  intro C
  let S := (range (N+1)).filter fun i => A i ≤ N
  constructor
  · intro h
    have sub : range (k+1) ⊆ S := by
      intro i hi
      have u : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
      have t := (ha.monotone u).trans h
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((ha.id_le i).trans t)),t⟩
    have t := card_le_card sub
    rw [card_range] at t
    exact t
  · intro h
    by_contra! p
    have sub : S ⊆ range k := by
      intro i hi
      exact mem_range.mpr (ha.lt_iff_lt.mp ((mem_filter.mp hi).2.trans_lt p))
    have t := card_le_card sub
    rw [card_range] at t
    exact h.not_ge t

lemma plus_one : (fun k : ℕ => ((k+1:ℕ):ℝ)) ~[atTop] (fun k : ℕ => (k:ℝ)) := by
  have top : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  apply (isEquivalent_iff_tendsto_one (top.eventually_ne_atTop 0)).mpr
  have t := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop top)
  rw [add_zero] at t
  apply t.congr'
  filter_upwards [top.eventually_ne_atTop 0] with k hk
  change 1 + 1 / (k:ℝ) = (↑(k+1:ℕ):ℝ) / k
  push_cast
  field_simp

lemma adjacent {A : ℕ → ℕ} (h : (fun k => (A k:ℝ)) ~[atTop] (fun k : ℕ => k * Real.log k / Real.log (Real.log k))) :
    (fun k : ℕ => (A (k+1):ℝ)) ~[atTop] (fun k => (A k:ℝ)) := by
  have U := plus_one.log tendsto_natCast_atTop_atTop
  have V := U.log log_top
  exact ((h.comp_tendsto (tendsto_add_atTop_nat 1)).trans
    ((plus_one.mul U).div V)).trans h.symm

theorem inverse_count (A : ℕ → ℕ) (ha : StrictMono A) :
    let C (n : ℕ) := ((range (n+1)).filter fun i => A i ≤ n).card
    (fun k => (A k:ℝ)) ~[atTop] (fun k : ℕ => k * Real.log k / Real.log (Real.log k)) ↔
      (fun N => (C N:ℝ)) ~[atTop] (fun N : ℕ => N * Real.log (Real.log N) / Real.log N) := by
  intro C
  have tc : Tendsto C atTop atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop (A k)] with N h
    exact ((order_count A ha k N).mp h).le
  have c : Tendsto (fun N => (C N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp tc
  have a : Tendsto (fun N => (A N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ha.tendsto_atTop
  have n : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  constructor
  · intro h
    apply (invert_scales n c).mp
    have H := h.comp_tendsto tc
    have low : (fun N => (A (C N - 1):ℝ)) ~[atTop] (fun N => (A (C N):ℝ)) := by
      apply ((adjacent h).symm.comp_tendsto ((tendsto_sub_atTop_nat 1).comp tc)).congr_right
      filter_upwards [tc.eventually (eventually_ge_atTop 1)] with N hN
      change (A (C N-1+1):ℝ) = A (C N)
      rw [Nat.sub_add_cancel hN]
    have top := a.comp tc
    have E : (fun N : ℕ => (N:ℝ)) ~[atTop] (fun N => (A (C N):ℝ)) := by
      have ne := top.eventually_ne_atTop 0
      apply (isEquivalent_iff_tendsto_one ne).mpr
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        ((isEquivalent_iff_tendsto_one ne).mp low) tendsto_const_nhds ?_ ?_
      · filter_upwards [tc.eventually (eventually_gt_atTop 0)] with N hN
        have l : A (C N-1) ≤ N := (order_count A ha _ _).mpr (show C N-1 < C N by omega)
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr l) (Nat.cast_nonneg _)
      · filter_upwards [top.eventually (eventually_gt_atTop 0)] with N hN
        have r : N < A (C N) :=
          lt_of_not_ge (fun e => (lt_irrefl (C N)) ((order_count A ha _ _).mp e))
        exact (div_le_one hN).mpr (Nat.cast_le.mpr r.le)
    exact E.trans H
  · intro h
    apply (invert_scales a n).mpr
    have e (k) : C (A k) = k+1 := by
      have l : k < C (A k) := (order_count A ha _ _).mp le_rfl
      have r : ¬ k+1 < C (A k) := fun t =>
        (ha (Nat.lt_succ_self k)).not_ge ((order_count A ha _ _).mpr t)
      omega
    refine plus_one.symm.trans ((h.comp_tendsto ha.tendsto_atTop).congr_left ?_)
    filter_upwards with k
    simp only [Function.comp_apply,e]

lemma harmonic_integral (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (N : ℕ) (hn : 1 < N.sqrt) :
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let w (n : ℕ) := (Set.range A).indicator (fun k : ℕ => (k:ℝ)⁻¹) n
    |(∑ i ∈ Ico N.sqrt N, w (i+1)) - (∑ n ∈ Ico N.sqrt N, C n / n / ((n:ℝ)+1))| ≤ 1 := by
  intro C w
  let k := N.sqrt
  let S := (range (N+1)).filter fun i => A i ≤ N
  let T := (range (N+1)).filter fun i => A i ≤ k
  let U := (range (N+1)).filter fun i => k < A i ∧ A i ≤ N
  have b : k ≤ N := Nat.sqrt_le_self N
  have t : T.card ≤ k := by
    refine le_trans (card_le_card (t:=range k) ?_) (card_range _).le
    intro i hi
    exact mem_range.mpr ((a i).trans (mem_filter.mp hi).2)
  have kp : 0 < k := by unfold k; omega
  have cap : (∑ i ∈ S, (↑(max k (A i)):ℝ)⁻¹) =
      (∑ i ∈ U, (A i:ℝ)⁻¹) + (∑ _i ∈ T, (k:ℝ)⁻¹) := by
    unfold S U T
    rw [sum_filter,sum_filter,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : A i ≤ k
    · rw [if_pos (h.trans b),max_eq_left h,if_neg (by omega : ¬(k < A i ∧ A i ≤ N)),
        if_pos h,zero_add]
    · have h' := lt_of_not_ge h
      rw [if_neg h,max_eq_right h'.le,add_zero]
      simp only [h',true_and]
  have low : (∑ _i ∈ T, (k:ℝ)⁻¹) ≤ 1 := by
    rw [sum_const,nsmul_eq_mul,← div_eq_mul_inv,div_le_one (by positivity)]
    exact_mod_cast t
  let B (n : ℕ) := (((range (N+1)).filter fun i => A i ≤ n).card : ℝ)
  have e : (∑ n ∈ Ico k N, C n / n / ((n:ℝ)+1)) =
      (∑ n ∈ Ico k N, B n / n / ((n:ℝ)+1)) := by
    refine sum_congr rfl fun n h => ?_
    unfold B C
    rw [count_eq A a (mem_Ico.mp h).2.le]
  have r : (∑ i ∈ U, (A i:ℝ)⁻¹) = ∑ n ∈ Ico k N, w (n+1) := window_eq A ha a N
  have idn : (∑ i ∈ S, (↑(max k (A i)):ℝ)⁻¹) =
      B N / N + ∑ n ∈ Ico k N, B n / n / ((n:ℝ)+1) := capped_identity A N k kp b
  rw [cap,r,← e] at idn
  have nn : 0 ≤ B N / N := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

  have t0 : 0 ≤ ∑ _i ∈ T, (k:ℝ)⁻¹ := sum_nonneg fun _ _ => by positivity
  have high : B N / N ≤ 1 := by
    have d : 0 < (N:ℝ) := by exact_mod_cast kp.trans_le b
    have card : S.card ≤ N := by
      refine le_trans (card_le_card (t:=range N) ?_) (card_range _).le
      intro i hi
      exact mem_range.mpr ((a i).trans (mem_filter.mp hi).2)
    apply (div_le_one d).mpr
    exact Nat.cast_le.mpr card
  change |(∑ i ∈ Ico k N, w (i+1)) - (∑ i ∈ Ico k N, C i / i / ((i:ℝ)+1))| ≤ 1
  rw [abs_le]
  constructor <;> linarith

lemma log_piece_upper {x y : ℝ} (a : 0 < x) (b : 0 < y) :
    Real.log y - Real.log x ≤ (y-x)/x := by
  rw [← Real.log_div b.ne' a.ne',sub_div,div_self a.ne']
  exact Real.log_le_sub_one_of_pos (div_pos b a)

lemma weight_comparison {k n : ℕ} (a : 1 < k) (b : k ≤ n) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    (k:ℝ)/(k+1) * (D (n+1)-D n) ≤ w n ∧
      w n ≤ (1 + Real.log 2/L k) * (D (n+1)-D n) := by
  intro L D w
  have t : 1 < n := a.trans_le b
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have v : (k:ℝ) ≤ n := by exact_mod_cast b
  obtain ⟨pn,d,u⟩ := log_step n t
  have z : 0 < L k := (log_step k a).1
  have r : 0 < L n := pn
  have q : 0 < L (n+1) := pn.trans d
  have l : L k ≤ L n := Real.log_le_log kp v
  have pos : 0 ≤ D (n+1)-D n := sub_nonneg.mpr (Real.log_le_log r d.le)
  have s : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have g : L (n+1)-L n ≤ 1/(n:ℝ) := by
      unfold L
      push_cast
      simpa only [add_sub_cancel_left] using log_piece_upper p (show 0 < (n:ℝ)+1 by positivity)
    have h : D (n+1)-D n ≤ 1/(n:ℝ)/L n :=
      (log_piece_upper r q).trans (div_le_div_of_nonneg_right g r.le)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (k:ℝ)/(k+1))).trans ?_
    unfold w
    field_simp
    linarith
  · have g : 1 / ((n:ℝ)+1) ≤ L (n+1)-L n := by
      unfold L
      push_cast
      simpa only [add_sub_cancel_left] using log_piece p (show 0 < (n:ℝ)+1 by positivity)
    have h : 1/((n:ℝ)+1) ≤ (D (n+1)-D n)*L (n+1) :=
      g.trans ((div_le_iff₀ q).mp (log_piece r q))
    have top : L (n+1) / L n ≤ 1 + Real.log 2 / L k := by
      rw [div_le_iff₀ r,add_mul,one_mul]
      have q' : Real.log 2 ≤ Real.log 2 / L k * L n := by
        rw [div_mul_eq_mul_div,le_div_iff₀ z]
        exact mul_le_mul_of_nonneg_left l s.le
      change L (n+1) ≤ Real.log 2 + L n at u
      linarith
    calc
      w n = 1/((n:ℝ)+1)/L n := by simp only [w,div_eq_mul_inv,mul_inv,mul_assoc]
      _ ≤ (D (n+1)-D n)*L (n+1) / L n := div_le_div_of_nonneg_right h r.le
      _ = L (n+1) / L n * (D (n+1)-D n) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right top pos

theorem kernel_limit :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    Tendsto (fun n : ℕ => ∑ i ∈ Ico n.sqrt n, w i) atTop (𝓝 (Real.log 2)) := by
  intro L D w
  have lo : Tendsto (fun n : ℕ => (n.sqrt:ℝ)/(n.sqrt+1)) atTop (𝓝 1) :=
    (tendsto_natCast_div_add_atTop (1:ℝ)).comp root_top
  have hi := (tendsto_const_nhds (x:=(1:ℝ))).add
    ((tendsto_const_nhds (x:=Real.log 2)).div_atTop (log_top.comp root_top))
  rw [add_zero] at hi
  have a := lo.mul log_span.1
  have b := hi.mul log_span.1
  rw [one_mul] at a b
  have e := root_top.eventually (eventually_gt_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
  · filter_upwards [e] with n hn
    change (n.sqrt:ℝ)/(n.sqrt+1) * (D n-D n.sqrt) ≤ _
    rw [← sum_Ico_sub D (Nat.sqrt_le_self n),mul_sum]
    exact sum_le_sum fun i hi => (weight_comparison hn (mem_Ico.mp hi).1).1
  · filter_upwards [e] with n hn
    change _ ≤ (1 + Real.log 2/L n.sqrt) * (D n-D n.sqrt)
    rw [← sum_Ico_sub D (Nat.sqrt_le_self n),mul_sum]
    exact sum_le_sum fun i hi => (weight_comparison hn (mem_Ico.mp hi).1).2

lemma square_top : Tendsto (fun n : ℕ => n^2) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  exact hn.trans (Nat.le_self_pow (by decide : 2 ≠ 0) n)

lemma weight_pos {i : ℕ} (h : 1 < i) :
    0 < 1 / (((i:ℝ)+1) * Real.log (i:ℝ)) := by
  have p := (log_step i h).1
  positivity

/-- One-sided Tauberian transfer. Compare a position to its
preceding window and then to the following window ending at its
square. No regularity is needed for decreases of g. -/
theorem squeeze_windows (g : ℕ → ℝ) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    let V (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i * g i
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc n.sqrt n, g n ≤ (1+ε)*g i) →
    Tendsto (fun n => V n / D n) atTop (𝓝 (Real.log 2)) →
    Tendsto (fun n => g n / D n) atTop (𝓝 1) := by
  intro L D w V drift avg
  let K (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i
  have H : Tendsto K atTop (𝓝 (Real.log 2)) := kernel_limit
  have vp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have dp : ∀ᶠ n in atTop, 0 < D n := double_top.eventually (eventually_gt_atTop 0)
  have rt : ∀ᶠ n : ℕ in atTop, 1 < n.sqrt := root_top.eventually (eventually_gt_atTop 1)
  have sd : Tendsto (fun n : ℕ => D n / D (n^2)) atTop (𝓝 1) := by
    have e := log_span.2.comp square_top
    apply e.congr
    intro n
    change D (n^2).sqrt / D (n^2) = _
    rw [Nat.sqrt_eq']
  have future : Tendsto (fun n : ℕ => V (n^2) / D n) atTop (𝓝 (Real.log 2)) := by
    have h := (avg.comp square_top).div sd (by norm_num)
    rw [div_one] at h
    apply h.congr'
    filter_upwards [square_top.eventually dp] with n hn
    change V (n^2) / D (n^2) / (D n / D (n^2)) = _
    have nz : D (n^2) ≠ 0 := hn.ne'
    field_simp
  rw [tendsto_order]
  constructor
  · intro y hy
    let ε := (1-y)/2
    have p : 0 < ε := by unfold ε; linarith
    have q : y*(1+ε) < 1 := by unfold ε; nlinarith [sq_nonneg (1-y)]
    have e : y*(1+ε)*Real.log 2 < Real.log 2 := by
      simpa only [one_mul] using mul_lt_mul_of_pos_right q vp
    obtain ⟨k,hk⟩ := eventually_atTop.1 (drift ε p)
    have T : Tendsto (fun n : ℕ => y*(1+ε)*K (n^2)) atTop
        (𝓝 (y*(1+ε)*Real.log 2)) := (H.comp square_top).const_mul _
    filter_upwards [T.eventually_lt future e,dp,eventually_ge_atTop k,eventually_gt_atTop 1]
      with n lt dn big pos
    by_contra! contra
    have b := (div_le_iff₀ dn).mp contra
    apply lt.not_ge
    rw [div_le_iff₀ dn]
    unfold V K
    rw [mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,u⟩ := mem_Ico.mp hi
    rw [Nat.sqrt_eq'] at a
    have z := hk i (big.trans a) n (mem_Icc.mpr
      ⟨Nat.le_of_lt (Nat.sqrt_lt.mpr (by simpa only [sq] using u)),a⟩)
    have r := z.trans (mul_le_mul_of_nonneg_left b (by positivity))
    have l : 0 < w i := weight_pos (pos.trans_le a)
    exact (mul_le_mul_of_nonneg_left r l.le).trans_eq (by ring)
  · intro y hy
    let ε := (y-1)/2
    have p : 0 < ε := by unfold ε; linarith
    have q : 1+ε < y := by unfold ε; linarith
    have e := mul_lt_mul_of_pos_right q vp
    have T := (avg.const_mul (1+ε)).eventually_lt (H.const_mul y) e
    filter_upwards [T,dp,rt,drift ε p] with n lt dn pos reg
    by_contra! contra
    have b := (le_div_iff₀ dn).mp contra
    apply lt.not_ge
    rw [← mul_div_assoc,le_div_iff₀ dn]
    unfold K V
    rw [mul_sum,sum_mul,mul_sum]
    refine sum_le_sum fun i hi => ?_
    obtain ⟨a,u⟩ := mem_Ico.mp hi
    have z := b.trans (reg i (mem_Icc.mpr ⟨a,u.le⟩))
    have l : 0 < w i := weight_pos (pos.trans_le a)
    calc
      _ = w i * (y*D n) := by ring
      _ ≤ w i * ((1+ε)*g i) := mul_le_mul_of_nonneg_left z l.le
      _ = _ := by ring

lemma log_mon {m n : ℕ} (hm : 1 < m) (h : m ≤ n) :
    Real.log (Real.log m) ≤ Real.log (Real.log n) :=
  Real.log_le_log (log_step m hm).1 (Real.log_le_log
    (by have : 0 < m := (by omega); positivity) (by exact_mod_cast h))

lemma window_sample (P : ℕ → ℝ) (i : ℕ → ℕ)
    (hi : ∀ n : ℕ, i n ∈ Icc n.sqrt n) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    Tendsto (fun n => P n / D n) atTop (𝓝 1) →
    Tendsto (fun n => P (i n) / D n) atTop (𝓝 1) := by
  intro L D h
  have ti : Tendsto i atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [root_top.eventually (eventually_ge_atTop b)] with n hn
    exact hn.trans (mem_Icc.mp (hi n)).1
  have e := root_top.eventually (eventually_gt_atTop 1)
  have f : ∀ᶠ n in atTop, 0 < D n := double_top.eventually (eventually_gt_atTop 0)
  have g : Tendsto (fun n => D (i n) / D n) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' log_span.2 tendsto_const_nhds ?_ ?_
    · filter_upwards [e,f] with n hn dn
      exact div_le_div_of_nonneg_right (log_mon hn (mem_Icc.mp (hi n)).1) dn.le
    · filter_upwards [e,f] with n hn dn
      obtain ⟨a,b⟩ := mem_Icc.mp (hi n)
      exact (div_le_one dn).mpr (log_mon (hn.trans_le a) b)
  have t := (h.comp ti).mul g
  rw [one_mul] at t
  apply t.congr'
  filter_upwards [ti.eventually f] with n hn
  change P (i n) / D (i n) * (D (i n) / D n) = _
  rw [div_mul_div_cancel₀ (show D (i n) ≠ 0 from hn.ne')]

theorem necessary_windows (g : ℕ → ℝ) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    let V (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i * g i
    Tendsto (fun n => g n / D n) atTop (𝓝 1) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc n.sqrt n, g n ≤ (1+ε)*g i) ∧
     Tendsto (fun n => V n / D n) atTop (𝓝 (Real.log 2)) := by
  intro L D w V h
  have E (n : ℕ) : (Icc n.sqrt n).Nonempty :=
    ⟨n,mem_Icc.mpr ⟨Nat.sqrt_le_self _,le_rfl⟩⟩
  choose i hi lo using fun n => exists_min_image (Icc n.sqrt n) g (E n)
  choose j hj up using fun n => exists_max_image (Icc n.sqrt n) g (E n)
  have f : ∀ᶠ n in atTop, 0 < D n := double_top.eventually (eventually_gt_atTop 0)
  have e := root_top.eventually (eventually_gt_atTop 1)
  let K (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i
  have H : Tendsto K atTop (𝓝 (Real.log 2)) := kernel_limit
  have s : Tendsto (fun n => g (i n) / D n) atTop (𝓝 1) := window_sample g i hi h
  have t : Tendsto (fun n => g (j n) / D n) atTop (𝓝 1) := window_sample g j hj h
  constructor
  · intro ε p
    have T := h.eventually_lt (s.const_mul (1+ε)) (by linarith)
    filter_upwards [f,T] with n dn r
    intro k hk
    have a : g n < (1+ε)*g (i n) := by
      rwa [← mul_div_assoc,div_lt_div_iff_of_pos_right dn] at r
    exact a.le.trans (mul_le_mul_of_nonneg_left (lo n k hk) (by positivity))
  · have u := H.mul s
    have v := H.mul t
    rw [mul_one] at u v
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' u v ?_ ?_
    · filter_upwards [f,e] with n dn hn
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ dn.le
      unfold K V
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨a,b⟩ := mem_Ico.mp hk
      exact mul_le_mul_of_nonneg_left (lo n k (mem_Icc.mpr ⟨a,b.le⟩))
        (weight_pos (hn.trans_le a)).le
    · filter_upwards [f,e] with n dn hn
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ dn.le
      unfold K V
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      obtain ⟨a,b⟩ := mem_Ico.mp hk
      exact mul_le_mul_of_nonneg_left (up n k (mem_Icc.mpr ⟨a,b.le⟩))
        (weight_pos (hn.trans_le a)).le

/-- Explicit comparison without a density or growth assumption. -/
theorem four_error (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (N : ℕ) (h : 1 < N.sqrt) :
    let L (n : ℕ) := Real.log n
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    let blocks (N : ℕ) := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N).card
    |(blocks N:ℝ)/N - ∑ i ∈ Ico N.sqrt N, w i * g i| ≤ 4 := by
  intro L C g w blocks
  let R := ∑ n ∈ Ico N.sqrt N, (Set.range A).indicator (fun k : ℕ => (k:ℝ)⁻¹) (n+1)
  have e : (∑ i ∈ Ico N.sqrt N, w i * g i) =
      ∑ i ∈ Ico N.sqrt N, C i / i / ((i:ℝ)+1) := by
    refine sum_congr rfl fun i hi => ?_
    have t : 1 < i := h.trans_le (mem_Ico.mp hi).1
    have q : 0 < L i := (log_step i t).1
    unfold w g
    field_simp
  have p : 0 < N := by have := Nat.sqrt_le_self N; omega
  have u : |(blocks N:ℝ)/N - R| ≤ 3 := finite_error A ha a N p
  have v : |R - ∑ i ∈ Ico N.sqrt N, C i / i / ((i:ℝ)+1)| ≤ 1 :=
    harmonic_integral A ha a N h
  rw [e]
  refine (abs_sub_le _ R _).trans ((add_le_add u v).trans ?_)
  norm_num

theorem mean_iff (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    let V (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i * g i
    let blocks (N : ℕ) := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N).card
    (fun n => (blocks n:ℝ)/(n*Real.log 2)) ~[atTop] D ↔
      Tendsto (fun n => V n / D n) atTop (𝓝 (Real.log 2)) := by
  intro L D C g w V blocks
  let M (n : ℕ) := (blocks n:ℝ)/n
  have t : Tendsto D atTop atTop := double_top
  have r := root_top.eventually (eventually_gt_atTop 1)
  have p := t.eventually (eventually_gt_atTop 0)
  have small : Tendsto (fun n => (M n - V n) / D n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x:=(-4:ℝ))).div_atTop t)
      ((tendsto_const_nhds (x:=(4:ℝ))).div_atTop t) ?_ ?_
    · filter_upwards [r,p] with n hn dn
      exact div_le_div_of_nonneg_right (abs_le.mp (four_error A ha a n hn)).1 dn.le
    · filter_upwards [r,p] with n hn dn
      exact div_le_div_of_nonneg_right (abs_le.mp (four_error A ha a n hn)).2 dn.le
  have nz := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [isEquivalent_iff_tendsto_one (t.eventually_ne_atTop 0)]
  constructor
  · intro h
    have H := (h.mul_const (Real.log 2)).sub small
    rw [one_mul,sub_zero] at H
    apply H.congr
    intro n
    change (blocks n:ℝ)/(n*Real.log 2) / D n * Real.log 2 - (M n - V n) / D n = V n / D n
    unfold M
    rw [div_eq_mul_inv (blocks n:ℝ) _,mul_inv]
    field_simp
    ring
  · intro h
    have H := (small.add h).div_const (Real.log 2)
    rw [zero_add,div_self nz] at H
    apply H.congr
    intro n
    change ((M n - V n) / D n + V n / D n)/Real.log 2 =
      (blocks n:ℝ)/(n*Real.log 2) / D n
    unfold M
    rw [← add_div,sub_add_cancel,div_eq_mul_inv (blocks n:ℝ) ((n:ℝ)*Real.log 2),mul_inv]
    ring

theorem exponent_iff (A : ℕ → ℕ) (ha : StrictMono A) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    (fun k => (A k:ℝ)) ~[atTop] (fun k : ℕ => k * Real.log k / Real.log (Real.log k)) ↔
      Tendsto (fun n => g n / D n) atTop (𝓝 1) := by
  intro L D C g
  have p := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ne_atTop 0
  have q := log_top.eventually_ne_atTop 0
  have t := double_top.eventually_ne_atTop 0
  have ne : ∀ᶠ n : ℕ in atTop, (n:ℝ)*D n/L n ≠ 0 := by
    filter_upwards [p,q,t] with n a b c
    exact div_ne_zero (mul_ne_zero a c) b
  have eq (n : ℕ) : C n / ((n:ℝ)*D n/L n) = g n / D n := by
    unfold g
    simp only [div_eq_mul_inv,mul_inv,inv_inv]
    ring
  have H : ((fun k => (A k:ℝ)) ~[atTop] (fun k : ℕ => k * Real.log k / Real.log (Real.log k))) ↔
      C ~[atTop] (fun n : ℕ => n*D n/L n) := inverse_count A ha
  rw [H,isEquivalent_iff_tendsto_one ne]
  have e : C / (fun n : ℕ => n*D n/L n) = (fun n => g n / D n) := funext eq
  rw [e]

/-- An equivalence for all strictly increasing positive integer
sequences. No greedy generation property is used here. -/
theorem criterion (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    let blocks (N : ℕ) := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N).card
    (fun k => (A k:ℝ)) ~[atTop] (fun k : ℕ => k * Real.log k / Real.log (Real.log k)) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc n.sqrt n, g n ≤ (1+ε)*g i) ∧
    (fun n => (blocks n:ℝ)/(n*Real.log 2)) ~[atTop] D := by
  intro L D C g blocks
  refine (exponent_iff A ha).trans ?_
  constructor
  · intro h
    obtain ⟨stable,avg⟩ := necessary_windows g h
    exact ⟨stable,(mean_iff A ha a).mpr avg⟩
  · rintro ⟨stable,avg⟩
    exact squeeze_windows g stable ((mean_iff A ha a).mp avg)

/-- No fixed-factor increase of C(i) log i / i toward the right
endpoint of any sufficiently large square-root window. -/
def H1 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    let L (n : ℕ) := Real.log n
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc n.sqrt n, g n ≤ (1+ε)*g i

/-- An absolute scale for the mean number of representations.
The density of selected integers does not occur on the right. -/
def H2 : Prop :=
  ∀ A : ℕ → ℕ, Erdos359.IsGoodFor A 1 →
    let blocks (N : ℕ) := ((range (N+1) ×ˢ range (N+1)).filter fun p =>
      p.1 < p.2 ∧ ∑ t ∈ Icc p.1 p.2, A t ≤ N).card
    (fun n => (blocks n:ℝ)/(n*Real.log 2)) ~[atTop]
      (fun n : ℕ => Real.log (Real.log n))

lemma starts {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1) (i) : i+1 ≤ A i := by
  induction i with
  | zero => simp [h.1]
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.2.1 (Nat.lt_succ_self _)))

/- Local form of the density obstruction from our earlier work on #359. -/
/-- Greedy coverage, including singleton intervals. -/
theorem covers {A : ℕ → ℕ} (h : Erdos359.IsGoodFor A 1) (n : ℕ) (hn : 0 < n) :
    ∃ i j, i ≤ j ∧ ∑ t ∈ Icc i j, A t = n := by
  have e : ∃ i, n ≤ A i := ⟨n,h.2.1.id_le n⟩
  let k := Nat.find e
  have b : n ≤ A k := Nat.find_spec e
  by_cases eq : n = A k
  · exact ⟨k,k,le_rfl,by simp [eq]⟩
  have lt : n < A k := lt_of_le_of_ne b eq
  have ne : k ≠ 0 := by intro z; rw [z,h.1] at lt; omega
  let j := k-1
  have d : j+1 = k := by unfold j; omega
  have small : A j < n := lt_of_not_ge (Nat.find_min e (show j < k by omega))
  by_contra no
  have r : A (j+1) ≤ n := by
    apply (h.2.2 j).2
    refine ⟨small,?_⟩
    intro x y _ ex
    have le : x ≤ y := by
      by_contra! p
      have empty : Icc x y = ∅ := by ext t; simp; omega
      rw [empty,sum_empty] at ex
      omega
    exact no ⟨x,y,le,ex.symm⟩
  rw [d] at r
  omega

lemma length_cost {A : ℕ → ℕ} (a : ∀ i, i+1 ≤ A i) {N m i j : ℕ}
    (cut : 2*m*m ≤ N) (ij : i ≤ j) (s : ∑ t ∈ Icc i j, A t ≤ N) :
    (j-i+1)*m ≤ N := by
  by_cases short : j-i+1 ≤ 2*m
  · exact (Nat.mul_le_mul_right m short).trans cut
  let l := j-i+1
  have h : ∑ t ∈ range l, t ≤ N := by
    have e : Icc i j = Ico i (j+1) := by ext t; simp
    rw [e,sum_Ico_eq_sum_range,show j+1-i=l by unfold l; omega] at s
    exact (sum_le_sum (s:=range l) (f:=fun t => t) (g:=fun t => A (i+t)) fun t _ =>
      le_trans (show t ≤ i+t+1 by omega) (a _)).trans s
  have u := Nat.mul_le_mul_right 2 h
  rw [sum_range_id_mul_two] at u
  change l*m ≤ N
  have b : 2*m ≤ l-1 := by unfold l; omega
  nlinarith [Nat.mul_le_mul_left l b]

theorem coverage_cost (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (all : ∀ n : ℕ, 0 < n → ∃ i j, i ≤ j ∧ ∑ t ∈ Icc i j, A t = n)
    (N m : ℕ) (hm : 0 < m) (cut : 2*m*m ≤ N) :
    let S := (range (N+1)).filter fun i => A i ≤ N
    N ≤ ∑ i ∈ S, N / max m (A i) := by
  intro S
  let X : Finset (Σ _ : ℕ, ℕ) := S.sigma (fun i => range (N / max m (A i)))
  let F (p : Σ _ : ℕ, ℕ) := ∑ t ∈ Icc p.1 (p.1+p.2), A t
  have sub : Icc 1 N ⊆ X.image F := by
    intro n hn
    obtain ⟨p,q⟩ := mem_Icc.mp hn
    obtain ⟨i,j,ij,e⟩ := all n p
    have s := e.le.trans q
    have u : A i ≤ N :=
      (single_le_sum (f:=A) (fun _ _ => Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl,ij⟩)).trans s
    have c : (j-i+1)*A i ≤ N := by
      calc
        _ = ∑ _t ∈ Icc i j, A i := by
          rw [sum_const,smul_eq_mul,Nat.card_Icc,show j+1-i=j-i+1 by omega]
        _ ≤ ∑ t ∈ Icc i j, A t := sum_le_sum fun t ht => ha.monotone (mem_Icc.mp ht).1
        _ ≤ N := s
    have r : (j-i+1)*max m (A i) ≤ N := by
      rcases le_total m (A i) with h|h
      · rwa [max_eq_right h]
      · rw [max_eq_left h]; exact length_cost a cut ij s
    refine mem_image.mpr ⟨⟨i,j-i⟩,?_,?_⟩
    · exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr
        (show i < N+1 by have := a i; omega),u⟩,
        mem_range.mpr ((Nat.le_div_iff_mul_le (hm.trans_le (le_max_left _ _))).mpr r)⟩
    · simpa only [F,Nat.add_sub_of_le ij] using e
  have p := (card_le_card sub).trans card_image_le
  simpa [Nat.card_Icc,X,card_sigma] using p

theorem coverage_integral (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (all : ∀ n : ℕ, 0 < n → ∃ i j, i ≤ j ∧ ∑ t ∈ Icc i j, A t = n)
    (N m : ℕ) (hm : 0 < m) (cut : 2*m*m ≤ N) :
    let C (n : ℕ) := (((range (N+1)).filter fun i => A i ≤ n).card : ℝ)
    1 ≤ C N / N + ∑ n ∈ Ico m N, C n / n / ((n:ℝ)+1) := by
  intro C
  have mn : m ≤ N := by nlinarith
  have p : (0:ℝ) < N := by exact_mod_cast hm.trans_le mn
  let S := (range (N+1)).filter fun i => A i ≤ N
  have e : (∑ i ∈ S, (↑(max m (A i)):ℝ)⁻¹) =
      C N / N + ∑ n ∈ Ico m N, C n / n / ((n:ℝ)+1) := capped_identity A N m hm mn
  rw [← e,← mul_le_mul_iff_right₀ p,mul_one,mul_sum]
  have h : N ≤ ∑ i ∈ S, N / max m (A i) := coverage_cost A ha a all N m hm cut
  have h' : (N:ℝ) ≤ ↑(∑ i ∈ S, N / max m (A i)) := by exact_mod_cast h
  rw [Nat.cast_sum] at h'
  exact h'.trans (sum_le_sum fun i _ => by rw [← div_eq_mul_inv]; exact Nat.cast_div_le)

lemma weight_le (n : ℕ) (hn : 1 < n) :
    1 / ((n:ℝ)+1) ≤ Real.log ((n:ℝ)+1) *
      (Real.log (Real.log (↑(n+1:ℕ))) - Real.log (Real.log (n:ℝ))) := by
  have p : (1:ℝ) < n := by exact_mod_cast hn
  have a : (0:ℝ) < n := by linarith
  have b : 0 < (n:ℝ)+1 := by linarith
  have L := Real.log_pos p
  have R := Real.log_pos (show (1:ℝ) < (n:ℝ)+1 by linarith)
  have h := log_piece a b
  rw [add_sub_cancel_left] at h
  push_cast
  exact h.trans ((div_le_iff₀ R).mp (log_piece L R) |>.trans_eq (mul_comm _ _))

theorem local_max (C : ℕ → ℝ) (hC : ∀ i, 0 ≤ C i) (N m : ℕ)
    (h : 1 < m) (hN : m ≤ N)
    (cover : 1 ≤ C N / N + ∑ n ∈ Ico m N, C n / n / ((n:ℝ)+1)) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    ∃ r ∈ Icc m N, 1 ≤ C r / r * L (r+1) * ((L (N+1))⁻¹ + (D N - D m)) := by
  intro L D
  let f (i : ℕ) := C i / i * L (i+1)
  have e : N ∈ Icc m N := mem_Icc.mpr ⟨hN,le_rfl⟩
  obtain ⟨r,hr,M⟩ := exists_max_image (Icc m N) f ⟨N,e⟩
  refine ⟨r,hr,cover.trans ?_⟩
  rw [mul_add,← sum_Ico_sub D hN,mul_sum]
  apply add_le_add
  · have l : 0 < L (N+1) := (log_step N (h.trans_le hN)).1.trans (log_step N (h.trans_le hN)).2.1
    rw [← div_eq_mul_inv,le_div_iff₀ l]
    exact M N e
  · refine sum_le_sum fun n hn => ?_
    obtain ⟨p,q⟩ := mem_Ico.mp hn
    have d := sub_nonneg.mpr (log_mon (h.trans_le p) (Nat.le_succ n))
    have c := div_nonneg (hC n) (Nat.cast_nonneg (α:=ℝ) n)
    calc
      _ = C n / n * (1 / ((n:ℝ)+1)) := by ring
      _ ≤ C n / n * (L (n+1) * (D (n+1) - D n)) := by
        apply mul_le_mul_of_nonneg_left _ c
        simpa only [L,D,Nat.cast_add,Nat.cast_one] using weight_le n (h.trans_le p)
      _ = f n * (D (n+1) - D n) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (M n (mem_Icc.mpr ⟨p,q.le⟩)) d

/-- A point of large density in EVERY sufficiently wide finite window. -/
theorem local_density (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (all : ∀ n : ℕ, 0 < n → ∃ i j, i ≤ j ∧ ∑ t ∈ Icc i j, A t = n)
    (N m : ℕ) (hm : 1 < m) (cut : 2*m*m ≤ N) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    ∃ r ∈ Icc m N, 1 ≤ C r / r * L (r+1) * ((L (N+1))⁻¹ + (D N - D m)) := by
  intro L D C
  have x := coverage_integral A ha a all N m (by omega) cut
  let B (n : ℕ) := (((range (N+1)).filter fun i => A i ≤ n).card : ℝ)
  obtain ⟨r,hr,b⟩ := local_max B (fun i => Nat.cast_nonneg _) N m hm (by nlinarith) x
  have eq : B r = C r := by
    have v := (mem_Icc.mp hr).2
    unfold B C
    congr 2
    ext i
    have := a i
    simp only [mem_filter,mem_range]
    omega
  rw [eq] at b
  exact ⟨r,hr,b⟩

lemma denominator_limit :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let N (m : ℕ) := 2*m*m
    Tendsto (fun m => (L (N m + 1))⁻¹ + (D (N m) - D m)) atTop (𝓝 (Real.log 2)) := by
  intro L D N
  have t : Tendsto (fun m => N m + 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop b] with m h
    unfold N
    by_cases q : m = 0
    · omega
    nlinarith [Nat.mul_le_mul_right m (show 1 ≤ 2*m by omega)]
  have p := (log_top.comp t).inv_tendsto_atTop
  have d := (tendsto_const_nhds (x:=(2:ℝ))).add
    ((tendsto_const_nhds (x:=Real.log 2)).div_atTop log_top)
  rw [add_zero] at d
  have r : Tendsto (fun m => L (N m) / L m) atTop (𝓝 2) := by
    apply d.congr'
    filter_upwards [eventually_gt_atTop 1] with m h
    have q : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have nz := (log_step m h).1.ne'
    unfold L N
    push_cast
    rw [Real.log_mul (by positivity) q.ne',Real.log_mul (by norm_num) q.ne']
    field_simp
    ring
  have z : Tendsto (fun m => D (N m)-D m) atTop (𝓝 (Real.log 2)) := by
    apply ((Real.continuousAt_log (by norm_num : (2:ℝ) ≠ 0)).tendsto.comp r).congr'
    filter_upwards [eventually_gt_atTop 1] with m h
    exact Real.log_div (log_step (N m) (by unfold N; nlinarith)).1.ne' (log_step m h).1.ne'
  simpa only [zero_add,Pi.inv_apply,Function.comp_apply,L] using p.add z

/-- Uniform local form of the density obstruction. -/
theorem every_window (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (all : ∀ n : ℕ, 0 < n → ∃ i j, i ≤ j ∧ ∑ t ∈ Icc i j, A t = n)
    (c : ℝ) (hc : c < (Real.log 2)⁻¹) :
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    ∀ᶠ m : ℕ in atTop, ∃ r ∈ Icc m (2*m*m), c < C r / r * Real.log r := by
  intro C
  have p := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have cp : c * Real.log 2 < 1 := by rwa [← one_div,lt_div_iff₀ p] at hc
  obtain ⟨b,cb,bo⟩ := exists_between cp
  obtain ⟨k,hk⟩ := eventually_atTop.1 (step_ratio.eventually_const_lt bo)
  let N (m : ℕ) := 2*m*m
  let L (n : ℕ) := Real.log n
  let D (n : ℕ) := Real.log (L n)
  let B (m : ℕ) := (L (N m+1))⁻¹ + (D (N m) - D m)
  have t : Tendsto B atTop (𝓝 (Real.log 2)) := denominator_limit
  filter_upwards [eventually_gt_atTop 1,eventually_ge_atTop k,t.eventually_const_lt p,
    (t.const_mul c).eventually_lt_const cb] with m hm mk z low
  obtain ⟨r,hr,M⟩ := local_density A ha a all (N m) m hm le_rfl
  have mr := (mem_Icc.mp hr).1
  have v := hk r (mk.trans mr)
  obtain ⟨x,y,_⟩ := log_step r (hm.trans_le mr)
  have w : 0 < L (r+1) := x.trans y
  have u : 0 < L r / L (r+1) := div_pos x w
  refine ⟨r,hr,(mul_lt_mul_iff_left₀ z).mp ?_⟩
  calc
    c * B m < L r / L (r+1) := low.trans v
    _ ≤ L r / L (r+1) * (C r / r * L (r+1) * B m) := le_mul_of_one_le_right u.le M
    _ = C r / r * Real.log r * B m := by
      change _ = C r / r * L r * B m
      field_simp

theorem greedy_window (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1)
    (c : ℝ) (hc : c < (Real.log 2)⁻¹) :
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    ∀ᶠ m : ℕ in atTop, ∃ r ∈ Icc m (2*m*m), c < C r / r * Real.log r := by
  have a (i) : i+1 ≤ A i := by
    induction i with
    | zero => simp [h.1]
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.2.1 (Nat.lt_succ_self _)))
  exact every_window A h.2.1 a (covers h) c hc

theorem all_late (g : ℕ → ℝ)
    (stable : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ i ∈ Icc n.sqrt n, g n ≤ (1+ε)*g i)
    (large : ∀ c : ℝ, c < (Real.log 2)⁻¹ →
      ∀ᶠ m : ℕ in atTop, ∃ r ∈ Icc m (2*m*m), c < g r) :
    ∀ c : ℝ, c < (Real.log 2)⁻¹ → ∀ᶠ n in atTop, c < g n := by
  intro c hc
  have t : Tendsto (fun n : ℕ => (1+(n:ℝ)⁻¹)^2 * c) atTop (𝓝 c) := by
    have H := (((tendsto_const_nhds (x:=(1:ℝ))).add
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop).pow 2).mul_const c
    simpa using H
  obtain ⟨i,p,b⟩ := ((eventually_gt_atTop 0).and (t.eventually_lt_const hc)).exists
  let ε := (i:ℝ)⁻¹
  have pos : 0 < ε := by unfold ε; positivity
  obtain ⟨k,hk⟩ := eventually_atTop.1 (stable ε pos)
  filter_upwards [large _ b,eventually_ge_atTop k,eventually_ge_atTop 2] with n ex nk pn
  obtain ⟨r,m,l⟩ := ex
  obtain ⟨nr,rn⟩ := mem_Icc.mp m
  let j := max n r.sqrt
  have rj : j ≤ r := max_le nr (Nat.sqrt_le_self r)
  have nj : n ≤ j := le_max_left _ _
  have js : j.sqrt ≤ n := by
    have z : r.sqrt ≤ 2*n := by
      have u := Nat.sqrt_le r
      nlinarith
    have w : j ≤ 2*n := max_le (by omega) z
    have u := Nat.sqrt_le j
    nlinarith
  have h := hk r (nk.trans nr) j (mem_Icc.mpr ⟨le_max_right _ _,rj⟩)
  have q := hk j (nk.trans nj) n (mem_Icc.mpr ⟨js,nj⟩)
  change (1+ε)^2*c < g r at l
  have final := l.trans_le (h.trans (mul_le_mul_of_nonneg_left q (by positivity)))
  rw [← mul_assoc,← sq] at final
  exact lt_of_mul_lt_mul_left final (sq_nonneg _)

theorem density_floor (stable : H1) (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1) :
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    ∀ c : ℝ, c < (Real.log 2)⁻¹ → ∀ᶠ n : ℕ in atTop, c < C n / n * Real.log n := by
  intro C
  exact all_late (fun n => C n / n * Real.log n) (stable A h) (greedy_window A h)

lemma log_comparable {A : ℕ → ℕ} (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (h : ∀ᶠ n : ℕ in atTop, (A n:ℝ) < (↑(n+1:ℕ):ℝ) * Real.log (A n)) :
    (fun n => Real.log (A n)) ~[atTop] (fun n : ℕ => Real.log n) := by
  let L (n : ℕ) := Real.log (A n)
  have t : Tendsto L atTop atTop := log_top.comp ha.tendsto_atTop
  have sm : Tendsto (fun n => Real.log (L n)/L n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto t).tendsto_div_nhds_zero
  have lo := (tendsto_const_nhds (x:=(1:ℝ))).sub sm
  rw [sub_zero] at lo
  refine IsEquivalent.trans ?_ (plus_one.log tendsto_natCast_atTop_atTop)
  apply IsEquivalent.symm
  apply (isEquivalent_iff_tendsto_one (t.eventually_ne_atTop 0)).mpr
  have e := t.eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds ?_ ?_
  · filter_upwards [h,e] with n hn pn
    have q : 0 < (A n:ℝ) := by exact_mod_cast (show 0 < A n by have := a n; omega)
    have r := Real.log_lt_log q hn
    rw [Real.log_mul (by positivity) pn.ne'] at r
    change 1 - Real.log (L n)/L n ≤ Real.log (↑(n+1:ℕ))/L n
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ pn,one_mul]
    exact r.le
  · filter_upwards [e] with n hn
    exact (div_le_one hn).mpr (Real.log_le_log (by positivity) (Nat.cast_le.mpr (a n)))

lemma along_selected (stable : H1) (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1)
    (b : ℝ) (hb : Real.log 2 < b) :
    ∀ᶠ n : ℕ in atTop, (A n:ℝ) < b * (↑(n+1:ℕ):ℝ) * Real.log (A n) := by
  let C (n : ℕ) := ((range (n+1)).filter fun i => A i ≤ n).card
  have e (k) : C (A k) = k+1 := by
    have l : k < C (A k) := (order_count A h.2.1 _ _).mp le_rfl
    have r : ¬ k+1 < C (A k) := fun t =>
      (h.2.1 (Nat.lt_succ_self k)).not_ge ((order_count A h.2.1 _ _).mpr t)
    omega
  have p := Real.log_pos (by norm_num : (1:ℝ)<2)
  have z : 0 < b := p.trans hb
  have less : b⁻¹ < (Real.log 2)⁻¹ := (inv_lt_inv₀ z p).mpr hb
  filter_upwards [h.2.1.tendsto_atTop.eventually (density_floor stable A h _ less)] with n r
  change b⁻¹ < (C (A n):ℝ) / A n * Real.log (A n) at r
  rw [e] at r
  have q : 0 < (A n:ℝ) := by exact_mod_cast (show 0 < A n by have := starts h n; omega)
  rw [div_mul_eq_mul_div,← one_div,div_lt_div_iff₀ z q] at r
  linarith

/-- The slow increase condition alone gives a pointwise version
of the Porubsky upper bound for the selected terms. -/
theorem pointwise_upper (stable : H1) (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1)
    (b : ℝ) (hb : Real.log 2 < b) :
    ∀ᶠ n : ℕ in atTop, (A n:ℝ) < b * (n:ℝ) * Real.log n := by
  have u := along_selected stable A h 1 (by linarith [Real.log_two_lt_d9])
  simp only [one_mul] at u
  have log := log_comparable h.2.1 (starts h) u
  obtain ⟨d,l,r⟩ := exists_between hb
  have ne : ∀ᶠ n : ℕ in atTop, (n:ℝ) * Real.log n ≠ 0 := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have p := (log_step n hn).1
    have q : 0 < n := by omega
    positivity
  have t := (isEquivalent_iff_tendsto_one ne).mp (plus_one.mul log)
  have H := t.const_mul d
  rw [mul_one] at H
  filter_upwards [eventually_gt_atTop 1,H.eventually_lt_const r,along_selected stable A h d l]
    with n hn top bd
  have p := (log_step n hn).1
  have q : 0 < n := by omega
  change d * ((↑(n+1:ℕ):ℝ) * Real.log (A n) / (n * Real.log n)) < b at top
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)] at top
  rw [mul_assoc]
  rw [mul_assoc] at bd
  exact bd.trans top

lemma count_step (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (n : ℕ) :
    let C (n : ℕ) := ((range (n+1)).filter fun i => A i ≤ n).card
    C n ≤ n ∧ C n ≤ C (n+1) ∧ C (n+1) ≤ C n + 1 := by
  intro C
  have t := order_count A ha
  have u : n < A n := a n
  have v : n < A (C n) :=
    lt_of_not_ge (fun h => (lt_irrefl (C n)) ((t _ _).mp h))
  have p : A (C n) < A (C n+1) := ha (Nat.lt_succ_self (C n))
  refine ⟨le_of_not_gt (fun h => u.not_ge ((t _ _).mpr h)),?_,?_⟩
  · by_contra! h
    have r := (t (C (n+1)) n).mpr h
    exact (lt_irrefl (C (n+1))) ((t _ (n+1)).mp (r.trans (Nat.le_succ n)))
  · by_contra! h
    have r := (t (C n+1) (n+1)).mpr h
    omega

lemma density_step (A : ℕ → ℕ) (ha : StrictMono A) (a : ∀ i, i+1 ≤ A i)
    (n : ℕ) (hn : 1 < n) :
    let L (n : ℕ) := Real.log n
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    |g (n+1) - g n| ≤ 2 := by
  intro L C g
  obtain ⟨u,v,z⟩ := count_step A ha a n
  have b : C n ≤ n := Nat.cast_le.mpr u
  have c : C n ≤ C (n+1) := Nat.cast_le.mpr v
  have d : C (n+1) ≤ C n + 1 := by
    have t := (Nat.cast_le (α:=ℝ)).mpr z
    push_cast at t
    exact t
  have p : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have f : 0 ≤ C n := Nat.cast_nonneg _
  have x : 0 ≤ C n/n := div_nonneg f p.le
  have y : C n/n ≤ 1 := (div_le_one p).mpr b
  have adj : |C (n+1)/(↑(n+1:ℕ):ℝ) - C n/n| ≤ 1/((n:ℝ)+1) := by
    push_cast
    rw [abs_le]
    constructor
    · field_simp
      nlinarith
    · field_simp
      nlinarith
  obtain ⟨j,l,h⟩ := log_step n hn
  have r : 0 < L (n+1) := j.trans l
  have t : L (n+1) ≤ (n:ℝ)+1 := by
    have q := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)+1 by positivity)
    unfold L
    push_cast
    linarith
  have e : |(C (n+1)/(↑(n+1:ℕ):ℝ) - C n/n) * L (n+1)| ≤ 1 := by
    rw [abs_mul,abs_of_pos r]
    refine (mul_le_mul_of_nonneg_right adj r.le).trans ?_
    rw [one_div, inv_mul_le_iff₀ (by positivity),mul_one]
    exact t
  have m : |(C n/n) * (L (n+1) - L n)| ≤ 1 := by
    have diff : 0 ≤ L (n+1) - L n := sub_nonneg.mpr l.le
    have lt : L (n+1)-L n ≤ 1 := by
      change L (n+1) ≤ Real.log 2 + L n at h
      linarith [Real.log_two_lt_d9]
    rw [abs_of_nonneg (mul_nonneg x diff)]
    simpa using mul_le_mul y lt diff (by norm_num)
  unfold g
  rw [show C (n+1)/(↑(n+1:ℕ):ℝ)*L (n+1) - C n/n*L n =
    (C (n+1)/(↑(n+1:ℕ):ℝ) - C n/n) * L (n+1) + C n/n*(L (n+1)-L n) by ring]
  exact (abs_add_le _ _).trans ((add_le_add e m).trans (by norm_num))

lemma crossed (g : ℕ → ℝ) (x : ℝ) {a b : ℕ}
    (step : ∀ i ∈ Ico a b, |g (i+1)-g i| ≤ 2)
    (lo : ∃ i ∈ Icc a b, g i ≤ x) (hi : ∃ i ∈ Icc a b, x ≤ g i) :
    ∃ i ∈ Icc a b, |g i - x| ≤ 2 := by
  obtain ⟨i,u,U⟩ := lo
  obtain ⟨j,v,V⟩ := hi
  by_contra! no
  have prop (k : ℕ) (h : a ≤ k) (t : k ≤ b) : g k ≤ x ↔ g a ≤ x := by
    induction k, h using Nat.le_induction with
    | base => exact Iff.rfl
    | succ k h ih =>
      have d := abs_le.mp (step k (mem_Ico.mpr ⟨h,t⟩))
      have u := no k (mem_Icc.mpr ⟨h,by omega⟩)
      have v := no (k+1) (mem_Icc.mpr ⟨by omega,t⟩)
      rw [← ih (by omega)]
      constructor
      · intro w
        by_contra! n
        rw [abs_of_pos (sub_pos.mpr n)] at u
        linarith
      · intro w
        by_contra! n
        rw [abs_of_pos (sub_pos.mpr n)] at v
        linarith
  have p := (prop i (mem_Icc.mp u).1 (mem_Icc.mp u).2).mp U
  have q := (prop j (mem_Icc.mp v).1 (mem_Icc.mp v).2).mpr p
  have bad := no j v
  rw [le_antisymm q V,sub_self,abs_zero] at bad
  norm_num at bad

theorem sample_mean (g : ℕ → ℝ) (step : ∀ i : ℕ, 1 < i → |g (i+1)-g i| ≤ 2)
    (N : ℕ) (h : 1 < N.sqrt) :
    let L (n : ℕ) := Real.log n
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    let K (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i
    let V (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i * g i
    ∃ r ∈ Icc N.sqrt N, |g r - V N / K N| ≤ 2 := by
  intro L w K V
  have l : N.sqrt < N := by
    have := Nat.sqrt_le N
    nlinarith
  have kp : 0 < K N := sum_pos
    (fun i hi => weight_pos (h.trans_le (mem_Ico.mp hi).1))
    ⟨N.sqrt,mem_Ico.mpr ⟨le_rfl,l⟩⟩
  have p : (Icc N.sqrt N).Nonempty := ⟨N,mem_Icc.mpr ⟨l.le,le_rfl⟩⟩
  apply crossed g (V N / K N) (fun i hi => step i (h.trans_le (mem_Ico.mp hi).1))
  · obtain ⟨i,hi,m⟩ := exists_min_image _ g p
    refine ⟨i,hi,(le_div_iff₀ kp).mpr ?_⟩
    rw [mul_comm]
    unfold K V
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    exact mul_le_mul_of_nonneg_left (m k (mem_Icc.mpr ⟨a,b.le⟩)) (weight_pos (h.trans_le a)).le
  · obtain ⟨j,hj,m⟩ := exists_max_image _ g p
    refine ⟨j,hj,(div_le_iff₀ kp).mpr ?_⟩
    rw [mul_comm]
    unfold K V
    rw [sum_mul]
    refine sum_le_sum fun k hk => ?_
    obtain ⟨a,b⟩ := mem_Ico.mp hk
    exact mul_le_mul_of_nonneg_left (m k (mem_Icc.mpr ⟨a,b.le⟩)) (weight_pos (h.trans_le a)).le

theorem select_scale (g : ℕ → ℝ) (step : ∀ i : ℕ, 1 < i → |g (i+1)-g i| ≤ 2) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let w (n : ℕ) := 1 / (((n:ℝ)+1) * L n)
    let K (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i
    let V (n : ℕ) := ∑ i ∈ Ico n.sqrt n, w i * g i
    Tendsto (fun n => V n / D n) atTop (𝓝 (Real.log 2)) →
    ∃ r : ℕ → ℕ, (∀ n, r n ∈ Icc n.sqrt n) ∧
      Tendsto (fun n => g (r n) / D (r n)) atTop (𝓝 1) := by
  intro L D w K V avg
  have E (n : ℕ) : ∃ r ∈ Icc n.sqrt n, 1 < n.sqrt → |g r - V n / K n| ≤ 2 := by
    by_cases h : 1 < n.sqrt
    · obtain ⟨r,m,e⟩ := sample_mean g step n h
      exact ⟨r,m,fun _ => e⟩
    exact ⟨n,mem_Icc.mpr ⟨Nat.sqrt_le_self _,le_rfl⟩,fun e => (h e).elim⟩
  choose r hr near using E
  have top : Tendsto D atTop atTop := double_top
  have norm : Tendsto (fun n => D n / D n) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [top.eventually_ne_atTop 0] with n hn
    exact (div_self hn).symm
  have comp : Tendsto (fun n => D (r n) / D n) atTop (𝓝 1) := window_sample D r hr norm
  have z : Tendsto (fun n => (g (r n) - V n / K n) / D n) atTop (𝓝 0) := by
    have e := root_top.eventually (eventually_gt_atTop 1)
    have p := top.eventually (eventually_ge_atTop 0)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      ((tendsto_const_nhds (x:=(-2:ℝ))).div_atTop top)
      ((tendsto_const_nhds (x:=(2:ℝ))).div_atTop top) ?_ ?_
    · filter_upwards [e,p] with n hn dn
      exact div_le_div_of_nonneg_right (abs_le.mp (near n hn)).1 dn
    · filter_upwards [e,p] with n hn dn
      exact div_le_div_of_nonneg_right (abs_le.mp (near n hn)).2 dn
  have pos := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  have k : Tendsto K atTop (𝓝 (Real.log 2)) := kernel_limit
  have v := avg.div k pos
  rw [div_self pos] at v
  have t := (z.add v).div comp (by norm_num)
  rw [zero_add,div_one] at t
  refine ⟨r,hr,t.congr' ?_⟩
  filter_upwards [top.eventually_ne_atTop 0] with n dn
  simp only [Pi.div_apply]
  rw [div_right_comm (V n) (D n) (K n),← add_div,sub_add_cancel]
  field_simp

/-- The block mean alone forces the predicted density at one selected
cutoff in every square-root window, asymptotically. -/
theorem density_subsequence (avg : H2) (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1) :
    let L (n : ℕ) := Real.log n
    let D (n : ℕ) := Real.log (L n)
    let C (n : ℕ) := (((range (n+1)).filter fun i => A i ≤ n).card : ℝ)
    let g (n : ℕ) := C n / (n:ℝ) * L n
    ∃ r : ℕ → ℕ, (∀ n, r n ∈ Icc n.sqrt n) ∧
      Tendsto (fun n => g (r n) / D (r n)) atTop (𝓝 1) := by
  intro L D C g
  exact select_scale g (density_step A h.2.1 (starts h))
    ((mean_iff A h.2.1 (starts h)).mp (avg A h))

/-- The first test implies part (ii) of problem 359. -/
theorem subpower (stable : H1) (A : ℕ → ℕ) (h : Erdos359.IsGoodFor A 1)
    (c : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => A n/(n:ℝ)^(1+c)) atTop (𝓝 0) := by
  have b := pointwise_upper stable A h 1 (by linarith [Real.log_two_lt_d9])
  have t : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^c) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop hc).comp_tendsto
      (tendsto_natCast_atTop_atTop (R:=ℝ))).tendsto_div_nhds_zero
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · filter_upwards with n
    positivity
  · filter_upwards [eventually_gt_atTop 0,b] with n hn r
    have p : 0 < (n:ℝ) := by exact_mod_cast hn
    rw [Real.rpow_add p,Real.rpow_one]
    rw [one_mul] at r
    refine (div_le_div_of_nonneg_right r.le (by positivity :
      0 ≤ (n:ℝ)*(n:ℝ)^c)).trans ?_
    rw [mul_div_mul_left _ _ p.ne']

theorem converse (h : OMA.R_Erdos359_erdos_359_parts_i_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro A a
    exact ((criterion A a.2.1 (starts a)).mp (h A a)).1
  · intro A a
    exact ((criterion A a.2.1 (starts a)).mp (h A a)).2

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_parts_i_R2.H2 := by
  intro u v A a
  exact (criterion A a.2.1 (starts a)).mpr ⟨u A a,v A a⟩

end OMA.R_Erdos359_erdos_359_parts_i_R2_H2_R2
