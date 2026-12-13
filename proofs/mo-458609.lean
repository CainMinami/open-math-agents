import OMAStatements.S_mo_458609

noncomputable section
open OMA.S_mo_458609 Finset Filter Topology

namespace OMA.TreeBlocks

/- Restriction to consecutive levels and the finite norm programs. -/
def cut (l h : ℕ) (x : VectorT) : VectorT :=
  fun k => if l ≤ k ∧ k < h then x k else 0

def clip (l h : ℕ) (s : Seg) : Seg :=
  ⟨s.path, max s.lo l, min s.hi h⟩

lemma clipping {ι : Type} {s : ι → Seg} (d : Apart s) (l h : ℕ) :
    Apart (fun i => clip l h (s i)) := by
  intro i j k hi hi' hj hj' eq
  exact d i j k (le_of_max_le_left hi) (lt_of_lt_of_le hi' (min_le_left _ _))
    (le_of_max_le_left hj) (lt_of_lt_of_le hj' (min_le_left _ _)) eq

lemma total_cut (x : VectorT) (l h : ℕ) (s : Seg) :
    total (cut l h x) s = total x (clip l h s) := by
  simp only [total, cut, clip, ite_apply, Pi.zero_apply, ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Ico, max_le_iff, lt_min_iff]
  tauto

lemma energy_cut {x : VectorT} {r : ℝ} (b : Energy x r) (l h : ℕ) :
    Energy (cut l h x) r := by
  intro ι inst s d
  simp only [total_cut]
  exact b _ (clipping d l h)

lemma total_smul (a : ℝ) (x : VectorT) (s : Seg) :
    total (a • x) s = a * total x s := by
  simp [total, Finset.mul_sum]

lemma total_sub (x y : VectorT) (s : Seg) :
    total (x - y) s = total x s - total y s := by
  simp [total, sum_sub_distrib]

lemma energy_smul {x : VectorT} {r : ℝ} (b : Energy x r) (a : ℝ) :
    Energy (a • x) (a^2 * r) := by
  intro ι inst s d
  simp only [total_smul, mul_pow, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (b s d) (sq_nonneg _)

lemma energy_mono {x : VectorT} {r t : ℝ} (b : Energy x r) (a : r ≤ t) :
    Energy x t := fun s d => (b s d).trans a

lemma energy_one (x : VectorT) (h : Energy x 1) (s : Seg) : |total x s| ≤ 1 := by
  have b := h (fun _ : Unit => s) (fun i j _ _ _ _ _ _ => Subsingleton.elim i j)
  simp only [Fintype.sum_unique] at b
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma pair_cut (x y : VectorT) (l n h : ℕ) :
    pair y (cut l n x) 0 h = pair y x l (min n h) := by
  simp only [pair, cut, ite_apply, Pi.zero_apply, mul_ite, mul_zero, ← ite_sum_zero,
    ← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Ico]
  omega

lemma pair_right (y x : VectorT) (l n : ℕ) (a : ℝ) :
    pair y (a • x) l n = a * pair y x l n := by
  simp [pair, Finset.mul_sum, mul_left_comm]

lemma pair_left (y x : VectorT) (l n : ℕ) (a : ℝ) :
    pair (a • y) x l n = a * pair y x l n := by
  simp [pair, Finset.mul_sum, mul_assoc]

lemma pair_split (y x : VectorT) {l n h : ℕ} (a : l ≤ n) (b : n ≤ h) :
    pair y x l h = pair y x l n + pair y x n h := by
  exact (sum_Ico_consecutive _ a b).symm

lemma nzValues (y : VectorT) : (values y).Nonempty :=
  ⟨0,0,0, by intro ι inst s d; simp [total], by simp [pair]⟩

lemma pair_le {y x : VectorT} (b : BddAbove (values y)) (h : Energy x 1) (n : ℕ) :
    |pair y x 0 n| ≤ dual y := le_csSup b ⟨n,x,h,rfl⟩

def feasible (y : VectorT) (n : ℕ) : Set ℝ :=
  {r | ∃ x : VectorT, r = pair y x 0 n ∧
    ∀ {ι : Type} [Fintype ι] (s : ι → Seg), Apart s → (∀ i, (s i).hi ≤ n) →
      ∑ i, total x (s i) ^ 2 ≤ 1}

lemma feasible_le {y : VectorT} (b : Predual y) (n : ℕ) :
    ∀ r ∈ feasible y n, r ≤ dual y := by
  rintro _ ⟨x,rfl,h⟩
  have hx : Energy (cut 0 n x) 1 := by
    intro ι inst s d
    simp only [total_cut]
    exact h _ (clipping d 0 n) fun _ => min_le_right _ _
  simpa only [pair_cut, min_self] using (le_abs_self _).trans (pair_le b.1 hx n)

lemma attained_prefix {x : VectorT} (h : Energy x 1) (y : VectorT) {m n : ℕ} (a : m ≤ n) :
    |pair y x 0 m| ∈ feasible y n := by
  have hx : Energy (cut 0 m x) 1 := energy_cut h 0 m
  rcases le_total 0 (pair y x 0 m) with he | he
  · refine ⟨cut 0 m x, ?_, fun s d _ => hx s d⟩
    rw [pair_cut, min_eq_left a, abs_of_nonneg he]
  · refine ⟨(-1 : ℝ) • cut 0 m x, ?_, ?_⟩
    · rw [pair_right, pair_cut, min_eq_left a, abs_of_nonpos he, neg_one_mul]
    · intro ι inst s d _
      simpa using energy_smul hx (-1) s d

lemma finite_formula (y : VectorT) (b : Predual y) :
    Tendsto (program y) atTop (𝓝 (dual y)) := by
  have hh (n : ℕ) : (feasible y n).Nonempty :=
    ⟨_, attained_prefix (x := 0) (by intro ι inst s d; simp [total]) y (le_refl n)⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨r, ⟨m,x,hx,rfl⟩, hr⟩ := exists_lt_of_lt_csSup (nzValues y) ha
    filter_upwards [eventually_ge_atTop m] with n hn
    exact hr.trans_le (le_csSup ⟨dual y, feasible_le b n⟩ (attained_prefix hx y hn))
  · intro a ha
    exact Eventually.of_forall fun n => (csSup_le (hh n) (feasible_le b n)).trans_lt ha

/- Elementary coordinate estimates used below. -/
lemma zero_energy : Energy 0 1 := by
  intro ι inst s d
  simp [total]

lemma geom (n : ℕ) : ∑ i ∈ range n, ((1:ℝ)/2)^i ≤ 2 := by
  have h := geom_sum_mul ((1:ℝ)/2) n
  nlinarith [show 0 ≤ ((1:ℝ)/2)^n by positivity]

def err (n : ℕ) := ((1:ℝ)/2)^n / 256

lemma err_pos (n : ℕ) : 0 < err n := by unfold err; positivity

lemma err_sum (n : ℕ) : ∑ i ∈ range n, err i ≤ 1 / 128 := by
  unfold err
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  linarith [geom n]

lemma coeff {c : ℕ → ℝ} {n i : ℕ} (h : ∑ j ∈ range n, c j ^ 2 = 1)
    (hi : i < n) : |c i| ≤ 1 := by
  have he : c i ^ 2 ≤ ∑ j ∈ range n, c j ^ 2 :=
    single_le_sum (f := fun j => c j ^ 2) (fun _ _ => sq_nonneg _) (mem_range.mpr hi)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩


/- Finitely many coordinates can be removed from an infinite dimensional
subspace. A single vertex is already a primal unit test. -/
def atom (k : ℕ) (b : Word k) : VectorT :=
  fun j a => if (⟨j,a⟩ : Σ n, Word n) = ⟨k,b⟩ then 1 else 0

lemma atom_off (k : ℕ) (b : Word k) (j : ℕ) (h : j ≠ k) (a : Word j) :
    atom k b j a = 0 := by simp [atom, h]

lemma atom_at (k : ℕ) (b a : Word k) : atom k b k a = if a = b then 1 else 0 := by
  simp [atom]

lemma total_atom (k : ℕ) (b : Word k) (s : Seg) : total (atom k b) s =
    if s.lo ≤ k ∧ k < s.hi ∧ pref s.path k = b then 1 else 0 := by
  unfold total
  by_cases h : k ∈ Ico s.lo s.hi
  · rw [sum_eq_single_of_mem k h (fun j _ hj => atom_off _ _ j hj _), atom_at]
    simp [ (mem_Ico.mp h).1, (mem_Ico.mp h).2]
  · rw [sum_eq_zero (fun j hj => atom_off _ _ j (by rintro rfl; contradiction) _)]
    split
    · next ht => exact (h (mem_Ico.mpr ⟨ht.1, ht.2.1⟩)).elim
    · rfl

lemma energy_atom (k : ℕ) (b : Word k) : Energy (atom k b) 1 := by
  intro ι inst s d
  simp only [total_atom]
  by_cases h : ∃ i, (s i).lo ≤ k ∧ k < (s i).hi ∧ pref (s i).path k = b
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single_of_mem i (mem_univ i)]
    · simp [hi]
    · intro j _ hj
      rw [if_neg (fun he => hj (d j i k he.1 he.2.1 hi.1 hi.2.1
        (he.2.2.trans hi.2.2.symm)))]
      norm_num
  · push Not at h
    rw [sum_eq_zero]
    · norm_num
    · intro i _
      rw [if_neg (fun he => h i he.1 he.2.1 he.2.2)]
      norm_num

lemma dual_pos {y : VectorT} (hy : y ≠ 0) (b : Predual y) : 0 < dual y := by
  obtain ⟨k,w,hw⟩ : ∃ k w, y k w ≠ 0 := by
    by_contra! he
    exact hy (funext fun k => funext fun a => he k a)
  have h := pair_le b.1 (energy_atom k w) (k+1)
  have hv : pair y (atom k w) 0 (k+1) = y k w := by
    unfold pair
    rw [sum_eq_single_of_mem k (mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_self _⟩)]
    · simp [atom_at]
    · intro j _ hj
      simp [atom_off _ _ j hj]
  rw [hv] at h
  exact (abs_pos.mpr hw).trans_le h

lemma vanish (E : Submodule ℝ VectorT) (h : ¬ FiniteDimensional ℝ E) (n : ℕ) :
    ∃ y ∈ E, y ≠ (0 : VectorT) ∧ ∀ k < n, ∀ b, y k b = 0 := by
  let L : E →ₗ[ℝ] ((k : Fin n) → Word k.val → ℝ) :=
    { toFun := fun y k => y.val k.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hn : ¬ Function.Injective L := fun hi => h (FiniteDimensional.of_injective L hi)
  rw [LinearMap.ker_eq_bot.symm] at hn
  obtain ⟨z, hz, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  rw [LinearMap.mem_ker] at hz
  exact ⟨z.val, z.property, fun he => hne (Subtype.ext he),
    fun k hk b => congrFun (congrFun hz ⟨k,hk⟩) b⟩

lemma start_zero {y : VectorT} {l : ℕ} (h : ∀ k < l, ∀ b, y k b = 0)
    (x : VectorT) (n : ℕ) : pair y x 0 n = pair y x l n := by
  unfold pair
  symm
  apply sum_subset (Ico_subset_Ico (Nat.zero_le l) le_rfl)
  intro i hi hi'
  have hj : i < l := by simp only [mem_Ico] at hi hi'; omega
  simp [h i hj]

/- Primitive primal and dual blocks. Only the primal vectors are
literally supported on their level intervals. -/
def OnLevels (x : VectorT) (l h : ℕ) : Prop :=
  ∀ k b, x k b ≠ 0 → l ≤ k ∧ k < h

structure Block (E : Submodule ℝ VectorT) (l : ℕ) where
  stop : ℕ
  lt : l < stop
  y : VectorT
  mem : y ∈ E
  van : ∀ k < l, ∀ b, y k b = 0
  bd : ∀ x, Energy x 1 → ∀ n, |pair y x 0 n| ≤ 2
  tail : ∀ x, Energy x 1 → ∀ n, |pair y x stop n| ≤ err l
  v : VectorT
  supp : OnLevels v l stop
  en : Energy v 1
  normed : pair y v l stop = 1

lemma blocks (E : Submodule ℝ VectorT) (b : ∀ y ∈ E, Predual y)
    (h : ¬ FiniteDimensional ℝ E) (l : ℕ) : Nonempty (Block E l) := by
  obtain ⟨w,hw,hne,hv⟩ := vanish E h l
  have pos := dual_pos hne (b _ hw)
  obtain ⟨r, ⟨n,x,hx,rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (nzValues w) (show dual w / 2 < dual w by linarith)
  let t := pair w x 0 n
  have ht : 0 < |t| := by dsimp [t]; linarith
  let y := t⁻¹ • w
  have hy : y ∈ E := E.smul_mem _ hw
  obtain ⟨a,ha⟩ := (b _ hy).2 _ (err_pos l)
  let m := max a (max (l+1) n)
  have hm : l < m := by dsimp [m]; omega
  have hmn : n ≤ m := by dsimp [m]; omega
  have hv' : ∀ k < l, ∀ d, y k d = 0 := by
    intro k hk d
    simp [y,hv k hk d]
  refine ⟨⟨m,hm,y,hy,hv',?_, fun z hz u => ha m (le_max_left _ _) u z hz,
    cut l n x, ?_, energy_cut hx l n, ?_⟩⟩
  · intro z hz u
    unfold y
    rw [pair_left, abs_mul, abs_inv, inv_mul_le_iff₀ ht]
    dsimp [t]
    linarith [pair_le (b _ hw).1 hz u]
  · intro k d hh
    by_cases hk : l ≤ k ∧ k < n
    · exact ⟨hk.1,hk.2.trans_le hmn⟩
    · simp [cut,hk] at hh
  · rw [← start_zero hv', pair_cut, min_eq_left hmn, ← start_zero hv']
    unfold y
    rw [pair_left]
    exact inv_mul_cancel₀ (abs_pos.mp ht)

lemma total_full {x : VectorT} {l h : ℕ} (w : OnLevels x l h)
    {s : Seg} (hl : s.lo ≤ l) (hr : h ≤ s.hi) :
    total x s = total x ⟨s.path,l,h⟩ := by
  symm
  apply sum_subset (Ico_subset_Ico hl hr)
  intro k _ hk
  by_contra hn
  exact hk (mem_Ico.mpr (w k _ hn))

lemma total_active {x : VectorT} {l h : ℕ} (w : OnLevels x l h)
    {s : Seg} (hn : total x s ≠ 0) : s.lo < h ∧ l < s.hi := by
  obtain ⟨k,hk,hx⟩ := exists_ne_zero_of_sum_ne_zero hn
  exact ⟨(mem_Ico.mp hk).1.trans_lt (w k _ hx).2, (w k _ hx).1.trans_lt (mem_Ico.mp hk).2⟩


/- A large branch sum can concentrate near only finitely many limiting
branches at any fixed positive threshold. -/
def U : Ultrafilter ℕ := Ultrafilter.of atTop

lemma late (n : ℕ) : ∀ᶠ i in (U : Filter ℕ), n ≤ i :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le _)

lemma coord {a : ℕ → Branch} {b : Branch} (h : Tendsto a (U : Filter ℕ) (𝓝 b)) (j : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), a i j = b j := by
  apply (h.apply_nhds j).eventually (p := fun t => t = b j)
  simp [nhds_discrete]

lemma sep {a a' : ℕ → Branch} {b b' : Branch}
    (h : Tendsto a (U : Filter ℕ) (𝓝 b)) (h' : Tendsto a' (U : Filter ℕ) (𝓝 b'))
    (d : b ≠ b') :
    ∀ᶠ n in (U : Filter ℕ), ∀ k ≥ n, pref (a n) k ≠ pref (a' n) k := by
  obtain ⟨j,hj⟩ : ∃ j, b j ≠ b' j := Function.ne_iff.mp d
  filter_upwards [coord h j, coord h' j, late (j+1)] with n hn hn' hle
  intro k hk eq
  exact hj (hn.symm.trans ((congrFun eq ⟨j,hle.trans hk⟩).trans hn'))

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)

def along (n : ℕ) (b : Branch) : ℝ :=
  total (B n).v ⟨b,n,(B n).stop⟩

lemma along_const {a : ℕ → Branch} {b : Branch}
    (h : Tendsto a (U : Filter ℕ) (𝓝 b)) (n : ℕ) :
    ∀ᶠ i in (U : Filter ℕ), along B n (a i) = along B n b := by
  have ht : ∀ᶠ i in (U : Filter ℕ), ∀ j : Fin (B n).stop, a i j.val = b j.val :=
    eventually_all.mpr fun j => coord h j.val
  filter_upwards [ht] with i hi
  unfold along total
  apply sum_congr rfl
  intro k hk
  apply congrArg ((B n).v k)
  funext j
  exact hi ⟨j.val, j.isLt.trans (mem_Ico.mp hk).2⟩

def heavy (d : ℝ) : Set Branch :=
  {b | ∃ a : ℕ → Branch, Tendsto a (U : Filter ℕ) (𝓝 b) ∧
    ∀ᶠ n in (U : Filter ℕ), d < |along B n (a n)|}

lemma heavy_finite {d : ℝ} (hd : 0 < d) : (heavy B d).Finite := by
  classical
  by_contra hinf
  let t := Set.Infinite.natEmbedding (heavy B d) hinf
  obtain ⟨m,hm⟩ := exists_nat_gt (1 / d^2)
  let b (i : Fin m) := (t i.val).val
  have hb (i : Fin m) : b i ∈ heavy B d := (t i.val).property
  unfold heavy at hb
  simp only [Set.mem_ofPred_eq] at hb
  choose a ha hg using hb
  have hsep : ∀ᶠ n in (U : Filter ℕ), ∀ i j : Fin m, i ≠ j →
      ∀ k ≥ n, pref (a i n) k ≠ pref (a j n) k := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have hne : b i ≠ b j := fun h => he (Fin.ext (t.injective (Subtype.ext h)))
    exact (sep (ha i) (ha j) hne).mono fun _ h _ => h
  obtain ⟨n,hn,ht⟩ := (hsep.and (eventually_all.mpr hg)).exists
  let s : Fin m → Seg := fun i => ⟨a i n,n,(B n).stop⟩
  have hs : Apart s := by
    intro i j k hl _ _ _ h
    exact Classical.byContradiction fun hne => hn i j hne k hl h
  have hle : ∑ _i : Fin m, d ^ 2 ≤ 1 := by
    refine le_trans (sum_le_sum ?_) ((B n).en s hs)
    intro i _
    change d^2 ≤ along B n (a i n) ^ 2
    nlinarith [ht i, sq_abs (along B n (a i n))]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
  exact (not_lt.mpr hle) ((div_lt_iff₀ (sq_pos_of_pos hd)).mp hm)


end

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)

/- Every fixed difference which is small on the exceptional set will
avoid later large branches. The use of ultrafilters replaces successive
diagonal subsequences. -/
lemma avoids {n m : ℕ} {d : ℝ}
    (h : ∀ b ∈ heavy B (d/2), |along B n b - along B m b| < d) :
    ∀ᶠ p in (U : Filter ℕ), ∀ b, d < |along B n b - along B m b| →
      |along B p b| ≤ d / 2 := by
  classical
  by_contra hn
  have he := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
  simp only [not_forall, exists_prop, not_le] at he
  let a (p : ℕ) : Branch := if hp : ∃ b, d < |along B n b - along B m b| ∧
      d/2 < |along B p b| then hp.choose else fun _ => false
  have good : ∀ᶠ p in (U : Filter ℕ), d < |along B n (a p) - along B m (a p)| ∧
      d/2 < |along B p (a p)| := by
    filter_upwards [he] with p hp
    dsimp only [a]
    rw [dif_pos hp]
    exact hp.choose_spec
  let b := (Ultrafilter.map a U).lim
  have hb : Tendsto a (U : Filter ℕ) (𝓝 b) := (Ultrafilter.map a U).le_nhds_lim
  have hl := h b ⟨a,hb,good.mono fun _ h' => h'.2⟩
  obtain ⟨p,hp,hn',hm'⟩ := (good.and
    ((along_const B hb n).and (along_const B hb m))).exists
  rw [hn',hm'] at hp
  exact lt_asymm hp.1 hl

lemma close_constants (b : Branch) (d : ℝ) (hd : 0 < d) :
    ∃ t : ℝ, ∀ᶠ n in (U : Filter ℕ), |along B n b - t| < d := by
  let f : ℕ → Set.Icc (-1 : ℝ) 1 := fun n =>
    ⟨along B n b, abs_le.mp (energy_one _ (B n).en _)⟩
  let t := (Ultrafilter.map f U).lim
  have ht : Tendsto f (U : Filter ℕ) (𝓝 t) := (Ultrafilter.map f U).le_nhds_lim
  refine ⟨t.val, ?_⟩
  have he := Metric.tendsto_nhds.mp (continuous_subtype_val.continuousAt.tendsto.comp ht) d hd
  simpa only [Real.dist_eq, Function.comp_def, f] using he

lemma twice {d : ℝ} (hd : 0 < d) :
    ∀ᶠ n in (U : Filter ℕ), ∀ᶠ m in (U : Filter ℕ),
      ∀ᶠ p in (U : Filter ℕ), ∀ b, d < |along B n b - along B m b| →
        |along B p b| ≤ d/2 := by
  classical
  have hf := heavy_finite B (d := d/2) (by linarith)
  choose t ht using fun b => close_constants B b (d/2) (by linarith)
  have hu : ∀ᶠ n in (U : Filter ℕ), ∀ b ∈ hf.toFinset, |along B n b - t b| < d/2 :=
    (eventually_all_finset _).mpr fun b _ => ht b
  filter_upwards [hu] with n hn
  filter_upwards [hu] with m hm
  apply avoids B
  intro b hb
  have ht' := hf.mem_toFinset.mpr hb
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp (hn b ht')).1, (abs_lt.mp (hm b ht')).2],
    by linarith [(abs_lt.mp (hn b ht')).2, (abs_lt.mp (hm b ht')).1]⟩
end


def toll (h : ℕ) : ℝ := ((1:ℝ)/2)^h / (Fintype.card (Word h) : ℝ)

lemma toll_pos (h : ℕ) : 0 < toll h := by
  have ht : 0 < (Fintype.card (Word h) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold toll
  positivity

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)

/- A reserve of later indices is kept large at every step. -/
structure Pick where
  n : ℕ
  m : ℕ
  gap : (B n).stop ≤ m
  cap : ℕ
  ready : ℕ → Prop
  large : ∀ᶠ p in (U : Filter ℕ), ready p
  avoid : ∀ p, ready p → ∀ h ≤ cap, ∀ b,
    toll h < |along B n b - along B m b| → |along B p b| ≤ toll h / 2

lemma more (q : ℕ) (P : ℕ → Prop) (hp : ∀ᶠ k in (U : Filter ℕ), P k) :
    ∃ a : Pick B, q ≤ a.n ∧ a.cap = q ∧ P a.n ∧ P a.m ∧ ∀ p, a.ready p → P p := by
  let R (n m p h : ℕ) := ∀ b, toll h < |along B n b - along B m b| →
    |along B p b| ≤ toll h / 2
  have h₁ : ∀ᶠ n in (U : Filter ℕ), ∀ h ∈ range (q+1),
      ∀ᶠ m in (U : Filter ℕ), ∀ᶠ p in (U : Filter ℕ), R n m p h :=
    (eventually_all_finset _).mpr fun h _ => twice B (toll_pos h)
  obtain ⟨n,hn,hq,hr⟩ := (hp.and ((late q).and h₁)).exists
  have h₂ : ∀ᶠ m in (U : Filter ℕ), ∀ h ∈ range (q+1),
      ∀ᶠ p in (U : Filter ℕ), R n m p h := (eventually_all_finset _).mpr hr
  obtain ⟨m,hm,hg,hs⟩ := (hp.and ((late (B n).stop).and h₂)).exists
  have h₃ : ∀ᶠ p in (U : Filter ℕ), ∀ h ∈ range (q+1), R n m p h :=
    (eventually_all_finset _).mpr hs
  exact ⟨⟨n,m,hg,q,fun p => P p ∧ ∀ h ∈ range (q+1), R n m p h,
    hp.and h₃,fun _ h i hi => h.2 i (mem_range.mpr (Nat.lt_succ_of_le hi))⟩,
      hq,rfl,hn,hm,fun _ t => t.1⟩

def picks : ℕ → Pick B
  | 0 => (more B 0 (fun _ => True) (Eventually.of_forall fun _ => trivial)).choose
  | i+1 => (more B (B (picks i).m).stop (picks i).ready (picks i).large).choose

lemma next_pick (i : ℕ) :
    (B (picks B i).m).stop ≤ (picks B (i+1)).n ∧
    (picks B (i+1)).cap = (B (picks B i).m).stop ∧
    (picks B i).ready (picks B (i+1)).n ∧
    (picks B i).ready (picks B (i+1)).m ∧
    ∀ p, (picks B (i+1)).ready p → (picks B i).ready p := by
  simp only [picks]
  exact (more B _ _ (picks B i).large).choose_spec

lemma reserved {i j : ℕ} (h : i < j) :
    (picks B i).ready (picks B j).n ∧ (picks B i).ready (picks B j).m := by
  cases j with
  | zero => omega
  | succ j =>
    have hh : ∀ k l : ℕ, k ≤ l → ∀ p, (picks B l).ready p → (picks B k).ready p := by
      intro k l hkl
      induction l, hkl using Nat.le_induction with
      | base => exact fun _ ht => ht
      | succ l _ ih' => exact fun p ht => ih' p ((next_pick B l).2.2.2.2 p ht)
    exact ⟨hh i j (by omega) _ (next_pick B j).2.2.1,
      hh i j (by omega) _ (next_pick B j).2.2.2.1⟩
end

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)
def start (i : ℕ) := (picks B i).n
def finish (i : ℕ) := (B (picks B i).m).stop
def level (i : ℕ) := (picks B i).cap
def wave (i : ℕ) := (B (start B i)).v - (B (picks B i).m).v

lemma start_lt (i : ℕ) : start B i < finish B i :=
  (B (start B i)).lt.trans_le ((picks B i).gap.trans (B (picks B i).m).lt.le)

lemma stop_le (i : ℕ) : (B (start B i)).stop ≤ finish B i :=
  (picks B i).gap.trans (B (picks B i).m).lt.le

lemma start_mono : StrictMono (start B) :=
  strictMono_nat_of_lt_succ fun i => (start_lt B i).trans_le (next_pick B i).1

lemma separate {i j : ℕ} (h : i < j) : finish B i ≤ start B j :=
  (next_pick B i).1.trans ((start_mono B).monotone h)

lemma level_eq (i : ℕ) : level B (i+1) = finish B i := (next_pick B i).2.1

lemma level_ge (i : ℕ) : i ≤ level B i := by
  cases i with
  | zero => exact Nat.zero_le _
  | succ i =>
    rw [level_eq]
    exact Nat.succ_le_of_lt (((start_mono B).id_le i).trans_lt (start_lt B i))

lemma levels_between {i j : ℕ} (h : i < j) :
    finish B i ≤ level B j ∧ level B j ≤ start B j := by
  cases j with
  | zero => omega
  | succ j =>
    rw [level_eq]
    refine ⟨?_, (next_pick B j).1⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | h'
    · exact (separate B h').trans (start_lt B j).le
    · rw [h']

lemma wave_supp (i : ℕ) : OnLevels (wave B i) (start B i) (finish B i) := by
  intro k b h
  unfold wave at h
  by_cases hx : (B (start B i)).v k b = 0
  · have hn : (B (picks B i).m).v k b ≠ 0 := fun he => by
      simp [he,hx] at h
    have hm := (B (picks B i).m).supp k b hn
    exact ⟨(B (start B i)).lt.le.trans ((picks B i).gap.trans hm.1),hm.2⟩
  · have hm := (B (start B i)).supp k b hx
    exact ⟨hm.1,hm.2.trans_le (stop_le B i)⟩

lemma wave_energy (i : ℕ) : Energy (wave B i) 4 := by
  intro ι inst s d
  have hx := (B (start B i)).en s d
  have hy := (B (picks B i).m).en s d
  refine le_trans (sum_le_sum (g := fun j =>
    2 * total (B (start B i)).v (s j) ^ 2 + 2 * total (B (picks B i).m).v (s j) ^ 2) ?_) ?_
  · intro j _
    rw [wave,total_sub]
    nlinarith [sq_nonneg (total (B (start B i)).v (s j) + total (B (picks B i).m).v (s j))]
  · rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith

lemma wave_full {s : Seg} (i : ℕ) (hl : s.lo ≤ start B i) (hr : finish B i ≤ s.hi) :
    total (wave B i) s = along B (picks B i).n s.path - along B (picks B i).m s.path := by
  rw [wave, total_sub,
    total_full (B (start B i)).supp hl ((stop_le B i).trans hr),
    total_full (B (picks B i).m).supp
      (hl.trans ((B (start B i)).lt.le.trans (picks B i).gap)) hr]
  rfl

lemma wave_small {i j : ℕ} (h : i < j) (b : Branch)
    (hbig : toll (level B i) < |along B (picks B i).n b - along B (picks B i).m b|) :
    |along B (picks B j).n b - along B (picks B j).m b| ≤ toll (level B i) := by
  obtain ⟨hn,hm⟩ := reserved B h
  have ha := (picks B i).avoid _ hn _ (le_refl _) b hbig
  have hb := (picks B i).avoid _ hm _ (le_refl _) b hbig
  exact (abs_sub _ _).trans ((add_le_add ha hb).trans (by rw [add_halves]; exact le_rfl))
end

/- Scalar estimate for one segment. Remove the first and last active
blocks. In the middle, the first term is either small, or controls the
maximum of the entire remaining list via its threshold. -/
lemma middle (v d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (s : Finset ℕ) (M : ℝ)
    (hm : 0 ≤ M) (hu : ∀ i ∈ s, v i ≤ M)
    (hs : ∀ i ∈ s, ∀ j ∈ s, i < j → v i ≤ d i ∨ v j ≤ d i) :
    ∑ i ∈ s, v i ≤ M + ∑ i ∈ s, d i := by
  induction s using Finset.strongInductionOn generalizing M with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h, hm]
    let i := s.min' h
    have hi : i ∈ s := min'_mem _ _
    have sub := erase_subset i s
    have rec' := ih (s.erase i) (erase_ssubset hi)
    have ht : ∀ k ∈ s.erase i, ∀ j ∈ s.erase i, k < j → v k ≤ d k ∨ v j ≤ d k :=
      fun k hk j hj => hs k (sub hk) j (sub hj)
    rw [← add_sum_erase s v hi, ← add_sum_erase s d hi]
    by_cases hsmall : v i ≤ d i
    · linarith [rec' M hm (fun k hk => hu k (sub hk)) ht]
    · have hmore : ∀ k ∈ s.erase i, v k ≤ d i := by
        intro k hk
        have hlt : i < k :=
          lt_of_le_of_ne (min'_le s _ (sub hk)) (Ne.symm (mem_erase.mp hk).1)
        exact (hs i hi k (sub hk) hlt).resolve_left hsmall
      linarith [rec' (d i) (hd i) hmore ht, hu i hi]

lemma ends (v d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (s : Finset ℕ) (M : ℝ)
    (hm : 0 ≤ M) (hu : ∀ i ∈ s, v i ≤ M)
    (hs : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, ∀ l ∈ s, i < j → j < k → k < l →
      v j ≤ d j ∨ v k ≤ d j) :
    ∑ i ∈ s, v i ≤ 3*M + ∑ i ∈ s, d i := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]; linarith
  let i := s.min' h
  have hi : i ∈ s := min'_mem _ _
  let t := s.erase i
  have sub : t ⊆ s := erase_subset _ _
  rw [← add_sum_erase s v hi, ← add_sum_erase s d hi]
  change v i + ∑ j ∈ t, v j ≤ 3*M + (d i + ∑ j ∈ t, d j)
  rcases t.eq_empty_or_nonempty with ht | ht
  · rw [ht, sum_empty, sum_empty]; linarith [hu i hi, hd i]
  let l := t.max' ht
  have hl : l ∈ t := max'_mem _ _
  have hsub := erase_subset l t
  have hb := middle v d hd (t.erase l) M hm (fun j hj => hu j (sub (hsub hj)))
  have he : ∀ j ∈ t.erase l, ∀ k ∈ t.erase l, j < k → v j ≤ d j ∨ v k ≤ d j := by
    intro j hj k hk hjk
    have hj' := mem_erase.mp (show j ∈ s.erase i from hsub hj)
    exact hs i hi j hj'.2 k (sub (hsub hk)) l (sub hl)
      (lt_of_le_of_ne (min'_le _ _ hj'.2) hj'.1.symm) hjk
      (lt_of_le_of_ne (le_max' _ _ (hsub hk)) (mem_erase.mp hk).1)
  rw [← add_sum_erase t v hl, ← add_sum_erase t d hl]
  linarith [hu i hi, hu l (sub hl), hd i, hd l, hb he]

lemma row (v d : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, 0 ≤ d i) (n : ℕ)
    (hs : ∀ i j k l, i < j → j < k → k < l → l < n → v i ≠ 0 → v l ≠ 0 →
      v j ≤ d j ∨ v k ≤ d j) :
    (∑ i ∈ range n, v i)^2 ≤ 18 * ∑ i ∈ range n, v i^2 +
      2 * (∑ i ∈ range n, d i)^2 := by
  let s := (range n).filter fun i => v i ≠ 0
  let M := Real.sqrt (∑ i ∈ range n, v i ^ 2)
  have hm : 0 ≤ M := Real.sqrt_nonneg _
  have hm' : M^2 = ∑ i ∈ range n, v i ^ 2 := Real.sq_sqrt (by positivity)
  have hsub : s ⊆ range n := filter_subset _ _
  have hu : ∀ i ∈ s, v i ≤ M := by
    intro i hi
    have h : v i ^ 2 ≤ ∑ j ∈ range n, v j ^ 2 :=
      single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (hsub hi)
    nlinarith
  have he := ends v d hd s M hm hu (fun i hi j _ k _ l hl a b c =>
    hs i j k l a b c (mem_range.mp (hsub hl)) (mem_filter.mp hi).2 (mem_filter.mp hl).2)
  have hw : ∑ i ∈ s, v i = ∑ i ∈ range n, v i :=
    sum_subset hsub fun i hi hn => Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hi,h⟩)
  have hu' := sum_le_sum_of_subset_of_nonneg (f := d) hsub (fun i _ _ => hd i)
  have hw' : 0 ≤ ∑ i ∈ range n, v i := sum_nonneg (fun i _ => hv i)
  nlinarith [sq_nonneg (3*M - ∑ i ∈ range n, d i),
    show (∑ i ∈ range n, v i)^2 ≤ (3*M + ∑ i ∈ range n, d i)^2 from
      pow_le_pow_left₀ hw' (by linarith) 2]


def charge (h : ℕ) (s : Seg) : ℝ :=
  if s.lo ≤ h ∧ h < s.hi then toll h else 0

lemma charge_nn (h : ℕ) (s : Seg) : 0 ≤ charge h s := by
  unfold charge
  split
  · exact (toll_pos _).le
  · exact le_rfl

lemma column {ι : Type} [Fintype ι] {s : ι → Seg} (hs : Apart s) (h : ℕ) :
    ∑ a, charge h (s a) ≤ ((1:ℝ)/2)^h := by
  classical
  let t := univ.filter (fun a => (s a).lo ≤ h ∧ h < (s a).hi)
  have he : Set.InjOn (fun a => pref (s a).path h) t := by
    intro a ha b hb heq
    obtain ⟨au,av⟩ := (mem_filter.mp ha).2
    obtain ⟨bu,bv⟩ := (mem_filter.mp hb).2
    exact hs a b h au av bu bv heq
  have ht : (t.card : ℝ) ≤ Fintype.card (Word h) := by
    exact_mod_cast (card_le_card_of_injOn (fun a => pref (s a).path h)
      (t := univ) (fun _ _ => mem_univ _) he).trans_eq (card_univ)
  have hw : 0 < (Fintype.card (Word h) : ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [charge, ← sum_filter, sum_const, nsmul_eq_mul]
  change (t.card : ℝ) * toll h ≤ _
  refine (mul_le_mul_of_nonneg_right ht (toll_pos h).le).trans ?_
  rw [toll, mul_div_cancel₀ _ hw.ne']

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)

lemma cost {ι : Type} [Fintype ι] {s : ι → Seg} (hs : Apart s) (n : ℕ) :
    ∑ a, (∑ i ∈ range n, charge (level B i) (s a))^2 ≤ 4 := by
  let f := fun a => ∑ i ∈ range n, charge (level B i) (s a)
  have hn (a) : 0 ≤ f a := sum_nonneg fun _ _ => charge_nn _ _
  have hb : ∑ a, f a ≤ 2 := by
    unfold f
    rw [sum_comm]
    refine le_trans (sum_le_sum ?_) (geom n)
    intro i _
    exact (column hs _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (level_ge B i))
  calc
    _ ≤ ∑ a, 2*f a := by
      refine sum_le_sum fun a ha => ?_
      have h : f a ≤ 2 := (single_le_sum (f := f) (fun _ _ => hn _) ha).trans hb
      exact (sq (f a)).le.trans (mul_le_mul_of_nonneg_right h (hn a))
    _ ≤ 4 := by rw [← Finset.mul_sum]; linarith

def term (c : ℕ → ℝ) (s : Seg) (i : ℕ) := |c i * total (wave B i) s|

lemma row_small {n : ℕ} (c : ℕ → ℝ) (hc : ∑ i ∈ range n, c i ^ 2 = 1) (s : Seg)
    (i j k l : ℕ) (a : i < j) (b : j < k) (d : k < l) (hl : l < n)
    (hi' : term B c s i ≠ 0) (hl' : term B c s l ≠ 0) :
    term B c s j ≤ charge (level B j) s ∨ term B c s k ≤ charge (level B j) s := by
  have act (t : ℕ) (h : term B c s t ≠ 0) : s.lo < finish B t ∧ start B t < s.hi := by
    apply total_active (wave_supp B t)
    intro he
    simp [term,he] at h
  have h₁ := (act i hi').1
  have h₂ := (act l hl').2
  have hj := h₁.le.trans (separate B a)
  have hk := (separate B d).trans h₂.le
  have hlv := levels_between B a
  have hu : level B j < s.hi := hlv.2.trans_lt
    (((start_mono B) (b.trans d)).trans h₂)
  rw [charge, if_pos ⟨h₁.le.trans hlv.1,hu⟩]
  have hgt (t : ℕ) (ht : t < n) : term B c s t ≤ |total (wave B t) s| := by
    rw [term, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (coeff hc ht)
  by_cases hz : |total (wave B j) s| ≤ toll (level B j)
  · exact Or.inl ((hgt _ (by omega)).trans hz)
  · right
    apply (hgt k (by omega)).trans
    rw [wave_full B k (hj.trans ((start_mono B) b).le) hk]
    rw [wave_full B j hj ((separate B (b.trans d)).trans h₂.le)] at hz
    exact wave_small B b _ (lt_of_not_ge hz)
end


lemma total_sum (n : ℕ) (c : ℕ → ℝ) (w : ℕ → VectorT) (s : Seg) :
    total (∑ i ∈ range n, c i • w i) s = ∑ i ∈ range n, c i * total (w i) s := by
  simp only [total, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [sum_comm]

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)
def combo (n : ℕ) (c : ℕ → ℝ) := ∑ i ∈ range n, c i • wave B i

lemma combo_en (n : ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ range n, c i ^ 2 = 1) :
    Energy (combo B n c) 80 := by
  intro ι inst s hs
  have hcol : ∑ a, ∑ i ∈ range n, term B c (s a) i ^ 2 ≤ 4 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ i ∈ range n, c i^2 * 4 := by
        apply sum_le_sum
        intro i _
        simp only [term, sq_abs, mul_pow, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (wave_energy B i s hs) (sq_nonneg _)
      _ = 4 := by rw [← Finset.sum_mul,hc,one_mul]
  calc
    _ ≤ ∑ a, (18 * (∑ i ∈ range n, term B c (s a) i ^ 2) +
        2 * (∑ i ∈ range n, charge (level B i) (s a))^2) := by
      refine sum_le_sum fun a _ => le_trans ?_
        (row (term B c (s a)) (fun i => charge (level B i) (s a))
          (fun _ => abs_nonneg _) (fun _ => charge_nn _ _) n (row_small B c hc _))
      rw [← sq_abs, combo, total_sum]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) _
    _ ≤ 80 := by
      rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith [cost B hs n]
end

/- Allocate the energy of a test among successive slabs. This avoids
taking a maximizing family of segments for each slab. -/
def Slab (x : VectorT) (l h : ℕ) (r : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (s : ι → Seg), Apart s →
    (∀ i, l ≤ (s i).lo ∧ (s i).hi ≤ h) → ∑ i, total x (s i) ^ 2 ≤ r

lemma slab_nn {x : VectorT} {l h : ℕ} {r : ℝ} (b : Slab x l h r) : 0 ≤ r := by
  simpa using b (fun i : Empty => i.elim)
    (fun i => i.elim) (fun i => i.elim)

lemma slab_cut {x : VectorT} {l h : ℕ} {r : ℝ} (b : Slab x l h r) :
    Energy (cut l h x) r := by
  intro ι inst s d
  simp only [total_cut]
  exact b _ (clipping d l h) fun _ => ⟨le_max_right _ _, min_le_right _ _⟩

lemma join_slab {x : VectorT} {l h h' : ℕ} {r : ℝ} (b : Slab x 0 h' r)
    (hl : l ≤ h') (hhi : h ≤ h') {ι : Type} [Fintype ι] (t : ι → Seg) (d : Apart t)
    (a : ∀ i, l ≤ (t i).lo ∧ (t i).hi ≤ h) :
    Slab x 0 l (r - ∑ i, total x (t i) ^ 2) := by
  intro κ inst s ds as'
  let u : κ ⊕ ι → Seg := Sum.elim s t
  have du : Apart u := by
    intro i j k hi hi' hj hj' he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (ds i j k hi hi' hj hj' he)
      | inr j => exact ((not_lt.mpr ((a j).1.trans hj)) (hi'.trans_le (as' i).2)).elim
    | inr i =>
      cases j with
      | inl j => exact ((not_lt.mpr ((a i).1.trans hi)) (hj'.trans_le (as' j).2)).elim
      | inr j => exact congrArg Sum.inr (d i j k hi hi' hj hj' he)
  have he : ∀ i, 0 ≤ (u i).lo ∧ (u i).hi ≤ h' := by
    rintro (i|i)
    · exact ⟨Nat.zero_le _, (as' i).2.trans hl⟩
    · exact ⟨Nat.zero_le _, (a i).2.trans hhi⟩
  have hf := b _ du he
  rw [Fintype.sum_sum_type] at hf
  exact le_sub_iff_add_le.mpr hf

lemma slab_pair {E : Submodule ℝ VectorT} {l : ℕ} (b : Block E l)
    {x : VectorT} {r : ℝ} (h : Slab x l b.stop r) :
    (pair b.y x l b.stop)^2 ≤ 4*r := by
  by_contra! ht
  let u := (r + (pair b.y x l b.stop)^2 / 4) / 2
  have hr : r < u := by unfold u; linarith
  have hu : 0 < u := (slab_nn h).trans_lt hr
  have hv : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have he : Energy ((Real.sqrt u)⁻¹ • cut l b.stop x) 1 := by
    refine energy_mono (energy_smul (slab_cut h) _) ?_
    rw [inv_pow, Real.sq_sqrt hu.le, inv_mul_le_iff₀ hu, mul_one]
    exact hr.le
  have hb := b.bd _ he b.stop
  rw [pair_right, pair_cut, min_self, abs_mul, abs_inv, abs_of_pos hv,
    inv_mul_le_iff₀ hv] at hb
  have hc := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs, mul_pow, Real.sq_sqrt hu.le] at hc
  dsimp [u] at hc
  linarith

section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)
def dualVec (i : ℕ) := (B (start B i)).y
def coordTest (x : VectorT) (i : ℕ) :=
  pair (dualVec B i) x (start B i) (B (start B i)).stop

lemma slabs (x : VectorT) (n : ℕ) (r : ℝ) (b : Slab x 0 (start B n) r) :
    ∑ i ∈ range n, (coordTest B x i)^2 ≤ 4*r := by
  induction n generalizing r with
  | zero =>
    rw [sum_range_zero]
    linarith [slab_nn b]
  | succ n ih =>
    let y := B (start B n)
    let u := ∑ i ∈ range n, (coordTest B x i)^2
    have hh : Slab x (start B n) y.stop (r - u/4) := by
      intro ι inst s d a
      have he : Slab x 0 (start B n) (r - ∑ i, total x (s i) ^ 2) :=
        join_slab b ((start_mono B) (Nat.lt_succ_self n)).le
        ((stop_le B n).trans (separate B (Nat.lt_succ_self n))) s d a
      have hb := ih _ he
      unfold u
      linarith
    rw [sum_range_succ]
    have hf : (coordTest B x n)^2 ≤ 4 * (r-u/4) := slab_pair y hh
    dsimp [u] at hf
    linarith

lemma coord_upper (n : ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ range n, c i^2 = 1)
    (x : VectorT) (hx : Energy x 1) :
    |∑ i ∈ range n, c i * coordTest B x i| ≤ 2 := by
  have hb := slabs B x n 1 (fun s d _ => hx s d)
  have he := Finset.sum_mul_sq_le_sq_mul_sq (range n) c (coordTest B x)
  rw [hc, one_mul] at he
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

lemma pair_sum (n : ℕ) (y : ℕ → VectorT) (c : ℕ → ℝ) (x : VectorT) (l h : ℕ) :
    pair (∑ i ∈ range n, c i • y i) x l h =
    ∑ i ∈ range n, c i * pair (y i) x l h := by
  simp only [pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]

lemma approx_pair (n : ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ range n, c i^2 = 1)
    (x : VectorT) (hx : Energy x 1) (h : ℕ) (hh : start B n ≤ h) :
    |pair (∑ i ∈ range n, c i • dualVec B i) x 0 h -
      ∑ i ∈ range n, c i * coordTest B x i| ≤ 1/128 := by
  rw [pair_sum, ← sum_sub_distrib]
  refine le_trans (abs_sum_le_sum_abs _ _) ((sum_le_sum ?_).trans (err_sum n))
  intro i hi
  have hi' := mem_range.mp hi
  let y := B (start B i)
  have he : y.stop ≤ h := (stop_le B i).trans ((separate B hi').trans hh)
  change |c i * pair y.y x 0 h - c i * pair y.y x (start B i) y.stop| ≤ err i
  rw [start_zero y.van, pair_split y.y x y.lt.le he, mul_add,
    add_sub_cancel_left, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (coeff hc hi')).trans ((y.tail x hx h).trans ?_)
  unfold err
  exact div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) ((start_mono B).id_le i)) (by norm_num)

lemma ordinary_upper (n : ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ range n, c i^2 = 1) :
    ∀ r ∈ values (∑ i ∈ range n, c i • dualVec B i), r ≤ 4 := by
  rintro _ ⟨k,x,hx,rfl⟩
  let u := cut 0 k x
  let h := max k (start B n)
  have hu : Energy u 1 := energy_cut hx _ _
  have ha := approx_pair B n c hc u hu h (le_max_right _ _)
  have hb := coord_upper B n c hc u hu
  rw [show u = cut 0 k x from rfl, pair_cut, min_eq_left (show k ≤ h from le_max_left _ _)] at ha
  dsimp only [u] at hb
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1,(abs_le.mp hb).1],
    by linarith [(abs_le.mp ha).2,(abs_le.mp hb).2]⟩
end


section
variable {E : Submodule ℝ VectorT} (B : ∀ n, Block E n)

/- On the first half of each pair the signed test is just the original
norming vector, multiplied by its own coefficient. -/
lemma diagonal {n i : ℕ} (hi : i < n) (c : ℕ → ℝ) {k : ℕ}
    (hl : start B i ≤ k) (hr : k < (B (start B i)).stop) (a : Word k) :
    combo B n c k a = c i * (B (start B i)).v k a := by
  simp only [combo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [sum_eq_single_of_mem i (mem_range.mpr hi)]
  · have hz : (B (picks B i).m).v k a = 0 := by
      by_contra hn
      exact (not_lt.mpr ((B (picks B i).m).supp k a hn).1)
        (hr.trans_le (picks B i).gap)
    simp [wave, hz]
  · intro j _ hj
    have he : wave B j k a = 0 := by
      by_contra hn
      have ht := wave_supp B j k a hn
      rcases lt_or_gt_of_ne hj with ht' | ht'
      · exact (not_lt.mpr ((separate B ht').trans hl)) ht.2
      · exact (not_lt.mpr (((stop_le B i).trans (separate B ht')).trans ht.1)) hr
    rw [he,mul_zero]

lemma paired {n i : ℕ} (hi : i < n) (c : ℕ → ℝ) :
    coordTest B (combo B n c) i = c i := by
  let y := B (start B i)
  calc
    _ = pair y.y (c i • y.v) (start B i) y.stop := by
      unfold coordTest pair
      apply sum_congr rfl
      intro k hk
      apply sum_congr rfl
      intro a _
      exact congrArg (y.y k a * ·) (diagonal B hi c (mem_Ico.mp hk).1 (mem_Ico.mp hk).2 a)
    _ = _ := by rw [pair_right, y.normed, mul_one]

lemma ordinary_lower (n : ℕ) (c : ℕ → ℝ) (hc : ∑ i ∈ range n, c i^2 = 1) :
    1 / 128 ≤ dual (∑ i ∈ range n, c i • dualVec B i) := by
  let z := (1/32 : ℝ) • combo B n c
  have hz : Energy z 1 := energy_mono (energy_smul (combo_en B n c hc) _) (by norm_num)
  have hh : ∑ i ∈ range n, c i * coordTest B z i = 1 / 32 := by
    calc
      _ = 1/32 * ∑ i ∈ range n, c i ^ 2 := by
        rw [Finset.mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        have ht := paired B (mem_range.mp hi) c
        dsimp only [z,coordTest] at *
        rw [pair_right, ht]
        ring
      _ = _ := by rw [hc, mul_one]
  have he := approx_pair B n c hc z hz (start B n) le_rfl
  rw [hh] at he
  apply le_trans _ (pair_le ⟨4,ordinary_upper B n c hc⟩ hz (start B n))
  apply le_trans _ (le_abs_self _)
  linarith [(abs_le.mp he).1]
end

end OMA.TreeBlocks

open OMA.TreeBlocks

theorem OMA.solution : type_of% @OMA.S_mo_458609.main := by
  refine ⟨finite_formula, ?_⟩
  intro E b h
  let B := fun i => (blocks E b h i).some
  refine ⟨dualVec B, fun i => (B (start B i)).mem, ?_⟩
  intro n c hc
  exact ⟨ordinary_lower B n c hc, csSup_le (nzValues _) (ordinary_upper B n c hc)⟩

end
