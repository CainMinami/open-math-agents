import OMAStatements.S_mo_181767_c2

open OMA.S_mo_181767_c2
open scoped RealInnerProductSpace

noncomputable section
namespace CayleyProof

variable {X Y : Type} {G H : Type} [Group G] [Group H]

lemma squareSum (f : V X) : HasSum (fun x => (f x)^2) (‖f‖^2) := by
  simpa [Real.norm_eq_abs] using lp.hasSum_norm (by norm_num) f

lemma pull_norm (e : X ≃ Y) (f : V Y) : ‖pull e f‖ = ‖f‖ := by
  have h : ‖pull e f‖ ^ 2 = ‖f‖ ^ 2 :=
    (squareSum (pull e f)).unique (e.hasSum_iff.mpr (squareSum f))
  nlinarith [norm_nonneg (pull e f), norm_nonneg f]

lemma sh_norm (g : G) (f : V G) : ‖shift g f‖ = ‖f‖ := pull_norm _ _

lemma sh_apply (g : G) (f : V G) (x : G) : shift g f x = f (g * x) := rfl

lemma sh_diff (g : G) (f h : V G) :
    ‖shift g f - shift g h‖ = ‖f - h‖ := sh_norm g (f - h)

lemma move_mul (a b : G) (f : V G) :
    ‖f - shift (a * b) f‖ ≤ ‖f - shift b f‖ + ‖f - shift a f‖ := by
  have h : shift (a * b) f = shift b (shift a f) := by
    ext x
    simp only [sh_apply, mul_assoc]
  rw [h, ← sh_diff b f (shift a f)]
  simpa only [dist_eq_norm] using dist_triangle f (shift b f) (shift b (shift a f))

lemma move_inv (a : G) (f : V G) : ‖f - shift a⁻¹ f‖ = ‖f - shift a f‖ := by
  have h : shift a (shift a⁻¹ f) = f := by
    ext x
    simp only [sh_apply, inv_mul_cancel_left]
  rw [← sh_diff a, h, norm_sub_rev]

def Small (S : Finset G) (δ : ℝ) (f : V G) : Prop :=
  ∀ s ∈ S, ‖f - shift s f‖ < δ * ‖f‖

def Almost (S : Finset G) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ f : V G, 0 < ‖f‖ ∧ Small S δ f

lemma small_mono {S : Finset G} {d e : ℝ} {f : V G} (h : Small S d f)
    (hle : d ≤ e) : Small S e f :=
  fun g hg => (h g hg).trans_le (mul_le_mul_of_nonneg_right hle (norm_nonneg f))

/- 用生成元上的统一误差控制每个群元，再对有限集取公共误差。 -/
lemma control {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤) (g : G) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ f : V G, 0 < ‖f‖ → Small S δ f →
      ‖f - shift g f‖ < ε * ‖f‖ := by
  have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hS]; trivial
  induction hg using Subgroup.closure_induction with
  | mem a ha => exact fun ε hε => ⟨ε, hε, fun _ _ h => h a ha⟩
  | one =>
    intro ε hε
    refine ⟨1, one_pos, fun f hf _ => ?_⟩
    have h : shift 1 f = f := by ext; simp [sh_apply]
    simpa [h] using mul_pos hε hf
  | mul a b _ _ ia ib =>
    intro ε hε
    obtain ⟨d, hd, ha⟩ := ia (ε / 2) (half_pos hε)
    obtain ⟨e, he, hb⟩ := ib (ε / 2) (half_pos hε)
    refine ⟨min d e, lt_min hd he, fun f hf h => (move_mul a b f).trans_lt ?_⟩
    linarith [ha f hf (small_mono h (min_le_left _ _)),
      hb f hf (small_mono h (min_le_right _ _))]
  | inv a _ ia =>
    intro ε hε
    obtain ⟨d, hd, ha⟩ := ia ε hε
    exact ⟨d, hd, fun f hf h => by rw [move_inv]; exact ha f hf h⟩

lemma reiter_of_almost {S : Finset G} (hS : Subgroup.closure (S : Set G) = ⊤)
    (h : Almost S) : ReiterP2 G := by
  classical
  intro F ε hε
  have hall : ∃ δ : ℝ, 0 < δ ∧ ∀ f : V G, 0 < ‖f‖ → Small S δ f → Small F ε f := by
    induction F using Finset.induction_on with
    | empty => exact ⟨1, one_pos, fun _ _ _ g hg => (Finset.notMem_empty g hg).elim⟩
    | @insert a F _ ih =>
      obtain ⟨d, hd, hF⟩ := ih
      obtain ⟨e, he, ha⟩ := control hS a ε hε
      refine ⟨min d e, lt_min hd he, fun f hf hs g hg => ?_⟩
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact ha f hf (small_mono hs (min_le_right _ _))
      · exact hF f hf (small_mono hs (min_le_left _ _)) g hg
  obtain ⟨d, hd, hF⟩ := hall
  obtain ⟨f, hf, hs⟩ := h d hd
  exact ⟨f, hf, hF f hf hs⟩

lemma energy (S : Finset G) (f : V G) :
    (∑ s ∈ S, ‖f - shift s f‖^2) = 2 * ⟪f, lap S f⟫ := by
  rw [lap, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, sh_norm]
  ring

lemma zero_iff (S : Finset G) : 0 ∈ lapSpectrum S ↔ Almost S := by
  simp only [lapSpectrum, Set.mem_ofPred_eq, zero_smul, sub_zero]
  constructor
  · intro h ε hε
    obtain ⟨f, hf⟩ := h (ε^2 / 2) (by positivity)
    have hp : 0 < ‖f‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hf) (by positivity)
    refine ⟨f, hp, fun s hs => ?_⟩
    have hle : ‖f - shift s f‖^2 ≤ ∑ t ∈ S, ‖f - shift t f‖^2 :=
      Finset.single_le_sum (f := fun t => ‖f - shift t f‖^2) (fun _ _ => sq_nonneg _) hs
    rw [energy] at hle
    have hsq : ‖f - shift s f‖^2 < (ε * ‖f‖)^2 := by
      nlinarith [real_inner_le_norm f (lap S f), mul_lt_mul_of_pos_left hf hp]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  · intro h ε hε
    let d := ε / (S.card + 1 : ℝ)
    have hd : 0 < d := by unfold d; positivity
    obtain ⟨f, hp, hf⟩ := h d hd
    refine ⟨f, (norm_sum_le _ _).trans_lt ?_⟩
    calc
      _ ≤ ∑ _s ∈ S, d * ‖f‖ := Finset.sum_le_sum fun s hs => (hf s hs).le
      _ = S.card * d * ‖f‖ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ < (S.card + 1 : ℝ) * d * ‖f‖ := by gcongr; linarith
      _ = ε * ‖f‖ := by unfold d; field_simp

lemma expansion (S : Finset G) : Expands S ↔ 0 ∉ lapSpectrum S := by
  rw [zero_iff]
  constructor
  · rintro ⟨c, hc, h⟩ ha
    have hz := (zero_iff S).mpr ha
    obtain ⟨f, hf⟩ := hz (c / 2) (by positivity)
    rw [zero_smul, sub_zero] at hf
    have hp : 0 < ‖f‖ := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hf) (by positivity)
    have hle := h f
    rw [energy] at hle
    nlinarith [real_inner_le_norm f (lap S f), mul_lt_mul_of_pos_left hf hp]
  · intro h
    unfold Almost at h
    push Not at h
    obtain ⟨d, hd, h⟩ := h
    refine ⟨d^2, by positivity, fun f => ?_⟩
    rcases (norm_nonneg f).eq_or_lt with he | hp
    · rw [← he, zero_pow (by decide : 2 ≠ 0), mul_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hn := h f hp
    unfold Small at hn
    push Not at hn
    obtain ⟨a, ha, hle⟩ := hn
    rw [← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans
      (Finset.single_le_sum (f := fun s => ‖f - shift s f‖^2) (fun _ _ => sq_nonneg _) ha)

lemma criterion {S : Finset G} (hS : Generating S) : ReiterP2 G ↔ 0 ∈ lapSpectrum S :=
  by
    rw [zero_iff]
    exact ⟨fun h => h S, reiter_of_almost hS.2.2⟩

/- 整数区间的指示函数在平移一个单位后只改变两个端点。 -/
abbrev Z := Multiplicative ℤ
def aZ : Z := Multiplicative.ofAdd 1

def point (i : ℕ) : V Z := lp.single 2 (aZ ^ i) (1 : ℝ)

lemma point_eval (i : ℕ) (x : Z) : point i x = if x = aZ ^ i then 1 else 0 := by
  by_cases h : x = aZ ^ i
  · simp [h, point]
  · simp [point, h]

lemma point_shift (i : ℕ) : shift aZ⁻¹ (point i) = point (i+1) := by
  ext x
  simp only [sh_apply, point_eval, inv_mul_eq_iff_eq_mul, pow_succ']

lemma interval_norm (n : ℕ) :
    ‖∑ i ∈ Finset.range n, point i‖ ^ 2 = (n : ℝ) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have hinj : Function.Injective (fun i : ℕ => aZ ^ i) := by
    intro i j hij
    have hh := congrArg Multiplicative.toAdd hij
    simpa [Int.toAdd_pow, aZ] using hh
  calc
    _ = ∑ _i ∈ Finset.range n, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [inner_sum, Finset.sum_eq_single_of_mem i hi]
      · simp [point]
      · intro j _ hji
        have hne : aZ ^ i ≠ aZ ^ j := fun he => hji (hinj he.symm)
        simp [point, lp.inner_single_left, Pi.single_eq_of_ne hne]
    _ = _ := by simp

lemma integer_reiter : ReiterP2 Z := by
  apply reiter_of_almost (S := {aZ})
  · rw [Finset.coe_singleton, ← Subgroup.zpowers_eq_closure, eq_top_iff]
    intro x _
    refine ⟨x.toAdd, ?_⟩
    apply Multiplicative.toAdd.injective
    simp [aZ]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε^2)
  have h4 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hn
  let f := ∑ i ∈ Finset.range n, point i
  have hn' : ‖f‖ ^ 2 = (n : ℝ) := interval_norm n
  have hbig : 2 < ε * ‖f‖ := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    rw [mul_pow, hn', mul_comm]
    norm_num
    exact h4
  have hp := pos_of_mul_pos_right (by linarith : 0 < ε * ‖f‖) hε.le
  refine ⟨f, hp, ?_⟩
  intro s hs
  obtain rfl := Finset.mem_singleton.mp hs
  have he : shift aZ⁻¹ f = ∑ i ∈ Finset.range n, point (i+1) := by
    ext x
    simp only [f, sh_apply, lp.coeFn_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun v : V Z => v x) (point_shift i)
  have hd : shift aZ⁻¹ f - f = point n - point 0 := by
    rw [he]
    exact (Finset.sum_sub_distrib ..).symm.trans (Finset.sum_range_sub point n)
  rw [← move_inv, norm_sub_rev, hd]
  refine (norm_sub_le _ _).trans_lt ?_
  have h1 (i : ℕ) : ‖point i‖ = 1 := by
    unfold point
    rw [lp.norm_single (by norm_num), norm_one]
  rw [h1, h1]
  linarith


/- 自由群中，按约化词的第一个字母划分。左乘一个正生成元时，
   除非发生消去，新词总落在对应的正字母区域。 -/
abbrev F := FreeGroup Bool

def part (i : Bool) (f : V F) (x : F) : ℝ :=
  if x.toWord.head? = some (i, true) then (f x)^2 else 0

lemma part_sum (i : Bool) (f : V F) : Summable (part i f) := by
  apply Summable.of_nonneg_of_le _ _ (squareSum f).summable
  · intro x
    unfold part
    split <;> positivity
  · intro x
    unfold part
    split <;> simp [sq_nonneg]

lemma local_estimate (f : V F) (x : F) :
    1/2 * (f x)^2 + part true f x + part false f x ≤
      part true f (FreeGroup.of true * x) + part false f (FreeGroup.of false * x) +
        4 * ((f x - f (FreeGroup.of true * x))^2 + (f x - f (FreeGroup.of false * x))^2) := by
  have bound (u v : ℝ) : 3/4 * u^2 ≤ v^2 + 4 * (u-v)^2 := by
    nlinarith [sq_nonneg (3*u - 4*v), sq_nonneg (u-v)]
  have ht := bound (f x) (f (FreeGroup.of true * x))
  have hf := bound (f x) (f (FreeGroup.of false * x))
  have h0 := sq_nonneg (f x)
  have h1 := sq_nonneg (f x - f (FreeGroup.of true * x))
  have h2 := sq_nonneg (f x - f (FreeGroup.of false * x))
  have h3 := sq_nonneg (f (FreeGroup.of true * x))
  have h4 := sq_nonneg (f (FreeGroup.of false * x))
  simp only [part, FreeGroup.toWord_mul, FreeGroup.toWord_of, List.cons_append,
    List.nil_append, FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
  cases x.toWord with
  | nil => simp; linarith
  | cons y ys =>
    rcases y with ⟨_ | _, _ | _⟩ <;> simp
    · split_ifs <;> linarith
    · linarith
    · split_ifs <;> linarith
    · linarith

lemma free_gap (f : V F) :
    1/2 * ‖f‖^2 ≤ 4 * (‖f - shift (FreeGroup.of true) f‖^2 +
      ‖f - shift (FreeGroup.of false) f‖^2) := by
  have ht := (part_sum true f).hasSum
  have hf := (part_sum false f).hasSum
  have ht' := (Equiv.mulLeft (FreeGroup.of true)).hasSum_iff.mpr ht
  have hf' := (Equiv.mulLeft (FreeGroup.of false)).hasSum_iff.mpr hf
  have hd := ((squareSum (f - shift (FreeGroup.of true) f)).add
    (squareSum (f - shift (FreeGroup.of false) f))).mul_left 4
  have h := hasSum_le (local_estimate f) ((((squareSum f).mul_left (1/2)).add ht).add hf)
    ((ht'.add hf').add hd)
  linarith

lemma free_not_reiter : ¬ ReiterP2 F := by
  intro h
  obtain ⟨f, hp, hf⟩ := h {FreeGroup.of true, FreeGroup.of false} (1/5) (by norm_num)
  have ht := hf (FreeGroup.of true) (by simp)
  have hu := hf (FreeGroup.of false) (by simp)
  have bt := pow_le_pow_left₀ (norm_nonneg _) ht.le 2
  have bu := pow_le_pow_left₀ (norm_nonneg _) hu.le 2
  nlinarith [free_gap f, sq_pos_of_pos hp]

lemma obstruction : ¬ CanMatch Z F := by
  rintro ⟨S, T, hs, ht, he⟩
  apply free_not_reiter
  rw [criterion ht, ← he]
  exact (criterion hs).mp integer_reiter


/- 取无环对称生成集，再把每一条边替换成两层之间的完全二分图。 -/
lemma generators (G : Type) [Group G] [Group.FG G] [Infinite G] :
    ∃ S : Finset G, Generating S ∧ S.Nonempty := by
  classical
  obtain ⟨_, U, _, hu⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  let S := (U ∪ U.image (fun g => g⁻¹)).erase 1
  have hs (g : G) : g ∈ S ↔ g ≠ 1 ∧ (g ∈ U ∨ g⁻¹ ∈ U) := by
    simp [S, inv_eq_iff_eq_inv]
  have hc : Subgroup.closure (S : Set G) = ⊤ := by
    apply top_unique
    rw [← hu]
    apply (Subgroup.closure_le _).mpr
    intro g hg
    by_cases h : g = 1
    · rw [h]; exact Subgroup.one_mem _
    exact Subgroup.subset_closure ((hs g).mpr ⟨h, Or.inl hg⟩)
  refine ⟨S, ⟨Finset.notMem_erase _ _, ?_, hc⟩, ?_⟩
  · intro g hg
    rw [hs] at hg
    simpa only [hs, inv_ne_one, inv_inv] using And.intro hg.1 hg.2.symm
  · by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.coe_empty, Subgroup.closure_empty] at hc
    exact bot_ne_top hc

variable {A B : Type} [Group A] [Group B] [Fintype A] [Fintype B]

def layers (S : Finset G) (A : Type) [Fintype A] : Finset (G × A) :=
  S ×ˢ Finset.univ

omit [Group G] [Group A] in
lemma layers_mem (S : Finset G) (p : G × A) : p ∈ layers S A ↔ p.1 ∈ S := by
  simp [layers]

lemma layers_generate (A : Type) [Group A] [Fintype A] {S : Finset G}
    (hs : Generating S) (hn : S.Nonempty) : Generating (layers S A) := by
  refine ⟨fun h => hs.1 ((layers_mem S _).mp h), ?_, ?_⟩
  · intro p hp
    exact (layers_mem S _).mpr (hs.2.1 p.1 ((layers_mem S _).mp hp))
  let K := Subgroup.closure (layers S A : Set (G × A))
  have mem (s : G) (h : s ∈ S) (a : A) : (s,a) ∈ K :=
    Subgroup.subset_closure ((layers_mem S (s,a)).mpr h)
  have horiz (g : G) : (g, (1 : A)) ∈ K := by
    have hg : g ∈ Subgroup.closure (S : Set G) := by rw [hs.2.2]; trivial
    induction hg using Subgroup.closure_induction with
    | mem s h => exact mem s h _
    | one => exact K.one_mem
    | mul x y _ _ hx hy =>
      simpa only [Prod.mk_mul_mk, one_mul] using K.mul_mem hx hy
    | inv x _ hx =>
      simpa only [Prod.inv_mk, inv_one] using K.inv_mem hx
  obtain ⟨s, h⟩ := hn
  apply top_unique
  rintro ⟨g, a⟩ _
  have vert : ((1 : G), a) ∈ K := by
    simpa using K.mul_mem (K.inv_mem (mem s h 1)) (mem s h a)
  simpa using K.mul_mem (horiz g) vert

/- 双射 e 只重排每一层的顶点。固定顶点 x 后，生成元的第二坐标
   通过 a ↦ e (a * x.2) * (e x.2)⁻¹ 重排。 -/
lemma layers_lap (S : Finset G) (e : A ≃ B) (f : V (G × B)) :
    let E := Equiv.prodCongr (Equiv.refl G) e
    lap (layers S A) (pull E f) = pull E (lap (layers S B) f) := by
  intro E
  ext x
  change (lap (layers S A) (pull E f)) x = (lap (layers S B) f) (E x)
  simp only [lap, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_sub, Pi.sub_apply, sh_apply]
  let r := ((Equiv.mulRight x.2).trans e).trans (Equiv.mulRight (e x.2)).symm
  apply Finset.sum_equiv (Equiv.prodCongr (Equiv.refl G) r)
  · intro i
    simp [layers_mem]
  · rintro ⟨g, a⟩ _
    change f (E x) - f (E ((g,a) * x)) = f (E x) - f ((g, r a) * E x)
    have hr : r a * e x.2 = e (a * x.2) :=
      (Equiv.mulRight (e x.2)).apply_symm_apply (e (a * x.2))
    change f (E x) - f (g * x.1, e (a * x.2)) = f (E x) - f (g * x.1, r a * e x.2)
    rw [hr]

lemma layers_subset (S : Finset G) (e : A ≃ B) :
    lapSpectrum (layers S B) ⊆ lapSpectrum (layers S A) := by
  intro t ht ε hε
  obtain ⟨f, hf⟩ := ht ε hε
  let E := Equiv.prodCongr (Equiv.refl G) e
  refine ⟨pull E f, ?_⟩
  have he : lap (layers S A) (pull E f) - t • pull E f =
      pull E (lap (layers S B) f - t • f) := by
    rw [show lap (layers S A) (pull E f) = pull E (lap (layers S B) f) from layers_lap S e f]
    rfl
  rw [he, pull_norm, pull_norm]
  exact hf

lemma products (G : Type) [Group G] [Infinite G] [Group.FG G]
    (h : Fintype.card A = Fintype.card B) : CanMatch (G × A) (G × B) := by
  obtain ⟨S, hs, hn⟩ := generators G
  let e := Fintype.equivOfCardEq h
  exact ⟨layers S A, layers S B, layers_generate A hs hn, layers_generate B hs hn,
    Set.Subset.antisymm (layers_subset S e.symm) (layers_subset S e)⟩

end CayleyProof

open CayleyProof

theorem OMA.solution : type_of% @OMA.S_mo_181767_c2.main := by
  refine ⟨?_, ⟨inferInstance, inferInstance, inferInstance, inferInstance, obstruction⟩, ?_⟩
  · intro G H _ _ _ _ S T hs ht he
    rw [criterion hs, criterion ht, expansion S, expansion T, he]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · intro G A B _ _ _ _ _ _ _ h
    exact products G h

