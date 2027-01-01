import OMAStatements.S_mo_53542_c2

open OMA.S_mo_53542_c2

namespace CutCover

variable {ι : Type} [DecidableEq ι]

/- 坐标方向的斜率与基点无关。 -/
def LinearTest (f : Form ι) : Prop :=
  ∀ i, ∃ a : ℝ, ∀ x t, f (shift x i t) = f x + t * a

lemma LinearTest.eval {f : Form ι} (hf : LinearTest f) (i : ι) (x : ι → ℝ) (t : ℝ) :
    f (shift x i t) = f x + t * slope i f := by
  obtain ⟨a, ha⟩ := hf i
  rw [OMA.S_mo_53542_c2.slope, ha, ha]
  ring

lemma linConst (c : ℝ) : LinearTest (ι := ι) (fun _ => c) :=
  fun _ => ⟨0, by intros; simp⟩

lemma linVar (j : ι) : LinearTest (fun x => x j) := by
  intro i
  refine ⟨if j = i then 1 else 0, ?_⟩
  intros
  by_cases h : j = i <;> simp [shift, h]

variable {f g : Form ι}

lemma LinearTest.sub (hf : LinearTest f) (hg : LinearTest g) :
    LinearTest (fun x => f x - g x) := by
  intro i
  refine ⟨slope i f - slope i g, fun x t => ?_⟩
  dsimp only
  rw [hf.eval, hg.eval]
  ring

lemma LinearTest.neg (hf : LinearTest f) : LinearTest (fun x => -f x) := by
  simpa using (linConst 0).sub hf

lemma LinearTest.div (hf : LinearTest f) (c : ℝ) : LinearTest (fun x => f x / c) := by
  intro i
  refine ⟨slope i f / c, fun x t => ?_⟩
  dsimp only
  rw [hf.eval]
  ring

lemma LinearTest.add (hf : LinearTest f) (hg : LinearTest g) :
    LinearTest (fun x => f x + g x) := by
  simpa using hf.sub hg.neg

lemma linSum {α : Type} (s : Finset α) (F : α → Form ι) (h : ∀ a, LinearTest (F a)) :
    LinearTest (fun x => ∑ a ∈ s, F a x) := by
  intro i
  refine ⟨∑ a ∈ s, slope i (F a), fun x t => ?_⟩
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => (h a).eval i x t

lemma LinearTest.compShift (hf : LinearTest f) (hg : LinearTest g) (i : ι) :
    LinearTest (fun x => f (shift x i (g x))) := by
  intro j
  refine ⟨slope j f + slope j g * slope i f, fun x t => ?_⟩
  dsimp only
  rw [hf.eval i, hf.eval i, hf.eval j, hg.eval]
  ring

lemma linSamples (i : ι) {L : List (Form ι)} (h : ∀ f ∈ L, LinearTest f) :
    ∀ g ∈ samples i L, LinearTest g := by
  have hr : ∀ g ∈ roots i L, LinearTest g := by
    intro g hg
    simp only [roots, List.mem_cons, List.mem_map] at hg
    rcases hg with rfl | ⟨f, hf, rfl⟩
    · exact linConst 0
    · exact (h f hf).neg.div _
  intro g hg
  simp only [samples, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map] at hg
  obtain ⟨r, hmem, (rfl | rfl | rfl) | ⟨s, hs, rfl⟩⟩ := hg
  · exact hr _ hmem
  · exact (hr _ hmem).sub (linConst 1)
  · exact (hr _ hmem).add (linConst 1)
  · exact ((hr _ hmem).add (hr _ hs)).div 2

/- 选取与 t 相对于所有零点的位置完全相同的代表。 -/
lemma sample (i : ι) (L : List (Form ι)) (x : ι → ℝ) (t : ℝ) :
    ∃ g ∈ samples i L, ∀ r ∈ roots i L,
      (g x ≤ r x ↔ t ≤ r x) ∧ (r x ≤ g x ↔ r x ≤ t) := by
  classical
  let R := (roots i L).toFinset
  have mem (r : Form ι) : r ∈ R ↔ r ∈ roots i L := List.mem_toFinset
  have ne : R.Nonempty := ⟨fun _ => 0, (mem _).mpr (by simp [roots])⟩
  simp only [samples, List.mem_flatMap, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map]
  by_cases he : ∃ r ∈ R, r x = t
  · obtain ⟨r, hr, rfl⟩ := he
    exact ⟨r, ⟨r, (mem _).mp hr, .inl (.inl rfl)⟩, by simp⟩
  let A := R.filter fun r => r x < t
  let B := R.filter fun r => t < r x
  have splitR (r : Form ι) (hr : r ∈ roots i L) : r ∈ A ∨ r ∈ B := by
    have hm := (mem r).mpr hr
    have hn : r x ≠ t := fun e => he ⟨r, hm, e⟩
    simpa [A, B, hm] using lt_or_gt_of_ne hn
  by_cases ha : A.Nonempty
  · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image A (fun r => r x) ha
    obtain ⟨ma, la⟩ := Finset.mem_filter.mp ha
    by_cases hb : B.Nonempty
    · obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image B (fun r => r x) hb
      obtain ⟨mb, lb⟩ := Finset.mem_filter.mp hb
      refine ⟨fun y => (a y + b y) / 2, ⟨a, (mem _).mp ma,
        .inr ⟨b, (mem _).mp mb, rfl⟩⟩, ?_⟩
      intro r hr
      rcases splitR r hr with h | h
      · have := hmax r h
        constructor <;> constructor <;> intro <;> linarith
      · have := hmin r h
        constructor <;> constructor <;> intro <;> linarith
    · refine ⟨fun y => a y + 1, ⟨a, (mem _).mp ma, .inl (.inr (.inr rfl))⟩, ?_⟩
      intro r hr
      have := hmax r ((splitR r hr).resolve_right fun h => hb ⟨r, h⟩)
      constructor <;> constructor <;> intro <;> linarith
  · obtain ⟨r, hr⟩ := ne
    have hb : B.Nonempty := ⟨r, (splitR r ((mem _).mp hr)).resolve_left fun h => ha ⟨r, h⟩⟩
    obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image B (fun r => r x) hb
    obtain ⟨mb, lb⟩ := Finset.mem_filter.mp hb
    refine ⟨fun y => b y - 1, ⟨b, (mem _).mp mb, .inl (.inr (.inl rfl))⟩, ?_⟩
    intro s hs
    have := hmin s ((splitR s hs).resolve_left fun h => ha ⟨s, h⟩)
    constructor <;> constructor <;> intro <;> linarith

def Valid (T : Test ι) : Prop :=
  (∀ f ∈ T.1, LinearTest f) ∧
  ∀ x y, (∀ f ∈ T.1, f x ≤ 0 ↔ f y ≤ 0) → (T.2 x ↔ T.2 y)

lemma Valid.negate {T : Test ι} (h : Valid T) : Valid (negate T) :=
  ⟨h.1, fun x y hs => not_congr (h.2 x y hs)⟩

lemma Valid.project {T : Test ι} (h : Valid T) (i : ι) : Valid (project i T) := by
  constructor
  · intro f hf
    simp only [OMA.S_mo_53542_c2.project, List.mem_flatMap, List.mem_map] at hf
    obtain ⟨g, hg, a, ha, rfl⟩ := hf
    exact (h.1 a ha).compShift (linSamples i h.1 g hg) i
  · intro x y hs
    apply exists_congr
    intro g
    apply and_congr_right
    intro hg
    apply h.2
    intro f hf
    exact hs (fun z => f (shift z i (g z)))
      (List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨f, hf, rfl⟩⟩)

lemma project_iff {T : Test ι} (h : Valid T) (i : ι) (x : ι → ℝ) :
    (project i T).2 x ↔ ∃ t, T.2 (shift x i t) := by
  constructor
  · rintro ⟨g, _, hg⟩
    exact ⟨g x, hg⟩
  rintro ⟨t, ht⟩
  obtain ⟨g, hg, hs⟩ := sample i T.1 x t
  refine ⟨g, hg, (h.2 _ _ ?_).mpr ht⟩
  intro f hf
  have lin := h.1 f hf
  rw [lin.eval, lin.eval]
  by_cases hz : slope i f = 0
  · simp [hz]
  let r : Form ι := fun y => -f y / slope i f
  obtain ⟨hl, hr⟩ := hs r (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨f, hf, rfl⟩)))
  have eq (u : ℝ) : f x + u * slope i f = (u - r x) * slope i f := by
    dsimp [r]
    rw [sub_mul, div_mul_cancel₀ _ hz]
    ring
  rw [eq, eq, mul_nonpos_iff, mul_nonpos_iff, sub_nonneg, sub_nonpos, sub_nonneg,
    sub_nonpos, hl, hr]

lemma Valid.elim {T : Test ι} (h : Valid T) (l : List ι) : Valid (elim l T) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.project i

lemma elim_iff {T : Test ι} (h : Valid T) (l : List ι) (x : ι → ℝ) :
    (elim l T).2 x ↔ ∃ y, (∀ j, j ∉ l → y j = x j) ∧ T.2 y := by
  induction l generalizing x with
  | nil =>
    constructor
    · exact fun hx => ⟨x, fun _ _ => rfl, hx⟩
    · rintro ⟨y, hy, ht⟩
      have : y = x := funext fun j => hy j (by simp)
      subst y
      exact ht
  | cons i l ih =>
    rw [elim, project_iff (h.elim l)]
    simp only [ih]
    constructor
    · rintro ⟨t, y, hy, ht⟩
      refine ⟨y, ?_, ht⟩
      intro j hj
      simp only [List.mem_cons, not_or] at hj
      rw [hy j hj.2]
      simp [shift, hj.1]
    · rintro ⟨y, hy, ht⟩
      refine ⟨y i - x i, y, ?_, ht⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        simp [shift]
      · simp [shift, hji, hy j (by simp [hji, hj])]

variable {n k : ℕ} {ε : ℝ}

lemma linRect (r : Rect n k) : LinearTest (rectSum r) := by
  unfold rectSum block
  apply linSum r.2.1 (fun i x => ∑ j ∈ r.2.2, (x (none, i, j) - x (some r.1, i, j)))
  intro i
  apply linSum r.2.2 (fun j x => x (none, i, j) - x (some r.1, i, j))
  exact fun _ => (linVar _).sub (linVar _)

lemma memEnum {α : Type} [Fintype α] (a : α) : a ∈ enum α := by simp [enum]

lemma initial_valid (n k : ℕ) (ε : ℝ) : Valid (initial n k ε) := by
  constructor
  · intro f hf
    simp only [initial, List.mem_append, List.mem_flatMap, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with ⟨v, _, rfl | rfl⟩ | ⟨r, _, rfl | rfl⟩
    · exact (linVar _).neg
    · exact (linVar _).sub (linConst 1)
    · exact (linRect r).sub (linConst ε)
    · exact (linRect r).neg.sub (linConst ε)
  intro x y h
  have low (v : Var n k) : 0 ≤ x v ↔ 0 ≤ y v := by
    simpa only [neg_nonpos] using h (fun z => -z v)
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨v, memEnum v, by simp⟩)))
  have high (v : Var n k) : x v ≤ 1 ↔ y v ≤ 1 := by
    simpa only [sub_nonpos] using h (fun z => z v - 1)
      (List.mem_append.mpr (.inl (List.mem_flatMap.mpr ⟨v, memEnum v, by simp⟩)))
  have rect (r : Rect n k) : |rectSum r x| ≤ ε ↔ |rectSum r y| ≤ ε := by
    have hp := h (fun z => rectSum r z - ε)
      (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨r, memEnum r, by simp⟩)))
    have hm := h (fun z => -rectSum r z - ε)
      (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨r, memEnum r, by simp⟩)))
    simp only [sub_nonpos] at hp hm
    rw [abs_le, abs_le, ← neg_le_neg_iff (b := -ε) (a := rectSum r x),
      ← neg_le_neg_iff (b := -ε) (a := rectSum r y), neg_neg, hp, hm]
  change ((∀ b i j, 0 ≤ block x (some b) i j) ∧
      (cube (block x none) → ∃ b, closeCut ε (block x none) (block x (some b)))) ↔ _
  apply and_congr
  · exact forall_congr' fun b => forall_congr' fun i => forall_congr' fun j => low (some b, i, j)
  apply imp_congr
  · exact forall_congr' fun i => forall_congr' fun j =>
      and_congr (low (none, i, j)) (high (none, i, j))
  exact exists_congr fun b => forall_congr' fun I => forall_congr' fun J => rect (b, I, J)


def tupleNet (ε : ℝ) (C : Fin k → Mat n) : Prop :=
  (∀ b i j, 0 ≤ C b i j) ∧ ∀ A, cube A → ∃ b, closeCut ε A (C b)

def pack (A : Mat n) (C : Fin k → Mat n) : Var n k → ℝ
  | (none, i, j) => A i j
  | (some b, i, j) => C b i j

lemma inputs (x : Var n k → ℝ) :
    ¬ (elim ((enum (Var n k)).filter fun v => v.1.isNone)
        (negate (initial n k ε))).2 x ↔ tupleNet ε (fun b => block x (some b)) := by
  classical
  rw [elim_iff (initial_valid n k ε).negate]
  constructor
  · intro h
    have all (A : Mat n) : (initial n k ε).2 (pack A (fun b => block x (some b))) := by
      by_contra ha
      refine h ⟨pack A (fun b => block x (some b)), ?_, ha⟩
      rintro ⟨_ | b, i, j⟩ hv
      · simp [memEnum] at hv
      · rfl
    exact ⟨(all 0).1, fun A ha => (all A).2 ha⟩
  · rintro ⟨hC, hc⟩ ⟨y, hy, hbad⟩
    have eq (b : Fin k) : block y (some b) = block x (some b) := by
      funext i j
      exact hy (some b, i, j) (by simp)
    apply hbad
    constructor
    · intro b
      rw [eq]
      exact hC b
    · intro ha
      obtain ⟨b, hb⟩ := hc (block y none) ha
      exact ⟨b, by rw [eq]; exact hb⟩

lemma passes_iff : passes n k ε ↔ ∃ C : Fin k → Mat n, tupleNet ε C := by
  unfold passes
  dsimp only
  rw [elim_iff (((initial_valid n k ε).negate.elim _).negate)]
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨_, (inputs x).mp hx⟩
  · rintro ⟨C, hC⟩
    refine ⟨pack 0 C, ?_, (inputs (pack 0 C)).mpr hC⟩
    rintro ⟨_ | b, i, j⟩ hv
    · rfl
    · simp [memEnum] at hv

lemma net_of_passes (h : passes n k ε) :
    ∃ S : Finset (Mat n), net ε S ∧ S.card ≤ k := by
  classical
  obtain ⟨C, hn, hc⟩ := passes_iff.mp h
  refine ⟨Finset.univ.image C, ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp)⟩
  · intro B hB
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    exact hn b
  · intro A ha
    obtain ⟨b, hb⟩ := hc A ha
    exact ⟨C b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, hb⟩

lemma passes_of_net {S : Finset (Mat n)} (h : net ε S) : passes n S.card ε := by
  let e := Fintype.equivFinOfCardEq (α := ↥S) (n := S.card) (by simp)
  refine passes_iff.mpr ⟨fun b => ↑(e.symm b), fun b => h.1 _ (e.symm b).property, ?_⟩
  intro A ha
  obtain ⟨B, hb, hc⟩ := h.2 A ha
  exact ⟨e ⟨B, hb⟩, by simpa using hc⟩


/- 每个网格有 q^(n²) 个点。单元矩形检测每一个坐标。 -/
abbrev Grid (n q : ℕ) := Fin n → Fin n → Fin q

lemma card_grid (n q : ℕ) : Fintype.card (Grid n q) = q ^ (n^2) := by
  simp [Grid, pow_two, pow_mul]

lemma lower_bound (hε : 0 < ε) {S : Finset (Mat n)} (hS : net ε S) :
    ⌈1 / (2 * ε)⌉₊ ^ (n^2) ≤ S.card := by
  classical
  let q := ⌈1 / (2 * ε)⌉₊
  have hp : 0 < 1 / (2 * ε) := by positivity
  have hq : 0 < q := Nat.ceil_pos.mpr hp
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq2 : (q : ℝ) < 1 / (2 * ε) + 1 := Nat.ceil_lt_add_one hp.le
  obtain ⟨d, hd1, hd2⟩ := exists_between (show (q : ℝ) - 1 < 1 / (2 * ε) by linarith)
  have hd : 0 < d := by linarith
  have hsep : d * (2 * ε) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * ε)).mp hd2
  let P : Grid n q → Mat n := fun z i j => (z i j).val / d
  have pc (z : Grid n q) : cube (P z) := by
    intro i j
    have hz : ((z i j).val : ℝ) + 1 ≤ q := by exact_mod_cast (z i j).isLt
    dsimp [P]
    exact ⟨by positivity, (div_le_iff₀ hd).mpr (by linarith)⟩
  have hit (z : Grid n q) : ∃ B : ↥S, closeCut ε (P z) B := by
    obtain ⟨B, hb, hc⟩ := hS.2 _ (pc z)
    exact ⟨⟨B, hb⟩, hc⟩
  choose F hF using hit
  have sep (z w : Grid n q) (e : F z = F w) (i j : Fin n) :
      (z i j).val ≤ (w i j).val := by
    have a := hF z {i} {j}
    have b := hF w {i} {j}
    rw [e] at a
    simp only [Finset.sum_singleton, P, abs_le] at a b
    have ht : ((z i j).val : ℝ) / d - (w i j).val / d ≤ 2 * ε := by linarith
    rw [← sub_div, div_le_iff₀ hd] at ht
    by_contra! hh
    have hh' : ((w i j).val : ℝ) + 1 ≤ (z i j).val := by exact_mod_cast hh
    linarith
  have hi : Function.Injective F := by
    intro z w e
    funext i j
    exact Fin.ext (le_antisymm (sep z w e i j) (sep w z e.symm i j))
  simpa only [card_grid, Fintype.card_coe] using Fintype.card_le_of_injective F hi

/- 将 [0,1] 划为 q 段，取每段中点，右端点 1 归入末段。 -/
lemma rounding {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
    ∃ r : Fin q, |a - ((r.val : ℝ) + 1/2) / q| ≤ 1 / (2 * (q : ℝ)) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hex : ∃ r : Fin q, (r.val : ℝ) ≤ a * q ∧ a * q ≤ (r.val : ℝ) + 1 := by
    by_cases h : ⌊a * q⌋₊ < q
    · exact ⟨⟨_, h⟩, Nat.floor_le (mul_nonneg ha.1 hqr.le), (Nat.lt_floor_add_one _).le⟩
    · have he : ((q - 1 : ℕ) : ℝ) + 1 = q := by
        exact_mod_cast Nat.sub_add_cancel hq
      have hl : (q : ℝ) ≤ ⌊a * q⌋₊ := by exact_mod_cast le_of_not_gt h
      have hf := Nat.floor_le (mul_nonneg ha.1 hqr.le)
      refine ⟨⟨q - 1, by omega⟩, ?_, ?_⟩
      · dsimp only
        linarith
      · dsimp only
        rw [he]
        exact mul_le_of_le_one_left hqr.le ha.2
  obtain ⟨r, hlo, hhi⟩ := hex
  refine ⟨r, abs_le.mpr ⟨?_, ?_⟩⟩ <;> field_simp <;> linarith

lemma close_of_grid {q : ℕ} (hq : 0 < q) (hε : 0 < ε)
    (hb : (n : ℝ)^2 / (2 * ε) ≤ q) {A B : Mat n}
    (h : ∀ i j, |A i j - B i j| ≤ 1 / (2 * (q : ℝ))) : closeCut ε A B := by
  intro I J
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hi : (I.card : ℝ) ≤ n := by exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)
  have hj : (J.card : ℝ) ≤ n := by exact_mod_cast (show J.card ≤ n by simpa using Finset.card_le_univ J)
  calc
    _ ≤ ∑ i ∈ I, |∑ j ∈ J, (A i j - B i j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, 1 / (2 * (q : ℝ)) := by
      refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun j _ => h i j
    _ = (I.card : ℝ) * J.card * (1 / (2 * (q : ℝ))) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (n : ℝ)^2 * (1 / (2 * (q : ℝ))) := by
      rw [sq]
      gcongr
    _ ≤ ε := by
      rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hb
      linarith

lemma upper_bound (n : ℕ) (hε : 0 < ε) :
    ∃ S : Finset (Mat n), net ε S ∧ S.card ≤ upper n ε := by
  classical
  let q := max 1 ⌈(n : ℝ)^2 / (2 * ε)⌉₊
  have hq : 0 < q := Nat.succ_le_iff.mp (le_max_left 1 _)
  have hb : (n : ℝ)^2 / (2 * ε) ≤ q :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  let P : Grid n q → Mat n := fun z i j => (((z i j).val : ℝ) + 1/2) / q
  refine ⟨Finset.univ.image P, ⟨?_, ?_⟩, Finset.card_image_le.trans ?_⟩
  · intro B hB i j
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hB
    dsimp [P]
    positivity
  · intro A ha
    choose z hz using fun i j => rounding hq (ha i j)
    exact ⟨P z, Finset.mem_image.mpr ⟨z, Finset.mem_univ _, rfl⟩, close_of_grid hq hε hb hz⟩
  · rw [Finset.card_univ, card_grid]
    exact le_rfl


lemma result (n : ℕ) (ε : ℝ) (hε : 0 < ε) :
    IsLeast {m : ℕ | ∃ S : Finset (Mat n), net ε S ∧ S.card = m} (answer n ε) ∧
    ⌈1 / (2 * ε)⌉₊ ^ (n^2) ≤ answer n ε ∧ answer n ε ≤ upper n ε := by
  classical
  let K : Set ℕ := ↑((Finset.range (upper n ε + 1)).filter fun k => passes n k ε)
  have mem (k : ℕ) : k ∈ K ↔ k ≤ upper n ε ∧ passes n k ε := by
    simp [K]
  obtain ⟨U, hu, hcard⟩ := upper_bound n hε
  have ne : K.Nonempty := ⟨U.card, (mem _).mpr ⟨hcard, passes_of_net hu⟩⟩
  have hm : answer n ε ∈ K := Nat.sInf_mem ne
  obtain ⟨ub, pass⟩ := (mem _).mp hm
  have minimal (S : Finset (Mat n)) (hS : net ε S) : answer n ε ≤ S.card := by
    by_cases hs : S.card ≤ upper n ε
    · exact Nat.sInf_le ((mem _).mpr ⟨hs, passes_of_net hS⟩)
    · exact ub.trans (le_of_not_ge hs)
  obtain ⟨S, hS, hs⟩ := net_of_passes pass
  refine ⟨⟨⟨S, hS, le_antisymm hs (minimal S hS)⟩, ?_⟩, (lower_bound hε hS).trans hs, ub⟩
  rintro m ⟨T, hT, rfl⟩
  exact minimal T hT

end CutCover

theorem OMA.solution : type_of% @OMA.S_mo_53542_c2.main := CutCover.result

