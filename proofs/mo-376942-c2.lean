import OMAStatements.S_mo_376942_c2

open Filter Topology Set OMA.S_mo_376942_c2

namespace UltraParam
noncomputable section

def cap (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

lemma bounds {a : ℕ → ℝ} (h : Params a) (i : ℕ) : a i ≤ cap i := by
  unfold cap
  induction i with
  | zero => simpa using h.2.1
  | succ i ih =>
    rw [Nat.cast_succ, le_div_iff₀ (by positivity)]
    have H := (le_div_iff₀ (by positivity : (0:ℝ) < i + 1)).mp ih
    have hi := h.2.2 i
    have hp := h.1 (i+1)
    have ht : 0 < 1 - a (i+1) :=
      pos_of_mul_pos_right (hp.trans_le hi) (h.1 i).le
    nlinarith only [mul_le_mul_of_nonneg_right H ht.le,
      mul_le_mul_of_nonneg_right hi (by positivity : (0:ℝ) ≤ i + 1)]

lemma forward {a : ℕ → ℝ} (ha : Params a) : Ultra (produce a) := by
  have H (i : ℕ) : 0 < produce a i := (ha.1 _).trans_le (ha.2.2 i)
  have L (i : ℕ) : 0 ≤ 1 - a i := by
    apply sub_nonneg.mpr
    exact (bounds ha i).trans ((div_le_iff₀ (by positivity : (0:ℝ) < i + 1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) i]))
  have aux (n i : ℕ) : 0 < D (produce a) i n ∧
      (1 - a i) * D (produce a) (i+1) n < D (produce a) i (n+1) := by
    induction n generalizing i with
    | zero => simp [D, ha.1 i]
    | succ n ih =>
      refine ⟨(mul_nonneg (L i) (ih (i+1)).1.le).trans_lt (ih i).2, ?_⟩
      rw [D]
      have hh := mul_lt_mul_of_pos_left (ih (i+1)).2 (ha.1 i)
      unfold produce at *
      linarith only [hh]
  refine ⟨H, fun n => (aux n 0).1, fun i n => ?_⟩
  have hs := mul_le_mul_of_nonneg_right (ha.2.2 i) (aux (n+1) (i+2)).1.le
  have ht := mul_lt_mul_of_pos_left (aux n (i+2)).2 (ha.1 (i+1))
  unfold produce at *
  linarith only [hs, ht]

variable {y : ℕ → ℝ}

lemma minors (h : Ultra y) (n i : ℕ) : 0 < D y i n := by
  induction n generalizing i with
  | zero => simp [D]
  | succ n ih =>
    match i with
    | 0 => exact h.2.1 _
    | 1 =>
      have hh := h.2.1 (n+2)
      rw [D] at hh
      linarith only [hh, mul_pos (h.1 0) (ih 2)]
    | i+2 =>
      exact pos_of_mul_pos_right ((mul_pos (h.1 _) (ih _)).trans (h.2.2 i n)) (h.1 i).le

def b (y : ℕ → ℝ) (i n : ℕ) := y i * D y (i+2) n / D y (i+1) (n+1)

lemma bp (h : Ultra y) (i n : ℕ) : 0 < b y i n :=
  div_pos (mul_pos (h.1 i) (minors h _ _)) (minors h _ _)

lemma bl (h : Ultra y) (i n : ℕ) : b y i n < 1 := by
  rw [b, div_lt_iff₀ (minors h _ _), one_mul]
  have hh := minors h (n+2) i
  rw [D] at hh
  exact sub_pos.mp hh

lemma recB (h : Ultra y) (i n : ℕ) :
    b y i (n+1) * (1 - b y (i+1) n) = y i := by
  unfold b
  have h1 := (minors h (n+2) (i+1)).ne'
  have h2 := (minors h (n+1) (i+2)).ne'
  field_simp
  have hd : D y (i+1) (n+2) = D y (i+2) (n+1) - y (i+1) * D y (i+3) n := by rw [D]
  rw [hd]

lemma monoB (h : Ultra y) (i : ℕ) : Monotone (b y i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing i with
  | zero =>
    have hh := recB h i 0
    have hz : b y i 0 = y i := by simp [b, D]
    linarith only [hz, hh, mul_pos (bp h i 1) (bp h (i+1) 0)]
  | succ n ih =>
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (bl h (i+1) (n+1)))
    rw [recB h i (n+1), ← recB h i n]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (ih (i+1)) 1) (bp h _ _).le

lemma onto (h : Ultra y) : ∃ a, Params a ∧ produce a = y := by
  let a := fun i => ⨆ n, b y i n
  have lim (i) : Tendsto (b y i) atTop (𝓝 (a i)) :=
    tendsto_atTop_ciSup (monoB h i) ⟨1, forall_mem_range.mpr fun n => (bl h i n).le⟩
  have eq : produce a = y := by
    funext i
    have hl := ((lim i).comp (tendsto_add_atTop_nat 1)).mul
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub (lim (i+1)))
    exact tendsto_nhds_unique hl ((tendsto_const_nhds (x := y i)).congr (
      fun n => (recB h i n).symm))
  refine ⟨a, ⟨fun i => (bp h i 0).trans_le (ge_of_tendsto (lim i)
    (Eventually.of_forall fun n => monoB h i (Nat.zero_le n))),
    le_of_tendsto (lim 0) (Eventually.of_forall fun n => (bl h 0 n).le), ?_⟩, eq⟩
  intro i
  change a (i+1) ≤ produce a i
  rw [eq]
  exact le_of_tendsto (lim (i+1)) (Eventually.of_forall fun n =>
    ((div_lt_iff₀ (minors h (n+1) (i+2))).mpr (h.2.2 i n)).le)

abbrev Box := ↥(Icc (0 : ℕ → ℝ) cap)

lemma half (a : Box) {i : ℕ} (hi : 1 ≤ i) : a.val i ≤ 1/2 := by
  apply (a.property.2 i).trans
  unfold cap
  apply one_div_le_one_div_of_le (by norm_num)
  have : (1 : ℝ) ≤ i := by exact_mod_cast hi
  linarith

lemma ordered (a c : Box) (he : produce a.val = produce c.val) (i : ℕ) (hi : 1 ≤ i) :
    a.val i ≤ c.val i := by
  by_contra! ht
  have grow (n : ℕ) : a.val i - c.val i ≤ a.val (n+i) - c.val (n+i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_add]
      apply ih.trans
      let j := n+i
      have hpos : 0 < a.val j - c.val j := (sub_pos.mpr ht).trans_le ih
      have hja : 0 < a.val j := (c.property.1 j : (0:ℝ) ≤ c.val j).trans_lt (sub_pos.mp hpos)
      have hj : a.val j ≤ 1 - c.val (j+1) := by
        linarith only [half a (i := j) (by unfold j; omega), half c (i := j+1) (by omega)]
      have hh := congrFun he j
      unfold produce at hh
      change a.val j - c.val j ≤ a.val (j+1) - c.val (j+1)
      apply le_of_mul_le_mul_left _ hja
      linarith only [hh, mul_le_mul_of_nonneg_right hj hpos.le]
  have hl : Tendsto (fun n : ℕ => cap (n+i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat i)
  have hle : a.val i - c.val i ≤ 0 := ge_of_tendsto hl (Eventually.of_forall fun n =>
    (grow n).trans ((sub_le_self _ (c.property.1 _)).trans (a.property.2 _)))
  exact (sub_pos.mpr ht).not_ge hle

def F (x : Box) := produce x.val

lemma inj : Function.Injective F := by
  intro a c he
  have eq (i) (hi : 1 ≤ i) := le_antisymm (ordered a c he i hi) (ordered c a he.symm i hi)
  apply Subtype.ext
  funext i
  cases i with
  | succ n => exact eq _ (by omega)
  | zero =>
    have hh : produce a.val 0 = produce c.val 0 := congrFun he 0
    unfold produce at hh
    rw [eq 1 le_rfl] at hh
    exact mul_right_cancel₀ (by linarith [half c (i := 1) le_rfl] : 1 - c.val 1 ≠ 0) hh

def incl (a : {a // Params a}) : Box :=
  ⟨a.val, fun i => (a.property.1 i).le, bounds a.property⟩

def f (a : {a // Params a}) : {y // Ultra y} := ⟨produce a.val, forward a.property⟩

lemma bij : Function.Bijective f := by
  constructor
  · intro a c h
    have he : F (incl a) = F (incl c) := congrArg Subtype.val h
    exact Subtype.ext (congrArg (fun x : Box => x.val) (inj he))
  · intro y
    obtain ⟨a, ha, he⟩ := onto y.property
    exact ⟨⟨a, ha⟩, Subtype.ext he⟩

lemma emb : IsEmbedding f := by
  let : CompactSpace Box := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : Continuous F := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_subtype_val).mul
      (continuous_const.sub ((continuous_apply (i+1)).comp continuous_subtype_val))
  have hi : IsEmbedding incl := by
    apply IsEmbedding.of_comp (g := fun x : Box => x.val) (by unfold incl; fun_prop)
      continuous_subtype_val
    exact IsEmbedding.subtypeVal
  apply IsEmbedding.of_comp (g := fun x : {y // Ultra y} => x.val)
    (Continuous.subtype_mk (hc.comp (show Continuous incl by unfold incl; fun_prop)) _) continuous_subtype_val
  exact (hc.isClosedEmbedding inj).isEmbedding.comp hi

lemma examples (c : ℝ) (h : 1 ≤ c) : Params (family c) := by
  have hc : 0 < c := by linarith
  unfold family
  refine ⟨fun i => by positivity, by simp, fun i => ?_⟩
  simp only [Nat.cast_add, Nat.cast_one]
  field_simp
  linarith

lemma noncompact : ¬ CompactSpace {a // Params a} := by
  intro h
  let g := fun a : {a // Params a} => a.val 0
  have cg : Continuous g := (continuous_apply 0).comp continuous_subtype_val
  have hn : (univ : Set {a // Params a}).Nonempty :=
    ⟨⟨_, examples 1 le_rfl⟩, mem_univ _⟩
  obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMinOn hn cg.continuousOn
  have hp := a.property.1 0
  have hs : Params (fun i => a.val i / 2) := by
    refine ⟨fun i => half_pos (a.property.1 i), by linarith [a.property.2.1], fun i => ?_⟩
    nlinarith only [a.property.2.2 i, mul_pos (a.property.1 i) (a.property.1 (i+1))]
  have hm : a.val 0 ≤ a.val 0 / 2 := ha (mem_univ (⟨_, hs⟩ : {a // Params a}))
  linarith

end
end UltraParam

open UltraParam

theorem OMA.solution : type_of% @OMA.S_mo_376942_c2.main := by
  let e := Equiv.ofBijective f bij
  have hc : Continuous e.symm := by
    apply emb.continuous_iff.mpr
    have he : f ∘ e.symm = id := funext fun x => e.apply_symm_apply x
    rw [he]
    exact continuous_id
  let E : {a // Params a} ≃ₜ {y // Ultra y} := ⟨e, emb.continuous, hc⟩
  refine ⟨fun c h => forward (examples c h), ?_, E, fun _ => rfl⟩
  intro h
  exact noncompact (E.symm.compactSpace)
