import OMAStatements.S_mo_198280_c2

/-!
Proof sketch. Write `T_s` for the standard tableaux on a cell set `s`, `P = μ ∪ λ`.

* Ranks. For an injective `v` from a finite type to a linear order, `x ↦ #{y | v y < v x}` is a
  bijection onto `0, …, n-1` that is strictly monotone in `v` (`rank_*`, `ofRank`). So the
  row-reading (lexicographic rank, `lexSYT`) and column-reading (`colexSYT`) fillings are
  standard tableaux on any finite cell set, every `T_s` is nonempty, and `flatten q` is the label
  function of a tableau `Phi q ∈ T_λ`. Conversely every tableau satisfies
  `t c = #{d | t d < t c}` (`labels_eq_rank`), so `flatten q = t` means the entries of `q` below
  the first row are in the same relative order as those of `t`.
* Trivial case. If every two cells of `λ` share a row or a column (`λ` a single row or column),
  each label is forced (`t c = #{d | d precedes c}`), so `|T_λ| = 1`, every `q` flattens to the
  unique `t`, and both the flattening map and the kernel "`K t` = uniform on `T_P`" are uniform.
* Non-trivial case, `(1,0), (0,1) ∈ λ`. Let `t₁` be row reading and `t₂` column reading of `λ`,
  and `σ` the permutation of cells with `t₁ ∘ σ = t₂`. For `q` in the fibre of `t₁`, the filling
  `q ∘ τ` (keep row `0`, send the lower cell above `c` to the lower cell above `σ c`) is a
  standard tableau in the fibre of `t₂`: the only new inequalities are between row `0` and row `1`,
  and they hold because `t₁(0,j) ≤ j ≤ t₂(i,j)` (`lex_row0`, `le_label`: every label is at least
  `i + j`). This map is injective, and its image misses column reading of `P`, which puts a larger
  label in `(0,1)` than in `(2,0)`, while every `q ∘ τ` does the opposite. So the fibre of `t₁` is
  strictly smaller than that of `t₂` (`fibre_lt`), and the image of the uniform distribution is
  not uniform (`char_flatten`).
* Kernels. If `K t` is supported on the fibre of `t` and the mixture over uniform `t` is uniform,
  then for `q` in the fibre of `t₀` only the term `t₀` survives, so `K t₀ q = f_λ / f_P`, and
  summing over the fibre gives `|fibre(t₀)| · f_λ = f_P` for every `t₀` (`fibre_of_kernel`); so
  flattening is uniform, and `char_flatten` applies (`char_kernel`).
* Question 2 and arbitrary maps. Listing the cells of `(2,1)` and `(2,2,1)` turns the tableaux into
  bijections `Fin n → Fin n` (`card_SYT_map`), and a kernel `decide` counts `2` and `5`. A
  bijection `T_{(2,2,1)} ≃ T_{(2,1)} × H` would give `5 = 2 · |H|`, and a map with all fibres of
  probability `1/2` would give fibres of size `5/2`.

Prior work: none found; the post has no answers. Background: the hook-length formula and the
Novelli–Pak–Stoyanovskii bijection, cited by the asker.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA_mo_198280_c2_aux

open OMA.S_mo_198280_c2
open scoped ENNReal

section rank
variable {α β : Type*} [Fintype α] [LinearOrder β]

/-- The rank of `x` under `v`: the number of `y` with `v y < v x`. -/
def rank (v : α → β) (x : α) : ℕ := (Finset.univ.filter fun y => v y < v x).card

lemma rank_lt_rank (v : α → β) {x y : α} (h : v x < v y) : rank v x < rank v y := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_of_subset (fun z hz => ?_) |>.2 ⟨x, ?_, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.trans h
  · simp [h]
  · simp

lemma rank_lt_card (v : α → β) (x : α) : rank v x < Fintype.card α := by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_of_subset (Finset.subset_univ _) |>.2 ⟨x, Finset.mem_univ _, by simp⟩

lemma rank_lt_iff {v : α → β} (hv : Function.Injective v) {x y : α} :
    rank v x < rank v y ↔ v x < v y := by
  refine ⟨fun h => ?_, rank_lt_rank v⟩
  rcases lt_trichotomy (v x) (v y) with h1 | h1 | h1
  · exact h1
  · rw [hv h1] at h; exact absurd h (lt_irrefl _)
  · exact absurd (rank_lt_rank v h1) (not_lt.2 h.le)

lemma rank_injective {v : α → β} (hv : Function.Injective v) : Function.Injective (rank v) := by
  intro x y h
  rcases lt_trichotomy (v x) (v y) with h1 | h1 | h1
  · exact absurd h (rank_lt_rank v h1).ne
  · exact hv h1
  · exact absurd h (rank_lt_rank v h1).ne'

end rank

/-- The tableau whose labels are the ranks under an injective `v` increasing along rows and
columns. -/
def ofRank (s : Finset (ℕ × ℕ)) {β : Type} [LinearOrder β] (v : s → β)
    (hv : Function.Injective v)
    (hrel : ∀ c d : s, (c.1.1 = d.1.1 ∧ c.1.2 < d.1.2) ∨ (c.1.2 = d.1.2 ∧ c.1.1 < d.1.1) →
      v c < v d) : SYT s :=
  ⟨fun c => ⟨rank v c, by simpa using rank_lt_card v c⟩, by
    have hinj : Function.Injective
        (fun c : s => (⟨rank v c, by simpa using rank_lt_card v c⟩ : Fin s.card)) :=
      fun x y h => rank_injective hv (congrArg Fin.val h)
    exact hinj.bijective_of_nat_card_le (by simp),
   fun c d h => by
    show rank v c < rank v d
    exact rank_lt_rank v (hrel c d h)⟩

lemma ofRank_labels (s : Finset (ℕ × ℕ)) {β : Type} [LinearOrder β] (v : s → β) (hv) (hrel) :
    (ofRank s v hv hrel).labels = rank v := rfl

lemma labels_eq_rank {s : Finset (ℕ × ℕ)} (t : SYT s) (c : s) : t.labels c = rank t.1 c := by
  have hb := t.2.1
  unfold rank SYT.labels
  rw [← Fin.card_Iio (t.1 c)]
  symm
  apply Finset.card_bij (fun d _ => t.1 d)
  · intro d hd
    simpa using hd
  · intro d1 _ d2 _ h
    exact hb.1 h
  · intro k hk
    obtain ⟨d, rfl⟩ := hb.2 k
    exact ⟨d, by simpa using hk, rfl⟩

lemma labels_injective {s : Finset (ℕ × ℕ)} : Function.Injective (SYT.labels (s := s)) := by
  intro t t' h
  apply Subtype.ext
  funext c
  exact Fin.ext (congrFun h c)

lemma down_val {μ : ℕ} {la : YoungDiagram} (c : la.cells) :
    (down μ la c).1 = (c.1.1 + 1, c.1.2) := rfl

lemma down_injective {μ : ℕ} {la : YoungDiagram} : Function.Injective (down μ la) := by
  intro c d h
  have := congrArg Subtype.val h
  simp only [down_val, Prod.mk.injEq, add_left_inj] at this
  exact Subtype.ext (Prod.ext this.1 this.2)

/-- Kill the first row and flatten, as a tableau. -/
def Phi {μ : ℕ} {la : YoungDiagram} (q : SYT (pushRow μ la)) : SYT la.cells :=
  ofRank la.cells (fun c => q.1 (down μ la c)) (q.2.1.1.comp down_injective) (fun c d h => by
    apply q.2.2
    simp only [down_val]
    omega)

lemma Phi_labels {μ : ℕ} {la : YoungDiagram} (q : SYT (pushRow μ la)) :
    (Phi q).labels = flatten q := rfl

lemma flatten_eq_iff {μ : ℕ} {la : YoungDiagram} (q : SYT (pushRow μ la)) (t : SYT la.cells) :
    flatten q = t.labels ↔ Phi q = t := by
  rw [← Phi_labels]
  exact labels_injective.eq_iff

lemma flatten_lt_iff {μ : ℕ} {la : YoungDiagram} {q : SYT (pushRow μ la)} {t : SYT la.cells}
    (h : flatten q = t.labels) (c d : la.cells) :
    q.1 (down μ la c) < q.1 (down μ la d) ↔ t.1 c < t.1 d := by
  have hv : Function.Injective (fun c => q.1 (down μ la c)) := q.2.1.1.comp down_injective
  rw [Fin.lt_def (a := t.1 c)]
  change _ ↔ t.labels c < t.labels d
  rw [← h]
  exact (rank_lt_iff hv).symm

lemma flatten_le_iff {μ : ℕ} {la : YoungDiagram} {q : SYT (pushRow μ la)} {t : SYT la.cells}
    (h : flatten q = t.labels) (c d : la.cells) :
    q.1 (down μ la c) ≤ q.1 (down μ la d) ↔ t.1 c ≤ t.1 d := by
  rw [← not_lt, ← not_lt, flatten_lt_iff h]

/-- Row reading: rank in the lexicographic order of cells. -/
def lexSYT (s : Finset (ℕ × ℕ)) : SYT s :=
  ofRank s (fun c => toLex c.1) (fun x y h => Subtype.ext (toLex.injective h)) (fun c d h => by
    rw [Prod.Lex.toLex_lt_toLex]
    omega)

lemma colex_injective (s : Finset (ℕ × ℕ)) :
    Function.Injective (fun c : s => toLex (c.1.2, c.1.1)) := by
  intro x y h
  have := toLex.injective h
  simp only [Prod.mk.injEq] at this
  exact Subtype.ext (Prod.ext this.2 this.1)

/-- Column reading: rank in the lexicographic order of (column, row). -/
def colexSYT (s : Finset (ℕ × ℕ)) : SYT s :=
  ofRank s (fun c => toLex (c.1.2, c.1.1)) (colex_injective s) (fun c d h => by
    rw [Prod.Lex.toLex_lt_toLex]
    omega)

/-- Every label is at least the distance to the corner. -/
lemma le_label {la : YoungDiagram} (t : SYT la.cells) :
    ∀ n (c : la.cells), c.1.1 + c.1.2 = n → n ≤ (t.1 c : ℕ) := by
  intro n
  induction n with
  | zero => intro c _; exact Nat.zero_le _
  | succ n ih =>
    intro c hc
    by_cases h2 : c.1.2 = 0
    · have hmem : (c.1.1 - 1, c.1.2) ∈ la.cells :=
        la.up_left_mem (Nat.sub_le _ _) le_rfl c.2
      have h1 := ih ⟨_, hmem⟩ (by simp only; omega)
      have h3 : t.1 ⟨_, hmem⟩ < t.1 c := t.2.2 ⟨_, hmem⟩ c (Or.inr ⟨rfl, by simp only; omega⟩)
      rw [Fin.lt_def] at h3
      omega
    · have hmem : (c.1.1, c.1.2 - 1) ∈ la.cells :=
        la.up_left_mem le_rfl (Nat.sub_le _ _) c.2
      have h1 := ih ⟨_, hmem⟩ (by simp only; omega)
      have h3 : t.1 ⟨_, hmem⟩ < t.1 c := t.2.2 ⟨_, hmem⟩ c (Or.inl ⟨rfl, by simp only; omega⟩)
      rw [Fin.lt_def] at h3
      omega

/-- If any two distinct cells lie in a common row or column, there is at most one tableau. -/
lemma subsingleton_of_comparable {s : Finset (ℕ × ℕ)}
    (hcomp : ∀ c d : s, c ≠ d → c.1.1 = d.1.1 ∨ c.1.2 = d.1.2) : Subsingleton (SYT s) := by
  have key : ∀ (t : SYT s) (c d : s), t.1 d < t.1 c ↔
      (d.1.1 = c.1.1 ∧ d.1.2 < c.1.2) ∨ (d.1.2 = c.1.2 ∧ d.1.1 < c.1.1) := by
    intro t c d
    refine ⟨fun h => ?_, t.2.2 d c⟩
    have hne : d ≠ c := by rintro rfl; exact lt_irrefl _ h
    have hne' : d.1 ≠ c.1 := fun h' => hne (Subtype.ext h')
    rcases hcomp d c hne with h1 | h1
    · have : d.1.2 ≠ c.1.2 := fun h2 => hne' (Prod.ext h1 h2)
      rcases lt_or_gt_of_ne this with h2 | h2
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd (t.2.2 c d (Or.inl ⟨h1.symm, h2⟩)) (not_lt.2 h.le)
    · have : d.1.1 ≠ c.1.1 := fun h2 => hne' (Prod.ext h2 h1)
      rcases lt_or_gt_of_ne this with h2 | h2
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (t.2.2 c d (Or.inr ⟨h1.symm, h2⟩)) (not_lt.2 h.le)
  refine ⟨fun t t' => labels_injective (funext fun c => ?_)⟩
  rw [labels_eq_rank, labels_eq_rank]
  unfold rank
  congr 1
  exact Finset.filter_congr fun d _ => (key t c d).trans (key t' c d).symm

end OMA_mo_198280_c2_aux

namespace OMA_mo_198280_c2_aux

open OMA.S_mo_198280_c2

variable {μ : ℕ} {la : YoungDiagram}

lemma mem_pushRow {x : ℕ × ℕ} :
    x ∈ pushRow μ la ↔ (x.1 = 0 ∧ x.2 < μ) ∨ (x.1 ≠ 0 ∧ (x.1 - 1, x.2) ∈ la.cells) := by
  unfold pushRow
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨rfl, hj⟩
    · right
      exact ⟨by simp, by simpa using hc⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left
      exact ⟨x.2, h2, by ext <;> simp [h1]⟩
    · right
      exact ⟨_, h2, by ext <;> simp; omega⟩

/-- The cell of `λ` from which a cell of `μ ∪ λ` below the first row came. -/
def up (x : pushRow μ la) (h : x.1.1 ≠ 0) : la.cells :=
  ⟨(x.1.1 - 1, x.1.2), ((mem_pushRow.1 x.2).resolve_left (fun h' => h h'.1)).2⟩

lemma down_up (x : pushRow μ la) (h : x.1.1 ≠ 0) : down μ la (up x h) = x :=
  Subtype.ext (Prod.ext (by simp only [down_val, up]; omega) rfl)

lemma up_down (c : la.cells) (h : (down μ la c).1.1 ≠ 0) : up (down μ la c) h = c :=
  Subtype.ext (Prod.ext (by simp [down_val, up]) rfl)

/-- Keep the first row, move the lower cells by `σ`. -/
def tau (σ : la.cells → la.cells) (x : pushRow μ la) : pushRow μ la :=
  if h : x.1.1 = 0 then x else down μ la (σ (up x h))

lemma tau_of_zero (σ : la.cells → la.cells) (x : pushRow μ la) (h : x.1.1 = 0) :
    tau σ x = x := by
  simp [tau, h]

lemma tau_of_ne (σ : la.cells → la.cells) (x : pushRow μ la) (h : x.1.1 ≠ 0) :
    tau σ x = down μ la (σ (up x h)) := by
  simp [tau, h]

lemma tau_down (σ : la.cells → la.cells) (c : la.cells) :
    tau σ (down μ la c) = down μ la (σ c) := by
  have h : (down μ la c).1.1 ≠ 0 := by simp [down_val]
  rw [tau_of_ne σ _ h, up_down]

lemma tau_injective {σ : la.cells → la.cells} (hσ : Function.Injective σ) :
    Function.Injective (tau (μ := μ) σ) := by
  intro x y hxy
  by_cases hx : x.1.1 = 0 <;> by_cases hy : y.1.1 = 0
  · rwa [tau_of_zero σ x hx, tau_of_zero σ y hy] at hxy
  · rw [tau_of_zero σ x hx, tau_of_ne σ y hy] at hxy
    have := congrArg (fun z => z.1.1) hxy
    simp [down_val] at this
    omega
  · rw [tau_of_ne σ x hx, tau_of_zero σ y hy] at hxy
    have := congrArg (fun z => z.1.1) hxy
    simp [down_val] at this
    omega
  · rw [tau_of_ne σ x hx, tau_of_ne σ y hy] at hxy
    have := hσ (down_injective hxy)
    rw [← down_up x hx, ← down_up y hy, this]

section moved

variable (t1 t2 : SYT la.cells) (σ : la.cells → la.cells) (hσ : ∀ c, t1.1 (σ c) = t2.1 c)
  (hcol : ∀ c0 c : la.cells, c0.1.1 = 0 → c0.1.2 = c.1.2 → t1.1 c0 ≤ t2.1 c)
include hσ

lemma sigma_injective : Function.Injective σ := by
  intro c d h
  apply t2.2.1.1
  rw [← hσ, ← hσ, h]

include hcol in
lemma moved_std (q : SYT (pushRow μ la)) (hq : flatten q = t1.labels) :
    ∀ x y : pushRow μ la, (x.1.1 = y.1.1 ∧ x.1.2 < y.1.2) ∨ (x.1.2 = y.1.2 ∧ x.1.1 < y.1.1) →
      q.1 (tau σ x) < q.1 (tau σ y) := by
  intro x y h
  by_cases hx : x.1.1 = 0 <;> by_cases hy : y.1.1 = 0
  · rw [tau_of_zero σ x hx, tau_of_zero σ y hy]
    exact q.2.2 x y h
  · rw [tau_of_zero σ x hx, tau_of_ne σ y hy]
    have hcol' : x.1.2 = y.1.2 := by omega
    set c := up y hy
    have hc0 : (0, y.1.2) ∈ la.cells := la.up_left_mem (Nat.zero_le _) le_rfl c.2
    set c0 : la.cells := ⟨(0, y.1.2), hc0⟩
    have h1 : q.1 x < q.1 (down μ la c0) := q.2.2 _ _ (Or.inr ⟨by simp [down_val, c0, hcol'],
      by simp [down_val, c0, hx]⟩)
    have h2 : q.1 (down μ la c0) ≤ q.1 (down μ la (σ c)) := by
      rw [flatten_le_iff hq, hσ]
      exact hcol c0 c rfl rfl
    exact h1.trans_le h2
  · exfalso
    omega
  · rw [tau_of_ne σ x hx, tau_of_ne σ y hy, flatten_lt_iff hq, hσ, hσ]
    apply t2.2.2
    simp only [up]
    omega

lemma flatten_moved (q : SYT (pushRow μ la)) (hq : flatten q = t1.labels)
    (q' : SYT (pushRow μ la)) (hq' : q'.1 = q.1 ∘ tau σ) : flatten q' = t2.labels := by
  funext c
  rw [labels_eq_rank]
  unfold flatten rank
  congr 1
  refine Finset.filter_congr fun d _ => ?_
  rw [hq', Function.comp_apply, Function.comp_apply, tau_down, tau_down, flatten_lt_iff hq,
    hσ, hσ]

end moved

end OMA_mo_198280_c2_aux

namespace OMA_mo_198280_c2_aux

open OMA.S_mo_198280_c2
open scoped ENNReal

variable {μ : ℕ} {la : YoungDiagram}

lemma lex_row0 (c0 : la.cells) (h0 : c0.1.1 = 0) :
    ((lexSYT la.cells).1 c0 : ℕ) ≤ c0.1.2 := by
  show rank _ c0 ≤ _
  unfold rank
  calc _ ≤ (Finset.range c0.1.2).card := by
        apply Finset.card_le_card_of_injOn (fun d : la.cells => d.1.2)
        · intro d hd
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.Lex.toLex_lt_toLex] at hd
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro d hd d' hd' h
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Prod.Lex.toLex_lt_toLex] at hd hd'
          exact Subtype.ext (Prod.ext (by omega) h)
    _ = c0.1.2 := Finset.card_range _

/-- The permutation of the cells of `λ` carrying the labels of `t2` to those of `t1`. -/
noncomputable def sig (t1 t2 : SYT la.cells) : la.cells → la.cells := fun c =>
  (Equiv.ofBijective _ t1.2.1).symm (t2.1 c)

lemma sig_spec (t1 t2 : SYT la.cells) (c : la.cells) : t1.1 (sig t1 t2 c) = t2.1 c :=
  Equiv.ofBijective_apply_symm_apply _ _ _

lemma hcol_lex (t2 : SYT la.cells) :
    ∀ c0 c : la.cells, c0.1.1 = 0 → c0.1.2 = c.1.2 → (lexSYT la.cells).1 c0 ≤ t2.1 c := by
  intro c0 c h0 h
  rw [Fin.le_def]
  have h1 := lex_row0 c0 h0
  have h2 := le_label t2 _ c rfl
  omega

/-- The tableau `q ∘ τ`: same first row as `q`, lower part relabelled by `σ`. -/
noncomputable def movedSYT (t2 : SYT la.cells) (q : SYT (pushRow μ la))
    (hq : flatten q = (lexSYT la.cells).labels) : SYT (pushRow μ la) :=
  ⟨q.1 ∘ tau (sig (lexSYT la.cells) t2),
    q.2.1.comp (Finite.injective_iff_bijective.1
      (tau_injective (sigma_injective _ t2 _ (sig_spec _ t2)))),
    moved_std _ t2 _ (sig_spec _ t2) (hcol_lex t2) q hq⟩

lemma flatten_colex :
    flatten (colexSYT (pushRow μ la)) = (colexSYT la.cells).labels := by
  funext c
  unfold flatten
  show _ = rank _ c
  unfold rank
  congr 1
  refine Finset.filter_congr fun d _ => ?_
  show rank _ (down μ la d) < rank _ (down μ la c) ↔ _
  rw [rank_lt_iff (colex_injective _)]
  simp only [down_val, Prod.Lex.toLex_lt_toLex]
  omega

lemma fibre_lt (hμ : la.rowLen 0 ≤ μ) (h10 : (1, 0) ∈ la.cells) (h01 : (0, 1) ∈ la.cells) :
    Nat.card {q : SYT (pushRow μ la) // flatten q = (lexSYT la.cells).labels} <
      Nat.card {q : SYT (pushRow μ la) // flatten q = (colexSYT la.cells).labels} := by
  classical
  set t1 := lexSYT la.cells
  set t2 := colexSYT la.cells
  set σ := sig t1 t2
  let f : {q : SYT (pushRow μ la) // flatten q = t1.labels} →
      {q : SYT (pushRow μ la) // flatten q = t2.labels} := fun q =>
    ⟨movedSYT t2 q.1 q.2, flatten_moved t1 t2 σ (sig_spec t1 t2) q.1 q.2 _ rfl⟩
  have hτ : Function.Surjective (tau (μ := μ) σ) :=
    (Finite.injective_iff_bijective.1 (tau_injective (sigma_injective t1 t2 σ
      (sig_spec t1 t2)))).2
  have hf : Function.Injective f := by
    intro q1 q2 h
    have h' : q1.1.1 ∘ tau σ = q2.1.1 ∘ tau σ := congrArg (fun z => z.1.1) h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    obtain ⟨y, rfl⟩ := hτ x
    exact congrFun h' y
  have hlt01 : 1 < μ := by
    have := YoungDiagram.mem_iff_lt_rowLen.1 h01
    omega
  have hx01 : (0, 1) ∈ pushRow μ la := mem_pushRow.2 (Or.inl ⟨rfl, hlt01⟩)
  set x01 : pushRow μ la := ⟨(0, 1), hx01⟩
  set c10 : la.cells := ⟨(1, 0), h10⟩
  set c01 : la.cells := ⟨(0, 1), h01⟩
  set x20 := down μ la c10
  let qc : {q : SYT (pushRow μ la) // flatten q = t2.labels} :=
    ⟨colexSYT (pushRow μ la), flatten_colex⟩
  have hqc : qc.1.1 x20 < qc.1.1 x01 := by
    show rank _ x20 < rank _ x01
    apply rank_lt_rank
    simp [x20, x01, down_val, c10, Prod.Lex.toLex_lt_toLex]
  have hmov : ∀ q, (f q).1.1 x01 < (f q).1.1 x20 := by
    intro q
    show q.1.1 (tau σ x01) < q.1.1 (tau σ x20)
    rw [tau_of_zero σ x01 rfl, tau_down]
    have h1 : q.1.1 x01 < q.1.1 (down μ la c01) :=
      q.1.2.2 _ _ (Or.inr ⟨rfl, by simp [down_val, x01, c01]⟩)
    have h2 : q.1.1 (down μ la c01) ≤ q.1.1 (down μ la (σ c10)) := by
      rw [flatten_le_iff q.2, sig_spec, Fin.le_def]
      have a1 : (t1.1 c01 : ℕ) ≤ 1 := lex_row0 c01 rfl
      have a2 := le_label t2 1 c10 rfl
      omega
    exact h1.trans_le h2
  have hnot : qc ∉ Set.range f := by
    rintro ⟨q, hq⟩
    have := hmov q
    rw [hq] at this
    exact absurd hqc (not_lt.2 this.le)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hf hnot

end OMA_mo_198280_c2_aux

namespace OMA_mo_198280_c2_aux

open OMA.S_mo_198280_c2
open scoped ENNReal

variable {μ : ℕ} {la : YoungDiagram}

lemma card_pos (s : Finset (ℕ × ℕ)) : 0 < Nat.card (SYT s) := by
  have : Nonempty (SYT s) := ⟨lexSYT s⟩
  exact Nat.card_pos

lemma subsingleton_of_rowcol (h : la.rowLen 1 = 0 ∨ la.colLen 1 = 0) :
    Subsingleton (SYT la.cells) := by
  apply subsingleton_of_comparable
  intro c d _
  rcases h with h | h
  · left
    have hc : ∀ x : la.cells, x.1.1 = 0 := by
      intro x
      by_contra hx
      have : (1, 0) ∈ la := la.up_left_mem (i2 := x.1.1) (j2 := x.1.2) (by omega)
        (Nat.zero_le _) x.2
      rw [YoungDiagram.mem_iff_lt_rowLen] at this
      omega
    rw [hc c, hc d]
  · right
    have hc : ∀ x : la.cells, x.1.2 = 0 := by
      intro x
      by_contra hx
      have : (0, 1) ∈ la := la.up_left_mem (i2 := x.1.1) (j2 := x.1.2) (Nat.zero_le _)
        (by omega) x.2
      rw [YoungDiagram.mem_iff_lt_colLen] at this
      omega
    rw [hc c, hc d]

/-- Exact answer for `flatten`: it carries the uniform distribution to the uniform one exactly
when `λ` has at most one row or at most one column. -/
lemma char_flatten (hμ : la.rowLen 0 ≤ μ) :
    (∀ t : SYT la.cells,
      (Nat.card {q : SYT (pushRow μ la) // flatten q = t.labels} : ℚ) /
          Nat.card (SYT (pushRow μ la)) = 1 / Nat.card (SYT la.cells)) ↔
      (la.rowLen 1 = 0 ∨ la.colLen 1 = 0) := by
  have hF := card_pos (pushRow μ la)
  have hF' : (Nat.card (SYT (pushRow μ la)) : ℚ) ≠ 0 := by exact_mod_cast hF.ne'
  constructor
  · intro h
    by_contra hrc
    simp only [not_or] at hrc
    have h10 : (1, 0) ∈ la.cells :=
      YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hrc.1)
    have h01 : (0, 1) ∈ la.cells :=
      YoungDiagram.mem_iff_lt_colLen.2 (Nat.pos_of_ne_zero hrc.2)
    have hlt := fibre_lt hμ h10 h01
    have e1 := h (lexSYT la.cells)
    have e2 := h (colexSYT la.cells)
    rw [← e2, div_left_inj' hF'] at e1
    have e3 := (Nat.cast_inj (R := ℚ)).1 e1
    omega
  · intro h t
    have := subsingleton_of_rowcol h
    have hall : ∀ q : SYT (pushRow μ la), flatten q = t.labels :=
      fun q => (flatten_eq_iff q t).2 (Subsingleton.elim _ _)
    have h1 : Nat.card {q : SYT (pushRow μ la) // flatten q = t.labels} =
        Nat.card (SYT (pushRow μ la)) := Nat.card_congr (Equiv.subtypeUnivEquiv hall)
    have h2 : Nat.card (SYT la.cells) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨t⟩⟩
    rw [h1, h2, div_self hF', Nat.cast_one, div_one]

/-- A kernel supported on the fibres of `Φ` whose mixture over the uniform distribution is
uniform forces every fibre to have `|B| / |A|` elements. -/
lemma fibre_of_kernel {A B X : Type} [Fintype A] [Fintype B] (ha : Nat.card A ≠ 0)
    (hb : Nat.card B ≠ 0) (Φ : B → X) (lab : A → X) (hlab : Function.Injective lab)
    (K : A → PMF B) (hsupp : ∀ t q, K t q ≠ 0 → Φ q = lab t)
    (hunif : ∀ q : B, ∑ t : A, K t q / (Nat.card A : ℝ≥0∞) = 1 / (Nat.card B : ℝ≥0∞))
    (t0 : A) : Nat.card {q // Φ q = lab t0} * Nat.card A = Nat.card B := by
  classical
  let F := Finset.univ.filter fun q : B => Φ q = lab t0
  have h1 : ∑ q, K t0 q = 1 := by
    rw [← (K t0).tsum_coe, tsum_fintype]
  have h2 : ∀ q, q ∉ F → K t0 q = 0 := by
    intro q hq
    by_contra hK
    exact hq (Finset.mem_filter.2 ⟨Finset.mem_univ _, hsupp t0 q hK⟩)
  have h3 : ∀ q ∈ F, (Nat.card B : ℝ≥0∞) * K t0 q = Nat.card A := by
    intro q hq
    have hq' : Φ q = lab t0 := (Finset.mem_filter.1 hq).2
    have hsum : ∑ t : A, K t q / (Nat.card A : ℝ≥0∞) = K t0 q / Nat.card A := by
      refine Finset.sum_eq_single t0 (fun t _ ht => ?_) (fun h => absurd (Finset.mem_univ _) h)
      have : K t q = 0 := by
        by_contra hK
        exact ht (hlab ((hsupp t q hK).symm.trans hq'))
      rw [this, ENNReal.zero_div]
    have := hunif q
    rw [hsum, ENNReal.div_eq_div_iff (by exact_mod_cast hb) (ENNReal.natCast_ne_top _)
      (by exact_mod_cast ha) (ENNReal.natCast_ne_top _)] at this
    simpa using this
  have h4 : (Nat.card B : ℝ≥0∞) = ((F.card * Nat.card A : ℕ) : ℝ≥0∞) := by
    calc (Nat.card B : ℝ≥0∞) = Nat.card B * ∑ q, K t0 q := by rw [h1, mul_one]
      _ = Nat.card B * ∑ q ∈ F, K t0 q := by
        rw [← Finset.sum_subset (Finset.subset_univ F) (fun q _ hq => h2 q hq)]
      _ = ∑ q ∈ F, Nat.card B * K t0 q := by rw [Finset.mul_sum]
      _ = ∑ q ∈ F, (Nat.card A : ℝ≥0∞) := Finset.sum_congr rfl h3
      _ = ((F.card * Nat.card A : ℕ) : ℝ≥0∞) := by simp
  have h5 : Nat.card B = F.card * Nat.card A := by exact_mod_cast h4
  rw [h5, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Exact answer for random extensions: a kernel extending `t` by a new first row that turns
uniform `t` into uniform `q` exists exactly when `λ` has at most one row or at most one column. -/
lemma char_kernel (hμ : la.rowLen 0 ≤ μ) :
    (∃ K : SYT la.cells → PMF (SYT (pushRow μ la)),
      (∀ t q, K t q ≠ 0 → flatten q = t.labels) ∧
      ∀ q : SYT (pushRow μ la),
        ∑ t : SYT la.cells, K t q / (Nat.card (SYT la.cells) : ℝ≥0∞) =
          1 / (Nat.card (SYT (pushRow μ la)) : ℝ≥0∞)) ↔
      (la.rowLen 1 = 0 ∨ la.colLen 1 = 0) := by
  have hf := card_pos la.cells
  have hF := card_pos (pushRow μ la)
  constructor
  · rintro ⟨K, hsupp, hunif⟩
    rw [← char_flatten hμ]
    intro t
    have := fibre_of_kernel hf.ne' hF.ne' flatten SYT.labels labels_injective K hsupp hunif t
    rw [← this]
    have hf' : (Nat.card (SYT la.cells) : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
    have hc : (Nat.card {q : SYT (pushRow μ la) // flatten q = t.labels} : ℚ) ≠ 0 := by
      intro h0
      have h0' : Nat.card {q : SYT (pushRow μ la) // flatten q = t.labels} = 0 := by
        exact_mod_cast h0
      rw [h0', zero_mul] at this
      exact_mod_cast hF.ne' this.symm
    push_cast
    field_simp
  · intro h
    have := subsingleton_of_rowcol h
    have : Nonempty (SYT (pushRow μ la)) := ⟨lexSYT _⟩
    refine ⟨fun _ => PMF.uniformOfFintype _,
      fun t q _ => (flatten_eq_iff q t).2 (Subsingleton.elim _ _), fun q => ?_⟩
    have h1 : Nat.card (SYT la.cells) = 1 :=
      Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨lexSYT _⟩⟩
    have h1' : Fintype.card (SYT la.cells) = 1 := by rw [← Nat.card_eq_fintype_card, h1]
    simp only [PMF.uniformOfFintype_apply, h1, Nat.cast_one, div_one, Finset.sum_const,
      Finset.card_univ, h1', one_smul, Nat.card_eq_fintype_card, one_div]

end OMA_mo_198280_c2_aux

namespace OMA_mo_198280_c2_aux

open OMA.S_mo_198280_c2

/-- Strict precedence in a row or a column. -/
def rel (c d : ℕ × ℕ) : Prop := (c.1 = d.1 ∧ c.2 < d.2) ∨ (c.2 = d.2 ∧ c.1 < d.1)

instance : DecidableRel rel := fun c d => by unfold rel; infer_instance

/-- Standard fillings of an enumerated cell list `cs`, as functions on indices. -/
def good (n : ℕ) (cs : Fin n → ℕ × ℕ) (g : Fin n → Fin n) : Prop :=
  Function.Bijective g ∧ ∀ i j, rel (cs i) (cs j) → g i < g j

instance (n : ℕ) (cs : Fin n → ℕ × ℕ) : DecidablePred (good n cs) := fun g => by
  unfold good; infer_instance

lemma card_SYT_map {n : ℕ} (cs : Fin n ↪ ℕ × ℕ) :
    Nat.card (SYT (Finset.univ.map cs)) = Nat.card {g : Fin n → Fin n // good n cs g} := by
  set s := Finset.univ.map cs with hsdef
  have hs : s.card = n := by simp [s]
  let E : Fin n ≃ s := Equiv.ofBijective
    (fun i => ⟨cs i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun i j h => cs.injective (congrArg Subtype.val h), fun c => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.1 c.2
      exact ⟨i, Subtype.ext hi⟩⟩
  have hE : ∀ i, (E i).1 = cs i := fun i => rfl
  apply Nat.card_congr
  refine (Equiv.arrowCongr E.symm (finCongr hs)).subtypeEquiv ?_
  intro f
  have hf : (E.symm.arrowCongr (finCongr hs)) f = finCongr hs ∘ f ∘ E := rfl
  simp only [hf, good]
  rw [Equiv.comp_bijective, Equiv.bijective_comp]
  refine and_congr Iff.rfl ⟨fun h i j hij => ?_, fun h c d hcd => ?_⟩
  · have := h (E i) (E j) (by simpa only [rel, hE] using hij)
    show finCongr hs (f (E i)) < finCongr hs (f (E j))
    rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe]
    exact this
  · have hc : ∀ x : s, cs (E.symm x) = x.1 := fun x => by rw [← hE, Equiv.apply_symm_apply]
    have := h (E.symm c) (E.symm d) (by simpa only [rel, hc] using hcd)
    change finCongr hs (f (E (E.symm c))) < finCongr hs (f (E (E.symm d))) at this
    rw [Fin.lt_def, finCongr_apply_coe, finCongr_apply_coe, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply] at this
    exact this

/-- The Young diagram of `λ = (2,1)`. -/
def la0 : YoungDiagram :=
  YoungDiagram.ofRowLens [2, 1] (by rw [List.sortedGE_iff_pairwise]; decide)

/-- The cells of `(2,1)`, listed. -/
def cs3 : Fin 3 ↪ ℕ × ℕ := ⟨![(0, 0), (0, 1), (1, 0)], by decide⟩

/-- The cells of `(2,2,1)`, listed. -/
def cs5 : Fin 5 ↪ ℕ × ℕ := ⟨![(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)], by decide⟩

lemma la0_cells : la0.cells = Finset.univ.map cs3 := by decide +kernel

lemma push_cells : pushRow 2 la0 = Finset.univ.map cs5 := by decide +kernel

lemma card_la0 : Nat.card (SYT la0.cells) = 2 := by
  rw [la0_cells, card_SYT_map, Nat.card_eq_fintype_card]
  decide +kernel

lemma card_push : Nat.card (SYT (pushRow 2 la0)) = 5 := by
  rw [push_cells, card_SYT_map, Nat.card_eq_fintype_card]
  decide +kernel

lemma rowLen_la0 : la0.rowLen 0 ≤ 2 := by
  have := YoungDiagram.rowLen_ofRowLens (w := [2, 1])
    (hw := by rw [List.sortedGE_iff_pairwise]; decide) ⟨0, by decide⟩
  simp only at this
  exact this.le

/-- Question 2 at the witness: `5 = 2 · |H|` is impossible. -/
lemma no_product {A B : Type} (hA : Nat.card A = 2) (hB : Nat.card B = 5) :
    ¬ ∃ H : Type, Nonempty (B ≃ A × H) := by
  rintro ⟨H, ⟨e⟩⟩
  have := Nat.card_congr e
  rw [Nat.card_prod, hA, hB] at this
  omega

/-- A fibre of size `c` with `c / 5 = 1 / 2` is impossible. -/
lemma no_half_fibre {A B : Type} (hA : Nat.card A = 2) (hB : Nat.card B = 5) (c : ℕ) :
    ¬ ((c : ℚ) / Nat.card B = 1 / Nat.card A) := by
  intro h
  rw [hA, hB] at h
  have h2 : (c : ℚ) * 2 = 5 := by
    push_cast at h
    field_simp at h
    linarith
  have h3 : c * 2 = 5 := by exact_mod_cast h2
  omega

end OMA_mo_198280_c2_aux

theorem OMA.solution : type_of% @OMA.S_mo_198280_c2.main := by
  open OMA.S_mo_198280_c2 OMA_mo_198280_c2_aux in
  refine ⟨?_, fun la μ hμ => char_flatten hμ, ?_, fun la μ hμ => char_kernel hμ⟩
  · intro h
    exact no_product card_la0 card_push (h la0 2 rowLen_la0)
  · intro h
    obtain ⟨F, hF⟩ := h la0 2 rowLen_la0
    exact no_half_fibre card_la0 card_push _ (hF (lexSYT _))
