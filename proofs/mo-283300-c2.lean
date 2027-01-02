import OMAStatements.S_mo_283300_c2
open OMA.S_mo_283300_c2 Finset
open scoped Classical
noncomputable section
namespace Reach
variable {P : Type} [Fintype P] [PartialOrder P]

lemma exp_mem {x : P} {r : Finset P} :
    x ∈ exposed r ↔ IsMin x ∨ ∃ y ∈ r, y ⋖ x := by simp [exposed]

def reach (q : Finset P) : Finset P :=
  univ.filter fun x => ∃ r : Finset P, r ⊆ q ∧ r ⊆ exposed r ∧ x ∈ r

lemma into {r q : Finset P} (h : r ⊆ q) (g : r ⊆ exposed r) : r ⊆ reach q :=
  fun _ hx => mem_filter.mpr ⟨mem_univ _, r, h, g, hx⟩

lemma monoExp {r s : Finset P} (h : r ⊆ s) : exposed r ⊆ exposed s := by
  intro x hx
  apply exp_mem.mpr
  rcases exp_mem.mp hx with m | ⟨y, hy, e⟩
  · exact .inl m
  · exact .inr ⟨y, h hy, e⟩

lemma closed (q : Finset P) : reach q ⊆ exposed (reach q) := by
  intro x hx
  obtain ⟨r,h,g,m⟩ := (mem_filter.mp hx).2
  exact monoExp (into h g) (g m)

lemma kept (q : Finset P) : reach q ⊆ q := by
  intro x hx
  obtain ⟨r,h,_,m⟩ := (mem_filter.mp hx).2
  exact h m

lemma fiber {r q : Finset P} (g : r ⊆ exposed r) :
    reach q = r ↔ r ⊆ q ∧ Disjoint (exposed r \ r) q := by
  constructor
  · rintro rfl
    refine ⟨kept q, disjoint_left.mpr ?_⟩
    intro x hx hq
    obtain ⟨he, hn⟩ := mem_sdiff.mp hx
    have h : insert x (reach q) ⊆ exposed (insert x (reach q)) :=
      Subset.trans (insert_subset he (closed q)) (monoExp (subset_insert _ _))
    exact hn (into (insert_subset hq (kept q)) h (mem_insert_self _ _))
  · rintro ⟨h,d⟩
    refine Subset.antisymm ?_ (into h g)
    intro x
    induction x using (wellFounded_lt (α := P)).induction with
    | h x ih =>
      intro hx
      have he : x ∈ exposed r := by
        apply exp_mem.mpr
        rcases exp_mem.mp (closed q hx) with m | ⟨y, hy, e⟩
        · exact .inl m
        · exact .inr ⟨y, ih y e.1 hy, e⟩
      by_contra hn
      exact disjoint_left.mp d (mem_sdiff.mpr ⟨he,hn⟩) (kept q hx)

omit [Fintype P] in
lemma force {c : Set P} (hc : IsMaxChain (· ≤ ·) c) {z : P}
    (hz : ∀ t ∈ c, z ≤ t ∨ t ≤ z) : z ∈ c := by
  have eq := hc.2 (hc.1.insert fun t ht _ => hz t ht) (Set.subset_insert z c)
  rw [eq]
  exact Set.mem_insert _ _

lemma accessible {c : Set P} (hc : IsMaxChain (· ≤ ·) c) :
    c.toFinset ⊆ exposed c.toFinset := by
  intro x hx
  have xc := Set.mem_toFinset.mp hx
  apply exp_mem.mpr
  let s := {t ∈ c | t < x}
  by_cases h : s.Nonempty
  · obtain ⟨y,hy,hm⟩ := (Set.toFinite s).exists_maximal h
    refine .inr ⟨y, Set.mem_toFinset.mpr hy.1, hy.2, ?_⟩
    intro z yz zx
    have zc : z ∈ c := by
      apply force hc
      intro t ht
      rcases hc.1.total xc ht with xt | tx
      · exact .inl (zx.le.trans xt)
      rcases tx.eq_or_lt with e | tx
      · exact .inl (e.symm ▸ zx.le : z ≤ t)
      rcases hc.1.total hy.1 ht with yt | ty
      · exact .inr ((hm ⟨ht, tx⟩ yt).trans yz.le)
      · exact .inr (ty.trans yz.le)
    exact yz.not_ge (hm ⟨zc,zx⟩ yz.le)
  · left
    intro z zx
    by_contra hn
    have zc : z ∈ c := by
      apply force hc
      intro t ht
      rcases hc.1.total xc ht with xt | tx
      · exact .inl (zx.trans xt)
      · refine .inl (zx.trans ?_)
        by_contra hxt
        exact h ⟨t,ht,lt_of_le_not_ge tx hxt⟩
    exact h ⟨z,zc,lt_of_le_not_ge zx hn⟩

lemma path {r : Finset P} (g : r ⊆ exposed r) (x : P) (hx : x ∈ r) :
    ∃ c : Set P, IsChain (· ≤ ·) c ∧ c ⊆ ↑r ∧ x ∈ c ∧ (∀ t ∈ c, t ≤ x) ∧
      ∀ z ≤ x, (∀ t ∈ c, z ≤ t ∨ t ≤ z) → z ∈ c := by
  induction x using (wellFounded_lt (α := P)).induction with
  | h x ih =>
    rcases exp_mem.mp (g hx) with m | ⟨y,hy,e⟩
    · refine ⟨{x}, IsChain.singleton, Set.singleton_subset_iff.mpr hx, rfl, ?_, ?_⟩
      · simp
      · intro z hz _
        exact le_antisymm hz (m hz)
    obtain ⟨c,hc,sub,cy,ub,sat⟩ := ih y e.1 hy
    refine ⟨insert x c, hc.insert (fun t ht _ => .inr ((ub t ht).trans e.1.le)),
      Set.insert_subset hx sub, Set.mem_insert _ _, ?_, ?_⟩
    · intro t ht
      rcases ht with rfl | ht
      · exact le_rfl
      · exact (ub t ht).trans e.1.le
    · intro z hz comp
      have co : ∀ t ∈ c, z ≤ t ∨ t ≤ z := fun t ht => comp t (Set.mem_insert_of_mem _ ht)
      rcases co y cy with zy | yz
      · exact Set.mem_insert_of_mem _ (sat z zy co)
      rcases yz.eq_or_lt with rfl | lt
      · exact Set.mem_insert_of_mem _ cy
      rcases hz.eq_or_lt with rfl | lt'
      · exact Set.mem_insert _ _
      · exact (e.2 lt lt').elim

lemma event (q : Finset P) :
    (∃ c : Set P, IsMaxChain (· ≤ ·) c ∧ c ⊆ ↑q) ↔ reach q ∈ states P := by
  simp only [states, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨c,hc,sub⟩
    refine ⟨closed q, ?_⟩
    cases isEmpty_or_nonempty P with
    | inl h => exact .inl h
    | inr h =>
      obtain ⟨x,hx,m⟩ := (Set.toFinite c).exists_maximal (hc.nonempty_iff.mp h)
      have sq : c.toFinset ⊆ q := fun _ ht => sub (Set.mem_toFinset.mp ht)
      refine .inr ⟨x, into sq (accessible hc) (Set.mem_toFinset.mpr hx), ?_⟩
      intro z xz
      apply m _ xz
      apply force hc
      intro t ht
      exact .inr (((hc.1.total hx ht).elim (m ht) id).trans xz)
  · rintro ⟨g,h | ⟨x,hx,m⟩⟩
    · exact ⟨∅, ⟨IsChain.empty, fun t _ _ => Set.eq_empty_of_isEmpty t |>.symm⟩,
        Set.empty_subset _⟩
    obtain ⟨c,hc,sub,cx,_,sat⟩ := path g x hx
    refine ⟨c, ⟨hc, ?_⟩, fun _ ht => kept q (sub ht)⟩
    intro t ht ct
    refine Set.Subset.antisymm ct ?_
    intro z hz
    exact sat z ((ht.total hz (ct cx)).elim id (fun h => m h))
      (fun _ hw => ht.total hz (ct hw))

lemma formula (p : ℝ) (w : Finset P → ℝ) (hw : IndependentLaw p w) :
    success w = ∑ r ∈ states P, p ^ r.card * (1 - p) ^ (exposed r \ r).card := by
  let good := univ.filter fun q : Finset P => ∃ c : Set P, IsMaxChain (· ≤ ·) c ∧ c ⊆ ↑q
  have maps : ∀ q ∈ good, reach q ∈ states P :=
    fun q h => (event q).mp (mem_filter.mp h).2
  change ∑ q ∈ good, w q = _
  rw [← sum_fiberwise_of_maps_to maps w]
  refine sum_congr rfl ?_
  intro r hr
  have g : r ⊆ exposed r := (mem_filter.mp hr).2.1
  have eq : good.filter (fun q => reach q = r) =
      univ.filter (fun q : Finset P => r ⊆ q ∧ Disjoint (exposed r \ r) q) := by
    ext q
    simp only [good, mem_filter, mem_univ, true_and, event, ← fiber g]
    exact ⟨And.right, fun e => ⟨by rw [e]; exact hr, e⟩⟩
  rw [eq]
  exact hw.2 _ _ (disjoint_left.mpr fun _ hx h => (mem_sdiff.mp h).2 hx)

lemma cube {n : ℕ} (r : Finset (Finset (Fin n))) : exposed r = nextSets r := by
  ext x
  simp only [exp_mem, isMin_iff_eq_bot, Finset.covBy_iff_exists_insert, nextSets,
    mem_insert, mem_biUnion, mem_image, mem_sdiff, mem_univ, true_and]
  rfl

lemma cubeStates (n : ℕ) : states (Finset (Fin n)) = boolStates n := by
  ext r
  simp only [states, boolStates, mem_filter, mem_univ, true_and, cube, isMax_iff_eq_top,
    exists_eq_right]
  simp [and_comm]

end Reach
end

theorem OMA.solution : type_of% @OMA.S_mo_283300_c2.main := by
  constructor
  · intro α _ _ p _ _ w hw
    exact Reach.formula p w hw
  · intro n p _ _ w hw
    rw [Reach.formula p w hw, Reach.cubeStates]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Reach.cube]
    congr 3
    ext x
    simp only [Finset.mem_sdiff]
