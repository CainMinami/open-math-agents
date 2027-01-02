import OMAStatements.S_mo_312297_c2

open OMA.S_mo_312297_c2

namespace RadialTree

variable {X : Type} [MetricSpace X]

lemma uniqueOriginal (H : IsCATZero X) : UniqueSegments (dist : X → X → ℝ) := by
  intro x y r hr hL
  obtain ⟨p, hp, hp', hc⟩ := H x y r hr hL
  refine ⟨p, ⟨hp, hp'⟩, ?_⟩
  rintro q ⟨hq, hq'⟩
  rcases (dist_nonneg (x := x) (y := y)).eq_or_lt with he | hl
  · have h₁ : x = p := dist_eq_zero.mp (by linarith)
    have h₂ : x = q := dist_eq_zero.mp (by linarith)
    exact h₂.symm.trans h₁
  · specialize hc q
    rw [hq, dist_comm y q, hq'] at hc
    by_contra h
    have hpos := mul_pos hl (sq_pos_of_ne_zero (dist_ne_zero.mpr (Ne.symm h)))
    linarith only [hc, hpos]

/-- p 位于从 o 到 x 的原测地线段上。 -/
def Anc (o p x : X) : Prop := dist o p + dist p x = dist o x

variable {o p q x y z : X}

lemma Anc.root (o x : X) : Anc o o x := by simp [Anc]
lemma Anc.refl (o x : X) : Anc o x x := by simp [Anc]

lemma Anc.le (h : Anc o p x) : dist o p ≤ dist o x := by
  unfold Anc at h
  linarith [dist_nonneg (x := p) (y := x)]

lemma Anc.trans (hp : Anc o p q) (hq : Anc o q x) : Anc o p x := by
  unfold Anc at *
  linarith [dist_triangle o p x, dist_triangle p q x]

lemma chain (H : IsCATZero X) (hp : Anc o p x) (hq : Anc o q x)
    (hle : dist o p ≤ dist o q) : Anc o p q := by
  obtain ⟨a, ha, ha', _⟩ := H o q (dist o p) dist_nonneg hle
  have h : Anc o a q := by unfold Anc; linarith
  have he := h.trans hq
  have e : p = a := by
    apply (uniqueOriginal H o x (dist o p) dist_nonneg hp.le).unique
    · exact ⟨rfl, by unfold Anc at hp; linarith⟩
    · exact ⟨ha, by unfold Anc at he; linarith⟩
  exact e.symm ▸ h

/-- 两条原测地线公共初段的长度。 -/
noncomputable def depth (o x y : X) : ℝ :=
  sSup {r : ℝ | ∃ a : X, Anc o a x ∧ Anc o a y ∧ dist o a = r}

lemma lower (hx : Anc o p x) (hy : Anc o p y) : dist o p ≤ depth o x y := by
  unfold depth
  refine le_csSup ?_ ⟨p, hx, hy, rfl⟩
  refine ⟨dist o x, ?_⟩
  rintro _ ⟨a, ha, _, rfl⟩
  exact ha.le

lemma upper {b : ℝ} (h : ∀ p : X, Anc o p x → Anc o p y → dist o p ≤ b) :
    depth o x y ≤ b := by
  apply csSup_le
  · exact ⟨dist o o, o, Anc.root o x, Anc.root o y, rfl⟩
  · rintro _ ⟨p, hp, hq, rfl⟩
    exact h p hp hq

lemma left (o x y : X) : depth o x y ≤ dist o x := upper fun _ h _ => h.le
lemma right (o x y : X) : depth o x y ≤ dist o y := upper fun _ _ h => h.le

lemma symmDepth (o x y : X) : depth o x y = depth o y x :=
  le_antisymm (upper fun _ hx hy => lower hy hx) (upper fun _ hy hx => lower hx hy)

/-- 取上确界处的分点。三角不等式保证它仍在另一条测地线上。 -/
lemma branch (H : IsCATZero X) (o x y : X) :
    ∃ p : X, Anc o p x ∧ Anc o p y ∧ dist o p = depth o x y := by
  have h0 : 0 ≤ depth o x y := dist_nonneg.trans (lower (Anc.root o x) (Anc.root o y))
  obtain ⟨p, hp, hx, _⟩ := H o x _ h0 (left o x y)
  have hpx : Anc o p x := by unfold Anc; linarith
  refine ⟨p, hpx, ?_, hp⟩
  have hb : depth o x y ≤ (dist o p + dist o y - dist p y) / 2 := by
    apply upper
    intro a ha hay
    have hap := chain H ha hpx ((lower ha hay).trans_eq hp.symm)
    unfold Anc at hap hay
    linarith only [hap, hay, dist_triangle p a y, dist_comm p a]
  unfold Anc
  linarith only [hp, hb, dist_triangle o p y]

lemma fork (H : IsCATZero X) (o x y z : X) :
    depth o x y ≤ depth o x z ∨ depth o y z ≤ depth o x z := by
  obtain ⟨p, hpx, hpy, hp⟩ := branch H o x y
  obtain ⟨q, hqy, hqz, hq⟩ := branch H o y z
  rcases le_total (dist o p) (dist o q) with h | h
  · exact Or.inl (hp ▸ lower hpx ((chain H hpy hqy h).trans hqz))
  · exact Or.inr (hq ▸ lower ((chain H hqy hpy h).trans hpx) hqz)

noncomputable def D (o x y : X) : ℝ :=
  dist o x + dist o y - 2 * depth o x y

lemma commD (o x y : X) : D o x y = D o y x := by
  unfold D
  rw [symmDepth o x y, add_comm]

lemma along (h : Anc o x y) : D o x y = dist x y := by
  have he := le_antisymm (left o x y) (lower (Anc.refl o x) h)
  unfold D
  unfold Anc at h
  linarith

lemma dominates (H : IsCATZero X) (o x y : X) : dist x y ≤ D o x y := by
  obtain ⟨p, hx, hy, he⟩ := branch H o x y
  unfold Anc at hx hy
  unfold D
  linarith only [hx, hy, he, dist_comm x p, dist_triangle x p y]

lemma triangle (H : IsCATZero X) (o x y z : X) :
    D o x z ≤ D o x y + D o y z := by
  unfold D
  rcases fork H o x y z with h | h
  · linarith only [h, left o y z]
  · linarith only [h, right o x y]

lemma separates (H : IsCATZero X) (h : D o x y = 0) : x = y :=
  dist_eq_zero.mp (le_antisymm ((dominates H o x y).trans_eq h) dist_nonneg)

noncomputable abbrev treeMetric (H : IsCATZero X) (o : X) : MetricSpace X where
  dist := D o
  dist_self x := (along (Anc.refl o x)).trans (dist_self x)
  dist_comm := commD o
  dist_triangle := triangle H o
  eq_of_dist_eq_zero := separates H

lemma depth_map_le (f : X ≃ᵢ X) (hf : f o = o) (x y : X) :
    depth o x y ≤ depth o (f x) (f y) := by
  have hr (p : X) : dist o (f p) = dist o p := by
    simpa only [hf] using f.dist_eq o p
  have ha (p x : X) (h : Anc o p x) : Anc o (f p) (f x) := by
    unfold Anc
    rw [hr, hr, f.dist_eq]
    exact h
  apply upper
  intro p hx hy
  exact (hr p).symm.trans_le (lower (ha p x hx) (ha p y hy))

lemma invariant (f : X ≃ᵢ X) (hf : f o = o) (x y : X) :
    D o (f x) (f y) = D o x y := by
  have hi : f.symm o = o := by simpa only [hf] using f.symm_apply_apply o
  have he : depth o (f x) (f y) = depth o x y := by
    refine le_antisymm ?_ (depth_map_le f hf x y)
    simpa only [f.symm_apply_apply] using depth_map_le f.symm hi (f x) (f y)
  have hr (p : X) : dist o (f p) = dist o p := by
    simpa only [hf] using f.dist_eq o p
  unfold D
  rw [hr, hr, he]

/-- 在线段上，从两端分别量得的公共初段长度中，较小者等于端点的公共长度。 -/
lemma bounds (h : D o x p + D o p y = D o x y) :
    depth o x y ≤ depth o x p ∧ depth o x y ≤ depth o p y := by
  unfold D at h
  constructor
  · linarith only [h, left o p y]
  · linarith only [h, right o x p]

lemma height_le (H : IsCATZero X) (hp : D o x p + D o p y = D o x y)
    (hx : D o x p = D o x q) (hy : D o p y = D o q y) :
    dist o q ≤ dist o p := by
  obtain ⟨h₁, h₂⟩ := bounds hp
  unfold D at hx hy
  rcases fork H o x q y with h | h
  · linarith only [h, h₁, hx]
  · linarith only [h, h₂, hy]

lemma rigid (H : IsCATZero X) (hp : D o x p + D o p y = D o x y)
    (hx : D o x p = D o x q) (hy : D o p y = D o q y) : p = q := by
  have hq : D o x q + D o q y = D o x y := by rw [← hx, ← hy, hp]
  have he := le_antisymm (height_le H hq hx.symm hy.symm) (height_le H hp hx hy)
  apply separates H (o := o)
  have hn := (dist_nonneg (x := p) (y := q)).trans (dominates H o p q)
  unfold D at hp hx hy hn ⊢
  rcases fork H o x p y with h | h
  · rcases fork H o p y q with k | k <;>
      linarith only [h, k, hp, he, hy, hn, symmDepth o y q]
  · rcases fork H o p x q with k | k <;>
      linarith only [h, k, hp, he, hx, hn, symmDepth o p x]

/-- 从 x 往根走，在到达 x 与 y 的分叉点之前，走过的点均在新线段上。 -/
lemma leg (H : IsCATZero X) (hp : Anc o p x) (hle : depth o x y ≤ dist o p) :
    D o x p + D o p y = D o x y := by
  obtain ⟨a, hax, hay, ha⟩ := branch H o x y
  have hap := chain H hax hp (ha.trans_le hle)
  have hlo := lower hap hay
  have htri := triangle H o x p y
  apply le_antisymm _ htri
  rw [commD o x p, along hp]
  unfold D
  unfold Anc at hp
  linarith only [hp, ha, hlo]

lemma splitLeg (H : IsCATZero X) {r : ℝ} (hr : 0 ≤ r)
    (hle : r ≤ dist o x - depth o x y) :
    ∃ p : X, D o x p = r ∧ D o p y = D o x y - r := by
  have h0 : 0 ≤ depth o x y := dist_nonneg.trans (lower (Anc.root o x) (Anc.root o y))
  obtain ⟨p, h₁, h₂, _⟩ := H o x (dist o x - r) (by linarith) (by linarith)
  have hp : Anc o p x := by unfold Anc; linarith
  have hs := leg H hp (y := y) (by linarith)
  have he : D o x p = r := by rw [commD, along hp]; linarith
  exact ⟨p, he, by linarith only [hs, he]⟩

lemma segments (H : IsCATZero X) (o : X) : UniqueSegments (D o) := by
  intro x y r hr hle
  have hex : ∃ p : X, D o x p = r ∧ D o p y = D o x y - r := by
    rcases le_total r (dist o x - depth o x y) with h | h
    · exact splitLeg H hr h
    · have h' : D o x y - r ≤ dist o y - depth o y x := by
        unfold D
        rw [symmDepth o y x]
        linarith
      obtain ⟨p, h₁, h₂⟩ := splitLeg H (sub_nonneg.mpr hle) h'
      rw [commD o y x] at h₂
      exact ⟨p, by rw [commD o x p]; linarith only [h₂], (commD o p y).trans h₁⟩
  obtain ⟨p, hp, hp'⟩ := hex
  refine ⟨p, ⟨hp, hp'⟩, ?_⟩
  rintro q ⟨hq, hq'⟩
  exact rigid H (by linarith only [hq, hq']) (hq.trans hp.symm) (hq'.trans hp'.symm)

def Triple (o x y z : X) : Prop :=
  ∃ p : X, D o x p + D o p y = D o x y ∧ D o x p + D o p z = D o x z ∧
    D o y p + D o p z = D o y z

lemma deepest (H : IsCATZero X) (h₁ : depth o x z ≤ depth o x y)
    (h₂ : depth o y z ≤ depth o x y) : Triple o x y z := by
  obtain ⟨p, hx, hy, he⟩ := branch H o x y
  exact ⟨p, leg H hx he.ge, leg H hx (h₁.trans_eq he.symm),
    leg H hy (h₂.trans_eq he.symm)⟩

lemma Triple.swap (h : Triple o x y z) : Triple o x z y := by
  obtain ⟨p, hxy, hxz, hyz⟩ := h
  refine ⟨p, hxz, hxy, ?_⟩
  rw [commD o z p, commD o p y, add_comm, commD o z y, hyz]

lemma Triple.rotate (h : Triple o x y z) : Triple o z x y := by
  obtain ⟨p, hxy, hxz, hyz⟩ := h
  refine ⟨p, ?_, ?_, hxy⟩
  · rw [commD o z p, commD o p x, add_comm, commD o z x, hxz]
  · rw [commD o z p, commD o p y, add_comm, commD o z y, hyz]

lemma triple (H : IsCATZero X) (o x y z : X) : Triple o x y z := by
  have hlast (h₁ : depth o x y ≤ depth o y z) (h₂ : depth o x z ≤ depth o y z) :
      Triple o x y z := by
    apply Triple.rotate
    apply deepest H
    · rwa [symmDepth o y x]
    · rwa [symmDepth o z x]
  rcases le_total (depth o x z) (depth o x y) with h | h
  · rcases le_total (depth o y z) (depth o x y) with k | k
    · exact deepest H h k
    · exact hlast k (h.trans k)
  · rcases le_total (depth o y z) (depth o x z) with k | k
    · exact (deepest H h ((symmDepth o z y).trans_le k)).swap
    · exact hlast (h.trans k) k

lemma median (H : IsCATZero X) (o : X) : IsMedian (D o) := by
  intro x y z
  obtain ⟨p, hxy, hxz, hyz⟩ := triple H o x y z
  refine ⟨p, ⟨hxy, hxz, hyz⟩, ?_⟩
  rintro q ⟨kxy, kxz, kyz⟩
  rw [commD o y p] at hyz
  rw [commD o y q] at kyz
  exact rigid H kxy (by linarith) (by linarith)

end RadialTree

open RadialTree

theorem OMA.solution : type_of% @OMA.S_mo_312297_c2.main := by
  intro X inst H o
  exact ⟨treeMetric H o, median H o, segments H o, dominates H o,
    fun _ _ h => along h, fun f hf => invariant f hf⟩
