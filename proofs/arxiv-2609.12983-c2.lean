import OMAStatements.S_arxiv_2609_12983_c2
import Mathlib

namespace XTam
open OMA.S_arxiv_2609_12983_c2

section lattice
variable {L : Type} [Lattice L]

lemma exists_label [Finite L] (h : Semidistributive L) {a b : L} (hab : a ⋖ b) : ∃ j, Label a b j := by
  have hfin : ({z : L | z ⊔ a = b}).Finite := Set.toFinite _
  obtain ⟨m, hm⟩ := hfin.exists_minimal ⟨b, by simpa using hab.le⟩
  refine ⟨m, hab, hm.prop, fun z hz => ?_⟩
  have h1 : m ⊓ z ∈ {z : L | z ⊔ a = b} := by
    have e1 : a ⊔ m = b := by rw [sup_comm]; exact hm.prop
    have e2 : a ⊔ z = b := by rw [sup_comm]; exact hz
    have := h.1 a m z (e1.trans e2.symm)
    change m ⊓ z ⊔ a = b
    rw [sup_comm, this, e1]
  exact (hm.le_of_le h1 inf_le_left).trans inf_le_right

lemma up_inj {a b b' j : L} (h : Label a b j) (h' : Label a b' j) : b = b' :=
  h.2.1.symm.trans h'.2.1

lemma down_inj {a a' b j : L} (h : Label a b j) (h' : Label a' b j) : a = a' := by
  by_contra hne
  have h1 : a ⊔ a' = b := by
    have hle : a ⊔ a' ≤ b := sup_le h.1.le h'.1.le
    rcases h.1.eq_or_eq le_sup_left hle with h2 | h2
    · have h3 : a' ≤ a := by rw [← h2]; exact le_sup_right
      rcases h'.1.eq_or_eq h3 h.1.le with h4 | h4
      · exact absurd h4 hne
      · exact absurd h4 h.1.ne
    · exact h2
  have h2 : j ≤ a' := h.2.2 (by change a' ⊔ a = b; rw [sup_comm]; exact h1)
  have h3 : j ⊔ a' = b := h'.2.1
  rw [sup_eq_right.2 h2] at h3
  exact h'.1.ne h3

lemma label_le {a b j : L} (h : Label a b j) : j ≤ b := by
  rw [← h.2.1]; exact le_sup_left

lemma le_of_down [Finite L] (h : Semidistributive L) {x y : L}
    (hj : ∀ j, (∃ a, Label a x j) → j ≤ y) : x ≤ y := by
  by_contra hxy
  have h1 : x ⊓ y < x := inf_lt_left.2 hxy
  obtain ⟨a, ha, hax⟩ := exists_le_covBy_of_lt h1
  obtain ⟨j, hl⟩ := exists_label h hax
  have h2 : j ≤ a := (le_inf (label_le hl) (hj j ⟨a, hl⟩)).trans ha
  have h3 := hl.2.1
  change j ⊔ a = x at h3
  rw [sup_eq_right.2 h2] at h3
  exact hax.ne h3

lemma down_set_inj [Finite L] (h : Semidistributive L) {x y : L}
    (hj : ∀ j, (∃ a, Label a x j) ↔ ∃ a, Label a y j) : x = y :=
  le_antisymm
    (le_of_down h fun j hx => by obtain ⟨a, ha⟩ := (hj j).1 hx; exact label_le ha)
    (le_of_down h fun j hx => by obtain ⟨a, ha⟩ := (hj j).2 hx; exact label_le ha)

/-- the strict lower bound of a label -/
lemma inf_label {a b j : L} (h : Label a b j) {z : L} (hz : z ≤ j) (hz' : ¬ j ≤ z) : z ≤ a := by
  have h1 : z ⊔ a ≤ b := sup_le (hz.trans (label_le h)) h.1.le
  rcases h.1.eq_or_eq le_sup_right h1 with h2 | h2
  · rw [← h2]; exact le_sup_left
  · exact absurd (h.2.2 h2) hz'

/-- the dual label -/
def CoLabel (a b m : L) : Prop := a ⋖ b ∧ IsGreatest {z : L | z ⊓ b = a} m

lemma kappa_le (h : Semidistributive L) {a b a' b' j m m' : L} (h1 : Label a b j) (h2 : Label a' b' j)
    (c1 : CoLabel a b m) (c2 : CoLabel a' b' m') : m' ≤ m := by
  have key : ∀ {a b m : L}, Label a b j → CoLabel a b m → ¬ j ≤ m ∧ j ⊓ m = j ⊓ a := by
    intro a b m h c
    have hc : m ⊓ b = a := c.2.1
    have ham : a ≤ m := by rw [← hc]; exact inf_le_left
    have h3 : ¬ j ≤ m := by
      intro hj
      have : j ≤ a := by rw [← hc]; exact le_inf hj (label_le h)
      have h4 : j ⊔ a = b := h.2.1
      rw [sup_eq_right.2 this] at h4
      exact h.1.ne h4
    refine ⟨h3, le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ ham)⟩
    exact inf_label h inf_le_left fun hj => h3 (hj.trans inf_le_right)
  have e : j ⊓ a = j ⊓ a' := by
    have n1 : ¬ j ≤ a := fun hj => (key h1 c1).1 (hj.trans (by rw [← show m ⊓ b = a from c1.2.1]; exact inf_le_left))
    have n2 : ¬ j ≤ a' := fun hj => (key h2 c2).1 (hj.trans (by rw [← show m' ⊓ b' = a' from c2.2.1]; exact inf_le_left))
    apply le_antisymm
    · exact le_inf inf_le_left (inf_label h2 inf_le_left fun hj => n1 (hj.trans inf_le_right))
    · exact le_inf inf_le_left (inf_label h1 inf_le_left fun hj => n2 (hj.trans inf_le_right))
  have e1 := h.2 j m m' (by rw [(key h1 c1).2, (key h2 c2).2, e])
  have hnj : ¬ j ≤ m ⊔ m' := by
    intro hj
    rw [inf_eq_left.2 hj] at e1
    exact (key h1 c1).1 (by rw [e1]; exact inf_le_right)
  have hc : m ⊓ b = a := c1.2.1
  have h4 : a ≤ (m ⊔ m') ⊓ b :=
    le_inf ((by rw [← hc]; exact inf_le_left : a ≤ m).trans le_sup_left) h1.1.le
  have h5 : (m ⊔ m') ⊓ b = a := by
    rcases h1.1.eq_or_eq h4 inf_le_right with h6 | h6
    · exact h6
    · exact absurd ((label_le h1).trans (inf_eq_right.1 h6)) hnj
  exact le_sup_right.trans (c1.2.2 h5)

lemma kappa (h : Semidistributive L) {a b a' b' j m m' : L} (h1 : Label a b j) (h2 : Label a' b' j)
    (c1 : CoLabel a b m) (c2 : CoLabel a' b' m') : m = m' :=
  le_antisymm (kappa_le h h2 h1 c2 c1) (kappa_le h h1 h2 c1 c2)

lemma sd_dual (h : Semidistributive L) : Semidistributive Lᵒᵈ := ⟨h.2, h.1⟩

lemma colabel_iff {a b m : L} :
    CoLabel a b m ↔ Label (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual m) := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.toDual, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.ofDual, h2, h3⟩

lemma colabel_label {a b m : L} :
    CoLabel (OrderDual.toDual b) (OrderDual.toDual a) (OrderDual.toDual m) ↔ Label a b m := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.ofDual, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1.toDual, h2, h3⟩

lemma kappa' (h : Semidistributive L) {a b a' b' j j' m : L} (h1 : Label a b j) (h2 : Label a' b' j')
    (c1 : CoLabel a b m) (c2 : CoLabel a' b' m) : j = j' :=
  kappa (sd_dual h) (colabel_iff.1 c1) (colabel_iff.1 c2) (colabel_label.2 h1) (colabel_label.2 h2)

lemma exists_colabel [Finite L] (h : Semidistributive L) {a b : L} (hab : a ⋖ b) : ∃ m, CoLabel a b m := by
  have : Finite Lᵒᵈ := ‹Finite L›
  obtain ⟨m, hm⟩ := exists_label (sd_dual h) hab.toDual
  exact ⟨OrderDual.ofDual m, colabel_iff.2 hm⟩

/-- Rowmotion of the dual lattice is the inverse of rowmotion. -/
lemma row_dual [Finite L] (h : Semidistributive L) (r s : Equiv.Perm L) (hr : IsRowmotion r)
    (hs : ∀ x m : L, (∃ y, CoLabel y x m) ↔ ∃ y, CoLabel (s x) y m) (x : L) : r (s x) = x := by
  apply down_set_inj h
  intro j
  rw [← hr (s x) j]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨m, hm⟩ := exists_colabel h hb.1
    obtain ⟨y, hy⟩ := (hs x m).2 ⟨b, hm⟩
    obtain ⟨j', hj'⟩ := exists_label h hy.1
    exact ⟨y, by rwa [kappa' h hb hj' hm hy]⟩
  · rintro ⟨y, hy⟩
    obtain ⟨m, hm⟩ := exists_colabel h hy.1
    obtain ⟨b, hb⟩ := (hs x m).1 ⟨y, hm⟩
    obtain ⟨j', hj'⟩ := exists_label h hb.1
    exact ⟨b, by rwa [kappa' h hy hj' hm hb]⟩

lemma up_down [Finite L] (h : Semidistributive L) (r : Equiv.Perm L) (hr : IsRowmotion r) (x : L) :
    {y : L | x ⋖ y}.ncard = downDegree (r x) := by
  have h1 : {y : L | x ⋖ y}.ncard = {j : L | ∃ y, Label x y j}.ncard := by
    choose! g hg using fun (y : L) (hy : x ⋖ y) => exists_label h hy
    have : {j : L | ∃ y, Label x y j} = g '' {y : L | x ⋖ y} := by
      ext j
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, hy.1, (hg y hy.1).2.unique hy.2⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hg y hy⟩
    rw [this, Set.InjOn.ncard_image]
    intro y hy y' hy' e
    have h2 := hg y' hy'
    rw [← show g y = g y' from e] at h2
    exact up_inj (hg y hy) h2
  have h2 : downDegree (r x) = {j : L | ∃ y, Label y (r x) j}.ncard := by
    unfold downDegree
    choose! g hg using fun (y : L) (hy : y ⋖ r x) => exists_label h hy
    have : {j : L | ∃ y, Label y (r x) j} = g '' {y : L | y ⋖ r x} := by
      ext j
      constructor
      · rintro ⟨y, hy⟩
        exact ⟨y, hy.1, (hg y hy.1).2.unique hy.2⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hg y hy⟩
    rw [this, Set.InjOn.ncard_image]
    intro y hy y' hy' e
    have h2 := hg y' hy'
    rw [← show g y = g y' from e] at h2
    exact down_inj (hg y hy) h2
  rw [h1, h2]
  congr 1
  ext j
  exact hr x j

end lattice

/-- a bijection that reverses every cycle -/
lemma reverse {A : Type} (r : Equiv.Perm A) :
    ∃ σ : Equiv.Perm A, (∀ x, σ (r x) = r⁻¹ (σ x)) ∧ ∀ x, r.SameCycle x (σ x) := by
  let st : Setoid A := Equiv.Perm.SameCycle.setoid r
  let rep : A → A := fun x => (Quotient.mk st x).out
  have hrep : ∀ x, r.SameCycle (rep x) x := fun x => Quotient.exact (Quotient.out_eq (Quotient.mk st x))
  have hrepeq : ∀ x y, r.SameCycle x y → rep x = rep y := fun x y h => by
    have : Quotient.mk st x = Quotient.mk st y := Quotient.sound h
    simp only [rep, this]
  choose k hk using hrep
  let σ : A → A := fun x => (r ^ (-k x)) (rep x)
  have hσ : ∀ x (n : ℤ), σ ((r ^ n) (rep x)) = (r ^ (-n)) (rep x) := by
    intro x n
    have h1 : rep ((r ^ n) (rep x)) = rep x :=
      hrepeq _ _ ((show r.SameCycle (rep x) ((r ^ n) (rep x)) from ⟨n, rfl⟩).symm.trans ⟨k x, hk x⟩)
    have h2 := hk ((r ^ n) (rep x))
    rw [h1] at h2
    change (r ^ (-k ((r ^ n) (rep x)))) (rep ((r ^ n) (rep x))) = _
    rw [h1]
    generalize k ((r ^ n) (rep x)) = l at h2
    have h3 := congrArg (r ^ (-l - n)) h2
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← zpow_add, ← zpow_add] at h3
    rw [show -l - n + l = -n by ring, show -l - n + n = -l by ring] at h3
    exact h3.symm
  have hσx : ∀ x, σ x = (r ^ (-k x)) (rep x) := fun x => rfl
  have hinv : ∀ x, σ (σ x) = x := by
    intro x
    rw [hσx x, hσ, neg_neg, hk]
  refine ⟨⟨σ, σ, hinv, hinv⟩, ?_, ?_⟩
  · intro x
    change σ (r x) = r⁻¹ (σ x)
    have h1 : r x = (r ^ (1 + k x)) (rep x) := by rw [zpow_add, Equiv.Perm.mul_apply, hk, zpow_one]
    rw [h1, hσ, hσx, neg_add, zpow_add, Equiv.Perm.mul_apply, zpow_neg_one]
  · intro x
    exact (show r.SameCycle (rep x) x from ⟨k x, hk x⟩).symm.trans ⟨-k x, rfl⟩

lemma core {L₁ L₂ : Type} [Fintype L₁] [Fintype L₂] [Lattice L₁] [Lattice L₂] (h : Semidistributive L₁)
    (θ : L₁ ≃ L₂) (hθ : ∀ a b, a ≤ b ↔ θ b ≤ θ a) (r₁ : Equiv.Perm L₁) (r₂ : Equiv.Perm L₂)
    (h₁ : IsRowmotion r₁) (h₂ : IsRowmotion r₂) :
    ∃ Φ : L₁ ≃ L₂, (∀ x, Φ (r₁ x) = r₂ (Φ x)) ∧
      ∀ x, ∑ y ∈ orbit r₁ x, downDegree y = ∑ y ∈ orbit r₁ x, downDegree (Φ y) := by
  have hlt : ∀ a b, a < b ↔ θ b < θ a := fun a b => by
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hθ a b, hθ b a]
  have hcov : ∀ a b, a ⋖ b ↔ θ b ⋖ θ a := by
    intro a b
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(hlt _ _).1 h1, fun c hc hc' => ?_⟩
      obtain ⟨c, rfl⟩ := θ.surjective c
      exact h2 ((hlt _ _).2 hc') ((hlt _ _).2 hc)
    · rintro ⟨h1, h2⟩
      exact ⟨(hlt _ _).2 h1, fun c hc hc' => h2 ((hlt _ _).1 hc') ((hlt _ _).1 hc)⟩
  have hinf : ∀ a b, θ (a ⊓ b) = θ a ⊔ θ b := by
    intro a b
    apply le_antisymm
    · obtain ⟨c, hc⟩ := θ.surjective (θ a ⊔ θ b)
      rw [← hc, ← hθ]
      exact le_inf ((hθ _ _).2 (by rw [hc]; exact le_sup_left)) ((hθ _ _).2 (by rw [hc]; exact le_sup_right))
    · exact sup_le ((hθ _ _).1 inf_le_left) ((hθ _ _).1 inf_le_right)
  have hlab : ∀ a b m, CoLabel a b m ↔ Label (θ b) (θ a) (θ m) := by
    intro a b m
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(hcov _ _).1 h1, ?_, ?_⟩
      · change θ m ⊔ θ b = θ a
        rw [← hinf]; exact congrArg θ h2
      · intro z hz
        obtain ⟨z, rfl⟩ := θ.surjective z
        rw [← hθ]
        apply h3
        change θ z ⊔ θ b = θ a at hz
        rw [← hinf] at hz
        exact θ.injective hz
    · rintro ⟨h1, h2, h3⟩
      refine ⟨(hcov _ _).2 h1, ?_, ?_⟩
      · change θ m ⊔ θ b = θ a at h2
        rw [← hinf] at h2
        exact θ.injective h2
      · intro z hz
        rw [hθ]
        apply h3
        change θ z ⊔ θ b = θ a
        rw [← hinf]; exact congrArg θ hz
  let s : Equiv.Perm L₁ := (θ.trans r₂).trans θ.symm
  have hsθ : ∀ x, θ (s x) = r₂ (θ x) := fun x => by simp [s]
  have hinv : ∀ x, r₁ (s x) = x := by
    apply row_dual h r₁ s h₁
    intro x m
    have := h₂ (θ x) (θ m)
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := this.1 ⟨_, (hlab _ _ _).1 hy⟩
      obtain ⟨b, rfl⟩ := θ.surjective b
      rw [← hsθ] at hb
      exact ⟨b, (hlab _ _ _).2 hb⟩
    · rintro ⟨y, hy⟩
      have h3 := (hlab _ _ _).1 hy
      rw [hsθ] at h3
      obtain ⟨b, hb⟩ := this.2 ⟨_, h3⟩
      obtain ⟨b, rfl⟩ := θ.surjective b
      exact ⟨b, (hlab _ _ _).2 hb⟩
  have hs : ∀ x, s x = r₁⁻¹ x := fun x => by
    rw [Equiv.Perm.eq_inv_iff_eq]; exact hinv x
  obtain ⟨σ, hσ, hσc⟩ := reverse r₁
  have hdeg : ∀ y, downDegree (θ y) = {z : L₁ | y ⋖ z}.ncard := by
    intro y
    unfold downDegree
    rw [← Set.ncard_image_of_injective _ θ.injective]
    congr 1
    ext z
    obtain ⟨z, rfl⟩ := θ.surjective z
    simp only [Set.mem_ofPred_eq, Set.mem_image, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    exact (hcov _ _).symm
  refine ⟨σ.trans θ, fun x => ?_, fun x => ?_⟩
  · simp only [Equiv.trans_apply]
    rw [hσ, ← hs, hsθ]
  · simp only [Equiv.trans_apply, hdeg, up_down h r₁ h₁]
    symm
    refine Finset.sum_equiv (σ.trans r₁) ?_ (fun _ _ => rfl)
    intro y
    simp only [orbit, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply,
      Equiv.Perm.sameCycle_apply_right]
    exact ⟨fun hy => hy.trans (hσc y), fun hy => hy.trans (hσc y).symm⟩

/-! ### the polyomino side -/

lemma mem_rot {F : Finset (ℤ × ℤ)} {i j : ℤ} : (i, j) ∈ rotated F ↔ (-i - 1, -j - 1) ∈ F := by
  simp only [rotated, Finset.mem_image, Prod.mk.injEq, Prod.exists]
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    rwa [show -i - 1 = a by omega, show -j - 1 = b by omega]
  · intro h
    exact ⟨_, _, h, by omega, by omega⟩

lemma rot_rot (F : Finset (ℤ × ℤ)) : rotated (rotated F) = F := by
  ext ⟨i, j⟩
  rw [mem_rot, mem_rot, show - (-i - 1) - 1 = i by ring, show - (-j - 1) - 1 = j by ring]

lemma moon_rot {F : Finset (ℤ × ℤ)} (h : IsMoon F) : IsMoon (rotated F) := by
  obtain ⟨⟨⟨a, b⟩, h0⟩, h1, h2, h3⟩ := h
  refine ⟨⟨(-a - 1, -b - 1), ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_rot, show - (-a - 1) - 1 = a by ring, show - (-b - 1) - 1 = b by ring]; exact h0
  · intro i i' k j hi hi' h4 h5
    rw [mem_rot] at *
    exact h1 _ _ _ _ hi' hi (by omega) (by omega)
  · intro i j j' k hi hi' h4 h5
    rw [mem_rot] at *
    exact h2 _ _ _ _ hi' hi (by omega) (by omega)
  · intro i i'
    rcases h3 (-i - 1) (-i' - 1) with h | h
    · left; intro j hj; rw [mem_rot] at *; exact h _ hj
    · right; intro j hj; rw [mem_rot] at *; exact h _ hj

lemma points_rot {F : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (h : p ∈ points F) : -p ∈ points (rotated F) := by
  obtain ⟨⟨a, b⟩, hc, h1, h2⟩ := h
  refine ⟨(-a - 1, -b - 1), ?_, ?_, ?_⟩
  · rw [mem_rot, show - (-a - 1) - 1 = a by ring, show - (-b - 1) - 1 = b by ring]; exact hc
  · simp only [Prod.fst_neg] at *; omega
  · simp only [Prod.snd_neg] at *; omega

lemma sw_rot {F : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (h : SWIn (rotated F) p q) : SWIn F (-q) (-p) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, by simpa using h2, fun i j a1 a2 a3 a4 => ?_⟩
  simp only [Prod.fst_neg, Prod.snd_neg] at *
  have := h3 (-i - 1) (-j - 1) (by omega) (by omega) (by omega) (by omega)
  rwa [mem_rot, show - (-i - 1) - 1 = i by ring, show - (-j - 1) - 1 = j by ring] at this

lemma compat_rot {F : Finset (ℤ × ℤ)} {T : Set (ℤ × ℤ)} (h : Compatible F T) :
    Compatible (rotated F) (-T) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hsw => h.2 _ hq _ hp (sw_rot hsw)⟩
  have := points_rot (h.1 hp)
  rwa [neg_neg] at this

lemma compat_rot' {F : Finset (ℤ × ℤ)} {T : Set (ℤ × ℤ)} (h : Compatible (rotated F) T) :
    Compatible F (-T) := by
  have := compat_rot h
  rwa [rot_rot] at this

lemma max_rot {F : Finset (ℤ × ℤ)} {T : Set (ℤ × ℤ)} (h : Maximal (Compatible F) T) :
    Maximal (Compatible (rotated F)) (-T) := by
  refine ⟨compat_rot h.1, fun T' hT' hle => ?_⟩
  have := h.2 (compat_rot' hT') (Set.neg_subset.1 hle)
  have h2 : -T'  ≤ T := this
  intro x hx
  exact h2 (by simpa using hx)

def treeRot (F : Finset (ℤ × ℤ)) : CTree F ≃ CTree (rotated F) where
  toFun T := ⟨-T.1, max_rot T.2⟩
  invFun T := ⟨-T.1, by have := max_rot T.2; rwa [rot_rot] at this⟩
  left_inv T := Subtype.ext (neg_neg T.1)
  right_inv T := Subtype.ext (neg_neg T.1)

lemma rotation_rot {F : Finset (ℤ × ℤ)} (T T' : CTree F) :
    Rotation T T' ↔ Rotation (treeRot F T') (treeRot F T) := by
  have hdiff : ∀ (A : Set (ℤ × ℤ)) (q : ℤ × ℤ), (-A) \ {-q} = -(A \ {q}) := by
    intro A q; ext x
    simp only [Set.mem_sdiff, Set.mem_neg, Set.mem_singleton_iff]
    rw [neg_eq_iff_eq_neg]
  constructor
  · rintro ⟨q, q', h1, h2, h3, h4, h5, h6, h7⟩
    have h5' : (q.1, q'.2) ∈ T'.1 := by
      have : (q.1, q'.2) ∈ T.1 \ {q} := ⟨h5, fun h => by
        have := congrArg Prod.snd (Set.mem_singleton_iff.1 h); simp only at this; omega⟩
      rw [h7] at this; exact this.1
    have h6' : (q'.1, q.2) ∈ T'.1 := by
      have : (q'.1, q.2) ∈ T.1 \ {q} := ⟨h6, fun h => by
        have := congrArg Prod.fst (Set.mem_singleton_iff.1 h); simp only at this; omega⟩
      rw [h7] at this; exact this.1
    refine ⟨-q', -q, by simpa using h1, by simpa using h2, ?_, ?_, ?_, ?_, ?_⟩
    · change - -q' ∈ T'.1; rwa [neg_neg]
    · change - -q ∈ T.1; rwa [neg_neg]
    · change -((-q').1, (-q).2) ∈ T'.1; simpa using h6'
    · change -((-q).1, (-q').2) ∈ T'.1; simpa using h5'
    · change (-T'.1) \ {-q'} = (-T.1) \ {-q}
      rw [hdiff, hdiff, h7]
  · rintro ⟨q, q', h1, h2, h3, h4, h5, h6, h7⟩
    change -q ∈ T'.1 at h3
    change -q' ∈ T.1 at h4
    change -(q.1, q'.2) ∈ T'.1 at h5
    change -(q'.1, q.2) ∈ T'.1 at h6
    have h7' : T'.1 \ {-q} = T.1 \ {-q'} := by
      change (-T'.1) \ {q} = (-T.1) \ {q'} at h7
      rw [← neg_neg q, ← neg_neg q', hdiff, hdiff] at h7
      simpa using congrArg (fun A => -A) h7
    have h5' : -(q.1, q'.2) ∈ T.1 := by
      have : -(q.1, q'.2) ∈ T'.1 \ {-q} := ⟨h5, fun h => by
        have := congrArg Prod.snd (Set.mem_singleton_iff.1 h); simp at this; omega⟩
      rw [h7'] at this; exact this.1
    have h6' : -(q'.1, q.2) ∈ T.1 := by
      have : -(q'.1, q.2) ∈ T'.1 \ {-q} := ⟨h6, fun h => by
        have := congrArg Prod.fst (Set.mem_singleton_iff.1 h); simp at this; omega⟩
      rw [h7'] at this; exact this.1
    exact ⟨-q', -q, by simpa using h1, by simpa using h2, h4, h3, by simpa using h6', by simpa using h5', h7'.symm⟩

end XTam

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_12983_c2.main := by
  intro F hF L₁ L₂ _ _ _ _ ⟨e₁, h₁⟩ ⟨e₂, h₂⟩ hsd r₁ r₂ hr₁ hr₂
  refine ⟨XTam.moon_rot hF, ?_⟩
  refine XTam.core hsd ((e₁.trans (XTam.treeRot F)).trans e₂.symm) ?_ r₁ r₂ hr₁ hr₂
  intro a b
  rw [h₁, h₂]
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  have hgen : ∀ {A B : Type} (f : A ≃ B) (R : A → A → Prop) (R' : B → B → Prop),
      (∀ x y, R x y ↔ R' (f y) (f x)) → ∀ x y, Relation.ReflTransGen R x y → Relation.ReflTransGen R' (f y) (f x) := by
    intro A B f R R' h x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ h2 ih => exact .head ((h _ _).1 h2) ih
  constructor
  · exact hgen _ _ _ XTam.rotation_rot _ _
  · intro h
    have h0 : ∀ x y : OMA.S_arxiv_2609_12983_c2.CTree (OMA.S_arxiv_2609_12983_c2.rotated F),
        OMA.S_arxiv_2609_12983_c2.Rotation x y ↔
          OMA.S_arxiv_2609_12983_c2.Rotation ((XTam.treeRot F).symm y) ((XTam.treeRot F).symm x) := by
      intro x y
      rw [XTam.rotation_rot ((XTam.treeRot F).symm y) ((XTam.treeRot F).symm x),
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have := hgen (XTam.treeRot F).symm _ _ h0 _ _ h
    simpa using this
