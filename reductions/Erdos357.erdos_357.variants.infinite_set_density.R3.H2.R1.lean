import OMAReductions.R_Erdos357_erdos_357_variants_infinite_set_density_R3

-- Credit: @djinyus
-- Credit: @Ethant35 for the single-axis counting argument and the parent criterion
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e83de0500efe337dc7ce8cdac157168e0533b845/reductions/Erdos357.erdos_357.variants.infinite_set_density.R3.lean
-- Source: https://www.erdosproblems.com/357
/-
Every X rectangle base can be projected to a pair of Y indices. Distinct
bases cannot collide because X has distinct nonzero differences. Split the
projection by the orientation of the X pair. Two elementary packing bounds
force rectangular recurrence also on the Y side, with bounded (not
necessarily square) steps. Thus the remaining estimates only concern
four Y pairs, each itself witnessing an X rectangle of the prescribed shape.
-/

open Filter Finset
open scoped Classical
open OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3 (sections same_endpoints)

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3_H2_R1

private lemma small_gap {D n : ℕ} (hn : 4*D ≤ n) (S : Finset ℕ) (hs : S ⊆ range n)
    (large : n < 2*D*S.card) :
    ∃ x ∈ S, ∃ t ∈ Icc 1 (4*D), x+t ∈ S := by
  by_contra! h
  have far (x y : ℕ) (hx : x ∈ S) (hy : y ∈ S) (lt : x < y) : x+4*D < y := by
    by_contra! hle
    exact h x hx (y-x) (mem_Icc.mpr ⟨by omega,by omega⟩) (by rwa [Nat.add_sub_of_le lt.le])
  have pack : (S ×ˢ range (4*D)).card ≤ (range (n+4*D)).card := by
    apply card_le_card_of_injOn (fun p : ℕ × ℕ => p.1 + p.2)
    · intro p hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      exact mem_range.mpr (Nat.add_lt_add (mem_range.mp (hs hx)) (mem_range.mp hy))
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy eq
      simp only [Finset.mem_coe,mem_product,mem_range] at hx hy
      change x+i = y+j at eq
      rcases lt_trichotomy x y with lt|rfl|lt
      · have := far x y hx.1 hy.1 lt
        omega
      · exact Prod.ext rfl (Nat.add_left_cancel eq)
      · have := far y x hy.1 hx.1 lt
        omega
  rw [card_product,card_range,card_range] at pack
  nlinarith only [pack,large,hn]

private lemma dual_axis {n D : ℕ} (hd : 1 ≤ D) (hn : 4*D ≤ n)
    (A : Finset (ℕ × ℕ)) (ha : A ⊆ range n ×ˢ range n) (v : Bool)
    (hb : ∀ h ∈ Icc 1 (4*D), 2*D*(4*D) * (A.filter fun z =>
      (if v then (z.1,z.2+h) else (z.1+h,z.2)) ∈ A).card ≤ n*n) :
    D * A.card ≤ n*n := by
  let shift := fun (z : ℕ × ℕ) (h : ℕ) =>
    if v then (z.1,z.2+h) else (z.1+h,z.2)
  let hit := fun h => A.filter fun z => shift z h ∈ A
  let T := (Icc 1 (4*D)).biUnion hit
  have ht : 2*D * T.card ≤ n*n := by
    apply Nat.le_of_mul_le_mul_left (c := (4*D)) _ (by omega)
    calc
      (4*D) * (2*D*T.card) = 2*D*(4*D)*T.card := by ring
      _ ≤ 2*D*(4*D) * ∑ h ∈ Icc 1 (4*D), (hit h).card :=
        Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ ∑ _h ∈ Icc 1 (4*D), n*n := by rw [mul_sum]; exact sum_le_sum hb
      _ = (4*D) * (n*n) := by rw [sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel]
  have hrest : 2*D * (A \ T).card ≤ n*n := by
    apply sections (sdiff_subset.trans ha) v
    intro i _
    let pt := fun j : ℕ => if v then (i,j) else (j,i)
    let S := (range n).filter fun j => pt j ∈ A \ T
    by_contra! hlarge
    obtain ⟨x,hx,h,hh,hx'⟩ := small_gap hn S (filter_subset _ _) hlarge
    obtain ⟨hm, hbad⟩ := mem_sdiff.mp (mem_filter.mp hx).2
    have hm' : pt (x+h) ∈ A := (mem_sdiff.mp (mem_filter.mp hx').2).1
    have hstep : shift (pt x) h = pt (x+h) := by cases v <;> rfl
    exact hbad (mem_biUnion.mpr ⟨h,hh,mem_filter.mpr ⟨hm, hstep.symm ▸ hm'⟩⟩)
  have hs : A.card ≤ (A \ T).card + T.card := card_le_card_sdiff_add_card
  nlinarith only [Nat.mul_le_mul_left D hs, ht, hrest]

private lemma transfer {n h R : ℕ} {X Y : ℕ → ℕ}
    (hx : StrictMono X) (hn : 1 ≤ n)
    (ux : ∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
      X j + X k = X l + X i → i = k ∧ j = l)
    (A : Finset (ℕ × ℕ))
    (ha : A ⊆ ((range n) ×ˢ (range n)).filter fun z =>
      ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
        n ≤ R * (Nat.dist z.1 z.2 - Nat.dist u v)) :
    let U := fun (rev : Bool) => (range n ×ˢ range n).filter fun y =>
      ∃ z ∈ A, (if rev then z.2 else z.1) < (if rev then z.1 else z.2) ∧ X z.1 + Y y.1 + h^2 = X z.2 + Y y.2 ∧
        n ≤ R * (Nat.dist z.1 z.2 - Nat.dist y.1 y.2)
    A.card ≤ (U false).card + (U true).card := by
  intro U
  have pick : ∀ z ∈ A, ∃ y : ℕ × ℕ, y ∈ range n ×ˢ range n ∧
      X z.1 + Y y.1 + h^2 = X z.2 + Y y.2 ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist y.1 y.2) := by
    intro z hz
    obtain ⟨u,hu,v,hv,he⟩ := (mem_filter.mp (ha hz)).2
    exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,he⟩
  choose! f hf using pick
  have ne (z) (hz : z ∈ A) : z.1 ≠ z.2 := by
    intro eq
    have := (hf z hz).2.2
    rw [eq,Nat.dist_self,Nat.zero_sub,mul_zero] at this
    omega
  refine le_trans ?_ (card_union_le (U false) (U true))
  apply card_le_card_of_injOn f
  · intro z hz
    have b := hf z hz
    rcases lt_or_gt_of_ne (ne z hz) with lt|gt
    · exact mem_union_left _ (mem_filter.mpr ⟨b.1,z,hz,lt,b.2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨b.1,z,hz,gt,b.2⟩)
  · intro z hz w hw eq
    have iz := (mem_filter.mp (ha hz)).1
    have iw := (mem_filter.mp (ha hw)).1
    simp only [mem_product,mem_range] at iz iw
    have ez := (hf z hz).2.1
    have ew := (hf w hw).2.1
    rw [eq] at ez
    have both := same_endpoints hx ux iz.1 iz.2 iw.1 iw.2 (ne z hz) (by omega)
    exact Prod.ext both.1 both.2

/-- Four witnesses of increasing X bases form a rectangle in the Y indices. -/
def H1 : Prop := ∀ C h R D a b p q : ℕ, 1 ≤ h → 1 ≤ a → 1 ≤ b → 1 ≤ p → 1 ≤ q → ∀ᶠ n : ℕ in atTop,
  ∀ X Y : ℕ → ℕ, StrictMono X → StrictMono Y →
  StrictMono (fun i => X (i+1) - X i) → StrictMono (fun i => Y (i+1) - Y i) →
  (∃ M : ℕ, M ≤ C*n ∧ ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
    M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n) →
  (∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    X i + Y j = X k + Y l → i = k ∧ j = l) →
  (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
    X j + X k = X l + X i → i = k ∧ j = l) →
  (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
    Y j + Y k = Y l + Y i → i = k ∧ j = l) →
  let S := ((range n) ×ˢ (range n)).filter fun z =>
    ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist u v)
  let T := S.filter fun z => (z.1+a^2,z.2) ∈ S
  let A := T.filter fun z => (z.1,z.2+b^2) ∈ T
  let U := (range n ×ˢ range n).filter fun y =>
    ∃ z ∈ A, z.1 < z.2 ∧ X z.1 + Y y.1 + h^2 = X z.2 + Y y.2 ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist y.1 y.2)
  let W := U.filter fun y => (y.1+p,y.2) ∈ U
  D * (W.filter fun y => (y.1,y.2+q) ∈ W).card ≤ n*n

/-- Four witnesses of decreasing X bases form a rectangle in the Y indices. -/
def H2 : Prop := ∀ C h R D a b p q : ℕ, 1 ≤ h → 1 ≤ a → 1 ≤ b → 1 ≤ p → 1 ≤ q → ∀ᶠ n : ℕ in atTop,
  ∀ X Y : ℕ → ℕ, StrictMono X → StrictMono Y →
  StrictMono (fun i => X (i+1) - X i) → StrictMono (fun i => Y (i+1) - Y i) →
  (∃ M : ℕ, M ≤ C*n ∧ ∀ i < n, n ≤ X (i+1) - X i ∧ X (i+1) - X i ≤ M ∧
    M+n ≤ Y (i+1) - Y i ∧ Y (i+1) - Y i ≤ C*n) →
  (∀ i j k l : ℕ, i < n → j < n → k < n → l < n →
    X i + Y j = X k + Y l → i = k ∧ j = l) →
  (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
    X j + X k = X l + X i → i = k ∧ j = l) →
  (∀ i j k l : ℕ, i < j → j < n → k < l → l < n →
    Y j + Y k = Y l + Y i → i = k ∧ j = l) →
  let S := ((range n) ×ˢ (range n)).filter fun z =>
    ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist u v)
  let T := S.filter fun z => (z.1+a^2,z.2) ∈ S
  let A := T.filter fun z => (z.1,z.2+b^2) ∈ T
  let U := (range n ×ˢ range n).filter fun y =>
    ∃ z ∈ A, z.2 < z.1 ∧ X z.1 + Y y.1 + h^2 = X z.2 + Y y.2 ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist y.1 y.2)
  let W := U.filter fun y => (y.1+p,y.2) ∈ U
  D * (W.filter fun y => (y.1,y.2+q) ∈ W).card ≤ n*n

theorem main : H1 → H2 → OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3.H2 := by
  intro h1 h2 C h R D a b hh ha hb
  by_cases hd : D = 0
  · subst D
    exact Eventually.of_forall (fun n X Y _ _ _ _ _ _ _ _ => by simp)
  let E := 2*D
  let K := 4*E
  let F := 2*E*K
  let L := 4*F
  let G := 2*F*L
  have he : 1 ≤ E := by unfold E; omega
  have hk : 1 ≤ K := by unfold K; omega
  have hf : 1 ≤ F := by unfold F; change 0 < 2*E*K; positivity
  let B := Icc 1 K ×ˢ Icc 1 L
  choose N hN using fun p : ℕ × ℕ => eventually_atTop.mp
    ((h1 C h R G a b (max p.1 1) (max p.2 1) hh ha hb (by omega) (by omega)).and
     (h2 C h R G a b (max p.1 1) (max p.2 1) hh ha hb (by omega) (by omega)))
  filter_upwards [eventually_ge_atTop (B.sup N), eventually_ge_atTop K,
    eventually_ge_atTop L] with n hn hkn hln
  intro X Y hx hy hcx hcy hg hi ux uy
  let S := ((range n) ×ˢ (range n)).filter fun z =>
    ∃ u ∈ range n, ∃ v ∈ range n, X z.1 + Y u + h^2 = X z.2 + Y v ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist u v)
  let T := S.filter fun z => (z.1+a^2,z.2) ∈ S
  let A := T.filter fun z => (z.1,z.2+b^2) ∈ T
  let U := fun (rev : Bool) => (range n ×ˢ range n).filter fun y =>
    ∃ z ∈ A, (if rev then z.2 else z.1) < (if rev then z.1 else z.2) ∧ X z.1 + Y y.1 + h^2 = X z.2 + Y y.2 ∧
      n ≤ R * (Nat.dist z.1 z.2 - Nat.dist y.1 y.2)
  have size : A.card ≤ (U false).card + (U true).card :=
    transfer (h := h) (R := R) (Y := Y) hx (hk.trans hkn) ux A
      (show A ⊆ S from (filter_subset _ _).trans (filter_subset _ _))
  have small (rev : Bool) :
      E * (U rev).card ≤ n*n := by
    refine dual_axis he hkn (U rev) (filter_subset _ _) false ?_
    intro p hₚ
    refine dual_axis hf hln _ ((filter_subset _ _).trans (filter_subset _ _)) true ?_
    intro q hq
    have mem : (p,q) ∈ B := mem_product.mpr ⟨hₚ,hq⟩
    have good := hN (p,q) n ((Finset.le_sup (f := N) mem).trans hn)
    simp only [max_eq_left (mem_Icc.mp hₚ).1,max_eq_left (mem_Icc.mp hq).1] at good
    cases rev
    · exact good.1 X Y hx hy hcx hcy hg hi ux uy
    · exact good.2 X Y hx hy hcx hcy hg hi ux uy
  have inc := small false
  have dec := small true
  change D*A.card ≤ n*n
  unfold E at inc dec
  nlinarith only [Nat.mul_le_mul_left D size,inc,dec]

end OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R3_H2_R1
