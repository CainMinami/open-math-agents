import OMAReductions.R_mse_253518_c2_R1_H1_R1_H1_R1

-- Credit: @charlesbreeze with OpenAI GPT-6
-- Credit: @jgsuresh for the cyclic fan reduction and no-pinch formulation
-- Credit: @mikkolaaks0 for the flags and @bigdegenenergy for the geometric realization
-- Credit: @Genbox with Codex gpt-6.2 for the original formalization
-- Source: https://math.stackexchange.com/questions/253518
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/422169
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mse-253518-c2.R1.H1.R1.H1.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1cabc5ee196895d1d138b4a06500f3131a277bb1/reductions/mse-253518-c2.R1.H1.R1.H1.R1.lean

namespace CornerSeparation

open OMA.S_mse_253518_c2 Filter Topology

/-!
A potential on lattice vertices encodes an occupied walk from p to q.
Across exposed vertical sides it has zero increment. Across exposed
horizontal sides the increment records the two upward rays from p and q.
This construction uses only the cut condition on occupied cells.
-/

private def ray (p : Cell) (x y : ℤ) : ℤ :=
  if x = p.1 ∧ p.2 < y then 1 else 0

private def Walk (A : Finset Cell) (p q : Cell) (f : ℤ → ℤ → ℤ) : Prop :=
  (∀ x y : ℤ, (x, y) ∉ A ∨ (x, y - 1) ∉ A →
    f (x+1) y - f x y = ray q x y - ray p x y) ∧
  (∀ x y : ℤ, (x, y) ∉ A ∨ (x - 1, y) ∉ A → f x (y+1) = f x y)

variable {A : Finset Cell} {p q r : Cell} {f g : ℤ → ℤ → ℤ}

private lemma Walk.reverse (h : Walk A p q f) : Walk A q p (fun x y => -f x y) :=
  ⟨fun x y he => by dsimp only; have := h.1 x y he; omega,
    fun x y he => congrArg Neg.neg (h.2 x y he)⟩

private lemma Walk.join (h : Walk A p q f) (k : Walk A q r g) :
    Walk A p r (fun x y => f x y + g x y) :=
  ⟨fun x y he => by dsimp only; have := h.1 x y he; have := k.1 x y he; omega,
    fun x y he => congr_arg₂ (·+·) (h.2 x y he) (k.2 x y he)⟩

private lemma rightStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a+1,b) ∈ A) :
    Walk A (a,b) (a+1,b) (fun x y => -ray (a+1,b) x y) := by
  refine ⟨fun x y _ => ?_, fun x y he => ?_⟩
  · simp [ray]
    split_ifs <;> omega
  · have : ¬(x = a+1 ∧ y = b) := by
      rintro ⟨rfl,rfl⟩
      simp [hp, hq] at he
    simp only [ray]
    split_ifs <;> omega

private lemma upStep {a b : ℤ} (hp : (a,b) ∈ A) (hq : (a,b+1) ∈ A) :
    Walk A (a,b) (a,b+1) (fun _ _ => 0) := by
  refine ⟨fun x y he => ?_, fun _ _ _ => rfl⟩
  have : ¬(x = a ∧ y = b+1) := by
    rintro ⟨rfl,rfl⟩
    simp [hp, hq] at he
  simp only [ray]
  split_ifs <;> omega

private lemma oneStep (hp : p ∈ A) (hq : q ∈ A)
    (ha : |p.1-q.1| + |p.2-q.2| = 1) : ∃ g, Walk A p q g := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  simp only [abs_eq_max_neg] at ha
  rcases (show (c = a+1 ∧ d = b) ∨ (a = c+1 ∧ b = d) ∨ (c = a ∧ d = b+1) ∨ (a = c ∧ b = d+1)
    by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  exacts [⟨_, rightStep hp hq⟩, ⟨_, (rightStep hq hp).reverse⟩, ⟨_, upStep hp hq⟩,
    ⟨_, (upStep hq hp).reverse⟩]

private lemma walkExists (hc : edgeConnected A) (hp : p ∈ A) (ht : q ∈ A) :
    ∃ f, Walk A p q f := by
  classical
  have h : A.filter (fun w => ∃ f, Walk A p w f) = A := by
    by_contra h
    obtain ⟨s, hs, t, ht', he⟩ := hc _ (Finset.filter_subset _ _)
      ⟨p, Finset.mem_filter.mpr ⟨hp, fun _ _ => 0, by simp [Walk]⟩⟩ h
    obtain ⟨ta,tb⟩ := Finset.mem_sdiff.mp ht'
    obtain ⟨sa,f,hf⟩ := Finset.mem_filter.mp hs
    obtain ⟨g,hg⟩ := oneStep sa ta he
    exact tb (Finset.mem_filter.mpr ⟨ta, _, hf.join hg⟩)
  rw [← h] at ht
  exact (Finset.mem_filter.mp ht).2

/-!
A colouring constant on edge-neighbouring vacant squares is constant
throughout a connected complement. At a grid vertex outside the shape
all four incident squares are vacant, so the same argument applies there.
-/

private lemma nearFloor (a : ℝ) :
    ∀ᶠ w in 𝓝 a, (⌊a⌋ = ⌊w⌋ ∨ ⌊a⌋ = ⌊w⌋+1) ∧ (⌊w⌋ : ℝ) ≤ a ∧ a ≤ ⌊w⌋ + 1 := by
  filter_upwards [eventually_gt_nhds (show (⌈a⌉ : ℝ)-1 < a by linarith [Int.ceil_lt_add_one a]),
    eventually_lt_nhds (Int.lt_floor_add_one a)] with w h1 h2
  have h3 : ⌊w⌋ < ⌊a⌋ + 1 := Int.floor_lt.mpr (mod_cast h2)
  have h4 : ⌈a⌉ - 1 ≤ ⌊w⌋ := Int.le_floor.mpr (by push_cast; exact h1.le)
  have := Int.floor_le_ceil a
  exact ⟨by omega, Int.le_floor.mp (by omega),
    mod_cast Int.ceil_le.mp (show ⌈a⌉ ≤ ⌊w⌋+1 by omega)⟩

private lemma centreIndex {j k : ℤ}
    (hl : (j : ℝ) ≤ k + 1/2) (hu : (k : ℝ)+1/2 ≤ j+1) : j = k := by
  have : (j:ℝ) < k+1 := by linarith
  have : (k:ℝ) < j+1 := by linarith
  norm_cast at *
  omega

private lemma vacantCentre {x y : ℤ} (he : (x,y) ∉ A) :
    ∃ z ∈ (shape A)ᶜ, ⌊z.re⌋ = x ∧ ⌊z.im⌋ = y := by
  refine ⟨⟨x+1/2, y+1/2⟩, ?_, by norm_num [Int.floor_eq_iff], by norm_num [Int.floor_eq_iff]⟩
  rintro ⟨⟨j,k⟩, h, l, r, b, t⟩
  obtain rfl := centreIndex l r
  obtain rfl := centreIndex b t
  exact he h

private lemma sameColour {c : ℤ → ℤ → ℤ}
    (h1 : ∀ x y, (x,y) ∉ A → (x+1,y) ∉ A → c x y = c (x+1) y)
    (h2 : ∀ x y, (x,y) ∉ A → (x,y+1) ∉ A → c x y = c x (y+1))
    (hs : IsConnected (shape A)ᶜ)
    {a b d e : ℤ} (hu : (a,b) ∉ A) (hv : (d,e) ∉ A) : c a b = c d e := by
  obtain ⟨u,hu',rfl,rfl⟩ := vacantCentre hu
  obtain ⟨v,hv',rfl,rfl⟩ := vacantCentre hv
  refine hs.isPreconnected.constant (f := fun z : ℂ => c ⌊z.re⌋ ⌊z.im⌋)
    (fun z hz => ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq ?_)) hu' hv'
  have vacant (x y : ℤ) (hx : (x : ℝ) ≤ z.re ∧ z.re ≤ x+1)
      (hy : (y : ℝ) ≤ z.im ∧ z.im ≤ y+1) : (x,y) ∉ A :=
    fun h => hz ⟨_,h,hx.1,hx.2,hy⟩
  have xr := (nearFloor z.re).self_of_nhds.2
  have yi := (nearFloor z.im).self_of_nhds.2
  filter_upwards [(Complex.continuous_re.tendsto z).eventually (nearFloor z.re),
    (Complex.continuous_im.tendsto z).eventually (nearFloor z.im)] with w ⟨h,hx⟩ ⟨k,hy⟩
  trans c ⌊z.re⌋ ⌊w.im⌋
  · rcases h with h|h <;> rw [h]
    exact h1 _ _ (vacant _ _ hx hy) (h ▸ vacant _ _ xr hy)
  · rcases k with h|h <;> rw [h]
    exact h2 _ _ (vacant _ _ xr hy) (h ▸ vacant _ _ xr yi)

/-!
Order the occupied diagonal so that the left cell is (a,b) and the
right one is (a+1,d). Move the right endpoint of the walk one step
left on paper, by adding its ray to the potential. The two rays then
cancel except on the common side of (a,b) and (a,d). Sample the lower
left or upper left corner consistently, so the exceptional horizontal
increment runs from (a,d) to (a+1,d), and any exceptional vertical
increment also touches (a+1,d).
-/

private lemma ordered {a b d : ℤ} (hc : edgeConnected A) (hs : IsConnected (shape A)ᶜ)
    (hp : (a,b) ∈ A) (ht : (a+1,d) ∈ A) (hd : d = b+1 ∨ b = d+1) :
    (a,d) ∈ A ∨ (a+1,b) ∈ A := by
  by_contra h
  obtain ⟨hu,hv⟩ := not_or.mp h
  obtain ⟨f,hf⟩ := walkExists hc hp ht
  obtain ⟨s,hs'⟩ : ∃ s : ℤ, s = 0 ∧ d = b+1 ∨ s = 1 ∧ b = d+1 :=
    hd.elim (fun h => ⟨0, .inl ⟨rfl,h⟩⟩) fun h => ⟨1, .inr ⟨rfl,h⟩⟩
  let c : ℤ → ℤ → ℤ := fun x y => f x (y+s) + ray (a+1,d) x (y+s)
  have row (x y : ℤ) (hxy : (x,y) ∉ A) :
      c (x+1) y - c x y = ray (a,d) x (y+s) - ray (a,b) x (y+s) := by
    have := hf.1 x (y+s) (by rcases hs' with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [hxy])
    have : ray (a+1,d) (x+1) (y+s) = ray (a,d) x (y+s) := by simp [ray]
    dsimp only [c]
    omega
  have col (x y : ℤ) (hxy : (x,y+s) ∉ A) : c x y = c x (y+1) := by
    have : ¬(x = a+1 ∧ y+s = d) := by
      rintro ⟨rfl,rfl⟩
      exact hxy ht
    simp only [c, add_right_comm y 1, hf.2 _ _ (.inl hxy), ray]
    split_ifs <;> omega
  have same : c a d = c (a+1) b := by
    refine sameColour (c := c) (fun x y hxy hx' => ?_) (fun x y hxy hy' => col _ _ ?_) hs hu hv
    · have : ¬(x = a ∧ y = d) := by
        rintro ⟨rfl,rfl⟩
        exact hx' ht
      have := row x y hxy
      simp only [ray] at this
      split_ifs at this <;> omega
    · rcases hs' with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simpa
  have jump := row a d hu
  rw [same] at jump
  rcases hs' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [col (a+1) b (by simpa)] at jump
    simp [ray] at jump
  · rw [← col (a+1) d (by simpa)] at jump
    simp [ray] at jump

end CornerSeparation

theorem OMA.solution : OMA.R_mse_253518_c2_R1_H1_R1_H1_R1.H1 := by
  rintro A hc hs ⟨a,b⟩ hp ⟨c,d⟩ ht hx hy
  simp only [abs_eq zero_le_one] at hx hy
  rcases (show c = a+1 ∨ a = c+1 by omega) with rfl|rfl
  · exact CornerSeparation.ordered hc hs hp ht (by omega)
  · exact (CornerSeparation.ordered hc hs ht hp (by omega)).symm
