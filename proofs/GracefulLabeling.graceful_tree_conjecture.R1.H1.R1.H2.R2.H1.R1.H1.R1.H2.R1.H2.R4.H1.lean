import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R4

-- Credit: @Qwert-ly

namespace Spider134

-- Forward edges in the original coordinates after removing the empty second family.
private def E (a c d x y : ℕ) : Prop :=
  (x = 0 ∧ 1 ≤ y ∧ y ≤ a + c + d) ∨
  (a < x ∧ x ≤ a + c + d ∧ y = x + c + d) ∨
  (a + c + d < x ∧ x ≤ a + 2 * c + 2 * d ∧ y = x + c + d) ∨
  (a + 3 * c + 2 * d < x ∧ x ≤ a + 3 * c + 3 * d ∧ y = x + d)

private def Hit (a c d : ℕ) (F : ℕ → ℕ) (e : ℕ) : Prop :=
  ∃ x y, x ≤ a + 3 * (c + d) + d ∧ y ≤ a + 3 * (c + d) + d ∧
    E a c d x y ∧ Nat.dist (F x) (F y) = e

private def Lab (a c d : ℕ) (F : ℕ → ℕ) : Prop :=
  Set.InjOn F (Set.Iic (a + 3 * (c + d) + d)) ∧
  (∀ i ≤ a + 3 * (c + d) + d, F i ≤ a + 3 * (c + d) + d) ∧
  ∀ e, 1 ≤ e → e ≤ a + 3 * (c + d) + d → Hit a c d F e

private theorem hit {a c d x y e : ℕ} {F : ℕ → ℕ} (h : E a c d x y)
    (he : Nat.dist (F x) (F y) = e) : Hit a c d F e := by
  have hb : x ≤ a + 3 * (c + d) + d ∧ y ≤ a + 3 * (c + d) + d := by
    rcases h with h | h | h | h <;> omega
  exact ⟨x, y, hb.1, hb.2, h, he⟩

-- A cover by exactly m + 1 positions cannot contain a repetition or an extra value.
private theorem ofCover {m : ℕ} {F : ℕ → ℕ}
    (h : ∀ z ≤ m, ∃ x ≤ m, F x = z) :
    Set.InjOn F (Set.Iic m) ∧ ∀ x ≤ m, F x ≤ m := by
  let s := Finset.range (m + 1)
  have mem (x : ℕ) : x ∈ s ↔ x ≤ m := Finset.mem_range_succ_iff
  have sub : s ⊆ s.image F := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := h z ((mem z).mp hz)
    exact Finset.mem_image.mpr ⟨x, (mem x).mpr hx, rfl⟩
  have eq : s.image F = s := (Finset.eq_of_subset_of_card_le sub Finset.card_image_le).symm
  have inj : Set.InjOn F (↑s : Set ℕ) :=
    Finset.card_image_iff.mp (congrArg Finset.card eq)
  constructor
  · intro x hx y hy hxy
    exact inj ((mem x).mpr hx) ((mem y).mpr hy) hxy
  · intro x hx
    apply (mem (F x)).mp
    rw [← eq]
    exact Finset.mem_image.mpr ⟨x, (mem x).mpr hx, rfl⟩

private theorem star (a : ℕ) : Lab a 0 0 id := by
  refine ⟨fun _ _ _ _ h => h, fun _ h => h, ?_⟩
  intro e he h
  exact hit (x := 0) (y := e) (Or.inl ⟨rfl, he, by omega⟩) (Nat.dist_zero_left e)

-- The alternating permutation and its odd-stride differences.
private def Z (N i : ℕ) : ℕ :=
  if i % 2 = 0 then i / 2 else N - i / 2

private theorem zigBij (N : ℕ) : Set.BijOn (Z N) (Set.Iic N) (Set.Iic N) := by
  have hm : Set.MapsTo (Z N) (Set.Iic N) (Set.Iic N) := by
    intro i hi
    change i ≤ N at hi
    change Z N i ≤ N
    unfold Z
    split <;> omega
  have hs : (Set.Iic N).Finite := Set.finite_le_nat N
  apply (hs.injOn_iff_bijOn_of_mapsTo hm).mp
  intro i hi j hj hij
  change i ≤ N at hi
  change j ≤ N at hj
  unfold Z at hij
  split_ifs at hij <;> omega

private theorem zigDist {N t k i : ℕ} (ht : t = 2 * k + 1) (lo : t < i)
    (hi : i ≤ N) : Nat.dist (Z N (i - t)) (Z N i) = N + k + 1 - i := by
  unfold Z Nat.dist
  split_ifs <;> omega

-- In each full layer, place the d longer legs first in the alternating permutation.
private def rank (c d j : ℕ) : ℕ := if c < j then j - c else d + j

private theorem unrank {c d r : ℕ} (hr : 1 ≤ r) (hr' : r ≤ c + d) :
    ∃ j, 1 ≤ j ∧ j ≤ c + d ∧ rank c d j = r := by
  by_cases h : r ≤ d
  · refine ⟨c + r, by omega, by omega, ?_⟩
    rw [rank, if_pos (show c < c + r by omega)]
    omega
  · refine ⟨r - d, by omega, by omega, ?_⟩
    rw [rank, if_neg (show ¬c < r - d by omega)]
    omega

private def zig (a c d t N x : ℕ) : ℕ :=
  if x = 0 then 0
  else if x ≤ a then N + x
  else if x ≤ a + t then Z N (rank c d (x - a))
  else if x ≤ a + 2 * t then Z N (t + rank c d (x - a - t))
  else if x ≤ a + 3 * t then Z N (2 * t + rank c d (x - a - 2 * t))
  else Z N (x - a)

private theorem single {a c d t N x : ℕ} (hx : 1 ≤ x) (ha : x ≤ a) :
    zig a c d t N x = N + x := by
  rw [zig, if_neg (show x ≠ 0 by omega), if_pos ha]

private theorem layers {a c d t N j : ℕ} (hj : 1 ≤ j) (hu : j ≤ t) :
    zig a c d t N (a + j) = Z N (rank c d j) ∧
    zig a c d t N (a + t + j) = Z N (t + rank c d j) ∧
    zig a c d t N (a + 2 * t + j) = Z N (2 * t + rank c d j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [zig, if_neg (show a + j ≠ 0 by omega),
      if_neg (show ¬a + j ≤ a by omega),
      if_pos (show a + j ≤ a + t by omega),
      show a + j - a = j by omega]
  · rw [zig, if_neg (show a + t + j ≠ 0 by omega),
      if_neg (show ¬a + t + j ≤ a by omega),
      if_neg (show ¬a + t + j ≤ a + t by omega),
      if_pos (show a + t + j ≤ a + 2 * t by omega),
      show a + t + j - a - t = j by omega]
  · rw [zig, if_neg (show a + 2 * t + j ≠ 0 by omega),
      if_neg (show ¬a + 2 * t + j ≤ a by omega),
      if_neg (show ¬a + 2 * t + j ≤ a + t by omega),
      if_neg (show ¬a + 2 * t + j ≤ a + 2 * t by omega),
      if_pos (show a + 2 * t + j ≤ a + 3 * t by omega),
      show a + 2 * t + j - a - 2 * t = j by omega]

-- Position i has parent i - t, with truncated subtraction giving the hub.
private theorem zigStep {a c d t N i : ℕ} (ht : t = c + d) (hN : N = 3 * t + d)
    (lo : 1 ≤ i) (hi : i ≤ N) :
    ∃ x y, E a c d x y ∧ zig a c d t N x = Z N (i - t) ∧ zig a c d t N y = Z N i := by
  by_cases h₁ : i ≤ t
  · obtain ⟨j, hj, hu, hr⟩ := unrank (c := c) (d := d) lo (by omega)
    refine ⟨0, a + j, Or.inl ⟨rfl, by omega, by omega⟩, ?_, ?_⟩
    · exact congrArg (Z N) (Nat.sub_eq_zero_of_le h₁).symm
    · rw [(layers (a := a) (c := c) (d := d) (N := N) hj (show j ≤ t by omega)).1, hr]
  by_cases h₂ : i ≤ 2 * t
  · obtain ⟨j, hj, hu, hr⟩ := unrank (c := c) (d := d) (r := i - t) (by omega) (by omega)
    have h := layers (a := a) (c := c) (d := d) (N := N) hj (show j ≤ t by omega)
    refine ⟨a + j, a + t + j, Or.inr (Or.inl ⟨by omega, by omega, by omega⟩), ?_, ?_⟩
    · rw [h.1, hr]
    · rw [h.2.1, hr, show t + (i - t) = i by omega]
  by_cases h₃ : i ≤ 3 * t
  · obtain ⟨j, hj, hu, hr⟩ := unrank (c := c) (d := d) (r := i - 2 * t) (by omega) (by omega)
    have h := layers (a := a) (c := c) (d := d) (N := N) hj (show j ≤ t by omega)
    refine ⟨a + t + j, a + 2 * t + j,
      Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), ?_, ?_⟩
    · rw [h.2.1, hr, show t + (i - 2 * t) = i - t by omega]
    · rw [h.2.2, hr, show 2 * t + (i - 2 * t) = i by omega]
  obtain ⟨j, hjdef⟩ : ∃ j, j = c + (i - 3 * t) := ⟨_, rfl⟩
  have hj : c < j := by omega
  have hr : rank c d j = i - 3 * t := by
    rw [rank, if_pos hj, hjdef, Nat.add_sub_cancel_left]
  refine ⟨a + 2 * t + j, a + i,
    Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_, ?_⟩
  · have h := layers (a := a) (c := c) (d := d) (N := N) (j := j) (by omega) (show j ≤ t by omega)
    rw [h.2.2, hr,
      show 2 * t + (i - 3 * t) = i - t by omega]
  · rw [zig, if_neg (show a + i ≠ 0 by omega),
      if_neg (show ¬a + i ≤ a by omega),
      if_neg (show ¬a + i ≤ a + t by omega),
      if_neg (show ¬a + i ≤ a + 2 * t by omega),
      if_neg (show ¬a + i ≤ a + 3 * t by omega),
      show a + i - a = i by omega]

private theorem zigCover {a c d t N : ℕ} (ht : t = c + d) (hN : N = 3 * t + d) :
    ∀ z ≤ a + 3 * (c + d) + d, ∃ x ≤ a + 3 * (c + d) + d, zig a c d t N x = z := by
  intro z hz
  by_cases h : z ≤ N
  · obtain ⟨i, hi, rfl⟩ := (zigBij N).surjOn (show z ∈ Set.Iic N from h)
    change i ≤ N at hi
    by_cases h₀ : i = 0
    · subst i
      exact ⟨0, Nat.zero_le _, rfl⟩
    obtain ⟨x, y, hxy, _, hy⟩ := zigStep (a := a) ht hN (by omega : 1 ≤ i) hi
    exact ⟨y, by rcases hxy with hxy | hxy | hxy | hxy <;> omega, hy⟩
  refine ⟨z - N, by omega, ?_⟩
  rw [single (by omega : 1 ≤ z - N) (by omega : z - N ≤ a)]
  omega

private theorem zigHit {a c d t N k e : ℕ} (ht : t = c + d) (hN : N = 3 * t + d)
    (hk : t = 2 * k + 1) (lo : 1 ≤ e) (hi : e ≤ a + 3 * (c + d) + d) :
    Hit a c d (zig a c d t N) e := by
  by_cases h : N < e
  · refine hit (x := 0) (y := e - N) (Or.inl ⟨rfl, by omega, by omega⟩) ?_
    change Nat.dist 0 (zig a c d t N (e - N)) = e
    rw [Nat.dist_zero_left, single (by omega : 1 ≤ e - N) (by omega : e - N ≤ a)]
    omega
  have hubEdge (i : ℕ) (hi₁ : 1 ≤ i) (hi₂ : i ≤ t) (hz : Z N i = e) :
      Hit a c d (zig a c d t N) e := by
    obtain ⟨x, y, hxy, hx, hy⟩ := zigStep (a := a) ht hN hi₁ (by omega)
    refine hit hxy ?_
    rw [hx, hy, Nat.sub_eq_zero_of_le hi₂, hz, show Z N 0 = 0 from rfl, Nat.dist_zero_left]
  by_cases small : e ≤ k
  · apply hubEdge (2 * e) (by omega) (by omega)
    rw [Z, if_pos (show 2 * e % 2 = 0 by omega)]
    omega
  by_cases large : N - k ≤ e
  · apply hubEdge (2 * (N - e) + 1) (by omega) (by omega)
    rw [Z, if_neg (show (2 * (N - e) + 1) % 2 ≠ 0 by omega)]
    omega
  obtain ⟨i, hidx⟩ : ∃ i, i = N + k + 1 - e := ⟨_, rfl⟩
  have hil : t < i := by omega
  have hiu : i ≤ N := by omega
  obtain ⟨x, y, hxy, hx, hy⟩ := zigStep (a := a) ht hN (by omega : 1 ≤ i) hiu
  refine hit hxy ?_
  rw [hx, hy, zigDist hk hil hiu]
  omega

private theorem oddWidth (a c d k : ℕ) (hk : c + d = 2 * k + 1) :
    ∃ G, Lab a c d G ∧ G 0 = 0 := by
  let t := c + d
  let N := 3 * t + d
  have h := ofCover (zigCover (a := a) (c := c) (d := d) (t := t) (N := N) rfl rfl)
  exact ⟨zig a c d t N, ⟨h.1, h.2, fun e => zigHit (e := e) rfl rfl hk⟩, rfl⟩

-- Insert a last leg. The old coordinates skip one new position per full layer.
private def embed (a s x : ℕ) : ℕ :=
  if x ≤ a + s then x
  else if x ≤ a + 2 * s then x + 1
  else if x ≤ a + 3 * s then x + 2
  else x + 3

private def dropPos (a t x : ℕ) : ℕ :=
  if x ≤ a + t then x
  else if x ≤ a + 2 * t then x - 1
  else if x ≤ a + 3 * t then x - 2
  else x - 3

private theorem embedEdge {a c d C D x y : ℕ} (hw : C + D = c + d + 1)
    (hd : D = d + 1 ∨ (D = 0 ∧ d = 0)) (h : E a c d x y) :
    E a C D (embed a (c + d) x) (embed a (c + d) y) := by
  have h₁ (i : ℕ) (hi : i ≤ a + c + d) : embed a (c + d) i = i := by
    unfold embed
    split_ifs <;> omega
  have h₂ (i : ℕ) (hl : a + c + d < i) (hu : i ≤ a + 2 * c + 2 * d) :
      embed a (c + d) i = i + 1 := by
    unfold embed
    split_ifs <;> omega
  have h₃ (i : ℕ) (hl : a + 2 * c + 2 * d < i) (hu : i ≤ a + 3 * c + 3 * d) :
      embed a (c + d) i = i + 2 := by
    unfold embed
    split_ifs <;> omega
  have h₄ (i : ℕ) (hi : a + 3 * c + 3 * d < i) : embed a (c + d) i = i + 3 := by
    unfold embed
    split_ifs <;> omega
  rcases h with h | h | h | h
  · rw [h₁ x (by omega), h₁ y (by omega)]
    exact Or.inl ⟨h.1, h.2.1, by omega⟩
  · rw [h₁ x (by omega), h₂ y (by omega) (by omega)]
    exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  · rw [h₂ x (by omega) (by omega), h₃ y (by omega) (by omega)]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  · rw [h₃ x (by omega) (by omega), h₄ y (by omega)]
    exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))

private def shift (D m z : ℕ) : ℕ := if D = 0 then m - 1 - z else z + 2

private def extend (a t D m : ℕ) (G : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = a + t then (if D = 0 then 1 else m - 1)
  else if x = a + 2 * t then (if D = 0 then m else 1)
  else if x = a + 3 * t then (if D = 0 then 0 else m)
  else if x = m then 0
  else shift D m (G (dropPos a t x))

private theorem embedValue {a s t d D m i : ℕ} {G : ℕ → ℕ} (ht : t = s + 1)
    (hd : D = d + 1 ∨ (D = 0 ∧ d = 0)) (hm : m = a + 3 * t + D)
    (hi : i ≤ a + 3 * s + d) :
    embed a s i ≤ m ∧ extend a t D m G (embed a s i) = shift D m (G i) := by
  suffices ∀ x, x = embed a s i → x ≤ m ∧ extend a t D m G x = shift D m (G i) from
    this _ rfl
  intro x hx
  have free : x ≠ a + t ∧ x ≠ a + 2 * t ∧ x ≠ a + 3 * t ∧ x < m := by
    unfold embed at hx
    split_ifs at hx <;> omega
  have back : dropPos a t x = i := by
    unfold embed at hx
    unfold dropPos
    split_ifs at hx ⊢ <;> omega
  refine ⟨free.2.2.2.le, ?_⟩
  rw [extend, if_neg free.1, if_neg free.2.1, if_neg free.2.2.1, if_neg free.2.2.2.ne, back]

private theorem shiftDist {n m D x y : ℕ} (hn : n < m) (hx : x ≤ n) (hy : y ≤ n) :
    Nat.dist (shift D m x) (shift D m y) = Nat.dist x y := by
  unfold shift
  split
  · rw [Nat.dist_comm x y]; exact Nat.dist_eq_intro (by omega)
  · exact Nat.dist_add_add_right x 2 y

-- The last leg reads 1, m, 0 or m - 1, 1, m, 0 in order away from the hub.
private theorem lastValues {a t D m : ℕ} {G : ℕ → ℕ} (ht : 0 < t)
    (hm : m = a + 3 * t + D) (hG : G 0 = 0) :
    let F := extend a t D m G
    F 0 = shift D m 0 ∧
    F (a + t) = (if D = 0 then 1 else m - 1) ∧
    F (a + 2 * t) = (if D = 0 then m else 1) ∧
    F (a + 3 * t) = (if D = 0 then 0 else m) ∧ F m = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : dropPos a t 0 = 0 := by
      unfold dropPos
      exact if_pos (Nat.zero_le _)
    rw [extend, if_neg (show 0 ≠ a + t by omega), if_neg (show 0 ≠ a + 2 * t by omega),
      if_neg (show 0 ≠ a + 3 * t by omega), if_neg (show 0 ≠ m by omega), h, hG]
  · rw [extend, if_pos rfl]
  · rw [extend, if_neg (show a + 2 * t ≠ a + t by omega), if_pos rfl]
  · rw [extend, if_neg (show a + 3 * t ≠ a + t by omega),
      if_neg (show a + 3 * t ≠ a + 2 * t by omega), if_pos rfl]
  · unfold extend
    split_ifs <;> omega

private theorem lastHit {a C D t m n e : ℕ} {F : ℕ → ℕ}
    (ht : t = C + D) (hp : 0 < t) (hm : m = a + 3 * t + D)
    (hn : n + (if D = 0 then 3 else 4) = m)
    (h₀ : F 0 = shift D m 0) (h₁ : F (a + t) = if D = 0 then 1 else m - 1)
    (h₂ : F (a + 2 * t) = if D = 0 then m else 1)
    (h₃ : F (a + 3 * t) = if D = 0 then 0 else m) (h₄ : F m = 0)
    (lo : n < e) (hi : e ≤ m) : Hit a C D F e := by
  have e₁ : E a C D 0 (a + t) := Or.inl ⟨rfl, by omega, by omega⟩
  have e₂ : E a C D (a + t) (a + 2 * t) :=
    Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
  have e₃ : E a C D (a + 2 * t) (a + 3 * t) :=
    Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
  unfold shift at h₀
  by_cases h : D = 0
  · simp only [if_pos h] at hn h₀ h₁ h₂ h₃
    rcases (show e = m - 2 ∨ e = m - 1 ∨ e = m by omega) with he | he | he
    · exact hit e₁ (by rw [h₀, h₁]; unfold Nat.dist; omega)
    · exact hit e₂ (by rw [h₁, h₂]; unfold Nat.dist; omega)
    · exact hit e₃ (by rw [h₂, h₃]; unfold Nat.dist; omega)
  · simp only [if_neg h] at hn h₀ h₁ h₂ h₃
    have e₄ : E a C D (a + 3 * t) m :=
      Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    rcases (show e = m - 3 ∨ e = m - 2 ∨ e = m - 1 ∨ e = m by omega) with he | he | he | he
    · exact hit e₁ (by rw [h₀, h₁]; unfold Nat.dist; omega)
    · exact hit e₂ (by rw [h₁, h₂]; unfold Nat.dist; omega)
    · exact hit e₃ (by rw [h₂, h₃]; unfold Nat.dist; omega)
    · exact hit e₄ (by rw [h₃, h₄]; unfold Nat.dist; omega)

private theorem growCover {a t D m n : ℕ} {F : ℕ → ℕ}
    (hm : m = a + 3 * t + D) (hn : n + (if D = 0 then 3 else 4) = m)
    (h₁ : F (a + t) = if D = 0 then 1 else m - 1)
    (h₂ : F (a + 2 * t) = if D = 0 then m else 1)
    (h₃ : F (a + 3 * t) = if D = 0 then 0 else m) (h₄ : F m = 0)
    (old : ∀ z ≤ n, ∃ x ≤ m, F x = shift D m z) :
    ∀ y ≤ m, ∃ x ≤ m, F x = y := by
  intro y hy
  by_cases h : D = 0
  · simp only [if_pos h] at hn h₁ h₂
    rcases (show y = 0 ∨ y = 1 ∨ y = m ∨ (2 ≤ y ∧ y < m) by omega) with rfl | rfl | rfl | h'
    · exact ⟨m, le_rfl, h₄⟩
    · exact ⟨a + t, by omega, h₁⟩
    · exact ⟨a + 2 * t, by omega, h₂⟩
    · obtain ⟨x, hx, hz⟩ := old (m - 1 - y) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hz, shift, if_pos h]
      omega
  · simp only [if_neg h] at hn h₁ h₂ h₃
    rcases (show y = 0 ∨ y = 1 ∨ y = m - 1 ∨ y = m ∨ (2 ≤ y ∧ y < m - 1) by omega)
        with rfl | rfl | rfl | rfl | h'
    · exact ⟨m, le_rfl, h₄⟩
    · exact ⟨a + 2 * t, by omega, h₂⟩
    · exact ⟨a + t, by omega, h₁⟩
    · exact ⟨a + 3 * t, by omega, h₃⟩
    · obtain ⟨x, hx, hz⟩ := old (y - 2) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hz, shift, if_neg h]
      omega

private theorem grow {a c d C D : ℕ} {G : ℕ → ℕ} (hw : C + D = c + d + 1)
    (hd : D = d + 1 ∨ (D = 0 ∧ d = 0)) (hg : Lab a c d G) (hG : G 0 = 0) :
    ∃ F, Lab a C D F := by
  let t := C + D
  let n := a + 3 * (c + d) + d
  let m := a + 3 * t + D
  let F := extend a t D m G
  have ht : 0 < t := by
    change 0 < C + D
    omega
  have hn : n + (if D = 0 then 3 else 4) = m := by
    dsimp only [n, m, t]
    split <;> omega
  have hnm : n < m := by split at hn <;> omega
  have val (i : ℕ) (hi : i ≤ n) :
      embed a (c + d) i ≤ m ∧ F (embed a (c + d) i) = shift D m (G i) :=
    embedValue (G := G) (m := m) hw hd rfl hi
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ :=
    lastValues (a := a) (D := D) (m := m) ht rfl hG
  have old (z : ℕ) (hz : z ≤ n) : ∃ x ≤ m, F x = shift D m z := by
    have hs : (Set.Iic n).Finite := Set.finite_le_nat n
    have maps : Set.MapsTo G (Set.Iic n) (Set.Iic n) := fun i hi => hg.2.1 i hi
    obtain ⟨i, hi, h⟩ := ((hs.injOn_iff_bijOn_of_mapsTo maps).mp hg.1).surjOn
      (show z ∈ Set.Iic n from hz)
    exact ⟨_, (val i hi).1, (val i hi).2.trans (congrArg (shift D m) h)⟩
  have cov := growCover (a := a) (t := t) (D := D) (m := m) (F := F) rfl hn h₁ h₂ h₃ h₄ old
  refine ⟨F, (ofCover cov).1, (ofCover cov).2, ?_⟩
  intro e he hem
  by_cases small : e ≤ n
  · obtain ⟨x, y, hx, hy, edge, diff⟩ := hg.2.2 e he small
    refine hit (embedEdge hw hd edge) ?_
    rw [(val x hx).2, (val y hy).2, shiftDist hnm (hg.2.1 x hx) (hg.2.1 y hy), diff]
  exact lastHit (t := t) (m := m) (F := F) rfl ht rfl hn h₀ h₁ h₂ h₃ h₄ (lt_of_not_ge small) hem

private theorem labeling (a c d : ℕ) : ∃ F, Lab a c d F := by
  by_cases h : (c + d) % 2 = 1
  · obtain ⟨F, hf, _⟩ := oddWidth a c d ((c + d) / 2) (by omega)
    exact ⟨F, hf⟩
  cases d with
  | zero =>
    cases c with
    | zero => exact ⟨id, star a⟩
    | succ c =>
      obtain ⟨G, hg, hG⟩ := oddWidth a c 0 (c / 2) (by omega)
      exact grow (by omega) (Or.inr ⟨rfl, rfl⟩) hg hG
  | succ d =>
    obtain ⟨G, hg, hG⟩ := oddWidth a c d ((c + d) / 2) (by omega)
    exact grow (by omega) (Or.inl rfl) hg hG

private theorem cardFromCoords {V : Type} [Fintype V] {m : ℕ} {φ : V → ℕ}
    (hinj : Function.Injective φ) (hb : ∀ v, φ v ≤ m)
    (hs : ∀ p ≤ m, ∃ v, φ v = p) : Fintype.card V = m + 1 := by
  let f : V → Fin (m + 1) := fun v => ⟨φ v, Nat.lt_succ_of_le (hb v)⟩
  have bij : Function.Bijective f := by
    constructor
    · intro u v h
      exact hinj (congrArg Fin.val h)
    · intro i
      obtain ⟨v, hv⟩ := hs i.val (Nat.le_of_lt_succ i.isLt)
      exact ⟨v, Fin.ext hv⟩
  exact (Fintype.card_congr (Equiv.ofBijective f bij)).trans (Fintype.card_fin _)

end Spider134

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1_H2_R2_H1_R1_H1_R1_H2_R1_H2_R4.H1 := by
  intro V _ _ T _ K tree spider _ _ _ _ hK _
  refine fun _ _ => ?_
  obtain ⟨a, b, c, d, φ, rfl, hinj, hb, hs, ha⟩ := spider
  simp only [Nat.mul_zero, Nat.add_zero] at hb hs ha
  have size : a + 3 * c + 4 * d = a + 3 * (c + d) + d := by omega
  rw [size] at hb hs
  have edges : T.edgeFinset.card = a + 3 * (c + d) + d :=
    Nat.succ.inj (tree.card_edgeFinset.trans (Spider134.cardFromCoords hinj hb hs))
  obtain ⟨F, hi, hu, he⟩ := Spider134.labeling a c d
  refine ⟨fun v => F (φ v), ?_, ?_, ?_⟩
  · intro u v h
    exact hinj (hi (hb u) (hb v) h)
  · intro v
    exact (hu (φ v) (hb v)).trans (by omega)
  · intro e h
    obtain ⟨lo, up⟩ := Finset.mem_Icc.mp h
    obtain ⟨x, y, hx, hy, edge, diff⟩ := he e lo (up.trans_eq edges)
    obtain ⟨u, rfl⟩ := hs x hx
    obtain ⟨v, rfl⟩ := hs y hy
    exact ⟨u, v, (ha u v).mpr (Or.inl edge), diff⟩
