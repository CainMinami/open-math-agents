import OMAReductions.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2

/-!
# Short roots in the free Burnside presentation

Grow subtrees of the free Cayley tree together with their groups of translations.
An excursion through a new periodic line leaves a long segment in the reduced path.
-/

-- Credit: @Qwert-ly

namespace BurnsideTree

abbrev F := FreeGroup (Fin 2)
abbrev Word := List (Fin 2 × Bool)

def word (x y : F) : Word := (x⁻¹ * y).toWord

def d (x y : F) : ℤ := (word x y).length

def Mid (x y z : F) : Prop := d x z = d x y + d y z

def Tree (S : Set F) : Prop := ∀ ⦃x y z⦄, x ∈ S → z ∈ S → Mid x y z → y ∈ S

variable {x y z w : F} {S A B : Set F} {i j k p q : ℤ}

theorem nn (x y : F) : 0 ≤ d x y := Int.natCast_nonneg _

theorem ds (x y : F) : d x y = d y x := by
  change (FreeGroup.norm (x⁻¹ * y) : ℤ) = FreeGroup.norm (y⁻¹ * x)
  rw [← FreeGroup.norm_inv_eq (x := x⁻¹ * y), mul_inv_rev, inv_inv]

theorem dz (x y : F) : d x y = 0 ↔ x = y := by
  change (FreeGroup.norm (x⁻¹ * y) : ℤ) = 0 ↔ _
  simp [inv_mul_eq_one]

theorem dd (x : F) : d x x = 0 := (dz x x).2 rfl

theorem wl (a x y : F) : word (a * x) (a * y) = word x y := by
  simp [word, mul_assoc]

theorem dl (a x y : F) : d (a * x) (a * y) = d x y := by rw [d, wl, d]

theorem tri (x y z : F) : d x z ≤ d x y + d y z := by
  have h := FreeGroup.norm_mul_le (x⁻¹ * y) (y⁻¹ * z)
  rw [mul_assoc, mul_inv_cancel_left] at h
  change (word x z).length ≤ (word x y).length + (word y z).length at h
  unfold d
  omega

theorem Mid.rev (h : Mid x y z) : Mid z y x := by
  unfold Mid at *
  rw [ds z x, ds z y, ds y x, add_comm, h]

theorem Mid.split (h : Mid x y z) : word x z = word x y ++ word y z := by
  have sub := FreeGroup.toWord_mul_sublist (x⁻¹ * y) (y⁻¹ * z)
  rw [mul_assoc, mul_inv_cancel_left] at sub
  apply sub.eq_of_length_le
  rw [List.length_append]
  unfold Mid d word at h
  omega

theorem decode (x y : F) : FreeGroup.mk (word x y) = x⁻¹ * y := FreeGroup.mk_toWord

theorem mid_of_split {l r : Word} (h : word x z = l ++ r)
    (e : FreeGroup.mk l = x⁻¹ * y) : Mid x y z := by
  have er : FreeGroup.mk r = y⁻¹ * z := by
    apply mul_left_cancel (a := x⁻¹ * y)
    rw [mul_assoc x⁻¹ y (y⁻¹ * z), mul_inv_cancel_left, ← e,
      FreeGroup.mul_mk, ← h, decode]
  have hl := FreeGroup.norm_mk_le (L₁ := l)
  have hr := FreeGroup.norm_mk_le (L₁ := r)
  rw [e] at hl
  rw [er] at hr
  change (word x y).length ≤ l.length at hl
  change (word y z).length ≤ r.length at hr
  have ht := tri x y z
  unfold Mid
  unfold d at ht ⊢
  rw [h, List.length_append] at ht ⊢
  omega

theorem point (x z : F) (hi : 0 ≤ i) (hj : i ≤ d x z) :
    ∃ y, Mid x y z ∧ d x y = i := by
  let l := (word x z).take i.toNat
  let r := (word x z).drop i.toNat
  have e : word x z = l ++ r := (List.take_append_drop _ _).symm
  let y := x * FreeGroup.mk l
  have m := mid_of_split (y := y) e (by simp [y])
  have hl : d x y ≤ l.length := by
    have a : (FreeGroup.mk l).toWord.length ≤ l.length := FreeGroup.norm_mk_le
    simp only [y, d, word, inv_mul_cancel_left]
    omega
  have er : y⁻¹ * z = FreeGroup.mk r := by
    have a := decode x z
    rw [e, ← FreeGroup.mul_mk] at a
    simp only [y, mul_inv_rev, mul_assoc, ← a, inv_mul_cancel_left]
  have hr : d y z ≤ r.length := by
    rw [d, word, er]
    have a : (FreeGroup.mk r).toWord.length ≤ r.length := FreeGroup.norm_mk_le
    omega
  refine ⟨y, m, ?_⟩
  unfold Mid at m
  simp only [l, r, List.length_take, List.length_drop] at hl hr
  unfold d at *
  omega

theorem thin (h : Mid x y z) (w : F) : Mid x y w ∨ Mid w y z := by
  have red : FreeGroup.Red (word x w ++ word w z) (word x z) := by
    have e : word x z = FreeGroup.reduce (word x w ++ word w z) := by
      unfold word
      rw [← FreeGroup.toWord_mul, mul_assoc, mul_inv_cancel_left]
    rw [e]
    exact FreeGroup.reduce.red
  rw [h.split] at red
  obtain ⟨l, r, e, hl, hr⟩ := FreeGroup.Red.to_append_iff.mp red
  have div : (∃ s, word x w = l ++ s) ∨ (∃ s, word w z = s ++ r) := by
    rcases List.append_eq_append_iff.mp e with ⟨s, a, b⟩ | ⟨s, a, b⟩
    all_goals
      first
      | exact Or.inl ⟨s, a⟩
      | exact Or.inr ⟨s, b⟩
  rcases div with ⟨s, es⟩ | ⟨s, et⟩
  · left
    have a : FreeGroup.IsReduced (word x w) := FreeGroup.isReduced_toWord
    rw [es] at a
    have b : FreeGroup.IsReduced l := List.IsChain.left_of_append a
    exact mid_of_split es (by rw [← b.red_iff_eq.mp hl, decode])
  · right
    have a : FreeGroup.IsReduced (word w z) := FreeGroup.isReduced_toWord
    rw [et] at a
    have b : FreeGroup.IsReduced r := List.IsChain.right_of_append a
    refine mid_of_split et ?_
    apply mul_right_cancel (b := FreeGroup.mk r)
    rw [FreeGroup.mul_mk, ← et, decode, ← b.red_iff_eq.mp hr, decode,
      mul_assoc, mul_inv_cancel_left]

theorem along (h : Mid x y z) (h' : Mid x w z) (e : d x y ≤ d x w) :
    d y w = d x w - d x y := by
  have := ds w y
  have := nn w y
  rcases thin h w with a | a <;> unfold Mid at * <;> omega

theorem unique (h : Mid x y z) (h' : Mid x w z) (e : d x y = d x w) : y = w := by
  apply (dz y w).mp
  rw [along h h' e.le, e, sub_self]

theorem join_mid (a : Mid x y z) (b : Mid y z w) (hp : 0 < d y z) :
    Mid x y w ∧ Mid x z w := by
  have m : Mid x y w := (thin a w).resolve_right (by
    intro c
    have := ds w z
    have := ds w y
    unfold Mid at *
    omega)
  unfold Mid at *
  exact ⟨m, by omega⟩

def move (s : F) (S : Set F) : Set F := {x | s⁻¹ * x ∈ S}

theorem moved (s x : F) (S : Set F) : s * x ∈ move s S ↔ x ∈ S := by
  change s⁻¹ * (s * x) ∈ S ↔ _
  rw [inv_mul_cancel_left]

theorem move_mul (a b : F) (S : Set F) : move (a * b) S = move a (move b S) := by
  ext x
  change (a * b)⁻¹ * x ∈ S ↔ b⁻¹ * (a⁻¹ * x) ∈ S
  rw [mul_inv_rev, mul_assoc]

theorem move_one (S : Set F) : move 1 S = S := by ext; simp [move]

theorem Tree.moveBy (h : Tree S) (s : F) : Tree (move s S) := by
  intro x y z hx hz m
  change s⁻¹ * y ∈ S
  apply h (x := s⁻¹ * x) (z := s⁻¹ * z) hx hz
  simpa only [Mid, dl] using m

structure Track (A : Set F) where
  v : ℤ → F
  metric : ∀ i j, d (v i) (v j) = max (j - i) (i - j)
  onto : ∀ x, x ∈ A ↔ ∃ i, v i = x

def Shift (f : Track A) (u : F) (p : ℤ) : Prop :=
  ∀ i, u * f.v i = f.v (i + p)

def Line (A : Set F) (p : ℤ) : Prop :=
  0 < p ∧ ∃ (f : Track A) (u : F), Shift f u p

def Short (A : Set F) : Prop := ∃ p, Line A p ∧ p ≤ 100

-- Keep the exponent symbolic in the group calculations.
def Rot (N : ℕ) (A : Set F) (r : F) : Prop :=
  ∃ (f : Track A) (u : F) (p : ℤ), Shift f u p ∧ r = u ^ N

variable {f : Track A} {u r s t : F}

theorem Track.mem (f : Track A) (i : ℤ) : f.v i ∈ A := (f.onto _).2 ⟨i, rfl⟩

theorem Track.mid (f : Track A) (h : i ≤ j) (h' : j ≤ k) :
    Mid (f.v i) (f.v j) (f.v k) := by
  simp only [Mid, f.metric]
  omega

theorem Track.tree (f : Track A) : Tree A := by
  intro x y z hx hz m
  obtain ⟨i, rfl⟩ := (f.onto _).mp hx
  obtain ⟨j, rfl⟩ := (f.onto _).mp hz
  have h := nn (f.v i) y
  have h' := nn y (f.v j)
  have e := m
  rw [Mid, f.metric] at e
  rcases le_total i j with ij | ji
  · have a := f.mid (i := i) (j := i + d (f.v i) y) (k := j) (by omega) (by omega)
    rw [unique m a (by rw [f.metric]; omega)]
    exact f.mem _
  · have a := f.mid (i := j) (j := i - d (f.v i) y) (k := i) (by omega) (by omega)
    rw [unique m a.rev (by rw [f.metric]; omega)]
    exact f.mem _

theorem Short.tree (h : Short A) : Tree A := by
  obtain ⟨_, ⟨_, f, _⟩, _⟩ := h
  exact f.tree

def Track.offset (f : Track A) (i : ℤ) : Track A where
  v k := f.v (i + k)
  metric a b := by rw [f.metric]; omega
  onto x := by
    rw [f.onto]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j - i, by rw [show i + (j - i) = j by omega]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, rfl⟩

def Track.flip (f : Track A) : Track A where
  v i := f.v (-i)
  metric a b := by rw [f.metric]; omega
  onto x := by
    rw [f.onto]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨-i, by rw [neg_neg]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨_, rfl⟩

def Track.left (f : Track A) (s : F) : Track (move s A) where
  v i := s * f.v i
  metric a b := by rw [dl, f.metric]
  onto x := by
    change s⁻¹ * x ∈ A ↔ _
    rw [f.onto]
    simp only [eq_inv_mul_iff_mul_eq]

theorem Shift.offset (h : Shift f u p) (i : ℤ) : Shift (f.offset i) u p := by
  intro k
  change u * f.v (i + k) = f.v (i + (k + p))
  rw [h _, add_assoc]

theorem Shift.flip (h : Shift f u p) : Shift f.flip u (-p) := by
  intro k
  change u * f.v (-k) = f.v (-(k + -p))
  rw [h _, show -(k + -p) = -k + p by omega]

theorem Shift.inv (h : Shift f u p) : Shift f u⁻¹ (-p) := by
  intro k
  rw [inv_mul_eq_iff_eq_mul, h _, show k + -p + p = k by omega]

theorem Shift.left (h : Shift f u p) (s : F) :
    Shift (f.left s) (s * u * s⁻¹) p := by
  intro k
  change s * u * s⁻¹ * (s * f.v k) = s * f.v (k + p)
  rw [mul_assoc, inv_mul_cancel_left, mul_assoc, h _]

theorem Shift.mul (h : Shift f u p) (a : Shift f r q) : Shift f (u * r) (p + q) := by
  intro i
  rw [mul_assoc, a _, h _, show i + q + p = i + (p + q) by omega]

theorem Shift.power (h : Shift f u p) (n : ℕ) : Shift f (u ^ n) (n * p) := by
  induction n with
  | zero => simp [Shift]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul h

theorem Shift.fix (h : Shift f u p) : move u A = A := by
  ext x
  change u⁻¹ * x ∈ A ↔ x ∈ A
  constructor
  · intro hx
    obtain ⟨i, hi⟩ := (f.onto _).mp hx
    rw [← mul_inv_cancel_left u x, ← hi, h _]
    exact f.mem _
  · intro hx
    obtain ⟨i, rfl⟩ := (f.onto _).mp hx
    rw [h.inv _]
    exact f.mem _

theorem Line.left (h : Line A p) (s : F) : Line (move s A) p := by
  obtain ⟨hp, f, u, a⟩ := h
  exact ⟨hp, _, _, a.left s⟩

theorem Short.left (h : Short A) (s : F) : Short (move s A) := by
  obtain ⟨p, a, b⟩ := h
  exact ⟨p, a.left s, b⟩

theorem Shift.align (h : Shift f u p) (hx : x ∈ A) (hy : y ∈ A) :
    ∃ g : Track A, g.v 0 = x ∧ g.v (d x y) = y ∧
      (Shift g u p ∨ Shift g u (-p)) := by
  obtain ⟨a, rfl⟩ := (f.onto _).mp hx
  obtain ⟨b, rfl⟩ := (f.onto _).mp hy
  rw [f.metric]
  rcases le_total a b with e | e
  · refine ⟨f.offset a, ?_, ?_, Or.inl (h.offset a)⟩ <;>
      simp only [Track.offset] <;> congr 1 <;> omega
  · refine ⟨(f.offset a).flip, ?_, ?_, Or.inr (h.offset a).flip⟩ <;>
      simp only [Track.flip, Track.offset] <;> congr 1 <;> omega

theorem Shift.transfer (h : Shift f u p) (g : Track A) : ∃ q, Shift g u q := by
  obtain ⟨b, h0, h1, hb⟩ := h.align (g.mem 0) (g.mem 1)
  rw [g.metric, show max ((1 : ℤ) - 0) (0 - 1) = 1 by decide] at h1
  have eq : ∀ i, b.v i = g.v i := by
    intro i
    obtain ⟨j, e⟩ := (g.onto _).mp (b.mem i)
    have a := b.metric 0 i
    have c := b.metric 1 i
    rw [h0, ← e, g.metric] at a
    rw [h1, ← e, g.metric] at c
    rw [← e, show j = i by omega]
  rcases hb with a | a
  · exact ⟨p, fun i => by rw [← eq i, ← eq (i + p), a _]⟩
  · exact ⟨-p, fun i => by rw [← eq i, ← eq (i + -p), a _]⟩

theorem Rot.mul {N : ℕ} (h : Rot N A r) (a : Rot N A s) : Rot N A (s * r) := by
  obtain ⟨f, u, p, hu, er⟩ := h
  obtain ⟨g, v, q, hv, es⟩ := a
  obtain ⟨j, b⟩ := hv.transfer f
  have c : Commute v u := by
    change v * u = u * v
    apply mul_right_cancel (b := f.v 0)
    rw [mul_assoc, mul_assoc, hu 0, b (0 + p), b 0, hu (0 + j)]
    exact congrArg f.v (by omega)
  refine ⟨f, v * u, j + p, b.mul hu, ?_⟩
  rw [es, er, c.mul_pow]

theorem Rot.inv {N : ℕ} (h : Rot N A r) : Rot N A r⁻¹ := by
  obtain ⟨f, u, p, hu, er⟩ := h
  refine ⟨f, u⁻¹, -p, hu.inv, ?_⟩
  rw [er, inv_pow]

theorem Rot.left {N : ℕ} (h : Rot N A r) (s : F) : Rot N (move s A) (s * r * s⁻¹) := by
  obtain ⟨f, u, p, hu, er⟩ := h
  refine ⟨f.left s, s * u * s⁻¹, p, hu.left s, ?_⟩
  rw [er, conj_pow]

theorem Rot.fix {N : ℕ} (h : Rot N A r) : move r A = A := by
  obtain ⟨f, u, p, hu, er⟩ := h
  rw [er]
  exact (hu.power N).fix

theorem Rot.orient {N : ℕ} (h : Rot N A r) (hr : r ≠ 1) :
    ∃ (f : Track A) (u : F) (p : ℤ), 0 < p ∧ Shift f u p ∧ Shift f r (N * p) := by
  obtain ⟨f, u, p, hu, er⟩ := h
  rcases lt_trichotomy 0 p with hp | hp | hp
  · exact ⟨f, u, p, hp, hu, by rw [er]; exact hu.power N⟩
  · have a : u = 1 := by
      apply mul_right_cancel (b := f.v 0)
      rw [hu 0, ← hp, zero_add, one_mul]
    exact (hr (er.trans (by rw [a, one_pow]))).elim
  · exact ⟨f.flip, u, -p, by omega, hu.flip, by rw [er]; exact hu.flip.power N⟩

theorem periodic_window {P : ℤ → Prop} (hp : 0 < p) (h : Function.Periodic P p)
    (base : ∀ i, 0 ≤ i → i < p → P i) (i : ℤ) : P i := by
  have a := base (i % p) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hp)
  have e := h.sub_zsmul_eq (x := i) (i / p)
  rw [Int.zsmul_eq_mul] at e
  rw [Int.emod_def, mul_comm p] at a
  exact e.mp a

def edge (f : Track A) (i : ℤ) := (f.v i)⁻¹ * f.v (i + 1)

theorem Shift.periodic (h : Shift f u p) : Function.Periodic (edge f) p := by
  intro i
  unfold edge
  rw [show i + p + 1 = i + 1 + p by omega, ← h i, ← h (i + 1)]
  simp [mul_assoc]

theorem Line.align (h : Line A p) (hx : x ∈ A) (hy : y ∈ A) :
    ∃ f : Track A, f.v 0 = x ∧ f.v (d x y) = y ∧ Function.Periodic (edge f) p := by
  obtain ⟨_, f, u, a⟩ := h
  obtain ⟨g, b, c, e | e⟩ := a.align hx hy
  · exact ⟨g, b, c, e.periodic⟩
  · exact ⟨g, b, c, by simpa only [neg_neg] using e.inv.periodic⟩

theorem overlap (ha : Line A p) (hb : Line B q) (ax : x ∈ A) (ay : y ∈ A)
    (bx : x ∈ B) (by' : y ∈ B) (h : p + q ≤ d x y) : A = B := by
  obtain ⟨f, f0, fn, fp⟩ := ha.align ax ay
  obtain ⟨g, g0, gn, gq⟩ := hb.align bx by'
  have hp := ha.1
  have hq := hb.1
  have e : ∀ i, 0 ≤ i → i ≤ d x y → f.v i = g.v i := by
    intro i hi hj
    have a := f.mid hi hj
    have b := g.mid hi hj
    rw [f0, fn] at a
    rw [g0, gn] at b
    apply unique a b
    rw [← f0, f.metric, f0, ← g0, g.metric]
  have eq : ∀ i, 0 ≤ i → i < d x y → edge f i = edge g i := by
    intro i hi hj
    unfold edge
    rw [e i hi (by omega), e (i + 1) (by omega) (by omega)]
  have gp : Function.Periodic (edge g) p := by
    refine periodic_window (P := fun i => edge g (i + p) = edge g i) hq ?_ ?_
    · intro i
      change (edge g (i + q + p) = edge g (i + q)) = (edge g (i + p) = edge g i)
      rw [show i + q + p = i + p + q by omega, gq _, gq _]
    · intro i hi hj
      rw [← eq (i + p) (by omega) (by omega), ← eq i hi (by omega), fp _]
  have ee : ∀ i, edge f i = edge g i := by
    refine periodic_window (P := fun i => edge f i = edge g i) hp ?_ ?_
    · intro i
      change (edge f (i + p) = edge g (i + p)) = (edge f i = edge g i)
      rw [fp _, gp _]
    · exact fun i hi hj => eq i hi (by omega)
  have allEq : ∀ i, f.v i = g.v i := by
    refine periodic_window (P := fun i => f.v i = g.v i) (p := 1) (by decide) ?_ ?_
    · intro i
      change (f.v (i + 1) = g.v (i + 1)) = (f.v i = g.v i)
      apply propext
      have a : f.v (i + 1) = f.v i * edge f i := by simp [edge]
      have b : g.v (i + 1) = g.v i * edge g i := by simp [edge]
      rw [a, b, ee, mul_left_inj]
    · intro i hi hj
      rw [show i = 0 by omega, f0, g0]
  ext z
  rw [f.onto, g.onto]
  simp only [allEq]

def Close (S A : Set F) : Prop := ∃ x, x ∈ S ∧ x ∈ A

def Near (S : Set F) (x : F) : Prop :=
  x ∈ S ∨ ∃ A, Short A ∧ Close S A ∧ x ∈ A

def Off (S A : Set F) (x : F) : Prop :=
  x ∈ S ∨ ∃ B, Short B ∧ Close S B ∧ B ≠ A ∧ x ∈ B

theorem Near.off (h : Near S x) (a : x ∉ A) : Off S A x := by
  rcases h with h | ⟨B, b, c, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨B, b, c, by rintro rfl; contradiction, e⟩

theorem Off.mid (h : Off S A x) (hs : Tree S) (hy : y ∈ S) (m : Mid x z y) :
    Off S A z := by
  rcases h with h | ⟨B, b, ⟨w, hw, hw'⟩, ne, e⟩
  · exact Or.inl (hs h hy m)
  rcases thin m w with a | a
  · exact Or.inr ⟨B, b, ⟨w, hw, hw'⟩, ne, b.tree e hw' a⟩
  · exact Or.inl (hs hw hy a)

theorem Near.mid (h : Near S x) (hs : Tree S) (hy : y ∈ S) (m : Mid x z y) :
    Near S z := by
  rcases h with h | ⟨B, b, ⟨w, hw, hw'⟩, e⟩
  · exact Or.inl (hs h hy m)
  rcases thin m w with a | a
  · exact Or.inr ⟨B, b, ⟨w, hw, hw'⟩, b.tree e hw' a⟩
  · exact Or.inl (hs hw hy a)

def Narrow (S A : Set F) (p : ℤ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → x ∈ A → y ∈ S → y ∈ A → d x y ≤ 2 * (p + 100) + 2

theorem far (hs : Tree S) (ha : Line A p) (hy : y ∈ S) (hy' : y ∈ A)
    (hx : x ∈ A) (h : ∀ z ∈ S, z ∈ A → p + 100 < d x z) : ¬ Off S A x := by
  obtain ⟨hp, f, t⟩ := ha
  have bound := h y hy hy'
  rintro (e | ⟨B, ⟨q, hb, hq⟩, ⟨w, hw, hw'⟩, ne, e⟩)
  · have := h x e hx
    rw [dd] at this
    omega
  obtain ⟨z, m, ez⟩ := point x y (i := p + 100) (by omega) (by omega)
  have za := f.tree hx hy' m
  rcases thin m w with a | a
  · have zb := Short.tree (A := B) ⟨q, hb, hq⟩ e hw' a
    exact ne (overlap hb ⟨hp, f, t⟩ e zb hx za (by omega))
  · have := h z (hs hw hy a) za
    omega

def Cube (v : Word) : Prop := ∃ l u t : Word, u ≠ [] ∧ v = l ++ u ++ u ++ u ++ t

theorem Shift.cube (h : Shift f u p) (hp : 0 < p) (e : i + 3 * p ≤ j) :
    Cube (word (f.v i) (f.v j)) := by
  have a : ∀ k, word (f.v (k + p)) (f.v (k + p + p)) =
      word (f.v k) (f.v (k + p)) := by
    intro k
    refine Eq.trans ?_ (wl u (f.v k) (f.v (k + p)))
    rw [h k, h (k + p)]
  refine ⟨[], word (f.v i) (f.v (i + p)), word (f.v (i + p + p + p)) (f.v j), ?_, ?_⟩
  · intro he
    have he' := f.metric i (i + p)
    rw [d, he, List.length_nil] at he'
    omega
  · rw [(f.mid (i := i) (j := i + p) (k := j) (by omega) (by omega)).split,
      (f.mid (i := i + p) (j := i + p + p) (k := j) (by omega) (by omega)).split,
      (f.mid (i := i + p + p) (j := i + p + p + p) (k := j) (by omega) (by omega)).split,
      a (i + p), a i]
    simp only [List.nil_append, List.append_assoc]

structure Segment (A : Set F) (x y : F) : Prop where
  start : x ∈ A
  finish : y ∈ A
  pos : 0 < d x y
  long : ∃ p, Line A p ∧ p + 100 ≤ d x y
  cube : Cube (word x y)

theorem bridge (hs : Tree S) (hc : Close S A) (hr : Rot 667 A r) (hne : r ≠ 1)
    (hn : ∀ p, Line A p → Narrow S A p) :
    ∃ a b, Segment A a b ∧ (∀ x, Off S A x → Mid x a b) ∧
      ∀ y, Off (move r S) A y → Mid a b y := by
  obtain ⟨f, u, p, hp, hu, shift⟩ := hr.orient hne
  rw [Nat.cast_ofNat] at shift
  have ha : Line A p := ⟨hp, f, u, hu⟩
  have bound : ∀ i j, f.v i ∈ S → f.v j ∈ S → j - i ≤ 2 * (p + 100) + 2 := by
    intro i j hi hj
    have e := hn p ha hi (f.mem i) hj (f.mem j)
    rw [f.metric] at e
    omega
  obtain ⟨w, hw, hw'⟩ := hc
  obtain ⟨k, rfl⟩ := (f.onto _).mp hw'
  obtain ⟨l, hl, low⟩ := Int.exists_least_of_bdd (P := fun i => f.v i ∈ S)
    ⟨k - (2 * (p + 100) + 2), fun i hi => by have := bound i k hi hw; omega⟩ ⟨k, hw⟩
  let i := l + 3 * p + 303
  let j := l + 667 * p - p - 101
  have hi : i = l + 3 * p + 303 := rfl
  have hj : j = l + 667 * p - p - 101 := rfl
  have right : f.v (l + 667 * p) ∈ move r S := by
    rw [← shift l, moved]
    exact hl
  refine ⟨f.v i, f.v j, ⟨f.mem i, f.mem j, ?_, ⟨p, ha, ?_⟩, hu.cube hp (by omega)⟩, ?_, ?_⟩
  · rw [f.metric]
    omega
  · rw [f.metric]
    omega
  · intro x hx
    have m := f.mid (i := l) (j := i) (k := j) (by omega) (by omega)
    apply (thin m x).resolve_left
    intro a
    refine far hs ha hl (f.mem l) (f.mem i) ?_ (hx.mid hs hl a.rev)
    intro z hz hz'
    obtain ⟨t, rfl⟩ := (f.onto _).mp hz'
    have := bound l t hl hz
    rw [f.metric]
    omega
  · intro y hy
    have m := f.mid (i := i) (j := j) (k := l + 667 * p) (by omega) (by omega)
    apply (thin m y).resolve_right
    intro a
    refine far (hs.moveBy _) ha right (f.mem _) (f.mem j) ?_ (hy.mid (hs.moveBy _) right a)
    intro z hz hz'
    obtain ⟨t, rfl⟩ := (f.onto _).mp hz'
    change r⁻¹ * f.v t ∈ S at hz
    rw [shift.inv t] at hz
    have := low _ hz
    rw [f.metric]
    omega

structure Stage where
  H : Subgroup F
  W : Set F
  root : (1 : F) ∈ W
  tree : Tree W
  stable : ∀ ⦃g⦄, g ∈ H → move g W = W
  cubes : ∀ ⦃g⦄, g ∈ H → g ≠ 1 → Cube g.toWord
  width : ∀ ⦃A r⦄, Short A → Rot 667 A r → r ∉ H → ∀ p, Line A p → Narrow W A p

namespace Stage

variable (D : Stage)

def copy (s : F) := move s D.W

theorem treeAt (s : F) : Tree (D.copy s) := D.tree.moveBy s

theorem atOne : D.copy 1 = D.W := move_one _

theorem center (s : F) : s ∈ D.copy s := by
  change s⁻¹ * s ∈ D.W
  rw [inv_mul_cancel]
  exact D.root

theorem copy_mul (r s : F) : D.copy (r * s) = move r (D.copy s) := move_mul _ _ _

variable {D} {n m : ℕ}

theorem same (h : s⁻¹ * t ∈ D.H) : D.copy t = D.copy s := by
  have e := D.copy_mul s (s⁻¹ * t)
  rw [mul_inv_cancel_left, show D.copy (s⁻¹ * t) = D.W from D.stable h] at e
  exact e

theorem widthAt (ha : Short A) (hr : Rot 667 A r) (ne : s⁻¹ * (r * s) ∉ D.H)
    (p : ℤ) (a : Line A p) : Narrow (D.copy s) A p := by
  have b := hr.left s⁻¹
  rw [inv_inv, mul_assoc] at b
  intro x y hx ax hy ay
  rw [← dl s⁻¹]
  exact D.width (ha.left s⁻¹) b ne p (a.left s⁻¹)
    hx ((moved _ _ _).mpr ax) hy ((moved _ _ _).mpr ay)

inductive Walk (D : Stage) : ℕ → F → F → Prop
  | base {s t : F} : s⁻¹ * t ∈ D.H → Walk D 0 s t
  | step {n : ℕ} {s t : F} {A : Set F} {r : F} :
      Short A → Close (D.copy s) A → Rot 667 A r → Walk D n (r * s) t → Walk D (n + 1) s t

theorem Walk.refl (D : Stage) (s : F) : Walk D 0 s s := .base (by simp)

theorem Walk.uncons (h : D.Walk (n + 1) s t) :
    ∃ A r, Short A ∧ Close (D.copy s) A ∧ Rot 667 A r ∧ D.Walk n (r * s) t := by
  cases h with
  | step a b c rest => exact ⟨_, _, a, b, c, rest⟩

theorem Walk.start (h : D.Walk n s t) (a : u⁻¹ * s ∈ D.H) : D.Walk n u t := by
  induction h generalizing u with
  | base b =>
    exact .base (by simpa only [mul_assoc, mul_inv_cancel_left] using D.H.mul_mem a b)
  | step ha hc hr _ ih =>
    rw [same a] at hc
    refine .step ha hc hr ?_
    apply ih
    simpa [mul_assoc] using a

theorem Walk.trans (h : D.Walk n s t) (b : D.Walk m t u) : D.Walk (m + n) s u := by
  induction h with
  | base a => exact b.start a
  | step ha hc hr _ ih => exact .step ha hc hr (ih b)

theorem nextClose (a : Close (D.copy s) A) (b : Rot 667 A r) :
    Close (D.copy (r * s)) A := by
  obtain ⟨x, hx, ax⟩ := a
  rw [D.copy_mul]
  refine ⟨r * x, (moved _ _ _).mpr hx, ?_⟩
  have h := (moved r x A).mpr ax
  rwa [b.fix] at h

theorem Walk.back (h : D.Walk n s t) : D.Walk n t s := by
  induction h with
  | base a => exact .base (by simpa using D.H.inv_mem a)
  | @step n s t A r ha hc hr _ ih =>
    have one : D.Walk 1 (r * s) s :=
      .step ha (nextClose hc hr) hr.inv (by rw [inv_mul_cancel_left]; exact .refl D _)
    simpa only [Nat.add_comm 1] using ih.trans one

theorem Walk.left (h : D.Walk n s t) (u : F) : D.Walk n (u * s) (u * t) := by
  induction h with
  | base a => exact .base (by simpa [mul_assoc] using a)
  | @step n s t A r ha hc hr _ ih =>
    obtain ⟨x, hx, ax⟩ := hc
    refine .step (ha.left u) ?_ (hr.left u) ?_
    · rw [D.copy_mul]
      exact ⟨u * x, (moved _ _ _).mpr hx, (moved _ _ _).mpr ax⟩
    · simpa only [mul_assoc, inv_mul_cancel_left] using ih

def groupOf (D : Stage) : Subgroup F where
  carrier := {g | ∃ n, D.Walk n 1 g}
  one_mem' := ⟨0, .refl D _⟩
  mul_mem' := by
    rintro x y ⟨n, h⟩ ⟨m, a⟩
    have b := a.left x
    rw [mul_one] at b
    exact ⟨_, h.trans b⟩
  inv_mem' := by
    rintro x ⟨n, h⟩
    exact ⟨n, by simpa using h.back.left x⁻¹⟩

theorem enlarge (D : Stage) : D.H ≤ D.groupOf := by
  intro g hg
  exact ⟨0, .base (by simpa using hg)⟩

theorem reach (h : s ∈ D.groupOf) (b : D.Walk n s t) : t ∈ D.groupOf := by
  obtain ⟨m, a⟩ := h
  exact ⟨_, a.trans b⟩

theorem between (a : s ∈ D.groupOf) (b : t ∈ D.groupOf) : ∃ n, D.Walk n s t := by
  obtain ⟨n, h⟩ := a
  obtain ⟨m, e⟩ := b
  exact ⟨_, h.back.trans e⟩

theorem absorb (a : s ∈ D.groupOf) (ha : Short A) (hc : Close (D.copy s) A)
    (hr : Rot 667 A r) : r ∈ D.groupOf := by
  have h : D.Walk 1 s (r * s) := .step ha hc hr (.refl D _)
  have b : r * s ∈ D.groupOf := reach a h
  have e := D.groupOf.mul_mem b (D.groupOf.inv_mem a)
  rwa [mul_inv_cancel_right] at e

def EndAt (D : Stage) (y : F) (P : F → Prop) : Prop :=
  ∀ t, P t → y ∈ D.copy t ∨ (Near (D.copy t) y ∧ ∀ v, Near (D.copy v) y → P v)

theorem first_segment {P : F → Prop} (endAt : D.EndAt y P)
    (ha : Short A) (hc : Close (D.copy s) A) (hr : Rot 667 A r)
    (path : D.Walk n (r * s) t) (ht : P t)
    (best : ∀ m v, D.Walk m s v → P v → n + 1 ≤ m) :
    ∃ a b, Segment A a b ∧ Mid a b y ∧ ∀ x, Off (D.copy s) A x → Mid x a b := by
  induction n generalizing s A r with
  | zero =>
    have ne : s⁻¹ * (r * s) ∉ D.H :=
      fun h => (Nat.not_succ_le_self 0) (best 0 t (path.start h) ht)
    have hne : r ≠ 1 := by rintro rfl; simp at ne
    obtain ⟨a, b, ab, front, back⟩ :=
      bridge (D.treeAt s) hc hr hne (widthAt ha hr ne)
    refine ⟨a, b, ab, back y ?_, front⟩
    rw [← D.copy_mul]
    cases path with
    | base h =>
      rw [← same h]
      rcases endAt t ht with hy | ⟨hy, allP⟩
      · exact Or.inl hy
      apply hy.off
      intro e
      have := best _ _ (.refl D s) (allP s (Or.inr ⟨A, ha, hc, e⟩))
      omega
  | succ n ih =>
    have ne : s⁻¹ * (r * s) ∉ D.H :=
      fun h => (Nat.not_succ_le_self (n + 1)) (best (n + 1) t (path.start h) ht)
    have hne : r ≠ 1 := by rintro rfl; simp at ne
    obtain ⟨a, b, ab, front, back⟩ :=
      bridge (D.treeAt s) hc hr hne (widthAt ha hr ne)
    refine ⟨a, b, ab, ?_, front⟩
    obtain ⟨B, v, hb, hd, hv, rest⟩ := path.uncons
    have diff : B ≠ A := by
      intro eq
      subst B
      have joined : D.Walk (n + 1) s t :=
        .step ha hc (hr.mul hv) (by rw [mul_assoc]; exact rest)
      have := best _ _ joined ht
      omega
    have best' : ∀ m w, D.Walk m (r * s) w → P w → n + 1 ≤ m := by
      intro m w h hw
      have := best _ _ (.step ha hc hr h) hw
      omega
    obtain ⟨c, e, ce, cy, before⟩ := ih (s := r * s) (A := B) (r := v) hb hd hv rest best'
    have m := before a (Or.inr ⟨A, ha, nextClose hc hr, diff.symm, ab.start⟩)
    have ac := (join_mid m cy ce.pos).1
    have bc := back c (by
      rw [← D.copy_mul]
      exact Or.inr ⟨B, hb, hd, diff, ce.start⟩)
    have := tri b c y
    have := tri a b y
    unfold Mid at ac bc ⊢
    omega

theorem newCubes (h : s ∈ D.groupOf) (hs : s ≠ 1) : Cube s.toWord := by
  classical
  have ex : ∃ n, D.Walk n 1 s := h
  have best : ∀ m v, D.Walk m 1 v → v = s → Nat.find ex ≤ m := by
    rintro m v a rfl
    exact Nat.find_min' ex a
  have path := Nat.find_spec ex
  generalize Nat.find ex = n at path best
  cases n with
  | zero =>
    cases path with
    | base a => exact D.cubes (by simpa using a) hs
  | succ n =>
    obtain ⟨A, r, ha, hc, hr, rest⟩ := path.uncons
    have last : D.EndAt s (fun v => v = s) := by
      rintro t rfl
      exact Or.inl (D.center _)
    obtain ⟨a, b, ab, back, front⟩ := first_segment last ha hc hr rest rfl best
    have m := front 1 (Or.inl (D.center 1))
    obtain ⟨l, u, v, hu, e⟩ := ab.cube
    refine ⟨word 1 a ++ l, u, v ++ word b s, hu, ?_⟩
    rw [show s.toWord = word 1 s by simp [word], (join_mid m back ab.pos).1.split,
      back.split, e]
    simp only [List.append_assoc]

def core (D : Stage) : Set F := {x | ∃ s ∈ D.groupOf, Near (D.copy s) x}

theorem included (D : Stage) : D.W ⊆ D.core := by
  intro x hx
  exact ⟨1, D.groupOf.one_mem, Or.inl (by rw [D.atOne]; exact hx)⟩

theorem coreLeft (hs : s ∈ D.groupOf) (hx : x ∈ D.core) : s * x ∈ D.core := by
  obtain ⟨t, ht, h⟩ := hx
  refine ⟨s * t, D.groupOf.mul_mem hs ht, ?_⟩
  rw [D.copy_mul]
  rcases h with h | ⟨A, ha, ⟨w, hw, wa⟩, ax⟩
  · exact Or.inl ((moved _ _ _).mpr h)
  · exact Or.inr ⟨move s A, ha.left s,
      ⟨s * w, (moved _ _ _).mpr hw, (moved _ _ _).mpr wa⟩, (moved _ _ _).mpr ax⟩

theorem corePath (hs : s ∈ D.groupOf) (path : D.Walk n s t)
    (hx : Near (D.copy s) x) (hy : Near (D.copy t) y) (m : Mid x z y) : z ∈ D.core := by
  induction path generalizing x with
  | @base s t h =>
    rw [same h] at hy
    refine ⟨s, hs, ?_⟩
    rcases thin m s with a | a
    · exact hx.mid (D.treeAt s) (D.center s) a
    · exact hy.mid (D.treeAt s) (D.center s) a.rev
  | @step n s t A r ha hc hr _ ih =>
    have hnext := nextClose hc hr
    obtain ⟨w, hw, aw⟩ := hc
    have h' : r * s ∈ D.groupOf := reach hs (.step ha ⟨w, hw, aw⟩ hr (.refl D _))
    rcases thin m w with a | a
    · exact ⟨s, hs, hx.mid (D.treeAt s) hw a⟩
    · exact ih (x := w) h' (Or.inr ⟨A, ha, hnext, aw⟩) hy a

theorem coreTree (D : Stage) : Tree D.core := by
  rintro x z y ⟨s, hs, hx⟩ ⟨t, ht, hy⟩ m
  obtain ⟨n, path⟩ := between hs ht
  exact corePath hs path hx hy m

theorem commonCopy (ha : Short A) (hr : Rot 667 A r) (ne : r ∉ D.groupOf)
    (hx : x ∈ D.core) (ax : x ∈ A) (hy : y ∈ D.core) (ay : y ∈ A) :
    ∃ s ∈ D.groupOf, Near (D.copy s) x ∧ Near (D.copy s) y := by
  classical
  have ex : ∃ n, ∃ s t, s ∈ D.groupOf ∧ Near (D.copy s) x ∧
      Near (D.copy t) y ∧ D.Walk n s t := by
    obtain ⟨s, hs, a⟩ := hx
    obtain ⟨t, ht, b⟩ := hy
    obtain ⟨n, path⟩ := between hs ht
    exact ⟨n, s, t, hs, a, b, path⟩
  obtain ⟨s, t, hs, a, b, path⟩ := Nat.find_spec ex
  have best : ∀ m u v, u ∈ D.groupOf → Near (D.copy u) x →
      Near (D.copy v) y → D.Walk m u v → Nat.find ex ≤ m :=
    fun _ u v h c e l => Nat.find_min' ex ⟨u, v, h, c, e, l⟩
  generalize Nat.find ex = n at path best
  cases n with
  | zero =>
    cases path with
    | base h =>
      rw [same h] at b
      exact ⟨s, hs, a, b⟩
  | succ n =>
    obtain ⟨B, v, hb, hc, hv, rest⟩ := path.uncons
    have xb : x ∉ B := by
      intro e
      have mem := D.groupOf.mul_mem (absorb hs hb hc hv) hs
      have := best _ _ _ mem (Or.inr ⟨B, hb, nextClose hc hv, e⟩) b rest
      omega
    have last : D.EndAt y (fun u => Near (D.copy u) y) :=
      fun _ h => Or.inr ⟨h, fun _ e => e⟩
    obtain ⟨c, e, ce, back, front⟩ := first_segment last hb hc hv rest b
      (fun m w l d' => best m s w hs a d' l)
    have m := join_mid (front x (a.off xb)) back ce.pos
    obtain ⟨q, line, len⟩ := ce.long
    have ta := ha.tree
    obtain ⟨p, period, hp⟩ := ha
    have eq := overlap line period ce.start ce.finish
      (ta ax ay m.1) (ta ax ay m.2) (by omega)
    subst B
    exact (ne (absorb hs hb hc hr)).elim

theorem coreWidth (ha : Short A) (hr : Rot 667 A r) (ne : r ∉ D.groupOf)
    (line : Line A p) (hx : x ∈ D.core) (ax : x ∈ A) (hy : y ∈ D.core) (ay : y ∈ A) :
    d x y ≤ 2 * (p + 100) := by
  obtain ⟨s, hs, a, b⟩ := commonCopy ha hr ne hx ax hy ay
  have miss : ∀ z ∈ A, z ∉ D.copy s :=
    fun z hz h => ne (absorb hs ha ⟨z, h, hz⟩ hr)
  have bound : ∀ v w, Near (D.copy s) v → v ∈ A → w ∈ A → Mid v w s →
      d v w < p + 100 := by
    intro v w hv av aw m
    rcases hv with e | ⟨B, ⟨q, hb, hq⟩, ⟨t, ht, bt⟩, bv⟩
    · exact (miss v av e).elim
    have bw := (thin m t).resolve_right (fun h => miss w aw (D.treeAt s ht (D.center s) h))
    have wb := Short.tree (A := B) ⟨q, hb, hq⟩ bv bt bw
    by_contra! h
    have eq := overlap hb line bv wb av aw (by omega)
    subst B
    exact miss t bt ht
  by_contra! h
  have hp := line.1
  obtain ⟨z, m, e⟩ := point x y (i := p + 100) (by omega) (by omega)
  have az := ha.tree ax ay m
  rcases thin m s with a' | a'
  · have := bound x z a ax az a'
    omega
  · have := bound y z b ay az a'.rev
    have := ds y z
    unfold Mid at m
    omega

def thick (D : Stage) : Set F := {x | ∃ w ∈ D.core, d x w ≤ 1}

theorem thickTree (D : Stage) : Tree D.thick := by
  rintro x z y ⟨u, hu, a⟩ ⟨v, hv, b⟩ m
  rcases thin m u with h | h
  · exact ⟨u, hu, by have := nn x z; unfold Mid at h; omega⟩
  rcases thin h v with e | e
  · exact ⟨z, D.coreTree hu hv e, by rw [dd]; decide⟩
  · exact ⟨v, hv, by
      have := nn z y
      have := ds z v
      have := ds v y
      unfold Mid at e
      omega⟩

theorem interior (hx : x ∈ D.thick) (hy : y ∈ D.thick) (m : Mid x z y)
    (a : 0 < d x z) (b : 0 < d z y) : z ∈ D.core := by
  obtain ⟨u, hu, eu⟩ := hx
  obtain ⟨v, hv, ev⟩ := hy
  rcases thin m u with h | h
  · have := nn z u
    unfold Mid at h
    rwa [(dz z u).mp (by omega)]
  rcases thin h v with e | e
  · exact D.coreTree hu hv e
  · have := nn v z
    have := ds v y
    unfold Mid at e
    rwa [← (dz v z).mp (by omega)]

theorem thickWidth (ha : Short A) (hr : Rot 667 A r) (ne : r ∉ D.groupOf)
    (p : ℤ) (line : Line A p) : Narrow D.thick A p := by
  intro x y hx ax hy ay
  by_contra! h
  have := line.1
  obtain ⟨u, a, eu⟩ := point x y (i := 1) (by omega) (by omega)
  obtain ⟨v, b, ev⟩ := point x y (i := d x y - 1) (by omega) (by omega)
  have ma := a
  have mb := b
  unfold Mid at ma mb
  have hu := interior hx hy a (by omega) (by omega)
  have hv := interior hx hy b (by omega) (by omega)
  have bound := coreWidth ha hr ne line hu (ha.tree ax ay a) hv (ha.tree ax ay b)
  have := along a b (by omega)
  omega

theorem thickLeft (hs : s ∈ D.groupOf) (hx : x ∈ D.thick) : s * x ∈ D.thick := by
  obtain ⟨u, hu, e⟩ := hx
  exact ⟨s * u, coreLeft hs hu, by rw [dl]; exact e⟩

def grow (D : Stage) : Stage where
  H := D.groupOf
  W := D.thick
  root := ⟨1, D.included D.root, by rw [dd]; decide⟩
  tree := D.thickTree
  stable := by
    intro g hg
    ext x
    change g⁻¹ * x ∈ D.thick ↔ _
    exact ⟨fun h => by simpa only [mul_inv_cancel_left] using thickLeft hg h,
      fun h => thickLeft (D.groupOf.inv_mem hg) h⟩
  cubes := by
    intro g hg hn
    exact newCubes hg hn
  width := by
    intro A r ha hr hn
    exact thickWidth ha hr hn

def seed : Stage where
  H := ⊥
  W := {1}
  root := rfl
  tree := by
    intro x y z hx hz m
    change x = 1 at hx
    change z = 1 at hz
    subst x z
    change y = 1
    apply (dz y 1).mp
    have := ds y 1
    rw [Mid, dd] at m
    omega
  stable := by
    intro g hg
    rw [Subgroup.mem_bot.mp hg, move_one]
  cubes := by
    intro g hg h
    exact (h (Subgroup.mem_bot.mp hg)).elim
  width := by
    intro A r ha hr ne p line x y hx ax hy ay
    have := line.1
    rw [show x = 1 from hx, show y = 1 from hy, dd]
    omega

def stage : ℕ → Stage
  | 0 => seed
  | n + 1 => (stage n).grow

theorem covers (n : ℕ) (x : F) (h : d 1 x ≤ n) : x ∈ (stage n).W := by
  induction n generalizing x with
  | zero =>
    have := nn 1 x
    rw [← (dz 1 x).mp (by omega)]
    exact (stage 0).root
  | succ n ih =>
    have := nn 1 x
    obtain ⟨z, m, e⟩ := point 1 x (i := min (n : ℤ) (d 1 x)) (by omega) (by omega)
    change x ∈ (stage n).thick
    refine ⟨z, (stage n).included (ih z (by omega)), ?_⟩
    rw [ds]
    unfold Mid at m
    omega

noncomputable def limitGroup := ⨆ n, (stage n).H

theorem limitRot {N : ℕ} (hN : N = 667) (ha : Short A) (hr : Rot N A r) :
    r ∈ limitGroup := by
  subst N
  obtain ⟨f, u, p, hu, he⟩ := hr
  let n := (d 1 (f.v 0)).toNat
  have h : f.v 0 ∈ (stage n).copy 1 := by
    rw [atOne]
    exact covers n _ (by unfold n; omega)
  have sub : (stage (n + 1)).H ≤ limitGroup := le_iSup (fun j => (stage j).H) (n + 1)
  exact sub (absorb (stage n).groupOf.one_mem ha ⟨_, h, f.mem 0⟩ ⟨f, u, p, hu, he⟩)

theorem limitCube (h : x ∈ limitGroup) (hne : x ≠ 1) : Cube x.toWord := by
  have mono : Monotone (fun n => (stage n).H) :=
    monotone_nat_of_le_succ fun n => (stage n).enlarge
  obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed mono.directed_le).mp h
  exact (stage n).cubes hn hne

end Stage

/- Interpolating the orbit of a cyclically reduced element. -/

def Fit (u : F) (p i : ℤ) (x : F) : Prop :=
  ∃ a b : ℤ, d (u ^ a) x = i - a * p ∧ d x (u ^ b) = b * p - i

def Orbit (u : F) (p : ℤ) : Prop :=
  ∀ a b : ℤ, a ≤ b → d (u ^ a) (u ^ b) = b * p - a * p

theorem Orbit.existsFit (h : Orbit u p) (hp : 0 < p) (i : ℤ) :
    ∃ x, Fit u p i x := by
  let a := i / p
  have r : i % p = i - a * p := by rw [Int.emod_def, mul_comm p]
  have lo := Int.emod_nonneg i (ne_of_gt hp)
  have hi := Int.emod_lt_of_pos i hp
  have e := h a (a + 1) (by omega)
  rw [add_mul, one_mul] at e
  obtain ⟨x, m, ex⟩ := point (u ^ a) (u ^ (a + 1)) (i := i - a * p) (by omega) (by omega)
  refine ⟨x, a, a + 1, ex, ?_⟩
  rw [add_mul, one_mul]
  unfold Mid at m
  omega

theorem Orbit.extendFit (h : Orbit u p) (hp : 0 < p) {a b l r : ℤ}
    (e : d (u ^ a) x = i - a * p) (e' : d x (u ^ b) = b * p - i)
    (hl : l ≤ a) (hr : b ≤ r) :
    Mid (u ^ l) x (u ^ r) ∧ d (u ^ l) x = i - l * p := by
  have hab : a ≤ b := by
    have := nn (u ^ a) x
    have := nn x (u ^ b)
    by_contra! lt
    have := mul_lt_mul_of_pos_right lt hp
    omega
  have := h l a hl
  have := h b r hr
  have := h l r (hl.trans (hab.trans hr))
  have := tri (u ^ l) (u ^ a) x
  have := tri x (u ^ b) (u ^ r)
  have := tri (u ^ l) x (u ^ r)
  unfold Mid
  constructor <;> omega

theorem Orbit.distance (h : Orbit u p) (hp : 0 < p)
    (a : Fit u p i x) (b : Fit u p j y) : d x y = max (j - i) (i - j) := by
  obtain ⟨l, r, e, e'⟩ := a
  obtain ⟨s, t, g, g'⟩ := b
  obtain ⟨m, ex⟩ := h.extendFit hp e e' (min_le_left l s) (le_max_left r t)
  obtain ⟨n, ey⟩ := h.extendFit hp g g' (min_le_right l s) (le_max_right r t)
  rcases le_total i j with he | he
  · rw [along m n (by omega)]
    omega
  · rw [ds, along n m (by omega)]
    omega

theorem Orbit.axis (h : Orbit u p) (hp : 0 < p) :
    ∃ (A : Set F) (f : Track A), Shift f u p := by
  choose v hv using h.existsFit hp
  let f : Track (Set.range v) :=
    { v := v
      metric := fun a b => h.distance hp (hv a) (hv b)
      onto := fun _ => Iff.rfl }
  refine ⟨_, f, ?_⟩
  intro i
  have hx : Fit u p (i + p) (u * v i) := by
    obtain ⟨a, b, e, g⟩ := hv i
    refine ⟨1 + a, 1 + b, ?_, ?_⟩
    · rw [zpow_one_add, dl, e, add_mul, one_mul]
      omega
    · rw [zpow_one_add, dl, g, add_mul, one_mul]
      omega
  apply (dz _ _).mp
  change d (u * v i) (v (i + p)) = 0
  rw [h.distance hp hx (hv _)]
  omega

theorem cyclicOrbit {L : Word} (h : FreeGroup.IsCyclicallyReduced L) :
    Orbit (FreeGroup.mk L) L.length := by
  let u := FreeGroup.mk L
  have lengths : ∀ n : ℕ, ((u ^ n).toWord.length : ℤ) = n * (L.length : ℤ) := by
    intro n
    have e : u.toWord = L := by
      rw [show u = FreeGroup.mk L from rfl, FreeGroup.toWord_mk, h.isReduced.reduce_eq]
    rw [FreeGroup.toWord_pow, e, (h.flatten_replicate n).isReduced.reduce_eq]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, Nat.cast_add,
        Nat.cast_succ, ih]
      ring
  intro a b hab
  change d (u ^ a) (u ^ b) = _
  have eq : (u ^ a)⁻¹ * u ^ b = u ^ (b - a).toNat := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_neg, ← zpow_add,
      show -a + b = b - a by omega]
  rw [d, word, eq, lengths, Int.toNat_of_nonneg (by omega), sub_mul]

theorem shortPower {N : ℕ} (hN : N = 667) (x : F) (h : x.toWord.length ≤ 100) (c : F) :
    c * x ^ N * c⁻¹ ∈ Stage.limitGroup := by
  let L := FreeGroup.reduceCyclically x.toWord
  let M := FreeGroup.reduceCyclically.conjugator x.toWord
  have split : M ++ L ++ FreeGroup.invRev M = x.toWord :=
    FreeGroup.reduceCyclically.conj_conjugator_reduceCyclically _
  have len : (L.length : ℤ) ≤ 100 := by
    have e := congrArg List.length split
    rw [List.length_append, List.length_append] at e
    omega
  have eq : x = FreeGroup.mk M * FreeGroup.mk L * (FreeGroup.mk M)⁻¹ := by
    rw [FreeGroup.inv_mk, FreeGroup.mul_mk, FreeGroup.mul_mk, split, FreeGroup.mk_toWord]
  by_cases empty : L = []
  · have e : FreeGroup.mk L = 1 := (congrArg FreeGroup.mk empty).trans FreeGroup.one_eq_mk.symm
    rw [e, mul_one, mul_inv_cancel] at eq
    rw [eq]
    simp
  have pos : 0 < (L.length : ℤ) := by
    have := List.length_pos_iff.mpr empty
    omega
  have cyclic : FreeGroup.IsCyclicallyReduced L :=
    FreeGroup.reduceCyclically.isCyclicallyReduced FreeGroup.isReduced_toWord
  obtain ⟨A, f, a⟩ := (cyclicOrbit cyclic).axis pos
  have ha : Short A := ⟨_, ⟨pos, f, _, a⟩, len⟩
  have hr : Rot N A (FreeGroup.mk L ^ N) := ⟨f, FreeGroup.mk L, L.length, a, rfl⟩
  have translated := (hr.left (FreeGroup.mk M)).left c
  rw [eq, conj_pow]
  exact Stage.limitRot hN ((ha.left (FreeGroup.mk M)).left c) translated

theorem contains {N : ℕ} (hN : N = 667) : Subgroup.normalClosure {y : F | ∃ x : F,
    x.toWord.length ≤ 100 ∧ y = x ^ N} ≤ Stage.limitGroup := by
  unfold Subgroup.normalClosure
  apply (Subgroup.closure_le Stage.limitGroup).2
  intro g hg
  obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨c, rfl⟩ := isConj_iff.mp hy
  exact shortPower hN x hx c

end BurnsideTree

theorem OMA.solution :
    OMA.R_BoundedBurnsideProblem_bounded_burnside_problem_R1_H1_R2.H1 := by
  intro g hg hne
  exact BurnsideTree.Stage.limitCube (BurnsideTree.contains (N := 667) rfl hg) hne
