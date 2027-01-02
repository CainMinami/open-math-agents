import OMAStatements.S_arxiv_2410_17905_c2
import Mathlib

/-!
Proof of arxiv-2410.17905-c2. Source of the result: M. Megrelishvili, Key subgroups in the Polish
group of all automorphisms of the rational circle, https://arxiv.org/abs/2410.17905, Theorem 3.1.

The proof given here is more elementary than the one in the paper: it does not use the list of
equivariant compactifications, and the fact that the circle topology is the least Hausdorff group
topology (Chang and Gartside) is proved by the commutator argument. Main steps.
1. For a Hausdorff group topology and an interval `(p,q)`, the set of all `x` with
   `x(p,q) ∩ (p,q) ≠ ∅` is a neighbourhood of `1` (take `f, g` supported in `(p,q)` which do not
   commute; near `1` the elements `x f x⁻¹` and `g` do not commute). Hence `x a ∈ (b,c)` for
   all `x` near `1` if `a ∈ (b,c)`.
2. If `σ` is strictly coarser than `τ₀`, every `σ`-neighbourhood `U` of `1` contains the pointwise
   stabilizer `G_F` of a finite set `F` that avoids `a₀`: conjugate `G_F ⊆ U` by a small `g` with
   `g a₀ ≠ a₀`.
3. So near `1` every `x` is a product of an element of `G_F ⊆ U` and an element of `H`, and the
   neighbourhoods of `1` can be recovered from their traces on `H`.
4. The circle topology is a coarser Hausdorff group topology in which `H` is not open.
-/

open OMA.S_arxiv_2410_17905_c2

namespace KeySub

/-- A coordinate on the rational circle obtained by cutting it at `p`. -/
structure Cut (p : Q0) (s : Q0 → ℚ) : Prop where
  zero : s p = 0
  nonneg : ∀ x, 0 ≤ s x
  lt_one : ∀ x, s x < 1
  inj : ∀ x y, s x = s y → x = y
  surj : ∀ t : ℚ, 0 ≤ t → t < 1 → ∃ x, s x = t
  sb : ∀ a b c : Q0, sbtw a b c ↔
    (s a < s b ∧ s b < s c) ∨ (s b < s c ∧ s c < s a) ∨ (s c < s a ∧ s a < s b)

theorem sbtw_total' {a b c : Q0} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) :
    sbtw a b c ∨ sbtw c b a := by
  by_contra h
  push Not at h
  have h4 : btw c b a := by
    by_contra h5
    exact h.1 (sbtw_iff_not_btw.2 h5)
  have h5 : btw a b c := by
    by_contra h5
    exact h.2 (sbtw_iff_not_btw.2 h5)
  rcases h5.antisymm h4 with h6 | h6 | h6
  · exact h1 h6
  · exact h2 h6
  · exact h3 h6.symm

theorem key_cut (p a b : Q0) : sbtw p a b ↔
    0 < ((AddCircle.equivIco (1 : ℚ) 0 (a - p) : Set.Ico (0 : ℚ) (0 + 1)) : ℚ) ∧
    ((AddCircle.equivIco (1 : ℚ) 0 (a - p) : Set.Ico (0 : ℚ) (0 + 1)) : ℚ) <
      ((AddCircle.equivIco (1 : ℚ) 0 (b - p) : Set.Ico (0 : ℚ) (0 + 1)) : ℚ) := by
  induction p using QuotientAddGroup.induction_on with | H p => ?_
  induction a using QuotientAddGroup.induction_on with | H a => ?_
  induction b using QuotientAddGroup.induction_on with | H b => ?_
  have e : ∀ x : ℚ, ((AddCircle.equivIco (1 : ℚ) 0 ((x : Q0) - (p : Q0)) :
      Set.Ico (0 : ℚ) (0 + 1)) : ℚ) = toIcoMod (one_pos : (0 : ℚ) < 1) 0 (x - p) := by
    intro x
    rw [← AddCircle.coe_sub]
    rfl
  have h0 : sbtw (p : Q0) (a : Q0) (b : Q0) ↔
      toIocMod (one_pos : (0 : ℚ) < 1) 0 (a - p) < toIcoMod (one_pos : (0 : ℚ) < 1) 0 (b - p) := by
    have h1 : sbtw (p : Q0) (a : Q0) (b : Q0) ↔ sbtw (a : Q0) (b : Q0) (p : Q0) :=
      ⟨fun h => sbtw_cyclic_left h, fun h => sbtw_cyclic_right h⟩
    rw [h1, sbtw_iff_not_btw]
    rw [show btw (p : Q0) (b : Q0) (a : Q0) ↔ _ from QuotientAddGroup.btw_coe_iff', not_le]
  rw [h0, e a, e b]
  by_cases hm : (0 : ℚ) ≡ (a - p) [PMOD (1 : ℚ)]
  · have h1 := (AddCommGroup.modEq_iff_toIcoMod_eq_left (one_pos : (0 : ℚ) < 1)).1 hm
    have h2 := (AddCommGroup.modEq_iff_toIocMod_eq_right (one_pos : (0 : ℚ) < 1)).1 hm
    have h3 := toIcoMod_lt_right (one_pos : (0 : ℚ) < 1) 0 (b - p)
    rw [h1, h2]
    constructor
    · intro h; exact absurd h (not_lt.2 h3.le)
    · intro h; exact absurd h.1 (lt_irrefl _)
  · have h1 := (AddCommGroup.not_modEq_iff_toIcoMod_eq_toIocMod (one_pos : (0 : ℚ) < 1)).1 hm
    have h2 := left_lt_toIocMod (one_pos : (0 : ℚ) < 1) 0 (a - p)
    rw [h1]
    exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩

theorem exists_cut (p : Q0) : ∃ s, Cut p s := by
  set s : Q0 → ℚ := fun x =>
    ((AddCircle.equivIco (1 : ℚ) 0 (x - p) : Set.Ico (0 : ℚ) (0 + 1)) : ℚ) with hs
  have hk : ∀ a b, sbtw p a b ↔ 0 < s a ∧ s a < s b := fun a b => key_cut p a b
  have hnn : ∀ x, 0 ≤ s x := fun x => (AddCircle.equivIco (1 : ℚ) 0 (x - p)).2.1
  have hl : ∀ x, s x < 1 := fun x => by
    have := (AddCircle.equivIco (1 : ℚ) 0 (x - p)).2.2
    simpa using this
  have hi : ∀ x y, s x = s y → x = y := by
    intro x y h
    have h1 := (AddCircle.equivIco (1 : ℚ) 0).injective (Subtype.ext h)
    exact sub_left_injective h1
  have hsu : ∀ t : ℚ, 0 ≤ t → t < 1 → ∃ x, s x = t := by
    intro t h0 h1
    refine ⟨(AddCircle.equivIco (1 : ℚ) 0).symm ⟨t, h0, by simpa using h1⟩ + p, ?_⟩
    simp only [hs, add_sub_cancel_right, Equiv.apply_symm_apply]
  have hz : s p = 0 := by
    by_contra hne
    have hpos : 0 < s p := lt_of_le_of_ne (hnn p) (Ne.symm hne)
    obtain ⟨y, hy⟩ := hsu ((s p + 1) / 2) (by linarith [hl p]) (by linarith [hl p])
    exact (sbtw_irrefl_left : ¬ sbtw p p y) ((hk p y).2 ⟨hpos, by rw [hy]; linarith [hl p]⟩)
  have L1 : ∀ a b c, s a < s b → s b < s c → sbtw a b c := by
    intro a b c h1 h2
    rcases (hnn a).eq_or_lt with h3 | h3
    · have : a = p := hi _ _ (by rw [hz, ← h3])
      subst this
      exact (hk b c).2 ⟨by rw [h3]; exact h1, h2⟩
    · have h4 : sbtw p a b := (hk a b).2 ⟨h3, h1⟩
      have h5 : sbtw p b c := (hk b c).2 ⟨h3.trans h1, h2⟩
      have h6 : sbtw b c p := sbtw_cyclic_left h5
      have h7 : sbtw b p a := sbtw_cyclic_right h4
      exact sbtw_cyclic_right (sbtw_trans_right h6 h7)
  refine ⟨s, hz, hnn, hl, hi, hsu, fun a b c => ⟨fun h => ?_, ?_⟩⟩
  · have n1 : s a ≠ s b := fun h' => by
      have := hi _ _ h'; subst this; exact sbtw_irrefl_left h
    have n2 : s b ≠ s c := fun h' => by
      have := hi _ _ h'; subst this; exact sbtw_irrefl_right h
    have n3 : s a ≠ s c := fun h' => by
      have := hi _ _ h'; subst this; exact sbtw_irrefl_left_right h
    have no : ¬ sbtw c b a := sbtw_asymm h
    by_contra hc
    apply no
    rcases lt_or_gt_of_ne n1 with h1 | h1 <;> rcases lt_or_gt_of_ne n2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne n3 with h3 | h3
    · exact absurd (Or.inl ⟨h1, h2⟩) hc
    · exact absurd (Or.inl ⟨h1, h2⟩) hc
    · exact sbtw_cyclic_right (L1 _ _ _ h3 h2) |> fun h => by first | exact h | exact sbtw_cyclic_left h | exact sbtw_cyclic_right h
    · exact absurd (Or.inr (Or.inr ⟨h3, h1⟩)) hc
    · first | exact sbtw_cyclic_left (L1 _ _ _ h1 h3) | exact sbtw_cyclic_right (L1 _ _ _ h1 h3)
    · exact absurd (Or.inr (Or.inl ⟨h2, h3⟩)) hc
    · exact L1 _ _ _ h2 h1
    · exact L1 _ _ _ h2 h1
  · rintro (h | h | h)
    · exact L1 _ _ _ h.1 h.2
    · exact sbtw_cyclic_right (L1 _ _ _ h.1 h.2)
    · exact sbtw_cyclic_left (L1 _ _ _ h.1 h.2)

theorem dens {a b : Q0} (h : a ≠ b) : ∃ c, sbtw a c b := by
  obtain ⟨s, hs⟩ := exists_cut a
  have h1 : 0 < s b := lt_of_le_of_ne (hs.nonneg b) fun h' => h (hs.inj _ _ (by rw [hs.zero, h']))
  obtain ⟨c, hc⟩ := hs.surj (s b / 2) (by linarith) (by linarith [hs.lt_one b])
  exact ⟨c, (hs.sb _ _ _).2 (Or.inl ⟨by rw [hs.zero, hc]; linarith, by rw [hc]; linarith⟩)⟩

theorem fact1 {b e c P Q : Q0} (h : sbtw b e c) (h1 : sbtw b P e) (h2 : sbtw e Q c) :
    sbtw P e Q := by
  obtain ⟨s, hs⟩ := exists_cut b
  simp only [hs.sb] at *
  grind

theorem fact2 {b e c P Q z : Q0} (h : sbtw b e c) (h1 : sbtw b P e) (h2 : sbtw e Q c)
    (h3 : sbtw P z Q) : sbtw b z c := by
  obtain ⟨s, hs⟩ := exists_cut b
  simp only [hs.sb] at *
  grind

theorem fact3 {B a C r : Q0} (h : sbtw B a C) (h1 : sbtw C r B) : sbtw r B a ∧ sbtw a C r := by
  obtain ⟨s, hs⟩ := exists_cut a
  simp only [hs.sb] at *
  grind

theorem fact4 {B a C r : Q0} (h : sbtw r B a) (h1 : sbtw a C r) : sbtw B a C := by
  obtain ⟨s, hs⟩ := exists_cut a
  simp only [hs.sb] at *
  grind

theorem gap (S : Finset Q0) (a : Q0) (ha : a ∉ S) :
    ∃ p q, sbtw p a q ∧ ∀ x ∈ S, ¬ sbtw p x q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨s, hs⟩ := exists_cut a
    obtain ⟨z, hz⟩ := hs.surj (1 / 2) (by norm_num) (by norm_num)
    have hza : z ≠ a := fun h => by rw [h, hs.zero] at hz; norm_num at hz
    obtain ⟨p, hp⟩ := dens hza
    obtain ⟨q, hq⟩ := dens hza.symm
    exact ⟨p, q, fact4 hp hq, by simp⟩
  | insert z S _ ih =>
    rw [Finset.mem_insert, not_or] at ha
    obtain ⟨p, q, h1, h2⟩ := ih ha.2
    by_cases hz : sbtw p z q
    · obtain ⟨s, hs⟩ := exists_cut a
      have hza : s z ≠ s a := fun h => ha.1 (hs.inj _ _ h).symm
      by_cases hzz : sbtw p z a
      · refine ⟨z, q, ?_, ?_⟩
        · simp only [hs.sb] at *; grind
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact sbtw_irrefl_left
          · have := h2 x hx
            simp only [hs.sb] at *; grind
      · refine ⟨p, z, ?_, ?_⟩
        · simp only [hs.sb] at *; grind
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact sbtw_irrefl_right
          · have := h2 x hx
            simp only [hs.sb] at *; grind
    · refine ⟨p, q, h1, ?_⟩
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hz
      · exact h2 x hx

theorem phi_ex (u v q : ℚ) (hu : 0 < u) (huq : u < q) (hv : 0 < v) (hvq : v < q) :
    ∃ φ ψ : ℚ → ℚ, StrictMono φ ∧ (∀ t, ψ (φ t) = t) ∧ (∀ t, φ (ψ t) = t) ∧ φ u = v ∧ φ 0 = 0 ∧
      ∀ t, q ≤ t → φ t = t := by
  have key : ∀ u v : ℚ, 0 < u → u < q → 0 < v → v < q →
      ∀ t : ℚ, (fun t => if t ≤ v then t * (u / v) else if t ≤ q then
        q - (q - t) * ((q - u) / (q - v)) else t)
        ((fun t => if t ≤ u then t * (v / u) else if t ≤ q then
        q - (q - t) * ((q - v) / (q - u)) else t) t) = t := by
    intro u v hu huq hv hvq t
    have hqu : 0 < q - u := by linarith
    have hqv : 0 < q - v := by linarith
    dsimp only
    by_cases h1 : t ≤ u
    · rw [if_pos h1]
      have : t * (v / u) ≤ v := by
        rw [mul_div_assoc', div_le_iff₀ hu]; nlinarith
      rw [if_pos this]
      field_simp
    · rw [if_neg h1]
      push Not at h1
      by_cases h2 : t ≤ q
      · rw [if_pos h2]
        have h3 : (q - t) * ((q - v) / (q - u)) < q - v := by
          rw [mul_div_assoc', div_lt_iff₀ hqu]; nlinarith
        have h4 : 0 ≤ (q - t) * ((q - v) / (q - u)) :=
          mul_nonneg (by linarith) (div_pos hqv hqu).le
        rw [if_neg (by linarith), if_pos (by linarith)]
        have : (q - t) * ((q - v) / (q - u)) * ((q - u) / (q - v)) = q - t := by
          field_simp
        rw [sub_sub_cancel, this]; ring
      · rw [if_neg h2]
        push Not at h2
        rw [if_neg (by linarith), if_neg (by linarith)]
  refine ⟨fun t => if t ≤ u then t * (v / u) else if t ≤ q then
        q - (q - t) * ((q - v) / (q - u)) else t, fun t => if t ≤ v then t * (u / v) else if t ≤ q then
        q - (q - t) * ((q - u) / (q - v)) else t, ?_, key u v hu huq hv hvq,
        key v u hv hvq hu huq, ?_, ?_, ?_⟩
  · have hqu : 0 < q - u := by linarith
    have hqv : 0 < q - v := by linarith
    have ha : 0 < v / u := div_pos hv hu
    have hb : 0 < (q - v) / (q - u) := div_pos hqv hqu
    have ha' : u * (v / u) = v := by field_simp
    have hb' : (q - u) * ((q - v) / (q - u)) = q - v := by field_simp
    generalize v / u = α at *
    generalize (q - v) / (q - u) = β at *
    intro x y hxy
    dsimp only
    split_ifs <;> nlinarith
  · dsimp only
    rw [if_pos le_rfl]; field_simp
  · dsimp only
    rw [if_pos hu.le]; ring
  · intro t ht
    dsimp only
    rw [if_neg (by linarith)]
    split_ifs with h
    · have : t = q := le_antisymm h ht
      rw [this]; ring
    · rfl

theorem move {p q y z : Q0} (hy : sbtw p y q) (hz : sbtw p z q) :
    ∃ m : AutQ0, m.1 y = z ∧ ∀ x, ¬ sbtw p x q → m.1 x = x := by
  obtain ⟨s, hs⟩ := exists_cut p
  have hkey : ∀ x, sbtw p x q ↔ 0 < s x ∧ s x < s q := by
    intro x
    rw [hs.sb, hs.zero]
    have h1 := hs.nonneg x
    have h2 := hs.nonneg q
    constructor
    · rintro (h | h | h)
      · exact h
      · exact absurd h.2 (not_lt.2 h2)
      · exact absurd h.1 (not_lt.2 h2)
    · intro h; exact Or.inl h
  obtain ⟨y1, y2⟩ := (hkey y).1 hy
  obtain ⟨z1, z2⟩ := (hkey z).1 hz
  obtain ⟨φ, ψ, hφ, h1, h2, h3, h4, h5⟩ := phi_ex (s y) (s z) (s q) y1 y2 z1 z2
  have hψ : StrictMono ψ := fun a b hab => by
    by_contra hc
    have := hφ.monotone (not_lt.1 hc)
    rw [h2, h2] at this
    linarith
  have h4' : ψ 0 = 0 := by rw [← h4, h1, h4]
  have h5' : ∀ t, s q ≤ t → ψ t = t := fun t ht => by
    conv_lhs => rw [← h5 t ht]
    rw [h1]
  have hq1 := hs.lt_one q
  have b1 : ∀ x, φ (s x) < 1 := fun x => by
    rcases lt_or_ge (s x) (s q) with h | h
    · have := hφ h
      rw [h5 _ le_rfl] at this
      linarith
    · rw [h5 _ h]; exact hs.lt_one x
  have b2 : ∀ x, ψ (s x) < 1 := fun x => by
    rcases lt_or_ge (s x) (s q) with h | h
    · have := hψ h
      rw [h5' _ le_rfl] at this
      linarith
    · rw [h5' _ h]; exact hs.lt_one x
  have b3 : ∀ x, 0 ≤ φ (s x) := fun x => by
    have := hφ.monotone (hs.nonneg x); rwa [h4] at this
  have b4 : ∀ x, 0 ≤ ψ (s x) := fun x => by
    have := hψ.monotone (hs.nonneg x); rwa [h4'] at this
  choose f hf using fun x => hs.surj (φ (s x)) (b3 x) (b1 x)
  choose g hg using fun x => hs.surj (ψ (s x)) (b4 x) (b2 x)
  let m : Equiv.Perm Q0 :=
    { toFun := f
      invFun := g
      left_inv := fun x => hs.inj _ _ (by rw [hg, hf, h1])
      right_inv := fun x => hs.inj _ _ (by rw [hf, hg, h2]) }
  have hm : m ∈ AutQ0 := by
    intro a b c
    change sbtw (f a) (f b) (f c) ↔ sbtw a b c
    rw [hs.sb, hs.sb, hf, hf, hf]
    simp only [hφ.lt_iff_lt]
  refine ⟨⟨m, hm⟩, hs.inj _ _ ?_, fun x hx => hs.inj _ _ ?_⟩
  · change s (f y) = s z
    rw [hf, h3]
  · change s (f x) = s x
    rw [hf]
    rw [hkey, not_and_or, not_lt, not_lt] at hx
    rcases hx with hx | hx
    · have : s x = 0 := le_antisymm hx (hs.nonneg x)
      rw [this, h4]
    · exact h5 _ hx


/-- The elements of `Aut(ℚ/ℤ)` that fix every point of `F`. -/
def Fix (F : Finset Q0) : Set AutQ0 := {g | ∀ x ∈ F, g.1 x = x}

theorem exists_moves (F : Finset Q0) (a : Q0) (ha : a ∉ F) : ∃ m ∈ Fix F, m.1 a ≠ a := by
  obtain ⟨p, q, h1, h2⟩ := gap F a ha
  have haq : a ≠ q := fun h => by subst h; exact sbtw_irrefl_right h1
  obtain ⟨y, hy⟩ := dens haq
  have hyy : sbtw p y q := by
    obtain ⟨s, hs⟩ := exists_cut p
    simp only [hs.sb] at *
    grind
  obtain ⟨m, hm1, hm2⟩ := move h1 hyy
  refine ⟨m, fun x hx => hm2 x (h2 x hx), ?_⟩
  rw [hm1]
  rintro rfl
  exact sbtw_irrefl_left hy

theorem transitive (a b : Q0) : ∃ g : AutQ0, g.1 a = b := by
  by_cases hab : a = b
  · exact ⟨1, hab⟩
  · obtain ⟨p, hp⟩ := dens (Ne.symm hab)
    have hbp : b ≠ p := fun h => by subst h; exact sbtw_irrefl_left hp
    obtain ⟨q, hq⟩ := dens hbp
    have h1 : sbtw p a q ∧ sbtw p b q := by
      obtain ⟨s, hs⟩ := exists_cut p
      simp only [hs.sb] at *
      grind
    obtain ⟨m, hm, -⟩ := move h1.1 h1.2
    exact ⟨m, hm⟩

theorem mul_app (g h : AutQ0) (x : Q0) : (g * h).1 x = g.1 (h.1 x) := rfl
theorem one_app (x : Q0) : (1 : AutQ0).1 x = x := rfl
theorem inv_app_self (g : AutQ0) (x : Q0) : (g⁻¹).1 (g.1 x) = x := g.1.symm_apply_apply x
theorem app_inv_self (g : AutQ0) (x : Q0) : g.1 ((g⁻¹).1 x) = x := g.1.apply_symm_apply x

theorem aut_ext {g h : AutQ0} (H : ∀ x, g.1 x = h.1 x) : g = h :=
  Subtype.ext (Equiv.ext H)

theorem basis_gen {X G : Type*} [TopologicalSpace X] [DiscreteTopology X] (f : G → X → X) (g0 : G)
    {U : Set G} (hU : U ∈ @nhds G (TopologicalSpace.induced f Pi.topologicalSpace) g0) :
    ∃ F : Finset X, {g | ∀ x ∈ F, f g x = f g0 x} ⊆ U := by
  rw [nhds_induced, Filter.mem_comap] at hU
  obtain ⟨t, ht, htU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at ht
  obtain ⟨I, hI, u, hu, hIu⟩ := ht
  refine ⟨hI.toFinset, fun g hg => htU (hIu fun i hi => ?_)⟩
  rw [hg i (hI.mem_toFinset.2 hi)]
  exact mem_of_mem_nhds (hu i)

section Top

variable [σ : TopologicalSpace AutQ0] [IsTopologicalGroup AutQ0]

/-- A Hausdorff group topology sees every interval. -/
theorem meets [T2Space AutQ0] {p q : Q0} (hpq : p ≠ q) :
    {x : AutQ0 | ∃ y, sbtw p y q ∧ sbtw p (x.1 y) q} ∈ nhds (1 : AutQ0) := by
  obtain ⟨y, hy⟩ := dens hpq
  have hyq : y ≠ q := fun h => by subst h; exact sbtw_irrefl_right hy
  obtain ⟨w, hw⟩ := dens hyq
  have hwq : w ≠ q := fun h => by subst h; exact sbtw_irrefl_right hw
  obtain ⟨w', hw'⟩ := dens hwq
  have hsub : ∀ x, sbtw y x q → sbtw p x q := by
    intro x hx
    obtain ⟨s, hs⟩ := exists_cut p
    simp only [hs.sb] at *
    grind
  have hyw' : sbtw y w' q := by
    obtain ⟨s, hs⟩ := exists_cut y
    simp only [hs.sb] at *
    grind
  obtain ⟨f, hf1, hf2⟩ := move hy (hsub w hw)
  obtain ⟨g, hg1, hg2⟩ := move hw hyw'
  have hgy : g.1 y = y := hg2 y sbtw_irrefl_left
  have hww' : w' ≠ w := fun h => by subst h; exact sbtw_irrefl_left hw'
  have ho : IsOpen {x : AutQ0 | (x * f * x⁻¹) * g ≠ g * (x * f * x⁻¹)} :=
    isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h1 : (1 : AutQ0) ∈ {x : AutQ0 | (x * f * x⁻¹) * g ≠ g * (x * f * x⁻¹)} := by
    intro h
    have h2 := congrArg (fun k : AutQ0 => k.1 y) h
    simp only [one_mul, inv_one, mul_one, mul_app] at h2
    rw [hgy, hf1, hg1] at h2
    exact hww' h2.symm
  filter_upwards [ho.mem_nhds h1] with x hx
  by_contra hc
  apply hx
  have hd : Equiv.Perm.Disjoint (x * f * x⁻¹).1 g.1 := by
    intro t
    by_cases ht : sbtw p t q
    · left
      rw [mul_app, mul_app]
      have h3 : ¬ sbtw p ((x⁻¹).1 t) q := fun h4 => hc ⟨_, h4, by rw [app_inv_self]; exact ht⟩
      rw [hf2 _ h3, app_inv_self]
    · right
      exact hg2 t fun h => ht (hsub t h)
  exact Subtype.ext hd.commute

/-- Every Hausdorff group topology on `Aut(ℚ/ℤ)` is finer than the circle topology. -/
theorem near [T2Space AutQ0] {b a c : Q0} (h : sbtw b a c) :
    {x : AutQ0 | sbtw b (x.1 a) c} ∈ nhds (1 : AutQ0) := by
  have h1 : b ≠ a := fun h' => by subst h'; exact sbtw_irrefl_left h
  have h2 : a ≠ c := fun h' => by subst h'; exact sbtw_irrefl_right h
  filter_upwards [meets h1, meets h2] with x ⟨p, hp1, hp2⟩ ⟨q, hq1, hq2⟩
  exact fact2 h hp2 hq2 ((x.2 p a q).2 (fact1 h hp1 hq1))

theorem orbit_nhds [T2Space AutQ0] (F : Finset Q0) (a : Q0) (ha : a ∉ F) :
    {x : AutQ0 | ∃ m ∈ Fix F, m.1 (x.1 a) = a} ∈ nhds (1 : AutQ0) := by
  obtain ⟨p, q, h1, h2⟩ := gap F a ha
  filter_upwards [near h1] with x hx
  obtain ⟨m, hm1, hm2⟩ := move hx h1
  exact ⟨m, fun t ht => hm2 t (h2 t ht), hm1⟩

theorem not_nhds_stab (hle : tau0 ≤ σ) (hne : σ ≠ tau0) (a : Q0) :
    {x : AutQ0 | x.1 a = a} ∉ nhds (1 : AutQ0) := by
  intro h
  apply hne
  refine le_antisymm ?_ hle
  have hb : ∀ b, {x : AutQ0 | x.1 b = b} ∈ nhds (1 : AutQ0) := by
    intro b
    obtain ⟨g, hg⟩ := transitive a b
    have hc : Filter.Tendsto (fun x : AutQ0 => g⁻¹ * x * g) (nhds 1) (nhds 1) := by
      have : Continuous (fun x : AutQ0 => g⁻¹ * x * g) := by fun_prop
      exact this.tendsto' _ _ (by group)
    filter_upwards [hc h] with x hx
    have h1 : (g⁻¹ * x * g).1 a = a := hx
    rw [mul_app, mul_app, hg] at h1
    have h2 := congrArg g.1 h1
    rwa [app_inv_self, hg] at h2
  refine continuous_iff_le_induced.1 ?_
  refine @continuous_pi _ _ _ _ (fun _ => ⊥) _ fun x => ?_
  refine (@continuous_discrete_rng _ _ _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _).2 fun y => ?_
  rw [isOpen_iff_mem_nhds]
  intro g0 hg0
  have hc : Filter.Tendsto (fun g : AutQ0 => g0⁻¹ * g) (nhds g0) (nhds 1) :=
    (continuous_const.mul continuous_id).tendsto' _ _ (by simp)
  filter_upwards [hc (hb x)] with g hg
  have h1 : (g0⁻¹ * g).1 x = x := hg
  rw [mul_app] at h1
  have h2 := congrArg g0.1 h1
  rw [app_inv_self] at h2
  exact h2.trans hg0

omit σ [IsTopologicalGroup AutQ0] in
theorem tau0_basis {U : Set AutQ0} (hU : U ∈ @nhds _ tau0 (1 : AutQ0)) :
    ∃ F : Finset Q0, Fix F ⊆ U :=
  @basis_gen Q0 AutQ0 ⊥ (@DiscreteTopology.mk _ ⊥ rfl) (fun g x => g.1 x) 1 U hU

/-- For a strictly coarser Hausdorff group topology, a neighbourhood of `1` contains the pointwise
stabilizer of a finite set that avoids any given point. -/
theorem avoid [T2Space AutQ0] (hle : tau0 ≤ σ) (hne : σ ≠ tau0) (a : Q0) {U : Set AutQ0}
    (hU : U ∈ nhds (1 : AutQ0)) : ∃ F : Finset Q0, a ∉ F ∧ Fix F ⊆ U := by
  classical
  have hc : Filter.Tendsto (fun x : AutQ0 × AutQ0 => x.1 * x.2 * x.1⁻¹) (nhds 1 ×ˢ nhds 1)
      (nhds 1) := by
    rw [← nhds_prod_eq]
    have : Continuous (fun x : AutQ0 × AutQ0 => x.1 * x.2 * x.1⁻¹) := by fun_prop
    exact this.tendsto' _ _ (by simp)
  obtain ⟨V, hV, hVU⟩ := Filter.mem_prod_self_iff.1 (hc hU)
  obtain ⟨F, hF⟩ := tau0_basis (nhds_mono hle hV)
  obtain ⟨p, q, h1, h2⟩ := gap (F.erase a) a (Finset.notMem_erase a F)
  have hN : {x : AutQ0 | sbtw p ((x⁻¹).1 a) q} ∈ nhds (1 : AutQ0) :=
    (continuous_inv.tendsto' (1 : AutQ0) 1 inv_one) (near h1)
  have hex : ∃ g ∈ V ∩ {x : AutQ0 | sbtw p ((x⁻¹).1 a) q}, g.1 a ≠ a := by
    by_contra hcon
    push Not at hcon
    exact not_nhds_stab hle hne a (Filter.mem_of_superset (Filter.inter_mem hV hN) hcon)
  obtain ⟨g, ⟨hgV, hgN⟩, hga⟩ := hex
  refine ⟨F.image g.1, ?_, ?_⟩
  · intro ha
    obtain ⟨t, ht, hta⟩ := Finset.mem_image.1 ha
    have h3 : (g⁻¹).1 a = t := by rw [← hta, inv_app_self]
    have h4 : t ≠ a := fun h => hga (by rw [h] at hta; exact hta)
    refine h2 t (Finset.mem_erase.2 ⟨h4, ht⟩) ?_
    rw [← h3]; exact hgN
  · intro h hh
    have h3 : g⁻¹ * h * g ∈ V := by
      apply hF
      intro x hx
      rw [mul_app, mul_app, hh _ (Finset.mem_image_of_mem _ hx), inv_app_self]
    have h4 := hVU (Set.mk_mem_prod hgV h3)
    have h5 : g * (g⁻¹ * h * g) * g⁻¹ = h := by group
    change g * (g⁻¹ * h * g) * g⁻¹ ∈ U at h4
    rwa [h5] at h4

end Top

theorem fix_inv {F : Finset Q0} {m : AutQ0} (hm : m ∈ Fix F) : m⁻¹ ∈ Fix F := by
  intro x hx
  conv_lhs => rw [← hm x hx]
  rw [inv_app_self]

theorem fix_mono {F F' : Finset Q0} (h : F ⊆ F') : Fix F' ⊆ Fix F := fun _ hg x hx => hg x (h hx)

theorem tau0_stab (b : Q0) : {x : AutQ0 | x.1 b = b} ∈ @nhds _ tau0 (1 : AutQ0) := by
  have h1 : @Continuous _ _ tau0 (@Pi.topologicalSpace Q0 (fun _ => Q0) (fun _ => ⊥))
    (fun g : AutQ0 => fun x : Q0 => g.1 x) := continuous_induced_dom
  have h2 : @Continuous _ _ tau0 ⊥ (fun g : AutQ0 => g.1 b) :=
    @Continuous.comp _ _ _ tau0 (@Pi.topologicalSpace Q0 (fun _ => Q0) (fun _ => ⊥)) ⊥ _ _
      (@continuous_apply _ _ (fun _ => ⊥) b) h1
  have h3 : @IsOpen _ tau0 {x : AutQ0 | x.1 b = b} :=
    @IsOpen.preimage _ _ tau0 ⊥ _ h2 {b} (@isOpen_discrete _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _)
  let := tau0
  have h6 : IsOpen {x : AutQ0 | x.1 b = b} := h3
  have h7 : (1 : AutQ0) ∈ {x : AutQ0 | x.1 b = b} := one_app b
  exact h6.mem_nhds h7

/-- `H` is a key subgroup: a strictly coarser topology is strictly coarser on `H`. -/
theorem key_aux (a : Q0) (σ : TopologicalSpace AutQ0)
    (hσ : σ ∈ CoarserHausdorffGroupTopologies tau0)
    (h : Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ 1) =
      Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ tau0 1)) : σ = tau0 := by
  classical
  obtain ⟨hle, hg, ht⟩ := hσ
  by_contra hne
  obtain ⟨b, hb⟩ : ∃ b : Q0, b ≠ a := by
    obtain ⟨m, -, hm⟩ := exists_moves ∅ a (by simp)
    exact ⟨_, hm⟩
  have h1 : (fun h : stab a => (h : AutQ0)) ⁻¹' {x : AutQ0 | x.1 b = b} ∈
      Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ 1) := by
    rw [h]; exact Filter.preimage_mem_comap (tau0_stab b)
  obtain ⟨U, hU, hUb⟩ := Filter.mem_comap.1 h1
  have hc : Filter.Tendsto (fun x : AutQ0 × AutQ0 => x.1 * x.2) (nhds 1 ×ˢ nhds 1)
      (nhds 1) := by
    rw [← nhds_prod_eq]
    exact continuous_mul.tendsto' _ _ (by simp)
  obtain ⟨V, hV, hVU⟩ := Filter.mem_prod_self_iff.1 (hc hU)
  obtain ⟨F, haF, hF⟩ := avoid hle hne a hV
  have haF' : a ∉ insert b F := by
    rw [Finset.mem_insert, not_or]; exact ⟨hb.symm, haF⟩
  apply not_nhds_stab hle hne b
  filter_upwards [hV, orbit_nhds (insert b F) a haF'] with w hw ⟨m, hm, hma⟩
  have h2 : m * w ∈ U := hVU (Set.mk_mem_prod (hF (fix_mono (Finset.subset_insert _ _) hm)) hw)
  have h3 : m * w ∈ stab a := hma
  have h4 : (m * w).1 b = b := @hUb ⟨m * w, h3⟩ h2
  have h5 : m.1 b = b := hm b (Finset.mem_insert_self _ _)
  rw [mul_app] at h4
  exact m.1.injective (h4.trans h5.symm)

theorem le_aux (a : Q0) (σ₁ σ₂ : TopologicalSpace AutQ0)
    (h₁ : σ₁ ∈ CoarserHausdorffGroupTopologies tau0)
    (h₂ : σ₂ ∈ CoarserHausdorffGroupTopologies tau0) (n₁ : σ₁ ≠ tau0) (n₂ : σ₂ ≠ tau0)
    (h : Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ₁ 1) =
      Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ₂ 1)) :
    @nhds _ σ₁ 1 ≤ @nhds _ σ₂ 1 := by
  classical
  intro U hU
  obtain ⟨hle₁, hg₁, ht₁⟩ := h₁
  obtain ⟨hle₂, hg₂, ht₂⟩ := h₂
  have hc : ∀ (σ : TopologicalSpace AutQ0) (_ : @IsTopologicalGroup _ σ _),
      Filter.Tendsto (fun x : AutQ0 × AutQ0 => x.1 * x.2) (@nhds _ σ 1 ×ˢ @nhds _ σ 1)
      (@nhds _ σ 1) := by
    intro σ _
    rw [← nhds_prod_eq]
    exact continuous_mul.tendsto' _ _ (by simp)
  obtain ⟨V₂, hV₂, hVU₂⟩ := Filter.mem_prod_self_iff.1 (hc σ₂ hg₂ hU)
  have h1 : (fun h : stab a => (h : AutQ0)) ⁻¹' V₂ ∈
      Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ₁ 1) := by
    rw [h]; exact Filter.preimage_mem_comap hV₂
  obtain ⟨U₁, hU₁, hUb⟩ := Filter.mem_comap.1 h1
  obtain ⟨V₁, hV₁, hVU₁⟩ := Filter.mem_prod_self_iff.1 (hc σ₁ hg₁ hU₁)
  obtain ⟨F₁, haF₁, hF₁⟩ := @avoid σ₁ hg₁ ht₁ hle₁ n₁ a V₁ hV₁
  obtain ⟨F₂, haF₂, hF₂⟩ := @avoid σ₂ hg₂ ht₂ hle₂ n₂ a V₂ hV₂
  have haF : a ∉ F₁ ∪ F₂ := by
    rw [Finset.mem_union, not_or]; exact ⟨haF₁, haF₂⟩
  filter_upwards [hV₁, @orbit_nhds σ₁ hg₁ ht₁ (F₁ ∪ F₂) a haF] with w hw ⟨m, hm, hma⟩
  have h2 : m * w ∈ U₁ := hVU₁ (Set.mk_mem_prod (hF₁ (fix_mono Finset.subset_union_left hm)) hw)
  have h3 : m * w ∈ stab a := hma
  have h4 : m * w ∈ V₂ := @hUb ⟨m * w, h3⟩ h2
  have h5 : m⁻¹ * (m * w) ∈ U :=
    hVU₂ (Set.mk_mem_prod (hF₂ (fix_mono Finset.subset_union_right (fix_inv hm))) h4)
  rwa [inv_mul_cancel_left] at h5

theorem injKey (a : Q0) : IsInjKey tau0 (stab a) := by
  intro σ₁ h₁ σ₂ h₂ h
  have hn : Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ₁ 1) =
      Filter.comap (fun h : stab a => (h : AutQ0)) (@nhds _ σ₂ 1) := by
    have h3 := congrArg (fun t => @nhds _ t (1 : stab a)) h
    simp only [nhds_induced] at h3
    exact h3
  by_cases n₁ : σ₁ = tau0
  · subst n₁
    exact (key_aux a σ₂ h₂ hn.symm).symm
  by_cases n₂ : σ₂ = tau0
  · subst n₂
    exact key_aux a σ₁ h₁ hn
  exact IsTopologicalGroup.ext h₁.2.1 h₂.2.1
    (le_antisymm (le_aux a σ₁ σ₂ h₁ h₂ n₁ n₂ hn) (le_aux a σ₂ σ₁ h₂ h₁ n₂ n₁ hn.symm))


section Polish

variable {X : Type*} [TopologicalSpace X] [DiscreteTopology X]

theorem cont_app {Y : Type*} [TopologicalSpace Y] {u : Y → X → X} {v : Y → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun y => u y (v y) := by
  have h : Continuous fun z : X × (X → X) => z.2 z.1 :=
    continuous_prod_of_discrete_left.2 fun x => continuous_apply x
  exact h.comp (hv.prodMk hu)

theorem fst_ind {Y A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : Y → A) (g : Y → B) :
    @Continuous Y A (TopologicalSpace.induced (fun y => (f y, g y)) inferInstance) _ f := by
  let : TopologicalSpace Y := TopologicalSpace.induced (fun y => (f y, g y)) inferInstance
  have h : Continuous (fun y => (f y, g y)) := continuous_induced_dom
  exact continuous_fst.comp h

theorem gen_group (G : Subgroup (Equiv.Perm X)) :
    @IsTopologicalGroup G (TopologicalSpace.induced (fun g : G => fun x : X => g.1 x)
      Pi.topologicalSpace) _ := by
  let t : TopologicalSpace G := TopologicalSpace.induced (fun g : G => fun x : X => g.1 x)
      Pi.topologicalSpace
  have hc : Continuous (fun g : G => fun x : X => g.1 x) := continuous_induced_dom
  have hx : ∀ x : X, Continuous (fun g : G => g.1 x) := fun x => (continuous_apply x).comp hc
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    have h1 : Continuous fun z : G × G => fun x : X => z.1.1 x := hc.comp continuous_fst
    have h2 : Continuous fun z : G × G => z.2.1 x := (hx x).comp continuous_snd
    have h3 : Continuous fun z : G × G => z.1.1 (z.2.1 x) := cont_app h1 h2
    exact h3
  · refine continuous_induced_rng.2 (continuous_pi fun x => ?_)
    refine continuous_discrete_rng.2 fun y => ?_
    have h1 : ((fun g : G => fun x : X => g.1 x) ∘ fun g : G => g⁻¹) = fun g : G => fun x : X =>
      g.1.symm x := rfl
    have h2 : (fun g : G => ((fun g : G => fun x : X => g.1 x) ∘ fun g : G => g⁻¹) g x) ⁻¹' {y} =
        (fun g : G => g.1 y) ⁻¹' {x} := by
      ext g
      change g.1.symm x = y ↔ g.1 y = x
      rw [Equiv.symm_apply_eq]; exact eq_comm
    rw [h2]
    exact (isOpen_discrete _).preimage (hx y)

theorem gen_polish [Countable X] (R : X → X → X → Prop) (G : Subgroup (Equiv.Perm X))
    (hG : ∀ g, g ∈ G ↔ ∀ a b c, R (g a) (g b) (g c) ↔ R a b c) :
    @PolishSpace G (TopologicalSpace.induced (fun g : G => fun x : X => g.1 x)
      Pi.topologicalSpace) := by
  let t : TopologicalSpace G := TopologicalSpace.induced (fun g : G => fun x : X => g.1 x)
      Pi.topologicalSpace
  have : IsTopologicalGroup G := gen_group G
  have hc : Continuous (fun g : G => fun x : X => g.1 x) := continuous_induced_dom
  let j : G → (X → X) × (X → X) := fun g => (fun x => g.1 x, fun x => (g⁻¹).1 x)
  have hjc : Continuous j := hc.prodMk (hc.comp continuous_inv)
  have hind : Topology.IsInducing j := by
    refine ⟨le_antisymm (continuous_iff_le_induced.1 hjc) ?_⟩
    have h1 : @Continuous G (X → X) (TopologicalSpace.induced j inferInstance) _
        (fun g : G => fun x : X => g.1 x) :=
      fst_ind (fun g : G => fun x : X => g.1 x) (fun g : G => fun x : X => (g⁻¹).1 x)
    exact continuous_iff_le_induced.1 h1
  have hinj : Function.Injective j := by
    intro g h hgh
    exact Subtype.ext (Equiv.ext fun x => congrFun (congrArg Prod.fst hgh) x)
  have hcl : IsClosed (Set.range j) := by
    have h1 : Set.range j = (⋂ x : X, {z : (X → X) × (X → X) | z.1 (z.2 x) = x}) ∩
        (⋂ x : X, {z : (X → X) × (X → X) | z.2 (z.1 x) = x}) ∩
        ⋂ a : X, ⋂ b : X, ⋂ c : X,
          {z : (X → X) × (X → X) | R (z.1 a) (z.1 b) (z.1 c) ↔ R a b c} := by
      ext ⟨u, v⟩
      simp only [Set.mem_range, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨g, hg⟩
        have e1 : ∀ x, u x = g.1 x := fun x => (congrFun (congrArg Prod.fst hg) x).symm
        have e2 : ∀ x, v x = g.1.symm x := fun x => (congrFun (congrArg Prod.snd hg) x).symm
        refine ⟨⟨fun x => ?_, fun x => ?_⟩, fun a b c => ?_⟩
        · rw [e1, e2, Equiv.apply_symm_apply]
        · rw [e1, e2, Equiv.symm_apply_apply]
        · rw [e1, e1, e1]; exact (hG g.1).1 g.2 a b c
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨⟨u, v, h2, h1⟩, (hG _).2 h3⟩, rfl⟩
    rw [h1]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · refine isClosed_iInter fun x => ?_
      exact isClosed_eq
        (cont_app continuous_fst ((continuous_apply x).comp continuous_snd)) continuous_const
    · refine isClosed_iInter fun x => ?_
      exact isClosed_eq
        (cont_app continuous_snd ((continuous_apply x).comp continuous_fst)) continuous_const
    · refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun c => ?_
      have h2 : Continuous fun z : (X → X) × (X → X) => (z.1 a, z.1 b, z.1 c) :=
        ((continuous_apply a).comp continuous_fst).prodMk
          (((continuous_apply b).comp continuous_fst).prodMk
            ((continuous_apply c).comp continuous_fst))
      exact (isClosed_discrete {y : X × X × X | R y.1 y.2.1 y.2.2 ↔ R a b c}).preimage h2
  have : SecondCountableTopology X := inferInstance
  have : PolishSpace X := inferInstance
  exact (Topology.IsClosedEmbedding.mk ⟨hind, hinj⟩ hcl).polishSpace

end Polish

theorem tau0_group : @IsTopologicalGroup AutQ0 tau0 _ :=
  @gen_group Q0 ⊥ (@DiscreteTopology.mk _ ⊥ rfl) AutQ0

theorem countable_Q0 : Countable Q0 := by
  obtain ⟨s, hs⟩ := exists_cut 0
  exact Function.Injective.countable (f := s) fun x y h => hs.inj x y h

theorem tau0_polish : @PolishSpace AutQ0 tau0 :=
  @gen_polish Q0 ⊥ (@DiscreteTopology.mk _ ⊥ rfl) countable_Q0 (fun a b c => sbtw a b c) AutQ0
    fun _ => Iff.rfl

/-- The topology on `Aut(ℚ/ℤ)` of pointwise convergence for the interval topology of the rational
circle (the paper's topology induced from the homeomorphism group of the circle). -/
abbrev tauT : TopologicalSpace AutQ0 :=
  TopologicalSpace.generateFrom {S | ∃ b a c : Q0, S = {x : AutQ0 | sbtw b (x.1 a) c}}

theorem tauT_open (b a c : Q0) : @IsOpen _ tauT {x : AutQ0 | sbtw b (x.1 a) c} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨b, a, c, rfl⟩

theorem sbtw_ne {a b c : Q0} (h : sbtw a b c) : a ≠ b ∧ b ≠ c :=
  ⟨fun h' => by subst h'; exact sbtw_irrefl_left h, fun h' => by subst h'; exact sbtw_irrefl_right h⟩

theorem tauT_group : @IsTopologicalGroup AutQ0 tauT _ := by
  let := tauT
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · refine continuous_generateFrom_iff.2 ?_
    rintro S ⟨b, a, c, rfl⟩
    rw [isOpen_prod_iff]
    intro x y hxy
    have h0 : sbtw b (x.1 (y.1 a)) c := hxy
    obtain ⟨p', hp⟩ := dens (sbtw_ne h0).1
    obtain ⟨q', hq⟩ := dens (sbtw_ne h0).2
    refine ⟨{z | sbtw b (z.1 ((x⁻¹).1 p')) (x.1 (y.1 a))} ∩
      {z | sbtw (x.1 (y.1 a)) (z.1 ((x⁻¹).1 q')) c},
      {z | sbtw ((x⁻¹).1 p') (z.1 a) ((x⁻¹).1 q')},
      (tauT_open _ _ _).inter (tauT_open _ _ _), tauT_open _ _ _, ?_, ?_, ?_⟩
    · constructor
      · change sbtw b (x.1 ((x⁻¹).1 p')) _
        rw [app_inv_self]; exact hp
      · change sbtw _ (x.1 ((x⁻¹).1 q')) _
        rw [app_inv_self]; exact hq
    · change sbtw ((x⁻¹).1 p') (y.1 a) ((x⁻¹).1 q')
      rw [← x.2, app_inv_self, app_inv_self]
      exact fact1 h0 hp hq
    · rintro ⟨z, w⟩ ⟨⟨h1, h2⟩, h3⟩
      exact fact2 h0 h1 h2 ((z.2 _ _ _).2 h3)
  · refine continuous_generateFrom_iff.2 ?_
    rintro S ⟨b, a, c, rfl⟩
    have he : ∀ x : AutQ0, sbtw b ((x⁻¹).1 a) c ↔ sbtw (x.1 b) a (x.1 c) := by
      intro x
      rw [← x.2 b _ c, app_inv_self]
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have h0 : sbtw (x.1 b) a (x.1 c) := (he x).1 hx
    have hne : x.1 c ≠ x.1 b := fun h => by rw [h] at h0; exact sbtw_irrefl_left_right h0
    obtain ⟨r, hr⟩ := dens hne
    obtain ⟨h1, h2⟩ := fact3 h0 hr
    filter_upwards [(tauT_open r b a).mem_nhds h1, (tauT_open a c r).mem_nhds h2] with z hz1 hz2
    exact (he z).2 (fact4 hz1 hz2)

theorem tauT_t2 : @T2Space AutQ0 tauT := by
  let := tauT
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, x.1 a ≠ y.1 a := by
    by_contra h
    push Not at h
    exact hxy (aut_ext h)
  obtain ⟨p, hp⟩ := dens ha
  obtain ⟨q, hq⟩ := dens ha.symm
  refine ⟨{z | sbtw q (z.1 a) p}, {z | sbtw p (z.1 a) q}, tauT_open _ _ _, tauT_open _ _ _, ?_, ?_, ?_⟩
  · exact fact4 hq hp
  · exact fact4 hp hq
  · rw [Set.disjoint_left]
    intro z h1 h2
    exact sbtw_asymm (show sbtw q (z.1 a) p from h1) h2

theorem tauT_le : tau0 ≤ tauT := by
  refine le_generateFrom ?_
  rintro S ⟨b, a, c, rfl⟩
  have h1 : @Continuous _ _ tau0 (@Pi.topologicalSpace Q0 (fun _ => Q0) (fun _ => ⊥))
    (fun g : AutQ0 => fun x : Q0 => g.1 x) := continuous_induced_dom
  have h2 : @Continuous _ _ tau0 ⊥ (fun g : AutQ0 => g.1 a) :=
    @Continuous.comp _ _ _ tau0 (@Pi.topologicalSpace Q0 (fun _ => Q0) (fun _ => ⊥)) ⊥ _ _
      (@continuous_apply _ _ (fun _ => ⊥) a) h1
  exact @IsOpen.preimage _ _ tau0 ⊥ _ h2 {y | sbtw b y c}
    (@isOpen_discrete _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl) _)

/-- The filter of all sets that contain the pointwise stabilizer of a finite set avoiding `a`. -/
def avoidFilter (a : Q0) : Filter AutQ0 where
  sets := {U | ∃ F : Finset Q0, a ∉ F ∧ Fix F ⊆ U}
  univ_sets := ⟨∅, by simp, Set.subset_univ _⟩
  sets_of_superset := fun ⟨F, h1, h2⟩ h => ⟨F, h1, h2.trans h⟩
  inter_sets := by
    classical
    rintro U V ⟨F, h1, h2⟩ ⟨F', h3, h4⟩
    exact ⟨F ∪ F', by rw [Finset.mem_union, not_or]; exact ⟨h1, h3⟩,
      Set.subset_inter ((fix_mono Finset.subset_union_left).trans h2)
        ((fix_mono Finset.subset_union_right).trans h4)⟩

theorem tauT_nhds (a : Q0) : avoidFilter a ≤ @nhds _ tauT 1 := by
  classical
  rw [tauT, TopologicalSpace.nhds_generateFrom]
  refine le_iInf₂ fun S hS => ?_
  obtain ⟨h1, b, d, c, rfl⟩ := hS
  rw [Filter.le_principal_iff]
  have h0 : sbtw b d c := h1
  by_cases hd : d = a
  · subst hd
    refine ⟨{b, c}, ?_, fun g hg => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨(sbtw_ne h0).1.symm, (sbtw_ne h0).2⟩
    · have e1 : g.1 b = b := hg b (by simp)
      have e2 : g.1 c = c := hg c (by simp)
      have h3 := (g.2 b d c).2 h0
      rw [e1, e2] at h3
      exact h3
  · refine ⟨{d}, by simpa using Ne.symm hd, fun g hg => ?_⟩
    have e1 : g.1 d = d := hg d (by simp)
    change sbtw b (g.1 d) c
    rw [e1]; exact h0

theorem not_coMinimal (a : Q0) : ¬ IsCoMinimal tau0 (stab a) := by
  intro h
  have h1 := h tauT ⟨tauT_le, tauT_group, tauT_t2⟩
  have hpre : (fun g : AutQ0 => (g : AutQ0 ⧸ stab a)) ⁻¹' {((1 : AutQ0) : AutQ0 ⧸ stab a)} =
      {x : AutQ0 | x.1 a = a} := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, eq_comm, QuotientGroup.eq]
    rw [inv_one, one_mul]
    rfl
  have h2 : @IsOpen _ tau0 {x : AutQ0 | x.1 a = a} := by
    let := tau0
    have := tau0_group
    exact Subgroup.isOpen_of_mem_nhds (stab a) (g := 1) (tau0_stab a)
  have h3 : @IsOpen _ (TopologicalSpace.coinduced (fun g : AutQ0 => (g : AutQ0 ⧸ stab a)) tau0)
      {((1 : AutQ0) : AutQ0 ⧸ stab a)} := by
    rw [isOpen_coinduced, hpre]; exact h2
  rw [← h1, isOpen_coinduced, hpre] at h3
  have h5 : {x : AutQ0 | x.1 a = a} ∈ @nhds _ tauT (1 : AutQ0) :=
    by
      let := tauT
      have h6 : IsOpen {x : AutQ0 | x.1 a = a} := h3
      have h7 : (1 : AutQ0) ∈ {x : AutQ0 | x.1 a = a} := one_app a
      exact h6.mem_nhds h7
  have h4 := tauT_nhds a h5
  obtain ⟨F, haF, hF⟩ := h4
  obtain ⟨m, hm, hma⟩ := exists_moves F a haF
  exact hma (hF hm)

end KeySub

theorem OMA.solution : type_of% @OMA.S_arxiv_2410_17905_c2.main :=
  ⟨⟨KeySub.tau0_group, KeySub.tau0_polish⟩, fun a => ⟨KeySub.injKey a, KeySub.not_coMinimal a⟩⟩
