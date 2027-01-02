import OMAStatements.S_mo_96347_c2
import Mathlib

/-!
Proof of mo-96347-c2. Source of the argument: made for this edition; the thread
(https://mathoverflow.net/questions/96347) has no answers. The mechanism, entropy zero without drift and
positive with drift, is that of the lamplighter walks of Kaimanovich and Vershik (Ann. Probab. 11, 1983).

The semigroup: an element `(A, B, x)` records the sites of `ℤ` first left to the left (`A`), those first
left to the right (`B`) and the final position `x`; the product concatenates two records, the older one
having priority. `L = ({0}, ∅, -1)`, `R = (∅, {0}, 1)`, and `S` is the subsemigroup they generate.
Write `W(A, B, x) = (1-p)^|A| p^|B|` and `h = -(p log p + (1-p) log (1-p))`.
1. The law `μ` after `n` steps satisfies `μ ≤ W` pointwise: a new site has to be left in the prescribed
   direction, an old one costs nothing (`u_bound`, `nu_le_W`).
2. `E[-log W] = h * E[number of sites left]`, by a martingale argument (`Ex_ell`).
3. The sites left form an interval, so the sum of `W` over the support is at most `(n+1)^2 (2n+1)`; by
   Gibbs' inequality the entropy of `μ` is `h * E[number of sites left]` up to `log ((n+1)^2 (2n+1))`.
4. For `p ≥ 1/2`, `n(2p-1) ≤ E[number of sites left] ≤ n(2p-1) + 5 √n` (three supermartingales:
   the position, the squared distance to the right frontier, and `N + K r^(distance to the left frontier)`).
5. Hence `H(p) = |2p-1| h`; the case `p < 1/2` follows by the reflection of `ℤ`.
-/

namespace Ent96347

open OMA.S_mo_96347_c2 Finset

/-! ### General facts on laws and entropies -/

lemma law_map {S T : Type} [Semigroup S] [Semigroup T] (φ : S → T)
    (hφ : ∀ a b, φ (a * b) = φ a * φ b) (L R : S) (p : ℝ) (n : ℕ) :
    (law L R p n).mapDomain φ = law (φ L) (φ R) p n := by
  induction n with
  | zero => simp only [law, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  | succ n ih =>
    simp only [law, Finsupp.mapDomain_add, Finsupp.mapDomain_smul, ← ih, ← Finsupp.mapDomain_comp]
    congr 3 <;> (funext s; simp [hφ])

lemma shannon_map {S T : Type} (φ : S → T) (hφ : Function.Injective φ) (μ : S →₀ ℝ) :
    shannon (μ.mapDomain φ) = shannon μ := by
  unfold shannon
  exact Finsupp.sum_mapDomain_index_inj hφ

lemma law_swap {S : Type} [Semigroup S] (L R : S) (p : ℝ) (n : ℕ) :
    law R L p n = law L R (1 - p) n := by
  induction n with
  | zero => simp [law, add_comm]
  | succ n ih => simp [law, ih, add_comm]

/-! ### The semigroup: first departures from the sites of `ℤ`, and the position -/

structure Mem where
  A : Finset ℤ
  B : Finset ℤ
  x : ℤ

lemma mem_ext {z w : Mem} (hA : ∀ i, i ∈ z.A ↔ i ∈ w.A) (hB : ∀ i, i ∈ z.B ↔ i ∈ w.B)
    (hx : z.x = w.x) : z = w := by
  obtain ⟨A, B, x⟩ := z
  obtain ⟨A', B', x'⟩ := w
  have h1 : A = A' := Finset.ext hA
  have h2 : B = B' := Finset.ext hB
  have h3 : x = x' := hx
  rw [h1, h2, h3]

def sh (k : ℤ) (s : Finset ℤ) : Finset ℤ := s.image (fun i => i + k)

lemma mem_sh (k i : ℤ) (s : Finset ℤ) : i ∈ sh k s ↔ i - k ∈ s := by
  unfold sh
  rw [mem_image]
  constructor
  · rintro ⟨j, hj, rfl⟩; simpa using hj
  · intro h; exact ⟨i - k, h, by ring⟩

instance : Mul Mem :=
  ⟨fun z w => ⟨z.A ∪ (sh z.x w.A \ (z.A ∪ z.B)), z.B ∪ (sh z.x w.B \ (z.A ∪ z.B)), z.x + w.x⟩⟩

lemma mul_A (z w : Mem) : (z * w).A = z.A ∪ (sh z.x w.A \ (z.A ∪ z.B)) := rfl
lemma mul_B (z w : Mem) : (z * w).B = z.B ∪ (sh z.x w.B \ (z.A ∪ z.B)) := rfl
lemma mul_x (z w : Mem) : (z * w).x = z.x + w.x := rfl

instance : Semigroup Mem where
  mul_assoc a b c := by
    refine mem_ext (fun i => ?_) (fun i => ?_) ?_
    · simp only [mul_A, mul_B, mul_x, mem_union, mem_sdiff, mem_sh, sub_sub]
      tauto
    · simp only [mul_A, mul_B, mul_x, mem_union, mem_sdiff, mem_sh, sub_sub]
      tauto
    · simp only [mul_x]; ring

def lft : Mem := ⟨{0}, ∅, -1⟩
def rgt : Mem := ⟨∅, {0}, 1⟩
def one : Mem := ⟨∅, ∅, 0⟩

lemma one_mul' (z : Mem) : one * z = z := by
  refine mem_ext (fun i => ?_) (fun i => ?_) ?_
  · simp [mul_A, one, mem_sh]
  · simp [mul_B, one, mem_sh]
  · simp [mul_x, one]

/-- The reflection of `ℤ`. -/
def flip : Mem ≃* Mem where
  toFun z := ⟨z.B.image (fun i => -i), z.A.image (fun i => -i), -z.x⟩
  invFun z := ⟨z.B.image (fun i => -i), z.A.image (fun i => -i), -z.x⟩
  left_inv z := by refine mem_ext (fun i => ?_) (fun i => ?_) ?_ <;> simp
  right_inv z := by refine mem_ext (fun i => ?_) (fun i => ?_) ?_ <;> simp
  map_mul' z w := by
    have key : ∀ (s : Finset ℤ) (i : ℤ), i ∈ s.image (fun i => -i) ↔ -i ∈ s := by
      intro s i; rw [mem_image]
      constructor
      · rintro ⟨j, hj, rfl⟩; simpa using hj
      · intro h; exact ⟨-i, h, by ring⟩
    have e : ∀ i : ℤ, -i - z.x = -(i - -z.x) := by intro i; ring
    refine mem_ext (fun i => ?_) (fun i => ?_) ?_
    · simp only [mul_A, mul_B, key, mem_union, mem_sdiff, mem_sh, e]; tauto
    · simp only [mul_A, mul_B, key, mem_union, mem_sdiff, mem_sh, e]; tauto
    · simp only [mul_x]; ring

lemma flip_lft : flip lft = rgt := by
  refine mem_ext (fun i => ?_) (fun i => ?_) ?_ <;> simp [flip, lft, rgt]

lemma flip_rgt : flip rgt = lft := by
  refine mem_ext (fun i => ?_) (fun i => ?_) ?_ <;> simp [flip, lft, rgt]

/-! ### One step of the walk -/

lemma step_old (z : Mem) (h : z.x ∈ z.A ∪ z.B) :
    z * lft = ⟨z.A, z.B, z.x - 1⟩ ∧ z * rgt = ⟨z.A, z.B, z.x + 1⟩ := by
  have h' := mem_union.1 h
  constructor
  · refine mem_ext (fun i => ?_) (fun i => ?_) ?_
    · simp only [mul_A, lft, mem_union, mem_sdiff, mem_sh, mem_singleton]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact h1
        · have : i = z.x := by omega
          subst this; exact absurd h' h2
      · exact Or.inl
    · simp [mul_B, lft, mem_sh]
    · simp only [mul_x, lft]; ring
  · refine mem_ext (fun i => ?_) (fun i => ?_) ?_
    · simp [mul_A, rgt, mem_sh]
    · simp only [mul_B, rgt, mem_union, mem_sdiff, mem_sh, mem_singleton]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact h1
        · have : i = z.x := by omega
          subst this; exact absurd h' h2
      · exact Or.inl
    · simp only [mul_x, rgt]

lemma step_new (z : Mem) (h : z.x ∉ z.A ∪ z.B) :
    z * lft = ⟨insert z.x z.A, z.B, z.x - 1⟩ ∧ z * rgt = ⟨z.A, insert z.x z.B, z.x + 1⟩ := by
  have h' : ¬ (z.x ∈ z.A ∨ z.x ∈ z.B) := fun hh => h (mem_union.2 hh)
  constructor
  · refine mem_ext (fun i => ?_) (fun i => ?_) ?_
    · simp only [mul_A, lft, mem_union, mem_sdiff, mem_sh, mem_singleton, mem_insert]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr h1
        · left; omega
      · rintro (h1 | h1)
        · subst h1; exact Or.inr ⟨by ring, h'⟩
        · exact Or.inl h1
    · simp [mul_B, lft, mem_sh]
    · simp only [mul_x, lft]; ring
  · refine mem_ext (fun i => ?_) (fun i => ?_) ?_
    · simp [mul_A, rgt, mem_sh]
    · simp only [mul_B, rgt, mem_union, mem_sdiff, mem_sh, mem_singleton, mem_insert]
      constructor
      · rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inr h1
        · left; omega
      · rintro (h1 | h1)
        · subst h1; exact Or.inr ⟨by ring, h'⟩
        · exact Or.inl h1
    · simp only [mul_x, rgt]

/-- Number of negative sites already left. -/
def Nf (z : Mem) : ℕ := ((z.A ∪ z.B).filter (fun i => i < 0)).card
/-- Number of nonnegative sites already left. -/
def Pf (z : Mem) : ℕ := ((z.A ∪ z.B).filter (fun i => ¬ i < 0)).card

structure Inv (z : Mem) : Prop where
  dis : Disjoint z.A z.B
  D : z.A ∪ z.B = Ico (-(Nf z : ℤ)) (Pf z)
  lo : -(Nf z : ℤ) - 1 ≤ z.x
  hi : z.x ≤ Pf z

lemma inv_one : Inv one := by
  constructor <;> simp [one, Nf, Pf]

lemma card_eq (z : Mem) (h : Inv z) : z.A.card + z.B.card = Nf z + Pf z := by
  rw [← card_union_of_disjoint h.dis, h.D, Int.card_Ico]; omega

/-- All that is needed on one step, in the three positions of the walker: at the right frontier, at
the left frontier, at an old site. -/
lemma step (z : Mem) (h : Inv z) :
    Inv (z * lft) ∧ Inv (z * rgt) ∧ (z * lft).x = z.x - 1 ∧ (z * rgt).x = z.x + 1 ∧
    ((z.x = Pf z ∧ z.x ∉ z.A ∪ z.B ∧
        Nf (z * lft) = Nf z ∧ Pf (z * lft) = Pf z + 1 ∧
        Nf (z * rgt) = Nf z ∧ Pf (z * rgt) = Pf z + 1) ∨
     (z.x = -(Nf z : ℤ) - 1 ∧ z.x ∉ z.A ∪ z.B ∧
        Nf (z * lft) = Nf z + 1 ∧ Pf (z * lft) = Pf z ∧
        Nf (z * rgt) = Nf z + 1 ∧ Pf (z * rgt) = Pf z) ∨
     (-(Nf z : ℤ) ≤ z.x ∧ z.x < Pf z ∧ z.x ∈ z.A ∪ z.B ∧
        Nf (z * lft) = Nf z ∧ Pf (z * lft) = Pf z ∧
        Nf (z * rgt) = Nf z ∧ Pf (z * rgt) = Pf z)) := by
  have hlo := h.lo
  have hhi := h.hi
  by_cases hx : z.x ∈ z.A ∪ z.B
  · obtain ⟨hl, hr⟩ := step_old z hx
    have hx' := hx
    rw [h.D, mem_Ico] at hx'
    have n1 : Nf (z * lft) = Nf z := by rw [hl]; rfl
    have n2 : Nf (z * rgt) = Nf z := by rw [hr]; rfl
    have p1 : Pf (z * lft) = Pf z := by rw [hl]; rfl
    have p2 : Pf (z * rgt) = Pf z := by rw [hr]; rfl
    have x1 : (z * lft).x = z.x - 1 := by rw [hl]
    have x2 : (z * rgt).x = z.x + 1 := by rw [hr]
    refine ⟨⟨by rw [hl]; exact h.dis, ?_, ?_, ?_⟩, ⟨by rw [hr]; exact h.dis, ?_, ?_, ?_⟩, x1, x2,
      Or.inr (Or.inr ⟨hx'.1, hx'.2, hx, n1, p1, n2, p2⟩)⟩
    · rw [n1, p1, ← h.D, hl]
    · rw [n1, x1]; omega
    · rw [p1, x1]; omega
    · rw [n2, p2, ← h.D, hr]
    · rw [n2, x2]; omega
    · rw [p2, x2]; omega
  · obtain ⟨hl, hr⟩ := step_new z hx
    have hxA : z.x ∉ z.A := fun hh => hx (mem_union_left _ hh)
    have hxB : z.x ∉ z.B := fun hh => hx (mem_union_right _ hh)
    have hx' := hx
    rw [h.D, mem_Ico] at hx'
    have Dl : (z * lft).A ∪ (z * lft).B = insert z.x (z.A ∪ z.B) := by
      rw [hl]; exact insert_union _ _ _
    have Dr : (z * rgt).A ∪ (z * rgt).B = insert z.x (z.A ∪ z.B) := by
      rw [hr]; exact union_insert _ _ _
    have disl : Disjoint (z * lft).A (z * lft).B := by
      rw [hl]; exact disjoint_insert_left.2 ⟨hxB, h.dis⟩
    have disr : Disjoint (z * rgt).A (z * rgt).B := by
      rw [hr]; exact disjoint_insert_right.2 ⟨hxA, h.dis⟩
    have x1 : (z * lft).x = z.x - 1 := by rw [hl]
    have x2 : (z * rgt).x = z.x + 1 := by rw [hr]
    have hf : ∀ (q : ℤ → Prop) [DecidablePred q], z.x ∉ (z.A ∪ z.B).filter q :=
      fun q _ hh => hx (mem_filter.1 hh).1
    rcases lt_or_ge z.x 0 with h0 | h0
    · have hxe : z.x = -(Nf z : ℤ) - 1 := by omega
      have n1 : Nf (z * lft) = Nf z + 1 := by
        unfold Nf; rw [Dl, filter_insert, if_pos h0, card_insert_of_notMem (hf _)]
      have n2 : Nf (z * rgt) = Nf z + 1 := by
        unfold Nf; rw [Dr, filter_insert, if_pos h0, card_insert_of_notMem (hf _)]
      have p1 : Pf (z * lft) = Pf z := by
        unfold Pf; rw [Dl, filter_insert, if_neg (not_not.2 h0)]
      have p2 : Pf (z * rgt) = Pf z := by
        unfold Pf; rw [Dr, filter_insert, if_neg (not_not.2 h0)]
      have hI : insert z.x (z.A ∪ z.B) = Ico (-((Nf z + 1 : ℕ) : ℤ)) (Pf z) := by
        rw [h.D]; ext i; simp only [mem_insert, mem_Ico]; push_cast; omega
      refine ⟨⟨disl, ?_, ?_, ?_⟩, ⟨disr, ?_, ?_, ?_⟩, x1, x2,
        Or.inr (Or.inl ⟨hxe, hx, n1, p1, n2, p2⟩)⟩
      · rw [Dl, n1, p1, hI]
      · rw [n1, x1]; push_cast; omega
      · rw [p1, x1]; omega
      · rw [Dr, n2, p2, hI]
      · rw [n2, x2]; push_cast; omega
      · rw [p2, x2]; omega
    · have hxe : z.x = Pf z := by omega
      have h0' : ¬ z.x < 0 := not_lt.2 h0
      have n1 : Nf (z * lft) = Nf z := by
        unfold Nf; rw [Dl, filter_insert, if_neg h0']
      have n2 : Nf (z * rgt) = Nf z := by
        unfold Nf; rw [Dr, filter_insert, if_neg h0']
      have p1 : Pf (z * lft) = Pf z + 1 := by
        unfold Pf; rw [Dl, filter_insert, if_pos h0', card_insert_of_notMem (hf _)]
      have p2 : Pf (z * rgt) = Pf z + 1 := by
        unfold Pf; rw [Dr, filter_insert, if_pos h0', card_insert_of_notMem (hf _)]
      have hI : insert z.x (z.A ∪ z.B) = Ico (-(Nf z : ℤ)) ((Pf z + 1 : ℕ) : ℤ) := by
        rw [h.D]; ext i; simp only [mem_insert, mem_Ico]; push_cast; omega
      refine ⟨⟨disl, ?_, ?_, ?_⟩, ⟨disr, ?_, ?_, ?_⟩, x1, x2,
        Or.inl ⟨hxe, hx, n1, p1, n2, p2⟩⟩
      · rw [Dl, n1, p1, hI]
      · rw [n1, x1]; omega
      · rw [p1, x1]; push_cast; omega
      · rw [Dr, n2, p2, hI]
      · rw [n2, x2]; omega
      · rw [p2, x2]; push_cast; omega

/-! ### The law of the walk started at the empty record, and its expectations -/

noncomputable def nu (p : ℝ) : ℕ → (Mem →₀ ℝ)
  | 0 => Finsupp.single one 1
  | n + 1 => (1 - p) • (nu p n).mapDomain (fun s => s * lft)
      + p • (nu p n).mapDomain (fun s => s * rgt)

lemma nu_succ (p : ℝ) (n : ℕ) : nu p (n + 1) = law lft rgt p n := by
  induction n with
  | zero => simp [nu, law, Finsupp.mapDomain_single, one_mul']
  | succ n ih => rw [nu, ih, law]

noncomputable def Ex (μ : Mem →₀ ℝ) (g : Mem → ℝ) : ℝ := Finsupp.linearCombination ℝ g μ

lemma Ex_eq (μ : Mem →₀ ℝ) (g : Mem → ℝ) : Ex μ g = ∑ z ∈ μ.support, μ z * g z := by
  simp [Ex, Finsupp.linearCombination_apply, Finsupp.sum]

lemma Ex_zero (p : ℝ) (g : Mem → ℝ) : Ex (nu p 0) g = g one := by
  simp [Ex, nu]

lemma Ex_add (μ : Mem →₀ ℝ) (g g' : Mem → ℝ) : Ex μ (fun z => g z + g' z) = Ex μ g + Ex μ g' := by
  simp [Ex_eq, mul_add, sum_add_distrib]

lemma Ex_mul (μ : Mem →₀ ℝ) (c : ℝ) (g : Mem → ℝ) : Ex μ (fun z => c * g z) = c * Ex μ g := by
  simp only [Ex_eq, mul_sum]
  exact sum_congr rfl fun z _ => by ring

lemma Ex_succ (p : ℝ) (n : ℕ) (g : Mem → ℝ) :
    Ex (nu p (n + 1)) g = Ex (nu p n) (fun z => (1 - p) * g (z * lft) + p * g (z * rgt)) := by
  rw [Ex_add (nu p n) (fun z => (1 - p) * g (z * lft)) (fun z => p * g (z * rgt)),
    Ex_mul (nu p n) (1 - p) (fun z => g (z * lft)), Ex_mul (nu p n) p (fun z => g (z * rgt))]
  simp only [Ex, nu, map_add, map_smul, Finsupp.linearCombination_mapDomain, smul_eq_mul]
  rfl

lemma Ex_const (p : ℝ) (n : ℕ) (c : ℝ) : Ex (nu p n) (fun _ => c) = c := by
  induction n with
  | zero => rw [Ex_zero]
  | succ n ih =>
    rw [Ex_succ]
    have : (fun _ : Mem => (1 - p) * c + p * c) = fun _ => c := by funext _; ring
    rw [this, ih]

lemma mapDomain_nonneg' (f : Mem → Mem) (μ : Mem →₀ ℝ) (h : 0 ≤ μ) : 0 ≤ μ.mapDomain f := by
  unfold Finsupp.mapDomain Finsupp.sum
  exact sum_nonneg fun z _ => Finsupp.single_nonneg.2 (h z)

lemma nu_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : 0 ≤ nu p n := by
  induction n with
  | zero => exact Finsupp.single_nonneg.2 zero_le_one
  | succ n ih =>
    rw [nu]
    exact add_nonneg (smul_nonneg (by linarith) (mapDomain_nonneg' _ _ ih))
      (smul_nonneg h0 (mapDomain_nonneg' _ _ ih))

lemma nu_supp (p : ℝ) (n : ℕ) : ∀ z ∈ (nu p n).support,
    Inv z ∧ Nf z ≤ n ∧ Pf z ≤ n ∧ -(n : ℤ) ≤ z.x ∧ z.x ≤ n := by
  classical
  induction n with
  | zero =>
    intro z hz
    have : z = one := by
      have := Finsupp.support_single_subset hz
      simpa using this
    subst this
    exact ⟨inv_one, by simp [Nf, one], by simp [Pf, one], by simp [one], by simp [one]⟩
  | succ n ih =>
    intro z hz
    rw [nu] at hz
    have hz' := Finsupp.support_add hz
    rcases mem_union.1 hz' with h | h
    · have h2 := Finsupp.mapDomain_support (Finsupp.support_smul h)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
      obtain ⟨hI, hN, hP, hx1, hx2⟩ := ih y hy
      obtain ⟨i1, i2, x1, x2, hc⟩ := step y hI
      refine ⟨i1, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · push_cast; omega
      · push_cast; omega
    · have h2 := Finsupp.mapDomain_support (Finsupp.support_smul h)
      obtain ⟨y, hy, rfl⟩ := mem_image.1 h2
      obtain ⟨hI, hN, hP, hx1, hx2⟩ := ih y hy
      obtain ⟨i1, i2, x1, x2, hc⟩ := step y hI
      refine ⟨i2, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · push_cast; omega
      · push_cast; omega

lemma Ex_mono (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (g g' : Mem → ℝ)
    (h : ∀ z, Inv z → g z ≤ g' z) : Ex (nu p n) g ≤ Ex (nu p n) g' := by
  rw [Ex_eq, Ex_eq]
  exact sum_le_sum fun z hz =>
    mul_le_mul_of_nonneg_left (h z (nu_supp p n z hz).1) (nu_nonneg p h0 h1 n z)

/-- Supermartingale bound. -/
lemma superm (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (G : Mem → ℝ) (C : ℝ)
    (h : ∀ z, Inv z → (1 - p) * G (z * lft) + p * G (z * rgt) ≤ G z + C) (n : ℕ) :
    Ex (nu p n) G ≤ G one + n * C := by
  induction n with
  | zero => rw [Ex_zero]; simp
  | succ n ih =>
    rw [Ex_succ]
    have h2 := Ex_mono p h0 h1 n _ _ h
    rw [Ex_add (nu p n) G (fun _ => C), Ex_const] at h2
    push_cast
    linarith

/-! ### The weight of a record, and the pointwise bound -/

noncomputable def W (p : ℝ) (z : Mem) : ℝ := (1 - p) ^ z.A.card * p ^ z.B.card

lemma W_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : Mem) : 0 ≤ W p z :=
  mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg h0 _)

noncomputable def u (p : ℝ) (z : Mem) : ℕ → Mem → ℝ
  | 0, y => by classical exact if y = z then 1 else 0
  | k + 1, y => (1 - p) * u p z k (y * lft) + p * u p z k (y * rgt)

lemma u_bound (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (z : Mem) (hz : Disjoint z.A z.B) (k : ℕ) :
    ∀ y, (u p z k y ≠ 0 → y.A ⊆ z.A ∧ y.B ⊆ z.B) ∧ W p y * u p z k y ≤ W p z := by
  have hW := W_nonneg p h0 h1 z
  induction k with
  | zero =>
    intro y
    by_cases hy : y = z
    · subst hy; simp [u]
    · simp [u, hy, hW]
  | succ k ih =>
    intro y
    obtain ⟨l1, l2⟩ := ih (y * lft)
    obtain ⟨r1, r2⟩ := ih (y * rgt)
    have hA1 : y.A ⊆ (y * lft).A := subset_union_left
    have hB1 : y.B ⊆ (y * lft).B := subset_union_left
    have hA2 : y.A ⊆ (y * rgt).A := subset_union_left
    have hB2 : y.B ⊆ (y * rgt).B := subset_union_left
    constructor
    · intro hne
      by_cases hl : u p z k (y * lft) = 0
      · by_cases hr : u p z k (y * rgt) = 0
        · exact absurd (by simp [u, hl, hr]) hne
        · exact ⟨hA2.trans (r1 hr).1, hB2.trans (r1 hr).2⟩
      · exact ⟨hA1.trans (l1 hl).1, hB1.trans (l1 hl).2⟩
    · by_cases hx : y.x ∈ y.A ∪ y.B
      · obtain ⟨hl, hr⟩ := step_old y hx
        have w1 : W p (y * lft) = W p y := by rw [hl]; rfl
        have w2 : W p (y * rgt) = W p y := by rw [hr]; rfl
        rw [w1] at l2
        rw [w2] at r2
        have e : W p y * u p z (k + 1) y
            = (1 - p) * (W p y * u p z k (y * lft)) + p * (W p y * u p z k (y * rgt)) := by
          rw [u]; ring
        rw [e]
        nlinarith
      · obtain ⟨hl, hr⟩ := step_new y hx
        have hxA : y.x ∉ y.A := fun hh => hx (mem_union_left _ hh)
        have hxB : y.x ∉ y.B := fun hh => hx (mem_union_right _ hh)
        have w1 : W p (y * lft) = (1 - p) * W p y := by
          rw [hl]; simp only [W]; rw [card_insert_of_notMem hxA]; ring
        have w2 : W p (y * rgt) = p * W p y := by
          rw [hr]; simp only [W]; rw [card_insert_of_notMem hxB]; ring
        have e : W p y * u p z (k + 1) y
            = W p (y * lft) * u p z k (y * lft) + W p (y * rgt) * u p z k (y * rgt) := by
          rw [u, w1, w2]; ring
        rw [e]
        by_cases hl0 : u p z k (y * lft) = 0
        · rw [hl0]; linarith
        · by_cases hr0 : u p z k (y * rgt) = 0
          · rw [hr0]; linarith
          · exfalso
            have m1 : y.x ∈ z.A := (l1 hl0).1 (by rw [hl]; exact mem_insert_self _ _)
            have m2 : y.x ∈ z.B := (r1 hr0).2 (by rw [hr]; exact mem_insert_self _ _)
            exact disjoint_left.1 hz m1 m2

lemma Ex_u (p : ℝ) (z : Mem) (n : ℕ) : ∀ k, Ex (nu p n) (u p z k) = u p z (n + k) one := by
  induction n with
  | zero => intro k; rw [Ex_zero, zero_add]
  | succ n ih =>
    intro k
    rw [Ex_succ]
    have : (fun y => (1 - p) * u p z k (y * lft) + p * u p z k (y * rgt)) = u p z (k + 1) := by
      funext y; rw [u]
    rw [this, ih (k + 1)]
    congr 1; ring

lemma nu_le_W (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) (z : Mem) (hz : z ∈ (nu p n).support) :
    nu p n z ≤ W p z := by
  have e : Ex (nu p n) (u p z 0) = nu p n z := by
    classical
    rw [Ex_eq, sum_eq_single z]
    · simp [u]
    · intro y _ hy; simp [u, hy]
    · intro h; exact absurd hz h
  rw [← e, Ex_u]
  have h := (u_bound p h0 h1 z (nu_supp p n z hz).1.dis (n + 0) one).2
  simpa [W, one] using h

/-! ### Counting records -/

lemma sum_W_le (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    ∑ z ∈ (nu p n).support, W p z ≤ ((n : ℝ) + 1) * ((n + 1) * (2 * n + 1)) := by
  classical
  set box : Finset (ℕ × ℕ × ℤ) :=
    range (n + 1) ×ˢ (range (n + 1) ×ˢ Icc (-(n : ℤ)) n) with hbox
  have hmap : ∀ z ∈ (nu p n).support, (Nf z, Pf z, z.x) ∈ box := by
    intro z hz
    obtain ⟨-, hN, hP, hx1, hx2⟩ := nu_supp p n z hz
    simp only [hbox, mem_product, mem_range, mem_Icc]
    exact ⟨by omega, by omega, hx1, hx2⟩
  rw [← sum_fiberwise_of_maps_to hmap]
  have hin : ∀ t ∈ box, ∑ z ∈ (nu p n).support with (Nf z, Pf z, z.x) = t, W p z ≤ 1 := by
    rintro ⟨a, b, x⟩ -
    set F := (nu p n).support.filter (fun z => (Nf z, Pf z, z.x) = (a, b, x)) with hF
    have hFp : ∀ z ∈ F, Disjoint z.A z.B ∧ z.A ∪ z.B = Ico (-(a : ℤ)) b ∧ z.x = x := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      simp only [Prod.mk.injEq] at hz2
      obtain ⟨hI, -⟩ := nu_supp p n z hz1
      refine ⟨hI.dis, ?_, hz2.2.2⟩
      rw [hI.D, hz2.1, hz2.2.1]
    have hA : ∀ z ∈ F, z.A = Ico (-(a : ℤ)) b \ z.B := by
      intro z hz
      obtain ⟨hd, hu, -⟩ := hFp z hz
      rw [← hu, union_sdiff_right, sdiff_eq_self_of_disjoint hd]
    have hinj : Set.InjOn (fun z : Mem => z.B) F := by
      intro z hz w hw hzw
      have hzw' : z.B = w.B := hzw
      refine mem_ext (fun i => ?_) (fun i => ?_) ?_
      · rw [hA z hz, hA w hw, hzw']
      · rw [hzw']
      · rw [(hFp z hz).2.2, (hFp w hw).2.2]
    have e1 : ∑ z ∈ F, W p z
        = ∑ B ∈ F.image (fun z => z.B),
            p ^ B.card * (1 - p) ^ ((Ico (-(a : ℤ)) b).card - B.card) := by
      rw [sum_image hinj]
      refine sum_congr rfl fun z hz => ?_
      have hsub : z.B ⊆ Ico (-(a : ℤ)) b := by
        rw [← (hFp z hz).2.1]; exact subset_union_right
      rw [W, mul_comm]
      congr 2
      conv_lhs => rw [hA z hz]
      rw [card_sdiff_of_subset hsub]
    rw [e1]
    calc _ ≤ ∑ B ∈ (Ico (-(a : ℤ)) b).powerset,
            p ^ B.card * (1 - p) ^ ((Ico (-(a : ℤ)) b).card - B.card) := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun B _ _ =>
            mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
          intro B hB
          obtain ⟨z, hz, rfl⟩ := mem_image.1 hB
          rw [mem_powerset, ← (hFp z hz).2.1]
          exact subset_union_right
      _ = 1 := by rw [sum_pow_mul_eq_add_pow]; simp
  calc _ ≤ ∑ t ∈ box, (1 : ℝ) := sum_le_sum hin
    _ = _ := by
      rw [sum_const, nsmul_eq_mul, mul_one, hbox, card_product, card_product, card_range,
        Int.card_Icc]
      have : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
      rw [this]; push_cast; ring

/-! ### Entropy against expected number of sites -/

noncomputable def ell (p : ℝ) (z : Mem) : ℝ :=
  z.A.card * (-Real.log (1 - p)) + z.B.card * (-Real.log p)

noncomputable def hh (p : ℝ) : ℝ := -(p * Real.log p + (1 - p) * Real.log (1 - p))

lemma ell_eq (p : ℝ) (z : Mem) (h : 0 < W p z) : ell p z = -Real.log (W p z) := by
  unfold W at h ⊢
  have h1 : (1 - p) ^ z.A.card ≠ 0 := fun h' => by rw [h', zero_mul] at h; exact lt_irrefl _ h
  have h2 : p ^ z.B.card ≠ 0 := fun h' => by rw [h', mul_zero] at h; exact lt_irrefl _ h
  rw [Real.log_mul h1 h2, Real.log_pow, Real.log_pow, ell]; ring

/-- expected number of sites left in the first `n` steps -/
noncomputable def sites (p : ℝ) (n : ℕ) : ℝ := Ex (nu p n) (fun z => (Nf z : ℝ) + Pf z)

lemma ell_step (p : ℝ) (z : Mem) (h : Inv z) :
    (1 - p) * (ell p (z * lft) - hh p * ((Nf (z * lft) : ℝ) + Pf (z * lft)))
      + p * (ell p (z * rgt) - hh p * ((Nf (z * rgt) : ℝ) + Pf (z * rgt)))
      = ell p z - hh p * ((Nf z : ℝ) + Pf z) := by
  obtain ⟨-, -, -, -, hc⟩ := step z h
  rcases hc with ⟨-, hx, n1, p1, n2, p2⟩ | ⟨-, hx, n1, p1, n2, p2⟩ | ⟨-, -, hx, n1, p1, n2, p2⟩
  · obtain ⟨hl, hr⟩ := step_new z hx
    have hxA : z.x ∉ z.A := fun hh => hx (mem_union_left _ hh)
    have hxB : z.x ∉ z.B := fun hh => hx (mem_union_right _ hh)
    rw [n1, p1, n2, p2, hl, hr]
    simp only [ell, hh, card_insert_of_notMem hxA, card_insert_of_notMem hxB]
    push_cast; ring
  · obtain ⟨hl, hr⟩ := step_new z hx
    have hxA : z.x ∉ z.A := fun hh => hx (mem_union_left _ hh)
    have hxB : z.x ∉ z.B := fun hh => hx (mem_union_right _ hh)
    rw [n1, p1, n2, p2, hl, hr]
    simp only [ell, hh, card_insert_of_notMem hxA, card_insert_of_notMem hxB]
    push_cast; ring
  · obtain ⟨hl, hr⟩ := step_old z hx
    rw [n1, p1, n2, p2, hl, hr]
    simp only [ell, hh]
    ring

lemma Ex_ell (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    Ex (nu p n) (ell p) = hh p * sites p n := by
  have e0 : ell p one - hh p * ((Nf one : ℝ) + Pf one) = 0 := by simp [ell, one, Nf, Pf]
  have a := superm p h0 h1 (fun z => ell p z - hh p * ((Nf z : ℝ) + Pf z)) 0
    (fun z hz => by rw [add_zero]; exact (ell_step p z hz).le) n
  have b := superm p h0 h1 (fun z => -(ell p z - hh p * ((Nf z : ℝ) + Pf z))) 0
    (fun z hz => by have := ell_step p z hz; linarith) n
  have c : Ex (nu p n) (fun z => ell p z - hh p * ((Nf z : ℝ) + Pf z))
      = Ex (nu p n) (ell p) - hh p * sites p n := by
    have := Ex_add (nu p n) (ell p) (fun z => (-hh p) * ((Nf z : ℝ) + Pf z))
    rw [Ex_mul (nu p n) (-hh p) (fun z => (Nf z : ℝ) + Pf z)] at this
    rw [sites, sub_eq_add_neg, ← neg_mul, ← this]
    congr 1; funext z; ring
  have d : Ex (nu p n) (fun z => -(ell p z - hh p * ((Nf z : ℝ) + Pf z)))
      = -(Ex (nu p n) (ell p) - hh p * sites p n) := by
    rw [← c]
    have := Ex_mul (nu p n) (-1) (fun z => ell p z - hh p * ((Nf z : ℝ) + Pf z))
    rw [neg_one_mul] at this
    rw [← this]
    congr 1; funext z; ring
  rw [c] at a
  rw [d] at b
  simp only [e0] at a b
  linarith

lemma shannon_eq (p : ℝ) (n : ℕ) :
    shannon (nu p n) = ∑ z ∈ (nu p n).support, -(nu p n z * Real.log (nu p n z)) := rfl

lemma shannon_lower (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    hh p * sites p n ≤ shannon (nu p n) := by
  rw [← Ex_ell p h0 h1, shannon_eq, Ex_eq]
  refine sum_le_sum fun z hz => ?_
  have hpos : 0 < nu p n z :=
    lt_of_le_of_ne (nu_nonneg p h0 h1 n z) (Ne.symm (Finsupp.mem_support_iff.1 hz))
  have hle := nu_le_W p h0 h1 n z hz
  rw [ell_eq p z (hpos.trans_le hle)]
  have := Real.log_le_log hpos hle
  nlinarith

lemma shannon_upper (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    shannon (nu p n) ≤ hh p * sites p n + Real.log (((n : ℝ) + 1) * ((n + 1) * (2 * n + 1))) := by
  set K : ℝ := ((n : ℝ) + 1) * ((n + 1) * (2 * n + 1)) with hK
  have hKpos : 0 < K := by positivity
  have hmass : ∑ z ∈ (nu p n).support, nu p n z = 1 := by
    have := Ex_const p n 1
    rw [Ex_eq] at this
    simpa using this
  have key : ∀ z ∈ (nu p n).support, -(nu p n z * Real.log (nu p n z))
      ≤ nu p n z * ell p z + nu p n z * Real.log K + (W p z / K - nu p n z) := by
    intro z hz
    have hpos : 0 < nu p n z :=
      lt_of_le_of_ne (nu_nonneg p h0 h1 n z) (Ne.symm (Finsupp.mem_support_iff.1 hz))
    have hle := nu_le_W p h0 h1 n z hz
    have hWpos := hpos.trans_le hle
    rw [ell_eq p z hWpos]
    have h3 := Real.log_le_sub_one_of_pos (x := W p z / (nu p n z * K)) (by positivity)
    rw [Real.log_div hWpos.ne' (by positivity), Real.log_mul hpos.ne' hKpos.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hpos.le
    have h5 : nu p n z * (W p z / (nu p n z * K) - 1) = W p z / K - nu p n z := by
      field_simp
    rw [h5] at h4
    linarith
  rw [shannon_eq, ← Ex_ell p h0 h1, Ex_eq]
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_mul, hmass, ← sum_div]
  have h6 : (∑ z ∈ (nu p n).support, W p z) / K ≤ 1 := by
    rw [div_le_one hKpos]; exact sum_W_le p h0 h1 n
  linarith

/-! ### The expected number of sites, for `p ≥ 1/2` -/

lemma Ex_x (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    Ex (nu p n) (fun z => (z.x : ℝ)) = n * (2 * p - 1) := by
  have a := superm p h0 h1 (fun z => (z.x : ℝ)) (2 * p - 1)
    (fun z hz => by
      obtain ⟨-, -, x1, x2, -⟩ := step z hz
      rw [x1, x2]; push_cast; linarith) n
  have b := superm p h0 h1 (fun z => (-1) * (z.x : ℝ)) (-(2 * p - 1))
    (fun z hz => by
      obtain ⟨-, -, x1, x2, -⟩ := step z hz
      rw [x1, x2]; push_cast; linarith) n
  rw [Ex_mul (nu p n) (-1) (fun z => (z.x : ℝ))] at b
  simp only [one] at a b
  push_cast at a b
  linarith

lemma sites_lower (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) (n : ℕ) : n * (2 * p - 1) ≤ sites p n := by
  rw [← Ex_x p h0 h1, sites]
  refine Ex_mono p h0 h1 n _ _ fun z hz => ?_
  have h2 : (z.x : ℝ) ≤ Pf z := by exact_mod_cast hz.hi
  have h3 : (0 : ℝ) ≤ Nf z := Nat.cast_nonneg _
  linarith

lemma Ex_d (p : ℝ) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (n : ℕ) :
    Ex (nu p n) (fun z => ((Pf z : ℝ) - z.x) ^ 2) ≤ 4 * n := by
  have a := superm p (by linarith) h1 (fun z => ((Pf z : ℝ) - z.x) ^ 2) 4
    (fun z hz => by
      have hhi : (z.x : ℝ) ≤ Pf z := by exact_mod_cast hz.hi
      obtain ⟨-, -, x1, x2, hc⟩ := step z hz
      rcases hc with ⟨hx, -, n1, p1, n2, p2⟩ | ⟨-, -, n1, p1, n2, p2⟩ | ⟨-, -, -, n1, p1, n2, p2⟩
      · rw [x1, x2, p1, p2]
        have hx' : (z.x : ℝ) = Pf z := by exact_mod_cast hx
        push_cast; rw [hx']; ring_nf; linarith
      · rw [x1, x2, p1, p2]; push_cast; nlinarith
      · rw [x1, x2, p1, p2]; push_cast; nlinarith) n
  have e : ((Pf one : ℝ) - one.x) ^ 2 = 0 := by simp [one, Pf]
  rw [e] at a
  linarith

lemma Ex_N (p : ℝ) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (n : ℕ) :
    Ex (nu p n) (fun z => (Nf z : ℝ)) ≤ 2 / s + n * s := by
  have hKs : 2 / s * s = 2 := by field_simp
  have hK : 0 < 2 / s := by positivity
  set K := 2 / s with hKdef
  have hr0 : 0 ≤ 1 - s := by linarith
  have hr1 : 1 - s ≤ 1 := by linarith
  have mid : ∀ e : ℕ, (1 - p) * (K * (1 - s) ^ e) + p * (K * (1 - s) ^ (e + 2))
      ≤ K * (1 - s) ^ (e + 1) + s := by
    intro e
    have hq0 : 0 ≤ (1 - s) ^ e := pow_nonneg hr0 _
    have hq1 : (1 - s) ^ e ≤ 1 := pow_le_one₀ hr0 hr1
    have e1 : (1 - p) * (K * (1 - s) ^ e) + p * (K * (1 - s) ^ (e + 2)) - K * (1 - s) ^ (e + 1)
        = (K * s) * ((1 - s) ^ e * (1 - p * (2 - s))) := by ring
    rw [hKs] at e1
    have e2 : 1 - p * (2 - s) ≤ s / 2 := by nlinarith
    have e3 : (1 - s) ^ e * (1 - p * (2 - s)) ≤ s / 2 := by
      calc _ ≤ (1 - s) ^ e * (s / 2) := mul_le_mul_of_nonneg_left e2 hq0
        _ ≤ 1 * (s / 2) := mul_le_mul_of_nonneg_right hq1 (by linarith)
        _ = s / 2 := one_mul _
    linarith
  have a := superm p (by linarith) h1
    (fun z => (Nf z : ℝ) + K * (1 - s) ^ (z.x + Nf z + 1).toNat) s
    (fun z hz => by
      have hlo := hz.lo
      have hhi := hz.hi
      obtain ⟨-, -, x1, x2, hc⟩ := step z hz
      have old : -(Nf z : ℤ) ≤ z.x → Nf (z * lft) = Nf z → Nf (z * rgt) = Nf z →
          (1 - p) * ((Nf (z * lft) : ℝ)
              + K * (1 - s) ^ ((z * lft).x + Nf (z * lft) + 1).toNat)
            + p * ((Nf (z * rgt) : ℝ) + K * (1 - s) ^ ((z * rgt).x + Nf (z * rgt) + 1).toNat)
            ≤ (Nf z : ℝ) + K * (1 - s) ^ (z.x + Nf z + 1).toNat + s := by
        intro hx n1 n2
        rw [x1, x2, n1, n2]
        obtain ⟨e, he⟩ : ∃ e : ℕ, z.x + Nf z = e := ⟨(z.x + Nf z).toNat, by omega⟩
        have t1 : (z.x - 1 + Nf z + 1).toNat = e := by omega
        have t2 : (z.x + 1 + Nf z + 1).toNat = e + 2 := by omega
        have t3 : (z.x + Nf z + 1).toNat = e + 1 := by omega
        rw [t1, t2, t3]
        have := mid e
        linarith
      rcases hc with ⟨hx, -, n1, p1, n2, p2⟩ | ⟨hx, -, n1, p1, n2, p2⟩ | ⟨hx, -, -, n1, p1, n2, p2⟩
      · exact old (by omega) n1 n2
      · rw [x1, x2, n1, n2]
        have t1 : (z.x - 1 + ((Nf z + 1 : ℕ) : ℤ) + 1).toNat = 0 := by push_cast; omega
        have t2 : (z.x + 1 + ((Nf z + 1 : ℕ) : ℤ) + 1).toNat = 2 := by push_cast; omega
        have t3 : (z.x + Nf z + 1).toNat = 0 := by omega
        rw [t1, t2, t3]
        push_cast
        have e1 : (1 - p) * ((Nf z : ℝ) + 1 + K * (1 - s) ^ 0)
            + p * ((Nf z : ℝ) + 1 + K * (1 - s) ^ 2)
            = (Nf z : ℝ) + K * (1 - s) ^ 0 + 1 - (K * s) * (p * (2 - s)) := by ring
        rw [e1, hKs]
        nlinarith
      · exact old hx n1 n2) n
  have b : Ex (nu p n) (fun z => (Nf z : ℝ))
      ≤ Ex (nu p n) (fun z => (Nf z : ℝ) + K * (1 - s) ^ (z.x + Nf z + 1).toNat) :=
    Ex_mono p (by linarith) h1 n _ _ fun z _ => by
      have : 0 ≤ K * (1 - s) ^ (z.x + Nf z + 1).toNat := mul_nonneg hK.le (pow_nonneg hr0 _)
      linarith
  have c : (Nf one : ℝ) + K * (1 - s) ^ (one.x + Nf one + 1).toNat ≤ K := by
    have t : (one.x + Nf one + 1).toNat = 1 := by simp [one, Nf]
    have t2 : Nf one = 0 := by simp [one, Nf]
    rw [t, t2, pow_one]; push_cast; nlinarith
  linarith

lemma sites_upper (p : ℝ) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    sites p n ≤ n * (2 * p - 1) + 5 * √n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t := √(n : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_sqrt.2 hn'
  have ht2 : t * t = n := Real.mul_self_sqrt (by linarith)
  have ht0 : 0 < t := by linarith
  have a := Ex_N p h0 h1 (1 / t) (by positivity) (by rw [div_le_one ht0]; exact ht1) n
  have b := Ex_d p h0 h1 n
  have c := Ex_x p (by linarith) h1 n
  have d : sites p n ≤ Ex (nu p n) (fun z => ((Nf z : ℝ) + z.x)
      + (t + 1 / (4 * t) * ((Pf z : ℝ) - z.x) ^ 2)) := by
    refine Ex_mono p (by linarith) h1 n _ _ fun z _ => ?_
    have e : t + 1 / (4 * t) * ((Pf z : ℝ) - z.x) ^ 2 - ((Pf z : ℝ) - z.x)
        = 1 / (4 * t) * ((Pf z : ℝ) - z.x - 2 * t) ^ 2 := by field_simp; ring
    have : 0 ≤ 1 / (4 * t) * ((Pf z : ℝ) - z.x - 2 * t) ^ 2 := by positivity
    linarith
  rw [Ex_add (nu p n) (fun z => (Nf z : ℝ) + z.x)
      (fun z => t + 1 / (4 * t) * ((Pf z : ℝ) - z.x) ^ 2),
    Ex_add (nu p n) (fun z => (Nf z : ℝ)) (fun z => (z.x : ℝ)),
    Ex_add (nu p n) (fun _ => t) (fun z => 1 / (4 * t) * ((Pf z : ℝ) - z.x) ^ 2),
    Ex_const, Ex_mul (nu p n) (1 / (4 * t)) (fun z => ((Pf z : ℝ) - z.x) ^ 2), c] at d
  have e1 : 1 / (4 * t) * Ex (nu p n) (fun z => ((Pf z : ℝ) - z.x) ^ 2) ≤ t := by
    calc _ ≤ 1 / (4 * t) * (4 * n) := mul_le_mul_of_nonneg_left b (by positivity)
      _ = t := by rw [← ht2]; field_simp
  have e2 : 2 / (1 / t) + n * (1 / t) = 3 * t := by rw [← ht2]; field_simp; ring
  linarith

lemma hh_nonneg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : 0 ≤ hh p := by
  have a := mul_nonpos_of_nonneg_of_nonpos h0 (Real.log_nonpos h0 h1)
  have b := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - p)
    (Real.log_nonpos (by linarith : 0 ≤ 1 - p) (by linarith))
  unfold hh; linarith

lemma hh_pos (p : ℝ) (h0 : 0 < p) (h1 : p < 1) : 0 < hh p := by
  have a := mul_neg_of_pos_of_neg h0 (Real.log_neg h0 h1)
  have b := mul_neg_of_pos_of_neg (by linarith : 0 < 1 - p)
    (Real.log_neg (by linarith : 0 < 1 - p) (by linarith))
  unfold hh; linarith

lemma log_box (n : ℕ) (hn : 1 ≤ n) :
    Real.log (((n : ℝ) + 1) * ((n + 1) * (2 * n + 1))) ≤ 12 * √n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : ((n : ℝ) + 1) * ((n + 1) * (2 * n + 1)) ≤ (4 * n) ^ 3 := by
    calc _ ≤ (4 * (n : ℝ)) * ((4 * n) * (4 * n)) := by gcongr <;> linarith
      _ = _ := by ring
  have h2 := Real.log_le_log (by positivity) h1
  have h3 : ((4 : ℝ) * n) = (2 * √n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
  have hs : 0 < 2 * √(n : ℝ) := by positivity
  have h4 : Real.log (2 * √(n : ℝ)) ≤ 2 * √n := (Real.log_le_sub_one_of_pos hs).trans (by linarith)
  rw [Real.log_pow, h3, Real.log_pow] at h2
  push_cast at h2
  linarith

/-- The entropy of the walk for `p ≥ 1/2`. -/
lemma tendsto_half (p : ℝ) (h0 : 1 / 2 ≤ p) (h1 : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ => shannon (law lft rgt p n) / ((n : ℝ) + 1)) Filter.atTop
      (nhds ((2 * p - 1) * hh p)) := by
  have h0' : 0 ≤ p := by linarith
  have hp := hh_nonneg p h0' h1
  have lim : Filter.Tendsto (fun n : ℕ => (2 * p - 1) * hh p + (5 * hh p + 12) * (1 / √((n : ℝ) + 1)))
      Filter.atTop (nhds ((2 * p - 1) * hh p)) := by
    have l1 : Filter.Tendsto (fun n : ℕ => √((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp
        (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have l2 : Filter.Tendsto (fun n : ℕ => 1 / √((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
      simp only [one_div]; exact l1.inv_tendsto_atTop
    have l3 := (l2.const_mul (5 * hh p + 12)).const_add ((2 * p - 1) * hh p)
    simpa using l3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ ?_
  · intro n
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have a := shannon_lower p h0' h1 (n + 1)
    have b := sites_lower p h0' h1 (n + 1)
    rw [nu_succ] at a
    push_cast at b
    dsimp only
    rw [le_div_iff₀ hpos]
    nlinarith
  · intro n
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have a := shannon_upper p h0' h1 (n + 1)
    have b := sites_upper p h0 h1 (n + 1) (by omega)
    have c := log_box (n + 1) (by omega)
    rw [nu_succ] at a
    have hs : 0 < √((n : ℝ) + 1) := Real.sqrt_pos.2 hpos
    have hss : √((n : ℝ) + 1) * √((n : ℝ) + 1) = n + 1 := Real.mul_self_sqrt hpos.le
    push_cast at a b c
    dsimp only
    rw [div_le_iff₀ hpos]
    have e : ((2 * p - 1) * hh p + (5 * hh p + 12) * (1 / √((n : ℝ) + 1))) * ((n : ℝ) + 1)
        = (2 * p - 1) * hh p * ((n : ℝ) + 1) + (5 * hh p + 12) * √((n : ℝ) + 1) := by
      have : 1 / √((n : ℝ) + 1) * ((n : ℝ) + 1) = √((n : ℝ) + 1) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff hs.ne', hss]
      rw [add_mul, mul_assoc (5 * hh p + 12), this]
    rw [e]
    have b' := mul_le_mul_of_nonneg_left b hp
    linarith

lemma hh_symm (p : ℝ) : hh (1 - p) = hh p := by
  unfold hh; rw [sub_sub_cancel]; ring

lemma shannon_symm (p : ℝ) (n : ℕ) :
    shannon (law lft rgt (1 - p) n) = shannon (law lft rgt p n) := by
  rw [← law_swap, ← shannon_map flip flip.injective (law lft rgt p n),
    law_map flip (fun a b => map_mul flip a b), flip_lft, flip_rgt]

lemma tendsto_all (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ => shannon (law lft rgt p n) / ((n : ℝ) + 1)) Filter.atTop
      (nhds (|2 * p - 1| * hh p)) := by
  rcases le_total (1 / 2) p with h | h
  · rw [abs_of_nonneg (by linarith)]; exact tendsto_half p h h1
  · rw [abs_of_nonpos (by linarith)]
    have := tendsto_half (1 - p) (by linarith) (by linarith)
    simp only [shannon_symm, hh_symm] at this
    convert this using 2; ring

/-! ### The subsemigroup generated by the two steps -/

abbrev Sg : Subsemigroup Mem := Subsemigroup.closure {lft, rgt}

def l' : Sg := ⟨lft, Subsemigroup.subset_closure (by simp)⟩
def r' : Sg := ⟨rgt, Subsemigroup.subset_closure (by simp)⟩

lemma closure_top : Subsemigroup.closure ({l', r'} : Set Sg) = ⊤ := by
  have h := Subsemigroup.closure_closure_coe_preimage (s := ({lft, rgt} : Set Mem))
  have e : ((↑) ⁻¹' ({lft, rgt} : Set Mem) : Set Sg) = {l', r'} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, l', r', Subtype.ext_iff]
  rw [← e]; exact h

lemma flip_mem (z : Mem) (hz : z ∈ Sg) : flip z ∈ Sg := by
  induction hz using Subsemigroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · rw [flip_lft]; exact r'.2
    · rw [Set.mem_singleton_iff] at hx; rw [hx, flip_rgt]; exact l'.2
  | mul x y _ _ hx hy => rw [map_mul]; exact Sg.mul_mem hx hy

lemma flip_flip (z : Mem) : flip (flip z) = z := flip.left_inv z

def flip' : Sg ≃* Sg where
  toFun z := ⟨flip z, flip_mem z z.2⟩
  invFun z := ⟨flip z, flip_mem z z.2⟩
  left_inv z := Subtype.ext (flip_flip z)
  right_inv z := Subtype.ext (flip_flip z)
  map_mul' z w := Subtype.ext (map_mul flip (z : Mem) w)

lemma tendsto_Sg (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Filter.Tendsto (fun n : ℕ => shannon (law l' r' p n) / ((n : ℝ) + 1)) Filter.atTop
      (nhds (|2 * p - 1| * hh p)) := by
  have e : ∀ n, shannon (law l' r' p n) = shannon (law lft rgt p n) := by
    intro n
    rw [← shannon_map (Subtype.val : Sg → Mem) Subtype.val_injective,
      law_map (Subtype.val : Sg → Mem) (fun _ _ => rfl)]
    rfl
  simp only [e]
  exact tendsto_all p h0 h1

lemma rate (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : entropyRate l' r' p = |2 * p - 1| * hh p :=
  (tendsto_Sg p h0 h1).limUnder_eq

end Ent96347

open Ent96347 OMA.S_mo_96347_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_96347_c2.main := by
  have half : entropyRate l' r' (1 / 2) = 0 := by
    rw [rate (1 / 2) (by norm_num) (by norm_num)]; norm_num
  have pos : ∀ p : ℝ, 0 < p → p < 1 → p ≠ 1 / 2 → 0 < entropyRate l' r' p := by
    intro p h0 h1 h
    rw [rate p h0.le h1.le]
    exact mul_pos (abs_pos.2 fun h' => h (by linarith)) (hh_pos p h0 h1)
  refine ⟨Sg, inferInstance, l', r', flip', closure_top, Subtype.ext flip_lft, Subtype.ext flip_rgt,
    ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [rate p hp.1 hp.2]
    exact tendsto_Sg p hp.1 hp.2
  · intro p hp
    exact rate p hp.1 hp.2
  · intro p hp h
    rw [half]; exact pos p hp.1 hp.2 h
  · rintro m ⟨hm0, hm1⟩ ⟨hmono, hanti⟩
    rcases le_total m (1 / 2) with h | h
    · have := hanti (a := 1 / 2) (b := 3 / 4) ⟨h, by norm_num⟩ ⟨by linarith, by norm_num⟩
        (by norm_num)
      have h2 := pos (3 / 4) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · have := hmono (a := 1 / 4) (b := 1 / 2) ⟨by norm_num, by linarith⟩ ⟨by norm_num, h⟩
        (by norm_num)
      have h2 := pos (1 / 4) (by norm_num) (by norm_num) (by norm_num)
      linarith
