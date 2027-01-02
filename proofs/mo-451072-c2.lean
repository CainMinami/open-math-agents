import OMAStatements.S_mo_451072_c2
import Mathlib

/-!
Proof of mo-451072-c2. Source of the argument: the question https://mathoverflow.net/questions/451072 has no posted
answer. The argument is our own; the incompleteness of PA is proved by the semantic method of Kripke (see Putnam,
Nonstandard models and Kripke's proof of the Goedel theorem, Notre Dame J. Formal Logic 41 (2000)).

I. A sentence that is true in the natural numbers and false in a model of PA.
1. Every recursive function has a graph definable by a formula that is upward absolute from cuts.
2. RX n y: y codes an increasing chain, growing exponentially, along which the first n formulas, with their quantifiers
   bounded by successive members of the chain, do not change truth value. This is recursive, and such y exists for each n.
3. Let YY n be the least such y. In the ultrapower of the natural numbers the standard members of the chains YY n
   determine a cut; the cut is a model of PA, contains the class of the identity, but no y with RX (identity) y.
4. So the sentence (for all n there is y with RX n y) holds in the natural numbers and fails in a model of PA.

II. Every sentence has an equivalent with an acyclic multigraph, in the natural numbers and in that model.
1. Fix a large even K = 2 h. The values v_0, v_1, ... of the variables are coded by one number z, the sum of the powers
   2 ^ (K v_i + i + 3). Adding a variable is z + a = z', with a in a set of powers of two.
2. A tree shaped property of one number is built from x = 0, S y = x, S x = y, y + z = x, y * z = x, x + y = z, x * y = z
   with new variables that again carry tree shaped properties, and from Boolean combinations of such properties. Powers
   of two, powers of 2 ^ K, and sums of such powers over given residue classes are tree shaped.
3. v_i = v_j: the two parts of z add up to (2 ^ i + 2 ^ j) * P with one power P. v_i + v_j = v_k: after copying the three
   values to the free classes 1, 2, 0, the part y = 2 P + 4 Q + P Q satisfies y + 8 = (P + 4) * (Q + 2).
   (2 v_i + 1) divides v_j: after copying to the classes h and 0, the part y is A (A + 1) t with A a power of two and t
   odd. Here A (A + 1) is tree shaped since 4 w + 1 = (2 A + 1) (2 B + 1) has three binary digits 1 only when A = B.
4. Multiplication is definable from addition and divisibility by 2 a + 1: for b at most a, the product a b is the least e
   such that 2 a + 1 divides 2 e + b and 4 a + 1 divides 4 e + b.
5. A tree shaped property of 0 is a sentence in which each new variable is joined by exactly one edge to an older one.
-/

namespace OMA.X451072c2
open Filter
open OMA.S_mo_451072_c2

/-- relational de Bruijn formulas -/
inductive Fm : Type
  | add (i j k : ℕ) | mul (i j k : ℕ) | nand (p q : Fm) | all (p : Fm)

/-- push a value on an environment -/
def cons {D : Type} (d : D) (ρ : ℕ → D) : ℕ → D
  | 0 => d
  | n + 1 => ρ n

@[simp] lemma cons_zero {D : Type} (d : D) (ρ : ℕ → D) : cons d ρ 0 = d := rfl
@[simp] lemma cons_succ {D : Type} (d : D) (ρ : ℕ → D) (n : ℕ) : cons d ρ (n + 1) = ρ n := rfl
@[simp] lemma cons_one {D : Type} (d : D) (ρ : ℕ → D) : cons d ρ 1 = ρ 0 := rfl
@[simp] lemma cons_two {D : Type} (d : D) (ρ : ℕ → D) : cons d ρ 2 = ρ 1 := rfl
@[simp] lemma cons_three {D : Type} (d : D) (ρ : ℕ → D) : cons d ρ 3 = ρ 2 := rfl
@[simp] lemma cons_four {D : Type} (d : D) (ρ : ℕ → D) : cons d ρ 4 = ρ 3 := rfl

/-- satisfaction -/
def sat {D : Type} [Add D] [Mul D] : Fm → (ℕ → D) → Prop
  | .add i j k, ρ => ρ i + ρ j = ρ k
  | .mul i j k, ρ => ρ i * ρ j = ρ k
  | .nand p q, ρ => ¬ (sat p ρ ∧ sat q ρ)
  | .all p, ρ => ∀ d, sat p (cons d ρ)

def no (p : Fm) : Fm := .nand p p
def an (p q : Fm) : Fm := no (.nand p q)
def orr (p q : Fm) : Fm := .nand (no p) (no q)
def exx (p : Fm) : Fm := no (.all (no p))
def ltt (i j : ℕ) : Fm := exx (an (.add 0 (i + 1) (j + 1)) (no (.add 0 0 0)))

section
variable {D : Type} [Add D] [Mul D]
@[simp] lemma sat_no (p : Fm) (ρ : ℕ → D) : sat (no p) ρ ↔ ¬ sat p ρ := by simp [no, sat]
@[simp] lemma sat_an (p q : Fm) (ρ : ℕ → D) : sat (an p q) ρ ↔ sat p ρ ∧ sat q ρ := by
  simp only [an, sat_no, sat]; tauto
@[simp] lemma sat_orr (p q : Fm) (ρ : ℕ → D) : sat (orr p q) ρ ↔ sat p ρ ∨ sat q ρ := by
  simp only [orr, sat_no, sat]; tauto
@[simp] lemma sat_exx (p : Fm) (ρ : ℕ → D) : sat (exx p) ρ ↔ ∃ d, sat p (cons d ρ) := by
  simp [exx, sat_no, sat]

/-- lift of a renaming -/
def lft (σ : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => σ n + 1
def ren : (ℕ → ℕ) → Fm → Fm
  | σ, .add i j k => .add (σ i) (σ j) (σ k)
  | σ, .mul i j k => .mul (σ i) (σ j) (σ k)
  | σ, .nand p q => .nand (ren σ p) (ren σ q)
  | σ, .all p => .all (ren (lft σ) p)
lemma sat_ren (p : Fm) : ∀ (σ : ℕ → ℕ) (ρ : ℕ → D), sat (ren σ p) ρ ↔ sat p (fun i => ρ (σ i)) := by
  induction p with
  | add i j k => intro σ ρ; rfl
  | mul i j k => intro σ ρ; rfl
  | nand p q hp hq => intro σ ρ; simp only [ren, sat, hp, hq]
  | all p hp =>
    intro σ ρ
    simp only [ren, sat, hp]
    refine forall_congr' fun d => ?_
    have : (fun i => cons d ρ (lft σ i)) = cons d (fun i => ρ (σ i)) := by
      funext i; cases i <;> rfl
    rw [this]
end

noncomputable abbrev U : Ultrafilter ℕ := hyperfilter ℕ
abbrev G : Type := Germ (U : Filter ℕ) ℕ

/-- growth condition on a family of chains -/
def Good (B : ℕ → ℕ → ℕ) : Prop := ∀ i, ∀ᶠ n in (U : Filter ℕ), (B i n + 1) * (B i n + 1) ≤ B (i + 1) n

/-- bounded by the chain -/
def Bd (B : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Prop := ∃ i, ∀ᶠ n in (U : Filter ℕ), f n < B i n

lemma Good.mono {B} (h : Good B) {i j : ℕ} (hij : i ≤ j) : ∀ᶠ n in (U : Filter ℕ), B i n ≤ B j n := by
  induction hij with
  | refl => exact Eventually.of_forall fun n => le_rfl
  | @step m _ ih => filter_upwards [ih, h m] with n h1 h2; show B i n ≤ B (m + 1) n; nlinarith

lemma Bd.le {B} {f g : ℕ → ℕ} (hg : Bd B g) (h : ∀ᶠ n in (U : Filter ℕ), f n ≤ g n) : Bd B f := by
  obtain ⟨i, hi⟩ := hg
  exact ⟨i, by filter_upwards [hi, h] with n h1 h2; omega⟩

lemma Bd.both {B} (h : Good B) {f g : ℕ → ℕ} (hf : Bd B f) (hg : Bd B g) :
    ∃ i, ∀ᶠ n in (U : Filter ℕ), f n < B i n ∧ g n < B i n := by
  obtain ⟨i, hi⟩ := hf
  obtain ⟨j, hj⟩ := hg
  refine ⟨max i j, ?_⟩
  filter_upwards [hi, hj, h.mono (le_max_left i j), h.mono (le_max_right i j)] with n h1 h2 h3 h4
  omega

lemma Bd.add {B} (h : Good B) {f g : ℕ → ℕ} (hf : Bd B f) (hg : Bd B g) : Bd B (f + g) := by
  obtain ⟨i, hi⟩ := Bd.both h hf hg
  refine ⟨i + 1, ?_⟩
  filter_upwards [hi, h i] with n h1 h2
  simp only [Pi.add_apply]; nlinarith

lemma Bd.mul {B} (h : Good B) {f g : ℕ → ℕ} (hf : Bd B f) (hg : Bd B g) : Bd B (f * g) := by
  obtain ⟨i, hi⟩ := Bd.both h hf hg
  refine ⟨i + 1, ?_⟩
  filter_upwards [hi, h i] with n h1 h2
  simp only [Pi.mul_apply]
  have := Nat.mul_le_mul h1.1.le h1.2.le
  nlinarith

lemma Bd.zero {B} (h : Good B) : Bd B (0 : ℕ → ℕ) :=
  ⟨1, by filter_upwards [h 0] with n h1; simp only [Pi.zero_apply]; nlinarith⟩

lemma Bd.one {B} (h : Good B) : Bd B (1 : ℕ → ℕ) :=
  ⟨2, by filter_upwards [h 0, h 1] with n h1 h2; simp only [Pi.one_apply]; nlinarith⟩

/-- The cut determined by the chain, inside the ultrapower. -/
def cut (B : ℕ → ℕ → ℕ) (h : Good B) : Subsemiring G where
  carrier := {x | ∃ f : ℕ → ℕ, Bd B f ∧ x = (f : G)}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul h hg, by simp⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add h hg, by simp⟩
  one_mem' := ⟨1, Bd.one h, by simp⟩
  zero_mem' := ⟨0, Bd.zero h, by simp⟩

/-- `g` represents `d` -/
def Rep {B h} (d : cut B h) (g : ℕ → ℕ) : Prop := d.1 = (g : G)

section
variable {B : ℕ → ℕ → ℕ} {h : Good B}
lemma Rep.ex (d : cut B h) : ∃ g, Rep d g := by
  obtain ⟨d, g, hg, rfl⟩ := d; exact ⟨g, rfl⟩
lemma Rep.bd {d : cut B h} {g} (r : Rep d g) : Bd B g := by
  obtain ⟨d, f, hf, rfl⟩ := d
  have : ∀ᶠ n in (U : Filter ℕ), f n = g n := Germ.coe_eq.1 r
  exact hf.le (by filter_upwards [this] with n hn; omega)
lemma Rep.mk' {g} (hg : Bd B g) : ∃ d : cut B h, Rep d g := ⟨⟨g, g, hg, rfl⟩, rfl⟩
lemma Rep.eq_iff {d e : cut B h} {f g} (r : Rep d f) (s : Rep e g) :
    d = e ↔ ∀ᶠ n in (U : Filter ℕ), f n = g n := by
  rw [Subtype.ext_iff, r, s]; exact Germ.coe_eq
lemma Rep.lt_iff {d e : cut B h} {f g} (r : Rep d f) (s : Rep e g) :
    d < e ↔ ∀ᶠ n in (U : Filter ℕ), f n < g n := by
  rw [← Subtype.coe_lt_coe, r, s]; exact Germ.coe_lt
lemma Rep.add {d e : cut B h} {f g} (r : Rep d f) (s : Rep e g) : Rep (d + e) (f + g) := by
  simp only [Rep, Subsemiring.coe_add, r, s] at *; simp [r, s]
lemma Rep.mul {d e : cut B h} {f g} (r : Rep d f) (s : Rep e g) : Rep (d * e) (f * g) := by
  simp only [Rep, Subsemiring.coe_mul, r, s] at *; simp [r, s]
lemma Rep.zero : Rep (0 : cut B h) 0 := by simp [Rep]
lemma Rep.one : Rep (1 : cut B h) 1 := by simp [Rep]
lemma Rep.env (ρ : ℕ → cut B h) : ∃ f : ℕ → ℕ → ℕ, ∀ v, Rep (ρ v) (f v) :=
  ⟨fun v => (Rep.ex (ρ v)).choose, fun v => (Rep.ex (ρ v)).choose_spec⟩
lemma Rep.cons {ρ : ℕ → cut B h} {f : ℕ → ℕ → ℕ} (r : ∀ v, Rep (ρ v) (f v)) {d : cut B h} {g} (s : Rep d g) :
    ∀ v, Rep (cons d ρ v) (fun n => cons (g n) (fun v => f v n) v) := by
  intro v; cases v
  · exact s
  · exact r _
end

lemma ev_not {p : ℕ → Prop} : (¬ ∀ᶠ n in (U : Filter ℕ), p n) ↔ ∀ᶠ n in (U : Filter ℕ), ¬ p n :=
  Ultrafilter.eventually_not.symm

/-- absolute between the cut and the ultrapower -/
def Ab (p : Fm) : Prop := ∀ B (h : Good B) (ρ : ℕ → cut B h) (f : ℕ → ℕ → ℕ), (∀ v, Rep (ρ v) (f v)) →
  (sat p ρ ↔ ∀ᶠ n in (U : Filter ℕ), sat p (fun v => f v n))
/-- upward absolute -/
def Up (p : Fm) : Prop := ∀ B (h : Good B) (ρ : ℕ → cut B h) (f : ℕ → ℕ → ℕ), (∀ v, Rep (ρ v) (f v)) →
  (sat p ρ → ∀ᶠ n in (U : Filter ℕ), sat p (fun v => f v n))

lemma Ab.up {p} (h : Ab p) : Up p := fun B hB ρ f r => (h B hB ρ f r).1
lemma Ab.add (i j k : ℕ) : Ab (.add i j k) := fun B h ρ f r => ((r i).add (r j)).eq_iff (r k)
lemma Ab.mul (i j k : ℕ) : Ab (.mul i j k) := fun B h ρ f r => ((r i).mul (r j)).eq_iff (r k)
lemma Ab.nand {p q} (hp : Ab p) (hq : Ab q) : Ab (.nand p q) := fun B h ρ f r => by
  simp only [sat]
  rw [hp B h ρ f r, hq B h ρ f r, ← eventually_and, ev_not]
lemma Ab.no {p} (hp : Ab p) : Ab (no p) := hp.nand hp
lemma Ab.an {p q} (hp : Ab p) (hq : Ab q) : Ab (an p q) := (hp.nand hq).no
@[simp] lemma sat_ltt (i j : ℕ) (ρ : ℕ → ℕ) : sat (ltt i j) ρ ↔ ρ i < ρ j := by
  simp only [ltt, sat_exx, sat_an, sat_no, sat, cons_zero, cons_succ]
  constructor
  · rintro ⟨d, h1, h2⟩; omega
  · intro h; exact ⟨ρ j - ρ i, by omega, by omega⟩
lemma ltt_cut {B h} {ρ : ℕ → cut B h} {f : ℕ → ℕ → ℕ} (r : ∀ v, Rep (ρ v) (f v)) (i j : ℕ) :
    sat (ltt i j) ρ ↔ ∀ᶠ n in (U : Filter ℕ), f i n < f j n := by
  simp only [ltt, sat_exx, sat_an, sat_no, sat, cons_zero, cons_succ]
  constructor
  · rintro ⟨d, h1, h2⟩
    obtain ⟨g, hg⟩ := Rep.ex d
    rw [(hg.add (r i)).eq_iff (r j)] at h1
    rw [(hg.add hg).eq_iff hg, ev_not] at h2
    filter_upwards [h1, h2] with n h1 h2
    simp only [Pi.add_apply] at h1 h2; omega
  · intro hlt
    obtain ⟨d, hd⟩ := Rep.mk' (h := h) (g := fun n => f j n - f i n)
      ((r j).bd.le (Eventually.of_forall fun n => by omega))
    refine ⟨d, ?_, ?_⟩
    · rw [(hd.add (r i)).eq_iff (r j)]
      filter_upwards [hlt] with n hn
      simp only [Pi.add_apply]; omega
    · rw [(hd.add hd).eq_iff hd, ev_not]
      filter_upwards [hlt] with n hn
      simp only [Pi.add_apply]; omega
lemma Ab.ltt (i j : ℕ) : Ab (ltt i j) := fun B h ρ f r => by
  rw [ltt_cut r]; simp only [sat_ltt]

/-- upward absolutely definable relations -/
def Sg (R : (ℕ → ℕ) → Prop) : Prop := ∃ p, Up p ∧ ∀ ρ : ℕ → ℕ, sat p ρ ↔ R ρ

lemma Sg.congr {R R'} (hR : Sg R) (e : ∀ ρ, R' ρ ↔ R ρ) : Sg R' := by
  obtain ⟨p, h1, h2⟩ := hR; exact ⟨p, h1, fun ρ => (h2 ρ).trans (e ρ).symm⟩
lemma Sg.add (i j k : ℕ) : Sg fun ρ => ρ i + ρ j = ρ k := ⟨_, (Ab.add i j k).up, fun ρ => Iff.rfl⟩
lemma Sg.mul (i j k : ℕ) : Sg fun ρ => ρ i * ρ j = ρ k := ⟨_, (Ab.mul i j k).up, fun ρ => Iff.rfl⟩
lemma Sg.lt (i j : ℕ) : Sg fun ρ => ρ i < ρ j := ⟨_, (Ab.ltt i j).up, fun ρ => sat_ltt i j ρ⟩
lemma Sg.le (i j : ℕ) : Sg fun ρ => ρ i ≤ ρ j :=
  ⟨_, (Ab.ltt j i).no.up, fun ρ => by simp⟩
lemma Sg.and {R R'} (hR : Sg R) (hR' : Sg R') : Sg fun ρ => R ρ ∧ R' ρ := by
  obtain ⟨p, h1, h2⟩ := hR
  obtain ⟨q, k1, k2⟩ := hR'
  refine ⟨an p q, fun B h ρ f r hs => ?_, fun ρ => by simp [h2, k2]⟩
  rw [sat_an] at hs
  filter_upwards [h1 B h ρ f r hs.1, k1 B h ρ f r hs.2] with n a b
  exact (sat_an _ _ _).2 ⟨a, b⟩
lemma Sg.or {R R'} (hR : Sg R) (hR' : Sg R') : Sg fun ρ => R ρ ∨ R' ρ := by
  obtain ⟨p, h1, h2⟩ := hR
  obtain ⟨q, k1, k2⟩ := hR'
  refine ⟨orr p q, fun B h ρ f r hs => ?_, fun ρ => by simp [h2, k2]⟩
  rw [sat_orr] at hs
  rcases hs with hs | hs
  · filter_upwards [h1 B h ρ f r hs] with n a
    exact (sat_orr _ _ _).2 (.inl a)
  · filter_upwards [k1 B h ρ f r hs] with n a
    exact (sat_orr _ _ _).2 (.inr a)
lemma Sg.ex {R} (hR : Sg R) : Sg fun ρ => ∃ x, R (cons x ρ) := by
  obtain ⟨p, h1, h2⟩ := hR
  refine ⟨exx p, fun B h ρ f r hs => ?_, fun ρ => by simp [h2]⟩
  rw [sat_exx] at hs
  obtain ⟨d, hd⟩ := hs
  obtain ⟨g, hg⟩ := Rep.ex d
  filter_upwards [h1 B h _ _ (Rep.cons r hg) hd] with n a
  exact (sat_exx _ _).2 ⟨g n, a⟩
lemma Sg.ball {R} (hR : Sg R) (k : ℕ) : Sg fun ρ => ∀ x < ρ k, R (cons x ρ) := by
  obtain ⟨p, h1, h2⟩ := hR
  refine ⟨.all (.nand (ltt 0 (k + 1)) (no p)), fun B h ρ f r hs => ?_, fun ρ => ?_⟩
  · by_contra hc
    rw [ev_not] at hc
    have : ∀ n, ∃ x, (¬ sat (.all (.nand (ltt 0 (k + 1)) (no p))) (fun v => f v n)) →
        x < f k n ∧ ¬ sat p (cons x fun v => f v n) := by
      intro n
      by_cases hn : sat (.all (.nand (ltt 0 (k + 1)) (no p))) (fun v => f v n)
      · exact ⟨0, fun h => absurd hn h⟩
      · have h' := hn
        simp only [sat, sat_ltt, sat_no, not_forall, not_not, cons_zero, cons_succ] at h'
        obtain ⟨x, hx⟩ := h'
        exact ⟨x, fun _ => hx⟩
    choose g hg using this
    have hb : Bd B g := (r k).bd.le (by filter_upwards [hc] with n hn; exact (hg n hn).1.le)
    obtain ⟨d, hd⟩ := Rep.mk' (h := h) hb
    have := hs d
    simp only [sat, sat_no] at this
    rw [ltt_cut (Rep.cons r hd)] at this
    simp only [cons_zero, cons_succ] at this
    have h3 : sat p (cons d ρ) := by
      by_contra h4
      exact this ⟨by filter_upwards [hc] with n hn; exact (hg n hn).1, h4⟩
    have h5 := h1 B h _ _ (Rep.cons r hd) h3
    have h6 : ∀ᶠ n in (U : Filter ℕ), False := by
      filter_upwards [h5, hc] with n h5 hn
      exact (hg n hn).2 h5
    exact h6.exists.elim fun _ h => h
  · simp only [sat, sat_ltt, sat_no, h2, cons_zero, cons_succ]
    refine forall_congr' fun x => ?_
    tauto
lemma Sg.ren {R} (hR : Sg R) (σ : ℕ → ℕ) : Sg fun ρ => R fun i => ρ (σ i) := by
  obtain ⟨p, h1, h2⟩ := hR
  refine ⟨OMA.X451072c2.ren σ p, fun B h ρ f r hs => ?_, fun ρ => by rw [sat_ren, h2]⟩
  rw [sat_ren] at hs
  filter_upwards [h1 B h _ _ (fun v => r (σ v)) hs] with n a
  rw [sat_ren]; exact a

end OMA.X451072c2

namespace OMA.X451072c2
open Filter

/-- definable functions -/
def SF (t : (ℕ → ℕ) → ℕ) : Prop := Sg fun ρ => ρ 0 = t fun i => ρ (i + 1)

lemma Sg.sub1 {R t} (hR : Sg R) (ht : SF t) : Sg fun ρ => R (cons (t ρ) ρ) := by
  refine (Sg.ex (ht.and hR)).congr fun ρ => ?_
  constructor
  · intro h; exact ⟨t ρ, rfl, h⟩
  · rintro ⟨x, hx, h⟩
    have : x = t ρ := hx
    rw [← this]; exact h
def sh1 : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 2
lemma SF.shift {t} (ht : SF t) : SF fun ρ => t fun i => ρ (i + 1) := Sg.ren ht sh1
lemma Sg.sub2 {R a b} (hR : Sg R) (ha : SF a) (hb : SF b) : Sg fun ρ => R (cons (a ρ) (cons (b ρ) ρ)) :=
  Sg.sub1 (Sg.sub1 hR ha.shift) hb
lemma Sg.sub3 {R a b c} (hR : Sg R) (ha : SF a) (hb : SF b) (hc : SF c) :
    Sg fun ρ => R (cons (a ρ) (cons (b ρ) (cons (c ρ) ρ))) :=
  Sg.sub1 (Sg.sub1 (Sg.sub1 hR ha.shift.shift) hb.shift) hc
lemma SF.var (i : ℕ) : SF fun ρ => ρ i := by
  refine (Sg.ex ((Sg.add 0 0 0).and (Sg.add 0 1 (i + 2)))).congr fun ρ => ?_
  simp only [cons_zero, cons_one, cons_succ]
  constructor
  · intro h; exact ⟨0, rfl, by omega⟩
  · rintro ⟨x, h1, h2⟩; omega
lemma Sg.eq {a b} (ha : SF a) (hb : SF b) : Sg fun ρ => a ρ = b ρ :=
  Sg.sub2 (R := fun ρ => ρ 0 = ρ 1) (SF.var 0) ha hb
lemma Sg.lt' {a b} (ha : SF a) (hb : SF b) : Sg fun ρ => a ρ < b ρ :=
  Sg.sub2 (R := fun ρ => ρ 0 < ρ 1) (Sg.lt 0 1) ha hb
lemma Sg.le' {a b} (ha : SF a) (hb : SF b) : Sg fun ρ => a ρ ≤ b ρ :=
  Sg.sub2 (R := fun ρ => ρ 0 ≤ ρ 1) (Sg.le 0 1) ha hb
lemma SF.op {F : ℕ → ℕ → ℕ} (hF : Sg fun ρ => ρ 2 = F (ρ 0) (ρ 1)) {a b} (ha : SF a) (hb : SF b) :
    SF fun ρ => F (a ρ) (b ρ) :=
  Sg.sub2 (R := fun ρ => ρ 2 = F (ρ 0) (ρ 1)) hF ha.shift hb.shift
lemma SF.add {a b} (ha : SF a) (hb : SF b) : SF fun ρ => a ρ + b ρ :=
  SF.op (F := fun x y => x + y) ((Sg.add 0 1 2).congr fun ρ => eq_comm) ha hb
lemma SF.mul {a b} (ha : SF a) (hb : SF b) : SF fun ρ => a ρ * b ρ :=
  SF.op (F := fun x y => x * y) ((Sg.mul 0 1 2).congr fun ρ => eq_comm) ha hb
lemma SF.zero : SF fun _ => 0 := (Sg.add 0 0 0).congr fun ρ => by show ρ 0 = 0 ↔ _; omega
lemma SF.one : SF fun _ => 1 :=
  ((Sg.mul 0 0 0).and (Sg.lt' SF.zero (SF.var 0))).congr fun ρ => by
    constructor
    · intro h; have h : ρ 0 = 1 := h; simp [h]
    · rintro ⟨h1, h2⟩; show ρ 0 = 1; nlinarith
lemma Sg.ball' {R t} (hR : Sg R) (ht : SF t) : Sg fun ρ => ∀ x < t ρ, R (cons x ρ) := by
  have := Sg.sub1 (Sg.ball (Sg.ren hR sh1) 0) ht
  refine this.congr fun ρ => ?_
  refine forall_congr' fun x => imp_congr Iff.rfl ?_
  have : (cons x ρ) = fun i => cons x (cons (t ρ) ρ) (sh1 i) := by
    funext i; cases i <;> rfl
  rw [this]
lemma SF.pair {a b} (ha : SF a) (hb : SF b) : SF fun ρ => Nat.pair (a ρ) (b ρ) := by
  refine SF.op (F := Nat.pair) ?_ ha hb
  have h1 := (Sg.lt 0 1).and (Sg.eq (SF.var 2) (((SF.var 1).mul (SF.var 1)).add (SF.var 0)))
  have h2 := (Sg.le 1 0).and (Sg.eq (SF.var 2) ((((SF.var 0).mul (SF.var 0)).add (SF.var 0)).add (SF.var 1)))
  refine (h1.or h2).congr fun ρ => ?_
  unfold Nat.pair
  split <;> rename_i h
  · simp [h]
  · simp [h]; omega
lemma SF.fst {a} (ha : SF a) : SF fun ρ => (Nat.unpair (a ρ)).1 := by
  refine SF.op (F := fun x _ => (Nat.unpair x).1) (b := a) ?_ ha ha
  refine (Sg.ex (Sg.eq (SF.var 1) ((SF.var 3).pair (SF.var 0)))).congr fun ρ => ?_
  simp only [cons_zero, cons_one, cons_three]
  constructor
  · intro h; exact ⟨(Nat.unpair (ρ 0)).2, by rw [h, Nat.pair_unpair]⟩
  · rintro ⟨y, h⟩; rw [h, Nat.unpair_pair]
lemma SF.snd {a} (ha : SF a) : SF fun ρ => (Nat.unpair (a ρ)).2 := by
  refine SF.op (F := fun x _ => (Nat.unpair x).2) (b := a) ?_ ha ha
  refine (Sg.ex (Sg.eq (SF.var 1) ((SF.var 0).pair (SF.var 3)))).congr fun ρ => ?_
  simp only [cons_zero, cons_one, cons_three]
  constructor
  · intro h; exact ⟨(Nat.unpair (ρ 0)).1, by rw [h, Nat.pair_unpair]⟩
  · rintro ⟨y, h⟩; rw [h, Nat.unpair_pair]
lemma SF.mods {a b} (ha : SF a) (hb : SF b) : SF fun ρ => a ρ % (b ρ + 1) := by
  refine SF.op (F := fun x y => x % (y + 1)) ?_ ha hb
  refine ((Sg.le 2 1).and (Sg.ex (Sg.eq (SF.var 1)
    ((((SF.var 2).add SF.one).mul (SF.var 0)).add (SF.var 3))))).congr fun ρ => ?_
  simp only [cons_zero, cons_one, cons_two, cons_three]
  constructor
  · intro h
    refine ⟨?_, ρ 0 / (ρ 1 + 1), ?_⟩
    · have := Nat.mod_lt (ρ 0) (Nat.succ_pos (ρ 1)); rw [h]; exact Nat.lt_succ_iff.1 this
    · rw [h]; exact (Nat.div_add_mod _ _).symm
  · rintro ⟨h1, q, h2⟩
    rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
lemma SF.beta {a b} (ha : SF a) (hb : SF b) : SF fun ρ => Nat.beta (a ρ) (b ρ) :=
  SF.mods ha.fst ((hb.add SF.one).mul ha.snd)

/-- functions with a definable graph -/
def PR (f : ℕ →. ℕ) : Prop := Sg fun ρ => ρ 1 ∈ f (ρ 0)
lemma PR.use {f} (hf : PR f) {a b} (ha : SF a) (hb : SF b) : Sg fun ρ => b ρ ∈ f (a ρ) :=
  Sg.sub2 (R := fun ρ => ρ 1 ∈ f (ρ 0)) hf ha hb

lemma rec_mem (f g : ℕ →. ℕ) (a m : ℕ) : ∀ y, y ∈ (Nat.rec (f a) (fun k IH => IH.bind fun i =>
      g (Nat.pair a (Nat.pair k i))) m : Part ℕ) ↔
    ∃ u : ℕ → ℕ, u 0 ∈ f a ∧ (∀ i < m, u (i + 1) ∈ g (Nat.pair a (Nat.pair i (u i)))) ∧ y = u m := by
  induction m with
  | zero =>
    intro y
    constructor
    · intro h; exact ⟨fun _ => y, h, by simp, rfl⟩
    · rintro ⟨u, h, -, rfl⟩; exact h
  | succ m ih =>
    intro y
    simp only [Part.mem_bind_iff]
    constructor
    · rintro ⟨i, hi, hy⟩
      obtain ⟨u, h0, h1, rfl⟩ := (ih i).1 hi
      refine ⟨fun k => if k ≤ m then u k else y, by simpa using h0, fun i hi => ?_, by simp⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · have h2 : i ≤ m := h.le
        have h3 : i + 1 ≤ m := h
        simp only [h2, h3, if_true]; exact h1 i h
      · simpa using hy
    · rintro ⟨u, h0, h1, rfl⟩
      exact ⟨u m, (ih _).2 ⟨u, h0, fun i hi => h1 i (by omega), rfl⟩, h1 m (by omega)⟩

lemma beta_ex (u : ℕ → ℕ) (m : ℕ) : ∃ s, ∀ i ≤ m, Nat.beta s i = u i := by
  refine ⟨Nat.unbeta ((List.range (m + 1)).map u), fun i hi => ?_⟩
  have := Nat.beta_unbeta_coe ((List.range (m + 1)).map u) ⟨i, by simp; omega⟩
  simpa using this

theorem PR.all {f : ℕ →. ℕ} (hf : Nat.Partrec f) : PR f := by
  induction hf with
  | zero =>
    refine (Sg.eq (SF.var 1) SF.zero).congr fun ρ => ?_
    exact Part.mem_some_iff
  | succ =>
    refine (Sg.eq (SF.var 1) ((SF.var 0).add SF.one)).congr fun ρ => ?_
    exact Part.mem_some_iff
  | left =>
    refine (Sg.eq (SF.var 1) (SF.var 0).fst).congr fun ρ => ?_
    exact Part.mem_some_iff
  | right =>
    refine (Sg.eq (SF.var 1) (SF.var 0).snd).congr fun ρ => ?_
    exact Part.mem_some_iff
  | pair hf hg ihf ihg =>
    refine (Sg.ex (Sg.ex ((ihf.use (SF.var 2) (SF.var 1)).and ((ihg.use (SF.var 2) (SF.var 0)).and
      (Sg.eq (SF.var 3) ((SF.var 1).pair (SF.var 0))))))).congr fun ρ => ?_
    simp only [cons_zero, cons_one, cons_two, cons_three]
    simp [Seq.seq]
    constructor
    · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, ha, b, hb, h.symm⟩
    · rintro ⟨a, ha, b, hb, h⟩; exact ⟨a, ha, b, hb, h.symm⟩
  | comp hf hg ihf ihg =>
    refine (Sg.ex ((ihg.use (SF.var 1) (SF.var 0)).and (ihf.use (SF.var 0) (SF.var 2)))).congr fun ρ => ?_
    simp only [cons_zero, cons_one, cons_two]
    exact Part.mem_bind_iff
  | @prec f g hf hg ihf ihg =>
    refine (Sg.ex ((ihf.use (SF.var 1).fst ((SF.var 0).beta SF.zero)).and
      ((Sg.ball' (ihg.use ((SF.var 2).fst.pair ((SF.var 0).pair ((SF.var 1).beta (SF.var 0))))
        ((SF.var 1).beta ((SF.var 0).add SF.one))) (SF.var 1).snd).and
      (Sg.eq (SF.var 2) ((SF.var 0).beta (SF.var 1).snd))))).congr fun ρ => ?_
    simp only [cons_zero, cons_one, cons_two]
    refine (rec_mem f g _ _ _).trans ?_
    constructor
    · rintro ⟨u, h0, h1, h2⟩
      obtain ⟨s, hs⟩ := beta_ex u (Nat.unpair (ρ 0)).2
      refine ⟨s, by rw [hs 0 (Nat.zero_le _)]; exact h0, fun i hi => ?_, by rw [hs _ le_rfl]; exact h2⟩
      rw [hs (i + 1) hi, hs i hi.le]; exact h1 i hi
    · rintro ⟨s, h0, h1, h2⟩
      exact ⟨fun i => Nat.beta s i, h0, h1, h2⟩
  | @rfind f hf ihf =>
    refine ((ihf.use ((SF.var 0).pair (SF.var 1)) SF.zero).and
      (Sg.ball' (Sg.ex ((ihf.use ((SF.var 2).pair (SF.var 1)) (SF.var 0)).and
        (Sg.lt' SF.zero (SF.var 0)))) (SF.var 1))).congr fun ρ => ?_
    simp only [cons_zero, cons_one, cons_two]
    refine Nat.mem_rfind.trans ?_
    simp only [Part.map_eq_map, Part.mem_map_iff]
    constructor
    · rintro ⟨⟨a, h1, h2⟩, h3⟩
      have h2' : a = 0 := by simpa using h2
      subst h2'
      refine ⟨h1, fun i hi => ?_⟩
      obtain ⟨z, h4, h5⟩ := h3 hi
      exact ⟨z, h4, by simp at h5; omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨0, h1, by simp⟩, fun {i} hi => ?_⟩
      obtain ⟨z, h4, h5⟩ := h2 i hi
      exact ⟨z, h4, by simp; omega⟩
end OMA.X451072c2

namespace OMA.X451072c2
open Filter
open Nat.Partrec (Code)

/-- tails and entries of a coded environment -/
def tl (r : ℕ) (i : ℕ) : ℕ := Nat.rec r (fun _ x => (Nat.unpair x).2) i
def gt (r : ℕ) (i : ℕ) : ℕ := (Nat.unpair (tl r i)).1
lemma tl_pair (x r i : ℕ) : tl (Nat.pair x r) (i + 1) = tl r i := by
  induction i with
  | zero => simp [tl]
  | succ i ih => exact congrArg (fun z => (Nat.unpair z).2) ih
lemma gt_pair (x r : ℕ) : gt (Nat.pair x r) = cons x (gt r) := by
  funext i
  cases i with
  | zero => simp [gt, tl]
  | succ i => simp only [gt, tl_pair, cons_succ]
lemma gt_le (r i : ℕ) : gt r i ≤ r := by
  have : tl r i ≤ r := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact (Nat.unpair_right_le _).trans ih
  exact (Nat.unpair_left_le _).trans this

lemma unp_lt (n : ℕ) (h : (Nat.unpair n).1 ≠ 0) : (Nat.unpair n).2 < n := by
  have := Nat.add_le_pair (Nat.unpair n).1 (Nat.unpair n).2
  rw [Nat.pair_unpair] at this; omega

/-- decoding of formulas -/
def dec (n : ℕ) : Fm :=
  if h0 : (Nat.unpair n).1 = 0 then
    .add (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
  else if (Nat.unpair n).1 = 1 then
    .mul (Nat.unpair (Nat.unpair n).2).1 (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
      (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
  else if (Nat.unpair n).1 = 2 then
    .nand (dec (Nat.unpair (Nat.unpair n).2).1) (dec (Nat.unpair (Nat.unpair n).2).2)
  else .all (dec (Nat.unpair n).2)
termination_by n
decreasing_by
  · exact (Nat.unpair_left_le _).trans_lt (unp_lt n h0)
  · exact (Nat.unpair_right_le _).trans_lt (unp_lt n h0)
  · exact unp_lt n h0

lemma dec_surj (p : Fm) : ∃ c, dec c = p := by
  induction p with
  | add i j k => exact ⟨Nat.pair 0 (Nat.pair i (Nat.pair j k)), by rw [dec]; simp⟩
  | mul i j k => exact ⟨Nat.pair 1 (Nat.pair i (Nat.pair j k)), by rw [dec]; simp⟩
  | nand p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨Nat.pair 2 (Nat.pair a b), by rw [dec]; simp⟩
  | all p hp =>
    obtain ⟨a, rfl⟩ := hp
    exact ⟨Nat.pair 3 a, by rw [dec]; simp⟩

/-- truth along a chain -/
def TT (b : ℕ → ℕ) : Fm → ℕ → ℕ → Prop
  | .add j k l, _, r => gt r j + gt r k = gt r l
  | .mul j k l, _, r => gt r j * gt r k = gt r l
  | .nand p q, i, r => ¬ (TT b p i r ∧ TT b q i r)
  | .all p, i, r => ∀ x < b (i + 1), TT b p (i + 2) (Nat.pair x r)

/-- one step of the evaluation; `n` codes formula, chain, index, environment -/
def stp (c : Code) (n : ℕ) : Part ℕ :=
  let φ := (Nat.unpair n).1
  let m := (Nat.unpair n).2
  let t := (Nat.unpair φ).1
  let p := (Nat.unpair φ).2
  let b := (Nat.unpair m).1
  let i := (Nat.unpair (Nat.unpair m).2).1
  let r := (Nat.unpair (Nat.unpair m).2).2
  let j := (Nat.unpair p).1
  let k := (Nat.unpair (Nat.unpair p).2).1
  let l := (Nat.unpair (Nat.unpair p).2).2
  bif t == 0 then Part.some (bif gt r j + gt r k == gt r l then 1 else 0)
  else bif t == 1 then Part.some (bif gt r j * gt r k == gt r l then 1 else 0)
  else bif t == 2 then (c.eval (Nat.pair (Nat.unpair p).1 m)).bind fun u =>
    (c.eval (Nat.pair (Nat.unpair p).2 m)).map fun v => 1 - u * v
  else Nat.rec (Part.some 1) (fun x IH => IH.bind fun u =>
    (c.eval (Nat.pair p (Nat.pair b (Nat.pair (i + 2) (Nat.pair x r))))).map fun v => u * v)
    (Nat.beta b (i + 1))

section
variable {α : Type} [Primcodable α]
lemma cu1 {f : α → ℕ} (hf : Computable f) : Computable fun a => (Nat.unpair (f a)).1 :=
  Computable.fst.comp (Computable.unpair.comp hf)
lemma cu2 {f : α → ℕ} (hf : Computable f) : Computable fun a => (Nat.unpair (f a)).2 :=
  Computable.snd.comp (Computable.unpair.comp hf)
lemma cpr {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => Nat.pair (f a) (g a) :=
  (Primrec₂.natPair.to_comp).comp hf hg
lemma cad {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  (Primrec.nat_add.to_comp).comp hf hg
lemma cmu {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  (Primrec.nat_mul.to_comp).comp hf hg
lemma csu {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => f a - g a :=
  (Primrec.nat_sub.to_comp).comp hf hg
lemma cmo {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => f a % g a :=
  (Primrec.nat_mod.to_comp).comp hf hg
lemma cbe {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => f a == g a :=
  (Primrec.beq.to_comp).comp hf hg
lemma cgt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => gt (f a) (g a) := by
  refine cu1 ?_
  refine Computable.nat_rec (h := fun _ q => (Nat.unpair q.2).2) hg hf ?_
  exact cu2 (Computable.snd.comp Computable.snd)
lemma cbt {f g : α → ℕ} (hf : Computable f) (hg : Computable g) : Computable fun a => Nat.beta (f a) (g a) :=
  cmo (cu1 hf) (cad (cmu (cad hg (Computable.const 1)) (cu2 hf)) (Computable.const 1))
end

lemma stp_part : Partrec₂ stp := by
  have hn : Computable fun a : Code × ℕ => a.2 := Computable.snd
  have hφ := cu1 hn
  have hm := cu2 hn
  have ht := cu1 hφ
  have hp := cu2 hφ
  have hb := cu1 hm
  have hi := cu1 (cu2 hm)
  have hr := cu2 (cu2 hm)
  have hj := cu1 hp
  have hk := cu1 (cu2 hp)
  have hl := cu2 (cu2 hp)
  have h1 : Computable fun _ : Code × ℕ => 1 := Computable.const 1
  have h0 : Computable fun _ : Code × ℕ => 0 := Computable.const 0
  refine Partrec.cond (cbe ht h0) (Computable.cond (cbe (cad (cgt hr hj) (cgt hr hk)) (cgt hr hl)) h1 h0).partrec ?_
  refine Partrec.cond (cbe ht h1) (Computable.cond (cbe (cmu (cgt hr hj) (cgt hr hk)) (cgt hr hl)) h1 h0).partrec ?_
  refine Partrec.cond (cbe ht (Computable.const 2)) ?_ ?_
  · refine Partrec.bind (Code.eval_part.comp Computable.fst (cpr hj hm)) ?_
    refine Partrec.map (Code.eval_part.comp (Computable.fst.comp Computable.fst)
      ((cpr (cu2 hp) hm).comp Computable.fst)) ?_
    exact csu (Computable.const 1) (cmu (Computable.snd.comp Computable.fst) Computable.snd)
  · refine Partrec.nat_rec (h := fun (a : Code × ℕ) (q : ℕ × ℕ) =>
      (a.1.eval (Nat.pair (Nat.unpair (Nat.unpair a.2).1).2 (Nat.pair (Nat.unpair (Nat.unpair a.2).2).1
        (Nat.pair ((Nat.unpair (Nat.unpair (Nat.unpair a.2).2).2).1 + 2)
          (Nat.pair q.1 (Nat.unpair (Nat.unpair (Nat.unpair a.2).2).2).2))))).map fun v => q.2 * v)
      (cbt hb (cad hi h1)) h1.partrec ?_
    refine Partrec.map (Code.eval_part.comp (Computable.fst.comp Computable.fst)
      (cpr (hp.comp Computable.fst) (cpr (hb.comp Computable.fst) (cpr (cad (hi.comp Computable.fst)
        (Computable.const 2)) (cpr (Computable.fst.comp Computable.snd) (hr.comp Computable.fst)))))) ?_
    exact cmu (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd

open Classical in
/-- the universal evaluator -/
theorem ev_ex : ∃ e : Code, ∀ c b i r, e.eval (Nat.pair c (Nat.pair b (Nat.pair i r))) =
    Part.some (if TT (Nat.beta b) (dec c) i r then 1 else 0) := by
  obtain ⟨e, he⟩ := Code.fixed_point₂ stp_part
  refine ⟨e, fun c => ?_⟩
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro b i r
  rw [he, dec]
  simp only [stp, Nat.unpair_pair]
  by_cases h0 : (Nat.unpair c).1 = 0
  · simp only [h0, TT, dif_pos]; simp [Bool.cond_eq_ite]
  have hlt := unp_lt c h0
  by_cases h1 : (Nat.unpair c).1 = 1
  · simp only [h1, TT]; simp [Bool.cond_eq_ite, TT]
  by_cases h2 : (Nat.unpair c).1 = 2
  · rw [ih _ ((Nat.unpair_left_le _).trans_lt hlt), ih _ ((Nat.unpair_right_le _).trans_lt hlt)]
    simp only [h2]
    simp [TT]
    by_cases ha : TT (Nat.beta b) (dec (Nat.unpair (Nat.unpair c).2).1) i r <;>
    by_cases hb : TT (Nat.beta b) (dec (Nat.unpair (Nat.unpair c).2).2) i r <;> simp [ha, hb]
  · simp only [h0, h1, h2, dif_neg, if_neg, not_false_eq_true, TT]
    have e0 : ((Nat.unpair c).1 == 0) = false := by simpa using h0
    have e1 : ((Nat.unpair c).1 == 1) = false := by simpa using h1
    have e2 : ((Nat.unpair c).1 == 2) = false := by simpa using h2
    simp only [e0, e1, e2, cond_false]
    generalize Nat.beta b (i + 1) = N
    induction N with
    | zero => simp
    | succ N ihN =>
      simp only [] at ihN ⊢
      rw [ihN, ih _ hlt]
      simp only [Part.bind_some, Part.map_some, Nat.forall_lt_succ_right]
      by_cases ha : ∀ x < N, TT (Nat.beta b) (dec (Nat.unpair c).2) (i + 2) (Nat.pair x r) <;>
      by_cases hb : TT (Nat.beta b) (dec (Nat.unpair c).2) (i + 2) (Nat.pair N r) <;> simp [ha, hb]
end OMA.X451072c2

namespace OMA.X451072c2
open Filter
open Nat.Partrec (Code)

/-- `y` codes a long chain for `n` -/
def RR (n y : ℕ) : Prop := n ≤ Nat.beta y 0 ∧ ∀ i < n,
  ((Nat.beta y i + 1) * (Nat.beta y i + 1) ≤ Nat.beta y (i + 1) ∧
    ∀ c < n, ∀ r < Nat.beta y i, (TT (Nat.beta y) (dec c) i r ↔ TT (Nat.beta y) (dec c) (i + 1) r))

lemma RR_sg : Sg fun ρ => RR (ρ 1) (ρ 0) := by
  classical
  obtain ⟨e, he⟩ := ev_ex
  have hP : PR e.eval := PR.all (Code.exists_code.2 ⟨e, rfl⟩)
  have h1 := Sg.ex ((hP.use ((SF.var 2).pair ((SF.var 4).pair ((SF.var 3).pair (SF.var 1)))) (SF.var 0)).and
    (hP.use ((SF.var 2).pair ((SF.var 4).pair (((SF.var 3).add SF.one).pair (SF.var 1)))) (SF.var 0)))
  have h2 := Sg.ball' h1 ((SF.var 2).beta (SF.var 1))
  have h3 := Sg.ball' h2 (SF.var 2)
  have h4 := (Sg.le' ((((SF.var 1).beta (SF.var 0)).add SF.one).mul (((SF.var 1).beta (SF.var 0)).add SF.one))
    ((SF.var 1).beta ((SF.var 0).add SF.one))).and h3
  refine ((Sg.le' (SF.var 1) ((SF.var 0).beta SF.zero)).and (Sg.ball' h4 (SF.var 1))).congr fun ρ => ?_
  refine and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl (and_congr Iff.rfl ?_))
  refine forall_congr' fun c => imp_congr Iff.rfl (forall_congr' fun r => imp_congr Iff.rfl ?_)
  simp only [cons_zero, cons_one, cons_two, cons_three, cons_four, he, Part.mem_some_iff]
  by_cases ha : TT (Nat.beta (ρ 0)) (dec c) i r <;>
  by_cases hb : TT (Nat.beta (ρ 0)) (dec c) (i + 1) r <;> simp [ha, hb]

/-- `w` bounds least witnesses for environments below `N` -/
def Ad : Fm → ℕ → ℕ → Prop
  | .nand p q, N, w => Ad p N w ∧ Ad q N w
  | .all p, N, w => (∀ r < N, (∀ x < w, sat p (gt (Nat.pair x r))) → ∀ x, sat p (gt (Nat.pair x r))) ∧ Ad p N w
  | .add _ _ _, _, _ => True
  | .mul _ _ _, _, _ => True
def sz : Fm → ℕ
  | .nand p q => sz p + sz q
  | .all p => sz p + 1
  | .add _ _ _ => 0
  | .mul _ _ _ => 0

lemma Ad_ev (p : Fm) (N : ℕ) : ∀ᶠ w in atTop, Ad p N w := by
  induction p with
  | add i j k => exact Eventually.of_forall fun _ => trivial
  | mul i j k => exact Eventually.of_forall fun _ => trivial
  | nand p q hp hq => exact hp.and hq
  | all p hp =>
    refine Eventually.and ?_ hp
    have : ∀ r ∈ Finset.range N, ∀ᶠ w in atTop,
        ((∀ x < w, sat p (gt (Nat.pair x r))) → ∀ x, sat p (gt (Nat.pair x r))) := by
      intro r _
      by_cases h : ∀ x, sat p (gt (Nat.pair x r))
      · exact Eventually.of_forall fun _ _ => h
      · push Not at h
        obtain ⟨x, hx⟩ := h
        filter_upwards [eventually_gt_atTop x] with w hw h2
        exact absurd (h2 x hw) hx
    filter_upwards [(Filter.eventually_all_finset _).2 this] with w hw r hr
    exact hw r (Finset.mem_range.2 hr)

lemma pair_lt {x r M : ℕ} (hx : x < M) (hr : r < M) : Nat.pair x r < (M + 1) * (M + 1) := by
  have h := Nat.pair_lt_max_add_one_sq x r
  have : max x r + 1 ≤ M + 1 := by have := max_lt hx hr; omega
  calc _ < (max x r + 1) ^ 2 := h
    _ ≤ (M + 1) ^ 2 := Nat.pow_le_pow_left this 2
    _ = _ := by ring

lemma TT_sat (b : ℕ → ℕ) (L : ℕ) (hg : ∀ i < L, (b i + 1) * (b i + 1) ≤ b (i + 1)) (p : Fm) :
    (∀ i < L, Ad p (b i) (b (i + 1))) → ∀ i r, i + 2 * sz p ≤ L → r < b i → (TT b p i r ↔ sat p (gt r)) := by
  induction p with
  | add i j k => intros; rfl
  | mul i j k => intros; rfl
  | nand p q hp hq =>
    intro ha i r hi hr
    simp only [sz] at hi
    simp only [TT, sat]
    rw [hp (fun i h => (ha i h).1) i r (by omega) hr, hq (fun i h => (ha i h).2) i r (by omega) hr]
  | all p hp =>
    intro ha i r hi hr
    simp only [sz] at hi
    simp only [TT, sat]
    have g1 := hg i (by omega)
    have g2 := hg (i + 1) (by omega)
    have h1 : ∀ x < b (i + 1), (TT b p (i + 2) (Nat.pair x r) ↔ sat p (gt (Nat.pair x r))) := fun x hx =>
      hp (fun i h => (ha i h).2) (i + 2) _ (by omega)
        ((pair_lt hx (show r < b (i + 1) by nlinarith)).trans_le g2)
    constructor
    · intro h x
      rw [← gt_pair]
      exact (ha i (by omega)).1 r hr (fun x hx => (h1 x hx).1 (h x hx)) x
    · intro h x hx
      rw [h1 x hx, gt_pair]; exact h x

/-- the chain grows exponentially as well -/
def RX (n y : ℕ) : Prop := RR n y ∧ ∀ i < n, 2 ^ Nat.beta y i ≤ Nat.beta y (i + 1)

lemma RX_sg : Sg fun ρ => RX (ρ 1) (ρ 0) := by
  have h1 : Primrec fun n : ℕ => 2 ^ n :=
    (Primrec.nat_rec₁ 1 ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂)).of_eq fun n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, mul_comm, ← ih]
  have h2 : PR ((fun n => 2 ^ n : ℕ → ℕ) : ℕ →. ℕ) := PR.all (Nat.Partrec.of_primrec (Primrec.nat_iff.1 h1))
  have h3 := Sg.ball' (Sg.ex ((h2.use ((SF.var 2).beta (SF.var 1)) (SF.var 0)).and
    (Sg.le' (SF.var 0) ((SF.var 2).beta ((SF.var 1).add SF.one))))) (SF.var 1)
  refine (RR_sg.and h3).congr fun ρ => and_congr Iff.rfl (forall_congr' fun i => imp_congr Iff.rfl ?_)
  simp only [cons_zero, cons_one, cons_two]
  constructor
  · intro h; exact ⟨_, Part.mem_some _, h⟩
  · rintro ⟨v, hv, h⟩
    have : v = 2 ^ Nat.beta (ρ 0) i := Part.mem_some_iff.1 hv
    exact this ▸ h

lemma RR_ex (n : ℕ) : ∃ y, RX n y := by
  have : ∀ N, ∃ w, ((N + 1) * (N + 1) ≤ w ∧ 2 ^ N ≤ w) ∧ ∀ c < n, Ad (dec c) N w := by
    intro N
    have h1 : ∀ᶠ w in atTop, ∀ c ∈ Finset.range n, Ad (dec c) N w :=
      (Filter.eventually_all_finset _).2 fun c _ => Ad_ev _ _
    obtain ⟨w, h2, h3⟩ := (((eventually_ge_atTop ((N + 1) * (N + 1))).and (eventually_ge_atTop (2 ^ N))).and h1).exists
    exact ⟨w, h2, fun c hc => h3 c (Finset.mem_range.2 hc)⟩
  choose nx h1 h2 using this
  let b : ℕ → ℕ := fun i => Nat.rec n (fun _ N => nx N) i
  have hb : ∀ i, b (i + 1) = nx (b i) := fun i => rfl
  let L := n + 2 + ∑ c ∈ Finset.range n, 2 * sz (dec c)
  have hL : ∀ c < n, n + 2 + 2 * sz (dec c) ≤ L := fun c hc =>
    Nat.add_le_add_left (Finset.single_le_sum (f := fun c => 2 * sz (dec c)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hc)) _
  have hL' : n + 2 ≤ L := Nat.le_add_right _ _
  obtain ⟨y, hy⟩ := beta_ex b (L + 1)
  have g : ∀ i < L, (Nat.beta y i + 1) * (Nat.beta y i + 1) ≤ Nat.beta y (i + 1) := fun i hi => by
    rw [hy i (by omega), hy (i + 1) (by omega), hb]; exact (h1 _).1
  refine ⟨y, ⟨by rw [hy 0 (by omega)]; exact le_refl n, fun i hi => ⟨g i (by omega), fun c hc r hr => ?_⟩⟩, fun i hi => by
    rw [hy i (by omega), hy (i + 1) (by omega), hb]; exact (h1 _).2⟩
  have a : ∀ i < L, Ad (dec c) (Nat.beta y i) (Nat.beta y (i + 1)) := fun i hi => by
    rw [hy i (by omega), hy (i + 1) (by omega), hb]; exact h2 _ c hc
  have := hL c hc
  have g1 := g i (by omega)
  rw [TT_sat _ L g _ a i r (by omega) hr, TT_sat _ L g _ a (i + 1) r (by omega) (by nlinarith)]

/-- the chains agree with themselves -/
def Ind (B : ℕ → ℕ → ℕ) : Prop := ∀ p i, ∀ᶠ n in (U : Filter ℕ), ∀ r < B i n,
  (TT (fun i => B i n) p i r ↔ TT (fun i => B i n) p (i + 1) r)

lemma ev_gt (k : ℕ) : ∀ᶠ n in (U : Filter ℕ), k < n :=
  (Nat.hyperfilter_le_atTop (eventually_gt_atTop k))

open Classical in
/-- least good chain -/
noncomputable def YY (n : ℕ) : ℕ := Nat.find (RR_ex n)
noncomputable def BB (i n : ℕ) : ℕ := Nat.beta (YY n) i
open Classical in
lemma YY_spec (n : ℕ) : RX n (YY n) := Nat.find_spec (RR_ex n)
open Classical in
lemma YY_le {n y : ℕ} (h : RX n y) : YY n ≤ y := Nat.find_min' (RR_ex n) h
lemma BB_good : Good BB := fun i => by
  filter_upwards [ev_gt i] with n hn
  exact ((YY_spec n).1.2 i hn).1
lemma BB_ind : Ind BB := fun p i => by
  obtain ⟨c, rfl⟩ := dec_surj p
  filter_upwards [ev_gt i, ev_gt c] with n hn hc
  exact ((YY_spec n).1.2 i hn).2 c hc
lemma BB_exp (i : ℕ) : ∀ᶠ n in (U : Filter ℕ), 2 ^ BB i n ≤ BB (i + 1) n := by
  filter_upwards [ev_gt i] with n hn
  exact (YY_spec n).2 i hn
lemma BB_le (i n : ℕ) : BB i n ≤ YY n := (Nat.mod_le _ _).trans (Nat.unpair_left_le _)
lemma id_bd : Bd BB (fun n => n) := ⟨1, by
  filter_upwards [BB_good 0] with n hn
  have : n ≤ BB 0 n := (YY_spec n).1.1
  nlinarith⟩
end OMA.X451072c2

namespace OMA.X451072c2
open Filter

lemma ev_iff {p q : ℕ → Prop} (h : ∀ᶠ n in (U : Filter ℕ), (p n ↔ q n)) :
    (∀ᶠ n in (U : Filter ℕ), p n) ↔ ∀ᶠ n in (U : Filter ℕ), q n := eventually_congr h

lemma ev_absurd {p : ℕ → Prop} (h1 : ∀ᶠ n in (U : Filter ℕ), p n) (h2 : ∀ᶠ n in (U : Filter ℕ), ¬ p n) : False :=
  (h1.and h2).exists.elim fun _ h => h.2 h.1

lemma Ind.iter {B} (h : Good B) (hI : Ind B) (p : Fm) {i j : ℕ} (hij : i ≤ j) :
    ∀ᶠ n in (U : Filter ℕ), ∀ r < B i n, (TT (fun i => B i n) p i r ↔ TT (fun i => B i n) p j r) := by
  induction hij with
  | refl => exact Eventually.of_forall fun n r _ => Iff.rfl
  | @step m hm ih =>
    filter_upwards [ih, hI p m, h.mono hm] with n h1 h2 h3 r hr
    exact (h1 r hr).trans (h2 r (hr.trans_le h3))

lemma rep_pair {B} {h : Good B} {ρ : ℕ → cut B h} {r : ℕ → ℕ} (hρ : ∀ v, Rep (ρ v) (fun n => gt (r n) v))
    {d : cut B h} {g} (hd : Rep d g) : ∀ v, Rep (cons d ρ v) (fun n => gt (Nat.pair (g n) (r n)) v) := by
  intro v
  have := Rep.cons hρ hd v
  have e : (fun n => gt (Nat.pair (g n) (r n)) v) = fun n => cons (g n) (fun v => gt (r n) v) v := by
    funext n; rw [gt_pair]
  rw [e]; exact this

theorem claim {B} (h : Good B) (hI : Ind B) (p : Fm) : ∀ (i : ℕ) (r : ℕ → ℕ), (∀ᶠ n in (U : Filter ℕ), r n < B i n) →
    ∀ ρ : ℕ → cut B h, (∀ v, Rep (ρ v) (fun n => gt (r n) v)) →
    (sat p ρ ↔ ∀ᶠ n in (U : Filter ℕ), TT (fun i => B i n) p i (r n)) := by
  induction p with
  | add a b c => intro i r _ ρ hρ; exact Ab.add a b c B h ρ _ hρ
  | mul a b c => intro i r _ ρ hρ; exact Ab.mul a b c B h ρ _ hρ
  | nand p q hp hq =>
    intro i r hr ρ hρ
    simp only [sat, TT]
    rw [hp i r hr ρ hρ, hq i r hr ρ hρ, ← eventually_and, ev_not]
  | all p hp =>
    intro i r hr ρ hρ
    constructor
    · intro hs
      by_contra hc
      rw [ev_not] at hc
      have : ∀ n, ∃ x, (¬ TT (fun i => B i n) (.all p) i (r n)) →
          x < B (i + 1) n ∧ ¬ TT (fun i => B i n) p (i + 2) (Nat.pair x (r n)) := by
        intro n
        by_cases hn : TT (fun i => B i n) (.all p) i (r n)
        · exact ⟨0, fun h => absurd hn h⟩
        · have h' := hn
          simp only [TT, not_forall] at h'
          obtain ⟨x, hx, hy⟩ := h'
          exact ⟨x, fun _ => ⟨hx, hy⟩⟩
      choose g hg using this
      have hb : ∀ᶠ n in (U : Filter ℕ), g n < B (i + 1) n := by
        filter_upwards [hc] with n hn; exact (hg n hn).1
      obtain ⟨d, hd⟩ := Rep.mk' (h := h) ⟨_, hb⟩
      have h3 := (hp (i + 2) (fun n => Nat.pair (g n) (r n)) (by
        filter_upwards [hb, hr, h i, h (i + 1)] with n a b c d
        exact (pair_lt a (show r n < B (i + 1) n by nlinarith)).trans_le d) _ (rep_pair hρ hd)).1 (hs d)
      exact ev_absurd h3 (by filter_upwards [hc] with n hn; exact (hg n hn).2)
    · intro ht d
      obtain ⟨g, hd⟩ := Rep.ex d
      obtain ⟨k, hk⟩ := hd.bd
      have hij : i ≤ max i k := le_max_left _ _
      have hkj : k ≤ max i k := le_max_right _ _
      generalize max i k = j at hij hkj
      have h1 : ∀ᶠ n in (U : Filter ℕ), g n < B (j + 1) n := by
        filter_upwards [hk, h.mono (hkj.trans (Nat.le_succ j))] with n a b; exact a.trans_le b
      refine (hp (j + 2) (fun n => Nat.pair (g n) (r n)) (by
        filter_upwards [h1, hr, h (j + 1), h.mono (hij.trans (Nat.le_succ j))] with n a b c d
        exact (pair_lt a (b.trans_le d)).trans_le c) _ (rep_pair hρ hd)).2 ?_
      filter_upwards [ht, h1, hI.iter h (.all p) hij, hr] with n a b c d
      exact (c _ d).1 a (g n) b

lemma sat_cong {D : Type} [Add D] [Mul D] (p : Fm) : ∃ K, ∀ ρ ρ' : ℕ → D, (∀ v < K, ρ v = ρ' v) →
    (sat p ρ ↔ sat p ρ') := by
  induction p with
  | add i j k =>
    refine ⟨i + j + k + 1, fun ρ ρ' h => ?_⟩
    simp only [sat]; rw [h i (by omega), h j (by omega), h k (by omega)]
  | mul i j k =>
    refine ⟨i + j + k + 1, fun ρ ρ' h => ?_⟩
    simp only [sat]; rw [h i (by omega), h j (by omega), h k (by omega)]
  | nand p q hp hq =>
    obtain ⟨K, hK⟩ := hp
    obtain ⟨L, hL⟩ := hq
    refine ⟨K + L, fun ρ ρ' h => ?_⟩
    simp only [sat]
    rw [hK ρ ρ' fun v hv => h v (by omega), hL ρ ρ' fun v hv => h v (by omega)]
  | all p hp =>
    obtain ⟨K, hK⟩ := hp
    refine ⟨K, fun ρ ρ' h => ?_⟩
    simp only [sat]
    refine forall_congr' fun d => hK _ _ fun v hv => ?_
    cases v with
    | zero => rfl
    | succ v => exact h v (by omega)

lemma env_code {B} (h : Good B) (K : ℕ) : ∀ ρ : ℕ → cut B h, ∃ (r : ℕ → ℕ) (i : ℕ) (ρ' : ℕ → cut B h),
    (∀ᶠ n in (U : Filter ℕ), r n < B i n) ∧ (∀ v, Rep (ρ' v) (fun n => gt (r n) v)) ∧ ∀ v < K, ρ v = ρ' v := by
  induction K with
  | zero =>
    intro ρ
    obtain ⟨i, hi⟩ := Bd.zero h
    refine ⟨fun _ => 0, i, fun _ => 0, hi, fun v => ?_, by simp⟩
    have : (fun _ : ℕ => gt 0 v) = (0 : ℕ → ℕ) := by funext n; exact Nat.le_zero.1 (gt_le 0 v)
    rw [this]; exact Rep.zero
  | succ K ih =>
    intro ρ
    obtain ⟨r, i, ρ', h1, h2, h3⟩ := ih (fun v => ρ (v + 1))
    obtain ⟨g, hg⟩ := Rep.ex (ρ 0)
    obtain ⟨j, hj⟩ := Bd.both h ⟨i, h1⟩ hg.bd
    refine ⟨fun n => Nat.pair (g n) (r n), j + 1, cons (ρ 0) ρ', ?_, rep_pair h2 hg, fun v hv => ?_⟩
    · filter_upwards [hj, h j] with n a b
      exact (pair_lt a.2 a.1).trans_le b
    · cases v with
      | zero => rfl
      | succ v => exact h3 v (by omega)

theorem indI {B} (h : Good B) (hI : Ind B) (p : Fm) (ρ : ℕ → cut B h) (h0 : sat p (cons 0 ρ))
    (hs : ∀ d, sat p (cons d ρ) → sat p (cons (d + 1) ρ)) : ∀ d, sat p (cons d ρ) := by
  obtain ⟨K, hK⟩ := sat_cong (D := cut B h) p
  obtain ⟨r, i, ρ', h1, h2, h3⟩ := env_code h K ρ
  have hc : ∀ d, (sat p (cons d ρ) ↔ sat p (cons d ρ')) := fun d => hK _ _ fun v hv => by
    cases v with
    | zero => rfl
    | succ v => exact h3 v (by omega)
  simp only [hc] at h0 hs ⊢
  by_contra hn
  push Not at hn
  obtain ⟨d, hd⟩ := hn
  obtain ⟨g, hg⟩ := Rep.ex d
  obtain ⟨j, hj⟩ := Bd.both h ⟨i, h1⟩ hg.bd
  have H : ∀ (e : cut B h) (s : ℕ → ℕ), Rep e s → (∀ᶠ n in (U : Filter ℕ), s n ≤ g n) →
      (sat p (cons e ρ') ↔ ∀ᶠ n in (U : Filter ℕ), TT (fun i => B i n) p (j + 1) (Nat.pair (s n) (r n))) := by
    intro e s he hle
    refine claim h hI p (j + 1) (fun n => Nat.pair (s n) (r n)) ?_ _ (rep_pair h2 he)
    filter_upwards [hj, h j, hle] with n a b c
    exact (pair_lt (c.trans_lt a.2) a.1).trans_le b
  rw [H d g hg (Eventually.of_forall fun n => le_rfl), ev_not] at hd
  let S : ℕ → Set ℕ := fun n => {x | ¬ TT (fun i => B i n) p (j + 1) (Nat.pair x (r n))}
  let c : ℕ → ℕ := fun n => sInf (S n)
  have hcS : ∀ᶠ n in (U : Filter ℕ), c n ∈ S n := by
    filter_upwards [hd] with n hn; exact Nat.sInf_mem ⟨g n, hn⟩
  have hcg : ∀ᶠ n in (U : Filter ℕ), c n ≤ g n := by
    filter_upwards [hd] with n hn; exact Nat.sInf_le hn
  obtain ⟨e, he⟩ := Rep.mk' (h := h) (hg.bd.le hcg)
  have hne : ¬ sat p (cons e ρ') := by
    rw [H e c he hcg, ev_not]; exact hcS
  by_cases hz : ∀ᶠ n in (U : Filter ℕ), c n = 0
  · have : e = 0 := (he.eq_iff Rep.zero).2 hz
    rw [this] at hne; exact hne h0
  · rw [ev_not] at hz
    have hle' : ∀ᶠ n in (U : Filter ℕ), c n - 1 ≤ g n := by filter_upwards [hcg] with n hn; omega
    obtain ⟨e', he'⟩ := Rep.mk' (h := h) (g := fun n => c n - 1) (hg.bd.le hle')
    have h5 : sat p (cons e' ρ') := by
      rw [H e' _ he' hle']
      filter_upwards [hz] with n hn
      have : c n - 1 ∉ S n := Nat.notMem_of_lt_sInf (show c n - 1 < c n by omega)
      simpa [S] using this
    have : e' + 1 = e := ((he'.add Rep.one).eq_iff he).2 (by
      filter_upwards [hz] with n hn
      simp only [Pi.add_apply, Pi.one_apply]; omega)
    exact hne (this ▸ hs e' h5)
end OMA.X451072c2

namespace OMA.X451072c2
open Filter
open OMA.S_mo_451072_c2

/-- the arithmetic structure on a semiring with an order relation -/
def str (D : Type) [CommSemiring D] [LT D] : Str :=
  ⟨D, 0, fun x => x + 1, fun x y => x + y, fun x y => x * y, fun x y => x < y⟩

section
variable {D : Type} [CommSemiring D] [LT D]
def ev (t : Tm) (ρ : ℕ → D) : D := t.eval (str D) ρ
def St (φ : Fml) (ρ : ℕ → D) : Prop := φ.Sat (str D) ρ
@[simp] lemma ev_zero (ρ : ℕ → D) : ev .zero ρ = 0 := rfl
@[simp] lemma ev_var (v : ℕ) (ρ : ℕ → D) : ev (.var v) ρ = ρ v := rfl
@[simp] lemma ev_succ (t : Tm) (ρ : ℕ → D) : ev (.succ t) ρ = ev t ρ + 1 := rfl
@[simp] lemma ev_add (s t : Tm) (ρ : ℕ → D) : ev (.add s t) ρ = ev s ρ + ev t ρ := rfl
@[simp] lemma ev_mul (s t : Tm) (ρ : ℕ → D) : ev (.mul s t) ρ = ev s ρ * ev t ρ := rfl
@[simp] lemma St_eq (s t : Tm) (ρ : ℕ → D) : St (.eq s t) ρ ↔ ev s ρ = ev t ρ := Iff.rfl
@[simp] lemma St_lt (s t : Tm) (ρ : ℕ → D) : St (.lt s t) ρ ↔ ev s ρ < ev t ρ := Iff.rfl
@[simp] lemma St_fls (ρ : ℕ → D) : St .fls ρ ↔ False := Iff.rfl
@[simp] lemma St_imp (φ ψ : Fml) (ρ : ℕ → D) : St (.imp φ ψ) ρ ↔ (St φ ρ → St ψ ρ) := Iff.rfl
@[simp] lemma St_all (v : ℕ) (φ : Fml) (ρ : ℕ → D) : St (.all v φ) ρ ↔ ∀ d : D, St φ (Function.update ρ v d) := Iff.rfl
@[simp] lemma St_neg (φ : Fml) (ρ : ℕ → D) : St φ.neg ρ ↔ ¬ St φ ρ := Iff.rfl
@[simp] lemma St_ex (v : ℕ) (φ : Fml) (ρ : ℕ → D) : St (.ex v φ) ρ ↔ ∃ d : D, St φ (Function.update ρ v d) := by
  simp [Fml.ex]
lemma evalSubst (t u : Tm) (v : ℕ) (ρ : ℕ → D) :
    ev (t.subst v u) ρ = ev t (Function.update ρ v (ev u ρ)) := by
  induction t with
  | zero => rfl
  | var w =>
    by_cases hw : w = v
    · simp [Tm.subst, hw]
    · simp [Tm.subst, hw]
  | succ t ih => simp only [Tm.subst, ev_succ, ih]
  | add s t h1 h2 => simp only [Tm.subst, ev_add, h1, h2]
  | mul s t h1 h2 => simp only [Tm.subst, ev_mul, h1, h2]

lemma satSubst (φ : Fml) (u : Tm) (v : ℕ)
    (hu : ∀ (ρ : ℕ → D) w d, w ≠ v → ev u (Function.update ρ w d) = ev u ρ) :
    ∀ ρ : ℕ → D, St (φ.subst v u) ρ ↔ St φ (Function.update ρ v (ev u ρ)) := by
  induction φ with
  | eq s t => intro ρ; simp only [Fml.subst, St_eq, evalSubst]
  | lt s t => intro ρ; simp only [Fml.subst, St_lt, evalSubst]
  | fls => intro ρ; rfl
  | imp φ ψ h1 h2 => intro ρ; simp only [Fml.subst, St_imp, h1, h2]
  | all w φ ih =>
    intro ρ
    by_cases hw : w = v
    · subst hw
      simp only [Fml.subst, if_true, St_all, Function.update_idem]
    · simp only [Fml.subst, hw, if_false, St_all, ih]
      refine forall_congr' fun d => ?_
      rw [hu ρ w d hw, Function.update_comm hw]
end

section
variable {B : ℕ → ℕ → ℕ} {h : Good B}

lemma cut_dbl (x : cut B h) : x + x = x ↔ x = 0 := by
  obtain ⟨g, hg⟩ := Rep.ex x
  rw [(hg.add hg).eq_iff hg, hg.eq_iff Rep.zero]
  exact ev_iff (Eventually.of_forall fun n => by simp)
lemma cut_one (x : cut B h) : (x * x = x ∧ ¬ x + x = x) ↔ x = 1 := by
  obtain ⟨g, hg⟩ := Rep.ex x
  rw [(hg.add hg).eq_iff hg, (hg.mul hg).eq_iff hg, hg.eq_iff Rep.one, ev_not, ← eventually_and]
  refine ev_iff (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply, Pi.mul_apply, Pi.one_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have : 0 < g n := by omega
    nlinarith
  · intro h; rw [h]; simp
lemma cut_ltt (i j : ℕ) (ρ : ℕ → cut B h) : sat (ltt i j) ρ ↔ ρ i < ρ j := by
  obtain ⟨f, hf⟩ := Rep.env ρ
  rw [ltt_cut hf, (hf i).lt_iff (hf j)]

lemma trT (t : Tm) : ∀ (σ : ℕ → ℕ) (k : ℕ), ∃ g : Fm, ∀ ρ : ℕ → cut B h,
    sat g ρ ↔ ev t (fun v => ρ (σ v)) = ρ k := by
  induction t with
  | zero =>
    intro σ k
    exact ⟨.add k k k, fun ρ => (cut_dbl (ρ k)).trans eq_comm⟩
  | var j =>
    intro σ k
    refine ⟨exx (an (.add 0 0 0) (.add 0 (σ j + 1) (k + 1))), fun ρ => ?_⟩
    simp only [sat_exx, sat_an, sat, cons_zero, cons_succ, cut_dbl]
    constructor
    · rintro ⟨d, rfl, h2⟩; rw [ev_var, ← h2, zero_add]
    · intro h2; exact ⟨0, rfl, by rw [zero_add]; exact h2⟩
  | succ t ih =>
    intro σ k
    obtain ⟨g, hg⟩ := ih (fun v => σ v + 2) 1
    refine ⟨exx (exx (an g (an (an (.mul 0 0 0) (no (.add 0 0 0))) (.add 1 0 (k + 2))))), fun ρ => ?_⟩
    simp only [sat_exx, sat_an, sat_no, hg, sat, cons_zero, cons_one, cons_succ, cut_one]
    constructor
    · rintro ⟨x, u, h1, rfl, h3⟩
      rw [ev_succ, h1]; exact h3
    · intro h2; exact ⟨_, _, rfl, rfl, h2⟩
  | add s t ihs iht =>
    intro σ k
    obtain ⟨g1, hg1⟩ := ihs (fun v => σ v + 2) 1
    obtain ⟨g2, hg2⟩ := iht (fun v => σ v + 2) 0
    refine ⟨exx (exx (an g1 (an g2 (.add 1 0 (k + 2))))), fun ρ => ?_⟩
    simp only [sat_exx, sat_an, hg1, hg2, sat, cons_zero, cons_one, cons_succ]
    constructor
    · rintro ⟨x, u, h1, h2, h3⟩
      rw [ev_add, h1, h2]; exact h3
    · intro h2; exact ⟨_, _, rfl, rfl, h2⟩
  | mul s t ihs iht =>
    intro σ k
    obtain ⟨g1, hg1⟩ := ihs (fun v => σ v + 2) 1
    obtain ⟨g2, hg2⟩ := iht (fun v => σ v + 2) 0
    refine ⟨exx (exx (an g1 (an g2 (.mul 1 0 (k + 2))))), fun ρ => ?_⟩
    simp only [sat_exx, sat_an, hg1, hg2, sat, cons_zero, cons_one, cons_succ]
    constructor
    · rintro ⟨x, u, h1, h2, h3⟩
      rw [ev_mul, h1, h2]; exact h3
    · intro h2; exact ⟨_, _, rfl, rfl, h2⟩

lemma trF (φ : Fml) : ∀ (σ : ℕ → ℕ), ∃ g : Fm, ∀ ρ : ℕ → cut B h,
    sat g ρ ↔ St φ (fun v => ρ (σ v)) := by
  induction φ with
  | eq s t =>
    intro σ
    obtain ⟨g1, hg1⟩ := trT (h := h) s (fun v => σ v + 1) 0
    obtain ⟨g2, hg2⟩ := trT (h := h) t (fun v => σ v + 1) 0
    refine ⟨exx (an g1 g2), fun ρ => ?_⟩
    simp only [sat_exx, sat_an, hg1, hg2, cons_zero, cons_succ]
    constructor
    · rintro ⟨x, h1, h2⟩; exact h1.trans h2.symm
    · intro h; exact ⟨_, h, rfl⟩
  | lt s t =>
    intro σ
    obtain ⟨g1, hg1⟩ := trT (h := h) s (fun v => σ v + 2) 1
    obtain ⟨g2, hg2⟩ := trT (h := h) t (fun v => σ v + 2) 0
    refine ⟨exx (exx (an g1 (an g2 (ltt 1 0)))), fun ρ => ?_⟩
    simp only [sat_exx, sat_an, hg1, hg2, cut_ltt, cons_zero, cons_one, cons_succ]
    constructor
    · rintro ⟨x, y, h1, h2, h3⟩
      rw [St_lt, h1, h2]; exact h3
    · intro h; exact ⟨_, _, rfl, rfl, h⟩
  | fls =>
    intro σ
    refine ⟨an (.add 0 0 0) (no (.add 0 0 0)), fun ρ => ?_⟩
    simp only [sat_an, sat_no]
    exact ⟨fun h => h.2 h.1, fun h => h.elim⟩
  | imp φ ψ hφ hψ =>
    intro σ
    obtain ⟨g1, hg1⟩ := hφ σ
    obtain ⟨g2, hg2⟩ := hψ σ
    refine ⟨.nand g1 (no g2), fun ρ => ?_⟩
    simp only [sat, sat_no, hg1, hg2, St_imp]
    tauto
  | all v φ hφ =>
    intro σ
    obtain ⟨g, hg⟩ := hφ (fun w => if w = v then 0 else σ w + 1)
    refine ⟨.all g, fun ρ => forall_congr' fun d => (hg _).trans ?_⟩
    have : (fun w => cons d ρ (if w = v then 0 else σ w + 1)) =
        Function.update (fun w => ρ (σ w)) v d := by
      funext w
      by_cases hw : w = v
      · simp [hw]
      · simp [hw]
    rw [this]; rfl
end

theorem cut_PA {B} (h : Good B) (hI : Ind B) (ψ : Fml) (hψ : PA ψ) : (str (cut B h)).Models ψ := by
  suffices key : ∀ ρ : ℕ → cut B h, St ψ ρ from key
  intro ρ
  cases hψ with
  | succ_ne_zero =>
    intro h1
    have h1 : (ρ 0 : cut B h) + 1 = 0 := h1
    obtain ⟨g, hg⟩ := Rep.ex (h := h) (ρ 0)
    rw [(hg.add Rep.one).eq_iff Rep.zero] at h1
    exact h1.exists.elim fun n hn => by simp at hn
  | succ_inj =>
    intro h1
    have h1 : (ρ 0 : cut B h) + 1 = (ρ 1 : cut B h) + 1 := h1
    show (ρ 0 : cut B h) = (ρ 1 : cut B h)
    obtain ⟨g, hg⟩ := Rep.ex (h := h) (ρ 0)
    obtain ⟨k, hk⟩ := Rep.ex (h := h) (ρ 1)
    rw [(hg.add Rep.one).eq_iff (hk.add Rep.one)] at h1
    rw [hg.eq_iff hk]
    filter_upwards [h1] with n hn
    simpa using hn
  | add_zero => exact add_zero (ρ 0 : cut B h)
  | add_succ => exact (add_assoc (ρ 0 : cut B h) (ρ 1 : cut B h) 1).symm
  | mul_zero => exact mul_zero (ρ 0 : cut B h)
  | mul_succ => exact mul_add_one (ρ 0 : cut B h) (ρ 1 : cut B h)
  | lt_elim =>
    intro h1
    have h1 : (ρ 0 : cut B h) < (ρ 1 : cut B h) := h1
    obtain ⟨g, hg⟩ := Rep.ex (h := h) (ρ 0)
    obtain ⟨k, hk⟩ := Rep.ex (h := h) (ρ 1)
    rw [hg.lt_iff hk] at h1
    obtain ⟨d, hd⟩ := Rep.mk' (h := h) (g := fun n => k n - g n - 1)
      (hk.bd.le (Eventually.of_forall fun n => by omega))
    intro h2
    refine h2 d ?_
    show (ρ 0 : cut B h) + (d + 1) = (ρ 1 : cut B h)
    rw [(hg.add (hd.add Rep.one)).eq_iff hk]
    filter_upwards [h1] with n hn
    simp only [Pi.add_apply, Pi.one_apply]; omega
  | lt_intro =>
    intro h1
    show (ρ 0 : cut B h) < (ρ 1 : cut B h)
    by_contra h3
    refine h1 fun (d : cut B h) h2 => h3 ?_
    have h2 : (ρ 0 : cut B h) + (d + 1) = (ρ 1 : cut B h) := h2
    obtain ⟨g, hg⟩ := Rep.ex (h := h) (ρ 0)
    obtain ⟨k, hk⟩ := Rep.ex (h := h) (ρ 1)
    obtain ⟨f, hf⟩ := Rep.ex (h := h) d
    rw [(hg.add (hf.add Rep.one)).eq_iff hk] at h2
    rw [hg.lt_iff hk]
    filter_upwards [h2] with n hn
    simp only [Pi.add_apply, Pi.one_apply] at hn; omega
  | induction φ v =>
    intro h0 hs
    have h0 : St (φ.subst v .zero) ρ := h0
    have hs : ∀ d : cut B h, St φ (Function.update ρ v d) →
      St (φ.subst v (.succ (.var v))) (Function.update ρ v d) := hs
    rw [satSubst φ .zero v (fun _ _ _ _ => rfl)] at h0
    obtain ⟨g, hg⟩ := trF (h := h) φ (fun w => if w = v then 0 else w + 1)
    have H : ∀ d : cut B h, (sat g (cons d ρ) ↔ St φ (Function.update ρ v d)) := by
      intro d
      rw [hg]
      have : (fun w => cons (D := cut B h) d ρ (if w = v then 0 else w + 1)) = Function.update ρ v d := by
        funext w
        by_cases hw : w = v
        · simp [hw]
        · simp [hw]
      rw [this]
    intro d
    refine (H d).1 (indI h hI g ρ ((H 0).2 h0) (fun d hd => (H (d + 1)).2 ?_) d)
    have h1 := hs d ((H d).1 hd)
    rw [satSubst φ (.succ (.var v)) v (fun ρ w d hw => by simp [Function.update_of_ne hw.symm])] at h1
    simp only [Function.update_idem, ev_succ, ev_var, Function.update_self] at h1
    exact h1
end OMA.X451072c2

namespace OMA.Y451072c2
open Filter

/-! Part A. Numbers. -/

lemma two_pow_ne (a : ℕ) : 2 ^ a ≠ 0 := (Nat.two_pow_pos a).ne'

lemma sum_uniq (E F : Finset ℕ) (h : ∑ e ∈ E, 2 ^ e = ∑ e ∈ F, 2 ^ e) : E = F :=
  Finset.geomSum_injective (le_refl 2) h

lemma code_inj {K : ℕ} (C : Finset ℕ) (hC : ∀ c ∈ C, c < K) (w w' : ℕ → ℕ)
    (h : ∑ c ∈ C, 2 ^ (c + K * w c) = ∑ c ∈ C, 2 ^ (c + K * w' c)) : ∀ c ∈ C, w c = w' c := by
  have key : ∀ (u v : ℕ → ℕ), ∀ c ∈ C, ∀ d ∈ C, c + K * u c = d + K * v d → c = d ∧ u c = v d := by
    intro u v c hc d hd e
    have h1 := hC c hc
    have h2 := hC d hd
    have h3 : c = d := by
      have := congrArg (· % K) e
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using this
    subst h3
    refine ⟨rfl, ?_⟩
    have : K * u c = K * v c := by omega
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have im : ∀ u : ℕ → ℕ, ∑ c ∈ C, 2 ^ (c + K * u c) = ∑ e ∈ C.image (fun c => c + K * u c), 2 ^ e := by
    intro u
    rw [Finset.sum_image]
    intro c hc d hd e
    exact (key u u c hc d hd e).1
  rw [im, im] at h
  have h1 := sum_uniq _ _ h
  intro c hc
  have h2 : c + K * w c ∈ C.image (fun c => c + K * w' c) := by
    rw [← h1]; exact Finset.mem_image_of_mem _ hc
  obtain ⟨d, hd, e⟩ := Finset.mem_image.1 h2
  obtain ⟨h3, h4⟩ := key w w' c hc d hd e.symm
  rw [h4, ← h3]

lemma pow_char (m : ℕ) : (m ≠ 0 ∧ ¬ ∃ a b, a * b = m ∧ (a ≠ 1 ∧ ¬ ∃ c d, c * d = a ∧ c = 2 ∧ True) ∧ True) ↔
    ∃ k, m = 2 ^ k := by
  constructor
  · rintro ⟨h0, h⟩
    rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd m with ⟨k, hk⟩ | ⟨p, hp, ⟨b, hb⟩, ho⟩
    · exact ⟨k, hk⟩
    · refine absurd ⟨p, b, hb.symm, ⟨hp.ne_one, ?_⟩, trivial⟩ h
      rintro ⟨c, d, h1, rfl, -⟩
      rcases ho with ⟨e, he⟩
      omega
  · rintro ⟨k, rfl⟩
    refine ⟨two_pow_ne k, ?_⟩
    rintro ⟨a, b, h1, ⟨h2, h3⟩, -⟩
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro b h1)
    cases j with
    | zero => exact h2 rfl
    | succ j => exact h3 ⟨2, 2 ^ j, by ring, rfl, trivial⟩

lemma powK_char (K m : ℕ) :
    ((∃ k, m = 2 ^ k) ∧ ∃ k, k + 1 = m ∧ ∃ a b, a * b = k ∧ a = 2 ^ K - 1 ∧ True) ↔ ∃ v, m = 2 ^ (K * v) := by
  constructor
  · rintro ⟨⟨k, rfl⟩, s, hs, a, b, hab, rfl, -⟩
    have h1 : 2 ^ K - 1 ∣ 2 ^ k - 1 := ⟨b, by rw [hab]; omega⟩
    have h2 := Nat.pow_sub_one_gcd_pow_sub_one 2 K k
    rw [Nat.gcd_eq_left h1] at h2
    have h3 : 2 ^ K = 2 ^ (K.gcd k) := by
      have := Nat.two_pow_pos K
      have := Nat.two_pow_pos (K.gcd k)
      omega
    have h4 := Nat.pow_right_injective (le_refl 2) h3
    obtain ⟨v, hv⟩ := Nat.gcd_eq_left_iff_dvd.1 h4.symm
    exact ⟨v, by rw [← hv]⟩
  · rintro ⟨v, rfl⟩
    refine ⟨⟨_, rfl⟩, 2 ^ (K * v) - 1, ?_, ?_⟩
    · have := Nat.two_pow_pos (K * v); omega
    · obtain ⟨b, hb⟩ : 2 ^ K - 1 ∣ 2 ^ (K * v) - 1 := by
        rw [pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (2 ^ K) 1 v
      exact ⟨_, b, hb.symm, rfl, trivial⟩

lemma card3 {a b e f : ℕ} (hab : a ≠ b) : (2 * 2 ^ a + 1) * (2 * 2 ^ b + 1) ≠ 2 ^ e + 2 ^ f + 1 := by
  intro h
  have h1 : 2 ^ (a + b + 2) + 2 ^ (a + 1) + 2 ^ (b + 1) = 2 ^ e + 2 ^ f := by
    have : (2 * 2 ^ a + 1) * (2 * 2 ^ b + 1) = 2 ^ (a + b + 2) + 2 ^ (a + 1) + 2 ^ (b + 1) + 1 := by ring
    omega
  have h2 : ∑ x ∈ ({a + b + 2, a + 1, b + 1} : Finset ℕ), 2 ^ x = 2 ^ e + 2 ^ f := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega), Finset.sum_singleton, ← h1]; ring
  have hc : ({a + b + 2, a + 1, b + 1} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_singleton]
  by_cases hef : e = f
  · have h3 : ∑ x ∈ ({e + 1} : Finset ℕ), 2 ^ x = 2 ^ e + 2 ^ f := by
      rw [Finset.sum_singleton, hef]; ring
    rw [sum_uniq _ _ (h2.trans h3.symm)] at hc
    simp at hc
  · have h3 : ∑ x ∈ ({e, f} : Finset ℕ), 2 ^ x = 2 ^ e + 2 ^ f := by
      rw [Finset.sum_insert (by simpa using hef), Finset.sum_singleton]
    rw [sum_uniq _ _ (h2.trans h3.symm)] at hc
    have := Finset.card_le_two (a := e) (b := f)
    omega

lemma ww_char (w : ℕ) : ((∃ a b, a * b = w * 4 + 1 ∧
      (∃ k, k + 1 = a ∧ ∃ c d, c * d = k ∧ c = 2 ∧ ∃ j, d = 2 ^ j) ∧
      (∃ k, k + 1 = b ∧ ∃ c d, c * d = k ∧ c = 2 ∧ ∃ j, d = 2 ^ j)) ∧
      ∃ k, k + 1 = w * 4 + 1 ∧ ∃ c d, c + d = k ∧ (∃ j, c = 2 ^ j) ∧ ∃ j, d = 2 ^ j) ↔
    ∃ a, w = 2 ^ a * (2 ^ a + 1) := by
  constructor
  · rintro ⟨⟨a, b, h1, ⟨_, rfl, _, _, rfl, rfl, i, rfl⟩, ⟨_, rfl, _, _, rfl, rfl, j, rfl⟩⟩, ⟨k, h2, _, _, rfl, ⟨e, rfl⟩,
      ⟨f, rfl⟩⟩⟩
    have hij : i = j := by
      by_contra hne
      exact card3 (e := e) (f := f) hne (by rw [h1, ← h2])
    subst hij
    refine ⟨i, ?_⟩
    have : (2 * 2 ^ i + 1) * (2 * 2 ^ i + 1) = 2 ^ i * (2 ^ i + 1) * 4 + 1 := by ring
    omega
  · rintro ⟨a, rfl⟩
    refine ⟨⟨2 * 2 ^ a + 1, 2 * 2 ^ a + 1, by ring, ⟨_, rfl, _, _, rfl, rfl, a, rfl⟩, ⟨_, rfl, _, _, rfl, rfl, a, rfl⟩⟩,
      ⟨_, rfl, 2 ^ (2 * a + 2), 2 ^ (a + 2), by ring, ⟨_, rfl⟩, ⟨_, rfl⟩⟩⟩

lemma two_part {x y s t : ℕ} (hs : ¬ 2 ∣ s) (ht : ¬ 2 ∣ t) (h : 2 ^ x * s = 2 ^ y * t) : x = y ∧ s = t := by
  wlog hxy : x ≤ y generalizing x y s t
  · have := this ht hs h.symm (by omega)
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  rw [pow_add, mul_assoc] at h
  have h1 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos x) h
  cases d with
  | zero => simpa using h1
  | succ d => exact absurd ⟨2 ^ d * t, by rw [h1]; ring⟩ hs

lemma ord_dvd {a n : ℕ} (ha : 0 < a) (h : 2 ^ a + 1 ∣ 2 ^ n + 1) : ∃ q, n = a * (2 * q + 1) := by
  obtain ⟨ρ, hρ, s, hs⟩ : ∃ ρ < a, ∃ s, n = a * s + ρ := ⟨n % a, Nat.mod_lt _ ha, n / a, (Nat.div_add_mod n a).symm⟩
  have h1 : ((2 ^ a + 1 : ℕ) : ℤ) ∣ ((2 ^ n + 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 h
  push_cast at h1
  have h2 : (2 : ℤ) ^ a ≡ -1 [ZMOD (2 ^ a + 1)] := by
    rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
  have h3 : (2 : ℤ) ^ n ≡ (-1) ^ s * 2 ^ ρ [ZMOD (2 ^ a + 1)] := by
    rw [hs, pow_add, pow_mul]; exact (h2.pow s).mul_right _
  have hlt : (2 : ℤ) ^ ρ < 2 ^ a := pow_lt_pow_right₀ (by norm_num) hρ
  have hpos : (1 : ℤ) ≤ 2 ^ ρ := one_le_pow₀ (by norm_num)
  have h4 : ((2 : ℤ) ^ a + 1) ∣ (-1) ^ s * 2 ^ ρ + 1 := by
    have h5 := (h3.add_right 1).symm
    have := (Int.modEq_zero_iff_dvd.2 h1)
    exact Int.modEq_zero_iff_dvd.1 (h5.trans this)
  rcases Nat.even_or_odd' s with ⟨q, hq | hq⟩
  · exfalso
    rw [hq, pow_mul] at h4
    norm_num at h4
    have := Int.le_of_dvd (by omega) h4
    omega
  · rw [hq, pow_succ, pow_mul] at h4
    norm_num at h4
    have h5 : ((2 : ℤ) ^ a + 1) ∣ 2 ^ ρ - 1 := by
      have := (dvd_neg (a := (2 : ℤ) ^ a + 1)).2 h4
      have e : -(-(2 : ℤ) ^ ρ + 1) = 2 ^ ρ - 1 := by ring
      rwa [e] at this
    have h6 : (2 : ℤ) ^ ρ - 1 = 0 := by
      by_contra hne
      have := Int.le_of_dvd (by omega) h5
      omega
    have h7 : ρ = 0 := by
      by_contra hne
      have : (2 : ℤ) ^ 1 ≤ 2 ^ ρ := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    exact ⟨q, by rw [hs, h7, hq]; rfl⟩

lemma dv_char {h p r : ℕ} (hh : 2 ≤ h) :
    (∃ a b, a * b = 2 ^ (0 + 2 * h * r) + 2 ^ (h + 2 * h * p) ∧ (∃ i, a = 2 ^ i * (2 ^ i + 1)) ∧
      ¬ ∃ c d, c * d = b ∧ c = 2 ∧ True) ↔ ((2 * p + 1) ∣ r ∧ r ≠ 0) := by
  have e1 : h + 2 * h * p = h * (2 * p + 1) := by ring
  have e2 : 0 + 2 * h * r = h * (2 * r) := by ring
  rw [e1, e2]
  have hpos : 0 < h := by omega
  constructor
  · rintro ⟨_, t, hy, ⟨a, rfl⟩, ht⟩
    have ht : ¬ 2 ∣ t := fun ⟨d, hd⟩ => ht ⟨2, d, hd.symm, rfl, trivial⟩
    have hne : h * (2 * r) ≠ h * (2 * p + 1) := fun e => by
      have := Nat.eq_of_mul_eq_mul_left hpos e; omega
    have odd1 : ∀ n, 0 < n → ¬ 2 ∣ 2 ^ n + 1 := fun n hn hd => by
      have : 2 ∣ 2 ^ n := dvd_pow_self 2 hn.ne'
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exfalso
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hlt
      have hy : 2 ^ a * ((2 ^ a + 1) * t) = 2 ^ (h * (2 * r)) * (2 ^ (n + 1) + 1) := by
        rw [← mul_assoc, hy, hn]; ring
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have h3 : 2 ^ 1 * t = 2 ^ (h * (2 * r)) * (2 ^ (n + 1) + 1) := by rw [← hy]; ring
        have h4 := (two_part ht (odd1 _ (by omega)) h3).1
        rcases Nat.eq_zero_or_pos r with rfl | hr
        · simp at h4
        · have : 2 * 2 ≤ h * (2 * r) := Nat.mul_le_mul hh (by omega)
          omega
      · have h4 := two_part (Nat.prime_two.not_dvd_mul (odd1 a ha) ht) (odd1 _ (by omega)) hy
        obtain ⟨q, hq⟩ := ord_dvd ha (Dvd.intro t h4.2)
        have h5 : h * (2 * p + 1) = h * (2 * (r * (2 * q + 2))) := by
          rw [hn, add_assoc, hq, ← h4.1, h4.1]; ring
        have := Nat.eq_of_mul_eq_mul_left hpos h5
        omega
    · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hlt
      have hy : 2 ^ a * ((2 ^ a + 1) * t) = 2 ^ (h * (2 * p + 1)) * (2 ^ (n + 1) + 1) := by
        rw [← mul_assoc, hy, hn]; ring
      have hr : r ≠ 0 := by rintro rfl; simp at hlt
      refine ⟨?_, hr⟩
      have hp : 2 ≤ h * (2 * p + 1) := by nlinarith
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · have h3 : 2 ^ 1 * t = 2 ^ (h * (2 * p + 1)) * (2 ^ (n + 1) + 1) := by rw [← hy]; ring
        have h4 := (two_part ht (odd1 _ (by omega)) h3).1
        omega
      · have h4 := two_part (Nat.prime_two.not_dvd_mul (odd1 a ha) ht) (odd1 _ (by omega)) hy
        obtain ⟨q, hq⟩ := ord_dvd ha (Dvd.intro t h4.2)
        have h5 : h * (2 * r) = h * (2 * ((2 * p + 1) * (q + 1))) := by
          rw [hn, add_assoc, hq, h4.1]; ring
        have := Nat.eq_of_mul_eq_mul_left hpos h5
        exact ⟨q + 1, by omega⟩
  · rintro ⟨⟨q, rfl⟩, h0⟩
    obtain ⟨s, rfl⟩ : ∃ s, q = s + 1 := Nat.exists_eq_succ_of_ne_zero (by rintro rfl; simp at h0)
    have ha : 0 < h * (2 * p + 1) := Nat.mul_pos hpos (by omega)
    have h1 : 2 ^ (h * (2 * p + 1)) + 1 ∣ (2 ^ (h * (2 * p + 1))) ^ (2 * s + 1) + 1 ^ (2 * s + 1) :=
      Odd.nat_add_dvd_pow_add_pow _ _ ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := h1
    refine ⟨_, t, ?_, ⟨h * (2 * p + 1), rfl⟩, ?_⟩
    · rw [mul_assoc, ← ht, one_pow, ← pow_mul, mul_add, ← pow_add, mul_one]
      congr 2; ring
    · rintro ⟨_, d, rfl, rfl, -⟩
      have h2 : 2 ∣ (2 ^ (h * (2 * p + 1))) ^ (2 * s + 1) + 1 := by
        rw [one_pow] at ht; rw [ht]; exact ⟨(2 ^ (h * (2 * p + 1)) + 1) * d, by ring⟩
      have h3 : 2 ∣ (2 ^ (h * (2 * p + 1))) ^ (2 * s + 1) := by
        rw [← pow_mul]; exact dvd_pow_self 2 (Nat.mul_pos ha (by omega)).ne'
      omega

lemma mul_key {a b e q q' : ℕ} (hba : b ≤ a) (h1 : (a + a + 1) * q = e + e + b)
    (h2 : (a + a + (a + a) + 1) * q' = e + e + (e + e) + b) : a * b ≤ e := by
  by_contra hlt
  push Not at hlt
  have h3 : q < b := by nlinarith
  have h4 : (4 * a + 1) * q + q = (4 * a + 1) * q' + b := by nlinarith
  have h5 : q' < q := by
    by_contra hc
    push Not at hc
    have := Nat.mul_le_mul_left (4 * a + 1) hc
    omega
  have := Nat.mul_le_mul_left (4 * a + 1) (show q' + 1 ≤ q from h5)
  nlinarith
end OMA.Y451072c2

namespace OMA.Y451072c2
open Filter

/-! Part B. Number structures given by germs, and tree shaped properties of one number. -/

/-- `D` is made of germs along `V` of functions in the class `Bo`; `R d g` says that `g` represents `d`. -/
structure Tra (D : Type) [CommSemiring D] (V : Ultrafilter ℕ) (R : D → (ℕ → ℕ) → Prop)
    (Bo : (ℕ → ℕ) → Prop) : Prop where
  ex : ∀ d, ∃ g, R d g
  bd : ∀ {d g}, R d g → Bo g
  mk1 : ∀ {g}, Bo g → ∃ d, R d g
  eq : ∀ {d e f g}, R d f → R e g → (d = e ↔ ∀ᶠ n in (V : Filter ℕ), f n = g n)
  add : ∀ {d e f g}, R d f → R e g → R (d + e) (fun n => f n + g n)
  mul : ∀ {d e f g}, R d f → R e g → R (d * e) (fun n => f n * g n)
  zero : R 0 (fun _ => 0)
  one : R 1 (fun _ => 1)
  cong : ∀ {d f g}, R d f → (∀ᶠ n in (V : Filter ℕ), f n = g n) → R d g
  le : ∀ {f g}, Bo g → (∀ᶠ n in (V : Filter ℕ), f n ≤ g n) → Bo f
  exp : ∀ {f}, Bo f → Bo (fun n => 2 ^ f n)

/-- tree shaped properties of one number -/
inductive TP : Type
  | zr | su (A : TP) | up (A : TP) | ad (A B : TP) | mu (A B : TP) | sb (A B : TP) | dv (A B : TP) | nd (A B : TP)

def sem {D : Type} [CommSemiring D] : TP → D → Prop
  | .zr, x => x = 0
  | .su A, x => ∃ y, y + 1 = x ∧ sem A y
  | .up A, x => ∃ y, x + 1 = y ∧ sem A y
  | .ad A B, x => ∃ y z, y + z = x ∧ sem A y ∧ sem B z
  | .mu A B, x => ∃ y z, y * z = x ∧ sem A y ∧ sem B z
  | .sb A B, x => ∃ y z, x + y = z ∧ sem A y ∧ sem B z
  | .dv A B, x => ∃ y z, x * y = z ∧ sem A y ∧ sem B z
  | .nd A B, x => ¬ (sem A x ∧ sem B x)

def nt (A : TP) : TP := .nd A A
def an (A B : TP) : TP := nt (.nd A B)
def tt : TP := .nd .zr (nt .zr)
def cst : ℕ → TP
  | 0 => .zr
  | c + 1 => .su (cst c)
def upn : ℕ → TP → TP
  | 0, A => A
  | c + 1, A => .up (upn c A)
def sun : ℕ → TP → TP
  | 0, A => A
  | c + 1, A => .su (sun c A)

section
variable {D : Type} [CommSemiring D]
@[simp] lemma sem_nt (A : TP) (x : D) : sem (nt A) x ↔ ¬ sem A x := by simp [nt, sem]
@[simp] lemma sem_an (A B : TP) (x : D) : sem (an A B) x ↔ sem A x ∧ sem B x := by
  simp only [an, sem_nt, sem]; tauto
@[simp] lemma sem_tt (x : D) : sem tt x ↔ True := by simp [tt, sem]
lemma sem_cst (c : ℕ) : ∀ x : D, sem (cst c) x ↔ x = (c : D) := by
  induction c with
  | zero => intro x; simp [cst, sem]
  | succ c ih => intro x; simp only [cst, sem, ih, Nat.cast_succ]; constructor
                 · rintro ⟨y, rfl, rfl⟩; rfl
                 · rintro rfl; exact ⟨_, rfl, rfl⟩
end

section
variable {D : Type} [CommSemiring D] {V : Ultrafilter ℕ} {R : D → (ℕ → ℕ) → Prop} {Bo : (ℕ → ℕ) → Prop}

lemma Tra.nat (t : Tra D V R Bo) (c : ℕ) : R (c : D) (fun _ => c) := by
  induction c with
  | zero => simpa using t.zero
  | succ c ih => simpa using t.add ih t.one
lemma Tra.badd (t : Tra D V R Bo) {f g : ℕ → ℕ} (hf : Bo f) (hg : Bo g) : Bo (fun n => f n + g n) := by
  obtain ⟨d, hd⟩ := t.mk1 hf
  obtain ⟨e, he⟩ := t.mk1 hg
  exact t.bd (t.add hd he)
lemma Tra.bmul (t : Tra D V R Bo) {f g : ℕ → ℕ} (hf : Bo f) (hg : Bo g) : Bo (fun n => f n * g n) := by
  obtain ⟨d, hd⟩ := t.mk1 hf
  obtain ⟨e, he⟩ := t.mk1 hg
  exact t.bd (t.mul hd he)
lemma Tra.bcst (t : Tra D V R Bo) (c : ℕ) : Bo (fun _ => c) := t.bd (t.nat c)
lemma Tra.bcode (t : Tra D V R Bo) (K c : ℕ) {f : ℕ → ℕ} (hf : Bo f) : Bo (fun n => 2 ^ (c + K * f n)) :=
  t.exp (t.badd (t.bcst c) (t.bmul (t.bcst K) hf))
lemma Tra.bsum (t : Tra D V R Bo) (K : ℕ) (C : Finset ℕ) (w : ℕ → ℕ → ℕ) (hw : ∀ c, Bo (fun n => w n c)) :
    Bo (fun n => ∑ c ∈ C, 2 ^ (c + K * w n c)) := by
  induction C using Finset.induction_on with
  | empty => simpa using t.bcst 0
  | insert a C ha ih =>
    simp only [Finset.sum_insert ha]
    exact t.badd (t.bcode K a (hw a)) ih

lemma Tra.ev_not (_ : Tra D V R Bo) {p : ℕ → Prop} :
    (¬ ∀ᶠ n in (V : Filter ℕ), p n) ↔ ∀ᶠ n in (V : Filter ℕ), ¬ p n := Ultrafilter.eventually_not.symm

lemma Tra.ex1 (t : Tra D V R Bo) {Q : D → Prop} {P : ℕ → ℕ → Prop} {H : ℕ → ℕ} (hH : Bo H)
    (hQ : ∀ y f, R y f → (Q y ↔ ∀ᶠ n in (V : Filter ℕ), P n (f n)))
    (hb : ∀ᶠ n in (V : Filter ℕ), (∃ a, P n a) → ∃ a ≤ H n, P n a) :
    (∃ y, Q y) ↔ ∀ᶠ n in (V : Filter ℕ), ∃ a, P n a := by
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨f, hf⟩ := t.ex y
    filter_upwards [(hQ y f hf).1 h] with n hn; exact ⟨_, hn⟩
  · intro h
    have : ∀ n, ∃ a, (∃ a ≤ H n, P n a) → a ≤ H n ∧ P n a := by
      intro n
      by_cases hn : ∃ a ≤ H n, P n a
      · obtain ⟨a, ha⟩ := hn; exact ⟨a, fun _ => ha⟩
      · exact ⟨0, fun h => absurd h hn⟩
    choose a ha using this
    have K : ∀ᶠ n in (V : Filter ℕ), a n ≤ H n ∧ P n (a n) := by
      filter_upwards [h, hb] with n h1 h2; exact ha n (h2 h1)
    obtain ⟨y, hy⟩ := t.mk1 (t.le hH (K.mono fun n h => h.1))
    exact ⟨y, (hQ y a hy).2 (K.mono fun n h => h.2)⟩

lemma Tra.ex2 (t : Tra D V R Bo) {Q : D → D → Prop} {P : ℕ → ℕ → ℕ → Prop} {H : ℕ → ℕ} (hH : Bo H)
    (hQ : ∀ y z f g, R y f → R z g → (Q y z ↔ ∀ᶠ n in (V : Filter ℕ), P n (f n) (g n)))
    (hb : ∀ᶠ n in (V : Filter ℕ), (∃ a b, P n a b) → ∃ a b, a ≤ H n ∧ b ≤ H n ∧ P n a b) :
    (∃ y z, Q y z) ↔ ∀ᶠ n in (V : Filter ℕ), ∃ a b, P n a b := by
  constructor
  · rintro ⟨y, z, h⟩
    obtain ⟨f, hf⟩ := t.ex y
    obtain ⟨g, hg⟩ := t.ex z
    filter_upwards [(hQ y z f g hf hg).1 h] with n hn; exact ⟨_, _, hn⟩
  · intro h
    have : ∀ n, ∃ a b, (∃ a b, a ≤ H n ∧ b ≤ H n ∧ P n a b) → a ≤ H n ∧ b ≤ H n ∧ P n a b := by
      intro n
      by_cases hn : ∃ a b, a ≤ H n ∧ b ≤ H n ∧ P n a b
      · obtain ⟨a, b, ha⟩ := hn; exact ⟨a, b, fun _ => ha⟩
      · exact ⟨0, 0, fun h => absurd h hn⟩
    choose a b ha using this
    have K : ∀ᶠ n in (V : Filter ℕ), a n ≤ H n ∧ b n ≤ H n ∧ P n (a n) (b n) := by
      filter_upwards [h, hb] with n h1 h2; exact ha n (h2 h1)
    obtain ⟨y, hy⟩ := t.mk1 (t.le hH (K.mono fun n h => h.1))
    obtain ⟨z, hz⟩ := t.mk1 (t.le hH (K.mono fun n h => h.2.1))
    exact ⟨y, z, (hQ y z a b hy hz).2 (K.mono fun n h => h.2.2)⟩

/-- the property `A` of germs is the germ of the property `S` of natural numbers -/
def Abs (V : Ultrafilter ℕ) (R : D → (ℕ → ℕ) → Prop) (A : TP) (S : ℕ → Prop) : Prop :=
  ∀ x g, R x g → (sem A x ↔ ∀ᶠ n in (V : Filter ℕ), S (g n))

lemma Abs.congr {A : TP} {S S' : ℕ → Prop} (h : Abs V R A S) (e : ∀ m, S m ↔ S' m) : Abs V R A S' := by
  have : S = S' := funext fun m => propext (e m)
  exact this ▸ h
lemma Abs.zr (t : Tra D V R Bo) : Abs V R .zr (fun m => m = 0) := fun _ _ hx => t.eq hx t.zero
lemma Abs.tt (_ : Tra D V R Bo) : Abs V R tt (fun _ => True) := fun x g _ => by simp
lemma Abs.nd (t : Tra D V R Bo) {A B S T} (hA : Abs V R A S) (hB : Abs V R B T) :
    Abs V R (.nd A B) (fun m => ¬ (S m ∧ T m)) := fun x g hx => by
  simp only [sem]; rw [hA x g hx, hB x g hx, ← eventually_and, t.ev_not]
lemma Abs.nt (t : Tra D V R Bo) {A S} (hA : Abs V R A S) : Abs V R (nt A) (fun m => ¬ S m) :=
  (hA.nd t hA).congr fun m => by rw [and_self_iff]
lemma Abs.an (t : Tra D V R Bo) {A B S T} (hA : Abs V R A S) (hB : Abs V R B T) :
    Abs V R (an A B) (fun m => S m ∧ T m) := ((hA.nd t hB).nt t).congr fun m => by rw [not_not]
lemma Abs.cst (t : Tra D V R Bo) (c : ℕ) : Abs V R (cst c) (fun m => m = c) := fun x g hx => by
  rw [sem_cst]; exact t.eq hx (t.nat c)
lemma Abs.su (t : Tra D V R Bo) {A S} (hA : Abs V R A S) : Abs V R (.su A) (fun m => ∃ k, k + 1 = m ∧ S k) :=
  fun x g hx => by
    refine t.ex1 (P := fun n k => k + 1 = g n ∧ S k) (t.bd hx) (fun y f hy => ?_) (Eventually.of_forall fun n => ?_)
    · rw [eventually_and, ← hA y f hy]; exact and_congr (t.eq (t.add hy t.one) hx) Iff.rfl
    · rintro ⟨a, ha, h⟩; exact ⟨a, by omega, ha, h⟩
lemma Abs.up (t : Tra D V R Bo) {A S} (hA : Abs V R A S) : Abs V R (.up A) (fun m => S (m + 1)) :=
  fun x g hx => by
    have : sem (.up A) x ↔ sem A (x + 1) := by simp [sem]
    rw [this]; exact hA _ _ (t.add hx t.one)
lemma Abs.upn (t : Tra D V R Bo) {A} : ∀ (c : ℕ) {S}, Abs V R A S → Abs V R (upn c A) (fun m => S (m + c)) := by
  intro c
  induction c with
  | zero => intro S hA; exact hA
  | succ c ih => intro S hA; exact ((ih hA).up t).congr fun m => by rw [show m + 1 + c = m + (c + 1) by omega]
lemma Abs.sun (t : Tra D V R Bo) {A S} (hA : Abs V R A S) :
    ∀ (c : ℕ), Abs V R (sun c A) (fun m => ∃ k, k + c = m ∧ S k) := by
  intro c
  induction c with
  | zero => exact hA.congr fun m => by simp
  | succ c ih =>
    refine (ih.su t).congr fun m => ?_
    constructor
    · rintro ⟨_, rfl, k, rfl, h⟩; exact ⟨k, by omega, h⟩
    · rintro ⟨k, rfl, h⟩; exact ⟨k + c, by omega, k, rfl, h⟩
lemma Abs.ad (t : Tra D V R Bo) {A B S T} (hA : Abs V R A S) (hB : Abs V R B T) :
    Abs V R (.ad A B) (fun m => ∃ a b, a + b = m ∧ S a ∧ T b) := fun x g hx => by
  refine t.ex2 (P := fun n a b => a + b = g n ∧ S a ∧ T b) (t.bd hx) (fun y z f k hy hz => ?_)
    (Eventually.of_forall fun n => ?_)
  · rw [eventually_and, eventually_and, ← hA y f hy, ← hB z k hz]
    exact and_congr (t.eq (t.add hy hz) hx) Iff.rfl
  · rintro ⟨a, b, h, h'⟩; exact ⟨a, b, by omega, by omega, h, h'⟩
lemma Abs.mu (t : Tra D V R Bo) {A B S T} (hA : Abs V R A S) (hB : Abs V R B T) :
    Abs V R (.mu A B) (fun m => ∃ a b, a * b = m ∧ S a ∧ T b) := fun x g hx => by
  have hS : ∃ a0, ∀ a, S a → S a0 := by
    by_cases h : ∃ a, S a
    · obtain ⟨a, ha⟩ := h; exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ h⟩
  have hT : ∃ a0, ∀ a, T a → T a0 := by
    by_cases h : ∃ a, T a
    · obtain ⟨a, ha⟩ := h; exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun a ha => absurd ⟨a, ha⟩ h⟩
  obtain ⟨a0, ha0⟩ := hS
  obtain ⟨b0, hb0⟩ := hT
  refine t.ex2 (P := fun n a b => a * b = g n ∧ S a ∧ T b) (H := fun n => g n + (a0 + b0))
    (t.badd (t.bd hx) (t.bcst _)) (fun y z f k hy hz => ?_) (Eventually.of_forall fun n => ?_)
  · rw [eventually_and, eventually_and, ← hA y f hy, ← hB z k hz]
    exact and_congr (t.eq (t.mul hy hz) hx) Iff.rfl
  · rintro ⟨a, b, h, h1, h2⟩
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · exact ⟨0, b0, by omega, by omega, by rw [← h]; simp, h1, hb0 b h2⟩
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨a0, 0, by omega, by omega, by rw [← h]; simp, ha0 a h1, h2⟩
    have h3 : a ≤ g n := by rw [← h]; exact Nat.le_mul_of_pos_right a hb
    have h4 : b ≤ g n := by rw [← h]; exact Nat.le_mul_of_pos_left b ha
    exact ⟨a, b, by omega, by omega, h, h1, h2⟩
lemma Abs.dv (t : Tra D V R Bo) {B T} (c : ℕ) (hB : Abs V R B T) :
    Abs V R (.dv (OMA.Y451072c2.cst c) B) (fun m => T (m * c)) := fun x g hx => by
  have : sem (.dv (OMA.Y451072c2.cst c) B) x ↔ sem B (x * c) := by simp [sem, sem_cst]
  rw [this]; exact hB _ _ (t.mul hx (t.nat c))
end

/-- powers of two -/
def pw2 : TP := an (nt .zr) (nt (.mu (an (nt (cst 1)) (nt (.mu (cst 2) tt))) tt))
/-- powers of `2 ^ K` -/
def pwK (K : ℕ) : TP := an pw2 (.su (.mu (cst (2 ^ K - 1)) tt))
/-- numbers `2 ^ (c + K * v)` -/
def cl (K c : ℕ) : TP := .mu (cst (2 ^ c)) (pwK K)
def lst (K : ℕ) : List ℕ → TP
  | [] => .zr
  | c :: l => .ad (cl K c) (lst K l)
noncomputable def sC (K : ℕ) (C : Finset ℕ) : TP := lst K C.toList
/-- codes of `w` on the classes `C` -/
def cod (K : ℕ) (C : Finset ℕ) (w : ℕ → ℕ) : ℕ := ∑ c ∈ C, 2 ^ (c + K * w c)
noncomputable def eqC (K : ℕ) (C : Finset ℕ) (i j : ℕ) : TP :=
  .ad (sC K ((C.erase i).erase j)) (.mu (cst (2 ^ i + 2 ^ j)) (pwK K))
noncomputable def adC (K : ℕ) (C : Finset ℕ) : TP :=
  .ad (sC K (((C.erase 0).erase 1).erase 2)) (upn 8 (.mu (sun 4 (pwK K)) (sun 2 (pwK K))))
def sq1 : TP := .su (.mu (cst 2) pw2)
def ww : TP := .dv (cst 4) (.up (an (.mu sq1 sq1) (.su (.ad pw2 pw2))))
noncomputable def dvC (h : ℕ) (C : Finset ℕ) : TP :=
  .ad (sC (2 * h) ((C.erase 0).erase h)) (an (sC (2 * h) {0, h}) (.mu ww (nt (.mu (cst 2) tt))))

lemma cod_erase2 (K : ℕ) (C : Finset ℕ) (w : ℕ → ℕ) {i j : ℕ} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
    cod K C w = cod K ((C.erase i).erase j) w + (2 ^ (i + K * w i) + 2 ^ (j + K * w j)) := by
  have h1 := Finset.sum_erase_add C (fun c => 2 ^ (c + K * w c)) hi
  have h2 := Finset.sum_erase_add (C.erase i) (fun c => 2 ^ (c + K * w c)) (Finset.mem_erase.2 ⟨hij.symm, hj⟩)
  simp only [cod]; omega

lemma cod_congr {K : ℕ} {C : Finset ℕ} {w w' : ℕ → ℕ} (h : ∀ c ∈ C, w c = w' c) : cod K C w = cod K C w' :=
  Finset.sum_congr rfl fun c hc => by rw [h c hc]

section
variable {D : Type} [CommSemiring D] {V : Ultrafilter ℕ} {R : D → (ℕ → ℕ) → Prop} {Bo : (ℕ → ℕ) → Prop}

lemma A_odd (t : Tra D V R Bo) : Abs V R (nt (.mu (cst 2) tt)) (fun b => ¬ ∃ c d, c * d = b ∧ c = 2 ∧ True) :=
  ((Abs.cst t 2).mu t (Abs.tt t)).nt t
lemma A_pw2 (t : Tra D V R Bo) : Abs V R pw2 (fun m => ∃ k, m = 2 ^ k) :=
  (((Abs.zr t).nt t).an t (((((Abs.cst t 1).nt t).an t (A_odd t)).mu t (Abs.tt t)).nt t)).congr pow_char
lemma A_pwK (t : Tra D V R Bo) (K : ℕ) : Abs V R (pwK K) (fun m => ∃ v, m = 2 ^ (K * v)) :=
  ((A_pw2 t).an t (((Abs.cst t _).mu t (Abs.tt t)).su t)).congr (powK_char K)
lemma A_cl (t : Tra D V R Bo) (K c : ℕ) : Abs V R (cl K c) (fun m => ∃ v, m = 2 ^ (c + K * v)) :=
  ((Abs.cst t _).mu t (A_pwK t K)).congr fun m => by
    constructor
    · rintro ⟨_, _, rfl, rfl, v, rfl⟩; exact ⟨v, by rw [pow_add]⟩
    · rintro ⟨v, rfl⟩; exact ⟨_, _, by rw [pow_add], rfl, v, rfl⟩
lemma A_lst (t : Tra D V R Bo) (K : ℕ) (l : List ℕ) (hl : l.Nodup) :
    Abs V R (lst K l) (fun m => ∃ w : ℕ → ℕ, m = (l.map fun c => 2 ^ (c + K * w c)).sum) := by
  induction l with
  | nil => exact (Abs.zr t).congr fun m => by simp
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    refine ((A_cl t K c).ad t (ih h2)).congr fun m => ?_
    constructor
    · rintro ⟨_, _, rfl, ⟨v, rfl⟩, w, rfl⟩
      refine ⟨Function.update w c v, ?_⟩
      have : (l.map fun c' => 2 ^ (c' + K * w c')) = l.map fun c' => 2 ^ (c' + K * Function.update w c v c') :=
        List.map_congr_left fun a ha => by
          rw [Function.update_of_ne]; rintro rfl; exact h1 ha
      rw [List.map_cons, List.sum_cons, this]; simp
    · rintro ⟨w, rfl⟩
      exact ⟨_, _, by rw [List.map_cons, List.sum_cons], ⟨w c, rfl⟩, w, rfl⟩
lemma A_sC (t : Tra D V R Bo) (K : ℕ) (C : Finset ℕ) : Abs V R (sC K C) (fun m => ∃ w, m = cod K C w) :=
  (A_lst t K _ (Finset.nodup_toList C)).congr fun m => by
    refine exists_congr fun w => ?_
    rw [Finset.sum_map_toList]; rfl

/-- sums of a code on `C` without `i`, `j` and a part `y` that spells the two missing classes -/
lemma A_two (t : Tra D V R Bo) (K : ℕ) (C : Finset ℕ) {i j : ℕ} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) {A : TP}
    {S : ℕ → Prop} (hA : Abs V R A S) {φ : (ℕ → ℕ) → Prop}
    (h1 : ∀ y, S y → ∃ a b, y = 2 ^ (i + K * a) + 2 ^ (j + K * b) ∧ ∀ w, w i = a → w j = b → φ w)
    (h2 : ∀ w, φ w → S (2 ^ (i + K * w i) + 2 ^ (j + K * w j))) :
    Abs V R (.ad (sC K ((C.erase i).erase j)) A) (fun m => ∃ w, m = cod K C w ∧ φ w) := by
  refine ((A_sC t K _).ad t hA).congr fun m => ?_
  constructor
  · rintro ⟨_, y, rfl, ⟨w, rfl⟩, hy⟩
    obtain ⟨a, b, rfl, h⟩ := h1 y hy
    have e1 : Function.update (Function.update w i a) j b i = a := by
      rw [Function.update_of_ne hij, Function.update_self]
    have e2 : Function.update (Function.update w i a) j b j = b := Function.update_self ..
    refine ⟨Function.update (Function.update w i a) j b, ?_, h _ e1 e2⟩
    rw [cod_erase2 K C _ hi hj hij, e1, e2]
    congr 1
    refine cod_congr fun c hc => ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hc
    rw [Function.update_of_ne hc.1, Function.update_of_ne hc.2.1]
  · rintro ⟨w, rfl, hw⟩
    exact ⟨_, _, (cod_erase2 K C _ hi hj hij).symm, ⟨w, rfl⟩, h2 w hw⟩

lemma A_eqC (t : Tra D V R Bo) (K : ℕ) (C : Finset ℕ) {i j : ℕ} (hi : i ∈ C) (hj : j ∈ C) (hij : i ≠ j) :
    Abs V R (eqC K C i j) (fun m => ∃ w, m = cod K C w ∧ w i = w j) := by
  refine A_two t K C hi hj hij ((Abs.cst t _).mu t (A_pwK t K)) ?_ ?_
  · rintro _ ⟨_, _, rfl, rfl, v, rfl⟩
    exact ⟨v, v, by ring, fun w h1 h2 => h1.trans h2.symm⟩
  · intro w hw
    exact ⟨_, _, by rw [hw]; ring, rfl, w j, rfl⟩

lemma A_dvC (t : Tra D V R Bo) {h : ℕ} (hh : 2 ≤ h) (C : Finset ℕ) (h0 : 0 ∈ C) (h1 : h ∈ C) :
    Abs V R (dvC h C) (fun m => ∃ w, m = cod (2 * h) C w ∧ ((2 * w h + 1) ∣ w 0 ∧ w 0 ≠ 0)) := by
  have hne : 0 ≠ h := by omega
  have hw : Abs V R ww (fun w => ∃ a, w = 2 ^ a * (2 ^ a + 1)) := by
    have h3 : Abs V R sq1 _ := ((Abs.cst t 2).mu t (A_pw2 t)).su t
    exact (Abs.dv t 4 (((h3.mu t h3).an t (((A_pw2 t).ad t (A_pw2 t)).su t)).up t)).congr ww_char
  have e : ∀ w, cod (2 * h) {0, h} w = 2 ^ (0 + 2 * h * w 0) + 2 ^ (h + 2 * h * w h) := fun w => by
    rw [cod, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
  refine A_two t (2 * h) C h0 h1 hne ((A_sC t (2 * h) {0, h}).an t (hw.mu t (A_odd t))) ?_ ?_
  · rintro _ ⟨⟨w, rfl⟩, h2⟩
    rw [e] at h2 ⊢
    exact ⟨w 0, w h, rfl, fun w' h3 h4 => by rw [h3, h4]; exact (dv_char hh).1 h2⟩
  · intro w h2
    exact ⟨⟨w, (e w).symm⟩, (dv_char hh).2 h2⟩

lemma A_adC (t : Tra D V R Bo) (K : ℕ) (C : Finset ℕ) (h0 : 0 ∈ C) (h1 : 1 ∈ C) (h2 : 2 ∈ C) :
    Abs V R (adC K C) (fun m => ∃ w, m = cod K C w ∧ w 1 + w 2 = w 0) := by
  have h2' : 2 ∈ (C.erase 0).erase 1 := by simp [h2]
  have e : ∀ w, cod K C w = cod K (((C.erase 0).erase 1).erase 2) w +
      (2 ^ (2 + K * w 2) + (2 ^ (0 + K * w 0) + 2 ^ (1 + K * w 1))) := fun w => by
    rw [cod_erase2 K C w h0 h1 (by omega)]
    have := Finset.sum_erase_add ((C.erase 0).erase 1) (fun c => 2 ^ (c + K * w c)) h2'
    simp only [cod]; omega
  refine ((A_sC t K _).ad t (((((A_pwK t K).sun t 4).mu t ((A_pwK t K).sun t 2)).upn t 8))).congr fun m => ?_
  constructor
  · rintro ⟨_, y, rfl, ⟨w, rfl⟩, _, _, h3, ⟨_, rfl, p, rfl⟩, ⟨_, rfl, q, rfl⟩⟩
    let w' : ℕ → ℕ := fun c => if c = 0 then p + q else if c = 1 then p else if c = 2 then q else w c
    refine ⟨w', ?_, by simp [w']⟩
    rw [e w']
    have h4 : y = 2 ^ (2 + K * w' 2) + (2 ^ (0 + K * w' 0) + 2 ^ (1 + K * w' 1)) := by
      have : (2 ^ (K * p) + 4) * (2 ^ (K * q) + 2) = 2 ^ (2 + K * q) + (2 ^ (0 + K * (p + q)) + 2 ^ (1 + K * p)) + 8 := by
        ring
      have e3 : w' 2 = q := by simp [w']
      have e4 : w' 1 = p := by simp [w']
      have e5 : w' 0 = p + q := by simp [w']
      rw [e3, e4, e5]; omega
    rw [← h4]
    congr 1
    refine cod_congr fun c hc => ?_
    simp only [Finset.mem_erase] at hc
    simp [w', hc.1, hc.2.1, hc.2.2.1]
  · rintro ⟨w, rfl, hw⟩
    refine ⟨_, _, (e w).symm, ⟨w, rfl⟩, _, _, ?_, ⟨_, rfl, w 1, rfl⟩, ⟨_, rfl, w 2, rfl⟩⟩
    rw [← hw]; ring

lemma A_and (t : Tra D V R Bo) {K : ℕ} {C : Finset ℕ} (hC : ∀ c ∈ C, c < K) {A B : TP} {φ ψ : (ℕ → ℕ) → Prop}
    (hA : Abs V R A (fun m => ∃ w, m = cod K C w ∧ φ w)) (hB : Abs V R B (fun m => ∃ w, m = cod K C w ∧ ψ w))
    (hψ : ∀ w w', (∀ c ∈ C, w c = w' c) → ψ w → ψ w') :
    Abs V R (an A B) (fun m => ∃ w, m = cod K C w ∧ (φ w ∧ ψ w)) :=
  (hA.an t hB).congr fun m => by
    constructor
    · rintro ⟨⟨w, rfl, h1⟩, w', h2, h3⟩
      exact ⟨w, rfl, h1, hψ _ _ (code_inj C hC _ _ h2.symm) h3⟩
    · rintro ⟨w, rfl, h1, h2⟩; exact ⟨⟨w, rfl, h1⟩, w, rfl, h2⟩

/-- put `u` on the classes `F` -/
def gl (F : Finset ℕ) (u w : ℕ → ℕ) : ℕ → ℕ := fun c => if c ∈ F then u c else w c

lemma cod_gl {K : ℕ} {F C : Finset ℕ} (hd : Disjoint F C) (u w : ℕ → ℕ) :
    cod K (F ∪ C) (gl F u w) = cod K C w + cod K F u := by
  rw [cod, Finset.sum_union hd, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun c hc => by rw [gl, if_neg fun h => Finset.disjoint_left.1 hd h hc]
  · exact Finset.sum_congr rfl fun c hc => by rw [gl, if_pos hc]

lemma push (t : Tra D V R Bo) {K : ℕ} {F C : Finset ℕ} (hd : Disjoint F C) (hK : ∀ c ∈ F ∪ C, c < K) {A : TP}
    {φ : (ℕ → ℕ) → Prop} (hA : Abs V R A (fun m => ∃ w, m = cod K (F ∪ C) w ∧ φ w))
    (hφ : ∀ w w', (∀ c ∈ F ∪ C, w c = w' c) → φ w → φ w') {x : D} {w0 : ℕ → ℕ → ℕ}
    (hx : R x (fun n => cod K C (w0 n))) {ψ : ℕ → Prop} (h1 : ∀ n u, φ (gl F u (w0 n)) → ψ n)
    {u0 : ℕ → ℕ → ℕ} (hu : ∀ c, Bo (fun n => u0 n c)) (h2 : ∀ n, ψ n → φ (gl F (u0 n) (w0 n))) :
    sem (.sb (sC K F) A) x ↔ ∀ᶠ n in (V : Filter ℕ), ψ n := by
  constructor
  · rintro ⟨y, _, rfl, hy, hz⟩
    obtain ⟨f, hf⟩ := t.ex y
    have h3 := (A_sC t K F y f hf).1 hy
    have h4 := (hA _ _ (t.add hx hf)).1 hz
    filter_upwards [h3, h4] with n h3 h4
    obtain ⟨u, hu⟩ := h3
    obtain ⟨w, hw, h5⟩ := h4
    refine h1 n u (hφ _ _ (code_inj (F ∪ C) hK _ _ ?_) h5)
    change cod K (F ∪ C) w = cod K (F ∪ C) _
    rw [cod_gl hd, ← hw, hu]
  · intro h
    obtain ⟨y, hy⟩ := t.mk1 (t.bsum K F u0 hu)
    refine ⟨y, _, rfl, (A_sC t K F y _ hy).2 (Eventually.of_forall fun n => ⟨_, rfl⟩), ?_⟩
    refine (hA _ _ (t.add hx hy)).2 ?_
    filter_upwards [h] with n hn
    exact ⟨_, (cod_gl hd _ _).symm, h2 n hn⟩
end
end OMA.Y451072c2

namespace OMA.Y451072c2
open Filter
open OMA.S_mo_451072_c2
open OMA.X451072c2 (Fm cons cons_zero cons_succ cons_one cons_two cons_three cons_four sat)

/-! Part C. From formulas to tree shaped properties of the code of an assignment. -/

/-- formulas over addition and `2 x + 1` divides `y`, with de Bruijn indices -/
inductive Fq : Type
  | add (i j k : ℕ) | dv (i j : ℕ) | nand (p q : Fq) | all (p : Fq)

def satq {D : Type} [CommSemiring D] : Fq → (ℕ → D) → Prop
  | .add i j k, ρ => ρ i + ρ j = ρ k
  | .dv i j, ρ => (∃ q, (ρ i + ρ i + 1) * q = ρ j) ∧ ρ j ≠ 0
  | .nand p q, ρ => ¬ (satq p ρ ∧ satq q ρ)
  | .all p, ρ => ∀ d, satq p (cons d ρ)

noncomputable def atA (h d i j k : ℕ) : TP :=
  .sb (sC (2 * h) {0, 1, 2}) (an (an (an (eqC (2 * h) ({0, 1, 2} ∪ Finset.Ico 3 (d + 3)) i 1)
    (eqC (2 * h) ({0, 1, 2} ∪ Finset.Ico 3 (d + 3)) j 2)) (eqC (2 * h) ({0, 1, 2} ∪ Finset.Ico 3 (d + 3)) k 0))
    (adC (2 * h) ({0, 1, 2} ∪ Finset.Ico 3 (d + 3))))
noncomputable def atD (h d i j : ℕ) : TP :=
  .sb (sC (2 * h) {0, h}) (an (an (eqC (2 * h) ({0, h} ∪ Finset.Ico 3 (d + 3)) i h)
    (eqC (2 * h) ({0, h} ∪ Finset.Ico 3 (d + 3)) j 0)) (dvC h ({0, h} ∪ Finset.Ico 3 (d + 3))))
noncomputable def Tq (h : ℕ) : ℕ → Fq → TP
  | d, .add i j k => atA h d (d + 2 - i) (d + 2 - j) (d + 2 - k)
  | d, .dv i j => atD h d (d + 2 - i) (d + 2 - j)
  | d, .nand p q => .nd (Tq h d p) (Tq h d q)
  | d, .all p => nt (.sb (cl (2 * h) (d + 3)) (nt (Tq h (d + 1) p)))

/-- at depth `d` only the indices below `d` occur, and `h` is large enough -/
def Sc (h : ℕ) : ℕ → Fq → Prop
  | d, .add i j k => i < d ∧ j < d ∧ k < d ∧ d + 3 ≤ h
  | d, .dv i j => i < d ∧ j < d ∧ d + 3 ≤ h
  | d, .nand p q => Sc h d p ∧ Sc h d q
  | d, .all p => Sc h (d + 1) p

lemma Sc_ex (p : Fq) : ∃ N h0, ∀ d ≥ N, ∀ h ≥ h0 + d, Sc h d p := by
  induction p with
  | add i j k => exact ⟨i + j + k + 1, 3, fun d hd h hh => ⟨by omega, by omega, by omega, by omega⟩⟩
  | dv i j => exact ⟨i + j + 1, 3, fun d hd h hh => ⟨by omega, by omega, by omega⟩⟩
  | nand p q hp hq =>
    obtain ⟨N, a, h1⟩ := hp
    obtain ⟨M, b, h2⟩ := hq
    exact ⟨N + M, a + b, fun d hd h hh => ⟨h1 d (by omega) h (by omega), h2 d (by omega) h (by omega)⟩⟩
  | all p hp =>
    obtain ⟨N, a, h1⟩ := hp
    exact ⟨N, a + 1, fun d hd h hh => h1 (d + 1) (by omega) h (by omega)⟩

section
variable {D : Type} [CommSemiring D] {V : Ultrafilter ℕ} {R : D → (ℕ → ℕ) → Prop} {Bo : (ℕ → ℕ) → Prop}

lemma gl_old {F : Finset ℕ} {u w : ℕ → ℕ} {c : ℕ} (h : c ∉ F) : gl F u w c = w c := if_neg h
lemma gl_new {F : Finset ℕ} {u w : ℕ → ℕ} {c : ℕ} (h : c ∈ F) : gl F u w c = u c := if_pos h

lemma dv_tra (t : Tra D V R Bo) {a b : D} {f g : ℕ → ℕ} (ha : R a f) (hb : R b g) :
    ((∃ q, (a + a + 1) * q = b) ∧ b ≠ 0) ↔ ∀ᶠ n in (V : Filter ℕ), ((2 * f n + 1) ∣ g n ∧ g n ≠ 0) := by
  have h1 : (∃ q, (a + a + 1) * q = b) ↔ ∀ᶠ n in (V : Filter ℕ), ∃ q, (f n + f n + 1) * q = g n :=
    t.ex1 (P := fun n q => (f n + f n + 1) * q = g n) (t.bd hb)
      (fun y k hy => t.eq (t.mul (t.add (t.add ha ha) t.one) hy) hb)
      (Eventually.of_forall fun n => by
        rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq]; exact Nat.le_mul_of_pos_left q (by omega), hq⟩)
  rw [h1, Ne, t.eq hb t.zero, t.ev_not, ← eventually_and]
  refine eventually_congr (Eventually.of_forall fun n => and_congr ?_ Iff.rfl)
  constructor
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [← hq]; ring⟩
  · rintro ⟨q, hq⟩; exact ⟨q, by rw [hq]; ring⟩

theorem Tq_sem (t : Tra D V R Bo) {h : ℕ} (p : Fq) : ∀ (d : ℕ) (ρ : ℕ → D) (f : ℕ → ℕ → ℕ) (x : D),
    Sc h d p → (∀ i, R (ρ i) (f i)) →
    R x (fun n => cod (2 * h) (Finset.Ico 3 (d + 3)) (fun c => f (d + 2 - c) n)) →
    (sem (Tq h d p) x ↔ satq p ρ) := by
  induction p with
  | add i j k =>
    rintro d ρ f x ⟨hi, hj, hk, hh⟩ hρ hx
    have hd : Disjoint ({0, 1, 2} : Finset ℕ) (Finset.Ico 3 (d + 3)) := by
      rw [Finset.disjoint_left]; intro c hc hc'
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hc hc'; omega
    have hK : ∀ c ∈ ({0, 1, 2} : Finset ℕ) ∪ Finset.Ico 3 (d + 3), c < 2 * h := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hc; omega
    have m0 : 0 ∈ ({0, 1, 2} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := by simp
    have m1 : 1 ∈ ({0, 1, 2} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := by simp
    have m2 : 2 ∈ ({0, 1, 2} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := by simp
    have mm : ∀ i < d, d + 2 - i ∈ ({0, 1, 2} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := fun i hi => by
      simp only [Finset.mem_union, Finset.mem_Ico]; right; omega
    have nn : ∀ i < d, d + 2 - i ∉ ({0, 1, 2} : Finset ℕ) := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hA := A_and t hK (A_and t hK (A_and t hK (A_eqC t (2 * h) _ (mm i hi) m1 (by omega))
      (A_eqC t (2 * h) _ (mm j hj) m2 (by omega)) (fun w w' e h1 => by rw [← e _ (mm j hj), ← e _ m2]; exact h1))
      (A_eqC t (2 * h) _ (mm k hk) m0 (by omega)) (fun w w' e h1 => by rw [← e _ (mm k hk), ← e _ m0]; exact h1))
      (A_adC t (2 * h) _ m0 m1 m2) (fun w w' e h1 => by rw [← e _ m0, ← e _ m1, ← e _ m2]; exact h1)
    have go : ∀ (u : ℕ → ℕ) n i, i < d → gl ({0, 1, 2} : Finset ℕ) u (fun c => f (d + 2 - c) n) (d + 2 - i) = f i n := by
      intro u n i hi
      rw [gl_old (nn i hi)]; congr 1; omega
    have n0 : 0 ∈ ({0, 1, 2} : Finset ℕ) := by simp
    have n1 : 1 ∈ ({0, 1, 2} : Finset ℕ) := by simp
    have n2 : 2 ∈ ({0, 1, 2} : Finset ℕ) := by simp
    refine (push t hd hK hA ?_ hx (ψ := fun n => f i n + f j n = f k n) ?_
      (u0 := fun n c => if c = 0 then f k n else if c = 1 then f i n else f j n) ?_ ?_).trans
      (t.eq (t.add (hρ i) (hρ j)) (hρ k)).symm
    · rintro w w' e ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rw [e _ m0, e _ m1, e _ m2] at h4
      rw [e _ (mm i hi), e _ m1] at h1
      rw [e _ (mm j hj), e _ m2] at h2
      rw [e _ (mm k hk), e _ m0] at h3
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · rintro n u ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rw [go u n i hi] at h1
      rw [go u n j hj] at h2
      rw [go u n k hk] at h3
      rw [h1, h2, h3]; exact h4
    · intro c
      by_cases h0 : c = 0
      · simpa [h0] using t.bd (hρ k)
      · by_cases h1 : c = 1
        · simpa [h1] using t.bd (hρ i)
        · simpa [h0, h1] using t.bd (hρ j)
    · intro n hn
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [go _ n i hi, gl_new n1]; simp
      · rw [go _ n j hj, gl_new n2]; simp
      · rw [go _ n k hk, gl_new n0]; simp
      · rw [gl_new n0, gl_new n1, gl_new n2]; simpa using hn
  | dv i j =>
    rintro d ρ f x ⟨hi, hj, hh⟩ hρ hx
    have hd : Disjoint ({0, h} : Finset ℕ) (Finset.Ico 3 (d + 3)) := by
      rw [Finset.disjoint_left]; intro c hc hc'
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hc hc'; omega
    have hK : ∀ c ∈ ({0, h} : Finset ℕ) ∪ Finset.Ico 3 (d + 3), c < 2 * h := by
      intro c hc
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ico] at hc; omega
    have m0 : 0 ∈ ({0, h} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := by simp
    have m1 : h ∈ ({0, h} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := by simp
    have mm : ∀ i < d, d + 2 - i ∈ ({0, h} : Finset ℕ) ∪ Finset.Ico 3 (d + 3) := fun i hi => by
      simp only [Finset.mem_union, Finset.mem_Ico]; right; omega
    have nn : ∀ i < d, d + 2 - i ∉ ({0, h} : Finset ℕ) := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hA := A_and t hK (A_and t hK (A_eqC t (2 * h) _ (mm i hi) m1 (by omega))
      (A_eqC t (2 * h) _ (mm j hj) m0 (by omega)) (fun w w' e h1 => by rw [← e _ (mm j hj), ← e _ m0]; exact h1))
      (A_dvC t (by omega) _ m0 m1) (fun w w' e h1 => by rw [← e _ m0, ← e _ m1]; exact h1)
    have go : ∀ (u : ℕ → ℕ) n i, i < d → gl ({0, h} : Finset ℕ) u (fun c => f (d + 2 - c) n) (d + 2 - i) = f i n := by
      intro u n i hi
      rw [gl_old (nn i hi)]; congr 1; omega
    have n0 : 0 ∈ ({0, h} : Finset ℕ) := by simp
    have n1 : h ∈ ({0, h} : Finset ℕ) := by simp
    refine (push t hd hK hA ?_ hx (ψ := fun n => (2 * f i n + 1) ∣ f j n ∧ f j n ≠ 0) ?_
      (u0 := fun n c => if c = 0 then f j n else f i n) ?_ ?_).trans (dv_tra t (hρ i) (hρ j)).symm
    · rintro w w' e ⟨⟨h1, h2⟩, h4⟩
      rw [e _ m0, e _ m1] at h4
      rw [e _ (mm i hi), e _ m1] at h1
      rw [e _ (mm j hj), e _ m0] at h2
      exact ⟨⟨h1, h2⟩, h4⟩
    · rintro n u ⟨⟨h1, h2⟩, h4⟩
      rw [go u n i hi] at h1
      rw [go u n j hj] at h2
      rw [h1, h2]; exact h4
    · intro c
      by_cases h0 : c = 0
      · simpa [h0] using t.bd (hρ j)
      · simpa [h0] using t.bd (hρ i)
    · intro n hn
      have h0 : h ≠ 0 := by omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [go _ n i hi, gl_new n1]; simp [h0]
      · rw [go _ n j hj, gl_new n0]; simp
      · rw [gl_new n0, gl_new n1]; simpa [h0] using hn
  | nand p q hp hq =>
    intro d ρ f x hs hρ hx
    simp only [Tq, sem, satq, hp d ρ f x hs.1 hρ hx, hq d ρ f x hs.2 hρ hx]
  | all p hp =>
    intro d ρ f x hs hρ hx
    have e : ∀ (v : ℕ → ℕ) n, cod (2 * h) (Finset.Ico 3 (d + 3)) (fun c => f (d + 2 - c) n) + 2 ^ (d + 3 + 2 * h * v n) =
        cod (2 * h) (Finset.Ico 3 (d + 1 + 3)) (fun c => cons (D := ℕ → ℕ) v f (d + 1 + 2 - c) n) := by
      intro v n
      have key := Finset.sum_Ico_succ_top (show 3 ≤ d + 3 by omega)
        (fun c => 2 ^ (c + 2 * h * cons (D := ℕ → ℕ) v f (d + 1 + 2 - c) n))
      rw [cod, cod, show d + 1 + 3 = (d + 3) + 1 by omega, key]
      congr 1
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_Ico] at hc
        rw [show d + 1 + 2 - c = (d + 2 - c) + 1 by omega, cons_succ]
      · rw [show d + 1 + 2 - (d + 3) = 0 by omega, cons_zero]
    have hc : ∀ {a v}, R a v → ∀ i, R (cons a ρ i) (cons (D := ℕ → ℕ) v f i) := by
      intro a v hv i
      cases i with
      | zero => exact hv
      | succ i => exact hρ i
    have hcl := A_cl t (2 * h) (d + 3)
    simp only [Tq, sem_nt, sem, satq, not_exists, not_and, not_not]
    constructor
    · intro H a
      obtain ⟨v, hv⟩ := t.ex a
      obtain ⟨y, hy⟩ := t.mk1 (t.bcode (2 * h) (d + 3) (t.bd hv))
      have h1 := H y _ rfl ((hcl y _ hy).2 (Eventually.of_forall fun n => ⟨v n, rfl⟩))
      refine (hp (d + 1) (cons a ρ) (cons (D := ℕ → ℕ) v f) _ hs (hc hv) ?_).1 h1
      exact t.cong (t.add hx hy) (Eventually.of_forall fun n => e v n)
    · rintro H y _ rfl hy
      obtain ⟨g, hg⟩ := t.ex y
      have h1 := (hcl y g hg).1 hy
      have : ∀ n, ∃ v, (∃ v, g n = 2 ^ (d + 3 + 2 * h * v)) → g n = 2 ^ (d + 3 + 2 * h * v) := by
        intro n
        by_cases hn : ∃ v, g n = 2 ^ (d + 3 + 2 * h * v)
        · obtain ⟨v, hv⟩ := hn; exact ⟨v, fun _ => hv⟩
        · exact ⟨0, fun h => absurd h hn⟩
      choose v hv using this
      have h2 : ∀ᶠ n in (V : Filter ℕ), g n = 2 ^ (d + 3 + 2 * h * v n) := by
        filter_upwards [h1] with n hn; exact hv n hn
      rcases Nat.eq_zero_or_pos h with rfl | hpos
      · obtain ⟨a, ha⟩ := t.mk1 (t.bcst 0)
        refine (hp (d + 1) (cons a ρ) (cons (D := ℕ → ℕ) (fun _ => 0) f) _ hs (hc ha) ?_).2 (H a)
        refine t.cong (t.add hx hg) ?_
        filter_upwards [h2] with n hn
        rw [← e, hn]; simp
      have h3 : ∀ᶠ n in (V : Filter ℕ), v n ≤ g n := by
        filter_upwards [h2] with n hn
        rw [hn]
        have h4 := Nat.lt_two_pow_self (n := d + 3 + 2 * h * v n)
        have h5 : v n ≤ 2 * h * v n := Nat.le_mul_of_pos_left _ (by omega)
        omega
      obtain ⟨a, ha⟩ := t.mk1 (t.le (t.bd hg) h3)
      refine (hp (d + 1) (cons a ρ) (cons (D := ℕ → ℕ) v f) _ hs (hc ha) ?_).2 (H a)
      refine t.cong (t.add hx hg) ?_
      filter_upwards [h2] with n hn
      rw [← e, hn]

/-! Multiplication from addition and divisibility by odd numbers. -/

def Dv (a x : D) : Prop := (∃ q, (a + a + 1) * q = x) ∧ x ≠ 0
def QQ (a b e : D) : Prop := Dv a (e + e + b) ∧ Dv (a + a) (e + e + (e + e) + b)
def Lt (a b : D) : Prop := ∃ c, c + a = b ∧ ¬ c + c = c
def NN (a b e : D) : Prop := QQ a b e ∧ ¬ ∃ e', Lt e' e ∧ QQ a b e'

lemma t_z (t : Tra D V R Bo) (c : D) : c + c = c ↔ c = 0 := by
  obtain ⟨f, hf⟩ := t.ex c
  rw [t.eq (t.add hf hf) hf, t.eq hf t.zero]
  exact eventually_congr (Eventually.of_forall fun n => by omega)
lemma t_lt (t : Tra D V R Bo) {a b : D} {f g : ℕ → ℕ} (ha : R a f) (hb : R b g) :
    Lt a b ↔ ∀ᶠ n in (V : Filter ℕ), f n < g n := by
  have h1 : Lt a b ↔ ∀ᶠ n in (V : Filter ℕ), ∃ c, c + f n = g n ∧ ¬ c + c = c :=
    t.ex1 (P := fun n c => c + f n = g n ∧ ¬ c + c = c) (t.bd hb)
      (fun y k hy => by rw [t.eq (t.add hy ha) hb, t.eq (t.add hy hy) hy, t.ev_not, ← eventually_and])
      (Eventually.of_forall fun n => by rintro ⟨c, h1, h2⟩; exact ⟨c, by omega, h1, h2⟩)
  rw [h1]
  refine eventually_congr (Eventually.of_forall fun n => ?_)
  constructor
  · rintro ⟨c, h1, h2⟩; omega
  · intro h; exact ⟨g n - f n, by omega, by omega⟩
lemma t_tri (t : Tra D V R Bo) (a b : D) : Lt a b ∨ a = b ∨ Lt b a := by
  obtain ⟨f, hf⟩ := t.ex a
  obtain ⟨g, hg⟩ := t.ex b
  rw [t_lt t hf hg, t_lt t hg hf, t.eq hf hg]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2, h3⟩ := hc
  obtain ⟨n, h1, h2, h3⟩ := (h1.and (h2.and h3)).exists
  omega
lemma t_add0 (t : Tra D V R Bo) {u b : D} (hb : b ≠ 0) : u + b ≠ 0 := by
  obtain ⟨f, hf⟩ := t.ex u
  obtain ⟨g, hg⟩ := t.ex b
  rw [Ne, t.eq hg t.zero, t.ev_not] at hb
  rw [Ne, t.eq (t.add hf hg) t.zero, t.ev_not]
  filter_upwards [hb] with n hn; omega
lemma t_key (t : Tra D V R Bo) {a b e : D} (hle : ∃ c, c + b = a) (hQ : QQ a b e) : ¬ Lt e (a * b) := by
  obtain ⟨f, hf⟩ := t.ex a
  obtain ⟨g, hg⟩ := t.ex b
  obtain ⟨k, hk⟩ := t.ex e
  obtain ⟨c, hc⟩ := hle
  obtain ⟨c', hc'⟩ := t.ex c
  obtain ⟨⟨⟨q, h1⟩, -⟩, ⟨⟨q', h2⟩, -⟩⟩ := hQ
  obtain ⟨r, hr⟩ := t.ex q
  obtain ⟨r', hr'⟩ := t.ex q'
  rw [t_lt t hk (t.mul hf hg)]
  rw [t.eq (t.add hc' hg) hf] at hc
  rw [t.eq (t.mul (t.add (t.add hf hf) t.one) hr) (t.add (t.add hk hk) hg)] at h1
  rw [t.eq (t.mul (t.add (t.add (t.add hf hf) (t.add hf hf)) t.one) hr')
    (t.add (t.add (t.add hk hk) (t.add hk hk)) hg)] at h2
  intro h3
  obtain ⟨n, ⟨⟨hc, h1⟩, h2⟩, h3⟩ := (((hc.and h1).and h2).and h3).exists
  exact absurd (mul_key (show g n ≤ f n by omega) h1 h2) (by omega)
lemma t_NN (t : Tra D V R Bo) {a b e : D} (hle : ∃ c, c + b = a) (hb : b ≠ 0) : NN a b e ↔ a * b = e := by
  have hQ : QQ a b (a * b) := by
    refine ⟨⟨⟨b, by ring⟩, t_add0 t hb⟩, ⟨⟨b, by ring⟩, t_add0 t hb⟩⟩
  constructor
  · rintro ⟨h1, h2⟩
    rcases t_tri t e (a * b) with h3 | h3 | h3
    · exact absurd h3 (t_key t hle h1)
    · exact h3.symm
    · exact absurd ⟨_, h3, hQ⟩ h2
  · rintro rfl
    exact ⟨hQ, fun ⟨e', h1, h2⟩ => t_key t hle h2 h1⟩
lemma t_mul (t : Tra D V R Bo) (a b e : D) :
    ((b + b = b ∧ e + e = e) ∨ (a + a = a ∧ e + e = e) ∨ ((¬ b + b = b ∧ ∃ c, c + b = a) ∧ NN a b e) ∨
      ((¬ a + a = a ∧ ∃ c, c + a = b) ∧ NN b a e)) ↔ a * b = e := by
  simp only [t_z t]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · simp
    · simp
    · exact (t_NN t h2 h1).1 h3
    · rw [mul_comm]; exact (t_NN t h2 h1).1 h3
  · intro h
    by_cases hb : b = 0
    · left; exact ⟨hb, by rw [← h, hb, mul_zero]⟩
    by_cases ha : a = 0
    · right; left; exact ⟨ha, by rw [← h, ha, zero_mul]⟩
    right; right
    rcases t_tri t a b with ⟨c, h1, -⟩ | h1 | ⟨c, h1, -⟩
    · right; exact ⟨⟨ha, c, h1⟩, (t_NN t ⟨c, h1⟩ ha).2 (by rw [mul_comm]; exact h)⟩
    · left; exact ⟨⟨hb, 0, by rw [h1, zero_add]⟩, (t_NN t ⟨0, by rw [h1, zero_add]⟩ hb).2 h⟩
    · left; exact ⟨⟨hb, c, h1⟩, (t_NN t ⟨c, h1⟩ hb).2 h⟩
end

def qno (p : Fq) : Fq := .nand p p
def qan (p q : Fq) : Fq := qno (.nand p q)
def qor (p q : Fq) : Fq := .nand (qno p) (qno q)
def qex (p : Fq) : Fq := qno (.all (qno p))
def qlt (i j : ℕ) : Fq := qex (qan (.add 0 (i + 1) (j + 1)) (qno (.add 0 0 0)))
def qQ (i j k : ℕ) : Fq :=
  qex (qan (.add (k + 1) (k + 1) 0) (qex (qan (.add 1 (j + 2) 0) (qan (.dv (i + 2) 0)
    (qex (qan (.add (i + 3) (i + 3) 0) (qex (qan (.add 3 3 0) (qex (qan (.add 1 (j + 5) 0) (.dv 2 0))))))))))) 
def qN (i j k : ℕ) : Fq := qan (qQ i j k) (qno (qex (qan (qlt 0 (k + 1)) (qQ (i + 1) (j + 1) 0))))
def qle (i j : ℕ) : Fq := qex (.add 0 (i + 1) (j + 1))
def qmul (i j k : ℕ) : Fq :=
  qor (qan (.add j j j) (.add k k k)) (qor (qan (.add i i i) (.add k k k))
    (qor (qan (qan (qno (.add j j j)) (qle j i)) (qN i j k)) (qan (qan (qno (.add i i i)) (qle i j)) (qN j i k))))

section
variable {D : Type} [CommSemiring D]
@[simp] lemma satq_no (p : Fq) (ρ : ℕ → D) : satq (qno p) ρ ↔ ¬ satq p ρ := by simp [qno, satq]
@[simp] lemma satq_an (p q : Fq) (ρ : ℕ → D) : satq (qan p q) ρ ↔ satq p ρ ∧ satq q ρ := by
  simp only [qan, satq_no, satq]; tauto
@[simp] lemma satq_or (p q : Fq) (ρ : ℕ → D) : satq (qor p q) ρ ↔ satq p ρ ∨ satq q ρ := by
  simp only [qor, satq_no, satq]; tauto
@[simp] lemma satq_ex (p : Fq) (ρ : ℕ → D) : satq (qex p) ρ ↔ ∃ d, satq p (cons d ρ) := by
  simp [qex, satq_no, satq]
lemma satq_Q (i j k : ℕ) (ρ : ℕ → D) : satq (qQ i j k) ρ ↔ QQ (ρ i) (ρ j) (ρ k) := by
  simp only [qQ, satq_ex, satq_an, satq, cons_zero, cons_succ, exists_eq_left']
  rfl
lemma satq_lt (i j : ℕ) (ρ : ℕ → D) : satq (qlt i j) ρ ↔ Lt (ρ i) (ρ j) := by
  simp only [qlt, satq_ex, satq_an, satq_no, satq, cons_zero, cons_succ]; rfl
lemma satq_N (i j k : ℕ) (ρ : ℕ → D) : satq (qN i j k) ρ ↔ NN (ρ i) (ρ j) (ρ k) := by
  simp only [qN, satq_ex, satq_an, satq_no, satq_Q, satq_lt, cons_zero, cons_succ]; rfl

def tr : Fm → Fq
  | .add i j k => .add i j k
  | .mul i j k => qmul i j k
  | .nand p q => .nand (tr p) (tr q)
  | .all p => .all (tr p)

lemma satq_tr {V : Ultrafilter ℕ} {R : D → (ℕ → ℕ) → Prop} {Bo : (ℕ → ℕ) → Prop} (t : Tra D V R Bo) (p : Fm) :
    ∀ ρ : ℕ → D, satq (tr p) ρ ↔ sat p ρ := by
  induction p with
  | add i j k => intro ρ; rfl
  | mul i j k =>
    intro ρ
    simp only [tr, qmul, qle, satq_or, satq_an, satq_no, satq_ex, satq_N, satq, cons_zero, cons_succ]
    exact t_mul t _ _ _
  | nand p q hp hq => intro ρ; simp only [tr, satq, sat, hp, hq]
  | all p hp => intro ρ; simp only [tr, satq, sat, hp]
end
end OMA.Y451072c2

namespace OMA.Y451072c2
open Filter
open OMA.S_mo_451072_c2
open OMA.X451072c2 (str ev St ev_zero ev_var ev_succ ev_add ev_mul St_eq St_lt St_fls St_imp St_all St_neg St_ex)

/-! Part D. Tree shaped properties are expressed by acyclic formulas. -/

def fan (φ ψ : Fml) : Fml := (Fml.imp φ ψ.neg).neg
/-- number of variables introduced by `comp` -/
def sz : TP → ℕ
  | .zr => 0
  | .su A => sz A + 1
  | .up A => sz A + 1
  | .ad A B => sz A + sz B + 2
  | .mu A B => sz A + sz B + 2
  | .sb A B => sz A + sz B + 2
  | .dv A B => sz A + sz B + 2
  | .nd A B => sz A + sz B
/-- the formula with free variable `x` that expresses `A`; its bound variables are `n, n + 1, ...` -/
def comp : TP → ℕ → ℕ → Fml
  | .zr, x, _ => .eq (.var x) .zero
  | .su A, x, n => .ex n (fan (.eq (.succ (.var n)) (.var x)) (comp A n (n + 1)))
  | .up A, x, n => .ex n (fan (.eq (.succ (.var x)) (.var n)) (comp A n (n + 1)))
  | .ad A B, x, n => .ex n (.ex (n + 1) (fan (.eq (.add (.var n) (.var (n + 1))) (.var x))
      (fan (comp A n (n + 2)) (comp B (n + 1) (n + 2 + sz A)))))
  | .mu A B, x, n => .ex n (.ex (n + 1) (fan (.eq (.mul (.var n) (.var (n + 1))) (.var x))
      (fan (comp A n (n + 2)) (comp B (n + 1) (n + 2 + sz A)))))
  | .sb A B, x, n => .ex n (.ex (n + 1) (fan (.eq (.add (.var x) (.var (n + 1))) (.var n))
      (fan (comp A (n + 1) (n + 2)) (comp B n (n + 2 + sz A)))))
  | .dv A B, x, n => .ex n (.ex (n + 1) (fan (.eq (.mul (.var x) (.var (n + 1))) (.var n))
      (fan (comp A (n + 1) (n + 2)) (comp B n (n + 2 + sz A)))))
  | .nd A B, x, n => .imp (comp A x n) (comp B x (n + sz A)).neg

section
variable {D : Type} [CommSemiring D] [LT D]
@[simp] lemma St_fan (φ ψ : Fml) (ρ : ℕ → D) : St (fan φ ψ) ρ ↔ St φ ρ ∧ St ψ ρ := by
  simp only [fan, St_neg, St_imp]; tauto
lemma comp_sem (A : TP) : ∀ (x n : ℕ) (ρ : ℕ → D), x < n → (St (comp A x n) ρ ↔ sem A (ρ x)) := by
  induction A with
  | zr => intro x n ρ _; rfl
  | su A hA =>
    intro x n ρ hx
    have e1 : x ≠ n := by omega
    simp only [comp, sem, St_ex, St_fan, St_eq, ev_succ, ev_var, hA n (n + 1) _ (by omega), Function.update_self,
      Function.update_of_ne e1]
  | up A hA =>
    intro x n ρ hx
    have e1 : x ≠ n := by omega
    simp only [comp, sem, St_ex, St_fan, St_eq, ev_succ, ev_var, hA n (n + 1) _ (by omega), Function.update_self,
      Function.update_of_ne e1]
  | ad A B hA hB =>
    intro x n ρ hx
    have e1 : x ≠ n := by omega
    have e2 : x ≠ n + 1 := by omega
    have e3 : n ≠ n + 1 := by omega
    simp only [comp, sem, St_ex, St_fan, St_eq, ev_add, ev_var, hA n (n + 2) _ (by omega),
      hB (n + 1) (n + 2 + sz A) _ (by omega), Function.update_self, Function.update_of_ne e1, Function.update_of_ne e2,
      Function.update_of_ne e3]
  | mu A B hA hB =>
    intro x n ρ hx
    have e1 : x ≠ n := by omega
    have e2 : x ≠ n + 1 := by omega
    have e3 : n ≠ n + 1 := by omega
    simp only [comp, sem, St_ex, St_fan, St_eq, ev_mul, ev_var, hA n (n + 2) _ (by omega),
      hB (n + 1) (n + 2 + sz A) _ (by omega), Function.update_self, Function.update_of_ne e1, Function.update_of_ne e2,
      Function.update_of_ne e3]
  | sb A B hA hB =>
    intro x n ρ hx
    have e1 : x ≠ n := by omega
    have e2 : x ≠ n + 1 := by omega
    have e3 : n ≠ n + 1 := by omega
    simp only [comp, sem, St_ex, St_fan, St_eq, ev_add, ev_var, hA (n + 1) (n + 2) _ (by omega),
      hB n (n + 2 + sz A) _ (by omega), Function.update_self, Function.update_of_ne e1, Function.update_of_ne e2,
      Function.update_of_ne e3]
    exact exists_comm
  | dv A B hA hB =>
    intro x n ρ hx
    have e1 : x ≠ n := by omega
    have e2 : x ≠ n + 1 := by omega
    have e3 : n ≠ n + 1 := by omega
    simp only [comp, sem, St_ex, St_fan, St_eq, ev_mul, ev_var, hA (n + 1) (n + 2) _ (by omega),
      hB n (n + 2 + sz A) _ (by omega), Function.update_self, Function.update_of_ne e1, Function.update_of_ne e2,
      Function.update_of_ne e3]
    exact exists_comm
  | nd A B hA hB =>
    intro x n ρ hx
    simp only [comp, sem, St_imp, St_neg, hA x n _ hx, hB x (n + sz A) _ (by omega)]
    tauto
end

lemma comp_free (A : TP) : ∀ (x n v : ℕ), v ∈ (comp A x n).free → v = x := by
  induction A with
  | zr => intro x n v hv; simpa [comp, Fml.free, Tm.vars] using hv
  | su A hA =>
    intro x n v hv
    simp only [comp, Fml.ex, Fml.neg, fan, Fml.free, Tm.vars, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      List.mem_singleton, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hv
    obtain ⟨(h | h) | h, h'⟩ := hv
    · exact absurd h h'
    · exact h
    · exact absurd (hA _ _ _ h) h'
  | up A hA =>
    intro x n v hv
    simp only [comp, Fml.ex, Fml.neg, fan, Fml.free, Tm.vars, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      List.mem_singleton, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hv
    obtain ⟨(h | h) | h, h'⟩ := hv
    · exact h
    · exact absurd h h'
    · exact absurd (hA _ _ _ h) h'
  | nd A B hA hB =>
    intro x n v hv
    simp only [comp, Fml.neg, Fml.free, Set.mem_union, Set.mem_empty_iff_false, or_false] at hv
    exact hv.elim (hA _ _ _) (hB _ _ _)
  | ad A B hA hB | mu A B hA hB | sb A B hA hB | dv A B hA hB =>
    intro x n v hv
    simp only [comp, Fml.ex, Fml.neg, fan, Fml.free, Tm.vars, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      List.mem_append, List.mem_singleton, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hv
    obtain ⟨⟨((h | h) | h) | h | h, h1⟩, h2⟩ := hv
    all_goals first
      | exact h
      | exact absurd h h1
      | exact absurd h h2
      | exact absurd (hA _ _ _ h) h1
      | exact absurd (hA _ _ _ h) h2
      | exact absurd (hB _ _ _ h) h1
      | exact absurd (hB _ _ _ h) h2

lemma comp_bound (A : TP) : ∀ (x n : ℕ), (∀ v ∈ (comp A x n).bound, n ≤ v ∧ v < n + sz A) ∧
    (comp A x n).bound.Nodup := by
  induction A with
  | zr => intro x n; simp [comp, Fml.bound]
  | su A hA | up A hA =>
    intro x n
    obtain ⟨h1, h2⟩ := hA n (n + 1)
    simp only [comp, Fml.ex, Fml.neg, fan, Fml.bound, List.nil_append, List.append_nil, List.nodup_cons, List.mem_cons, sz]
    refine ⟨?_, fun h => ?_, h2⟩
    · rintro v (rfl | h)
      · omega
      · have := h1 v h; omega
    · have := h1 _ h; omega
  | nd A B hA hB =>
    intro x n
    obtain ⟨h1, h2⟩ := hA x n
    obtain ⟨h3, h4⟩ := hB x (n + sz A)
    simp only [comp, Fml.neg, Fml.bound, List.append_nil, List.nodup_append, List.mem_append, sz]
    refine ⟨?_, h2, h4, ?_⟩
    · rintro v (h | h)
      · have := h1 v h; omega
      · have := h3 v h; omega
    · intro a ha b hb
      have := h1 a ha
      have := h3 b hb
      omega
  | ad A B hA hB | mu A B hA hB =>
    intro x n
    obtain ⟨h1, h2⟩ := hA n (n + 2)
    obtain ⟨h3, h4⟩ := hB (n + 1) (n + 2 + sz A)
    simp only [comp, Fml.ex, Fml.neg, fan, Fml.bound, List.nil_append, List.append_nil, List.nodup_cons, List.mem_cons,
      List.nodup_append, List.mem_append, sz]
    refine ⟨?_, ?_, ?_, h2, h4, ?_⟩
    · rintro v (rfl | rfl | h | h)
      · omega
      · omega
      · have := h1 v h; omega
      · have := h3 v h; omega
    · rintro (h | h | h)
      · omega
      · have := h1 _ h; omega
      · have := h3 _ h; omega
    · rintro (h | h)
      · have := h1 _ h; omega
      · have := h3 _ h; omega
    · intro a ha b hb
      have := h1 a ha
      have := h3 b hb
      omega
  | sb A B hA hB | dv A B hA hB =>
    intro x n
    obtain ⟨h1, h2⟩ := hA (n + 1) (n + 2)
    obtain ⟨h3, h4⟩ := hB n (n + 2 + sz A)
    simp only [comp, Fml.ex, Fml.neg, fan, Fml.bound, List.nil_append, List.append_nil, List.nodup_cons, List.mem_cons,
      List.nodup_append, List.mem_append, sz]
    refine ⟨?_, ?_, ?_, h2, h4, ?_⟩
    · rintro v (rfl | rfl | h | h)
      · omega
      · omega
      · have := h1 v h; omega
      · have := h3 v h; omega
    · rintro (h | h | h)
      · omega
      · have := h1 _ h; omega
      · have := h3 _ h; omega
    · rintro (h | h)
      · have := h1 _ h; omega
      · have := h3 _ h; omega
    · intro a ha b hb
      have := h1 a ha
      have := h3 b hb
      omega

lemma comp_flat (A : TP) : ∀ (x n : ℕ), (comp A x n).IsFlat := by
  induction A with
  | zr => intro x n; simp [comp, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple]
  | su A hA | up A hA =>
    intro x n; simp [comp, Fml.ex, Fml.neg, fan, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple, hA]
  | nd A B hA hB | ad A B hA hB | mu A B hA hB | sb A B hA hB | dv A B hA hB =>
    intro x n; simp [comp, Fml.ex, Fml.neg, fan, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple, hA, hB]

/-- larger end of an edge -/
def top (e : ℕ × ℕ) : ℕ := max e.1 e.2

lemma comp_edges (A : TP) : ∀ (x n : ℕ), x < n →
    (∀ e ∈ (comp A x n).edges, e.1 ≠ e.2 ∧ n ≤ top e ∧ top e < n + sz A) ∧ ((comp A x n).edges.map top).Nodup := by
  have ap : ∀ (L M : List (ℕ × ℕ)) (a b c : ℕ), a ≤ b → b ≤ c →
      ((∀ e ∈ L, e.1 ≠ e.2 ∧ a ≤ top e ∧ top e < b) ∧ (L.map top).Nodup) →
      ((∀ e ∈ M, e.1 ≠ e.2 ∧ b ≤ top e ∧ top e < c) ∧ (M.map top).Nodup) →
      ((∀ e ∈ L ++ M, e.1 ≠ e.2 ∧ a ≤ top e ∧ top e < c) ∧ ((L ++ M).map top).Nodup) := by
    rintro L M a b c hab hbc ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun e he => ?_, ?_⟩
    · rcases List.mem_append.1 he with h | h
      · have := h1 e h; exact ⟨this.1, this.2.1, by omega⟩
      · have := h3 e h; exact ⟨this.1, by omega, this.2.2⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨h2, h4, ?_⟩
      intro u hu v hv
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hu
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 hv
      have := h1 e he
      have := h3 e' he'
      omega
  have one : ∀ (u v n : ℕ), u ≠ v → max u v = n →
      ((∀ e ∈ [(u, v)], e.1 ≠ e.2 ∧ n ≤ top e ∧ top e < n + 1) ∧ (([(u, v)] : List (ℕ × ℕ)).map top).Nodup) := by
    intro u v n h1 h2
    refine ⟨fun e he => ?_, by simp⟩
    rw [List.mem_singleton] at he
    subst he
    exact ⟨h1, by simp only [top]; omega, by simp only [top]; omega⟩
  induction A with
  | zr => intro x n _; simp [comp, Fml.edges, Tm.vars]
  | su A hA =>
    intro x n hx
    have e : (comp (.su A) x n).edges = [(n, x)] ++ (comp A n (n + 1)).edges := by
      simp [comp, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
    rw [e]
    have := ap _ _ n (n + 1) (n + 1 + sz A) (by omega) (by omega) (one n x n (by omega) (by omega)) (hA n (n + 1) (by omega))
    rwa [show n + 1 + sz A = n + sz (.su A) by simp only [sz]; omega] at this
  | up A hA =>
    intro x n hx
    have e : (comp (.up A) x n).edges = [(x, n)] ++ (comp A n (n + 1)).edges := by
      simp [comp, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
    rw [e]
    have := ap _ _ n (n + 1) (n + 1 + sz A) (by omega) (by omega) (one x n n (by omega) (by omega)) (hA n (n + 1) (by omega))
    rwa [show n + 1 + sz A = n + sz (.up A) by simp only [sz]; omega] at this
  | nd A B hA hB =>
    intro x n hx
    have e : (comp (.nd A B) x n).edges = (comp A x n).edges ++ (comp B x (n + sz A)).edges := by
      simp [comp, Fml.neg, Fml.edges]
    rw [e]
    have := ap _ _ n (n + sz A) (n + sz A + sz B) (by omega) (by omega) (hA x n hx) (hB x (n + sz A) (by omega))
    rwa [show n + sz A + sz B = n + sz (.nd A B) by simp only [sz]; omega] at this
  | ad A B hA hB =>
    intro x n hx
    have e : (comp (.ad A B) x n).edges = [(n, x)] ++ ([(n + 1, x)] ++ ((comp A n (n + 2)).edges ++
        (comp B (n + 1) (n + 2 + sz A)).edges)) := by
      simp [comp, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
    rw [e]
    have := ap _ _ n (n + 1) (n + 2 + sz A + sz B) (by omega) (by omega) (one n x n (by omega) (by omega))
      (ap _ _ (n + 1) (n + 2) (n + 2 + sz A + sz B) (by omega) (by omega) (one (n + 1) x (n + 1) (by omega) (by omega))
      (ap _ _ (n + 2) (n + 2 + sz A) (n + 2 + sz A + sz B) (by omega) (by omega) (hA n (n + 2) (by omega))
        (hB (n + 1) (n + 2 + sz A) (by omega))))
    rwa [show n + 2 + sz A + sz B = n + sz (.ad A B) by simp only [sz]; omega] at this
  | mu A B hA hB =>
    intro x n hx
    have e : (comp (.mu A B) x n).edges = [(n, x)] ++ ([(n + 1, x)] ++ ((comp A n (n + 2)).edges ++
        (comp B (n + 1) (n + 2 + sz A)).edges)) := by
      simp [comp, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
    rw [e]
    have := ap _ _ n (n + 1) (n + 2 + sz A + sz B) (by omega) (by omega) (one n x n (by omega) (by omega))
      (ap _ _ (n + 1) (n + 2) (n + 2 + sz A + sz B) (by omega) (by omega) (one (n + 1) x (n + 1) (by omega) (by omega))
      (ap _ _ (n + 2) (n + 2 + sz A) (n + 2 + sz A + sz B) (by omega) (by omega) (hA n (n + 2) (by omega))
        (hB (n + 1) (n + 2 + sz A) (by omega))))
    rwa [show n + 2 + sz A + sz B = n + sz (.mu A B) by simp only [sz]; omega] at this
  | sb A B hA hB =>
    intro x n hx
    have e : (comp (.sb A B) x n).edges = [(x, n)] ++ ([(n + 1, n)] ++ ((comp A (n + 1) (n + 2)).edges ++
        (comp B n (n + 2 + sz A)).edges)) := by
      simp [comp, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
    rw [e]
    have := ap _ _ n (n + 1) (n + 2 + sz A + sz B) (by omega) (by omega) (one x n n (by omega) (by omega))
      (ap _ _ (n + 1) (n + 2) (n + 2 + sz A + sz B) (by omega) (by omega) (one (n + 1) n (n + 1) (by omega) (by omega))
      (ap _ _ (n + 2) (n + 2 + sz A) (n + 2 + sz A + sz B) (by omega) (by omega) (hA (n + 1) (n + 2) (by omega))
        (hB n (n + 2 + sz A) (by omega))))
    rwa [show n + 2 + sz A + sz B = n + sz (.sb A B) by simp only [sz]; omega] at this
  | dv A B hA hB =>
    intro x n hx
    have e : (comp (.dv A B) x n).edges = [(x, n)] ++ ([(n + 1, n)] ++ ((comp A (n + 1) (n + 2)).edges ++
        (comp B n (n + 2 + sz A)).edges)) := by
      simp [comp, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
    rw [e]
    have := ap _ _ n (n + 1) (n + 2 + sz A + sz B) (by omega) (by omega) (one x n n (by omega) (by omega))
      (ap _ _ (n + 1) (n + 2) (n + 2 + sz A + sz B) (by omega) (by omega) (one (n + 1) n (n + 1) (by omega) (by omega))
      (ap _ _ (n + 2) (n + 2 + sz A) (n + 2 + sz A + sz B) (by omega) (by omega) (hA (n + 1) (n + 2) (by omega))
        (hB n (n + 2 + sz A) (by omega))))
    rwa [show n + 2 + sz A + sz B = n + sz (.dv A B) by simp only [sz]; omega] at this

/-- a graph in which every vertex has at most one smaller neighbour has no cycle -/
lemma forest (H : SimpleGraph ℕ) (h : ∀ u v w, v < u → w < u → H.Adj u v → H.Adj u w → v = w) : H.IsAcyclic := by
  intro a p hp
  have hne : p.support ≠ [] := p.support_ne_nil
  obtain ⟨m, hm, hmax⟩ : ∃ m ∈ p.support, ∀ v ∈ p.support, v ≤ m := by
    obtain ⟨m, hm, hmax⟩ := p.support.toFinset.exists_max_image id ⟨a, by simp⟩
    exact ⟨m, by simpa using hm, fun v hv => hmax v (by simpa using hv)⟩
  have hq := hp.rotate hm
  have hsup : ∀ v ∈ (p.rotate m hm).support, v ≤ m := fun v hv => hmax v (by
    simpa using (SimpleGraph.Walk.mem_support_rotate_iff (h := hm)).1 hv)
  have a1 := (p.rotate m hm).adj_snd hq.not_nil
  have a2 := ((p.rotate m hm).adj_penultimate hq.not_nil).symm
  have l1 := hsup _ ((p.rotate m hm).getVert_mem_support 1)
  have l2 := hsup _ ((p.rotate m hm).getVert_mem_support ((p.rotate m hm).length - 1))
  exact hq.snd_ne_penultimate (h m _ _ (lt_of_le_of_ne l1 a1.ne') (lt_of_le_of_ne l2 a2.ne') a1 a2)

lemma acyc_of (φ : Fml) (h1 : ∀ e ∈ φ.edges, e.1 ≠ e.2) (h2 : (φ.edges.map top).Nodup) : φ.IsAcyclic := by
  let tp : Sym2 ℕ → ℕ := Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩
  have e : φ.undirected.map tp = φ.edges.map top := by
    rw [Fml.undirected, List.map_map]; rfl
  have h3 : (φ.undirected.map tp).Nodup := by rw [e]; exact h2
  refine ⟨?_, h3.of_map, forest _ ?_⟩
  · intro s hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    exact h1 e he
  · intro u v w hv hw a b
    have a' : s(u, v) ∈ φ.undirected := ((SimpleGraph.fromEdgeSet_adj _).1 a).1
    have b' : s(u, w) ∈ φ.undirected := ((SimpleGraph.fromEdgeSet_adj _).1 b).1
    have h4 : tp s(u, v) = tp s(u, w) := by
      show max u v = max u w
      omega
    have h5 := List.inj_on_of_nodup_map h3 a' b' h4
    have h6 := Sym2.eq_iff.1 h5
    rcases h6 with h6 | h6
    · exact h6.2
    · exact h6.2.trans h6.1

/-- the sentence `A` holds of `0` -/
def sen (A : TP) : Fml := .ex 0 (fan (.eq (.var 0) .zero) (comp A 0 1))

lemma sen_sem {D : Type} [CommSemiring D] [LT D] (A : TP) (ρ : ℕ → D) : St (sen A) ρ ↔ sem A (0 : D) := by
  simp only [sen, St_ex, St_fan, St_eq, ev_var, ev_zero, comp_sem A 0 1 _ (by omega), Function.update_self,
    exists_eq_left]
lemma sen_good (A : TP) : (sen A).IsSentence ∧ (sen A).IsRectified ∧ (sen A).IsFlat ∧ (sen A).IsAcyclic := by
  have hf : (sen A).free = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun v hv => ?_
    simp only [sen, Fml.ex, Fml.neg, fan, Fml.free, Tm.vars, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq,
      List.mem_singleton, List.not_mem_nil, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false] at hv
    exact hv.2 (hv.1.elim id (comp_free _ _ _ _))
  have he : (sen A).edges = (comp A 0 1).edges := by simp [sen, Fml.ex, Fml.neg, fan, Fml.edges, Tm.vars]
  have hb : (sen A).bound = 0 :: (comp A 0 1).bound := by simp [sen, Fml.ex, Fml.neg, fan, Fml.bound]
  obtain ⟨h1, h2⟩ := comp_edges A 0 1 (by omega)
  obtain ⟨h3, h4⟩ := comp_bound A 0 1
  refine ⟨hf, ⟨?_, fun v _ => by rw [hf]; exact Set.notMem_empty v⟩, ?_, acyc_of _ ?_ ?_⟩
  · rw [hb, List.nodup_cons]; exact ⟨fun h => by have := h3 0 h; omega, h4⟩
  · simp [sen, Fml.ex, Fml.neg, fan, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple, comp_flat]
  · rw [he]; exact fun e h => (h1 e h).1
  · rw [he]; exact h2
end OMA.Y451072c2

namespace OMA.Y451072c2
open Filter
open OMA.S_mo_451072_c2
open OMA.X451072c2

/-! Part E. The sentence. -/

lemma tra_cut : Tra (cut BB BB_good) U (fun d g => Rep d g) (Bd BB) where
  ex := Rep.ex
  bd := Rep.bd
  mk1 := Rep.mk'
  eq := Rep.eq_iff
  add := Rep.add
  mul := Rep.mul
  zero := Rep.zero
  one := Rep.one
  cong := fun {d f g} r h => (show d.1 = (f : G) from r).trans (Germ.coe_eq.2 h)
  le := Bd.le
  exp := by
    rintro f ⟨i, hi⟩
    refine ⟨i + 1, ?_⟩
    filter_upwards [hi, BB_exp i] with n h1 h2
    exact (Nat.pow_lt_pow_right (by norm_num) h1).trans_le h2

lemma tra_nat : Tra ℕ (pure 0) (fun d g => g 0 = d) (fun _ => True) where
  ex := fun d => ⟨fun _ => d, rfl⟩
  bd := fun _ => trivial
  mk1 := fun {g} _ => ⟨g 0, rfl⟩
  eq := by rintro _ _ f g rfl rfl; simp
  add := by rintro _ _ f g rfl rfl; rfl
  mul := by rintro _ _ f g rfl rfl; rfl
  zero := rfl
  one := rfl
  cong := by rintro _ f g rfl h; simpa using h.symm
  le := fun _ _ => trivial
  exp := fun _ => trivial

/-- `n` universal quantifiers -/
def alls : ℕ → Fq → Fq
  | 0, p => p
  | n + 1, p => alls n (.all p)
lemma alls_Sc (h : ℕ) (n : ℕ) : ∀ (p : Fq) (d : ℕ), Sc h (d + n) p → Sc h d (alls n p) := by
  induction n with
  | zero => intro p d hp; exact hp
  | succ n ih => intro p d hp; exact ih (.all p) d hp
lemma alls_t {D : Type} [CommSemiring D] (n : ℕ) : ∀ p : Fq, (∀ ρ : ℕ → D, satq p ρ) → ∀ ρ : ℕ → D, satq (alls n p) ρ := by
  induction n with
  | zero => intro p hp; exact hp
  | succ n ih => intro p hp; exact ih (.all p) fun ρ d => hp _
lemma alls_f {D : Type} [CommSemiring D] (n : ℕ) : ∀ p : Fq, (∀ ρ : ℕ → D, ¬ satq p ρ) →
    ∀ ρ : ℕ → D, ¬ satq (alls n p) ρ := by
  induction n with
  | zero => intro p hp; exact hp
  | succ n ih => intro p hp; exact ih (.all p) fun ρ h => hp _ (h 0)

lemma sen_iff {D : Type} [CommSemiring D] [LT D] {V : Ultrafilter ℕ} {R : D → (ℕ → ℕ) → Prop} {Bo : (ℕ → ℕ) → Prop}
    (t : Tra D V R Bo) {h : ℕ} {p : Fq} (hp : Sc h 0 p) (ρ : ℕ → D) :
    St (sen (Tq h 0 p)) ρ ↔ satq p (fun _ => (0 : D)) := by
  rw [sen_sem]
  refine Tq_sem t p 0 _ (fun _ _ => 0) 0 hp (fun _ => t.zero) ?_
  have : (fun n : ℕ => cod (2 * h) (Finset.Ico 3 (0 + 3)) (fun c => (fun _ _ => 0 : ℕ → ℕ → ℕ) (0 + 2 - c) n)) =
      fun _ => 0 := by
    funext n; simp [cod]
  rw [this]; exact t.zero

theorem nat_PA (ψ : Fml) (hψ : PA ψ) : natStr.Models ψ := by
  suffices key : ∀ ρ : ℕ → ℕ, St ψ ρ from key
  intro ρ
  cases hψ with
  | succ_ne_zero => simp
  | succ_inj => simp
  | add_zero => simp
  | add_succ => simp [add_assoc]
  | mul_zero => simp
  | mul_succ => simp [mul_add]
  | lt_elim =>
    simp only [St_imp, St_lt, St_ex, St_eq, ev_var, ev_add, ev_succ]
    intro h
    exact ⟨ρ 1 - ρ 0 - 1, by simp; omega⟩
  | lt_intro =>
    simp only [St_imp, St_lt, St_ex, St_eq, ev_var, ev_add, ev_succ]
    rintro ⟨d, hd⟩
    simp at hd; omega
  | induction φ v =>
    rw [St_imp, St_imp, St_all, St_all, satSubst φ .zero v (fun _ _ _ _ => rfl)]
    intro h0 hs d
    induction d with
    | zero => exact h0
    | succ d ih =>
      have h1 : St (φ.subst v (.succ (.var v))) (Function.update ρ v d) := hs d ih
      rw [satSubst φ (.succ (.var v)) v (fun ρ w d hw => by simp [Function.update_of_ne hw.symm])] at h1
      simpa only [Function.update_idem, ev_succ, ev_var, Function.update_self] using h1


theorem final : ∃ φ : Fml, φ.IsSentence ∧ φ.IsRectified ∧ φ.IsFlat ∧ φ.IsAcyclic ∧ natStr.Models φ ∧
    ¬ PAEntails φ ∧ ¬ PAEntails φ.neg := by
  obtain ⟨g, hup, hg⟩ := RX_sg
  have ntrue : ∀ ρ : ℕ → ℕ, sat (Fm.all (exx g)) ρ := by
    intro ρ n
    rw [sat_exx]
    obtain ⟨y, hy⟩ := RR_ex n
    exact ⟨y, (hg _).2 hy⟩
  have cfalse : ∀ ρ : ℕ → cut BB BB_good, ¬ sat (Fm.all (exx g)) ρ := by
    intro ρ hs
    obtain ⟨a, ha⟩ := Rep.mk' (h := BB_good) id_bd
    have h1 := hs a
    rw [sat_exx] at h1
    obtain ⟨y, hy⟩ := h1
    obtain ⟨f, hf⟩ := Rep.env ρ
    obtain ⟨k, hk⟩ := Rep.ex y
    have h2 := hup BB BB_good _ _ (Rep.cons (Rep.cons hf ha) hk) hy
    obtain ⟨i, hi⟩ := hk.bd
    obtain ⟨n, h3, h4⟩ := (h2.and hi).exists
    have h5 : RX n (k n) := (hg _).1 h3
    have := YY_le h5
    have := BB_le i n
    omega
  obtain ⟨N, h0, hS⟩ := Sc_ex (tr (Fm.all (exx g)))
  have hS' : Sc (h0 + N) 0 (alls N (tr (Fm.all (exx g)))) :=
    alls_Sc _ N _ 0 (by rw [Nat.zero_add]; exact hS N le_rfl _ le_rfl)
  obtain ⟨g1, g2, g3, g4⟩ := sen_good (Tq (h0 + N) 0 (alls N (tr (Fm.all (exx g)))))
  have hm : natStr.Models (sen (Tq (h0 + N) 0 (alls N (tr (Fm.all (exx g)))))) := fun ρ =>
    (sen_iff (D := ℕ) tra_nat hS' ρ).2 (alls_t N _ (fun ρ => (satq_tr tra_nat _ ρ).2 (ntrue ρ)) _)
  refine ⟨_, g1, g2, g3, g4, hm, fun hE => ?_, fun hE => ?_⟩
  · have h1 := hE (str (cut BB BB_good)) (cut_PA BB_good BB_ind) (fun _ => (0 : cut BB BB_good))
    exact alls_f N _ (fun ρ h => cfalse ρ ((satq_tr tra_cut _ ρ).1 h)) _ ((sen_iff tra_cut hS' _).1 h1)
  · exact hE natStr nat_PA (fun _ => (0 : ℕ)) (hm _)
end OMA.Y451072c2

theorem OMA.solution : type_of% @OMA.S_mo_451072_c2.main := by
  exact OMA.Y451072c2.final
