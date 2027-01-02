import OMAReductions.R_mo_179790_R2_H2_R2
import Mathlib

/-!
# Products and the fixed point property: finite height and finite diameter, or no infinite chain and no infinite antichain

A partially ordered set has the fixed point property if every order-preserving map to itself has a fixed point. It is
asked whether P x Q has this property whenever P and Q have it. This file proves it in two cases.
1. One factor has finite height (one number bounds the size of all chains) and one factor, the same or the other, has
   finite diameter (one number bounds the length of the paths of comparable points needed to join any two points).
2. One factor has no infinite chain and the other has no infinite antichain.

Earlier work. Roddy (Fixed points and products, Order 11 (1994), 11-14) proved the case of finite factors, and in
Order 19 (2002), 319-326, the case of a factor of width at most three. Li and Milner (From finite posets to chain
complete posets having no infinite antichain, Order 12 (1995), 159-171) proved the case where one factor has
suprema and infima of all nonempty chains and has no infinite antichain. Duffus and Sauer (Order 4 (1987), 221-231) treated factors with a monotone
choice of fixed points. In case 1 neither factor needs to be free of infinite antichains; in case 2 the factor without
infinite antichains need not be chain complete.

The proof follows the path argument of Niederle (Strengthened fixed point property and products in ordered sets,
Math. Slovaca 57 (2007), 313-320, Theorem 4), who builds on Roddy. Let H be a monotone map of P x Q, and let F_y be its
first coordinate at y. Take a fixed point y of z -> second coordinate of H (F_z^k a, z), and a path from a to a fixed
point of F_y. The path is shortened one step at a time. Niederle uses a monotone choice of retractions; here each
shortening uses up a fixed number of iterates of F instead, and k is chosen large enough at the start. In case 2 the
number of iterates is bounded because only finitely many monotone orbits start at a given point.

CREDIT
Proof and Lean text of the parts by GPT-6.3 Astra; split, statement and assembly by Claude Opus 5.6.
-/

namespace Fpx
open OMA.S_mo_179790 Function Set Filter

variable {P Q : Type} [PartialOrder P] [PartialOrder Q]

/-- Lemma 2, upward case: a fixed point above a point that goes up. -/
theorem up {X : Type} [PartialOrder X] (fp : FPP X) (T : X →o X) (u : X) (hu : u ≤ T u) :
    ∃ x, u ≤ x ∧ T x = x := by
  classical
  obtain ⟨x, hx⟩ := fp ⟨fun x => if u ≤ x then T x else u, fun x y h => by
    dsimp only
    split_ifs with a b b
    exacts [T.monotone h, (b (a.trans h)).elim, hu.trans (T.monotone b), le_rfl]⟩
  change ite _ _ _ = x at hx
  split_ifs at hx with e
  exacts [⟨x, e, hx⟩, (e hx.le).elim]

/-- Lemma 2: a point that goes up or down has a comparable fixed point. -/
theorem move (fp : FPP Q) (T : Q →o Q) (u : Q) (hu : u ≤ T u ∨ T u ≤ u) :
    ∃ x, (u ≤ x ∨ x ≤ u) ∧ T x = x :=
  hu.elim (fun h => (up fp T u h).imp fun _ k => ⟨.inl k.1, k.2⟩) fun h =>
    (up (X := Qᵒᵈ) (fun g => fp (OrderHom.dual.symm g)) T.dual u h).imp fun _ k => ⟨.inr k.1, k.2⟩

theorem cmp {α β : Type} [Preorder α] [Preorder β] (F : α →o β →o β) {y z : α} {b : β} (hy : F y b = b)
    (e : y ≤ z ∨ z ≤ y) : b ≤ F z b ∨ F z b ≤ b :=
  e.imp (fun l => hy.ge.trans (F.monotone l b)) (fun l => (F.monotone l b).trans hy.le)

/-- A path of `n` steps (repetitions allowed) between comparable points. -/
def Pth : ℕ → P → P → Prop
  | 0, x, y => x = y
  | n+1, x, z => ∃ y, (x ≤ y ∨ y ≤ x) ∧ Pth n y z

theorem Pth.snoc : ∀ {n : ℕ} {x y z : P}, Pth n x y → y ≤ z ∨ z ≤ y → Pth (n+1) x z
  | 0, _, _, _, rfl, e => ⟨_, e, rfl⟩
  | _+1, _, _, _, ⟨_, h, p⟩, e => ⟨_, h, p.snoc e⟩

theorem Pth.map {f : P → P} (hf : Monotone f) : ∀ {n : ℕ} {x y : P}, Pth n x y → Pth n (f x) (f y)
  | 0, _, _, rfl => rfl
  | _+1, _, _, ⟨_, h, p⟩ => ⟨_, h.imp (hf ·) (hf ·), p.map hf⟩

theorem cv (h : ∃ d : ℕ, ∀ a b : P, ∃ p : ℕ → P, p 0 = a ∧ p d = b ∧ ∀ i < d, p i ≤ p (i + 1) ∨ p (i + 1) ≤ p i) :
    ∃ d, ∀ a b : P, Pth d a b :=
  h.imp fun d hd a b => by
    obtain ⟨p, rfl, rfl, e⟩ := hd a b
    clear hd
    induction d with
    | zero => exact rfl
    | succ d ih => exact (ih fun i hi => e i (by omega)).snoc (e d (by omega))

variable (H : P × Q →o P × Q)

def slice : Q →o P →o P :=
  OrderHom.curry ⟨fun p => (H (p.2, p.1)).1, fun _ _ h => (H.monotone ⟨h.2, h.1⟩).1⟩

theorem itm (k : ℕ) {a c : P} {y z : Q} (hac : a ≤ c) (hyz : y ≤ z) : (slice H y)^[k] a ≤ (slice H z)^[k] c :=
  ((slice H y).monotone.iterate k hac).trans
    ((slice H y).monotone.iterate_le_of_le ((slice H).monotone hyz) k c)

/-- Lemma 4. Both arguments of the auxiliary map vary monotonically. -/
def aux (k : ℕ) : P →o Q →o Q :=
  OrderHom.curry ⟨fun p => (H ((slice H p.2)^[k] p.1, p.2)).2, fun _ _ h =>
    (H.monotone (Prod.mk_le_mk.2 ⟨itm H k h.1 h.2, h.2⟩)).2⟩

/-- One uniform exponent and an admissible set of new endpoints for each admissible set of old endpoints. -/
def Step (W : Set P → Prop) : Prop :=
  ∀ s, W s → ∃ h t, W t ∧ ∀ b ∈ s, ∀ z, b ≤ slice H z b ∨ slice H z b ≤ b →
    (slice H z)^[h] b ∈ t ∧ slice H z ((slice H z)^[h] b) = (slice H z)^[h] b

/-- Lemma 5. The exponent is chosen before the path; each shortening spends `h` iterates. -/
theorem short (fq : FPP Q) (W : Set P → Prop) (st : Step H W) : ∀ d s, W s → ∃ k, ∀ a y, ∀ b ∈ s,
    Pth d a b → slice H y b = b → aux H k a y = y → ∃ p, H p = p
  | 0, _, _ => ⟨0, fun a y b _ p fb hy => by
      obtain rfl : a = b := p
      exact ⟨(a, y), Prod.ext fb hy⟩⟩
  | d+1, s, hs => by
    obtain ⟨h, t, ht, next⟩ := st s hs
    obtain ⟨k, ih⟩ := short fq W st d t ht
    refine ⟨k+h, fun a y b hb ⟨c, e, p⟩ fb hy => ?_⟩
    obtain ⟨z, yz, fz⟩ := move fq _ y (cmp _ hy e)
    obtain ⟨hc, fc⟩ := next b hb z (cmp _ fb yz)
    refine ih _ z _ hc (p.map ((slice H z).monotone.iterate h)) fc ?_
    change (H ((slice H z)^[k+h] c, z)).2 = z at fz
    rwa [iterate_add_apply] at fz

/-- Read a path of parameters forwards, carrying an admissible set of possible endpoints. -/
theorem lift (W : Set P → Prop) (st : Step H W) : ∀ d s, W s → ∃ t, W t ∧ ∀ w y, Pth d w y → ∀ b ∈ s,
    slice H w b = b → ∃ c ∈ t, Pth d b c ∧ slice H y c = c
  | 0, s, hs => ⟨s, hs, fun _ _ p b hb e => ⟨b, hb, rfl, p ▸ e⟩⟩
  | d+1, s, hs => by
    obtain ⟨h, t, ht, next⟩ := st s hs
    obtain ⟨u, hu, ih⟩ := lift W st d t ht
    refine ⟨u, hu, fun w y ⟨v, e, p⟩ b hb fb => ?_⟩
    have m := cmp _ fb e
    obtain ⟨hc, fc⟩ := next b hb v m
    obtain ⟨c, hc, q, fc⟩ := ih v y p _ hc fc
    exact ⟨c, hc, ⟨_, m.imp (fun l => (slice H v).monotone.monotone_iterate_of_le_map l (Nat.zero_le h))
      (fun l => (slice H v).monotone.antitone_iterate_of_map_le l (Nat.zero_le h)), q⟩, fc⟩

/-- Lemma 6. The path may depend on the fixed point of the auxiliary map. -/
theorem key (fq : FPP Q) (W : Set P → Prop) (st : Step H W) (d : ℕ) (s : Set P) (hs : W s) (a : P)
    (ends : ∀ y, ∃ b ∈ s, Pth d a b ∧ slice H y b = b) : ∃ p, H p = p := by
  obtain ⟨k, fin⟩ := short H fq W st d s hs
  obtain ⟨y, hy⟩ := fq (aux H k a)
  obtain ⟨b, hb, p, fb⟩ := ends y
  exact fin a y b hb p fb hy

theorem viaQ (fq : FPP Q) (W : Set P → Prop) (st : Step H W) (d : ℕ) (w : Q) (a : P) (hW : W {a})
    (ha : slice H w a = a) (paths : ∀ y, Pth d w y) : ∃ p, H p = p := by
  obtain ⟨t, ht, ends⟩ := lift H W st d _ hW
  exact key H fq W st d t ht a fun y => ends w y (paths y) a rfl ha

/-- Lemma 3. A repetition in a monotone orbit forces a stationary step. -/
theorem stable {h : ℕ} (bound : ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h)
    (f : P →o P) (b : P) (cm : b ≤ f b ∨ f b ≤ b) : f (f^[h] b) = f^[h] b := by
  classical
  by_contra ne
  have dir : Monotone (fun i => f^[i] b) ∨ Antitone (fun i => f^[i] b) :=
    cm.imp f.monotone.monotone_iterate_of_le_map f.monotone.antitone_iterate_of_map_le
  have moves : ∀ r ≤ h, f^[r+1] b ≠ f^[r] b := fun r hr e => ne (by
    rw [iterate_succ_apply'] at e
    rw [← Nat.sub_add_cancel hr, iterate_add_apply, iterate_fixed e, e])
  have inj : Injective fun i : Fin (h+1) => f^[i] b := .of_lt_imp_ne fun i j ij e =>
    moves i (by omega) (dir.elim (·.eq_of_ge_of_le e (Nat.le_succ _) ij) (·.eq_of_ge_of_le e (Nat.le_succ _) ij))
  have := bound (Finset.univ.map ⟨_, inj⟩) (by
    rw [Finset.coe_map, Finset.coe_univ, image_univ]
    exact (dir.elim Monotone.isChain_range Antitone.isChain_range).mono (range_comp_subset_range Fin.val fun i => f^[i] b))
  simp at this

theorem hgt (fp : FPP P) (fq : FPP Q) {h : ℕ} (bound : ∀ c : Finset P, IsChain (· ≤ ·) (c : Set P) → c.card ≤ h)
    (diam : (∃ d, ∀ a b : P, Pth d a b) ∨ ∃ d, ∀ a b : Q, Pth d a b) : FPP (P × Q) := by
  intro H
  have st : Step H fun _ => True := fun _ _ => ⟨h, univ, trivial, fun b _ _ c => ⟨trivial, stable bound _ b c⟩⟩
  rcases diam with ⟨D, paths⟩ | ⟨D, paths⟩
  · obtain ⟨a, _⟩ := fp OrderHom.id
    refine key H fq _ st D univ trivial a fun y => ?_
    obtain ⟨b, hb⟩ := fp (slice H y)
    exact ⟨b, trivial, paths a b, hb⟩
  · obtain ⟨w, _⟩ := fq OrderHom.id
    obtain ⟨a, ha⟩ := fp (slice H w)
    exact viaQ H fq _ st D w a trivial ha (paths w)

theorem wfg (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite) : WellFoundedGT P :=
  ⟨wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨f, hf⟩ => by
    have m : StrictMono f := strictMono_nat_of_lt_succ hf
    exact infinite_range_of_injective m.injective (ch _ m.monotone.isChain_range)⟩⟩

theorem finImage (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)
    {u : Q → P} (hu : Monotone u) : (range u).Finite := by
  have : WellFoundedLT P := wfg (P := Pᵒᵈ) fun s h => ch s h.symm
  have : WellQuasiOrderedLE (range u) := wellQuasiOrderedLE_iff.2 ⟨inferInstance, fun s hs =>
    (ac _ (hs.image (rangeSplitting u) fun a b h => by
      simpa only [apply_rangeSplitting, Subtype.coe_le_coe] using hu h)).of_finite_image
      (rangeSplitting_injective u).injOn⟩
  by_contra inf
  let e := Set.Infinite.natEmbedding _ inf
  obtain ⟨g, hg⟩ := wellQuasiOrdered_iff_exists_monotone_subseq.1 wellQuasiOrdered_le e
  exact infinite_range_of_injective (Subtype.val_injective.comp (e.injective.comp g.injective))
    (ch _ (Monotone.isChain_range (f := fun n => (e (g n)).1) hg))

/-- Lemma 15, for increasing orbits. Bound the remaining time at the finitely many possible strict successors,
then allow one more step. -/
theorem stab {ι : Type} (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (F : ι → P →o P) (fin : ∀ x, (range fun z => F z x).Finite) (b : P) :
    ∀ᶠ n in atTop, ∀ z, b ≤ F z b → F z ((F z)^[n] b) = (F z)^[n] b := by
  induction b using (wfg ch).wf.induction with
  | h b ih =>
    have hs : {x ∈ range (fun z => F z b) | b < x}.Finite := (fin b).subset fun _ h => h.1
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    filter_upwards [(eventually_all_finite hs).2 fun x hx => ih x hx.2] with n hn z hz
    rcases hz.lt_or_eq with lt | e
    · exact hn _ ⟨mem_range_self z, lt⟩ z ((F z).monotone hz)
    · rw [iterate_fixed e.symm]
      exact e.symm

theorem stepC (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite) : Step H Set.Finite := by
  have fin (b) := finImage ch ac fun _ _ e => (slice H).monotone e b
  intro s hs
  obtain ⟨h, hh⟩ := ((eventually_all_finite hs).2 fun b _ => (stab ch (slice H) fin b).and
    (stab (P := Pᵒᵈ) (fun s h => ch s h.symm) (fun z => (slice H z).dual) fin b)).exists
  exact ⟨h, ⋃ b ∈ s, range fun z => (slice H z)^[h] b,
    hs.biUnion fun b _ => finImage ch ac fun _ _ e => itm H h le_rfl e,
    fun b hb z c => ⟨mem_biUnion hb (mem_range_self z), c.elim ((hh b hb).1 z) ((hh b hb).2 z)⟩⟩

theorem connected (fp : FPP Q) (a b : Q) : ∃ n, Pth n a b := by
  classical
  obtain ⟨x, hx⟩ := fp ⟨fun x => if ∃ n, Pth n x b then a else b, fun x y h => by
    have e : (∃ n, Pth n x b) ↔ ∃ n, Pth n y b :=
      ⟨fun ⟨n, p⟩ => ⟨n+1, _, .inr h, p⟩, fun ⟨n, p⟩ => ⟨n+1, _, .inl h, p⟩⟩
    simp only [e, le_refl]⟩
  change ite _ _ _ = x at hx
  split_ifs at hx with r
  exacts [hx ▸ r, (r ⟨0, hx.symm⟩).elim]

-- Only paths from one root are needed. Every point meets a maximal antichain
-- in one step, and we can pad the finitely many paths from the root to it.
theorem radius (fp : FPP Q) (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite)
    (w : Q) : ∃ d, ∀ y, Pth d w y := by
  let r := fun x y : Q => ¬(x ≤ y ∨ y ≤ x)
  obtain ⟨s, hs, -⟩ := (IsChain.empty (r := r)).exists_maxChain
  have fin : s.Finite := ac s fun x hx y hy ne h => (hs.1 hx hy ne).elim (· (.inl h)) (· (.inr h))
  obtain ⟨d, hd⟩ := ((eventually_all_finite fin).2 fun x _ =>
    show ∀ᶠ n in atTop, Pth n w x by
      obtain ⟨k, p⟩ := connected fp w x
      refine eventually_atTop.2 ⟨k, fun n hn => ?_⟩
      induction hn with
      | refl => exact p
      | step _ ih => exact ih.snoc (.inl le_rfl)).exists
  refine ⟨d+1, fun y => ?_⟩
  have cover : ∃ x ∈ s, x ≤ y ∨ y ≤ x := by
    by_contra h
    have e := hs.2 (hs.1.insert (a := y) fun x hx _ => .inr fun c => h ⟨x, hx, c⟩) (subset_insert _ _)
    exact h ⟨y, e.symm ▸ mem_insert y s, .inl le_rfl⟩
  obtain ⟨x, hx, e⟩ := cover
  exact (hd x hx).snoc e

/-- Theorem C: no infinite chain in the first factor, no infinite antichain in the second. -/
theorem chn (fp : FPP P) (fq : FPP Q) (ch : ∀ s : Set P, IsChain (· ≤ ·) s → s.Finite)
    (ac : ∀ s : Set Q, IsAntichain (· ≤ ·) s → s.Finite) : FPP (P × Q) := by
  intro H
  obtain ⟨w, _⟩ := fq OrderHom.id
  obtain ⟨a, ha⟩ := fp (slice H w)
  obtain ⟨d, paths⟩ := radius fq ac w
  exact viaQ H fq _ (stepC H ch ac) d w a (finite_singleton a) ha paths

end Fpx

/-- The product has the fixed point property when one factor has finite height and one has finite diameter, and when
one factor has no infinite chain and the other no infinite antichain. -/
theorem OMA.solution : OMA.R_mo_179790_R2_H2_R2.H1 := by
  intro P Q _ _ hP hQ h
  rcases h with ⟨⟨h, b⟩ | ⟨h, b⟩, d⟩ | ⟨c, a⟩ | ⟨c, a⟩
  · exact Fpx.hgt hP hQ b (d.imp Fpx.cv Fpx.cv)
  · exact OMA.R_mo_179790_R2.fpp_of_iso .prodComm (Fpx.hgt hQ hP b (d.symm.imp Fpx.cv Fpx.cv))
  · exact Fpx.chn hP hQ c a
  · exact OMA.R_mo_179790_R2.fpp_of_iso .prodComm (Fpx.chn hQ hP c a)
