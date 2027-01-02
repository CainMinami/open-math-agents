import OMAStatements.S_mo_508235_c2

open OMA.S_mo_508235_c2

namespace Guessing

abbrev P := ℤ ≃ ℤ

def moved (g : P) : Set ℤ := {x | g x ≠ x}

def small (g : P) := (moved g).Finite

theorem small_id : small (Equiv.refl ℤ) := by
  simp [small, moved]

theorem enumerate : ∃ u : ℕ → P, ∀ g : P, small g → ∃ i, u i = g := by
  let code : {g : P // small g} → (ℤ →₀ ℤ) :=
    fun g => Finsupp.ofSupportFinite (fun i => g.val i - i) (by
      simpa [Function.support, sub_eq_zero, small, moved] using g.property)
  have hi : Function.Injective code := by
    intro g h e
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have eq : g.val i - i = h.val i - i := congrArg (fun a : ℤ →₀ ℤ => a i) e
    omega
  let : Countable {g : P // small g} := hi.countable
  let : Nonempty {g : P // small g} := ⟨⟨_, small_id⟩⟩
  obtain ⟨u, hu⟩ := exists_surjective_nat {g : P // small g}
  refine ⟨fun i => (u i).val, fun g hg => ?_⟩
  obtain ⟨i, hi'⟩ := hu ⟨g, hg⟩
  exact ⟨i, congrArg Subtype.val hi'⟩

/-- Matches that will persist when new cycles are added on fixed points. -/
def hits (f g : P) (t : ℤ) := agrees f g t ∩ moved g

theorem bound_hits {f g : P} {t : ℤ} : (hits f g t).encard ≤ c f g t :=
  Set.encard_mono Set.inter_subset_left

/-- These are the old shifts that must be avoided by the two extra edges. -/
def used (f g : P) : Set ℤ := (fun i => f.symm (g i) - i) '' moved g

theorem used_mem {f g : P} {i n : ℤ} (h : i ∈ hits f g n) : n ∈ used f g := by
  refine ⟨i, h.2, ?_⟩
  have hi : f (i + n) = g i := h.1
  change f.symm (g i) - i = n
  rw [← hi, Equiv.symm_apply_apply]
  omega

theorem fresh_cycle {f h g : P} {t : ℤ} (hg : small g)
    (hfix : (agrees f (Equiv.refl ℤ) t).Finite) (hd : (agrees f h t).Finite) :
    ∃ x y z : ℤ, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ g x = x ∧ g y = y ∧ g z = z ∧
      f (x + t) = y ∧ h x ≠ y ∧ h y ≠ z ∧ h z ≠ x ∧
      (∀ n ∈ used f g, f (y + n) ≠ z ∧ f (z + n) ≠ x) := by
  have hm : (moved g).Finite := hg
  have hj : Function.Injective (fun x : ℤ => f (x + t)) := by
    intro a b hab
    exact add_right_cancel (f.injective hab)
  obtain ⟨x, hx⟩ := (((hm.union (hm.preimage hj.injOn)).union hfix).union hd).exists_notMem
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hx
  obtain ⟨⟨⟨hxg, hyg⟩, hxy⟩, hxh⟩ := hx
  let y := f (x + t)
  have hu : (used f g).Finite := hm.image _
  obtain ⟨z, hz⟩ := ((((((hm.insert x).insert y).insert (h y)).insert (h.symm x)).union
    (hu.image (fun n => f (y + n)))).union (hu.image (fun n => f.symm x - n))).exists_notMem
  simp only [Set.mem_union, Set.mem_insert_iff, not_or] at hz
  obtain ⟨⟨⟨hzx', hzy', hzy, hzx, hzg⟩, hu₁⟩, hu₂⟩ := hz
  refine ⟨x, y, z, Ne.symm hxy, Ne.symm hzx, Ne.symm hzy, not_ne_iff.mp hxg,
    not_ne_iff.mp hyg, not_ne_iff.mp hzg, rfl, Ne.symm hxh, Ne.symm hzy', ?_, ?_⟩
  · intro he
    exact hzx' (by rw [← he, Equiv.symm_apply_apply])
  · intro n hn
    refine ⟨fun he => hu₁ ⟨n, hn, he⟩, fun he => hu₂ ⟨n, hn, ?_⟩⟩
    change f.symm x - n = z
    rw [← he, Equiv.symm_apply_apply, add_sub_cancel_right]

/-- Amplify shift t for f without adding any matches at zero for h.
All other shifts for f stay uniformly bounded, independently of k. -/
theorem amplify {f h p : P} {t : ℤ} {B : ℕ}
    (hp : small p) (hd : (agrees f h t).Finite)
    (hi : ∀ n, c f (Equiv.refl ℤ) n ≤ B) (hb : ∀ n, c f p n ≤ B) (k : ℕ) :
    ∃ g : P, small g ∧ (∀ i ∈ moved p, g i = p i) ∧
      (k : ℕ∞) ≤ (hits f g t).encard ∧ c h g 0 ≤ c h p 0 ∧
      ∀ n, n ≠ t → c f g n ≤ (B : ℕ∞) + 1 + 1 := by
  induction k with
  | zero =>
    refine ⟨p, hp, fun _ _ => rfl, by simp, le_rfl, fun n _ => (hb n).trans ?_⟩
    exact le_trans le_self_add le_self_add
  | succ k ih =>
    obtain ⟨g, hg, hold, hcount, hzero, hoff⟩ := ih
    obtain ⟨x, y, z, hxy, hxz, hyz, gx, gy, gz, fx, ax, ay, az, avoid⟩ :=
      fresh_cycle hg (Set.finite_of_encard_le_coe (hi t)) hd
    let q := ((Equiv.swap x y).trans (Equiv.swap x z)).trans g
    have qx : q x = y := by simp [q, Equiv.swap_apply_of_ne_of_ne hxy.symm hyz, gy]
    have qy : q y = z := by simp [q, gz]
    have qz : q z = x := by simp [q, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm, gx]
    have qr (i : ℤ) (ix : i ≠ x) (iy : i ≠ y) (iz : i ≠ z) : q i = g i := by
      simp only [q, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ix iy,
        Equiv.swap_apply_of_ne_of_ne ix iz]
    have keep (i : ℤ) (im : i ∈ moved g) : q i = g i := by
      change g i ≠ i at im
      exact qr i (by rintro rfl; exact im gx) (by rintro rfl; exact im gy)
        (by rintro rfl; exact im gz)
    refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
    · have hfin : (moved g).Finite := hg
      apply (((hfin.insert z).insert y).insert x).subset
      intro i nim
      by_contra hi'
      simp only [Set.mem_insert_iff, not_or] at hi'
      exact hi'.2.2.2 (show g i ≠ i from (qr i hi'.1 hi'.2.1 hi'.2.2.1) ▸
        (show q i ≠ i from nim))
    · intro i im
      have he := hold i im
      exact (keep i (show g i ≠ i by rw [he]; exact im)).trans he
    · have hsub : insert x (hits f g t) ⊆ hits f q t := by
        intro i hmem
        rcases hmem with rfl | him
        · exact ⟨fx.trans qx.symm, fun e => hxy ((show q i = i from e).symm.trans qx)⟩
        · have he := keep i him.2
          exact ⟨(show f (i + t) = g i from him.1).trans he.symm,
            fun e => him.2 (he.symm.trans e)⟩
      refine le_trans ?_ (Set.encard_mono hsub)
      rw [Set.encard_insert_of_notMem (fun hm => hm.2 gx), Nat.cast_succ]
      exact add_le_add_left hcount _
    · refine le_trans (Set.encard_mono (show agrees h q 0 ⊆ agrees h g 0 from ?_)) hzero
      intro i he
      change h (i + 0) = q i at he
      rw [add_zero] at he
      have ix : i ≠ x := by rintro rfl; exact ax (he.trans qx)
      have iy : i ≠ y := by rintro rfl; exact ay (he.trans qy)
      have iz : i ≠ z := by rintro rfl; exact az (he.trans qz)
      change h (i + 0) = g i
      rw [add_zero, he, qr i ix iy iz]
    · intro n hn
      have nox : f (x + n) ≠ q x := by
        intro he
        exact hn (add_left_cancel (f.injective ((he.trans qx).trans fx.symm)))
      by_cases hu : n ∈ used f g
      · refine le_trans (Set.encard_mono (show agrees f q n ⊆ agrees f g n from ?_)) (hoff n hn)
        intro i he
        change f (i + n) = q i at he
        have ix : i ≠ x := by rintro rfl; exact nox he
        have iy : i ≠ y := by rintro rfl; exact (avoid n hu).1 (he.trans qy)
        have iz : i ≠ z := by rintro rfl; exact (avoid n hu).2 (he.trans qz)
        exact he.trans (qr i ix iy iz)
      · have hsub : agrees f q n ⊆ insert z (insert y (agrees f (Equiv.refl ℤ) n)) := by
          intro i he
          change f (i + n) = q i at he
          have ix : i ≠ x := by rintro rfl; exact nox he
          simp only [Set.mem_insert_iff]
          refine or_iff_not_imp_left.mpr fun iz => or_iff_not_imp_left.mpr fun iy => ?_
          have he' := he.trans (qr i ix iy iz)
          have hgi : g i = i := by
            by_contra hne
            exact hu (used_mem (i := i) ⟨he', hne⟩)
          exact he'.trans hgi
        refine (Set.encard_mono hsub).trans ((Set.encard_insert_le _ _).trans ?_)
        exact add_le_add_left ((Set.encard_insert_le _ _).trans
          (add_le_add_left (hi n) _)) _

theorem bounds {f g : P} (hne : ¬ ends f g) : ∃ B : ℕ, ∀ n, c f g n ≤ B :=
  not_not.mp hne

/-- If two secrets give compatible replies on every finitary permutation,
using either as a guess against the other ends the game. -/
theorem distinguish (f h : P)
    (common : ∀ g : P, small g → ∃ r, legal f g r ∧ legal h g r) : ends f h := by
  intro hf
  obtain ⟨D, hD⟩ := hf
  obtain ⟨_, lf, lh⟩ := common _ small_id
  obtain ⟨A, hA⟩ := bounds lh.1
  obtain ⟨B, hB⟩ := bounds lf.1
  have diff : (agrees h h 1).Finite := by
    have he : agrees h h 1 = ∅ := by
      ext i
      simp [agrees, h.injective.eq_iff]
    rw [he]
    exact Set.finite_empty
  -- First make shift one beat zero for h, witnessed on moved points.
  obtain ⟨p, hp, _, pcount, pzero, _⟩ := amplify small_id diff hA hA (A + 1)
  obtain ⟨_, lp, _⟩ := common p hp
  obtain ⟨C, hC⟩ := bounds lp.1
  let M := max B C
  have hi (n : ℤ) : c f (Equiv.refl ℤ) n ≤ M :=
    (hB n).trans (ENat.natCast_le_natCast.mpr (le_max_left _ _))
  have hb (n : ℤ) : c f p n ≤ M :=
    (hC n).trans (ENat.natCast_le_natCast.mpr (le_max_right _ _))
  -- Then force zero uniquely for f, retaining the strict inequality for h.
  obtain ⟨g, hg, keep, gcount, gzero, goff⟩ :=
    amplify (h := h) (t := 0) hp (Set.finite_of_encard_le_coe (hD 0)) hi hb (M + 3)
  obtain ⟨r, fr, hr⟩ := common g hg
  have er : r = 0 := by
    by_contra hn
    have le := (((gcount.trans bound_hits).trans (fr.2 0)).trans (goff r hn))
    have bad : ((M + 3 : ℕ) : ℕ∞) ≤ ((M + 2 : ℕ) : ℕ∞) := by
      simpa only [Nat.cast_succ] using le
    exact (Nat.not_succ_le_self (M + 2)) (ENat.natCast_le_natCast.mp bad)
  subst r
  have hsub : hits h p 1 ⊆ agrees h g 1 := by
    intro i hi'
    exact (show h (i + 1) = p i from hi'.1).trans (keep i hi'.2).symm
  have bad := ((((pcount.trans (Set.encard_mono hsub)).trans (hr.2 1)).trans gzero).trans
    pzero).trans (hA 0)
  exact (Nat.not_succ_le_self A) (ENat.natCast_le_natCast.mp bad)

theorem win :
    ∃ (guesses : ℕ → P) (finish : (ℕ → ℤ) → P),
      ∀ f : P, (∃ i : ℕ, ends f (guesses i)) ∨
        (∀ replies : ℕ → ℤ, (∀ i : ℕ, legal f (guesses i) (replies i)) →
          ends f (finish replies)) := by
  classical
  obtain ⟨u, hu⟩ := enumerate
  let fits (a : ℕ → ℤ) (f : P) := ∀ i, legal f (u i) (a i)
  have chooseGuess (a : ℕ → ℤ) : ∃ h : P, ∀ f : P, fits a f → ends f h := by
    by_cases ha : ∃ h, fits a h
    · obtain ⟨h, hh⟩ := ha
      refine ⟨h, fun f hf => distinguish f h ?_⟩
      intro g hg
      obtain ⟨i, rfl⟩ := hu g hg
      exact ⟨a i, hf i, hh i⟩
    · exact ⟨Equiv.refl ℤ, fun f hf => (ha ⟨f, hf⟩).elim⟩
  choose finish hfinish using chooseGuess
  refine ⟨u, finish, fun f => ?_⟩
  by_cases he : ∃ i, ends f (u i)
  · exact Or.inl he
  · exact Or.inr fun a => hfinish a f

/- For the lower bound, build a permutation against an arbitrary countable
family G of guesses. A graph edge (u,v) contributes to exactly one shift
for guess G i. From stage i onwards we never repeat such a shift. -/

abbrev Edge := ℤ × ℤ

structure Matching where
  edges : Set Edge
  fin : edges.Finite
  left : Set.InjOn Prod.fst edges
  right : Set.InjOn Prod.snd edges

def shift (g : P) (e : Edge) : ℤ := e.1 - g.symm e.2

variable (G : ℕ → P)

/-- All collisions of shifts for the first k+1 guesses are inherited. -/
def extendsAt (k : ℕ) (s t : Matching) : Prop :=
  s.edges ⊆ t.edges ∧ ∀ i ≤ k, ∀ a ∈ t.edges, ∀ b ∈ t.edges,
    a ≠ b → shift (G i) a = shift (G i) b → a ∈ s.edges ∧ b ∈ s.edges

theorem ext_refl (k : ℕ) (s : Matching) : extendsAt G k s s :=
  ⟨Set.Subset.rfl, fun _ _ _ ha _ hb _ _ => ⟨ha, hb⟩⟩

theorem ext_trans {k : ℕ} {s t u : Matching}
    (hst : extendsAt G k s t) (htu : extendsAt G k t u) : extendsAt G k s u := by
  refine ⟨hst.1.trans htu.1, ?_⟩
  intro i hi a ha b hb ne he
  obtain ⟨ha', hb'⟩ := htu.2 i hi a ha b hb ne he
  exact hst.2 i hi a ha' b hb' ne he

theorem add_edge (k : ℕ) (s : Matching) (e : Edge)
    (hl : e.1 ∉ Prod.fst '' s.edges) (hr : e.2 ∉ Prod.snd '' s.edges)
    (fresh : ∀ i ≤ k, shift (G i) e ∉ shift (G i) '' s.edges) :
    ∃ t : Matching, extendsAt G k s t ∧ e ∈ t.edges := by
  have hn : e ∉ s.edges := fun he => hl ⟨e, he, rfl⟩
  let t : Matching := ⟨insert e s.edges, s.fin.insert e,
    (Set.injOn_insert hn).mpr ⟨s.left, hl⟩, (Set.injOn_insert hn).mpr ⟨s.right, hr⟩⟩
  refine ⟨t, ⟨Set.subset_insert _ _, ?_⟩, Set.mem_insert _ _⟩
  intro i hi a ha b hb ne he
  change a ∈ insert e s.edges at ha
  change b ∈ insert e s.edges at hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact (ne rfl).elim
  · exact (fresh i hi ⟨b, hb, he.symm⟩).elim
  · exact (fresh i hi ⟨a, ha, he⟩).elim
  · exact ⟨ha, hb⟩

theorem free_coordinate (k : ℕ) (s : Matching) (e : ℤ → Edge) (forbidden : Set ℤ)
    (hfin : forbidden.Finite) (hinj : ∀ i, Function.Injective (shift (G i) ∘ e)) :
    ∃ z ∉ forbidden, ∀ i ≤ k, shift (G i) (e z) ∉ shift (G i) '' s.edges := by
  let bad (i : ℕ) := (shift (G i) ∘ e) ⁻¹' (shift (G i) '' s.edges)
  have hf (i : ℕ) : (bad i).Finite := (s.fin.image _).preimage (hinj i).injOn
  obtain ⟨z, hz⟩ := (hfin.union ((Set.finite_le_nat k).biUnion
    (t := bad) (fun i _ => hf i))).exists_notMem
  refine ⟨z, fun h => hz (.inl h), fun i hi h => hz (.inr ?_)⟩
  exact Set.mem_biUnion hi (show z ∈ bad i from h)

theorem cover_left (k : ℕ) (s : Matching) (x : ℤ) :
    ∃ t : Matching, extendsAt G k s t ∧ ∃ y, (x, y) ∈ t.edges := by
  by_cases hl : x ∈ Prod.fst '' s.edges
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := hl
    exact ⟨s, ext_refl G k s, b, hab⟩
  obtain ⟨y, hr, fresh⟩ := free_coordinate G k s (fun y => (x, y)) _
    (s.fin.image Prod.snd) (by
      intro i a b he
      change x - (G i).symm a = x - (G i).symm b at he
      exact (G i).symm.injective (by omega))
  obtain ⟨t, he, hxy⟩ := add_edge G k s (x,y) hl hr fresh
  exact ⟨t, he, y, hxy⟩

theorem cover_right (k : ℕ) (s : Matching) (y : ℤ) :
    ∃ t : Matching, extendsAt G k s t ∧ ∃ x, (x, y) ∈ t.edges := by
  by_cases hr : y ∈ Prod.snd '' s.edges
  · obtain ⟨⟨a,b⟩, hab, rfl⟩ := hr
    exact ⟨s, ext_refl G k s, a, hab⟩
  obtain ⟨x, hl, fresh⟩ := free_coordinate G k s (fun x => (x, y)) _
    (s.fin.image Prod.fst) (by
      intro i a b he
      change a - (G i).symm y = b - (G i).symm y at he
      omega)
  obtain ⟨t, he, hxy⟩ := add_edge G k s (x,y) hl hr fresh
  exact ⟨t, he, x, hxy⟩

theorem build :
    ∃ S : ℕ → Matching, (∀ k, extendsAt G k (S k) (S (k+1))) ∧
      (∀ x : ℤ, ∃ y k, (x,y) ∈ (S k).edges) ∧
      (∀ y : ℤ, ∃ x k, (x,y) ∈ (S k).edges) := by
  obtain ⟨d, hd⟩ := exists_surjective_nat ℤ
  have step (k : ℕ) (s : Matching) :
      ∃ u : Matching, extendsAt G k s u ∧
        (∃ y, (d k,y) ∈ u.edges) ∧ (∃ x, (x,d k) ∈ u.edges) := by
    obtain ⟨t, hst, y, hy⟩ := cover_left G k s (d k)
    obtain ⟨u, htu, x, hx⟩ := cover_right G k t (d k)
    exact ⟨u, ext_trans G hst htu, ⟨y, htu.1 hy⟩, ⟨x, hx⟩⟩
  choose nextM hnext using step
  let start : Matching := ⟨∅, Set.finite_empty, Set.injOn_empty _, Set.injOn_empty _⟩
  let S : ℕ → Matching := Nat.rec start nextM
  have hs (k : ℕ) : S (k + 1) = nextM k (S k) := rfl
  refine ⟨S, fun k => ?_, ?_, ?_⟩
  · rw [hs]
    exact (hnext k (S k)).1
  · intro x
    obtain ⟨k, rfl⟩ := hd x
    obtain ⟨y, hy⟩ := (hnext k (S k)).2.1
    exact ⟨y, k+1, by rw [hs]; exact hy⟩
  · intro y
    obtain ⟨k, rfl⟩ := hd y
    obtain ⟨x, hx⟩ := (hnext k (S k)).2.2
    exact ⟨x, k+1, by rw [hs]; exact hx⟩

theorem limit_matching (S : ℕ → Matching) (mono : Monotone (fun k => (S k).edges))
    (left : ∀ x : ℤ, ∃ y k, (x,y) ∈ (S k).edges)
    (right : ∀ y : ℤ, ∃ x k, (x,y) ∈ (S k).edges) :
    ∃ f : P, ∀ x, ∃ k, (x, f x) ∈ (S k).edges := by
  choose f hf using left
  have inj : Function.Injective f := by
    intro x y he
    obtain ⟨m, hm⟩ := hf x
    obtain ⟨n, hn⟩ := hf y
    have eq := (S (max m n)).right (mono (le_max_left m n) hm) (mono (le_max_right m n) hn) he
    exact congrArg Prod.fst eq
  have surj : Function.Surjective f := by
    intro y
    obtain ⟨x, m, hm⟩ := right y
    obtain ⟨n, hn⟩ := hf x
    have eq := (S (max m n)).left (mono (le_max_right m n) hn) (mono (le_max_left m n) hm) rfl
    exact ⟨x, congrArg Prod.snd eq⟩
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf⟩

theorem collision (S : ℕ → Matching) (step : ∀ k, extendsAt G k (S k) (S (k+1)))
    (i : ℕ) (a b : Edge) (ne : a ≠ b) (he : shift (G i) a = shift (G i) b)
    (k : ℕ) (hik : i ≤ k) (ha : a ∈ (S k).edges) (hb : b ∈ (S k).edges) :
    a ∈ (S i).edges := by
  induction k, hik using Nat.le_induction with
  | base => exact ha
  | succ k hk ih =>
    obtain ⟨ha', hb'⟩ := (step k).2 i hk a ha b hb ne he
    exact ih ha' hb'

/-- For each guess, matches at a given shift outside the initial finite
graph form a subsingleton. This bound works for every shift at once. -/
theorem dodge : ∃ f : P, ∀ i, ¬ ends f (G i) := by
  obtain ⟨S, step, left, right⟩ := build G
  have mono : Monotone (fun k => (S k).edges) :=
    monotone_nat_of_le_succ fun k => (step k).1
  obtain ⟨f, hf⟩ := limit_matching S mono left right
  refine ⟨f, fun i he => he ?_⟩
  let old := (fun e : Edge => (G i).symm e.2) '' (S i).edges
  have fin : old.Finite := (S i).fin.image _
  obtain ⟨B, hB⟩ := fin.exists_encard_eq_coe
  refine ⟨B+1, fun n => ?_⟩
  let point (x : ℤ) : Edge := (x + n, (G i) x)
  have match_edge (x : ℤ) (hx : x ∈ agrees f (G i) n) : ∃ k, point x ∈ (S k).edges := by
    obtain ⟨k, hk⟩ := hf (x + n)
    rw [show f (x + n) = (G i) x from hx] at hk
    exact ⟨k, hk⟩
  have single : (agrees f (G i) n \ old).encard ≤ 1 := by
    apply Set.encard_le_one_iff.mpr
    intro x y hx hy
    by_contra hxy
    obtain ⟨m, hm⟩ := match_edge x hx.1
    obtain ⟨l, hl⟩ := match_edge y hy.1
    let K := max i (max m l)
    have ne : point x ≠ point y := by
      intro h
      exact hxy ((G i).injective (congrArg Prod.snd h))
    have eq : shift (G i) (point x) = shift (G i) (point y) := by
      simp [shift, point]
    have ho := collision G S step i _ _ ne eq K (le_max_left _ _)
      (mono (le_trans (le_max_left m l) (le_max_right i _)) hm)
      (mono (le_trans (le_max_right m l) (le_max_right i _)) hl)
    exact hx.2 ⟨point x, ho, (G i).symm_apply_apply x⟩
  refine (Set.encard_le_encard_sdiff_add_encard _ old).trans ?_
  rw [hB, Nat.cast_succ, add_comm (B : ℕ∞)]
  exact add_le_add_left single _

/-- On every nonterminal turn there really is an allowed answer. -/
theorem reply_exists {f g : P} (hne : ¬ ends f g) : ∃ r, legal f g r := by
  obtain ⟨B, hb⟩ := bounds hne
  have fin : (Set.range (c f g)).Finite := by
    apply ((Set.finite_le_nat B).image (fun n : ℕ => (n : ℕ∞))).subset
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk, hle⟩ := ENat.le_natCast_iff.mp (hb n)
    exact ⟨k, hle, hk.symm⟩
  obtain ⟨_, ⟨r, rfl⟩, hr⟩ := Set.exists_max_image _ id fin (Set.range_nonempty _)
  exact ⟨r, hne, fun n => hr _ ⟨n, rfl⟩⟩

theorem lower (strategy : List ℤ → P) :
    ∃ f : P, ∀ history : List ℤ, ∃ r : ℤ, legal f (strategy history) r := by
  obtain ⟨u, hu⟩ := exists_surjective_nat (List ℤ)
  obtain ⟨f, hf⟩ := dodge (strategy ∘ u)
  refine ⟨f, fun history => ?_⟩
  obtain ⟨i, rfl⟩ := hu history
  exact reply_exists (hf i)

end Guessing

theorem OMA.solution : type_of% @OMA.S_mo_508235_c2.main :=
  ⟨Guessing.win, Guessing.lower⟩
