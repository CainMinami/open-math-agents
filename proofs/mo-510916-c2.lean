import OMAStatements.S_mo_510916_c2
import Mathlib

/-!
Proof of mo-510916-c2. Source of the argument: this proof's own (the thread at
https://mathoverflow.net/questions/510916 has no answer).

Idea. The retained germs form a finite, strongly connected quiver with a Yang-Baxter map on composable pairs. Call a germ
good if its profile is injective on all contexts. Pushing a good germ through a context which closes up to a cycle is an
injective map of a finite set, hence periodic, so each good germ lies on a cycle of good germs; by counting, its profile
is bijective. The same counting for good loops acting trivially on letters shows that `q ↦ q^a` is injective
on good germs for good `a`. Hence the section of a path of good germs at a context `w` depends only on the map
`q ↦ q^w`, of which there are finitely many. So if a path fixes all contexts up to a uniform depth, its germs are good,
all its sections act trivially on letters, and it is the identity.
-/

namespace HB

structure BQ (E V : Type) where
  s : E → V
  t : E → V
  ok : E → Prop
  l : E → E → E
  p : E → E → E
  okl : ∀ a q, ok a → ok q → t a = s q → ok (l a q)
  okp : ∀ a q, ok a → ok q → t a = s q → ok (p a q)
  sl : ∀ a q, ok a → ok q → t a = s q → s (l a q) = s a
  tl : ∀ a q, ok a → ok q → t a = s q → t (l a q) = s (p a q)
  tp : ∀ a q, ok a → ok q → t a = s q → t (p a q) = t q
  inj : ∀ a q a' q', ok a → ok q → t a = s q → ok a' → ok q' → t a' = s q' →
    l a q = l a' q' → p a q = p a' q' → a = a' ∧ q = q'
  y1 : ∀ a q b, ok a → ok q → ok b → t a = s q → t q = s b →
    l (l a q) (l (p a q) b) = l a (l q b)
  y2 : ∀ a q b, ok a → ok q → ok b → t a = s q → t q = s b →
    p (l a q) (l (p a q) b) = l (p a (l q b)) (p q b)
  y3 : ∀ a q b, ok a → ok q → ok b → t a = s q → t q = s b →
    p (p a q) b = p (p a (l q b)) (p q b)

variable {E V : Type} (S : BQ E V)

def ctx : V → List E → Prop
  | _, [] => True
  | v, a :: w => S.ok a ∧ S.t a = v ∧ ctx (S.s a) w

def far : V → List E → V
  | v, [] => v
  | _, a :: w => far (S.s a) w

def R : E → List E → List E
  | _, [] => []
  | q, a :: w => S.p a q :: R (S.l a q) w

def sec : E → List E → E
  | q, [] => q
  | q, a :: w => sec (S.l a q) w

def pth (P : E → Prop) : V → List E → Prop
  | _, [] => True
  | v, q :: g => P q ∧ S.s q = v ∧ pth P (S.t q) g

def tg : V → List E → V
  | v, [] => v
  | _, q :: g => tg (S.t q) g

def RR : List E → List E → List E
  | [], w => w
  | q :: g, w => RR g (R S q w)

def Lw : List E → List E → List E
  | [], _ => []
  | q :: g, w => sec S q w :: Lw g (R S q w)

theorem R_len (w : List E) : ∀ q, (R S q w).length = w.length := by
  induction w with
  | nil => intro q; rfl
  | cons a w ih => intro q; simp [R, ih]

theorem R_ctx (w : List E) : ∀ q, S.ok q → ctx S (S.s q) w →
    ctx S (S.t q) (R S q w) ∧ S.ok (sec S q w) ∧ S.s (sec S q w) = far S (S.s q) w ∧
      S.t (sec S q w) = far S (S.t q) (R S q w) := by
  induction w with
  | nil => intro q hq _; exact ⟨trivial, hq, rfl, rfl⟩
  | cons a w ih =>
    intro q hq h
    obtain ⟨ha, hat, hw⟩ := h
    have h1 := ih (S.l a q) (S.okl a q ha hq hat) (by rw [S.sl a q ha hq hat]; exact hw)
    rw [S.sl a q ha hq hat, S.tl a q ha hq hat] at h1
    exact ⟨⟨S.okp a q ha hq hat, S.tp a q ha hq hat, h1.1⟩, h1.2.1, h1.2.2.1, h1.2.2.2⟩

theorem R_inj (w : List E) : ∀ q q' w', S.ok q → S.ok q' → ctx S (S.s q) w → ctx S (S.s q') w' →
    sec S q w = sec S q' w' → R S q w = R S q' w' → q = q' ∧ w = w' := by
  induction w with
  | nil =>
    intro q q' w' _ _ _ _ h1 h2
    cases w' with
    | nil => exact ⟨h1, rfl⟩
    | cons a w' => simp [R] at h2
  | cons a w ih =>
    intro q q' w' hq hq' h h' h1 h2
    cases w' with
    | nil => simp [R] at h2
    | cons a' w' =>
      obtain ⟨ha, hat, hw⟩ := h
      obtain ⟨ha', hat', hw'⟩ := h'
      simp only [R, List.cons.injEq] at h2
      have h3 := ih (S.l a q) (S.l a' q') w' (S.okl a q ha hq hat) (S.okl a' q' ha' hq' hat')
        (by rw [S.sl a q ha hq hat]; exact hw) (by rw [S.sl a' q' ha' hq' hat']; exact hw') h1 h2.2
      have h4 := S.inj a q a' q' ha hq hat ha' hq' hat' h3.1 h2.1
      exact ⟨h4.2, by rw [h4.1, h3.2]⟩

/-- the three compatibilities with a composable pair -/
theorem R_comp (w : List E) : ∀ q b, S.ok q → S.ok b → S.t q = S.s b → ctx S (S.s q) w →
    R S b (R S q w) = R S (S.p q b) (R S (S.l q b) w) ∧
    sec S (S.l q b) w = S.l (sec S q w) (sec S b (R S q w)) ∧
    sec S (S.p q b) (R S (S.l q b) w) = S.p (sec S q w) (sec S b (R S q w)) := by
  induction w with
  | nil => intro q b _ _ _ _; exact ⟨rfl, rfl, rfl⟩
  | cons a w ih =>
    intro q b hq hb hqb h
    obtain ⟨ha, hat, hw⟩ := h
    have e1 := S.okl a q ha hq hat
    have e2 := S.okp a q ha hq hat
    have e3 : S.t (S.p a q) = S.s b := by rw [S.tp a q ha hq hat, hqb]
    have h1 := ih (S.l a q) (S.l (S.p a q) b) e1 (S.okl _ _ e2 hb e3)
      (by rw [S.tl a q ha hq hat, S.sl _ _ e2 hb e3]) (by rw [S.sl a q ha hq hat]; exact hw)
    have y1 := S.y1 a q b ha hq hb hat hqb
    have y2 := S.y2 a q b ha hq hb hat hqb
    have y3 := S.y3 a q b ha hq hb hat hqb
    rw [y1, y2] at h1
    simp only [R, sec]
    exact ⟨by rw [y3, h1.1], h1.2.1, h1.2.2⟩

/-- good edges: injective on all contexts -/
def B (q : E) : Prop := S.ok q ∧ ∀ w w', ctx S (S.s q) w → ctx S (S.s q) w' → R S q w = R S q w' → w = w'

theorem B_l {a q : E} (ha : S.ok a) (hq : B S q) (h : S.t a = S.s q) : B S (S.l a q) := by
  refine ⟨S.okl a q ha hq.1 h, ?_⟩
  intro w w' hw hw' e
  rw [S.sl a q ha hq.1 h] at hw hw'
  have := hq.2 (a :: w) (a :: w') ⟨ha, h, hw⟩ ⟨ha, h, hw'⟩ (by simp [R, e])
  simpa using this

theorem B_sec (w : List E) : ∀ q, B S q → ctx S (S.s q) w → B S (sec S q w) := by
  induction w with
  | nil => intro q hq _; exact hq
  | cons a w ih =>
    intro q hq h
    obtain ⟨ha, hat, hw⟩ := h
    exact ih _ (B_l S ha hq hat) (by rw [S.sl a q ha hq.1 hat]; exact hw)

theorem mono_path (f : V → ℕ) (P : E → Prop) (hf : ∀ q, P q → f (S.s q) ≤ f (S.t q)) (g : List E) :
    ∀ v, pth S P v g → f v ≤ f (tg S v g) := by
  induction g with
  | nil => intro v _; exact le_rfl
  | cons q g ih =>
    intro v h
    obtain ⟨h1, h2, h3⟩ := h
    have := ih _ h3
    have := hf q h1
    rw [h2] at this
    simp only [tg]; omega

theorem anti_path (f : V → ℕ) (P : E → Prop) (hf : ∀ q, P q → f (S.t q) ≤ f (S.s q)) (g : List E) :
    ∀ v, pth S P v g → f (tg S v g) ≤ f v := by
  induction g with
  | nil => intro v _; exact le_rfl
  | cons q g ih =>
    intro v h
    obtain ⟨h1, h2, h3⟩ := h
    have := ih _ h3
    have := hf q h1
    rw [h2] at this
    simp only [tg]; omega

/-- every good edge lies on a good cycle -/
theorem B_cycle [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (q : E) (hq : B S q) : ∃ g, pth S (B S) (S.t q) g ∧ tg S (S.t q) g = S.s q := by
  obtain ⟨w, hw, hf⟩ := conn q hq.1
  let Ω : Type := {x : E × List E // (B S x.1 ∧ ctx S (S.s x.1) x.2 ∧ far S (S.s x.1) x.2 = S.t x.1) ∧
    x.2.length = w.length}
  have hfin : Finite Ω := by
    have h1 : ({x : E × List E | (B S x.1 ∧ ctx S (S.s x.1) x.2 ∧ far S (S.s x.1) x.2 = S.t x.1) ∧
        x.2.length = w.length}).Finite := by
      refine ((Set.finite_univ (α := E)).prod (List.finite_length_eq E w.length)).subset ?_
      intro x hx
      exact ⟨trivial, hx.2⟩
    exact h1.to_subtype
  let T : Ω → Ω := fun x => ⟨(sec S x.1.1 x.1.2, R S x.1.1 x.1.2), by
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := x.2
    have h5 := R_ctx S x.1.2 x.1.1 h1.1 h2
    refine ⟨⟨B_sec S _ _ h1 h2, ?_, ?_⟩, ?_⟩
    · show ctx S (S.s (sec S x.1.1 x.1.2)) _
      rw [h5.2.2.1, h3]; exact h5.1
    · show far S (S.s (sec S x.1.1 x.1.2)) _ = S.t (sec S x.1.1 x.1.2)
      rw [h5.2.2.1, h3, h5.2.2.2]
    · show (R S _ _).length = _
      rw [R_len]; exact h4⟩
  have hsT : ∀ x : Ω, S.s (T x).1.1 = S.t x.1.1 := by
    intro x
    obtain ⟨⟨h1, h2, h3⟩, h4⟩ := x.2
    have h5 := R_ctx S x.1.2 x.1.1 h1.1 h2
    show S.s (sec S x.1.1 x.1.2) = _
    rw [h5.2.2.1, h3]
  have hT : Function.Injective T := by
    intro x y hxy
    have h1 : (sec S x.1.1 x.1.2, R S x.1.1 x.1.2) = (sec S y.1.1 y.1.2, R S y.1.1 y.1.2) :=
      congrArg Subtype.val hxy
    simp only [Prod.mk.injEq] at h1
    have := R_inj S x.1.2 x.1.1 y.1.1 y.1.2 x.2.1.1.1 y.2.1.1.1 x.2.1.2.1 y.2.1.2.1 h1.1 h1.2
    exact Subtype.ext (Prod.ext this.1 this.2)
  have hp : ∀ (m : ℕ) (x : Ω), ∃ g, pth S (B S) (S.s x.1.1) g ∧ tg S (S.s x.1.1) g = S.s (T^[m] x).1.1 := by
    intro m
    induction m with
    | zero => intro x; exact ⟨[], trivial, rfl⟩
    | succ m ih =>
      intro x
      obtain ⟨g, h1, h2⟩ := ih (T x)
      rw [hsT] at h1 h2
      exact ⟨x.1.1 :: g, ⟨x.2.1.1, rfl, h1⟩, by simpa [tg] using h2⟩
  let x0 : Ω := ⟨(q, w), ⟨hq, hw, hf⟩, rfl⟩
  obtain ⟨m, hm, hper⟩ := Function.mem_periodicPts.1 (hT.mem_periodicPts x0)
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨g, h1, h2⟩ := hp k (T x0)
  rw [hsT] at h1 h2
  refine ⟨g, h1, h2.trans ?_⟩
  have : T^[k] (T x0) = x0 := hper
  rw [this]

theorem eq_on_B [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (f : V → ℕ) (hf : ∀ q, B S q → f (S.s q) ≤ f (S.t q)) (q : E) (hq : B S q) : f (S.s q) = f (S.t q) := by
  obtain ⟨g, h1, h2⟩ := B_cycle S conn q hq
  have := mono_path S f (B S) hf g _ h1
  rw [h2] at this
  exact le_antisymm (hf q hq) this

theorem eq_on_B' [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (f : V → ℕ) (hf : ∀ q, B S q → f (S.t q) ≤ f (S.s q)) (q : E) (hq : B S q) : f (S.t q) = f (S.s q) := by
  obtain ⟨g, h1, h2⟩ := B_cycle S conn q hq
  have := anti_path S f (B S) hf g _ h1
  rw [h2] at this
  exact le_antisymm (hf q hq) this

theorem ctx_fin [Finite E] (v : V) (n : ℕ) : {w | ctx S v w ∧ w.length = n}.Finite :=
  (List.finite_length_eq E n).subset (fun _ h => h.2)

theorem B_surj [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (q : E) (hq : B S q) (w' : List E) (hw' : ctx S (S.t q) w') : ∃ w, ctx S (S.s q) w ∧ R S q w = w' := by
  have key : ∀ q, B S q → ∀ n, ∀ a ∈ {w | ctx S (S.s q) w ∧ w.length = n}, R S q a ∈ {w | ctx S (S.t q) w ∧ w.length = n} :=
    fun q hq n a ha => ⟨(R_ctx S a q hq.1 ha.1).1, by rw [R_len]; exact ha.2⟩
  have hc := eq_on_B S conn (fun v => {w | ctx S v w ∧ w.length = w'.length}.ncard) (fun q hq =>
    Set.ncard_le_ncard_of_injOn (R S q) (key q hq _) (fun a ha b hb h => hq.2 a b ha.1 hb.1 h)
      (ctx_fin S _ _)) q hq
  obtain ⟨w, hw, h⟩ := Set.surj_on_of_inj_on_of_ncard_le (s := {w | ctx S (S.s q) w ∧ w.length = w'.length})
    (t := {w | ctx S (S.t q) w ∧ w.length = w'.length}) (fun a _ => R S q a) (fun a ha => key q hq _ a ha)
    (fun a b ha hb h => hq.2 a b ha.1 hb.1 h) hc.ge (ctx_fin S _ _) w' ⟨hw', rfl⟩
  exact ⟨w, hw.1, h.symm⟩

theorem B_p [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (q b : E) (hq : B S q) (hb : B S b) (h : S.t q = S.s b) : B S (S.p q b) := by
  refine ⟨S.okp q b hq.1 hb.1 h, ?_⟩
  have hu := B_l S hq.1 hb h
  have hs := S.sl q b hq.1 hb.1 h
  intro w1 w2 h1 h2 e
  rw [← S.tl q b hq.1 hb.1 h] at h1 h2
  obtain ⟨z1, hz1, rfl⟩ := B_surj S conn _ hu w1 h1
  obtain ⟨z2, hz2, rfl⟩ := B_surj S conn _ hu w2 h2
  rw [hs] at hz1 hz2
  rw [← (R_comp S z1 q b hq.1 hb.1 h hz1).1, ← (R_comp S z2 q b hq.1 hb.1 h hz2).1] at e
  have e1 := hb.2 _ _ (by rw [← h]; exact (R_ctx S z1 q hq.1 hz1).1)
    (by rw [← h]; exact (R_ctx S z2 q hq.1 hz2).1) e
  rw [hq.2 _ _ hz1 hz2 e1]

theorem pth_mono {P Q : E → Prop} (h : ∀ q, P q → Q q) (g : List E) : ∀ v, pth S P v g → pth S Q v g := by
  induction g with
  | nil => intro v _; trivial
  | cons q g ih => intro v hg; exact ⟨h q hg.1, hg.2.1, ih _ hg.2.2⟩

theorem pth_append {P : E → Prop} (g g' : List E) : ∀ v, pth S P v (g ++ g') ↔ pth S P v g ∧ pth S P (tg S v g) g' := by
  induction g with
  | nil => intro v; simp [pth, tg]
  | cons q g ih => intro v; simp [pth, tg, ih, and_assoc]

theorem tg_append (g g' : List E) : ∀ v, tg S v (g ++ g') = tg S (tg S v g) g' := by
  induction g with
  | nil => intro v; rfl
  | cons q g ih => intro v; simp [tg, ih]

theorem RR_append (g g' : List E) : ∀ w, RR S (g ++ g') w = RR S g' (RR S g w) := by
  induction g with
  | nil => intro v; rfl
  | cons q g ih => intro v; simp [RR, ih]

theorem R_app (w w' : List E) : ∀ q, R S q (w ++ w') = R S q w ++ R S (sec S q w) w' := by
  induction w with
  | nil => intro q; rfl
  | cons a w ih => intro q; simp [R, sec, ih]

theorem RR_app (g : List E) : ∀ w w', RR S g (w ++ w') = RR S g w ++ RR S (Lw S g w) w' := by
  induction g with
  | nil => intro w w'; rfl
  | cons q g ih => intro w w'; simp [RR, Lw, R_app, ih]

theorem RR_len (g : List E) : ∀ w, (RR S g w).length = w.length := by
  induction g with
  | nil => intro w; rfl
  | cons q g ih => intro w; simp [RR, R_len, ih]

theorem Lw_len (g : List E) : ∀ w, (Lw S g w).length = g.length := by
  induction g with
  | nil => intro w; rfl
  | cons q g ih => intro w; simp [Lw, ih]

theorem RR_ctx (g : List E) : ∀ v w, pth S S.ok v g → ctx S v w → ctx S (tg S v g) (RR S g w) := by
  induction g with
  | nil => intro v w _ h; exact h
  | cons q g ih =>
    intro v w hg h
    obtain ⟨h1, rfl, h3⟩ := hg
    exact ih _ _ h3 (R_ctx S w q h1 h).1

theorem Lw_pth (g : List E) : ∀ v w, pth S (B S) v g → ctx S v w →
    pth S (B S) (far S v w) (Lw S g w) ∧ tg S (far S v w) (Lw S g w) = far S (tg S v g) (RR S g w) := by
  induction g with
  | nil => intro v w _ h; exact ⟨trivial, rfl⟩
  | cons q g ih =>
    intro v w hg h
    obtain ⟨h1, rfl, h3⟩ := hg
    have h4 := R_ctx S w q h1.1 h
    have h5 := ih _ _ h3 h4.1
    rw [← h4.2.2.2] at h5
    exact ⟨⟨B_sec S w q h1 h, h4.2.2.1, h5.1⟩, h5.2⟩

theorem RR_inj (g : List E) : ∀ v, pth S (B S) v g → ∀ w w', ctx S v w → ctx S v w' → RR S g w = RR S g w' → w = w' := by
  induction g with
  | nil => intro v _ w w' _ _ h; exact h
  | cons q g ih =>
    intro v hg w w' h h' e
    obtain ⟨h1, rfl, h3⟩ := hg
    exact h1.2 _ _ h h' (ih _ h3 _ _ (R_ctx S w q h1.1 h).1 (R_ctx S w' q h1.1 h').1 e)

theorem Lw_inj (g : List E) : ∀ g' v v' w w', pth S S.ok v g → pth S S.ok v' g' → ctx S v w → ctx S v' w' →
    Lw S g w = Lw S g' w' → RR S g w = RR S g' w' → g = g' ∧ w = w' := by
  induction g with
  | nil =>
    intro g' v v' w w' _ _ _ _ h1 h2
    cases g' with
    | nil => exact ⟨rfl, h2⟩
    | cons q' g' => simp [Lw] at h1
  | cons q g ih =>
    intro g' v v' w w' hg hg' h h' h1 h2
    cases g' with
    | nil => simp [Lw] at h1
    | cons q' g' =>
      obtain ⟨a1, rfl, a3⟩ := hg
      obtain ⟨b1, rfl, b3⟩ := hg'
      simp only [Lw, List.cons.injEq] at h1
      have h3 := ih g' _ _ _ _ a3 b3 (R_ctx S w q a1 h).1 (R_ctx S w' q' b1 h').1 h1.2 h2
      have h4 := R_inj S w q q' w' a1 b1 h h' h1.1 h3.2
      exact ⟨by rw [h4.1, h3.1], h4.2⟩

theorem B_ok {q : E} (h : B S q) : S.ok q := h.1

/-- pushing one edge through a path -/
theorem RR_R (g : List E) : ∀ x w, S.ok x → pth S S.ok (S.t x) g → ctx S (S.s x) w →
    ∃ x', RR S g [x] = [x'] ∧ RR S g (R S x w) = R S x' (RR S (Lw S g [x]) w) := by
  induction g with
  | nil => intro x w _ _ _; exact ⟨x, rfl, rfl⟩
  | cons q g ih =>
    intro x w hx hg hw
    obtain ⟨a1, a2, a3⟩ := hg
    have h1 := (R_comp S w x q hx a1 a2.symm hw).1
    have h2 := R_ctx S w (S.l x q) (S.okl x q hx a1 a2.symm) (by rw [S.sl x q hx a1 a2.symm]; exact hw)
    obtain ⟨x', h3, h4⟩ := ih (S.p x q) (R S (S.l x q) w) (S.okp x q hx a1 a2.symm)
      (by rw [S.tp x q hx a1 a2.symm]; exact a3) (by rw [← S.tl x q hx a1 a2.symm]; exact h2.1)
    refine ⟨x', h3, ?_⟩
    show RR S g (R S q (R S x w)) = _
    rw [h1, h4]
    rfl

/-- good loops of length `k` at `v` acting trivially on the letters -/
def NN (k : ℕ) (v : V) : Set (List E) :=
  {g | pth S (B S) v g ∧ tg S v g = v ∧ g.length = k ∧ ∀ a, S.ok a → S.t a = v → RR S g [a] = [a]}

theorem NN_map (k : ℕ) (x : E) (hx : B S x) (g : List E) (hg : g ∈ NN S k (S.t x)) :
    Lw S g [x] ∈ NN S k (S.s x) := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have hxx := h4 x hx.1 rfl
  have h5 := Lw_pth S g (S.t x) [x] h1 ⟨hx.1, rfl, trivial⟩
  rw [h2, hxx] at h5
  have h5a : pth S (B S) (S.s x) (Lw S g [x]) := h5.1
  have h5b : tg S (S.s x) (Lw S g [x]) = S.s x := h5.2
  refine ⟨h5a, h5b, by rw [Lw_len]; exact h3, ?_⟩
  intro a ha hat
  have hc : ctx S (S.s x) [a] := ⟨ha, hat, trivial⟩
  obtain ⟨x', h6, h7⟩ := RR_R S g x [a] hx.1 (pth_mono S (fun _ h => h.1) g _ h1) hc
  rw [hxx] at h6
  simp only [List.cons.injEq, and_true] at h6
  subst h6
  have h8 : RR S g (R S x [a]) = R S x [a] := h4 (S.p a x) (S.okp a x ha hx.1 hat) (S.tp a x ha hx.1 hat)
  rw [h8] at h7
  have h9 := RR_ctx S (Lw S g [x]) (S.s x) [a] (pth_mono S (fun _ h => h.1) _ _ h5a) hc
  rw [h5b] at h9
  exact (hx.2 _ _ hc h9 h7).symm

theorem NN_fin [Finite E] (k : ℕ) (v : V) : (NN S k v).Finite :=
  (List.finite_length_eq E k).subset (fun _ h => h.2.2.1)

theorem NN_inj (k : ℕ) (x : E) (hx : B S x) (g g' : List E) (hg : g ∈ NN S k (S.t x)) (hg' : g' ∈ NN S k (S.t x))
    (h : Lw S g [x] = Lw S g' [x]) : g = g' :=
  (Lw_inj S g g' (S.t x) (S.t x) [x] [x] (pth_mono S (fun _ h => h.1) _ _ hg.1)
    (pth_mono S (fun _ h => h.1) _ _ hg'.1) ⟨hx.1, rfl, trivial⟩ ⟨hx.1, rfl, trivial⟩ h
    (by rw [hg.2.2.2 x hx.1 rfl, hg'.2.2.2 x hx.1 rfl])).1

theorem NN_surj [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (k : ℕ) (x : E) (hx : B S x) (h : List E) (hh : h ∈ NN S k (S.s x)) :
    ∃ g ∈ NN S k (S.t x), h = Lw S g [x] := by
  have hc := eq_on_B' S conn (fun v => (NN S k v).ncard) (fun q hq =>
    Set.ncard_le_ncard_of_injOn (fun g => Lw S g [q]) (NN_map S k q hq)
      (fun a ha b hb h => NN_inj S k q hq a b ha hb h) (NN_fin S _ _)) x hx
  obtain ⟨g, hg, e⟩ := Set.surj_on_of_inj_on_of_ncard_le (s := NN S k (S.t x))
    (t := NN S k (S.s x)) (fun a _ => Lw S a [x]) (fun a ha => NN_map S k x hx a ha)
    (fun a b ha hb h => NN_inj S k x hx a b ha hb h) hc.ge (NN_fin S _ _) h hh
  exact ⟨g, hg, e⟩

def rp (h : List E) : ℕ → List E
  | 0 => []
  | m + 1 => h ++ rp h m

theorem rp_loop (h : List E) (v : V) (h1 : pth S (B S) v h) (h2 : tg S v h = v) (m : ℕ) :
    pth S (B S) v (rp h m) ∧ tg S v (rp h m) = v := by
  induction m with
  | zero => exact ⟨trivial, rfl⟩
  | succ m ih =>
    simp only [rp]
    rw [pth_append, tg_append, h2]
    exact ⟨⟨h1, ih.1⟩, ih.2⟩

/-- every good edge is the first edge of a good loop acting trivially on letters -/
theorem NN_start [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (y : E) (hy : B S y) : ∃ k g, y :: g ∈ NN S k (S.s y) := by
  obtain ⟨g, h1, h2⟩ := B_cycle S conn y hy
  have h3 : pth S (B S) (S.s y) (y :: g) := ⟨hy, rfl, h1⟩
  have h4 : tg S (S.s y) (y :: g) = S.s y := h2
  have h3' := pth_mono S (fun _ h => h.1) _ _ h3
  let A : Type := {a : E // S.ok a ∧ S.t a = S.s y}
  have hf : ∀ a : A, ∃ a' : A, RR S (y :: g) [a.1] = [a'.1] := by
    intro a
    have h5 := RR_ctx S (y :: g) (S.s y) [a.1] h3' ⟨a.2.1, a.2.2, trivial⟩
    have h6 := RR_len S (y :: g) [a.1]
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 h6
    rw [hb, h4] at h5
    exact ⟨⟨b, h5.1, h5.2.1⟩, hb⟩
  choose f hf using hf
  have hinj : Function.Injective f := by
    intro a b hab
    have := RR_inj S (y :: g) (S.s y) h3 [a.1] [b.1] ⟨a.2.1, a.2.2, trivial⟩ ⟨b.2.1, b.2.2, trivial⟩
      (by rw [hf, hf, hab])
    simp only [List.cons.injEq, and_true] at this
    exact Subtype.ext this
  have hit : ∀ (m : ℕ) (a : A), RR S (rp (y :: g) m) [a.1] = [(f^[m] a).1] := by
    intro m
    induction m with
    | zero => intro a; rfl
    | succ m ih =>
      intro a
      simp only [rp]
      rw [RR_append, hf, ih]
      rfl
  have := Fintype.ofFinite A
  have hm := Nat.factorial_pos (Fintype.card A)
  obtain ⟨m, hm'⟩ : ∃ m, (Fintype.card A).factorial = m + 1 := ⟨(Fintype.card A).factorial - 1, by omega⟩
  have hl := rp_loop S (y :: g) (S.s y) h3 h4 (m + 1)
  refine ⟨_, g ++ rp (y :: g) m, hl.1, hl.2, rfl, ?_⟩
  intro a ha hat
  have h7 := hit (m + 1) ⟨a, ha, hat⟩
  have h8 : f^[m + 1] ⟨a, ha, hat⟩ = ⟨a, ha, hat⟩ := by
    rw [← hm']
    exact Function.isPeriodicPt_factorial_card_of_mem_periodicPts (hinj.mem_periodicPts _)
  rw [h8] at h7
  exact h7

def Bo (v : V) : Set E := {q | B S q ∧ S.s q = v}

theorem l_map (x : E) (hx : B S x) (q : E) (hq : q ∈ Bo S (S.t x)) : S.l x q ∈ Bo S (S.s x) :=
  ⟨B_l S hx.1 hq.1 hq.2.symm, S.sl x q hx.1 hq.1.1 hq.2.symm⟩

theorem l_surj [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (x : E) (hx : B S x) (y : E) (hy : y ∈ Bo S (S.s x)) : ∃ q ∈ Bo S (S.t x), y = S.l x q := by
  obtain ⟨k, g, hg⟩ := NN_start S conn y hy.1
  rw [hy.2] at hg
  obtain ⟨g', hg', e⟩ := NN_surj S conn k x hx _ hg
  cases g' with
  | nil => simp [Lw] at e
  | cons q g' =>
    simp only [Lw, List.cons.injEq] at e
    exact ⟨q, ⟨hg'.1.1, hg'.1.2.1⟩, e.1⟩

theorem l_inj [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (x : E) (hx : B S x) (q q' : E) (hq : q ∈ Bo S (S.t x)) (hq' : q' ∈ Bo S (S.t x))
    (h : S.l x q = S.l x q') : q = q' := by
  have hc := eq_on_B S conn (fun v => (Bo S v).ncard) (fun x hx => by
    have h1 : Bo S (S.s x) ⊆ S.l x '' Bo S (S.t x) := by
      intro y hy
      obtain ⟨q, h1, h2⟩ := l_surj S conn x hx y hy
      exact ⟨q, h1, h2.symm⟩
    exact (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite _))) x hx
  exact Set.inj_on_of_surj_on_of_ncard_le (s := Bo S (S.t x)) (t := Bo S (S.s x)) (fun a _ => S.l x a)
    (fun a ha => l_map S x hx a ha)
    (fun b hb => by obtain ⟨q, h1, h2⟩ := l_surj S conn x hx b hb; exact ⟨q, h1, h2.symm⟩)
    hc.ge hq hq' h (Set.toFinite _)

theorem Lw_eq [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (g : List E) : ∀ v w w', pth S (B S) v g → ctx S v w → ctx S v w' →
    (∀ b, B S b → S.s b = v → sec S b w = sec S b w') → Lw S g w = Lw S g w' := by
  induction g with
  | nil => intro v w w' _ _ _ _; rfl
  | cons q g ih =>
    intro v w w' hg h h' hk
    obtain ⟨a1, rfl, a3⟩ := hg
    have hx := hk q a1 rfl
    have r1 := R_ctx S w q a1.1 h
    have r2 := R_ctx S w' q a1.1 h'
    simp only [Lw]
    rw [hx, ih _ _ (R S q w') a3 r1.1 r2.1 ?_]
    intro b hb hsb
    have c1 := (R_comp S w q b a1.1 hb.1 hsb.symm h).2.1
    have c2 := (R_comp S w' q b a1.1 hb.1 hsb.symm h').2.1
    rw [hk _ (B_l S a1.1 hb hsb.symm) (S.sl q b a1.1 hb.1 hsb.symm), c2, ← hx] at c1
    have r1' := r1.1
    have r2' := r2.1
    rw [← hsb] at r1' r2'
    have d1 := R_ctx S _ b hb.1 r1'
    have d2 := R_ctx S _ b hb.1 r2'
    refine (l_inj S conn (sec S q w) (B_sec S w q a1 h) _ _ ⟨B_sec S _ b hb r1', ?_⟩ ⟨B_sec S _ b hb r2', ?_⟩ c1.symm)
    · rw [d1.2.2.1, r1.2.2.2, hsb]
    · rw [d2.2.2.1, hx, r2.2.2.2, hsb]

theorem exists_D0 [Finite E] : ∃ D : ℕ, ∀ q, S.ok q →
    (∀ w w', ctx S (S.s q) w → ctx S (S.s q) w' → w.length ≤ D → w'.length ≤ D → R S q w = R S q w' → w = w') →
    B S q := by
  have h : ∀ q, ∃ n : ℕ, S.ok q → (∀ w w', ctx S (S.s q) w → ctx S (S.s q) w' → w.length ≤ n → w'.length ≤ n →
      R S q w = R S q w' → w = w') → B S q := by
    intro q
    by_cases hq : B S q
    · exact ⟨0, fun _ _ => hq⟩
    · by_cases hok : S.ok q
      · have : ∃ w w', ctx S (S.s q) w ∧ ctx S (S.s q) w' ∧ R S q w = R S q w' ∧ w ≠ w' := by
          by_contra hc
          push Not at hc
          exact hq ⟨hok, fun w w' h h' e => hc w w' h h' e⟩
        obtain ⟨w, w', h, h', e, hne⟩ := this
        exact ⟨max w.length w'.length, fun _ H =>
          absurd (H w w' h h' (le_max_left _ _) (le_max_right _ _) e) hne⟩
      · exact ⟨0, fun h => absurd h hok⟩
  choose n hn using h
  obtain ⟨D, hD⟩ := Finite.exists_le n
  exact ⟨D, fun q hq H => hn q hq (fun w w' h h' l l' e => H w w' h h' (l.trans (hD q)) (l'.trans (hD q)) e)⟩

theorem all_good [Finite E] (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q)
    (D : ℕ) (hD : ∀ q, S.ok q →
    (∀ w w', ctx S (S.s q) w → ctx S (S.s q) w' → w.length ≤ D → w'.length ≤ D → R S q w = R S q w' → w = w') →
    B S q) (g : List E) : ∀ v, pth S S.ok v g →
    (∀ w w', ctx S v w → ctx S v w' → w.length ≤ D → w'.length ≤ D → RR S g w = RR S g w' → w = w') →
    pth S (B S) v g := by
  induction g with
  | nil => intro v _ _; trivial
  | cons q g ih =>
    intro v hg H
    obtain ⟨a1, rfl, a3⟩ := hg
    have hq : B S q := hD q a1 (fun w w' h h' l l' e => H w w' h h' l l' (by simp only [RR]; rw [e]))
    refine ⟨hq, rfl, ih _ a3 ?_⟩
    intro w w' h h' l l' e
    obtain ⟨z, hz, rfl⟩ := B_surj S conn q hq w h
    obtain ⟨z', hz', rfl⟩ := B_surj S conn q hq w' h'
    rw [R_len] at l l'
    rw [H z z' hz hz' l l' e]

theorem ctx_app (w w' : List E) : ∀ v, ctx S v (w ++ w') ↔ ctx S v w ∧ ctx S (far S v w) w' := by
  induction w with
  | nil => intro v; simp [ctx, far]
  | cons q g ih => intro v; simp [ctx, far, ih, and_assoc]

theorem far_app (w w' : List E) : ∀ v, far S v (w ++ w') = far S (far S v w) w' := by
  induction w with
  | nil => intro v; rfl
  | cons q g ih => intro v; simp [far, ih]

theorem exists_D1 [Finite E] [Finite V] : ∃ D : ℕ, ∀ v w, ctx S v w →
    ∃ w', ctx S v w' ∧ w'.length ≤ D ∧ far S v w' = far S v w ∧ ∀ b, sec S b w = sec S b w' := by
  have h : ∀ k : V × V × (E → E), ∃ n : ℕ, ∀ w, ctx S k.1 w → far S k.1 w = k.2.1 → (fun b => sec S b w) = k.2.2 →
      ∃ w', ctx S k.1 w' ∧ w'.length ≤ n ∧ far S k.1 w' = far S k.1 w ∧ ∀ b, sec S b w = sec S b w' := by
    intro k
    by_cases hk : ∃ w', ctx S k.1 w' ∧ far S k.1 w' = k.2.1 ∧ (fun b => sec S b w') = k.2.2
    · obtain ⟨w', h1, h2, h3⟩ := hk
      refine ⟨w'.length, fun w h4 h5 h6 => ⟨w', h1, le_rfl, by rw [h2, h5], fun b => ?_⟩⟩
      exact congrFun (h6.trans h3.symm) b
    · exact ⟨0, fun w h4 h5 h6 => absurd ⟨w, h4, h5, h6⟩ hk⟩
  choose n hn using h
  obtain ⟨D, hD⟩ := Finite.exists_le n
  refine ⟨D, fun v w h => ?_⟩
  obtain ⟨w', h1, h2, h3⟩ := hn (v, far S v w, fun b => sec S b w) w h rfl rfl
  exact ⟨w', h1, h2.trans (hD _), h3⟩

/-- the depth bound -/
theorem depth_bound [Finite E] [Finite V]
    (conn : ∀ q, S.ok q → ∃ w, ctx S (S.s q) w ∧ far S (S.s q) w = S.t q) :
    ∃ D : ℕ, ∀ v g, pth S S.ok v g → (∀ w, ctx S v w → w.length ≤ D → RR S g w = w) →
      ∀ w, ctx S v w → RR S g w = w := by
  obtain ⟨D0, h0⟩ := exists_D0 S
  obtain ⟨D1, h1⟩ := exists_D1 S
  refine ⟨max D0 (D1 + 1), fun v g hg H => ?_⟩
  have hB := all_good S conn D0 h0 g v hg (fun w w' h h' l l' e => by
    rw [H w h (l.trans (le_max_left _ _)), H w' h' (l'.trans (le_max_left _ _))] at e
    exact e)
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; exact List.length_eq_zero_iff.1 (RR_len S g [])
  | append_singleton w a ih =>
    intro hw
    rw [ctx_app] at hw
    obtain ⟨w', h2, h3, h4, h5⟩ := h1 v w hw.1
    have h6 := Lw_eq S conn g v w w' hB hw.1 h2 (fun b _ _ => h5 b)
    have h7 : ctx S v (w' ++ [a]) := by rw [ctx_app, h4]; exact ⟨h2, hw.2⟩
    have h8 := H _ h7 (by simp only [List.length_append, List.length_singleton]; omega)
    rw [RR_app, H w' h2 (by omega)] at h8
    have h9 := List.append_cancel_left h8
    rw [RR_app, ih hw.1, h6, h9]

end HB

namespace TR
open OMA.S_mo_510916_c2

variable {X M : Type} [Monoid M]

theorem yb_eqs (r : X × X → X × X) (h : IsYangBaxter r) (x y z : X) :
    (r ((r (x, y)).1, (r ((r (x, y)).2, z)).1)).1 = (r (x, (r (y, z)).1)).1 ∧
    (r ((r (x, y)).1, (r ((r (x, y)).2, z)).1)).2 = (r ((r (x, (r (y, z)).1)).2, (r (y, z)).2)).1 ∧
    (r ((r (x, y)).2, z)).2 = (r ((r (x, (r (y, z)).1)).2, (r (y, z)).2)).2 := by
  have h1 := congrFun h (x, y, z)
  simp only [Function.comp, r12, r23, Prod.ext_iff] at h1
  exact h1

theorem mid_mem (τ : X → M) (C : Set M) (hC : IsRClass τ C) (s a b : M) (hs : s ∈ C)
    (ha : a ∈ actionMonoid τ) (hb : b ∈ actionMonoid τ) (h : s * a * b ∈ C) : s * a ∈ C := by
  obtain ⟨c, hc, rfl⟩ := hC
  obtain ⟨h1, ⟨p, hp, h2⟩, _⟩ := hs
  obtain ⟨_, _, ⟨q, hq, h3⟩⟩ := h
  exact ⟨mul_mem h1 ha, ⟨p * a, mul_mem hp ha, by rw [← mul_assoc, h2]⟩,
    ⟨b * q, mul_mem hb hq, by rw [← mul_assoc, h3]⟩⟩

theorem tau_mem (τ : X → M) (x : X) : τ x ∈ actionMonoid τ := Submonoid.subset_closure ⟨x, rfl⟩

theorem row (r : X × X → X × X) (τ : X → M) (hc : Compatible r τ) (C : Set M) (hC : IsRClass τ C)
    (a q : M × X) (ha : a ∈ Germs τ C) (hq : q ∈ Germs τ C) (h : bd1 τ a = bd0 q) :
    CompletedRow r τ C a q := by
  have e : bd1 τ (dn r τ a q) = bd1 τ q := by
    have h1 := hc a.2 q.2
    have h2 : a.1 * τ a.2 = q.1 := h
    show a.1 * τ (r (a.2, q.2)).1 * τ (r (a.2, q.2)).2 = q.1 * τ q.2
    rw [mul_assoc, ← h1, ← mul_assoc, h2]
  have h3 : bd1 τ (dn r τ a q) ∈ C := by rw [e]; exact hq.2
  have h4 : a.1 * τ (r (a.2, q.2)).1 ∈ C :=
    mid_mem τ C hC a.1 _ _ ha.1 (tau_mem τ _) (tau_mem τ _) h3
  exact ⟨ha, hq, h, ⟨ha.1, h4⟩, ⟨h4, h3⟩⟩

/-- the quiver of retained germs -/
def quiver (r : X × X ≃ X × X) (τ : X → M) (hy : IsYangBaxter r) (hc : Compatible r τ) (C : Set M)
    (hC : IsRClass τ C) : HB.BQ (M × X) M where
  s := bd0
  t := bd1 τ
  ok := fun e => e ∈ Germs τ C
  l := up r
  p := dn r τ
  okl := fun a q ha hq h => (row r τ hc C hC a q ha hq h).2.2.2.1
  okp := fun a q ha hq h => (row r τ hc C hC a q ha hq h).2.2.2.2
  sl := fun a q _ _ _ => rfl
  tl := fun a q _ _ _ => rfl
  tp := by
    intro a q ha hq h
    have h1 := hc a.2 q.2
    have h2 : a.1 * τ a.2 = q.1 := h
    show a.1 * τ (r (a.2, q.2)).1 * τ (r (a.2, q.2)).2 = q.1 * τ q.2
    rw [mul_assoc, ← h1, ← mul_assoc, h2]
  inj := by
    intro a q a' q' ha hq h ha' hq' h' e1 e2
    have h2 : a.1 * τ a.2 = q.1 := h
    have h2' : a'.1 * τ a'.2 = q'.1 := h'
    simp only [up, dn, Prod.mk.injEq] at e1 e2
    have h3 : (a.2, q.2) = (a'.2, q'.2) := r.injective (Prod.ext e1.2 e2.2)
    simp only [Prod.mk.injEq] at h3
    have h4 : a = a' := Prod.ext e1.1 h3.1
    refine ⟨h4, Prod.ext ?_ h3.2⟩
    rw [← h2, ← h2', h4]
  y1 := by
    intro a q b _ _ _ _ _
    have h := yb_eqs r hy a.2 q.2 b.2
    exact Prod.ext rfl h.1
  y2 := by
    intro a q b ha hq hb h1 h2
    have h := yb_eqs r hy a.2 q.2 b.2
    refine Prod.ext ?_ h.2.1
    show a.1 * τ _ = a.1 * τ _
    exact congrArg (fun z => a.1 * τ z) h.1
  y3 := by
    intro a q b ha hq hb h1 h2
    have h := yb_eqs r hy a.2 q.2 b.2
    refine Prod.ext ?_ h.2.2
    have c1 := hc (r (a.2, q.2)).1 (r ((r (a.2, q.2)).2, b.2)).1
    show a.1 * τ (r (a.2, q.2)).1 * τ (r ((r (a.2, q.2)).2, b.2)).1 =
      a.1 * τ (r (a.2, (r (q.2, b.2)).1)).1 * τ (r ((r (a.2, (r (q.2, b.2)).1)).2, (r (q.2, b.2)).2)).1
    rw [mul_assoc, c1, h.1, h.2.1, ← mul_assoc]

section
variable (r : X × X ≃ X × X) (τ : X → M) (hy : IsYangBaxter r) (hc : Compatible r τ) (C : Set M)
    (hC : IsRClass τ C)

theorem tree_iff (w : List (M × X)) : ∀ t, InTree τ C t w ↔ HB.ctx (quiver r τ hy hc C hC) t w := by
  induction w with
  | nil => intro t; exact Iff.rfl
  | cons a w ih => intro t; exact and_congr Iff.rfl (and_congr Iff.rfl (ih _))

theorem profile_eq (w : List (M × X)) : ∀ q, q ∈ Germs τ C → InTree τ C (bd0 q) w →
    profile r τ C q w = some (HB.R (quiver r τ hy hc C hC) q w) := by
  induction w with
  | nil => intro q _ _; rfl
  | cons a w ih =>
    intro q hq h
    obtain ⟨h1, h2, h3⟩ := h
    have hr := row r τ hc C hC a q h1 hq h2
    have h4 := ih (up r a q) hr.2.2.2.1 h3
    simp only [profile]
    rw [if_pos hr, h4]
    rfl

theorem pth_snoc (P : M × X → Prop) (g : List (M × X)) (q : M × X) (S : HB.BQ (M × X) M) (v : M)
    (h : HB.pth S P v g) (h1 : P q) (h2 : S.s q = HB.tg S v g) : HB.pth S P v (g ++ [q]) ∧
      HB.tg S v (g ++ [q]) = S.t q := by
  rw [HB.pth_append, HB.tg_append]
  exact ⟨⟨h, h1, h2, trivial⟩, rfl⟩

theorem mor_path (t t' : M) (g : List (M × X) → Option (List (M × X))) (h : Mor r τ C t t' g) :
    ∃ l, HB.pth (quiver r τ hy hc C hC) (quiver r τ hy hc C hC).ok t l ∧ HB.tg (quiver r τ hy hc C hC) t l = t' ∧
      ∀ w, InTree τ C t w → g w = some (HB.RR (quiver r τ hy hc C hC) l w) := by
  induction h with
  | id ht => exact ⟨[], trivial, rfl, fun w _ => rfl⟩
  | comp t' g q hg hq h ih =>
    obtain ⟨l, h1, h2, h3⟩ := ih
    have h4 := pth_snoc _ l q (quiver r τ hy hc C hC) t h1 hq (by rw [h2]; exact h)
    refine ⟨l ++ [q], h4.1, h4.2, ?_⟩
    intro w hw
    have h5 := HB.RR_ctx (quiver r τ hy hc C hC) l t w h1 ((tree_iff r τ hy hc C hC w t).1 hw)
    rw [h2, ← h] at h5
    have h6 := profile_eq r τ hy hc C hC _ q hq ((tree_iff r τ hy hc C hC _ _).2 h5)
    rw [HB.RR_append]
    show (g w).bind (profile r τ C q) = _
    rw [h3 w hw]
    exact h6

theorem conn_list (l : List M) : ∀ s, s ∈ C → (∀ y ∈ l, y ∈ Set.range τ) → s * l.prod ∈ C →
    ∃ w, HB.ctx (quiver r τ hy hc C hC) (s * l.prod) w ∧ HB.far (quiver r τ hy hc C hC) (s * l.prod) w = s := by
  induction l with
  | nil => intro s _ _ _; exact ⟨[], trivial, by simp [HB.far]⟩
  | cons y l ih =>
    intro s hs hl h
    obtain ⟨x, rfl⟩ := hl y (by simp)
    rw [List.prod_cons, ← mul_assoc] at h ⊢
    have hl' : ∀ y ∈ l, y ∈ Set.range τ := fun y hy => hl y (by simp [hy])
    have h1 : s * τ x ∈ C := mid_mem τ C hC s _ _ hs (tau_mem τ x)
      (Submonoid.list_prod_mem _ (fun y hy => Submonoid.subset_closure (hl' y hy))) h
    obtain ⟨w, h2, h3⟩ := ih (s * τ x) h1 hl' h
    refine ⟨w ++ [(s, x)], ?_, ?_⟩
    · rw [HB.ctx_app, h3]; exact ⟨h2, ⟨hs, h1⟩, rfl, trivial⟩
    · rw [HB.far_app]; rfl

theorem conn (q : M × X) (hq : q ∈ Germs τ C) :
    ∃ w, HB.ctx (quiver r τ hy hc C hC) (bd0 q) w ∧ HB.far (quiver r τ hy hc C hC) (bd0 q) w = bd1 τ q := by
  have h0 : ∃ p ∈ actionMonoid τ, bd1 τ q * p = bd0 q := by
    obtain ⟨h1, h2⟩ := hq
    have hC' := hC
    obtain ⟨c, hcm, hCe⟩ := hC'
    rw [hCe] at h1 h2
    obtain ⟨_, ⟨p, hp, h3⟩, _⟩ := h1
    obtain ⟨_, _, ⟨p', hp', h4⟩⟩ := h2
    exact ⟨p' * p, mul_mem hp' hp, by rw [← mul_assoc, h4, h3]⟩
  obtain ⟨p, hp, h1⟩ := h0
  obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hp
  have h2 := conn_list r τ hy hc C hC l (bd1 τ q) hq.2 hl (by rw [h1]; exact hq.1)
  rw [h1] at h2
  exact h2

end
end TR

open OMA.S_mo_510916_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_510916_c2.main := by
  intro X M _ _ _ r τ hy hc C hC
  obtain ⟨D, hD⟩ := HB.depth_bound (TR.quiver r τ hy hc C hC) (TR.conn r τ hy hc C hC)
  have key : ∀ d ≥ D, ∀ t, ∀ g ∈ N r τ C d t, ∀ w, InTree τ C t w → g w = some w := by
    intro d hd t g hg w hw
    obtain ⟨⟨h1, _⟩, h2⟩ := hg
    obtain ⟨l, h3, h4, h5⟩ := TR.mor_path r τ hy hc C hC t t g h1
    have h6 := hD t l h3 (fun w hw hl => by
      have hw' := (TR.tree_iff r τ hy hc C hC w t).2 hw
      have h7 := h2 w hw' (hl.trans hd)
      rw [h5 w hw'] at h7
      exact Option.some.inj h7) w ((TR.tree_iff r τ hy hc C hC w t).1 hw)
    rw [h5 w hw, h6]
  refine ⟨D, fun d hd t ht => ⟨key d hd t, ?_, ?_⟩⟩
  · rw [Set.sdiff_eq_empty]
    intro g hg
    exact ⟨hg.1, fun w hw _ => key d hd t g hg w hw⟩
  · intro g hg e he het
    have hg' := key (d + 1) (by omega) t g hg
    have sec_id : ∀ e ∈ Germs τ C, bd1 τ e = t → ∀ h, IsSection τ C g e h → ∀ w, InTree τ C (bd0 e) w →
        h w = some w := by
      intro e he het h hs w hw
      obtain ⟨b, hb⟩ := hs
      obtain ⟨w', h1, h2⟩ := hb w hw
      rw [hg' (e :: w) ⟨he, het, hw⟩] at h2
      simp only [Option.some.injEq, List.cons.injEq] at h2
      rw [h1, h2.2]
    refine ⟨⟨some, ⟨⟨Mor.id _ he.1, fun w _ => ⟨w, rfl, rfl⟩⟩, fun w _ _ => rfl⟩, e, fun w hw =>
      ⟨w, rfl, hg' (e :: w) ⟨he, het, hw⟩⟩⟩, ?_⟩
    intro e' he' het' h h' hs hs' θ hθ w hw
    obtain ⟨l, h3, h4, h5⟩ := TR.mor_path r τ hy hc C hC _ _ θ hθ
    have h6 := HB.RR_ctx (TR.quiver r τ hy hc C hC) l _ w h3 ((TR.tree_iff r τ hy hc C hC w _).1 hw)
    rw [h4] at h6
    have h7 := sec_id e' he' het' h' hs' _ ((TR.tree_iff r τ hy hc C hC _ _).2 h6)
    rw [sec_id e he het h hs w hw, h5 w hw]
    exact (h5 w hw).trans h7.symm
