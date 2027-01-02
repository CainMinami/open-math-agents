import OMAStatements.S_mo_485048_c2

namespace OMA.S_mo_485048_c2

variable {L K : List ℕ} {r n : ℕ} {α : Ordinal.{0}}

def Term.sub (E W : Term) : Term → Term
  | .ctx => E
  | .wit => W
  | .zero => .zero
  | .one => .one
  | .pair a b => .pair (sub E W a) (sub E W b)
  | .fst a => .fst (sub E W a)
  | .snd a => .snd (sub E W a)

/-- Substitute the two registers, move the graph to row `t`, replace the relation atoms. -/
def changeQ (E W t : Term) (B : ∀ {k}, Sym L k → (Fin k → Term) → QF K) : QF L → QF K
  | .eq a b => .eq (Term.sub E W a) (Term.sub E W b)
  | .mem a b => .mem (Term.sub E W a) (Term.sub E W b)
  | .rel i v => B i (Term.sub E W ∘ v)
  | .graph a b => .graph (.pair t (Term.sub E W a)) (Term.sub E W b)
  | .neg p => .neg (changeQ E W t B p)
  | .conj p q => .conj (changeQ E W t B p) (changeQ E W t B q)
  | .disj p q => .disj (changeQ E W t B p) (changeQ E W t B q)

variable (c : Coding α) (f : D α → D α) (e w : D α)

theorem change_eval (M : Model K α)
    (E W t : Term) (B : ∀ {k}, Sym L k → (Fin k → Term) → QF K) (N : Model L α)
    (hb : ∀ {k} (i : Sym L k) v, (B i v).eval c M f e w ↔ N i (Term.eval c e w ∘ v))
    (q : QF L) :
    (changeQ E W t B q).eval c M f e w ↔
      q.eval c N (f ∘ c.pair (t.eval c e w)) (E.eval c e w) (W.eval c e w) := by
  have h : ∀ a, (Term.sub E W a).eval c e w = a.eval c (E.eval c e w) (W.eval c e w) := by
    intro a
    induction a <;> simp [Term.sub, Term.eval, *]
  induction q <;> simp_all [changeQ, QF.eval, Term.eval, Function.comp_def]

theorem move_eval (M : Model L α) (E W t : Term) (q : QF L) :
    (changeQ E W t .rel q).eval c M f e w ↔
      q.eval c M (f ∘ c.pair (t.eval c e w)) (E.eval c e w) (W.eval c e w) :=
  change_eval c f e w M E W t _ M (fun _ _ => .rfl) q

/-- Split a total oracle into two independently prescribed rows. -/
theorem rows (g h : D α → D α) :
    ∃ f : D α → D α, f ∘ c.pair c.z = g ∧ f ∘ c.pair c.o = h :=
  ⟨fun t => if c.fst t = c.z then g (c.snd t) else h (c.snd t),
    funext fun y => by simp [c.left, c.right], funext fun y =>
      if he : c.o = c.z then (c.small he.symm).elim _ _ else by simp [he, c.left, c.right]⟩

def env (n : ℕ) (e : D α) (i : Fin n) : D α := c.fst (c.snd^[i] e)

theorem env_pair (x e : D α) :
    env c (n+1) (c.pair x e) = Fin.cons x (env c n e) :=
  funext (Fin.cases (c.left _ _) fun i => by simp [env, c.right])

def coord (i : Fin n) : Term := .fst (Term.snd^[i] .ctx)

def basic : Atom L n → QF L
  | .eq i j => .eq (coord i) (coord j)
  | .mem i j => .mem (coord i) (coord j)
  | .rel i v => .rel i (coord ∘ v)

/-- The context stores the assignment as nested pairs. For an existential
binder each candidate x gets a separate row of the oracle. If all candidates
fail, choice assembles their counterexamples into one oracle. For a universal
binder the zero row supplies x and the one row supplies the remaining oracle.
The witness carries x so that the graph check needs no function terms. -/
theorem normalizeFO (p : FO L n) : ∃ q : QF L,
    ∀ α (c : Coding α) (M : Model L α) e,
      p.eval M (env c n e) ↔ ∀ f, ∃ w, q.eval c M f e w := by
  induction p with
  | @lit n b a =>
    refine ⟨if b then basic a else .neg (basic a), fun α c M e => ?_⟩
    have := Nonempty.intro c.z
    have h (i : Fin n) (w) : (coord i).eval c e w = env c n e i := congrArg c.fst <|
      Function.Semiconj.iterate_right (f := Term.eval c e w) (fun _ => rfl) i _
    cases b <;> cases a <;> simp [FO.eval, basic, QF.eval, Atom.eval, Function.comp_def, h]
  | conj p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨.conj (changeQ .ctx (.fst .wit) .zero .rel a) (changeQ .ctx (.snd .wit) .one .rel b),
      fun α c M e => ?_⟩
    simp only [FO.eval, ha, hb, QF.eval, move_eval, Term.eval]
    refine ⟨fun ⟨u, v⟩ f => ?_, fun h => ⟨fun g => ?_, fun g => ?_⟩⟩
    · obtain ⟨x, hx⟩ := u (f ∘ c.pair c.z)
      obtain ⟨y, hy⟩ := v (f ∘ c.pair c.o)
      exact ⟨c.pair x y, by simp [c.left, c.right, hx, hy]⟩
    all_goals
      obtain ⟨f, hf, hf'⟩ := rows c g g
      obtain ⟨w, hw, hw'⟩ := h f
    exacts [⟨_, hf ▸ hw⟩, ⟨_, hf' ▸ hw'⟩]
  | disj p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨.disj (changeQ .ctx .wit .zero .rel a) (changeQ .ctx .wit .one .rel b), fun α c M e => ?_⟩
    simp only [FO.eval, ha, hb, QF.eval, move_eval, Term.eval]
    refine ⟨fun H f => H.elim (fun u => (u _).imp fun _ => .inl) fun v => (v _).imp fun _ => .inr,
      fun h => ?_⟩
    by_contra! bad
    obtain ⟨⟨g, hg⟩, k, hk⟩ := bad
    obtain ⟨f, rfl, rfl⟩ := rows c g k
    obtain ⟨w, hw⟩ := h f
    exact hw.elim (hg w) (hk w)
  | ex p hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨changeQ (.pair (.fst .wit) .ctx) (.snd .wit) (.fst .wit) .rel a, fun α c M e => ?_⟩
    simp only [FO.eval, ← env_pair, ha, move_eval, Term.eval]
    refine ⟨fun ⟨x, hx⟩ f => ?_, fun h => ?_⟩
    · obtain ⟨w, hw⟩ := hx (f ∘ c.pair x)
      exact ⟨c.pair x w, by simpa [c.left, c.right] using hw⟩
    · by_contra! bad
      choose g hg using bad
      obtain ⟨w, hw⟩ := h fun t => g (c.fst t) (c.snd t)
      exact hg (c.fst w) (c.snd w) (by simpa [Function.comp_def, c.left, c.right] using hw)
  | all p hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨.conj (.graph (.pair .zero .zero) (.fst .wit))
      (changeQ (.pair (.fst .wit) .ctx) (.snd .wit) .one .rel a), fun α c M e => ?_⟩
    simp only [FO.eval, ← env_pair, ha, QF.eval, move_eval, Term.eval]
    refine ⟨fun h f => ?_, fun h x g => ?_⟩
    · obtain ⟨w, hw⟩ := h (f (c.pair c.z c.z)) (f ∘ c.pair c.o)
      exact ⟨c.pair (f (c.pair c.z c.z)) w, by simpa [c.left, c.right] using hw⟩
    · obtain ⟨f, hf, rfl⟩ := rows c (fun _ => x) g
      obtain ⟨w, hx, hw⟩ := h f
      exact ⟨c.snd w, (congrFun hf c.z).symm.trans hx ▸ hw⟩

def replaceHead (T : (Fin r → Term) → QF L) : ∀ {k}, Sym (r :: L) k → (Fin k → Term) → QF L
  | _, .here => T
  | _, .there i => .rel i

/-- One copy of `q` reads the relation off the graph; in a singleton that only
gives the full relation, so a second copy uses the empty one. -/
def closeQ (q : QF (r :: L)) : QF L :=
  .conj (changeQ .ctx (.fst .wit) .one (replaceHead fun v =>
      .graph (.pair .zero (Fin.foldr r (fun i => .pair (v i)) .zero)) .zero) q)
    (changeQ .ctx (.snd .wit) .one (replaceHead fun _ => .neg (.eq .zero .zero)) q)

def readRel (v : Fin r → D α) : Prop :=
  f (c.pair c.z (Fin.foldr r (fun i => c.pair (v i)) c.z)) = c.z

theorem pack_eval (v : Fin r → Term) :
    Term.eval c e w (Fin.foldr r (fun i => .pair (v i)) .zero) =
      Fin.foldr r (fun i => c.pair ((v i).eval c e w)) c.z := by
  induction r <;> simp [Fin.foldr_succ, Term.eval, *]

theorem unpack (v : Fin r → D α) :
    env c r (Fin.foldr r (fun i => c.pair (v i)) c.z) = v := by
  induction r with
  | zero => exact funext nofun
  | succ k ih =>
    rw [Fin.foldr_succ, env_pair, ih]
    exact Fin.cons_self_tail v

end OMA.S_mo_485048_c2

open OMA.S_mo_485048_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_485048_c2.main :=
  fun _ p => by
  induction p with
  | matrix p =>
    obtain ⟨q, hq⟩ := normalizeFO p
    refine ⟨q, fun α c M => ?_⟩
    rw [Sentence.eval, Subsingleton.elim Fin.elim0 (env c 0 c.z)]
    apply hq
  | universal p ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨closeQ q, fun α c M => ?_⟩
    classical
    have E f w : (closeQ q).eval c M f c.z w ↔ _ :=
      and_congr (change_eval c f c.z w M _ _ _ _ (extend M (readRel c f)) (fun i v => by
          cases i <;> simp [replaceHead, extend, readRel, QF.eval, Term.eval, pack_eval]) q)
        (change_eval c f c.z w M _ _ _ _ (extend M fun _ => False) (fun i v => by
          cases i <;> simp [replaceHead, extend, QF.eval]) q)
    simp only [Sentence.eval, hq α c, E, Term.eval]
    refine ⟨fun h f => ?_, fun h R g => ?_⟩
    · obtain ⟨u, hu⟩ := h (readRel c f) (f ∘ c.pair c.o)
      obtain ⟨v, hv⟩ := h (fun _ => False) (f ∘ c.pair c.o)
      exact ⟨c.pair u v, by simp [c.left, c.right, hu, hv]⟩
    · obtain ⟨f, hf, rfl⟩ := rows c (fun t => if R (env c _ t) then c.z else c.o) g
      obtain ⟨w, hw, hw'⟩ := h f
      by_cases H : readRel c f = R
      · exact ⟨c.fst w, H ▸ hw⟩
      obtain rfl : R = fun _ => False := funext fun v => eq_false fun hv => H <| funext fun u => by
        rw [readRel, show f _ = _ from congrFun hf _, unpack]
        by_cases hu : R u <;> simp [hu]
        exact fun he => hu (have := c.small he.symm; Subsingleton.elim v u ▸ hv)
      exact ⟨_, hw'⟩
