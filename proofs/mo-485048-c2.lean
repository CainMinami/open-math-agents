import OMAStatements.S_mo_485048_c2

namespace OMA.S_mo_485048_c2

variable {L K : List ℕ} {r n : ℕ} {α : Ordinal.{0}}


def Term.sub (E W : Term) : Term → Term
  | .ctx => E
  | .wit => W
  | .zero => .zero
  | .one => .one
  | .pair a b => .pair (Term.sub E W a) (Term.sub E W b)
  | .fst a => .fst (Term.sub E W a)
  | .snd a => .snd (Term.sub E W a)

theorem sub_eval (c : Coding α) (e w : D α) (E W a : Term) :
    (Term.sub E W a).eval c e w = a.eval c (E.eval c e w) (W.eval c e w) := by
  induction a <;> simp_all [Term.sub, Term.eval]

def changeQ (E W : Term) (A : Term → Term)
    (B : ∀ {k}, Sym L k → (Fin k → Term) → QF K) : QF L → QF K
  | .eq a b => .eq (Term.sub E W a) (Term.sub E W b)
  | .mem a b => .mem (Term.sub E W a) (Term.sub E W b)
  | .rel i v => B i (Term.sub E W ∘ v)
  | .graph a b => .graph (A (Term.sub E W a)) (Term.sub E W b)
  | .neg p => .neg (changeQ E W A B p)
  | .conj p q => .conj (changeQ E W A B p) (changeQ E W A B q)
  | .disj p q => .disj (changeQ E W A B p) (changeQ E W A B q)

theorem change_eval (c : Coding α) (M : Model K α) (f : D α → D α) (e w : D α)
    (E W : Term) (A : Term → Term) (B : ∀ {k}, Sym L k → (Fin k → Term) → QF K)
    (g : D α → D α) (N : Model L α)
    (ha : ∀ a, f ((A a).eval c e w) = g (a.eval c e w))
    (hb : ∀ {k} (i : Sym L k) v, (B i v).eval c M f e w ↔ N i (Term.eval c e w ∘ v))
    (q : QF L) :
    (changeQ E W A B q).eval c M f e w ↔
      q.eval c N g (E.eval c e w) (W.eval c e w) := by
  induction q with
  | rel i v =>
    rw [changeQ, hb, QF.eval]
    exact iff_of_eq (congrArg (N i) (funext fun j => sub_eval c e w E W (v j)))
  | _ => simp_all only [changeQ, QF.eval, sub_eval]

def moveQ (E W : Term) (A : Term → Term) (q : QF L) : QF L :=
  changeQ E W A QF.rel q

theorem move_eval (c : Coding α) (M : Model L α) (f : D α → D α)
    (e w : D α) (E W t : Term) (q : QF L) :
    (moveQ E W (.pair t ·) q).eval c M f e w ↔
      q.eval c M (fun y => f (c.pair (t.eval c e w) y)) (E.eval c e w) (W.eval c e w) :=
  change_eval c M f e w E W (.pair t ·) QF.rel (fun y => f (c.pair (t.eval c e w) y)) M (fun _ => rfl) (by intros; rfl) q

/-- Split a total oracle into two independently prescribed rows. -/
theorem rows (c : Coding α) (g h : D α → D α) :
    ∃ f : D α → D α, (fun y => f (c.pair c.z y)) = g ∧
      (fun y => f (c.pair c.o y)) = h := by
  classical
  refine ⟨fun t => if c.fst t = c.z then g (c.snd t) else h (c.snd t), ?_, ?_⟩
  · funext y
    simp [c.left, c.right]
  · funext y
    by_cases he : c.o = c.z
    · exact (c.small he.symm).elim _ _
    · simp [he, c.left, c.right]

def coords : (n : ℕ) → Term → Fin n → Term
  | 0, _ => Fin.elim0
  | k+1, t => Fin.cons t.fst (coords k t.snd)

def env (c : Coding α) : (n : ℕ) → D α → Fin n → D α
  | 0, _ => Fin.elim0
  | k+1, e => Fin.cons (c.fst e) (env c k (c.snd e))

theorem env_pair (c : Coding α) (x e : D α) :
    env c (n+1) (c.pair x e) = Fin.cons x (env c n e) := by
  rw [env, c.left, c.right]

theorem coord_eval (c : Coding α) (e w : D α) (t : Term) (i : Fin n) :
    (coords n t i).eval c e w = env c n (t.eval c e w) i := by
  induction n generalizing t with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [coords, env, Term.eval]
    | succ j => simpa [coords, env, Term.eval] using ih t.snd j

def basic : Atom L n → QF L
  | .eq i j => .eq (coords n .ctx i) (coords n .ctx j)
  | .mem i j => .mem (coords n .ctx i) (coords n .ctx j)
  | .rel i v => .rel i (coords n .ctx ∘ v)

theorem basic_eval (c : Coding α) (M : Model L α) (f : D α → D α)
    (e w : D α) (a : Atom L n) :
    (basic a).eval c M f e w ↔ a.eval M (env c n e) := by
  cases a with
  | rel i v =>
    rw [basic, QF.eval, Atom.eval]
    exact iff_of_eq (congrArg (M i) (funext fun j => coord_eval c e w .ctx (v j)))
  | _ => simp [basic, QF.eval, Atom.eval, coord_eval, Term.eval]

/-- The context stores the assignment as nested pairs. For an existential
binder each candidate x gets a separate row of the oracle. If all candidates
fail, choice assembles their counterexamples into one oracle. For a universal
binder the zero row supplies x and the one row supplies the remaining oracle.
The witness carries x so that the graph check needs no function terms. -/
theorem normalizeFO (p : FO L n) : ∃ q : QF L,
    ∀ (α : Ordinal.{0}) (c : Coding α) (M : Model L α) (e : D α),
      p.eval M (env c n e) ↔ ∀ f, ∃ w, q.eval c M f e w := by
  induction p with
  | lit b a =>
    refine ⟨if b then basic a else .neg (basic a), ?_⟩
    intro α c M e
    let : Nonempty (D α) := ⟨c.z⟩
    cases b <;> simp [FO.eval, basic_eval, show ∀ q : QF L, ∀ f w,
      (QF.neg q).eval c M f e w ↔ ¬ q.eval c M f e w from by intros; rfl]
  | conj p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨.conj (moveQ .ctx (.fst .wit) (.pair .zero ·) a)
      (moveQ .ctx (.snd .wit) (.pair .one ·) b), ?_⟩
    intro α c M e
    rw [FO.eval, ha, hb]
    simp only [QF.eval, move_eval, Term.eval]
    constructor
    · rintro ⟨u, v⟩ f
      obtain ⟨x, hx⟩ := u (fun y => f (c.pair c.z y))
      obtain ⟨y, hy⟩ := v (fun t => f (c.pair c.o t))
      exact ⟨c.pair x y, by simpa [c.left, c.right] using And.intro hx hy⟩
    · intro h
      constructor
      · intro g
        obtain ⟨f, hf, _⟩ := rows c g g
        obtain ⟨w, hw, _⟩ := h f
        exact ⟨_, hf ▸ hw⟩
      · intro g
        obtain ⟨f, _, hf⟩ := rows c g g
        obtain ⟨w, _, hw⟩ := h f
        exact ⟨_, hf ▸ hw⟩
  | disj p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨.disj (moveQ .ctx .wit (.pair .zero ·) a)
      (moveQ .ctx .wit (.pair .one ·) b), ?_⟩
    intro α c M e
    rw [FO.eval, ha, hb]
    simp only [QF.eval, move_eval, Term.eval]
    constructor
    · rintro (u|v) f
      · obtain ⟨w, hw⟩ := u (fun y => f (c.pair c.z y))
        exact ⟨w, .inl hw⟩
      · obtain ⟨w, hw⟩ := v (fun y => f (c.pair c.o y))
        exact ⟨w, .inr hw⟩
    · intro h
      by_contra! bad
      obtain ⟨⟨g, hg⟩, k, hk⟩ := bad
      obtain ⟨f, hf, hf'⟩ := rows c g k
      obtain ⟨w, hw⟩ := h f
      rw [hf, hf'] at hw
      exact hw.elim (hg w) (hk w)
  | ex p hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨moveQ (.pair (.fst .wit) .ctx) (.snd .wit) (.pair (.fst .wit) ·) a, ?_⟩
    intro α c M e
    rw [FO.eval]
    simp only [← env_pair, ha, move_eval, Term.eval]
    constructor
    · rintro ⟨x, hx⟩ f
      obtain ⟨w, hw⟩ := hx (fun y => f (c.pair x y))
      exact ⟨c.pair x w, by simpa [c.left, c.right] using hw⟩
    · intro h
      by_contra! bad
      choose g hg using bad
      obtain ⟨w, hw⟩ := h (fun t => g (c.fst t) (c.snd t))
      exact hg (c.fst w) (c.snd w) (by simpa [c.left, c.right] using hw)
  | all p hp =>
    obtain ⟨a, ha⟩ := hp
    refine ⟨.conj (.graph (.pair .zero .zero) (.fst .wit))
      (moveQ (.pair (.fst .wit) .ctx) (.snd .wit) (.pair .one ·) a), ?_⟩
    intro α c M e
    rw [FO.eval]
    simp only [← env_pair, ha, QF.eval, move_eval, Term.eval]
    constructor
    · intro h f
      obtain ⟨w, hw⟩ := h (f (c.pair c.z c.z)) (fun y => f (c.pair c.o y))
      exact ⟨c.pair (f (c.pair c.z c.z)) w, by simpa [c.left, c.right] using hw⟩
    · intro h x g
      obtain ⟨f, hf, hf'⟩ := rows c (fun _ => x) g
      obtain ⟨w, hx, hw⟩ := h f
      rw [← hx, show f (c.pair c.z c.z) = x from congrFun hf c.z, hf'] at hw
      exact ⟨_, hw⟩

def packT : {k : ℕ} → (Fin k → Term) → Term
  | 0, _ => .zero
  | _+1, v => .pair (v 0) (packT (fun i => v i.succ))

def pack (c : Coding α) : {k : ℕ} → (Fin k → D α) → D α
  | 0, _ => c.z
  | _+1, v => c.pair (v 0) (pack c (fun i => v i.succ))

theorem unpack (c : Coding α) (v : Fin r → D α) :
    env c r (pack c v) = v := by
  induction r with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    rw [pack, env_pair, ih]
    funext i
    cases i using Fin.cases <;> simp

theorem pack_eval (c : Coding α) (e w : D α) (v : Fin r → Term) :
    (packT v).eval c e w = pack c (Term.eval c e w ∘ v) := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [packT, Term.eval, pack, ih]
    rfl

def replaceHead (T : (Fin r → Term) → QF L) :
    ∀ {k}, Sym (r :: L) k → (Fin k → Term) → QF L
  | _, .here => T
  | _, .there i => .rel i

def inst (T : (Fin r → Term) → QF L) (q : QF (r :: L)) : QF L :=
  changeQ .ctx .wit (.pair .one ·) (replaceHead T) q

theorem inst_eval (c : Coding α) (M : Model L α) (f : D α → D α)
    (e w : D α) (T : (Fin r → Term) → QF L) (R : (Fin r → D α) → Prop)
    (ht : ∀ v, (T v).eval c M f e w ↔ R (Term.eval c e w ∘ v)) (q : QF (r :: L)) :
    (inst T q).eval c M f e w ↔
      q.eval c (extend M R) (fun y => f (c.pair c.o y)) e w := by
  apply change_eval c M f e w .ctx .wit (.pair .one ·) (replaceHead T)
    (fun y => f (c.pair c.o y)) (extend M R) (fun _ => rfl) _ q
  intro k i v
  cases i with
  | here => exact ht v
  | there => rfl

/-- The graph test represents every relation when tags differ. In a
singleton it represents the full relation, so test the empty one too. -/
def closeQ (q : QF (r :: L)) : QF L :=
  .conj (inst (fun v => .graph (.pair .zero (packT v)) .zero) q)
    (.disj (.neg (.eq .zero .one)) (inst (fun _ => .neg (.eq .zero .zero)) q))

def readRel (c : Coding α) (f : D α → D α) (v : Fin r → D α) : Prop :=
  f (c.pair c.z (pack c v)) = c.z

theorem close_eval (c : Coding α) (M : Model L α) (f : D α → D α)
    (e w : D α) (q : QF (r :: L)) :
    (closeQ q).eval c M f e w ↔
    q.eval c (extend M (readRel c f)) (fun y => f (c.pair c.o y)) e w ∧
    (c.z ≠ c.o ∨ q.eval c (extend M (fun _ => False)) (fun y => f (c.pair c.o y)) e w) := by
  rw [closeQ, QF.eval, QF.eval]
  refine and_congr (inst_eval c M f e w _ (readRel c f) ?_ q)
    (or_congr Iff.rfl (inst_eval c M f e w _ (fun _ => False) ?_ q))
  · intro v
    simp [Term.eval, QF.eval, readRel, pack_eval]
  · intro v
    simp [Term.eval, QF.eval]

theorem close_correct (c : Coding α) (M : Model L α) (e : D α) (q : QF (r :: L)) :
    (∀ R g, ∃ w, q.eval c (extend M R) g e w) ↔
    ∀ f, ∃ w, (closeQ q).eval c M f e w := by
  classical
  simp only [close_eval]
  constructor
  · intro h f
    obtain ⟨w, hw⟩ := h (readRel c f) (fun y => f (c.pair c.o y))
    refine ⟨w, hw, or_iff_not_imp_left.mpr ?_⟩
    intro hn
    have := c.small (not_not.mp hn)
    obtain ⟨u, hu⟩ := h (fun _ => False) (fun y => f (c.pair c.o y))
    rwa [Subsingleton.elim w u]
  · intro h R g
    obtain ⟨f, hf, hg⟩ := rows c (fun t => if R (env c r t) then c.z else c.o) g
    obtain ⟨w, hw, hw'⟩ := h f
    rw [hg] at hw hw'
    refine ⟨w, ?_⟩
    by_cases he : c.z = c.o
    · have := c.small he
      by_cases hr : ∃ v, R v
      · obtain ⟨v, hv⟩ := hr
        have hR : (readRel c f : (Fin r → D α) → Prop) = R := by
          funext u
          exact propext ⟨fun _ => Subsingleton.elim v u ▸ hv, fun _ => Subsingleton.elim _ _⟩
        rwa [hR] at hw
      · have hR : R = fun _ => False := by
          funext u
          exact propext ⟨fun hu => hr ⟨u, hu⟩, False.elim⟩
        rw [hR]
        exact hw'.resolve_left (not_not.mpr he)
    · have hR : (readRel c f : (Fin r → D α) → Prop) = R := by
        funext v
        unfold readRel
        rw [show f (c.pair c.z (pack c v)) = _ from congrFun hf (pack c v), unpack]
        by_cases hv : R v <;> simp [hv, Ne.symm he]
      rwa [hR] at hw

theorem normalize (p : Sentence L) : ∃ q : QF L,
    ∀ (α : Ordinal.{0}) (c : Coding α) (M : Model L α),
      p.eval M ↔ ∀ f, ∃ w, q.eval c M f c.z w := by
  induction p with
  | matrix p =>
    obtain ⟨q, hq⟩ := normalizeFO p
    exact ⟨q, fun α c M => hq α c M c.z⟩
  | universal p ih =>
    obtain ⟨q, hq⟩ := ih
    refine ⟨closeQ q, ?_⟩
    intro α c M
    rw [Sentence.eval, ← close_correct]
    exact forall_congr' fun R => hq α c (extend M R)

end OMA.S_mo_485048_c2

theorem OMA.solution : type_of% @OMA.S_mo_485048_c2.main :=
  fun _ p => OMA.S_mo_485048_c2.normalize p
