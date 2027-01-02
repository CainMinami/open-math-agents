import OMAStatements.S_mo_58682_c2

namespace OMA.S_mo_58682_c2

/-!
取四元布尔代数 B。一个 B 值模型的两个坐标共用论域和函数解释。
每个 B 值语句在混合模型上成立，就在两个对应的对角模型上都成立。
经典语句及其否定都可翻译，故从混合模型到任何一个对角模型，
翻译后的经典理论只能保持不变。
-/

abbrev B := Bool → Prop

variable {L : Signature}

def sample (L : Signature) (v : Bool → B) : Model L B where
  Dom := Bool
  inhabited := ⟨false⟩
  fn _ _ := false
  rel {k} _ := match k with
    | 0 => fun _ _ => False
    | _ + 1 => fun a i => v i (a 0)

def diag (L : Signature) (u : B) := sample L (fun _ => u)

lemma term_same (v w : Bool → B) {n : ℕ} (a : Fin n → Bool) (t : L.Term (Fin n)) :
    termVal (sample L v) a t = termVal (sample L w) a t := by
  cases t <;> rfl

lemma crisp {p q : Prop} [Decidable p] [Decidable q] (i j : Bool) (h : p ↔ q) :
    (if p then (⊤ : B) else ⊥) i = (if q then (⊤ : B) else ⊥) j := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.mp hp)]
    rfl
  · rw [if_neg hp, if_neg (mt h.mpr hp)]
    rfl

lemma coord {v w : Bool → B} {i j : Bool} (h : v i = w j)
    {n : ℕ} (p : Formula L n) (a : Fin n → Bool) :
    eval (sample L v) p a i = eval (sample L w) p a j := by
  induction p with
  | falsum => rfl
  | equal s t =>
    classical
    simp only [eval]
    apply crisp
    rw [term_same v w a s, term_same v w a t]
    exact Iff.rfl
  | @atom _ k r t =>
    cases k with
    | zero => rfl
    | succ k =>
      change v i (termVal (sample L v) a (t 0)) = w j (termVal (sample L w) a (t 0))
      rw [h, term_same v w]
  | conj p q hp hq => simp only [eval, Pi.inf_apply, hp, hq]
  | disj p q hp hq => simp only [eval, Pi.sup_apply, hp, hq]
  | impl p q hp hq => simp only [eval, Pi.himp_apply, hp, hq]
  | all p hp =>
    simp only [eval, iInf_apply]
    exact congrArg iInf (funext fun x : Bool => hp (Fin.cases x a))
  | ex p hp =>
    simp only [eval, iSup_apply]
    exact congrArg iSup (funext fun x : Bool => hp (Fin.cases x a))

abbrev Holds (M : Model L B) (p : Sentence L) (i : Bool) : Prop :=
  eval M p Fin.elim0 i

lemma sat_coords (M : Model L B) (p : Sentence L) : Sat M p ↔ ∀ i, Holds M p i := by
  constructor
  · intro h i
    unfold Holds
    rw [show eval M p Fin.elim0 = ⊤ from h]
    trivial
  · intro h
    exact funext fun i => propext ⟨fun _ => trivial, fun _ => h i⟩

lemma to_diag (v : Bool → B) (i : Bool) (p : Sentence L) :
    Sat (sample L v) p → Sat (diag L (v i)) p := by
  intro hp
  apply (sat_coords _ _).mpr
  intro j
  exact (coord (v := v) (w := fun _ => v i) (i := i) (j := j) rfl p Fin.elim0).mp
    ((sat_coords _ _).mp hp i)

def neg {n : ℕ} (p : Formula L n) : Formula L n := .impl p .falsum

lemma classical_neg (M : Model L Prop) (p : Sentence L) :
    Sat M (neg p) ↔ ¬ Sat M p := by
  change ((eval M p Fin.elim0 → False) = True) ↔ ¬ (eval M p Fin.elim0 = True)
  simp

lemma classical_diag (G : Morphism L Prop B) (v : Bool → B) (i : Bool) (p : Sentence L) :
    Sat (G.models.obj (sample L v)) p ↔ Sat (G.models.obj (diag L (v i))) p := by
  have forward (q : Sentence L) :
      Sat (G.models.obj (sample L v)) q → Sat (G.models.obj (diag L (v i))) q :=
    fun h => (G.sat _ _).mp (to_diag v i _ ((G.sat _ _).mpr h))
  refine ⟨forward p, ?_⟩
  intro hp
  by_contra hn
  exact (classical_neg _ p).mp (forward _ ((classical_neg _ p).mpr hn)) hp

lemma same_theory (F : Morphism L B Prop) (G : Morphism L Prop B) (u w : B)
    (p : Sentence L) :
    Sat (F.models.obj (G.models.obj (diag L u))) p ↔
    Sat (F.models.obj (G.models.obj (diag L w))) p := by
  let v : Bool → B := fun i => if i then w else u
  rw [← F.sat, ← F.sat]
  exact (classical_diag G v false _).symm.trans (classical_diag G v true _)

/-! 在两个坐标上，三种互斥情形中必有一种完全没有出现。 -/

lemma missing (P Q : Bool → Prop) :
    (∀ i, ¬ P i) ∨ (∀ i, ¬ (¬ P i ∧ Q i)) ∨ (∀ i, ¬ (¬ P i ∧ ¬ Q i)) := by
  simp only [Bool.forall_bool]
  tauto

variable {n : ℕ}

def diagonalAtom (r : L.Relations (n+1)) : Formula L 1 :=
  .atom r (fun _ => .var 0)

def everywhere (r : L.Relations (n+1)) : Sentence L := .all (diagonalAtom r)

def nowhere (r : L.Relations (n+1)) : Sentence L := .all (neg (diagonalAtom r))

lemma everywhere_iff (r : L.Relations (n+1)) (u : B) (i : Bool) :
    Holds (diag L u) (everywhere r) i ↔ ∀ b, u b := by
  unfold Holds everywhere
  simp only [eval, iInf_apply]
  change (⨅ b : Bool, u b) ↔ ∀ b, u b
  simp

lemma nowhere_iff (r : L.Relations (n+1)) (u : B) (i : Bool) :
    Holds (diag L u) (nowhere r) i ↔ ∀ b, ¬ u b := by
  unfold Holds nowhere
  simp only [eval, iInf_apply]
  change (⨅ b : Bool, ¬ u b) ↔ ∀ b, ¬ u b
  simp

lemma holds_neg (M : Model L B) (p : Sentence L) (i : Bool) :
    Holds M (neg p) i ↔ ¬ Holds M p i := Iff.rfl

lemma holds_conj (M : Model L B) (p q : Sentence L) (i : Bool) :
    Holds M (.conj p q) i ↔ Holds M p i ∧ Holds M q i := Iff.rfl

/-- 单位若在 B 侧，就要求同一理论同时包含一个句子及其否定。 -/
lemma no_upper (r : L.Relations (n+1)) (M : Model L B)
    (h : ∀ (u : B) (p : Sentence L), Sat (diag L u) p → Sat M p) : False := by
  have hp := h (fun _ => True) (everywhere r) (by simp [sat_coords, everywhere_iff])
  have hn := h (fun _ => False) (neg (everywhere r))
    (by simp [sat_coords, holds_neg, everywhere_iff])
  exact (holds_neg _ _ false).mp ((sat_coords _ _).mp hn false)
    ((sat_coords _ _).mp hp false)

/-- 余单位若在 B 侧，则 M 的理论必须包含于每个对角模型的理论。
但是 M 总能排除三种情形之一，而每种情形都可由一个对角模型实现。 -/
lemma no_lower (r : L.Relations (n+1)) (M : Model L B)
    (h : ∀ (u : B) (p : Sentence L), Sat M p → Sat (diag L u) p) : False := by
  rcases missing (Holds M (everywhere r)) (Holds M (nowhere r)) with ha | hb | hc
  · have hh := h (fun _ => True) (neg (everywhere r)) ((sat_coords _ _).mpr ha)
    simp [sat_coords, holds_neg, everywhere_iff] at hh
  · have hh := h (fun _ => False) (neg (.conj (neg (everywhere r)) (nowhere r)))
      ((sat_coords _ _).mpr hb)
    simp [sat_coords, holds_neg, holds_conj, everywhere_iff, nowhere_iff] at hh
  · have hh := h (fun b => b = true) (neg (.conj (neg (everywhere r)) (neg (nowhere r))))
      ((sat_coords _ _).mpr hc)
    simp [sat_coords, holds_neg, holds_conj, everywhere_iff, nowhere_iff, Bool.forall_bool] at hh

/-- 只要签名中有一个正元关系符号，两个方向都不可能。 -/
lemma obstruction (r : L.Relations (n+1)) :
    ¬ (HasAdjunction L B Prop ∨ HasAdjunction L Prop B) := by
  rintro (⟨F, G, _, unit, _⟩ | ⟨G, F, _, _, counit⟩)
  · apply no_upper r (F.models.obj (G.models.obj (diag L ⊥)))
    intro u p hp
    exact (same_theory F G u ⊥ p).mp
      ((F.sat _ _).mp ((G.sat _ _).mp (unit p _ hp)))
  · apply no_lower r (F.models.obj (G.models.obj (diag L ⊥)))
    intro u p hp
    exact counit p _ ((G.sat _ _).mpr
      ((F.sat _ _).mpr ((same_theory F G ⊥ u p).mp hp)))

def unaryLanguage : Signature where
  Functions _ := Empty
  Relations k := PLift (k = 1)

end OMA.S_mo_58682_c2

open OMA.S_mo_58682_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_58682_c2.main) := by
  intro h
  exact obstruction (L := unaryLanguage) (n := 0) ⟨rfl⟩ (h B unaryLanguage)
