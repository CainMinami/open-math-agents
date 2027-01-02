import OMAStatements.S_mo_460203_c2

open OMA.S_mo_460203_c2

namespace ForkExample

/-!
取 ψ = ¬¬(A ∨ B)，φ = ¬(A ∧ B) ⇒ (¬¬A ∨ ¬¬B)。
在有限集解释中，给定 ψ 与 ¬(A ∧ B) 时，恰好一侧非空。
在 Kripke 模型中，这一侧可以随分支而不同。
-/

def negF (a : Formula 2) : Formula 2 := .imp a .bot
def src : Formula 2 := negF (negF (.disj (.atom 0) (.atom 1)))
def dst : Formula 2 := .imp (negF (.conj (.atom 0) (.atom 1)))
  (.disj (negF (negF (.atom 0))) (negF (negF (.atom 1))))

def pos : Fin 2 → Prop := fun _ => True

theorem srcFits : Fits src pos (fun i => ¬ pos i) := by
  simp [src, negF, Fits, pos]

theorem dstFits : Fits dst pos (fun i => ¬ pos i) := by
  simp [dst, negF, Fits, pos]

abbrev NN (A : Type) := (A → Empty) → Empty

noncomputable def selectSide {A B : Type} (x : NN (A ⊕ B)) : NN A ⊕ NN B := by
  classical
  exact if h : Nonempty A then Sum.inl (fun k => k (Classical.choice h))
    else Sum.inr (fun k => x (Sum.elim (fun a => (h ⟨a⟩).elim) k))

def pushNN {A C : Type} (f : A → C) (x : NN A) : NN C :=
  fun k => x (fun a => k (f a))

theorem nnEq {A : Type} (x y : NN A) : x = y := by
  funext k
  exact (x k).elim

/-- 若源的左侧为空而目标的左侧非空，右侧的像与目标的排斥条件矛盾。 -/
theorem selectMap {A B C D : Type} (f : A → C) (g : B → D)
    (x : NN (A ⊕ B)) (y : NN (C ⊕ D)) (excl : C × D → Empty) :
    Sum.map (pushNN f) (pushNN g) (selectSide x) = selectSide y := by
  classical
  by_cases ha : Nonempty A
  · have hc : Nonempty C := ha.map f
    simp only [selectSide, dif_pos ha, dif_pos hc, Sum.map_inl]
    exact congrArg Sum.inl (nnEq _ _)
  · by_cases hc : Nonempty C
    · obtain ⟨c⟩ := hc
      exact (x (Sum.elim (fun a => (ha ⟨a⟩).elim) (fun b => excl (c, g b)))).elim
    · simp only [selectSide, dif_neg ha, dif_neg hc, Sum.map_inr]
      exact congrArg Sum.inr (nnEq _ _)

theorem natural : HasNat src dst pos srcFits dstFits := by
  refine ⟨fun X (x : NN (Fin (X 0) ⊕ Fin (X 1))) => fun _ => selectSide x, ?_⟩
  intro X Y f g x
  funext excl
  exact selectMap (f 0 trivial) (f 1 trivial) x
    (act src pos (fun i => ¬ pos i) X Y f g srcFits x) excl

/-- 根 none 上方有两个互不可比的叶子 some 0、some 1。 -/
abbrev World := Option (Fin 2)
def LeW (w v : World) : Prop := w = none ∨ w = v

theorem transW {u v w : World} (h : LeW u v) (k : LeW v w) : LeW u w := by
  rcases h with h | rfl
  · exact Or.inl h
  · exact k

def Forces (a : Formula 2) (w : World) : Prop :=
  match a with
  | .atom i => w = some i
  | .top => True
  | .bot => False
  | .conj b c => Forces b w ∧ Forces c w
  | .disj b c => Forces b w ∨ Forces c w
  | .imp b c => ∀ v, LeW w v → Forces b v → Forces c v

theorem persist (a : Formula 2) {w v : World} (h : LeW w v) (p : Forces a w) :
    Forces a v := by
  induction a generalizing w v with
  | atom i =>
    change w = some i at p
    rcases h with hw | rfl
    · cases hw.symm.trans p
    · exact p
  | top => trivial
  | bot => exact p
  | conj a b ia ib => exact And.intro (ia h p.1) (ib h p.2)
  | disj a b ia ib => exact Or.imp (ia h) (ib h) p
  | imp a b _ _ => exact fun u hu => p u (transW h hu)

def Holds (Γ : List (Formula 2)) (w : World) := ∀ a ∈ Γ, Forces a w

theorem extendCtx {Γ w a} (h : Holds Γ w) (p : Forces a w) : Holds (a :: Γ) w := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl | hb
  · exact p
  · exact h b hb

/-- 对所有自然演绎推导归纳，包括含有混合极性中间公式的推导。 -/
theorem sound {Γ : List (Formula 2)} {a} (d : Derives Γ a) :
    ∀ w, Holds Γ w → Forces a w := by
  induction d with
  | hyp h => exact fun _ hw => hw _ h
  | topI => exact fun _ _ => True.intro
  | botE _ ih => exact fun w hw => False.elim (ih w hw)
  | conjI _ _ ia ib => exact fun w hw => And.intro (ia w hw) (ib w hw)
  | conjL _ ih => exact fun w hw => (ih w hw).1
  | conjR _ ih => exact fun w hw => (ih w hw).2
  | disjL _ ih => exact fun w hw => Or.inl (ih w hw)
  | disjR _ ih => exact fun w hw => Or.inr (ih w hw)
  | disjE _ _ _ ih il ir =>
    intro w hw
    rcases ih w hw with p | q
    · exact il w (extendCtx hw p)
    · exact ir w (extendCtx hw q)
  | impI _ ih =>
    intro w hw v hv p
    exact ih v (extendCtx (fun b hb => persist b hv (hw b hb)) p)
  | impE _ _ ih ia => exact fun w hw => ih w hw w (Or.inr rfl) (ia w hw)

theorem rootSrc : Forces src none := by
  intro w _ h
  cases w with
  | none => exact h (some 0) (Or.inl rfl) (Or.inl rfl)
  | some i =>
    apply h (some i) (Or.inr rfl)
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem rootNotDst : ¬ Forces dst none := by
  intro h
  have excl : Forces (negF (.conj (.atom 0) (.atom 1))) none := by
    intro w _ hw
    have bad : (0 : Fin 2) = 1 := Option.some.inj (hw.1.symm.trans hw.2)
    exact zero_ne_one bad
  rcases h none (Or.inr rfl) excl with left | right
  · apply left (some 1) (Or.inl rfl)
    intro w hw p
    change w = some 0 at p
    simp [LeW, p] at hw
  · apply right (some 0) (Or.inl rfl)
    intro w hw p
    change w = some 1 at p
    simp [LeW, p] at hw

end ForkExample

open ForkExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460203_c2.main) := by
  intro converse
  have d := converse 2 src dst pos srcFits dstFits natural
  have root := sound d none (by intro a ha; cases ha)
  exact rootNotDst (root none (Or.inr rfl) rootSrc)
