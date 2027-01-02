import OMAStatements.S_mo_224388_c2

open OMA.S_mo_224388_c2 MeasureTheory
namespace ExtensionProof

variable {I A B V : Type} {P S : I → Type}

private theorem mapEval (a : Ops P S A) (b : Ops P S B) (g : A → B)
    (hg : ∀ i f x, g (a i f x) = b i f (fun j => g (x j)))
    (v : V → A) (w : V → B) (hw : ∀ j, g (v j) = w j) (t : Term P S V) :
    g (t.eval a v) = t.eval b w := by
  induction t with
  | var j => exact hw j
  | app i f x ih =>
    simp only [Term.eval, hg]
    exact congrArg (b i f) (funext ih)

private theorem represented (a : Ops P S A) (X : Set A) (gen : Generates a X) :
    Function.Surjective (Term.eval a (Subtype.val : X → A)) := by
  let e := Term.eval a (Subtype.val : X → A)
  have h : Set.range e = Set.univ := by
    apply gen
    · intro x hx
      exact ⟨.var ⟨x, hx⟩, rfl⟩
    · intro i f _ x
      choose t ht using fun j => (x j).property
      exact ⟨.app i f t, congrArg (a i f) (funext ht)⟩
  intro x
  exact Set.mem_range.mp (show x ∈ Set.range e by rw [h]; trivial)

private theorem sufficient (a : Ops P S A) (F : ∀ i, Set (S i)) (X : Set A)
    (hc : Closed a F X) (gen : Generates a X) (hp : Presented a F X hc) :
    ExtendsAll a X := by
  intro B G T b laws μ part
  let c : Ops P S B := fun i f => b i (T i f)
  let e := Term.eval a (Subtype.val : X → A)
  let d := Term.eval c μ
  have sub (w : A → Term P S X) (s : Term P S A) :
      d (s.eval Term.app w) = s.eval c (fun j => d (w j)) :=
    mapEval Term.app c d (fun _ _ _ => rfl) w _ (fun _ => rfl) s
  have compat : ∀ s t, e s = e t → d s = d t := by
    apply hp (Setoid.ker d)
    · intro i f x y h
      exact congrArg (c i f) (funext (show ∀ j, d (x j) = d (y j) from h))
    · intro s t h w
      change d (s.eval Term.app w) = d (t.eval Term.app w)
      rw [sub, sub]
      exact laws s t h _
    · intro t
      let reduced : Ops P (fun i => ↥(F i)) B := fun i f => c i f.val
      have hμ : ∀ i f x, μ (small a F X hc i f x) = reduced i f (fun j => μ (x j)) :=
        fun i f x => part i f.val x trivial (hc i f.val f.property x)
      exact (mapEval (embedOps P F X) reduced d (fun _ _ _ => rfl)
        Term.var μ (fun _ => rfl) t).trans
          (mapEval (small a F X hc) reduced μ hμ id μ (fun _ => rfl) t).symm
    · intro i f _ x h
      exact (part i f x trivial h).symm
  choose rep hrep using represented a X gen
  let g : A → B := fun x => d (rep x)
  have gd (t) : g (e t) = d t := compat _ _ (hrep (e t))
  refine ⟨g, ⟨fun x => gd (.var x), ?_⟩, ?_⟩
  · intro i f x
    have he : e (.app i f (fun j => rep (x j))) = a i f x :=
      congrArg (a i f) (funext fun j => hrep (x j))
    rw [← he]
    exact gd _
  · rintro k ⟨hk, hom⟩
    funext x
    exact (congrArg k (hrep x)).symm.trans
      (mapEval a c k hom Subtype.val μ hk (rep x))

private theorem necessary (a : Ops P S A) (F : ∀ i, Set (S i)) (X : Set A)
    (hc : Closed a F X) (ext : ExtendsAll a X) : Presented a F X hc := by
  intro R cong law old new
  let q : Term P S X → Quotient R := Quotient.mk R
  let b : Ops P S (Quotient R) := fun i f x => q (.app i f (fun j => (x j).out))
  have hom : ∀ i f x, q (.app i f x) = b i f (fun j => q (x j)) := by
    intro i f x
    apply Quotient.sound
    apply cong
    intro j
    exact Quotient.exact (Quotient.out_eq (q (x j))).symm
  have laws : Models a b := by
    intro s t h w
    have liftEval := mapEval Term.app b q hom (fun j => (w j).out) w
      (fun j => Quotient.out_eq (w j))
    rw [← liftEval s, ← liftEval t]
    exact Quotient.sound (law s t h _)
  let μ : X → Quotient R := fun x => q (.var x)
  have part : ∀ i f, PreservesOn X μ (fun _ => True) (a i f) (b i f) := by
    intro i f x _ h
    change q (.var ⟨_, h⟩) = b i f (fun j => q (.var (x j)))
    rw [← hom]
    symm
    apply Quotient.sound
    by_cases hf : f ∈ F i
    · exact old (.app i ⟨f, hf⟩ (fun j => .var (x j)))
    · exact new i f hf x h
  obtain ⟨g, ⟨hg, hg'⟩, _⟩ := ext (Quotient R) S (fun _ => id) b laws μ part
  have eq (t : Term P S X) : g (t.eval a Subtype.val) = q t := by
    induction t with
    | var j => exact hg j
    | app i f x ih =>
      rw [Term.eval, hg', hom]
      exact congrArg (b i f) (funext ih)
  intro s t h
  exact Quotient.exact ((eq s).symm.trans ((congrArg g h).trans (eq t)))

private theorem measureCase : MeasureExtension := by
  intro Ω m C ring gen μ part E cover mem fin
  have hσ : μ.IsSigmaSubadditive := by
    apply isSigmaSubadditive_of_addContent_iUnion_eq_tsum ring
    intro f hf hu hd
    exact part (fun j => ⟨f j, hf j⟩) hd hu
  have hs := ring.isSetSemiring
  refine ⟨μ.measure hs gen.le hσ, fun _ h => μ.measure_eq hs gen hσ h, ?_⟩
  intro ν hν
  apply Measure.ext_of_generateFrom_of_iUnion C E gen hs.isPiSystem cover mem
  · intro n
    rw [hν _ (mem n)]
    exact fin n
  · intro s h
    exact (hν s h).trans (μ.measure_eq hs gen hσ h).symm

end ExtensionProof

open ExtensionProof in
theorem OMA.solution : type_of% @OMA.S_mo_224388_c2.main := by
  refine ⟨?_, measureCase⟩
  intro I A P S a F X hc gen
  exact ⟨sufficient a F X hc gen, necessary a F X hc⟩
