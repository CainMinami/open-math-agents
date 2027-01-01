import OMAStatements.S_mo_180510_c2

open CategoryTheory Limits Order OrderDual

/-!
粘合第 n 条两点链的终点与第 n+1 条链的起点。相容的开集族恰好对应
自然数的上集。每个非空上集都含有某条尾段，因此非空性定义了商上的
无穷远点。每条边都避开某条尾段，所以沿这个点拉回后，覆盖源的
所有边都变成空开集。
-/

namespace ChainExample

abbrev A := LowerSet ℕᵒᵈ
abbrev B := ℕ → LowerSet Bool
abbrev D := ℕ → Prop

-- Edge n runs from n (true) to n+1 (false), in the dual order.
def vertex (n : ℕ) (b : Bool) := if b then n else n + 1

def edges : FrameHom A B where
  toFun U n := ⟨{b | toDual (vertex n b) ∈ U}, by
    intro b a h hb
    apply U.lower _ hb
    change vertex n b ≤ vertex n a
    cases a <;> cases b <;> simp_all [vertex]
    exact absurd h (by decide)⟩
  map_inf' _ _ := by funext n; exact SetLike.ext fun b => Iff.rfl
  map_top' := by funext n; exact SetLike.ext fun b => Iff.rfl
  map_sSup' S := by
    funext n
    apply SetLike.ext
    intro b
    change toDual (vertex n b) ∈ sSup S ↔ _
    simp [sSup_apply, LowerSet.mem_sSup_iff]
    rfl

def endpoint (i : ℕ → ℕ) (b : Bool) : FrameHom B D where
  toFun V n := b ∈ V (i n)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    funext n
    simp [sSup_apply]

def infinity : FrameHom A Prop where
  toFun U := ∃ n, n ∈ U
  map_top' := propext ⟨fun _ => trivial, fun _ => ⟨toDual 0, trivial⟩⟩
  map_inf' U V := by
    apply propext
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨⟨n, hn.1⟩, ⟨n, hn.2⟩⟩
    · rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
      exact ⟨n ⊓ m, U.lower inf_le_left hn, V.lower inf_le_right hm⟩
  map_sSup' S := by
    rw [sSup_Prop_eq]
    apply propext
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨U, hU, hn⟩ := LowerSet.mem_sSup_iff.mp hn
      exact ⟨_, ⟨U, hU, rfl⟩, n, hn⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, n, hn⟩
      exact ⟨n, LowerSet.mem_sSup_iff.mpr ⟨U, hU, hn⟩⟩

abbrev X := Locale.of B
abbrev Y := Locale.of A
abbrev Z := Locale.of Prop
abbrev W := Locale.of D
def f : X ⟶ Y := (Frm.ofHom edges).op
def g : Z ⟶ Y := (Frm.ofHom infinity).op
def l : W ⟶ X := (Frm.ofHom (endpoint id false)).op
def r : W ⟶ X := (Frm.ofHom (endpoint Nat.succ true)).op

abbrev inv {P Q : Locale.{0}} (u : P ⟶ Q) : FrameHom Q P := u.unop.hom

lemma arr_ext {P Q : Locale.{0}} {u v : P ⟶ Q}
    (h : ∀ x : Q, inv u x = inv v x) : u = v :=
  Quiver.Hom.unop_inj (Frm.ext h)

lemma ev {P Q : Locale.{0}} {u v : P ⟶ Q} (h : u = v) (x : Q) :
    inv u x = inv v x := by rw [h]

lemma glue : l ≫ f = r ≫ f := by
  apply arr_ext
  intro U
  rfl


lemma edges_inj : Function.Injective edges := by
  intro U V h
  apply SetLike.ext
  intro n
  change true ∈ edges U (ofDual n) ↔ true ∈ edges V (ofDual n)
  rw [h]

lemma reconstruct (V : B) (h : endpoint id false V = endpoint Nat.succ true V) :
    ∃ U : A, edges U = V := by
  have step (n : ℕ) : false ∈ V n ↔ true ∈ V (n+1) :=
    Iff.of_eq (congrFun h n)
  let U : A := ⟨{n | true ∈ V (ofDual n)}, by
    intro b a hab hb
    change ofDual b ≤ ofDual a at hab
    change true ∈ V (ofDual a)
    have aux (i j : ℕ) (hij : i ≤ j) (hi : true ∈ V i) : true ∈ V j := by
      induction hij with
      | refl => exact hi
      | @step k _ ih => exact (step k).mp ((V k).lower (by decide : false ≤ true) ih)
    exact aux _ _ hab hb⟩
  refine ⟨U, ?_⟩
  funext n
  apply SetLike.ext
  intro b
  cases b
  · exact (step n).symm
  · rfl

noncomputable def regular : RegularEpi f where
  W := W
  left := l
  right := r
  w := glue
  isColimit := by
    apply Cofork.IsColimit.mk'
    intro s
    have H (x : s.pt) : ∃ U : A, edges U = inv s.π x :=
      reconstruct _ (ev s.condition x)
    choose d hd using H
    let k : FrameHom s.pt A := {
      toFun := d
      map_top' := edges_inj (by rw [hd, map_top, map_top]; rfl)
      map_inf' := fun x y => edges_inj (by rw [hd, map_inf, map_inf, hd, hd]; rfl)
      map_sSup' := fun S => edges_inj (by
        rw [hd, map_sSup, map_sSup, Set.image_image]
        simp only [hd]
        rfl) }
    refine ⟨(Frm.ofHom k).op, arr_ext hd, ?_⟩
    intro m hm
    apply arr_ext
    intro x
    apply edges_inj
    exact (ev hm x).trans (hd x).symm

-- A neighbourhood of infinity can omit any given edge.
def tail (n : ℕ) : A := LowerSet.Iic (toDual n)

lemma tail_true (n : ℕ) : infinity (tail n) = ⊤ :=
  propext ⟨fun _ => trivial, fun _ => ⟨toDual n, le_refl (toDual n)⟩⟩

def piece (n : ℕ) : B := fun i => if i = n then ⊤ else ⊥

lemma cover : (⨆ n, piece n) = ⊤ := by
  apply top_unique
  intro n
  exact le_trans (by simp [piece] : (⊤ : B) n ≤ piece n n)
    ((le_iSup piece n : piece n ≤ ⨆ i, piece i) n)

lemma miss (n : ℕ) : piece n ⊓ edges (tail (n+2)) = ⊥ := by
  funext i
  change piece n i ⊓ edges (tail (n+2)) i = ⊥
  by_cases h : i = n
  · subst i
    simp only [piece, if_true, inf_of_le_right le_top]
    apply SetLike.ext
    intro b
    change n + 2 ≤ vertex n b ↔ False
    cases b <;> simp [vertex]
  · simp [piece, h]

lemma collapse {P : Locale.{0}} (u : P ⟶ X) (v : P ⟶ Z)
    (h : u ≫ f = v ≫ g) : Subsingleton P := by
  let a : FrameHom B P := inv u
  let b : FrameHom Prop P := inv v
  have ht (n : ℕ) : a (edges (tail n)) = ⊤ := by
    have he : a (edges (tail n)) = b (infinity (tail n)) := ev h _
    rw [he, tail_true, map_top]
  have hp (n : ℕ) : a (piece n) = ⊥ := by
    have he := congrArg a (miss n)
    rw [map_inf, ht, inf_top_eq, map_bot] at he
    exact he
  apply subsingleton_of_bot_eq_top
  have he := congrArg a cover
  rw [map_iSup, map_top] at he
  simpa only [hp, iSup_bot] using he

abbrev E := Locale.of (Set Empty)

def intoTrivial {M N : Type} [Frame M] [Frame N] [Subsingleton N] : FrameHom M N where
  toFun _ := ⊤
  map_inf' _ _ := Subsingleton.elim _ _
  map_top' := rfl
  map_sSup' _ := Subsingleton.elim _ _

lemma uniqueMap {P Q : Locale.{0}} (h : Subsingleton P) (u v : P ⟶ Q) : u = v :=
  arr_ext fun _ => h.elim _ _

lemma existsPull : HasPullback f g := by
  let a : E ⟶ X := (Frm.ofHom (intoTrivial (M := B) (N := Set Empty))).op
  let b : E ⟶ Z := (Frm.ofHom (intoTrivial (M := Prop) (N := Set Empty))).op
  have he : a ≫ f = b ≫ g := uniqueMap (show Subsingleton (Set Empty) by infer_instance) _ _
  have hs (s : PullbackCone f g) := collapse s.fst s.snd s.condition
  refine HasLimit.mk ⟨PullbackCone.mk a b he, PullbackCone.IsLimit.mk he ?_ ?_ ?_ ?_⟩
  · intro s
    letI := hs s
    exact (Frm.ofHom (intoTrivial (M := Set Empty) (N := s.pt))).op
  · intro s
    exact uniqueMap (hs s) _ _
  · intro s
    exact uniqueMap (hs s) _ _
  · intro s m _ _
    exact uniqueMap (hs s) _ _

def zeroPoint : FrameHom A Prop where
  toFun U := toDual 0 ∈ U
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' S := by
    rw [sSup_Prop_eq]
    apply propext
    rw [LowerSet.mem_sSup_iff]
    constructor
    · rintro ⟨U, hU, hn⟩
      exact ⟨_, ⟨U, hU, rfl⟩, hn⟩
    · rintro ⟨_, ⟨U, hU, rfl⟩, hn⟩
      exact ⟨U, hU, hn⟩

def z : Z ⟶ Y := (Frm.ofHom zeroPoint).op

lemma distinct : g ≠ z := by
  intro h
  have he : infinity (tail 1) = zeroPoint (tail 1) := ev h _
  have hx : zeroPoint (tail 1) := he ▸ (show infinity (tail 1) from ⟨toDual 1, le_refl (toDual (1 : ℕ))⟩)
  exact Nat.not_succ_le_zero 0 hx

end ChainExample

open ChainExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180510_c2.main) := by
  intro stable
  let _ := existsPull
  let _ := stable f g regular
  apply distinct
  apply (cancel_epi (pullback.snd f g)).mp
  exact uniqueMap (collapse _ _ (pullback.condition (f := f) (g := g))) _ _
