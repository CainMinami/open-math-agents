import OMAStatements.S_mo_180510_c2

section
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

-- Edge n runs from n (true) to n+1 (false), in the dual order.
def edges : FrameHom A B where
  toFun U n := ⟨{b | toDual (n+1-b.toNat) ∈ U}, fun b c h =>
    U.lower (Nat.sub_le_sub_left (by decide +revert) _)⟩
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' _ := by
    funext
    ext
    simp [sSup_apply]

def endpoint (i : ℕ → ℕ) (b : Bool) : Locale.of (ℕ → Prop) ⟶ .of B :=
  (Frm.ofHom (⟨⟨⟨fun V n => b ∈ V (i n), fun _ _ => rfl⟩, rfl⟩,
    fun _ => by funext; simp [sSup_apply]⟩ : FrameHom B (ℕ → Prop))).op

-- The point at infinity of the quotient, as a constant endomorphism.
def infinity : FrameHom A A where
  toFun U := ⟨{_x | ∃ n, n ∈ U}, fun _ _ _ h => h⟩
  map_top' := top_unique fun _ _ => ⟨toDual 0, trivial⟩
  map_inf' U V := LowerSet.ext <| Set.ext fun _ => ⟨fun ⟨n, hn⟩ => ⟨⟨n, hn.1⟩, n, hn.2⟩,
    fun ⟨⟨n, hn⟩, m, hm⟩ => ⟨n ⊓ m, U.lower inf_le_left hn, V.lower inf_le_right hm⟩⟩
  map_sSup' S := SetLike.ext fun _ => by
    simp [LowerSet.mem_sSup_iff]
    aesop

def f : Locale.of B ⟶ .of A := (Frm.ofHom edges).op
def g : Locale.of A ⟶ .of A := (Frm.ofHom infinity).op

lemma arr_ext {P Q : Locale.{0}} {u v : P ⟶ Q} (h : ∀ x : Q, u.unop x = v.unop x) : u = v :=
  Quiver.Hom.unop_inj (Frm.ext h)

lemma edges_inj : Function.Injective edges := fun _ _ h =>
  SetLike.ext fun n => iff_of_eq congr(true ∈ $h (ofDual n))

lemma reconstruct (V : B) (h : ∀ n, false ∈ V n ↔ true ∈ V (n+1)) : ∃ U : A, edges U = V :=
  ⟨⟨{n | true ∈ V (ofDual n)}, fun _ _ hab hb =>
      Nat.le_induction hb (fun n _ hn => (h n).1 ((V n).lower bot_le hn)) _ hab⟩,
    funext fun n => SetLike.ext fun b => by cases b; exacts [(h n).symm, .rfl]⟩

noncomputable def regular : RegularEpi f where
  W := .of (ℕ → Prop)
  left := endpoint id false
  right := endpoint Nat.succ true
  w := arr_ext fun _ => rfl
  isColimit := Cofork.IsColimit.mk' _ fun s => by
    choose d hd using fun x : s.pt =>
      reconstruct (s.π.unop x) fun n => iff_of_eq congr($(s.condition).unop x n)
    let k : FrameHom s.pt A := ⟨⟨⟨d,
      fun _ _ => edges_inj (by simp only [map_inf, hd]; rfl)⟩,
      edges_inj (by simp only [map_top, hd]; rfl)⟩,
      fun _ => edges_inj (by simp only [map_sSup, hd, Set.image_image]; rfl)⟩
    exact ⟨(Frm.ofHom k).op, arr_ext hd, fun m => arr_ext fun x =>
      edges_inj (congr($(m).unop x).trans (hd x).symm)⟩

def tail (n : ℕ) : A := .Iic (toDual n)

lemma uniqueMap {P Q : Locale.{0}} [Subsingleton P] (u v : P ⟶ Q) : u = v :=
  arr_ext fun _ => Subsingleton.elim _ _

lemma top_tail n : infinity (tail n) = ⊤ := top_unique fun _ _ => ⟨_, le_refl (toDual n)⟩

lemma collapse {P : Locale.{0}} (u : P ⟶ .of B) (v : P ⟶ .of A)
    (h : u ≫ f = v ≫ g) : Subsingleton P := by
  let a : FrameHom B P := u.unop.hom
  have cover : ⨆ n, (edges (tail (n+2)))ᶜ = ⊤ := top_unique fun i => by
    have : edges (tail (i+2)) i = ⊥ :=
      eq_bot_iff.2 fun b (hb : i+2 ≤ i+1-b.toNat) => absurd hb (by omega)
    rw [iSup_apply]
    exact le_iSup_of_le i (by simp [this])
  have hp n : a (edges (tail (n+2)))ᶜ = ⊥ := by
    have ht : a (edges (tail (n+2))) = ⊤ :=
      (congr($(h).unop (tail (n+2))).trans (congrArg v.unop (top_tail _))).trans (map_top v.unop.hom)
    exact disjoint_top.1 (ht ▸ disjoint_compl_left.map a)
  apply subsingleton_of_bot_eq_top
  simpa [hp] using congr(a $cover)

def triv {M N : Type} [Frame M] [Frame N] [Subsingleton N] : FrameHom M N :=
  ⟨⟨⟨fun _ => ⊤, fun _ _ => Subsingleton.elim _ _⟩, rfl⟩, fun _ => Subsingleton.elim _ _⟩

lemma existsPull : HasPullback f g := by
  refine ⟨⟨⟨PullbackCone.mk (W := .of PUnit) (Frm.ofHom triv).op (Frm.ofHom triv).op
    (arr_ext fun _ => rfl), PullbackCone.isLimitAux' _ fun s => ?_⟩⟩⟩
  have := collapse _ _ s.condition
  exact ⟨(Frm.ofHom triv).op, uniqueMap _ _, uniqueMap _ _, fun _ _ => uniqueMap _ _⟩

end ChainExample

open ChainExample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_180510_c2.main) := by
  intro stable
  have := existsPull
  have := stable f g regular
  have := collapse _ _ (pullback.condition (f := f) (g := g))
  have h : 𝟙 _ = g := (cancel_epi (pullback.snd f g)).mp (uniqueMap _ _)
  exact Nat.not_succ_le_zero 0 <|
    (congr($(h).unop (tail 1)).trans (top_tail 1)).ge (Set.mem_univ (toDual 0))
end
