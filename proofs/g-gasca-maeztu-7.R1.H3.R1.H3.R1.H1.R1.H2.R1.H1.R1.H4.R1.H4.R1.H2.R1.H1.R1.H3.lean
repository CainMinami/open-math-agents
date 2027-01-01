import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-!
# Leaf H3 for the two-point cut split (fibre class 3+3, b < d)

Proves the normalized two-point cut hypothesis directly from the filtered
atlas (262 templates, 1048 ordered joins, 1788 decks,
35 of 70 choices, and only the matching clique family).
Original degree-seven problem by @thatoneguy006.
-/

namespace J
open Finset Function Module
open scoped Classical
theorem sweep {I : Type} [Fintype I] [DecidableEq I]
    (keys : List I) (full : ∀ i, i ∈ keys)
    (rows : List ((I → ℚ) → ℚ))
    (lin : ∀ f ∈ rows, ∃ F : (I → ℚ) →ₗ[ℚ] ℚ, ∀ u, f u = F u) :
    let unit := fun (i j : I) => if i = j then (1:ℚ) else 0
    let step := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
      match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none => Q
      | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
    let B := rows.foldl step unit
    (∀ i, ∀ f ∈ rows, f (B i) = 0) ∧
      ∀ x : I → ℚ, (∀ f ∈ rows, f x = 0) → x = ∑ i, x i • B i := by
  let one := fun (i j : I) => if i = j then (1:ℚ) else 0
  let pivot := fun (Q : I → I → ℚ) (f : (I → ℚ) → ℚ) =>
    match keys.find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  change (∀ i, ∀ f ∈ rows, f ((rows.foldl pivot one) i) = 0) ∧
      ∀ x : I → ℚ, (∀ f ∈ rows, f x = 0) → x = ∑ i, x i • (rows.foldl pivot one) i
  induction rows using List.reverseRecOn with
  | nil =>
      refine ⟨by simp, ?_⟩
      intro x _
      funext k
      simp [Finset.sum_apply,one,mul_ite]
  | append_singleton rows f ih =>
      have prev (g) (hg : g ∈ rows) : g ∈ rows ++ [f] := List.mem_append_left _ hg
      have last : f ∈ rows ++ [f] := by simp
      obtain ⟨F,hF⟩ := lin f last
      obtain ⟨sat,rep⟩ := ih (fun g hg => lin g (prev g hg))
      let Q := rows.foldl pivot one
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      change (∀ i, ∀ g ∈ rows ++ [f], g (pivot Q f i) = 0) ∧
        ∀ x : I → ℚ, (∀ g ∈ rows ++ [f], g x = 0) → x = ∑ i, x i • pivot Q f i
      dsimp only [pivot]
      cases h : keys.find? (fun j => decide (f (Q j) ≠ 0)) with
      | none =>
        refine ⟨?_,fun x hx => rep x (fun g hg => hx g (prev g hg))⟩
        intro i g hg
        rcases List.mem_append.mp hg with hg | hg
        · exact sat i g hg
        · obtain rfl := List.mem_singleton.mp hg
          simpa using List.find?_eq_none.mp h i (full i)
      | some j =>
        dsimp only
        have ht := List.find?_some h
        have nz : f (Q j) ≠ 0 := of_decide_eq_true ht
        constructor
        · intro i g hg
          obtain ⟨G,hG⟩ := lin g hg
          rw [hG, map_sub, map_smul, ← hG, ← hG, smul_eq_mul]
          rcases List.mem_append.mp hg with hg | hg
          · rw [show g (Q i) = 0 from sat _ _ hg, show g (Q j) = 0 from sat _ _ hg,
                mul_zero, sub_zero]
          · obtain rfl := List.mem_singleton.mp hg
            rw [div_mul_cancel₀ _ nz, sub_self]
        · intro x hx
          have formula : x = ∑ i, x i • Q i := rep x (fun g hg => hx g (prev g hg))
          have vanish : ∑ i, x i * f (Q i) = 0 := by
            have t := congrArg F formula
            rw [← hF,hx _ last,map_sum] at t
            simp only [map_smul,smul_eq_mul] at t
            simp only [← hF] at t
            exact t.symm
          simp_rw [smul_sub,smul_smul,← mul_div_assoc]
          rw [sum_sub_distrib,← sum_smul,← sum_div,vanish,zero_div,zero_smul,sub_zero]
          exact formula
end J
namespace J.Projection
open Function
open scoped Classical
abbrev H := Fin 6
abbrev I := Fin 7
abbrev Tab (D : Type) := H → I → D
variable {D : Type} {u : Tab D} {e : D → ℚ} {c : H → ℚ}
structure Fits (u : Tab D) (e : D → ℚ) (c : H → ℚ) : Prop where
  cover : ∀ h j, (∃ i, e (u h i) = c j) ↔ j ≠ h
  apart : ∀ h k, h ≠ k → ∀ i,
      ((∀ j, c j ≠ e (u h i)) ∨
        ∃ a b, a ≠ b ∧ e (u h a) = e (u h i) ∧ e (u h b) = e (u h i)) →
      (∃ b, e (u k b) = e (u h i)) →
      ((∀ j, c j ≠ e (u h i)) ∨
        ∃ a b, a ≠ b ∧ e (u k a) = e (u h i) ∧ e (u k b) = e (u h i)) → False
def hit (u : Tab D) (x : D) (h : H) : Prop := ∃ i, u h i = x
def twice (u : Tab D) (x : D) (h : H) : Prop :=
  ∃ i j, i ≠ j ∧ u h i = x ∧ u h j = x
def shared (u : Tab D) (x : D) : Prop :=
  ∃ h k, h ≠ k ∧ hit u x h ∧ hit u x k
def exactMask (u : Tab D) (x : D) (a : H) : Prop :=
  ∀ h, hit u x h ↔ a ≠ h
def single (u : Tab D) (x : D) (a : H) : Prop :=
  ∀ h, hit u x h ↔ a = h
def repeatMask (u : Tab D) (x y : D) (h : H) : Prop :=
  twice u x h ∨ twice u y h ∨ hit u x h ∧ hit u y h
def okMerge (u : Tab D) (x y : D) : Prop :=
  (∃ h, ¬hit u x h ∧ ¬hit u y h) ∧
  ∀ h k, repeatMask u x y h → repeatMask u x y k → h = k
theorem target (m : Fits u e c) {x : D} (hs : shared u x) : ∃ a, e x = c a := by
  obtain ⟨h,k,hk,⟨i,hi⟩,⟨j,hj⟩⟩ := hs
  by_contra! n
  have out : ∀ a, c a ≠ e (u h i) := fun a => by rw [hi]; exact (n a).symm
  exact m.apart h k hk i (.inl out) ⟨j,by rw [hi,hj]⟩ (.inl out)
theorem missing (m : Fits u e c) {x : D} {a : H} (ha : e x = c a) : ¬hit u x a := by
  rintro ⟨i,hi⟩
  exact (m.cover a a).mp ⟨i, by rw [hi,ha]⟩ rfl
theorem no_full (m : Fits u e c) (x : D) (hs : ∀ h, hit u x h) : False := by
  obtain ⟨a,ha⟩ := target m (x:=x) ⟨0,1,by decide,hs _,hs _⟩
  exact missing m ha (hs _)
theorem twice_unique (m : Fits u e c) {x : ℚ} (h k : H)
    (lh : ∃ i j, i ≠ j ∧ e (u h i) = x ∧ e (u h j) = x)
    (lk : ∃ i j, i ≠ j ∧ e (u k i) = x ∧ e (u k j) = x) : h = k := by
  obtain ⟨i,j,ij,hi,hj⟩ := lh
  obtain ⟨a,b,ab,ka,kb⟩ := lk
  by_contra hk
  exact m.apart h k hk i (.inr ⟨i,j,ij,rfl,hj.trans hi.symm⟩)
    ⟨a,ka.trans hi.symm⟩ (.inr ⟨a,b,ab,ka.trans hi.symm,kb.trans hi.symm⟩)
theorem merge_ok (m : Fits u e c) {x y : D} (ne : x ≠ y) (eq : e x = e y) :
    okMerge u x y := by
  constructor
  · by_cases h : ∃ a, e x = c a
    · obtain ⟨a,ha⟩ := h
      exact ⟨a,missing m ha,missing m (eq.symm.trans ha)⟩
    · push Not at h
      have one : ∀ a, hit u x a ∨ hit u y a → ∃ i, e (u a i) = e x := by
        rintro a (⟨i,hi⟩|⟨i,hi⟩)
        · exact ⟨i,by rw [hi]⟩
        · exact ⟨i,by rw [hi,eq]⟩
      by_contra! bad
      have all (a : H) : hit u x a ∨ hit u y a := by
        by_cases hx : hit u x a
        · exact .inl hx
        · exact .inr (bad a hx)
      obtain ⟨i,hi⟩ := one 0 (all 0)
      obtain ⟨j,hj⟩ := one 1 (all 1)
      have out : ∀ a, c a ≠ e (u 0 i) := fun a => by rw [hi]; exact (h a).symm
      exact m.apart 0 1 (by decide) i (.inl out) ⟨j,hj.trans hi.symm⟩ (.inl out)
  · have rep (h) (r : repeatMask u x y h) :
        ∃ i j, i ≠ j ∧ e (u h i) = e x ∧ e (u h j) = e x := by
      rcases r with ⟨i,j,ij,hi,hj⟩|⟨i,j,ij,hi,hj⟩|⟨⟨i,hi⟩,⟨j,hj⟩⟩
      · exact ⟨i,j,ij,by rw [hi],by rw [hj]⟩
      · exact ⟨i,j,ij,by rw [hi,eq],by rw [hj,eq]⟩
      · exact ⟨i,j,by rintro rfl; exact ne (hi.symm.trans hj),by rw [hi],by rw [hj,eq]⟩
    exact fun h k hh hk => twice_unique m h k (rep h hh) (rep k hk)
theorem forced (m : Fits u e c) {x : D} {a : H} (hx : exactMask u x a) :
    e x = c a := by
  have two : ∀ a : H, ∃ h k : H, h ≠ k ∧ a ≠ h ∧ a ≠ k := by decide
  obtain ⟨h,k,hk,ah,ak⟩ := two a
  obtain ⟨b,hb⟩ := target m (x:=x) ⟨h,k,hk,(hx h).mpr ah,(hx k).mpr ak⟩
  have ab : a = b := by_contra fun n => missing m hb ((hx b).mpr n)
  rw [ab,hb]
theorem pair_forced (m : Fits u e c) {x y : D} {a : H}
    (hx : exactMask u x a) (hy : exactMask u y a) : e x = e y :=
  (forced m hx).trans (forced m hy).symm
theorem grow (m : Fits u e c) {x : D} (hs : shared u x)
    (p q : H) (pq : p ≠ q) (hp : ¬hit u x p) (hq : ¬hit u x q) :
    ∃ y, (hit u y p ∨ hit u y q) ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  obtain ⟨a,ha⟩ := target m hs
  have one : ∃ h, (h = p ∨ h = q) ∧ a ≠ h := by
    by_cases ap : a = p
    · exact ⟨q,.inr rfl,ap.symm ▸ pq⟩
    · exact ⟨p,.inl rfl,ap⟩
  obtain ⟨h,hh,ah⟩ := one
  obtain ⟨i,hi⟩ := (m.cover h a).mpr ah
  have ne : x ≠ u h i := by
    rintro rfl
    rcases hh with rfl|rfl
    · exact hp ⟨i,rfl⟩
    · exact hq ⟨i,rfl⟩
  refine ⟨u h i,?_,ne,merge_ok m ne (ha.trans hi.symm),ha.trans hi.symm⟩
  rcases hh with rfl|rfl
  · exact .inl ⟨i,rfl⟩
  · exact .inr ⟨i,rfl⟩
theorem new_target (m : Fits u e c)
    (complete : ∀ x, shared u x → ∃ a, exactMask u x a)
    (a : H) (absent : ∀ x, ¬exactMask u x a)
    (p q : H) (pq : p ≠ q) (ap : a ≠ p) (aq : a ≠ q) :
    ∃ x y, single u x p ∧ single u y q ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  have one (h : H) (ah : a ≠ h) : ∃ x, single u x h ∧ e x = c a := by
    obtain ⟨i,hi⟩ := (m.cover h a).mpr ah
    refine ⟨u h i,?_,hi⟩
    intro k
    constructor
    · intro hk
      by_contra ne
      obtain ⟨b,hb⟩ := complete (u h i) ⟨h,k,ne,⟨i,rfl⟩,hk⟩
      have ba : b = a := by_contra fun n => missing m hi ((hb a).mpr n)
      exact absent _ (ba ▸ hb)
    · rintro rfl
      exact ⟨i,rfl⟩
  obtain ⟨x,hx,xe⟩ := one p ap
  obtain ⟨y,hy,ye⟩ := one q aq
  have ne : x ≠ y := by
    rintro rfl
    exact pq ((hx q).mp ((hy q).mpr rfl))
  exact ⟨x,y,hx,hy,ne,merge_ok m ne (xe.trans ye.symm),xe.trans ye.symm⟩
theorem transfer {E : Type} (m : Fits u e c) (g : D → E) (e' : E → ℚ)
    (r : ℚ → ℚ) (ri : Injective r)
    (same : ∀ h i, e' (g (u h i)) = r (e (u h i))) :
    Fits (fun h i => g (u h i)) e' (r ∘ c) := by
  constructor
  · simp only [Function.comp_apply,same,ri.eq_iff]
    exact m.cover
  · simp only [Function.comp_apply,same,ri.eq_iff,Ne]
    exact m.apart
theorem no_repeats (m : Fits u e c) {x : D} {h k : H}
    (hh : twice u x h) (hk : twice u x k) : h = k := by
  have lift (p : H) (a : twice u x p) :
      ∃ i j, i ≠ j ∧ e (u p i) = e x ∧ e (u p j) = e x := by
    obtain ⟨i,j,ij,hi,hj⟩ := a
    exact ⟨i,j,ij,congrArg e hi,congrArg e hj⟩
  exact twice_unique m h k (lift h hh) (lift k hk)
variable {F : Type} [AddCommGroup F] [Module ℚ F]
def project (x y : F) (p : F → ℚ) (z : F) : F :=
  p (x - y) • z - p z • (x - y)
theorem pivot {v : Tab F} (f : F →ₗ[ℚ] ℚ) (m : Fits v f c)
    (x y : F) (eq : f x = f y) (p : F → ℚ) (good : p (x - y) ≠ 0) :
    Fits (fun h i => project x y p (v h i)) f (fun j => p (x-y) * c j) := by
  apply transfer m (project x y p) f (fun z => p (x-y) * z)
    (fun _ _ h => mul_left_cancel₀ good h)
  intro h i
  simp [project,map_sub,map_smul,eq]
inductive Choice (u : Tab D) : (D → D → Prop) → Prop
  | forced (x y : D) (a : H) (ne : x ≠ y) (hx : exactMask u x a) (hy : exactMask u y a) :
      Choice u (fun l r => l = x ∧ r = y)
  | sparse (x : D) (hs : shared u x) (p q : H) (pq : p ≠ q)
      (hp : ¬hit u x p) (hq : ¬hit u x q) :
      Choice u (fun l r => l = x ∧ (hit u r p ∨ hit u r q))
  | fresh (complete : ∀ x, shared u x → ∃ a, exactMask u x a)
      (a : H) (absent : ∀ x, ¬exactMask u x a)
      (p q : H) (pq : p ≠ q) (ap : a ≠ p) (aq : a ≠ q) :
      Choice u (fun l r => single u l p ∧ single u r q)
theorem choose_branch {B : D → D → Prop} (m : Fits u e c) (b : Choice u B) :
    ∃ x y, B x y ∧ x ≠ y ∧ okMerge u x y ∧ e x = e y := by
  cases b with
  | forced x y a ne hx hy =>
    have eq := pair_forced m hx hy
    exact ⟨x,y,⟨rfl,rfl⟩,ne,merge_ok m ne eq,eq⟩
  | sparse x hs p q pq hp hq =>
    obtain ⟨y,hy,h⟩ := grow m hs p q pq hp hq
    exact ⟨x,y,⟨rfl,hy⟩,h⟩
  | fresh complete a absent p q pq ap aq =>
    obtain ⟨x,y,hx,hy,h⟩ := new_target m complete a absent p q pq ap aq
    exact ⟨x,y,⟨hx,hy⟩,h⟩
abbrev Legal (D : Type) := (D → ℚ) → Prop
def Refuted (u : Tab D) (L : Legal D) : Prop :=
  ∀ (e : D → ℚ) (c : H → ℚ), L e → Fits u e c → False
theorem full_stop (L : Legal D) (x : D) (every : ∀ h, hit u x h) :
    Refuted u L := fun _ _ _ m => no_full m x every
theorem repeated_stop (L : Legal D) (x : D) (h k : H) (ne : h ≠ k)
    (hh : twice u x h) (hk : twice u x k) :
    Refuted u L := fun _ _ _ m => ne (no_repeats m hh hk)
theorem impossible_stop (L : Legal D) (absurd : ∀ e, ¬L e) : Refuted u L :=
  fun e _ he _ => absurd e he
theorem branch {L : Legal D} {B : D → D → Prop}
    (b : Choice u B)
    (children : ∀ x y, B x y → x ≠ y → okMerge u x y →
      Refuted u (fun e => L e ∧ e x = e y)) :
    Refuted u L := by
  intro e c le m
  obtain ⟨x,y,hxy,ne,ok,eq⟩ := choose_branch m b
  exact children x y hxy ne ok e c ⟨le,eq⟩ m
theorem transition {E : Type} {L : Legal D} {M : Legal E}
    (g : D → E)
    (advance : ∀ e, L e → ∃ f r, M f ∧ Injective r ∧
      ∀ h i, f (g (u h i)) = r (e (u h i)))
    (child : Refuted (fun h i => g (u h i)) M) : Refuted u L := by
  intro e c le m
  obtain ⟨f,r,mf,ri,same⟩ := advance e le
  exact child f _ mf (transfer m g f r ri same)
end J.Projection
namespace J.Chart
open Function J.Projection
variable {A B C D : Type}
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  [AddCommGroup C] [Module ℚ C] [AddCommGroup D] [Module ℚ D]
def Feasible (X : I → A) (Y : I → B) (P : Tab I) : Prop :=
  ∃ (f : A →ₗ[ℚ] ℚ) (g : B →ₗ[ℚ] ℚ) (c : H → ℚ),
    Injective (f ∘ X) ∧ Injective (g ∘ Y) ∧
    Fits (fun h i => f (X i) + g (Y (P h i))) id c
theorem reorder {u v : Tab ℚ} {c : H → ℚ} (m : Fits u id c)
    (p : Equiv.Perm H) (a : H → Equiv.Perm I)
    (r : ℚ → ℚ) (inj : Injective r)
    (h : ∀ k i, v k i = r (u (p k) (a k i))) :
    Fits v id (fun k => r (c (p k))) := by
  constructor
  · intro k j
    simp only [id_eq,h,inj.eq_iff]
    constructor
    · rintro ⟨i,hi⟩ eq
      exact (m.cover (p k) (p j)).mp ⟨a k i,hi⟩ (congrArg p eq)
    · intro ne
      obtain ⟨i,hi⟩ := (m.cover (p k) (p j)).mpr (p.injective.ne ne)
      exact ⟨(a k).symm i,by rw [Equiv.apply_symm_apply]; exact hi⟩
  · intro k l kl i h1 h2 h3
    simp only [id_eq,h,inj.eq_iff] at h1 h2 h3
    apply m.apart (p k) (p l) (p.injective.ne kl) (a k i)
    · rcases h1 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a k x,a k y,(a k).injective.ne ne,hx,hy⟩
    · obtain ⟨j,hj⟩ := h2
      exact ⟨a l j,hj⟩
    · rcases h3 with nt|⟨x,y,ne,hx,hy⟩
      · exact .inl (fun j => by simpa only [Equiv.apply_symm_apply,id_eq,ne_eq,inj.eq_iff] using nt (p.symm j))
      · exact .inr ⟨a l x,a l y,(a l).injective.ne ne,hx,hy⟩
theorem dominate {X : I → A} {Y : I → B} {P : Tab I}
    {U : I → C} {V : I → D} {Q : Tab I}
    (a b : Equiv.Perm I) (p : Equiv.Perm H)
    (F : C →ₗ[ℚ] A) (G : D →ₗ[ℚ] B) (x : A) (y : B)
    (hx : ∀ i, X (a i) = F (U i) + x)
    (hy : ∀ i, Y (b i) = G (V i) + y)
    (hp : ∀ h i, P (p h) (a i) = b (Q h i)) :
    Feasible X Y P → Feasible U V Q := by
  rintro ⟨f,g,c,xi,yi,m⟩
  refine ⟨f.comp F,g.comp G,fun k => c (p k) - (f x + g y),?_,?_,?_⟩
  · intro i j eq
    apply a.injective
    apply xi
    simp only [Function.comp_apply,hx,map_add,LinearMap.comp_apply] at eq ⊢
    rw [eq]
  · intro i j eq
    apply b.injective
    apply yi
    simp only [Function.comp_apply,hy,map_add,LinearMap.comp_apply] at eq ⊢
    rw [eq]
  · apply reorder m p (fun _ => a) (fun z => z - (f x + g y)) (fun _ _ eq => sub_left_inj.mp eq)
    intro k i
    simp only [LinearMap.comp_apply,hx,hp,hy,map_add]
    ring
end J.Chart
namespace J.Cut
open Finset Function Projection
abbrev Fam := H → Equiv.Perm I
abbrev Seq := I → ℚ
def obeys (P S : Fam) (X Y : Seq) : Prop :=
  ∀ h i, X i + Y (P h i) = X (S h i) + Y (S h i)
def same (A B X Y : Seq) : Prop :=
  ∀ i j k l, A i + B j = A k + B l → X i + Y j = X k + Y l
def stable (S : Fam) (T : Finset I) : Prop := ∀ h i, S h i ∈ T ↔ i ∈ T
def used (P : Fam) : Finset (I × I) := univ.image fun p : H × I => (p.2, P p.1 p.2)
def Independent (P : Fam) : Prop :=
  ∀ t : H → ℚ, ∑ h, t h = 0 →
    (∀ i j, (∑ h, if P h i = j then t h else 0) = 0) → ∀ h, t h = 0
structure Scene (T : Finset I) (P S : Fam) (A B X Y Z W : Seq) (c : H → ℚ) : Prop where
  cut : stable S T
  p0 : P 0 = Equiv.refl _
  s0 : S 0 = Equiv.refl _
  move : ∀ i, ∃ h, P h i ≠ i
  ai : Injective A
  bi : Injective B
  count : 6 ≤ (univ.image fun i => A i+B i).card
  law : obeys P S A B
  left : same A B X Y
  right : same A B Z W
  xi : Injective X
  yi : Injective Y
  zi : Injective Z
  wi : Injective W
  ci : Injective c
  fit : Fits (fun h i => Z i + Y (P h i)) id c
end J.Cut
namespace J.Pack
abbrev Vec (n : ℕ) := Fin n → ℕ
variable {n : ℕ}
def code (R : ℕ) (v : Vec n) : ℕ :=
  ∑ i, v i * R ^ i.val
def digit (R k x : ℕ) := x / R ^ k % R
def readVec (n R x : ℕ) : Vec n := fun i => digit R i.val x
theorem code_cons (R : ℕ) (v : Vec (n+1)) :
    code R v = v 0 + code R (fun i : Fin n => v i.succ) * R := by
  rw [code, Fin.sum_univ_succ, code, Finset.sum_mul]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, mul_assoc]
theorem digit_code {R : ℕ} (v : Vec n) (hv : ∀ i, v i < R) (k : Fin n) :
    digit R k.val (code R v) = v k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    rw [code_cons]
    refine Fin.cases ?_ (fun i => ?_) k
    · simp only [digit, Fin.val_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (hv 0)]
    · have hr : 0 < R := lt_of_le_of_lt (Nat.zero_le _) (hv 0)
      rw [digit, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (hv 0), zero_add]
      exact ih _ (fun j => hv j.succ) i
theorem read_code {R : ℕ} (v : Vec n) (hv : ∀ i, v i < R) :
    readVec n R (code R v) = v := funext (digit_code v hv)
theorem code_inj {R : ℕ} {u v : Vec n} (hu : ∀ i, u i < R) (hv : ∀ i, v i < R) :
    code R u = code R v ↔ u = v :=
  ⟨fun h => by simpa only [read_code _ hu,read_code _ hv] using congrArg (readVec n R) h,
    fun h => congrArg (code R) h⟩
def step (b : ℕ) (k : Fin n) (a c v : Vec n) : Vec n :=
  fun i => (a k - c k) * v i + v k * c i + b*b - v k * a i
def advance (R off k a c x : ℕ) : ℕ :=
  let α := digit R k a - digit R k c
  let β := digit R k x
  α*x + β*c + off - β*a
def offset (n R b : ℕ) : ℕ := code R (fun _ : Fin n => b*b)
theorem step_bound {b : ℕ} {a c v : Vec n} (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b)
    (hv : ∀ i, v i ≤ b) (k i : Fin n) :
    step b k a c v i ≤ 3*b*b := by
  have p := Nat.mul_le_mul ((Nat.sub_le (a k) (c k)).trans (ha k)) (hv i)
  have q := Nat.mul_le_mul (hv k) (hc i)
  unfold step
  rw [mul_assoc]
  omega
theorem code_step {R b : ℕ} (lt : b < R) {a c v : Vec n}
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    advance R (offset n R b) k.val (code R a) (code R c) (code R v) =
      code R (step b k a c v) := by
  simp only [advance, digit_code a (fun i => lt_of_le_of_lt (ha i) lt),
    digit_code c (fun i => lt_of_le_of_lt (hc i) lt),
    digit_code v (fun i => lt_of_le_of_lt (hv i) lt)]
  apply Nat.sub_eq_of_eq_add
  simp only [offset,code,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc, ← add_mul, step]
  have h := Nat.mul_le_mul (hv k) (ha i)
  rw [Nat.sub_add_cancel (by omega)]
def castVec (v : Vec n) : Fin n → ℚ := fun i => (v i : ℚ)
theorem step_linear {b : ℕ} {a c v : Vec n}
    (ha : ∀ i, a i ≤ b) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    castVec (step b k a c v) =
      ((a k - c k : ℕ) : ℚ) • castVec v + (v k : ℚ) • (castVec c - castVec a) +
        castVec (fun _ => b*b) := by
  funext i
  have h := Nat.mul_le_mul (hv k) (ha i)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castVec, step]
  rw [Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring
def recover (n R b α : ℕ) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (x : ℕ) : ℚ :=
  (f (castVec (readVec n R x)) - f (castVec (fun _ => b*b))) / α
theorem recover_advance {R b : ℕ} (small : 3*b*b < R) {a c v : Vec n}
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b)
    (k : Fin n) (pivot : c k < a k)
    (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (eq : f (castVec a) = f (castVec c)) :
    recover n R b (a k - c k) f
      (advance R (offset n R b) k.val (code R a) (code R c) (code R v)) = f (castVec v) := by
  have lt : b < R := by
    have pos : 1 ≤ b := by have h := ha k; omega
    nlinarith
  have nz : ((a k - c k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt pivot).ne'
  rw [code_step lt ha hc hv, recover,
    read_code _ (fun i => lt_of_le_of_lt (step_bound ha hc hv k i) small),
    step_linear ha hv, map_add, map_add, map_smul, map_smul, map_sub, eq]
  simp only [sub_self, mul_zero, add_zero, add_sub_cancel_right, smul_eq_mul]
  exact mul_div_cancel_left₀ _ nz
end J.Pack

namespace J.Pack
def Good (n R b x : ℕ) : Prop := ∃ v : Vec n, (∀ i, v i ≤ b) ∧ code R v = x
abbrev Form (n : ℕ) := (Fin n → ℚ) →ₗ[ℚ] ℚ
def AffineEval (n R b : ℕ) (e : ℕ → ℚ) : Prop :=
  ∃ (f : Form n) (t : ℚ), ∀ v : Vec n, (∀ i, v i ≤ b) → e (code R v) = f (castVec v) + t
variable {n R b x y k : ℕ} {e : ℕ → ℚ}
theorem realise (f : Form n) (t : ℚ) (lt : b < R) :
    AffineEval n R b (fun z => f (castVec (readVec n R z)) + t) := by
  refine ⟨f,t,?_⟩
  intro v hv
  dsimp only
  rw [read_code v (fun i => lt_of_le_of_lt (hv i) lt)]
theorem advance_preserves (lt : b < R) (small : 3*b*b < R)
    (repr : AffineEval n R b e) (hx : Good n R b x) (hy : Good n R b y)
    (eq : e x = e y) (hk : k < n) (piv : digit R k y < digit R k x) :
    ∃ e' : ℕ → ℚ, AffineEval n R (3*b*b) e' ∧
      ∀ z, Good n R b z → Good n R (3*b*b) (advance R (offset n R b) k x y z) ∧
        e' (advance R (offset n R b) k x y z) = e z := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  obtain ⟨f,t,hf⟩ := repr
  let i : Fin n := ⟨k,hk⟩
  have pivot : c i < a i := by
    simpa only [digit_code a (fun j => lt_of_le_of_lt (ha j) lt),
      digit_code c (fun j => lt_of_le_of_lt (hc j) lt)] using
      (show digit R i.val (code R c) < digit R i.val (code R a) from piv)
  rw [hf a ha, hf c hc, add_left_inj] at eq
  refine ⟨fun w => recover n R b (a i - c i) f w + t, ?_, ?_⟩
  · let u : ℚ := ((a i - c i : ℕ) : ℚ)⁻¹
    refine ⟨u • f, t - u * f (castVec (fun _ => b*b)), ?_⟩
    intro v hv
    dsimp only
    rw [recover,read_code v (fun j => lt_of_le_of_lt (hv j) small),
      LinearMap.smul_apply, smul_eq_mul]
    dsimp only [u]
    ring
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨⟨step b i a c v,step_bound ha hc hv i,(code_step lt ha hc hv i).symm⟩,?_⟩
    exact (congrArg (· + t) (recover_advance small ha hc hv i pivot f eq)).trans (hf v hv).symm
end J.Pack

namespace J.Projection
open J.Pack
abbrev Pairs := List (ℕ × ℕ)
def pushPairs (f : ℕ → ℕ) (s : Pairs) : Pairs :=
  s.map (fun p => (f p.1, f p.2))
structure Packed (n R b : ℕ) (u : Tab ℕ) (s : Pairs) (e : ℕ → ℚ) : Prop where
  aff : AffineEval n R b e
  codes : ∀ h i, Good n R b (u h i)
  distinct : ∀ p ∈ s,
    Good n R b p.1 ∧ Good n R b p.2 ∧ e p.1 ≠ e p.2
variable {n R b k x y : ℕ} {u : Tab ℕ} {s : Pairs}
def seen (u : Tab ℕ) (x : ℕ) : Prop := ∃ h, hit u x h
theorem Packed.member {e : ℕ → ℚ} (l : Packed n R b u s e) (hx : seen u x) :
    Good n R b x := by
  obtain ⟨h,i,rfl⟩ := hx
  exact l.codes h i
theorem Choice.members {B : ℕ → ℕ → Prop} (a : Choice u B) (h : B x y) :
    seen u x ∧ seen u y := by
  cases a with
  | forced l r j _ hl hr =>
    obtain ⟨rfl,rfl⟩ := h
    obtain ⟨p,hp⟩ := exists_ne j
    exact ⟨⟨p,(hl p).mpr hp.symm⟩,⟨p,(hr p).mpr hp.symm⟩⟩
  | sparse z hs p q _ _ _ =>
    obtain ⟨rfl,h⟩ := h
    obtain ⟨i,_,_,hi,_⟩ := hs
    refine ⟨⟨i,hi⟩,?_⟩
    rcases h with h|h
    · exact ⟨p,h⟩
    · exact ⟨q,h⟩
  | fresh _ _ _ p q _ _ _ =>
    exact ⟨⟨p,(h.1 p).mpr rfl⟩,⟨q,(h.2 q).mpr rfl⟩⟩
theorem packed_pivot (lt : b < R) (small : 3*b*b < R)
    (hx : seen u x) (hy : seen u y)
    (hk : k < n) (piv : digit R k y < digit R k x)
    (child :
      let g := advance R (offset n R b) k x y
      let v : Tab ℕ := fun h i => g (u h i)
      Refuted v (Packed n R (3*b*b) v (pushPairs g s))) :
    Refuted u (fun e => Packed n R b u s e ∧ e x = e y) := by
  let g := advance R (offset n R b) k x y
  let v : Tab ℕ := fun h i => g (u h i)
  apply transition (M := Packed n R (3*b*b) v (pushPairs g s)) g _ child
  rintro e ⟨l,eq⟩
  obtain ⟨f,hf,step⟩ := advance_preserves lt small l.aff (l.member hx) (l.member hy) eq hk piv
  refine ⟨f,id,⟨hf,?_,?_⟩,Function.injective_id,?_⟩
  · exact fun h i => (step _ (l.codes h i)).1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨ha,hb,ne⟩ := l.distinct q hq
    refine ⟨(step _ ha).1,(step _ hb).1,?_⟩
    exact fun eq' => ne ((step _ ha).2.symm.trans (eq'.trans (step _ hb).2))
  · exact fun h i => (step _ (l.codes h i)).2
theorem packed_clash (n R b : ℕ) (x : ℕ) (h : (x,x) ∈ s) :
    Refuted u (Packed n R b u s) :=
  impossible_stop _ fun _ he => (he.distinct _ h).2.2 rfl
theorem packed_forbid (n R b : ℕ) (h : (x,y) ∈ s ∨ (y,x) ∈ s) :
    Refuted u (fun e => Packed n R b u s e ∧ e x = e y) := by
  apply impossible_stop
  rintro e ⟨l,eq⟩
  rcases h with h|h
  · exact (l.distinct _ h).2.2 eq
  · exact (l.distinct _ h).2.2 eq.symm
end J.Projection

namespace J.Pack
variable {n m r b : ℕ}
theorem code_small {R : ℕ} (_pos : 0 < R) (v : Vec n) (hv : ∀ i, v i < R) :
    code R v < R^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code_cons, pow_succ]
    have h := Nat.mul_le_mul_right R (ih (fun j => v j.succ) (fun i => hv i.succ))
    rw [Nat.succ_mul] at h
    have low := hv 0
    omega
theorem and_lane {l x y : ℕ} (hx : x < 2^l) (hy : y < 2^l) (u v : ℕ) :
    ((x + u*2^l) &&& (y + v*2^l)) = (x &&& y) + (u &&& v)*2^l := by
  have h := Nat.mod_add_div ((x + u*2^l) &&& (y + v*2^l)) (2^l)
  have pos : 0 < (2:ℕ)^l := by positivity
  rw [Nat.and_mod_two_pow, Nat.and_div_two_pow, Nat.add_mul_mod_self_right,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,
    Nat.add_mul_div_right _ _ pos, Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy, zero_add, zero_add,
    Nat.mul_comm (2^l)] at h
  exact h.symm
theorem code_and {l : ℕ} (x y : Vec m) (hx : ∀ i, x i < 2^l) (hy : ∀ i, y i < 2^l) :
    (code (2^l) x &&& code (2^l) y) = code (2^l) (fun i => x i &&& y i) := by
  induction m with
  | zero => simp [code]
  | succ m ih =>
    rw [code_cons, code_cons _ y, code_cons _ (fun i => x i &&& y i),
      and_lane (hx 0) (hy 0), ih _ _ (fun i => hx i.succ) (fun i => hy i.succ)]
theorem masked_digit (k x : ℕ) :
    (x &&& ((2^r-1) * (2^r)^k)) = digit (2^r) k x * (2^r)^k := by
  rw [digit, ← pow_mul]
  have pos : 0 < (2:ℕ)^(r*k) := by positivity
  have h := Nat.mod_add_div (x &&& ((2^r-1)*2^(r*k))) (2^(r*k))
  rw [Nat.and_mod_two_pow,Nat.and_div_two_pow, Nat.mul_mod_left, Nat.and_zero,
    zero_add,Nat.mul_div_cancel _ pos, Nat.and_two_pow_sub_one_eq_mod,mul_comm] at h
  exact h.symm
def spread (L m : ℕ) := code L (fun _ : Fin m => 1)
theorem code_const (L m x : ℕ) : code L (fun _ : Fin m => x) = spread L m * x := by
  simp only [spread,code,Finset.sum_mul,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _
def gather (L m R k w : ℕ) :=
  (w &&& (spread L m * ((R-1) * R^k))) / R^k
theorem gather_code (v : Fin m → Vec n) (hv : ∀ j i, v j i < 2^r) (k : Fin n) :
    gather ((2^r)^n) m (2^r) k.val
        (code ((2^r)^n) (fun j => code (2^r) (v j))) =
      code ((2^r)^n) (fun j => v j k) := by
  have pos : 0 < (2:ℕ)^r := by positivity
  have small : (2^r-1)*(2^r)^k.val < (2:ℕ)^(r*n) := by
    rw [pow_mul]
    refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_right pos k.isLt)
    rw [pow_succ']
    exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt pos (by decide)) (by positivity)
  have big (j) := code_small pos (v j) (hv j)
  rw [gather, ← code_const, ← pow_mul]
  simp only [← pow_mul] at big
  rw [code_and _ _ big (fun _ => small)]
  simp only [masked_digit, digit_code _ (hv _)]
  have pp : 0 < ((2:ℕ)^r)^k.val := by positivity
  apply Nat.div_eq_of_eq_mul_right pp
  simp only [code, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end J.Pack
namespace J.Pack
variable {m n r b x y k : ℕ}
def advanceMany (L m R off k a c w : ℕ) : ℕ :=
  let α := digit R k a - digit R k c
  let β := gather L m R k w
  α*w + β*c + spread L m * off - β*a
theorem advance_add {R : ℕ} (lt : b < R) (hx : Good n R b x)
    (z : ℕ) (hz : Good n R b z) (hk : k < n) :
    advance R (offset n R b) k x y z + digit R k z * x =
    (digit R k x - digit R k y) * z + digit R k z * y + offset n R b := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hz
  apply Nat.sub_add_cancel
  apply le_trans _ (Nat.le_add_left _ _)
  have digit_le : digit R k (code R v) ≤ b :=
    (digit_code v (fun i => lt_of_le_of_lt (hv i) lt) ⟨k,hk⟩).le.trans (hv _)
  simp only [offset,code,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul digit_le (ha i))
theorem advance_many {u : Vec m} (lt : b < 2^r) (hx : Good n (2^r) b x)
    (hk : k < n) (hu : ∀ i, Good n (2^r) b (u i)) :
    advanceMany ((2^r)^n) m (2^r) (offset n (2^r) b) k x y (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => advance (2^r) (offset n (2^r) b) k x y (u i)) := by
  have get : gather ((2^r)^n) m (2^r) k (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => digit (2^r) k (u i)) := by
    unfold Good at hu
    choose v h1 h2 using hu
    have ve : u = fun i => code (2^r) (v i) := funext fun i => (h2 i).symm
    have good (i j) := lt_of_le_of_lt (h1 i j) lt
    rw [ve, gather_code v good ⟨k,hk⟩]
    exact congrArg (code _) (funext fun i => (digit_code _ (good i) ⟨k,hk⟩).symm)
  rw [advanceMany]
  rw [get, ← code_const]
  apply Nat.sub_eq_of_eq_add
  simp only [code, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have p := congrArg (· * (((2:ℕ)^r)^n)^i.val) (advance_add (y:=y) lt hx _ (hu i) hk)
  apply Eq.trans _ (Eq.trans p.symm _)
  · ring
  · ring
theorem Good.small {R : ℕ} (lt : b < R) (hx : Good n R b x) :
    x < R^n := by
  obtain ⟨v,hv,rfl⟩ := hx
  exact code_small ((Nat.zero_le b).trans_lt lt) v fun i => (hv i).trans_lt lt
theorem read_advance {u : Vec m} (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (hk : k < n) (hu : ∀ i, Good n (2^r) b (u i)) :
    readVec m ((2^r)^n)
      (advanceMany ((2^r)^n) m (2^r) (offset n (2^r) b) k x y (code ((2^r)^n) u)) =
      (fun i => advance (2^r) (offset n (2^r) b) k x y (u i)) := by
  rw [advance_many lt hx hk hu]
  apply read_code
  intro i
  apply Good.small small
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  obtain ⟨v,hv,e⟩ := hu i
  rw [← e]
  exact ⟨step b ⟨k,hk⟩ a c v,step_bound ha hc hv _,(code_step lt ha hc hv _).symm⟩
end J.Pack

namespace J.Probe
open J.Pack J.Projection
def slot (h : H) (i : I) : Fin 56 := ⟨h.val*7 + i.val, by unfold H at h; unfold I at i; omega⟩
def lab (t : Bool) (i : I) : Fin 56 :=
  if t then ⟨42+i.val,by unfold I at i; omega⟩ else ⟨49+i.val,by unfold I at i; omega⟩
def table (u : Vec 56) : Tab ℕ := fun h i => u (slot h i)
structure Model (n r b : ℕ) (u : Vec 56) (e : ℕ → ℚ) (c : H → ℚ) : Prop where
  aff : AffineEval n (2^r) b e
  codes : ∀ i, Good n (2^r) b (u i)
  distinct : ∀ t, Function.Injective (fun i => e (u (lab t i)))
  fits : Fits (table u) e c
variable {n r b x y k : ℕ} {u : Vec 56} {e : ℕ → ℚ} {c : H → ℚ}
def word (n r : ℕ) (u : Vec 56) := code ((2^r)^n) u
def transform (n r b k x y w : ℕ) :=
  advanceMany ((2^r)^n) 56 (2^r) (offset n (2^r) b) k x y w
theorem transform_ok (m : Model n r b u e c)
    (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) (hk : k < n) (piv : digit (2^r) k y < digit (2^r) k x) :
    ∃ v f, Model n r (3*b*b) v f c ∧
      transform n r b k x y (word n r u) = word n r v := by
  obtain ⟨f,hf,step⟩ := advance_preserves lt small m.aff hx hy eq hk piv
  let g := advance (2^r) (offset n (2^r) b) k x y
  refine ⟨fun i => g (u i),f,⟨hf,?_,?_,?_⟩,advance_many lt hx hk m.codes⟩
  · exact fun i => (step _ (m.codes i)).1
  · intro t i j h
    exact m.distinct t ((step _ (m.codes _)).2.symm.trans (h.trans (step _ (m.codes _)).2))
  · exact transfer m.fits g f id Function.injective_id
      (fun h i => (step _ (m.codes (slot h i))).2)
def attempt (n r b w x y : ℕ) : Option ℕ :=
  let k := Nat.log2 (x ^^^ y) / r
  if k < n ∧ digit (2^r) k y < digit (2^r) k x then
    some (transform n r b k x y w)
  else none
def follow (n r b w x y : ℕ) : Option ℕ :=
  if y < x then attempt n r b w x y else attempt n r b w y x
theorem attempt_ok (m : Model n r b u e c)
    (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : attempt n r b (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*b) v f c ∧ z = word n r v := by
  unfold attempt at h
  dsimp only at h
  split at h
  · next step =>
    rw [← Option.some.inj h]
    exact transform_ok m lt small hx hy eq step.1 step.2
  · contradiction
theorem follow_ok (m : Model n r b u e c)
    (lt : b < 2^r) (small : 3*b*b < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : follow n r b (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*b) v f c ∧ z = word n r v := by
  unfold follow at h
  split at h
  · exact attempt_ok m lt small hx hy eq h
  · exact attempt_ok m lt small hy hx eq.symm h
abbrev Oracle := ℕ → Pairs
def Sound (n r : ℕ) (o : Oracle) : Prop :=
  ∀ {b u e c}, Model n r b u e c → 2*b < 2^r →
    ∃ x y, (x,y) ∈ o (word n r u) ∧ seen (table u) x ∧ seen (table u) y ∧ e x = e y
def verify (n r : ℕ) (o : Oracle) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, b, w =>
    if 2*b < 2^r ∧ 3*b*b < 2^r then
      (o w).all fun p =>
        match follow n r b w p.1 p.2 with
        | some z => verify n r o fuel (3*b*b) z
        | none => false
    else false
theorem verify_sound {o : Oracle} (valid : Sound n r o) (fuel : ℕ)
    (m : Model n r b u e c) (ok : verify n r o fuel b (word n r u) = true) : False := by
  induction fuel generalizing b u e with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    rw [verify] at ok
    split at ok
    · next bounds =>
      obtain ⟨x,y,hxy,⟨h,i,hx⟩,⟨k,j,hy⟩,eq⟩ := valid m bounds.1
      have check := List.all_eq_true.mp ok (x,y) hxy
      change u (slot h i) = x at hx
      change u (slot k j) = y at hy
      have ax := m.codes (slot h i)
      have ay := m.codes (slot k j)
      rw [hx] at ax
      rw [hy] at ay
      split at check
      · next z hz =>
        obtain ⟨v,f,m',out⟩ := follow_ok m (by omega) bounds.2 ax ay eq hz
        rw [out] at check
        exact ih m' check
      · contradiction
    · contradiction
def Claims (u : Vec 56) (e : ℕ → ℚ) (s : Pairs) : Prop :=
  ∃ x y, (x,y) ∈ s ∧ seen (table u) x ∧ seen (table u) y ∧ e x = e y
def fallback (u : Vec 56) : Pairs := [(table u 0 0,table u 0 0)]
theorem fallback_claims (u : Vec 56) (e : ℕ → ℚ) : Claims u e (fallback u) :=
  ⟨_,_,List.mem_singleton_self _,⟨0,0,rfl⟩,⟨0,0,rfl⟩,rfl⟩
def entries (v : Tab ℕ) : List ℕ :=
  (List.finRange 6).flatMap fun h => (List.finRange 7).map fun i => v h i
theorem seen_entries {v : Tab ℕ} (hx : seen v x) : x ∈ entries v := by
  obtain ⟨h,i,rfl⟩ := hx
  apply List.mem_flatMap.mpr
  exact ⟨h,List.mem_finRange _,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩
def options (v : Tab ℕ) : Pairs :=
  (entries v).flatMap fun x => (entries v).map fun y => (x,y)
theorem options_all {v : Tab ℕ} (hx : seen v x) (hy : seen v y) : (x,y) ∈ options v := by
  exact List.mem_flatMap.mpr ⟨x,seen_entries hx,List.mem_map.mpr ⟨y,seen_entries hy,rfl⟩⟩
end J.Probe

namespace J.Probe
open J.Pack J.Projection
variable {n r b x y : ℕ} {u : Vec 56} {e : ℕ → ℚ} {c : H → ℚ}
instance decHit (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (hit v x h) := by
  unfold hit
  infer_instance
instance decTwice (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (twice v x h) := by
  unfold twice
  infer_instance
instance decShared (v : Tab ℕ) (x : ℕ) : Decidable (shared v x) := by
  unfold shared
  infer_instance
instance decExact (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (exactMask v x h) := by
  unfold exactMask
  infer_instance
instance decSingle (v : Tab ℕ) (x : ℕ) (h : H) : Decidable (single v x h) := by
  unfold single
  infer_instance
instance decRepeat (v : Tab ℕ) (x y : ℕ) (h : H) : Decidable (repeatMask v x y h) := by
  unfold repeatMask
  infer_instance
instance decOK (v : Tab ℕ) (x y : ℕ) : Decidable (okMerge v x y) := by
  unfold okMerge
  infer_instance
inductive Plan
  | clash (t : Bool) (i j : I)
  | full (x : ℕ)
  | repeatAt (x : ℕ) (h k : H)
  | force (x y : ℕ) (a : H)
  | growAt (x : ℕ) (p q : H)
  | newAt (a p q : H)
  | fail
def row (v : Tab ℕ) (h : H) := (List.finRange 7).map (v h)
def validNew (v : Tab ℕ) (a : H) (x : ℕ) :=
  decide ((shared v x → ∃ h, exactMask v x h) ∧ ¬exactMask v x a)
def select (u : Vec 56) (a : Plan) : Pairs :=
  let v := table u
  match a with
  | .clash t i j =>
    if i ≠ j ∧ u (lab t i) = u (lab t j) then [] else fallback u
  | .full x =>
    if ∀ h, hit v x h then [] else fallback u
  | .repeatAt x h k =>
    if h ≠ k ∧ twice v x h ∧ twice v x k then [] else fallback u
  | .force x y h =>
    if exactMask v x h ∧ exactMask v y h then [(x,y)] else fallback u
  | .growAt x p q =>
    if p ≠ q ∧ shared v x ∧ ¬hit v x p ∧ ¬hit v x q then
      ((row v p ++ row v q).filter fun y => decide (okMerge v x y)).map fun y => (x,y)
    else fallback u
  | .newAt a p q =>
    if p ≠ q ∧ a ≠ p ∧ a ≠ q ∧ (entries v).all (validNew v a) then
      (row v p).flatMap fun x =>
        ((row v q).filter fun y => decide (single v x p ∧ single v y q ∧ okMerge v x y)).map
          fun y => (x,y)
    else fallback u
  | .fail => fallback u
theorem row_mem {v : Tab ℕ} {h : H} (hx : hit v x h) : x ∈ row v h := by
  obtain ⟨i,hi⟩ := hx
  exact List.mem_map.mpr ⟨i,List.mem_finRange _,hi⟩
theorem exact_seen {v : Tab ℕ} {a : H} (hx : exactMask v x a) : seen v x := by
  obtain ⟨h,ha⟩ := exists_ne a
  exact ⟨h,(hx h).mpr ha.symm⟩
set_option maxHeartbeats 1000000 in
theorem select_ok (m : Model n r b u e c) (plan : Plan) : Claims u e (select u plan) := by
  cases plan <;> simp only [select]
  case clash t i j =>
    split
    · next h => exact False.elim (h.1 (m.distinct t (congrArg e h.2)))
    · exact fallback_claims u e
  case full x =>
    split
    · next h => exact False.elim (no_full m.fits x h)
    · exact fallback_claims u e
  case repeatAt x h k =>
    split
    · next a => exact False.elim (a.1 (no_repeats m.fits a.2.1 a.2.2))
    · exact fallback_claims u e
  case force x y a =>
    split
    · next h =>
      exact ⟨x,y,List.mem_singleton_self _,exact_seen h.1,exact_seen h.2,
        pair_forced m.fits h.1 h.2⟩
    · exact fallback_claims u e
  case growAt x p q =>
    split
    · next a =>
      obtain ⟨y,hy,_,ok,eq⟩ := grow m.fits a.2.1 p q a.1 a.2.2.1 a.2.2.2
      have mem : y ∈ row (table u) p ++ row (table u) q :=
        List.mem_append.mpr (hy.imp row_mem row_mem)
      obtain ⟨h,k,_,hx,_⟩ := a.2.1
      refine ⟨x,y,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨mem,decide_eq_true ok⟩,rfl⟩,
        ⟨h,hx⟩,?_,eq⟩
      exact hy.elim (fun hp => ⟨p,hp⟩) (fun hq => ⟨q,hq⟩)
    · exact fallback_claims u e
  case newAt a p q =>
    split
    · next h =>
      have chk (x : ℕ) (hx : seen (table u) x) :
          (shared (table u) x → ∃ j, exactMask (table u) x j) ∧ ¬exactMask (table u) x a :=
        of_decide_eq_true (List.all_eq_true.mp h.2.2.2 x (seen_entries hx))
      have complete (x) (hx : shared (table u) x) : ∃ j, exactMask (table u) x j := by
        obtain ⟨j,k,jk,hj,hk⟩ := hx
        exact (chk x ⟨j,hj⟩).1 ⟨j,k,jk,hj,hk⟩
      have absent (x) (hx : exactMask (table u) x a) : False := (chk x (exact_seen hx)).2 hx
      obtain ⟨x,y,hx,hy,_,ok,eq⟩ := new_target m.fits complete a absent p q h.1 h.2.1 h.2.2.1
      have hp := (hx p).mpr rfl
      have hq := (hy q).mpr rfl
      refine ⟨x,y,?_,⟨p,hp⟩,⟨q,hq⟩,eq⟩
      exact List.mem_flatMap.mpr ⟨x,row_mem hp,List.mem_map.mpr
        ⟨y,List.mem_filter.mpr ⟨row_mem hq,decide_eq_true ⟨hx,hy,ok⟩⟩,rfl⟩⟩
    · exact fallback_claims u e
  case fail => exact fallback_claims u e
def guided (n r : ℕ) (guide : ℕ → Plan) : Oracle := fun w =>
  select (readVec 56 ((2^r)^n) w) (guide w)
theorem guided_ok (n r : ℕ) (guide : ℕ → Plan) : Sound n r (guided n r guide) := by
  intro b u e c m lt
  unfold guided word
  rw [read_code u (fun i => Good.small (by omega : b < 2^r) (m.codes i))]
  exact select_ok m _
end J.Probe

namespace J.Probe
open J.Pack J.Projection
structure Chart (n : ℕ) where
  Z : I → Vec n
  Y : I → Vec n
  P : Tab I
variable {n r : ℕ}
def Chart.C (a : Chart n) (h : H) (i : I) : Vec n :=
  fun j => a.Z i j + a.Y (a.P h i) j - 10
def Chart.lanes (a : Chart n) (t : Fin 56) : Vec n :=
  let i : I := ⟨t.val%7,Nat.mod_lt _ (by decide)⟩
  if h : t.val < 42 then a.C ⟨t.val/7,by omega⟩ i
  else if t.val < 49 then a.Z i
  else a.Y i
theorem Chart.lane_cell (a : Chart n) (h : H) (i : I) : a.lanes (slot h i) = a.C h i := by
  fin_cases h <;> fin_cases i <;> rfl
theorem Chart.lane_row (a : Chart n) (i : I) : a.lanes (lab true i) = a.Z i := by
  fin_cases i <;> rfl
theorem Chart.lane_col (a : Chart n) (i : I) : a.lanes (lab false i) = a.Y i := by
  fin_cases i <;> rfl
def Chart.valid (a : Chart n) : Prop :=
  (∀ i j, a.lanes i j ≤ 20) ∧ (∀ h i j, 10 ≤ a.Z i j + a.Y (a.P h i) j)
instance (a : Chart n) : Decidable a.valid := by unfold Chart.valid; infer_instance
def Chart.data (a : Chart n) (r : ℕ) : Vec 56 := fun i => code (2^r) (a.lanes i)
def Chart.packed (a : Chart n) (r : ℕ) : ℕ := word n r (a.data r)
def centre (z : Vec n) := castVec z - (fun _ => (10:ℚ))
def vals (f : Form n) (Z : I → Vec n) (i : I) := f (centre (Z i))
def Chart.cells (a : Chart n) (f : Form n) : Tab ℚ :=
  fun h i => vals f a.Z i + vals f a.Y (a.P h i)
theorem Chart.centre_cell (a : Chart n) (hv : a.valid) (h : H) (i : I) :
    centre (a.C h i) = centre (a.Z i) + centre (a.Y (a.P h i)) := by
  funext j
  simp only [centre,castVec,Pi.sub_apply,Pi.add_apply,C,Nat.cast_sub (hv.2 h i j),
    Nat.cast_add,Nat.cast_ofNat]
  ring
theorem Chart.model (a : Chart n) (hv : a.valid) (hr : 20 < 2^r) (f : Form n) (c : H → ℚ)
    (ri : Function.Injective (vals f a.Z)) (ci : Function.Injective (vals f a.Y))
    (m : Fits (a.cells f) id c) :
    ∃ e, Model n r 20 (a.data r) e c := by
  let e := fun z => f (castVec (readVec n (2^r) z)) + (-f (fun _ => (10:ℚ)))
  have value (i) : e (a.data r i) = f (centre (a.lanes i)) := by
    simp only [e,data,read_code _ (fun j => (hv.1 i j).trans_lt hr),centre,map_add,map_neg,sub_eq_add_neg]
  have row i : e (a.data r (lab true i)) = vals f a.Z i := by rw [value,lane_row]; rfl
  have col i : e (a.data r (lab false i)) = vals f a.Y i := by rw [value,lane_col]; rfl
  have cell h i : e (table (a.data r) h i) = a.cells f h i := by
    rw [table,value,lane_cell,centre_cell a hv,map_add]
    rfl
  refine ⟨e,realise f _ hr,fun i => ⟨a.lanes i,hv.1 i,rfl⟩,?_,?_⟩
  · intro t i j he
    cases t
    · exact ci ((col i).symm.trans (he.trans (col j)))
    · exact ri ((row i).symm.trans (he.trans (row j)))
  · constructor
    · simp only [cell]
      exact m.cover
    · simp only [cell]
      exact m.apart
def Chart.avoids (a : Chart n) : Prop :=
  ∀ (f : Form n) (c : H → ℚ), Function.Injective (vals f a.Z) →
    Function.Injective (vals f a.Y) → Fits (a.cells f) id c → False
theorem Chart.certify (a : Chart n) (hv : a.valid) (hr : 20 < 2^r)
    {guide : Oracle} (gs : Sound n r guide) (fuel : ℕ)
    (proof : verify n r guide fuel 20 (a.packed r) = true) : a.avoids := by
  intro f c ri ci m
  obtain ⟨e,me⟩ := a.model hv hr f c ri ci m
  exact verify_sound gs fuel me proof
end J.Probe
namespace J.Probe.Canonical
open J.Pack J.Projection
structure Hint where
  q : ℕ
  n : ℕ
  r : ℕ
  fuel : ℕ
  assignments : ℕ
  labels : ℕ
  buckets : ℕ
  slots : ℕ
  offsets : ℕ
  count : ℕ
  dict : ℕ
  entries : ℕ
def toI (x : ℕ) : I := ⟨x%7,Nat.mod_lt _ (by decide)⟩
def toH (x : ℕ) : H := ⟨x%6,Nat.mod_lt _ (by decide)⟩
def Hint.chart (a : Hint) : Chart a.n where
  Z i j :=
    if j.val < a.n/2 then digit 21 ((a.n/2)*i.val+j.val) a.labels
    else if j.val+1 = a.n ∧ 7 ≤ i.val + a.q then 11 else 10
  Y i j :=
    if a.n/2 ≤ j.val ∧ j.val+1 < a.n then
      digit 21 ((a.n/2)*(i.val+6)+j.val) a.labels
    else 10
  P h i := toI (a.assignments / 7^(7*h.val+i.val))
def Hint.instruction (a : Hint) (w : ℕ) : ℕ :=
  let off := digit a.slots (w % a.buckets) a.offsets
  let j := (w / a.buckets + off) % a.slots
  if a.count = 0 then digit 16384 j a.entries else
    digit 16384 (digit a.count j a.entries) a.dict
def Hint.guide (a : Hint) (w : ℕ) : Plan :=
  let lane := fun i => digit (2^(a.n*a.r)) i w
  let t := a.instruction w
  if t < 10600 then .force (lane (t/252)) (lane (t/6%42)) (toH t)
  else if t < 12200 then
    let u := t-10600
    .growAt (lane (u/36)) (toH (u/6)) (toH u)
  else if t < 14000 then
    let u := t-12200
    .repeatAt (lane (u/36)) (toH (u/6)) (toH u)
  else if t < 14200 then
    let u := t-14000
    .clash (decide (70 ≤ u)) (toI (u%70/7)) (toI u)
  else .full (lane (t-14200))
def Hint.replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    verify a.n a.r (guided a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem Hint.sound (a : Hint) (ok : a.replay = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact a.chart.certify ok.1.2 ok.1.1 (guided_ok a.n a.r a.guide) a.fuel ok.2
theorem group_sound (A : List Hint) (ok : A.all Hint.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => a.sound (List.all_eq_true.mp ok a ha)
def group0 : List Hint := [
⟨2,3,23,2,0x488d333e8e4b1c84c26820c05d638,0x104d2a12f27977bc,2,5,0,4,0xc056fffa814000,459⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validated0 : ∀ a ∈ group0, a.chart.avoids := by
  apply group_sound
  decide +kernel
end J.Probe.Canonical
namespace J.Probe.Canonical
def groupShallow0 : List Hint := [
⟨2,3,23,2,0x315a78d249362ed957de1190bb5f0,0x1f321f03b59b6dc8,2,15,0,5,0x377acd9aff9abe0000,18310547622⟩,
⟨2,3,23,2,0x1d1ade94c733cb230109e9998d590,0x2104f375a58d2934,3,9,90,5,0x36f7dac7119a71c000,1175597⟩,
⟨2,5,23,2,0x203195fa9288e1d4f798ff5e6fc1e,0x399a3335ca722a0080c5673bb611d00,2,7,0,4,0xdde305dac48000,15888⟩,
⟨2,5,23,2,0x1b58180029cf592ac8a7e909ad25a0,0x399685ee060c18cd8c8ed812b0521a2,2,7,0,4,0xddf305da860000,1731⟩,
⟨2,5,23,2,0x1a15cca779c81685c85e8c4270ec9a,0x3392121ab4a0abd645f42d5824985f4,2,9,0,4,0xdacb05ea72c000,51312⟩,
⟨2,5,23,2,0x23b81710982c42b3990cdd82ef0772,0x3f089193998e928f155f0b404abc80c,2,5,0,4,0xdacf366a6fc000,945⟩,
⟨2,3,46,3,0x95e8c51cf600d8af72b24cfb4b160,0x14c7a4818b2437ab,4,17,2312,7,0x36f7dac7366c176a13a770000,99702418085858⟩,
⟨2,3,46,3,0x22981646373c94340fdc93ff2bd92e,0x14ca20e679ea9a0a,5,15,75150,8,0xdde76f7dac7264c072b12a7bc000,34499168439850⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validatedShallow0 : ∀ a ∈ groupShallow0, a.chart.avoids := by
  apply group_sound
  decide +kernel
def groupShallow8 : List Hint := [
⟨2,3,46,3,0x3402062e4e47dec30173a6e358e1c,0x1258f12d5333d878,5,17,108086,7,0x377adbdf6b1bfd2a0ca770000,65678464344346⟩,
⟨2,3,46,3,0x95b85b59b26a337cee05771e90b9e,0x14984c1e8d25edcd,6,23,1399206,10,0xdc27702dbef21cc366ff5a98aa3ea8f0000,0x145d2d909f9f65ab361⟩,
⟨2,3,46,3,0x22e750e11bc4c1cf46a29bba6bea38,0x1425a1b1a6e4cbc2,6,31,16623379,9,0x3779dbdf6b1cd9aa15a83a9e7a68c000,0x38f49768995b3de1c8837df1c⟩,
⟨2,3,46,3,0xbb05f30f9d3568bfe23467389abd2,0x1d227a32bd22ec7e,8,33,24543825372,16,0xdc5f70adc0f6fcdbef6f7c227088c0eb015b4ead16a8029e5a5c0000,0x60e2d0500c0a060dfb794108e300500a0⟩,
⟨2,3,46,3,0x34a3644af4d6a30745a690126228e,0x12235dc794ef56fe,4,17,0,7,0x377bdbdf6b1c07ab61a7ac000,32565082963900⟩,
⟨2,3,46,3,0x25ca349f2cb6e4c06a4d48a203b24,0x2107142502238d53,6,27,2916,10,0xdc43702dbf36fbdbdea3ba8e69dca724000,0x7737837a4bd6339bd7df0⟩,
⟨2,3,46,3,0x1d1ade94c73c9db3158ada1e6a38a,0x2104e502fdf66008,8,27,775372419,11,0x3710dc2b703dbf36f7bfc6a39a8caa0fa7ac000,0x20eacc8ba221b66c978d8fef⟩,
⟨2,5,46,3,0x95e8c4732a9b9629e4e3d55899774,0x399a3335ca722a00601acbaa67973ac,3,11,154,8,0xdde3700dbe76b3dac6b12a78c000,5235290025⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validatedShallow8 : ∀ a ∈ groupShallow8, a.chart.avoids := by
  apply group_sound
  decide +kernel
end J.Probe.Canonical
namespace J.Probe.Speed
open J.Projection J.Pack J.Probe.Canonical Finset
variable {u : Vec 56} {x y : ℕ} {v : Tab ℕ} {h : H}
def count (v : Tab ℕ) (x : ℕ) (h : H) : ℕ :=
  (if v h 0 = x then 1 else 0) + (if v h 1 = x then 1 else 0) +
  (if v h 2 = x then 1 else 0) + (if v h 3 = x then 1 else 0) +
  (if v h 4 = x then 1 else 0) + (if v h 5 = x then 1 else 0) +
  (if v h 6 = x then 1 else 0)
theorem count_eq (v : Tab ℕ) (x : ℕ) (h : H) :
    count v x h = (univ.filter fun i => v h i = x).card := by
  rw [card_filter]
  simp only [count, I, Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero, add_assoc]
  rfl
theorem count_hit : 1 ≤ count v x h ↔ hit v x h := by
  rw [count_eq,one_le_card]
  simp only [hit, Finset.Nonempty,mem_filter,mem_univ,true_and]
theorem count_twice : 2 ≤ count v x h ↔ twice v x h := by
  rw [count_eq]
  change 1 < _ ↔ _
  simp only [one_lt_card_iff,twice,mem_filter,mem_univ,true_and]
  exact exists_congr fun i => exists_congr fun j => by tauto
def indicator (a : ℕ) (f : H → ℕ) : ℕ :=
  (if a ≤ f 0 then 1 else 0) + (if a ≤ f 1 then 1 else 0) +
  (if a ≤ f 2 then 1 else 0) + (if a ≤ f 3 then 1 else 0) +
  (if a ≤ f 4 then 1 else 0) + (if a ≤ f 5 then 1 else 0)
theorem indicator_eq (a : ℕ) (f : H → ℕ) :
    indicator a f = (univ.filter fun h => a ≤ f h).card := by
  rw [card_filter]
  simp only [indicator,H,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,add_assoc]
  rfl
def can (v : Tab ℕ) (x y : ℕ) : Bool :=
  let f := fun h => count v x h + count v y h
  decide (indicator 1 f < 6 ∧ indicator 2 f ≤ 1)
theorem can_spec (v : Tab ℕ) (x y : ℕ) : can v x y = decide (okMerge v x y) := by
  let f := fun h => count v x h + count v y h
  have full : indicator 1 f < 6 ↔ ∃ h, ¬hit v x h ∧ ¬hit v y h := by
    rw [indicator_eq]
    change _ < (univ : Finset H).card ↔ _
    rw [lt_iff_le_and_ne,and_iff_right (card_filter_le ..), Ne, card_filter_eq_iff]
    simp only [mem_univ,forall_const,not_forall,← count_hit]
    exact exists_congr fun h => by dsimp [f]; omega
  have dupe : indicator 2 f ≤ 1 ↔ ∀ h k, repeatMask v x y h → repeatMask v x y k → h = k := by
    have eq (h) : 2 ≤ f h ↔ repeatMask v x y h := by
      simp only [f,repeatMask,← count_twice,←count_hit]
      omega
    rw [indicator_eq,card_le_one]
    simp only [mem_filter,mem_univ,true_and,eq]
    exact ⟨fun p h k x y => p h x k y,fun p h x k y => p h k x y⟩
  apply Bool.eq_iff_iff.mpr
  unfold can
  dsimp only
  rw [decide_eq_true_eq,decide_eq_true_eq]
  exact and_congr full dupe
def quick (u : Vec 56) (a : Plan) : Pairs :=
  let v := table u
  match a with
  | .growAt x p q =>
    if p ≠ q ∧ shared v x ∧ ¬hit v x p ∧ ¬hit v x q then
      ((row v p ++ row v q).filter (can v x)).map fun y => (x,y)
    else fallback u
  | _ => select u a
theorem quick_eq (u : Vec 56) (a : Plan) : quick u a = select u a := by
  cases a <;> try rfl
  have eq (z : ℕ) : can (table u) z = fun y => decide (okMerge (table u) z y) :=
    funext (can_spec (table u) z)
  simp only [quick,select,eq]
def src (n r w : ℕ) (i : Fin 56) := (w >>> (r*n*i.val)) &&& ((1 <<< (r*n))-1)
theorem src_eq (n r w : ℕ) : src n r w = readVec 56 ((2^r)^n) w := by
  funext i
  simp only [src,readVec,digit,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,
    Nat.and_two_pow_sub_one_eq_mod,← pow_mul]
def oracle (n r : ℕ) (g : ℕ → Plan) : Oracle := fun w => quick (src n r w) (g w)
theorem ok (n r : ℕ) (g : ℕ → Plan) : Sound n r (oracle n r g) := by
  have eq : oracle n r g = guided n r g := by
    funext w
    rw [oracle,quick_eq,src_eq,guided]
  rw [eq]
  exact @guided_ok n r g
def replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    verify a.n a.r (oracle a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem sound (a : Hint) (h : replay a = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  exact a.chart.certify h.1.2 h.1.1 (ok a.n a.r a.guide) a.fuel h.2
end J.Probe.Speed
namespace J.Probe.Canonical
theorem group_speed (A : List Hint) (good : A.all Speed.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => Speed.sound a (List.all_eq_true.mp good a ha)
end J.Probe.Canonical

namespace J.Probe.Adaptive
open J.Pack J.Projection J.Probe.Canonical
variable {m n r b d x y k : ℕ} {u : Vec 56} {e : ℕ → ℚ} {c : H → ℚ}
def Near (a c : Vec n) (d : ℕ) := ∀ i, a i ≤ c i + d ∧ c i ≤ a i + d
def span (R x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (span R x y n) (max (digit R n x - digit R n y) (digit R n y - digit R n x))
theorem span_le (R x y j : ℕ) (lt : j < n) :
    digit R j x ≤ digit R j y + span R x y n ∧
    digit R j y ≤ digit R j x + span R x y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [span]
    by_cases eq : j = n
    · subst j; omega
    · have := ih (by omega)
      omega
theorem span_symm (R x y n : ℕ) : span R x y n = span R y x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [span,span,ih,max_comm (digit R n x - digit R n y)]
theorem span_ok {R : ℕ} (lt : b < R) {a c : Vec n}
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) :
    Near a c (span R (code R a) (code R c) n) := by
  intro i
  have h := span_le R (code R a) (code R c) i.val i.isLt
  rwa [digit_code _ (fun j => lt_of_le_of_lt (ha j) lt),
    digit_code _ (fun j => lt_of_le_of_lt (hc j) lt)] at h
def step (b d : ℕ) (k : Fin n) (a c v : Vec n) : Vec n :=
  fun i => (a k - c k) * v i + v k * c i + b*d - v k * a i
def offset (n R b d : ℕ) : ℕ := code R (fun _ : Fin n => b*d)
theorem step_bound {a c v : Vec n} (hd : Near a c d)
    (hv : ∀ i, v i ≤ b) (k i : Fin n) : step b d k a c v i ≤ 3*b*d := by
  have p : (a k-c k)*v i ≤ b*d := by
    have := (hd k).1
    rw [mul_comm]
    exact Nat.mul_le_mul (hv i) (by omega)
  have q := Nat.mul_le_mul_left (v k) (hd i).2
  rw [mul_add] at q
  have := Nat.mul_le_mul_right d (hv k)
  unfold step
  rw [mul_assoc]
  omega
theorem offset_le {a c : Vec n} (hd : Near a c d) {v : ℕ} (hv : v ≤ b) (i) :
    v*a i ≤ v*c i + b*d := by
  have h := Nat.mul_le_mul_left v (hd i).1
  rw [mul_add] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hv) _)
theorem code_step {R b : ℕ} (lt : b < R) {a c v : Vec n} (hd : Near a c d)
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    advance R (offset n R b d) k.val (code R a) (code R c) (code R v) =
      code R (step b d k a c v) := by
  simp only [advance, digit_code a (fun i => lt_of_le_of_lt (ha i) lt),
    digit_code c (fun i => lt_of_le_of_lt (hc i) lt),
    digit_code v (fun i => lt_of_le_of_lt (hv i) lt)]
  apply Nat.sub_eq_of_eq_add
  simp only [offset,code,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← mul_assoc, ← add_mul, step]
  have h := offset_le hd (hv k) i
  rw [Nat.sub_add_cancel (by omega)]
theorem step_linear {b : ℕ} {a c v : Vec n}
    (hd : Near a c d) (hv : ∀ i, v i ≤ b) (k : Fin n) :
    castVec (step b d k a c v) =
      ((a k - c k : ℕ) : ℚ) • castVec v + (v k : ℚ) • (castVec c - castVec a) +
        castVec (fun _ => b*d) := by
  funext i
  have h := offset_le hd (hv k) i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, castVec, step]
  rw [Nat.cast_sub (by omega)]
  simp only [Nat.cast_add, Nat.cast_mul]
  ring
def recover (n R b d α : ℕ) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (x : ℕ) : ℚ :=
  (f (castVec (readVec n R x)) - f (castVec (fun _ => b*d))) / α
theorem recover_advance {R b : ℕ} (lt : b < R) (small : 3*b*d < R) {a c v : Vec n} (hd : Near a c d)
    (ha : ∀ i, a i ≤ b) (hc : ∀ i, c i ≤ b) (hv : ∀ i, v i ≤ b)
    (k : Fin n) (pivot : c k < a k)
    (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) (eq : f (castVec a) = f (castVec c)) :
    recover n R b d (a k - c k) f
      (advance R (offset n R b d) k.val (code R a) (code R c) (code R v)) = f (castVec v) := by
  have nz : ((a k - c k : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt pivot).ne'
  rw [code_step lt hd ha hc hv, recover,
    read_code _ (fun i => lt_of_le_of_lt (step_bound hd hv k i) small),
    step_linear hd hv, map_add, map_add, map_smul, map_smul, map_sub, eq]
  simp only [sub_self, mul_zero, add_zero, add_sub_cancel_right, smul_eq_mul]
  exact mul_div_cancel_left₀ _ nz
theorem advance_preserves {R : ℕ} (lt : b < R) (small : 3*b*d < R)
    (dif : span R x y n = d)
    (repr : AffineEval n R b e) (hx : Good n R b x) (hy : Good n R b y)
    (eq : e x = e y) (hk : k < n) (piv : digit R k y < digit R k x) :
    ∃ e' : ℕ → ℚ, AffineEval n R (3*b*d) e' ∧
      ∀ z, Good n R b z → Good n R (3*b*d) (advance R (offset n R b d) k x y z) ∧
        e' (advance R (offset n R b d) k x y z) = e z := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  have hd : Near a c d := dif ▸ span_ok lt ha hc
  obtain ⟨f,t,hf⟩ := repr
  let i : Fin n := ⟨k,hk⟩
  have pivot : c i < a i := by
    simpa only [digit_code a (fun j => lt_of_le_of_lt (ha j) lt),
      digit_code c (fun j => lt_of_le_of_lt (hc j) lt)] using
      (show digit R i.val (code R c) < digit R i.val (code R a) from piv)
  rw [hf a ha, hf c hc, add_left_inj] at eq
  refine ⟨fun w => recover n R b d (a i - c i) f w + t, ?_, ?_⟩
  · let u : ℚ := ((a i - c i : ℕ) : ℚ)⁻¹
    refine ⟨u • f, t - u * f (castVec (fun _ => b*d)), ?_⟩
    intro v hv
    dsimp only
    rw [recover,read_code v (fun j => lt_of_le_of_lt (hv j) small),
      LinearMap.smul_apply, smul_eq_mul]
    dsimp only [u]
    ring
  · rintro _ ⟨v,hv,rfl⟩
    refine ⟨⟨step b d i a c v,step_bound hd hv i,(code_step lt hd ha hc hv i).symm⟩,?_⟩
    exact (congrArg (· + t) (recover_advance lt small hd ha hc hv i pivot f eq)).trans (hf v hv).symm
theorem advance_add {R : ℕ} (lt : b < R) (dif : span R x y n = d)
    (hx : Good n R b x) (hy : Good n R b y)
    (z : ℕ) (hz : Good n R b z) (hk : k < n) :
    advance R (offset n R b d) k x y z + digit R k z * x =
    (digit R k x - digit R k y) * z + digit R k z * y + offset n R b d := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨c,hc,rfl⟩ := hy
  have hd : Near a c d := dif ▸ span_ok lt ha hc
  obtain ⟨v,hv,rfl⟩ := hz
  apply Nat.sub_add_cancel
  refine le_trans ?_ (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have digit_le : digit R k (code R v) ≤ b :=
    (digit_code v (fun i => lt_of_le_of_lt (hv i) lt) ⟨k,hk⟩).le.trans (hv _)
  simp only [offset,code,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [← mul_assoc,← add_mul]
  exact Nat.mul_le_mul_right _ (offset_le hd digit_le i)
theorem advance_many {u : Vec m} (lt : b < 2^r) (dif : span (2^r) x y n = d)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (hk : k < n) (hu : ∀ i, Good n (2^r) b (u i)) :
    advanceMany ((2^r)^n) m (2^r) (offset n (2^r) b d) k x y (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => advance (2^r) (offset n (2^r) b d) k x y (u i)) := by
  have get : gather ((2^r)^n) m (2^r) k (code ((2^r)^n) u) =
      code ((2^r)^n) (fun i => digit (2^r) k (u i)) := by
    unfold Good at hu
    choose v h1 h2 using hu
    have ve : u = fun i => code (2^r) (v i) := funext fun i => (h2 i).symm
    have good (i j) := lt_of_le_of_lt (h1 i j) lt
    rw [ve, gather_code v good ⟨k,hk⟩]
    exact congrArg (code _) (funext fun i => (digit_code _ (good i) ⟨k,hk⟩).symm)
  rw [advanceMany]
  rw [get, ← code_const]
  apply Nat.sub_eq_of_eq_add
  simp only [code, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have p := congrArg (· * (((2:ℕ)^r)^n)^i.val) (advance_add (y:=y) lt dif hx hy _ (hu i) hk)
  apply Eq.trans _ (Eq.trans p.symm _)
  · ring
  · ring
def transform (n r b d k x y w : ℕ) :=
  advanceMany ((2^r)^n) 56 (2^r) (offset n (2^r) b d) k x y w
theorem transform_ok (m : Model n r b u e c)
    (dif : span (2^r) x y n = d) (lt : b < 2^r) (small : 3*b*d < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) (hk : k < n) (piv : digit (2^r) k y < digit (2^r) k x) :
    ∃ v f, Model n r (3*b*d) v f c ∧
      transform n r b d k x y (word n r u) = word n r v := by
  obtain ⟨f,hf,step⟩ := advance_preserves lt small dif m.aff hx hy eq hk piv
  let g := advance (2^r) (offset n (2^r) b d) k x y
  refine ⟨fun i => g (u i),f,⟨hf,?_,?_,?_⟩,advance_many lt dif hx hy hk m.codes⟩
  · exact fun i => (step _ (m.codes i)).1
  · intro t i j h
    exact m.distinct t ((step _ (m.codes _)).2.symm.trans (h.trans (step _ (m.codes _)).2))
  · exact transfer m.fits g f id Function.injective_id
      (fun h i => (step _ (m.codes (slot h i))).2)
def attempt (n r b d w x y : ℕ) : Option ℕ :=
  let k := Nat.log2 (x ^^^ y) / r
  if k < n ∧ digit (2^r) k y < digit (2^r) k x then
    some (transform n r b d k x y w)
  else none
def follow (n r b d w x y : ℕ) : Option ℕ :=
  if y < x then attempt n r b d w x y else attempt n r b d w y x
theorem attempt_ok (m : Model n r b u e c)
    (dif : span (2^r) x y n = d) (lt : b < 2^r) (small : 3*b*d < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : attempt n r b d (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*d) v f c ∧ z = word n r v := by
  unfold attempt at h
  dsimp only at h
  split at h
  · next step =>
    rw [← Option.some.inj h]
    exact transform_ok m dif lt small hx hy eq step.1 step.2
  · contradiction
theorem follow_ok (m : Model n r b u e c)
    (dif : span (2^r) x y n = d) (lt : b < 2^r) (small : 3*b*d < 2^r)
    (hx : Good n (2^r) b x) (hy : Good n (2^r) b y)
    (eq : e x = e y) {z : ℕ} (h : follow n r b d (word n r u) x y = some z) :
    ∃ v f, Model n r (3*b*d) v f c ∧ z = word n r v := by
  unfold follow at h
  split at h
  · exact attempt_ok m dif lt small hx hy eq h
  · exact attempt_ok m ((span_symm ..).trans dif) lt small hy hx eq.symm h
def verify (n r : ℕ) (o : Oracle) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel+1, b, w =>
    if 2*b < 2^r then
      (o w).all fun p =>
        let d := span (2^r) p.1 p.2 n
        if 3*b*d < 2^r then
          match follow n r b d w p.1 p.2 with
          | some z => verify n r o fuel (3*b*d) z
          | none => false
        else false
    else false
theorem verify_sound {o : Oracle} (valid : Sound n r o) (fuel : ℕ)
    (m : Model n r b u e c) (ok : verify n r o fuel b (word n r u) = true) : False := by
  induction fuel generalizing b u e with
  | zero => simp [verify] at ok
  | succ fuel ih =>
    rw [verify] at ok
    split at ok
    · next bounds =>
      obtain ⟨x,y,hxy,⟨h,i,hx⟩,⟨k,j,hy⟩,eq⟩ := valid m bounds
      have check := List.all_eq_true.mp ok (x,y) hxy
      change u (slot h i) = x at hx
      change u (slot k j) = y at hy
      have ax := m.codes (slot h i)
      have ay := m.codes (slot k j)
      rw [hx] at ax
      rw [hy] at ay
      dsimp only at check
      split at check
      · next small =>
        split at check
        · next z hz =>
          obtain ⟨v,f,m',out⟩ := follow_ok m rfl (by omega) small ax ay eq hz
          rw [out] at check
          exact ih m' check
        · contradiction
      · contradiction
    · contradiction
def replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    verify a.n a.r (Speed.oracle a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem sound (a : Hint) (h : replay a = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  intro f c ri ci m
  obtain ⟨e,me⟩ := a.chart.model h.1.2 h.1.1 f c ri ci m
  exact verify_sound (@Speed.ok a.n a.r a.guide) a.fuel me h.2
end J.Probe.Adaptive
namespace J.Probe.Canonical
theorem group_adaptive (A : List Hint) (good : A.all Adaptive.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => Adaptive.sound a (List.all_eq_true.mp good a ha)
end J.Probe.Canonical

namespace J.Probe.Turbo
open J.Pack J.Projection J.Probe.Canonical J.Probe.Speed Finset
def every (f : H → Prop) : Prop := f 0 ∧ f 1 ∧ f 2 ∧ f 3 ∧ f 4 ∧ f 5
instance (f : H → Prop) [DecidablePred f] : Decidable (every f) := by
  unfold every
  infer_instance
theorem all (f : H → Prop) : every f ↔ ∀ h, f h := by
  simp only [every,H,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  rfl
theorem shared_eq (v : Tab ℕ) (x : ℕ) : 2 ≤ indicator 1 (count v x) ↔ shared v x := by
  rw [indicator_eq]
  change 1 < _ ↔ _
  simp only [one_lt_card_iff,shared,mem_filter,mem_univ,true_and,count_hit]
  exact exists_congr fun i => exists_congr fun j => by tauto
def req (v : Tab ℕ) (x : ℕ) (a : H) := every (fun h => 1 ≤ count v x h ↔ a ≠ h)
instance (v : Tab ℕ) (x : ℕ) (a : H) : Decidable (req v x a) := by
  unfold req
  infer_instance
theorem req_eq (v : Tab ℕ) (x : ℕ) (a : H) : req v x a ↔ exactMask v x a := by
  simp only [req,all,count_hit,exactMask]
def probe (u : Vec 56) (a : Plan) : Pairs :=
  let v := table u
  match a with
  | .full x =>
    if every (fun h => 1 ≤ count v x h) then [] else fallback u
  | .repeatAt x h k =>
    if h ≠ k ∧ 2 ≤ count v x h ∧ 2 ≤ count v x k then [] else fallback u
  | .force x y h =>
    if req v x h ∧ req v y h then [(x,y)] else fallback u
  | .growAt x p q =>
    if p ≠ q ∧ 2 ≤ indicator 1 (count v x) ∧ ¬1 ≤ count v x p ∧ ¬1 ≤ count v x q then
      ((row v p ++ row v q).filter (can v x)).map fun y => (x,y)
    else fallback u
  | _ => quick u a
theorem probe_eq (u : Vec 56) (a : Plan) : probe u a = quick u a := by
  cases a <;> try rfl
  all_goals simp only [probe,quick,select,all,count_hit,count_twice,shared_eq,req_eq]
def choose (n r : ℕ) (g : ℕ → Plan) : Oracle :=
  fun w => (probe (src n r w) (g w)).eraseDups
theorem correct (n r : ℕ) (g : ℕ → Plan) : Sound n r (choose n r g) := by
  intro b u e c m lt
  obtain ⟨x,y,mem,hx,hy,hxy⟩ := Speed.ok n r g m lt
  refine ⟨x,y,?_,hx,hy,hxy⟩
  rw [choose,List.mem_eraseDups,probe_eq]
  exact mem
def replay (a : Hint) : Bool :=
  (decide (20 < 2^a.r) && decide a.chart.valid) &&
    Adaptive.verify a.n a.r (choose a.n a.r a.guide) a.fuel 20 (a.chart.packed a.r)
theorem sound (a : Hint) (h : replay a = true) : a.chart.avoids := by
  simp only [replay,Bool.and_eq_true,decide_eq_true_eq] at h
  intro f c ri ci m
  obtain ⟨e,me⟩ := a.chart.model h.1.2 h.1.1 f c ri ci m
  exact Adaptive.verify_sound (@correct a.n a.r a.guide) a.fuel me h.2
end J.Probe.Turbo
namespace J.Probe.Canonical
theorem group_turbo (A : List Hint) (good : A.all Turbo.replay = true) :
    ∀ a ∈ A, a.chart.avoids :=
  fun a ha => Turbo.sound a (List.all_eq_true.mp good a ha)
end J.Probe.Canonical
namespace J.Cut
open Finset Function Projection J.Pack J.Probe J.Probe.Canonical
open scoped Classical
abbrev Code := ℕ × ℕ × ℕ × ℕ
def key (a : Hint) : Code := (a.q,a.n,a.assignments,a.labels)
def chart (p : Code) : J.Probe.Chart p.2.1 :=
  Hint.chart ⟨p.1,p.2.1,0,0,p.2.2.1,p.2.2.2,0,0,0,0,0,0⟩
structure Bank where
  rows : List Hint
  valid : ∀ a ∈ rows, a.chart.avoids
def Bank.join (L R : Bank) : Bank :=
  ⟨L.rows ++ R.rows,fun a ha => (List.mem_append.mp ha).elim (L.valid a) (R.valid a)⟩
def Bank.keys (L : Bank) (q : ℕ) : List Code :=
  (L.rows.filter fun a => a.q == q).map key
theorem Bank.safe (L : Bank) {q : ℕ} {p : Code} (h : p ∈ L.keys q) : (chart p).avoids := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact L.valid a (List.mem_filter.mp ha).1
def Captures (p : Code) (P : Fam) (A B : Seq) : Prop :=
  ∃ (f : Equiv.Perm H) (ρ τ : Equiv.Perm I),
    (∀ h i, P (f h) (ρ i) = τ ((chart p).P h i)) ∧
    ∀ X Y Z W : Seq, same A B X Y → same A B Z W →
      ∃ (g : Form p.2.1) (a b : ℚ),
        (∀ i, Z (ρ i) = vals g (chart p).Z i + a) ∧
        (∀ j, Y (τ j) = vals g (chart p).Y j + b)
end J.Cut
namespace J.Probe.Canonical
def tests0 : List Hint := [
⟨2,3,20,4,0x15acdf7cfb6e4f7c3dc2816a9ee29e,0x215378c7f9e7ccac,27,99,0x18061ef9f40314cddaf6c224dcc3ab36e92996cbf26,27,0x3711dc2b709dc0b6fcdbef6f7c6bf0e5c19b065b4f2d3ab45acceadaab66ab4aa5da96ea57a95aa39a8cea32a800000,0x514a9e44a0db94826248d3e7dd8855527d609641ad2d02b674667b796bec60ad08e911faa92fd2cf528bf2c79e8e19e9b3d173dd97ddb86fb93802⟩,
⟨2,5,13,4,0xca1323116cd02a02afe8e4a67eef4,0x399685ee060c18cd4cdbc250f0e310b,4,17,2,9,0x377cdbe76b4dacafd0b176aaea860000,617925521020507⟩,
⟨2,3,20,4,0x132bfb97c13f4fa0810bffb68ab0dc,0x1f2e51f350d92eb2,16,59,0x23dd41fcc20ab0c04a1616,16,0xdc2b709dc0b6fcdbef6f7c6becf2b326c62aebaa61a976a39a7bc000,0xacda1a09c00caa034a8f0bbedaaa2e9b50aa050a00d6a0a10afa0ab0307⟩,
⟨2,3,22,4,0x151fcbfd122bae88ebc1454c36a908,0x126b9eaa3f9d9ca5,27,93,0xc282a84f4bc6a96dad0d871979c8a53edd16ef6d08a,23,0x3711dc43703dc0b6fcdbef6f7c22afcdb206c42b0fac1aaba2ad4a95ea18a80a9dca65a9720808000,0x12fbf9f8ababdf85c602f1e1c6202f5beffbcf756b8e44ec1030cfad56c895caf9ce51316a6d648d48e3df341d77dfa3b895973672⟩,
⟨2,5,14,4,0xda5be59fba8c0e3ac8ed564073570,0x3f089193998e928f5b9aa68580440e7,4,19,3249,9,0x3701dbe36d9daceffaa856a13a6fc000,77127005328653187⟩,
⟨2,5,37,6,0xd2920fc11a89b473f78ce6723fbba,0x3f0f67b5fcb1257158551a9e8bbc680,89,303,0xfd225d177028683e2f1b339d99a3c94e2b63dc120949e30a60c0383c556266470635189e6c67e171d17d800832581e1ef7c8425ac6c08520011850cc512be8d4d477ec69b12e50169132f9b086539acfc26ad5c7e8beb8b2ee84,65,0x377ddc63717dc4370adc27703dc036fcdbef6f9dbe36f7db0b6b5dacf6b2dac7041c0e7015bfd2ff3bfc6fe9bf76fcebf36d8bb502d36b4d6d1cb462d11b326ba9adaab61aabaa8caa2aa66a976a57a95aa39a8dea33a8caa15a7969e4a7469c7a6e2996a65697fa5d697018246051424000,0x19528046174c9d4032c57ed31521db1bf41c4664c4699d5e58ef01e6282e212427778451e4e2ce6e7b7c7d320bfd5d64f1a25ecd369efbf8cfc7ae5e75caf5a20f28651dea995172df8c37c1305dea39d6fbf4893b2c6e2bee9d10095349b6ee5993c59d397b202d49ab46e1e116a58c92a7b0519e24c7926064f212019d64c47cdf12d4431928958b802987474590c217ebc1195be19950a00d213e5727644eeaab7c41bd127764ab03fe8db850d3a13a6c37b5abdf4d93959fc6f402dc455a07cbb6fe46b5c2c9273ddd647da723b9165c2f390776341df018aac76bf2aef7549408838⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup0 : ∀ a ∈ tests0, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests6 : List Hint := [
⟨2,3,24,4,0x1dfe9536201f6e7c4d927cfaecf1c,0x1cbb0179401696d3,17,61,0x20ae0a21db9b8742805021,19,0x377bdc276fcdbef6f7dac6d41b476bd5ac32a61a8faa3da8e6a37a8ca9e8a5fc000,0x5a1e580e9365dfa8ea5ad26fa4d0f93541143282182f02bb37cbb97bbd4dc391⟩,
⟨2,5,17,4,0x40373f0dd685cd8245de06d58d038,0x3392121ab4a0abd66840ea4a5099159,5,25,62502,11,0x370adbf36fbdacaff3a976a3ba8e6a35a72c000,0x28bfc3ff36268e66556d0d⟩,
⟨2,5,27,6,0x524e9aea31fc0f7c8425552388138,0x399db189ad064138a91fcb650f29b57,79,265,0x4a0a25b32d92527f7ef8415be00978ef70369227c4a610859ae147549d2c43cc0bc9a04fdedbbf5e4ed8e280d9032d55581bfa9f14a9c39205ae1a2acb3956dc934e43361c958dfbf4dd9c426fa2a3,65,0x377cdc63717dc47710dc3f70adc27703dc0b6ffdbf36fbdbe76f8dbdf6d9daf36badacf6b2dac70f4c0e7016bfd2fd0bf3efb8beaafa9b0e6c15ab4eabcaac2aaeaa2ea86a9a2a67a96aa50a8f2a39a8daa2da8b2a1aa8229f5a7ce9dfa7769b9a6b29aba676995a5e69712838a082418000,0xba6671b6c60021e8523ab5ca05c2d4fe71c55b36cfb157a7de9c24544caf77efbde9d3f026fc1658f640d5a4503870388b6cd1f62e162c8764f5a1dd6dea8cef780fc12a3712a4a36c4563e96915b0baf939a74e234c0b17d0d4f29ea44ec151f268f51c2416fa850341ecf2aba83d5303537cec13e234a7ee7bbc0a2b9621e5d4bf9ee9daf0eaf9bb4bb3362dea1bd8ad01ad0e2cf46ae244f736bfad9b4350a4a29100ee5e286131490886b0e1df85b98697c099c4b873a0f09dea372020e93776ba2cfa88234⟩,
⟨2,5,27,6,0x20319603b445dff364a286a5f6812,0x3fe82c93c84e62beb42924b53e9d2a8,29,101,0xa1df8cd22d66aaf57e0b7879265deddc129e1ac282758b34,39,0x3718dc43709dc0f700dbf36fbdbeb6f9dbdf6cbdaeb6b4dacf6b2dac70bac2cf064bfd6ff1bf3afaabea6aaeaa06a57a95aa33a8caa0ea806a00a7929c6a6e69b8182c000,0x305887b84a0a9f79644f9de397c99d615dda51bf6970d376c02c868bb3b409c6db29356d9893816cfac3776770da468b23561a1171525e22bbcfff2112d349dfe09189⟩,
⟨2,5,29,6,0x203361ad9d3bc550833d012ec391c,0x3950d66bbe52a22e776df00f1eb2d51,31,97,0x148026f208f5467cf186d1cb888d3ca808caf321b338cf2282e,39,0x3707dc0f702dbf36fbdbe76f8dbdf6d2db2f6b9dad36b3dacb03dbfc6fabb09ac1db05ec15af7aaeeab56a3ca8e6a2ca84ea01a79e9e4a7769b8a6b299da6703fd0be0000,0xfe688da3ba5c2c87a4ce7a1a041c4aa0997f4ff07c86ba190c5b5bcc57b3e2b9291e2da9e1b47cfa2646cb55ffe8057bae3f0f8f0f2fb284b7bb034334304bc0⟩,
⟨2,5,15,4,0x12077f5bbbadc08cd322eb47a93286,0x44caa9b797cea9d4200c5254f0740fd,6,23,4769,15,0x3710dbef6f9dacf6b1c49b040bfcafd1b09a9dfa69e99f0c04000,0x2d96bf4d290257254dca7e⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup6 : ∀ a ∈ tests6, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests12 : List Hint := [
⟨2,3,19,4,0x907799225f09c4c4953a863f49752,0x18d8c0b23dbdacf7,16,59,0x38650e7a9ddea581142cad,20,0xdc47710dc27702dbf36fbdbdf1afc3db0d2c2bb015bf46d3cb462c88a976a33a8c8000,0x98db058b199148da4399828afcb0d5a99507862923c12db82c8cb82e319fc⟩,
⟨2,5,31,6,0xcfc4db7a3dbf5187b7c425f65f872,0x3907488ba3e3b1107af026558197ebf,73,237,0xb315d046d0c188457203e2b2c700d124fc1361138a9aa626dadd2978f2d8ce36de9924ec3db4196279bdd8a1d4e77d510f9d77dd3edcfdc264fd409b571e5f1bbc125ac10a0aed1,66,0xddf777adc4770adc27703dc076fcdbef6fadbe76f8dbdf6c4daf76b9dad76b2dac731fc50f0d0c23f06bc19f015bfc6fe2bf3ad67b382cd8b32abd2ad9ab61ac1aaafaabaaa3aa2ea70a986a5da95ea56a8faa3da8cea32a7aa9cfa7369caa7269c0a6f69ada6969a2a5c060b17e04fd13f0000,0x1424e165103cd2efc8fb54e95a1935e1ed0ea4e37f0130c79a203550324daef53e23e7d906599a1a91ba1bbb985260bb3498b3cc308d5990ff399108d6850b26b605513e8ccb7d1b0dc659f4c9baa7cecb1c673d556513bd1a624a8307f4e5dc37ca04fb3838e50e93af1d87a3d0fa46cd261de33c2220174e8924f495c7ba92208959b75d590e63d8736bde0be52c35e13f593d55ae14efbad4a3e11e9f4052ed2108738a5f480d8ca0aac7e5bda8994a2c9a3⟩,
⟨2,3,23,4,0x1ac40159585cac662885dd9efaa30,0x1f48bd19ef6aaebf,31,97,0x351f67b89a4940b7b40e69e2e27c7e97e7dcf870623a723a1,26,0xdc2b709dc0b6fcdbef6f7ca5708abf8afa9b12ac39b09ac15aa2ea67a96aa3ca8daa0fa77a9c7a5ec3ff0bec000,0x405714248fc0d67c4f0a2db253b3a6403722961e9ff0952d03b8572c21fe1a40289cc3eb52482b6fe6109aa26f9b539e3874f8a638f0a5755c⟩,
⟨2,5,23,5,0x1f0635d4a87eb0bcca6ddcdf72539c,0x39507ada7b0ea38dd5dc9a735ac623e,29,95,0x1460faa984c74b82ba24f7f771a1e069dd89b8d7b5f68fda,49,0x3778dc63710dc27708dc0b700dbf36fbdbe76f8dbdf6c9daf76b4dacb6b1c3df0dec17b03ac05b00dbfeaff3bfc6fcebecefacbeaeb4eacfeb3eacaab1aaa2aa67a89ea0fa83a9eda6f69a5a68299ba65a97c1004000,0x25513ecae0eeba7829534bae0c4f015ab3bc96cf10e7cb526272006d7c769997dd1fb70f41bc7a829700541aa6f70b42d013e08d65b0cbd6b2c651ac604b8823594b54⟩,
⟨2,5,24,5,0x2031962ca79eb699d33739cf7675a,0x3fe82c7b0f8aac80474c17019247fae,17,67,0x63e5fd014cd1e2138762c369a,31,0x3709dc0f6fcdbef6fadbe76f7daef6b1c177039c056fcdb446aeeab56a62a976a5ba95ea56a8f6a39a8dea33a8caa02a71a9b813dc000,0x7e025f816edffe6ad4afd9c6885beba6b6afe797a6111c5c0903650ae838969139e4999f9949087efd⟩,
⟨2,3,23,4,0x203196407ce42d41e49fa38e63ec4,0x1ec495cc0ff355d2,8,23,148316259,10,0xddeb710dc276f7dac6a5ba8faa32a70c000,0xcc2c08a1b8774702e9e⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup12 : ∀ a ∈ tests12, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests18 : List Hint := [
⟨2,3,21,4,0xc54520d917c94b5e862b9c37bc400,0xe0683bea9765460,33,103,0x7dddc12424d7a0be0527aefcd1c0b74a134cf9057efd6741e0c709,27,0x3711dc43702dbf36fbdbdf0dfc0e6dfab6caa5da96ea57a95aa39a8cea32a856a09a8029f1a7369b8a61460b1824000,0x29f9159e7289cc251e68644a64cc1c562bb71ca5e2517e90ed4709508ba75fe4a50186f6dfd3b946c1127e7ebf79c9d38624de0bf8d61faf2524b17c39b⟩,
⟨2,3,22,4,0x57cc957b627bd3f4eb5f22101bb9e,0x232ff6a21050a320,27,89,0x90b8a3781753f730c0e0cd087f9633ee946e3cefc42,17,0x3709dbf36fbdbdf039c05afcdac6aa8aa92ea49a8cea27a8969c7a700000,0xbf8e53e9b57d21d4f27ebea75162e0b636879e6ae13bfbfc2eec53b9ad04d0866f0e692d3ca21b6a8bd7c219325⟩,
⟨2,5,39,6,0x1ed7418ae429bcd4b598ba89864768,0x45ecc7501bd8c45da121ed0a24bdd09,69,229,0x8aa9832f322a21cbe916afc64e94faefca67d9309f5e42dab178f4227a14652ea1a89160cc1fad52483a4c5eb7ab52e5b225687ad6788203456cd4092928291c0293f5,61,0x377bdc63717dc47710dc2b709dc0f702dbff6fcdbef6f9dbe36f7db0f6b6dacf6b2dac7064c07b001bfe6ff3bfcaff1bf3afaaad3ab3facfab2aac9eb1bac6aa8aa9a2a67a98aa5fa976a59a8faa3ba8d6a19a83aa0ba7969baa66e997a5f2977a5ccd14182c5f513e4000,0x38d5671f57e3e7ef5e6ae284a6a05698aeccc01be8d230e2179a35b2b4c4dd1c57b7dd6696d8c64882bb0360904972028dbdf8eb5a79b8011040e7eff41c28cdbfdc2d772c4823673881a6187ac92287dc7268c089d0b38885188bb971f30f8a4994124561923cd37f9904a59c625ebbca6ca44de452c54f5e6ba2f5e84612040773bcaf6eafd6d389758e60dfc86048a18848f71a5eab731ee70d78a66ea53664ec986066a9a6dc16fb⟩,
⟨2,3,23,4,0xbecc61df1df2c5dbeac5b28a70aa6,0xc50e4c27e56f8d1,15,61,0x927bc4579dd7dcc482,16,0xdc4770adc0b6fcdbdf039b416b8aa986a5da96ea3da8e6a37a7d8000,0xbbb500a803b00c0d0db2bb46bc0ebbcc5b000db0097000001e0bbbcfbffb3⟩,
⟨2,3,22,4,0x3fa0a21f49873657aa5ad60acdfee,0x21242e276ec60b50,27,99,0x17f4d5f9c07a17b031681059a8e166f22f96fa9cf31,21,0x3710dc2b709dbf36fbdbdf199c3df039a9daa5da966a4aa8e6a35a89ea15a6fe9bb1420000,0x5687facf22bbfbee5b489869ad98576a1cede77be7ab17ae9f9c066fba183f6427e7fe4d7b6b5629d7bca9b5af130c800a1f3178972c9⟩,
⟨2,3,20,4,0x2b84e4158fe8397ca5cdced31fc4a,0x12580d9f837aec74,6,31,936975,11,0x3710dbf36f7dac724dbfc6a32a7ba9a9a614000,0x4ed822522dfbff74a0f36188266⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup18 : ∀ a ∈ tests18, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests24 : List Hint := [
⟨2,5,31,6,0x1bb33386b6de4ba319259d1eab2f1e,0x3907488ba3e3b110bf89a039d999589,63,197,0x387a3f7adac9b5143510d618a826f102a2963fac685f9215ff0c8b17a8ff9bf90568fadbbf4e874abeacb950a398806b00392ab256c23a667c81d722,61,0x377dddeb718dc47710dc2b703dc0b701dbf36fbdbeb6f9dbe36f7db136b9dacb6b1cd0b31fc37f0d3c23f015bf3ad11b3dece0b34acc9af36b0cabe2ab8aabeaa0aa52a8ba98aa61a976a57a95aa3ea8cea32a84ea08a7da9cda72a9b8a6969a2a5d460b17e050813f0000,0xdba668fe19095f16ca5f9af81109c9fa96e3ec8456aba8e4f8d7a5419abb3c5197c0bb2ef150b036fb1ddb017856d4b9ef945f22c7a1a5d291a66b9981f5626757ade23ab0aa1ca4c3acdef455f0aa3379cce645b5c1e3bf9579c8398237a90e1a48d2e9b4e1c72afe727d302f357c94cbbd04d28f4f7e4fd1ebb0d841debd6864b5f746e72b31f60fd9e70f21c05a163545⟩,
⟨2,5,38,6,0x2031966471bb902fa0e1baaff2746,0x3950d4190462cab37d213b528fc01ae,29,103,0x543237b88f30a19c94eb3bb2b15276da8ba9a1c0b9a9ca46,31,0x377cdc5f70adc27701dbf36f9dbdf6badad76b2dac7064c103039c0c6ff5a98aa61a95ea56a8faa3da8e6a37a8cea07a77a9c6141c000,0x2319be9ed972c65d0976e712c905854c1132b8b0cfc5c3e4a7a363958ad5bc3e8643a1cdbb8384bd89dc0df3fbcfa82c0cae2c4bd6b60dfbcbc201565d2f90b7⟩,
⟨2,3,21,4,0x95e8c4dd09d9053aaca0662715be8,0x14cc7093312d9633,22,59,0xc94092acf62bec1d0020349147be37,18,0xddf3711dc27702dbf36f7c226ff1a986a5da8faa3da8e6a32a71a9b80fc4000,0x1e5313cec711757adc87148026ea49fa04f11fee6101e5e27c8cccd6edfcb⟩,
⟨2,5,47,6,0x907b6d62d83a673a7a22b623808b2,0x3950d6202d2015795e954deb8a03140,61,211,0x43797a8c656cda278ddfae672964173c3333abad2422b21155142b67cdfe4da42d8a661d78e665fb3bc7c02822104828eb7c97f95c070011314e2,51,0x377bdc63710dc2b708dc1f703dc0b6fcdbef6f9dbe36f7daeb6b2dac7263c11f040c0e6ff3bf3efcebf36c39b06ac18ab52ab0aa82a8ca986a60a946a4fa8f6a3ca8b6a2ba8569e3a7729c9a7069a3a66e99414244f70fd0000,0x15e2d36bec6a6d6d2aeebb68318cc68de06c6d5cb718d0a13f5f020d65f850045032e695440cd17477f877e42f2f0c726f9ff7b4a1cd58a582b1f4a648f54956941535e8cac91f15ada64997758b3bed7b73c835cc5e1efb67a9b05063b636bccfddf55ed460a4ef0ed0139e6ec5825998b14fe31ea4ea521b7912b8b3998b29257191f32b55a933e6798329212bed9a82ab9bf9450a⟩,
⟨2,5,43,6,0x2031960290143c0d411e19edb1f52,0x4636530ddd450997c1c12dfec6b98af,31,103,0xd240eca45d85507200139011b4b7239675bc7acc83e9a3c540,41,0x377adc4370adc27707dc0f6fcdbef6fadbdf6d9db136c3dae76b2c46b0d1c22305dc056ff9bfd6ff1b586d3cb45ab8dae2ab00a98aa5da8f6a39a8cea13a8029efa7aa9dca700000,0xac9a723474a5d8426d51f882dc877397443cb13a3669571878a7dcfb57aa2487b8fc4c9218d00dcf58ea1482d23f9a1e677545d34bdb89a3ff0dfe76c752579332ab64062d⟩,
⟨2,3,26,4,0x12011c254ce0ecebc507531eda09fe,0x190d6430aa00a51a,19,59,0x3f373b7cfdffcf5250608f0dc0cc,20,0xddf377bdc63711dc2b6fcdbdf6b1c17704fc13b039ad96a56a8caa07a71a9bba688000,0x530fa7202d18ca995e6688cdc8953e16d3fbfd75f188c0dfb3a96bfbce3a73ad⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup24 : ∀ a ∈ tests24, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests30 : List Hint := [
⟨2,5,48,6,0x1ac448485941317463e9788462c7c,0x3950d6202d2015793c4890f95e025db,69,389,0x425b2c1aad9a50aa16203a3f3b31dad112d3c1a7700aedb170af3031b48a1ac60b78e0ef1249502e67907178bf667a8882d92a67569041c5c8d0d001bb36faa7034fbd860564ad56366,47,0x3718dc4370adc27707dc0f702dc076fcdbef6f9dbe36f7daeb6b4dacb6b1c86f109c27705dc11f040c0e6fcdb0b2c1eaeeababa9a2a61a982a57a946a4fa8f6a3ca8cea2da8aea15a7069baa6e050913dc000,0x2c24d0bea42729c5194e7bfa6a120d7e1fd8e15d62a76ba2a4b8e4188f429f921f74370f330c6762ef45dc85631077e5c66ca9845943c4d0d524c53df776a91010be419240a1d99957b0130bd949736a3d1200896e10ae14b0b46426aed82886a10508fddb47376601e78b137b71046c3c1d861e4b8052cca128ee38912dcca36d311230d0d6ff2d5a593f031a00f3dfcc94cd60db932f08d45be94cea7f33ae9f7feadb5de046aac4c6417d56abe819192516f4b749f78f5110ca9bdf2b268eb4825c8acd8d68a8d83a9ee2259b73e33dfafb03d7499f913f21801a4af20f5af5258645ab3c7bfb76868651203ea8e97c014ca19c0c50f9ae8c04424d5355c29f607f662388768d20c131c3de⟩,
⟨2,3,20,4,0x95ea8fe045458987a6ec24df5e086,0x12a8d594ec7bb02c,9,25,1994140628,12,0xdde76fcdbef6f7dac71b6c176bd2a8f6a39a82c000,0x23de4eeca192b26e3043473⟩,
⟨2,5,39,6,0x1be006cb24aaf1d1dd222926693266,0x3f0f67b5fcb125719b4c73220637b39,59,191,0x18f5c6bd0632f0ef3116238befb24088de0eeea622695956904c2b4d179cd9126afcc01b7d739ba97b40a9a09d532a99628a0e9ebea8fc4,60,0xdc63711dc4370adc27708dc0f702dc036fcdbef6f9dbe36f7db0b6b3dacb6b1cd9b088c11f043c07b01dbfcaff1bf36fa9b5fad40b4ead36b4d6d1cb446cc9af3ebabad86ab0aabaa8aa99aa39a8dea32a8569e5a78e9d1a71e9bda6e2997a65a995a5c050813f4000,0xdfabe1466fb6b626f6e05aee2209c096dc1cf127ac37b6a85ba17ca68158a09ed6b44e56621d12c893a1b07b21513aa34e21724872ed38a0ce095a600eb29e545068fa58ef9fd9da997b6f5a6f5380ad0412cc4b2f4dddef6d83771cade36e1cb63b4257b2f449acbdba828b99072b816a21a717ddd24e95605c6c48dedbcf506ce93f884e1f4d72b8f72ae3c7⟩,
⟨2,5,36,6,0x1c87c908cef13f9be6cb850ff60c0e,0x390777631642b6f57c083dd6f146568,31,89,0x15b522ff4a825bcafcbc95838bc99a7b556fa0f4d3239403d,39,0x3718dc2b709dc0b6fcdbef6fadbe76f8dbdf6b3dacb6b1c19f065c193040c056ff1bf36d65b0fac1ab056bd2a99ea5da946a50a8e6a2da8b2a15a6e699da66e995a650000,0x190b9559e6e6810a2b1db453500ea3073d98cde0e91fca6dd4a2ecb9f3943f3d2b45b02f7d3692922d44ad322879f24b4f36d331e4bb0164f5c3fd⟩,
⟨2,5,37,6,0x9885cda72eb3eada925daa91be2ec,0x3302d8b292f6e6f786802dfe0b626eb,27,101,0xdb60c9fc8485c47a59ba276b262faaa80bb65f7839a,41,0x377dddeb718dc5f70adc23707dc0f702dbf36fbdbe76f7db4b6c4dad36b3dacb6b1c3d706cc11f041ac22ab8aac2a70a97ea57a94ea3ba8cea2fa7d69e4a68e9a2a67e9970fe8000,0x2011d582689c4b34f78d06d9fa3d4abc66b8e049db28ae3e960845c7d055610c95fa3d8d040373b11a04dc61644557192af3eba47b25ea2a68d588566ab98662a2034a4f⟩,
⟨2,3,22,4,0x2b86f52ff03e0285a21430babb114,0x2122c444faab4568,27,83,0x393c7fa0d349fc37ed9076c3f994c4c0e0633b8bae5,23,0x3717dc47703dc0b6fcdbef6f7c3df015bf3ebcdacc2aeea986a5fa926a3da8eea33a7769d0181c000,0x150223bfe1136ae8aaf234c056451465e49f9aef968f759ac3e6495234337dbdc17d6b6ce3265ede78295baf2ace0⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup30 : ∀ a ∈ tests30, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests36 : List Hint := [
⟨2,3,21,4,0x473a0d88fc70a9171e5bdc8c34748,0x1ef91afc280ac999,15,59,0x562fab32669403a1b7750,18,0xdc4770adbf36fbdbdeff1bf36a5da966a4ba92aa39a8d6a27a7369a50fe4000,0x356fbf78d171ed3f512ba57d6f168c9463755acd41ea66b8e94c27ad1d45ca⟩,
⟨2,5,43,6,0x95e8c47b2826f0622e68efe7dbaa8,0x4636530ddd450997a116926d783ef5b,27,95,0x38f0841a88bb22f10155e501ab76ec47faf390722f,43,0x377adde7717dc47707dc0f702dbff6fcdbef6fadbe36f7db0f6b9dadb6b3dacb064c056ff9bfe2ff5b4f2d16aebab85ac02a62a976a5ba8f6a39a8dea13a83aa00a7be9dca702994a5f8000,0x3336b049fdf3843e0de8062e63ac19b70f960e842d593f055f1d47ec633b1e5f46a3e5721484a68f5619cb6707430f312ac9c95a0d421f4c6d670c949923651d⟩,
⟨2,3,21,4,0x3a2ef0e14c1e1b027d2d82513b68f6,0x21255d8f2e62e2b1,33,97,0x1bb4665504352d9a539481a17db3f8c7eb46452d50ff34d882952f,26,0xddf7711dc43703dc0b6fcdbef6f7c0eb039acfab1dab12a8ba96ea59a92aa35a8caa1aa7aa9c1a6e6997a5dc000,0x6d7307a4f01b56b78c0413e06a61d4878c91fa2a11d3d4e17cb39ec5f435551120c0d184e3c7fe888b00456231268a2e6990e60a141cb0b57⟩,
⟨2,3,21,4,0x2031966471c650e4dca557e4a8372,0x1f01c13099a4c410,22,59,0x3262a6f0d203319f2397fe6cce45a0,16,0xdc63710dc0f6fcdbef6f7bfc6a61a976a3ea8f6a39a8ca9c6a650000,0xa1f090e0e9aca0ada05a0a00a0b68fa3d2aa851bdaccaaaaead09064aa7⟩,
⟨2,3,20,4,0x2b84e4da52f3e991379be9a4d85da,0xbfda1185636a2d2,11,25,0xad790b345455,13,0x3717dc0b6fcdbdf391c05aff1a95ea56a8cea32a6b8000,0x1c8e2db31f765c7812ab86⟩,
⟨2,5,28,6,0x2661a8bc31f3eea1566e16267a5d12,0x39507ada7b0ea38d709884fdb44a220,29,97,0x1190fad6ec3790e53d352e66587ad98956cb4a50f578f23a,38,0xddef718dc47709dc036fcdbef6f8dbdf6bddad36b2dac70f7c37b08fc0e700dbfc6fcead42b4eacfeb3eacaab1aaafaa8aa99ea39a7b69bda68299ba65a97c0fcc000,0x51092335f6d9e4baa7d510036a17b5c87618a59b0494e06d4fa943dfd9a87b6e05a9d7e70b5d4d3abb76f472b7f1a6458122d43f087970d0467413409d517e⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup36 : ∀ a ∈ tests36, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests42 : List Hint := [
⟨2,3,25,4,0x972456cb072e1e72f63bdc9006f80,0x14cc622093be7d76,37,181,0x70c3573dc9bd1ec775d50d1f3bead57d8c8d9476efe5e86e1bf92c54f90,18,0xdde7718dc5f6fcdbef6f7dac7039bfd2abea976a50a8faa2da8b2a07a620000,0x3cea0629e6552a828bf42f4c21cbe2added310424e597d4ecb9d97b8c099d5889a654aadb716d82a11be68fd2233db07cf004617095cd9233869eba22dd61b888219587212ab787dbfea78ed21f05f11df1af8feae19ef985bb7cff42f0⟩,
⟨2,3,22,4,0x3a2a3e50567e7bca1ea8f3d4b5d594,0x19317a286ec30bd0,31,89,0xe8b6fe4a0d42db8306cd68dfdc711373f7e21c5b21d55dde7,24,0xdc2b709dc0f702dbef6f7c23f05ec11eb78ad22b41acfab24ac76a32a89aa0ea7c69bfa5e44070800000,0xd109d3716c0df5b2fce2d5d7fcb46b1c88f9d3b815cbcbe02d12b4522562e0d4ebf77dc9a684236b6216e155f06f66cb9ca0a8⟩,
⟨2,5,27,5,0x131dfca8b862a5849661e1785de3a2,0x3302ae0245842dcf670070112760f7a,29,89,0x4ff01ff42a8db66263c46e6ce16c8c00b9790ae2bcab11,34,0xdc4370adc0f6fbdbeb6f9dbdf6badad36b3c7df0d9c19303bbfc6fe2bf36fa9ab8aa9aa95ea54a946a4fa8cea2da8aea07a7969dea7729c6a704000,0x11cd9797d9f77d2df56917bfd69165e94685c4c09e44899a54c610b524a0fa3c3eb4fb4fd25504e56011c8c4a0cf3152b15afcda90abeafd47⟩,
⟨2,5,28,5,0x98b42e931eef4b6af927375f748a4,0x4b154f6d645e39882e744fdcf3f49c5,31,99,0x14b6d94c8f9d8f90e0e8b8dd45345c4869ca836287433871f7d5,41,0x377adc47710dc0f702dc036fcdbeb6f9dbe36c3db076b4dacf6b2c19303ac0e7015beaac41b0fabc7af1aa5da946a50a8f2a39a8daa2ca8569eea7aa9e8a72a9baa5c460b17f0000,0x206f0cd2219318bc985bd34e076eac79c0302a10410239054c2079d2e64e1eff61978a59cef396f7977ba552b47f944953be3bd06e312664eb977c009a09c31492d23⟩,
⟨2,3,20,4,0x38b6ed56a92b44359301a9eecbcb8,0xdd2a848f4452e07,15,53,0x6d97f8320d6dd7f54ff88,25,0x377cdc63710dc2b709dc0f6fcdbef6f7c11f039c062ff2beaed36b472b61a98aa5da96e9e3a7869a3a664000,0x2e7f19cfb26a4442ee23f85509c5514c245185af588291c79cc602ae0e3fef⟩,
⟨2,3,22,4,0x1633cef89bbd536ccc84d85fb3e852,0x1ca4c5bc2ceeade8,31,93,0xb524a5025a1b9c6d44ec8fdbe4dd5b57e5ef10a8fe6baec356,24,0xdc47703dc0b6fcdbef6f7c2b306bc0eefdcbf36b4ea946a4da8b6a29a89ea08a71a997a5fa9711820000,0x4227a5f8bafd7c59d2004f0388cc0459cd709696a984bfe6b0784bf3a4f1aa593c58691f841189df72501d9534a524b1552e2051d1a⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup42 : ∀ a ∈ tests42, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests48 : List Hint := [
⟨2,3,23,4,0x4c3a43df9bf0aad8ebc62ff943078,0x234a47b58831876d,19,53,0x71000c87c7e896d110943b80c89,17,0x3710dc0b6fcdbef6f7c07b015a976a51a942a3ca8e6a2ca8629caa5f8000,0x12203a818661e3ad119650f8753610052337dd094f58573c2cf625d⟩,
⟨2,5,46,6,0x48997b277d9862749964123d0b0cc,0x3348b51decd6aef69373814d902aed1,17,59,0x163643ce822aaa4c87924f133,26,0xdc27702dc036fbdbe76f8dbdf6bddae76b5dacf6b1c2b2a67a976a5aa946a39a8b6a12a822a01a6f69a6a670000,0xbdbb58f6f072f70ef516907753c08129880004703c22621a6fe7c1d45b6b5a089e09c⟩,
⟨2,3,21,4,0x33f3ad4efe7d2c91c6c1309c0a8e0,0x1d127a5d5bf4b674,31,89,0x1cfcfce65363be83356891c08bc2558db2e8519051b9d6cd7d,22,0xdc63711dc2b702dbf36fbdbdf0d2c1aebf5acfab1bac6aa67a92ea07a66e996a5dcd140c0c000,0x153af5a74d7acf19ac204fbfeb0e2aca83c1dff43d3ccd29d73ead8851668b6eaebc6a3cff3d046aa82aee9660db36ab77d1⟩,
⟨2,3,22,4,0x93838f33660b898f86f315e8357d4,0x128d812a9579565c,17,61,0x7ca7bc6055fbd27132dbf617,18,0xddf3710dc0f6fcdbef6f7dac721dc13b042c056a5ba8e6a19a826a07a7c4000,0x50ec02445ad26f11a84903be4fd1232a99ca437b9fa26705c112894f2334689d⟩,
⟨2,3,20,4,0x11f706240c36edf24b6c493d198cb0,0x1497efb8c6281b84,9,39,299095653285,13,0x377adc47702dbef6f7dac6a3ea84a9dda68a97e13ec000,0x1267fd39fe5ad4cf8547e2eb645361743ffcd⟩,
⟨2,3,21,4,0xd8ee1ec8badde9702606e6eea056e,0x105fd34bf24a392c,47,155,0x95ad36068886365f431def255d347a883b9043ba0187ffdfeea6ea72e97eaee47c5edb3488e8984096e59,28,0xddf7717dc2b709dc0f6fcdbef6f7c873065c157039bfc6c41b056bedad86a8ba976a5aa942a39a8b29dca7069b9a5c4000,0x1a1e9bebb23ba1004f79fd50bd0dc4c1a9b828c58b0af6224fa104b7dda91759f03a1a42c92dcacc81cc6e693217788180e894b5dfddc4b9acdd80695375215a9e41162213f45bc218f318e46d65344126489e2ecbdfb2790b0e66fb673⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup48 : ∀ a ∈ tests48, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests54 : List Hint := [
⟨2,3,23,4,0x127d46c066591fb29da4b18dcf5774,0x1ab59a65200525a7,31,93,0x4a9bc99146b158e41c3fd9e3ee29c05d16aed37b1e8967d42a,21,0x3710dc27703dc0b6fbdbdeff1b4d6d11ab4aa8aa99aa5da96ea56a8f6a37a8ce9bf0ff8000,0xfe5265c8c26563467c99e38e54f6cd758a2f34822d24c9733206c0f72157a944f5bbb4c06f63ddaf2346150708b0b343f852f⟩,
⟨2,3,21,4,0x609f84b2a23ba56f344218dc77302,0x215c210cc278e502,31,83,0x1260749be15621800b2d66f04ed077a6565ad4aa683e3c53,26,0xdc63710dc2b709dc0f6fbdbdf264c90708fc056fddbf3ac15afc6b61a982a51a942a3ca7929caa70e9c0a6fc000,0x20825912af55c6f8f2e9461e058eca4eff5a79d4de90d55ed45496d759b9aedfbfc47d7a5c82adfa47cd90519d75b53eef⟩,
⟨2,5,39,6,0xd92d1794fac1d0d13801e17e182d0,0x4b18a8f9c8233936b8655113b4d4be2,47,167,0x267a94297b654456609a54f80fc611ffc1a21cc7e08d4b45019033aa9e93e8a563c0079013a799d99313d7a,57,0x3779dc63711dc4370adc0f702dc076fcdbef6fadbe76f8dbdf6c9db076bbdad36b2dac70b3c277064c0e7018c05f015bfc6fcdb236c3eb0e6c1ab056bf1aac6aafaa32a57a952a51a93ea33a8aea0ca81e9e4a7869baa6e2996a5fe977a5c8a0e17f0000,0x60dccfd5136780262ae82a3fc9682ee73e463d2bd4bdd447a5fb3ee8e6116636b0a9a66bf6b224ead3c70ee9c659f3ee1d40e1c4380d58584b33d558e55068bb2416e604f65abc781764491fa051d17654793c5d697f6ea7dd96982fd340e947bf1bb5b9d248d36299637b727793de2a5273f982e43c7347e2⟩,
⟨2,5,28,6,0x2031966471ce03aec250b32dd235e,0x45a3709f045a3946a4d42699def890a,19,61,0x115a8b6353991cf7424ed92ade6b,30,0xdc63710dc3f703dc076fcdbef6fadbdf6badacb6b1c177015bfe2faaaa9aa82a98aa57a8cea0ca82ea05a7aa9e1a6e85f8141c000,0x8553d771023c201ab925c6df0c3114549fcd9c12b75ce4cca160047184d7ea8ec4f52ffa2f7⟩,
⟨2,3,22,4,0x52ca51936ef3974fb4bc9fa683d36,0x1f512ab80fbc2841,15,53,0xb3cce5008abea2a9db3,18,0xdc63710dc2b6fcdbdf1b6c223015bfc6d40b44abcdaea6b7fa976a0ea664000,0x1890a5973e908e8dddf03cfc82ee253e093b6d4a85d4d0bc2c4830ab⟩,
⟨2,3,21,4,0x11f2fd5da8b22138abaa615d11d36a,0x14c8798b165d566d,11,29,2035506648122,14,0xddef779dc0f702dbf36f7dac7024aa9aa3ea8469dd13fc000,0x348a632659c75b205190530cf51a⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup54 : ∀ a ∈ tests54, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests60 : List Hint := [
⟨2,3,22,4,0x3fd14ff9e26b43c5c5830a9f39aa2,0xffe92ba39b2f9bf,17,47,0x57eff043bd7d1db78cf3cbe,18,0xddf370adc0f6fcdbef6f7c106c42b07aab0a8c2a2ba86aa12a8269b91018000,0x5022ad5a91c48f91e9100ea114090234431c29233690d191c⟩,
⟨2,5,41,6,0x169aabfad77bea9ebf4c3d970e25b4,0x39e00799bfb760bd297eab605a8207a,47,147,0x397a27b8fc784d4eceef316bc1492d5f57693a5a903fad9e2a6a40a43a72333469aee1206a5dfab7c647,44,0xddfb70fdc2b707dc0b6fcdbef6f9dbe36f7db0f6b6dacf6b2dac7040c0c702abf5afacbeaefa9ad3ab4bad22b3facfab2aac92b1aaa6aa76a976a39a89aa15a846a03a6b29a0a5fa97ca5c0000,0x10c5f1bbd71660d812589db52f9a265f351ce39604b2e806c9c7c3fbe89ef16afd790c4989063a8d2638c7bc6681534525446d4aaf631e0b8617ce09ead52efa24f0bcddc1687002a0151705ce7ac74c425ccdf0f40120eebdfcb4574520c930b014b1a7a⟩,
⟨2,3,19,4,0x33c178e956de1700ce1621e8822b2,0x1d22c6c5a0ee5565,19,53,0x2285e25e22bcf83e617f8b975e6,17,0x3709dc0b6fcdbef6f7c0eb015bf46a8da98aa5da96ea3ea8dea11182c000,0x15816953ba008216f7d5030d50919e13e31751ba98c7ba13ce96920⟩,
⟨2,5,41,6,0x11f70631485f5890858a722f4d7a1c,0x390e4f902c4c95e22c5e5f0a33ca59a,29,103,0x8c99df539e7e807b41878cf8e3cea09882c482ffacc4f55e,35,0x377adc63711dc27702dbf36fbdbe76f8dbdf6bddae76b5dacf6b1c0e6fd4bf36fa9ab8aad3a976a5aa946a50a8e6a2da8b2a08a8069e4a6e29a72bf8000,0x106a8b49e528cdf145bb6b01add8aaf07205224fc386718f19d0c2fa7dff4a732fbc6885144e394533732d8481917fde9cdbe39c19ec46628cce49e7e92189c325c58⟩,
⟨2,3,21,4,0x1241a884a4d34469c7cfc16a39f9b0,0x14e2c9ee72f51729,31,83,0x1260fd8cb232376a2ab80205ba3f165cd3aaebf857e73025,26,0xdc5f710dc0f702dbf36fbdbdf0f7c22f073c05afa9b0e6aafa98aa5da946a50a8e6a36a8b69f6a7029bb182c000,0x2a90b456b2da8ff028b2eeb886952f9318288d480ea3ae216437141dd425ebda5dba9a1f5db24f80fc00ebeb58ed3d09ca⟩,
⟨2,3,17,4,0x203195fa983efc108d6c61472d22c,0x1ab719e20204087f,10,25,5863291875,0,0,0x3064dbf0000c0f701f000301ec3630d8dc5efcedbf36fca9776fca96aff4dc44000a84aa39dc0c000182f6f7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup60 : ∀ a ∈ tests60, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests66 : List Hint := [
⟨2,3,23,4,0x906b0be4a65eab93468f21dc78f86,0x14fbda4c9c0de933,31,97,0xf78ee39675e0d3d7daf48b5fb2938dafe5e9d495734ef8426b8,20,0xdc4370adc0b6fcdbef6f7c8730afbea6bf6a986a5da96ea3da8e6a32a5e29701824000,0x39f4481489f906f80835965fd9b8b19be1b87f047ccf1e207b7dcc75d76ccae3d1dba5856c4343330be07c0eccb22fd0b339fe356⟩,
⟨2,3,23,4,0x960e6bc52b883f565f4447c907154,0x14cc6220899096da,19,47,0x239e8a5899da0357b33018cae,17,0x377cddeb702dbef6f7dac7366c106a57a95aa33a8caa08a7be9dca734000,0xcf5225fe7deea94ce55aa28b5d4fff7e1503ca53f6672a4b⟩,
⟨2,5,26,5,0x22d0912d87cf9d073ebfe18767c5fc,0x450d305e3d34da6bfda477484e0ead5,29,95,0x18e80b6d2460dac3e069b15521f44fae0160a9d9df441b2,43,0x3717dc4770adc23702dc036fcdbef6f9dbdf6c3daf36b4dacf6b1c2b3097c1af039bfceff1bf42fcdbeaec15ae22ab1a99ea5da946a50a8e6a2ca83a9e5a71e99da656972182850813f4000,0x2fa1af5bb1a117d58cfa75777852dc6bab3a3947af9fae92a43ba0208066ec80ee89e444b1a0f5bdad2b451883c0b2b905ad8b0dd9b181233cf76a9c9a20⟩,
⟨2,5,36,6,0x2383c367ab060643e126f8a33c1d4a,0x4b6230c1d4c39088e9479bb683331bc,31,89,0x2b7829ec625af4991b697cd15012ad4e2cff65a4d30231cae7,38,0xddf3779dc47710dc2b702dc076fbdbe76f7daf76badad36b3dacb6b1c587160c4ff04ec0eb016b192b56accaaf6a986a5fa8f6a3ba896a19a80ea01a7469aba698000,0xa3ba712ea31efb1667d04132a3d622d3b1125d3c0744c1d57d41d9259e4f4f25c509a2e628a19f2670305c75511077c25d076b658457bd40ad86⟩,
⟨2,3,22,4,0x1e329445aba27760e973fe98dc824,0x21240fe1e91baaab,31,99,0x97ecd84c159727797b2be5af4dac40b8a302aab28420e86f594,27,0x377edc5f711dc2b702dbf36fbdbdf064bf3afcdae16aaea976a5ba95ea39a8dea33a826a07a7c69e5a72e9bda650000,0x4e8df7430695f6cf4e15c56672bf2523b1af578bebd003600fb2b9ea44c9ccb09cfd0f6354773dff5cd3101fad6e80a007b4c0d4963fb91d84e1aa⟩,
⟨2,3,19,4,0x31e488ab5fb919332021abec859d8,0x121ffd24c05872be,19,61,0x1b1066f500aeee9dda791967e3ce,23,0x3718dc2b709dc0b6fcdbef6f7c2b3024bfa6fd0bf3ec15ac32af7aa2ea67a976a2ca806999a654000,0x35493e1d5b3181ac5c44c7b78a169f30df01ad0979bab5235f4619a6b3fde77ec532b⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup66 : ∀ a ∈ tests66, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests72 : List Hint := [
⟨2,3,21,4,0x138bcc020c1bf4f844ce37826f9434,0x1ca38731afa0b01e,31,97,0x160d8cfdb57beac322cd66e7b801454b641c73bcef8d13061,25,0x377edc5f710dc2b702dbf36fbdbdf12dbfc6fcdbea6c3eb0e6c1aad9aaaea976a5aa8e6a36a826a00a6a4000,0x3e012881ef9f089241fdf0fea9c0e9f7b16bca196d4b9be86da6199f905f47e1043ddcfe8c389e508e2c0a776cf659d1581959999025e4302⟩,
⟨2,3,19,4,0x98b42e7e25705e183646141bb8440,0x14c8782ad5b006c4,11,31,0xca8ec968547d,13,0x3703dc0b6fbdbdf024bea6a50a8e6a2da8b2a15100c000,0x4c2116b1a144303d7aaa64059b14a⟩,
⟨2,3,22,4,0x1ab5a90ef3c13dbc7b2790815dae8,0x21076f2a885e2fc2,27,79,0x21f27968da0dd50bb30fee29d363a6cc828f0a088,18,0xdc276fcdbef6f7bf3afcdb502af6ab52ad2aabaa5da96ea56a8e6a32a71c000,0x1c40571a0b966fc6d92feaa77a769155baa47728931561119a6ae28d7591c65ea48d3cd73e5caf47a⟩,
⟨2,5,28,6,0x20319610b5f69d4bdf41bad1a5088,0x45a36e7df629e8c1be8d8a3dc7a3f1e,15,47,0x108d6e740e11573707,24,0xdde7711dc1f6fcdbef6f9dbdf6b3dacb102c3f3065c126ab1a976a51a8faa3ca83a9e1a7005f217b4000,0x7faa8b7fe558253f9c3782a8460975eb6df51c76c127069ac422c0⟩,
⟨2,5,30,6,0x34020623574dcc58793551106eaa8,0x390e4f902c4c95e22e00806b11507ab,31,107,0xb556c514b807a28e8828d1d854492066be4a41f1017894555,35,0x3718dc4770adc27703dbf36fbdbe76f8dbdf6b9dad76b3dac71f8c23eff3bf52fd1b0e6a5da96aa51a942a39a8b6a2ca82ea08a7929dda6e29a7a5c4000,0x1971a3448d8da77a8eee840415969d7e54b992f62f7bc6f9685ec6f605bb2232337af01be4c28e8920404bfd8e1f4da4691d4b455b89cd08f559bdcbd6b6b9e4e29e6b8970⟩,
⟨2,3,22,4,0x1170364e40d6d42eabc4bae5a74806,0x142cc8ed5e121ed5,11,29,306153187587892,9,0x3779dc636f7dac6c5dac6ea0fa790000,0x532f318a6fdcb88c9d9ddf9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup72 : ∀ a ∈ tests72, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests78 : List Hint := [
⟨2,5,33,6,0x95ea9026348fa3a872f5ea20f80d6,0x3950d66bbe52a22e586575deadbe60e,31,103,0x1dbad62f73819a56b4a7d8a1c8a99e5c8fcd4a42f7ecef272357,42,0xdc5f711dc4370adc27707dbef6fadbe76f8dbdf6d2dad36b3dacb0acc12703bc0eaff3beaec4ab0eec39b09ac1ab05ec15ab56a60a976a5aa946a39a8b2a13a8069e7a6e04fa0ff4000,0xa6a5a16a8c0e18fbd25ca541ce1a6905d9decd95608162812409129af5a0d13f8ce5ad7dbd1cc3f49cfd38b8bd534ac557a61737b73001b3c99964268dacd40f719d9dd89f6⟩,
⟨2,3,22,4,0x333ccb42eb0f72753d919efc84c02,0x212411f23fecf385,27,93,0x8325b1975da9e506b9a1f872d3716e896c647de1c59,26,0xdc47709dc0f6fcdbef6f7c9c7143c34b015bfc6baeaa2ea62a946a50a8faa39a8b6a2ca7c69a6a6729711828000,0x92fb587a419748c8ae55bdedbde106e8ca94d41e51c623414359203f14a5b45be7fa9659f5f64abae27a0725d71c04bb351fe5e3775ea⟩,
⟨2,3,18,4,0x1225fa88261a377ffbaec3ded44ef2,0x14cda163fff1b06b,16,59,0x8f75c8764f89dfecc8d613,24,0xdc63711dc27703dbf36fbdbdf222c6bf064c0eb015bf42fa9b446ae8a9d2a5ba8e6a37a7ae9dca68c000,0x1e84239ec35a7d51e7cc395b407c470f2f04aa5a4fd53543cdbdbb9aea3b1064e6c⟩,
⟨2,3,21,4,0x22e4f669237282c9a7563e469fd8f4,0x14e5465361cddc13,31,79,0x8c985cf07260bcf77fc038cdda2613b7d6701c3b6dc293,21,0x3711dc2b702dbf36fbdbdf391c19b039c056dd8ae2aa57a95aa33a8ca9f1a72a9c6140c000,0x1d94a604288aa1d6f7e4f37e483728664d009b1d7f7ffc42ef0f196d874973987449a02d14bce260878ed6⟩,
⟨2,3,24,4,0x580b142c7fcd92e367345c2b41dba,0x1eff7183ecb37cee,17,47,0x20fa4d6800b790ffa1b2d2cb,14,0xddeb702dbf36fbdbdeb48acfab00a976a39a8d6a27a77c000,0x54efbf2bc539fefe8b72f5b48b783731302202fa07779⟩,
⟨2,3,21,4,0x1592fc90694bea93254c9add9d94ae,0x1ca13784ee23f21c,33,103,0x7de3e2669564ed078de5bf65e1542f7660c6a9e7f97fec4ed965bc,27,0x377ddc63710dc0f702dbf36fbdbdf039c0c6ff2ac9eb11ac32a8ca97ea4ba92aa3ba8e6a27a89a9c3a66e977140c000,0x315f64b654eac83e0a25438cd813ee25f5e152393fe030e0bc0683635ae50242c47be3d565f358259fcbb3f8dd56cb8409269fce26e715bb7c46614cac1⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup78 : ∀ a ∈ tests78, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests84 : List Hint := [
⟨2,5,40,6,0x95e8c4dd09ce44848e2c90aa1c29c,0x3950d4190462cab39f6df844bbc0d13,31,101,0x230b414c231e31b99ecd8a02ae07359ffda83d1ea3101cb7e,33,0x377cdc63711dc27702dc076fcdbef6f9dbe36f7dad76b2c193040c0e7031bfd6a62a986a3ea8f6a39a8dea33a81e9eda77a9c6a7029bd141c000,0x212683dc31b0c3e0de6996809296e9d4d3eb29e4d22c03639b4296275748b13578c05a51ed0c55e1588719c722ee62bfef08d505ef337b74b7c3691f99aa99e6⟩,
⟨2,3,19,4,0xc56006e2e29abd5efc6d7181b9c88,0x14ae561da0763ff8,19,59,0x31cc3a26c452c0990872dd02ba,22,0xddf7709dc0f702dbf36fbdbdf055beaafa9ae96b8aa95aa39a8cea32a83e9cda6a697ba5c0000,0x4a83c57686da2faed37cd3d081b8aec03b335fdbf15f06c92035169dcfac9e8d14⟩,
⟨2,3,25,4,0x11f2fd6558588e43c53c7cf72d06c0,0x1a773573038e4ba7,19,53,0x1d2c13785538803f5c8e6e488c2,14,0xdde7703dbf36fbdbdf6b1c0e6a56a8e6a33a8caa11a6b0000,0x28a90f0745042b4b23bce8c0dd1ddd03f3274763ce83e1a81b⟩,
⟨2,5,42,6,0x2065962cee2d4ef7b7c105affa91a,0x39e38a01d95cafe32d6d9725234ba5b,17,43,0x40957cd1718f81e8dd0f8df,21,0x3702dbf36fbdbeb6f8dbdf6b3dacb0b4c102fcea98aa60a8faa3ca8b2a13a77297f1420000,0x162a50f2b1a20e0839e60a7736e20ebebea019488d8d76e6⟩,
⟨2,3,21,4,0x1ab5a875236287515c2bf2e807f34,0x1efc8aede1362c2f,11,29,8522074791130,13,0x377cdc4770adbf36fbdbdf6b1ac1aa33a8caa1aa7b8000,0x8c7940dcf514ba1454a084adc⟩,
⟨2,3,22,4,0xd2759851a8afd80cd9fe06528856e,0x10637e68805f31d4,31,99,0x14002db0d2eda71ef5605a7cb59885db7acfcb26121accc0a5,24,0xdc4370adc0f6fcdbef6f7c5bf0adc1cb06cbffeff1af36a8ba95ea53a8cea2fa89e9e4a73699c1824000,0x1694f5dbf25c05bd240b4cc923ff172babc2be29cc363a5729c3a82fb51bed9b33ccd0f71440ab328e6720cc52186a466eb376f6844847a84b⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup84 : ∀ a ∈ tests84, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests90 : List Hint := [
⟨2,3,19,4,0xe061e2f466c062a68b9fcef4c4bf0,0x10290fce687c8c4e,27,89,0x3e10e3b12f816aadb2251f1d63a613a882d11fbce14,27,0x3718dc4370adc0b6fcdbef6f7c056c39b03aaa2a982a5da946a50a8faa39a8b6a2ca7d69f1a7ae9c3a61697103fc000,0x6fee8dbef7ff521f10867a6d85bdb4b8a56963d2dcc6411e7f8f84fdbfdd35e17e0232331360e305360040c302ac478f7a6af0903b⟩,
⟨2,3,21,4,0x95ea8fa73262397435978a671b45e,0x190e8ea44d64e8c9,23,61,0x217b03bccfd2b3e087518af810673ea290,15,0x3779dc43702dbf36fbdbdf2fac46ad40b472a3da84e9bd0bec000,0x302acda75c1cf7d7b949f459a4772339ed8eb610bb8633862819564c1a17⟩,
⟨2,5,27,6,0x2632b4726d9efab94198f3d08e50de,0x45ecc7501bd8c45d7b90ed563db0d82,47,141,0x48a979560994b0e3448b0039facc06d1019cb425e060290edc4a649d808f5d8bd48d45a114dba573583e,47,0x377cdc0f702dbff6fcdbef6f9dbe36f7db0f6b6dacf6b2dac7162c006ff9bfcaff1bf42fcead3ab48acfeb3eacaab1aabdea67a966a4aa8faa39a89aa0ba7969e1a6ea9a0a66e997a61e977a5cc5f817bc000,0x186abe43d188949b683f29b17ffc50c10d09460dab4bcb978f726f11aff038a35f7e0d2ffc3c3f8cfd9955f56c7e9e8e84cf1cea77adda232aef6b1ebb99362b8fadeec8a18576f273c4479c3af9166aed829e354637ce8131e0daa187f95d881909⟩,
⟨2,5,23,5,0x16532ce664f1fa4ac377d1801c8e8e,0x3f083a14787b6a1ef15aa90e7d95785,33,115,0x714f7138e699527fffcd891c747ade6702c969ace348034fdaa982,44,0xdde3711dc4370fdc2b703dbf36f9dbe36f7db2f6b3dacb6b1cb5f126c223064c102fcebf36d3cb4ead35b45acc9b222b8aadf6b61aa52a8aa9c2a3ea866a15a7729baa652983a5c0a0e0c04000,0x4f3c81b2b7ce5bc7dae667d9fb8e834b42889b112f6ce7f2ab06924bd351b93c2e7f799f05256d424109b7ce37d47d865a90745089facb6d567408e31076af3ce82be889648bd60bdb03429086c0⟩,
⟨2,3,22,4,0x1b1cb3434f2cbfcded853d1769530e,0x1a60bfeb70a15756,27,79,0x77d47cfce0253c2ede0ac973c47177c8b71bbb91d6,24,0xdc2b709dc0f6fcdbef6f7c2ef064c10b039bfc6d16afdaa61a976a5ba8faa39a8de9dda71a9c013c0000,0x39eb9e48dff6262d979190e9212952e3cbe5a6506c89584abadf89ec73b363e4a9323081ef583134ebc0c6a1630⟩,
⟨2,3,18,4,0x25e9c041d7db6d7e3ade8b2621cb1c,0xdd2a9badc0af2ca,18,57,0x1f9cdaac8ec6b36fd9489d,19,0x3717dc0f702dbef6f7c6c3039bf46fcdbeaac4ab0eec17b056a2da83a9e7a5ec000,0x2fc177be327da470ca325c886fd66ba53f090e8b6caa173e626ed167d7a50⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup90 : ∀ a ∈ tests90, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests96 : List Hint := [
⟨2,3,22,4,0x432a5f80361a706210945b952b968,0x21242ed78f200a71,25,89,0xb86b2ec888f0d2a24a94e77eb8dce10873d43eb,23,0x3717dc4370adc0f6fcdbef6f7c34701dbfc6a61a95ea4fa8f6a3ca8cea2ba71e9a0a6569721824000,0x4357c314360f926c9a634042d63be45e0349c7c29b2d600a4faeee70d8bf285efea7c8826f39c9eec6bf233aa49408fd84bb3⟩,
⟨2,3,22,4,0x1170e263b1a411f07caf00ba9d2bc6,0x185b2e385cfa926d,19,59,0x941303b005d2f5fce46a6820cc2e,19,0x370adc0f6fcdbef6f7c6c705dc002fcdb232c1aaf26a51a942a2da8b29a2182c000,0x7cdbaed69afc225bfad26f8ff201ac7c4b6a4b5771686daa27f7ef1faeaf7⟩,
⟨2,3,18,4,0x95ea8f76468161a1dcc5560894e4a,0x1496ffd17e537996,11,31,31461218,13,0x3718dc436fcdbef6f7bfc6fcda98aa60a8faa3ca6a4000,0x4098e24dd035ed87754a41ec70b9a⟩,
⟨2,3,21,4,0xc54520d71cec5849752e5f1678a92,0x14ad18433936f0f8,31,97,0xc3b1f78f7b992a373829a40911826b503811f0a91401f7ec7fb,28,0xdde3718dc47703dc0b6fcdbef6f7c227049c056fcdb12ec4ab09ab97ab8aaa8a96aa50a8e6a36a82e9c3a70699fa5ec000,0x38e202315642e743d2d3ddb5bd23d2529843fb03f69b3b7dee24081141c418a9691091627f36fe0443d56b45d9bcf2ef16c332b7f9bd9ce656bfc⟩,
⟨2,3,19,4,0x33c178f857cd64837d58597c8956a,0x12214ad20fe84f60,23,61,0x3067c60dfd9a3deb5641d7e41756ed48,24,0xdc63709dc0f702dbf36fbdbdf0b4c2b3088c056fa9b3bac3eb0e6c15abdea51a8faa3ca8b6a01a774000,0x416f5fbae6ff8cfa183ebc5c3e10619f6bb2139d626c46393c97f0af6b22f69a5725⟩,
⟨2,3,18,4,0x52662c135221c3733e4239f1b5e90,0x2109dd1cbb1b5a48,15,53,0x24888cf1c21485785fb20,20,0xdc5f711dc2b6fcdbef6f7c35f09dc192ff1bee6c51b0fac39b06aa69a9a2a4fa5f0000,0x179cba04ea9118dad2ee6f3258f53a47920b26ab292b4cd53b85e97faf⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup96 : ∀ a ∈ tests96, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests102 : List Hint := [
⟨2,3,23,4,0xc545218abc1aa6342bc34a04ab1f2,0xe0545e442346fe0,47,151,0x240b63c658efbb311beb4ae596ab6f32a309d1df4ec63de0bee6166a0618c8dc4fe22ade937878b4e784,26,0xdc47709dc0b6fcdbef6f7c1b3064bf36d3cb4ead11af4aba6aae2a5da8faa37a8029efa78e9b8a6529702bf8000,0x2a9927cd055349cd0b1e5c9bb9d09d6786486f3a71710f287be3c1a359aa7625585cc0801e6a0724dc032028c9d4784dd6f4f2d1f57a1f3a528860937467d689d532f2811395d38effb23a5a0a546d5afa29dfb127b95fa72c⟩,
⟨2,5,22,5,0x350998ca8c344c1d52bce2962a312,0x44caa9b797cea9d3dd14f9d175f8c44,8,33,15511865193,19,0x377edc63709dc0f702dbf36b3dac7040c0e6fd1b12ec26aafaa9aa77e99fa5ec000,0xc1bbd660f973a77bb52e5320e4c76dde6a2⟩,
⟨2,5,23,5,0x250a12b577f450d561212c3f61c53a,0x3f083a14787b6a1f16eba8c264a270c,17,57,0x7e50080ef0786827a2b340be,30,0xdde3709dc0f702dbf36fbdbe76f7db2f6c2dacf6b2dac72d7c25efffbfcad3cb45ab7dad9ab61aa52a70a786994a60e981a5c0000,0x531436f639d61336449234587bc88b41f7b015085dc995d8ea43e0a5b8731807c481c3⟩,
⟨2,5,43,6,0x1a9bf06914393fd7c688ecd13a87fa,0x3348b51decd6aef69515a2ae6db10e2,21,67,0x127394d2803baa221c2b81aa84790,25,0x3709dc0f702dbef6f8dbdf6d9daf76b9dacf6b1c192a8ba976a5aa946a50a8e6a2da84aa08a6f69a6a670000,0x4f640fee8cccc10be05f10797ac4c8f2e0c856a80123014d49840fe90ac50ef100b8b6fe969b1⟩,
⟨2,3,21,4,0x95ea8f76468161a1dcc54230aadae,0x12a2e88e2e71a916,9,41,23964394651771,12,0xdde76fcdbef6f7dac6a50a8e6a2da7869caa5e0000,0xc7f7604934eca5fa3cf951253e1790c64⟩,
⟨2,5,43,6,0x1a249786c4fe235b8a68f477d1e748,0x3348b7264243493d4c901b5d1c3b67c,29,83,0xc20cfb1c4b9933cd4441f868fb9057486d762c59e4d984,32,0xdc43703dc0b701dc036fcdbef6f9dbdf6bddad76b3dacb0afc05f015bfc6aaea986a5da96ea57a95aa37a8cea32a85e9eba7369b8a6a4000,0x7ae7feb9deeb8bf1c81d1b341f31d0013cdf7e1bfdc305c13bcbff0619dd7715d034007cace9d190c5be558df7f443e5e1a182f9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup102 : ∀ a ∈ tests102, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests108 : List Hint := [
⟨2,3,21,4,0x9590e968a02098329cf00843adada,0x14c3ac192f925249,15,47,0x12e5e6813d9da777c54,15,0x3718dc27703dbf36fbdbdefa9aa2ea62a982a3ea8f2a2ca7d8000,0x421dfd7cac89089c3873fed142f7e111b44b5bedcc9fcb⟩,
⟨2,5,27,6,0x2292b54cc8f4b88dc4308f8ec5a020,0x399db189ad064138838ecbb1281cbd0,43,149,0x2e2c0162b4d11fdd4d7407ee9beab1978ab088e4a8cfbda89bd8928b49b121772ec5fbd62e1b8,53,0x3717dc2b703dc0b6ffdbf36fbdbe76f8dbdf6d9daf36b3dacb6b1ca57103c3d70d3c227043c056ff4bfc6fcdbeaac39b056b85ab4eabcaabaa68a99ea5da942a36a8b6a2ca7d69f3a7769c1a6e69aba676995a60e973a5c43ff0bfc000,0x12fdbe8ad33c0c29083adb02297faf19eb766d66cd22ca0f838e7e8c1bcbf03d036834abf2a410404f676bec4dd59e0c520af11a81221046ea06af10aa7a30e8c1755b65dd6379c71527493a14bba2c3c1be03e5b06e69cee603b9f3df3d96f723a56da9e21c729884aa1b⟩,
⟨2,3,23,4,0x9381c3c9b800f41e0deec333d52f6,0x14ff763d93b699d6,31,95,0x223896dbca6c4292fe321e9fbdc0e999a5219399d572a864d0,24,0xdc4370adc0f702dbf36fbdbdf088c0e7015bf3abf6aebaa68a95ea56a8faa33a8ca9bda6669701828000,0x9c50d2c533902bdd87967a2f6728fba0c028a51a44912b9164a5250e1328b69e9ebd81637286d5ecd125817e32befb0f02d26c26de3a9⟩,
⟨2,3,20,4,0x9b9a7d4c21fce39c30cb5dc2efdb4,0x12a51c05a2627004,19,41,0x8dfb06b93f2c2252b5a2eef,15,0x3710dbf36fbdbdf1dbc1aefe2a976a5ba95aa39a8dea33a6fc000,0xe444f95d17bb2d91a47519c0fe02fb8fe97599bb⟩,
⟨2,3,21,4,0x39aa7d1b018b79acca5bfcc739067c,0x14e1b81c2d309da4,19,61,0x1fe817a03159b814ae0346904,20,0xdc63717dc4770adc0b6fcdbef6f7bfc6c3eb06ac02a95aa54a93ea32a8c2a08a78c000,0x7ef313342e94f9b5b8f7650dc1d08a17392500fac4ccf47705a36d218ccf3ef120⟩,
⟨2,3,24,4,0x431bc2c8ea827e0be0aa27d9f4c22,0x1257d3d4e51140a2,9,27,4613532488660,9,0x377cdc0b6fcdbdeb00a946a3ca8b0000,0x1b172eab1740895cb4618d⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup108 : ∀ a ∈ tests108, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests114 : List Hint := [
⟨2,5,37,6,0x23a5286e477ad72237aad9a5b71772,0x4b18a8f9c8233936d5cba9e34843114,31,107,0x4eaa9198b073832ecdb78ac18f31d9b80c36ddc9f20071d1caf,43,0x3710dc2b709dc0f702dc076fcdbeb6f9dbe36f7db076b4dacb6b1c3ef09dc19305dc0e6fcdbee2c8db056bf1ab8aaafaa7ea8ca95ea4fa8cea2da8aea0ca7869dea6ea9b8a5fe977a5c8000,0xf04f3fdb94726f3c16dcf434d55a4499eba17348414b8e634783fd3395d1a2db4a315cd268949ca33f5897f6d7ff5764e637af8994732306d74fb67d4579cffce663b2cfbab7d3678⟩,
⟨2,5,33,6,0x961cc4a585812d4fa779eea22f0d4,0x39e38a01d95cafe34fba54174f4c5c0,17,51,0x6ca0aa48996c813745eb001,21,0x377cdc2b702dbef6fadbe36f7dacf6b2bf3aa62a982a5da946a3ea8f2a2ca84e9dc1420000,0x7132802a65c541fb54fe00670ef3b3c90bd699317fddf6fc4834d16c⟩,
⟨2,5,30,6,0xe8c5e94b18f1ac938ab56e2e40690,0x45a6c40eea0397757896d3548072b63,43,131,0x2e74f29f5b1f84e7c999977d38c6e91e8c93eb8c70499ba0f1afc9ce4e1fb0428dd268d57f,49,0x377bdc63711dc4370adc1f703dc0b6fcdbef6f9dbe36f7daef6b6dacf6b2dac706cc197064c177039c056ff1bf3efcdb3b6bc7aeb6ae2ab4ead2aa32a7fa98aa60a942a3ca8e6a2ca77e9cba62060b18285f60bec000,0x199ce47ff00569c3425578761f004664846d11128203bbd9c1d6da3616dc331d2e91057fbaf2e98de38bbef28590ad287d277c65b75b15b7a95be21646f5497ec0e27ca7cc0c49bbcf617f8c8f6cf8692835a6e9e16927c886a62ccd⟩,
⟨2,3,21,4,0x39aa601f89b05940aa44ec6d2320cc,0x1ee5114d9d7a1bb6,31,97,0xa2b53f46bf6b74461d6589d21fa8d197538583d7af9b4a4c0c,25,0x3711dc43703dbf36fbdbdf192c587039ad22b3eab12aa6aa36a5ba966a56a94ea37a8d69efa7aa9a517ac000,0x45628577b34da73889f8c6eed04159caa4a2ec0627befda1f39f65d6dcb2807ea56527ac2101151940afffd9f32a54b09bb6459ed669850f1⟩,
⟨2,3,22,4,0x6032259642cf68d46d6440b5cc964,0x234b77cd5dd6608e,15,41,0x435254c8d7586617232,19,0x3710dc2b703dbf36fbdbdf151c1af03bad3aa5da92ea4aa89ea26a8269f1a734000,0xb7d93284d644e7a0b724a8ddcb8c8e0b3dc4e328907⟩,
⟨2,3,19,4,0x1fdb85f33e9b7067e6ab425d45650,0x21089e924808ff4a,9,41,199521332934,13,0x3709dbf36fbdbdf088bf36a5da96ea3ea8de9d1a650000,0x416ef134441ebb09c49391e545a9f896434163⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup114 : ∀ a ∈ tests114, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests120 : List Hint := [
⟨2,3,22,4,0x1acec376fd7419edf091e6102f12c,0x1ee278b37ab7af7c,31,115,0xce620f19bc2e75ca5cee2966b75715ed2303e16cf27fcff63426,27,0x3711dc27703dc0b6fcdbef6f7cb5f047c0af016bf36c98a986a5da96ea57a95aa3da8e6a33a8ca9eda7869c7a6e0000,0x5ea9cd3b3afd4a7aae638607bbe510ea5dfe6644ed6bd9939c84e288a683ae985d1811cb0eecdd9bf8beb4f3c5a683a6a3ec818a26500d3f2c0c33c8fdc07b1b017161dff⟩,
⟨2,3,21,4,0x1a256052d0de8625933794235d02e2,0x1b325935b659f678,31,89,0xefbac19df7889ff0fc8a6e2043340f9e9675d7d5174d9ef5b,23,0x3710dc2b703dc0b6fcdbdf11ac17b05dbeaaac3aa82a62a966a3ea8eea35a6ae9a3a66697c181c000,0x2d4c78abd19a186dae2336ae6c793793e419d57839234950ed11191991dee38f1bcbad340e59952a307fa95166de2b3a94ffa⟩,
⟨2,3,20,4,0x33c389e7e46fb1f194e32045fd9a2,0x1d05cbd331104ad7,19,67,0xe20c3a773ec9ae2ce9bbcd1997d9,24,0xdc4770adc0f6fcdbef6f7c2cf05dc05ec15aa2ea51a93ea33a8aea02a8029e1a77a9dca71e9961010000,0x7374a5d7af24ace19f4f1b719a5978a65eef7396efcbf336e973c87b59100cf94fdbb91da3612⟩,
⟨2,5,39,6,0x255191c9ea666667d74cb0251e38a0,0x39e00799bfb760bce9cb959e9b12fe3,41,139,0x32fcbbd5af57f1887dd6b303466ad8efae52c7a6a2c966d5de3a7e78ecd553778c4dba,40,0xdc47709dc23703dc0b6fbdbe76f8dbdf6c3dacf6b2dac70d0c10302abfcafd0bf36facbeaefa9ad3ab48acfeb3eacaab24a976a39a89aa15a8469c6a68299ba5f2977a5d4000,0xba016b56f15e0369f58085caba1bff8c6bd78089a55559b27be77bf986b3f7feb2dc0527c1a150ef77a9934aca533457519221512840445fae99f1f309093c4bcae493f314dbb9de5677fb8ecd2d4ccdaf3e80617a1906d9158f770ab⟩,
⟨2,5,41,6,0x615fa210b47b8d62785fe5be1a582,0x4b6230c1d4c39088a650433308b7d03,31,105,0xc37df11faaa30df66c68f9a75fd92bbc2c2c9e230ca7ec3520e,43,0x377cdc47710dc2b709dc076fcdbef6f8dbdf6bddaeb6b4dacf6b2dac704ec056ff1bf3ec64ad5ab4cad02b32abdaa61a97ea4ba926a3da8eea25a866a03a8069f1a7be9d1a72a9ab1804000,0x260c908ed9b4d15b36d3a18ed7de5033324584d5cf29e1ffdeace0277844d03ff4bc902eb9f3a93da877fecc24c6c2795d7f60d2a1bbd4eba7ce947b71c4309b42bc28ce2b2cedd⟩,
⟨2,3,21,4,0x9590e98b9061e312a55ecdfdfb99e,0x14c8a382cc7a4c6a,23,89,0x5a711f1ceac01159980bc5697c923a9bd3dc,17,0x377cdc43709dc0f6fcdbef6f7c49b064b462ad2a98aa61a8faa3da6ec000,0x249c931c890277ac27fb3887d808070869460d5019aeda5d8bc88856e0f3b375b36f7a8082b505a4cc370e5e09⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup120 : ∀ a ∈ tests120, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests126 : List Hint := [
⟨2,3,23,4,0x92de9a59eed51812306d21d4ebe66,0xe8d76c4b93ff6ac,22,71,0x809d626d2342bad6e5fcddfb6c733a0,15,0x3710dc2b703dbf36f7bfc6b85a976a5ba95aa39a8ca9eba71c000,0x16da40f772adceca39513ec4a44c70d71f8578c1343de6a893b37a5b9713654b116e6⟩,
⟨2,5,42,6,0x96b195ac620409e46180e71141d5e,0x39e38fe5dfff1cc2dcc43e0cf680247,25,83,0x432223963dd4b76551eb677a5717dc17f5c4fdf,31,0x3717dc47709dc0f701dc036fcdbef6fadbe76f7dadb6b3dacb151c19b015becab06a95ea56a8e6a37a8cea32a80a9f4a6e2977140c000,0x5da9d76b1d989036c81bb7268e2b6bba75f3293f597fdafb7f6a1153f1803db186e13a0ff52cce9e9a5621ea7918cd4c073e622⟩,
⟨2,5,34,6,0x1bd867f9327039d8f7420d1493aea,0x3950d6202d2015793c4885f75837e47,35,111,0x8978035041038ac406a5325b65012db3eac3ba6db35f721e860b5abe545,32,0xdc63710dc2b709dc1f703dc0b701dbef6f9dbe36f7daeb6b2c11f018c05ac2daf36a57a952a33a8c2a2da8aea1aa7429c9a7069810bec000,0x70fd8496ca32aa63316bab74a7bb68e4ac2968ae70003e6c08418ab7000a29c07d80bf8c00b02c648000000a33dafb4340200281cd33a62b4452ed6e529bdcd8ce307c1da7c⟩,
⟨2,3,22,4,0xda5be4d2433e02c3afe0b105c495e,0x105ff031417d1c6a,41,137,0xae35bcfc34636565ae9c3e64448635796a6c20b81af644fb4fe2c8c8f64d8881db21c1,23,0x3711dc2b709dbf36fbdbdf343bea6a8aa95ea56a8f6a39a8cea32a7c69e4a72e9b8a6529701824000,0xa3d11577f5ab605d2c810b65141a513fd4dd10cd0116823f090cdc7e7c87e022b31d97cbf2048dcbdd8abaf359fd00c2da3ec8ea3b37699fdf49b6dfb837c9dedc4cd5d95f5d783dbb58475f360⟩,
⟨2,3,21,4,0x6092f735fd0e200772d66012e8bcc,0x21254e6c70b29541,41,121,0x5d9921b9a099309ee19ce2bb0b3b273c002f83b71419fd5ad2f20ebb0d4d8bd9cac77ec,23,0x377edc47710dc27702dbef6f7ad3ab1aac3aaaea99aa5da966a4aa8eea39a8d6a27a80e9c4a6ec000,0x76bb650acc0af909fd3d5b6d23081578aba0a7209f17857651c4272b0ae7bdcd098faa7f84c7c75539d64074586f5c3fd61543b3a434a7f0b1da79fa814499976c7fc3fcd⟩,
⟨2,3,23,4,0x5563869f654c11927b98750e020b0,0x1f35d94301641b60,8,33,7753559121,13,0x3710dbef6f7dac7145c22702ba8e6a36a7729c1a654000,0x403db3c0e2920c9f6bf00bbbabb987⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup126 : ∀ a ∈ tests126, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests132 : List Hint := [
⟨2,3,22,4,0x39fcbc92f7c23250185f42fa3fea58,0x212540a9e971a7c7,19,67,0x108314b1dfd0b96536d97d78358e1,20,0xddf3711dc2b702dbf36fbdbdf0acc05aff1ad06a5aa92aa48a89aa24a77a9c0181c000,0x1963322762bea97f6cf2cbf3d7812e433e164f60d29922da320507e41f08e2c18c3457709⟩,
⟨2,5,36,6,0x131dfca8b862a5899116098830c61c,0x3302ae0245842dcf670070112760f7a,41,135,0x780059a58bb7bf8f8ce4ff91cc10ea460fcf0182dd102d14c76dce8a394c8dbaed,41,0x3711dc4370adc27702dbf36fbdbeb6f9dbe36f7daeb6b4dacf6b1c3df088c08f016bfc6fe2bf3ab66aa52a70a97ea57a94ea4ba8eea33a8be9dfa73e9b9a672997a65697ba5c4000,0x4b6cf3a682fa1a9e5d2dc1fa1ad73241850152152484d3ca74efbd89b56263f92cbf654a54b7fbf8e7eab77fa22a3fb25d7ae04daa8e8cd79ed822ad0bbaae70831c67654c2a207f26ef1a1bba1a53d95a3ed4cdb4e6b813b6d1b⟩,
⟨2,3,22,4,0x19ffd84b59a601e5030413c7484a0a,0x1412a79034dfe986,19,67,0x941be6d12faa717fc43e08895d,20,0xddeb70adc0b6fcdbdeff4b10ac1eb06ac03aac2a4fa8c2a15a84aa09a70699b1018000,0x23b3a5bde7fe742d42318e83bb8c07856f046e93d1c79237035643ac164316691b12dcbe8⟩,
⟨2,5,25,5,0x203195fa928de987d36f5a131f1b2,0x45eccb7acba6beaec114aa3c26d2428,13,47,0x32f234a37931782f44,21,0x3718dc27707dc0f6fcdbef6fadbdf6badacf6b2c0aaff9bfd6a61a8faa3da84e9dda700000,0x39ae318d269577509df7877ca73512ffdb63bb651aba80fe3f35⟩,
⟨2,3,23,4,0x95ea8fa73262397435978416c52b8,0x14c7741b17180267,10,37,45721250232232,11,0x3709dbef6f7dac72fab472b7eaae29eaa6f4000,0xbbbd375f3a32f27e8477628fbeefd0c8⟩,
⟨2,3,21,4,0x263297ad34fccab7684b938b8f97f0,0x14b0d332af9f6989,31,103,0xa94dfe0eced169f42d4cf368a9abf10bddb78b2818778246657,28,0xdc4770adc0b6fcdbef6f7c3d30d9c0e7001b582c41b0fac1aac4aa5da96aa36a8069eaa7269b9a656994a5e29710fdc000,0x74b2294cfb2d7a9ea8c98dd761cb5c871dda26a6e6d7ade29b7ca2cf3a7105168d8d9e1749425be82896abca05c03735b11a51b5b231300ce5f1de6309ba⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup132 : ∀ a ∈ tests132, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests138 : List Hint := [
⟨2,3,20,4,0x1dfe950d515e9569f1f459cd88cc2,0x1edc3e6103a6c5f0,19,73,0x16b6b543a9b988e28f4c8aa9a2513e,17,0x3711dc43703dbf36fbdbdf127c05aa61a976a56a8faa3da8e6a37a80c000,0x397784f281b75a5aa524a6c93a8ebd615542a6ae03702d4b27549f8a5440a60bc4de79a1cf4⟩,
⟨2,3,18,4,0x5774ba5dd90439f5b300095b8859c,0x1251c938b77f8e27,11,33,4780641266601024,14,0xdc5f70adbf36fbdbdf066bfd2bd2a986a5fa95ea3da8ec000,0xcd4b55327becdea5ded3f2c9b7a57a6⟩,
⟨2,3,20,4,0x3a36003c895415fb0048c758a2cc38,0x234b78864c9e1083,23,65,0x17f9fa325f4a54b48b8b437de2c75f59b78,24,0xdc63717dc43703dbf36fbdbdf1b6c59f015bf72fa9ad3ab2aac76a5aa966a4da7ae9c4a7029a5a68c000,0x30ba72ec4c3db4a01af0b581ecf4654110d0c196ed6126c15cb7c3beef2a0aba60047dd73e9⟩,
⟨2,5,23,5,0x203195fa928de988185de29b9745c,0x3fe82cc59022f376965a9e15fe33a6a,9,35,22787508341885,21,0x3710dc0f701dbf36fadad36b2cb5f02abfd6d18ac02a57a8faa3da8cea0ea7a29e3a6e8000,0x1cffc7bdcdf557c22bf549fb90a2f4675a85943⟩,
⟨2,3,21,4,0x1a81f0cfb63a4555643f910a8a2e4a,0x14e1b76c028f2afa,23,73,0x4b0a224b3544e85fe2a43a376a5e6e410ff,24,0xdc2b703dc0b6fcdbef6f7c193039bfc6c41b03aa62a982a5da946a50a8faa3ca8e6a2ca70699b1820000,0x47bb55cbed23d991698a6bda44df5e7810fa132e05743f958e6ab5c75495d283ec8c3483268448515fe8⟩,
⟨2,3,20,4,0x906cd751e58f945c94ed2ced19bb8,0x14984c1e8d23c85b,13,47,0x84f3eac0857aaf8b1,15,0x377ddc2b709dbef6f7c23f03cac32a62a96ea3ea8dea19a78c000,0x8b4713a9f02c8fd8b3c15d47b1aad43f6eace3544d575f⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup138 : ∀ a ∈ tests138, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests144 : List Hint := [
⟨2,3,18,4,0xcf92a6bbdbaa9f7542650874de05a,0x190e8e92a64fad00,9,31,5971497005274,14,0xdc5f710dc276fcdbdf391cbeaff5b44abf1a9769cba6f4000,0x32de6c9022c69cf6430b639eaee45⟩,
⟨2,5,38,6,0x22cea88cafbab523abd9c174544fa,0x3302d8b292f6e6f7a72ac98f59dd03f,31,97,0x89a5bcc90fef38ff7b09a6a6404cd16de04953a5cbab69bd7e,45,0x377ddc5f711dc3f709dc1f703dc0b6fcdbef6fadbdf6c4dae76b4dacf6b2dac708fc1af066bf3ad7eacfab24ac22ab8aac2aaea9d2a70a97ea57a94ea3ba8cea2fa7d69e4a68e99f0fe82f607e8000,0x11c94ee0f7fb544f6e1e098b7879e64418926ff03c8f9b72ad93c8fa7d4eda33601e9fc4c8abef9a4e9d672ad8f21c4799df867eb067cc2f183326b09f628bfe5c78e4⟩,
⟨2,3,21,4,0x40394eac87e7a859f4ecd5093fd76,0x21242e276ec36139,23,83,0xdbdbb96d07785f7e3db2f6076a87981cf,23,0x3717dc43703dc0b6fcdbef6f7c3d30acc056b4eaa0aa60a97ea51a8f2a3ba862a09a71a9b81820000,0x7f88b239996c3977eb821ddc5a37c2f890df28a1bd10d972eebeb539ae3111001056ed73efb5ecac3dbfb83bc90d60⟩,
⟨2,3,19,4,0x203196088e38f7090066d3ab27cda,0x1ae38750979ffe91,19,61,0x23b3b141f19d2686232b8d3acf6b,24,0xdc47709dc0f6fcdbef6f7c243088c193031c056fcfb44abf1ae2aa62a8faa3da8169e1a6f69750ff4000,0xa126fadf12e6a7340718559ef0a44d9726816498fda56b7aecf67c7f0aec8db7dd963d⟩,
⟨2,3,21,4,0x14e40e4b83f138b1d16339a2a777e4,0x1aae41e6dbb33faa,15,53,0x165eb6b7cd3d4273942f,16,0xdc5f703dc0b6fcdbef6f7c102fa9b4ead16aa2aa32a772994a5c0000,0xaa0e000aa1dcaa6afa0cdca13e7aaaa90000b00b5a02000800a40⟩,
⟨2,3,23,4,0xe8c9b716b231c077e4011dee4d37e,0x124f1dcd80f3c7a8,11,31,371970602005231,13,0x36fcdbdf6b1c0e6ff1b0e6c15ade2a51a8f2a2ba6fc000,0x518ba17920e67879839250f321b4⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup144 : ∀ a ∈ tests144, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests150 : List Hint := [
⟨2,3,19,4,0x95ea8fa8370cca69469cf746274b6,0x14984c1e8d25edcd,23,79,0xd6a28563fdf3e1e2a22dffd89ef67fd3db9,23,0x3717dc43709dc0b6fcdbef6f7c49ac39b00aa8ba98aa5da96aa51a8e6a36a8b6a13a8229eea728000,0x141cd8fd93193b5e753afbfcb768f00af1c82d925394b84abaef7d853557d023691896de0c856b4a868b2ba53⟩,
⟨2,3,20,4,0xd92eaae8e873e2854cc54c2e54346,0x19121cc9e52b5de4,18,53,0x1138c3ff90f4737a12284761a,16,0xdbf36fbdbdf240c74f02abfc6a5da96aa39a8daa09a7869ca182c000,0x10ef000d0020030a0c0960ebd0df0dee08ded0d048d07d5ddddd0⟩,
⟨2,3,21,4,0x1ad619a5451cc8d3cb0121990629fe,0x190ebfa94f2f4537,23,83,0x6094d2e18c88eca640c2ec46fb20001ad5eb,21,0x3718dc5f709dc0f702dbef6f7c25b015bfc6fd1b2beb4eacfab2aac6aa0ea7129b8a5f0000,0xec85bc5ce45463b030a888c1da9f6c2d51b9f244d3202e9e77f021789ff380a13d973e638282da08351cc33a8aa⟩,
⟨2,5,17,5,0x1cee6f6c2639106420a80ce0dedf5e,0x4517b37de375e4bc8188b37f4a683df,13,53,0x80f5182ad4da4860c,28,0xdc47709dc23701dbf36fbdbeb6f7dadb6b2dac72d7c7871afc547143c426fcdb4ead18afdab66ac02a8aa98aa57a8f4000,0x5a4536a9d46edffd286a713486be86896e7a063c5d3e85d4905bdc47e238a8f6⟩,
⟨2,5,35,6,0x3f6ca3a067484a68afbc75405d040,0x394d7abac183fde83e434a57d6e2930,9,31,854676203575,0,0,0x36b1a726fcea8caa08dc5f6fba6bb6f9b448000dc0b717dc036b2dc036b9bfc400000001ffdc08000dbf2a3300036f7dbe2a61dbf29ae⟩,
⟨2,3,23,4,0x263b2a47d99dc3076fa72b5bc4bb0,0x234a2978c6afc25e,23,79,0x5b2953553f6fb5a802ccbd27a7d41710f3,24,0xdc63717dc43702dbf36fbdbdf0f6c34b089c1cafcdaac6a94a976a59a92aa39a8d6a27a856a07182c000,0x1210810ae66ca3e030d9e20a8249febbe5d059e67ee11c29fdc09eaff7a289a047f2d0bed651d5a602ae0851⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup150 : ∀ a ∈ tests150, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests156 : List Hint := [
⟨2,3,23,4,0x1eb0b4cda9df0ae19924636f22ad90,0x148e5623a19942a6,37,121,0xd185c0649e4a5ade80006bb72b1ac8cb70ef6a22baa45a35b5b568f80bbf695,24,0xdc2b703dc0b6fcdbef6f7c13b039bf36d36b4d6d11afc6ba9ae16b61ab4aaaea99aa3ea8ca9dd0fe0000,0x55e3da753213c64430fccf03a438c3deb9d84963f3c65572e10359764a4b24ed9d0f57c0454310ad363a7947c6ef90d1a9b51d7728fcdbab26d253eed0d49460b3532b2373d⟩,
⟨2,3,21,4,0x5fd6b2fb48c0c538aee16d71cca16,0x21255e3f59053a8d,33,115,0x74a2b607a9845ce17f935c2d0b49e9c0b857e54bbcc9b7081878a812,27,0x370adc27703dc0b6fcdbef6f7c34b064c0e6b65ac6eacea976a59a92ea4aa8eea39a89ea26a7ce9dfa66e97b17c8000,0x247eab63cffd4392fc7974a8a16b791704e48f82b88cc88e41d8c38c4734cfd1a0b4b643cdc19ff0523ae9f334376d88be4c85e5f792e4f9db83b3b24a4f3b2b9e0d035b6⟩,
⟨2,3,19,4,0x116f341a38f6cde1243fb7ae2ce750,0x140cb920679ce22f,11,31,4970649055967684,14,0xdc27703dbf36f7c0c7016bf36c68a986a5da8e6a37a6b4000,0x1f585ffe221b310f3ed6ab81197bc1⟩,
⟨2,3,22,4,0x1312355990e180223c24596e2379c6,0x1ca12862306480b2,41,121,0x536f2a0bf64684562685b3795ae02aecf4f061bcf74db1d639fce38716da61784d20df,30,0xddfb778dc47710dc2b702dbf36fbdbdf391c49b064bea6d3ab4d6c5dafc6ab8a986a5da95ea56a8e6a33a8ca9f5a7ae9dda5c0000,0x25a5ea83a220b9e0c65c1136ecda586ffaf23211c9f9e87e8b872e2b73d7a708baad7cf08ce96cf13c8dde48225fe7b181dbadfad62fae04c9284824cc6d8d21d89898d555e01d0c0b677⟩,
⟨2,3,21,4,0x1174b1d9afa1d8e7340d091f28644a,0x192c815e9135f5dc,41,115,0x3896cb33a343f0133e3d4de751ad82abe78598e6c1b1a364c84a45506edb8eb524906,23,0x3711dc4370adbf36fbdbdf2d7b462cf7ac02ac2a986a5da95ea56a8f6a32a7ae9dca5e060b1828000,0xe4be2acba97afddaf964b2ea0f3a1e62f37dcb21a56667623fde3851edced13ee931a45b813e142c50c60650fdf679753d279c3bb6badd86fa446497bfbffb8cd8⟩,
⟨2,3,19,4,0x33c3446a46d8d5fb847d5b26fee78,0x1cd3e4fbf2d42bee,11,31,880405736923,15,0x3711dc43703dbf36fbdbdeb85ac52a81a976a57a8faa3da804000,0x1bcbd7b70b20921f594dd05683c0c21⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup156 : ∀ a ∈ tests156, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests162 : List Hint := [
⟨2,3,21,4,0x960ea9e2123b5d43ffcb6f00c88bc,0x1912114c9fd25784,23,73,0x6cc22322b903eb0bec653ff9567ddbbdc23,20,0xdc2b703dc0b6fcdbef6f7c1b3064c177018abb6ae8ab12a60a946a4fa8f2a07a724000,0x66df88d4242fc63bd0bf4be7f7a15678a5b4f920a81f3fc4839b5b8191ddb4561603d5ab17fb8e⟩,
⟨2,3,19,4,0x5774ba5dd904398897f7494082cda,0xff4bea182be7141,13,41,0x160c03d2a4986038fd,13,0x3718dc5f6fcdbef6f7c98f088bfd2a61a982a3da8f0000,0x876e657bc08e415464ad095ba08fe36206905d⟩,
⟨2,5,30,6,0x52a4ab822f4a18788b105b4d3aad2,0x399db189ad064138a297466e7fc1b74,39,137,0x10b9a11e41dc0223796c57697084e2bf4c2c426ae5d6c6afbfa73a615e0d7ddfa6ec1,41,0x377eddef710dc2b709dc23703dc0b6fcdbeb6f9dbe36f7daf36b4dacf6b2dac70b3c223064c0aad41b4f2d35b462d11ae16ad2aa52a8aa9a6a33a77a9dda6e29a3a67e994a5c0000,0x9a74f16ddcf874d9070054cfb2b1de7835cb3c41f397b7288f768cb39d88b4affaf84d1b53ae64704f84e45681f7c289e55d2bd8ed4e8c7a0d8bc6a9a190ebdbf246b7f4c01fe3eb3c9667342b06bc5d173f2d329fb6d410f641e6⟩,
⟨2,5,34,6,0x918f8d13b1696f9f0d7b4ab3b1720,0x3950d6202d2015795e9542e984389ac,33,107,0x11633e76f82d1d90460fb6668ac7ac53b2f2cae9c22c0bacc4ae072c,34,0xdc4370adc0f702dbf36fbdbe76f8dbdf6d9dad76b2c88f065c11f018c05afceaf36ad4aa82a7ca986a57a952a51a8f2a33a8c2a2da8aea1aa704000,0x1e5c68a5132d20d5367bb77387e55ae8e2d286765807d15c08b19cc90bfc6d5773e5b19c08d22de5162d3c3824b444343e8651c9c17e0ed029bf464ff527b4c1ec98baff⟩,
⟨2,5,25,5,0x95e8c4732aa09ddcc0ba300d48d08,0x45eccb7acba6beaea06a0eaad857ad4,12,49,0x28f8d8085d555a50,20,0xdc47702dbf36fadbdf6badacf6b2c092ff9bfd6ff1a986a3ea8f6a13a7769c0a614000,0x1e2b357d8131a71aed2158e2af54235d59c67ec2039e207545⟩,
⟨2,5,23,5,0x249eb74b4deed479b59e02904dddbe,0x45a6c40eea03977554a7f50176ebded,33,111,0x30dc5c550a925e463c318461e7f35404b5b8f1094f1fd10845397890,44,0xdc47709dc1f702dbf36fbdbe76f8dbdf6d9daef6b6dacf6b2dac7295c223067c193039c0ab015bf3efcdb3b6bc7aea6b66ab4ead2a9fea7ca98aa60a942a3ca8e6a2ca72a99ca65e9791828000,0x59ea5d8c10efb412c603cb8c797e99c4287a4ab9764ba9e7280d3aa24c6bda04a24d7de3b846840b1a72133d9498923d4175a33737ad7755c7637b1cf542694f9264275511df2a84e39689a⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup162 : ∀ a ∈ tests162, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests168 : List Hint := [
⟨2,3,23,4,0x9b832e128f851daa0c68d3d12b8f4,0xe8d6852118b1256,23,69,0xa8b162a1eb585bae4a0e5b39e475c3f300,17,0x3710dc27702dbf36f7a986a5da8faa3da8e6a32a83a9eaa78e9c6a6f4000,0x21b54d6acf483390a8fbfa8ba3ca31c7d451cc1be0de05d909108ddfef9c5362083b6b4⟩,
⟨2,3,22,4,0x960ea99b4cb1f7ff8870ba522e0d6,0x18f1c4bfbd20b788,23,79,0xcd86cbf30988373e8f598566a0cbabbb9bd,19,0x3710dc0f702dbf36fbdbdf02baa6aa8ba95ea4fa8cea2ba7869dea7729c71010000,0x8acaed6f6d05c9da553ef803812d59c4cf20a96b3126fe26378698d77b61ec014c0dcd0b39649da19592⟩,
⟨2,5,37,6,0x1170ff1faada84744e77c4d61d699e,0x3ec98b2e6fa48fa38110b53d3c64021,39,121,0x604405847ab7bb718bb00d3ef3fd9dc4ad7e372ede5986a71ce07dda194bfa391,47,0x3711dc43709dc0f702dc036fcdbef6fadbe36f7db2f6b4dacf6b2c7e3065c002ff2bfc6fcfb05ec11b03ebfbaf7ebbaaeaead3aa6aa62a982a5da96aa50a8faa3ca8daa09a77a9d0a6a6995182c6080bec000,0xdd005964307991314da8417b1b7767b2d852a23ccb07ed7f801949499e144800d38167057fc8aa0f81a4312d289982eca67500078eff52c94fcbd34ac7cd0c6c66ea9e9f1edf4afc667d4fc43df94164329460fd⟩,
⟨2,3,22,4,0x9590e9938de83597ad0b00e606e08,0x12bccb1ae1a70c44,23,73,0x18367e413624985b31a44bb74b33ba380a,21,0x3718dc2b709dc0f6fcdbdf127c3470b4c0e7016aebaa62a986a5ba8faa3da8de9f51828000,0xe3df1a94d7d00aabdaedcf4479f13ce22e196507cf8d405928b07af2d80bf1a05e802a16d4407fa⟩,
⟨2,3,18,4,0x33c178e956eae8bd4fee124d8ba18,0x1d22c6c5a0eec1ec,9,33,7254180471483,18,0xdc4370adc27702dbf36fbdbdf01fc07aff1bf3ea62a986a5da8f6a391810000,0x17bca56cc88b62db3cff1c3f6065a8d439⟩,
⟨2,3,20,4,0x20336115cc461c2ec79401888488a,0x1aaf2402cdc7d8f9,23,73,0x1bc4791badd0e6c1962ec18c434037c690d1,22,0xdc5f703dc0b6fcdbef6f7c37b039c056fadbeaaa62a982a5da96aa39a8daa12a8069eea79c000,0x23224a85de6a83144678a225387a9730778cfa00ebb17fe8978c582e738e3d4427810abae6a96c2a5a⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup168 : ∀ a ∈ tests168, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests174 : List Hint := [
⟨2,5,32,6,0x22e4f669dc83be04594ebaf9d7f5ba,0x450d305e3d34da6c1cacfd94dfe5121,25,79,0x16bbe3cbc9817e5f7ad64e72cf643e50c89b5c,36,0xdc63711dc43709dc0f700dbf36fbdbe76f7db0f6bcdacb6b1c4ff0d3c05b00dbf42fb3ac9eb24ac32b04ab4ead2a98aa5fa976a3ea7ce9aba68e99b1828000,0x11bb881ba62fc9adf81b91bb33a2c6a5499d1c938a3c1c1859549aa981c92ed0e7eb1547dd63d6a71a521beaa8dfe55586577e2⟩,
⟨2,3,22,4,0x918d8429ec1d88bd5f8a4912d832e,0x12c08846c1279076,23,69,0xf0eee627860d54faab96e8f2ee6f48f55db,19,0x3718dc2b709dbf36fbdbdf039ae2ab0ca98aa5ba95ea3ea8f6a39a8caa19a744000,0x195e1ef41903b2c6cfcd44010debf9959ae939d33e75cdcd4d6ab1c094505f0f545b2c4eb7⟩,
⟨2,3,21,4,0xd1d400c0aa15cfae4e47cfe08af08,0xe20c594f339bceb,33,103,0x1e59643e1ed12df1cf738ad5efc81f0d5d141618446e3a36413d020,24,0xdc4370adc0b6fcdbef6f7c196ff1b42ab8aabb6a62a986a5da95ea56a8f6a39a79e9c7a6529701824000,0x9b902b74deb3f78c2fd868fa98df7e1eb5dc1673cd46099cdd2b4af9baa6997f76badbeacfe7a3d75ca9183d693fc6bdf9dedb97ee57b17f2165a⟩,
⟨2,3,20,4,0x20319610b5f69d4bdf41b987c7b4c,0x1ab6fcfcb2cb265e,11,33,0x82f235af28cb14,17,0x3711dc27703dbf36fbdbdf1f8c1cb015a9daa60a946a3ea8f29c0a6b0000,0x4c8beb30b3153a6082b18d30881ed85377⟩,
⟨2,3,22,4,0x52a4ed6b7b05448de0fb0a11d0bfe,0x2109c0376be7d8b8,22,79,0x25f09b18ed83e4b84e2b10eed4de34afb,20,0xdc47710dc0b6fcdbef6f7c8ff0acc192fcdaaaaa61a946a4fa8f6a2da8ae99d182c000,0x1e7147545da239d352b8e7abc423a4b23bbc0dd92bee37b1260aa5548384adbd5bcae793d4cae07c82efc6⟩,
⟨2,5,39,6,0x2ba195097f008a95080a7b7d6da2a,0x3ec98b2e6fa48fa35d21d6ea32dd2ab,46,229,0x2d913f1cbdef9d0792b85271cc9ad998a474f0cc772ba937541f37266df9fc05c99d9340f9285e896bc12533,49,0x3717dc47710dc27708dc0f702dc036fcdbef6fadbe36f7dad36b3dacb06bc197064c05aff1bf3ac11b03ec0eafeeba9aa6aa76a98aa60a976a5aa942a3ea8f2a36a8269eea77a9d0a73e9aea6a460b18205f90c04000,0x9f61a49bc629823b7168651d0bf5ea56eea63cecaf429045a22f23f4fe169ff5a44b858e9f28051edee8568b2c99e23e9112f7071cc13434e1454c6161eb55ee34038037610a4993c16d080a3ac9c7b8ed605a2b179e3ba7dbdad2465ae3605b7dd5029e621249885119b8051176982c850702beee739d0c1aaedd7157dc901458e0597db3e07e920e8323a83b1c6b1846b72fe8aa7a9b3db3ffc6d1ded4c0f90⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup174 : ∀ a ∈ tests174, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests180 : List Hint := [
⟨2,3,21,4,0x2031962ca79eb69975c3af988721a,0x2159a29772932f5c,23,83,0x7628f0f985485ce9e2d34d869436f2b71d,20,0xdc63717dc476fcdbef6f7bf36faaae16a5ba95ea56a8dea33a84aa11a6f460b1810000,0xa3e96a7ab04b53348836c073adb2c88b2fb081bc3efffc7832ea722c8e224a459e4b5d097b2ca573164af72⟩,
⟨2,3,26,4,0x20fa673ac7c6ddc428d95bfb31498,0x1ef7be234c562682,11,31,52964530770721,16,0xddef710dbf36fbdbdf151c223039a95ea3da8e6a33a8caa02a7c4000,0x50083b6cf7eb09b3bbbfb4bca2b1db0⟩,
⟨2,3,19,4,0xc545219db63be3eab305691941cce,0x215379781019a0d0,23,71,0xb244bf1db357fe6bd893ac1f6a29eab4e8b,24,0xdc63711dc4370adc0f6fcdbdf0aec23f064c0f2faabea6d3ab45aaaeaa2aa3ea83ea00a72a9b8a614000,0x34c00ae170a546401fbac9f18710831052e7b1d3c3801ee3d8fb065cd1203656a84d4bf908d87cdea⟩,
⟨2,3,20,4,0x23724803343beced8824c2f5f6f108,0x18fa77d1b4e5527b,23,83,0x160859ff24915420117dc4bad397ec51652e,22,0xdc63703dc0b6fcdbef6f7c222fd1bea6b1cab2aa8ca95ea4ba926a3da89ea25a83a99ca654000,0x1d1b751b7b1db139428ddad39ce8a97e8608ac3abd1c0efa25a5a49fabcf2f550f199d0da779f66c5b3f21f1cf793⟩,
⟨2,3,25,4,0x33f3ae42b30b7313c0022e1399cf8,0x124f5798299c563c,17,53,0x38e0bbc24178408ee9c84,15,0x377adc5f6fcdbdf01fad22b24ac6aa4aa80a9e3a69699ba658000,0x5d040a3478ad31ceb1fdf0336bcdab9ac6c7d5e599f8b21cd10⟩,
⟨2,3,23,4,0x40394ed17703fd2ae49109345bd20,0x22f43b01d1f2ebc0,19,41,0x20c5a5d8fda33c7e8abb808335,15,0x3717dc27702dbf36f7aa2ea57a946a4fa8cea2da8ae9baa5c0000,0x512483acbe2ac3ee7233286e9a0eff7fe1e3fd2⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup180 : ∀ a ∈ tests180, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests186 : List Hint := [
⟨2,5,37,6,0x152c5621457c01b667cff680d2c454,0x390777631642b6f59ff71c29facd2de,37,115,0xf40b9317e7740e8091b2076474f5cb8c656f9416b61feb2a72b3bf23e2cbfd4,40,0xdc5f711dc27702dc036fbdbeb6f9dbe36f7dad36b3dacb6b1c227067c197040c056fcdb596c15af4aa67a98aa5da946a50a8e6a2da8b2a15a6e699da66e995a6529711828000,0x285053312cb5da7346d3b52850b66f116161cff04f0e61d85a57ee16ba44e3c119ecc782af1010441a81ad96ab57951d8ec0a16c80e6195568bcbd4ccbc02ffaa4eb4029c08be6e5aee77a047⟩,
⟨2,3,22,4,0x54db42e656e1bff0f065d9f2dcae6,0x1f512ab80fb92d1e,22,79,0x4392d601333d5e6cd2b3d17531fe9ac0,24,0xdc4770adc0b6fcdbef6f7c6db0adc10f024bea6d40b4f2d3ab462ceeaea6b85ab72a70a8caa13a650000,0x183de52f491593bfa30cb0734949ee71f8a8e5739f71720f947367de007001781eabf913a9073f75580109d000⟩,
⟨2,5,21,5,0x95e8c4dd09e0b803af9b8927fbeb4,0x45a3709f045a3946c720e38c0af946f,11,37,9624196616392420,20,0xdc43702dbf36f7daeb6b2c177039c01efaab462aa6a95ea33a832a05a6e85f8141c000,0xcb3dbfc4d4c8972d9d0aca624d8b9c6ae12ce580⟩,
⟨2,3,25,4,0x306dcab59f09853fcbc41645c2a46,0x1f334e62a6d00af7,23,67,0xb2c27d83c6ad7760355489dd0b79d406e1,18,0xddef710dbf36f7dac71b6c063015b356b0ca96ea56a8e6a32a8169eba650000,0x7a5b2720fee421121a961ea41fb73f383c185ae150b1e6590b59edfb6473cefa9f754⟩,
⟨2,3,17,4,0x22e750e11be99ace0b0f7253834eb8,0x1425a1b1a6e4cbc2,11,33,0x432766434eb077,14,0xdc5f703dc0b6fcdbef6f7bfc6c15a99ea39a8b29c1a674000,0x201e4966ecb27d72c933134d75d173a5⟩,
⟨2,3,21,4,0x162a653790b22181edc6f0d306ebe0,0x124ddf3a3a3fbb01,15,47,0x37820841b3f0533edaa,17,0x370adc0f702dbdf167c193023bfd2fcdad22b40acfab24a77a99fa670000,0x6ca5c0413f87a655033a5ace9b4df4ea73359c6830bae191⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup186 : ∀ a ∈ tests186, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests192 : List Hint := [
⟨2,5,32,6,0x22fd001a879b6d13096e4e6d400ea,0x4b154f6d645e39884d7cca0d64e9108,39,139,0x895231a7cf56866bb1254cd5f275037c2e1396662f99e5d7692e0fa57803c21518a,45,0x3711dc2b709dc0f702dc036fcdbeb6f9dbe36f7db0f6c1dad36b3c9931fec3f3072c19703ac0e6ff1b06abd2af1ebc6aecea60a976a51a942a3ca8e6a36a8b2a15a7aa9caa6ea9b8a65c60b17f0000,0x6e6c61fa143ed5dcbb257e8b7a23c92fe7ac843fc6a23535289467f55c1684616f6737dc642af9436c7e9089a91b0bf2678e5e673ee9fcd82163622e73f7563f766912c3cc41e4f0521bbd3796b844e568af263cba169fda441f0ec29b0e6⟩,
⟨2,3,22,4,0x15ba384ad22abc405dfab06de2981c,0x1ca13784ee23f21c,41,123,0xd309e804d10bb2fb999633481993840eda75d5476b66f0c877db4e30bcb9965679f3de,24,0xdc43703dc0b6fcdbef6f7c1cafcdb3dab1cac4aa7ca97ea4ba926a3ba8969baa6ae99ca65e9781824000,0xc13f17afbcff92b885ec04d6ad9bf94278d2dbaa46f5518180ad3f3eb7fe2392a68ae510a905713019eb34b38f1538a261f4718ed496102d70805f3d38f8cfbc71e786551e30b⟩,
⟨2,3,20,4,0x203360fe84a16f5cc6e97a2ffa834,0x1aaf1590262dd4ed,13,41,0x4e815547b618d6620,20,0xdc63717dc0f702dbef6f7ce47031c056ff5bfc6aa6a976a5ba8e6a37a84e9cb182c000,0x8d1bf937aad97bf2eff8574cb209ab84a3022878420⟩,
⟨2,5,44,6,0x95e8c4dd77644d4858ff0ea1ad7ec,0x3950d64f503e5d666c1aa48e4d58612,23,83,0x1c9bb6a516128dac0a829698e09db2379fef0,39,0x377eddf3703dc076fcdbef6f9dbdf6d2daeb6b4dacf05dc123039c056ff1bea6d3cb4dad1cb44abcdaea6b12ab2aa62a8e6a01a7929cba71a9b8a68a97e0fdc30207fc000,0x5422b2c32ef5aca8dff882cb56300aa5b15428b03236113b4f3d838bb24d1187b802bfd22125f8482f2abf826ab5fdf02890c6a3509a40⟩,
⟨2,3,17,4,0xdda305df3b6525db5c20e78eb06ae,0x2159667ece18117c,11,43,0x39d180dddbfb4,17,0x3718dc2b703dbf36fbdbdf064c01aff1bf36faabea6d3ab45a9dca5c0000,0xbb30f886c3e3bcf32467d6026d017458f58c82185fa5⟩,
⟨2,3,22,4,0x98691d7a50a54e2ccc226452ca9d6,0x14e1a8493aa1a486,31,115,0x100eca0006f15b077a0f4742ea25994c714537e8c621cf4ee046f,18,0xdc47702dbf36fbdbdf21daf2aae8a982a57a946a4fa8f6a2da8ae9e517f0000,0x98cd9e1d4dc9beb5fce38312a723caea8a0bf2a7e49371600c63bf0e7c788eef410e3a9619fc059fd485db88149c4c0616b32353b5a61155af0489f7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup192 : ∀ a ∈ tests192, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests198 : List Hint := [
⟨2,3,22,4,0x54b5dda6b979485dd2fb45b4650d6,0x234b4bc550fb0893,23,79,0x8d788e7431910b7585c2c933f6f5e4ee8590,20,0xdc436fcdbef6f7c5870d1c0e7015bfcaa8caa2aa61a92ea49a8f6a27a8969eba670000,0x1d10cdb5e9f775d90a8f77b0b69375fbe6ff204926f09d2774e6a86afadd8d945cef25fe55705d5941c84⟩,
⟨2,5,30,6,0x95e8c4894d4a7ba3cefaa3c3d9842,0x45a36e7df629e8c1e0da472ff3a4a83,23,73,0x363d6ec03efbccab3d172212c2dd3eef3c5,29,0x3779dc4370adc1f702dbf36fbdbe76f7dadb6b3dacb6b1c40b05dab2aab1a99ea62a982a51a8faa3ca83a9e1a70060b17c8000,0x170145d7aabdc47fcd695db313dd096d83536a51683be86967fea8d48d563a3d78d586fe1f61e05ce9fbf3724⟩,
⟨2,3,22,4,0x320139556039af5c2c4acdd1bc578,0x212411f23fecf385,33,107,0x263bbcfe78012338ed82f1db12f2f7b8bee58925944dab85e55a292f,27,0x3717dc47709dc0f6fcdbef6f7c1cb06bc0eb015b732abea976a59a92ea4aa8e6a27a89aa08a7c69bfa67e99b1828000,0x1497335c5f5d33a07716ddd6ba884613d2af7dd130e93aa8b529df231fb296f0ec6407abd8bf7e63176b6a12b9e3a1667428b1b4c326e3cf5da2f9b34c52372b⟩,
⟨2,3,22,4,0x39d7996f7d41d0db4f6786790d2b4,0x12567406a733cf2e,11,41,80552315259481064,12,0xdc63709dbdf6b1cb5ad1cafc6b61a7ae9a2a5f8000,0x1d004475867bb8debb59e5960a2e0ba8225c0⟩,
⟨2,3,21,4,0x162741e46a8830da56a316e5ef08c2,0x14a98b6c3b1dc04d,23,69,0x1fa803b00f98ff94cb2a38afd3779e1faea,23,0x3718dc43709dc0b6fcdbef6f7c5bb0acc242fcdae16b48ad02b1cac6aa7ca986a49a79297b0800000,0xdb073b1480cfe9da57cfa6b9a9b3aa38c23beddba6a4a386f61888a27a905524be3fbf42ef29fd⟩,
⟨2,3,22,4,0x39e214e8d9f42e06e84811a9488680,0x212540a9e971a7c7,41,115,0x41525aefa177296bff42b3090c4a2b3efa51cfc2023730ab69119b19778866e64f096,18,0xdc2b702dbf36fbdbdeff1acd6b04aa96a4da926a48a896a24a77a98a181c000,0x87d337001633c18360533f9b55c0f268655fea121922f0ba03497f5de2844469d4851ea65aab87cacc903ae206d4e30edd7924cb0e4e9129b233755⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup198 : ∀ a ∈ tests198, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests204 : List Hint := [
⟨2,5,26,5,0x4123ed0287aa18b9deaec58ea1546,0x3348b7264243493d2d87a12cab46f39,23,87,0xb1c16ca1b2d754d559c4a982ca3ba533b3,27,0x3718dc3f709dc0b701dc036fcdbef6f7dad76b2dac7064abdaa61a976a5ba95ea56a8dea33a8caa17a7ae9cda6a4000,0x8aa32dd68e435efa7b4afb38b30032b07ef08213af922610e30ddfb943bfeb7ea33677d095c01b1c9ef41e48a1f8795e3f2f⟩,
⟨2,3,22,4,0x131d1416ffd73bf7bbb5dd1506d98c,0x1cb78f772afacf3d,23,73,0x5a637964ed882d94b0f4dd512ea9fff0d7f,21,0x3717dc47709dc0b6fcdbef6f7c7df088c093016bfc6badad86a8aa976a5ba8e6a37a8c8000,0x116b3e79760d60785873172c5a1e8c006cd203ad3737f994cee0e0d8598218d22b3d35366920a06f6⟩,
⟨2,3,25,4,0x20573dd7b180b2b2367f1b66ccb12,0x1f2d5f4b7d622e32,31,79,0xfc6680e8d104bb2bf771e69ce71b65864a7ef6be8bed3b2a,18,0xddf377adc5f6fcdbdf6b1c222d40a96ea57a95aa39a8caa11a7729cda6f4000,0x1f0387cd925439319edea2c628279b2b3eea6a9a9f19651d58212b96a96930dcc5c408bc0e7efd8882d⟩,
⟨2,5,26,5,0x20fa6733c9f1558f7436111718208,0x39e38fe5dfff1cc2ff10faff2280dac,23,71,0x131b23fb62900aa191626d94099c743bbf1e,30,0xdc63717dc47710dc0b701dc036fcdbef6fadbe76f7dadb6b3c0ab015becab06a976a57a95aa39a8dea33a8caa02a7d29e5140c000,0x2758119a84bbf889dc0f7ba79a887f2859188d632a9c195d554c5b00887c24d2b584dbc7f46b64c1cde9f4⟩,
⟨2,3,21,4,0x395a1732e89954b957bc1a9761698,0x2122e28a804cbd2c,31,73,0x3d81ca5376f2c50ef003336d5a744f051e9247ef5269f08c,22,0xdc43709dc0f6fcdbef6f7c1aeff1bf36c09abe6a66a976a5aa942a39a8da9e7a6769791820000,0x23699cb968043f2328e7b3d29d7195bc3d6f7362e396187fc5ce2f18c26e12173409b24f3c03ee2653⟩,
⟨2,3,25,4,0x98b7c497daa14479075bf2195470a,0x14c8782ad5b2d87a,16,47,0x12e85cdcad51b3bb0e,11,0x3779dc276fbdbded35b446a8aa99aa1aa78c000,0x4389e3b6c01f5218caaf2861f15be49e95f6a543f⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup204 : ∀ a ∈ tests204, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests210 : List Hint := [
⟨2,3,21,4,0xbc286b46e769cbef06f68ce5a8bba,0xe20e27a426cd3d7,23,71,0x1d039842db483edf98524b58029c182ffa2b,19,0x3711dc27702dbf36fbdbdf064c056ac9a976a57a95aa39a8cea32a84697e1824000,0x21bf77629c85f4da7335a8302ce76247eced03a72502001bb3635856cfc1d431ff186f40c63d⟩,
⟨2,5,28,6,0x2298165648f94e9cc403bb335e182a,0x399db189ad064138838ecc3e0ecd431,21,73,0x1261572cfed44b796cd7398c8f2e28b64,36,0xddfb77bdc47702dbf36fbdbeb6f9dbe36f7daf36b3dac7366cb5f088c0e7015beb6d41b4d6d18b446b85ab72ad4ab4aa56a7769bfa68e99fa67699417f8000,0x67b6187ef5e2689edddcf61bf36f05e7ebc6e3ee2f7aeb1e066f43c40ff8b50d18a076876b24cb48e8ee60e6e234⟩,
⟨2,3,20,4,0x5772abdaab35763fe880b691744ac,0x1eff0802e623f68c,11,41,31963683150214,15,0x3703dc0b6fcdbdf1dac52f016a98aa61a95aa3ea8ce9eba718000,0xfcbd645ba6ad19a9d24c549a5645fce06839a638⟩,
⟨2,3,20,4,0x3311c28151bc56417f5d27fc52de0,0x2104e5b31e4fa196,23,69,0x568028448a63ee4f01095ab65b9f9ec80f,16,0xdc63703dc0b6fcdbef6f7c156fe2b4d6d11aa32a5ba802994a5c0000,0xaaaa0a08a3ab0f20af0aaaaa07a3aaef07c1daa7baa0aaa2dac00aacaaa6a047c9c35⟩,
⟨2,5,25,5,0x1a0922f0a2f806767779cf72eda242,0x394d7abac183fde7fb4bf1d45c67477,11,37,0x1bc2cb6478bfe50,23,0x3717dc43700dbf36fbdbe76f8dae76b3dacb6b1c192fcebeaaa57a95aa33a8caa08a7269ae07fc000,0x282ebf1c1179aec3d1fea2e64dfcfb8d6e632f7618⟩,
⟨2,3,22,4,0x262e9ce0283c495db4977d8a30ede,0x1ee5114d985d47a0,31,103,0x3b079e20abd617b197028d83e59718863de830308f0dda56173a,23,0x3711dc2b703dc0b6fcdbef6f7cb5f118b262b61abaea61a976a57a95aa3ea8cea32a8169c6a5f8000,0x2c3e0dd5f5e42002aee9436ec720bf0eec1b6bfb2549d167e2261b152e85255ef20d6105e11b61ab2ba42a53afb791893faa43d6ef3af42e52ba6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup210 : ∀ a ∈ tests210, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests216 : List Hint := [
⟨2,3,22,4,0xc2a1294d2c9a0ceeafa84215f7cac,0x10638cdb27e9ccfe,41,109,0x1432d499ab88b5cc6717f068fe0f36737124f5f7aaf2c982c0a00f82cc35a57f8859e,22,0xdc47710dc27703dbf36fbdbdf2fbbea6d12a976a57a95aa39a8cea32a7aa9caa6e29701824000,0x2f3a44723c555df97bfedbeb6960205135b0938d5e75530db5ed2f98bdcd3884d0bcaaa96c15fcab43545f1cb22fba047747c26ba7c8f13e1b4266c860⟩,
⟨2,3,20,4,0x121fb4031656b9055f70f82df7b7e8,0x18fd54538a25b994,23,81,0x381387e7cbb83830627896c3b72d9e7bc823,23,0x3717dc27702dbf36fbdbdf088c176ff5bfc6fcfbf3ad35b472bf1ad86a39a8ca9eea78e9961010000,0xf58c47e384b75d84fac1d5680bb3098516c0409359b53f01e64d36dfbbc0119c7c44e895f2daf095467b04c9ea⟩,
⟨2,3,21,4,0x24de2687bcaf7c0e91416b2f2f9a96,0x14b10dad6e634f4d,33,107,0xd4794550b917605bf12022eafdb952f89b0f68c1a255e8ab62a3e1,27,0x3710dc2b703dc0b6fcdbef6f7c243015ad5ab54ad22b3eacc2b1aaa32a25a8469eea7069a6a672982a5e29711018000,0x1404be0c4cb1a960396ff839542e61d2b8ec0607004b3c65aea0ee4c7cf351f7c8a9564ea2119216340ef9c5c0a1f0d050679760260eec316b42ccb9af68890c⟩,
⟨2,3,21,4,0x11f709577e5cd8ea584a548f311eee,0x13f12a32836fa966,23,73,0xd0920fae28e7bbb8db4c3b90daf87bc8b,23,0x3711dc0f702dbf36fbdbdf089c0e6fe3bf36c3cb0e6c15abe2ad5aac2a8ca9a2a60a7a29e3a650000,0x39be420bc22c4a95ea75db914487d37f507160102f4b38083d7aa1ff93199b58ae4b328a837202c28a1⟩,
⟨2,3,22,4,0x5fda8c246133036913bc748412d7a,0x232fca99f92d3aaf,23,71,0x181ee6642e2eb06b7916a454d4171c8befd,19,0x3710dc0f702dbf36fbdbdf31ec516a51a936a4ba922a3ba8b6a27a8929e5a6fc000,0xc15f5424b1d62c968c1d825bfc9f4e08f178b04e89ccb7131b375ae35e48dd2329c8a650885⟩,
⟨2,3,20,4,0x1170e26a8d3afbbc78bb412213f018,0x14984abe424256d3,11,37,0xce1d4105effe5e,17,0x377adc2b703dc0b6fcdbef6f7c5a3039c056a62a97ea4ba8eea1aa824000,0x5d2ee3b2025eea16b5ee06147a21c2341f2c0d⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup216 : ∀ a ∈ tests216, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests222 : List Hint := [
⟨2,3,26,4,0x116f341a38f6d80d9863caacc9f95a,0x142c03b6bb1f7733,11,41,0xfc3af145a1a,12,0xdc2b6fbdbdf6b1ce46d12ae16b61aa7a9e3a664000,0x5ee913785e2a1e14c26c406dcfc17c1292555⟩,
⟨2,5,27,5,0xbc28a571073122e22adcaf65a282a,0x3302ae0245842dcf28ef7bb045780f4,41,131,0x1992379684af4b0d0694d0b2eb3bb0b4c455fbf7a75437467d21ebfec752710bc3b1c2a4,34,0xddfb717dc0f702dbf36fbdbeb6f9dbe36f7db0b6b4dacf6b1c227088c193023c05ab66ad86a5fa95ea53a92ea3ba8cea2fa73e9b9a65697ba5c4000,0x40078ff014dd2bc06de5ca7bdb18053aad8d1996b4e0934ca20caabc2ec028f99aad88174b231e494b220a84d11ea5620d5dfef3aed2fd174ce832439044447a94b4dbc26ddb38746b8f4653d700db8c212ec4e⟩,
⟨2,5,38,6,0xbc28a571073122834fe4d9e6c076c,0x3302ae0245842dcf28ef7bb045780f4,23,79,0x7a2293b427f3c0f59e3fa859847a3a24e0be,32,0xddeb717dc3f6fbdbeb6f9dbdf6d2dad36b3c223066c193017bfc6fcdbea6ae2a95ea51a93ea33a8b6a2ba81e9e5a77a9dca71a9c1100c000,0x687b0281b00000e6f4e5f000600004ef7ca973ccb6fbb51f2f800d15d393127a3acdbbde78f06fb8d55606ea0a5910ef29e⟩,
⟨2,3,20,4,0x131b82788cbf59578d91c5b061c778,0x1890fcc0219f4855,23,79,0x2d1f139014b0f45a0a165da5e6dbafc2f84c,26,0xdc63711dc43702dbf36fbdbdf229c2cf088c193017c056bd2aa52a8aa986a56a8cea32a7c69dca7429c1a5c0000,0x7bb434b7d7ef80a12ef4cf365bc6eb324818e52562bdc8042846a88ae6766be3bcf1f8fc1cf60081df2912ca335ae⟩,
⟨2,3,21,4,0x91508e34bc86069ae1c10c5ff176c,0x14e4158b616bd6b1,41,103,0x4278097ce888889b8b5e9b9579f62d204d3c369c3b3a8aac67988c04cf9d025451c0,19,0x377ddc2b702dbf36fbdbdf03ab4f2d3ab432ad2a98aa5da96ea3da8e6a37a770000,0x2181b6651f8d9717bf062490448ae0c9998c855f1cfe150e9529d4e461ce287d4c442ea31bf3f5621079840da579e1ae5e2d4d7da0ac04⟩,
⟨2,3,25,4,0x11d096219e35c479f3e95de27dc916,0x14998951a264cc50,23,69,0xa771c228bb4e8b063eab935034b6f57431,11,0x377cdc0b6fbdbdeb3ea8eea39a8269e8a78c000,0x128a1a0f4ca0f9d9184b9a15da4df49db014010187af95697ffc0374f⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup222 : ∀ a ∈ tests222, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests228 : List Hint := [
⟨2,5,22,5,0x260c27b5aa3617bccaf897ae786b84,0x399a023c28d8562e75dfcefe7d6196d,21,79,0x3b4b5d28e9779ae009cf00dfd8b84484b,38,0xdc47710dc27702dbf36fbdbe76f8dbdf6bcdaef6b5dacb6b1c4270d2c2bb064c056fdcbea6c4bb09aa9aaa2aa76a856a12a7aa9c3a6f69aba6a699fa616982a5ec000,0x3dc21386f97639617cfb681cc8e5ccfc65f38c63068124acebd236a2b8125a53e5a00445e5f3c8999ae3cd5fc2af67252d46a428⟩,
⟨2,5,35,6,0x234af0abefd7931852fb09127ccac8,0x39e089f99c2590f85f598a0d7cb2659,11,49,0x2e48e299aa9cc5,25,0x377eddeb708dc0b701dbf36fbdbe76f7dadb6b4dacf6b2bffed35b462d12af36aaea976a15a7929b9a664000,0x755f518cca882186fdfd4533e062130a560e8f312b436fccdf18129c4⟩,
⟨2,3,26,4,0x1ec90843a0786e513f8b26da14ed80,0x12684bc128d7d885,23,83,0x4d626261d6e329f182ca7776a5a89082bd5,13,0x377adc27702dbdf6b1b0faa4fa8aea0fa81e9c11424000,0x6986b05198d81555d4ae02cd2b8bde07a5045161a7bdd26dfe3a696022d2ac6e684f4c678a51d⟩,
⟨2,3,21,4,0x90dc026e323bad71ecb17feb015c4,0x1289f2f342345bf7,31,73,0x33cbb91efb30fd0281442997e46bff9b0af2586607c3131,22,0xdc2b709dc0f6fcdbef6f7c76f1afc22306bc176ff4bf3eb88ad86a5da96ea37a7969e3a60c000,0x2bdcf9525fb89a6278dd8af3b0e268b48d23e4b28cbc97f77163d35ddf2042a05ba50405196814b766⟩,
⟨2,3,24,4,0x20fa67e56e570952718f7559d11f4,0x1ef7be234c503720,13,37,0x2c7825536abece2,13,0x3710dbf36f7dac6a5ba8f6a37a80a9f1a7729cba6f4000,0xd66884e373bff24db974217b838052abc1⟩,
⟨2,5,36,6,0x1eb0b4ce20c0d9d74bfd091f5523ca,0x399a023c28d8562e37ceda9d9b78ae7,47,229,0x92462c1f1e0768c5e778541356df3e2da38b7ac82fb1600d41361bdf9d3d2d4db4d7164e42e84b908b3ce3775f3,41,0x3718dc5f711dc2b707dc0f702dbe76f8dbdf6bcdad76b2dac7109c2d304ec056ff3b63ec4bb12ac26b06ac03af56b7eaae2a9aaa2aa82a9daa15a84a9c3a6a69a5a67e97b0c0c000,0x4d888a503e59726fb0f538324e7bdd8f57bdf83ac12bb89dfd39ed50c7dcfa45ed6c61dd3719faffe6b60ce813d8bb5ba53a565ab8446421aab83d03a5cdb191107153d01db3b9eb1de879df4987d7c5522e1afcce98aa92639e308dc392515d602e8129f4a05bbeb712498a5a8c0521c3343e8ee72b81eafbb3c9348e37ffe35940c912be16ffa582830f9406beb93e2303374af4f71f2c225⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup228 : ∀ a ∈ tests228, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests234 : List Hint := [
⟨2,3,22,4,0x121fed5574a8ab93f623cc201224ca,0x14b37ea6aa4f1cbb,23,79,0x8e6ff8c3de785a753b441357cc9b7b64843b,22,0xdc5f70adc0f6fcdbef6f7c25b039bf52fcdb192c5eab4ea51a942a2da8b2a15a7769a2182c000,0x7e534d15405e49dfd7e9978a1a7097ff38ca599821d84e28bb1ef3fb768b473ecd8043b812e820953ed858⟩,
⟨2,3,22,4,0x3ebeb6d1ee83161766907240ee654,0x23468e2652857d3f,23,67,0x1bbd0a8ad33822d4af59841c9498a6229d3,18,0xdc476fcdbef6f7c58b0d2c0e7015abaeacca92ea4aa89ea26a856a07a614000,0x3277400389c03aea3c15008741853d592b8d256cc543fa925355e603cda60076839b82⟩,
⟨2,3,18,4,0xca1323116cd02a0219178edcd6774,0x1f2e9ae0ad14f4f0,11,41,0x5d9fb5c3df5e3,20,0xdc63710dc0f702dbf36f7c4b706bc19303abfc6d3aab8aa56a8cea32a85e9cda5fc000,0x1b332e9131f402932ab08cca837235f9d8a2e4cf5ea3a⟩,
⟨2,3,22,4,0x265e8583039f35ab55368dd5700bd8,0x1a942089bc9f6e29,41,115,0x75600b0cda7db90513eae16a556bbbeb64591e321a2fdb5a373a9c4ba058b62c7541c,27,0x3717dc4770adc0b6fcdbef6f7c4b7088c0e7016bfc6fcfb4d6d11ab4aaaea99aa5da95ea39a7469b8a6ba9a9a664000,0x63ffe4716a476c25d28deeb4c739fbef18a2f5cec57fbc6bb852e6e649f698f9571082e40752541906c7dd72077f1b2446bda0a6fc33e54224d5049e3a2a595935b879db4⟩,
⟨2,3,21,4,0x9590e9689b3b6a6e6048e56a36a26,0x14c3ac192f9549fa,11,47,0x9819f9e07a401fe,15,0x3717dc27703dbf36fbdbdf04eaea6a62a986a3ea8f6a37a7d8000,0x4f24467685118e6d132e0ea198a5fa48fc1e979f38d74⟩,
⟨2,3,22,4,0x11d2d3ee1c857e737f12e7a2058366,0x12a27dacdcefea6d,31,101,0x1505584614d32bfe63f37ea667547f421bd8725156e3b41e6a85,24,0xdc43709dbf36fbdbdf2d7c2b3015b446c98aea6a86a986a5da95ea56a8cea32a7da9f1a68e99da65c000,0x237530280372e2c65d91056360ca099a0c8b03b7929dd7284e29cf3ae40565c15c678325346cea0b97e23256e5764925a5abc900a7e0760331c8⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup234 : ∀ a ∈ tests234, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests240 : List Hint := [
⟨2,3,20,4,0x33f3f41056d8aff5728cb6e3d0364,0xff765ae47f5912c,13,37,0xa252b76547d287a,18,0xdc63710dc2b702dbf36f7c58713dc2b302ba95ea3da8eea2fa82e99f182c000,0x3102bc3041c314f3666339cb9a0a4e063cfecb⟩,
⟨2,3,22,4,0x57cc957b67da5d380ad62aba8e788,0x232ff6a21050a320,23,81,0x1647506a7c40929fb725eaa3917acd0fa0c5,15,0x3709dbf36fbdbdefcdabc6a5fa92ea48a8f2a3ba8929d0a718000,0x1268639b32aea2c40be0355e8b83ff2bddddb57ffbb3da7d39c74888be50682ed8ce574bc1700de⟩,
⟨2,5,27,5,0x5dd250dc9d2e60317a85393f25d70,0x39e089f99c2590f8e3a619b39422dba,13,37,0x34c7156fc5509b2ea,0,0,0xa856975dac76f9dac4000c0c6bcddbdf6bb000370ab4db702dbdc000a6e6d18a793708dacf6fcdacb6b1dc0f77adadb77cdbe2a0fddf2d12dacb02b⟩,
⟨2,5,46,6,0x20319664df5198f36bb438a783c96,0x3950d64f503e5d668b231ebebe4cd55,31,97,0x162b6132f58d5347c6212e763c3a75fc9b71403327609ce4a,43,0x377cdc5f710dc2b703dc07700dbf36fbdbe76f8dbdf6d2dad36b2c343031c056ff4bfc6d36b4d6d1caf36af6ab2aaaea99aa61a976a39a8cea32a8069e4a72e9bda6e29a2a5d43f707fc000,0x203bf73ed60edb5f8067188920492283122eddb1cccab0f09497f535830c3e3e6e2b13cda08ba26e78efc5d0a418f566561cfb81abbdede3959a36ee70b7e980d144⟩,
⟨2,3,21,4,0x11f2fd6e780e7bab232e7036f15d46,0x192c815e9b6f198d,23,53,0x1905a9afbca2041530dc1266ece4e895f,21,0x3718dc43709dc0f702dbf36fbdbdf0f7bfceb27ac92adfa97ea3ba8e6a0ca80a9c01828000,0x175c41914e6524f423b905f3d58303d8e34cf0fa8737218967b603db027⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup240 : ∀ a ∈ tests240, a.chart.avoids := by
  apply group_turbo
  decide +kernel
end J.Probe.Canonical
namespace J.Cut.Grid
open Finset Function Projection J.Pack J.Probe
open scoped Classical
abbrev Coordinates (ι : Type) := ι → ℚ
abbrev System (ι β : Type) := β → (Coordinates ι →ₗ[ℚ] ℚ)
abbrev Slot := Fin 2 × I
variable {ι β : Type} [FinEnum ι] [FinEnum β]
def solve (E : System ι β) : ι → Coordinates ι :=
  let unit := fun (i j : ι) => if i=j then (1:ℚ) else 0
  let step := fun (Q : ι → Coordinates ι) (f : Coordinates ι → ℚ) =>
    match (FinEnum.toList ι).find? (fun j => decide (f (Q j) ≠ 0)) with
    | none => Q
    | some j => fun i => Q i - (f (Q i) / f (Q j)) • Q j
  ((FinEnum.toList β).map fun k => ⇑(E k)).foldl step unit
theorem spec [Fintype ι] (E : System ι β) :
    (∀ i j, E j (solve E i) = 0) ∧
      ∀ x : Coordinates ι, (∀ j, E j x = 0) → x = ∑ i, x i • solve E i := by
  let rows := (FinEnum.toList β).map fun k => ⇑(E k)
  have lin (f) (hf : f ∈ rows) : ∃ F : (ι → ℚ) →ₗ[ℚ] ℚ, ∀ x, f x = F x := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
    exact ⟨E j,fun _ => rfl⟩
  have s := sweep (FinEnum.toList ι) FinEnum.mem_toList rows lin
  refine ⟨fun i j => s.1 i _ (List.mem_map.mpr ⟨j,FinEnum.mem_toList _,rfl⟩),?_⟩
  intro x hx
  apply s.2 x
  intro f hf
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
  exact hx j
def system (P S : Fam) (tag : I → I) : System Slot (H × I) :=
  let e := fun i => (LinearMap.proj i : Coordinates Slot →ₗ[ℚ] ℚ)
  fun a =>
    e (0,a.2) + e (1,P a.1 a.2) - (e (0,tag (S a.1 a.2)) + e (1,tag (S a.1 a.2)))
def axis (t : Fin 2) (x : Coordinates Slot) : Seq := fun i => x (t,i)
def join (A B : Seq) : Coordinates Slot := fun i => if i.1=0 then A i.2 else B i.2
end J.Cut.Grid
namespace J.Cut.Atlas2
open J.Probe.Canonical
set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
def proofs : Bank := (Bank.join (Bank.join (Bank.join (Bank.join (Bank.join ⟨group0,validated0⟩ ⟨groupShallow0,validatedShallow0⟩) (Bank.join ⟨groupShallow8,validatedShallow8⟩ (Bank.join ⟨tests0,safeGroup0⟩ ⟨tests6,safeGroup6⟩))) (Bank.join (Bank.join ⟨tests12,safeGroup12⟩ (Bank.join ⟨tests18,safeGroup18⟩ ⟨tests24,safeGroup24⟩)) (Bank.join ⟨tests30,safeGroup30⟩ (Bank.join ⟨tests36,safeGroup36⟩ ⟨tests42,safeGroup42⟩)))) (Bank.join (Bank.join (Bank.join ⟨tests48,safeGroup48⟩ ⟨tests54,safeGroup54⟩) (Bank.join ⟨tests60,safeGroup60⟩ (Bank.join ⟨tests66,safeGroup66⟩ ⟨tests72,safeGroup72⟩))) (Bank.join (Bank.join ⟨tests78,safeGroup78⟩ (Bank.join ⟨tests84,safeGroup84⟩ ⟨tests90,safeGroup90⟩)) (Bank.join ⟨tests96,safeGroup96⟩ (Bank.join ⟨tests102,safeGroup102⟩ ⟨tests108,safeGroup108⟩))))) (Bank.join (Bank.join (Bank.join (Bank.join ⟨tests114,safeGroup114⟩ ⟨tests120,safeGroup120⟩) (Bank.join ⟨tests126,safeGroup126⟩ (Bank.join ⟨tests132,safeGroup132⟩ ⟨tests138,safeGroup138⟩))) (Bank.join (Bank.join ⟨tests144,safeGroup144⟩ (Bank.join ⟨tests150,safeGroup150⟩ ⟨tests156,safeGroup156⟩)) (Bank.join ⟨tests162,safeGroup162⟩ (Bank.join ⟨tests168,safeGroup168⟩ ⟨tests174,safeGroup174⟩)))) (Bank.join (Bank.join (Bank.join ⟨tests180,safeGroup180⟩ ⟨tests186,safeGroup186⟩) (Bank.join ⟨tests192,safeGroup192⟩ (Bank.join ⟨tests198,safeGroup198⟩ ⟨tests204,safeGroup204⟩))) (Bank.join (Bank.join ⟨tests210,safeGroup210⟩ (Bank.join ⟨tests216,safeGroup216⟩ ⟨tests222,safeGroup222⟩)) (Bank.join ⟨tests228,safeGroup228⟩ (Bank.join ⟨tests234,safeGroup234⟩ ⟨tests240,safeGroup240⟩))))))
def catalog : List Code := proofs.keys 2
theorem excludes : ∀ p ∈ catalog, (chart p).avoids :=
  fun _ h => proofs.safe h
end J.Cut.Atlas2
namespace J.Cut.Orbit
open J.Probe J.Projection J.Pack
abbrev Edge := I × I × I × I
structure Template where
  key : Code
  ties : List Edge
def rel (X Y : Seq) (e : Edge) : Prop := X e.1 + Y e.2.1 = X e.2.2.1 + Y e.2.2.2
def Template.good (s : Template) : Prop :=
  ∀ X Y Z W : Seq, (∀ e ∈ s.ties, rel X Y e) → (∀ e ∈ s.ties, rel Z W e) →
  ∃ (g : Form s.key.2.1) (u v : ℚ),
    (∀ i, Z i = vals g (chart s.key).Z i + u) ∧
    (∀ j, Y j = vals g (chart s.key).Y j + v)
def linked (P S : Fam) (tag : I → I) (ρ τ : Equiv.Perm I) (e : Edge) : Prop :=
  ∃ h k, P h (ρ e.1) = τ e.2.1 ∧ P k (ρ e.2.2.1) = τ e.2.2.2 ∧
    tag (S h (ρ e.1)) = tag (S k (ρ e.2.2.1))
end J.Cut.Orbit
namespace J.Cut.Ordered
open Finset Function Projection
open scoped Classical
structure Deck (n : ℕ) (P S : Fam) (R C U : Seq) : Prop where
  hn : n ≤ 7
  stable : ∀ h i, (S h i).val < n ↔ i.val < n
  law : ∀ h i, R i + C (P h i) = U (S h i)
  row : ∀ i j : I, (i.val < n ↔ j.val < n) → i < j → R i < R j
  col : StrictMono C
  sym : ∀ i j : I, (i.val < n ↔ j.val < n) → i ≤ j → U i ≤ U j
  ri : Injective R
  count : 6 ≤ (univ.image U).card
  distinct : Injective P
  move : ∀ i, ∃ h k, P h i ≠ P k i
  rectangle : ∀ a b c d, a ≠ b →
    (∀ i, (P a i = P b i ∧ P c i = P d i) ∨ (P a i = P c i ∧ P b i = P d i)) → a = c
variable {n : ℕ} {P S : Fam} {R C U : Seq}
namespace Deck
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def pos (a : Deck n P S R C U) (i : Fin n) : I := ⟨i.val,lt_of_lt_of_le i.isLt a.hn⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem pos_inj (a : Deck n P S R C U) : Injective a.pos :=
  fun i j e => Fin.ext (show (a.pos i).val = (a.pos j).val from congrArg Fin.val e)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def p (a : Deck n P S R C U) (h : H) (i : Fin n) : I := P h (a.pos i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem p_inj (a : Deck n P S R C U) (h : H) : Injective (a.p h) :=
  (P h).injective.comp a.pos_inj
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def s (a : Deck n P S R C U) (h : H) : Equiv.Perm (Fin n) :=
  let f := fun i : Fin n => (⟨(S h (a.pos i)).val,(a.stable h _).mpr i.isLt⟩ : Fin n)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun i j e =>
    a.pos_inj ((S h).injective (Fin.ext (show (f i).val = (f j).val from congrArg Fin.val e))))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem pos_s (a : Deck n P S R C U) (h : H) (i : Fin n) :
    a.pos (a.s h i) = S h (a.pos i) := rfl
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem sum (a : Deck n P S R C U) (h : H) :
    (∑ i, C (a.p h i)) = (∑ i : Fin n, (U (a.pos i) - R (a.pos i))) := by
  have law (i : Fin n) : C (a.p h i) = U (a.pos (a.s h i)) - R (a.pos i) := by
    rw [a.pos_s,← a.law]
    simp [p]
  simp_rw [law]
  rw [sum_sub_distrib,sum_sub_distrib]
  exact congrArg (fun b => b - ∑ i, R (a.pos i)) (Equiv.sum_comp (a.s h) (fun i => U (a.pos i)))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem incomparable (a : Deck n P S R C U) (h k : H) (f : Equiv.Perm (Fin n))
    (le : ∀ i, a.p h i ≤ a.p k (f i)) : ∀ i, a.p h i = a.p k (f i) := by
  intro i
  by_contra ne
  have bad : (∑ j, C (a.p h j)) < ∑ j, C (a.p k (f j)) :=
    sum_lt_sum (fun j _ => a.col.monotone (le j))
      ⟨i,mem_univ _,a.col (lt_of_le_of_ne (le i) ne)⟩
  have e := Equiv.sum_comp f (fun j => C (a.p k j))
  change (∑ j, C (a.p k (f j))) = ∑ j, C (a.p k j) at e
  rw [e,a.sum,a.sum] at bad
  exact lt_irrefl _ bad
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem compat (a : Deck n P S R C U) (h k : H) (i j : Fin n)
    (r : i ≤ j) (c : a.p h i ≤ a.p k j) (ne : i ≠ j ∨ a.p h i ≠ a.p k j) :
    a.s h i < a.s k j := by
  have ord : (a.pos i).val < n ↔ (a.pos j).val < n := iff_of_true i.isLt j.isLt
  have lt : R (a.pos i) + C (a.p h i) < R (a.pos j) + C (a.p k j) := by
    rcases ne with e | e
    · exact add_lt_add_of_lt_of_le (a.row _ _ ord (show a.pos i < a.pos j from
        lt_of_le_of_ne (show a.pos i ≤ a.pos j from r) (a.pos_inj.ne e))) (a.col.monotone c)
    · have le : R (a.pos i) ≤ R (a.pos j) := by
        rcases r.eq_or_lt with e' | l
        · rw [e']
        exact (a.row _ _ ord l).le
      exact add_lt_add_of_le_of_lt le (a.col (lt_of_le_of_ne c e))
  simp only [p,a.law] at lt
  exact lt_of_not_ge fun e => not_le_of_gt lt
    (a.sym _ _ (iff_of_true ((a.stable k _).mpr j.isLt) ((a.stable h _).mpr i.isLt)) e)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem equal_cell (a : Deck n P S R C U) (h k : H) (i : Fin n)
    (same : a.p h i = a.p k i) : U (a.pos (a.s h i)) = U (a.pos (a.s k i)) := by
  rw [a.pos_s,a.pos_s,← a.law,← a.law]
  exact congrArg (fun z => R (a.pos i) + C z) same
end Deck
end J.Cut.Ordered
namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical
def Realises (L : List {s : Template // s.good}) (P : Fam) (R C : Seq) : Prop :=
  ∃ s ∈ L, ∃ (m : Equiv.Perm H) (r c : Equiv.Perm I),
    (∀ h i, P (m h) (r i) = c ((chart s.val.key).P h i)) ∧
    ∀ e ∈ s.val.ties, rel (R ∘ r) (C ∘ c) e
end J.Cut.Ordered
namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical
variable {P S : Fam} {R C U : Seq}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def Pairs (P : Fam) : Prop :=
  ∃ a b c d : I, a < b ∧ a < c ∧ b ≠ c ∧ b < d ∧ c < d ∧
    (∀ h, (P h 5 = b ∧ P h 6 = c) ∨ (P h 5 = d ∧ P h 6 = a)) ∧
    2 ≤ (univ.filter fun h => P h 5 = b).card ∧
    (univ.filter fun h => P h 5 = b).card ≤ 4
set_option maxHeartbeats 3000000 in
theorem last_two : ∀ i : I, 5 ≤ i.val → i = 5 ∨ i = 6 := by
  intro i hi; rcases (show i.val = 5 ∨ i.val = 6 by omega) with e | e
  · exact .inl (Fin.ext e)
  · exact .inr (Fin.ext e)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.swap (a : Deck 5 P S R C U) (h : H) :
    (S h 5 = 5 ∧ S h 6 = 6) ∨ (S h 5 = 6 ∧ S h 6 = 5) := by
  have m := a.stable h 5
  have n := a.stable h 6
  have ne := (S h).injective.ne (show (5 : I) ≠ 6 by decide)
  have last : ∀ i j : I, ¬i.val < 5 → ¬j.val < 5 → i ≠ j →
      (i = 5 ∧ j = 6) ∨ (i = 6 ∧ j = 5) := by decide +kernel
  exact last _ _ (fun h => (by decide : ¬(5 : I).val < 5) (m.mp h))
    (fun h => (by decide : ¬(6 : I).val < 5) (n.mp h)) ne
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.fibre (a : Deck 5 P S R C U) (h k : H) :
    P h 5 = P k 5 ↔ P h 6 = P k 6 := by
  have e (l : H) : R 5 + C (P l 5) + (R 6 + C (P l 6)) = U 5 + U 6 := by
    rw [a.law,a.law]
    rcases a.swap l with ⟨x,y⟩ | ⟨x,y⟩
    · rw [x,y]
    rw [x,y,add_comm]
  have sum := (e h).trans (e k).symm
  constructor
  · intro s
    rw [s] at sum
    exact a.col.injective (add_left_cancel (add_left_cancel sum))
  intro s
  rw [s] at sum
  exact a.col.injective (add_left_cancel (add_right_cancel sum))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.orient (a : Deck 5 P S R C U) {h k : H} (lt : P h 5 < P k 5) :
    S h 5 = 5 ∧ S h 6 = 6 ∧ S k 5 = 6 ∧ S k 6 = 5 := by
  have low : U (S h 5) < U (S k 5) := by
    rw [← a.law,← a.law]
    exact add_lt_add_of_le_of_lt le_rfl (a.col lt)
  have le : U 5 ≤ U 6 := a.sym 5 6 (by decide) (by decide)
  have fix : S h 5 = 5 ∧ S h 6 = 6 ∧ S k 5 = 6 ∧ S k 6 = 5 := by
    rcases a.swap h with ⟨x,y⟩ | ⟨x,y⟩ <;> rcases a.swap k with ⟨u,v⟩ | ⟨u,v⟩ <;>
      rw [x,u] at low
    · exact (lt_irrefl _ low).elim
    · exact ⟨x,y,u,v⟩
    · exact (not_lt_of_ge le low).elim
    · exact (lt_irrefl _ low).elim
  exact fix
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.interlace (a : Deck 5 P S R C U) {h k : H} (lt : P h 5 < P k 5) :
    P k 6 < P h 5 ∧ P k 6 < P h 6 ∧ P h 5 ≠ P h 6 ∧ P h 6 < P k 5 ∧
    ∀ l, (P l 5 = P h 5 ∧ P l 6 = P h 6) ∨ (P l 5 = P k 5 ∧ P l 6 = P k 6) := by
  have fix := a.orient lt
  obtain ⟨x,y,u,v⟩ := fix
  have r := a.row 5 6 (by decide) (by decide)
  have aa := a.law h 5
  have bb := a.law k 6
  have cc := a.law h 6
  have dd := a.law k 5
  rw [x] at aa
  rw [v] at bb
  rw [y] at cc
  rw [u] at dd
  have clt := a.col lt
  refine ⟨a.col.lt_iff_lt.mp (by linarith),a.col.lt_iff_lt.mp (by linarith),
    (P h).injective.ne (by decide),a.col.lt_iff_lt.mp (by linarith),?_⟩
  intro l
  have eq (m : H) (z : S l 5 = S m 5) : P l 5 = P m 5 ∧ P l 6 = P m 6 := by
    have law := a.law l 5
    rw [z,← a.law] at law
    have same := a.col.injective (add_left_cancel law)
    exact ⟨same,(a.fibre l m).mp same⟩
  rcases a.swap l with ⟨p,_⟩ | ⟨p,_⟩
  · exact .inl (eq h (p.trans x.symm))
  exact .inr (eq k (p.trans u.symm))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def bounded (P : Fam) (i : I) : Prop :=
  2 ≤ (univ.filter fun h => P h i = P 0 i).card ∧
  (univ.filter fun h => P h i = P 0 i).card ≤ 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.pairs (a : Deck 5 P S R C U) (b : bounded P 5) : Pairs P := by
  have other : ∃ k, P 0 5 ≠ P k 5 := by
    obtain ⟨h,k,ne⟩ := a.move 5
    by_cases e : P 0 5 = P h 5
    · exact ⟨k,fun f => ne (e.symm.trans f)⟩
    exact ⟨h,e⟩
  obtain ⟨k,ne⟩ := other
  rcases lt_or_gt_of_ne ne with l | l
  · obtain ⟨x,y,z,w,eq⟩ := a.interlace l
    exact ⟨P k 6,P 0 5,P 0 6,P k 5,x,y,z,l,w,eq,b⟩
  obtain ⟨x,y,z,w,eq⟩ := a.interlace l
  have e : (univ.filter fun h => P h 5 = P k 5) =
      univ.filter fun h => ¬P h 5 = P 0 5 := by
    ext h
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun t u => ne (u.symm.trans t),fun v =>
      ((eq h).resolve_right fun t => v t.1).1⟩
  have total := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h => P h 5 = P 0 5)
  rw [card_univ,Fintype.card_fin,← e] at total
  unfold bounded at b
  exact ⟨P 0 6,P k 5,P k 6,P 0 5,x,y,z,l,w,eq,by omega,by omega⟩
end J.Cut.Ordered
namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical
variable {n : ℕ} {P S : Fam} {R C U : Seq}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.noTwo (a : Deck n P S R C U) {i j k l : I} (ne : i ≠ j)
    (ki : k ≠ i) (kj : k ≠ j) (li : l ≠ i) (lj : l ≠ j)
    (x : U i = U k) (y : U j = U l) : False := by
  let T := (univ.erase i).erase j
  have sub : univ.image U ⊆ T.image U := by
    intro z hz
    obtain ⟨q,_,rfl⟩ := mem_image.mp hz
    by_cases b : q = i
    · subst q
      exact mem_image.mpr ⟨k,by simp [T,ki,kj],x.symm⟩
    by_cases c : q = j
    · subst q
      exact mem_image.mpr ⟨l,by simp [T,li,lj],y.symm⟩
    exact mem_image.mpr ⟨q,by simp [T,b,c],rfl⟩
  have d := a.count.trans ((card_le_card sub).trans card_image_le)
  have sz : T.card = 5 := by
    unfold T
    rw [card_erase_of_mem (by simp [ne.symm]),card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.uniqueTie (a : Deck n P S R C U) {i j k l : I} (ij : i < j) (kl : k < l)
    (x : U i = U j) (y : U k = U l) : i = k ∧ j = l := by
  by_cases e : i = k
  · subst k
    exact ⟨rfl,by
      by_contra h
      exact a.noTwo h ij.ne kl.ne ij.ne kl.ne x.symm y.symm⟩
  by_cases h : j = k
  · subst k
    exact (a.noTwo ij.ne (ij.trans kl).ne' kl.ne' (ij.trans kl).ne' kl.ne' (x.trans y) y).elim
  by_cases f : l = i
  · subst l
    exact (a.noTwo kl.ne (kl.trans ij).ne' ij.ne' (kl.trans ij).ne' ij.ne' (y.trans x) x).elim
  exact (a.noTwo e ij.ne' h f kl.ne' x y).elim
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def tag (t : ℕ) (i : Fin n) : ℕ := if t < i.val then i.val - 1 else i.val
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.shape (a : Deck n P S R C U) :
    ∃ t : ℕ, (t = n ∨ t+1 < n) ∧
    ∀ i j : Fin n, U (a.pos i) = U (a.pos j) ↔ tag t i = tag t j := by
  by_cases e : ∃ i j : Fin n, i < j ∧ U (a.pos i) = U (a.pos j)
  · obtain ⟨i,j,ij,tie⟩ := e
    have step : i.val + 1 = j.val := by
      let k : Fin n := ⟨i.val+1,by omega⟩
      have ik : i < k := show i.val < i.val + 1 from Nat.lt_succ_self _
      have kj : k ≤ j := show i.val + 1 ≤ j.val from ij
      have left := a.sym (a.pos i) (a.pos k) (iff_of_true i.isLt k.isLt) ik.le
      have right := a.sym (a.pos k) (a.pos j) (iff_of_true k.isLt j.isLt) kj
      have eq : U (a.pos i) = U (a.pos k) := le_antisymm left (right.trans tie.ge)
      exact congrArg Fin.val (a.pos_inj (a.uniqueTie (show a.pos i < a.pos k from ik)
        (show a.pos i < a.pos j from ij) eq tie).2)
    refine ⟨i.val,.inr (by omega),fun k l => ?_⟩
    constructor
    · intro eq
      rcases lt_trichotomy k l with h | h | h
      · obtain ⟨x,y⟩ := a.uniqueTie (show a.pos i < a.pos j from ij) (show a.pos k < a.pos l from h) tie eq
        rw [← a.pos_inj x,← a.pos_inj y]
        unfold tag
        split_ifs <;> omega
      · rw [h]
      obtain ⟨x,y⟩ := a.uniqueTie (show a.pos i < a.pos j from ij) (show a.pos l < a.pos k from h) tie eq.symm
      rw [← a.pos_inj x,← a.pos_inj y]
      unfold tag
      split_ifs <;> omega
    intro eq
    have cases : k = l ∨ (k = i ∧ l = j) ∨ (l = i ∧ k = j) := by
      unfold tag at eq
      split_ifs at eq <;> omega
    rcases cases with h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [h]
    · exact tie
    · exact tie.symm
  refine ⟨n,.inl rfl,fun i j => ?_⟩
  simp only [tag,if_neg (not_lt_of_ge i.isLt.le),if_neg (not_lt_of_ge j.isLt.le)]
  constructor
  · intro h
    rcases lt_trichotomy i j with l | l | l
    · exact (e ⟨i,j,l,h⟩).elim
    · rw [l]
    exact (e ⟨j,i,l,h.symm⟩).elim
  exact fun h => congrArg (U ∘ a.pos) (Fin.ext h)
end J.Cut.Ordered
namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical
def small : List (I × I × I × I) :=
  (List.finRange 7).flatMap fun a =>
  (List.finRange 7).flatMap fun b =>
  (List.finRange 7).flatMap fun c =>
  (List.finRange 7).filterMap fun d =>
    if a < b ∧ a < c ∧ b < c ∧ b < d ∧ c < d then some (a,b,c,d) else none
end J.Cut.Ordered
namespace J.Cut.Ordered
open Finset Function Projection Orbit
open scoped Classical
variable {P S : Fam} {R C U : Seq}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def merge (t : ℕ) (i : I) : I :=
  if h : t+1 < 5 ∧ i.val = t+1 then ⟨t,by omega⟩ else i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.labels (a : Deck 5 P S R C U) :
    ∃ t : ℕ, (t = 5 ∨ t+1 < 5) ∧
      (∀ i, U (merge t i) = U i) ∧
      (∀ i j : I, i.val < 5 → j.val < 5 → (U i = U j ↔ merge t i = merge t j)) := by
  have table : ∀ (t : Fin 6) (i j : Fin 5), tag t.val i = tag t.val j ↔
      merge t.val ⟨i.val,lt_trans i.isLt (by decide : 5 < 7)⟩ =
      merge t.val ⟨j.val,lt_trans j.isLt (by decide : 5 < 7)⟩ := by decide +kernel
  have fixed : ∀ (t : Fin 6) (i : I), merge t.val (merge t.val i) = merge t.val i := by decide +kernel
  obtain ⟨t,ht,shape⟩ := a.shape
  have bound : t < 6 := by omega
  have eq (i j : I) (hi : i.val < 5) (hj : j.val < 5) :
      U i = U j ↔ merge t i = merge t j := by
    let x := (⟨i.val,hi⟩ : Fin 5)
    let y := (⟨j.val,hj⟩ : Fin 5)
    change U (a.pos x) = U (a.pos y) ↔ _
    rw [shape]
    exact table ⟨t,bound⟩ x y
  refine ⟨t,ht,fun i => ?_,eq⟩
  by_cases h : t+1 < 5 ∧ i.val = t+1
  · apply (eq (merge t i) i (by simp only [merge,dif_pos h]; omega) (by omega)).mpr
    exact fixed ⟨t,bound⟩ i
  simp [merge,h]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.large_distinct (a : Deck 5 P S R C U) (b : Pairs P) :
    Injective a.p := by
  intro h k e
  have big (i : I) (hi : i.val < 5) : P h i = P k i := congrFun e ⟨i.val,hi⟩
  obtain ⟨l,u,v,w,lu,lv,uv,uw,vw,al,_,_⟩ := b
  have ne : P h 5 ≠ P k 6 := by
    rcases al h with ⟨x,_⟩ | ⟨x,_⟩ <;> rcases al k with ⟨_,y⟩ | ⟨_,y⟩ <;>
      rw [x,y]
    · exact uv
    · exact lu.ne'
    · exact vw.ne'
    · exact (lu.trans uw).ne'
  obtain ⟨i,hi⟩ := (P k).surjective (P h 5)
  have five : i = 5 := by
    by_cases g : i.val < 5
    · exact (P h).injective ((big i g).trans hi)
    have six : i ≠ 6 := fun d => ne (hi.symm.trans (congrArg (P k) d))
    exact (last_two i (le_of_not_gt g)).resolve_right six
  have f : P h 5 = P k 5 := hi.symm.trans (congrArg (P k) five)
  apply a.distinct
  apply Equiv.ext
  intro j
  by_cases l' : j.val < 5
  · exact big j l'
  have q := last_two j (le_of_not_gt l')
  rcases q with rfl | rfl
  · exact f
  exact (a.fibre h k).mp f
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def system (P S : Fam) (t : ℕ) : Grid.System Grid.Slot (H × I) :=
  let e := fun i => (LinearMap.proj i : Grid.Coordinates Grid.Slot →ₗ[ℚ] ℚ)
  fun a =>
    let j := (S 0).symm (merge t (S a.1 a.2))
    e (0,a.2) + e (1,P a.1 a.2) - (e (0,j) + e (1,P 0 j))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def regular (P S : Fam) (t : ℕ) : Prop :=
  let M := Grid.solve (system P S t)
  Injective (fun i k => M k (0,i)) ∧ Injective (fun i k => M k (1,i))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.rank (a : Deck 5 P S R C U) {t : ℕ}
    (eq : ∀ i, U (merge t i) = U i) : regular P S t := by
  have ker : Grid.join R C = ∑ i, Grid.join R C i • Grid.solve (system P S t) i := by
    apply (Grid.spec (system P S t)).2
    rintro ⟨h,i⟩
    let j := (S 0).symm (merge t (S h i))
    change R i + C (P h i) - (R j + C (P 0 j)) = 0
    rw [a.law,a.law]
    unfold j
    rw [Equiv.apply_symm_apply,eq,sub_self]
  have eval (i j) (h : (fun k => Grid.solve (system P S t) k i) =
      fun k => Grid.solve (system P S t) k j) : Grid.join R C i = Grid.join R C j := by
    rw [ker]
    simp only [Finset.sum_apply,Pi.smul_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun x : ℚ => Grid.join R C k • x) (congrFun h k)
  exact ⟨fun i j h => a.ri (eval (0,i) (0,j) h),
    fun i j h => a.col.injective (eval (1,i) (1,j) h)⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def NoCancel (P S : Fam) (mark : I → I) (k : ℕ) : Prop :=
  ∀ (X Y : Fin k → H × I) (f g : Equiv.Perm (Fin k)) (j : Fin k),
    (∀ i, (X i).2 = (Y (f i)).2) →
    (∀ i, mark (S (X i).1 (X i).2) = mark (S (Y (g i)).1 (Y (g i)).2)) →
    (∀ i, i ≠ j → P (X i).1 (X i).2 = P (Y i).1 (Y i).2) →
    P (X j).1 (X j).2 = P (Y j).1 (Y j).2
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.noCancel {n : ℕ} (a : Deck n P S R C U) {mark : I → I}
    (eq : ∀ i, U (mark i) = U i) (k : ℕ) : NoCancel P S mark k := by
  intro X Y f g j rows syms cols
  have val (V : Fin k → H × I) :
      (∑ i, R (V i).2) + (∑ i, C (P (V i).1 (V i).2)) =
        ∑ i, U (mark (S (V i).1 (V i).2)) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (a.law _ _).trans (eq _).symm
  have roweq : (∑ i, R (X i).2) = ∑ i, R (Y i).2 := by
    simp_rw [rows]
    exact Equiv.sum_comp f (fun i => R (Y i).2)
  have symeq : (∑ i, U (mark (S (X i).1 (X i).2))) =
      ∑ i, U (mark (S (Y i).1 (Y i).2)) := by
    simp_rw [syms]
    exact Equiv.sum_comp g (fun i => U (mark (S (Y i).1 (Y i).2)))
  have e := val X
  rw [roweq,symeq,← val Y] at e
  have d : (∑ i, (C (P (X i).1 (X i).2) - C (P (Y i).1 (Y i).2))) = 0 := by
    rw [sum_sub_distrib]
    exact sub_eq_zero.mpr (add_left_cancel e)
  rw [sum_eq_single j] at d
  · exact a.col.injective (sub_eq_zero.mp d)
  · intro i _ ne
    rw [cols i ne,sub_self]
  · exact fun h => (h (mem_univ _)).elim
structure Profile (P S : Fam) (t : ℕ) : Prop where
  shape : t = 5 ∨ t+1 < 5
  stable : ∀ h i, (S h i).val < 5 ↔ i.val < 5
  small : Pairs P
  distinct : ∀ h k, (∀ i : I, i.val < 5 → P h i = P k i) → h = k
  orient : ∀ h k, P h 5 < P k 5 → S h 5 = 5 ∧ S h 6 = 6 ∧ S k 5 = 6 ∧ S k 6 = 5
  cancel : NoCancel P S (merge t) 3
  cancel4 : NoCancel P S (merge t) 4
  rect : ∀ a b c d, a ≠ b →
    (∀ i, (P a i = P b i ∧ P c i = P d i) ∨ (P a i = P c i ∧ P b i = P d i)) → a = c
  same : ∀ h k (i : I), i.val < 5 → P h i = P k i → merge t (S h i) = merge t (S k i)
  inc : ∀ h k (i j : I), i.val < 5 → j.val < 5 → i ≤ j → P h i ≤ P k j →
    (i ≠ j ∨ P h i ≠ P k j) → merge t (S h i) < merge t (S k j)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem Deck.profile (a : Deck 5 P S R C U) (b : Pairs P) :
    ∃ t, Profile P S t ∧ ∀ i, U (merge t i) = U i := by
  obtain ⟨t,ht,eq,labels⟩ := a.labels
  refine ⟨t,⟨ht,a.stable,b,?_,fun _ _ h => a.orient h,a.noCancel eq 3,a.noCancel eq 4,a.rectangle,?_,?_⟩,eq⟩
  · intro h k f
    exact a.large_distinct b (funext fun i => f (a.pos i) i.isLt)
  · intro h k i hi e
    apply (labels _ _ ((a.stable h i).mpr hi) ((a.stable k i).mpr hi)).mp
    rw [← a.law,← a.law,e]
  intro h k i j hi hj ij le ne
  have lt : U (S h i) < U (S k j) := by
    rw [← a.law,← a.law]
    rcases ij.eq_or_lt with e | l
    · subst j
      exact add_lt_add_of_le_of_lt le_rfl (a.col (lt_of_le_of_ne le (ne.resolve_left (not_not.mpr rfl))))
    exact add_lt_add_of_lt_of_le (a.row _ _ (iff_of_true hi hj) l) (a.col.monotone le)
  have x := (a.stable h i).mpr hi
  have y := (a.stable k j).mpr hj
  have z : S h i < S k j := lt_of_not_ge fun e =>
    not_le_of_gt lt (a.sym _ _ (iff_of_true y x) e)
  apply lt_of_le_of_ne
  · have table : ∀ (u : Fin 6) (x y : I), x < y → merge u.val x ≤ merge u.val y := by decide +kernel
    exact table ⟨t,by omega⟩ _ _ z
  exact fun e => lt.ne ((labels _ _ x y).mpr e)
end J.Cut.Ordered
namespace J.Cut.Ordered
open Projection
def Encodes (m : ℕ) (P S : Fam) (mark : I → I) : Prop :=
  ∀ (h : H) (i : I), (m >>> (6 * (7*h.val + i.val))) % 64 =
    (P h i).val + 8 * (mark (S h i)).val
theorem Encodes.cell {m : ℕ} {P S : Fam} {mark : I → I} (a : Encodes m P S mark)
    (h : H) (i : I) :
    (m >>> (6 * (7*h.val + i.val))) % 64 =
      (P h i).val + 8 * (mark (S h i)).val := a h i
end J.Cut.Ordered

namespace J.Cut.Ordered.Two.Local
open Projection
def mark (t : ℕ) (i : I) : I :=
  if h : i.val < 5 then ⟨if t < i.val then i.val - 1 else i.val,by split <;> omega⟩ else i
set_option maxHeartbeats 1000000 in
theorem markMerge {t : ℕ} (ht : t = 5 ∨ t+1 < 5) {i j : I} :
    mark t i = mark t j ↔ merge t i = merge t j := by
  have table : ∀ (k : Fin 6) (u v : I),
      mark k.val u = mark k.val v ↔ merge k.val u = merge k.val v := by decide +kernel
  exact table ⟨t,by omega⟩ i j
end J.Cut.Ordered.Two.Local

namespace J.Cut.Ordered
def matchingRow (v : Nat) : Nat :=
  let i := v%4096
  (bif Nat.ble i 1919 then
  (bif Nat.ble i 959 then
    (bif Nat.ble i 447 then
      (bif Nat.ble i 191 then
        (bif Nat.ble i 63 then
          ((0xa3345c0a6372a5b025316ca921c9435a8cd270198dca96c0995328cd294178ca3391109e372a48954783ca921c9950e8ce428155ea3344a766132a6400b55eca96c0526372a484dd984a339090957a8cd225d984a3346508c7a8ce4281756a3344a99d132a489540deca96c098c572a487260d5a334a504c7b2a6400b756ca921399d128ce4242756a3348999d128cd172608dca96c0994368cd272604da334a525e128ce570a056a3395129e132a657002d6ca96e6014372a65213784ca942674b128ce5709096a3395225e128cd9942316a3390a7415a8cd92a6544a336a504c5b2a6401d2d6a339097425b2a6301d316ca92247435b2a6301478da3346409e368ce448178dca92257035b2a6401378dca92254de132a486e6544a3346529e128cda266544a3391225e168cd94a6305ca991b0153b2a5095c0ceca99084de172a506e6305a3391129e168cda466305 >>> (i*42)) &&& 0x3ffffffffff)
          else
          (bif Nat.ble i 127 then
            ((0xa336a6054372a6501c2d6ca92267150e8ce525c096a336a6055332a5c0262d5ca99404de332a48766503a33709982568ce548178ca3345d982332a484dc985a3344a726172a650142dea339495027b2a486d4985a33689526172a6401374eca96c09543b2a48713985a3391205d3a8cd172508ea3345c2a6168cda066315ca99402d47a8ce528151eca995301e332a5b98054ca334a6741328ce5254782ca98c070d5b2a486e5116a336a404d5a8cda265116ca99404cc7b2a4899c0d5ca92264dd128ce548131ea336a604c568cd198a744ca96c8995132a6301d50eca92244de172a486e6505a334647423a8cd190a785a33689994172a6301c54ea334657023b2a6521c0d6ca9426703368ce5681316a33666295128cda989544ca96e50143b2a5b226505a3345c98a172a5091d0ceca94242de168cd990254ea3388951e168ce449d04eca99087435a8ce445d08e >>> ((i-64)*42)) &&& 0x3ffffffffff)
            else
            ((0xc6a8c07153b1aa521c0d6c6a426703371a9b94050ec6a6c8994171a9091d0cec6a4242de171aa421d0d6c6a6c094c5b1a887250d6c6a6c0995331a88954783c6a21c9950f1aa400b55ec6a6c0526371a884dd984c6a2255037b1a9b026315c6a21c983571aa400b756c6a21399d131a9b02650dc6a95c00b5b1a9b98050dc6a9484de131a9099d2c4c6a90074b5b1aa301d316c6a2247435b1aa301478dc6a2257035b1aa401378dc6a2254de131a886e6544c6a91b0153b1a9095c0cec6a9084de171a906e6305ca902550b7b2a406d498da339012957a8cc995409ea33252766128cda05498da3390129d5a8cc94a6744ca902570b5b2a406e650da332657025a8ce405278da33681994368cc9952784a33466702372a5b940316ca991301e368cc9954782a3325c9950a8cda94150eca941c983372a5094b784a3388174c5a8ce205478da3325c9425b2a4899d503 >>> ((i-128)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 319 then
          (bif Nat.ble i 255 then
            ((0xca995b00c5b2a65214783ca942674c0e8d256c9096a3495225e0e8d1a989543a3445b98a168d2349d04ea348d225e168d194a62c5ca98dc0153b2a63214785ca941c98b168d2345d08ea348d129e168d1a4662c5a346a504b5a8d116e608da346652835a8d194a60cda346a52435a8d1a4660cda346e52425a8d1b46608da346e52815a8d1b4a604da348d205e368d1194a783a348ca7415a8d192a6543a348c97425a8d1a266543c6a02550b7b1a806d498dc6a02570b5b1a806e650dc6a6e500c5b1aa44c078dc6a41c983371a9094b784c6a2267540f1aa501c2d6c6a2267150f1a9c0262d5c6a9404de331a88766503c6a213726171aa50142dec6a21b526171aa401374ec6a6c09543b1a88713985c6a9402d47b1aa54c078cc6a6e6015331aa301c356c6a21b9445b1aa501331ec6a226703571a88993744c6a6c8995131aa301d50ec6a2244de171a886e6505 >>> ((i-192)*42)) &&& 0x3ffffffffff)
            else
            ((0xa346814e6368d0949d983ca98c054c7b2a48715983a348c95427a8d1a255983ca90244dd3b2a406e550ea348d205d3a8d116e508ea346894e6168d116ca985ca902670b572a4099374ca3495204b7a8d2525309ea346a604b568d1198a743a344652de0a8d224c178da348c909d5a8d1a2650d6a3445b0a6372a4090b756ca901b94c5a8d23281756a3425b9425a8d126c198da342539427b2a4090b55eca901394c7b2a404dc98da348ca0557a8d112a50dea34693066372a4091d2d6ca90244de368d2205378da346812e6572a4094b51eca901c2e6572a404dd98ca344652c27a8d1b281995a3444a7660e8d119422dea3468198b568d112a6743ca901c98b572a404e674ca344a504b7a8d1b266095a3448999d0e8d09953782a346652c25a8d194e608da346a52c15b2a4095378cca901b995328d1a4e604da3495a04b5a8d256ca056a3495129e0e8d1998a543 >>> ((i-256)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 383 then
            ((0xce990074a5a8d1b941296a344a505e2f3a6448078da346c99950b3a6521c096ce9426702368d1999308dce995a00c5b3a65214782ce942674c0a8d2568b056a349512de0a8d1998b542ce989c0153b3a62214785ce941c98a168d224dd04ea3489325e168d194e6285ce990029d5b3a484a6744ce92257025b3a6401278dce9680994373a48952784ce988074c5b3a6201478dce922551e0b3a48726542a3488b7415a8d192e6542c6a0254cc7b1a8071398dc6a8c054c7b1a88715983c6a0244dd3b1a806e550ec6a02670b571a8099374cc6a0242dd5b1a806e5316c6a0242d57b1a804e531ec6a013726371a8091d2d6c6a0244de371a8094b51ec6a01c2e6571a804dd98cc6a01c98b571a804e674cc6a0254de331a806e654cc6a95b00c5b1aa5214783c6a42674c0f1aa370054ec6a8c851e171a907262c5ca90254cc7b2a4071398da348c12957a8d0995309e >>> ((i-320)*42)) &&& 0x3ffffffffff)
            else
            ((0xc6b680994371ac8952784c6b88074c5b1ae201478dc6b22551e0b1ac8726542ce902429d5a8d2304a756a3468194b5b3a5a02550ece901299d328d096e6095a3425299d0f3a6501c296ce92267150a8d256c1296a3495205e2e8d1a98154bce9226702573a6201d50ece921a994168d118dd08ea3446329e168d116a62c5ce98807153b3a5095c08ea3489b0553a8d1995308ea348894de173a5a98050dce92267540a8d1a99304da349494de0a8d1199d2c2ce90242957b3a404a531ece9012726368d094a50dece9680526373a486a6544a3446309e368d116a60cdce942529e128d2225d0d6ce942629d133a4094a51ece901c2a6573a4049d98ca346c12a6573a48902756ce968094c5b3a6448074ece9212726173a4895409ece99402947b3a48726095ce948099d333a5a02654cce96a50143b3a5a226505a346a54c13b3a4891d096ce941c982373a5a940316 >>> ((i-384)*42)) &&& 0x3ffffffffff))))
      else
      (bif Nat.ble i 703 then
        (bif Nat.ble i 575 then
          (bif Nat.ble i 511 then
            ((0xcea42405d3b3a9902550ecea409726168d224c174ea346539423a8d194ca985a349532817a8d1b98a055cea9490147b3a8899c055cea46601d328d2548b05ea346a62c1568d1198b742c6b02429d5b1ada02550ec6b01299d331ae501c296c6b2267150b1ac899c095c6b8807543b1ac86a6505c6b8807153b1ad095c08ec6b6a6014371ac899d502c6b0242957b1ac04a531ec6b012726371ada01498dc6b21a995131ad094a784c6b42629d131ac094a51ec6b01c2a6571ac049d98cc6b22409d5b1ada025316c6b91201d3b1ac849c985c6b2255027b1ae500a51ec6b21c982571ad202674cc6b680995331ada94050ec6b688994171ac891d096c6b41c982371ada940316c6b90074a5b1ae448078dc6b9487025b1ad099c08dc6b95a00c5b1ae5214782c6b42674c0b1ae270054ec6b88851e171ad0726285c6b90029d5b1ac84a6744c6b2257025b1ae401278d >>> ((i-448)*42)) &&& 0x3ffffffffff)
            else
            ((0xa3589304c7a8d5190b09ea3544a7260e8d59294983a358ca0547a8d5a4c198ca3545c2e60a8d626c1316a356642c25a8d5948b984a3549b981328d64253782a358da04c5a8d5990a0d6a3545b982328d5190a783a356899940e8d646812d6a3591129e0e8d5998a503a356a62540e8d516e6284a356d2981328d64489783a3545c98a0e8d6329405ea359132817a8d5a4e604ca3545c98b0a8d599022d6a358894de128d6349c04ea358d225e128d5a9012d6a358d17023a8d6344a784a3591b2815a8d594a62c4a3591b2425a8d5a4662c4a358dc2815a8d594a6303a358dc2425a8d5a466303cab2240557b2ad102531ecab440726372ac894151ecab21c066572ad101d98ccab42405d3b2ad902550ecab409726172ae524051ecab226701572ad198074ccea2240557b3a9102531ecea440726373a8894151ecea21c066573a9101d98ca346529433a8d1948b985 >>> ((i-512)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 639 then
            ((0xc6b212766131ac8725096a354a404b7a8d526c198ca3546408b7a8d516c298cce900a9547b3a4029c995a3591205e2e8d5a98150ba354637023a8d518ca784ce94247423a8d626c150ea356644c23b3a5a98054ca356a64c1328d5199c2c2a352644c27a8d4949c983a3525c4e60a8d6205331ea354642837a8d6304a51ea356814e6328d5b48198ca358dc04a5a8d6244b784a3545a98c0e8d644c9782ce968098c573a6400a55ece9212766133a48725096a3545a98b128d646c1296a3589c2c15a8d594e6302c6a8c055e331a88915783a358d204c7a8d5a91304ea356894e6128d516ca984a358c95027a8d5a254983a3545c2a60e8d6225c0d6a3589c04b5a8d624c178ca35653982328d62254783ca98c055e332a48915783a3591204b7a8d6425309ea356664c2328d5a90b056a358c951e0a8d5190b782a3545b98c0a8d5b266502a358c97025a8d6348178c >>> ((i-576)*42)) &&& 0x3ffffffffff)
            else
            ((0xd2901294b7b4a406ca995d298c87425b4a5a226543d2921295e0f4a408ca756d2901a94b5b4a4069398da3588170b5a8d498dc096a3525a4e6134a484a50ded296c02a6574a508c278dd2941a983368d598c2316d296252835b4a584a60cda358c949e134a5a02654bd2921b9950b4a4095329ed2901b98a574a404a674ba359014ca7a8d5a06650ba3525b9940a8d64252783d298c029e574a5b940296d294a501e2e8d5272604bd2988074b5b4a488dd096d298804de374a5b94a016d296d2980374a48953782d298c029d5b4a5a0252d6d2921b9425b4a6300a55ed296804e6374a4849d983d296a500b5b4a6348078dd2941b982374a5094a783d292254c27b4a5a0262d5d2921b982574a484a6743d292256c25b4a486a6543d298c074a5b4a6301278dd29680993374a48952783c6b00a9547b1ac029c995c6b4247423b1ada98054cc6b68098c571ae400a55e >>> ((i-640)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 831 then
          (bif Nat.ble i 767 then
            ((0xa359122c17b3aa424055ecea46500c7b3a8895405ecea45c026368d5b254982cea42504c7b3a9901498dcea41c066373a9025d984a358895037a8d594ca984c6c2139427b1b1a00b995c6c01294b7b1b006ca995c6c8c87425b1b1a226543c6c21295e0f1b008ca756c6c01a94b5b1b0069398dc6c2129437b1b1b00a995c6c42309e371b106a60cdc6c6252835b1b184a60cdc6c6809952f1b086e6542c6c0254ca7b1b006e6295c6c01299d2f1b2300a795c6c6e500a5b1b1294078bc6c88074b5b1b088dd096c6c8804de371b1b94a016c6c6d2980371b08953782c6c8c029d5b1b1a0252d6c6c21b9425b1b2300a55ec6c6804e6371b0849d983c6c6a500b5b1b2348078dc6c41b982371b1094a783c6c2254c27b1b1a0262d5c6c21b982571b084a6743c6c2256c25b1b086a6543c6c8c074a5b1b2301278dc6c680993371b08952783d292139427b4a5a00b995 >>> ((i-704)*42)) &&& 0x3ffffffffff)
            else
            ((0xcac8c90157b2b119402decac2254c17b2b116c098dd2a44094b7b4a886c1995d2a42504b7b4a9901398dd2a41b066374a9025d983d2a8c90157b4a919402ded2a2254c17b4a916c098dcab2409547b2ac901c995cab2019547b2ac805c995cab0099547b2ac025c995cab42505e332ad902654ccab21195e132ac891d056cab46401e372ae4009795cab22405d5b2ad9025316cab42405e372ad0265784cab44099d332ae4240795cab21c981572ad194078ccab9090157b2ad194031ecab2255017b2ad170098dcab42504c7b2ad901498dcab41c066372ad025d984cea2409547b3a8901c995cea2019547b3a8805c995cea0099547b3a8025c995cea42505e333a9902654ccea21195e128d6368150ecea2247415b3a9190078dcea90025e568d5199c283cea22405d5b3a99025316cea42405e373a90265784cea44099d333aa4240795cea21c981573a9194078c >>> ((i-768)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 895 then
            ((0xa364642dd0b3a406a650da368da054368da344a744a368ca701568d926e504ca362644dd0a8d896e5502a3666408b568d9990b095a3689305d328d994e508ca3664a9540e8d9190a743a366899540e8da205c2d5a368814dd328da325c095a368d205d328da2253744a3665294b133a4095c296a3691225d0e8d9195c283a3691b281568da4253742a3691b481368d9a949503a3691174a0e8da345c08da368da255128d999522c4a368d2741328da27012d5a366652940e8da349c04da3645b94c0a8d9990a543a3689b055328d9995308ca368897150e8da225d503a3689b501368da2254743a3665294c0e8d9a91304da368c97540a8d9191d2c2a368c97150a8d9a95304ca3691b2550a8d9195c2c2a3689b054368d9991308da3689174b128da370a055a368c951d0a8d999542c2cac44094b7b2b086c1995cac42504b7b2b1901398dcac41b066372b1025d983 >>> ((i-832)*42)) &&& 0x3ffffffffff)
            else
            ((0xd698da00c5b5a6321c096d6942429e0f5a506a6303d698dc00a5b5a6348078cd696889940f5a50726283c6c02548b7b1b006a62d5c6c01b94a5b1b006d298dc6c8802dd5b1b088c2756c6c21a9435b1b1b026295c6c48099d2f1b084e6742d2902548b7b4a406a62d5a3691a04b568da425b095a3690949d0f4a406e5296d2901b4a6368da3252744a36689953128d916e5284a366a404b568da46c1295a3691205d2e8d9a94150ba3646329d134a6200b756d2922309d5b4a486a50d6a36663094368da245c0cda368912dd128d9a9014cda3645b942328da271304da364656c2334a5b026295d2948099d2f4a484e6742a364a57012e8da44c9742a366e52540a8d918dc08da3645a94b128da371204da366a5253128da345d284a369116c2368da4689543a3666548c0e8d99953302a3691b242568d9a4652c4c6b01a994371ac095c296a366a42c1568d9a4e504c >>> ((i-896)*42)) &&& 0x3ffffffffff)))))
    else
    (bif Nat.ble i 1407 then
      (bif Nat.ble i 1151 then
        (bif Nat.ble i 1023 then
          ((0xa366a504b535a6400a4ded69680993335a484a6703a366a5053328d9194a703d69693026335a484dc982d698ca0147b5a529002ded6949b026328da348170dd698c029c5b5a4891b096d692126e6128d9191b08dd6942408b7b5a506c298cd698802d47b5a5090b09ed6940a7260f5a506e608cd698804de335a6421309ed6988070b5b5a488dc096d6921a4e6128d9b4a504cd6991200b7b5a5b48098cd6921c4e60a8d9b265502a3645c94b0b5a5a213984d6941b2a6135a6201331ed699004ca7b5a5a9002d6d692244de0b5a486e6502d69688993135a626c0316a3689174c0f5a646c0296d694242de0a8da369404da366642d50a8da345d302d698c849e135a506a62c4d699086c25b5a64212783d6989301e335a62214783a36893741328da2709543a3666550a0f5a63214782d6941c98b0a8da3709542d698c02947b5a4891309ed696804e6335a4849c983 >>> ((i-960)*42)) &&& 0x3ffffffffff)
          else
          (bif Nat.ble i 1087 then
            ((0xa366814e5328d8949c943d696802d49b5a484dc0a6a368ca054768d9190b09da36693065328d9129c943d696804cc9b5a4849c0e6a368d204c768d9190a0ddd696c02949b5a487130a6a366d2065328d9170a943d690242937b5a4049b98ca368c129c568d8991b095a36681953328d894a5703a368ca05c568d912a5703d6988050b7b5a5070a983d6990048b7b5a486a6503d6968050b9b5a486d40a6d698c85027b5a5a214983d690232947b5a4069398ca36263702568d896a5503d690244ca7b5a4049c98ba368c170a568d9a06550bd6902448b7b5a406d298cd698c049e335a48912783d698c070a5b5a486d2984d698d200c7b5a486d4982d6901b2949b5a4049c2e6d6968090b5b5a486e4096a3645b902368d9a253944a3645b2a5128da26c1315d694242837a8da225c0d5a36664283575a5a02650ba3691204b775a5a0262d4d6921b982528da425309d >>> ((i-1024)*42)) &&& 0x3ffffffffff)
            else
            ((0xc6d68090b5b1b486e4096c6d4242837b1b5a02650bc6d68098b531b486e6094c6d9002937b1b5a0264ccc6d21299c0f1b5a4c098cc6d2137260b1b6328051ec6d4a400b7b1b526c098cc6d8c029c5b1b4891b096c6d2126e6131b509022dec6d41b0a6331b6200b51ec6d4242c27b1b5029c983c6d41b982331b6201378cc6d9084c27b1b6201c2d6c6d2237025b1b48693984c6d91200b7b1b5b48098cc6d21c4e60b1b5a213984c6d41b2a6131b6201331ec6d9004ca7b1b5a9002d6c6d2244de0b1b486e6502c6d688993131b626c0316c6d91b00a5b1b5090b782c6d8c849e131b506a62c4c6d9086c25b1b64212783c6d89301e331b62214783c6d8c851e0b1b507262c2c6d8c02947b1b4891309ec6d6804e6331b4849c983c6d8da00c5b1b6321c096c6d42429e0f1b506a6303c6d8dc00a5b1b6348078cc6d6889940f1b50726283a368c1294768d8991309d >>> ((i-1088)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 1279 then
          (bif Nat.ble i 1215 then
            ((0xcab011726372ac845d984cab0252547b2ac0709995cab011766332ae400955ecab90025d5b2ac895c056cab640994372ac8466744cea64098c573a90266744cea22405e573a9102578ccea90901d5b3a88725056a36664483373a8090955ecea01194c7b3a8045c98da3689b255133a8845d984cea0252547b3a80709995cea011766328d9b95204ccea9002557a8da445d2c2cea90025d5b3a8895c056cea640994373a88466744a3691a4c1368d99953284c6d6802d49b1b484dc0a6c6d6804cc9b1b4849c0e6c6d6c02949b1b487130a6c6d0242937b1b4049b98cc6d88050b7b1b5070a983c6d90048b7b1b486a6503c6d68050b9b1b486d40a6c6d8c85027b1b5a214983c6d0232947b1b4069398cc6d0244ca7b1b4049c98bc6d02448b7b1b406d298cc6d8c049e331b48912783c6d8c070a5b1b486d2984c6d8d200c7b1b486d4982c6d01b2949b1b4049c2e6 >>> ((i-1152)*42)) &&& 0x3ffffffffff)
            else
            ((0xd6a8c90147b5a919002ded6a2244c17b5a916c098ccac4406e6372b084e505ecac6402e6572b089414decac8c025e572b10949783cac8c80557b2b19226543cac8d101e372b08465783cac8c87415b2b1121d983cac8c901d5b2b199402d6cac41b981372b10266743cac64098b572b086e6055cac21199d0f2b23009756cac64094b5b2b086e5056d2a4406e6374a884e505ed2a6402e6574a889414ded2a8c025e574a90949783a368dc242574aa320155ed2a6489950e8da368154ca368d1742334aa344078dd2a21195e0e8d9a465303d2a8c87415b4a9121d983a366a42550e8d9191d283a368d225d134aa3240756d2a66500b5b4a906e604dd2a40999d0f4a990262d5d2a21b981574a88466743a3691129d0f4aa3009756d2a64094b5b4a886e5056cab64098c572ad0266744cab22405e572ad102578ccab90901d5b2ac8725056cab0242557b2ac046531e >>> ((i-1216)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 1343 then
            ((0xcad4242c17b2b644402decad9084c17b2b506e604ccad8c87015b2b59213984cad41b266132b594c098ccad6485260f2b50709983cad42404b7b2b5901398ccad41b066332b5025c983cad8c90147b2b519002decad2244c17b2b516c098cd6a64050b9b5a907012e6d6a21b0549b5a9101c2e6d6a2117260f5aa300951ed6a45b00c9b5a886d4066d6a6404cc9b5a906c1326d6a4097039b5aa320151ed6a9090137b5a9b240994d6a45c0262e8d9b94a054a369127412e8da425d4c2d6a42304c7b5a902640ded6a4096e6128d994a40cda368896d5128d998ca544d6a6489940f5a9b240526d6a45c00b9b5a88713066d6a66400b5b5a9121c983d6a8d100c7b5aa321405ed6a4242c17b5aa44402ded6a9084c17b5a906e604cd6a8c87015b5a99213984d6a41b266135a994c098cd6a6485260f5a90709983d6a42404b7b5a9901398cd6a41b066335a9025c983 >>> ((i-1280)*42)) &&& 0x3ffffffffff)
            else
            ((0xcec652026373b1025d982d2b4402a57b4ac848195ed2b42504a7b4ad0266742d2b4489427b4ada201995d2b4402a6774ac848199dd2b44029d9b4ac8481766d2b6402a6574ac8681995d2b88901d5b4ad168098dd2b44094a7b4ac84a505ed2b689026574ada009566d2b44074a9b4ac849d066a366a55012f4ad026509ea36663502374ad900a566d2b21a0559b4ac845d0a6d2b2254817b4ada44098dd2b2117660b4ae200955ed2b4252427b4ad901298dd2b8890157b4ad094a05ed2b652026374ad025d982cad64050b9b2b507012e6cad21b0549b2b5101c2e6cad2117260f2b6300951ecad45b00c9b2b486d4066cad6404cc9b2b506c1326cad4097039b2b6320151ecad9090137b2b5b240994cad45c0262f2b508c131ecad4099037b2b5025b984cad6489940f2b5b240526cad45c00b9b2b48713066cad66400b5b2b5121c983cad8d100c7b2b6321405e >>> ((i-1344)*42)) &&& 0x3ffffffffff))))
      else
      (bif Nat.ble i 1663 then
        (bif Nat.ble i 1535 then
          (bif Nat.ble i 1471 then
            ((0xced4097029b3b5a240526ced6402949b3b48681526ced2117029b3b5a009526ced44070a9b3b4849c066ced89100c7b3b6221405eced4242817b3b5948098cced6485260b3b50709982d6b44029c9b5ac8481726d6b41c2819b5ad9480326d6b4097029b5ada240526d6b6402949b5ac8681526d6b2117029b5ada009526d6b44070a9b5ac849c066d6b89100c7b5ae221405ed6b4242817b5ad948098cd6b6485260b5ad0709982cec4402a57b3b0848195ecec42504a7b3b10266742cec4489427b3b1a201995cec4402a6773b0848199dcec44029d9b3b08481766cec6402a6573b08681995cec88901d5b3b1168098dcec44094a7b3b084a505ecec689026573b1a009566cec44074a9b3b0849d066cec4099427b3b1900a566cec21a0559b3b0845d0a6cec2254817b3b1a44098dcec2117660b3b2200955ecec4252427b3b1901298dcec8890157b3b1094a05e >>> ((i-1408)*42)) &&& 0x3ffffffffff)
            else
            ((0xcea45c980373a88954781cea21c995069d2329d016a746a52c05a9d1a4e600da746c02a6569d0895309ea746d2026369d0849d983a748ca0157a9d1a4c098da742137660a9d2200b55ea744252c27a9d1029d983cea211726169d2300a756a7421a9435a9d08693985a748804dd3a9d106e508ea7441b2a6173aa500951ea749404ca7a9d1b026295a7421299d0e9d254802dea746a600b569d08993742cea84074c5b3a98941316cea84051e369d1894b096a74613982369d182a6543d2d65200b9b4b592130a6d2d41b2429b4b5a2404e6d2d45b00a9b4b486d2066d2d69100b9b4b5a213066d2d41b2819b4b590122e6d2d41a04b9b4b5025b0a6d6c65200b9b5b192130a6d6c41b2429b5b1a2404e6d6c45b00a9b5b086d2066d6c69100b9b5b1a213066d6c41b2819b5b190122e6d6c41a04b9b5b1025b0a6ced44029c9b3b48481726ced41c2819b3b59480326 >>> ((i-1472)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 1599 then
            ((0xd2b2119427a9d620142dea752235027a9d48694983a758c050a7a9d5a01498ba7521b5260b4ada009995cac22305d5b2b1b240995cac4099437b2b1102674ba758da00c5a9d506a6303a758dc00a5a9d50726283a758c87025a9d6348078ca7541b982334a888c1756a7588070b5a9d488dc096d2a6c9026569d644802dea756d2026334a902650dea754242837a9d506ca984d2a44099d2e9d5a02650ba7521b9940a9d5a9002d6a7542429e0e9d5a226503a752127260e9d6201331ea752244c27a9d48693984a758c048c7a9d489120dea7521b4a6129d640122dea756c04a6329d48712983a758c02947a9d6401329ea756804e6329d48713982cab45c980372ac8954781cab21c995072ac845c985cab9402547b2ae101d316cab62504c5b2ae101478da7468094b5a9d086e5096a7468098b569d086e6095a742129437a9d2300a55ea744252837a9d1a01398d >>> ((i-1536)*42)) &&& 0x3ffffffffff)
            else
            ((0xa7691a00b569da421b095a764256c2329da4212743a768c049d329d88912743d6a8d101e335a90909783a766a4013369da3212744a76688953129d906e5284a768c8702569da44802dda766d2025329d88713942a768804cc769d9090a0dda7641b2a5135a909090dea7689b00c569da221c0d5a768c851d0b5a9b226054d6a41c9812e9d9b940294d6a6660142f5a9099c04ba7691b00a569da448074bd6a66300c5b5a992240d6a7641a903369da2214743d6a2230547a9d888dc095d6a4407262e9d9a02550ba766889540f5a998c050ed6a4237013a9da2213744a7642329d129d906a52c4d6a6d1026329da4213742a766c89540a9d907252c2a7641b942329d9090a743a768c070a569d886a5503a766a400b569da348074ca768da00c569d906a5303a768dc00a569d90725283a7688070b569da201374ca762244dd0a9d886e5502cec2119427b3b1a009995 >>> ((i-1600)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 1791 then
          (bif Nat.ble i 1727 then
            ((0xd2b4487660a9da370a015a768d2740329d9a95300ca768c87540b4ada225056d2b8880557b4ad848198da766244c2369da221c543a766242950e9d984a5303a7622549c0f4ada226055d2b44899d0a9d9a94050bd2b46500a7a9d9a9404cca768c049c369d908dc08da764246c2374ae2201756d2b6489425b4ad068198da76880713369d888d2744a7621a953129da201b50dd2b88025d5b4ad9025296d2b21a9415a9da401b295a7690049d2e9d8895b502d2b64098a574ac86a6055d2b21199d0a9d8895c4c2cad2240537b2b5101b98ccad8d101e332b50909783cad4242437b2b5b226054cad41c9812f2b5998050bcad4267012f2b598c0316cad6489035b2b488c151ecad4407262f2b598c050ecad4237013b2b5b44098ca768c0294769d8891309da766804e5329d8849c943a768c029c569d884a5703d6a2240537b5a9101b98ca762246c2569d9a0254cc >>> ((i-1664)*42)) &&& 0x3ffffffffff)
            else
            ((0xd6b6112a6129d9890a0d5d6b9122407a9d9b4a500cd6b6242425b5ad8489984a7689b014369d984a52c4d6b9112807b5ada46600ca7691b280569d9095c2c2a7621a4e5129da401329da769087530a9da368050dd6b4242427a9da221b544d6b691026329d9095c283d6b42404a7b5ad068198cd6b4097260b5ae224051ed6b46400a7b5ad168098cd6b8802547b5ac891205ed6b6404a6335ac845c982a7641b94c0a9da27002d5d6b91100a7b5ae421205ed6b6484a6135ad0689984a7691a013369d9095b284a7689b015329d9091d2c2cec648982573b1194a01ecec4487660b3b1a225056cec8880557b3b1848198dcec688981573b11226742cec46500a7b3b22201756cec6489425b3b1068198dcec88025d5b3b19025296cec21a9415b3b19026295cec21a981573b08466742a7668090b569d886e4095a7668094b529d886e5094d2b648982574ad194a01e >>> ((i-1728)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 1855 then
            ((0xd2d8d100a7b4b6321205ed2d6484a60f4b50689983d2d89100b7b4b6221305ed2d6484e60b4b506c9982d6c6894c09b5b116ca026a766a44c0375b2321109ed6c6884660f5b184812e6d6c6094c29a9d9895308cd6c6802539b5b1101b2a6d6c2126c19a9d906e408dd6c6402939b5b086814e6d6c2116c29b5b1a44098bd6c6112a60e9da221d503a766252940f5b108c909ea766a500b535b2348901ea768d2700369da321c542a768da015329d9091d283d6c8d100a7b5b2321205ed6c6484a60f5b10689983d6c89100b7b5b2221305ed6c6484e60b5b106c9982ced6112a6133b6448901eced6242425b3b58489984ced9112807b3b5a46600cced4242427b3b5a44098cced42404a7b3b5068198cced4097260b3b6224051eced46400a7b3b5168098cced8802547b3b4891205eced6404a6333b4845c982ced91100a7b3b6421205eced6484a6133b50689984 >>> ((i-1792)*42)) &&& 0x3ffffffffff)
            else
            ((0xab546400b7aad516c098cab542404b7aad506c198cab54407262ead6300951eab52244c17aad5902650bd2b41a9413b4ad9212985d2b41a26616ad6344070eab56640133aad5091b04eab58c025c5aad4891b056ab52116e612ad488c151eab52237015aad5901398cab52117260f4ae100a55eab58404cc7aad508c131eab54097260f4ac849d981ab58c90147aad5170098bab521c4e6074ae100a756d2b6099425aad6101c2d6ab562404b5aad58253984ab59002537aad590264ccab521199c0f4ae544029ed2b9484817b4ad9980295ab566601332ad5099b04cab542625c0f4ada266015d2b21299d06ad6425301eab545b98032ad486e6501d2d6894c09b4b516ca026d2d8c84427b4b5a211983d2d61204b9b4b582530a6d2d6802539b4b5101b2a6d2d2126c19b4b5900a4e6d2d21a0539b4b4845b0a6d2d6910262f4b5844a983d2d4232427b4b6348901e >>> ((i-1856)*42)) &&& 0x3ffffffffff))))))
  else
  (bif Nat.ble i 2879 then
    (bif Nat.ble i 2367 then
      (bif Nat.ble i 2111 then
        (bif Nat.ble i 1983 then
          ((0xab642370136ad908c9744d6b66400a5b5ae221c056ab642425d0ead99225503d6b6642805b5ad090a781ab68d170036ad9991300dab68c8715075ae1212784d6b61198a12ada17004cdab684875312ad989494c4d6b85c00a5b5ae148078cd6b61298132ad9895304cab68487540ead98949503d6b91a2405b5ae4212781d6b41a98c06ada445b00dab69086d506ad9095b301ab666400b56ad906e504cab691101b36ad909496c4ab69086c156ad992254c4ab68c025c56ad8891b055ab644095c2ead888c1715ab664095332ad88465703ab684071336ad989014cdab660995312ada101b50dab662305436ad98265503ab69096c056ad9195b00cab62256d406ada325c015ab64657002ead8895c4c1cec41a9413b3b19212985cec41a266173b2100a55ecec212766073b2100a756cec6099425b3b2544029ecec9484817b3b19980295cec689980573b084a6741 >>> ((i-1920)*42)) &&& 0x3ffffffffff)
          else
          (bif Nat.ble i 2047 then
            ((0xab68c901c56ad90265703d6b85200c7aada16c0315ab684870356ad989090d5d6b4642807aad916e500cd6b61206632ad989012d5d6b41c2a606ad9b46500cab66c895406ad907252c1d6b6242815aada16c050dab66244c136ada1213744ab661194b135ad94a600cab691b24056ad9995300cab69084dd06ad9095c2c1ab68c025476ad8891305dab64407252ead886e5054ab68c870156ada344074cab66c894152ad9072504bd6b6489940aada444074bab66650142ead9095c04bd6b6099940aada101c2d5ab622305476ad9901394cab62117250ead990242d5d6b8402947b5ad026409eab68404dd32ad908c174cab640991d0f5ada240994ab68c901d52ad998c0315ab664890356ad998c050dd6b41a98132ad999404ccab64256c132ad90949703ab646401d2f5ae225c016d6b21272606ad88913741ab621b95406ada344070dab666401336ad9091b04d >>> ((i-1984)*42)) &&& 0x3ffffffffff)
            else
            ((0xd6c41a9812ead99213944ab622405376ad990252d4d6c66300a5b5b2221b056ab685b01532ada121c543ab66242550eada17002d5d6c85200b7b5b2121309ed6c6122660f5b216c0296d6c84849e0f5b18466283ab641b94c06ada345d00cab68c875406ad9091d2c1d6c8d12807b5b1a213981d6c41b2a6075b23689016d6c8c849e075b106a62c1d6c4232817aad998c054cab642374132ad9990054bab64247412f5b1948098bced85200c7b3b5190a01eced612066333b5070a981ced6242815b3b594a600cced6489940b3b58266502ced8402947b3b5026409eced689026533b506a604cced8897005b3b4849c981ced66400a5b3b6221c056ced6642805b3b5090a781ced84849e133b58466284ced85c00a5b3b6148078cced612981333b64689016ced90849e073b506a6301ab68c901476ad919002ddab645b02532ad909012ddab641b06532ad9025c943 >>> ((i-2048)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 2239 then
          (bif Nat.ble i 2175 then
            ((0xd6c41a0662f5b1025b982af664094a52bd90265702af668894152bd99940294af689101c36bd90949702af641a90136bd99224542af666400a56bda221c055af689101d32bd906a504caf642425d0abd99225502af685a01532bda121c542d6c85a00b5b5b188ca056d6c8484de0b5b184662c2af685a01436bda121d502af688875406bd9091d281d6c89b2405b5b194a600bd6c8884de075b106e6281af688871506bd9095c281d2d6404ca9b4b48693066d2d8c044a7b4b48691983d2d6489930b4b506a604bd2d66300a5b4b6221b056d2d85200b7b4b6121309ed2d6122660f4b616c0296d2d84849e0f4b58466283d2d8d12807b4b5a213981d2d41b2a6074b63689016d2d8c849e074b506a62c1d2d4232817b4b5948098bd6c6404ca9b5b08693066d6c8c044a7b5b08691983ab68c045d32ad88911743ab64406e532ad886e4055d6c6489930aada421305d >>> ((i-2112)*42)) &&& 0x3ffffffffff)
            else
            ((0xd6c8402937abda100a715d6c21b4a606bd88912741d6c8486c25b5b188c9096af661190236bda1212744d6c8894c07b5b118ca01ed6c21a4e606bda225c015af645a94032bd886a5501d6c8404ca7b5b1848198bd6c6094e60abda101c295af662404a56bd98265502af6652940335b2348025ed6c45b0262abd9a900255af646401d2abd9a46500caf642429d06bd9a225501d6c42325e0abd98909542d6c85201e2f5b184a604baf685c00a56bd98949502d6c6632805b5b108ca781af641a94c075b2244078baf6891740335b1a46600bd6c68899306bd9a949014af690849d06bda245c00daf621a901575b118c029ed6c45a0262ebd886a5054af688874152bd99224095af688025d52bd88464742d6c8802537b5b088d205ed6c2116e60abda2009715af621195c0abda2240754af664090a56bd90264742d6c8890137abda2240715d6c42304a7b5b1901298b >>> ((i-2176)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 2303 then
            ((0xd2d8894c07b4b518ca01ed2d21a4e6074b6101329ed2d6120662f4b58253982d2d8d20097b4b516c098ad2d42325e0b4b6148078bd2d6129812f4b598ca016d2d42329e074b6244078bd2d6919802f4b5a2264c1d2d46300a7b4b5168098bd2d8802537b4b488d205ed2d2116e60b4b622404ded2d42304a7b4b5901298bd2d41a0662f4b5025b982d2d85a00b5b4b588ca056d2d8484de0b4b584662c2d2d89b2405b4b594a600bd2d8884de074b506e6281af688025476bd9901294caf62117250abda224051daf64097250abda221405daf642428176bd9948094caf66485250abd99212944af641a26512bd8891205daf691100a76bda421205daf666428056bd984a504caf645a02532bd98909095af685201d32bd9890a055d6c42204b7b5b1064a983af684870256bd9088174caf6419942335b210122deaf684049d335b0849b981af621295c06bd9090129d >>> ((i-2240)*42)) &&& 0x3ffffffffff)
            else
            ((0xa3625c083568d9204b744a3625309d135a406c2316d690122de128d896c2544a36252743135a404c231ed6900a5037b5a5c00b096d6948078c0f5a5b002316d6921c0835b5a5200b784d6921309e128d9b242544a36489743131b0074b096c6c013782371b0029e543a36681503368d917020cda366812d5128d9129d0c4a36713042374a4074b096d29013782374a4029e543a3670a0550e8d92741303a3625d5020f2ac005d316cab00151e373a8005d316cea00151e371b0029d0d6c6c01309e374a4029d0d6d2901309e368d5b042316a3525c0835a8d5204b784a3525309e131ac070254ec6b01c08d5b1ac029d116c6b00a51e173a4070254ea346c10953a8d1205d0cece901c08d5b3a4029d116ce900a51e168d1b042356a344812de168d094c2785d2d42204b7b4b5064a983d2d84048b7b4b4849b981d2d8402937b4b486d2981d2d8486c25b4b588c9096 >>> ((i-2304)*42)) &&& 0x3ffffffffff))))
      else
      (bif Nat.ble i 2623 then
        (bif Nat.ble i 2495 then
          (bif Nat.ble i 2431 then
            ((0xc6c2127433b1b0848b785c6c6c02953b1b1201d2cec6c2137423b1b084ca785d296802d53b4a486c254ed292127433b4a4848b785a3545b08c3a8d5a2540ced296c02953b4a5201d2ced292137423b4a484ca785a3549c04b3a8d5b25408ed2d68004b5b4b486c1096d2d44029e0f4b48481783af644029d12bd88481744af668005436bd9101c08dd6c68004b5b5b086c1096d6c44029e0f5b08481783af668005532bd9101d08ccec6800553b3b1101d08ecec44029e173b08481785a7668050b169d886d4085d2b6800553b4ad101d08ed2b44029e174ac8481785a766804cc169d88713085cad6c004c5b2b487010d6cad4402de132b484c1784d6a6c004c5b5a887010d6d6a4402de135a884c1784a366ca055131b406c2316c6d0122de131b404c231ec6d00a5037b1b5c00b096c6d48078c0f1b5b002316c6d21c0835b1b5200b784c6d21309e128d9b042315 >>> ((i-2368)*42)) &&& 0x3ffffffffff)
            else
            ((0xcab44074c3b2ac870154ecab20951e173a9101d30ea746802d53a9d086c254ea742127433a9d0848b785cea21c0553b3a88254785a746c02953a9d1201d2cea742137423a9d084ca785cac24074b5b2b0901378dd2a24074b5b4a8901378dcab24074c5b2ac901478dcea24074c5b3a8901478dc6d01c28b5b1b404ca78cc6d21b08c5b1b4848b784c6d6802cc5b1b4870b096c6d20a51e0f5a4070a2d6d6901329e328d9b04a54ca3648174b328d894dd08ca3625c2950f5a486c2316d692122de128d916c230da36689503368d9a24b544d696802cc5b5a4870b096d6920a51e0e8d9a4c130da3645c2c2368d9129d303c6c00a74b5b1b0029378dd2900a74b5b4a4029378da366ca054368d927012cda3625c4c2368d8929d503c6b00a74c5b1ac029478dce900a74c5b3a4029478da366ca501368d9270b04da3625c2d50a8d894dd302c6c6802d53b1b086c254e >>> ((i-2432)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 2559 then
            ((0xa3545c2c25a8d51294783c6a01c2d55b1a804dd316c6a01351e368d1a04b556a3444a7435a8d114c278dca901c2d55b2a404dd316ca901351e368d1b281556a342537425a8d124c178dab621b05436ad9101c2cdab62094dd12ad887012d5ab644074b32ad8825d503d2d44028b7b4b484812ded2d2094c27a9d9c00a2d5a7621d4c2329d8874a503d6c44028b7b5b084812ded6c2094c27b3b5100a31eced21204c7b5ad100a31ed6b21204c7b3b0825d096cec44029e373b0848178da7668050b369d886d408da7621274c0f4ac825d096d2b44029e374ac848178da766c0294369d8871308da7621274b132b486c1316cad2097035b2b48253784cad21c04b5b2b484c178ccad20951e0f5a886c1316d6a2097035b5a88253784a766804cc369d8849c0cda7621b295129d9b00a54cd6a21c04b5b5a884c178cd6a20951e0e9d9201d2cca76213742329d8870a543 >>> ((i-2496)*42)) &&& 0x3ffffffffff)
            else
            ((0xa366ca054568d9170b095a36453742328d9129d503c6d48050b7b1b484d409ec6d6804cc5b1b4849c0d6c6d6c02945b1b48713096c6d2124de135a520142ded692135027a8d927012d5a366c9502568d924c174ca3648951d0f5a5a013316d692127035a8d9149c0cda366894d5128d916ca544d696c02945b5a48713096d692124de128d9b48150da3645c4c2368d9149d2c4cab21c0555b2ad101d316cab44051e373a88701556cea44074c5b3a9101478dc6c6c02955b1b1201d2d6c6c2137425b1b1a00b556c6c21b0955b1b0849d0d6a3549c04b5b4a5b00a556d2948074b5b4a484dd096a3549305e328d52254783d296802d55b4a486c2556d292127435a8d516c2316c6b01274c5b1ac049478dce901274c5b3a4049478da356d204c5a8d5b254096a354522de128d5a2540d6a3545c2835a8d514ca784a356ca5015a8d5270b056a3525351e0a8d5a4c1316 >>> ((i-2560)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 2751 then
          (bif Nat.ble i 2687 then
            ((0xa3368174c5a8cda05478da3345c09e368cd129d784ca96c074c5b2a4871d0d6ca96c051e372a484dd784a3349c05e368cd225d784cec41205e373b1900a556cec4097425b4ad048178dab56404cc5aad506c1316ab54097035aad50253784d2b6402955b4ad025d096ab564050b5aad507012d6ab541305e32ad50254783cad6404cc5b2b506c1316cad4097035b2b50253784cad64050b5b2b507012d6cad41305e332b50254783d6a6404cc5b5a906c1316d6a4097035b5a90253784a76412703369d906ca544d6a64050b5b5a907012d6d6a41305e335a90254783a76413742329d9070a543ced4402947b3b4848151ed6b4402947b5ac848151ecec44029e573b08481795d2b44029e574ac8481795a3671204b568d9c253095a3645d4c2328d9174a503cad4402d47b2b484c151ed6a4402d47b5a884c151ecac4402de572b084c1795d2a4402de574a884c1795 >>> ((i-2624)*42)) &&& 0x3ffffffffff)
            else
            ((0xd6a6c90147b5a917002ded6a21c4c17b1b5a01331ec6d2127037b1b406ca51ec6d01270b7b1b5b48078cc6d21c4de0b1b5a01c2d6c6d21b7025b1b5a01378cc6d21271e0e8d9a05c2d5a3625b702568d9a05374ca3625271d0f5a5a01331ed692127037a8d9a6c1315a36689703575a406ca51ed6901270b7a8d916dc08da366894dd128d916ca744d696d201e335a48713782a366dc281568d9b49d04ca366c97540a8d9171d2c2d6968070b5b5a486dc096d696804de335a4849c783a3669b055328d9a25c543c6c68074b5b1b086dd096c6c6804de371b0849d783d2968074b5b4a486dd096d296804de374a4849d783a3669b054368d9a25d503cab64074c5b2ad901478dcab41c05e372ad025d784a3565c2c25a8d5948b784cea64074c5b3a9901478dcea41c05e373a9025d784a3565c2835a8d594ca784c6a6c074c5b1a8871d0d6c6a6c051e371a884dd784 >>> ((i-2688)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 2815 then
            ((0xa3691374a068d9b954281c6b02429e571ac04a578cce902429e573a404a578ccab609995132ae425d016a3585c2c25a8d6148b784cea609995128d6170a0d6a3585329e128d644ca781a3569398c073aa425d016a359122de068d5b4a6301c6b9087425b1ad099d08cc6b6a40153b1ada226544ce99087425b3a5099d08cce96a40153b3a5a226544a359096c25a8d5a2664c4a356a42435a8d5b46608ca348d109e368d12949783a336a55013a8cd999408da33466742328cda90154eced4097027b3b5900a51eced21a0547b3b4845c09ed6b4097027aad906c174cab640971d0f5ad900a51ed6b21a0547b5ac845c09eab664070b56ad9901374cab621171d0e9d9a01c2d5a7621b702569d9a01374ca7621271d0f3b1100a75ecec21205d7b4ad100a75ed2b21205d7b2b486c151ecad44070b7b2b5b24051ecad45c00b7b2b4871305ed6a21b0547b5a9101c2de >>> ((i-2752)*42)) &&& 0x3ffffffffff)
            else
            ((0xcac8404de372b18266543cac95100b7b2b2521305ecac66600b572b10989743cac8d101d3b2b106e504ecac6484e6172b106c9985cac8c97405b2b116e600dcac2254de072b086e6541d2a640993368da46814cdd2a4252c17a8da270b055d2a653026368d994e5302d2a2256c15a8d9195b284d2a2117660f4aa300955ed2a84074b5b4a989412d6d2a8404de374a98266543a3685c4c2368da170a543d2a95100b7b4aa521305ed2a66600b574a90989743a3695a4c1328da5689503d2a8d101d3b4a906e504ed2a6484e6174a906c9985a368d170a168d99913285d2a8c97405b4a916e600dd2a2254de074a886e6541a368d274c068d9a953301cab9087415b2ae444078dcab42525e132ad9226544a368da04c568d91725283a3685a503368da168b544a3685b502368da16ca544cea9087415b3aa444078dcea42525e133a99226544a3691274b068d9a9542c1 >>> ((i-2816)*42)) &&& 0x3ffffffffff)))))
    else
    (bif Nat.ble i 3391 then
      (bif Nat.ble i 3135 then
        (bif Nat.ble i 3007 then
          (bif Nat.ble i 2943 then
            ((0xcea66500c5a9d2321d096a748d201e369d106e608dcea41c981369d1a9402d6a7442529e0e9d1a226543a748da0153a9d23212785a7441a98b173a9990054ecea4247413b3a90909785a7489b0153a9d22213785a7441b98a169d256c0296a7494849e0e9d1099d283cea95101e333a9998054ccea426741329d256802d6a749484de0a9d1099d2c2a746252835a9d184a60cda746e52805a9d1b4a600dced6880549b3b5121c0a6d6b6880549b5ad121c0a6cec42625d0b3b2244074ecec8887415b3b2244078dcec42525e0b3b19226542a368dc04a568d916a5303a3695b481328da56c9502d2b42625d0a8da571204ba3695c2530a8da245b305a3666348c174ae244074ea3689170b168d999122c5d2b8887415b4ae244078dd2b42525e0b4ad9226542cac640993372b1094b05ecac653026372b0895b056cac2117660f2b2300955ecac84074b5b2b189412d6 >>> ((i-2880)*42)) &&& 0x3ffffffffff)
            else
            ((0xa7695a013329da521c4c2a76888713169d908dc285a768886d4169d9091b285cec66500a5b3b106a604dcec6652805b3b194a600dcec6252815b3b184a604dd2b66500a5a9d6448078ba7542329e134ad06a604da7591b2805b4ad994a016d2b652980369d6370a016a7561298b134ad894a056d2b612981369d584a6303a7589c00b5a9d624c078ca7588851e0e9d63214782a754242de0a9d506e6302cab6650143b2ad095c04ecab666014372ad099c04da7589b00c5a9d6221c0d6a759086c25a9d6368050ea758c849e133a9994050ecea4257013a9d626c050ea758884de129d5a2264c4a756c89940a9d507262c2a7590849e0e9d5099c283cea666014373a9099c04da759084de0a9d5099c2c2a7591a00b5a9d506a62c4a7591b00a5a9d506e6284cab66500c5b2ad072604dcab6640153b2ad091d04ecab42425e172ae544078ccab666015332ad099d04c >>> ((i-2944)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 3071 then
            ((0xcea21d04c5b3a9101e30dcea209795128d9b48130da366c9502368d9b24a544a3569304c3a8d5170a0cea356d204c3a8d5170b08eaf666448036bd9895204caf661194232bd9a909015ab68c874152ad99224543cec6a52405b3b1a46600dcec688995073b2121d096cec6252425b3b1846608dab58c87015aad6344078cab541b98132ad599002d6ab542425e0ead59226503ab591b2405aad64213781ab541b98c074ada949016d2b691980374ada226541ab58dc2405aad63214781ab541c98b06ad617002d6ab58484de12ad584662c4d2b8487425b4ad8949096d2b61198236ad616c0316ab584851e0ead58466303ab56630143aad508dc04eab56660142ead5099c04ba76423742329d9a90054bced89101e333b5846608cced6a42405b3b50909782d6b89101e335ad846608cd6b6a42405b5ad0909782a764242dd0a9da24c074ca7695a0142e9da521b502 >>> ((i-3008)*42)) &&& 0x3ffffffffff)
            else
            ((0xa334899447a8cd225c985a3370a066572a5c00b995a339490947a8cdc242995a3364a9445a8cd9294985ca99004cd7b2a4895311ea3391204d7a8cd194a11eca97004e6372a48753984a33712066368cd174a984a3394a5017a8cdc2a6055a7641b502369d9049d2c4a7641c4c2369d9049d303cec6890155b3b0849d056cec45201e374ada240556d2b2127415b4ad148078dcac21b0555b2b1101d2d6cac4404de372b1b240556cac2137415b2b114c078dd2a21b0555b4a9101d2d6d2a4404de374a9b240556d2a2137415b4a914c078da366895150e8d9170a543a3645274c0e8d9b254542a3645c2d50a8d914dd302cac2097435b2b1100b78dcac21305e372b087412d6cac44078b372b0825e543d2a2097435b4a9100b78dd2a21305e374a887412d6d2a44078b374a8825e543a3671204b368d9c25308da367092950f2ac8741316cab44078c372ac825e544 >>> ((i-3072)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 3263 then
          (bif Nat.ble i 3199 then
            ((0xce921d9940a8d117662c2ce942429e173a65700296ce995201e328d1199d283ce994a0147a8d2529305ec6a8c050d7b1a88754983c6a8c051d3b1a907250cec6a41c2e6171aa54c031ec6a6e600c571a88994743a3488174b5b2a6301435ea348d204d7a8d1194a0deca921d5260e8d1b48198da3445d2a60f2a6301474eca941c9433b2a5070b985a348d109d3a8d1a4650cea346912e6172a654c031eca96e600c572a48994743a349532427a8d1b989095a344a625d0e8d216c254ea348527433a8d2148b785a348917433a8d2244b785a3425b9950a8d254c9782a346e62550a8d254ca781a346e6295068d1299d2c1c6a2139447b1a9c00b995c6a9004cd7b1a8895311ec6a7004e6371a88753984a332640957a8cd206531ea33481726368cc994251ea3325c0a6568cd205d98ca3326409d5a8cda065316a3325c982568cd206674ca3344a9447b2a484e511e >>> ((i-3136)*42)) &&& 0x3ffffffffff)
            else
            ((0xc6c6a6013371b1095b08ed296a6013368d5a9894c4d294256c23a8d6445b08ec6b40a766131ae428055ece940a766128d59293984ce990a0157a8d6429305ec6a2245437b1a886d5984c6a90054b7b1a9b01598ca358814de332a489150deca921b566132a640152deca96c0566328d616c2316a3584a7035a8d61293784a352644de0a8d64293781a356ca994068d527262c1cab9487015b2ad9226505cea9487015b3a99226505c6b40a726171ae201c356c6b88051d3b1ad072508ec6b41c2a6171ae548031ec6b6a600c571ac8994742c6b41a98c171ae501278cc6b22449e171ac8766502c6b42429e171ae5700296c6b95201e331ae528051ece940a726168d19293985ce988070d5a8d226c1356ce988051d3b3a5072508ece941c2a6173a6548031ece96a600c573a48994742ce941a98c168d2368154ece994049e328d25252783ce922449e168d23252785 >>> ((i-3200)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 3327 then
            ((0xd6922309c5b5a486a40d6a3646309c368d916a40cda3645a2e5135a488c251ed692129037a8d9948b944d696c098a535a5202670ba366e504a528d9294170ba362654dc0b5a642804ded696ca026535a5270098ba366ca941528d9272504ba3625c9530b5a5b00a994d694807262e8d8995c4c2c6c0252937b1b0049d98bc6c0232957b1b0049b98dd290252937b4a4049d98bd290232957b4a4049b98dc6b01a94c5b1ac069498dc6b02550a7b1ac0726295ce901a94c5b3a4069498dce902550a7b3a40726295a3685c08b568da14c274ca3684a51d0e8da170b095a36853742328da129d503a366652d40a8da3294741a364a42dd068d926e5301a36893701368da329c541a366a42d5068d9a4e5301cac666013372b1095b04ed2a666013368d5998a4c4d2a4256c13a8d6449b04ea3591a2c15a8d6444b782a356662d40a8d624dc04ea3589325e128d594e6284 >>> ((i-3264)*42)) &&& 0x3ffffffffff)
            else
            ((0xa36689913168d916e4285a368d225c168d9a9094c5a364646ca168da449b04dced45c00a9b3b48712066ced64048c9b3b50681326d6b45c00a9b5ac8712066d6b64048c9b5ad0681326a3691a0552e8da445d08ba366655022e8d9a8d404da366a3255128d918dd284cad6402d49b2b4845c0e6cad6c02549b2b484dc066d6a6402d49b5a8845c0e6d6a6c02549b5a884dc066a3689c243568da245d0cca36665483328d9b91204da366e42550a8d9b465302c6d40a6e6131b484e6702c6d42308c7b1b502a40dec6d8802dc5b1b488c2716c6d21a9035b1b488c251ec6d2129037b1b5b026294c6d48099c2f1b642804dec6d6ca026531b5270098bc6d6c02a6531b5201c98bd6940a6e6128da205b315d6921399c0a8da44c129da368814dc368da429305da368816d4368da44ca05dd6942308c7b5a502a40dea3666308c568d992a40d5a3664a4e5135a6200b716 >>> ((i-3328)*42)) &&& 0x3ffffffffff))))
      else
      (bif Nat.ble i 3647 then
        (bif Nat.ble i 3519 then
          (bif Nat.ble i 3455 then
            ((0xd6b41c98a06ada3709015d6b4192a612ad906652c4d6b68852606ada3214741d6b84029c5aada101370dd6b85a00c5b5ae121c096ab661194c0f5ada226501cec85201e373b1094a781d2b85201e374ad094a781d2d88044b7b4b488d109ed2d6804662f4b486d1982a769084c2769d9a213944a7695b00a529da548070ba769484dc0b5b220112ded6c2234427b5b1a01198bd6c21b4660a9da2213705a7642329c169d906a42c5ced21199c0b3b62009716d6b21199c0a9d88953702d6b88025c5a9da201370da7689c013369da221d4c4a76625293129da449b00da769086d50a9d9095b302cad6242c15b2b594e600cd6a6242c15a9d9890b542d6a653980329da24dd00ccac6252c15b2b194e600dd2a6252c15a9d9894b502d2a653980369da24dc00da3695a04b528da525b094a3694949c0e8da56814cca369516c2328da544a703a36665293128da3252705 >>> ((i-3392)*42)) &&& 0x3ffffffffff)
            else
            ((0xd2d8406ca5b4b588c1296d2d6094a60f4b6325201ed2d45a9802f4b486a64c1ab691100b76ad906c9944d6c2194a60ead888dc055ab62199540f5b2301225eab68c070956ad9902550bab68406d532ad988c154cab66099150f5b2101b296d6c62304a5b5b18252983ab68c974052ad9191d00bab6224753075b2325201ed6c45a9802f5b086a64c1ab69117402eada421d4c1ab695b24052ada545c00bab694871306ada121b505ab662325416ad984642c5ab68486d512ad988c9544ced21299c073b6121409eced84070a5b3b58901296ced6094a6133b6425201eced45a980333b486a6501ced9120097b3b50726281ced4192a6133b5a214981ced84029c5b3b61680316ced8487025b3b5a226501d6b21299c06ad88953701d6b8485027aada1214743d6b84070a5b5ad8901296d6b6094a6135ae425201ed6b45a980335ac86a6501d6b9120097aada46c0255 >>> ((i-3456)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 3583 then
            ((0xc6a01d5033b1a8074b584c6a01378d132a407540ceca901d2d6132a404de344a356815033a8d5a04b584a3544a783131ac071508ec6b01c296173a4071508ece901c296168d1b05508ea346c1296168d1205e2c5a34253782171a807150cec6a01c2d6171a804de305ca901c5433b2a4070b585ca901378c168d1a0550cea346812d6168d1129e0c5d2d2220537b4b5101b98ad2d2224c17b4b48653982d2d8804c97b4b5901398aaf644090a76bd884a405daf668026552bd8846409daf66402a552bd88681954af646400a76bd9a240954af640990276bd9068194caf684029d52bd88881754d6c2220537abd88881715af644091d2abd884a4741d6c4406e62abd9102570aaf684049c36bd9088170daf646501c2abd88952701d6c2224c17b5b08653982af622270156bd88665502d6c8804c97b5b1901398aaf688070956bd9902550ad2d2194a60f4b6301225e >>> ((i-3520)*42)) &&& 0x3ffffffffff)
            else
            ((0xc6b20a51e173a5a01434ece921d5023b3a48294785a3469304d3a8d1174b08ea3444a2de171a9b00c54ec6a21c0d53b1a884dd10ec6a21331e168cda04c54ea3344a7443a8cd128c785ca96c03153b2a4870354eca92137443b2a484cc785a334897443a8cd224c785d2d48004b7b4b484c109ed6c48004b7b5b084c109ea766c0502369d9b00a544a7648074b129d884dd084cad21405e0f5a88501783a764c0742329d9c00a543a762147420f3b5200131eced2405027b5ad200131ed6b2405027b2b5c0012d6cad4c005e332b49014783d6a70004b5b5a9300178cd6a24051e0e8d9374108ccab01d04c5b2ac050178dcab00955e128d9a5010cda36689543128d9174a0c4cea01d04c5b3a8050178dcea00955e128d9b50108da366c9542128d9174b084c6b01d5023b1ac074a584ce901d5023b3a4074a584a356c15023a8d5b04a584a3548178b128d494de084 >>> ((i-3584)*42)) &&& 0x3ffffffffff)))
        else
        (bif Nat.ble i 3775 then
          (bif Nat.ble i 3711 then
            ((0xa3370a0555a8cd1702356a3344a7445a8cd1294785ca97002d55a8cdc242556ca96c050d5b2a484dd116ca921351e168cd2701356a334897445a8cd2254785d2d21129e0f4b5900a2d6d2d21a04b5b4b48253782af621129d12bd8825c095af644029d32bd8848174caf6211702375b0844a783af621174232bd9900a54caf621a05532bd8825c542d6c64028b5b5b086812d6d6c2094de0abd9900a50daf621a05436bd8825d502a3675204b328d9d25308ca367492940e8d9174a2c4ced2095027b5ac825409ea3645d28c0f2b5100b31ecad21304c7b2b482540ded6a4402cc7b5a884c131ed6a2095037b2b08255783d2a20955e0e8d9a255303c6d20a4de131b4829c0d6d6920a4de128d9a05330dd6920a7035a8d9129c0cda3644a2dd131ada01530ec6b21c5423b1ac8295784ce968054c3b3a4871508ece920a55e128d5128b784c6b68050d3b1ac875408e >>> ((i-3648)*42)) &&& 0x3ffffffffff)
            else
            ((0xa3569c04b5a8d5a4c178ca3568951e0e8d5170a783d2d64048b5b4b506812d6d2d4096c25b4b50252783af640949d12bd9901250daf641a054375b190122d6d6c41a04b5b5b1025b096d6c40949e0ebd9901254caf641a055333b5900a516ced41c2815b3b5044a784d6b6402945b5ad070a056d6b41129e12ad9901350dab641c4c136ad9045d2c4ced6802545b3b50709096ced41225e135ada009516d6b41c2425b5ad0489784a766804d4372b1b009556d2a6c02555a8d9b489544c6d6802d45b1b486c2516a366814d4375a5a00b516d6921b0945a8d916c250da364522dd131b006ca556c6c01274b5b1b0049378dd2901b2955b4a4049d2d6d290124de371ac070a556a366d2501373a4070a556a36693501368d9b294541a3649c2d5068d924dd301c6a7002d55b1a9b014356c6a2137445b1a884d4785a3368150d5a8cc9702556a3348174c5a8cd205478d >>> ((i-3712)*42)) &&& 0x3ffffffffff))
          else
          (bif Nat.ble i 3839 then
            ((0xd2d41b2427b5b194802ded6c6484c27b5b106c909eab665b01436ad99213744ab641b25d133b5921409eced41c2427b5ad921409ed6b41c2427aad997002d5ab665301d32ad99214743ab641c25d0f4b5a4402ded2d6884c17b4b506ca05ed6c69100b7b5b1a21305ed6c41b2817a9d9a6c050da766884dd129d906ca744ced6885017b3b5070a05ed6b6885017b5ad070a05ea7669c00b569d9a4c074ca7668851d0e9d9070a743cec6802557b3b1101d29ecec2127417a8d9a6d404da3669b255128d916dd284d2b6802557b4ad101d29ed2b2127417a8d9a71304da3669c2550e8d9171d283c6c6c029e574a5b00a795a3649c7412f1ac070a795c6b01275e333a4070a795ce901275e331b1b01d296c6c48075e2f1b084dd782d296c074a5b4a5201d78bd2921375e0a8d5b701296a3549c05e2e8d5b254782c6a01c74b5b1a804dd78cca901c74b5b2a404dd78c >>> ((i-3776)*42)) &&& 0x3ffffffffff)
            else
            ((0xd2d65200b7b4b5921309e >>> ((i-3840)*42)) &&& 0x3ffffffffff)))))))
def unfoldDeck (z : Nat) : Nat :=
  matchingRow z + (matchingRow (z >>> 12) <<< 42) +
  (matchingRow (z >>> 24) <<< 84) + (matchingRow (z >>> 36) <<< 126) +
  (matchingRow (z >>> 48) <<< 168) + (matchingRow (z >>> 60) <<< 210)
end J.Cut.Ordered
namespace J.Cut.Ordered.Two
open Orbit
def cell (z : Nat) : Fin 7 := ⟨z%7,Nat.mod_lt _ (by decide)⟩
def edge (z : Nat) : Edge :=
  (cell (z%8),cell ((z >>> 3)%8),cell ((z >>> 6)%8),cell ((z >>> 9)%8))
def record (n a b t : Nat) : Template :=
  ⟨(2,n,a,b), (List.range (11-n/2)).map fun j => edge (t >>> (12*j))⟩
def batch0 : List Template := [
record 3 0x488d333e8e4b1c84c26820c05d638 0x104d2a12f27977bc 0xd9dcd82589086c8a88448500280a40,
record 3 0x315a78d249362ed957de1190bb5f0 0x1f321f03b59b6dc8 0xd958708d02509080c8c88a48700a80,
record 3 0x1d1ade94c733cb230109e9998d590 0x2104f375a58d2934 0xd8d270a980581086c88884488c0a40,
record 5 0x203195fa9288e1d4f798ff5e6fc1e 0x399a3335ca722a0080c5673bb611d00 0xd8d2708589080c8a88648500a40,
record 5 0x1b58180029cf592ac8a7e909ad25a0 0x399685ee060c18cd8c8ed812b0521a2 0xd8d270918a580c8488ac0880440,
record 5 0x1a15cca779c81685c85e8c4270ec9a 0x3392121ab4a0abd645f42d5824985f4 0xd854a0cd82586c8a88848300a40,
record 5 0x23b81710982c42b3990cdd82ef0772 0x3f089193998e928f155f0b404abc80c 0xd8d9012681086c8448d00280640,
record 3 0x95e8c51cf600d8af72b24cfb4b160 0x14c7a4818b2437ab 0xd85530270b204a06606c84c0880a40,
record 3 0x22981646373c94340fdc93ff2bd92e 0x14ca20e679ea9a0a 0xd859102d0090a50488648300c80840,
record 3 0x3402062e4e47dec30173a6e358e1c 0x1258f12d5333d878 0xd953284a8c682606c8088b00c80640,
record 3 0x95b85b59b26a337cee05771e90b9e 0x14984c1e8d25edcd 0xd85660910290a506c8c88048b004c0,
record 3 0x22e750e11bc4c1cf46a29bba6bea38 0x1425a1b1a6e4cbc2 0xd852709282e8668708488d00680440,
record 3 0xbb05f30f9d3568bfe23467389abd2 0x1d227a32bd22ec7e 0xd954a80a0908ac8c886482c0a80840,
record 3 0x34a3644af4d6a30745a690126228e 0x12235dc794ef56fe 0xd95b306f0260ac8488c48300680440,
record 3 0x25ca349f2cb6e4c06a4d48a203b24 0x2107142502238d53 0xd8dd09928ae04a06d0050300a80840,
record 3 0x1d1ade94c73c9db3158ada1e6a38a 0x2104e502fdf66008 0xd8d2706d00509084c80886488c0a40,
record 5 0x95e8c4732a9b9629e4e3d55899774 0x399a3335ca722a00601acbaa67973ac 0xd852708589080c8a88648500a40,
record 3 0x15acdf7cfb6e4f7c3dc2816a9ee29e 0x215378c7f9e7ccac 0xd9d6a8060110ad0c902508c0280a40,
record 5 0xca1323116cd02a02afe8e4a67eef4 0x399685ee060c18cd4cdbc250f0e310b 0xd9d270918a580c8488ac0880440,
record 3 0x132bfb97c13f4fa0810bffb68ab0dc 0x1f2e51f350d92eb2 0xd8d060ad0250908a88c488c0680a40,
record 3 0x151fcbfd122bae88ebc1454c36a908 0x126b9eaa3f9d9ca5 0xd9dce88d0a902506c8088700880c40,
record 5 0xda5be59fba8c0e3ac8ed564073570 0x3f089193998e928f5b9aa68580440e7 0xda59012681086c8448d00280640,
record 5 0xd2920fc11a89b473f78ce6723fbba 0x3f0f67b5fcb1257158551a9e8bbc680 0xd9d260b100c8488a48cc0680440,
record 3 0x1dfe9536201f6e7c4d927cfaecf1c 0x1cbb0179401696d3 0xd8d7200d0b088c8488c48ac0280440,
record 5 0x40373f0dd685cd8245de06d58d038 0x3392121ab4a0abd66840ea4a5099159 0xd9d4a0cd82586c8a88848300a40,
record 5 0x524e9aea31fc0f7c8425552388138 0x399db189ad064138a91fcb650f29b57 0xda54e0aa02600c8488c48d00680,
record 5 0x20319603b445dff364a286a5f6812 0x3fe82c93c84e62beb42924b53e9d2a8 0xd8d2700a84a06607008c0280a40,
record 5 0x203361ad9d3bc550833d012ec391c 0x3950d66bbe52a22e776df00f1eb2d51 0xd8d918098b106d0050300ac0c40,
record 5 0x12077f5bbbadc08cd322eb47a93286 0x44caa9b797cea9d4200c5254f0740fd 0xd85aa0260b08cc8488300680c40,
record 3 0x907799225f09c4c4953a863f49752 0x18d8c0b23dbdacf7 0xd852b02684986d0c900507008c0a80,
record 5 0xcfc4db7a3dbf5187b7c425f65f872 0x3907488ba3e3b1107af026558197ebf 0xd9dca00609084c8a48d00680440,
record 3 0x1ac40159585cac662885dd9efaa30 0x1f48bd19ef6aaebf 0xd8d0b14a0a98258d086c8500880640]
def batch32 : List Template := [
record 5 0x1f0635d4a87eb0bcca6ddcdf72539c 0x39507ada7b0ea38dd5dc9a735ac623e 0xda56e8ce02600c8488300a80440,
record 5 0x2031962ca79eb699d33739cf7675a 0x3fe82c7b0f8aac80474c17019247fae 0xd8d4988586c8c88048700280a40,
record 3 0x203196407ce42d41e49fa38e63ec4 0x1ec495cc0ff355d2 0xd8d2701086c8a888487008c0480a40,
record 3 0xc54520d917c94b5e862b9c37bc400 0xe0683bea9765460 0xd9d6b04e80a82681204a0300cc0a40,
record 3 0x57cc957b627bd3f4eb5f22101bb9e 0x232ff6a21050a320 0xda5c607102509084c8688ac0280640,
record 5 0x1ed7418ae429bcd4b598ba89864768 0x45ecc7501bd8c45da121ed0a24bdd09 0xda5aa02606c8088c483004c0640,
record 3 0xbecc61df1df2c5dbeac5b28a70aa6 0xc50e4c27e56f8d1 0xd954b08902506c8a88848b002c0640,
record 3 0x3fa0a21f49873657aa5ad60acdfee 0x21242e276ec60b50 0xd9dca02603106d00505008c0280a40,
record 3 0x2b84e4158fe8397ca5cdced31fc4a 0x12580d9f837aec74 0xd954b02589080c8688a48300a80440,
record 5 0x1bb33386b6de4ba319259d1eab2f1e 0x3907488ba3e3b110bf89a039d999589 0xd8dca00609084c8a48d00680440,
record 5 0x2031966471bb902fa0e1baaff2746 0x3950d4190462cab37d213b528fc01ae 0xd8d5302706606d0a904c0280a40,
record 3 0x95e8c4dd09d9053aaca0662715be8 0x14cc7093312d9633 0xd856b02706d0a908509084c0280a40,
record 5 0x907b6d62d83a673a7a22b623808b2 0x3950d6202d2015795e954deb8a03140 0xd85660a982586d0a50500cc0280,
record 5 0x2031960290143c0d411e19edb1f52 0x4636530ddd450997c1c12dfec6b98af 0xd8d5206e0060908cc8a888c0a40,
record 3 0x12011c254ce0ecebc507531eda09fe 0x190d6430aa00a51a 0xd85ab0470260d08ac84882c0680a40,
record 5 0x1ac448485941317463e9788462c7c 0x3950d6202d2015793c4890f95e025db 0xd8d660a982586d0a50500cc0280,
record 3 0x95ea8fe045458987a6ec24df5e086 0x12a8d594ec7bb02c 0xd858a80d85086c8a88048700280c40,
record 5 0x1be006cb24aaf1d1dd222926693266 0x3f0f67b5fcb125719b4c73220637b39 0xd8d260b100c8488a48cc0680440,
record 5 0x1c87c908cef13f9be6cb850ff60c0e 0x390777631642b6f57c083dd6f146568 0xd959282e8258108488848cc0440,
record 5 0x9885cda72eb3eada925daa91be2ec 0x3302d8b292f6e6f786802dfe0b626eb 0xd85c89b184989106503004c0840,
record 3 0x2b86f52ff03e0285a21430babb114 0x2122c444faab4568 0xd952a00d88982588c8488c48300ac0,
record 3 0x473a0d88fc70a9171e5bdc8c34748 0x1ef91afc280ac999 0xd9d8682506c8c880483004c0680a40,
record 5 0x95e8c47b2826f0622e68efe7dbaa8 0x4636530ddd450997a116926d783ef5b 0xd855206e0060908cc8a888c0a40,
record 3 0x3a2ef0e14c1e1b027d2d82513b68f6 0x21255d8f2e62e2b1 0xda5918cd86d00907084880482c0a80,
record 3 0x2031966471c650e4dca557e4a8372 0x1f01c13099a4c410 0xd8d8f0a90050cc84886483004c0a40,
record 3 0x2b84e4da52f3e991379be9a4d85da 0xbfda1185636a2d2 0xd954b0870890250b086c8300a80640,
record 5 0x2661a8bc31f3eea1566e16267a5d12 0x39507ada7b0ea38d709884fdb44a220 0xd9d6e8ce02600c8488300a80440,
record 3 0x972456cb072e1e72f63bdc9006f80 0x14cc622093be7d76 0xd854989100d06c8a88448300680c40,
record 3 0x3a2a3e50567e7bca1ea8f3d4b5d594 0x19317a286ec30bd0 0xd859180d8c58cd0b08488048700280,
record 5 0x131dfca8b862a5849661e1785de3a2 0x3302ae0245842dcf670070112760f7a 0xd8d0a88680e09184d8058300c80,
record 5 0x98b42e931eef4b6af927375f748a4 0x4b154f6d645e39882e744fdcf3f49c5 0xd854706e0a60b100d0250680840,
record 3 0x38b6ed56a92b44359301a9eecbcb8 0xdd2a848f4452e07 0xd954a8868898d086c80485002c0c80]
def batch64 : List Template := [
record 3 0x1633cef89bbd536ccc84d85fb3e852 0x1ca4c5bc2ceeade8 0xda5d201189084c8088648ac0680440,
record 3 0x4c3a43df9bf0aad8ebc62ff943078 0x234a47b58831876d 0xd9d928d102508c84887002c0a80440,
record 5 0x48997b277d9862749964123d0b0cc 0x3348b51decd6aef69373814d902aed1 0xd9daa02609100d0a50cc0280640,
record 3 0x33f3ad4efe7d2c91c6c1309c0a8e0 0x1d127a5d5bf4b674 0xd954b06a8ce02606c8888448300a80,
record 3 0x93838f33660b898f86f315e8357d4 0x128d812a9579565c 0xd858d8258b08488048700ac0c80440,
record 3 0x11f706240c36edf24b6c493d198cb0 0x1497efb8c6281b84 0xd853284a80682606c8a88500c80640,
record 3 0xd8ee1ec8badde9702606e6eea056e 0x105fd34bf24a392c 0xda5d20918110ad02507002c0a80440,
record 3 0x127d46c066591fb29da4b18dcf5774 0x1ab59a65200525a7 0xd8d918098c586c8888d004c0a80640,
record 3 0x609f84b2a23ba56f344218dc77302 0x215c210cc278e502 0xda50e8c686d0ac8488848d00280440,
record 5 0xd92d1794fac1d0d13801e17e182d0 0x4b18a8f9c8233936b8655113b4d4be2 0xda50b04706e0060110250680a40,
record 5 0x2031966471ce03aec250b32dd235e 0x45a3709f045a3946a4d42699def890a 0xd8d918d106d0a900503004c0a40,
record 3 0x52ca51936ef3974fb4bc9fa683d36 0x1f512ab80fbc2841 0xda5911a70a90250b086c8088300640,
record 3 0x11f2fd5da8b22138abaa615d11d36a 0x14c8798b165d566d 0xd85ce0a609100d0a906c8448280840,
record 3 0x3fd14ff9e26b43c5c5830a9f39aa2 0xffe92ba39b2f9bf 0xd9d9304f0cd8058ad0090250280840,
record 5 0x169aabfad77bea9ebf4c3d970e25b4 0x39e00799bfb760bd297eab605a8207a 0xda59280a8d102506c8c48280640,
record 3 0x33c178e956de1700ce1621e8822b2 0x1d22c6c5a0ee5565 0xd956e8068498a58908cc8a88280840,
record 5 0x11f70631485f5890858a722f4d7a1c 0x390e4f902c4c95e22c5e5f0a33ca59a 0xd859182d8098b106d0050700c80,
record 3 0x1241a884a4d34469c7cfc16a39f9b0 0x14e2c9ee72f51729 0xd85460d180d8258488a48cc0680840,
record 3 0x203195fa983efc108d6c61472d22c 0x1ab719e20204087f 0xd8d8586d0290908a88048500cc0a40,
record 3 0x906b0be4a65eab93468f21dc78f86 0x14fbda4c9c0de933 0xd859304705202606c8a88cc0880640,
record 3 0x960e6bc52b883f565f4447c907154 0x14cc6220899096da 0xd85518a982586d0890a50cc0280440,
record 5 0x22d0912d87cf9d073ebfe18767c5fc 0x450d305e3d34da6bfda477484e0ead5 0xd85ae06a02605086c8d00280440,
record 5 0x2383c367ab060643e126f8a33c1d4a 0x4b6230c1d4c39088e9479bb683331bc 0xd85058d10250908ac8500280a40,
record 3 0x1e329445aba27760e973fe98dc824 0x21240fe1e91baaab 0xd8d498910ad00906c8c48700a80440,
record 3 0x31e488ab5fb919332021abec859d8 0x121ffd24c05872be 0xd954a88d82586c8888300ac0c80840,
record 3 0x138bcc020c1bf4f844ce37826f9434 0x1ca38731afa0b01e 0xd8d3180589100d0a90650d00680840,
record 3 0x98b42e7e25705e183646141bb8440 0x14c8782ad5b006c4 0xd850e0a60b100902503006c0c80840,
record 3 0x1ab5a90ef3c13dbc7b2790815dae8 0x21076f2a885e2fc2 0xd8d6a06d0090908c48b002c0880640,
record 5 0x20319610b5f69d4bdf41bad1a5088 0x45a36e7df629e8c1be8d8a3dc7a3f1e 0xd8dce04a00606d08505002c0a40,
record 5 0x34020623574dcc58793551106eaa8 0x390e4f902c4c95e22e00806b11507ab 0xd959182d8098b106d0050700c80,
record 3 0x1170364e40d6d42eabc4bae5a74806 0x142cc8ed5e121ed5 0xd85ca0260b100c8488c48300680a40,
record 5 0x95ea9026348fa3a872f5ea20f80d6 0x3950d66bbe52a22e586575deadbe60e 0xd85918098b106d0050300ac0c40]
def batch96 : List Template := [
record 3 0x333ccb42eb0f72753d919efc84c02 0x212411f23fecf385 0xd95258c90850908ac8048700280a40,
record 3 0x1225fa88261a377ffbaec3ded44ef2 0x14cda163fff1b06b 0xd85b18098258910290a502c0c80640,
record 3 0x22e4f669237282c9a7563e469fd8f4 0x14e5465361cddc13 0xd85470918a58b084885002c0680840,
record 3 0x580b142c7fcd92e367345c2b41dba 0x1eff7183ecb37cee 0xda50a9068cd02506c8c88848700280,
record 3 0x1592fc90694bea93254c9add9d94ae 0x1ca13784ee23f21c 0xd9d918cd86c8088848b002c0880440,
record 5 0x95e8c4dd09ce44848e2c90aa1c29c 0x3950d4190462cab39f6df844bbc0d13 0xd855302706606d0a904c0280a40,
record 3 0xc56006e2e29abd5efc6d7181b9c88 0x14ae561da0763ff8 0xd9d0a02609100d0c90a50cc0680840,
record 3 0x11f2fd6558588e43c53c7cf72d06c0 0x1a773573038e4ba7 0xd858d84986c8c88048700ac0280440,
record 5 0x2065962cee2d4ef7b7c105affa91a 0x39e38a01d95cafe32d6d9725234ba5b 0xd8d0e0ca02606d0d00ac0280440,
record 3 0x1ab5a875236287515c2bf2e807f34 0x1efc8aede1362c2f 0xd8d6e08902500c8488c48500a80840,
record 3 0xd2759851a8afd80cd9fe06528856e 0x10637e68805f31d4 0xd9d918cd83106d0890050b004c0840,
record 3 0xe061e2f466c062a68b9fcef4c4bf0 0x10290fce687c8c4e 0xda5728d184980589100d02c0680a40,
record 3 0x95ea8fa73262397435978a671b45e 0x190e8ea44d64e8c9 0xd85728ce84a00606c8a88500880c40,
record 5 0x2632b4726d9efab94198f3d08e50de 0x45ecc7501bd8c45d7b90ed563db0d82 0xd9daa02606c8088c483004c0640,
record 5 0x16532ce664f1fa4ac377d1801c8e8e 0x3f083a14787b6a1ef15aa90e7d95785 0xda5930098b106d0c900502c0a40,
record 3 0x1b1cb3434f2cbfcded853d1769530e 0x1a60bfeb70a15756 0xd8daa0690250d080c84884c0880c40,
record 3 0x25e9c041d7db6d7e3ade8b2621cb1c 0xdd2a9badc0af2ca 0xd954a89180986c8a88848d002c0440,
record 3 0x432a5f80361a706210945b952b968 0x21242ed78f200a71 0xd9dcd8858250908a880485002c0a40,
record 3 0x1170e263b1a411f07caf00ba9d2bc6 0x185b2e385cfa926d 0xd852603184986d0a90050cc0680840,
record 3 0x95ea8f76468161a1dcc5560894e4a 0x1496ffd17e537996 0xd85ae06d0850908a88048700280c40,
record 3 0xc54520d71cec5849752e5f1678a92 0x14ad18433936f0f8 0xd9d0e04a0a60110250700cc0880440,
record 3 0x33c178f857cd64837d58597c8956a 0x12214ad20fe84f60 0xd95910ad0c900506c88888c0280640,
record 3 0x52662c135221c3733e4239f1b5e90 0x2109dd1cbb1b5a48 0xda5d20918a98058ac8488648300440,
record 3 0xc545218abc1aa6342bc34a04ab1f2 0xe0545e442346fe0 0xd9d6f00e88a8268108488500c80a40,
record 5 0x350998ca8c344c1d52bce2962a312 0x44caa9b797cea9d3dd14f9d175f8c44 0xd95aa0260b08cc8488300680c40,
record 5 0x250a12b577f450d561212c3f61c53a 0x3f083a14787b6a1f16eba8c264a270c 0xd95930098b106d0c900502c0a40,
record 5 0x1a9bf06914393fd7c688ecd13a87fa 0x3348b51decd6aef69515a2ae6db10e2 0xd85aa02609100d0a50cc0280640,
record 3 0x95ea8f76468161a1dcc54230aadae 0x12a2e88e2e71a916 0xd85ae06d0850908a880484c0280c40,
record 5 0x1a249786c4fe235b8a68f477d1e748 0x3348b7264243493d4c901b5d1c3b67c 0xd850b0a98258908a48ac0880440,
record 3 0x9590e968a02098329cf00843adada 0x14c3ac192f925249 0xd85918690250108488a484c0c80640,
record 5 0x2292b54cc8f4b88dc4308f8ec5a020 0x399db189ad064138838ecbb1281cbd0 0xd854e0aa02600c8488c48d00680,
record 3 0x9381c3c9b800f41e0deec333d52f6 0x14ff763d93b699d6 0xd858b0918a588d0a90250700280840]
def batch128 : List Template := [
record 3 0x9b9a7d4c21fce39c30cb5dc2efdb4 0x12a51c05a2627004 0xd854a82581086c8a88848d00280640,
record 3 0x39aa7d1b018b79acca5bfcc739067c 0x14e1b81c2d309da4 0xd85ad0250d086c84888482c0880c40,
record 3 0x431bc2c8ea827e0be0aa27d9f4c22 0x1257d3d4e51140a2 0xd9d0e02606d0890cc8488048500a80,
record 5 0x23a5286e477ad72237aad9a5b71772 0x4b18a8f9c8233936d5cba9e34843114 0xd8d0b04706e0060110250680a40,
record 5 0x961cc4a585812d4fa779eea22f0d4 0x39e38a01d95cafe34fba54174f4c5c0 0xd850e0ca02606d0d00ac0280440,
record 5 0xe8c5e94b18f1ac938ab56e2e40690 0x45a6c40eea0397757896d3548072b63 0xda5ae0060c90250d086c8500640,
record 3 0x39aa601f89b05940aa44ec6d2320cc 0x1ee5114d9d7a1bb6 0xda51106d0a50908cc80886482c0a80,
record 3 0x6032259642cf68d46d6440b5cc964 0x234b77cd5dd6608e 0xda5498d109084c8a880487002c0a40,
record 3 0x1fdb85f33e9b7067e6ab425d45650 0x21089e924808ff4a 0xd8d8982589100906c8c48ac0680840,
record 3 0x1acec376fd7419edf091e6102f12c 0x1ee278b37ab7af7c 0xd8d8d0c902500c8488848500ac0640,
record 3 0x1a256052d0de8625933794235d02e2 0x1b325935b659f678 0xd859300b0d18a985086c80482c0880,
record 3 0x33c389e7e46fb1f194e32045fd9a2 0x1d05cbd331104ad7 0xd95268918ad8108488c48700280a40,
record 5 0x255191c9ea666667d74cb0251e38a0 0x39e00799bfb760bce9cb959e9b12fe3 0xd959280a8d102506c8c48280640,
record 5 0x615fa210b47b8d62785fe5be1a582 0x4b6230c1d4c39088a650433308b7d03 0xda5058d10250908ac8500280a40,
record 3 0x9590e98b9061e312a55ecdfdfb99e 0x14c8a382cc7a4c6a 0xd856a02606c8888a489004c0c80640,
record 3 0x92de9a59eed51812306d21d4ebe66 0xe8d76c4b93ff6ac 0xd850b0b202606c8a884482c0680840,
record 5 0x96b195ac620409e46180e71141d5e 0x39e38fe5dfff1cc2dcc43e0cf680247 0xd858902500c8488c48500a80640,
record 5 0x1bd867f9327039d8f7420d1493aea 0x3950d6202d2015793c4885f75837e47 0xd8d660518a982586d0a50cc0280,
record 3 0xda5be4d2433e02c3afe0b105c495e 0x105ff031417d1c6a 0xda5258910cd0050488a48500c80640,
record 3 0x6092f735fd0e200772d66012e8bcc 0x21254e6c70b29541 0xda5068d18910cd02903008c0680440,
record 3 0x5563869f654c11927b98750e020b0 0x1f35d94301641b60 0xda50a8268910290c506c8300680a40,
record 3 0x39fcbc92f7c23250185f42fa3fea58 0x212540a9e971a7c7 0xda5518258d102909080c8448a80640,
record 5 0x131dfca8b862a5899116098830c61c 0x3302ae0245842dcf670070112760f7a 0xd8d0a88680e09184d8058300c80,
record 3 0x19ffd84b59a601e5030413c7484a0a 0x1412a79034dfe986 0xd850689184d8a980d0c90250280840,
record 5 0x203195fa928de987d36f5a131f1b2 0x45eccb7acba6beaec114aa3c26d2428 0xd8d6e0060908cc8a885008c0a40,
record 3 0x95ea8fa73262397435978416c52b8 0x14c7741b17180267 0xd85ce82680609084c8088648500c40,
record 3 0x263297ad34fccab7684b938b8f97f0 0x14b0d332af9f6989 0xd9d4982509084c8a48300cc0a80440,
record 3 0x1dfe950d515e9569f1f459cd88cc2 0x1edc3e6103a6c5f0 0xd8d8d8058ad02506c8c88b00280440,
record 3 0x5774ba5dd90439f5b300095b8859c 0x1251c938b77f8e27 0xda50a0c60710250b084886482c0a80,
record 3 0x3a36003c895415fb0048c758a2cc38 0x234b78864c9e1083 0xda5ce06d0290908a880487002c0a40,
record 5 0x203195fa928de988185de29b9745c 0x3fe82cc59022f376965a9e15fe33a6a 0xd8d6e0908cc8a880485002c0a40,
record 3 0x1a81f0cfb63a4555643f910a8a2e4a 0x14e1b76c028f2afa 0xd854e02609102d06c8a48d00280440]
def batch160 : List Template := [
record 3 0x906cd751e58f945c94ed2ced19bb8 0x14984c1e8d23c85b 0xd856a80d0890250708488c48500a80,
record 3 0xcf92a6bbdbaa9f7542650874de05a 0x190e8e92a64fad00 0xd9dc894a0060908688a484c0880c40,
record 5 0x22cea88cafbab523abd9c174544fa 0x3302d8b292f6e6f7a72ac98f59dd03f 0xd8dc89b184989106503004c0840,
record 3 0x40394eac87e7a859f4ecd5093fd76 0x21242e276ec36139 0xd9dcd82580908c84880483004c0a80,
record 3 0x203196088e38f7090066d3ab27cda 0x1ae38750979ffe91 0xd8d2e8ad80586d0850500cc0880a40,
record 3 0x14e40e4b83f138b1d16339a2a777e4 0x1aae41e6dbb33faa 0xd9d4a8868118c982589002c0a80440,
record 3 0xe8c9b716b231c077e4011dee4d37e 0x124f1dcd80f3c7a8 0xda52501086c8488a48d008c0a80640,
record 3 0x95ea8fa8370cca69469cf746274b6 0x14984c1e8d25edcd 0xd85910290a506c8c88048b004c0c40,
record 3 0xd92eaae8e873e2854cc54c2e54346 0x19121cc9e52b5de4 0xda5ca02604980586c8a48500680c40,
record 3 0x1ad619a5451cc8d3cb0121990629fe 0x190ebfa94f2f4537 0xd85260d10a90108ac84886482c0440,
record 5 0x1cee6f6c2639106420a80ce0dedf5e 0x4517b37de375e4bc8188b37f4a683df 0xd950a0260910ad0c906502c0840,
record 5 0x3f6ca3a067484a68afbc75405d040 0x394d7abac183fde83e434a57d6e2930 0xd9d070918a58b08488300ac0440,
record 3 0x263b2a47d99dc3076fa72b5bc4bb0 0x234a2978c6afc25e 0xd8dce06a0260d106d0090300a80440,
record 3 0x1eb0b4cda9df0ae19924636f22ad90 0x148e5623a19942a6 0xda51282684a0d106d0a502c0680440,
record 3 0x5fd6b2fb48c0c538aee16d71cca16 0x21255e3f59053a8d 0xda56a8268d10908c886482c0880440,
record 3 0x116f341a38f6cde1243fb7ae2ce750 0x140cb920679ce22f 0xd85070258910a506c8c88300a80640,
record 3 0x1312355990e180223c24596e2379c6 0x1ca12862306480b2 0xd8d0982581106d0a90850cc0880640,
record 3 0x1174b1d9afa1d8e7340d091f28644a 0x192c815e9135f5dc 0xd850702683184988586d0a50d00680,
record 3 0x33c3446a46d8d5fb847d5b26fee78 0x1cd3e4fbf2d42bee 0xd956e0060908ac8488c488c0280440,
record 3 0x960ea9e2123b5d43ffcb6f00c88bc 0x1912114c9fd25784 0xd854b0a704e0aa0260918098880440,
record 3 0x5774ba5dd904398897f7494082cda 0xff4bea182be7141 0xda56e0c60710250b084882c0a80440,
record 5 0x52a4ab822f4a18788b105b4d3aad2 0x399db189ad064138a297466e7fc1b74 0xda5270910a50ac8488300680440,
record 5 0x918f8d13b1696f9f0d7b4ab3b1720 0x3950d6202d2015795e9542e984389ac 0xd85660518a982586d0a50cc0280,
record 5 0x95e8c4732aa09ddcc0ba300d48d08 0x45eccb7acba6beaea06a0eaad857ad4 0xd856e0060908cc8a885008c0a40,
record 5 0x249eb74b4deed479b59e02904dddbe 0x45a6c40eea03977554a7f50176ebded 0xd8dae0060c90250d086c8500640,
record 3 0x9b832e128f851daa0c68d3d12b8f4 0xe8d6852118b1256 0xd85260110a908c8488648d00280840,
record 3 0x960ea99b4cb1f7ff8870ba522e0d6 0x18f1c4bfbd20b788 0xd85918ad8098110a902502c0c80440,
record 5 0x1170ff1faada84744e77c4d61d699e 0x3ec98b2e6fa48fa38110b53d3c64021 0xd85c81498a58b106d03008c0640,
record 3 0x9590e9938de83597ad0b00e606e08 0x12bccb1ae1a70c44 0xd85070b200e06a02606c8a484c0880,
record 3 0x33c178e956eae8bd4fee124d8ba18 0x1d22c6c5a0eec1ec 0xd95270a586d0c509080c8a88280840,
record 3 0x20336115cc461c2ec79401888488a 0x1aaf2402cdc7d8f9 0xd8da58850908cc80887002c0a80c40,
record 5 0x22e4f669dc83be04594ebaf9d7f5ba 0x450d305e3d34da6c1cacfd94dfe5121 0xd85a60710250488648b002c0c80]
def batch192 : List Template := [
record 3 0x918d8429ec1d88bd5f8a4912d832e 0x12c08846c1279076 0xd85858cd02509080c8688a48500640,
record 3 0xd1d400c0aa15cfae4e47cfe08af08 0xe20c594f339bceb 0xd9d268ce04a0d106d00908c0280440,
record 3 0x20319610b5f69d4bdf41b987c7b4c 0x1ab6fcfcb2cb265e 0xd8d270ce04a06606d0850500280a40,
record 3 0x52a4ed6b7b05448de0fb0a11d0bfe 0x2109c0376be7d8b8 0xda5d20910090a50ac8488648300680,
record 5 0x2ba195097f008a95080a7b7d6da2a 0x3ec98b2e6fa48fa35d21d6ea32dd2ab 0xd95c81498a58b106d03008c0640,
record 3 0x2031962ca79eb69975c3af988721a 0x2159a29772932f5c 0xd8d0a84680d84988586c8c88700a40,
record 3 0x20fa673ac7c6ddc428d95bfb31498 0x1ef7be234c562682 0xd8d9286902500c8488c488c0a80640,
record 3 0xc545219db63be3eab305691941cce 0x215379781019a0d0 0xd9d6e8a90250908cc8088a484c0840,
record 3 0x23724803343beced8824c2f5f6f108 0x18fa77d1b4e5527b 0xd85aa0d184989084c8048300680440,
record 3 0x33f3ae42b30b7313c0022e1399cf8 0x124f5798299c563c 0xd954b02a8d182589086882c0a80440,
record 3 0x40394ed17703fd2ae49109345bd20 0x22f43b01d1f2ebc0 0xd9d6e0aa0cd8258488048300880440,
record 5 0x152c5621457c01b667cff680d2c454 0x390777631642b6f59ff71c29facd2de 0xd9d9282e8258108488848cc0440,
record 3 0x54db42e656e1bff0f065d9f2dcae6 0x1f512ab80fb92d1e 0xda5929068c902505086c8a88280640,
record 5 0x95e8c4dd09e0b803af9b8927fbeb4 0x45a3709f045a3946c720e38c0af946f 0xd85918d106d0a900503004c0a40,
record 3 0x306dcab59f09853fcbc41645c2a46 0x1f334e62a6d00af7 0xd950680e0ca02609102d0c50700a80,
record 3 0x22e750e11be99ace0b0f7253834eb8 0x1425a1b1a6e4cbc2 0xd852e86e0aa0060708488d00680440,
record 3 0x162a653790b22181edc6f0d306ebe0 0x124ddf3a3a3fbb01 0xda5930ad8258108488d002c0a80440,
record 5 0x22fd001a879b6d13096e4e6d400ea 0x4b154f6d645e39884d7cca0d64e9108 0xd8d4706e0a60b100d0250680840,
record 3 0x15ba384ad22abc405dfab06de2981c 0x1ca13784ee23f21c 0xd9d918cd86c8088848b002c0880440,
record 3 0x203360fe84a16f5cc6e97a2ffa834 0x1aaf1590262dd4ed 0xd8d2686d0a509080c8c88500280c40,
record 5 0x95e8c4dd77644d4858ff0ea1ad7ec 0x3950d64f503e5d666c1aa48e4d58612 0xd85270498058908ac84c0880a40,
record 3 0xdda305df3b6525db5c20e78eb06ae 0x2159667ece18117c 0xda5928a90250d086c8088a48500640,
record 3 0x98691d7a50a54e2ccc226452ca9d6 0x14e1a8493aa1a486 0xd85b182d84983106d0890a50c80640,
record 3 0x54b5dda6b979485dd2fb45b4650d6 0x234b4bc550fb0893 0xda5c605182589084c86882c0a80640,
record 5 0x95e8c4894d4a7ba3cefaa3c3d9842 0x45a36e7df629e8c1e0da472ff3a4a83 0xd85ce04a00606d08505002c0a40,
record 3 0x320139556039af5c2c4acdd1bc578 0x212411f23fecf385 0xd95258c90850908ac8048700280a40,
record 3 0x39d7996f7d41d0db4f6786790d2b4 0x12567406a733cf2e 0xd95ca80682608c8488a48300680440,
record 3 0x162741e46a8830da56a316e5ef08c2 0x14a98b6c3b1dc04d 0xda50a01184d8258488a48d00280640,
record 3 0x39e214e8d9f42e06e84811a9488680 0x212540a9e971a7c7 0xda5d108509080c8688448300a80640,
record 5 0x4123ed0287aa18b9deaec58ea1546 0x3348b7264243493d2d87a12cab46f39 0xd9d0b0a98258908a48ac0880440,
record 3 0x131d1416ffd73bf7bbb5dd1506d98c 0x1cb78f772afacf3d 0xd8d258910ad00506c8a88c48880640,
record 3 0x20573dd7b180b2b2367f1b66ccb12 0x1f2d5f4b7d622e32 0xd8db301182586d0090c50ac0880440]
def batch224 : List Template := [
record 5 0x20fa6733c9f1558f7436111718208 0x39e38fe5dfff1cc2ff10faff2280dac 0xd8d8902500c8488c48500a80640,
record 3 0x395a1732e89954b957bc1a9761698 0x2122e28a804cbd2c 0xd95cd84988586c8888048700280a40,
record 3 0x98b7c497daa14479075bf2195470a 0x14c8782ad5b2d87a 0xd85260c588500c8488a48b00680440,
record 3 0xbc286b46e769cbef06f68ce5a8bba 0xe20e27a426cd3d7 0xd95d18858908ac80485002c0880640,
record 5 0x2298165648f94e9cc403bb335e182a 0x399db189ad064138838ecc3e0ecd431 0xd85270910a50ac8488300680440,
record 3 0x5772abdaab35763fe880b691744ac 0x1eff0802e623f68c 0xda58b0270ae00606d0290a50700a80,
record 3 0x3311c28151bc56417f5d27fc52de0 0x2104e5b31e4fa196 0xd95cd06902509080886482c0a80840,
record 5 0x1a0922f0a2f806767779cf72eda242 0x394d7abac183fde7fb4bf1d45c67477 0xd85070918a58b08488300ac0440,
record 3 0x262e9ce0283c495db4977d8a30ede 0x1ee5114d985d47a0 0xd8d260cd80589080886488c0a80440,
record 3 0xc2a1294d2c9a0ceeafa84215f7cac 0x10638cdb27e9ccfe 0xd952604980581086c8a48cc0680840,
record 3 0x121fb4031656b9055f70f82df7b7e8 0x18fd54538a25b994 0xd850f0ab06e0cc8488848700280440,
record 3 0x24de2687bcaf7c0e91416b2f2f9a96 0x14b10dad6e634f4d 0xd95ad8250b086c80888482c0c80a40,
record 3 0x11f709577e5cd8ea584a548f311eee 0x13f12a32836fa966 0xd85aa0118898258910ad06502c0c80,
record 3 0x5fda8c246133036913bc748412d7a 0x232fca99f92d3aaf 0xda5918a98d102508c84882c0680440,
record 3 0x1170e26a8d3afbbc78bb412213f018 0x14984abe424256d3 0xd857100d0c90250488848300cc0a40,
record 3 0x116f341a38f6d80d9863caacc9f95a 0x142c03b6bb1f7733 0xd854b02589080c8c88a48300a80440,
record 5 0xbc28a571073122e22adcaf65a282a 0x3302ae0245842dcf28ef7bb045780f4 0xd950a88680e09184d8058300c80,
record 5 0xbc28a571073122834fe4d9e6c076c 0x3302ae0245842dcf28ef7bb045780f4 0xd950a88680e09184d8058300c80,
record 3 0x131b82788cbf59578d91c5b061c778 0x1890fcc0219f4855 0xd8d2b00700a84686a02607008c0a40,
record 3 0x91508e34bc86069ae1c10c5ff176c 0x14e4158b616bd6b1 0xd852581106d0850908ac8688d00640,
record 3 0x11d096219e35c479f3e95de27dc916 0x14998951a264cc50 0xd856d0c900508c8488a487002c0c40,
record 5 0x260c27b5aa3617bccaf897ae786b84 0x399a023c28d8562e75dfcefe7d6196d 0xd9d929110d084886482c0a80440,
record 5 0x234af0abefd7931852fb09127ccac8 0x39e089f99c2590f85f598a0d7cb2659 0xd85930a70258ac8488b002c0440,
record 3 0x1ec90843a0786e513f8b26da14ed80 0x12684bc128d7d885 0xda5911d10ad02501086c84c0280a40,
record 3 0x90dc026e323bad71ecb17feb015c4 0x1289f2f342345bf7 0xd856e0d108d0090250500ac0280840,
record 3 0x20fa67e56e570952718f7559d11f4 0x1ef7be234c503720 0xd8d690250b080c8488c488c0a80640,
record 5 0x1eb0b4ce20c0d9d74bfd091f5523ca 0x399a023c28d8562e37ceda9d9b78ae7 0xda5929110d084886482c0a80440,
record 3 0x121fed5574a8ab93f623cc201224ca 0x14b37ea6aa4f1cbb 0xd852603184986d0a90050b00cc0680,
record 3 0x3ebeb6d1ee83161766907240ee654 0x23468e2652857d3f 0xd9d260498c585086c8888300a80840,
record 3 0xca1323116cd02a0219178edcd6774 0x1f2e9ae0ad14f4f0 0xd9d2700e04a0918298a58ac0880440,
record 3 0x265e8583039f35ab55368dd5700bd8 0x1a942089bc9f6e29 0xd9d9102d05086c8048b00cc0280440,
record 3 0x9590e9689b3b6a6e6048e56a36a26 0x14c3ac192f9549fa 0xd85110690250488a489004c0c80640]
def batch256 : List Template := [
record 3 0x11d2d3ee1c857e737f12e7a2058366 0x12a27dacdcefea6d 0xd850d8498858908ac8d008c0280440,
record 3 0x33f3f41056d8aff5728cb6e3d0364 0xff765ae47f5912c 0xd95af0d180982589085002c0a80640,
record 3 0x57cc957b67da5d380ad62aba8e788 0x232ff6a21050a320 0xda5c607102509084c8688ac0280640,
record 5 0x5dd250dc9d2e60317a85393f25d70 0x39e089f99c2590f8e3a619b39422dba 0xda5930a70258ac8488b002c0440,
record 5 0x20319664df5198f36bb438a783c96 0x3950d64f503e5d668b231ebebe4cd55 0xd8d270498058908ac84c0880a40,
record 3 0x11f2fd6e780e7bab232e7036f15d46 0x192c815e9b6f198d 0xd85270d204a0a609182d8458280640]
def groups : List (List Template) := [batch0,batch32,batch64,batch96,batch128,batch160,batch192,batch224,batch256]
def keys := groups.flatten
set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem decode : keys.map Template.key = Atlas2.catalog := by rfl
end J.Cut.Ordered.Two
namespace J.Cut.Ordered.Tpl
abbrev Link := Fin 7 × Fin 7 × Fin 7 × Fin 7
structure Pattern where
  assignments : Nat
  ties : List Link
def col (s : Pattern) (h : Fin 6) (i : Fin 7) : Fin 7 :=
  ⟨(s.assignments / 7^(7*h.val+i.val)) % 7, Nat.mod_lt _ (by decide)⟩
def raw (x i : Nat) : Nat := (x >>> (3*i)) % 8
def act (n x : Nat) (i : Fin (n+1)) : Fin (n+1) :=
  ⟨raw x i.val % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
def bij (n x : Nat) : Bool :=
  (List.finRange (n+1)).all fun i =>
    decide (raw x i.val ≤ n) && (raw (x >>> 21) (act n x i).val == i.val)
theorem bij_sound {n x : Nat} (ok : bij n x = true) :
    ∀ ⦃i j⦄, act n x i = act n x j → i = j := by
  unfold bij at ok
  have left (i : Fin (n+1)) : raw (x >>> 21) (act n x i).val = i.val :=
    by
      have e := List.all_eq_true.mp ok i (List.mem_finRange i)
      simp only [Bool.and_eq_true,beq_iff_eq] at e
      exact e.2
  intro i j h
  exact Fin.ext ((left i).symm.trans ((congrArg (fun u : Fin (n+1) => raw (x >>> 21) u.val) h).trans (left j)))
def cell (M : Nat) (h : Fin 6) (i : Fin 7) : Nat := (M >>> (6 * (7*h.val + i.val))) % 64
def permTest (M : Nat) (s : Pattern) (m r c : Nat) : Bool :=
  (List.finRange 6).all fun h => (List.finRange 7).all fun i =>
    cell M (act 5 m h) (act 6 r i) % 8 == (act 6 c (col s h i)).val
def tie (M r c w : Nat) (e : Link) : Bool :=
  let u := cell M (⟨raw w 0 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) (act 6 r e.1)
  let v := cell M (⟨raw w 1 % 6, Nat.mod_lt _ (by decide)⟩ : Fin 6) (act 6 r e.2.2.1)
  decide (raw w 0 < 6) && decide (raw w 1 < 6) &&
    (u % 8 == (act 6 c e.2.1).val) && (v % 8 == (act 6 c e.2.2.2).val) && (u / 8 == v / 8)
def ties (M r c : Nat) : Nat → List Link → Bool
  | w, [] => w == 0
  | w, e :: es => tie M r c w e && ties M r c (w >>> 6) es
def check (M : Nat) (s : Pattern) (m r c w : Nat) : Bool :=
  bij 5 m && bij 6 r && bij 6 c && permTest M s m r c && ties M r c w s.ties
abbrev Grid := Fin 6 → Fin 7 → Fin 7
def Fits (M : Nat) (p g : Grid) : Prop :=
  ∀ h i, cell M h i = (p h i).val + 8 * (g h i).val
def Tied (p g : Grid) (r c : Nat) (e : Link) : Prop :=
  ∃ h k, p h (act 6 r e.1) = act 6 c e.2.1 ∧
    p k (act 6 r e.2.2.1) = act 6 c e.2.2.2 ∧
    g h (act 6 r e.1) = g k (act 6 r e.2.2.1)
def Maps (s : Pattern) (p g : Grid) : Prop :=
  ∃ m r c, bij 5 m = true ∧ bij 6 r = true ∧ bij 6 c = true ∧
    (∀ h i, p (act 5 m h) (act 6 r i) = act 6 c (col s h i)) ∧
    ∀ e ∈ s.ties, Tied p g r c e
variable {M m r c w : Nat} {p g : Grid} {s : Pattern}
theorem cell_spec (fit : Fits M p g) (h : Fin 6) (i : Fin 7) :
    cell M h i % 8 = (p h i).val ∧ cell M h i / 8 = (g h i).val := by
  rw [fit h i]
  have lt := (p h i).isLt
  omega
theorem tied (fit : Fits M p g) {e : Link} (ok : tie M r c w e = true) :
    Tied p g r c e := by
  let h : Fin 6 := ⟨raw w 0 % 6, Nat.mod_lt _ (by decide)⟩
  let k : Fin 6 := ⟨raw w 1 % 6, Nat.mod_lt _ (by decide)⟩
  have a := cell_spec fit h (act 6 r e.1)
  have b := cell_spec fit k (act 6 r e.2.2.1)
  simp only [tie,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨_,x⟩,y⟩,z⟩ := ok
  exact ⟨h,k,Fin.ext (a.1.symm.trans x),Fin.ext (b.1.symm.trans y),
    Fin.ext (a.2.symm.trans (z.trans b.2))⟩
theorem maps (fit : Fits M p g) (ok : check M s m r c w = true) :
    Maps s p g := by
  simp only [check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨a,b⟩,d⟩,mat⟩,all⟩ := ok
  unfold permTest at mat
  refine ⟨m,r,c,a,b,d,fun h i => ?_,?_⟩
  · have row := List.all_eq_true.mp mat h (List.mem_finRange h)
    have hit := List.all_eq_true.mp row i (List.mem_finRange i)
    exact Fin.ext ((cell_spec fit (act 5 m h) (act 6 r i)).1.symm.trans (eq_of_beq hit))
  suffices ∀ (es : List Link) (v : Nat), ties M r c v es = true →
      ∀ e ∈ es, Tied p g r c e from this s.ties w all
  intro es
  induction es with
  | nil => simp
  | cons x xs ih =>
    intro v pass e he
    rw [ties,Bool.and_eq_true] at pass
    rcases List.mem_cons.mp he with rfl | tail
    · exact tied fit pass.1
    exact ih _ pass.2 e tail
def deck (z : Nat) : Nat := z % (2^252)
abbrev Table := List (List Pattern)
def test (T : Table) (z : Nat) : Bool :=
  let ix := (z >>> 252) % 2048
  match T[ix / 32]? with
  | none => false
  | some row =>
    match row[ix % 32]? with
    | none => false
    | some a => check (deck z) a (z >>> 263) (z >>> 305) (z >>> 347) (z >>> 389)
theorem test_sound {T : Table} {z : Nat}
    (fit : Fits (deck z) p g) (ok : test T z = true) :
    ∃ a ∈ T.flatten, Maps a p g := by
  unfold test at ok
  dsimp only at ok
  split at ok
  · contradiction
  next row e =>
    split at ok
    · contradiction
    next a d =>
      exact ⟨a,List.mem_flatten.mpr ⟨row,List.mem_of_getElem? e,List.mem_of_getElem? d⟩,
        maps fit ok⟩
theorem join {T : Table} {xs ys : List Nat}
    (x : xs.all (test T) = true) (y : ys.all (test T) = true) :
    (xs ++ ys).all (test T) = true := by simp only [List.all_append,x,y,Bool.true_and]
theorem checked {T : Table} {xs : List Nat} {D : List Nat}
    (decks : xs.map deck = D) (ok : xs.all (test T) = true) :
    ∀ t ∈ D, ∀ q f, Fits t q f → ∃ a ∈ T.flatten, Maps a q f := by
  rw [← decks]
  intro t ht q f fit
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp ht
  exact test_sound fit (List.all_eq_true.mp ok z hz)
end J.Cut.Ordered.Tpl
namespace J.Cut.Ordered.Tpl.RawTwo
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def data : Table := Two.groups.map (List.map fun t => ⟨t.key.2.2.1,t.ties⟩)
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def matchWitness (v : Nat) : Nat :=
  let i := v%512
  (bif Nat.ble i 191 then
  (bif Nat.ble i 63 then
    ((0x12909894168566042a81900b95029894032b4132251622c0b0b404a832252c215c088ae1084a4342521a12b280959404a8b0252d00118e808c743222a02a630444e80cab027488189510888e808d8c3b02223a420650d0708a8394a01ca500819582857002a560a0e515c408ae204455901d508163210b18443b10223a8104356021ab04ac842561106b880899a01b1a0234680c8aa04298c58c142c60a011b1844474588322c2c2058560222ac550b02b310065098701a810a560a0ec06c0988c1a8474a01d850050728054ac474141d80a00ab18443944a982254c10ac0588c528306540aa1c01336021c541622a0286b00b56021a943444a01b1a11d4407622022c580876200a76021394029ca014e50508e808cac3214a01aa300b52805a94045d80851d0d116022c68141d80852b0887280558c1883a042ea045518642b0264580895a0ca12806b88181560c0ab >>> (i*42)) &&& 0x3ffffffffff)
    else
    (bif Nat.ble i 127 then
      ((0xd4e060a94466a0158580988680a52c3a14221a83065680711a02a23222343162608b1304206c61115c14b420a1a842a0b8203530ea22082b44111d40b42c129418942644a1162508b160458b022c550322b302158460a222c4a530252980e508872908409d20d4c40a505870528405d40d41c0a52c070d40045ca0151d00c6a80d194205d80855c058528062ac58c222c642083b0845d1040ab2152c4050ae040cac581942c40b1282989414c4a0b425213011ae040c74395101ca880e5050728283b11023a8812a64095320589902c4c80c29482ab10211d20b54412968095160221d80856306b0a0819a8531062b0a104352805ab0550162b10a042760213b0570142b80a12b0509582856a022a8c1088b184458c3215808aa30a962081564584342c21a161418b02644a58425419162058b0328588862c0d1163408b1a044ac22256420a86608152c581322c283 >>> ((i-64)*42)) &&& 0x3ffffffffff)
      else
      ((0x58aa0421ac0662a0285d0c28680ab30454321d302044a984c1b0474841d8110c18a80a970475021d88114b880a998003546190a5118a505602c3aa1022ac81582a0a214c54c182870a159500a62604a886250d1154608ad4043b0a023a501286889510c031d40b425081728055702b086231510c1b1046870206b81035c0ec0508e8284a816250ca00aae040b94109ca014ec0143582c45410ec41162c0ea06082b2802a3a022e50e98108a864570842b81101952806274308ca01ad40e540872a04354c019b1015a300a6340474221d84205a128063a80a5a82045d0428e808bb008caa046550d032806c4c04cca017150e1a10528644ad1025688161098b01682a5c0215580a02e810d4c2a4382035a160298b014c580b42c21306c4188c2a43b08423a110e521072844570a02b85012b40895a04585842c41914c610ad08458ca02c6500604e810aac031560b0a5 >>> ((i-128)*42)) &&& 0x3ffffffffff)))
  else
  (bif Nat.ble i 319 then
    (bif Nat.ble i 255 then
      ((0x1190a816168051d20b5050d58406ac20176041a829068710850ac032a61306515a220a23442a630223580ab30085d402a4462115a0e950086a602b0b0233500a5640715203a62022a5805c1502e0a8274421994200bb1045894236301a3600cd8806a98020e1a0274c11505874428142560a12b055700654a0212b2133440c8b104688c2b1902354810266815330405aa0545c060a98501ac282961414b0199502a0742b03223342153808a9c043285808ae210b15035888036341a22509ca404e520112b41322c15c440ae2203a44421a1a0843582c5503a0c421a131486a0a118c54cc02971014b500a5a803344419a2209d8086a5043544219b020a521870544116341a22c150318a444c2ae02227410a560871504294321c3421614c0b0a604a13225283163440b1a20545c0295180ea8088ab04445d00d5180142e80cc5410ea81066c0ea10886b08550862b111 >>> ((i-192)*42)) &&& 0x3ffffffffff)
      else
      ((0x14a818a8384545882851915a060a232846a90158c811334035c40551902b5080c236022b500519a0350d10a0e814b88566202a85811560875404422b41522308b94029d802ac42217420c89502a88c195061c0a906c0d08c8a820cca017540222e810b54154381832a10d4c074a80435a01d46005d110660a815286131290654c070aa0546062a119110a585442c162c41182b0589502a0ac385500ca980c156022a7020e520a7440c2b0846b10285d00c558050b18444ac1728413829019aa042174336041aa21161680b116042d500d6a0021558302741ad40216a80d522062c44530262b06209d060625283302a03a6208d0e060d88564442981a0a06681152c055c2195051085583428c222b810363065610710a442c2a0566201c4680e23444c520d7020991280656804e1a0270d00b8a80999414c4a0172a08b12805d882701a0394a0983280654c20cd808754 >>> ((i-256)*42)) &&& 0x3ffffffffff))
    else
    (bif Nat.ble i 383 then
      ((0x2175031074174281886a1102e814c4c562222a8430cab0046b803a11820a8b11a0681632852a302a2e00852e060d502ac182074a09d3006654030a9810acc0216a811174544462911a01195828474408ba052d414b0a0a1988356021ab01148898a818c1ac442162a1286509502c542162a10b0e90a0829682ae1022748068518842ac435841d4211086a81518c56842298c20688d0888ac310d40ba14042b18443b00754219885153220a1c4452e042a621158508a620c14e88107290158c868c14282b2143430e02a81294c2a0c62115306342811aa4540b8283130445582c2b0434341d2220983602254c3a0a820a530a87088550c340d808b130152e060c541a138202ab01394829c14562142a80b014a584c4341a2262206b1111583446852988284e114a0e0a0b883a21422a0b160688b110c560c4298130ac6088d5043a50820a9914a118a4388546302a318 >>> ((i-320)*42)) &&& 0x3ffffffffff)
      else
      ((0x212961314c0a88588852c16858088ea01a9482a31444e9015708150660a142c4053a0529c0d40680ec2804e981070d0cc1502e8883354019aa009c1482e508531302b2a0021ad050874406b41521c0853186455008cd40c6150846680d530422a61506310235834350066c41181d01a32806354210ba033540d09482ac0c342c211b030989482a50c346c011b181084e814a8c454b01d3100e88888a90c1b130232a810d41874284542322a303083a6041d30442b21530311521874444262c2119430ab22081d4454e102a7081107483540c405560d09c11915036068065580889d0a03583054c068d8088d508c0e80cd88544382831a0818e808d70222560a1631184681622c2a6062215915a840aa3201ad08206a914c680ad180460d40d813 >>> ((i-384)*42)) &&& 0x3ffffffffff))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def rowWitness (v : Nat) : Nat :=
  let i := v%256
  (bif Nat.ble i 127 then
  (bif Nat.ble i 63 then
    ((0xd42666a1332e508773111d59426a2266e4c8970711d43466a1a32e302773062b91625c1466e80a774053b8889dc818f50a17aa0ccd602d6b084ee64457181ab9111dc446b560a9a8853b902e5c0c4ee460772119d5181ea8467521a9a8463b886a5c118f52989a84e1d484e6a0a8ee0999704ccd6109eb016b540b9a8313d5421eac44758507ac099d60656b102f54439a831ab8851dc428ee44397031ad5111ea446ae2139702a3b8b0a5c198b56819a88cab9a065c232ae4c197070ad4b426a1a86e2d09706a1d58466a222ee61197088bb99425c226754c89a8711b8a625c138752227aa063b9031dc444f52839a82e2d5031ea444ee2839702e2d53066a1c2ae0d197068cd4b0a6a198b53027ab062ba109dd016ae3107730a1d4c41eac286e81177408bd5085ea842f58117ac08bb9085dc842f54589a8519d6029eb014f52147a90a3d590a6a216ae64297085a >>> (i*42)) &&& 0x3ffffffffff)
    else
    ((0xd4c616ad086e2847710e2d48716a508ee05397029cd5070ea540f56215aa80bd4388ea9912e2a31722e0d5380ea9c06e06277205cd4270ea531352235aa223b9c215ce046e62157280bb9888dca10ee2a07720e1d53306a5c4354e11aa708d4c4c6aca83510b5ab214d5c056ae02b511a3ab444ba10d5d086b52a07aa0e1d422e6a0b53510a7ab054d540ceacc0b58c15ac60ad5c216ae047505c5a941cba3055d182b55017ab10ad418d6a887351133ab284d61686b1162e85a174458b8a705c5383529c1a94e0d5a226a234758531ac298d4b506a5a8354199a850bd61616b1067560c5a9813b9a225c2347505a9a845cd59886aa162e60a970853b90665c142ee853174298b8b505c5a82e8817740cad6068eb110ee813374283d6221eb034751117ab08cd4b116a588b50ca9a8654d5888eaa10ee81a374443d604ceb0a0f58817ac0caba221dd034756143a9883 >>> ((i-64)*42)) &&& 0x3ffffffffff))
  else
  (bif Nat.ble i 191 then
    ((0xd5a306a6342e662172858b9c285ce142e2c4571622b99505c6262e423372303d4c0d6ac88ae0cc571614d5c40eae206e05c57141cd43316a5852e518373501d44656ad03355191ab508ba308dd190b58c23ac642d4231ea4352e4c4371702b8c615cd08757111ab888b8c685cd182e6843718c2b942c5ccc42e50177310ad542c6acc4358991ac4c8d43856a983358d03ac681d5a80eaa30758983ac4c1d4b816a988758833ac2c2b98315c604ee81957440bd5c08eae10ae850774099b9380dc9c0752e21aa660b9c055ce02b58ca1ac650d5a10ea630ae05477109cba02d5d084ee8c8574611d63216b1847545c1a9518d59116a606b50627aa05cd610d6b086b54631aa318b9850dc620ee660572819d59816aa066e41c371503ba1615d1066e223572223b8445dcc23355183ab501b91705c5462e21c571423d508cea8c0f52a31aa2e0b8270dc5312e463172318 >>> ((i-128)*42)) &&& 0x3ffffffffff)
    else
    ((0x2e8d1174688d414e6a0a72e0a17720ccb94645cd422e503373302b9a845ca322e6a03728c1d59506a6262e4cc171710d4c686ad182e4e1172708d5a846aa322e8ca174650b8388dc9912e2e0572621b9a305c6342e8983744c1ba2645d1322e11957340cb822e5c0b52e06357221cb8350dc5a12e8833742c2b842d5cc852e11a373444b8c4c5cca8350d43a9684ba22c5d0b43570a1ab850b8231dc4352e2e2172660b828cdc8b13588b1ac2d0b9c40dce206e0ca970654d5310ea5c0ae702373842ba340dd1a06e10a773054b8c0d5cc88b52847a90e2b83855c9832e113373284d63446b1a22e05a97045c >>> ((i-192)*42)) &&& 0x3ffffffffff)))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def columnWitness (v : Nat) : Nat :=
  let i := v%2048
  (bif Nat.ble i 575 then
  (bif Nat.ble i 255 then
    (bif Nat.ble i 127 then
      (bif Nat.ble i 63 then
        ((0x89d0707a528c742c1d8728d0b895ac0e3342c1ea626a606b1352a306e456a1c51d230766453941c1cb8a6a507073529414bc1d39410e4eb14a99c22e455c2350666b156311744c199aa45e12b066a8b82e454a3371507077429a83528cd438d0d4a3ac0d9162c1ac6c6558306b4a63350c1eaa1710d4a3740e2358c1e56171622b174453988ac4b914e606b12e2a3548c1eb118d1d423ac62346e056b1851e22b166462343c1e362853d4239ca214ee056728898d4a3a50e222e656163460d5a306ad182e6541ab898b895a50c873548b8358c54707aa31c06e455c1c8c52b07a950c62e455833318d52360ce322e456a238c1d523a871422e6551a3111d5a34479c0b528dcc4622b8953314286e65415e4c1ba142e713075888b9c4e0d4a32e0d382e254b83458ba1426ae163548e82b458d62226ae162e45682b8c8d523a88ca635888973518d4a3660d462e255983 >>> (i*42)) &&& 0x3ffffffffff)
        else
        ((0x8e90b09a96a2a0bc2635352b07095e2a2a19c2654b8f222c1ab463a88c26ad1503b8955e10a82e6541732e88b08a9cd313528bb842e853086acd312e253b844c8ba142e8d4a43c2539a4c8d6222e8dab01c23d4a72a07097329cc88b05cd11314ec14a791cc4b017aa650ba1434ada12e253d444688f088ead9aa0c22ce9468730856ae1ad0c266a953322c15e453d08b03b91684d4a2f511ad08b03d516b086c0b52e32b508eae06b032c0754e32ae056ae052b23095e45423568d1a385ad423a3a216ae0568e8223d52318d4cac2c2567232b43095ac4c0b568d0f4302b99543d1852e253d05843d52398b210ee45662c85d0b07a1aa3191ac6a8c70e0ab17188a15cc1957489e22b1a5463588ac6b11715230774463541c1eb0a8550f078ca94741c1d98a881d5a38570b990ac4ab170d0b077189c581ac5d0a89d2307a545c151c1dc8c4c686b0ae31c23548dc23 >>> ((i-64)*42)) &&& 0x3ffffffffff))
      else
      (bif Nat.ble i 191 then
        ((0x222b99503d488b568c0f5214b994c4d4853568b1354c5d0a66e12217169e14c886a5b58531417169d18c506a5b546323a0ac26a5332a630953c5aa21c22d4b8704ec18aae1c1ab0646b87262c193a60c53b0629d4e833086e4d836645ac2563152c072750a63c2239d53066c1562e2c19b0654b8c53917a8523a50c26a994c636322e51916645ac2c86a630993a531a52cab842857a1615d231952cea845282f094e4ccc1ab05473845599782b211956ce0ac4c59896ae11414e65d1942c69532a8d1415e25d58482a2f098b55a16625ad44856743394a20a53c2629d62953087276218d6ce1542c59916a8d1c3854cdc2250674b35611a1a52cad448d53817ac4233950ceaa085e5433a2a2214e65e15430655b342d1856625ad05846753390b21ac2c2666a8f02ac1a94e3a81c26aca7290b097169cc42b05c5a8b322c19d461a83c262ea4ec0708ee28bd10b03ab1 >>> ((i-128)*42)) &&& 0x3ffffffffff)
        else
        ((0x9502f0b8c4cd622c2a873762230b33466642b4685a9886ad1918d6819b4458b39a82d0a3c6560ac2e85399066d1942e6458b4651945d1a1626a9580bc2c393953070b9c29d222c2ac63750870ab42d035e8585a5958470ba22d8356858ca5561630b16655819c2c58b5488f0a8e8e5458c2e51954b130a5e8a6650b468997a142d13264d702c2b872760470b322d6858b4459979182d0b4656660b42999751830ab465621cb415a374c430af284688bb442d681635b3845583a54cac2522655b302d4d898c2c4f1306753350d0856665a135761430b3266508bc2e2d435c430ae2c602f548e6257610b0b3169e842b44c5a74a130a738a5298c2e4e195a230ba3455843c2c39a40bba141e95d501c2bd0a7a222d13345a235888d6394b430b9a85e508b43d1179086d0b42de40cb41d13563230b1e45d508c2bd119510f0b8c695303c2b3a23630b0b19c8c43568d133 >>> ((i-192)*42)) &&& 0x3ffffffffff)))
    else
    (bif Nat.ble i 383 then
      (bif Nat.ble i 319 then
        ((0x8c6a535a832057169e10d342730a53d26053b4629c9832ad1995262c2b4666299846d1a22e6298b464e17418b0ab1725099c2e4cc9432b0b9951d08cc29cd499322d19c44e0e2b4267478a82d0b3848ce550a635631564232751ac68607aa5442f0ace518a56860c9d82a78999315d111c2bc8c7818ad0b1720c5d50e41d950670b942e5650c2e89983155c3827662d0b466a1868599982ad8a8e860cd563454c2f2158a66462c1d943470b9a3160e1b4278c78286d0b3315644c2999a95a070ba3298c8d908cd54f036422e4dd054c29c9c98266d193318b0e463c15544670ad6325053c2e29c98346d19a32605ab4645c58466d0d6321c1570e0ab53074c3560dd2a0c2ace143474c2d6162a0e66615342b3a181e559c15908cab6685a1832ad8c6550ac1d83235c383563a0e466a135283999464d0b0e66319523455c2c2d4d518c2b531748530a728e521ac2e463 >>> ((i-256)*42)) &&& 0x3ffffffffff)
        else
        ((0xca162e11566c60ac35853ad0870cac2eb2a0c32ae1a99130c656ac650c358992d51a162ccaa660c32959656163234aab881c34acab102f0d4c4eb850c34a9968d1a16358a96a0c328e9ad1830cac66c642c3585aa63430d1aa694e0c32729a62630d13a6a2c4c317620d1d6222c78267588895ea5c430ce2a6c458c35519aa1630d1566c298c354e1a8c630cd586b888c34ad1870a9c581ad8c6c511c1d7a046d1322e660ab468539416b0b9171505cc2959c9884ed18a8d6621b4298b59c06d0e62950e1c2a78c750330a744e5213c2e2a39590b0ba16a037349e225626a8b53115897229cc457442b0af15185a98d0d0d4c6a6342e325283c2e2e2615c62634353171898b8c705c8a77111e501b43d0a80ead358895d80ac2cc53845c9a781b211aa6d606c645ca2631b191aa8d0c6c41dc626263583ac4d1c2541ea63426358374499c258c5c527a83205a96d610d >>> ((i-320)*42)) &&& 0x3ffffffffff))
      else
      (bif Nat.ble i 447 then
        ((0x18c55d2c299531e06b5a0354781ad4c068cd54c6161333543585a941cc3152bac1530c6a72b222c32a63c8872e0558eb10ac33a54b016b0d5172909cc314ecb022f0d4b532318b83561ac4470cea32a223c32363aca130c6b8a911ac3346cb03470d5a3290e2c3266cb1a230d634710e2b8266cc5312e05cab1614b818ab672164233a91c1d9085abc8386e09d32a05cc3155ca83870c9d32a119c3354cb13230d5c472119b8354c333154358c99a86860cea4687a1816adaa46860d5ab110f0d4c6b3811b84a8bccc42e0ea853a26262b83d0346e15a33405ab8545cb0b0b0d5988ca1e465433ac2330c6b52a60cc31953a83330c5d50ac2570a1731317543507ac099c354ccac2870cab32a2e0c327618e85899aa0caa1e860573305791750d2b214c31aa3b032b0d5952a063c3235c285999685d2c419c3550bad4070cec2ab40cc31b13b0b430d5a84a746858972 >>> ((i-384)*42)) &&& 0x3ffffffffff)
        else
        (bif Nat.ble i 511 then
          ((0xa0c6b0cd1968463c3231da0a8f0c8b96845cc3151da0b8b0c9995e80d54cc137885652328f181ab8446bc428ee08bb2528666e0e2362199b03cb4419b8550bc9c22e0e54718d0b846a9c2266e113374458b85519a0a730c5397070ab83855a13330c5c570654b8189dca322e11d473888b84ad1d1942e162673850b84a99aa02f0d0d4d52c68687a2cca12e06b8b02d4b816a599334539c4254ce06e71018b56521a9852d68686a6d1846e1622cd4c6868732153989a9c18e8d514c6b0760589b320f06a1b828cda19530c62769883c342eab014f0d4a730662b8285dc1386e09c3682d4c316a5a540f0ccca8e42574a1331a17553107a8711c3388da23470d1a371518b83529c5382e09ca5e445948d1a5433a1a1e52544666e11a19c3552e05952e606a7a078156523272608d74e0d4941599b8271530666b1a274a1a1a3389610d74b19498b15539889e10d54bc14 >>> ((i-448)*42)) &&& 0x3ffffffffff)
          else
          ((0xa5a130c63ab2063b8235ca1a330c63574283b852e2c232ae1195694c4c3172aad4230cec4710d4b816ac7503a1a344d660d948993983355398533222b82a63a508f0c8cae9813c342abc588ae0a1af2621b8294bc222ee10b56540e66e113a98870ca52d522666a1a3ca306e11d29d30646bc22d190ae1616b44c8b857119991553a06a521e46e423a214f0d0a7730a1b82acc98274d393133444b81b1ac5a12e063a8d6868688f258176521673421ab85463a58530c62ade08d948cd478294d2b31342d0b856a1a606b0d11af3421b82b0baa0670d152e564646e81ace206e12b28d0d68686b478454d2f21342c2b85662c842ee0cd533460b82b197a214d33308d0a666a0f4cc446e0ea3260d534e684559981aa662b302c33a6298855d3828de50534bd02d1a22e16345505e86859c344599ac2d264c534e702354199ac4ca90a3c322eca1c2b0ce15684e1c3270d >>> ((i-512)*42)) &&& 0x3ffffffffff)))))
  else
  (bif Nat.ble i 831 then
    (bif Nat.ble i 703 then
      (bif Nat.ble i 639 then
        ((0x4e8c6282e2e3a322a6a438f0a8c5a90caa338a03732b0ae440dcf380ab84a53b084f0d4a8eb062c32a5cb0a0f0d4b8a31aa2d6a44445ce260eb111ab8d03acd032ae1595316a0b828e9c2346e11a372819b8454bd014ee14a72b444c31b1ad0266e15332b842c34a5ac620ee10bab0853b8429d39c1552e0ca850bc33315360599b02cea21cc31563c508ee08cae9518c335295a074d3160f2701b8394aaa3070d1d2968c534c782343991a98d0d62646a833c5c42e0e2a702a3b822e5a14670cd4369113c332aca8c0f0ccd8a8313c332a5c446ae0d1b1e42534ad03ae02b0d294f4213b852a37889552b08f460ab85853c1c46e0e236b811c34a8bc5c0ae0e1aa8662c3285d560399b064ea10bc33354ccc0ae0e98a9622c3286bc9912e0656b280bb84353cd406e0ec2aa701c3394ace10ae1296b3508b83b11cc42ae0e9530313b832a5c540ee0ccaac4c1c3570a >>> ((i-576)*42)) &&& 0x3ffffffffff)
        else
        ((0x68dc2263585a3a88d0d617a98858b1625c5a12e4589714c4b8a6167443599827a508d7310b045cb8151d98568d79112615335e28498529d78153205cb8155c94645bb82333214b81aa3c118ee08c77085ab8445dcd032e06c4f2843b8435a2ae0e380dcb1813b842ab8f50547a82a3b814e6a0aa22670d13359d44519c2a66e113870a99b828e0c6a6750a4631ab029cb814e5c1a32e06357440bb8531354bd02a5e81e22c551c23750c62a342e606a75605c948cd2b888f20ccb81754998a555a02e60a97560cc559d02a66633054b81a9cc1332e05c5698c2c3466a598b0d4660e50b16ae0cc958c52ba02f18c2b8466a760c8ab310d50f42a9784c444ee0cab29702c3386ac8b12e05d88e82b554233998a8d5a10ce42b950333d110ee14c6b4681b858cacc232e06b53408bb852d4c8c0ee0cd893a342a1b834f0b0c46e0f0519b8350d328cd2948cccc2b515233 >>> ((i-640)*42)) &&& 0x3ffffffffff))
      else
      (bif Nat.ble i 767 then
        ((0xa63191d18ab440d78d113790a654342e62a87560e1aa1199d056a84ce870715c5415e2c4aa6468756119a531a1c1cab330558ba22c5c1562e0a8e6a89508f1559c22a266714c598872ad1115e3446b04cd988715c1a36622357046578a11d5a1a1d50667065598889d951c1ab846558f02ac781a22399d035652b06ae0e1354c1aac4c6a8c6274742a62199d03ab405d58d41c561c1ab0665e328553c21950c5ab842de22a950c6335cc12ae0c5622b9503a3990a5d5842e62e8556621358d12a60cf088d78c0d574ac22a3385d5302abd01c1c54e2e216a05e87055c529c1a94665aa318a0d4b86e613990a63b884e6a118f52147a845510e66b1943847552d0d1560e868993431ae440e75e06554ac1c433a6441e363a704a6a1986bc12998a5584666c19a9887553908d03ab8d03a540dce260e954c0d70d1938a91999856a1a866660ea88dc1a7858623a86d6161 >>> ((i-704)*42)) &&& 0x3ffffffffff)
        else
        ((0xc887662158f281d38c543a44791cd0b3264598895ad191563606b3215988aa3a44599cc2b298166740ab2b511c645ca1d4351e22acd036622c4f205d98855cc8895e2858e1b834e622ac8195e285713d48918b91c8c15e2c588ad6071a17186e41b982a4aba06e217187541c782a53b888e0b91d0855e3428f308d988ad4c63156318ab181578c0abc4455e2c2b14b886e519153521c746459d50918ca966e423832a51b838e03aa6b5064635291d439183aa6ae0638352a2b816e614a875614790a62d4171e14ad1a14e3630ab446870b1aa8b1a1c1d8a82d68706a5a1a3a1c2356941e87052bc0c55e2c296a0ce870754d0a15e3438b22c5988762c5a166223ab260d988953ca115e3056b322558aa23c58566222add4708a8d19a11999c8477045d98851dc42766213b260e955660ccd116622c6963287531a1a5a1a1c23ab20e538a744a991a1c256a970647382a >>> ((i-768)*42)) &&& 0x3ffffffffff)))
    else
    (bif Nat.ble i 959 then
      (bif Nat.ble i 895 then
        ((0x782a6543331e06a950c5c6352a4631560d4a71e05562e2a3831560b8a6e6055c0a76621397408d78d0d4a81999c85733285988ae2c1474e2d4155cc8928791cc43562e851dc14329c837a88558b02f02e558a625770854ab02f306558aa1c9ab2159984682a66720e5a0c599cc2965c0a72e053b08599d428ddd1032bc817ac40d8f205dca032acc17aa80d8b30702a578a0e5a195a1c227696168708aba22789d131710d59886ac98565579033211d38b544a21791d1076674855e811ca035e3054f380d58ca13c199562a076654875e111a21599d0277085578c09db18391d604e845e87051dc589562a0af40cd58d614c5095e284ae866647281dc1435e2c45559886ec191756063a3429d3908e8ca175680bab40706a538a8c57a540d7320557842e9982a983a1c254e981e47442ba887a1c158eb40e870b13a58991ca0ae942667212bc50766214af3055988a9c >>> ((i-832)*42)) &&& 0x3ffffffffff)
        else
        ((0xc0bb1645895dc0c529c13172664a133a83326b3065b08c9ad418c6a8b9602d61722e4a0b5a6a50766099c83b0e45d1304ec39170577210ca7309ea84361cc25ab06581e295cc192878a3ac41d8c2c7182a79406bc88ae640d8eb4318b0b0ba58d12c60af422b595223ad1c22c2c6686b18b08cdce1a1652866c4706b51195a521d70646a6318b094ba58ca2c21ae98326b406bcc8b164688de541958d0a3a50d5708c9518c6e919436609bb01caa6342b194335e113a60cb44687951193a509d701cb162a99086b78d11567089694175c18a3660d3b08cb32a8990ae15660cbb0e0a674235e842c1aa664233563439583a23560e3a0cc9d3828e8c625a50cd70e0b3468990b1939d115660cb046b99031d94e0d3b888863539582a6156663a143857918e888e1562e3a0c59e342958c6275610ba740957818e898a3a541d702c4cd4351d232cc8aa64298dd2344a9c23 >>> ((i-896)*42)) &&& 0x3ffffffffff))
      else
      (bif Nat.ble i 1023 then
        ((0xc852e660d505c5392829e5a870d8560d5c1c3295839a90d59886a5c4352e21a9a86559902e6a887660d15710e4a0e6a5c1952e40b5a82e580e4cdc1a9284735702e4a0e4f154399832a7a82a58314d6a1996058bc8d0e660d895c1992858b5a911d84668dc847290f23aa81d883c5dc54129c9897068cb910cea1a9604733a8715850ccdc1c5294333a88d5888ccdc2352a233c83a6641d32a2338b0363c44ad64c8b330a9990accc81b1e44572a0746b115cc81ae640d7285332b3305a0bca2c1997306c591a1c9a82d59884e5c0b52e21337409cac1cb04e999070da0bd12c58973829594a0bd18a565602f112a79306c3ac09d8c1ca6a1176608bc98b0e4650f282b3943433740d4ac8cb442b3953033ac0d58c8cb10ab9902ecc42b1e443b2c0f14b560c7a888d8b10ceac4561632c22a5e5033710ec59162ca0ace2c0b9702ab9902e57a83158704c6a999604ce >>> ((i-960)*42)) &&& 0x3ffffffffff)
        else
        (bif Nat.ble i 1087 then
          ((0x563070b1e2a2a43c2635acc1aa642973085d58c41dc43956298b3031d58b425d0b1563588ac4c6275702b086b0d518e0a5666609d9a868d9910ccb834e5232360c9ab01cd562626a9837282b09714f215999854ca560e3c0cab3151998a8cc0d51e64296a18c6f1154c8531e6455285a32f23057710a4a316a83938f02a5a0e6a3c1197474239d842c8570e65513074a99885537051ca42cf054b9983153704e4a0accea139602b3cc52a66295297844f182a5a831d8464f2744399942ccd1166688a91a34f222cc456a6611b16a23362383d056567503311539982aca0e51bc42956a4396039aa4689bc81b2c1994f540cca505e7052a99834f422ac5511e644ab095179c08dc0d6a661197116359a22cc45716650b3035c599425c4551e642b291946f10ac57031ca464f116279a06c1ab46581a3a839c4f1425173464a1a3b03539982a537089ca81cc6a5396029e >>> ((i-1024)*42)) &&& 0x3ffffffffff)
          else
          ((0xc88b1e4458f4298b854e13a0755310cdac2530ad434c6b0b46e10a62e850973791a2543467260cb81953543330a5e50e0d4b416b455c230ae6455660c2a999 >>> ((i-1088)*42)) &&& 0x3ffffffffff))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def edgeWitness (v : Nat) : Nat :=
  let i := v%2048
  (bif Nat.ble i 767 then
  (bif Nat.ble i 383 then
    (bif Nat.ble i 191 then
      (bif Nat.ble i 95 then
        (bif Nat.ble i 31 then
          ((0x18601a4554b4c300000000368a088a110590000000c310c5204180a200000001860b51c3041550000000cc68a088a110590000000c84053594410aa00000001814d748414704000000018204b1a08a15500000001020432c0514c300000041022029a085355000000410504b0144aa820000004116582d30c554d0000000104110cbaca09a000000418059155ad32c300000008308a069448418000000010a032c430a09a0000000102e370431a0aa00000001066020471d1550000004108622c34d534500000041868a0aa0592c300000001065da8a6820cb0000000106432aa68215d00000001040a0eb4cb155000000010415ac34cb28200000040121834556b4c300000001060a10c2d38c300000042010cb21042a9a000000010a043032ca09a00000041181835514431c00000040812c30b0c22aa00000040840186c10aa82000000010108805953ac3 >>> (i*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 63 then
            ((0xd060814d9422aa00000000315506984841800000061855d2c350470c0000006182d430471d5450000000033532184590610000000da2c3228401459000000003088a184014610000000e2301851210a180000000c30a20518484180000000cb408282a9944100000000308a218a1044100000060b0d3aca0943040000000d82102826814610000000ca69105d14d228000000003891045358228000000618345051ad30e300000000311420186209a0000000035043018692180000000182034cb8dd34500000001806920430d7450000000cd06941821a28200000060810cb0a083acb00000060160840a083acb00000000385104a0982100000000e10594453428aa0000006198a034575410c00000000321944574d0aa0000000030d50694282180000000c8345459042aa20000000cd15d45906a0a20000000c8345751641a820000000030510a2290218 >>> ((i-32)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x11409aa90221059000000004048a206022aa00000000450380860a0aa0000001140eb22060a0aa00000011c448628802a8a000000114228619053ac30000001043190488032eb0000001118410cbac2a8a00000000451922868a0a20000000048884034c166100000082240870c50414d00000082121071430414d0000000046822a241880800000012c11060881a08a000000004682a8a41822000000000461022009aa8a00000001840146168211c000000003404b0c09a6410000000034604182026a20000000034418102026a20000000030c84418590aa00000000364840b0ea09a0000000cb6410aa6902200000000d90432c26884200000006204538cb0c555d00000001805184c12c8c300000001840164228432c00000000341c1028818510000000031143210512180000000184418443144c300000001806110c5138c30000000cb45021880aa82 >>> ((i-64)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 127 then
          ((0x30c860146a08a0000000030a905944862000000000308aa4144862000000000309470c220641000000003683ad905060800000001868534841411c000000003111a8268a21800000001810269021c304000000003099043acb218000000018618304503acb00000000366104d1422aa0000000186482d30e33450000000030d822a0818510000000180da08d14450c00000000350431944109a000000003882281a50218000000018648a0554450c0000000031143108180a200000000315485105a08a00000000309c30881164100000001860554c1034cb000000002121682a88418000000010615342a8b0d3000000004602a9a2c306100000000415840b0c288a000000004651282a88818000000004508a034d1841000000004542a08420051000000004708a0a09984100000000454840165a882000000004510acb0c26a200000010c2c36828a1641 >>> ((i-96)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 159 then
            ((0x6050a2608a143040000006202010d38dd1550000000c815546105a88200000061d14289020c11c00000060b0e3610a1d155000000003a4108a89840800000001880c50b0d514d0000000c24c305945822800000061060b8c16695450000006204c32d90695450000000180692828a34c30000000184410a2283ae30000006280853434cc11c00000062060268d1434cb0000000c4048a1840229a0000006216032ca09a14d0000000c3a104590612820000000c3a106510618820000006216434c882850400000060215d55072c3040000006220888016630cb000000610201a4534bac300000061944815d35412c00000001004815534c11400000001005808aa8b0d300000012315d6110630cb0000000043108130caa8200000000431880228bac300000011528244184842000000000430185820bac30000000200902e30c574d0000000030ca051869218 >>> ((i-128)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x200482e30c470c000000123641155950218000000004118a1104288a000000004091a416080e300000000368a21081905100000001868a4032d43040000000032c341880a09a0000000034c32818602180000000030e0202a994410000000030c882a0816510000000100500cbaca09a00000010d16020c12105900000000431185020aa82000000004702461048628000000108641a5a083ad3000000105841418202aa2000000004511a1020aa820000000042822188038cb000000004308682899a4100000010540bad30ca0a20000000043592286200cb00000080880d16575410c00000010c60b0e3851a410000008220d061c3041550000001145686216414c30000000041180616694c30000000040d98414080a200000000480a0910432e30000000041110aa40862000000062a2c362840554d0000000032e144862a08a00000000335104860a0aa >>> ((i-160)*84)) &&& 0xfffffffffffffffffffff))))
      else
      (bif Nat.ble i 287 then
        (bif Nat.ble i 223 then
          ((0x1866950c10575500000000321a2857550690000000032c2a902194410000000cb0e022a0816510000000d92c342820229a0000000da51840b0c2a9a0000000d30d82026a905100000061aa4880b4c35040000000cb401461a5a08a0000000032c14088180aa0000000d342a2a209105900000000321166104a09a00000000311822a08165100000000365104a09821000000000345842020289a0000000030d168288a22000000000335422046105900000000331522846905900000000321029a09105900000000369020b0e105900000000389020c1190610000000034410a268a2100000000103146551634c300000001004811c30d15d0000000100e811431c14d000000010425343aca09a0000000020914c3ac861000000001061908aa8b0d300000012160c1110432eb00000011412165022b2c300000011c30109a890a0800000000408a05984b8c3 >>> ((i-192)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 255 then
            ((0x4014432d574d14200000008a094301a6821800000041180a68211414d000000408a5904229a0eb00000001010861105d14d00000040b4132c1a4d74500000001060554d31470400000001031c4d9a4134500000001080c29a08b0d3000000010a023141032d300000042004432a29a08500000010d744308821641000000114882203ad105900000000410a08145080800000012814d0a26a32c30000001046080d38e905900000010d6108cb0c289a0000001146202130e30590000001056100a26a32c300000012c051642288810000000110a050a228b0d30000001116410a2290220000000004702a814588080000000041108590692c3000000110a050e32ca09a00000000468aa8245906100000000468a0a245984100000000465106129a8820000000047118822834eb00000000470a8414432eb0000000044028aa2930e3000000619448a0431c345 >>> ((i-224)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0xcb40808a691a410000000d02c346904229a0000000d880a09a2c305100000060a89011470d5450000000c40a2a816614080000000d42e90457554080000000034c28a821164100000062811468a0a214d00000001860214d54c70400000001880c11a085355000000018291048620114000000003b044080510a20000000e208a220611641000000618841a6c10c1550000000c54412826906080000000036182034d10590000000c5ad808a89905100000001850409a3450cb00000001811432228234500000001841a0910432e300000001854d88a08431c0000000c2a8a6814506080000000ea8820516582100000000c34e10502180aa0000000d32c86100910610000000034cb08882105900000062010c4e32c31550000000d304574d41822000000000345d142a8881000000000344c7040a2608000000003645762088a100000000e32c142822009a >>> ((i-256)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 319 then
          ((0x1026ab2d02198410000001146432eb21068200000012a6836610694080000001184412aa0834e30000001184412aa0834eb0000001148034eb44108a0000001054180a26a32c300000011181820a0834e3000000120a034e344108a00000011106109aa8a21000000011105a28289080800000011105a08a8a040800000012170408aa98808000000004708682899a410000001130cb8d8a0805100000011c30a09821906100000011c30840205166100000011410b8d905060800000010d88a608a198410000001142e3641610a08000000104059a084200eb00000062020b0e305930400000000368a08881105900000060262020451c14d0000000186080530c43140000000d30dd14d0484200000000c22984088018510000000c854508a881a5900000062986554520c11400000000310c4206022a20000006026204eb0cc1140000000c3608a510422a2 >>> ((i-288)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 351 then
            ((0x4842283ad822000000000380809aa816510000006284432cc7043450000000cb299441a6840800000000309a288a590510000000d30e9051418a08000000601a5d5532c35040000000c88590510a22aa0000000d020a882a6105100000001860234554470c00000001880431a08d155000000018090201661114000000003b0c4412100a20000000038086aa0814590000000183040593450cb00000001810c52144134500000001821904a0832e300000001835585104431c00000000346104a0aa608000000003869b0c60828200000000354472042a08a00000001809a0cb42030400000000340808a89184100000001828244186c10c0000000033016602102820000000032da4088214410000000032a10447182200000000101146151634c30000000100e831411c34500000012214d4286032e300000000430a408811a41000000004502420201469 >>> ((i-320)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0xd38820594502180000000032c305022809a000000003a0828289944100000082140834574c70400000010184861a0838d30000001224c32c842044100000012315595106860800000001865120534c50400000000368d760211a410000000034c2899050a080000000034e2081668210000000003a5140881a08a00000011d36020c1018590000001222ab818211641000000114841a438d321800000011586942020b0eb0000001026ab0d906940800000012b0e1059a5080800000011840289a8cb0eb00000012c05185908a21000000010aa8206945022000000011421044186a08a00000000414384165880800000000484168b0eb808000000004a592c880a6820000000041580696612c30000000043010cbac229a000000108a184cb0d106100000000431985020bac30000000041100614696820000000048c2051a59608000000004298228a51641 >>> ((i-352)*84)) &&& 0xfffffffffffffffffffff)))))
    else
    (bif Nat.ble i 575 then
      (bif Nat.ble i 479 then
        (bif Nat.ble i 415 then
          ((0x106416200d309a000000010a10a8a061114000000010a08a590e311400000001066974521009a00000082122830470d15500000000408a059a4b8c300000012211c441858a0800000011d14d2d34206820000001144282e30c229a0000001057422a02100510000008220cb610804b1400000011422965104b0e300000000435d2d36418080000001057632d90604080000001196084c3aca882000000118059a5a0a30d30000008226432c881c5040000001040586a20838d3000000114122081448418000000114a5154d15a2820000001140e229106821000000012905911c3230d30000000045044080598c30000008202c322012c70c0000000d422865105a08a00000001864810c70d16500000000335544229a2180000000033658443142180000000032e361430409a0000000c3ada28841944100000001860810cb034e30000000cba0829a0a1051 >>> ((i-384)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 447 then
            ((0x186410e32103040000000030d32d062809a0000000d934510cb202100000000da641114b2021000000001868b0c145412c0000000ec1055416602100000000cc05109a80861000000000350c12040809a000000003810a590422a20000000d88104416626820000000d370c50406140800000062144110c35d16500000060860415d343ad30000000c1a5a08c1184080000000d56082828aa44100000061a11471060b4c300000061a0d341811c52c000000018650114b0b0e30000000030d3091061608000000003114a5105a08a000000003155350a180a2000000018a08081a5170400000001888a2118418c30000000d914d768408282000000018061510a0815d0000000030e0651042a8a0000000da15d56822044100000001880554b0c450c00000001805121061c5040000000032824416488100000000030614486aa08a0000000030a32c8611641 >>> ((i-416)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x82245905c10c155000000122051a438cb2100000001152200aa29906100000012a8418c32c841800000012134a0aa6902180000001294282032c26a200000012008c0518484180000001291554c38d06080000001290d32286226820000001293455428a86080000001295456828a06080000001148d30d9050220000000114ad30d906140800000010d0590a2a0841800000010c28221880b0eb00000010a088818a0b0e30000001110a2a982232c30000001148410eb4e02180000001048c26814588080000001118182820d3ae300000011981820a0834eb0000001044606022834eb0000001148594488032eb00000000411a881450a080000001144692a20832d300000012a155951068608000000121acb0d02028aa00000001860214d5650cb00000000304cb1421868200000000311c68a22044100000000312264145060800000001865011470d165 >>> ((i-448)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 511 then
          ((0x4180cb4c146a68200000042928271410535d0000004032eb66105534500000041516b0d32ca0a2000000413118220a8268a00000042b0cb15588a6820000004100551434e32820000004204016422a20d300000042a31905154d7450000004296083047032d300000001040a11c30d15d00000041808aa816557450000004132c30a254574d000000010a0331410229a0000004190cb35516208a0000004112c352c10229a0000004032d36510622820000004102012828832d300000042122208451c14d0000004084010a228b4c300000041084880a09a114000000104714841a9a28200000002064a22061d14d00000011d282641450220000000105051642aa060800000012215d059a5080800000000431828288bac300000010d0d3a416602100000001220a814d75184100000011412b62040a8820000001141148d90506080000001146202055532c3 >>> ((i-480)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 543 then
            ((0xd360846104289a0000000d82144590428aa0000000cbad104450c0a20000000d8401114302aa20000000036694088222820000000d060b8c388268a0000000d060b8c3a8268a0000006140aa69904b0e30000000036080a2a816510000000034182022aa641000000003628ac364108a00000061a09015574c12c00000062165108862014d000000619a412026a24c30000006284012c3ac451c0000000180691552184c3000000622aa905110c4c300000062261164110c0d3000000620681a514c33450000006206194414c314d00000001860b0c555410c000000003a597458822100000000031036414604080000000038416aa0884180000000034c2a984084410000000032990438e82180000000033224086194410000000030694484188820000000030c5769058408000000003a8a22061184100000000329a081a18210000000003420202669441 >>> ((i-512)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0xd021816575506100000060230472105d54500000061c10c0697455650000000c38416828982200000000ea41820431c0610000000c4a610e32c84180000000c40eb2c18486100000000e53452204016690000000d904a2c34c88180000000e94440a22888180000000c574228c1142180000000c48510aa288a18000000611304b2021d54500000061d3438cb31411c0000000d38c8418a290590000000e30c16426982100000000e52d362040a0a200000060545c5040cb4e3000000602a8470c50574d0000000cb15d548611a410000000dc11409a288a200000000d462035d1422aa0000000d435d15060288a0000000d92a209515d2180000000dc50408a6a28410000000e32d431c102aa20000000d40518486288820000000da281a592106200000000c45180e32c229a0000000cc88a0816582100000000cd80470c68a8820000000c511c8106a208a >>> ((i-544)*84)) &&& 0xfffffffffffffffffffff))))
      else
      (bif Nat.ble i 671 then
        (bif Nat.ble i 607 then
          ((0xda4034e3ae14410000000da0d0608841a51000000608101461a630d30000000d361084166a09a000000611114b182232c300000062c504218ac32e30000000ca0a20eb8cb2180000000d888a304b116410000000032c34014616820000000d341811430a6820000000d410b4d061a08a00000061808a68c1234c30000000184180c2a8a15d000000621408a034dd14d0000000c34cd1418684080000000cb15d6690484280000000030d808aaa10510000000033416622822100000000184180cb06934500000001840808a8ac3040000000031140910616080000000da6081147018510000000186832c841412c000000618061a434dd3450000000d844135d1422aa0000000d9a418c32c86280000000186411652103040000000cb60808a061a510000000c26438eb2c84180000000e908a0e32c841800000000311c68a22844100000062a42060c1230d3 >>> ((i-576)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 639 then
            ((0xe04028aa441a590000000dd54452c3086200000000c42828818596080000000dd14d2108286820000000e86087455418590000000180695506080e30000000030eb80809a0510000000cd0e3a1840a09a00000000322144575a0aa0000000035438d842a08a0000000d160d95d1422a20000000186102e32821140000000c468a4084616410000000186014c32e35450000000c50595043088100000006112ca09a89d3450000000e004d16575a08a0000000e834185188a6820000000d82232c30614590000000d531c11080288a00000060b0ac10c35516500000060860cb14103ad30000000eb5048690502180000000cc0e3641a182100000000d46102028a94410000000d3644b14a108080000000cb0d912c5084200000000d544121082208a0000000d080555d95a2820000000c144842861a2820000000d32d840451c6410000000d905d155418220 >>> ((i-608)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x1040a22206194410000001141192c38e02100000001141192c34e040800000080228d155504b1c000000118a8a0953450eb000000114a416484200eb00000012364154534881000000011082b8cb0c26aa0000000048830598514080000000042d02208594410000000048432c2a902200000001230e2a99051408000000004a822038d1059000000004a8a048620ac300000000450a608819441000000119843acb4c842800000010c2eb0d081a2820000001290cb4e3218a1000000001860534a08431c0000000186483551652c30000006130a2a9904d15d0000000d080d945682a8a0000000d0a0d945682a8a000000003859408a1a2820000000c556104b0eb6820000000c164b0eb8e04080000000ca091059a684080000000c308a4416682100000000dd342a886214410000006234c575550432c0000000c595106965a0aa00000060254d7584230cb >>> ((i-640)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 703 then
          ((0x122408801443acb000000111069ac32c84200000001144592a20886280000001217488032eb68200000012009aa8b0d184100000011910c5088234c300000011d220401a4a0a2000000122818051a432d3000000129448620ad32c300000012084c7040a2a8a000000128051a618c34cb00000010c4634cb0c26aa00000011c2828908230cb00000012131c2182d30e3000000102888818059a510000001086200a206945900000012041a08aa8166100000012222860205166900000012181c32c10268a0000001045232c166021000000011988a4202032e300000011c66105020b0e3000000119428a8a0838cb0000001020616432d022000000081186c10c50d15d0000001108080cbae16410000001045084590630cb00000081840c70415594d0000000041082c3aca09a0000000048086832eb8410000000048180c184268a000000108a1985104b0e3 >>> ((i-672)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 735 then
            ((0x12350430862044100000011850408a883acb00000010c6a2808411641000000102288a1882144100000010c8ca89a081a5100000012862268a0a905100000012061a282a6105100000011060288aaa30cb00000011ca58a0840b8c30000001291016428884180000008254e30cb11c3140000008220cb4eb31411c00000082912228268556500000012c110202899051000000121408628282a9a000000104608882641a5100000011444142822208a00000012285950c103ad30000001192203141230d300000012b882a414502200000001034200aa6a9441000000128a414426838cb00000012b4c8420a418590000001205132d081a08a00000012009a2a261080800000010d29a8102d38c300000082b520610215165000000125342690a0b4c300000082c06145954d74500000082045906174554d00000011414a42022105100000012331aa91061210 >>> ((i-704)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x104810682a838cb00000012088274554145900000012215d05945080800000011d55081a08b8c30000001141116486032e30000001141116088032eb00000082221870c10575500000010d6410e32c8828000000104b038c86296410000000043038c8619a410000001020cb21082144100000011430280840166900000010c12020a081a59000000004110a190438cb000000115950a190630cb00000011c051220602aa200000010c72040a0a90590000008028a5345754304000000101a5121082208a000000102069ac32c881000000010b2aa0884014690000001028c30694484280000001040aa28145022800000012381031411a08a00000012050c68a083acb00000012061d14228b0e300000081d36588a08450c0000001048590432c881000000082335d08aa8c50400000011442006164b0eb000000101448818a138c3000000104050220a0b8c3 >>> ((i-736)*84)) &&& 0xfffffffffffffffffffff))))))
  else
  (bif Nat.ble i 1151 then
    (bif Nat.ble i 959 then
      (bif Nat.ble i 863 then
        (bif Nat.ble i 799 then
          ((0x120b0a6a208165100000012114b0c862105100000010b81809a89184100000012228c10860146100000011580840165a8820000001154026aa8998410000001211557582280cb0000001040a242021906900000010b0d8a08801a5100000080c72c81821515d00000082170c21881d15500000010a1142188118410000001040d30616604080000001228cb0d020185900000012104a0a28c3acb000000129810acb0c26a20000001010aa4202230cb000000120acb15d55184100000010b2aa7455614410000008204c315535410c00000010450a051a4842000000010450a0910484200000000204d922041514d0000008202e334555470400000082122811c30d15500000082922811c30d1550000000202010e32cc7040000000048990488032eb0000000040432eba8a09a00000000481968aa820cb00000012966880a6820cb00000010a8880cbac1a51 >>> ((i-768)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 831 then
            ((0x12a691061a18408000000129a1514d0eb8d30000001044696488130e3000000123a4109a88841800000011466108aaa040800000000450a408a1184100000011c882051858a0800000010288b4088198410000001235084190634c3000000118882441a43ad30000001047232c86118410000001151588cb0d106100000011a4080d3ae1059000000104501218a234c3000000104302881450a080000000045084c38d1a41000000122502a08411a4100000010a80860431c06100000010581820b0eb0610000001044c3ac186821000000012346104829a0a2000000122a0556534b0d30000001110612202aa6820000001286032d38ca0aa00000012a545441418220000000108811a4128289a0000001044590a2aa060800000082062268229412c0000001219582284132c3000000108a1841411184100000081942015d35412c00000082a2a0210605565 >>> ((i-800)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x1130cb418a0a882000000121048418a130cb00000011122815d5632c300000012815d0cb8e144100000012009a059a50808000000004a4168b0e3a08000000114111061620a080000001146282034c16610000001057422884210510000001220884110690cb00000000414a08165880800000012a4418582102c30000000041190a2608428000000004a502032c26a20000001251432d080268a00000010322041a0a20510000001226014698434cb0000001046432e36102280000001184e3304b14441000000101669808418682000000105a1005185a8820000001140cb282890228000000003a0809a88165100000000350576842208a00000000346904a0a2608000000003a6194d6082820000000186410e34083040000000030e388a21844100000001060235514431400000010215574186060800000012109a8aa8086100000001046a861020b0e3 >>> ((i-832)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 895 then
          ((0x4503a0860a0a200000000464bae30da0aa0000000045108cb0c26aa0000000048432d020a0a20000000045180616822aa0000000042184200cb8d30000000042c38d36084280000000042c34e3608a1000000000385908aa982100000000030da84145080800000000384840d15a0aa0000000030c54280aa29a0000000c485108a68882800000000350c088a290590000000033452286110610000000d515d0598086100000000d060808a69184100000000362844186208a0000000c1851210802a8a0000000cd641408802a9a0000000c32e341868a8820000000030d3218a0145900000000320aa9a09106100000000340829aa820510000000036910432e82180000000030cb40269906100000000305109a29022000000000368a09106040800000000314b0592184200000000104502828832d300000012904881514d0d3000000105a1805986b2c3 >>> ((i-864)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 927 then
            ((0x30eb6080a20510000000ea882051a6060800000000368205185821000000000305121080288a0000000034c32c16692180000001224086110438cb00000000454242820146100000011c6a22a022805100000011d4590610a821800000000471828288bac300000012309a059a50808000000120a5412c3032e300000000434a608a1984100000012a4698cb0c861000000012a3654690506080000001294080cb8c2a9a00000012012c06144229a0000001299454c3ad82100000001292c34c861aa8200000011546906a0a260800000012980d56515a0aa00000012209a46104b0e30000001146202110432e30000001038cb608811a4100000010881808a883ad30000001214410eb4d82280000001040aa2834c862800000010555d8190510cb0000001053630d840a09a00000011432020144a68200000010c50488165140800000000450342809a2a2 >>> ((i-896)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x184180c288a11c00000001860555104431c000000003114319051218000000018601304705565000000618304b0184d1550000000d16584034ea08a0000000186484cb0e354500000000315540a09a05900000000316580c11405900000061854506132c11c0000000e031c12209a0510000000e030472228205100000060184331c10594d00000000330440146168200000000350432144109a0000000cb68205185921000000000340470c0a26410000000034e360c5040590000000034230c2681651000000003603ada081651000000003621045550228000000003355150a180a20000000d885130471a2820000000d4282218651a410000000d82d350471a282000000018601304b034e30000000186103652821140000000dc50b0d061a28200000000341d142a8185100000061a08a1140eb2e30000000034c30884280590000000c3b1410c218051 >>> ((i-928)*84)) &&& 0xfffffffffffffffffffff))))
      else
      (bif Nat.ble i 1055 then
        (bif Nat.ble i 991 then
          ((0x1050a242860b0e300000012b0aa6816502200000001228416432c8a2000000000464aa9a0cb22000000012834594166b2c300000012814d0cb8e10510000001045292a208881800000000470a608819a410000001288d385105a08a00000012240444185a08a00000011d441a1022228200000012115842820268a00000012834505184229a00000010450c808a5105900000011505941820b0e3000000121408a0a8820cb0000001140a32d821106100000010a8cb0c86110610000001028cb21844186900000082028268574d5040000001040eb2d410841800000010550480164b0d300000011c2c342089a28200000010480840146909a0000001048084014426aa0000001040610aa698210000000115841442a902200000000200d82a208450c00000000470460805188200000011944aa82898228000000104651282a9822000000000344cb0409a608 >>> ((i-960)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 1023 then
            ((0x12060184c70408a00000010a6822108018590000001216432c842028200000000420b0eba8229a00000000489820184b0eb00000000485868288a2c300000010460809aa930e30000001110618cb4c308a000000115a824418686080000000048c320289905100000000470b408811641000000004acb048420a820000000030d808aa9905100000000314881a08a05100000001846130422814d0000000032194457620aa00000000389a7048414080000000033042022a26410000000030a229021884100000000388a2286118410000000030c472105840800000001060b0a228c11400000012a2184690630cb00000012042b74d14289a0000001205452c3ac289a00000011481105a083acb000000105a594202232c30000001024698432e021800000000415d0d3608841000000004108a190438cb00000012a5457488290510000001154c32d0a22282 >>> ((i-992)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x10432269840b4c30000001144430aa288810000000822050202a8554d0000001034418422a02100000001216415453602100000000044592c38c88100000008212180aa76514d0000000186013047053650000000cb65142820a0a20000000c368a228419441000000018610114b032e30000000cd75820a0a905100000000366208d1414690000000c3459a822982100000001230426a2a886100000001036615043202100000001141182034e164100000011dac364184881000000010c08842805946100000012041a08a8814590000000043184032ca882000000004708802699a410000000048c268165022000000010406145020a0aa00000010162014d95d08a0000001045016692eb8c300000012050c4418630d30000001200d38ca68205100000012c3116428902180000001224080cb8c2a9a00000000450b42829a0a20000001116aa0884202c3 >>> ((i-1024)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 1087 then
          ((0x30e322a0990510000001053696434cb2200000001132d986906821000000000305121060288a0000000c535d20a0998410000000ec10888268165100000000346104262840800000060229055d14c12c00000061080489a08d1550000000dd3452028816510000000180698d30c5355000000018a086020d3acb0000000cc0d840574a88200000012134594166b2c30000001204182034e305900000011184b0c228881000000082029a35515c10c0000000032c186820a68200000001868240b0d410c0000000032e1448a1a08a00000012050409aa838cb0000001141182230d36410000001141282016630d30000001043144080a20510000008202e354d154704000000820641282a8d94500000010a2c305184881800000000460289a2c30610000001040a22286194410000001046630cb4c842800000010462a0816630d300000010481010c70229a >>> ((i-1056)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 1119 then
            ((0x31222982116410000000101502e30eb28200000041004229d35514300000040586514840268a00000040141820a0aa15500000041844554d0aa2c300000001040215534432c00000001064a6820e3acb0000000100c165022a28200000001060b0a228d1550000004014432e2a8a08400000001020131410229a0000000832ea08861905100000001009ab106080cb0000000100aa4130d4b040000000106130c2685355000000002168704501859000000004510a59043acb0000000101500e32eb08a0000000102aa4530d4b040000001032d9a4184881000000010596a2a0210441000000105560282a990510000000038aa0516584080000000030eb2a02194410000000032ca088811059000000018a0535410b0d300000001822008a69d545000000003a5940881a28200000001809a40881d14d000000018a153432cc5040000000030c8402a81459 >>> ((i-1088)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x30c1810a0809a0000000e515109a2a221800000000375508a4412180000000182014428aa3450000000188484cb0c4b140000000188445182132c30000000e2a814591144080000000ca1142184110590000000d4a826084110590000000c5282441648610000000003345228811059000000618a2b2c308554d0000000c22c344164862800000061086911c30d545000000608a0134574b0d30000000c8421051a4aa820000000cb0e22814692180000000c4511a4120229a0000000e0608282aa14410000000c881060a08185100000062a6108234c33040000000d840809aa8185100000001868a4053543040000000c452b4c340a09a000000610a9a08b0eb5040000000036084026814610000000180982014551650000000180cb60841412c0000000184c32d82101140000000180d341811454500000061a28d15d4282c30000000cc96a408621441 >>> ((i-1120)*84)) &&& 0xfffffffffffffffffffff)))))
    else
    (bif Nat.ble i 1343 then
      (bif Nat.ble i 1247 then
        (bif Nat.ble i 1183 then
          ((0x104ad106109a608000000102acb0c861106100000011c08a42022905900000010b09a22061106100000012a0900614690cb00000010a0a02032c1a510000001140502202c308a000000004110a1a0838cb00000000450384166921800000010562005108a89a00000010555880144a09a0000001057584022832e300000011ca1808a883acb00000010575a0904cb0e3000000108418801a594c3000000108601459843ad3000000108601651a6b0d3000000108620641a514c3000000004319210a0b8c300000012b155418802a8a0000000cd0696488282820000000030620aa288a180000006193458084284c30000000c335840b8c308a0000000030c881a081a510000000030c86022a905100000001865810c50bac30000000030d108a8aa2180000000c52038d30694590000006182c315d54d3040000000030d320165a0a20000000cc051210802a8a >>> ((i-1152)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 1215 then
            ((0x10a0a84014690cb0000001050aa290220441000000105a598508082c30000001058690e34c8628000000119a412184034e300000012568a8826100cb0000001044cb218829641000000111a596282034e3000000004142469061608000000608a1d34c1142c300000000308a408801a510000000c22888108694410000000c45294410a2a8a0000000c442208aaa90510000000182990484151650000000182c364145412c0000000184cb0d90511140000000182d34591145450000000c28594414282200000006200432c575511400000000374d0512822180000000184022818693450000000188482d30c4b0c00000001884431820b4c3000000018210051865545000000003418202a6144100000000368a82821105900000012254d4690582200000000043084c38d1a410000000047080a22816690000001156088cb0eb061000000123ad106109a608 >>> ((i-1184)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x4051661282a9a00000000408a6a2441a5900000000408a89a4416690000000047112204cb0eb0000006196018453553040000000d81290455486200000000c5098220401459000000003051420a0828200000000308a05944842000000000309820bac30590000000186080551443140000000c556a2886194410000000ea14d0594484180000000c34da298211a410000000034c2898211a410000000c509106165840800000061904861412c0d300000000331404882209a000000003602284529061000000003602285561069000000003081a6144841800000000310c061a502180000000030c42200614590000000031032180594610000000036822902214410000000102212c34c535d0000001282218cb0c229a00000010432060554bac3000000004101a1820bac300000000410366106921000000010a090808841669000000128421441a438cb >>> ((i-1216)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 1279 then
          ((0x10535844184b8c3000000004301a5820b8c300000000410b8c1658a080000001210455434c8620000000120059504b0b4c300000000470aa886198410000000041190432c88100000001045690434e021800000000310c52208a2180000000034e228862905100000000364d76020aa8200000001864b0c228c12c00000001860b0c451514d0000000186015453654c300000000361a0832c84180000000030c38414584080000001058180c184268a00000010c11515882b0cb0000000045486014538c300000011c28242022905900000010c051a0840a88200000010d08a21082144100000012270c46106821800000010288c42021944100000010a09a62840b0e300000010289c66105060800000012568a0984038cb00000000471921080bac30000000042c1a61448428000000004101a82288420000000004102a41450220000000004ac2681650220 >>> ((i-1248)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 1311 then
            ((0x618155a590530cb000000605565a416632c30000006188130c2a9a14d0000006102eb0c1b1c1140000000cd68a2284200510000000182c3ac228cb04000000003051682288a1800000060309a8086153450000006282012e30cc11c0000000180847184082c300000061aa445102282c300000001860d12c3142c30000000102012a20843140000000102112828832d300000001040a08c10535d0000000108452d3ac30aa000000018220051a632c300000000314228185022800000001860b0c554450c00000001805142820472c00000010144882862b2c30000001057690502180a20000000032204016a22820000006110482e30c431c0000000c55190438c86100000000dc1142886118410000000032824416486100000000cb0eb45022a682000000018461745354304000000601655a1820b4c30000000dc50a80861184100000001868288850470c >>> ((i-1280)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x1042a0834c431c00000011c8590cb4c882800000010c52060556b2c30000000043108032caa82000000004102a08411a4100000010d050220a8289a00000080bad432c10575500000000410246106960800000011c09080860166900000000434b6282200510000001051232e821805100000082064228d15d30400000010b05184228881000000000361044185a282000000602a85950a180cb00000062a088a016630cb00000001889060b0cc1140000000c815546106209a00000060144860b0d57450000000c5682a4146160800000001809514d9632c30000000181604034d410c0000006221553684180cb0000000034e2081a5821000000000314144288842800000061821134596b2c30000000180c88022ac1140000000d444a6a20902280000006226488034d514d0000006194130cd14452c0000006230c880228452c0000000c24c3059468608 >>> ((i-1312)*84)) &&& 0xfffffffffffffffffffff))))
      else
      (bif Nat.ble i 1439 then
        (bif Nat.ble i 1375 then
          ((0x450144861a882000000004502a8841184100000000410b808628059000000004a0a0910432e300000000411aa814508080000001044592188032eb00000002060206165c3040000001203040816684080000000042826a2408818000000004282a9a40862000000000421062008aa9a00000000410284145022800000000410b06121842800000000305840d7450aa0000000186a811430d7450000000031432180594610000000031622982116410000000036190434d02180000000186023455652c30000000030c1a4a0982100000000030c2a910584080000000030d028289a069000000003051418a082820000000030c1610a080a20000000036022834e905900000000308a0614484180000000030cd06922841800000000388a091058408000000003802285559069000000003081a5944842000000000305a0aa288a18000000002090545741a51 >>> ((i-1344)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 1407 then
            ((0xc5a10059a4a0a20000000032c22108280590000000d30614086022aa0000000e111060808a6aa0000000e915509a2902180000000032222aa081a5900000061920d74554432c00000000321088a081a590000000c38084028814590000000d44cb0e905921800000001804d1559634c30000000c308146985060800000001011468a09515d000000401220282a947040000004294182a208431400000040860145a08d74500000041941508aaab0cb00000041128269020575500000001042104471a0a200000001004b0d32185450000004290590e32ca0a200000042174535522010c000000082345210a016610000004112200aa51c10c00000001066b68aa8214d00000001040b0a268a11c0000000104224c38cb30400000040129a0832cd15d000000428882681a4d74500000042946031c102a8a0000000103018428a34c30000000106052820eb8cb >>> ((i-1376)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x184416434e374500000000350c11840809a0000000188016432d534500000000365104860a0a20000000c288a4c3ad021800000000305a083ad3218000000622619504b032d30000000da2a208450862000000001804288840c11c0000000182184445138c300000001809106980815d00000000304c71422068200000001808185021411c00000001841828430b8c30000000180518532c314d0000000c228b0d82100590000000180614cb0c594d0000000d9441408a0a0a200000061534575020450c0000000c305140862a08a0000000032c34428a02180000006294c32827453650000000d06022ab0d30590000000d10cbac268a6080000000c432c0a22a02180000000d110c0a228881800000061a14c114b2b2c300000062232c14d2d3ac300000061068228144d7450000006024c38c144d9450000000c422029a0a10510000000d8415141a422a2 >>> ((i-1408)*84)) &&& 0xfffffffffffffffffffff)))
        else
        (bif Nat.ble i 1471 then
          ((0x10a0408a0a30cb00000011aa9022084144100000082031406965514d00000010c4416088230d30000001210cb09aa9022000000012115d42820a882000000123841082288810000000821218504345755000000010a040cb0e208a00000012110c71020a882000000115141061a1840800000011d141061418a080000000cb44141822809a0000000cba4121082809a00000011431000881984100000010c060608a03ad30000001014615043182200000000c450080861164100000000450a888411a41000000004502888411a41000000101859408a1aa820000000040918416080e300000000411181022808a000000104469042288a1000000010520b0e3ad984100000010d741442a8862000000012534229a88841800000082328234575530400000082008a31c1143450000001050610aa2884200000001044088026ab0cb00000010c051210a2b2c3 >>> ((i-1440)*84)) &&& 0xfffffffffffffffffffff)
          else
          (bif Nat.ble i 1503 then
            ((0x120601441a538c30000000048080414630d30000000c554d220241a4100000061a08450c2c30eb0000000d5141661010a0800000061834554511c32c0000000c2a984080498410000000cb4086200412690000000da2880184014610000000d840126904a0a20000000c308aaa2441059000000004a8a4410602180000000041294002026a200000012820a082881a5100000010420a082881a510000000c34d0a1808268a0000000d16622822006100000006212cb0c312c31c0000006214532c314d15d0000000d32c30590086100000001040d3a1081a08a0000001230ca082881a51000000004a1008a0a14410000001140c166162840800000061829a0814690d30000000e34d92410422aa00000000432a00840b0e30000001142886100032e30000004200424822832d300000040229a42020d54500000000481008a0a32c30000000100a240800555d >>> ((i-1472)*84)) &&& 0xfffffffffffffffffffff)
            else
            ((0x11022015d5432eb0000000cc108800601851000000105350200801a5100000010466208aa88a100000001018434eb88a08200000082015546104470c00000012050c1032c289a0000001047002202c38d300000010c7080208c32d30000000c365128289a2200000000c30510aa29a22000000010405908aaa02100000001226084418434eb0000001205040e32c289a000000128859282083ad30000008204c315551c10c00000001040c08229534500000001040b0822943040000000102e364104289a000000105608882a81651000000128401441a5a88200000041004268228432c00000040535da1020a88200000010444a0826982280000001044190690e32d300000000452108228862800000000480804146209a0000000047210822884280000006290a20884181550000000dd161041450218000000004722008411069000000114601441a538c3 >>> ((i-1504)*84)) &&& 0xfffffffffffffffffffff)))))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def inflate (z : Nat) : Nat :=
  unfoldDeck z + (((z >>> 72)%2048) <<< 252) +
  (matchWitness (z >>> 83) <<< 263) + (rowWitness (z >>> 92) <<< 305) +
  (columnWitness (z >>> 100) <<< 347) + (edgeWitness (z >>> 111) <<< 389)
def part0 : List Nat := List.map inflate [
  0xc01e1c09805005003002040001000,
  0xc801010a0d8041003002015001000,
  0xc01f0f09818005003002042007006,
  0xd020010a882046045002044043006,
  0xd821000b0c2049003048042007047,
  0xe0221d0b81001e01c01b01a01904a,
  0xe0231e0b80301e01c01b02001f04b,
  0xe824010c0a004e04d01c04c01f04b,
  0xf0251f0b0d800500b00a04f009008,
  0xf808200c90405000b00a04f009008,
  0x10026200d02100c00b00a00e009008,
  0x10824210a80a00d00b00a00e009008,
  0x11024210a8a700d00c00a00e009008,
  0x11827220a85200d00c00b00e009008,
  0x12021230781a00c00b00a015009008,
  0x128281e0d80500d00b00a015009008,
  0x13029240e01d00d00c00a015009008,
  0x1382a0f0e8ee00d00c00b015009008,
  0x1402b250f05500c00b00a01500e008,
  0x14805060300b00d00b00a01500e008,
  0x15005060f8cf00d00c00a01500e008,
  0x1582c261007000d00c00b01500e008,
  0x1602d240b86503402c00a03102f008,
  0xf800200c904056055054053052051,
  0x1682e27108cd01e01c05701a024019,
  0x17025100783605d05c05b05a059058,
  0x1782f281102a00c02300b00e024009,
  0x180301c1185801402300b00e024009,
  0x188310b120bf01400c00b00e024009,
  0x19032291289c01400c02300e024009,
  0x1983320130a100c02300b013024009,
  0x1a0342a1387501402300b013024009,
  0x1a83500140aa01400c00b013024009,
  0x1b03619148fd01400c023013024009,
  0x1b83712078d300c02300b01300e009,
  0x1c0380d150be01402300b01300e009,
  0x1c827221409e01400c00b01300e009,
  0x1d039010b07301400c02301300e009,
  0x1d82f281581a00c00b00a01500e009,
  0x1e03a1c1600c00d00b00a01500e009,
  0x1e80000168a400d00c00a01500e009,
  0x1f03b10170b700d00c00b01500e009,
  0x1f82a24178f406106005505f05e052,
  0x2003c011802801e065064020063062,
  0x208092b188b702802302702e02402d,
  0x210092b1883606702302706602402d,
  0x1603d220b82a02800d02702e01502d,
  0x2183e111505d02c02a02702f06802d]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part0_ok : part0.all (test data) = true := by decide +kernel
def part1 : List Nat := List.map inflate [
  0x2203f1b1902f06e06d06c06b06a069,
  0x2281d2c1982c03402c07003102f06f,
  0x208082d1889801403303201303c030,
  0x210082d1882d07203303207103c030,
  0x23013071a05002c03303202903c030,
  0x23014051a05d02c03303202f03f035,
  0x22819151982f02800d07402e015073,
  0x238402c1a8ef07a079078077076075,
  0x24041231b0a800c02300b01300e024,
  0x248422e1b81301402300b01300e024,
  0x2502b111c0bf01400c00b01300e024,
  0x25843191101001400c02301300e024,
  0x260372f1001b07e07907d07c07607b,
  0x26844301c8cd01400c01b01300e07f,
  0x2602f2f1001b01400c08001300e07f,
  0x2703f1b1909102803e03302e08103c,
  0x27819151989103402c03303602903c,
  0x2781d2c198b603402c03303102f03f,
  0xc05a1c098050f50f40f30f20f10f0,
  0x3581018258120560550540f20f10f0,
  0xc05b0f098180f50f40f30f80f70f6,
  0x3585c19258040560550540f80f70f6,
  0x3605d012602c0560550540f80f70f9,
  0xe05e1d0b8100ff0fe0fd0fc0fb0fa,
  0x3685f052680607e07907d0fc0fb0fa,
  0xe0601e0b8030ff0fe0fd102101100,
  0x36861052681507e07907d102101100,
  0x37062332702d07e07907d103101100,
  0x3786312278d40890380371040e40e0,
  0x380622d1505c0100380371040e40e0,
  0x10064200d0210100380370e50e40e0,
  0x12065230781a0100380370ef0e40e0,
  0x3886624280500911061050ef0e40e0,
  0x3905321288bb0890380371071040e0,
  0x3986740290200100380371071040e0,
  0x14068250f0550100380370ef0e50e0,
  0x3905233288c40890380371091080e2,
  0x39869402903a0100380371091080e2,
  0x1686a411084a08a0380370e70e60e4,
  0x3a06b3e1086e01400c0230e70e60e4,
  0x1886c0b120bf0120100380e50ee0e4,
  0x1a86d00140aa0120100380e10ee0e4,
  0x1c86e221409e0120100380e10e50e4,
  0x1d86f281581a0100380370ef0e50e4,
  0x3a87042298a201400c0230e70e610a,
  0x3b071432a00609910f10e10d10c10b,
  0x3b872402a81809910f10e112111110,
  0x3b073442a015118117116115114113]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part1_ok : part1.all (test data) = true := by decide +kernel
def part2 : List Nat := List.map inflate [
  0x3b872452a818118117116115119113,
  0x3c0740b2b0a20120100840e3107104,
  0x3c875111b86e0120100380e3107104,
  0x3c076292b0330120100840e1109108,
  0x3c877111b8790120100380e1109108,
  0x3d0781d2b83a00d00b00a0ed0e50ec,
  0xc879000a05c0120100850ed0e50ec,
  0x3d858282c0c400d00b00a0ed11a0ec,
  0x25068111c0bf0120100380e10e50ee,
  0x3e05d01260b611c11b0900e10e50ee,
  0x3e87a212c85f0120100840e11090e5,
  0x3f07b332d04a0120100380e11090e5,
  0x3f87c462d80412212112011f11e11d,
  0x4007d462e00312212112011f12311d,
  0x4007d462e003128127098126125124,
  0x3f87e462d81212812709812b12a129,
  0xc08d0f0981817117016f16e16d16c,
  0xe08e1e0b803177176175174173172,
  0x4488f18278ea17717a179178101100,
  0x3789012278d417c1631620e612d17b,
  0x3908921288bb17c1631620e70e617b,
  0x45091020586c17f16316217e17d17b,
  0x458922b308f218016917c0ee0e40e0,
  0x460934c3110116516418112c1080e2,
  0x46894193188a16518216412c1080e2,
  0x4709503268d51651641811091080e2,
  0x4789632268c716516418110912c0e2,
  0x48097010984318518416f0f81830f7,
  0x16898411084a18016316210710412d,
  0x4889924320111801631620e310412d,
  0x4909a233281f1861631620e310712d,
  0x4989b0f330af1801631620e310712d,
  0x4a09c4d3284218918818713010c10b,
  0x4a89d4e3281b18a18818710d10c10b,
  0x4b09e3f3389718c18518b183135134,
  0x4b89f0e3384d16b18d18b12a135134,
  0x4c0a04f2c07216b16918b0ef135134,
  0x4c88c50340dd18e18d18b12b12a135,
  0x4d0a1513484219219119014018f13e,
  0x4d8a23d1e0ba189179193131130178,
  0x4e0a34c350b41801631620e3107104,
  0xc89a000a05c16516418110912c108,
  0x3c0a4292b0331651641951940ed0ec,
  0x4e8a50d358fb18916716a1311300ee,
  0x4f0a6411a83f165164198194197196,
  0x4f8a706360c81671811950ef0e10e5,
  0x3e8a8212c85f1651641951940ed12c,
  0x5007c523210418e18d19912b12a129]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part2_ok : part2.all (test data) = true := by decide +kernel
def part3 : List Nat := List.map inflate [
  0x5087e46368dd19d19c19b14119a13f,
  0x510a9531e08b18918816a13113010c,
  0x4a0b75a3287a1f71f61f51f41f31f2,
  0x4a0b85b328421f71f61f51f91f812e,
  0x4c8b9323407c1ff1fe1fd1fc1fb1fa,
  0x4c8ba50340dd1ff1fe1fd137201200,
  0x4a8bb5c3281b204203202115114113,
  0x5007e523210420720620511f11e11d,
  0x3581a182581205000b00a21d21c218,
  0x3d0c01e2b82011c11b09021e21c218,
  0x3581b192580405000b00a22021f21a,
  0x3d8c1282c0c411c11b09022222121a,
  0x5b0c25e130ab09910f10e225224223,
  0x5b8c35f148dd09910f10e226224223,
  0x5c0c43f2e06503b038037229228227,
  0x360c5012602c05000b00a22021f22a,
  0x368c6052680601400c08021922822b,
  0x368c7052681501400c08021b22d22c,
  0x370c8332702d01400c08022e22d22c,
  0x388c9242805011c11b09021e23022f,
  0x3a0ca4910879091106105219231228,
  0x5c8cb333209801201101023323221c,
  0x3a8cc60298a209110610521b235234,
  0x5d0cd613c103128127098238237236,
  0x5b8c362148dd11811711623b23a239,
  0x5d8ce633c84212812709823823723c,
  0x5d8ce633c84212212112023f23e23d,
  0x3e0c501260b6091106105241240231,
  0x650de34410aa16518216423724c216,
  0x658df28418bf16518216423824c216,
  0x660e069420bf165182164238237216,
  0x5c0e13f2e065186163162224262223,
  0x668e22d13021186163162224245223,
  0xf0e3200b05c186163162240245223,
  0x670e4374281a186163162217245223,
  0x678e5562181a186163162217224223,
  0x680e6284307916518216424c230263,
  0x5c8e73332098165182164238237264,
  0x688e8223204a16518216423824c230,
  0x690df351d855186163162217224245,
  0x698e94523820186163162265240245,
  0x6a0e7331109e16518216423823724c,
  0x6a8ea4743830192191190248266251,
  0x5b0eb6a130ab192191190249266251,
  0x6b0ec6232003192191190268267251,
  0x6b8ed640c080192191190249248251,
  0x6c0ee4c168cc19d19c19b269255254,
  0x6c8ef214409b19d19c19b257255254]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part3_ok : part3.all (test data) = true := by decide +kernel
def part4 : List Nat := List.map inflate [
  0x5d0f0613c10319d19c19b257269254,
  0x6d0f1291c00e19d19c19b26a269254,
  0x6d8e10c1d07b19d19c19b257269255,
  0x6e0f25e1303919219119024926626b,
  0x6e8f3622180419219119026826726b,
  0x6f0f46b4481819d19c19b25726d26c,
  0x6f8f5610b81519d19c19b26a26d26c,
  0x700ee081604b192191190249248266,
  0x80111764c09929c29b29a234242223,
  0x680c1284307929f29e29d22127425d,
  0x8091270348bb2a22a129a2a0234242,
  0x81113304c8b62a328e28d23123022f,
  0x81913304d02c28e28d2862312a422f,
  0x82114773d83528e28d28c24823122f,
  0x259155f1100328f28d28c24823122f,
  0x82916051a80128f28e28c24823122f,
  0x83117784d86528f28e28d24823122f,
  0x838c9794402b28e28d28c24923122f,
  0x84118364c0e528f28d28c24923122f,
  0x848d07a4805428f28e28c24923122f,
  0x850d77b2c80828f28e28d24923122f,
  0x85919064e06d28e28d28c24924822f,
  0x8611a55058e428f28d28c24924822f,
  0x8691a064e87e28f28e28c24924822f,
  0x8710a4b0f8b828f28e28d24924822f,
  0x6e91b5f218042aa2a92a82a72a62a5,
  0x6991c45238202ac29a2ab25c277234,
  0x37115542702d29829728821e2412ad,
  0x8791d0b4f0e22af29d2ae238250221,
  0x8811e694f83329d2b22b12b0250221,
  0x8891f021b8c628f2b3294248266251,
  0x8912013500ce28f2b3294249266251,
  0x898ea284286128f2b3294249248251,
  0x8a1016650849298297295241255254,
  0x8a9210c5103e299297295241255254,
  0x8b1223e5188d299298295241255254,
  0x8b9233c52016299298297241255254,
  0x68924223204a29829729521e255254,
  0x8c1251b490a929929729521e255254,
  0x8c92611428e729929829521e255254,
  0x8d0e77c3d86329929829721e255254,
  0x8d9277d078de2962b4295269255254,
  0x8e1282c5282e2962b4295257255254,
  0x8e9297e3984c29829729521e241254,
  0x8f0d0015303b29929729521e241254,
  0x8f92a294406929929829521e241254,
  0x90124225383829929829721e241254,
  0x9092b1f540df2962b4295257269254]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part4_ok : part4.all (test data) = true := by decide +kernel
def part5 : List Nat := List.map inflate [
  0x91115542709829829729521e241255,
  0x9192c0b5489429929729521e241255,
  0x6f12d644481829929829521e241255,
  0x92113005507d29929829721e241255,
  0x9291f2b158f92962b4295257269255,
  0x6f92e610b8152ba2b92b82b72b62b5,
  0x9310e752d00728e28d28c249248231,
  0x9392f5d558f628f28d28c249248231,
  0x941307b560ec28f28e28c249248231,
  0x94931233c85c28f28e28d249248231,
  0x389324a280502982972bb21e241240,
  0x9512158198b328f2b3294249248266,
  0xa28c7155b856302301300234242223,
  0xa3112705c031302301300229242223,
  0xa394a521d0d1302301300229234223,
  0xa414b8e5c81c2fc301303225224223,
  0xa48ff745d0e02fc301303226224223,
  0xa294c155b88d3023013002a422f227,
  0xa313b705c01630230130022422f227,
  0xa514d2d5d883302301300229234242,
  0xa58cc03320e43063053042332412ad,
  0xa6137425e085306305304250232221,
  0xa68f18f0f019306305304238232221,
  0xa58f103320b5306305304238250221,
  0xa714e385e8252f82f72f623f2f52f4,
  0xa794f690c8b52f92f72f623f2f52f4,
  0xa814f385f0192f92f82f623f2f52f4,
  0xa89474a5f8852f92f82f723f2f52f4,
  0xa91503d6001c3073062f8238237236,
  0xa7151035e86d2f82f72f6257253236,
  0xa79528f0c8e42f92f72f6257253236,
  0xa8152035f07e2f92f82f6257253236,
  0xa8946435f8b82f92f82f7257253236,
  0xa995390608832fd2fc2fb2ff2fa239,
  0xaa15437610d12fe2fc2fb2ff2fa239,
  0xaa9522f618562fe2fd2fb2ff2fa239,
  0xab14804278312fe2fd2fc2ff2fa239,
  0xa48ff7d5d0e020420320223b23a239,
  0xa993790608492fd2fc2fb225252251,
  0xaa155146103e2fe2fc2fb225252251,
  0xaa94f306188d2fe2fd2fb225252251,
  0xab14939278162fe2fd2fc225252251,
  0xab91b115d067204203202248266251,
  0xa4156855c878204203202249266251,
  0xac0d3060c0f8204203202249248251,
  0xac9561d5404f207206205269255254,
  0xad157212d044207206205257255254,
  0xa91583d60078207206205257269254]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part5_ok : part5.all (test data) = true := by decide +kernel
def part6 : List Nat := List.map inflate [
  0xad959420b0683073062f823823723c,
  0xae14a122d017207206205257269255,
  0xad959420b06820720620523f23e23d,
  0xae9564f528bd204203202249248266,
  0xaf1158f2906d306305304233241237,
  0xaf15a8f29025306305304238250232,
  0x88164834f83309910f10e348347346,
  0xba1656b6507a11c11b09034b34a349,
  0xba966662e07c09110610534e34d34c,
  0xbb167362d0e709110610534e34f34c,
  0xbb168362d0e711c11b090352351350,
  0xbb96956658bb128127098355354353,
  0xbc16a930e0f611c11b09034b34a356,
  0xbc16b930e0f6091106105359358357,
  0xbe96e6b6787a169166198362361360,
  0xba96f032e07c17f168167365364363,
  0xbf17016680f119d19c19b34a357353,
  0xbf971522e08f19d19c19b35234f35b,
  0xbb97256658bb19d19c19b35c34f35b,
  0xc0170464402619d19c19b35c35235b,
  0xc09734a250fa19219119035835635d,
  0x881747b4f83319219119035e35635d,
  0xc11756b688ca19219119035e35835d,
  0xc197016690f019d19c19b34a35735a,
  0xc2176926989619219119035f34e351,
  0xc2976926a03d19219119034834e351,
  0xc3177421e8f519d19c19b35c35234f,
  0xc397864268b919219119035e358356,
  0xd018c326f82c29229a2ab35c34f386,
  0xbe9726b6787a28b28628a389388387,
  0xba969032e07c28928828738c38b38a,
  0xd098d497006829f29d29134b34a349,
  0xd118e0c6c8e029329a2ab34e34d34c,
  0xd198f275101c29329a2ab34e34f34c,
  0xd21901e3c00429229a2ab35c34f34c,
  0xd2991036287629729d2bb35735a353,
  0xd3192640a8fa2972922bb34a35a353,
  0xd390572708cb29729d2bb34a35a353,
  0xd419306608c329729d2bb34a357353,
  0xd49941d710f029829729536237c384,
  0xd49941d718f129929729536237c384,
  0xbf19516680f12ba2b92b838e36c38d,
  0x809960a348bb39439339239139038f,
  0x819973e4d02c29328b28c395369364,
  0xd51989c7203d28f28e28c385369364,
  0xd51989c7289628f28e28d385369364,
  0xd5999305382d29f29d29039635635d,
  0xd619a131101529f29d29034b35635d]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part6_ok : part6.all (test data) = true := by decide +kernel
def part7 : List Nat := List.map inflate [
  0xd699b9d730cb28f28d28c36d35835d,
  0xd719c44738fa28f28d28c36f35835d,
  0xd799d4a740d028f28d28c36e35835d,
  0xd819e9e718f728f28d28c37035835d,
  0xd898197440c028f28d28c36e36d35d,
  0xd919393748ed28f28d28c37036f35d,
  0xd999e95750ad29729d2bb34a35735a,
  0xda19f1e500472a328e29a35f34e351,
  0xda9a09c430bc2a328e29a34834e351,
  0xdb18732268e62a328e29a34835f351,
  0xdb968017581c29f29d29134b34a356,
  0xdc1a12c5e050299298295352372371,
  0xdc9a23d1705b29929829535c372371,
  0x81197304c8b6299298297397372371,
  0xdd1a3262e08829929829535c352371,
  0xdd9101676020299298295352379378,
  0xde1a4267682429929829535c379378,
  0xde9a4267710229929829535c352378,
  0xdf1a2542682d29928729139836237c,
  0x881a5694f83339e39d39c39b39a399,
  0xdf9a6633188c29929829535c352372,
  0xc199516690f02ba2b92b838e36c39f,
  0xc21838e698962aa2a92a83a13a0366,
  0xc29838e6a03d2aa2a92a83a23a0366,
  0xe01a760778f529929829535c352379,
  0xe09a8332c8f52a328e29034835f34e,
  0xe11a99f2308c2a328e29a34835f34e,
  0xe198c54780b628f28d28c36e36d358,
  0xe2119580307928f28d28c37036f358,
  0x389aa4a2805028e28d28c3a336e36d,
  0xa49cd1d5d0e03ba3c63c535f3c4346,
  0xa49ce1d5d0e03cb3ca3b83c93c83c7,
  0x1001cf49550683cd3cc3bc389388387,
  0x1001d049550683be3cf3ce362361360,
  0x1009cd502c8683bf3c63d33d23d13d0,
  0xd11cf296c8e03d43cc3b9365364363,
  0x1009ce502c8683d63ca3bd35535a3d5,
  0xd11d0296c8e03bb3cf3d738c38b38a,
  0xd19d1275101c3da3d93d8352351350,
  0xd21d21e3c0043ba3d93d835f351350,
  0x1011b37f8586d3db3c13c0369364368,
  0x1019a1480d0e43db3c13c034e364368,
  0x1021a17f6507e3db3c13c034e369368,
  0x1029d31e218163dc3c23c035735a353,
  0x1031d4427908d3dc3c23c034a35a353,
  0x1039d59c6583e3dc3c23c034a357353,
  0x1041d64c0f01c3da3de3dd35237c384,
  0x1049ba632e0153be3de3dd36237c384]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part7_ok : part7.all (test data) = true := by decide +kernel
def part8 : List Nat := List.map inflate [
  0x1011d7a18586d3e33e23e13663e03df,
  0x101968360d0e43e33e23e13e43e03df,
  0x102168a16507e3e33e23e13e43663df,
  0x1029d81e218163e73e63e536c39f38d,
  0x1031d9427908d3e73e63e538e39f38d,
  0x1039da9c6583e3e73e63e538e36c38d,
  0x1051ad277a0b83db3c13c034e369364,
  0x1059db0b520043e33e83b9385369364,
  0x1061dc1e2e8c53ba3b93b835f34e364,
  0x1069c834500b13bb3b93b835f34e364,
  0x1071bc60860b13bb3ba3b835f34e364,
  0x1079dd0b058c53bb3ba3b935f34e364,
  0x1081de08868493dc3c23c034a35735a,
  0xd61df13110153e73e93bd35935735a,
  0x1089e09c5c8483be3bd3bc36234a35a,
  0x1091e1426683c3bf3bd3bc36234a35a,
  0x1099e2008703c3bf3be3bc36234a35a,
  0x10a1e319610483bf3be3bd36234a35a,
  0x10a9a99f530b83c33c13e135f34e351,
  0x10b1e48a2207e3c33c13e134834e351,
  0x10b9e58a2386d3c33c13e134835f351,
  0xdb967017581c3e73e93ea359358357,
  0x10518e2f7a0b83e33e23e13e43663e0,
  0x10c1e638878db3c23c13c0397372371,
  0x10c9e7191c0643c33c13c0397372371,
  0x10d1e719880d23c33c23c0397372371,
  0x10d99a2d4c01e3c33c23c1397372371,
  0x10e1e810888a33c23c13c036d372371,
  0x10e9e97e890373c33c13c036d372371,
  0x10f1ea22898713c33c23c036d372371,
  0x10f9eb00358603c33c23c136d372371,
  0x1101ecab320623c23c13c036e372371,
  0x1109edac8a0933c33c13c036e372371,
  0x1111ee10730513c33c23c036e372371,
  0x1119efa7240ae3c33c23c136e372371,
  0x1121ac492d0e33c23c13c03a3372371,
  0x11296f65368f33c33c13c03a3372371,
  0x1131f01d008dc3c33c23c03a3372371,
  0x1139f1ad8a8d63c33c23c13a3372371,
  0x1141b2188b0343c23c13c036d397371,
  0x1149f21d2d8573c33c13c036d397371,
  0x1151eb00178d93c33c23c036d397371,
  0x1159f3200f0e13c33c23c136d397371,
  0x1161f488440923c23c13c036e397371,
  0x1169f5ae068663c33c13c036e397371,
  0x1171f69f1a09a3c33c23c036e397371,
  0x1179f7ae1106f3c33c23c136e397371,
  0x11817c257a09f3c23c13c03a3397371]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part8_ok : part8.all (test data) = true := by decide +kernel
def part9 : List Nat := List.map inflate [
  0x1189f8313c8593c33c13c03a3397371,
  0x1191f929558fe3c33c23c03a3397371,
  0x1199faaf8b8143c33c23c13a3397371,
  0x11a1fb421b0603c23c13c036e36d371,
  0x11a9fc9d8c0373c33c13c036e36d371,
  0x11b1fd644c8713c33c23c036e36d371,
  0x11b9feb0630a33c33c23c136e36d371,
  0x11c1ffa4658e13c23c13c03a336d371,
  0x11ca0029410573c33c13c03a336d371,
  0x11d1fb428c8d93c33c23c03a336d371,
  0x11da01268d0343c33c23c13a336d371,
  0x11e20293570c13c23c13c03a336e371,
  0x11ea03b18d8743c33c13c03a336e371,
  0x11f204015f06b3c33c23c03a336e371,
  0x11f9916b8e0863c33c23c13a336e371,
  0x1202051d8e8233ed3ec3eb375374373,
  0x1209a4584204e3ed3ec3eb376374373,
  0x1211ef648f09d3ed3ec3eb376375373,
  0x1219ef642a8873ef3ee3eb37736f373,
  0x1221fe93550413ef3ee3eb37036f373,
  0x122a065c8f84e3ef3ee3eb370377373,
  0x1231f231648ac3f33f23f13983f03a5,
  0x123a07220209d3f33f23f13f43f03a5,
  0x12420829340233f33f23f13f43983a5,
  0x124a0904900203f73f63f537a379378,
  0x1251d9938d0d73f73f63f537b379378,
  0x125a0ab22c8323f73f63f537b37a378,
  0x12620b9f9081c3e33e83ea385358369,
  0x126a0c3d338493c33c23e536234a37c,
  0x12716f191d83e3c33c23e537d34a37c,
  0x127a0d0b438163c33c23e537d36237c,
  0x12816fb30d07f3f73f93f838138037f,
  0x1289f10a170533f73f93f837b38037f,
  0x12920eb4160773f73f93f837b38137f,
  0x1299c2b5088323fe3fd3fc3fb3953fa,
  0x12a20f7d2a0773fe3fd3fc3aa3953fa,
  0x12a97240320533fe3fd3fc3aa3fb3fa,
  0x12b210138a0fc4024013fc4003ff3fa,
  0x12ba11b60a8324024013fc4033ff3fa,
  0x12c1f0313b8d74024013fc4034003fa,
  0x12ca1233910863c23c13c036d397372,
  0x12d21312918743c33c13c036d397372,
  0x12da144c9206b3c33c23c036d397372,
  0x12e215310c0c13c33c23c136d397372,
  0x12ea168a928eb3c23c13c036e397372,
  0x12f1ba353c8463c33c13c036e397372,
  0x12f99206930403c33c23c036e397372,
  0x1301fea3938273c33c23c136e397372]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part9_ok : part9.all (test data) = true := by decide +kernel
def part10 : List Nat := List.map inflate [
  0x1309d929940953c23c13c03a3397372,
  0x13121763368b03c33c13c03a3397372,
  0x131a18419486a3c33c23c03a3397372,
  0x132219b74c0e93c33c23c13a3397372,
  0x132a07b8950ae3c23c13c036e36d372,
  0x13321a96958933c33c13c036e36d372,
  0x133965b0580513c33c23c036e36d372,
  0x134168752d0623c33c23c136e36d372,
  0x134976b90d06f3c23c13c03a336d372,
  0x13521bb9258663c33c13c03a336d372,
  0x135a1c270889a3c33c23c03a336d372,
  0x13621d774c0923c33c23c13a336d372,
  0x1369e837230273c23c13c03a336e372,
  0x1371df3c358463c33c13c03a336e372,
  0x137a1e17960403c33c23c03a336e372,
  0x13821f7f968eb3c33c23c13a336e372,
  0x10822008868493e73e63e538e36c39f,
  0x10aa2172530b83db4043d83a13a0366,
  0x10b1ecba2207e3db4043d83a23a0366,
  0x10ba22ba2386d3db4043d83a23a1366,
  0x126a233d338493dc4073dd40640536c,
  0x12716d191d83e3dc4073dd40840536c,
  0x127a240b438163dc4073dd40840636c,
  0x138a2563950fc3f73f63f537b37a379,
  0x1392262a1a8793f340d40c40b40a409,
  0x1399e8310b0413f340d40c3f440a409,
  0x13a2273f9704e3f340d40c3f440b409,
  0x13aa0722978873f340d40c3f440b40a,
  0x13b1e4bb1c8e43c33c13e134835f34e,
  0x13ba28002988d3c33c23e537d36234a,
  0x13c1d5851c87f3fe3fd3fc3aa3fb395,
  0x13ca290e9804e3f33f23f13f43983f0,
  0x13d22aa9988323f73f93f837b381380,
  0x13da0093858ac3ed3ec3eb376375374,
  0x13e1727b990d63c23c13c036e36d397,
  0x13e9d5bc638f33c33c13c036e36d397,
  0x13f1d929998dc3c33c23c036e36d397,
  0x13fa2b505d0e33c33c23c136e36d397,
  0x14022cbd9a0143c23c13c03a336d397,
  0x140a2d93358593c33c13c03a336d397,
  0x14122e1d0e0fe3c33c23c03a336d397,
  0x141a2f399a89f3c33c23c13a336d397,
  0x142230232d0e93c23c13c03a336e397,
  0x142a3113638b03c33c13c03a336e397,
  0x143232329b06a3c33c23c03a336e397,
  0x1439f01d9b8953c33c23c13a336e397,
  0x13b1ecbe1c8e43db4043d83a23a13a0,
  0x144233a21801e3c23c13c03a336e36d]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part10_ok : part10.all (test data) = true := by decide +kernel
def part11 : List Nat := List.map inflate [
  0x144a349c978643c33c13c03a336e36d,
  0x1452349c948d23c33c23c03a336e36d,
  0x145a35599c0db3c33c23c13a336e36d,
  0x1462365d8e8793ef3ee3eb37037736f,
  0x13b9f0002988d3dc4073dd408406405,
  0x146a379e9c8204024013fc4034003ff,
  0x1a227250b308c4a52fc30e34d4a4346,
  0x1a225d50b304e4a52fc30e3883633c7,
  0x12b981b70a8324a94a84a74a638f4a4,
  0x12b966b70a8cb4a94a84a734e364363,
  0xd38b77a7083230b2f84aa3d236138a,
  0xd38b872708cb30b2f84aa3554ab349,
  0xa2a181a5b8564a34a230339038f34c,
  0xa31960a5c0314a34a23034a638f34c,
  0xa2a471a5b88d4a34a2303369364368,
  0xa32730a5c0164a34a230334e364368,
  0xa3a6c461d03e4a34a230334e369368,
  0x1a2a74939008c4ae4ad4ac36234a361,
  0x1a2a75949004e4ae4ad4ac39a4af4ab,
  0xa52760d5d8494a34a230334e369364,
  0x1a31b642650b83074a14a036234a37c,
  0x1a39838f7a07e3074a14a037d34a37c,
  0x1a418303210e43074a14a037d36237c,
  0x1a417d03210b53074a14a034b39a399,
  0x1a49a28f4486d3074a14a037d36234a,
  0x1a49a38f448253074a14a034b39a4af,
  0xd4a80197109633433333235c34f34c,
  0xd4a80197183d33533333235c34f34c,
  0x1b19b6c94301a3343334cd34e36634c,
  0x1b223e1d150553343334cd36736634c,
  0x1b298765430213343334cd36734e34c,
  0x1b31afd2440653343334cd37b34e34c,
  0xd32176b0a8f54d73324d63524d54d4,
  0xd322d640a8fa4c84da4d93524d54d8,
  0xd4a811d710f04c94c833835c4d336b,
  0xd4a811d718f14ca4c833835c4d336b,
  0x1b3a6c562a8bf4c933833734a36c36b,
  0x1b42828c440aa4c933833734b36c36b,
  0x1b4a4b304409e4c933833734b34a36b,
  0x1b524c7a130984c93383373f434a36b,
  0xd528329720f133933833634b35635d,
  0xd528329728f033933833734b35635d,
  0xd52849c7203d3334ce4cc3674cb35d,
  0xd52849c728963334ce4cd3674cb35d,
  0x1b59d325539003394ce4cf36d35835d,
  0x1b61916b180e83394ce4cf36e35835d,
  0x1b69b642180893394ce4cf36e36d35d,
  0x1b72521f0c01e4d24c8332352372371]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part11_ok : part11.all (test data) = true := by decide +kernel
def part12 : List Nat := List.map inflate [
  0x1b7a85005d0894d24c833235c372371,
  0x1b820d39079004d24c833235c352371,
  0x1b8a4b30140984c933833734b34a373,
  0x1b9286d3428653343334cd36734e3fa,
  0x1b9a12330d0e84d24c833235c352372,
  0x1ba285c50c01a3343334cd36734e366,
  0x1baa3e89978bf4c933833734b34a36c,
  0x1bb1f822150fa4de3394dd4dc4db358,
  0xe0a31332c8f54e14ce4e04df4db358,
  0x1bba66a05701e3394ce4cf36e36d358,
  0x5ba82531487c5065055043c93c83c7,
  0x1cda687a4802d50950850735c4d349e,
  0x1ce221aa4c0e050c50b50a36734e4a4,
  0x1ce9f1332c07a50f50e50d3d23d13d0,
  0xd4a8c19710964fe4fd4fc35f351350,
  0xd4a8c197183d4ff4fd4fc35f351350,
  0x1cf28d412d0e650b4fc510369364368,
  0xd31846b0a8f55094fc51034e364368,
  0x1cf9ad274488c50b4fc51034e364368,
  0x1d028e195c0bc50b4fc51034e369368,
  0x100a6b502c86851150850734a4ab36b,
  0x1041ec4c0f01c51150850734a4d336b,
  0x104a33632e01550950850735c4d336b,
  0x1d0a8fc3b703d5145135123e43663df,
  0x1d12900b2a04750b4fc51034e369364,
  0x1d1a3b418a82c50c50b51549f4cb35d,
  0x105a910b5200450c50b5153674cb35d,
  0x1d2292181108850250150036d35835d,
  0x1d2a93134e08c50250150036e35835d,
  0x1d329434050f550250150040035835d,
  0x1d3a2918a390250250150040335835d,
  0x1d424f082185b50250150036e36d35d,
  0x1d4a2918b782450250150040340035d,
  0x1d524f3e1802d51150650037435735a,
  0xd529529720f150350250035935735a,
  0xd529529728f050350250135935735a,
  0x1d5a960f1283351b51a519518517516,
  0x1d617b40220bb52152051f51e51d51c,
  0x1d6a3a54af82c4ff50d50a38135f351,
  0x1d728fc38d0965145135123e43663e0,
  0x1d7a3b3e7c8b64ff4fe4fd352372371,
  0x1d82973a480c04ff4fe4fd35c372371,
  0x1d8a611b758504ff4fe4fc397372371,
  0x1d92987e530cb4ff4fe4fd35c352371,
  0x1262999f9081c50c50b50a36734e4cb,
  0x1d9a9a16060ad52250350836234a37c,
  0x1da23c17190c352250350837d34a37c,
  0x1daa12531907652250350837d36237c]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part12_ok : part12.all (test data) = true := by decide +kernel
def part13 : List Nat := List.map inflate [
  0x1db29b1bb80d04ff4fe4fd35c352372,
  0x1dba9c953b8f052552452340640536c,
  0x1dc29c95af8f152552452340840536c,
  0x1dca9d0eb88794ff4fe4fd35240a409,
  0x1dd23c31b90ed4ff4fe4fd35c40a409,
  0x1dda9a04b98f74ff4fe4fd35c352409,
  0x1de29e2c048fa4ff4fe4fd35c35240a,
  0x1de9e4449d05050250150036e36d358,
  0x1df29f95ba020502501500403400358,
  0x1bb21e22150fa52250351537d36234a,
  0x1dfaa02f138cb52250350837d36234a,
  0x1e023a7aba8b65035015003a336e36d,
  0x1dfaa7301383256055f55e3c83d5387,
  0x1dfaa82f138cb56055f55e4ab349360,
  0x1cfaa9494488c56356256136534d4a4,
  0x1cfa5b494484e56356256138c3c43d0,
  0x122aaa318f88c56656556434a35a3d5,
  0x122aab288f84e566565564567516349,
  0x1f5a8f53170e455d56855b35735a353,
  0x1f624f1cb306d55d56855b34a35a353,
  0x1f6a8f1c9a87e55d56855b34a357353,
  0x1f5aac53170b555d56855b51751636b,
  0x1f62921cb302555d56855b56751636b,
  0x1f7297235803256c56b56a51d56934d,
  0x1f72a323580cb56c56b56a35f34e3c4,
  0x1f7a85009d0b855d56855b34a35735a,
  0x1f823243bf05655c56d55a36751d51c,
  0x1f8aadd6bf84955c56d55a35f34e351,
  0x1f923ed16003e55c56d55a34834e351,
  0x1f825a43bf08d55c56d55a34835f351,
  0x1f997b404403155c56d55a36751d569,
  0x1f996c404401655c56d55a34835f34e,
  0x5b9d5531487c5a25a15a035f3c4346,
  0x1cea71332c07a5a55a45a335535a3d5,
  0x1d09f7dab703d5a85a75a634e369368,
  0x2092b022570b95a85a75a63524d33a4,
  0x209ab1adc10335a85a75a635c4d33a4,
  0x20a2b2337c8ca5a85a75a635c3523a4,
  0x1d71f7da8d0965a85a75a634e369364,
  0x20aab300118f55ab5aa5a93584cb35d,
  0x1d61f189220bb5ab5aa5a93ab4cb35d,
  0x20b2b4d1428265ab5aa5a93ab35835d,
  0x20ba6adb3208f5ab5aa5a93ab3584cb,
  0x20c2b51b828fa5a85a75a635c3524d3,
  0x1dbab4953b8f05ab5aa5a936234a37c,
  0x1dc2b495af8f15ab5aa5a937d34a37c,
  0x1d628289220bb5c65c55c437d3a6360,
  0x2162a3dd3207c5c95c85c736734e4a4]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part13_ok : part13.all (test data) = true := by decide +kernel
def part14 : List Nat := List.map inflate [
  0x209a5cdec10335cc5cb5ca3653a9368,
  0x216abb31540f65c95c85c735237c384,
  0x1ce9ee332c07a5cf5ce5cd34a4ab36b,
  0x216abc31540f65cf5ce5cd34a4d336b,
  0x2171ecbe210e75cf5ce5cd385358369,
  0x2171d6be210e75c95c85c736734e4cb,
  0x219909290d8c95e15e05df5de5dd5dc,
  0x21a2be790f8681f71f61f55e45e35e2,
  0x21a2bfd40f8845e83013035e75e65e5,
  0x21aac0012e8e01ff1fe1fd5eb5ea5e9,
  0x21aac1002e8903073065ef5ee5ed5ec,
  0x21b2c23d4f0452f92f82f75f25f15f0,
  0x21b948040985e2fd2fc2fb5f55f45f3,
  0x21c14939b080d2fe2fd2fb5f85f75f6,
  0x21c99c437a0842042032025f85f95f6,
  0x21d12324130da5ff5fe5fd5fc5fb5fa,
  0x21d9233d4f0092f92f72f6602601600,
  0x21e2c30d1c890207206205602603600,
  0x21f9c479438f6204203202612611610,
  0x2201cab5438d4204203202613611610,
  0x21fa2c7943903204203202616615614,
  0x220ac599330ab207206205619618617,
  0x220ac66b330e720720620561c61b61a,
  0x221143937085f20720620561c61b61d,
  0x221ac7171c8294d74da4d062061f61e,
  0x2201f6a5438d43334cd623612622621,
  0x21fac8d2438f63334cd623613622621,
  0x2222c9310885f62633833761c625624,
  0x222aca33c30e7626338337613625624,
  0x22321c805c0d4334333629628627610,
  0x2212cb937085f62c4c933862b62a61a,
  0x223accd35c0f633433362962862761d,
  0x220acd6b330e762c4c933862b62a61d,
  0x2242ce06480294d14e04dd62f62e62d,
  0x2239c0785c0f656f56e638612611610,
  0x2239fa785c10356f56e63863b63a639,
  0x222ad121c30ab63f57357263e63d63c,
  0x222ad233c30e763f57357261c61b61a,
  0x2222d3310885f63f57357261361b61a,
  0x2231c7a95c0d456f56e63861261161d,
  0x22fae4708582050c50b653652651650,
  0x2302e51e428e2658657508656655654,
  0x1d8ae61b7585052250350164f64e659,
  0x230ae70e9a0b35284fd65b65a643642,
  0x2312e1151e8b84fe4fd4fc64a643642,
  0x231ae8175107e4ff4fd4fc64a643642,
  0x23229d173186d4ff4fe4fc64a643642,
  0x232ae84f2e8e44ff4fe4fd64a643642]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part14_ok : part14.all (test data) = true := by decide +kernel
def part15 : List Nat := List.map inflate [
  0x2332e9b75505c4fe4fd4fc64b643642,
  0x233aeaadc70ec4ff4fd4fc64b643642,
  0x2342daab268074ff4fe4fc64b643642,
  0x234aeb2ab08f64ff4fe4fd64b643642,
  0x2352ec94438615284fd65b64d643642,
  0x235aed63540ce5284fd65b64d65a642,
  0x2362eead678084fe4fd4fc64b64a642,
  0x236aef30438544ff4fd4fc64b64a642,
  0x2372f0782102b4ff4fe4fc64b64a642,
  0x237af1be6c8e54ff4fe4fd64b64a642,
  0x2382f2c72d8f965d50252965c64464c,
  0x238af3440582e65d50252964564464c,
  0x2392f4a0500df65d50252964565c64c,
  0x1d52f53e1802d50350150564f65e64e,
  0x3baf6222a81850250150064464f64e,
  0x239af7422c87d50350150064464f64e,
  0x23a2f81e0889450350250064464f64e,
  0x23aaf53e4d89850350250164464f64e,
  0x23b2f91d4806950250150064564f64e,
  0x23bafa644283850350150064564f64e,
  0x23c2ef4c5783b50350250064564f64e,
  0x23cafb9dc084c50350250164564f64e,
  0x23d2fc54c788d50250150064564464e,
  0x23dafd353c01650350150064564464e,
  0x23e2e7aa4e83e50350250064564464e,
  0x23eafeddc804950350250164564464e,
  0x1d5aff0f1283366166050865f656655,
  0x23f300e14309950b665664663662652,
  0x1d630145220bb50b668667666662652,
  0x1d6af77ac882c4fe50e4fc64b64a669,
  0x23fb02943687966c50850766b66a656,
  0x2402f2cb368c65284fd65b64d65a643,
  0x240b0379270654fe4fd4fc64b64a643,
  0x2413048b278014ff4fd4fc64b64a643,
  0x241b0588238354ff4fe4fc64b64a643,
  0x2422f5e2170034ff4fe4fd64b64a643,
  0x242b06240281552552452366f66e66d,
  0x243307e243804514513512672671670,
  0x243b0873440e750250150064564464f,
  0x244309c14786350350150064564464f,
  0x244b0a4ac90a950350250064564464f,
  0x2452fa640d04a50350250164564464f,
  0x1e02f77aba8b64fe4fc51064b67364a,
  0x245b0bb4180de65d50252964565c644,
  0x1f5b2553170e46aa6a96a865e64e648,
  0x1f62f51cb306d6aa6a96a86ab64e648,
  0x1f5b2653170b56aa6a96a8656655654,
  0x1f63271cb30256aa6a96a86ac655654]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part15_ok : part15.all (test data) = true := by decide +kernel
def part16 : List Nat := List.map inflate [
  0x1f6b261c9a8196aa6a96a86ac656654,
  0x252b28083c81c56855e6a86a46ab654,
  0x25332900c986856855e6a86ad6ab654,
  0x253b2ac38d81c6af56356d6636ae69a,
  0x25432b7aca08d69d69c69b64d67b69a,
  0x254b1f251681656369c69b64d67b69a,
  0x25532ce65f03e56369d69b64d67b69a,
  0x255b0de76a04956369d69c64d67b69a,
  0x25432d72ca05669d69c69b6a069f69e,
  0x254b1d9e1683156369c69b6a069f69e,
  0x25532ea35f0d156369d69b6a069f69e,
  0x255b2fe76a08356369d69c6a069f69e,
  0x256330554a8bd56f56e63865a643642,
  0x256b31172e0f856f56e63864d643642,
  0x253b30b38d87856f56e63864d65a642,
  0x25731c1a828b86a26a155e6a467a64c,
  0x257b2d536107e6a36a155e6a467a64c,
  0x25833253ca86d6a36a255e6a467a64c,
  0x258b2d1c108e46a36a26a16a467a64c,
  0x259333b14381763f57357265c64464c,
  0x259b34992d84463f57357264564464c,
  0x252b35083c87863f57357264565c64c,
  0x25731a1b828856a26a155e6a76a66a5,
  0x257b2b59610196a36a155e6a76a66a5,
  0x25833659ca8256a36a255e6a76a66a5,
  0x258b2b0f108b56a36a26a16a76a66a5,
  0x25332900c986863f5735726856816a5,
  0x1f7b0d009d0856aa6a96a86ac656655,
  0x1f8b37a2bf8836af6b26b16626b0652,
  0x1f9333db600d16af6b26b16636b0652,
  0x1f83384bbf0566af6b26b1663662652,
  0x1f83394bbf08d6af6b26b164764a669,
  0x25a307734d86756f56e63864d65a643,
  0x25ab3a9b4d8e06af56356d6636ae6b3,
  0x25ab3ab44d8e056f56e6386a0680684,
  0x1f9b0145440316af6b26b16636626b0,
  0x1f9b1745440166af6b26b164764a6ae,
  0x25b33029c304f63f57357264565c644,
  0x263b4f3c658556df6de6ed6ae67c6ec,
  0x264350a34401a6df6de6ed66367c6ec,
  0x264b51894381a6df6de6ed6636ae6ec,
  0x22fb5270858206df6de6ed67c659646,
  0x2653096b078986ef6dd6dc6ab6ee654,
  0x265b533e2e09e6ef6dd6dc6ab676654,
  0x26634f94980bf6ef6dd6dc6f0676654,
  0x245354640d04a6ef6dd6dc673676654,
  0x266b550fcb8bf6ef6dd6dc6f06ab654,
  0x2673565c320656df6de6ed6636ae6f1]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part16_ok : part16.all (test data) = true := by decide +kernel
def part17 : List Nat := List.map inflate [
  0x233357a45505c6df6de6ed66367c659,
  0x267b583d2a04b5a85a75a665a643642,
  0x268359226c8805a85a75a664d643642,
  0x268b5a5b140ab5a85a75a664d65a642,
  0x26935b4d140395a85a75a66f265a642,
  0x269b56aa7307b5ab5aa5a965c64464c,
  0x26a341994289b5ab5aa5a964564464c,
  0x26ab5c24521035ab5aa5a964565c64c,
  0x26b30c33230185ab5aa5a968968864c,
  0x26bb5da22d0216df6de6ed6636ae67c,
  0x26c30273368aa6ef6dd6dc6f06ab676,
  0x23fb5e94368796ef6dd6dc649673676,
  0x26caece8218305a85a75a664d65a643,
  0x26d3261dcc00e5ab5aa5a964565c6f3,
  0x242b5f24028155ab5aa5a96896886f3,
  0x242353e9170035a85a75a664d687686,
  0x243360e9438045a85a75a66f2687686,
  0x26db5801520cc5ab5aa5a964565c644,
  0x2783388b2d0157227177167217206f4,
  0x278b25347a8a25c95c85c77236526f4,
  0x2783698b2d0067227177166bd6bb6d8,
  0x27936a50058795c95c85c764b6bb6d8,
  0x1736b6b0782d7227177167217206e1,
  0x26536c6b0789872471b71a6ac6b6648,
  0x26ab6d24521035c65c55c46a46ab654,
  0xbeb6e13678425c65c55c46ad6ab654,
  0x279b6f9c060047197187276f9726725,
  0x223704c1902c7197187276e0726725,
  0x279b7126060127197187276d96b66b5,
  0x2673135c3206571d71c7286476b06bb,
  0x27a3720b970205cf5ce5cd6d964f6b6,
  0x268b734d140ab5cc5cb5ca6636ae69a,
  0x1e03704cba8b65c95c85c764b64e659,
  0xbeb6e136784272b72a7296856816a5,
  0x27ab0294650c45cf5ce5cd6f972c656,
  0x27b340e24d8dd5cc5cb5ca6636ae6b3,
  0x27b340e94d8dd72f72e72d6a0680684,
  0x27baf061cd0505cf5ce5cd67364a64f,
  0x28037a780a0686c0754753752751750,
  0x280afd61140da75a759758757756755,
  0x28131d9ece85e56369d69c75d75c75b,
  0x281b7b4c4a8e07627616b876075f75e,
  0x28037c5a0a0846af56d766765764763,
  0x281b7d424a89076a5686a8769768767,
  0x2822fd084c0096a36a26a176d76c76b,
  0x282b7ed66389063f57357276e76c76b,
  0x28337f08428456a26a155e77177076f,
  0x283add1d8c8c9777776775774773772]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part17_ok : part17.all (test data) = true := by decide +kernel
def part18 : List Nat := List.map inflate [
  0x28431f253300d69d69c69b77a779778,
  0x284a9e1a2808456f56e63877a77977b,
  0x2862a86a548426c075475378e78d78c,
  0x2862a7d45487a6c075475379179078f,
  0x286aa549b08dd7627616b8794793792,
  0x286aa641b087c7627616b8797796795,
  0x287381db6c90463f57357279a799798,
  0x287b823f1181b56f56e63879d79c79b,
  0x28a3870b028037a97a87a77a67a57a4,
  0x28ab884ccf0437af7ae7ad7ac7ab7aa,
  0x28b38969cf8187af7b47b37b27b17b0,
  0x28bb8a26c38ea7b97b87a77b77b67b5,
  0x28c38b177f0c87bd7bc5a27a27bb7ba,
  0x28cb8c997a05f7bc6dd6dc7bf7be79e,
  0x28d38d422885c7bd6dd6dc7c17c079e,
  0x28db8e41140c77bd6dd6dc7c27c079e,
  0x28e38f01d01017bd6dd6dc7c27c179e,
  0x28eb909cd088a6ef6dd6dc7c27c179e,
  0x28f39108cd8ba7c67b97c57b67c47c3,
  0x28fb9203cd88b6e86e77c57c77c47c3,
  0x290393d62c0fb6e85a27c57a37c47c3,
  0x290b9401aa8b46df6de7cb7ca7c97c8,
  0x291395690e0af6df6de7cb79f7c97c8,
  0x291b8db7d101f6df6de6ed79f7c97c8,
  0x29239661170116df6de7cb79f7ca7c8,
  0x292b971dd18337bc6dd6dc7cc7bf7be,
  0x293398323083f5a56dd6dc7ce7cd7be,
  0x2863995e548426e77d07c57cf7c77c4,
  0x286b8649b08dd7d57d46ea7d37d27d1,
  0x293b9adb431047d46e36ea7d67d27d1,
  0x294381d1638dd5ab5aa5a97d97d87d7,
  0x294b4d5cd20977d57ad7db7da7d37ac,
  0x29538499548bb6df6de7df7de7dd7dc,
  0x295b9b320c84a6df6de7cb79f7ca7c9,
  0x29639c532d0d57bd6dd6dc7c27c17c0,
  0x296b9dcb0406c6df6de5a07e17de7e0,
  0x29739e55358727d55a36e97da7d37a2,
  0x297b9fb13c0d46df6de7df79f7de7dd,
  0x2983a0c7860f25a37cb7df7a37e37e2,
  0x287ba13b1181b6e76e47d07cf7e47c7,
  0x298ba258d204d7d56ea6e97da7d37d2,
  0x2993a3ea228425a85a75a67e77e67e5,
  0x28a3b90b028038288278267b77b57e8,
  0x2783a48b2d01582b82a8297b77b57e8,
  0x28a3ba290281082882782682e82d82c,
  0x2783bb8b2d00682b82a82982e82d82c,
  0x173bc6b0782d82b82a8297b77b582f,
  0x28b3bd69cf8188328318307f07ab7aa]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part18_ok : part18.all (test data) = true := by decide +kernel
def part19 : List Nat := List.map inflate [
  0x279bbe9c060048358348337f07ab7aa,
  0x223bf4c1902c8358348338367ab7aa,
  0x28b3c08fcf805832831830839838837,
  0x279bc12606012835834833839838837,
  0x28cbc2997a05f83a71b71a7c07bb7ba,
  0x2a0bc36b1b84a71c71b71a7c07bb7ba,
  0x2a13c4412d09e71c71b71a7e37bb7ba,
  0x2a1bc573448bf71c71b71a7a37bb7ba,
  0x1e03bf4cba8b65cf5ce5cd7a37bb7ba,
  0x28d3c6422885c83b71b71a7cc7bf7ba,
  0x27a3c7299703a7197188257cc7bf7ba,
  0x2a23c8689d05571d71c71b7e27a27ba,
  0x2a2bc9940d01a71d71c71b7e37a27ba,
  0x2a33ca730782171d71c71b7e37e27ba,
  0x2a3bc81e398bf71c71b71a7a37e37ba,
  0x292bcb1ed18a283a71b71a7ca7c97c8,
  0x2a43cc731806e71c71b71a7ca7c97c8,
  0x292bcd1dd183383a71b71a7c17c07bb,
  0x2a43ce731807971c71b71a7c17c07bb,
  0x2a4bcf94180aa71c71b71a7a37e37bb,
  0x2a53c4d1148035c65c55c480283c7fe,
  0x2a5b81d1638125c65c55c47d67d27d1,
  0x2a639ad14100472b72a72979a799798,
  0x2a53c4d11480372b72a72983d799798,
  0x27abb794650c47197188257cc7bf83e,
  0x2a6bd0540c86e8207177167e37dd7dc,
  0x295bd1320c84a71d71c83f7e37dd7dc,
  0x2a73d200790a28207177168407dd7dc,
  0x2953b299548bb71d71c8417e27ca7c9,
  0x2a7bd30ab302071d71c71b7e27ca7c9,
  0x2953b36b548c471d71c8417c27c17c0,
  0x2a7bd40ab303a71d71c71b7c27c17c0,
  0x2a83d5b74f01a71d71c71b7e37e27a2,
  0x27bbd661cd0505c95c85c77e37e27a2,
  0x297bd7b13c0d471d71c8417e37e27ca,
  0x2333bca26005c71d71c71b7e37e27ca,
  0x2a8bd81a500065cc5cb5ca7cf7e47c7,
  0x2a8bd92c5001572f72e72d79d79c79b,
  0x2a93da0a978185cc5cb5ca7ff842803,
  0x2a93da709781872f72e72d79d79c843,
  0x28a3fe0b02803865863862894861860,
  0x2ba3ff4c48028898897862896895860,
  0x28a4002902810865863862899867866,
  0x2bac019f058cd89a863862875867866,
  0x2bb4024c2d0a089d86389c89486189b,
  0x28b40369cf81886d86b86a86986889e,
  0x2bbc0442678c28a18a086b89f86889e,
  0x28b4058fcf80586d86b86a86f86e8a2]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part19_ok : part19.all (test data) = true := by decide +kernel
def part20 : List Nat := List.map inflate [
  0x28d3e64c288d886d86b8a386f87286e,
  0x2bc406726781b82b82a8298a68a58a4,
  0x2bcc0744b08ef8aa8a982a8a88a78a4,
  0x2bd4087a5d0cd8657177168ab871870,
  0x2bc409726781b7227177168ab871870,
  0x2bdc0a4c7a073820717716874871870,
  0x2a140b412d09e718717716874871870,
  0x2be40cd6380be718820716874871870,
  0x2bec06b11c8d3718820717874871870,
  0x2bf40d9c4d810820717716875871870,
  0x2a1c0e73448bf718717716875871870,
  0x2bfc0fdc53813718820716875871870,
  0x2c0410b70a8a8718820717875871870,
  0x2c0c111855070718825717873872870,
  0x2c13f617828cf719825717873872870,
  0x2a2412689d055719718717873872870,
  0x2c1bf6171a80b719718825873872870,
  0x91413b0270b7718825717874872870,
  0x2c23e7420c8a4719825717874872870,
  0x2a2c09940d01a719718717874872870,
  0x2c2c148f0280c719718825874872870,
  0x2c341564cd052718825717874873870,
  0x2c3c0299cd0a7719825717874873870,
  0x2a34167307821719718717874873870,
  0x2c4402991b00a719718825874873870,
  0x2c4c171da109c820717716875874870,
  0x2a3c121e398bf718717716875874870,
  0x2c54188f04858718820716875874870,
  0x2c5c09941702a718820717875874870,
  0x364194a2602f8b18b08af8ae8ad8ac,
  0x3741ab0270368b78b68b58b48b38b2,
  0x2c641b9c368fd820717716875874871,
  0x2a4c1c94180aa718717716875874871,
  0x2c6c1d5d54875718820716875874871,
  0x2c741ea4180a1718820717875874871,
  0x2c7be5a25289888b88071688d87d871,
  0x2c841f4c0b08286d8bb8ba8698b98b8,
  0x2c8be5a25282d88b8808bd88d87d8bc,
  0x2c9420640282a88382587e88287287c,
  0x2c9be84bd402f8bf82587e8be87287c,
  0x2c7be4c7528b788382087e88287587c,
  0x2ca4194ab209188087f87e8c087d87c,
  0x2c8be4c7528368838208c28828758c1,
  0x2cabe84bd489188a88088987d890887,
  0x2cb421611886571988a88989387388c,
  0x2cbbf4443502c8c488a8898938c388c,
  0x2cabf444d48b688a88088988589388c,
  0x2cc42269d50ee718825717874873872]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part20_ok : part20.all (test data) = true := by decide +kernel
def part21 : List Nat := List.map inflate [
  0x2ccc23618601d719825717874873872,
  0x2a8404b74f01a719718717874873872,
  0x2cd4240b37005719718825874873872,
  0x2cdc2261370f48c98348c88c78c68c5,
  0x2ce41aa0700d871971886a8748ca873,
  0x2cebe5a41a9047197187278748ca873,
  0x2cebe7a41a9048358348338c78cc8cb,
  0x2cf425733805d88389288a8828938cd,
  0x2cfbfc8c8d85088b88a88088d87d890,
  0x2cfbfd8b8d85d88b88a880888885893,
  0x2d743112438b290d90c90b90a909908,
  0x2d918eb518002926925924923922921,
  0x2d99ad463680f926925924927922921,
  0x2e317129d7881997996995994993992,
  0x2e39bc043e90599799c99b99a999998,
  0x2e62f742480ff9c59c49c39c29c19c0,
  0x2e6ae026528a59c59c49c39c69c19c0,
  0x2e729b11d80a69c59c49c39c69c29c0,
  0x2e7ae51e1d85a9cc9cb9ca9c99c89c7,
  0x2e82ff1e2108e9c59c49c39c69c29c1,
  0x25332900c98689d89d79d69d59d49d3,
  0xbeb6e13678429e59e49e39d59d49d3,
  0x2eac3b85438229e59e49e39e89e79e6,
  0x2a53c4d1148039e59e49e39ee9ed9ec,
  0x2eb43d9c898009e59e49e39f19f09ef,
  0x4007d462e0039f79f69f59f49f39f2,
  0x2ebc3e19260009f79f69f59fa9f99f8,
  0x5d8ce633c8429f79f69f5a009ff9fe,
  0x2ec43fb3218229f79f69f5a03a02a01,
  0x2ec91d0b6585aa11a10a0fa0ea06a07,
  0x2ed19d736d0a6a16a15a14a08a13a12,
  0x2ed91e0b5708ea16a15a14a17a13a12,
  0x2ee10c18028a5a16a15a14a17a08a12,
  0x2ee91300440ffa16a15a14a17a08a13,
  0xad959420b068a20a1fa1ea009ff9fe,
  0x2f126a1dd9081a29a28a27a26a25a24,
  0x2f19c89ed9905a2ea2da27a2ca2ba2a,
  0x2fa9a9d14100fabfabeabdaa3aa2aa0,
  0x2fb221a91b802abfabeabdaa3aa2aa1,
  0x2ff44bb1218b2ad4ad3ad2ad1ad0acf]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part21_ok : part21.all (test data) = true := by decide +kernel
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def records : List Nat := ((((part0 ++ part1) ++ (part2 ++ (part3 ++ part4))) ++ ((part5 ++ (part6 ++ part7)) ++ (part8 ++ (part9 ++ part10)))) ++ (((part11 ++ part12) ++ (part13 ++ (part14 ++ part15))) ++ ((part16 ++ (part17 ++ part18)) ++ (part19 ++ (part20 ++ part21)))))
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem pass : records.all (test data) = true :=
  (join (join (join (join part0_ok part1_ok) (join part2_ok (join part3_ok part4_ok))) (join (join part5_ok (join part6_ok part7_ok)) (join part8_ok (join part9_ok part10_ok)))) (join (join (join part11_ok part12_ok) (join part13_ok (join part14_ok part15_ok))) (join (join part16_ok (join part17_ok part18_ok)) (join part19_ok (join part20_ok part21_ok)))))
end J.Cut.Ordered.Tpl.RawTwo
namespace J.Cut.Ordered
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
def templates2 := Tpl.RawTwo.records.map Tpl.deck
end J.Cut.Ordered
namespace J.Cut.Ordered.Tpl.RawTwo
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem decks : records.map deck = templates2 := rfl
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem complete : ∀ t ∈ templates2, ∀ p g, Fits t p g → ∃ a ∈ data.flatten, Maps a p g :=
  checked decks pass
end J.Cut.Ordered.Tpl.RawTwo
namespace J.Cut.Ordered.Tpl
open Projection Orbit
def extract (s : Template) : Pattern := ⟨s.key.2.2.1,s.ties⟩
def Represents (s : Template) (P S : Fam) (mark : I → I) : Prop :=
  ∃ (a : Equiv.Perm H) (b d : Equiv.Perm I),
    (∀ h i, P (a h) (b i) = d ((chart s.key).P h i)) ∧
    ∀ e ∈ s.ties, linked P S mark b d e
variable {M m r c w : ℕ} {P S : Fam} {mark : I → I} {s : Template}
theorem represent (a : Maps (extract s) (fun h i => P h i) (fun h i => mark (S h i))) :
    Represents s P S mark := by
  obtain ⟨u,v,x,hu,hv,hx,perm,edges⟩ := a
  exact ⟨Equiv.ofBijective (act 5 u) (Finite.injective_iff_bijective.mp (bij_sound hu)),
    Equiv.ofBijective (act 6 v) (Finite.injective_iff_bijective.mp (bij_sound hv)),
    Equiv.ofBijective (act 6 x) (Finite.injective_iff_bijective.mp (bij_sound hx)),perm,edges⟩
theorem sound (fit : Encodes M P S mark) (ok : check M (extract s) m r c w = true) :
    Represents s P S mark :=
  represent (maps (p := fun h i => P h i) (g := fun h i => mark (S h i)) fit ok)
theorem batch_sound {T : Table} {L : List Template} {D : List ℕ}
    (keys : T.flatten = L.map extract)
    (ok : ∀ t ∈ D, ∀ q f, Fits t q f → ∃ a ∈ T.flatten, Maps a q f) :
    ∀ t ∈ D, ∀ P S mark, Encodes t P S mark → ∃ s ∈ L, Represents s P S mark := by
  rw [keys] at ok
  intro t ht A B f fit
  obtain ⟨a,ha,eq⟩ := ok t ht (fun h i => A h i) (fun h i => f (B h i)) fit
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  exact ⟨v,hv,represent eq⟩
end J.Cut.Ordered.Tpl
namespace J.Cut.Ordered.Tpl
open Projection Orbit
theorem realise {n : ℕ} {A B : Fam} {R C U : Seq} {L : List {t : Template // t.good}}
    (a : Deck n A B R C U) (e : Equiv.Perm H) (mark : I → I)
    (h : ∀ i j, mark i = mark j → U i = U j)
    (w : ∃ t ∈ L, Represents t.val (A ∘ e) (B ∘ e) mark) : Realises L A R C := by
  obtain ⟨t,ht,u,x,y,per,ed⟩ := w
  refine ⟨t,ht,u.trans e,x,y,per,fun f hf => ?_⟩
  obtain ⟨v,k,l,r,z⟩ := ed f hf
  change R (x f.1) + C (y f.2.1) = R (x f.2.2.1) + C (y f.2.2.2)
  change A (e v) (x f.1) = y f.2.1 at l
  change A (e k) (x f.2.2.1) = y f.2.2.2 at r
  rw [← l,← r,a.law,a.law]
  exact h _ _ z
end J.Cut.Ordered.Tpl
namespace J.Cut.Ordered
open Projection Orbit
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem templates2_keys : Tpl.RawTwo.data.flatten = Two.keys.map Tpl.extract := rfl
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem templates2_sound : ∀ M ∈ templates2, ∀ P S mark, Encodes M P S mark →
    ∃ s ∈ Two.keys, ∃ (m : Equiv.Perm H) (r c : Equiv.Perm I),
      (∀ h i, P (m h) (r i) = c ((chart s.key).P h i)) ∧
      ∀ e ∈ s.ties, linked P S mark r c e :=
  Tpl.batch_sound templates2_keys Tpl.RawTwo.complete
variable {P S : Fam} {R C U : Seq}
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem templates2_realises {L : List {s : Template // s.good}} {t : ℕ}
    (a : Deck 5 P S R C U) (e : Equiv.Perm H) (b : Profile P S t)
    (eq : ∀ i, U (merge t i) = U i) (keys : L.map Subtype.val = Two.keys)
    (M : ℕ) (fit : Encodes M (P ∘ e) (S ∘ e) (Two.Local.mark t))
    (hm : M ∈ templates2) : Realises L P R C := by
  refine Tpl.realise a e (Two.Local.mark t) ?_ ?_
  · intro i j h
    exact (eq i).symm.trans ((congrArg U ((Two.Local.markMerge b.shape).mp h)).trans (eq j))
  obtain ⟨v,hv,w⟩ := templates2_sound M hm _ _ _ fit
  rw [← keys] at hv
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
  exact ⟨u,hu,w⟩
end J.Cut.Ordered
namespace J.Cut.Ordered
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def q2 : List Nat := List.map unfoldDeck [0x1400c01b01300e04b,0x500b00a042009008,0x1400c00b024009008,0x1400b00a00e009008,0x1400c00a00e009008,0x1400c00b00e009008,0xc00b00a013009008,0x1400b00a013009008,0x1400c00a013009008,0x1400c00b013009008,0x1200b00a015009008,0x1201000a015009008,0x1400c00b00e024008,0x1400c00b013024008,0xc00b00a01300e008,0x1400b00a01300e008,0x1400c00a01300e008,0x1400c00b01300e008,0xc00b00a015013008,0xc00b00a01300e009,0x1400b00a01300e009,0x1400c00a01300e009,0xc00b00a015013009,0x3403303202903c030,0x3402c03202903c030,0x3402c03302903c030,0x3403303202f03f035,0x3402c03202f03f035,0x3402c03302f03f035,0x1403803701300e024,0x1400c03701300e024,0xc00b00a01501300e,0x2c03303203602903c,0x3403303203602903c,0x3402c03203602903c,0x2c03303203102f03f,0x3403303203102f03f,0x3402c03203102f03f,0x120100fd0e10e5100,0xf50380370f80e40e0,0x140380371040e40e0,0x120380371040e40e0,0x120100371040e40e0,0x120100381040e40e0,0x120100380ee0e40e0,0x120380370e50e40e0,0x120100370e50e40e0,0x120100380e50e40e0,0x100380370e10e40e0,0x120380370e10e40e0,0x120100370e10e40e0,0x120100380e10e40e0,0x140380370ef0e40e0,0x1400c0370ef0e40e0,0x120380371071040e0,0x120100371071040e0,0x120100381071040e0,0x120100380e50ee0e0,0x120100380e10ee0e0,0x100380370e10e50e0,0x120380370e10e50e0,0x120100370e10e50e0,0x120100380e10e50e0,0x100380370ef0e10e0,0x120380371091080e2,0x120100371091080e2,0x120100381091080e2,0x140380370e70e60e4,0x1400c0370e70e60e4,0x100380370e10e50e4,0x120380370e10e50e4,0x120100370e10e50e4,0x100380370ef0e10e4,0x100380370e3107104,0x120380370e3107104,0x120100370e3107104,0x100380370e1109108,0x120380370e1109108,0x120100370e1109108,0x1200b00a0ed0e50ec,0x1201000a0ed0e50ec,0x1200b00a0e10e50ee,0x1201000a0e10e50ee,0x100380370e11090e5,0x120380370e11090e5,0x120100370e11090e5,0x1201000a0e11090e5,0x100380370ef0e10e5,0x17f16816625cae422a,0x16816619822eae525d,0x26018a199249252251,0x18a19925f257253254,0x28928828626522f227,0x28828628a233241263,0x2a328e28d24023022f,0x2a328e28d24023122f,0x2a328e28d240231230,0x2982972bb241240230,0x2982972bb21e240230,0x2982972bb21e241230,0x28f295294249248251,0x29628f295257255254,0x29329a2ab34e34d4a4,0x29f29d29134a4ab349,0x29329a2ab35c34f34c,0x2932922ab35c34f34c,0x29329229a35c34f34c,0x2892952943524d54d4,0x29d29129034b35635d,0x29f29129034b35635d,0x29f29d29134b35635d,0x29929829736d372371,0x29929829736d397371,0x29928728c3983f0372,0x29929829736d397372,0x28e28d28c36e36d372,0x28e28d28c3a336d372,0x28e28d28c3a336e372,0x29628f28a4dc4db358,0x29928b28c36d3fb395,0x3ba3c63c534835f346,0x3be3cf3ce37d362360,0x3da3d93d835f351350,0x3da3ba3d835f351350,0x3da3ba3d935f351350,0x3d43cc3b9365364368,0x4133c13c034e364368,0x3d63ca3bd35535a353,0x4113c23c034a35a353,0x3da3de3dd36237c384,0x3da3be3dd36237c384,0x3da3be3de36237c384,0x3e83ea3b9385369364,0x3e33ea3b9385369364,0x3e33e83ea385369364,0x3e93ea3bd35935735a,0x3e73ea3bd35935735a,0x3e73e93ea35935735a,0x3f73ec3eb376374373,0x3f33fd3fc3fb3953fa,0x3c33c142634835f34e,0x3c33c242437d36234a,0x3f33f23fc3f43983f0,0x3f73f93eb37b381380,0x4a52fc2f834d4a4346,0x4a52fc2f83883633c7,0x2044a14a037d362360,0x2fc2f84aa3d236138a,0x2fc2f84aa3554ab349,0x4a34a220539038f34c,0x4a34a2205369364368,0x4a34a2205365364368,0x4b14b02fb3663e03df,0x4b14b02fb3a9371b0a,0x2044a14a037d36237c,0x2044a14a034b39a399,0x2f94b54b4b0b36e3a6,0x2f94b54b440840636c,0xb283333383c43d0386,0xb2833333836138a49e,0x333338b2949f388363,0x333338b293963c83d5,0x4cab2b4e54d338bb2a,0x3354e4b2d34f3d1b2c,0x4d24c833234737f35b,0x4d24c833235c37f35b,0x4d24c833235c35235b,0x4d24c83323a63a53a4,0x4d24c833235c3a53a4,0x4d24c833235c3523a4,0x3343334cd34e369364,0x3343334cd35f34e364,0x3394ce4cf3ab35835d,0x3394ce4cf35e35835d,0x3394ce4cf35e37535d,0x3394ce4cf3ab3aa35d,0x4c933833734a35735a,0x4c933833736234a35a,0x3343334cd35f34e351,0xb2f4e3336b2e3c9356,0x4e2b314ccb303894cb,0x4c933833736234a37c,0x3394ce4cf3ab3aa3a9,0x3394ce4cf35e375354,0x50c50b50a34e34d4a4,0x51150850734a4ab349,0x50f4fd5293524d54d8,0x51150850735c4d336b,0x51150950735c4d336b,0x51150950835c4d336b,0x50b50a5153674cb35d,0x50c50a5153674cb35d,0x50c50b50a3674cb35d,0x4ff4fe4fc36e372371,0x4ff50d500381380371,0x4ff4fe4fc36e397371,0x50350150036e36d371,0x5035015003a336d371,0x5035015003a336e371,0x4ff4fe4fc36e397372,0x5285025044df4db358,0x4ff50650036e376374,0x55c57355a34835f346,0x56056355e3c83d5387,0x56056355e4ab349360,0x56355e56136534d4a4,0x56355e56138c3c43d0,0x55d56e55b35735a353,0x55d56e55b35535a353,0x55d56e55b51751636b,0x5716a1570354372b56,0x5716a157036c39f38d,0x55c57355a36751d51c,0x55c57355a34835f351,0x57b69d57a3a23a1366,0x57b69d57ab5736d347,0xb6bb6ab69b68b67b66,0xb6bb6ab69b6eb6db6c,0xb74b73b72b71b70b6f,0xb74b73b72b77b76b75,0xb05b04b7bb7ab79b78,0xb7fb03b02b7eb7db7c,0xb04b8fb8eb8bb8db8c,0xb04b8fb8eb89b91b90,0xb05b04b7bb8db93b92,0xb05b04b7bb9161e630,0xb05b04b03b89b94b88,0xb98b97b03b96b95b88,0xb98b97b03b9ab99b8a,0xb04b03b02b8bb9bb8a,0xb7fb03b0263362fb99,0xb7fb03b02b9db9cb95,0x4d74da4d0ba4ba3ba2,0x4d74da4e063161e630,0x4d74e04dd63162e630,0x4d74da4dd63361f632,0x4da4e04dd63362f632,0x4d74da4d0b99b94b88,0x4d14e04ddb8bb9bb91,0x4d14e04ddba7ba6ba5,0xb4bbaaba9b9dba5ba8,0xb4bbaaba9ba7b95bab,0xbaebadb48bacba4b92,0xb4bb49b48ba7ba6b92,0xb4bb4ab48b9dba3ba2,0xbaebadb48bafb8dba2,0xb4bb4abb0ba561f632,0xb4bb4abb0b95bb1b8a,0xbb3b49b48b89bb2b8d,0xbb3b49b4863162eba4,0x50e50550464764a646,0x50f50e50564964e648,0x52250350167364e659,0x52250350167364f659,0x4fe4fc51067364a659,0x4fe4fc51064b64a659,0x4fe4fc51064b673659,0x5284fd50264d643642,0x4fd50252964564464c,0x52250350167364f64e,0x5a45a15a06e0bc2650,0x5a55a45a166bbc36e1,0x6e46e36e264d67b642,0x6e56e46e364567a64c,0xbd7bd6bd5bd4bd3bd2,0xbd7bd6bd5bdabd9bd8,0xbe0bdfbdebddbdcbdb,0xbe0bdfbdebe3be2be1,0xb4bb4abb0be6be5be4,0xbb3b49b48be9be8be7,0x71d71c8307e37e27aa,0x82871b71a7b77bb7ba,0x71d71b71a7c07bb7ba,0x71971b71a7c07bb7ba,0x71d71c71a7c07bb7ba,0x71d71c71b7c07bb7ba,0x71d71c71b7a27bb7ba,0x71c71b71a7e27bb7ba,0x71d71b71a7e27bb7ba,0x71d71c71a7e27bb7ba,0x71d71c71b7e27bb7ba,0x71d71b71a7e37bb7ba,0x71d71c71a7e37bb7ba,0x71d71c71b7e37bb7ba,0x71971b71a7a37bb7ba,0x71971871a7a37bb7ba,0x71971b71a7cc7bf7ba,0x71971871a7cc7bf7ba,0x71c71b71a7e37e27ba,0x71d71b71a7e37e27ba,0x71d71c71a7e37e27ba,0x71c71b71a7a37e27ba,0x71d71b71a7ca7c97c8,0x71d71c71a7ca7c97c8,0x71d71c71b7ca7c97c8,0x71d71b71a7c17c07bb,0x71d71c71a7c17c07bb,0x71d71c71b7c17c07bb,0x71d71c71b7e27a27bb,0x71d71c71b7e37a27bb,0x71c71b71a7e37e27bb,0x71d71b71a7e37e27bb,0x71d71c71a7e37e27bb,0x71d71c71b7e37e27bb,0x71c71b71a7a37e27bb,0x71d7177167e37dd7dc,0x71d71c7167e37dd7dc,0x71c71b71a7e27ca7c9,0x71d71b71a7e27ca7c9,0x71d71c71a7e27ca7c9,0x71c71b71a7c27c17c0,0x71d71b71a7c27c17c0,0x71d71c71a7c27c17c0,0x71d7177167e37e27a2,0x71d71c7167e37e27a2,0x71d71c7167e37e27ca,0x71c71b71a7e37e27ca,0x71d71b71a7e37e27ca,0x71d71c71a7e37e27ca,0x71c71b71a7a37e37e2,0x71971886a87487389e,0x865717716894871870,0x719718717872871870,0x718717716873871870,0x719717716873871870,0x719718716873871870,0x719718717873871870,0x719717716874871870,0x719718716874871870,0x719718717874871870,0x71d717716875871870,0x71d71c716875871870,0x718717716874873870,0x719717716874873870,0x719718716874873870,0x718717716875873870,0x719718717873872871,0x719718717874872871,0x718717716874873871,0x719717716874873871,0x719718716874873871,0x719718717874873871,0x718717716875873871,0x88b88088987d890887,0x88b88a88987d890887,0x88b88a88087d890887,0x88b88088988589388c,0x88b88a88988589388c,0x88b88a88088589388c,0x71971b71a874873872,0x71971871a874873872,0x718717716875874873,0x88a88088988d87d890,0x88b88088988d87d890,0x88b88a88988d87d890,0x88a880889888885893,0x88b880889888885893,0x88b88a889888885893,0x9b79bc9b6bf796ebf6,0x9b79bc9b6bf9974bf8,0xbffbfebfdbfcbfbbfa,0xbffbfebfd994999998,0xc08c07c06c05c04c03,0xc0bc0ac09994999998,0x9d89d79d6c05c04c03,0x9d89d79d6bfcbfbbfa,0x9b79bc9b69b59b39b2,0x9b79bc9b69bb9b99b8,0x9d89d79d69d49c09d9,0x9d89d79d69c99c09d9,0x9d89d79d69c99d49d9,0x9d89d79d69da9c79d3,0x9d89d79d69db9c79d3,0x9d89d79d69db9da9d3,0x9d89d79d69c99d49c0,0x9d89d79d69db9da9c7,0xa20a1fa1ea06a05a04,0xa20a1fa1ea00a05a04,0xa20a1fa1ea00a06a04,0xa20a1fa1ea089ffa07,0xa20a1fa1ea099ffa07,0xa20a1fa1ea09a08a07,0xa20a1fa1ea09a089ff,0xa20a1fa1ea00a06a05,0xa20a1fa1ec14c13c12,0xa20a1fa1ec17c16c15,0xc1ac19c18c14c13c12,0xc1dc1cc1ba2ba2aa24,0xc26c25c24c17c16c15,0xc26c25c24a2ba2aa24,0xa6da6ca72c2ba54c2a,0xa6da6ca72c2da5ac2c,0xa6da6ca72a6ba6aa68,0xa6da6ca72a71a70a6e]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def wit2 : List Nat := [0x24f1de242040,0x2842de4112d2,0x3e4397264040,0x4248d80de200,0x4248d80de200,0x2912e40510d2,0x3e339e241380,0x982e421e0d2,0x3e471e264040,0x3e4717264040,0x41e3a72de080,0x41e3a02de080,0x94f61794204a,0x41661740204a,0x3c1398281200,0x3c1398281200,0x3c1398281200,0x9811709028b,0x9908d8983240,0x98f39898a040,0x98f39898a040,0x7cf3987ca040,0x2231de0961c0,0x94a60481e603,0x3d16049e4603,0x9422846425c3,0x95b7da149183,0x95b99a149183,0x95b61a149183,0x40e7e4582003,0x216295396043,0x5d149e5c90c4,0x7d55d17c3002,0x7d55d17c3002,0x9955d1983002,0x7d55d17c3002,0x7d55d17c3002,0x9955d1983002,0x24f1de242040,0x2842de4112d2,0x3c18c42c1200,0x3c18c42c1200,0x3c18c42c1200,0x3c18c42c1200,0x3e4397264040,0x4248d80de200,0x4248d80de200,0x2912e40510d2,0x3e339e241380,0x982e421e0d2,0x3e471e264040,0x3e4717264040,0x41e3a72de080,0x41e3a02de080,0x4116049e5603,0x411604825603,0x402444802943,0x94f61794204a,0x41661740204a,0x3c1398281200,0x3c1398281200,0x3c1398281200,0x9811709028b,0x9908d8983240,0x91b99a148183,0x91b7da148183,0x91b7da148183,0x9823a764a240,0x7c23a064a240,0x98f39898a040,0x98f39898a040,0x7cf3987ca040,0x2231de0961c0,0x995591983001,0x995591983001,0x7d55917c3001,0x995591983001,0x995591983001,0x7d55917c3001,0x990584643941,0x54e59078e001,0x40e7e4582003,0x216295396043,0x787289797003,0x2e6910099601,0x2df910099601,0x787289797003,0x5d149e5c90c4,0x7da71b18a140,0x99a8db18a140,0x4115521027c0,0x7da71b18a140,0x7da71b18a140,0x99a8db18a140,0x29941539f2c2,0x49f955019442,0x29f21501f441,0x4279174022c1,0x4993d70992c1,0x2523d72422c1,0x7da71b18a140,0x4115521027c0,0x3c88ca0c8740,0x2427444825c1,0x9cf78e004042,0x74478e8cf642,0x9cf5ce004042,0x2c44036049c2,0x95074e010081,0x8c390978e441,0x8de58e8c0081,0x29941539f2c2,0x49f955019442,0x4843c36049c1,0x29f21501f441,0x4279174022c1,0x4993d70992c1,0x2523d72422c1,0x95054f050080,0x94954f049080,0x942384642240,0x4028c32825c0,0x9cf78e004042,0x74478e8cf642,0x9cf5ce004042,0x3c88cb108740,0x2c44036049c2,0x94938a7c9080,0x4022849c25c3,0x78e98f042003,0x64f609944043,0x5ce98f042003,0x70e94f04e002,0x90494a44f802,0x91578f901002,0x95074e010081,0x8c390978e441,0x8de58e8c0081,0x4024449c25c3,0x4843c36049c1,0x54e91008e001,0x95054f050080,0x94954f049080,0x5479110c7001,0x75154b1010c0,0x75154b1010c0,0x7da8db191140,0x7da8db18a140,0x7c18c464a580,0x7515521010c0,0x7515521010c0,0x3c8712108580,0x750552101080,0x750552101080,0x7da8db191140,0x4098c48095c0,0x7da8db191140,0x4098c48095c0,0x75154b1010c0,0x75154b1010c0,0x7da8db18a140,0x7c18c464a580,0x7515521010c0,0x750552101080,0x750552101080,0x5c9392809080,0x2011c3981900,0x750552101080,0x3c8712108580,0x2011c3981900,0x3c15449c1200,0x267917242481,0x7da8db191140,0x40f391609580,0x7ca38b64a0c0,0x7da8db191140,0x5e48c3290580,0x6405917d28c1,0x46790a443101,0x7c18c4651580,0x7da8db191140,0x91694b116042,0x7da8db191140,0x7c28c46515c0,0x7c3204643441,0x94938a7c9080,0x4022849c25c3,0x78e98f042003,0x64f609944043,0x5ce98f042003,0x70e94f04e002,0x90494a44f802,0x91578f901002,0x255617250003,0x4024449c25c3,0x1dc29741c003,0x9169992d6043,0x3d64592d6043,0x3d64592d6043,0x91c497416004,0x54e91008e001,0x5479110c7001,0x7ca38b64a0c0,0x75154b1010c0,0x75154b1010c0,0x7da8db18a140,0x7c18c464a580,0x750552101080,0x5c9392809080,0x750552101080,0x750552101080,0x750552101080,0x7da8db191140,0x7c18c4651580,0x7da8db191140,0x7c28c46515c0,0x21d25539d042,0x21d25539d042,0x417398297080,0x417398297080,0x5813987c1200,0x256219110201,0x21d25539d042,0x21d25539d042,0x7908d2110080,0x7908d2110080,0x91a71b181140,0x417398297080,0x417398297080,0x78974b649081,0x4021c48025c0,0x4021c48025c0,0x7908d2110080,0x91a71b181140,0x7a520b665081,0x9163837d6200,0x78974b649081,0x7908d2110080,0x4021c48025c0,0x2423848025c0,0x255456065003,0x255456065003,0x3d6399116200,0x7a520b665081,0x9163837d6200,0x3d6399116200,0x7908d2110080,0x7908d2110080,0x2423848025c0,0x2423848025c0,0x24738a7de380,0x401383617200,0x255617250003,0x1dc29741c003,0x9169992d6043,0x3d64592d6043,0x3d64592d6043,0x74f54994f040,0x91038b801080,0x91c497416004,0x24738a7de380,0x401383617200,0x91038b801080,0x74f54994f040,0x255456065003,0x255456065003,0x3d6399116200,0x3d6399116200,0x5813987c1200,0x45e39f44a080,0x24f1de242040,0x2842de4112d2,0x94938a0c9080,0x94938a0c9080,0x94938a0c9080,0x94938a0c9080,0x94f397949040,0x42439e409040,0x58a2e45810d2,0x41d39e409040,0x41d397409040,0x3c1398981200,0x3c1398981200,0x58a2e45810d2,0x41e3a72de080,0x41e3a02de080,0x4018e72c9580,0x4017202c9580,0x24f1de257040,0x24f1de257040,0x24f1de257040,0x90f1de5cf040,0x48f5839a7581,0x48f5839a0581,0x48f5839a0581,0x8db91a147181,0x71b91a147181,0x71b91a147181,0x6966ca0c5046,0x6966ca0c5046,0x2421d8442400,0x26439845e040,0x26439845e040,0xd911740a10b,0x90e8d82818c0,0x5c88c3982580,0x5d538805e380,0x5c954f049080,0x91754f901080,0x91754f901080,0x5c954f049080,0x91754f901080,0x91754f901080,0x8c82958ce043,0x70829570e043,0x44a38b64a0c0,0x44a38b64a0c0,0x44a38b64a0c0,0x44a38b64a0c0,0x45849e2580c4,0x24f1de242040,0x2842de4112d2,0x94f397949040,0x42439e409040,0x58a2e45810d2,0x41d39e409040,0x41d397409040,0x3c1398981200,0x3c1398981200,0x58a2e45810d2,0x41e3a72de080,0x41e3a02de080,0x24f1de257040,0x24f1de257040,0x24f1de257040,0x90f1de5cf040,0x6966ca0c5046,0x6966ca0c5046,0x2421d8442400,0x26439845e040,0x26439845e040,0xd911740a10b,0x90e8d82818c0,0x48f582967581,0x2a458279f581,0x2a45825df581,0x8db91a147181,0x71b91a147181,0x71b91a147181,0x8c82958ce043,0x70829570e043,0x45849e2580c4,0x60a54f04a0c0,0x91854f9010c0,0x91854f9010c0,0x60a54f04a0c0,0x91854f9010c0,0x91854f9010c0,0x41558241e001,0x41558241e001,0x7da8db191140,0x4098c48095c0,0x7da8db191140,0x5a5808581404,0x5a5808581404,0x5a5808581404,0x617252826242,0x75b95a148182,0x5c938a989080,0x5c938a989080,0x5de1ca99e080,0x5c938a989080,0x5c938a989080,0x5de1ca99e080,0x5da8db189140,0x2018c3601580,0x547408907002,0x5475c8907002,0x547248907002,0x547408907002,0x5475c8907002,0x547248907002,0x60a3cb9ca0c1,0x60a3cb9ca0c1,0x94954a449080,0x94954a449080,0x750552101080,0x94954a449080,0x750552101080,0x750552101080,0x5c938a7c9080,0x5c938a7c9080,0x45d1ca458040,0x45d1ca458040]
end J.Cut.Ordered
namespace J.Cut.Ordered.Cycle
def pos (w i : Nat) := (w >>> (6*i)) % 64 % 42
def row (w i : Nat) := pos w i % 7
def col (m w i : Nat) := (m >>> (6 * pos w i)) % 8
def sym (m w i : Nat) := (m >>> (6 * pos w i)) % 64 / 8
def step (m w i : Nat) : Bool :=
  (row w i == row w (4+(i+1)%4)) &&
  (sym m w i == sym m w (4+(i+3)%4)) &&
  ((col m w i == col m w (4+i)) == (i != 0))
def check (m w : Nat) : Bool :=
  step m w 0 && step m w 1 && step m w 2 && step m w 3
def run : List Nat → List Nat → Bool
  | [], [] => true
  | x::xs, y::ys => check x y && run xs ys
  | _, _ => false
theorem sound {ms ws : List Nat} (h : run ms ws = true) (m : Nat) (hm : m ∈ ms) :
    ∃ w, check m w = true := by
  induction ms generalizing ws with
  | nil => contradiction
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons y ys =>
      rw [run, Bool.and_eq_true] at h
      obtain ⟨h₁,h₂⟩ := h
      rcases List.mem_cons.mp hm with rfl | hn
      · exact ⟨y,h₁⟩
      · exact ih h₂ hn
end J.Cut.Ordered.Cycle

namespace J.Cut.Ordered.Cycle
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 16384 in
theorem pass2 : run q2 wit2 = true := by decide +kernel
end J.Cut.Ordered.Cycle

namespace J.Cut.Ordered.Cycle
abbrev Ix := Fin 6 × Fin 7
def plus (i : Fin 4) : Fin 4 := ⟨(i.val+1)%4, Nat.mod_lt _ (by decide)⟩
def minus (i : Fin 4) : Fin 4 := ⟨(i.val+3)%4, Nat.mod_lt _ (by decide)⟩
theorem plusminus : ∀ i, plus (minus i) = i := by decide
theorem minusplus : ∀ i, minus (plus i) = i := by decide
def atPos (w k : Nat) : Ix :=
  (⟨pos w k / 7, (Nat.div_lt_iff_lt_mul (by decide : 0 < 7)).mpr
    (Nat.mod_lt _ (by decide : 0 < 42))⟩,
   ⟨pos w k % 7,Nat.mod_lt _ (by decide)⟩)
def Compatible (p s : Ix → Fin 7) : Prop :=
  ∀ X Y : Fin 4 → Ix,
    (∀ i, (X i).2 = (Y (plus i)).2) →
    (∀ i, s (X i) = s (Y (minus i))) →
    (∀ i, i ≠ 0 → p (X i) = p (Y i)) →
    p (X 0) = p (Y 0)
def Fits (m : Nat) (p s : Ix → Fin 7) : Prop :=
  ∀ x : Ix, (m >>> (6*(7*x.1.val + x.2.val))) % 64 = (p x).val + 8*(s x).val
variable {p s : Ix → Fin 7} {m w : Nat}
theorem recover (fit : Fits m p s) (v k : Nat) :
    col m v k = (p (atPos v k)).val ∧ sym m v k = (s (atPos v k)).val := by
  have h := fit (atPos v k)
  have id : 7 * (atPos v k).1.val + (atPos v k).2.val = pos v k := by
    exact Nat.div_add_mod (pos v k) 7
  rw [id] at h
  unfold col sym
  have := (p (atPos v k)).isLt
  omega
theorem every (ok : check m w = true) (i : Fin 4) :
    row w i.val = row w (4+(plus i).val) ∧
    sym m w i.val = sym m w (4+(minus i).val) ∧
    ((col m w i.val == col m w (4+i.val)) = (i.val != 0)) := by
  have h : step m w i.val = true := by
    simp only [check, Bool.and_eq_true] at ok
    exact Fin.cases ok.1.1.1 (Fin.cases ok.1.1.2 (Fin.cases ok.1.2
      (Fin.cases ok.2 (fun j => Fin.elim0 j)))) i
  simp only [step, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩
theorem collision (fit : Fits m p s) (ok : check m w = true) (nc : Compatible p s) : False := by
  have eq : p (atPos w 0) = p (atPos w 4) := by
    apply nc (fun i => atPos w i.val) (fun i => atPos w (4+i.val))
    · intro i
      exact Fin.ext (every ok i).1
    · intro i
      apply Fin.ext
      exact (recover fit w i.val).2.symm.trans
        ((every ok i).2.1.trans (recover fit w (4+(minus i).val)).2)
    · intro i hi
      have nz : i.val ≠ 0 := fun e => hi (Fin.ext e)
      have h := (every ok i).2.2
      rw [bne_iff_ne.mpr nz,beq_iff_eq] at h
      exact Fin.ext ((recover fit w i.val).1.symm.trans
        (h.trans (recover fit w (4+i.val)).1))
  have h : (col m w 0 == col m w 4) = false := (every ok 0).2.2
  rw [(recover fit w 0).1,(recover fit w 4).1,eq, beq_self_eq_true] at h
  contradiction
end J.Cut.Ordered.Cycle

namespace J.Cut.Ordered.Cycle
open Projection
def turn : Equiv.Perm (Fin 4) := ⟨plus,minus,minusplus,plusminus⟩
theorem exclude {m w : ℕ} {P S : Fam} {mark : I → I}
    (ok : check m w = true) (nc : NoCancel P S mark 4)
    (fit : Encodes m P S mark) : False := by
  let p : Ix → Fin 7 := fun x => P x.1 x.2
  let s : Ix → Fin 7 := fun x => mark (S x.1 x.2)
  have decoded : Fits m p s := fun x => fit x.1 x.2
  exact collision decoded ok (fun X Y => nc X Y turn turn.symm 0)
theorem exclude2 {m : ℕ} {P S : Fam} {mark : I → I}
    (mem : m ∈ q2) (nc : NoCancel P S mark 4)
    (fit : Encodes m P S mark) : False := by
  obtain ⟨_,ok⟩ := sound pass2 m mem
  exact exclude ok nc fit
end J.Cut.Ordered.Cycle

namespace J.Cut.Graph
def bits : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, m =>
    if m = 0 then [] else
    let i := m.log2
    i :: bits n (m &&& (2^i-1))
theorem mem_bits {n m i : Nat} (b : m < 2^n) :
    i ∈ bits n m ↔ m.testBit i = true := by
  induction n generalizing m with
  | zero =>
    have : m = 0 := by simp at b; exact b
    simp [bits,this]
  | succ n ih =>
    by_cases h : m = 0
    · simp [bits,h]
    have t : m.log2 < n+1 := (Nat.log2_lt h).mpr b
    have p : 2^m.log2 ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
    have a : m &&& (2^m.log2 - 1) < 2^n := by
      have q : 0 < 2^m.log2 := Nat.pow_pos (by decide)
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
    simp only [bits, if_neg h, List.mem_cons, ih a, Nat.testBit_and,
      Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨e,_⟩)
      · exact Nat.testBit_log2 h
      · exact e
    intro e
    have l : i ≤ m.log2 := (Nat.le_log2 h).mpr (Nat.le_of_not_gt fun d => by
      rw [Nat.testBit_lt_two_pow d] at e
      contradiction)
    by_cases f : i = m.log2
    · exact Or.inl f
    · exact Or.inr ⟨e,by omega⟩
def walk (n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (bits n m).flatMap fun i =>
    (walk n G k (m &&& G i &&& (2^i-1))).map (i :: ·)
theorem mem_walk {n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·))
    (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ walk n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [walk]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, walk]
    refine List.mem_flatMap.mpr ⟨i,(mem_bits b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left Nat.and_le_left) b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨v j u,e i (by simp) j u (l j hj)⟩,l j hj⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)
end J.Cut.Graph

namespace J.Cut.Graph.Low
def look (table : Nat → Nat) (m : Nat) : Nat :=
  table ((m ^^^ (m-1))%5309)
def scan (table : Nat → Nat) (n : Nat) : Nat → Nat → List Nat
  | 0, m => bits n m
  | k+1, m =>
    if m = 0 then [] else
    let i := look table m
    let r := m &&& (m-1)
    if (r ||| (1 <<< i)) = m then i :: scan table n k r
    else bits n m
theorem mem_scan {table : Nat → Nat} {n m j : Nat} (k : Nat) (b : m < 2^n) :
    j ∈ scan table n k m ↔ m.testBit j = true := by
  induction k generalizing m with
  | zero => exact mem_bits b
  | succ k ih =>
    by_cases h : m = 0
    · simp [scan,h]
    let r := m &&& (m-1)
    let i := look table m
    have b' : r < 2^n := Nat.lt_of_le_of_lt Nat.and_le_left b
    simp only [scan, if_neg h]
    by_cases e : r ||| (1 <<< i) = m
    · rw [if_pos e, List.mem_cons, ih b']
      have u := congrArg (fun a : Nat => a.testBit j) e
      change (r ||| (1 <<< i)).testBit j = m.testBit j at u
      rw [← u,Nat.testBit_or,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
    · rw [if_neg e]; exact mem_bits b
def visit (table : Nat → Nat) (n : Nat) (G : Nat → Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | k+1, m => (scan table n 180 m).flatMap fun i =>
    (visit table n G k (m &&& G i)).map (i :: ·)
theorem mem_visit {table : Nat → Nat} {n m : Nat} {G : Nat → Nat} (b : m < 2^n) (xs : List Nat)
    (ord : xs.Pairwise (· > ·)) (v : ∀ i ∈ xs, m.testBit i = true)
    (e : ∀ i ∈ xs, ∀ j ∈ xs, j < i → (G i).testBit j = true) :
    xs ∈ visit table n G xs.length m := by
  induction xs generalizing m with
  | nil => simp [visit]
  | cons i xs ih =>
    obtain ⟨l,o⟩ := List.pairwise_cons.mp ord
    rw [List.length_cons, visit]
    refine List.mem_flatMap.mpr ⟨i,(mem_scan _ b).mpr (v i (by simp)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    refine ih (Nat.lt_of_le_of_lt Nat.and_le_left b) o ?_ ?_
    · intro j hj
      have u := List.mem_cons_of_mem i hj
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨v j u,e i (by simp) j u (l j hj)⟩
    · exact fun a ha c hc => e a (List.mem_cons_of_mem i ha) c (List.mem_cons_of_mem i hc)
end J.Cut.Graph.Low
namespace J.Cut.Ordered.Two.Local
open J.Cut.Graph
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def coord (x i : Nat) := (x >>> (3*i)) % 8
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def level (x i : Nat) := (x >>> (4*i)) % 16
def localMap : Nat := 0x97531
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def vertex (V i : Nat) := (V >>> (30*i)) % 1073741824
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def col (v i : Nat) := coord (v%32768) i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def sym (v i : Nat) := coord (v/32768) i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def compatible (i p s j q t : Nat) : Bool :=
  if i = j ∧ p = q then s == t
  else if i ≤ j ∧ p ≤ q then decide (s < t)
  else if j ≤ i ∧ q ≤ p then decide (t < s)
  else true
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Related (u v m : Nat) :=
  ∀ i < 5, ∀ j < 5,
    compatible i (level m (col u i)) (sym u i) j (2*col v j+1) (sym v j) = true
structure GraphTable where
  n : Nat
  vertices : Nat → Nat
  entries : Nat → Nat
  index : Nat → Nat
  lookup : Nat → Nat
namespace GraphTable
variable (G : GraphTable)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def get (i : Nat) := G.vertices i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def fetch (j : Nat) := G.entries (G.index j)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def raw (r c s : Nat) := G.fetch (25*r+5*c+s)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def mask (r c s : Nat) := G.fetch (125+55*r+5*c+s)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def union (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => union f n ||| f n
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem union_mem {i n j : Nat} {f : Nat → Nat} (b : i < n)
    (h : (f i).testBit j = true) : (union f n).testBit j = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true]
    by_cases eq : i = n
    · subst i; exact Or.inr h
    exact Or.inl (ih (by omega))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def accept (i p s j : Nat) :=
  union (fun q => union (fun t =>
    if compatible i p s j (2*q+1) t then G.raw j q t else 0) 5) 5
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def expected (i p s : Nat) :=
  G.accept i p s 0 &&& G.accept i p s 1 &&& G.accept i p s 2 &&&
  G.accept i p s 3 &&& G.accept i p s 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def checkRows : Bool :=
  (List.range G.n).all fun j => (List.range 5).all fun r =>
    let v := G.get j
    decide (col v r < 5) && decide (sym v r < 5) && (G.raw r (col v r) (sym v r)).testBit j
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def checkMasks : Bool :=
  (List.range 5).all fun i => (List.range 11).all fun p =>
    (List.range 5).all fun s => G.mask i p s == G.expected i p s
structure Sound : Prop where
  rows : G.checkRows = true
  masks : G.checkMasks = true
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def slice (m v i : Nat) := G.mask i (level m (col v i)) (sym v i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def adj (m u : Nat) :=
  let v := G.get u
  G.slice m v 0 &&& G.slice m v 1 &&& G.slice m v 2 &&&
  G.slice m v 3 &&& G.slice m v 4
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def lower (u : Nat) := G.adj localMap u &&& ((1 <<< u)-1)
variable {G}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def ValidMap (m : Nat) : Prop := ∀ k < 5, level m k < 11
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem local_valid : ValidMap localMap := by
  intro k hk
  have t : ∀ k : Fin 5, level localMap k.val < 11 := by decide
  exact t ⟨k,hk⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Sound.adjBit (a : G.Sound) {m x y : Nat}
    (vm : ValidMap m) (hx : x < G.n) (hy : y < G.n)
    (h : Related (G.get x) (G.get y) m) : (G.adj m x).testBit y = true := by
  have rows := a.rows
  have masks := a.masks
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at rows
  simp only [checkMasks,List.all_eq_true,List.mem_range,beq_iff_eq] at masks
  have step (i : Nat) (hi : i < 5) : (G.slice m (G.get x) i).testBit y = true := by
    have acc (j : Nat) (hj : j < 5) :
        (G.accept i (level m (col (G.get x) i)) (sym (G.get x) i) j).testBit y = true := by
      obtain ⟨⟨hc,hs⟩,hr⟩ := rows y hy j hj
      unfold accept
      apply union_mem hc
      apply union_mem hs
      rw [if_pos (h i hi j hj)]
      exact hr
    unfold slice
    rw [masks _ hi _ (vm _ (rows x hx i hi).1.1) _ (rows x hx i hi).1.2]
    simp only [expected,Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨⟨acc 0 (by decide),acc 1 (by decide)⟩,acc 2 (by decide)⟩,
      acc 3 (by decide)⟩,acc 4 (by decide)⟩
  simp only [adj,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨⟨⟨step 0 (by decide),step 1 (by decide)⟩,step 2 (by decide)⟩,
    step 3 (by decide)⟩,step 4 (by decide)⟩
variable (G)
structure Clique (L : List Nat) : Prop where
  descending : L.Pairwise (· > ·)
  bounds : ∀ i ∈ L, i < G.n
  edges : ∀ i ∈ L, ∀ j ∈ L, Related (G.get i) (G.get j) localMap
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def initial := (1 <<< G.n)-1
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def allCliques (k : Nat) := Low.visit G.lookup G.n G.lower k G.initial
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def common (m : Nat) : List Nat → Nat
  | [] => G.initial
  | x::xs => G.adj m x &&& common m xs
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def extend (m d : Nat) (L : List Nat) : List (List Nat) :=
  Low.visit G.lookup G.n G.lower d (G.common m L)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def pairs (m d : Nat) (L : List (List Nat)) :=
  L.flatMap fun xs => (G.extend m d xs).map fun ys => (xs,ys)
variable {G}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem initial_lt : G.initial < 2^G.n := by
  have p : 0 < 2^G.n := Nat.pow_pos (by decide)
  unfold initial; rw [Nat.shiftLeft_eq,one_mul]; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem common_lt (m : Nat) (xs : List Nat) : G.common m xs < 2^G.n := by
  induction xs with
  | nil => exact initial_lt
  | cons x xs ih => rw [common]; exact Nat.lt_of_le_of_lt Nat.and_le_right ih
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.visit {L : List Nat} {d M : Nat} (q : G.Clique L)
    (a : G.Sound) (hd : L.length = d) (b : M < 2^G.n)
    (bit : ∀ i ∈ L, M.testBit i = true) :
    L ∈ Low.visit G.lookup G.n G.lower d M := by
  subst d
  apply Low.mem_visit b L q.descending bit
  intro i hi j hj lt
  rw [lower,Nat.shiftLeft_eq,one_mul,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact ⟨a.adjBit local_valid (q.bounds _ hi) (q.bounds _ hj) (q.edges i hi j hj),lt⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.all {L : List Nat} {d : Nat} (q : G.Clique L)
    (a : G.Sound) (hd : L.length = d) : L ∈ G.allCliques d := by
  apply q.visit a hd initial_lt
  intro i hi
  rw [initial,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact q.bounds i hi
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Clique.pair {L R : List Nat} {m d : Nat} (q : G.Clique L) (r : G.Clique R)
    (a : G.Sound) (hd : R.length = d) (vm : ValidMap m)
    (h : ∀ i ∈ L, ∀ j ∈ R, Related (G.get i) (G.get j) m)
    {T : List (List Nat)} (ht : L ∈ T) : (L,R) ∈ G.pairs m d T := by
  refine List.mem_flatMap.mpr ⟨L,ht,List.mem_map.mpr ⟨R,?_,rfl⟩⟩
  apply r.visit a hd (common_lt _ _)
  intro j hj
  have step (S : List Nat) (hs : ∀ i ∈ S, i ∈ L) : (G.common m S).testBit j = true := by
    induction S with
    | nil =>
      rw [common,initial,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
      exact r.bounds j hj
    | cons i S ih =>
      rw [common,Nat.testBit_and,Bool.and_eq_true]
      have hi := hs i (by simp)
      exact ⟨a.adjBit vm (q.bounds i hi) (r.bounds j hj) (h i hi j hj),
        ih (fun k hk => hs k (List.mem_cons_of_mem _ hk))⟩
  exact step L (fun _ h' => h')
end GraphTable
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def ups (x : Nat) : Nat :=
  union (fun i => union (fun j =>
    if i < j ∧ coord x i < coord x j then 2^(5*i+j) else 0) 5) 5
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def enumerate (P S : List Nat) : List Nat :=
  S.flatMap fun s => P.filterMap fun p =>
    if (ups p &&& ups s) = ups p then some (p+32768*s) else none
structure Side where
  u : (Fin 7)
  v : (Fin 7)
  outer : Bool
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Side.fill (a : Side) (i : Nat) : Nat :=
  let x := if i < min a.u.val a.v.val then i else i+1
  if x < max a.u.val a.v.val then x else x+1
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Side.cell (a : Side) (v i : Nat) : Nat :=
  if i < 5 then a.fill (col v i) + 8*sym v i
  else if i = 5 then a.u.val + 8 * (if a.outer then 6 else 5)
  else a.v.val + 8 * (if a.outer then 5 else 6)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def digits (w : Nat) : List Nat → Nat
  | [] => 0
  | x::xs => x + 2^w * digits w xs
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def line (a : Side) (v : Nat) := digits 6 ((List.range 7).map fun i => a.cell v i % 64)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def lines (G : GraphTable) (a : Side) (L : List Nat) := L.map fun i => line a (G.get i)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def message (G : GraphTable) (a b : Side) (L R : List Nat) :=
  digits 42 (lines G a L ++ lines G b R)
structure Choice where
  x : Fin 7 × Fin 7 × Fin 7 × Fin 7
  outIn : Nat
  inOut : Nat
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Choice.o (a : Choice) : Side := ⟨a.x.2.2.2,a.x.1,true⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Choice.i (a : Choice) : Side := ⟨a.x.2.1,a.x.2.2.1,false⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def testCross (a b : Side) (m : Nat) :=
  (List.range 5).all fun i =>
    decide (level m i < 11) &&
    (List.range 5).all fun j =>
      (decide (level m i ≤ 2*j+1) == decide (a.fill i ≤ b.fill j)) &&
      (decide (2*j+1 ≤ level m i) == decide (b.fill j ≤ a.fill i))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def Choice.valid (a : Choice) :=
  decide (a.o.u ≠ a.o.v) && decide (a.i.u ≠ a.i.v) &&
  decide (a.i.u < a.o.u) && testCross a.o a.i a.outIn && testCross a.i a.o a.inOut
structure Lists where
  triples : List (List Nat)
  quads : List (List Nat)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def joins (G : GraphTable) (T : Lists) (a : Choice) :=
  G.pairs a.outIn 3 T.triples
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def expanded (G : GraphTable) (T : Lists) (a : Choice) :=
  (joins G T a).map fun q => message G a.o a.i q.1 q.2
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def census (G : GraphTable) (T : Lists) (D : List Choice) :=
  D.flatMap (expanded G T)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
abbrev Rect := (Fin 6) × (Fin 6) × (Fin 6) × (Fin 6)
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rectCol (M : Nat) (h : (Fin 6)) (i : (Fin 7)) := (M >>> (6*(7*h.val+i.val))) % 8
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rect (M : Nat) (r : Rect) :=
  let a := r.1
  let b := r.2.1
  let c := r.2.2.1
  let d := r.2.2.2
  decide (a ≠ b) && decide (a ≠ c) &&
  (List.finRange 7).all fun i =>
    let x := rectCol M a i
    let y := rectCol M b i
    let z := rectCol M c i
    let w := rectCol M d i
    ((x == y) && (z == w)) || ((x == z) && (y == w))
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def choices : List Choice := [
⟨(0,1,2,3),0x97522,0x97540⟩,
⟨(0,1,2,4),0x97322,0x97650⟩,
⟨(0,1,2,5),0x95322,0x98750⟩,
⟨(0,1,2,6),0x75322,0xa9750⟩,
⟨(0,1,3,4),0x97432,0x97630⟩,
⟨(0,1,3,5),0x95432,0x98730⟩,
⟨(0,1,3,6),0x75432,0xa9730⟩,
⟨(0,1,4,5),0x96532,0x98530⟩,
⟨(0,1,4,6),0x76532,0xa9530⟩,
⟨(0,1,5,6),0x87532,0xa7530⟩,
⟨(0,2,3,4),0x97443,0x97610⟩,
⟨(0,2,3,5),0x95443,0x98710⟩,
⟨(0,2,3,6),0x75443,0xa9710⟩,
⟨(0,2,4,5),0x96543,0x98510⟩,
⟨(0,2,4,6),0x76543,0xa9510⟩,
⟨(0,2,5,6),0x87543,0xa7510⟩,
⟨(0,3,4,5),0x96653,0x98310⟩,
⟨(0,3,4,6),0x76653,0xa9310⟩,
⟨(0,3,5,6),0x87653,0xa7310⟩,
⟨(0,4,5,6),0x88753,0xa5310⟩,
⟨(1,2,3,4),0x97441,0x97621⟩,
⟨(1,2,3,5),0x95441,0x98721⟩,
⟨(1,2,3,6),0x75441,0xa9721⟩,
⟨(1,2,4,5),0x96541,0x98521⟩,
⟨(1,2,4,6),0x76541,0xa9521⟩,
⟨(1,2,5,6),0x87541,0xa7521⟩,
⟨(1,3,4,5),0x96651,0x98321⟩,
⟨(1,3,4,6),0x76651,0xa9321⟩,
⟨(1,3,5,6),0x87651,0xa7321⟩,
⟨(1,4,5,6),0x88751,0xa5321⟩,
⟨(2,3,4,5),0x96631,0x98431⟩,
⟨(2,3,4,6),0x76631,0xa9431⟩,
⟨(2,3,5,6),0x87631,0xa7431⟩,
⟨(2,4,5,6),0x88731,0xa5431⟩,
⟨(3,4,5,6),0x88531,0xa6531⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem choices_checked : choices.all Choice.valid = true := by decide +kernel
def perm5 : List Nat := [668,4252,1116,8284,5148,8732,724,4308,1620,12372,5652,12820,1228,8396,1676,12428,9740,13324,5316,8900,5764,12932,9796,13380,675,4259,1123,8291,5155,8739,787,4371,2131,16467,6163,16915,1291,8459,2187,16523,10251,17419,5379,8963,6275,17027,10307,17475,738,4322,1634,12386,5666,12834,794,4378,2138,16474,6170,16922,1802,12554,2250,16586,14346,17930,5890,13058,6338,17090,14402,17986,1249,8417,1697,12449,9761,13345,1305,8473,2201,16537,10265,17433,1809,12561,2257,16593,14353,17937,9985,13569,10433,17601,14465,18049,5344,8928,5792,12960,9824,13408,5400,8984,6296,17048,10328,17496,5904,13072,6352,17104,14416,18000,9992,13576,10440,17608,14472,18056]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rectangles : List (Nat × Rect) := List.map (fun p : Nat × Rect => (unfoldDeck p.1,p.2)) [
(0x7207a027071077025,1,2,4,5),
(0x7207a027c2fc2e02d,1,2,4,5),
(0x5dc33c3205ac31c30,1,2,4,5),
(0xc37c3606cc35c34069,0,1,3,4),
(0x2806007002605e06f,0,1,3,4),
(0x2806007002ec39c38,0,1,3,4),
(0x67c3c032c3bc3a030,1,2,4,5),
(0x67c3c032066c3d035,1,2,4,5),
(0x34c40074031c3fc3e,0,1,3,4),
(0x34c40074036c41073,0,1,3,4),
(0x9910f10e096c43c42,1,2,4,5),
(0x128127098c45c44094,0,1,3,4),
(0x118117116c48c47c46,1,2,4,5),
(0x122121120c4bc4ac49,0,1,3,4),
(0x1e065064c54c53c52,1,2,3,4),
(0x1e065064c56c5519e,1,2,3,4),
(0x911061050ef10ac57,0,1,3,4),
(0x460450021a5c59c58,0,1,4,5),
(0x46045002c5cc5bc5a,0,1,4,5),
(0xc62c61c60c5fc5ec5d,1,2,4,5),
(0xc62c61c601f91f812e,1,2,4,5),
(0xc68c67c66c65c64c63,0,1,3,4),
(0xc68c67c66137201200,0,1,3,4),
(0x72033c6b131c6ac69,1,2,4,5),
(0xc6e02c070c6dc6c134,0,1,3,4),
(0x11c11b090c6f11a0ee,1,2,4,5),
(0xc791a21a1c781a019e,1,2,4,5),
(0xc7cc7b2700fb0fac7a,1,2,3,4),
(0x273c7d1840f20f10f0,1,2,4,5),
(0xae7273c7d0f20f10f0,1,2,3,4),
(0x189167c7f1f9104c7e,1,2,4,5),
(0x182c811ab0e1c801a8,1,2,4,5),
(0xc7b270ae80fc0fb0fa,0,1,4,5),
(0x17ac7b2700fc0fb0fa,0,1,3,4),
(0x1b2c831861b0c820e0,0,1,3,4),
(0x273c7dc85c840f20f1,0,1,4,5),
(0xc88c87c861f41f31f2,1,2,4,5),
(0xc8bc8ac891fc1fb1fa,0,1,3,4),
(0xc8d16918bc8c109200,0,1,3,4),
(0x1a71a6c8f1a51a4c8e,0,1,3,4),
(0xb73b72ca016e16d16c,1,2,4,5),
(0xb74b73b7216e16d16c,1,2,3,4),
(0xb73b72ca00f80f70f6,1,2,4,5),
(0xb74b73b720f80f70f6,1,2,3,4),
(0xb6bb6ab69174173172,0,1,4,5),
(0xca1b6bb6a174173172,0,1,3,4),
(0xb6bb6ab69102101100,0,1,4,5),
(0xca1b6bb6a102101100,0,1,3,4),
(0x1400c023ca6ca5ca4,1,2,3,4),
(0x1400c023234242223,1,2,3,4),
(0x11c11b09021eca72a5,0,1,3,4),
(0xd00b00a238250221,0,1,4,5),
(0xd00b00acaaca9ca8,0,1,4,5),
(0xcaccab13c249266251,1,2,4,5),
(0x13dcaecad257269254,0,1,3,4),
(0x911061052b7caf231,1,2,4,5),
(0xcb52701b1cb426f26e,1,2,4,5),
(0x1a6195ae621d21c218,1,2,4,5),
(0x1851a619521d21c218,1,2,3,4),
(0x260186162225224223,1,2,4,5),
(0x17f1681672a422f227,1,2,3,4),
(0x1691661982412ad25d,1,2,4,5),
(0x17c1a217921922822b,0,1,4,5),
(0xae917c1a221922822b,0,1,3,4),
(0x17f16816725c2a422f,0,1,3,4),
(0x1691661982332412ad,0,1,4,5),
(0x16518225f238237236,0,1,3,4),
(0x1ac273cb7272271cb6,0,1,3,4),
(0xcbb2902bccba22d214,1,2,4,5),
(0x28b28628aae52a4263,1,2,4,5),
(0x2892882872adae422a,1,2,3,4),
(0x2bd292cbd21521fcbc,0,1,3,4),
(0x29328b286ae52a422f,1,2,3,4),
(0x2882872912412adae4,0,1,4,5),
(0x2892882872652adae4,0,1,3,4),
(0x28b28628a22eae52a4,0,1,4,5),
(0xb97b03b02cc2cc1cc0,1,2,4,5),
(0xb98b97b03cc2cc1cc0,1,2,3,4),
(0xb97b03b0222021f21a,1,2,4,5),
(0xb98b97b0322021f21a,1,2,3,4),
(0xb04b8fb8ecc5cc4cc3,0,1,4,5),
(0xb05b04b8fcc5cc4cc3,0,1,3,4),
(0xb04b8fb8e21b22d22c,0,1,4,5),
(0xb05b04b8f21b22d22c,0,1,3,4),
(0xcc74e04ddcc6228216,1,2,4,5),
(0x4d74dacc921721ccc8,0,1,3,4),
(0x9910f10e35e375346,1,2,3,4),
(0x122121120cceccdccc,0,1,4,5),
(0x12212112034f3d1b2c,0,1,4,5),
(0x122121120ccf3d1b2c,0,1,4,5),
(0x128127098cd2cd1cd0,0,1,4,5),
(0x12812709834737f35b,0,1,4,5),
(0x12812709835537f35b,0,1,4,5),
(0x118117116b2e3c9cd3,1,2,3,4),
(0x118117116b2e3c9356,1,2,3,4),
(0x118117116cd6cd5cd4,1,2,3,4),
(0x9910f10e35e375354,1,2,3,4),
(0x9910f10ecd9cd8cd7,1,2,3,4),
(0xcdbcda1b5b5736d3c7,1,2,3,4),
(0x19d19c19b35735a353,0,1,4,5),
(0x19d19c19b34a35a353,0,1,4,5),
(0x19d19c19b35c35a353,0,1,4,5),
(0x1b9cddcdc354372b56,0,1,4,5),
(0x1b9cddcdc3d2372b56,0,1,4,5),
(0x19219119034835f35d,1,2,3,4),
(0x19219119034835f351,1,2,3,4),
(0xcdbcda1b5b5736d347,1,2,3,4),
(0x19219119034835f34e,1,2,3,4),
(0x29929829535237c384,0,1,4,5),
(0x29929829536237c384,0,1,4,5),
(0x29929829736237c384,0,1,4,5),
(0xce32bfce251751636b,0,1,4,5),
(0x2ba2b92b836c39f38d,0,1,4,5),
(0x2ba2b92b838e39f38d,0,1,4,5),
(0x28e28d28c385369364,1,2,3,4),
(0x28f28d28c385369364,1,2,3,4),
(0xce52bece436751d51c,1,2,3,4),
(0x28f28d28c385358369,0,2,3,4),
(0x2aa2a92a83a23a1366,1,2,3,4),
(0x2aa2a92a83a23a13a0,1,2,3,4),
(0x3fececceb51e391cea,1,2,3,4),
(0xcf2cf1cf0cefceeced,1,2,3,4),
(0x3dbcf7cf6cf5cf4cf3,1,2,3,4),
(0x3edcfacf939b518cf8,1,2,3,4),
(0xd00cffcfecfdcfccfb,1,2,3,4),
(0x3dcd05d04d03d02d01,1,2,3,4),
(0xcecceb3f8d0651e391,0,1,4,5),
(0xcfacf93f1d0739b518,0,1,4,5),
(0xcf1cf03e1d08cefcee,0,1,4,5),
(0xcffcfe3e5d09cfdcfc,0,1,4,5),
(0xcf7cf6d0bd0acf5cf4,0,1,4,5),
(0xd05d04d0dd0cd03d02,0,1,4,5),
(0x4b1b7f4a249f366386,0,1,4,5),
(0x4b1b7f4a23653a9387,0,1,4,5),
(0x2042034aab5738a49e,1,2,3,4),
(0x4a1b7b4b439636c49e,1,2,3,4),
(0x2042034aa35e349360,1,2,3,4),
(0x4a1b7b4b438c3a6360,1,2,3,4),
(0x4ae4ad4acd20d1fd1e,0,1,4,5),
(0x4ae4ad4ac3524d54d8,0,1,4,5),
(0x4ae4ad4ac3624d54d8,0,1,4,5),
(0x4a520620536534d35b,0,1,4,5),
(0x4a520620549f388b56,0,1,4,5),
(0x4a94a84a74df4db364,1,2,3,4),
(0x4a94a84a74df4db358,1,2,3,4),
(0x4a94a84a7d23d22d21,1,2,3,4),
(0x4e233ab293a23fb363,0,2,3,4),
(0x4e333ab294083763d5,0,2,3,4),
(0x33533433334e34f34c,0,1,4,5),
(0x33533433235c34f34c,0,1,4,5),
(0x33533433335c34f34c,0,1,4,5),
(0x4ca4c933834a4d336b,0,1,4,5),
(0x4ca4c933835c4d336b,0,1,4,5),
(0x4ca4c94c835c4d336b,0,1,4,5),
(0xb2833b4e43803c43df,0,1,4,5),
(0xb2833b4e53f036138d,0,1,4,5),
(0x33833733634b35635d,1,2,3,4),
(0x33933733634b35635d,1,2,3,4),
(0x4ce4cd4cc3674cb35d,1,2,3,4),
(0x3334cd4cc3674cb35d,1,2,3,4),
(0x33833733634b34a356,0,2,3,4),
(0x3334cd4cc36734e4cb,0,2,3,4),
(0xd2552ad2439038f34c,0,1,4,5),
(0x4ff4fe4fd352351350,0,1,4,5),
(0x4ff4fe4fc35f351350,0,1,4,5),
(0x4ff4fe4fd35f351350,0,1,4,5),
(0x5145135123663e03df,0,1,4,5),
(0x5145135123e43e03df,0,1,4,5),
(0x50250150035935735a,1,2,3,4),
(0x50350150035935735a,1,2,3,4),
(0x502501500359358357,0,2,3,4),
(0xd2752bd2634b39a399,1,2,3,4),
(0x52552452340840636c,1,2,3,4),
(0x525524523408406405,1,2,3,4),
(0x5735725613ab4a4346,1,2,3,4),
(0x55cbb057a3d2347346,1,2,3,4),
(0x573572561b0b3d0386,1,2,3,4),
(0x55cbb057a49f366386,1,2,3,4),
(0x571bb355b3553543c7,0,1,4,5),
(0x571bb355b39636c49e,0,1,4,5),
(0x56c56b56a3524d54d4,0,1,4,5),
(0x56c56b56a35f4d54d4,0,1,4,5),
(0x56c56b56ad2ed2dd2c,0,1,4,5),
(0x56056f56e3963c8b0a,0,1,4,5),
(0x56056f56e3554ab3a4,0,1,4,5),
(0x5665655644dc4db35a,1,2,3,4),
(0x566565564d31d30d2f,1,2,3,4),
(0x5665655644dc4db358,1,2,3,4),
(0xd33d325adb0b36e387,1,2,3,4),
(0x5a85a75a6369364368,0,1,4,5),
(0x5a85a75a634e364368,0,1,4,5),
(0x5a85a75a635c364368,0,1,4,5),
(0x5acd35d343a9371b0a,0,1,4,5),
(0x5acd35d3438c371b0a,0,1,4,5),
(0x5ab5aa5a937d36235d,1,2,3,4),
(0x5ab5aa5a937d36237c,1,2,3,4),
(0xd33d325adb0b36e3a6,1,2,3,4),
(0x5ab5aa5a937d36234a,1,2,3,4),
(0x5c65c55c43ab3aa360,1,2,3,4),
(0x72f72e72d4d338bb2a,0,1,4,5),
(0x72f72e72dd3a38bb2a,0,1,4,5),
(0x72f72e72dd3dd3cd3b,0,1,4,5),
(0x5cc5cb5ca3a63a53a4,0,1,4,5),
(0x5cc5cb5ca3653a53a4,0,1,4,5),
(0x5cc5cb5cad40d3fd3e,0,1,4,5),
(0x72b72a729b30389d41,1,2,3,4),
(0x72b72a729d44d43d42,1,2,3,4),
(0x72b72a729b303894cb,1,2,3,4),
(0x5c65c55c4d47d46d45,1,2,3,4),
(0x5c65c55c43ab3aa3a9,1,2,3,4),
(0xd494e04ddd486b66ec,1,2,3,5),
(0x4d7d4b4da6f06bbd4a,0,1,4,5),
(0xd4f678515d4e72671e,1,2,3,5),
(0x50f50e50d669bc36e1,1,2,3,4),
(0x506505504bc265e646,1,2,4,5),
(0x509d5167971f720d50,0,1,4,5),
(0x50e50d50a64a669bc3,0,1,4,5),
(0x50f50e50d649669bc3,0,1,3,4),
(0x511506505bc265e64e,1,2,3,4),
(0x5065055046e0bc265e,0,1,4,5),
(0xbadb49b487217206f4,1,2,3,5),
(0xbaebadb487217206f4,1,2,3,4),
(0xbadb49b48d56d55d54,1,2,3,5),
(0xbaebadb48d56d55d54,1,2,3,4),
(0xb4bbaaba96f9726725,0,1,4,5),
(0xb4bbaab4a6f9726725,0,1,4,5),
(0xb4bbaaba9d59d58d57,0,1,4,5),
(0xb4bbaab4ad59d58d57,0,1,4,5),
(0x7ecbc47df6bd6bb6d8,1,2,3,5),
(0x7b97ec7df6bd6bb6d8,1,2,3,4),
(0xd5b6fb6fad5a6b76f8,1,2,4,5),
(0x5a25a15a064a669650,1,2,4,5),
(0x5a55a45a365e64e648,1,2,3,4),
(0x6e56ef6dc6a46ab654,1,2,4,5),
(0x7bc7f17ad6d96b66b5,0,1,4,5),
(0x7bc7f1bc76d96b66b5,0,1,4,5),
(0x6df6ed6e26636ae69a,0,1,3,4),
(0x5a55a45a366b65e64e,0,1,3,4),
(0x5a25a15a064764a669,0,1,4,5),
(0x6f76f6d5d6f56bcd5c,0,1,3,4),
(0x719718825656655654,1,2,3,4),
(0x719718825d62d61d60,1,2,3,4),
(0x847d64d6364d65a642,0,1,3,4),
(0xd66d6584664565c64c,1,2,4,5),
(0x820717716d69d68d67,0,1,4,5),
(0x820717716663662652,0,1,4,5),
(0x5c95c85c764bd6a66d,0,1,3,4),
(0x5cf5ce5cd672d6b64f,1,2,4,5),
(0xbdfd70bde7b77b57e8,1,2,3,5),
(0xbe0bdfbde7b77b57e8,1,2,3,4),
(0xbdfd70bde7a67a57a4,1,2,3,5),
(0xbe0bdfbde7a67a57a4,1,2,3,4),
(0xbd7bd6bd57f07ab7aa,0,1,4,5),
(0xbd7bd6d717f07ab7aa,0,1,4,5),
(0xbd7bd6bd57b27b17b0,0,1,4,5),
(0xbd7bd6d717b27b17b0,0,1,4,5),
(0x6f67b8d7482e82d82c,1,2,3,5),
(0xbc56f6d7482e82d82c,1,2,3,4),
(0xd77d766fb838837d75,1,2,3,4),
(0xd797f16ffd787ef7ed,1,2,4,5),
(0x6edd7b7f57e2d7a7f2,1,2,4,5),
(0x7d55a3d7d7947c0d7c,1,2,4,5),
(0xd766fbbc6839838837,0,1,4,5),
(0xd766fb7ae839838837,0,1,4,5),
(0x6f6d74d7fd7e82e82d,0,1,4,5),
(0xd815a27c5d807ca78c,0,1,3,4),
(0xd84d83d8279179078f,0,1,3,4),
(0xd87d86d85797796795,1,2,4,5),
(0x7fdd896ef7fcd887bb,0,1,3,4),
(0x6fd7ecd8b7eb7ead8a,0,1,3,4),
(0x86d8bb8bad9dd9c7ed,1,2,3,4),
(0x86d8bb8bada0d9fd9e,1,2,3,4),
(0x898897862da3da2da1,0,1,4,5),
(0x8988978627ebda5da4,0,1,4,5),
(0xda8da7da678e78d78c,0,1,3,4),
(0xda8da7da6dabdaada9,0,1,3,4),
(0xdaedaddac794793792,1,2,4,5),
(0xdaedaddacdb1db0daf,1,2,4,5),
(0xdb48808bddb3db27c3,0,1,3,4),
(0x8c488adb77dadb6db5,1,2,4,5),
(0x5cf5ce5cd7a383edb8,0,1,3,4),
(0x5c95c85c7db98407a2,1,2,4,5),
(0xdc5dc48b5dc3dc28b2,0,1,3,4),
(0x8b1dc9dc88aedc7dc6,1,2,4,5),
(0x8838a98bd882dcbdca,0,1,3,4),
(0x8838a98bd8868a78bc,0,1,3,4),
(0x8c48c987edcddcc87c,1,2,4,5),
(0x8c48c987e8c38c6884,1,2,4,5),
(0x88bdcf8c2888dce8c1,0,1,3,4),
(0x88bdcf8c288ddd1dd0,0,1,3,4),
(0x8bfdd38898bedd2887,1,2,4,5),
(0x8bfdd3889dd5dd488c,1,2,4,5),
(0x5c65c55c4dd78dcdd6,0,1,4,5),
(0x5cc5cb5cadd98d2dd8,1,2,3,4),
(0x72b72a729ddcddbdda,0,1,4,5),
(0x72f72e72dddfddeddd,1,2,3,4),
(0xdebdeade9de8de7de6,1,2,4,5),
(0xdfcdfbdfadf9df8df7,1,2,4,5),
(0x926925924927923921,1,2,3,4),
(0x926925924927923922,1,2,3,4),
(0xe0de0ce0be0ae09e08,1,2,3,4),
(0xe0de0ce0be10e0fe0e,1,2,3,4),
(0xe17e16e15e14923921,0,2,3,4),
(0xe17e16e22e21e20e1f,0,2,3,4),
(0xe30e2fe2ee34e33e32,0,1,3,4),
(0xe3ee3de3ce3be3ae39,0,1,3,4),
(0xe45e44e43bf9bf6e42,0,1,3,4),
(0x99799ce4b99ae4ae49,1,2,3,4),
(0x99ce4be4de4c99ae4a,0,1,4,5),
(0xc0ac09e51994993e50,0,2,3,4),
(0xe55e54e53994999998,1,2,3,4),
(0x9e09dfe5abfcbfbe59,1,2,3,4),
(0x9e09dfe5abfcbfbbfa,1,2,3,4),
(0x9e59e49e3c05c04e5c,1,2,3,4),
(0x9e59e49e3e5fe5ee5d,1,2,3,4),
(0x9e59e49e3c05c04c03,1,2,3,4),
(0xe65e64e63e62e61e60,1,2,4,5),
(0xe65e64e63e68e67e66,1,2,4,5),
(0xe65e64e6ae68e67e69,1,2,4,5),
(0xe65e64e6ae62e61e6b,1,2,4,5),
(0x9e59e49e3e6ee6de6c,0,1,4,5),
(0xe79e78e77e76e75e74,0,1,3,4),
(0xe7be78e77e7ae75e74,0,1,3,4),
(0xe79e78e77e7ee7de7c,0,1,3,4),
(0xe7be78e77e7fe7de7c,0,1,3,4),
(0x9f79f69f5e82e81e80,0,1,3,4),
(0x9f79f69f5e8ae89e88,0,1,4,5),
(0x9f79f69f5c14c13c12,0,1,4,5),
(0x9f79f69f5e8bc13c12,0,1,4,5),
(0xe8ca0ba0ac17c16c15,0,1,4,5),
(0xe8ca0ba0ae8dc16c15,0,1,4,5),
(0xe91e90e8fa2ba2aa24,0,1,4,5),
(0xe98e97a2de96a2ce95,1,2,3,4),
(0xe97a2da27e99e96a2c,0,1,4,5),
(0xe9dc1cc1ba25e9ca24,0,1,4,5),
(0xea2ea1ea0e9fc2bc2c,1,2,4,5),
(0xeabeaaea9ea8ea7ea6,1,2,4,5),
(0xeb4eb3eb2eb6eb5eb7,1,2,4,5),
(0xec9ec8ec7ec6ec5ec4,1,2,4,5),
(0xed2ec8ec7aa3ed1aa1,1,2,4,5),
(0xabfabeabdaa2aa1aa0,0,1,4,5),
(0xabfabeabdaa3aa1aa0,0,1,4,5),
(0xed9ed8ed7ed6ed5ed4,0,1,4,5),
(0xed9ed8ed7edcedbeda,0,1,4,5),
(0xeedeeceebeeaee9ee8,0,1,3,4),
(0xefeefdefcefbefaef9,0,1,3,4)]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rectangles_ok : rectangles.all (fun p => rect p.1 p.2) = true := by decide +kernel
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
def bitsTableFn (r : Nat) : Nat :=
  (bif Nat.ble r 2623 then
  (bif Nat.ble r 1279 then
    (bif Nat.ble r 639 then
      (bif Nat.ble r 319 then
        (bif Nat.ble r 127 then
          (bif Nat.ble r 63 then
            ((0x280005c40000000000000000155800072e73d00000000005510000000cb65250000dd8000000000000000000000000000000000020b840000001550e5800000000019680000000000000000000001800055200000000000000000010aa00000000008000000000 >>> (r*13)) &&& 0x1fff)
            else
            ((0x300000000001718b0000000000004d40001ee00008c80000001560f8c0000001cc0000e7c00000000000000000001808aa4014000000000000032e0000a4c00000000006ee000000000000000000000000000000001ad000000000000000000a30000000000000 >>> ((r-64)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 191 then
            ((0x13e800063f000000000057232e8000000347293800000000000000000000b51bc00000005fd000000000000000000000000000000618000000000000000000000018a0d6a3f80000000000000000000000071f000000014800000000000000d90000000000000 >>> ((r-128)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 255 then
              ((0x3800000030f00000000000001720000582129000000000000000019f426c00000000003de61100000004660f500002e80000fd15680007c80000000a4c00058a1cc800000000039f8000000000000000000044f00000000000000000000c060002a98df402a000 >>> ((r-192)*13)) &&& 0x1fff)
              else
              ((0x30e00000000000000000000000000000000000000000000011f4c5261f35b00007f204b0000000000000000000000000000000000000000000174e400000000000000000052800000000000000000000000001c1c1b431500000000006860000000000000 >>> ((r-256)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 447 then
          (bif Nat.ble r 383 then
            ((0x124c9f600000007f0c800000000a300000000000000ae600032f000000042200000006900002940000000000000000000022a0000000000000000000016c0001bc800000000000008b8bfc00000000000000000000be8000000000000000050c0000000000000 >>> ((r-320)*13)) &&& 0x1fff)
            else
            ((0x15700000000001f280000000000000f3852848b0000000b1633c1cd1be800045a00003240000003a005a00000000000000000000000000000000000017b08a0761000193c0000000000000000000000000000069d30200000000002aa139c6fc00000b0000000000 >>> ((r-384)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 511 then
            ((0x40000000000000011862060c00017e00000000000000000000172876800000016100002541cc00000000000000000d3000023b0000000cfc00009b800000002b00000000000000f80000c24000000000000000011a088c1ec00d000000017607100014b01fc000 >>> ((r-448)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 575 then
              ((0x2200bc3bd39080000000000000000000000000000000000005300000000000000000000000000000000000000008180002470000000e1011806d909862c00000005b80000000001cc0d0e000000000000000000000000001c7 >>> ((r-512)*13)) &&& 0x1fff)
              else
              ((0xa700000000c400000000000000000000000000000000041b00000000000000001764000000000000000041200015dc00000000000008fc000315191cc4031f35b80000000001fd00000980000001d1800011200000000000000000fc80000000001988000000 >>> ((r-576)*13)) &&& 0x1fff)))))
      else
      (bif Nat.ble r 959 then
        (bif Nat.ble r 767 then
          (bif Nat.ble r 703 then
            ((0x168000704000000000000005b8a400000001bd000000000000000000000000000af445e0002ff80000006b100000000003730000e4c00000000018c85f674c000000000000000000000004bf0000000a1a00000000000000000000000000000 >>> ((r-640)*13)) &&& 0x1fff)
            else
            ((0x9283b227e00000006a500000003fa38d32088000005e6000015c51a0000000e4000000000000000005d62ba191000000032f8000000000000080c84672d000010c0000001a4800000022029480000000c600017a400000000007e400000000000004562f7 >>> ((r-704)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 831 then
            ((0x36900014f8bda000228925cec41a70000d6cca02520000ed400073500000000004db00013fc00015000000000000000000000d3c000302800000000000000000000002aa833c9d00001bf9aa000068c00b800000000000000000006f2 >>> ((r-768)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 895 then
              ((0x1578f5800000000000000000001f300000005b500000000001b2000000079e00014a800091800000000000000002c6000067a0001cd8000df656900000008b60000000d5819405200000000000003a080002d21d50001bd400000000011e000067800000000003de >>> ((r-832)*13)) &&& 0x1fff)
              else
              ((0x33f834800000009c00000000eb00013ac058217000000000000000000000001730f880000002cf3098e08000000000000000014a0001aac00000011a800044800007b800001c000000118000000005e1a3c0e400000001a0a5a5ca07f8068000000 >>> ((r-896)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 1087 then
          (bif Nat.ble r 1023 then
            ((0x4800000075d0000000000000000000008e0001888000c1a58600015b8bf20000000000000000000000000000000000000000001730ea03b600000000000000001619b20000400095800039a10a0000000000000000000000000000005ec69a00000015604785c3 >>> ((r-960)*13)) &&& 0x1fff)
            else
            ((0x1620000000000000000000040e25a00000004906d30000000000000384800023242b06e000084e00018b800000000000000002de00000000000000000000d94e620003441a840007290001c00000000000000000031b00000000002430001820390027 >>> ((r-1024)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 1151 then
            ((0x10280000000000000000000000000011200002f937877c11d3910000000000000000000000000000000004cd000140800042f0001ba400000000000000000000538e80000000000054c0000e0000000000000000000000002b7 >>> ((r-1088)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 1215 then
              ((0x23f8d780000003158000c90000310994c64000035c000000000000009540000001fd83980005b002680000003880000000e8e0000000ee0226000000121800000000000000001240000d087e61e90001ce000070d0000000cc655f0000000000000 >>> ((r-1152)*13)) &&& 0x1fff)
              else
              ((0x6e453a19e00015040000000c4800000000000017c00000000000000000000000000000024c0000000000000000115083861900002bc00051f00012680006d70000000bb46bd0001d94000035000164400000000006a88260000000000af0098000000000043f >>> ((r-1216)*13)) &&& 0x1fff))))))
    else
    (bif Nat.ble r 1919 then
      (bif Nat.ble r 1599 then
        (bif Nat.ble r 1407 then
          (bif Nat.ble r 1343 then
            ((0x6e80000000b7c72865800000000002a60000000c6600017e0000e9a20b000056400000000000000002d50000000000000000000098025e000000000032528700000003c500000000001430000db000000000000000000000000000000000 >>> ((r-1280)*13)) &&& 0x1fff)
            else
            ((0x11ec00000000000000b60000000000e0a000000000000000000019ec00000005c000052200000000000000001bd93e0000000000000000000000006100006260000000000000000000057c1331180f8400000030000000000000000000d64000 >>> ((r-1344)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 1471 then
            ((0x33000000000860000000000000000000040800021205b0e5c00000000000885f600007600000001a50000000000000000044200029500000003cc0001be018e1660000000bd464d00000000004e500012443f428a0000000000000000000000000011600005f0000 >>> ((r-1408)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 1535 then
              ((0x53c24a8d6476600027e80000000000000334d4c00000000000000000ff015471c00032100004020410000000bce1f700000000b000014700000002bb000000072263000000000000000000a680000000000000bae0002ba8000c8a0000001d100003f0 >>> ((r-1472)*13)) &&& 0x1fff)
              else
              ((0x36334f9bf8000000303000000000000015b00000000000e980006c600000000001792ab00001a000027480000000001c00000d520000001178d1a06600c0f50000000000000000000000000000003540000000de6476 >>> ((r-1536)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 1727 then
          (bif Nat.ble r 1663 then
            ((0x2dd0000000000157000000000000000000006d400000006dca7e0002f7000000000022902b49300003b1963c35000000000006b800032880004a60e4000000076c4840000d00e6c000000000000040800000009b80000000000a006e70000e782a2000 >>> ((r-1600)*13)) &&& 0x1fff)
            else
            ((0x1ce000000000037e0000ad43a4000000000000022e0f4800000000000006ae00006580000a600000000000000000000a600000003a100000000000b500003ac0000000000dec000000123c00000000000008f20000000000cf200000013d800018200000007be000 >>> ((r-1664)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 1791 then
            ((0x15816f07ae2f000000000000000000644000444000000000026c1f396e800018f00016e0b6c0000000000000000000000036600000000000000001e8000000000014b000000000024680000004f4000000000000000006d40000ab2c6800000000019f0000000000 >>> ((r-1728)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 1855 then
              ((0x16f80000000000f642966ed0000bc8d5800000000000001c211b0000000000112800000000007c00000000000078000000000000064c8c2515000000000000005e9118d20000039800000009000000000d20002970000b9600008009b80360000000fa4000438 >>> ((r-1792)*13)) &&& 0x1fff)
              else
              ((0x1ac00050634000001a609d00014c000059909c800000000000017341d800000000009d8000016840843000000009c000066d0000074000433000000000000000000002e84710f90fac00000000000005a000030a10e87060000000ac8000022 >>> ((r-1856)*13)) &&& 0x1fff)))))
      else
      (bif Nat.ble r 2239 then
        (bif Nat.ble r 2047 then
          (bif Nat.ble r 1983 then
            ((0x17386547523060ee118c000000000145c00000000000000004b31620000d92547000000080200009600000000000e702fc216000000112000032c0001a480004d1000000000057d00001d400000000000002f86e11a700000000000000248ab200011e8000b88672 >>> ((r-1920)*13)) &&& 0x1fff)
            else
            ((0x500000003390000000ebc0000000000000000000089c00000000000000000000240000000000189000000000030703e8b0e0000000000ade0002fd000000000000000000000000000044000000000000000054e0000000000000000000000007b0000000000275 >>> ((r-1984)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 2111 then
            ((0x17000002140b8000000000000000000001af00000000000000000f6c6cc1a439905340000003449bbcd445e30000000e5421d0000bd0e020000001ab800000000000000004180000000638000000000000000000000004880000000710c120000e488e0050000 >>> ((r-2048)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 2175 then
              ((0xfb400000000000002c64e20000000000000000000000000000000000002a31040b484b63c200000000000001249858da803200010f00000000000e14000121385000000000008d000085800006e8ad00006d0214000000072618c00900005830000000000107 >>> ((r-2112)*13)) &&& 0x1fff)
              else
              ((0x9c80004b0000000099c00000019bca06596000000086046e000007cdd41bf000000000008d00010d400026900000000004f10540000742000000000000000000000002a800000000001c2000000000000000000005d800006300011cc00000000007d0570000 >>> ((r-2176)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 2431 then
          (bif Nat.ble r 2303 then
            ((0x27e0000000000000000000000003a0000000000000000173c81600000003b800000000000000000000000000000000000000000046b04513b800000003000009be0001df80bc23c0003918410000000000086800000000000000000000000000000000 >>> ((r-2240)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 2367 then
              ((0x3a4000000040e000000077276a08a000000000000001b490e000000000000000000014200000000001a0824a0f100000006860001fa03543d4000000027ce720000000000e1c00000014c80005a33320000ac0000000166c00000000004ec000000 >>> ((r-2304)*13)) &&& 0x1fff)
              else
              ((0x5f80000002401b8c6be6c20000d4000003d316000000000032480000000003110000ca8000190800000000035c82500005ac000156c00000000000004ac00000008fc0000001fe00001ce2cb0001718b6200002719d00004d700000007125d2 >>> ((r-2368)*13)) &&& 0x1fff)))
          else
          (bif Nat.ble r 2495 then
            ((0x112816071a0000000a400000000cb89360000000000db02810001a500000002ed8000d7c000000134cecc000000000006c0000000000b24265000000000000000015fc3565df20a000000000000001dc0000002bc800013200000000000000000000000880000 >>> ((r-2432)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 2559 then
              ((0x37400014f1b2c33e0000001524a846dc00000000000000c50000000000000100c0000000000000be228500004b800013e00000000001e400000000000000000000000000000074049a00000003040004ba000043400000000000008aa69820e8000c34000 >>> ((r-2496)*13)) &&& 0x1fff)
              else
              ((0x65c0007560000eac0000000000c2000049f26087784be5a60001194000000000000064c6672878000000000000000078c00000014640004c7000000028856300000006da00000000000000000000000000000000000000000000012d40000000000b1800059e >>> ((r-2560)*13)) &&& 0x1fff)))))))
  else
  (bif Nat.ble r 3967 then
    (bif Nat.ble r 3263 then
      (bif Nat.ble r 2943 then
        (bif Nat.ble r 2751 then
          (bif Nat.ble r 2687 then
            ((0x73c00015400005241ba800000000000000005c00001ca8000cb20000000000000000000000054e00000000000004a531a000000071117e81f40000003a7000041800000000002b4000000000000000000009dc0003320000ba45ac535 >>> ((r-2624)*13)) &&& 0x1fff)
            else
            ((0x1be00009f263e00015c400034600000000000b400017f0000000000000030a0000000000c4e3f7000000000071e00000000000d8000000000000015f80002681ed11880007c40000000000000000300804c0000000000000000000000000000000035980000000a2 >>> ((r-2688)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 2815 then
            ((0x8f861e0000128000000000000000000002e000000000000000000000003830c50000685000000000030e00000000001280000000cf800000018400000f405c83f00000001491624000000000000000044e0000000000000 >>> ((r-2752)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 2879 then
              ((0x2958000000000000000079a48a0000cecdf245906400002ce00000000000000002f59d80c9c000000000000069c00000009cc00000000009240000fd80005160000000000000421000000000000000008a40000000000000000000116800000000017c800000050b >>> ((r-2816)*13)) &&& 0x1fff)
              else
              ((0x3308000000000000000010e3bc000000000000000000000000000000000000000102891800011721280002da00039780000000000000718000000022982cbee00000000003b2000000072c0000001a588e800000000000a800000000000000000001110030000070 >>> ((r-2880)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 3071 then
          (bif Nat.ble r 3007 then
            ((0xbd800000002c9c0c000000147800000000000000005780000001ac00003721c90000c6274b00000000004be00000000000000000000536000000000000000000010680000002ec00000004112bb00000000003230c780000000000000e8a11100000007e2000 >>> ((r-2944)*13)) &&& 0x1fff)
            else
            ((0xf740000000000da0a7a00024b06986b42511da1cd00004da27f053c0000000000000000000000000019c0003539a2c0000000001bc40003b10001a9000038c0ff97940ac0001c780000005d532180000000001011cb0084000000087c0000c52f400003f0000 >>> ((r-3008)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 3135 then
            ((0x2ab970800000006880000000ea275085800000000005c80002ce1c08000000149355000000000000000008be00034700000ce5c900c80007aa00000000000005b400006c40000000000000000000000000000056800000006aa05100000000001d437a00008ee677 >>> ((r-3072)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 3199 then
              ((0xad800016100000000002590001b4800000000010a8000000000000000000000000006c80003501ca0dfe0000000c68000242303809800075c00000000000000001614ada0000000000000000000000074e0000000000d8e3ff000042400000000000002f4000 >>> ((r-3136)*13)) &&& 0x1fff)
              else
              ((0x10f80000001ae8000000000329000000000012a00001ca5af0000e1c0000001db800090a000000048c6821e839b9c3000055e00000000000000000000812000000000000000026e847000000000000000004cc28090b8dd0000000000073e0000a9037c000000 >>> ((r-3200)*13)) &&& 0x1fff)))))
      else
      (bif Nat.ble r 3583 then
        (bif Nat.ble r 3391 then
          (bif Nat.ble r 3327 then
            ((0x5bc6570000a9400000000008282b00000000b5000000000009740003240000f100001421b58000000000000000037019d2a000000000002f78000000000000092c000000229986015c51e24c9b580006bc3b200d0b200000d48000000097 >>> ((r-3264)*13)) &&& 0x1fff)
            else
            ((0x3a18fbc00008500000000000000b580000005f50eb800000000000000000003cb37b859400064c00013909202890000000000000000000000000023d0000000000000000000000033d000000000000000009ee000000000030662500000000001321f00000000000 >>> ((r-3328)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 3455 then
            ((0x1ce8000000000000000000036237e80000000002b5800074a6c500005e0000000000000000000022e81947a6000000000000035300011d400053b1ac0000000000066000000000002a000000004000007d80000000000ae800062f00000005320000000000000000 >>> ((r-3392)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 3519 then
              ((0xe8c0000001e88000000000000000000000014b80000000000000000000000247000000000000000009ea18100000000002dc0000558000000000000036c00000000001580002c70000000000000038c00048319f800000040700000000006e6 >>> ((r-3456)*13)) &&& 0x1fff)
              else
              ((0x1588084b7a0001ec1bb05e2000000070400000000000000000000000000324514000000088a000000023c00000000000004da0001f410dcb762ef000000032044300009acb7218e2db80000000000000000000000000000000000000013cc0000000da02a8000000 >>> ((r-3520)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 3775 then
          (bif Nat.ble r 3647 then
            ((0x9d03283052310000a2c00000012c8000546000000000000005f000088e32b348934000057c03a00000006e0000000012200000019c4000000035141400009c29796600000002e6000000000008080004de66c00e10c800000000011c07d40000000000872000 >>> ((r-3584)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 3711 then
              ((0x418b7e21300000000001ae00000007b41a30a60000ddc5e200008705e600035680000004170000000000000000000038600011b800000033800000000000001130000000000000000000000007c80000000000000000000000008000000054d000000000007a >>> ((r-3648)*13)) &&& 0x1fff)
              else
              ((0x4e24af0000000cdc59500011b403c1be000023086826800013c0000000000000000000000000000000000ba81888e40000f980007d8000000138400000000000000002a21688f0400000030a80c48760001c2048000000000000005666cf0001c94046582 >>> ((r-3712)*13)) &&& 0x1fff)))
          else
          (bif Nat.ble r 3839 then
            ((0x1744000000000103400076900000000d80000000000a0e00034083c000000006a000013c0000000000a625a20000000b3400009d000000027d00000000000390000000b9c0000768000000000000000000046a2768000000000017000020600010c8000000000 >>> ((r-3776)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 3903 then
              ((0x892719000000065a0000000a00d2600000000009a400000000000002640000000afc5de00000000ec000000000000000000000000000000be8000dc46c11a780f0000000000000000000000000001265ab2ad000000000011f00000002ca2e28000ce64d6 >>> ((r-3840)*13)) &&& 0x1fff)
              else
              ((0x17414d032c7551d5000060e49e0ee96948c800000019980000000000000a304c600015880000000000000000000000000096800016296740000003650000a906db0000000000000201000000028409684f40001e300000000000000e780001804b90860000000697 >>> ((r-3904)*13)) &&& 0x1fff))))))
    else
    (bif Nat.ble r 4607 then
      (bif Nat.ble r 4287 then
        (bif Nat.ble r 4095 then
          (bif Nat.ble r 4031 then
            ((0x63d2b80d140000b32fd80000000000000fd800071d000035c00000000007b00000000000000024000000000000000000002840000000001ceca9e5230000000000000000000000000000000000004a40001c400f8000000000000000000000004ec331 >>> ((r-3968)*13)) &&& 0x1fff)
            else
            ((0x581bc000000000122467445800000000000003af800000069b00000000000000000000000420000000045000000000000000000001428000000000000000061d024800000000000000000000001899a1000030d000049c00000030783cc1f60002c4000000044d >>> ((r-4032)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 4159 then
            ((0x5ea00038100000000000000000d5e3710001d280004bd00000000000000000000832000000104000000018e800000011000000000000000000eec00000000000000000001228458000000000000038a00030500000000000e500004720000148000000000 >>> ((r-4096)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 4223 then
              ((0xb8200000003a442a0000b88b340001480000000000000000172000000000016cc360000000000000056700001400001d300019d87b80001b3800034a250399936429c00000000000000003450000de03b03518e2cbc80000001750000000395800043c0c4 >>> ((r-4160)*13)) &&& 0x1fff)
              else
              ((0x25887a000000000000000000016b870c00000000002441e73859574000000000000000000008d80000004cb216800000000006f000056a1600000960da200021480000000000000000e4e00018c890404a75b0000000b0800000000000000000000ff8210000 >>> ((r-4224)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 4415 then
          (bif Nat.ble r 4351 then
            ((0x7dc08400000000005f400000000003ca0b2192c9c628800000000000000000000000000000000000000000018900001310000000000000000195854800010480005a600012e0c8c786141000000000019c00000000000001250000c2e51d36a9aec066000 >>> ((r-4288)*13)) &&& 0x1fff)
            else
            ((0x5480000000001d100000000000000000000000000000000000000006000002db0aa8000000000000000000000007112080004060001b940000000000d840000000001b102ee00000000000c80000000d488e853a000000000000000000fc3ea00015c98b8000000 >>> ((r-4352)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 4479 then
            ((0x1e44e63040000000962545000000000032a26795ec0006df0000000ce0000282026cb2e000000000000066b21880008de000000000004000037580003800000000000000513000000011c000000000086c2ee00011084d418d000000000000000000009e4000 >>> ((r-4416)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 4543 then
              ((0x4ae00016508d81bd045899c9de0000000000000000030800000000027000000002a11e0000006000008f80000006ce392160420a21200006b40001a200017844360000001058000000000000000033700000000000000000000000000000000000054c >>> ((r-4480)*13)) &&& 0x1fff)
              else
              ((0x1a5800071800000004fe0000000000000263000177400000000000000000000001b0007600000000000005aa00000000002c90001354ba00002061da000000000000001de00000000000005a1000000000027c00000e000000000000000004690000000000000 >>> ((r-4544)*13)) &&& 0x1fff)))))
      else
      (bif Nat.ble r 4927 then
        (bif Nat.ble r 4735 then
          (bif Nat.ble r 4671 then
            ((0x113000063c1a202c80000001fa9c701ac0000f58000000000000000014000039d148800000000000000004a338780000000000000cc0a667540001274b4800033280000004c52b080000000000000000b380000001b680000000000a0c2781e200000000004b8 >>> ((r-4608)*13)) &&& 0x1fff)
            else
            ((0x30c00000000000000003703a492f0000000000000081e000000043c0000001dd000000000008a8000000000000000000000000000000dc000244115c0000000001a68000000000107c0000000000000a1200000018700000000000000d0630c09300001e4000 >>> ((r-4672)*13)) &&& 0x1fff))
          else
          (bif Nat.ble r 4799 then
            ((0x35d000012a0000000000b5a0000000798ab800000000000004ca000000000015f12b8000000000000000048075a00000000000001fe800000000007400005981470000000b8e0002d900000005660278748cea000000093c9b000000000000003af1c50000ba6000 >>> ((r-4736)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 4863 then
              ((0x2fe2da00000000000002409014dc80001b00000d8600000000006a2539000000007c000316800000008300017cc0003c93250a1c000000000000000000031184c000000032a8000000000191050000019b000000000051c >>> ((r-4800)*13)) &&& 0x1fff)
              else
              ((0x4ad2c986f04cc00000000000000000000a800000000001b34b002110d60684bc000020a80000003360000000000000000152c0f030300015100003292bd1b7800000004d000000066a0000000000000000000000051200000000002ed2208630000000 >>> ((r-4864)*13)) &&& 0x1fff))))
        else
        (bif Nat.ble r 5119 then
          (bif Nat.ble r 4991 then
            ((0x89663b0588000e36000000000000000029080000004a2000000065e75324e00000004c4000000000000036c80005041e100012dcd2a71700000000002622ee000000000035f80000005a90000b209a80003b38000000000000168000027b01b8000000468 >>> ((r-4928)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 5055 then
              ((0x146c00000000000003ca000000132400015e00000000007590000000000000000051800000000015943a200012700000003ae00000001840000000dbc976000000000021c0000000000000000000000000000022b0000d3200020f000000000030d800000030b >>> ((r-4992)*13)) &&& 0x1fff)
              else
              ((0x119c0004ac0dd800000000014f8000d982100d000000003350000000a943022a18ca0dba00000019a400000000014440002ec0c5800000000000000000002d90000000808000000000000053800000000000822f90f2050c000000000025e000000000027e19a >>> ((r-5056)*13)) &&& 0x1fff)))
          else
          (bif Nat.ble r 5183 then
            ((0x664a34000000000099015d0001d600000000a28000ac80000000eb40000001b70000000000000000000000000000000000000000c2800063a00000000000000001284000752000130c000000000078096c716000098400000000016a058e0000000000b3e27a >>> ((r-5120)*13)) &&& 0x1fff)
            else
            (bif Nat.ble r 5247 then
              ((0x3300000000570eae000000000075800000000000000000000000612639000000094075126100003be7151300000b4e00000009e48cc4ab000000000020f0000cd00003011938000cd00002880bac0000000000b6000000000014dc0000811e38000000000 >>> ((r-5184)*13)) &&& 0x1fff)
              else
              ((0x94c00031a929c00000000018d8e244a817f00000fc00000000000006373a79c4c0004a91068bfc00000000001fc0000000ad800000000000000000006380001d4000071400000004f04aa000083866630000000005d400016b8000a6c080 >>> ((r-5248)*13)) &&& 0x1fff))))))))
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
private def tab0_ver (i : Nat) : Nat :=
  (bif Nat.ble i 383 then
  (bif Nat.ble i 191 then
    (bif Nat.ble i 63 then
      ((0x2034817080d109c20340a7010d046304340a8c10d045c04340a7002d02a300b40a71101b40c44069831101b21444065851101b05444061951101a21c44065071101a05c44061171101909c44060a70a01a60c28065850a01865428065070a01845c28060a71021b08c40868331021b0544086435102182d440868171021909c40860a70221868c08861330221865408860b50221845c08860a70841a0cc2106435084182d421064270841829c0506133014182d405060a71005b05440168171005909c40160a70205865408161170205829c01160b50045829c20268170809909c20260a70109845c04260a70029829c >>> (i*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 127 then
        ((0x64045851901305464041951901221c64045071901205c64041171901109c64040a70b01280b2c04604cb0108532c049830b0116142c041950b01141c2c041170b01029c6085022d82140536084c23182120cc6084c15182110d460840b51821205c60844271821029c0c84222c32108530c841a3032104cc0c84195032102d40c841170321029c2184842c861111321840c4c86120cc2184435086102d421844270861029c0584142c16103130584133016102d405840a7180540536014c151805205c60144271805029c0c14214c30506540c141170305029c01940c4c06502d401940a7080d20632034428c80d02a3 >>> ((i-64)*30)) &&& 0x3fffffff)
        else
        ((0xd02195034082d40d021170340829c4182c429060a10b4182444d06083134182833106090d441820b51060909c41820a70260870a0982142c26083130982133026082d409820a71808c05a6022c189808c0536022818d80890a360220a8d808b05460228171808909c60220a70308885a0c22198830888530c22118c30882a30c221950308845c0c220a70068831a01a20b88068831301a20a8c06882d401a20a7100cb0624032818d00c90a340320a8d00ca05c4032427100c829c0832198820c846308320a8c20c845c08320a7004c82e201320a8c04c829c6405102d90142136405014d901340c640498319013214 >>> ((i-128)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 255 then
      ((0x2130838484c10e221300b8884c10a321300a8c84c109c21300a7014c04e105300b8814c02a305300a71a00c60a6802e029a00c40b6802a02da00c2136802604da00c0536802214da00b40c68029831a00b21468025851a00b05468021951a00a21c68025071a00a05c68021171a00909c68020a71300b80a4c02a02d30098134c02214d300a60c4c02585130086544c025071300845c4c020a71840c0ca6102c429840c08b6102842d840c0536102444d84083136102c231840a0cc6102c15184090d461020b51840a05c61024271840829c0d022328340870a0d02222c340850b0d02214c34083130d021a3034084cc >>> ((i-192)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 319 then
        ((0x21a0438886802e221a0444c868031321a0428c86802a321a0435086802d421a04270868029c05a0146416804e105a00c6816802e205a00c4c16802a305a00b50168029c4430d08510c26214430c88910c16224430c18910c06624430888d10c14234430818d10c04634430428d10c02a34430887110c141c4430817110c045c4430427110c029c28309884a0c162228301988a0c14232830118ca0c02a328305070a0c045c28300a7102c30a140b0838502c306240b0438902c02e240b0818d02c10a340b00a8d02c205c40b0427102c029c08b01a8422c04e108b0198822c02e208b0118c22c02a308b0117022c029c >>> ((i-256)*30)) &&& 0x3fffffff)
        else
        ((0x6420198990842136421014d90822236420508d90820636420118d90810a364200a8d90832146420c151908221c64205071908205c64201171908109c64200a70b0828192c209884b08181a2c202168b0816222c201988b0818132c20214cb0814232c20118cb0802a32c205850b0806542c205070b08045c2c200a71828409960a0c28582820e160a10169828306260a0438982802e260a1014d828206360a0428d82802a360a0c151828205c60a04271828029c0ca0226432806a10ca01384328085a0ca0198832802e20ca0214c32804630ca00a8c32806540ca01170328029c21a0846486820e121a04468868031a >>> ((i-320)*30)) &&& 0x3fffffff))))
  else
  (bif Nat.ble i 575 then
    (bif Nat.ble i 447 then
      ((0x61104271844029c0d10234434407110d10226434405190d101a8434404e10d102328344070a0d102168344031a0d10198834402e20d10222c344050b0d10214c34403130d10118c34402a30d101a3034404cc0d10195034402d40d101170344029c4190c445064211941908385064310a41904469064031a4190438906402e24190842d064111341900c4d06410a341900a8d06420cc4190435106402d441904271064029c09901c44264051909901384264070a09900c6826402e20990142c264031309900a8c26404cc09900b50264029c64211065908342164209885908421a642101699083222642058899083062 >>> ((i-384)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 511 then
        ((0x6810818da0404636810428da0402a36810d031a04260c6810c851a0416146810c151a04065468108871a04141c68108171a04045c68104271a04029c4c10e04530428194c109885304380a4c106069304085a4c10588930406624c10a02d30418134c10214d30414234c10118d30402a34c10983130416144c101951304141c4c101171304029c6111034584431116111026584421196110c28584420e161110329844310a61110169844111a61100c6984430626110438984402e26111022d844210b6111014d844111361100c4d84420636110428d84402a36110c23184420cc6110c15184410d461100b51844205c >>> ((i-448)*30)) &&& 0x3fffffff)
        else
        ((0x2d00214cb4003132d005a10b4014c42d001a30b4004cc2d001950b4002d42d001170b40029c4580d40516027014580cc0916017024580c429160070a45808c0d16015034580842d160050b4580444d160031345808b1116014c44580833116004cc4580435116002d445804271160029c29809c04a60170229801c28a6015032980142ca60031329805310a6004cc29800b50a60029c68111845a04381168111065a0428196810d085a04262168111829a04380a68110869a04181a68110169a04085a6810c889a0416226810c189a0406626811102da04280b6811084da0418136811014da0408536810888da041423 >>> ((i-512)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 639 then
      ((0x4c80e02932008ca4c801c2932028434c80620d32015034c80a02d320088b4c80142d32018134c80214d32003134c80991132016844c805311320260c4c801a3132004cc4c80585132006544c800b51320141c4c801171320029c65011305940350165009c0594042c26500cc09940170265010329940310a65001c29940428365008c0d94015036501022d940210b6500142d94040536500444d94003136500ca1194022c465005311940308c6500833194004cc6500c15194010d465000b51940205c65004271940029c2d00a304b4027012d006308b4017022d002328b40070a2d00620cb4015032d00222cb40050b >>> ((i-576)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 703 then
        ((0x68811305a2028c16880d405a20270168811909a20384268810b09a2018c26880cc09a20170268811829a20380a68810329a2008ca6880c429a20070a6881110da20284368810a0da20188368808c0da2015036881102da20280b6881022da20088b6880842da20050b6881084da2018136881014da2008536880444da2003136880d111a2026446880ca11a20168468808b11a2014c46880d031a20260c6880c231a20068c68808331a2004cc6880c851a2016146880c151a20065468804351a2002d468808871a20141c68808171a20045c68804271a20029c4c80e20532028c14c809c0532038424c8063093201702 >>> ((i-640)*30)) &&& 0x3fffffff)
        else
        ((0x68811a05a203881 >>> ((i-704)*30)) &&& 0x3fffffff)))))
private def tab0_ent (k : Nat) : Nat :=
  (bif Nat.ble k 176 then
  (bif Nat.ble k 87 then
    (bif Nat.ble k 43 then
      (bif Nat.ble k 21 then
        (bif Nat.ble k 10 then
          (bif Nat.ble k 4 then
            (bif Nat.ble k 1 then
              (bif Nat.ble k 0 then
                0
                else
                0x3f000000000000038000000e0000003000030000200fc00000000e0000fc000003f000038000e00e0000060007000e00c00303000080600c08100000000000000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 2 then
                0xfff000000000007e000001f800000f0000f00018003ff0000001f00003fc00000fc0007c001c01f80001e000f001c03c00c0f000601c0306080000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 3 then
                  0x180001006000c0080418060610210000000000000000000000000000000000
                  else
                  0xffffc00000001ff000007fc0000fc000fc00700000fff00000fc00003fc00003f0003e0038007f8001f000f003803c0300fc01c0380c1840000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 7 then
              (bif Nat.ble k 5 then
                0x7e000e01f003c07030781c18e188000000000000000000000000000000000
                else
                (bif Nat.ble k 6 then
                  0x380070300c0e0c42271900000000000000
                  else
                  0x3fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f03807030620000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 8 then
                0x1ffe1f80ff03f0f8e0783861c64000000000000000000000000000000000
                else
                (bif Nat.ble k 9 then
                  0x7ff8fcff3f1f3bdd8e680000000000000
                  else
                  0x7fffffffffffff))))
          else
          (bif Nat.ble k 15 then
            (bif Nat.ble k 12 then
              (bif Nat.ble k 11 then
                0x3ffc0fc003f00003f1c0e00fc703803cc303cc3034800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0x3f03f000fc0000e381c0038e0700330c0330c0a40000000000000000000000000000000000000000000000000000000000000000000000001e18019078c0f30c8680000000002600482c0b090a00000060041818420000)
              else
              (bif Nat.ble k 13 then
                0x300c00c0010820030303000c30c0421012400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 14 then
                  0xfc003f0000070380001c0e000c3000c301200000000000000000000000000000000000000000000000000000000000000000000000001e7806c07380cc361400000000019e0361384c6c50000001e030706310000
                  else
                  0xc0003c03c080618c000e0e3000c32018c81200000000000000000000000000000000000000000000000000000000000000000000000000000063300000000000004480)))
            else
            (bif Nat.ble k 18 then
              (bif Nat.ble k 16 then
                0x6060018c0088024033028000000000000000000000000000000004412140000000000000000000000000000000000000
                else
                (bif Nat.ble k 17 then
                  0xfc00000070000001c0000c0000c0100000000000000000000000000000000000000000000000000000000000000000000000000007e0380070030182000000000001f81c070303080000001f8e0e18c8000
                  else
                  0x30f000003f4c00730e0001cc3000d30034810000000000000000000000000000000000000000000000000000000000000000000000000000001cc80000000000003b40))
              else
              (bif Nat.ble k 19 then
                0x98001fd803c807903b00e840000000000000000000000000000000103c1c2000000000000000000000000000000000003f
                else
                (bif Nat.ble k 20 then
                  0x3f03807030620000000000000000000000001c6400000000000000000e680000000000000
                  else
                  0xc0f03f000231c00c1c1c0030c3008c6024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
        else
        (bif Nat.ble k 32 then
          (bif Nat.ble k 26 then
            (bif Nat.ble k 23 then
              (bif Nat.ble k 22 then
                0x679f80267037706d84cc15000000000000000000000000000000000b82c280000000000000000000000000000000000000
                else
                0x3ffc0fc7f8fcf9c000000000000000000000001e398000000000000000071900000000000000)
              else
              (bif Nat.ble k 24 then
                0xffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d200000001f9e61da0000000000000000000037986d0000000000000079868000000000
                else
                (bif Nat.ble k 25 then
                  0x30030c00c30c008241240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x330cc0cc0528a00000000000000000000009a6260aa50000000000000330c2900000000061982500000000001e67b019340866128000000073849406614000006624)))
            else
            (bif Nat.ble k 29 then
              (bif Nat.ble k 27 then
                0xc00c0033000c3041028120000000000000000000000000000000000000000000000000000000000000000000ccc1b60000000000001242a0000000000000000000000000000000000001244a00000000000000485000000
                else
                (bif Nat.ble k 28 then
                  0x1009000828000000000000000000000000909090028a28000000000000000000000000000000000000000000000000000042408a00000000000000000000000000000000000000000000000
                  else
                  0x3003000410000000000000000000000001818010800000000000000c304800000000000600800000000001984806ca000180400000000c436a0018200000191a))
              else
              (bif Nat.ble k 30 then
                0x3000030c00c3000e00904810000000000000000000000000000000000000000000000000000000000000000006033c0900000000000041b85000000000000000000000000000000000000283a100000000180001070800001
                else
                (bif Nat.ble k 31 then
                  0x48240c0a284000000000000000000000028020e0ca02184000000000000000000000000000000000000000001e6000000010832210000000000000c0000000000000000000000000000c8040
                  else
                  0xc010000000000000000000000000000000630090000000000000000000cc140000000000000000000000000000018200000a0000000000000003080080000000000000000))))
          else
          (bif Nat.ble k 37 then
            (bif Nat.ble k 34 then
              (bif Nat.ble k 33 then
                0xc30c0000030c301240024800000000000000000000000000000000000000000000000000000000000000000013002400000000000002c0500000000000000000000000000000000000000581400000000000000b0a000000
                else
                0x92001b62a01500000000000000000000000860c016218405000000000000000000000000000000000000000000e180000000405881400000000000010000000000000000000000000000730080)
              else
              (bif Nat.ble k 35 then
                0x3f00e000000000000000000000000000008c1c246000000000000000004c314800000000000000000000000000000e0c000024000000000000001c300100000000000000000
                else
                (bif Nat.ble k 36 then
                  0x30c30c30c00000092490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x6db6c001554000000000000000000000000516160014514000000000000000000000000000000000000000000000000000002b0054000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 40 then
              (bif Nat.ble k 38 then
                0x3ffc03f0000000000000000000000000000037380db000000000000000000b302a00000000000000000000000000000f07000005000000000000000e0c00200000000000000000
                else
                (bif Nat.ble k 39 then
                  0xffdbdbd8000003eb5a00000000000007eee000eaa8000000007b600d4000000007ef6000ed01f70001d800000003f600da07806c000001ec0687030
                  else
                  0x30d86d800000228a80000000000000000000000000000000000000009252500000000000000000228a00000000000000000000000000000000000000845000000000000000004500000000000))
              else
              (bif Nat.ble k 41 then
                0xa00a28028a28000000000000000000000000000002208a08a0000000000000000000000000000000000000000000000000000000000000000411400000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 42 then
                  0x24242400000014a500000000000000111000155400000000049002a000000000109000128008807e241c0000000900250043921800001201408c9
                  else
                  0x186070240000088614000000000000000000000000000000000000001450d0800000000000000fc8861000000000e0000000000000000000000000001110800000000580000a11080000018002))))))
      else
      (bif Nat.ble k 65 then
        (bif Nat.ble k 54 then
          (bif Nat.ble k 48 then
            (bif Nat.ble k 45 then
              (bif Nat.ble k 44 then
                0x28028084a021840000000000000000000000000130088221221000000000000000000000000db000000000000000000000000000048001500010442000000000001600000000a0000000000000000000000002002800100
                else
                0x10090000000000414000000000000000000004100000000014514000000000000000108000049000000000000000000000000000800004500000004800000000004000500000400000000000000000)
              else
              (bif Nat.ble k 46 then
                0xc0120900000020514000000000000000000000000000000000000000c00a0a0000000000000030205140000000010000000000000000000000000000240a000000000a00001440a00000020004
                else
                (bif Nat.ble k 47 then
                  0xa0008610218405000000000000000000000000006c2800814814000000000000000000000006240000000000000000000000000001b0004a000410280000000000028000000014000000000000000000000000c009000200
                  else
                  0x482460000000005148000000000000000000018600000000501248000000000000000630000212000000000000000000000000003000011200000009000000000018001200000800000000000000000)))
            else
            (bif Nat.ble k 51 then
              (bif Nat.ble k 49 then
                0x24800000000015000000000000000000000000000000000000000000228000000000000000000015000000000000000000000000000000000000000002a000000000000000002a000000000000
                else
                (bif Nat.ble k 50 then
                  0x2186100001451400000000000000000000000000380860500054000000000000000000000000900000000000000000000000000000e0000a000100a8000000000000400000000200000000000000000000000070014000400
                  else
                  0x9200db000000001502a00000000000000000023038000000012480a00000000000000260c000048400000000000000000000000001c0000428000000220000000000e0002800001000000000000000000))
              else
              (bif Nat.ble k 52 then
                0x14514514500000000000000000000000000000000005150540000000000000000000000000000000000000000000000000000000000000000000aa00000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 53 then
                  0x36db600000000002aa80000000000000000000dce00000000028a28000000000000000598000009200000000000000000000000001e00000a800000005000000000070000c000002000000000000000000
                  else
                  0x3fffffc0000fff00000000000000fff0003fc000000000ff01e00000000000fff007e007ffe03fc00000000ff00f83f81f8000001f8387c7))))
          else
          (bif Nat.ble k 59 then
            (bif Nat.ble k 56 then
              (bif Nat.ble k 55 then
                0x33cfc00000b70000000000000000000000000000000000000000000ab5800000015540000002d800002a0000000000000000000000000000000012c000025000012000016000140008
                else
                0x61b0db000000000000011454000000000000052cb0000000000000014a500000000000000000000000000114500049000000000025800000012800000002400000000000000000000002280120000800)
              else
              (bif Nat.ble k 57 then
                0x50051401451400000000082412400000000000000110450450000000242424000000000000000828280000111000000000000000000000000208a00010900000000880000000022800090000004000000000000000000
                else
                (bif Nat.ble k 58 then
                  0xcc3000000148000000000000000000000000000000000000000000154a00000002aa80000005200000540000000000000000000000000000000025000004a000024000028000280010
                  else
                  0x30c46240000000000000449280000000000000a51400000000000000294a0000000000000000000000000044920009200000000004a000000025000000004800000000000000000000008900240001000)))
            else
            (bif Nat.ble k 62 then
              (bif Nat.ble k 60 then
                0x1401404850124800000000410884800000000000000441121120000000484848000000000000002090900000222000000000000000000000000822400021200000001100000000089000120000008000000000000000000
                else
                (bif Nat.ble k 61 then
                  0x300000000020000000000000000000000000000000000000000000060000000000c00000000080000008000000000000000000000000000000000480000090000048000040000400020
                  else
                  0x1812090000000000000010a28000000000000060820000000000000018210000000000000000000000000010a2800224000000000090000000048000000009000000000000000000000021400880002000))
              else
              (bif Nat.ble k 63 then
                0x5000492012480a000000002024121000000000000014004284280000014011110000000000000020141400001044000000000000000000000002085000084400000002200000000214000440000010000000000000000000
                else
                (bif Nat.ble k 64 then
                  0x248000000000000000002a00000000000000009000000000000000002400000000000000000000000000002a00000500000000000100000000080000000010000000000000000000000054001400004000
                  else
                  0x12492000028a2800000000049002480000000000000490a000a80000004910028000000000000004500600000240800000000000000000000000815000020a000000008400000000540000a00000020000000000000000000)))))
        else
        (bif Nat.ble k 76 then
          (bif Nat.ble k 70 then
            (bif Nat.ble k 67 then
              (bif Nat.ble k 66 then
                0x28a28a28a0000000000000092490000000000000000a2a0a8000000000a2828000000000000000098600000004880000000000000000000000015400000540000000014000000003800003000000040000000000000000000
                else
                0x1e18019078c0f30c869e67b7f935e600482c0b090a73bc95e00418184266e5)
              else
              (bif Nat.ble k 68 then
                0xfff000000000007e000001f800000f0000f00018003ff0000001f00003fc00000fc0007c001c01f80001e000f001c03c00c0f000601c030608618009018c03304828661b1e914e600482c0b090a73bc95e00418184266e5
                else
                (bif Nat.ble k 69 then
                  0x7ff80fc1ff83fc7e3c7f9f9efdeffe07e3f8fcfcf7ffffffe071f1e737fff
                  else
                  0x30c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e180000000000000000000000000003d407e3a0e8fcf6337ffd40714147344bf)))
            else
            (bif Nat.ble k 73 then
              (bif Nat.ble k 71 then
                0xffffc00000001ff000007fc0000fc000fc00700000fff00000fc00003fc00003f0003e0038007f8001f000f003803c0300fc01c0380c18401f801c00f803c0e0c0783861c647e00e0f83c1c33dd8e6fe071f1e737fff
                else
                (bif Nat.ble k 72 then
                  0x30c30000000000024800000db000003f0002a000380c30000000090000c30000030c00024000900dd00007e006c00d80fc03c2a000e0500a0e187e000e01f003c07030781c18e1885400e0a0281c32110e6d40714147344bf
                  else
                  0x1ffe1f80ff03f0f8e0783861c647ff8fcff3f1f3bdd8e6ffffffffffffff))
              else
              (bif Nat.ble k 74 then
                0x3cf3cf3cf00000036db6000ffffc003ffc03ffc03f0f3f0fc0000dce00f3e3e003cf3c037380db0ffff807ff07ff0ff8ffc3f3ffc0fc7f8fcf9c00000000000000000000000000007ff8fcff3f1f3bdd8e6ffffffffffffff
                else
                (bif Nat.ble k 75 then
                  0x28a28a28a00000036db600092490002aa803ffc03f0a2a0a80000dce00a28280028a28037380db098600059804880920b302a3ffc0fc7f8fcf9d54001e05400a80f071405051e39800000000000000000007fffffffffffff
                  else
                  0x3cf3cf3cf00000036db6000ffffc003ffc03ffc03f0f3f0fc0000dce00f3e3e003cf3c037380db0ffff807ff07ff0ff8ffc3f3ffc0fc7f8fcf9c01ffe1f80ff03f0f8e0783861c64000000000000000000000000000000000))))
          else
          (bif Nat.ble k 81 then
            (bif Nat.ble k 78 then
              (bif Nat.ble k 77 then
                0x28a28a28a00000036db600092490002aa803ffc03f0a2a0a80000dce00a28280028a28037380db098600059804880920b302a3ffc0fc7f8fcf9d54001e05400a80f071405051e3987ff8fcff3f1f3bdd8e680000000000000
                else
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 79 then
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000
                else
                (bif Nat.ble k 80 then
                  0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000
                  else
                  0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)))
            else
            (bif Nat.ble k 84 then
              (bif Nat.ble k 82 then
                0xffccf30f30fad34ffdbdbdbffffffeb5affff65858754a7eeefffeaabffcc30d27b6ffd5e0000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 83 then
                  0x3f03f000fc0000e381c0038e0700330c0330c0a400cc3303300a51400d8d8d803cf3c294a0db165858154a0eee1ff2aa8fccc30521b63f54fe18019078c0f30c8680000000002600482c0b090a00000060041818420000
                  else
                  0xff3fc3fc0f79e00fcfcfc03cf3c3def0db1ffe7e1fef0fff1ff3ffcfcff3c7b1ff3f7ee000000000000000001e67b7f935c000000000000073bc95800000000066e5))
              else
              (bif Nat.ble k 85 then
                0xc30c30030c000049209001b6c3600ff3c0aa281ec0000000000000000000000000000000000001d74741fef0ccc1b63ffcfcaa287b1242a7efe18019078c0f30c869e67b7f935c000000000000000000000000000000000
                else
                (bif Nat.ble k 86 then
                  0xfc003f0000070380001c0e000c3000c3012000003c03c0018600001c1c00030c0063009001e1e0063007701b00cc140f3c1b03f0f1e61e7806c07380cc361422090a914d9e0361384c6c5108c959e030706312265
                  else
                  0xc30c30030c000049209001b6c3600ff3c0aa281ecc0003c03c080618c000e0e3000c32018c8121d14141e630c441923cccd4aa287b1242a7ee618009018c0330482822090a914c000000000000063300000000000004480)))))))
    else
    (bif Nat.ble k 131 then
      (bif Nat.ble k 109 then
        (bif Nat.ble k 98 then
          (bif Nat.ble k 92 then
            (bif Nat.ble k 89 then
              (bif Nat.ble k 88 then
                0x3f03f001c700001c1c00030c0063009001f9f8073807701b00cc140fff1f83f0f1e60000000000000000003b8d8afdec00000000000001ccfff80000000003b7f
                else
                0x30c30f3cf3cf3c0249b6db0db7fffe3ffff2afff3fe000000000000000000000000000000000000dd1f9ffe73ec77d9bfccfd6afffffd3fafffe7ff80fc1ff83fc7e3c3b8d8afdefd407e3a0e8fcf0007ffd407141473003f)
              else
              (bif Nat.ble k 90 then
                0xa28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c036000000000000000000000000fff1f83f0f1e655500fc14a02a87e3c000000fdefd407e3a0e8fcf6337ff80000000000000
                else
                (bif Nat.ble k 91 then
                  0x30c30f3cf3cf3c0249b6db0db7fffe3ffff2afff3fe30f000003f4c00730e0001cc3000d3003481451f80267024704984cc152afc0fc538acf9c01f801c00f803c0e0c00000000005400e0a0281c31cc80054071414733b40
                  else
                  0xa28a28a280001b6db0004924800aaa00fff07e0000a80a8000e38000282800028a0039c03698001fd803c807903b00e840fc01c0380c18455500fc14a02a87e3d03c1c2e1885400e0a0281c32110000000000000003f)))
            else
            (bif Nat.ble k 95 then
              (bif Nat.ble k 93 then
                0x3cf3cf3cf3ffffff6db6fffffffffffffffffffffff000000000000000000000000000000000000679f80267037706d84cc153ffc0fc7f8fcf9c01ffe1f80ff03f0f8e00000000007ff8fcff3f1f38000007fffffffff8000
                else
                (bif Nat.ble k 94 then
                  0x28a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb700000000000000000000003ffc0fc7f8fcf9d55fffffd4ffabffffe000001e3987ff8fcff3f1f3bdd8007fffffffffffc0
                  else
                  0x3fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c0000000000000001ffe1f80ff03f0f8e07838600007ff8fcff3f1f3bdd8007fffffffffffff))
              else
              (bif Nat.ble k 96 then
                0x3fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0c003f038070306201ffe1f80ff03f0f8e0783861c647ff8fcff3f1f3bdd8e6ffffffffffffff
                else
                (bif Nat.ble k 97 then
                  0x3cf3cf3cf3ffffff6db6fffffffffffffffffffffff0c0f03f000231c00c1c1c0030c3008c6024800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x28a28a28a3ffffff6db6fff92493ffeaabfffffffffa2a0a80fffdce3fa28283fe8a28ff739fdb7679f80267037706d84cc1500000000000000155fffffd4ffabffffeb82c280000000000000000000000000000000000000))))
          else
          (bif Nat.ble k 103 then
            (bif Nat.ble k 100 then
              (bif Nat.ble k 99 then
                0x3fffffc0000fff00003ffc003fc003fc0f0000000fff0003f000003fc0000fc001f00700007f800f800f007003c0fffc0fc7f8fcf9c01ffe1f80ff03f0f8e078387e3987ff8fcff3f1f3bddf1900000000000000
                else
                0x3ffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 101 then
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000001fffffffffffffffffe0000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 102 then
                  0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000001fffffffffffffffffffffffe0003ffffffffffffffff80000000000000000
                  else
                  0xf00f3c03cf3c061b0db038fc7fc33cfc33cfcb7ffccf30f30fad34000000000000000000000f65858754a0000000000003cc30d200000001f9e61da0000000000000000000037986d0000000000000079868000000000)))
            else
            (bif Nat.ble k 106 then
              (bif Nat.ble k 104 then
                0xf00f3c03cf3c061b0db038fc7fc33cfc33cfcb7000000000000000ffdbdbdbffffffeb5afff00000000007eeefffeaabfc0000007b6ffd5e00000007ef6fffed7e0000000000000003f6ffdaf80000000001edfeb8000
                else
                (bif Nat.ble k 105 then
                  0x30d86d833cfc228a8b7ffccf30f30fad34ffdbdbdbffffffeb5afff0000000000000000000000000000000000001f9e61da7ef6fffed7e0000000000000000000000000000000000000000000
                  else
                  0xc00030c00010090000c06c0041400c3c1300330cc0cc0528a00484848014514294a0db09a6260aa502220492aa8fc330c290921554e061982502120452517e67b01934086612812054a5f3849406614242a9e624))
              else
              (bif Nat.ble k 107 then
                0xc00c0033000c304102812030c8648334d4228a8b7fccc330330ea514fc48484bf14517a94aedb00000000000ccc1b60000000000001242a001f9e61da7ad2f75ed7e0000000000000001244a00000000000000485000000
                else
                (bif Nat.ble k 108 then
                  0xc00030c00010090000c06c0041400c3c13000000000000000006c6c6c0145143def0db000000000003330493ffcfc0000000db157ee0000000031b045379600007e001c0000001b056f580380180000362bd80c1
                  else
                  0x1b6cf66cff7d4aaebdfffcff3fc3fcef79efc6c6c6ff14517bdefedb1d74741fef00000003ffcfcaa287b000007efffff9ff7bdbf75ffffe67b7f935d95437800006f5f3b8001543c0003de6c0)))))
        else
        (bif Nat.ble k 120 then
          (bif Nat.ble k 114 then
            (bif Nat.ble k 111 then
              (bif Nat.ble k 110 then
                0xa00028a00006036000000000000000c3c1300aa2a82a80f79e000000000000003def0db1d74741fef0ccc1b63ffcfc00000000000000145506f00000003797e67b7e0001954379244a6f5f3b80000000000000000
                else
                0x3000030c00c3000e00904811b24d260f5550aaeb1fe3cff03c03c6f186146c0000514001bc006c01d14141e636033c093c00c0aa287b41b856087fff8ff0b581547e3c220900914195437a83a16c51080019543d070b12201)
              else
              (bif Nat.ble k 112 then
                0xa00028a000060360048240c0a28400c301200aa2a82a80f79e28020e0ca021843d8c0d21d14141e630c441923c00c0000000000001e6145506f10832213615a26960000d954379244a6c573b000000000000c8040
                else
                (bif Nat.ble k 113 then
                  0xdb36db63f5552afff3fe3cff03f03f6f1c7146c0000514001bc006c0dd1f9ffe738000000fc03c2afffff80000e187fffeff8b581547e3c3b8d80fde3d5fffc0000fcf1cc7fe55ffe000733b3e
                  else
                  0xa28a28a28fc01b6db700000000000000fff07e28aaabfabf6ffff00000000000001bf9c6f6dd1f9ffe73ec77d9bfc03c00fff1f83f0f0005557eff80000007e3dbbede0fde3d5ffffa7ebfcf7ff7ff81f8e0e1803b3f)))
            else
            (bif Nat.ble k 117 then
              (bif Nat.ble k 115 then
                0xfc00000070000001c0000c0000000000003f03f001c700001c1c00030c0000000001f9f8073807701b0000000fff1f83f0f1e60007e03800700300003b8d80fdec01f81c07030001cc7ff81f8e0e18cbb7f
                else
                (bif Nat.ble k 116 then
                  0xfc00000070000001c0000c0000c01000003f03f001c700001c1c00030c0063009001f9f8073807701b00cc140fff1f83f0f1e60007e03800700301823b8d8afdec01f81c07030309ccfff81f8e0e18cbb7f
                  else
                  0xc30c0000030c30124002484936c00155402afc03f00c0f03f000231c0000000000000000000000451f8026701300240000002afc0fc2c05000001ffe1f80000000000000000000055f8fc581400000000055ffeb0a000000))
              else
              (bif Nat.ble k 118 then
                0xa28a28a28fc01b6db792001b62a01500fc007028aaabfabf6ffff860c016218405133804b0451f80267024704980000000fc01c0380ce185557effc0588147030b82c00e19055f8fca72b0003dc00001f8e0e1f33b80
                else
                (bif Nat.ble k 119 then
                  0xfc00000070000001c0000c003f00e000003f03f001c700001c1c00030c8c1c246001f9f8073807701b4c31480fc01c0380c1840007e0380070030e0c3b8da4e18801f81c07031c31cd71901f8e0e18cbb7f
                  else
                  0x6db6c00155403ffc03f00c0f03f000231c0000000000000000000000679f8026700000000000003ffc0fc0000000001ffe1f8000000000000000000007ff8fc00000000000007fffe000000000))))
          else
          (bif Nat.ble k 125 then
            (bif Nat.ble k 122 then
              (bif Nat.ble k 121 then
                0x28a28a28a3ffffff6db6fff0000000000003ffc03f0aeafabfffffffff000000000000037380db0679f80267037706d8000003ffc0fc7f8fc00155fffff8000000f070b82c01e3807ff8fcff3f0003dc0007fffffff807f00
                else
                0x3fffffc0000fff00003ffc003fc00000000c0f03ffff231ff0c1c1ffc30c3fc0000000679fffa67fb77f6df000003ffc0fc7f8fcf9c01ffe1f80ff03f0000bfaf81e3987ff8fcff3f0003dc7197fffffffffffff)
              else
              (bif Nat.ble k 123 then
                0x3fffffc0000fff00003ffc003fc003fc0f0c0f03ffff231ff0c1c1ffc30c3fc8c7f24f679fffa67fb77f6df4cfd5ffffffffffffffe01ffe1f80ff03f0f8ebfafaffffc7ff8fcff3f1f3bddfffffffffffffffff
                else
                (bif Nat.ble k 124 then
                  0x28a28a28a3ffffff6db6fff6db6c001554000000000aeafabfffffffff516160014514000000000000000000000000000000000000000000000155fffffab0054000000000000000000000000000000000000000000000000
                  else
                  0x3fffffc0000fff00003ffc003ffffc03f00c0f03ffff231ff0c1c1ffc30c3ff7380db0679fffa67fb77f6dfb302a00000000000000001ffe1f80ff03ff070bfafd000007ff8fcff3fe0c3de00000000000000000)))
            else
            (bif Nat.ble k 128 then
              (bif Nat.ble k 126 then
                0x3ffffffffffffffffffffff00000000000000000000fffffffffffffff0000000000000000000000000000000000000000000000000000000001fffffff800000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 127 then
                  0x3ffffffffffffffffffffffffffffffffffc0000000ffffffffffffffffffffffffffffc0000000fffffffffffffffff00000000000000000001ffffffffffffff0001ffff800003ffffffffff0007fc00000000000000000
                  else
                  0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000ffffffffff8000000000003ffffff80000001fffffff800000000000000000003fffffc00000000000007fffe000000000))
              else
              (bif Nat.ble k 129 then
                0x500514014514061b0db0082412433cfc11454b70011045045052cbffdbdbd8000003eb5a0000082828ab5feee000eaa80011452dfb600d400208a25fef6000ed01f70001d80002292ff600da07806c002297ec0687030
                else
                (bif Nat.ble k 130 then
                  0x3ffc5fc517f14517f7dbedb030d86d800000228a800ffddf75f75fffff00000000000000000000009252500000000000000000228a0000000001fbeebff800000000000000000000845000000000000000004500000000000
                  else
                  0x500514014514061b0db0082412433cfc11454b70011045045052cb00000003fffffc0000fff0082828ab58000fff0003fc11452d800ff01e0208a258000fff007e007f8003e002292c00ff00f83c01e0229601f838706))))))
      else
      (bif Nat.ble k 153 then
        (bif Nat.ble k 142 then
          (bif Nat.ble k 136 then
            (bif Nat.ble k 133 then
              (bif Nat.ble k 132 then
                0x3ffc5fc517f14517f7dbedb0000000033cfc00000b7ffddf75f75fffffffdbdbdbffffffeb5afff0000000ab5feeefff00000000002dfb6ff001fbeebfffef6fffed7ff77f81dbe000012ff6ff0007bc00000017edf807700
                else
                0x61b0db030d86d833cfc00000000000000000052cbffdbdbdbfffffc00000000925250ab5feeefff000000000000000000000000025fef6fff0001f77f80000084512ff6ff0007bc00000000000000000)
              else
              (bif Nat.ble k 134 then
                0x3f14514500514003b6d86c018607024330c088614a4fc55154154ef79efc48484bf00003a94ae001450d08aa57222e000000fc886129692c000febaa9ff7ad2f30ed69f77b01db4111092ad2b0005fb800a11095a5801f602
                else
                (bif Nat.ble k 135 then
                  0x28028084a02184061a0d2030c8648330c0000001300882212210528aff4b4b4bfc30c000000db0925250aa57eeefb60000000000048001500010442257ad2f300017f77b0000a084512bf6fa0007b800000002002800100
                  else
                  0x3f14514500514003b6d86c000000000ff3c000001ecfc55154154ef79efc6c6c6ff00003bdefe000000001fef7333e003ffc0000007b6dbc07e1ebaa9ff7bdbf30ffe9fffb7fff5c00037adbb06f07fbb618003db783c7ed9)))
            else
            (bif Nat.ble k 139 then
              (bif Nat.ble k 137 then
                0x36de6f61b6cf66cff3c000c3c0000000000000f79eff6f6f6ffc30c03def0001d75f59fef7ffffb63ffcfc00c3000db007ee000006f7bdbf303781fffb7e6c1d955b7bfffa6f5ffbb6b801803603d98db
                else
                (bif Nat.ble k 138 then
                  0xc00030c00000000000c06c0000000c3c13000000300300000006c6c6c0000003def0db000181800003330003ffcfc00c3048db157ee0000600031b000379619807e6cbc0018001b006f58c3b6b80182362bd99db
                  else
                  0xc00030c00010090000c06c0041400c3c13000000300300041006c6c6c0145143def0db000181801083330493ffcfc00c3048db157ee0000600831b04537961984fe6cbc0018041b056f58c7b6b80182362bd99db))
              else
              (bif Nat.ble k 140 then
                0x514500000000001b600000c0120900f0002051418014550000006f000146c0000000001bc00000c00a0a1e0013000003c03020514602c0006102aa80fc0b580007e003b8000fc0240a36058006ca1c037440a30b0032381c
                else
                (bif Nat.ble k 141 then
                  0xa0008610218405036964b01b24d260f000000c306c28008148140f618d76d61630c00003d8c6241d15959e007f77d803c00c000c31b0db4a608410286c6b58c003629bbe0606d51955b63ffe86c57f336b8018c369311a9b
                  else
                  0xc00030c00482460000c06c0514800c3012000000300300186006c6c6c5012483d8c0d2000181806303332123f30e800c3048db157ee0000603031b11236141989746cbc0018181b126c50cb36b80182362bd99db))))
          else
          (bif Nat.ble k 147 then
            (bif Nat.ble k 144 then
              (bif Nat.ble k 143 then
                0x514500000000001b60000000000003f0000000038014550000006f000146c0000000001bc000000000007e001300000fc00000000e02c000e002aa80fc0b580007e003b8000fc000007e05800fc01c07e000070b00703838
                else
                0x1b7b6db0db36db63f00000fff00000000000006fe38d76d61630c0001bf9c000dd1f9ffe007f77d80fc03c00fff002ff00e1800000fc6b58c007e01bbe060fc13d5ffe3ffe8fcf7f37ff81f80be07338bf)
              else
              (bif Nat.ble k 145 then
                0xc30c30c3fc00000000036db7c000000fff07e000003f03f00000146d7d7c000001bf9c6f6001f9f80001377000ff33e80fff1faff5fffe0007e000b5f0007e3c3b8074fdfc01f8005f00fcf1c37ff81f8ebebffbbff
                else
                (bif Nat.ble k 146 then
                  0xc30c30c3fc004924f0036db7c0555c0fffc7f000003f03f001c7146d7d7c51575dbfff6ff001f9f8073937725bfffffc0fff1faff5fffe0007e038b5f1577fbe3b8dfefdfc01f81c5f17fff9cffff81f8ebebffbbff
                  else
                  0x218610000145140125b60004936c000000000fc038086050005404ce00516160000000013380900451f80000037700000000000fc0e02f8a000100a80e02b000007040b80000e20055f800ff000003c000001ff0bf4003c00)))
            else
            (bif Nat.ble k 150 then
              (bif Nat.ble k 148 then
                0xc30c30c3fc9200db00036db7d502a00fc0070000003f03f23038146d7d7d2480a133804b0001f9fa60c1377484b302a00fc01c2f85cf9c0007e1c0b5f42870303ba250e19801f8e05f28e0c1d271901f8ebebffbbff
                else
                (bif Nat.ble k 149 then
                  0x36db60006db6c00000003ffc00000000000000dce00516160000000037380000679f8000003770000000003ffc0007f80000000001e02b00000f000b80001e0007ff800ff000003c00007ff81fe0007800
                  else
                  0x30c30c30ffffffc00000006db6fffc00003ffc03f00c0f03ffff000005d7d7ffc0000037380db0679fff8000377f000b302a3ffc0fc7f8fcf9c01ffe002bff000f070bf8051e3987ff800ff00e0c3c27197fffffffffffff))
              else
              (bif Nat.ble k 151 then
                0x30c30c30ffffffc9249fff6db6fffd557fffffffff0c0f03ffff231ff5d7d7ffd75d7fffffffff679fffa67fb77f6dffffffffffffffffffffe01ffe1fabff57ffffebfaffffffc7ff8fcff3ffffbdffffffffffffffffff
                else
                (bif Nat.ble k 152 then
                  0x30c30c30fffffff6db60006db6fffeaa80000000000c0f03ffffdce005d7d7ffe8a28000000000679fffd980377f9200000000000000000000001fffe02bffa800000bfd00000007fff00ffc00003e000000000000000000
                  else
                  0x3ffffffffffffffc0000000fffffffc000000000000ffffffffff00000fffffffc0000000000000ffffff80007fff00000000000000000000001ffffe007fff0000001ff80000003fff803ff000007c000000000000000000)))))
        else
        (bif Nat.ble k 164 then
          (bif Nat.ble k 158 then
            (bif Nat.ble k 155 then
              (bif Nat.ble k 154 then
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000003ffff000ffffffffffffff000fffc03fffffffff00fe1fffffffffff000ff81ff8001fc03ffffffff00ff07c07e07fffffe07c7838
                else
                0x3fffffffffffffffffffffffffffffc00003ffffc00ffffffffffffffffffffffc000003ffff000ffffff80007fff000000003ffff007ff00001fffffffffff000ff81ff8001fc03fff803ff000007c00007ff81fe0007800)
              else
              (bif Nat.ble k 156 then
                0x3ffc0fc003f00003f1c0e00fc70380033cffcc300b7ffccf30f30fad34ffdbdbd8000003eb5a000f658580ab5feee000155403cc302dfb6002a1f9e61da7ef6000ed01f70001d80379812ff60025078012079817ec0147008
                else
                (bif Nat.ble k 157 then
                  0x3fff0ff0c3fc30c0061b0dbff7dbed8000001145400ffccf30f30052cbffdbdbd800000014a5000ff7d7d00007eee00000000011450004900001f9e6025fef60001281f700002403fdd003f60000078000002280120000800
                  else
                  0x3ffc0fc003f00003f1c0e00fc70380000003cc30000ffccf30f30fad34ffdbdbdbffffffeb5affff6585800007eeefff0003ffcc30007b6ff01ff9e61da7ef6fffed7ff77fffdbff798003f6ff00ffbf81ff9801edf83f7c7)))
            else
            (bif Nat.ble k 161 then
              (bif Nat.ble k 159 then
                0x3fff0ff0c3fc30c00000000ff7dbed833cfc00000b7ffccf30f3000000ffdbdbdbfffffc0000fffff7d7d0ab5feeefff1557fc00002d800ff2bff9e60007ef6fff007ff77ffe03fffdd12ff6ff25ffbf93f8001601f9787cf
                else
                (bif Nat.ble k 160 then
                  0x61b0db0000000033cfc11454b70000000000052cb00000003fffffc14a5fff0000000ab58000fff1557fc11452d849ff2be00000258000fff12fe007ffe27fc00012c00ff25f83f93f8229613f978fcf
                  else
                  0x500514014514061b0db0082412433cfc11454b70011045045052cb00242427fffffc14a5fff0082828ab58111fff1557fc11452d849ff2be0208a258109fff12fe08fffe27fc02292c09ff25f87f93f8229613f978fcf))
              else
              (bif Nat.ble k 162 then
                0x3f000000000000038000000e0000000cc3030000148fc00000000e0000fc000003f000038000e00e00000154a7000e002aab03000052600c0551e18019078c0f30c869e67b7f935e600252c0b04aa73ba55e00298182a66d5
                else
                (bif Nat.ble k 163 then
                  0x3fc30c30030c000030c4624fb6c3600330c044928a4ff00c00c000a514ff030303fc30c0294af24fd74740aa57cccfb61557fc449229092ea2bfe18004a78c0f302569e67b7e4b5ff5412be4fa25ff3b93f8891425d1796cf
                  else
                  0x14014048501248061a0d204108848338e811454b700441121120528a0048484bfebae814a5fff0209090aa50222fb61557fc11452d849ff2be08224250212fba12fe117b7e27fc08912812fa25f8bb93f8229613f978fcf))))
          else
          (bif Nat.ble k 170 then
            (bif Nat.ble k 167 then
              (bif Nat.ble k 165 then
                0x3f000000000000038000000e0000000000030000000fc00000000e0000fc000003f000038000e00e0000000007000e00000303000000600c0011e18019078c0f30c869e67b7f935e600002c0b000a73b815e00018180266c5
                else
                (bif Nat.ble k 166 then
                  0x3fc30c30030c00000000000fb6c3600ff3c000001ecff00c00c0000000ff030303fc30c00000f24fd74741fef7cccfb63ffffc00007b000ea7ffe18000078c0f300069e67b7e035ff5437be4fa6fff3bb7f8003c01d3f86df
                  else
                  0x36de6f600000000ffbe855d7dff00000000000f79e00000003febae83deffff0000001fef0000fb63ffffc55d77f8dbff7fe000006f0000fba37fe007b7e6ffc00037800fa6ff83bb7f8abbe37fbf9fdf))
              else
              (bif Nat.ble k 168 then
                0x1451455c51575c36df6ff0492c96cffffc55d7dff00551571570f7df006c6c6ffffffc3deffff028b8b9fff8333fff3ffffc55d77f8dbff7fe0a2ae6f831bfff37fe19fffe6ffc0abb7c1bff6ff8ffb7f8abbe37fbf9fdf
                else
                (bif Nat.ble k 169 then
                  0x30c30000000000018120900db000000f00010a28180c30000000060820c30000030c00018210900dd00001e006c00d803c03c10a2860224a061980000906000c0048418060609213d40363a0e86cf63337fa143089433249f
                  else
                  0x5000492012480a036964b020241210faaa055d71fe14004284280f61814011113aea8a03d8cff62014141f8c1044da43f33e855d77f8dbff7fe208506c0844ea8367c2272746ffc21436044e86cf13337f8abbe37fbf9fdf)))
            else
            (bif Nat.ble k 173 then
              (bif Nat.ble k 171 then
                0x30c30000000000000000000db000003f00000000380c30000000000000c30000030c00000000900dd00007e006c00d80fc03c00000e0000a0e1980000006000c0000418060600213d407e3a0e8fcf6337ff800700147304bf
                else
                (bif Nat.ble k 172 then
                  0x1b7b6db000000003faaa15fff3fe00000000006fe3800000003aea8a1bf9cff60000007f8c0000da4ff33e95fffffaffffffe00000fc0000ea87e7c007274fffc0007e000e8fcf0337ffabffebffffbfff
                  else
                  0x51455d75d75d7fdb7fffff24b6db7fffffd5ffffff145557f57f6ffff146d7d7ffffffdbffffff229f9fffff9377ffffffffd5fffffaffffffe2aafeff8b5ffff7ffe3bfffefffc2bfffc5ffffff9fffffabffebffffbfff))
              else
              (bif Nat.ble k 174 then
                0x12492000028a280125b600049002482aa8015fc03f0490a000a804ce00491002828a28013380db045006059802408920b302a15fc0fc2f8fcf9c81500e020a0a807070845050e398540700a0c0e0c2227192bffebffffbfff
                else
                (bif Nat.ble k 175 then
                  0x36db600000000002aa803ffc03f00000000000dce00000000028a28037380db000000059800000920b302a3ffc0fc7f8fcf9c00001e00000a80f070005051e39800070000c0e0c0227197fffffffffffff
                  else
                  0x175d75d75ffffffffffffff6db6ffffffffffffffff5d5f57fffffffff5d7d7ffffffffffffffff679fffffffb77fffffffffffffffffffffffeabfffffabffffffffebffffffffc7ffffcfffffffbfffffffffffffffffff))))))))
  else 0)
private def tab0_idx (j : Nat) : Nat :=
  (bif Nat.ble j 191 then
  (bif Nat.ble j 63 then
    ((0x201f1e1d00001c1b1a0000001918001716150000141312110000100f0e0000000d0c000000000b000a0908070000060504000000030200000000010000000000 >>> (j*8)) &&& 0xff)
    else
    (bif Nat.ble j 127 then
      ((0x420000000041400000003f3e3d00003c3b3a0000393837360035340000003332310000302f2e00002d2c2b2a00002928270026252400002322210000 >>> ((j-64)*8)) &&& 0xff)
      else
      ((0x52000000000b000000000051504f4e00000a4d4c0700004b4a4900000648470000004645000000034400000000430000000001000000000000000000000000 >>> ((j-128)*8)) &&& 0xff)))
  else
  (bif Nat.ble j 319 then
    (bif Nat.ble j 255 then
      ((0x6c00001c6b6a00000069680000001967000000006451666564006063626100605f5e5d0000145c5b1100005a5958000010575600000055540000000d53000000 >>> ((j-192)*8)) &&& 0xff)
      else
      ((0x8b8e8d8c008b8a898800002d87862a000085848300002982810000007e80517f7e00007b7d7c24007b7a797800747776750074737271000020706f1d00006e6d >>> ((j-256)*8)) &&& 0xff))
    else
    (bif Nat.ble j 383 then
      ((0xae400000adacab0000a8aaa93d00a8a7a6a500a1a4a3a200a1a09f9e0000399d9c360000999b9a51990000009798340000979695000092949331009291908f00 >>> ((j-320)*8)) &&& 0xff)
      else
      ((0x5100000000b042000000b0af000000ad >>> ((j-384)*8)) &&& 0xff))))
def tab0 : GraphTable := ⟨706,tab0_ver,tab0_ent,tab0_idx,bitsTableFn⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows0 : tab0.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks0 : tab0.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound0 : tab0.Sound := ⟨rows0,masks0⟩
def cs0_3 : List (List Nat) := [[638,386,236],[638,608,236],[638,608,523],[632,380,235],[632,602,235],[632,602,513],[629,599,233],[629,599,512],[623,593,501],[620,590,500],[608,491,236],[602,486,235],[581,223,130],[581,386,223],[581,386,236],[581,491,130],[581,491,236],[581,491,386],[577,486,380],[571,480,372],[554,218,165],[554,218,204],[554,341,204],[554,341,218],[554,483,455],[548,477,447],[543,186,107],[543,346,186],[543,417,107],[543,417,346],[541,342,206],[541,412,206],[541,412,342],[540,113,76],[540,113,104],[540,341,204],[540,357,204],[540,357,341],[538,407,338],[537,352,337],[491,386,236],[486,380,235],[417,346,207],[412,342,206],[399,331,193],[396,328,192],[364,223,130],[357,341,204],[341,218,204],[321,186,107],[307,177,97],[292,218,165],[292,218,204],[281,147,77],[279,113,76],[279,113,104],[279,182,165],[279,268,76],[279,268,113],[279,268,165],[279,268,182],[268,113,76],[268,182,165],[258,174,156],[254,147,77],[252,87,76],[247,140,72],[246,80,71]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all0_3 : tab0.allCliques 3 = cs0_3 := by decide +kernel
def perm0 : List Nat := [83,531,4115,139,1035,8203,643,4227,1091,8259,5123,8707,90,538,4122,202,1546,12298,706,4290,1602,12354,5634,12802,153,1049,8217,209,1553,12305,1217,8385,1665,12417,9729,13313,664,4248,1112,8280,5144,8728,720,4304,1616,12368,5648,12816,1224,8392,1672,12424,9736,13320,5312,8896,5760,12928,9792,13376]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration0 : (List.range tab0.n).map tab0.get = enumerate perm5 perm0 := by decide +kernel
def tbl0 : Lists := ⟨cs0_3,[]⟩
def c0_0 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r0_0 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_0 : expanded tab0 tbl0 c0_0 = r0_0 := by decide +kernel
def c0_1 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r0_1 : List Nat := List.map unfoldDeck [0xdebdeade9de8de7de6]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_1 : expanded tab0 tbl0 c0_1 = r0_1 := by decide +kernel
def c0_2 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r0_2 : List Nat := List.map unfoldDeck [0xdfcdfbdfadf9df8df7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_2 : expanded tab0 tbl0 c0_2 = r0_2 := by decide +kernel
def c0_3 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r0_3 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_3 : expanded tab0 tbl0 c0_3 = r0_3 := by decide +kernel
def c0_4 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r0_4 : List Nat := List.map unfoldDeck [0x90d90c90b90a909908]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_4 : expanded tab0 tbl0 c0_4 = r0_4 := by decide +kernel
def c0_5 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r0_5 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_5 : expanded tab0 tbl0 c0_5 = r0_5 := by decide +kernel
def c0_6 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r0_6 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_6 : expanded tab0 tbl0 c0_6 = r0_6 := by decide +kernel
def c0_7 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r0_7 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_7 : expanded tab0 tbl0 c0_7 = r0_7 := by decide +kernel
def c0_8 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r0_8 : List Nat := List.map unfoldDeck [0x926925924927923921,0x926925924927922921,0x926925924923922921,0x926925924927923922]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_8 : expanded tab0 tbl0 c0_8 = r0_8 := by decide +kernel
def c0_9 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r0_9 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_9 : expanded tab0 tbl0 c0_9 = r0_9 := by decide +kernel
def c0_14 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r0_14 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_14 : expanded tab0 tbl0 c0_14 = r0_14 := by decide +kernel
def c0_15 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r0_15 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_15 : expanded tab0 tbl0 c0_15 = r0_15 := by decide +kernel
def c0_16 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r0_16 : List Nat := List.map unfoldDeck [0xe0de0ce0be0ae09e08,0xe0de0ce0be10e0fe0e]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_16 : expanded tab0 tbl0 c0_16 = r0_16 := by decide +kernel
def c0_17 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r0_17 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_17 : expanded tab0 tbl0 c0_17 = r0_17 := by decide +kernel
def c0_18 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r0_18 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_18 : expanded tab0 tbl0 c0_18 = r0_18 := by decide +kernel
def c0_19 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r0_19 : List Nat := List.map unfoldDeck [0xe17e16e15e14923921]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_19 : expanded tab0 tbl0 c0_19 = r0_19 := by decide +kernel
def c0_26 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r0_26 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_26 : expanded tab0 tbl0 c0_26 = r0_26 := by decide +kernel
def c0_27 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r0_27 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_27 : expanded tab0 tbl0 c0_27 = r0_27 := by decide +kernel
def c0_28 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r0_28 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_28 : expanded tab0 tbl0 c0_28 = r0_28 := by decide +kernel
def c0_35 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r0_35 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_35 : expanded tab0 tbl0 c0_35 = r0_35 := by decide +kernel
def c0_40 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r0_40 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_40 : expanded tab0 tbl0 c0_40 = r0_40 := by decide +kernel
def c0_41 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r0_41 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_41 : expanded tab0 tbl0 c0_41 = r0_41 := by decide +kernel
def c0_42 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r0_42 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_42 : expanded tab0 tbl0 c0_42 = r0_42 := by decide +kernel
def c0_43 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r0_43 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_43 : expanded tab0 tbl0 c0_43 = r0_43 := by decide +kernel
def c0_44 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r0_44 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_44 : expanded tab0 tbl0 c0_44 = r0_44 := by decide +kernel
def c0_45 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r0_45 : List Nat := List.map unfoldDeck [0xe17e16e22e21e20e1f]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_45 : expanded tab0 tbl0 c0_45 = r0_45 := by decide +kernel
def c0_49 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r0_49 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_49 : expanded tab0 tbl0 c0_49 = r0_49 := by decide +kernel
def c0_50 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r0_50 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_50 : expanded tab0 tbl0 c0_50 = r0_50 := by decide +kernel
def c0_51 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r0_51 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_51 : expanded tab0 tbl0 c0_51 = r0_51 := by decide +kernel
def c0_56 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r0_56 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_56 : expanded tab0 tbl0 c0_56 = r0_56 := by decide +kernel
def c0_60 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r0_60 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_60 : expanded tab0 tbl0 c0_60 = r0_60 := by decide +kernel
def c0_61 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r0_61 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_61 : expanded tab0 tbl0 c0_61 = r0_61 := by decide +kernel
def c0_62 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r0_62 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_62 : expanded tab0 tbl0 c0_62 = r0_62 := by decide +kernel
def c0_65 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r0_65 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_65 : expanded tab0 tbl0 c0_65 = r0_65 := by decide +kernel
def c0_68 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r0_68 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_68 : expanded tab0 tbl0 c0_68 = r0_68 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done0 := [r0_0,r0_1,r0_2,r0_3,r0_4,r0_5,r0_6,r0_7,r0_8,r0_9,r0_14,r0_15,r0_16,r0_17,r0_18,r0_19,r0_26,r0_27,r0_28,r0_35,r0_40,r0_41,r0_42,r0_43,r0_44,r0_45,r0_49,r0_50,r0_51,r0_56,r0_60,r0_61,r0_62,r0_65,r0_68].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front0 : census tab0 tbl0 choices = done0 := by
  have eq : choices = [c0_0,c0_1,c0_2,c0_3,c0_4,c0_5,c0_6,c0_7,c0_8,c0_9,c0_14,c0_15,c0_16,c0_17,c0_18,c0_19,c0_26,c0_27,c0_28,c0_35,c0_40,c0_41,c0_42,c0_43,c0_44,c0_45,c0_49,c0_50,c0_51,c0_56,c0_60,c0_61,c0_62,c0_65,c0_68] := by rfl
  unfold census done0
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j0_0,j0_1,j0_2,j0_3,j0_4,j0_5,j0_6,j0_7,j0_8,j0_9,j0_14,j0_15,j0_16,j0_17,j0_18,j0_19,j0_26,j0_27,j0_28,j0_35,j0_40,j0_41,j0_42,j0_43,j0_44,j0_45,j0_49,j0_50,j0_51,j0_56,j0_60,j0_61,j0_62,j0_65,j0_68]
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
private def tab1_ver (i : Nat) : Nat :=
  (bif Nat.ble i 383 then
  (bif Nat.ble i 191 then
    (bif Nat.ble i 63 then
      ((0x2434117090d029c20b4428c82d02a320b4427082d029c04b40a8c12d029c4486ca11121a2c444865311121b08c4486833112184cc4486c15112190d444860b51121a05c44864271121829c28865a10a2194c428861a30a2184cc28861950a2182d428861170a21829c2506531094184cc25060b50941829c4416c851105b05444168871105941c44168171105845c44164271105829c28165850a05865428165070a05845c28160a71025b05440968171025909c40960a70225865408961170225829c2116435084582d421164270845829c05160b50145829c24265070909845c24260a70829909c20a60a70129829c >>> (i*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 127 then
        ((0x6484133192130546484435192102d464848171921109c64840a70b2118832c84222cb2108532c845a10b2114c42c841a30b2104cc2c841950b2102d42c841170b21029c2584540c961050b25840c4c96114c42584133096102d425840a7190542136415014d90532146414c151905221c64145071905205c64141171905109c64140a70b0518132c14214cb0516142c141950b05141c2c141170b05029c6095014d825305460948171825109c60940a7032508530c941950325045c0c940a70865111321940c4c86510d421940b50865109c21940a70165031305940b50165029c2434508c90d046324340a8c90d141c >>> ((i-64)*30)) &&& 0x3fffffff)
        else
        ((0x21a20c4c86890a321a20a8c86890d421a20b50868909c21a20a70168831a05a20b88168831305a20a8c16882d405a20a7110cb2224432c18910ca2234432508d10ca0634432118d10c90a344320a8d10ca21c4432507110ca05c4432117110c909c44320a70a0c962228321988a0c94232832118ca0c82a328325070a0c845c28320a7102cb06240b2818d02c90a340b20a8d02ca05c40b2427102c829c08b2198822c846308b20a8c22c845c08b20a7084c90e221320b8884c90a321320a8c84c909c21320a7014c82e205320a8c14c829c64850a0d921408b6485014d921328464848b1192114c46484c23192120cc >>> ((i-128)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 255 then
      ((0x41920a70264870a0992142c26483130992133026482d409920a71908c21a64230169908b2226422c189908c2136423014d908a2236422508d908a0636422118d90890a364220a8d908b2146422c151908a21c64225071908a05c64221171908909c64220a70b08981a2c222168b0896222c221988b0898132c22214cb0894232c22118cb0882a32c225850b0886542c225070b08845c2c220a71828c05a60a2c189828c05360a2818d82890a360a20a8d828b05460a28171828909c60a20a70328885a0ca2198832888530ca2118c32882a30ca21950328845c0ca20a70868911a21a20c6886890e221a20b888689113 >>> ((i-192)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 319 then
        ((0x6812e029a04c40b6812a02da04c2136812604da04c0536812214da04b40c68129831a04b21468125851a04b05468121951a04a21c68125071a04a05c68121171a04909c68120a71304b80a4c12a02d30498134c12214d304a60c4c12585130486544c125071304845c4c120a71844c0ca6112c429844c08b6112842d844c0536112444d84483136112c231844a0cc6112c15184490d461120b51844a05c61124271844829c0d122328344870a0d12222c344850b0d12214c34483130d121a3034484cc0d12195034482d40d121170344829c4192c429064a10b4192444d06483134192833106490d441920b51064909c >>> ((i-256)*30)) &&& 0x3fffffff)
        else
        ((0x65028c0d94095036503022d940a10b6502142d940c0536502444d94083136502ca11940a2c465025311940b08c6502833194084cc6502c15194090d465020b51940a05c65024271940829c2d026308b4097022d022328b40870a2d02620cb4095032d02222cb40850b2d02214cb4083132d025a10b4094c42d021a30b4084cc2d021950b4082d42d021170b40829c4582cc09160b10a45828c0d16095034582842d160850b4582444d160831345828b1116094c44582833116084cc4582435116082d445824271160829c29825c08a60870a2982540ca60850b29820c4ca6094c429821330a6082d429820a71a04c60a >>> ((i-320)*30)) &&& 0x3fffffff))))
  else
  (bif Nat.ble i 575 then
    (bif Nat.ble i 447 then
      ((0x6882e109a20c60a6882e029a20c4436882a10da20c2836882620da20c40b6882a02da20c08b6882222da20c2136882604da20c0536882214da20b44468829911a20b28468825a11a20a2c468825311a20b40c68829831a20b08c68821a31a20a0cc68821331a20b21468825851a20b05468821951a2090d468820b51a20a21c68825071a20a05c68821171a20909c68820a71320b8424c82e029320a8434c82620d320a80b4c82222d32098134c82214d320a6444c825a1132094c44c829831320868c4c82133132096144c82195132082d44c825071320845c4c820a71940c2c26502cc09940c0ca6502c429940c283 >>> ((i-384)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 511 then
        ((0x64a1014d928206364a0428d92802a364a0c151928205c64a04271928029c2ca06260b2816a02ca05380b2808992ca01a84b2804e12ca02168b2806622ca00b88b2808532ca0118cb2802a32ca01950b28045c2ca00a70968151825a05380968051925a01384968031a25a00b88968031325a00a8c96802d425a00a7112c32a044b08b8112c14e044b0c28512c20e144b0138512c306244b0438912c02e244b0818d12c10a344b00a8d12c205c44b0427112c029c28b05a80a2c14e028b01a84a2c04e128b01988a2c02e228b0118ca2c02a328b01170a2c029c2530538094c04e125300b8894c02a325300a71a20c642 >>> ((i-448)*30)) &&& 0x3fffffff)
        else
        ((0x2d10222cb44050b2d10214cb4403132d10118cb4402a32d101a30b4404cc2d101950b4402d42d101170b44029c4590cc4116423184590546116422e04590538116431114590846516405194590838516404e14590c429164111a45900c6916410e245900b89164210b4590444d16403134590428d16402a34590833116410d445900b51164109c45900a70a64171029905460a6414e029901c44a64051929901384a64070a29900c68a6402e22990142ca64031329900a8ca6404cc29900b50a64029c64a10a6192832a064a08b8192814e064a1026592830a164a0838592804e164a10169928306264a0438992802e2 >>> ((i-512)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 639 then
      ((0x4c90983132416144c901951324141c4c901171324029c65110b41944331065110a6194423186510546194432a065108b8194414e06511034594431116511026594421196510146594430a16510838594404e165110329944310a65110169944111a65100c6994430626510438994402e26511022d944210b6511014d944111365100c4d94420636510428d94402a36510c23194420cc6510c15194410d465100b51944205c65104271944029c2d106340b4417102d106260b4415182d105a80b4414e02d102344b4407112d102264b4405192d101a84b4404e12d102328b44070a2d102168b44031a2d101988b4402e2 >>> ((i-576)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 703 then
        ((0x6890c285a2406a168908385a2404e168911829a24380a68910869a24181a68910169a24085a6890c889a2416226890c189a24066268904389a2402e26891102da24280b6891084da2418136891014da2408536890888da2414236890818da2404636890428da2402a36890d031a24260c6890c851a2416146890c151a24065468908871a24141c68908171a24045c68904271a24029c4c90e14132428584c90626132426604c905a8132414e04c90e04532428194c90226532426214c901a8532404e14c90e029324181a4c90216932416224c90198932402e24c90a02d32418134c90214d32414234c90118d32402a3 >>> ((i-640)*30)) &&& 0x3fffffff)
        else
        ((0x68911941a24385068911161a24285868910a61a2418986890d181a2426606890ca81a2416a068908b81a2414e068911845a24381168911065a24281968910265a2408996890d085a242621 >>> ((i-704)*30)) &&& 0x3fffffff)))))
private def tab1_ent (k : Nat) : Nat :=
  (bif Nat.ble k 170 then
  (bif Nat.ble k 84 then
    (bif Nat.ble k 41 then
      (bif Nat.ble k 20 then
        (bif Nat.ble k 9 then
          (bif Nat.ble k 4 then
            (bif Nat.ble k 1 then
              (bif Nat.ble k 0 then
                0xfff000000000000fc000003fc00000003f000000f800007000f0000e001807000c0200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0)
              else
              (bif Nat.ble k 2 then
                0xfff00000000003f0000003fc0000000fc000007c0000e000f0001c00600e0030100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 3 then
                  0xfff000000000fc0000003fc0000003f000003e0001c000f0003801801c00c080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x1e00000000180001e00000f000300030180001006000c008041e0001e0060181e018600181021840000000000000000000000000000000000)))
            else
            (bif Nat.ble k 6 then
              (bif Nat.ble k 5 then
                0xfff00000003f00000003fc000000fc00001f00038000f0007006003803040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0x1ffe0000007e0001ff0000fc00fc00e07e000e01f003c070301fe001f01e0701e061f8070e18620000000000000000000000000000000000)
              else
              (bif Nat.ble k 7 then
                0xe001c038601821184e3200000000000000
                else
                (bif Nat.ble k 8 then
                  0xfff000000fc00000003fc000003f00000f80070000f000e01800700c20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x1fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6190000000000000000000000000000000000))))
          else
          (bif Nat.ble k 14 then
            (bif Nat.ble k 11 then
              (bif Nat.ble k 10 then
                0x1ffe3fc79fe7dee7b1cd00000000000000
                else
                0xffffffffffffff)
              else
              (bif Nat.ble k 12 then
                0x19e01f8000161c019c0e00cc302c3029000000000000000000000000000000000000000000000009c013024000000000000e00c0800000000
                else
                (bif Nat.ble k 13 then
                  0x61e007e000983806381c0330c130c148000000000000000000000000000000000000000000000043808c120000000000001c030400000000
                  else
                  0xc00c00c000008208000030303000030c300021080124000000000000000000000000000000000000000000000000001e18019078c0f30c86800000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 17 then
              (bif Nat.ble k 15 then
                0x1e001f800607000703800c300c30240000000000000000000000000000000000000000000000207043090000000000000380c200000000
                else
                (bif Nat.ble k 16 then
                  0xc00c000003c03c082001863030000e0e30c0030c8400c648120000000000000000000000000000000000000000000000000001e7806c07380cc3614000000000000000000000000000000000000781e319e6000000000c0c44c80
                  else
                  0x8800480500000000000000000000000000000000000000000000000000000000001818018c110481985000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 18 then
                0x7e0000e0000070000c000c020000000000000000000000000000000000000000000000000e00c080000000000000703100000000
                else
                (bif Nat.ble k 19 then
                  0x3c03c03c000003f6186001ce0e0e0001cc30c003631801a4810000000000000000000000000000000000000000000000000000007e038007003018200000000000000000000000000000000000007e1ce6190000000003f3bb340
                  else
                  0x8880792075080000000000000000000000000000000000000000000000000000000018007f803c0f07807080000000000000000000000000000000000000000003f)))))
        else
        (bif Nat.ble k 30 then
          (bif Nat.ble k 25 then
            (bif Nat.ble k 22 then
              (bif Nat.ble k 21 then
                0x700c20000000000000000000000000000000000000000000000000000000000000000000007e0e1c619000000000000000001cd00000000000000
                else
                0x3f03f03f03f0001c71c7001c1c1c1c0030c30c018c630124800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 23 then
                0x777706db0aa000000000000000000000000000000000000000000000000000000000067e006702e0b0660a000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 24 then
                  0x7ff8ff3c00000000000000000000000000000000000000000000000000000000000000000007f81f1e39e600000000000000000e3200000000000000
                  else
                  0x1f9e61da000000000015616154a0000000005861480000000000000561500000900000000b0a00020)))
            else
            (bif Nat.ble k 27 then
              (bif Nat.ble k 26 then
                0xf30f30f30f30034d34d000000000000000000000000000000000000000000000006198061860942480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0x61982500000000000a9898aa50000000002618a40000000000000298a800004800000004c500010)
              else
              (bif Nat.ble k 28 then
                0xf300000cc0cc0ccd0028a2800000000000000000000000000000ccc036c0001240a819807800619430240000000000000000000000000000000000000000000799ec00000000019340020484280000039c000000240a000066000
                else
                (bif Nat.ble k 29 then
                  0x909090000a28a00000000000000000000000000000000000000000000004024008280000000000000042408a000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x6008000000000000606010800000000018612000000000000000604000024000000003080008))))
          else
          (bif Nat.ble k 35 then
            (bif Nat.ble k 32 then
              (bif Nat.ble k 31 then
                0xcc0cc00000300328a00104000000000000000000000000000cc033d81200481ba14006606180062890200000000000000000000000000000000000000000000661200000000006ca00d207a84000000620003f903a1000019007
                else
                0x9090020e0ca280861000000000000000000000000000060000000000000001209030a284000000000000010832210000000000000000000000000000007b0000000000000000000000000100000340)
              else
              (bif Nat.ble k 33 then
                0x318009000000000028000000000000000000000000000000000000c0200000000000000018200000000000000662800000000000000000080000001900000000000000000
                else
                (bif Nat.ble k 34 then
                  0x3003003000000041040000000000000000000000000000003330024800036c054000000186180004900000000000000000000000000000000000000000000000000000000000000000db015000000000000006d854000000000
                  else
                  0x20e0e0c01621861014000000000000000000000000000380000000000000014006d8a015000000000000004058814000000000000000000000000000001840000000000000000000000000e00000c80)))
            else
            (bif Nat.ble k 38 then
              (bif Nat.ble k 36 then
                0x18c60e1246000000000a9000000000000000000000000000000000003f01c000000000000000e0c00000000000006189000000000000000000700000006200000000000000000
                else
                (bif Nat.ble k 37 then
                  0x16161616001451450000000000000000000000000000000000000000000000adb0005540000000000000002b00540000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0xe739c06db0000000001540000000000000000000000000000000003fc03e000000000000000f07000000000000019814000000000000000003800000018400000000000000000))
              else
              (bif Nat.ble k 39 then
                0x7ef6000ed00000000007dc015540000001d81500000000000003c15002800000000070a04
                else
                (bif Nat.ble k 40 then
                  0x3dbdbdbd8000000006b5ad00000eeee0000000db600000000000000000006361b60000128a800000000000000000000a949400000000000025140000000636c00002940000000001b60004a000000
                  else
                  0x8a08a08a08a0000000000000000000000000000000000000000000000000000000044014514000000000000000000000004114000000000000000000000000000000000000000000000000000000000000000000000000000))))))
      else
      (bif Nat.ble k 62 then
        (bif Nat.ble k 51 then
          (bif Nat.ble k 46 then
            (bif Nat.ble k 43 then
              (bif Nat.ble k 42 then
                0x10900012800000000002200aaa0000000240a8000000000000020a801400000000008502
                else
                0x3d8002424240000000d00a528000e011100001fe049000e000000000000001981c09000028614000000000000000000015434200000000001fd0c2000000798120009d42000007243c09003a10000c9)
              else
              (bif Nat.ble k 44 then
                0x8a000221221221000000000000000000000000000000000db000000000000000054004105010c200000000000000000000261044200000000000160000000000000000000001200a000000000000000000000000005000081000
                else
                (bif Nat.ble k 45 then
                  0x410400000000000005145000000000000000009200000000000000000000000120000000041400000000000008000045000000000010800120000000000000000000014000004020000000000000000000
                  else
                  0x242400000000000002940000000110000001e01200003000000000000000004824000000514000000000000000000000028280000000000000a28000000004800036028000000d8024000c14000030)))
            else
            (bif Nat.ble k 48 then
              (bif Nat.ble k 47 then
                0x22122100081481400000000000000000000000000000003624000000000000000528011010c202800000000000000000000d84102800000000000280000000000000000000006c014000000000000000000000000052000302000
                else
                0x4100618000000000051404920000000000000002424000000000000000000000048c0000000514800000000000030000112000000000063000240000000000000000000148000018040000000000000000000)
              else
              (bif Nat.ble k 49 then
                0x81481481400054000000000000000000000000000000004900000000000000000a8014000a28a00000000000000000000030100a800000000000040000000000000000000001800200000000000000000000000000a8000c04000
                else
                (bif Nat.ble k 50 then
                  0x186180e00000000001249202800000000000000049080000000000000000000001b60000000502a0000000000001c000042800000000060c0008800000000000000000002a0000060080000000000000000000
                  else
                  0x540540540540000000000000000000000000000000000000000000000000000000000aaaa0000000000000000000000000000aa000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          else
          (bif Nat.ble k 56 then
            (bif Nat.ble k 53 then
              (bif Nat.ble k 52 then
                0xe38e380000000000028a28a00000000000000000924000000000000000000001fe000000000aa80000000000001e00000a80000000001980001400000000000000000001c00000180100000000000000000000
                else
                0xfff007e00000000001fe001f80000003e0700000000000001e07003000000000070c1)
              else
              (bif Nat.ble k 54 then
                0xffffff0000000fff000001ffe7f80003fde00000000000000000000033cfc00016e00000000000000000000000ab580000aaa00000b6000a80000cfdb800ac00a86d40003f70058051a
                else
                (bif Nat.ble k 55 then
                  0xb2cb2c00000000000000000014a528000000000000000249000000000000000a1b60000000000014540000000258000000128000000000000000000028a00240000000000000000000000004900005008000
                  else
                  0x45045045045000000000024242424000000000000000000111100000000000000002200a28a00000009049000000000000208a000109000000000a0a000022000000000000000000092000000a00200000000000000000000)))
            else
            (bif Nat.ble k 59 then
              (bif Nat.ble k 57 then
                0x3f000000000000700000000e001800000c020000000000000000000000cc3000002900000000000000000000000154a0000155400001480015000013024001500150928000c0800a00a24
                else
                (bif Nat.ble k 58 then
                  0x2c051450000000000000000002814a500000000000000010920000000000000024c4800000000000492800000004a0000000250000000000000000000092400480000000000000000000000021200012010000
                  else
                  0x450001121121120000000024004848480000000000000000010222000000000000000208280924000000422120000000000008224000212000000002424000044000000000000000000424000002400400000000000000000000))
              else
              (bif Nat.ble k 60 then
                0x51402080000000000000000005281080000000000000002424000000000000005120000000000000a2800000000900000000480000000000000000000145000900000000000000000000000048400028020000
                else
                (bif Nat.ble k 61 then
                  0x1121120004284280000000048480111100000000000000000022044000000000000000880924050000000904840000000000020850000844000000005050000088000000000000000000908000005000800000000000000000000
                  else
                  0x82080000000000000000000008420000000000000000004900000000000000018000000000000003000000000010000000008000000000000000000006000010000000000000000000000000920000c0040000)))))
        else
        (bif Nat.ble k 73 then
          (bif Nat.ble k 67 then
            (bif Nat.ble k 64 then
              (bif Nat.ble k 63 then
                0x428428428000a80000000011111100280000000000000000004440800000000000000a00145140000000a0092000000000000815000020a0000000060180000210000000000000000001240000018001000000000000000000000
                else
                0xa80a80a80a80000000000028282828000000000000000000008888000000000000001555400000000001524000000000000015400000540000000019800000050000000000000000000e000000060002000000000000000000000)
              else
              (bif Nat.ble k 65 then
                0x19e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf579c01302456153df5792be00c08b0a77ae5
                else
                (bif Nat.ble k 66 then
                  0xfff00000000003f0000003fc0000000fc000007c0000e000f0001c00600e0030119e01f8000161c019c0e00cc302c30291f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf579c01302456153df5792be00c08b0a77ae5
                  else
                  0x1ffe1ffe001f9f81ff8fc0ff3c3f3c3d9ffff9ff7ffffffffffff9f9fef7fffffffffe79edfffffdf81bc367f9fbffffdbffc0f0cfcf7fff7)))
            else
            (bif Nat.ble k 70 then
              (bif Nat.ble k 68 then
                0xfff000000000fc0000003fc0000003f000003e0001c000f0003801801c00c081fe1ffe00079f801f8fc00f3c0f3c0d87fff8ff1fff3ff7fbe1f9f81ef1fe7e1fe79e786cfde7bdf81bc367f9fbffffdbffc0f0cfcf7fff7
                else
                (bif Nat.ble k 69 then
                  0x1fffffff807fff01ffff80fff0fff0fc7fffeff9fff3ff7fbe1fffe1ff9fe7e1fe79ffe7efde7bfff1ff3f7fffffffffffff8fceffffffff
                  else
                  0xc00c00c000000008208000303030000030c300008420004900ccc00db01f84900a838000000000000000000000000000000000000000000000000000000000000000000000000000000f241ea3f781e319e6fff920a8ec0c44cbf))
              else
              (bif Nat.ble k 71 then
                0xfff00000003f00000003fc000000fc00001f00038000f0007006003803040001ffff8001ff0000ff8003f003f01c01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ff03f071fe7dee7b1cdff8fceffffffff
                else
                (bif Nat.ble k 72 then
                  0xc00c00c000000008208000303030000030c300008420004900ccc00db01f84900a8381ffe0000007e0001ff0000fc00fc00e07e000e01f003c070301fe001f01e0701e061f8070e186212402a071806108621cd920a8ec0c44cbf
                  else
                  0x1fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ffe3fc79fe7dee7b1cdffffffffffffff))))
          else
          (bif Nat.ble k 78 then
            (bif Nat.ble k 75 then
              (bif Nat.ble k 74 then
                0xfc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffff0fff1fe7ff8ff3c0000000000000000000000000000000000000000000000000000000000000000000000000000001ffe3fc79fe7dee7b1cdffffffffffffff
                else
                0xa80a80a80a80000e38e380282828280028a28a00e739c06db0888809241547ff8ff3d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e600000000000000000000ffffffffffffff)
              else
              (bif Nat.ble k 76 then
                0xfc0fc0fc0fc0000e38e3803e3e3e3e003cf3cf00e739c06db0ffff0fff1fe7ff8ff3c0001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6190000000000000000000000000000000000
                else
                (bif Nat.ble k 77 then
                  0xa80a80a80a80000e38e380282828280028a28a00e739c06db0888809241547ff8ff3d5554000001fe001524000aa803fc03e154001e05400a80f071980019805014198147f81f1e39e61ffe3fc79fe7dee7b1cd00000000000000
                  else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 81 then
              (bif Nat.ble k 79 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000
                else
                (bif Nat.ble k 80 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
                  else
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff))
              else
              (bif Nat.ble k 82 then
                0xffffffffffff03fffffc03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fdf9e01f8000161c019c0e00cc302c3029000000000000000000000000000000000000000000000009c013024000000000000e00c0800000000
                else
                (bif Nat.ble k 83 then
                  0xffffffffffff03fffffc03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde00000000000000000000000000000001f9e61da7ef6fffed7f5616154a7ddff555fd86149dbf570000000056153df5792b000000b0a77ae5
                  else
                  0x3ff3ff3ff0007df7c0000fcfcfc000f3cf001ef780db00fff03fe1f81ff0fce61e007e000983806381c0330c130c148186604a06360cf25175616154a7ddff555fd86149dbf5743808c1256153df5792b1c0304b0a77ae5)))))))
    else
    (bif Nat.ble k 127 then
      (bif Nat.ble k 105 then
        (bif Nat.ble k 94 then
          (bif Nat.ble k 89 then
            (bif Nat.ble k 86 then
              (bif Nat.ble k 85 then
                0x3ff3ff3ff0007df7c0000fcfcfc000f3cf001ef780db00fff03fe1f81ff0fce000000000000000000000000000000001e7f86f073f0cf3797ff9f9fef7fffffffffe79edfffff000000007f9fbffffdbf000000fcf7fff7
                else
                0xccc036c1f81240a8ff981860001d1201fb0d80ff3c3a283d8000000000000000001fd1d1fef799edfffff451ed935ff0000000000000000000000000000000000)
              else
              (bif Nat.ble k 87 then
                0x3f03f0000071c0000001c1c00000c3000031800900077003602803f03c6001e001f800607000703800c300c3024000780300070030182078780630ee3606629e786cfde7b2070430907818e619dbf0380c23c33b377
                else
                (bif Nat.ble k 88 then
                  0xc00c000003c03c082001863030000e0e30c0030c8400c6481200c4403241a81240a8e1981860000512001b0d800f3c0a280d81e7806c07380cc36140505006308824066294506c9147b00000000781e319e6000000000c0c44c80
                  else
                  0x3f03f0000071c0000001c1c00000c3000031800900077003602803f03c6000000000000000000000000000000000007e038007003018207e7e0738ee3606629ffe7efde7b0000000007e1ce619fff0000003f3bb37f)))
            else
            (bif Nat.ble k 91 then
              (bif Nat.ble k 90 then
                0xccc77db37fac93fabfe1fffe79e007fb601ffff80fff0fff0fc00000000000000000007e7e0738ee3606629ffe7efde7bf241ea3f000000000fff920a8e0000003f
                else
                0xa80a80000038e000000282800000a280001ce003600000000000003f03c615554514007fb601249200aaa0fff0fc55500fc14a02a87e3c000000000000000001ffe7efde7bf241ea3f781e319e6fff00000000000000)
              else
              (bif Nat.ble k 92 then
                0x3c03c03c000003f6186001ce0e0e0001cc30c003631801a481444704930aa4938ab3c0001e79e0001b60000ff8003f003f01c0007e0380070030182000000000000000000000000000012402a0707e1ce619000920a8e3f3bb340
                else
                (bif Nat.ble k 93 then
                  0xa80a80000038e000000282800000a280001ce0036888079207508038030415554514007fb601249200aaa0fff0fc55500fc14a02a87e3d8007f803c0f0780709f8070e186212402a071806108620000000000000003f
                  else
                  0x777706db0aa7ff8ff3c0001fffffe01ffe000fff003fc03fc1e00000000000000000000000000000000000000000000001ffe3fc7800000000000ffffff00000000))))
          else
          (bif Nat.ble k 99 then
            (bif Nat.ble k 96 then
              (bif Nat.ble k 95 then
                0xa80a80a80a80fffe38e38fe82828283fe8a28a3fe739cfedb7000000000007ff8ff3d5555fffffffffff524fffaabffffffff55fffffd4ffabffffe000000000000000007f81f1e39e61ffe3fc79fe7dee7b000ffffffffffffc0
                else
                0xfff000000fc00000003fc000003f00000f80070000f000e01800000000001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1800000000001ffe3fc79fe7dee7b000ffffffffffffff)
              else
              (bif Nat.ble k 97 then
                0xfff000000fc00000003fc000003f00000f80070000f000e01800700c20001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1807e0e1c6191ffe3fc79fe7dee7b1cdffffffffffffff
                else
                (bif Nat.ble k 98 then
                  0xa80a80a80a80fffe38e38fe82828283fe8a28a3fe739cfedb7777706db0aa000000015555fffffffffff524fffaabffffffff55fffffd4ffabffffe67e006702e0b0660a000000000000000000000000000000000000000000000
                  else
                  0xfff000000fc00000003fc000003f00000f80070000f000e01fff8ff3c0001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e001fe00f81e0e01e1ff81f1e39e61ffe3fc79fe7dee7be3200000000000000)))
            else
            (bif Nat.ble k 102 then
              (bif Nat.ble k 100 then
                0xffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffe00000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 101 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000fffffffffffffffff00000000000000000
                  else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000ffffffff800000000000ffffff00000000))
              else
              (bif Nat.ble k 103 then
                0xcf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde006601e79e0a1b663f1ff33cfd3cfd6ff9e61da000000000015616154a0000000005861480000063fecfdbd615000009001ff3f7b0a00020
                else
                (bif Nat.ble k 104 then
                  0xcf0cf0cf0cf00b2cb2c03fffffffc0ffffff07ffff8fff0ffff1ffe7f8fff3fde006601e79e0a1b663f1ff33cfd3cfd6e00000007ef6fffed7e000000007ddff555f800001dbf5763fecfdb80003df5702b1ff3f700077ac5
                  else
                  0x3dbdbdbd80ffffff06b5ad0fff00000000000000000000000000000000006361b633cfd28a96ff9e61da7ef6fffed7e00000000000000000000000000000000000000000000000000000000000000)))))
        else
        (bif Nat.ble k 116 then
          (bif Nat.ble k 110 then
            (bif Nat.ble k 107 then
              (bif Nat.ble k 106 then
                0x30030030000410400006c6c6c0005145001ef780db0033300921f80db054e00000001860001200301b004140c3c26061982502120452516a9898aa504413555fa618a448b5700360149a98a843574ab01b0534c511ad5
                else
                0xf300000cc0cc0ccd0028a2803d84848480fc51450694a50edb00ccc036c0001240a81980780061943024632192334d528a96e186604a0212045251600000000799ec00000000019340020484280000039c000000240a000066000)
              else
              (bif Nat.ble k 108 then
                0x30030030000410400006c6c6c0005145001ef780db0033300921f80db054e00000001860001200301b004140c3c260000000031b04537960000000006613ffff8000006cbff003601498000063ff03f01b05300019fc7
                else
                (bif Nat.ble k 109 then
                  0x3dbd86c6c6fffc5145d69ef7fedb0000000001f8000000e000000000000001fb3d9bff7d7aebffe1e7f86f031b0453797fd1d1fef00001fffff451ec001ff00000009fd1f801ff000000003e8f00fc0
                  else
                  0x2a82a82a800079e7800000000000000000001ef780db00ccc036c1f8000000000140014500606c000000000000c3c26145506f00000003797fd1d1fef799edffff8000000000020484289fd1fb9dff00000000000000000)))
            else
            (bif Nat.ble k 113 then
              (bif Nat.ble k 111 then
                0xcc0cc00000300328a0010448486c00005145000529e0036c0cc033d81218481ba14806606180062890209349805550aeb0fc0007803000000000000505006306612000014506c6ca00d207a84905018620003f903a1228319007
                else
                (bif Nat.ble k 112 then
                  0x2a82a82a800079e789090020e0ca280861001ec600d200c440324180000000600140014500606c1209030a2840c3024145506f10832213615e5051e63689a5e0180000000007b204842897d1fb9de600000000100000340
                  else
                  0x6c6c6c000051450007bde0036c0000000001f8000000380000000000000000db6d805550fff0fc0007e038000000000007e7e0738000000001ffe7e000000000003f07e1c0000fc000000e3f380038))
              else
              (bif Nat.ble k 114 then
                0x2a82a82a8abfabf79e7bffc000000000000000007bdfce36f6ccc77db37f8003f03c0155545147e7fb6e00000000000fff0fc5557eff80000007e3de7e7fe73eefb7e0181ffe7efde00f24feaff7ffffffe6fff0070303f3bb03f
                else
                (bif Nat.ble k 115 then
                  0x3f03f0000071c0000001c1c00000c3000000000000077003600003f03c6000000007e0000e0000070000c0000000007e038007003000007e7e0738ee3600001ffe7efde7b000e00c007e1ce600fff0070313f3bb37f
                  else
                  0x3f03f0000071c0000001c1c00000c3000031800900077003602803f03c6000000007e0000e0000070000c000c020007e038007003018207e7e0738ee3606629ffe7efde7b000e00c087e1ce619fff0070313f3bb37f))))
          else
          (bif Nat.ble k 121 then
            (bif Nat.ble k 118 then
              (bif Nat.ble k 117 then
                0x2a82a82a8abfabf79e7bffe0e0e0c016218610146319c024b04447049300000380338155545147e7fb6f4006d8a0150fc00e05557effc058814703067e006702e0b000001f8070e1984124e2ac01fe7dee0000000703e3f3bbc80
                else
                0x3f03f0000071c0000001c1c00000c318c60e1246000770036a900380304000000007e0000e0000070000c03f01c0007e0380070030e0c07e7e0738ee3661891f8070e1862000e00c707e1ce662e320070313f3bb37f)
              else
              (bif Nat.ble k 119 then
                0xabfabfabfabfffffffffffc00000000000000000e739c06db0777706db0007ff8ff015555ffffffffffe00000000003fc03e155fffff8000000f07067e006702e0b000007f81f1e38001ffe3fc01fe7dee00000fffff0fffff000
                else
                (bif Nat.ble k 120 then
                  0x3f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ff00000000007777f6dbe007ff8ff3c0001fffffe01ffe000fff003fc00000001ffe1f80ff03f000067ffe67fafebe00007f81f1e39e61ffe3fc01fe7dee00e32ffffffffffffff
                  else
                  0x3f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ff18c63f924f7777f6dbeabfffffffe0001fffffe01ffe000fff003fc03fc1e01ffe1f80ff03f0f8e67ffe67fafebe67ebfffffffffff1ffe3fc79fe7dee7bfffffffffffffffff)))
            else
            (bif Nat.ble k 124 then
              (bif Nat.ble k 122 then
                0xabfabfabfabfffffffffffd61616160014514500000000000000000000000000000015555ffffffffffeadb0005540000000155fffffab00540000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 123 then
                  0x3f03f03f03ffff1c71c7fc1c1c1c1ffc30c30ffe739c06db07777f6dbf54000000000001fffffe01ffe000fff003fffc03e001ffe1f80ff03ff07067ffe67fafebf9814000000000001ffe3ff81fe7def8400000000000000000
                  else
                  0xffffffffffffffffffffffc0000000000000000000000000000000000000000000001ffffffffffffffe00000000000000001fffffff8000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 125 then
                0xffffffffffffffffffffffffffffffffffffffff0000000000ffffffffe0000000001fffffffffffffffffffffffffc000001ffffffffffffff0001ffffffffffffe000000000000000ffffffc07fffffe0000000000000000000
                else
                (bif Nat.ble k 126 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000001ffffffff8000000007ffffe00000ffffffffffffc0000fc0fffffffff80038
                  else
                  0x4504504504500b2cb2c00242424240ffffff014a528fff011111ffe7f82493fde002200a28a0a1b600904933cfc14556e0208a25fef6000ed0000a0aab5fdc015540028ab7d81500092cfdb80aafc1506e80493f7055f0a1c))))))
      else
      (bif Nat.ble k 148 then
        (bif Nat.ble k 137 then
          (bif Nat.ble k 132 then
            (bif Nat.ble k 129 then
              (bif Nat.ble k 128 then
                0xfff045045045045fcb2cb2c03dbdbdbd8000000006b5ad00000eeee0000000db600019e23f8a28b6bdb66361b60000128a801fbeebff80000000000a949400000000000025140000000636c00002940000000001b60004a000000
                else
                0x4504504504500b2cb2c00242424240ffffff014a528fff011111ffe7f82493fde002200a28a0a1b600904933cfc14556e0208a258000fff007e00a0aab5801fe001f828ab603e070092cfdb80aac1e076c30493f7055870d9)
              else
              (bif Nat.ble k 130 then
                0xfff045045045045fcb2cb2c00000000000ffffff0000000fff000001ffe0000003fc19e23f8a28b6bdb600000033cfc00016ffbeebfffef6fffed7e00000ab5fddfe00000000b7dbe000000cfc0000afde000000003f0005f7000
                else
                (bif Nat.ble k 131 then
                  0xb2cb2c03dbdbdbd80ffffff00000000000eeee1ffe000000000000000000000a1b66361b633cfc0000000000025fef6fff0000a9494ab5fddfe000000000000000636ccfc0294afde0000000000000000000
                  else
                  0x450450000000002cb00003d8002424240fc0000d00a528e00e01111c001fe049300e022028a00028d81981c09330c28615480a2a86f0212000250154342aa504400001fd0c2a44800798128c09d42a84007243c09303a15100c9)))
            else
            (bif Nat.ble k 134 then
              (bif Nat.ble k 133 then
                0x8a00022122122100b28a2803db4b4b480ff0c3000000000db0eeee1f6c000000054004105010c20a1a4632192330c000002610442257ad2f300016a9494aa57ddec000000001200a00636cce80294abdc0000000005000081000
                else
                0x450450000000002cb000000000000003ffc00000000007e0000000fc00000000f000022028a00028d80000000ff3c00003d80a2a86f031b000378000001fef06601ffe00001ec6c1f80001bc00001f861f803c000f0000f18f06)
              else
              (bif Nat.ble k 135 then
                0x2cb79e7bdbdb6f6f6ffff0c30001ef78000eefffff6c1f80db000e00000000002ededfb3d9bff3c00c3c00000006f7bdbf303781fd7d7fef7ffedffff8186006c1fffb7ffe89fd7fbfdff27f01b00303018fcf
                else
                (bif Nat.ble k 136 then
                  0x30030030000000000006c6c6c0000000001ef780db0033300001f80db054e00000001860000000301b000000c3c260000600031b00037960060600006601ffff8186126cbff003600098060061ff27f01b05303099fcf
                  else
                  0x30030030000410400006c6c6c0005145001ef780db0033300921f80db054e00000001860001200301b004140c3c260000600831b04537960060601086613ffff8186126cbff003601498060463ff27f01b05303099fcf))))
          else
          (bif Nat.ble k 142 then
            (bif Nat.ble k 139 then
              (bif Nat.ble k 138 then
                0x22122100081481428a798634b4b6d61630c30000001ec63624eef77db001800db528811010c20282e961e93498f00000c30d8410286c6b58c003629e5657e006ef81e01801866c6d584fb7fea097d7e3f9e627f01b5220331ac8f
                else
                0x30030030410061800006c6c6c5140492001ec600d20033324241d00db054e00000001860048c00301b051480c30240000603031b11236140060606306625f99d0186126cbff003614890061865e627f01b05303099fcf)
              else
              (bif Nat.ble k 140 then
                0x79e7b8e36f6f6d61630c300007bdfce0000fff77db01f836ff003800000000007fb61edb6d8f0000fff00000000fc6b58c007e01e7e7fe006ef81e0181ffe00fc184ffffea3f7ffe3f9e6fff6df00e3f038cbf
                else
                (bif Nat.ble k 141 then
                  0x300300303f03f000000006c6c6d7d7c00000007bdfce36f6333770001fd36ff57fe00001861fe000000db6df00000fff0fc0007e000b5f0007e3c07e7e0000ee01f99d1ffe7efdfff0dbe003f07e00e1e6fff6df57f3f3bbfff
                  else
                  0x300300303f03f0410471c6c6c6d7d7c51455d77bdfffb6ff3337724b7ffb6ff57fe00001861fe0049e0db6df0555cfffcfe0007e038b5f1577fbe07e7e0738ee37ffff9ffe7efdfff0dbe15ff87e1ce7fffff6df57f3f3bbfff)))
            else
            (bif Nat.ble k 145 then
              (bif Nat.ble k 143 then
                0x81481481400054061863801616161600000000006319c049007777000000036f8a8014000a28a007e000adb00000000fc030100a80e02b00000704067e000002e00000001f8180e20001ffe00001fe01e0000006dfa803fc3c000
                else
                (bif Nat.ble k 144 then
                  0x300300303f03f186180e06c6c6d7d7d24920286319c024b03337749095436f8573c00001861fe01b600db6df502a0fc00e00007e1c0b5f428703007e7e60c0ee8998141f8070e19e60dbe2a3807e60e984e326df57f3f3bbfff
                  else
                  0xe38e380161616160000000000e739c00000777700000007ff800000000000001fe000adb00000003fc000000001e02b00000f00067e000002e00000007f8001e00001ffe00001fe01e000000fff000ff078000))
              else
              (bif Nat.ble k 146 then
                0x3f03f03f03ffff000000017d7d7d7ffc0000000e739c06db07777f0001547ff8ff3c0001fffffe00000adbfff00003fc03e001ffe002bff000f07067ffe0002fe0198147f81f1e39e61ffe00381fe01e184e32ffffffffffffff
                else
                (bif Nat.ble k 147 then
                  0x3f03f03f03ffff1c71c7fd7d7d7d7ffd75d75ffffffffffff7777f6dbffffffffffe0001fffffe01ffeadbfff557fffffffe01ffe1fabff57ffffe67ffe67fafebffffffffffffffff1ffe3fff9fe7deffffffffffffffffffff
                  else
                  0x3f03f03f03ffffe38e38017d7d7d7ffe8a28a0000000000007777f924000000000000001fffffffe000adbfffaa80000000001fffe02bffa80000067fff9802ff400000000000000001fffc0001ff81f00000000000000000000)))))
        else
        (bif Nat.ble k 159 then
          (bif Nat.ble k 153 then
            (bif Nat.ble k 150 then
              (bif Nat.ble k 149 then
                0xfffffffffffffff00000003fffffffffc00000000000000000fffff00000000000001fffffffffe00001ffffff00000000001ffffe007fff0000001ffffe0007fe00000000000000000fffe00007fe03e00000000000000000000
                else
                0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000ff81ffffffffffe01ffe07ffffffc1f8fffffffffffffe1f8ffcffffffffff8f3e)
              else
              (bif Nat.ble k 151 then
                0xffffffffffffffffffffffffffffffffc0000000ffffff8000fffff0000007fff0001fffffffffffffffffffff00003fffc01fffffffffff000ff81ffffe0007fe0000007ffe01fc000fffe00007fe03e000000fff000ff078000
                else
                (bif Nat.ble k 152 then
                  0xfff000000000000fc000003fc000000000fffffff800000ffff00001ffe7ff0003fdf9e01f8000161c019c0e0033cfec3016ff9e61da7ef6000ed0156160ab5fdc00aaa05860b7d80a89c00cfdbd60afc0a86d4e003f7b05f051a
                  else
                  0xffff30f30f30f3000b2cb2fffdbdbdbd80000000014a528000feeee00000002490001ff99fe18600a1b7ff6fb600000145401f9e6025fef60001281ff5f40007dc000000028a0024000ff6c00007f403c00000004900005008000)))
            else
            (bif Nat.ble k 156 then
              (bif Nat.ble k 154 then
                0xfff000000000000fc000003fc000000000000000f800000000f0000000000700000019e01f8000161c019c0e0000002c30001f9e61da7ef6fffed7f561600007ddfe001fd86001dbe079c00000056003de07003e00000b00770c1
                else
                (bif Nat.ble k 155 then
                  0xffff30f30f30f3000000003ffdbdbdbd80ffffff0000000ffffeeee1ffe7f80003fdfff99fe186000001ff6fb633cfc00016ff9e60007ef6fff007fff5f4ab5fddfeaabf8000b603eafff6ccfdbff4afdeaf6d70003f7005875db
                  else
                  0xb2cb2c00000000000ffffff014a528fff000001ffe7f82493fde00000000000a1b600000033cfc14556e00000258000fff12fe00000ab5801feaabf828ab627eaf0000cfdb800ac1eaf6d70493f70558f5db))
              else
              (bif Nat.ble k 157 then
                0x4504504504500b2cb2c00242424240ffffff014a528fff011111ffe7f82493fde002200a28a0a1b600904933cfc14556e0208a258109fff12fe00a0aab5823feaabf828ab627eaf0092cfdb80aac3eaf6d70493f70558f5db
                else
                (bif Nat.ble k 158 then
                  0xf30f30c00c00c002c051453dbdb0303000ff0c302814a50f24eeccc1f6c7f90923a9ff98186000024c49fb0d80330c0492949e18004a78c0f302569fd1d0aa5799ecaabf8924a44b4affb48ce9bfd0ab9caf6d72123a7125165db
                  else
                  0x4500011211211200b28a2824004848480ffaeba014a528fff102221f6c7f82493fde02082809240a1a4042212338e814556e08224250212fba12fe02424aa5045ecaabf828ab627eaf0424ce9b824a85caf6d70493f70558f5db))))
          else
          (bif Nat.ble k 164 then
            (bif Nat.ble k 161 then
              (bif Nat.ble k 160 then
                0xf30f30c00c00c0000000003dbdb030303fff0c300000007f24eecccff6dff8000fabff98186000000001fb0d80ff3c00003d9e18000078c0f300069fd1d1fef799edffff8001ec035fffb49febffd1fb9dfffff000faf00f06fff
                else
                0x2cb79e780000000003fffaeba295ef7ffff00000ff6dff92dbfffe00000000002edec000000ffbe85d7ffe000006f0000fba37fe00001fef001edffff8baffe6ffff0001febf801f81dfffff25bfff17f9ffff)
              else
              (bif Nat.ble k 162 then
                0x450451571571572cb7df7c24246c6c6ffffffff295ef7ffff11333ffffff92dbfffe022a28abae2edfe04b25bffffc5d7ffe0a2ae6f831bfff37fe02e2ffff867ffffff8baffe6ffff04b7ffff82ffc7ffffff25bfff17f9ffff
                else
                (bif Nat.ble k 163 then
                  0xc00c00c000000005140208303030000030c300005281084900ccc00db01f82424a839e00000000051201e00000f0000a2830180000906000c004841e0001e0060181e01814518092184f241ea3f781e319e6fff484a8e28c24cbf
                  else
                  0x11211200042842828a798604848011113aebaa28295ec67ff622044db49fd12dbfffe08809240502e960090484faaa05d73fc208506c0844ea8367c05051f8c089c9f99d0baffe6ffff0909ea3f051e099e6fff25bfff17f9ffff)))
            else
            (bif Nat.ble k 167 then
              (bif Nat.ble k 165 then
                0xc00c00c000000000000000303030000030c300000000004900ccc00db01f80000a839e00000000000001e00000f000000030180000006000c000041e0001e0060181e01800018002184f241ea3f781e319e6fff000a8e00c04cbf
                else
                (bif Nat.ble k 166 then
                  0x79e7b8e00000000003aebaa287bdfce7ff600000db49fd36fffffe00000000007fb60000000faaa0fff3fc00000fc0000ea87e7c00001f8c001c9f99d1ffffefffff0001ea3f001e019e6fff6dffff3ffbffff
                  else
                  0x15715715757f57f7df7fffc6c6c6d7d7ffffffff7bdfffffff33377ffffffb6fffffe0aaabaebfe7fffe0db6dfffffcfffffe2aafeff8b5ffff7ffe07e7ffff8efffffff9ffffefffff0dbfffff87ffcfffffff6dffff3ffbffff))
              else
              (bif Nat.ble k 168 then
                0x428428428000a806186380111111002828a28a006319c06db04440892415436f8ff3ca0014514007e000a00920aa800fc03e081500e020a0a807070601819802114198141f81f0e39e61241c038181811184e326dffff3ffbffff
                else
                (bif Nat.ble k 169 then
                  0xe38e380000000000028a28a00e739c06db0000009241547ff8ff3c0000000001fe000000000aa803fc03e000001e00000a80f070000019800014198147f81f1e39e60001c038001801184e32ffffffffffffff
                  else
                  0x57f57f57f57fffffffffffd7d7d7d7ffffffffffffffffffff7777ffffffffffffffeaaabffffffffffeadbfffffffffffffeabfffffabffffffffe67ffffffafffffffffffffffffff1fffffff9fffdfffffffffffffffffffff))))))))
  else 0)
private def tab1_idx (j : Nat) : Nat :=
  (bif Nat.ble j 191 then
  (bif Nat.ble j 63 then
    ((0x21201f1e01011d1c1b0101011a1901181716010115141312010111100f0101010e0d010101010c010b0a09080101070605010101040301010101020101010100 >>> (j*8)) &&& 0xff)
    else
    (bif Nat.ble j 127 then
      ((0x101010140010101013f3e0101013d3c0101013b3a390101383736350134330101013231010101302f2e01012d2c2b2a01012928270126250101012423220101 >>> ((j-64)*8)) &&& 0xff)
      else
      ((0x1530101010152010101014e51504f4e01010b4d4c0801014b4a4901010748470101014645010101044401010101430101010142010101014101010101000101 >>> ((j-128)*8)) &&& 0xff)))
  else
  (bif Nat.ble j 319 then
    (bif Nat.ble j 255 then
      ((0x6c01011d6b6a01010169680101011a6701010101665165640101616362160161605f5e0101155d5c1201015b5a59010111585701010156550101010e54010101 >>> ((j-192)*8)) &&& 0xff)
      else
      ((0x898b8a2e018988878601012d85842a0101838281010129807f0101017c7e517d7c0101797b7a01017978770101747675220174737271010121706f1e01016e6d >>> ((j-256)*8)) &&& 0xff))
    else
    (bif Nat.ble j 383 then
      ((0xa83e0101a7a6a50101a2a4a30101a2a1a001019d9f9e39019d9c9b9a01013899983501019597965195010101939433010193929101018e908f01018e8d8c0101 >>> ((j-320)*8)) &&& 0xff)
      else
      ((0x5101010101aa40010101aaa9010101a7 >>> ((j-384)*8)) &&& 0xff))))
def tab1 : GraphTable := ⟨724,tab1_ver,tab1_ent,tab1_idx,bitsTableFn⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows1 : tab1.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks1 : tab1.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound1 : tab1.Sound := ⟨rows1,masks1⟩
def cs1_3 : List (List Nat) := [[33,20,16],[104,87,82],[161,154,104],[655,518,430],[655,622,306],[649,371,306],[649,514,372],[649,514,432],[649,614,305],[643,372,310],[643,510,371],[643,510,431],[643,606,309],[614,396,305],[587,298,100],[587,298,242],[552,514,372],[552,514,432],[551,292,277],[551,396,305],[547,371,295],[547,510,295],[547,510,371],[547,510,431],[546,294,280],[535,261,84],[535,261,211],[534,399,374],[534,499,305],[534,499,374],[534,499,399],[531,87,82],[531,115,82],[531,351,277],[531,351,306],[531,496,277],[531,496,306],[531,496,351],[528,350,280],[528,351,207],[528,493,280],[528,493,350],[515,381,316],[514,372,310],[510,371,295],[510,371,306],[510,393,306],[509,368,292],[509,368,305],[509,396,305],[508,367,303],[500,405,132],[499,399,374],[497,357,84],[497,357,298],[496,261,211],[496,326,211],[496,326,261],[496,351,277],[496,351,295],[496,351,306],[493,322,277],[493,350,280],[493,350,293],[484,216,206],[484,261,89],[484,295,234],[484,326,100],[484,326,115],[484,326,261],[484,343,132],[484,351,234],[484,351,295],[483,221,210],[483,323,258],[483,323,305],[468,333,232],[468,333,293],[467,332,206],[467,332,234],[467,332,292],[467,332,305],[467,396,206],[467,396,234],[467,396,305],[459,155,84],[457,113,83],[457,258,207],[457,323,207],[457,323,258],[457,323,305],[456,87,82],[456,115,82],[456,216,206],[456,322,206],[456,322,216],[456,322,306],[451,87,82],[451,115,82],[451,115,98],[451,154,115],[451,161,89],[451,161,154],[451,176,100],[451,176,115],[451,350,280],[451,350,293],[451,399,374],[450,104,87],[450,104,98],[450,258,216],[450,295,234],[450,351,234],[450,351,277],[450,351,295],[396,371,306],[393,368,305],[357,298,100],[357,298,242],[351,295,234],[332,292,277],[326,261,84],[326,261,211],[325,221,210],[323,258,207],[322,216,206]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all1_3 : tab1.allCliques 3 = cs1_3 := by decide +kernel
def perm1 : List Nat := [595,4179,4627,651,4235,1099,8267,5131,8715,4739,5187,8771,602,4186,4634,714,4298,1610,12362,5642,12810,4802,5698,12866,665,4249,1113,8281,5145,8729,721,4305,1617,12369,5649,12817,1225,8393,1673,12425,9737,13321,5313,8897,5761,12929,9793,13377,4760,5208,8792,4816,5712,12880,5320,8904,5768,12936,9800,13384]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration1 : (List.range tab1.n).map tab1.get = enumerate perm5 perm1 := by decide +kernel
def tbl1 : Lists := ⟨cs1_3,[]⟩
def c1_0 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r1_0 : List Nat := List.map unfoldDeck [0xe30e2fe2ee34e33e32]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_0 : expanded tab1 tbl1 c1_0 = r1_0 := by decide +kernel
def c1_1 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r1_1 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_1 : expanded tab1 tbl1 c1_1 = r1_1 := by decide +kernel
def c1_2 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r1_2 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_2 : expanded tab1 tbl1 c1_2 = r1_2 := by decide +kernel
def c1_3 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r1_3 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_3 : expanded tab1 tbl1 c1_3 = r1_3 := by decide +kernel
def c1_4 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r1_4 : List Nat := List.map unfoldDeck [0xe3ee3de3ce3be3ae39]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_4 : expanded tab1 tbl1 c1_4 = r1_4 := by decide +kernel
def c1_5 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r1_5 : List Nat := List.map unfoldDeck [0xe45e44e43bf9bf6e42]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_5 : expanded tab1 tbl1 c1_5 = r1_5 := by decide +kernel
def c1_6 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r1_6 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_6 : expanded tab1 tbl1 c1_6 = r1_6 := by decide +kernel
def c1_7 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r1_7 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_7 : expanded tab1 tbl1 c1_7 = r1_7 := by decide +kernel
def c1_8 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r1_8 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_8 : expanded tab1 tbl1 c1_8 = r1_8 := by decide +kernel
def c1_9 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r1_9 : List Nat := List.map unfoldDeck [0x997996995994993992,0x99799c99b99a999998,0x99799ce4b99ae4ae49,0x99ce4be4de4c99ae4a]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_9 : expanded tab1 tbl1 c1_9 = r1_9 := by decide +kernel
def c1_14 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r1_14 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_14 : expanded tab1 tbl1 c1_14 = r1_14 := by decide +kernel
def c1_15 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r1_15 : List Nat := List.map unfoldDeck [0x9b79bc9b6bf796ebf6,0x9b79bc9b6bf9974bf8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_15 : expanded tab1 tbl1 c1_15 = r1_15 := by decide +kernel
def c1_16 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r1_16 : List Nat := List.map unfoldDeck [0xbffbfebfdbfcbfbbfa,0xbffbfebfd994999998]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_16 : expanded tab1 tbl1 c1_16 = r1_16 := by decide +kernel
def c1_17 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r1_17 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_17 : expanded tab1 tbl1 c1_17 = r1_17 := by decide +kernel
def c1_18 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r1_18 : List Nat := List.map unfoldDeck [0xc0ac09e51994993e50,0xc08c07c06c05c04c03,0xc0bc0ac09994999998]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_18 : expanded tab1 tbl1 c1_18 = r1_18 := by decide +kernel
def c1_19 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r1_19 : List Nat := List.map unfoldDeck [0xe55e54e53994999998]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_19 : expanded tab1 tbl1 c1_19 = r1_19 := by decide +kernel
def c1_26 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r1_26 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_26 : expanded tab1 tbl1 c1_26 = r1_26 := by decide +kernel
def c1_27 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r1_27 : List Nat := List.map unfoldDeck [0x9d89d79d6c05c04c03,0x9d89d79d6bfcbfbbfa]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_27 : expanded tab1 tbl1 c1_27 = r1_27 := by decide +kernel
def c1_28 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r1_28 : List Nat := List.map unfoldDeck [0x9e09dfe5abfcbfbe59,0x9e09dfe5abfcbfbbfa]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_28 : expanded tab1 tbl1 c1_28 = r1_28 := by decide +kernel
def c1_35 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r1_35 : List Nat := List.map unfoldDeck [0x9e59e49e3c05c04e5c,0x9e59e49e3e5fe5ee5d,0x9e59e49e3c05c04c03]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_35 : expanded tab1 tbl1 c1_35 = r1_35 := by decide +kernel
def c1_40 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r1_40 : List Nat := List.map unfoldDeck [0x9b79bc9b69b59b39b2,0x9b79bc9b69bb9b99b8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_40 : expanded tab1 tbl1 c1_40 = r1_40 := by decide +kernel
def c1_41 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r1_41 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_41 : expanded tab1 tbl1 c1_41 = r1_41 := by decide +kernel
def c1_42 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r1_42 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_42 : expanded tab1 tbl1 c1_42 = r1_42 := by decide +kernel
def c1_43 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r1_43 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_43 : expanded tab1 tbl1 c1_43 = r1_43 := by decide +kernel
def c1_44 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r1_44 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_44 : expanded tab1 tbl1 c1_44 = r1_44 := by decide +kernel
def c1_45 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r1_45 : List Nat := List.map unfoldDeck [0x9c59c49c39c69c29c0,0x9c59c49c39c69c19c0,0x9c59c49c39c29c19c0,0x9cc9cb9ca9c99c89c7,0x9c59c49c39c69c29c1]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_45 : expanded tab1 tbl1 c1_45 = r1_45 := by decide +kernel
def c1_49 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r1_49 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_49 : expanded tab1 tbl1 c1_49 = r1_49 := by decide +kernel
def c1_50 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r1_50 : List Nat := List.map unfoldDeck [0x9d89d79d69c99d49d9,0x9d89d79d69c99c09d9,0x9d89d79d69d49c09d9,0x9d89d79d69db9da9d3,0x9d89d79d69d59d49d3,0x9d89d79d69db9c79d3,0x9d89d79d69da9c79d3,0x9d89d79d69c99d49c0,0x9d89d79d69db9da9c7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_50 : expanded tab1 tbl1 c1_50 = r1_50 := by decide +kernel
def c1_51 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r1_51 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_51 : expanded tab1 tbl1 c1_51 = r1_51 := by decide +kernel
def c1_56 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r1_56 : List Nat := List.map unfoldDeck [0x9e59e49e39d59d49d3,0x9e59e49e39e89e79e6]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_56 : expanded tab1 tbl1 c1_56 = r1_56 := by decide +kernel
def c1_60 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r1_60 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_60 : expanded tab1 tbl1 c1_60 = r1_60 := by decide +kernel
def c1_61 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r1_61 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_61 : expanded tab1 tbl1 c1_61 = r1_61 := by decide +kernel
def c1_62 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r1_62 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_62 : expanded tab1 tbl1 c1_62 = r1_62 := by decide +kernel
def c1_65 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r1_65 : List Nat := List.map unfoldDeck [0x9e59e49e39ee9ed9ec,0x9e59e49e39f19f09ef]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_65 : expanded tab1 tbl1 c1_65 = r1_65 := by decide +kernel
def c1_68 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r1_68 : List Nat := List.map unfoldDeck [0x9e59e49e3e6ee6de6c,0xe65e64e63e62e61e60,0xe65e64e63e68e67e66,0xe65e64e6ae68e67e69,0xe65e64e6ae62e61e6b]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_68 : expanded tab1 tbl1 c1_68 = r1_68 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done1 := [r1_0,r1_1,r1_2,r1_3,r1_4,r1_5,r1_6,r1_7,r1_8,r1_9,r1_14,r1_15,r1_16,r1_17,r1_18,r1_19,r1_26,r1_27,r1_28,r1_35,r1_40,r1_41,r1_42,r1_43,r1_44,r1_45,r1_49,r1_50,r1_51,r1_56,r1_60,r1_61,r1_62,r1_65,r1_68].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front1 : census tab1 tbl1 choices = done1 := by
  have eq : choices = [c1_0,c1_1,c1_2,c1_3,c1_4,c1_5,c1_6,c1_7,c1_8,c1_9,c1_14,c1_15,c1_16,c1_17,c1_18,c1_19,c1_26,c1_27,c1_28,c1_35,c1_40,c1_41,c1_42,c1_43,c1_44,c1_45,c1_49,c1_50,c1_51,c1_56,c1_60,c1_61,c1_62,c1_65,c1_68] := by rfl
  unfold census done1
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j1_0,j1_1,j1_2,j1_3,j1_4,j1_5,j1_6,j1_7,j1_8,j1_9,j1_14,j1_15,j1_16,j1_17,j1_18,j1_19,j1_26,j1_27,j1_28,j1_35,j1_40,j1_41,j1_42,j1_43,j1_44,j1_45,j1_49,j1_50,j1_51,j1_56,j1_60,j1_61,j1_62,j1_65,j1_68]
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
private def tab2_ver (i : Nat) : Nat :=
  (bif Nat.ble i 383 then
  (bif Nat.ble i 191 then
    (bif Nat.ble i 63 then
      ((0x8b40a8c22d045c08b40a7084d10a321340a8c84d109c21340a7014d02a305340a71221a64448865a1122194c448869831221868c4886133122196144886195122182d448865071221845c48860a71141a2c445065311141a0cc4506133114190d445060b51141909c45060a70a4194c429061330a4182d429060a71205a60c48165851205865448165071205845c48160a71045a0cc4116435104582d441164271045829c0916133024582d409160a71109a21c44265071109a05c44261171109909c44260a70a09941c28261170a09829c40a68171029909c40a60a70229845c08a60a70849909c21260a70149829c >>> (i*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 127 then
        ((0x9940c4c26504cc09940b50265029c6425084d90940536424c851909305464248871909141c64248171909045c64244271909029c2c24604cb0908532c245850b0906542c245070b09045c2c240a71829405360a4c151829205c60a44271829029c0ca4214c32906540ca41170329029c21a4444c869031321a4435086902d421a44270869029c05a40c4c16902d405a40a7110d22234434508d10d20634434118d10d10a344340a8d10d221c4434507110d205c4434117110d109c44340a70a0d14232834118ca0d02a328345070a0d045c28340a7102d206340b4428d02d02a340b4817102d109c40b40a7022d0463 >>> ((i-64)*30)) &&& 0x3fffffff)
        else
        ((0x4584833116104cc4584435116102d445844271161029c2984540ca61050b29840c4ca6114c429841330a6102d429840a71a05440b6815084da0540536814d031a05260c6814c851a0516146814c151a05065468148871a05141c68148171a05045c68144271a05029c4c14a02d30518134c14214d305260c4c14585130506544c145071305045c4c140a71845408b6115014d845308c6114833184530546114435184502d461148171845109c61140a70345088b0d14214c345068c0d14133034506540d140b50345045c0d140a71065210b4194444d06503134194833106510d441940b51065109c41940a70265050b >>> ((i-128)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 255 then
      ((0x6884c851a2116146884c151a21065468844351a2102d468848871a21141c68848171a21045c68844271a21029c4c84a10d32118834c84a02d321088b4c84604d32108534c84991132116844c845311321260c4c841a3132104cc4c84585132106544c840b51321141c4c841171321029c65050a0d941408b6505014d941328465048b1194114c46504c23194120cc6504133194130546504435194102d465048171941109c65040a70b4118832d04222cb4108532d045a10b4114c42d041a30b4104cc2d041950b4102d42d041170b41029c45848c0d16115034584842d161050b4584444d161031345848b1116114c4 >>> ((i-192)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 319 then
        ((0xd220a8c34886540d221170348829c41a28465068a0e141a24469068831a41a2438906882e241a2444d068831341a2428d06882a341a2435106882d441a24271068829c09a2146426884e109a20c6826882e209a20c4c26882a309a20b50268829c4832988520c96224832198920c94234832118d20c82a34832507120c845c48320a7104ca0e14132438904c82e24132428d04c82a34132427104c829c0932138424c82e209320a8c24c829c6885110da2142836885102da21408b6885084da2140536884d111a2126446884ca11a21168468848b11a2114c46884d031a21260c6884c231a21068c68848331a2104cc >>> ((i-256)*30)) &&& 0x3fffffff)
        else
        ((0x68231065a08b42168229885a08c21a68230169a08b22268225889a08b06268221989a08c2136823014da08a2236822508da08a0636822118da0890a368220a8da08b2146822c151a08a21c68225071a08a05c68221171a08909c68220a71308a8194c229885308981a4c22216930896224c22198930898134c22214d30894234c22118d30882a34c22585130886544c225071308845c4c220a71848c0996122c285848a0e161230169848b0626122438984882e26123014d848a0636122428d84882a36122c151848a05c61224271848829c0d22226434886a10d221384348885a0d22198834882e20d22214c3488463 >>> ((i-320)*30)) &&& 0x3fffffff))))
  else
  (bif Nat.ble i 575 then
    (bif Nat.ble i 447 then
      ((0x29301384a4c02e229300a8ca4c029c69031305a40b50169029c05a40c2c26902cc09a40970269030329a40b10a69021c29a40c28369028c0da4095036903022da40a10b6902142da40c0536902444da4083136902ca11a40a2c469025311a40b08c69028331a4084cc6902c151a4090d469020b51a40a05c69024271a40829c4d02a305340a7014d02630934097024d022329340870a4d02620d34095034d02222d340850b4d02214d34083134d025a1134094c44d021a3134084cc4d02195134082d44d021171340829c49829c05260970249821c2926095034982142d26083134982531126084cc49820b51260829c >>> ((i-384)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 511 then
        ((0x2d201988b4802e22d20214cb4804632d200a8cb4806542d201170b48029c45a08c61168151845a08b8116814e045a08465168051945a0838516804e145a04469168031a45a0438916802e245a0444d168031345a0428d16802a345a0435116802d445a04271168029c29a05460a6814e029a01464a6804e129a00c68a6802e229a00c4ca6802a329a00b50a68029c48b0998122c16a048b0538122c262148b01a8522c04e148b0588922c066248b00b8922c142348b0118d22c02a348b0507122c045c48b00a7114c22e04530538114c20e14530138514c10e245300b8914c10a345300a8d14c109c45300a70a4c14e0 >>> ((i-448)*30)) &&& 0x3fffffff)
        else
        ((0x68a0818da28046368a0428da2802a368a0c851a28305468a08871a28141c68a08171a28045c68a04271a28029c4ca0a16132818984ca0998132816a04ca0538132828194ca0226532826214ca01a8532804e14ca06069328085a4ca0588932806624ca00b8932818134ca0214d32814234ca0118d32802a34ca0585132806544ca05071328045c4ca00a7194842986520ca8194822e06520538194840996520c28594820e165201385948405a6520c18994810e265200b8994840536520818d94810a365200a8d948305465208171948109c65200a70b4818982d205a80b4814e02d202264b4806a12d201384b48085a >>> ((i-512)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 639 then
      ((0x4d10620d34415034d10222d344050b4d10214d34403134d10118d34402a34d105a1134414c44d101a3134404cc4d10195134402d44d101171344029c49909c2126417104990546126414e049909c0526407114990146526404e149905c09264070a49900c6926402e24990540d264050b49900c4d26402a34990531126404cc49900b51264029c68a11161a28429868a0d181a28266068a0ca81a2816a068a08b81a2814e068a11065a28409968a0d085a28262168a0c285a2806a168a08385a2804e168a10869a28405a68a0c889a28162268a0c189a28066268a04389a2802e268a1084da28405368a0888da281423 >>> ((i-576)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 703 then
        ((0x69101465a4430a169108385a4404e169110b09a44330269105c09a4440ca6910c429a44070a69110169a44111a69100c69a44306269104389a4402e269110a0da4423036910540da44408b6910842da44050b6911014da44111369100c4da4420636910428da4402a36910ca11a4422c469105311a44308c69108331a4404cc6910c151a4410d469100b51a44205c69104271a44029c4d10a32134427084d10634134417104d10626134415184d105a8134414e04d10a30534427014d10234534407114d10226534405194d101a8534404e14d10630934417024d102329344070a4d102169344031a4d10198934402e2 >>> ((i-640)*30)) &&& 0x3fffffff)
        else
        ((0x69111321a44350869109c21a4442d06910cc41a44171069110a61a44231869105461a4432a069108b81a4414e069111305a44350169109c05a4440d16910c445a44071169110265a442119 >>> ((i-704)*30)) &&& 0x3fffffff)))))
private def tab2_ent (k : Nat) : Nat :=
  (bif Nat.ble k 170 then
  (bif Nat.ble k 84 then
    (bif Nat.ble k 41 then
      (bif Nat.ble k 20 then
        (bif Nat.ble k 9 then
          (bif Nat.ble k 4 then
            (bif Nat.ble k 1 then
              (bif Nat.ble k 0 then
                0xfff000000000000ff00000000f0000ff00000000f80000780007000f0000c038006010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0)
              else
              (bif Nat.ble k 2 then
                0xfff00000000000ff0000000f00000ff00000007c000078000e000f0003007001808000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 3 then
                  0xe00000030000200e0000060007000e00c003020102000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0xfff0000000000ff000000f000000ff0000003e000078001c000f000c00e00604000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 6 then
              (bif Nat.ble k 5 then
                0x1f800000f0001801f80001e000f001c03c00c180c1000000000000000000000000000000000000000000000000000000000000000000000
                else
                0xfff000000000ff00000f0000000ff000001f0000780038000f003001c0182000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 7 then
                0x7fc0000fc0070007f8001f000f003803c0307030800000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 8 then
                  0x3f000000fc003800700fc0387000e060181c18c03042309f81c719900000000000000
                  else
                  0xfff00000000ff0000f00000000ff00000f8000780070000f00c0038061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          else
          (bif Nat.ble k 14 then
            (bif Nat.ble k 11 then
              (bif Nat.ble k 10 then
                0x3ffc003fc0f00007f800f800f007003c0c0e0c400000000000000000000000000000000000000000000000000000000000000000000
                else
                0xffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000)
              else
              (bif Nat.ble k 12 then
                0x7fffffffffffff
                else
                (bif Nat.ble k 13 then
                  0xfc703803cc3034800000000000000000000000000030fc0000c38027004c0c3024000000000000000000000000000000070060400000000
                  else
                  0xe00e00e00e0000c0c0c0c0088880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 17 then
              (bif Nat.ble k 15 then
                0x38e0700330c0a40000000000000000000000000000c03f000307010e023030c1200000000000000000000000000000000e018200000000
                else
                (bif Nat.ble k 16 then
                  0xe000001c01c01c0c0003030308044400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c0090581612140000000000000000000000041080000
                  else
                  0x1c0e000c301200000000000000000000000000003000fc00c0e081c10c0c309000000000000000000000000000000001c06100000000))
              else
              (bif Nat.ble k 18 then
                0x1c01c00000380383030000c0c44022000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033c06c27098d8a0000000000000000000000030c40000
                else
                (bif Nat.ble k 19 then
                  0xc0c000018c000440024000cc0280000000000000000000000006060018c0088024033028000000000000000000000000000000000000000000f03c633cc0000000000000000000000
                  else
                  0x1c0000c010000000000000000000000000000000003f0001c003803000c0800000000000000000000000000000000381880000000)))))
        else
        (bif Nat.ble k 30 then
          (bif Nat.ble k 25 then
            (bif Nat.ble k 22 then
              (bif Nat.ble k 21 then
                0x380380380000070c0c0c0003222010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f0380e06061000000000000000000000000e320000
                else
                0xc0c0c0003fc63003c4403c903ccc03a84000000000000000000000098001fd803c807903b00e840000000000000000000000000000000000000000000fc39cc32000000000000000001ffff)
              else
              (bif Nat.ble k 23 then
                0x38061000000000000000000000000000000000000000e0c4000000000000000000000000000000000000000000000007e38e6680000000000000
                else
                (bif Nat.ble k 24 then
                  0x70070070070000303030300111100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3f3f3f3f0039ce703bbb836d8333305500000000000000000000000679f80267037706d84cc1500000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 27 then
              (bif Nat.ble k 26 then
                0x3ffc7f9e00000000000000000000000000000000000003f1f380000000000000000000000000000000000000000000001f81c719900000000000000
                else
                0xf65858754a000000000000348000000000000000000000000006f30da00000000ac2a000018612000000000068018400)
              else
              (bif Nat.ble k 28 then
                0xb0b0b0b005294a0000000000000000049200000000000000000000000000000000000000000000000a030c302849000000000000000000000000000000000000000000009200000000000
                else
                (bif Nat.ble k 29 then
                  0x9a6260aa50000000000000a40000000000000000000000000010cc25000000005315000006189000000000014006200
                  else
                  0xb0004c4c4ca014a500000000000000002049000000000000000000000000000000000000000000000021c0030c8604800000000000000000000000000000738000000494040900000000090))))
          else
          (bif Nat.ble k 35 then
            (bif Nat.ble k 32 then
              (bif Nat.ble k 31 then
                0x2402402400000a0a0a0000000000000000000000066601b600000000000000000010090008280000000000000ccc1b60000000000000000000000081210a00000000000248940000000000000000000000000000000000
                else
                0x1818010800000000000012000000000000000000000000000003008000000000c0800001864800000000002001900)
              else
              (bif Nat.ble k 33 then
                0x4c4c0003035280108000000000000000120480000000000000000000000000000000000000000000001430c00351204000000000000000000000000000000c400000036a024080000000068
                else
                (bif Nat.ble k 34 then
                  0x240240009039030a0a00a1a100000000000000000000066019ec090000000000001e30048240c0a2840000000000006033c09000000003cc000000000003481ea100000000000507420000000000000000001f80001880320007
                  else
                  0x1100000000000000000000000000003301400000000000000000000010000000000000000000cc1400000000000000000000000000c0800000000000610000000320000000000000000000000)))
            else
            (bif Nat.ble k 38 then
              (bif Nat.ble k 36 then
                0x303030000084200000000000000000009200000000000000000000000000000000000000000000000000c30c00092000000000000000000000000000000000000000000012400000000000
                else
                (bif Nat.ble k 37 then
                  0x9039039030006d8a1a1a10054000000000000000000000199801240000000000007e1c92001b62a0150000000000000130024000000001c3000000000000036c054000000000000b028000000000000000000000007e701cc0000
                  else
                  0x1110e00000000000000000000000003330c548000000000000000000000e000000000000000004c31480000000000000000000000003f07000000000003860000000c40000000000000000000000))
              else
              (bif Nat.ble k 39 then
                0x6d86d86d86d800054545454000000000000000000000000000000000000000000000006db6c0015540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 40 then
                  0xeeee00000000000000000000000000cccc0aa000000000000000000003f000000000000000000b302a000000000000000000000000fc03800000000001c180000003080000000000000000000000
                  else
                  0x7eee000eaa80001a80000000000000000000000000000007ec01b400000782a000006c1400000001a000c4))))))
      else
      (bif Nat.ble k 62 then
        (bif Nat.ble k 51 then
          (bif Nat.ble k 46 then
            (bif Nat.ble k 43 then
              (bif Nat.ble k 42 then
                0x777700000aaaa000000154000000000000000000000000000000000000000000000000000000018db00028a80000000000000005280000005140000000015000005000
                else
                0x1b61b61b61b6000000000000000004a4a4a4a000000000000000000000000000000030d86d800000000925250000000000000000000000500a28a0000000000000000108a00000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 44 then
                0x1110001554000054000000000000000000000000000000012004a00000041500000120a00000000500022
                else
                (bif Nat.ble k 45 then
                  0x700888000a055500000042a000000000000000000000000000000000000000000000000000000026048008614000000000000000a8400000f0c20000180042800010801
                  else
                  0x1b6000c09c09c090000000000003334a00a1a1a1000000000000000000000fc02480071860702400000131450d0800000000000000fc1201d22808610000000000000009a221000000000b000000000000480a000480182060108)))
            else
            (bif Nat.ble k 48 then
              (bif Nat.ble k 47 then
                0x505050000000000000000002108000000490000000000000000000000000414000000000010800004900000000000000000000024000005000000000008000a0000000804000000000000000000000000
                else
                0x8800000055000000000280000000000000000000000000000000000000000000000000000000001200005140000000000000000050000000a28000000002800000a000)
              else
              (bif Nat.ble k 49 then
                0xc09c090002402400000000000330cca1a100141400000000000000000000f0091b0018c0120900000006cc00a0a000000000000003006c0228861014000000000000003648140000000014000000000001b01401230060c080610
                else
                (bif Nat.ble k 50 then
                  0x505005252000000000000000084063000001212000000000000000000000000514800000000006300002120000000000000000000091800005200000000003000240000003008000000000000000000000000
                  else
                  0x2402402400000000000000000ccc001414140000000000000000000000000036c0000024800000000038022800000000000000000003800000514500000000000000000005400000000000000000000000000006d800070000000))))
          else
          (bif Nat.ble k 56 then
            (bif Nat.ble k 53 then
              (bif Nat.ble k 52 then
                0x52525200a8000000000000000318c0c00000248400000000000000000000001502a000000000260c0000484000000000000000000036c00000a80000000001c00050000000c010000000000000000000000000
                else
                0xa8a8a8a800000000000000000c6318000000492000000000000000000000002aa8000000000059800000920000000000000000000fc000000700000000000e0001800000030020000000000000000000000000)
              else
              (bif Nat.ble k 54 then
                0xfff0003fc0003c00000000000000000000000000000001fe01f000003c0e000001e1800000000e0019
                else
                (bif Nat.ble k 55 then
                  0xfff000003fc000000f000000000000000000000000000000000000000000000000000000000033f0001b80000000000000001580150000d800a00000380000302
                  else
                  0x3f3f3f3f07777000000000002d6b58000000000555500036d8aa00000000033cfcb70000000ab58000000155400b654000000001436c00000014540000025800004a000000000028a0120006d8a816502820)))
            else
            (bif Nat.ble k 59 then
              (bif Nat.ble k 57 then
                0x490490490490000000000000000005050505000000008888000000000000000000008241240000000008282800001110000000000000000051450000002480000000004500012000000140040000000000000000000000000
                else
                (bif Nat.ble k 58 then
                  0x700000000c00000001000000000000000000000000000000000000000000000000000000000004c00002400000000000000002a002a00012001400000400000404
                  else
                  0x3f00c0c0c070888000000000058294a00000000050aaa001892254000000000cc30148000000154a00000002aa80148a800000000498900000004928000004a000009400000000009240240031225028a09040))
              else
              (bif Nat.ble k 60 then
                0x490002122122120000000000000000500121212000000081110000000000000000000041088480000000020909000002220000000000000001404920000010900000000011200024000000480080000000000000000000000000
                else
                (bif Nat.ble k 61 then
                  0xc0c0000000880000000000000a50000000000000aa000002400500000000003000020000000060000000000c00002010000000000a2400000000a2800000090000012000000000014500480048050041014080
                  else
                  0x2122120004844840000000000000001212002828000000110220000000000000000000202412100000000201414000010440000000000000004920280000024200000000042800088000000a00100000000000000000000000000)))))
        else
        (bif Nat.ble k 73 then
          (bif Nat.ble k 67 then
            (bif Nat.ble k 64 then
              (bif Nat.ble k 63 then
                0x48448448400092000000000000000028282800c000000022204000000000000000000049002480000000045006000002408000000000000000a28a0000000490000000000a8000140000003000200000000000000000000000000
                else
                0x920920920920000000000000000000c0c0c0c0000000004444000000000000000000009249000000000009860000000488000000000000003f000000000038000000000070000060000000c000400000000000000000000000000)
              else
              (bif Nat.ble k 65 then
                0xfc703803cc30348f65858754a7eeefffeaabff49abf0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5f0060469af84dd
                else
                (bif Nat.ble k 66 then
                  0xfff00000000000ff0000000f00000ff00000007c000078000e000f00030070018081c703800cc30148165858154a0eee1ff2aa8fd48a9f0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5f0060469af84dd
                  else
                  0x1ffe3f00ff3c1ec1ffe7e1fef0fff1ff3ffcfdecfdfcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffe07867dffe6ff)))
            else
            (bif Nat.ble k 70 then
              (bif Nat.ble k 68 then
                0xe00e00000000000c0c000000088000b0b0000000a50000770007e00aa000f02400501800000000000000000000000000000000000000000028c30000a24036c06f0a28364c009058161214fa3f73bff451b495fc8050641094697
                else
                (bif Nat.ble k 69 then
                  0xfff0000000000ff000000f000000ff0000003e000078001c000f000c00e00604007e3f000f3c06c007e7e01ef00ff03f03fc3c6c3cfcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffe07867dffe6ff
                  else
                  0xe00e00000000000c0c000000088000b0b0000000a50000770007e00aa000f0240050181f800000f0001801f80001e000f001c03c00c180c128c30000a24036c06f0a28364c009058161214fa3f73bff451b495fc8050641094697))
              else
              (bif Nat.ble k 71 then
                0x7fffe00fff07e007fff81ff80ff03f03fc3c7e3cffffffc0fffe3ffc7fcfff3f7ffffffffffffffffffffffffffffffffc7e77fffffff
                else
                (bif Nat.ble k 72 then
                  0xfc0fc0fc0000000f0f0f00000ccc00fcfcfc0000f7bc007ff807fc0fff00fc36c07e1c0000000000000000000000000000000000000000003ff3cf00ff6c3ffc7fcfff3f7fc0fc7f1f9f9efffffffffffffffffed87e771cdffff
                  else
                  0xfff000000000ff00000f0000000ff000001f0000780038000f003001c018200003fe0003f00e00007f800f800f007003c0c0e0c40ffffc003fe07fc0fc03f070fff1f9fe7e3e73fcfbdcf607e38e66ffc7e77fffffff))))
          else
          (bif Nat.ble k 78 then
            (bif Nat.ble k 75 then
              (bif Nat.ble k 74 then
                0xfc0fc0fc0000000f0f0f00000ccc00fcfcfc0000f7bc007ff807fc0fff00fc36c07e1c007fc0000fc0070007f8001f000f003803c030703080f3cf00036c07fc0fc03f070fc01c1f0783863fcfbdcf607e38e66ed87e771cdffff
                else
                0x3ffc003fc0f00007f800f800f007003c0c0e0c40ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffff)
              else
              (bif Nat.ble k 76 then
                0xff8ff8ff8ff8000fcfcfcfc00eeee0ffffffff00fffff07fff87ff8ffff0ff3ffc7f9e00000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffff
                else
                (bif Nat.ble k 77 then
                  0x920920920920000a8a8a8a800eeee0c0c0c0c000c63180444404920cccc0aa3ffc7f9e92490002aa803f098600059804880920b302a3f1f380000000000000000000000000000000000000000000000000000007fffffffffffff
                  else
                  0xff8ff8ff8ff8000fcfcfcfc00eeee0ffffffff00fffff07fff87ff8ffff0ff3ffc7f9e00003ffc003fc0f00007f800f800f007003c0c0e0c400000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 81 then
              (bif Nat.ble k 79 then
                0x920920920920000a8a8a8a800eeee0c0c0c0c000c63180444404920cccc0aa3ffc7f9e92490002aa803f098600059804880920b302a3f1f380ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000
                else
                (bif Nat.ble k 80 then
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 82 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000
                else
                (bif Nat.ble k 83 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
                  else
                  0x1ff1ff1ff1ff003f3f3f3f0777700ffffffff07ffff87fff8fff0ffff3fc7ff9feffc703803cc3034800000000000000000000000000030fc0000c38027004c0c3024000000000000000000000000000000070060400000000)))))))
    else
    (bif Nat.ble k 127 then
      (bif Nat.ble k 105 then
        (bif Nat.ble k 94 then
          (bif Nat.ble k 89 then
            (bif Nat.ble k 86 then
              (bif Nat.ble k 85 then
                0x1ff1ff1ff1ff003f3f3f3f0777700ffffffff07ffff87fff8fff0ffff3fc7ff9fef000000000000000f65858754a7eeefffeaabff49abc000000000000000000000006f30da7edffb5fac2a7beaf86126df580000069af84dd
                else
                0xb0b0b0b005294a077770fff0aaaa3fc492154ffc703803cc30348f65858754a7eeefffeaabff49abc00000000000000000000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 87 then
                0x3f03f03f00000f0f0f003330000ffffff003fff807ff81ff00fff0fc0ff87e7038e0700330c0a4165858154a0eee1ff2aa8fd48a9cc03f000307010e023030c1223304a26c9e94bac2a7beaf86126df58e018228a784dd
                else
                (bif Nat.ble k 88 then
                  0xe000001c01c01c0c0003030308044400b0b0b0b005294a077770fff0aaaa3fc492154f1c703800cc30148165858154a0eee1ff2aa8fd48a9c000000000000000000000004c0090581612140000000000000000000000041080000
                  else
                  0x3f03f03f00000f0f0f003330000ffffff003fff807ff81ff00fff0fc0ff87e70000000000000001ffe7e1fef0fff1ff3ffcfdecfdc0000000000000000000000033fc6f27e9edebff3f7ffffe79b7fff8000003cf7e6ff)))
            else
            (bif Nat.ble k 91 then
              (bif Nat.ble k 90 then
                0xb0b0fcfcfca53def777ffffffaafffffe4db57ff1ffe3f00ff3c1ec1ffe7e1fef0fff1ff3ffcfdecfde8c30000a24036c06f0a283600000000000000fa3f73bff451b495fc8050600014697
                else
                0x70070000000303000110000003f3f0000738003b801b0003301401f81e30001c0e000c3012001e1e0063007701b00cc146c3cc3000fc00c0e081c10c0c309003c0300e060610f031cc33e79b7fff81c0610c33e6ff)
              else
              (bif Nat.ble k 92 then
                0x1c01c00000380383030000c0c44022b0b0fc3c3ca53c63777bbffdbaaf33fd64db57ff007e3f000f3c06c001e1e0063007701b00cc146c3ce8c30000a24036c06f0a283633c06c27098d8a0a0310833451b495fc8050630c54697
                else
                (bif Nat.ble k 93 then
                  0x70070000000303000110000003f3f0000738003b801b0003301401f81e3000000000000000001f9f8073807701b00cc147e3cc00000000000000000000000003f0380e060610fc39cc33ffffffff8000000e33ffff
                  else
                  0xfcfcfc3f3ff7bc73fffbbffdbfff33fd76dfffff007fffe00fff07e001f9f8073807701b00cc147e3cfff3cf00ff6c3ffc7fcfff3f000000000000000fc39cc33ffffffffed87e70001ffff))))
          else
          (bif Nat.ble k 99 then
            (bif Nat.ble k 96 then
              (bif Nat.ble k 95 then
                0x920920000000a8a8000ee00000000000000000000000000000000001f81e3004924800aaa07e000000000000000000000007e3cffa28a00ff6c3c907a8fff3f7a80fc741d1f9e000000001ffffffff80000000000000
                else
                0x380380380000070c0c0c0003222013c3c3c3f00318c703bbb836d8333305536dc7f9e00003fe0003f00e00000000000000000000000000000f3cf00036c07fc0fc03f07003f0380e06061000000000000000006d87e70e320000)
              else
              (bif Nat.ble k 97 then
                0x920920000000a8a8000eec0c0c0003fc63003c4403c903ccc03a8401c0182004924800aaa07e98001fd803c807903b00e84703080a28a00036c04900a803f070a801c140503860fc39cc32000000000000000001ffff
                else
                (bif Nat.ble k 98 then
                  0x3f3f3f3f0039ce703bbb836d833330553ffc7f9e00003ffc003fc0f00000000000000000000000000000ffffff03ffc7ff8ff03fc780000000000000000000000000000007fffff80000000
                  else
                  0x920920920920fffa8a8a8a8ffeeeef000000000000000000000000000000003ffc7f9e92493ffeaabffff00000000000000000000003f1f380ffffff03ffc7ff8ff03fc78fff1f9fe7e3e7000000000000000007ffffffffe0000)))
            else
            (bif Nat.ble k 102 then
              (bif Nat.ble k 100 then
                0xfff00000000ff0000f00000000ff00000f8000780070000f00c000000000003ffc003fc0f00007f800f800f007003c0c000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf6000000007fffffffffffff
                else
                (bif Nat.ble k 101 then
                  0xfff00000000ff0000f00000000ff00000f8000780070000f00c003806100003ffc003fc0f00007f800f800f007003c0c0e0c40ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffff
                  else
                  0x920920920920fffa8a8a8a8ffeeeef3f3f3f3f0039ce703bbb836d833330550000000092493ffeaabffff679f80267037706d84cc1500000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 103 then
                0xfff00000000ff0000f00000000ff00000f8000780070000f00fffc7f9e00003ffc003fc0f00007f800f800f007003c0ff1f380ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf7f81c719900000000000000
                else
                (bif Nat.ble k 104 then
                  0xffffffffffffffffffffffffffffff0000000000000000000000000000000000000000fffffffffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000fffffffffffffffffffffffffffffffffffffc00003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000)))))
        else
        (bif Nat.ble k 116 then
          (bif Nat.ble k 110 then
            (bif Nat.ble k 107 then
              (bif Nat.ble k 106 then
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000003fffffffffffffffffffffff80000000000000000000000000000007fffff80000000
                else
                0x1ff1ff1ff1ff003f3f3f3f07777004f4f4f4f02d6b587fff8fff0ffff3fc36d9fef038fc7fc33cfcb7f65858754a000000000000348000500f3cf1436d8ffb3f3cfdbef30da00000000ac2a000018612000006d9fbe8018400)
              else
              (bif Nat.ble k 108 then
                0xfff1ff1ff1ff1ffff3f3f3f3ff777700b0b0b0b005294a000000000000000004920000fffffffffffffff0000000000000000000000000000a030c302849000000000000000000000000000000000000000000009200000000000
                else
                (bif Nat.ble k 109 then
                  0x1ff1ff1ff1ff003f3f3f3f07777004f4f4f4f02d6b587fff8fff0ffff3fc36d9fef038fc7fc33cfcb700000000007eeefffeaabfc01abc500f3cf1436d8ffb3f3cfdb8000007edffb5f00007beae00006df586d9fb81ae00dd
                  else
                  0xfff1ff1ff1ff1ffff3f3f3f3ff77770000000000000000077770fff0aaaa3fc000154fffffffffffffffff65858754a7eeefffeaabff49abc0000000000018db33f28a9bef30da7edffb5f00000000000000000000153e9ae0000)))
            else
            (bif Nat.ble k 113 then
              (bif Nat.ble k 111 then
                0x1b01b01b000005050500333000003030300021080199804900fff0fc02487e70000c06c004141309a6260aa502220492aa8fca4a9c00000c30002400d8050c3c990cc250240a94b5315086ae618924b580487994a6624d
                else
                (bif Nat.ble k 112 then
                  0x1ff1ff01b01b01b3f3f05050577333b0004c4c4ca014a5071110e490aaaa3fe049154f1ffeff6cff7d5ff165858154a02220492aa8fd48a9e1c0030c860490c923528a9ba3304a0240a94b00007380000004940409153a8a60090
                  else
                  0x1b01b01b000005050500333000003030300021080199804900fff0fc02487e70000c06c0041413000000000003330493ffcfc00fdc00000c30002400d8050c3c98000000360adeb00000c7fe000036bf80487980f6006f))
              else
              (bif Nat.ble k 114 then
                0x1ff1ff01b01b01b3f3f05050577333000000000000000077199fe49aafffffc00057ff1ffeff6cff7d5ff1ffe7e1fef03330493ffcfdecfdc0000000000036cdef5aebffb3fc6f0360adebfa3f003ff451b001f80057fbcf74607
                else
                (bif Nat.ble k 115 then
                  0x3330000e8e8e8003def00000000000fff0fc00000000000000000000131d74741fef00000003ffcfc000003000a280c0d80000000c3c9b2a86f00000debfa3f73bfe0000000000000000000000
                  else
                  0x1b01b01b0000000505050000333004c4c000303528010911801240aaf00fc1204d61c0036db60055507e001e1e006300000000000006c001430c0035120424c054aeb3f003c03000000000a030c401451b36a0240d670c014668))))
          else
          (bif Nat.ble k 121 then
            (bif Nat.ble k 118 then
              (bif Nat.ble k 117 then
                0x240240009039030a0a00a1a1003220000e82828003c6366019ec0900f000c000001e30048240c0a284121d14141e636033c093c00c0003cc3000a280c0db481ea10c30932a86f50742d8a0a03108000000001f80001880320007
                else
                0x1b01b01b0000000505050000333000000000000000000199801240fff00fc00007e1c0036db60055507e001f9f807380000000000007e00000000000000036c054fff3f003f03800000000fc380001ffff80000007e70e01ff00)
              else
              (bif Nat.ble k 119 then
                0x333eee8e8e83f3ff7bc73800000000fff00fc001f800000000000000007edd1f9ffe738000000fc03c07e003fa28a3fff6dc000000fff3f7abfff80001f9e0fc39cc01ffffffe00038000e01fff8
                else
                (bif Nat.ble k 120 then
                  0x70070000000303000000000003f3f0000738003b801b0000000001f81e30000001c0000c00001f9f8073807701b0000007e3cc000003f0001c00380300000003f0380e060000fc39cc01ffffffff8038188e33ffff
                  else
                  0x70070000000303000110000003f3f0000738003b801b0003301401f81e30000001c0000c01001f9f8073807701b00cc147e3cc000003f0001c003803000c0803f0380e060610fc39cc33ffffffff8038188e33ffff)))
            else
            (bif Nat.ble k 124 then
              (bif Nat.ble k 122 then
                0x9039039030006d8a1a1a10054222e02828283f00318c701998012400000000001c7e1c92001b62a015070451f802670130024000000071c300a28a3f036dc36c054000000abf1f8b02800000000000000000000003fe70fcc0000
                else
                (bif Nat.ble k 123 then
                  0x700700000003031110e0000003f3f0000738003b801b3330c54801c01820000001c0000c0e001f9f8073807701b4c314870308000003f0001c00380303f07003f0380e063860fc39ccc5f81c71990038188e33ffff
                  else
                  0xeeee03f3f3f3f0039ce7000000000000000003ffc00000000000000003f0679f8026700000000000003f00000ffffff03ffc000000000000fff1f80000000000000000000000007ff8007e000000))
              else
              (bif Nat.ble k 125 then
                0x7007007007fff03030303ff000003f3f3f3fff39ce7fbbbbfb6df00000003ffc7f9e00003ffc003fc00679fffa67fb77f6df000003f1f380ffffff03ffc7ff8ff000000fff1f9fe7e0003fcfbdc01f81c71997fffffffffffff
                else
                (bif Nat.ble k 126 then
                  0x7007007007fff03030303ff1111f3f3f3f3fff39ce7fbbbbfb6df3333f55ffffffff00003ffc003fc0f679fffa67fb77f6df4cfd5fffffc0ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf7ffffffffffffffffffffff
                  else
                  0x7007007007fff03030303ffeeee03f3f3f3fff39ce7fbbbbfb6dfcccc0aa0000000000003ffc003fff0679fffa67fb77f6dfb302a0000000ffffff03ffc7ff8fffc0380fff1f9fe7fc183fcfbdf080000000000000000000000))))))
      else
      (bif Nat.ble k 148 then
        (bif Nat.ble k 137 then
          (bif Nat.ble k 132 then
            (bif Nat.ble k 129 then
              (bif Nat.ble k 128 then
                0xfffffffffffffffffffffffff00000fffffffffffffffffffffffff000000000000000ffffffffffffc00fffffffffffffffff00000000003ffffffffffffffffff000007fffffffffe000ffffffc000000000000000000000000
                else
                0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000003fe003fffffffffffffffffffffffffffff80000000ffff80001ffff80007ffffffe01ff00)
              else
              (bif Nat.ble k 130 then
                0xffffffffffffffffffffffffffffffffffffffffffffff80000000000000003fff8000fffffffffffffffffffffffff8000000000003fe003fffffffffffc000000000007fffff80000000000000000000000007ff8007e000000
                else
                (bif Nat.ble k 131 then
                  0x49049049049003f3f3f3f07777000505050502d6b5808888fff055553fc36d8aaf0082412433cfcb70082828ab5feee000eaa800b7a8000051451436c024b3f1455b804525fec01b400155f82a028adec1406d8ab97a02bc4
                  else
                  0xfff049049049049ff3f3f3f3ff7777ff05050505fad6b58777700000aaaa003b6d9540fcf27927ffffffff6dadaffff8000000000003fe0030fc5145d7b6d8db00028a806f75ff800000005280000005140000076d9507e005000)))
            else
            (bif Nat.ble k 134 then
              (bif Nat.ble k 133 then
                0x49049049049003f3f3f3f07777000505050502d6b5808888fff055553fc36d8aaf0082412433cfcb70082828ab58000fff0003fcb603c00051451436c024b3f1455b804525801fe01f015583c0e28ad81e186d8ab960e2b19
                else
                0xfff049049049049ff3f3f3f3ff7777ff05050505fad6b5800000fff000003ffb6d800ffcf27927ffffffff6dadafffffeeefffeaabffffabf0fc5145d7b6c00033f0001bef75fffedffb5f0015fbc00000dede076d803ffae03d8)
              else
              (bif Nat.ble k 135 then
                0x3f3f3f3f00000000000000002d6b5877770fff0000000000000000000000033cfc000000000ab5feeefff0000000000000000001436d8db33f00000000025fedfe0005295fbc000000000000000000000000
                else
                (bif Nat.ble k 136 then
                  0x490490000000003f3f0000007700005050000005ac000700888e00a0555301b0042a804920900ff3c1ec028a0a1fef02220002aa801eca80014500051b02604a308615201546f02400940a8550800f0c292401b6042a3ca10a41
                  else
                  0x1b6000c09c09c09003f303030003334a00a1a1a102d4a5071110e00000000fc024800718607024330c0131450d08aa57222e000000fc1201d2280861143490c923000009a221255a56000b52957b800000480a000480182060108))))
          else
          (bif Nat.ble k 142 then
            (bif Nat.ble k 139 then
              (bif Nat.ble k 138 then
                0x490490000000003f3f0000007700005050000005ac000000007e0000000f01b00001804920900ff3c1ec028a0a1fef03330003ffc01ecfc0014500051b000006f00003601546f03600de0003f0c3f0001b361e3600063cf00666
                else
                0x3f3ff0f0f00000000000000005afdef77199fe0000fff00000007e000000000ff3c0000000001fef7333e003ffc0000fc000000005dbdb6cdef00c3c000006f5b760de0faff7fbfe1860361f80007800f01867)
              else
              (bif Nat.ble k 140 then
                0x1b01b01b000000000000333000003030300000000199800000fff0fc02487e70000c06c0000013000181800003330003ffcfc12fdc00000c30000000d8000c3c980030003600deb00c00c3fe1864b6bf80487982f6196f
                else
                (bif Nat.ble k 141 then
                  0x1b01b01b000005050500333000003030300021080199804900fff0fc02487e70000c06c0041413000181801083330493ffcfc12fdc00000c30002400d8050c3c98003008360adeb00c08c7fe1864b6bf80487982f6196f
                  else
                  0xc09c090002402403030f00000330cca1a100141452bc0011180000000f00f0091b0618c0120900f00006cc00a0a1e0013000003c03006cc2288610145d2c024c0000c33648146c0b000d940ac01c000187b37401230660cc81e70)))
            else
            (bif Nat.ble k 145 then
              (bif Nat.ble k 143 then
                0x1b01b01b050500525200322000003030308406300199921200fcc0e802487e70000c06c0514812000181806303332123f30e812fdc00000c30091800d8520c30900030303624d8a00c30cbcc1864b6bf80487982f6196f
                else
                (bif Nat.ble k 144 then
                  0xf0f0f00000000000000000000f7bc00199800000fff000000007e0000000003f0000000000007e001300000fc000001c000000000ff6c036c000fff000000fc0b001f800fc01c001ffe07e000007e001c1f8e0
                  else
                  0x1b01b01b6df6df0000000000333ee0303033f3f000000199bb8000fffccfe893fffff0036db7c000007e001f9f80001377000ff33e87fffc00c30ff0000036f800fff3f003f000be01f9e0fc01c3cdffffffff927fff8fffffff))
              else
              (bif Nat.ble k 146 then
                0x1b01b01b6df6df0505055757333ff0303033f3f084273999bb925bfffffffc93fffff0036db7c0555c7f001f9f8073937725bfffffc7fffc00c30ff0093c36f857fffff803f038be2ffff0fc39cfffffffffff927fff8fffffff
                else
                (bif Nat.ble k 147 then
                  0x1b01b01b6df6df52525200a8222e00303033f3f318c0c199bba484cccc0aa093c7f9e0036db7d502a070001f9fa60c1377484b302a071f3800c30ff036c036f8a8fc038003f1c0be51c180fcc1d309f81c7199127fff8fffffff
                  else
                  0x6df6df6df6dffff0000000000eeee03f3f3f3fff0000003bbbf8000cccc0aa3ffc7f9e6db6fffc00003f0679fff8000377f000b302a3f1f380ffffff000007ff800fc0380fff001fe01c183fc03c309f81c71997fffffffffffff)))))
        else
        (bif Nat.ble k 159 then
          (bif Nat.ble k 153 then
            (bif Nat.ble k 150 then
              (bif Nat.ble k 149 then
                0x6df6df6df6dffff57575757fffffff3f3f3f3fff39ce7fbbbbfb6dffffffffffffffff6db6fffd557ffff679fffa67fb77f6dfffffffffffc0ffffff03ffc7ff8fffffff8fff1f9fe7ffff3fcfbdfffffffffffffffffffffffff
                else
                0x6df6df6df6dffffa8a8a8a800000003f3f3f3fffc631803bbbfc9200000000000000006db6fffeaa80000679fffd980377f920000000000000fffffffc0007fff00000000fffe01ff800003ff03e0000000000000000000000000)
              else
              (bif Nat.ble k 151 then
                0xfffffffffffffff000000000000000ffffffffff0000007ffff8000000000000000000fffffffc0000000ffffff80007fff00000000000003fffffff00003fff800000007fff007fe00000ffc07c0000000000000000000000000
                else
                (bif Nat.ble k 152 then
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000fffc03fffc3fffffffffffffffffffffffffffffffe01fe0fffffc3f1fffffe1e7ffffffff1ffe6
                  else
                  0xfffffffffffffffffffffffffffffffffffffffffffffffffff8000fffff003fffffe0fffffffffffffffffffffffffffff000fffc03fffc3fffffffffffffff800fffc07fffffffe01fe0ffc07c001ffe07e007ffff87ff1f8e0)))
            else
            (bif Nat.ble k 156 then
              (bif Nat.ble k 154 then
                0xfff000000000000ff00000000f0000ff00000000f80000780000ffff00003ff800600ffc703803cc30348f65858754a7eee000eaa80349a830fc0000c380270033fc301bef30da7ec01b40ac15f8151860dec0a700603e9a183c2
                else
                (bif Nat.ble k 155 then
                  0xfffe00e00e00e00003f3f3f3f07777ffb0b0b0b002d6b5ff77700000555500036d8aa0fc70380033cfcb7f658580ab5feee000155400b6543aff0c301436ffdb000145406f3025fec004a0fe807800028a0120006d8a816502820
                  else
                  0xfff000000000000ff00000000f0000ff00000000f80000780000000f00000038006000fc703803cc30348f65858754a7eeefffeaabff49abf0fc0000c3802700000c30006f30da7edffb5fac007bc0f86006de1f0060069af80d9))
              else
              (bif Nat.ble k 157 then
                0xfffe00e00e00e00000000000000000ffb0b0b0b00000007f7770fff000003fc000000ffc7038000000000f6585800007eeefff0003fc0003faff0c3000003fdb33f0001bef30007edfe01ffe95fbd5e000d81eb800003800e031b
                else
                (bif Nat.ble k 158 then
                  0x3f3f3f3f07777000000000002d6b5800000fff055553fc36d8aaf0000000033cfcb70000000ab58000fff1557fcb657c00000001436c00033f1455b800025801fe4bf001583d5e28ad93eb86d8ab965e2b3b
                  else
                  0x49049049049003f3f3f3f07777000505050502d6b5808888fff055553fc36d8aaf0082412433cfcb70082828ab58111fff1557fcb657c00051451436c024b3f1455b804525813fe4bf015587d5e28ad93eb86d8ab965e2b3b))))
          else
          (bif Nat.ble k 164 then
            (bif Nat.ble k 161 then
              (bif Nat.ble k 160 then
                0xe00e000000000003f00c0c0c070888b0b000000058294a770000e0050aaa3018922548e0000000cc30148e00000154a7000e002aab0148aa28c30000498936c0230492924c004a58160954fa157395e9249254bb1225228a89253
                else
                0x49000212212212003f3a3a3a07777050012121202d4a5081110fb6055553fc36d8aaf04108848338e8b70209090aa50222fb61557fcb657c01404921434810933a1455b811225025f44bf04950b95e28ad93eb86d8ab965e2b3b)
              else
              (bif Nat.ble k 162 then
                0xe00e00000000000000000000000000b0b0000000000000770007e0000000f000000018e00000000000000e0000000007000e00000300000228c30000000036c06f0000364c000058160014fa3f73bfe001b015f80000600080617
                else
                (bif Nat.ble k 163 then
                  0x3f3ffafafa77fff00000000005afdef000007fb655fffffdbffafff00000000ffbe9ff0000001fef0000fb63ffffdfeffc00000005dbd80007fa5d7ff80006f001f4dff003f03bfebaffb7ffb7faffbefebf7f
                  else
                  0x4904925b25b25b3f3fffffff77fff05051717175affff88999ffff55fffffdbffafff0492c96cffffdff028b8b9fff8333fff3ffffdfeffc01455d75dbfc12dfff5d7ff81576f837fedff05ff8fffebaffb7ffb7faffbefebf7f)))
            else
            (bif Nat.ble k 167 then
              (bif Nat.ble k 165 then
                0x2122120004844843a3afaa8a877fee121200282852bd8c110226da455fccfe9bffafff20241210faaa1fe2014141f8c1044da43f33e9feffc04920285d2c02427a85d73f04286c089d0d9e0a3c133ccbaffb7ffb7faffbefebf7f
                else
                (bif Nat.ble k 166 then
                  0xfafafaa8a8fffee0000000000f7bd8c000006da4fffccfebfffffff00000003faaa3fe0000007f8c0000da4ff33ebffffc0000000ff6c00007a8fff3f0000fc001d1f9e003c033cdffffffffffffffffffffff
                  else
                  0x25b25b25b6df6dffffffffffffffff1717173f3fffffff999bbfffffffffffffffffff24b6db7ffffffff229f9fffff9377fffffffffffffc05d75ffffffc36fffffffff857fff8bffffff0fff9ffffffffffffffffffffffffff))
              else
              (bif Nat.ble k 168 then
                0x484484484000920a8a8a8a800eeee028282800c0c63180222044920cccc0aa3ffc7f9e49002482aa803f045006059802408920b302a3f1f380a28a00fc000490700fc0380a80e014181c18303022309f81c71997fffffffffffff
                else
                (bif Nat.ble k 169 then
                  0xa8a8a8a800eeee00000000000c63180000004920cccc0aa3ffc7f9e00000002aa803f000000059800000920b302a3f1f380000000fc000000700fc0380000e000181c18003002309f81c71997fffffffffffff
                  else
                  0x6df6df6df6dfffffffffffffffffff3f3f3f3fffffffffbbbbffffffffffffffffffff6db6fffffffffff679fffffffb77ffffffffffffffc0ffffffffffc7ffffffffff8fffff9fffffff3fffbffffffffffffffffffffffffff))))))))
  else 0)
private def tab2_idx (j : Nat) : Nat :=
  (bif Nat.ble j 191 then
  (bif Nat.ble j 63 then
    ((0x2322212001011f1e1d0101011c1b011a19180101171615140101131211010101100f0101010e0d010c0b0a090101080706010101050401010103020101010100 >>> (j*8)) &&& 0xff)
    else
    (bif Nat.ble j 127 then
      ((0x101010140010101013f010101013e3d0101013c3b3a010139383736013501010101343301010132313001012f2e2d2c01012b2a290128270101012625240101 >>> ((j-64)*8)) &&& 0xff)
      else
      ((0x56550101010e5401010101505352515001010c4f4e0901014d4c4b0101084a490101014847010101464501010144430101010342010101014101010101000101 >>> ((j-128)*8)) &&& 0xff)))
  else
  (bif Nat.ble j 319 then
    (bif Nat.ble j 255 then
      ((0x7101011f706f0101016e6d0101016c6b010101686a536968010165676618016564636201011761601401015f5e5d0101135c5b0101015a590101015857010101 >>> ((j-192)*8)) &&& 0xff)
      else
      ((0x8d8f8e30018d8c8b8a01012f89882c010187868501012b8483010101828153800101017e7f2701017e7d7c0101797b7a24017978777601012375742001017372 >>> ((j-256)*8)) &&& 0xff))
    else
    (bif Nat.ble j 383 then
      ((0xa8010101a7a6010101a4a53d0101a4a3a201019fa1a03a019f9e9d9c0101399b9a36010197999853970101019596010101959401010192933301019291900101 >>> ((j-320)*8)) &&& 0xff)
      else
      ((0x5301010101aa40010101aaa9010101a7 >>> ((j-384)*8)) &&& 0xff))))
def tab2 : GraphTable := ⟨724,tab2_ver,tab2_ent,tab2_idx,bitsTableFn⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows2 : tab2.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks2 : tab2.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound2 : tab2.Sound := ⟨rows2,masks2⟩
def cs2_3 : List (List Nat) := [[653,532,372],[653,532,424],[651,533,425],[645,528,371],[645,528,423],[621,560,536],[617,555,423],[617,555,532],[613,156,146],[613,218,169],[613,233,169],[613,233,218],[613,528,398],[613,550,399],[613,550,424],[613,550,528],[613,585,425],[610,576,423],[609,158,117],[609,158,149],[609,219,173],[609,344,329],[609,399,329],[609,399,364],[609,524,399],[609,545,398],[609,545,524],[609,577,399],[609,577,424],[605,540,520],[555,532,372],[555,532,424],[552,219,173],[552,405,104],[552,405,173],[552,405,219],[550,389,371],[550,528,371],[550,528,389],[550,528,423],[545,524,385],[528,389,371],[515,356,119],[515,407,222],[495,390,236],[495,390,267],[494,233,103],[494,233,119],[494,344,329],[494,389,103],[494,389,119],[494,389,233],[494,399,329],[492,349,333],[481,159,119],[481,313,104],[481,390,236],[481,390,267],[479,108,103],[479,205,104],[463,215,168],[463,230,104],[463,230,168],[463,230,215],[463,386,363],[462,215,156],[462,218,169],[462,233,103],[462,233,169],[462,233,218],[462,385,344],[462,385,364],[454,218,159],[454,290,159],[454,290,175],[454,290,218],[453,158,149],[453,233,168],[453,289,149],[453,289,158],[452,189,117],[452,189,157],[451,156,146],[451,188,119],[451,188,146],[451,188,156],[451,344,329],[451,399,329],[447,236,221],[447,283,151],[447,290,159],[447,290,175],[446,204,149],[445,180,104],[445,180,108],[445,180,146],[445,180,169],[445,205,104],[445,205,146],[445,205,169],[405,219,173],[390,236,221],[389,233,103],[389,233,119],[389,233,218],[388,230,104],[388,230,215],[388,349,333],[385,344,329],[313,205,104],[290,159,119],[290,181,119],[290,218,159],[289,158,117],[289,158,149],[289,188,103],[281,132,104],[281,132,108],[281,205,104],[275,125,99],[233,218,169],[230,215,168],[205,159,119],[188,156,146],[181,132,104],[180,108,103]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all2_3 : tab2.allCliques 3 = cs2_3 := by decide +kernel
def perm2 : List Nat := [659,4243,1107,8275,5139,8723,1163,8331,9227,5251,8835,9283,666,4250,1114,8282,5146,8730,722,4306,1618,12370,5650,12818,1226,8394,1674,12426,9738,13322,5314,8898,5762,12930,9794,13378,1177,8345,9241,1233,8401,1681,12433,9745,13329,9409,9857,13441,5272,8856,9304,5328,8912,5776,12944,9808,13392,9416,9864,13448]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration2 : (List.range tab2.n).map tab2.get = enumerate perm5 perm2 := by decide +kernel
def tbl2 : Lists := ⟨cs2_3,[]⟩
def c2_0 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r2_0 : List Nat := List.map unfoldDeck [0xe7be78e77e7ae75e74,0xe79e78e77e76e75e74,0xe7be78e77e7fe7de7c,0xe79e78e77e7ee7de7c,0x9f79f69f5e82e81e80]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_0 : expanded tab2 tbl2 c2_0 = r2_0 := by decide +kernel
def c2_1 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r2_1 : List Nat := List.map unfoldDeck [0x9f79f69f59f49f39f2,0x9f79f69f59fa9f99f8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_1 : expanded tab2 tbl2 c2_1 = r2_1 := by decide +kernel
def c2_2 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r2_2 : List Nat := List.map unfoldDeck [0x9f79f69f5a009ff9fe,0x9f79f69f5a03a02a01]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_2 : expanded tab2 tbl2 c2_2 = r2_2 := by decide +kernel
def c2_3 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r2_3 : List Nat := List.map unfoldDeck [0x9f79f69f5e8ae89e88,0x9f79f69f5e8bc13c12,0x9f79f69f5c14c13c12]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_3 : expanded tab2 tbl2 c2_3 = r2_3 := by decide +kernel
def c2_4 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r2_4 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_4 : expanded tab2 tbl2 c2_4 = r2_4 := by decide +kernel
def c2_5 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r2_5 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_5 : expanded tab2 tbl2 c2_5 = r2_5 := by decide +kernel
def c2_6 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r2_6 : List Nat := List.map unfoldDeck [0xe8ca0ba0ae8dc16c15,0xe8ca0ba0ac17c16c15]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_6 : expanded tab2 tbl2 c2_6 = r2_6 := by decide +kernel
def c2_7 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r2_7 : List Nat := List.map unfoldDeck [0xa11a10a0fa0ea06a07,0xa16a15a14a17a08a12,0xa16a15a14a17a13a12,0xa16a15a14a08a13a12,0xa16a15a14a17a08a13]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_7 : expanded tab2 tbl2 c2_7 = r2_7 := by decide +kernel
def c2_8 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r2_8 : List Nat := List.map unfoldDeck [0xe91e90e8fa2ba2aa24]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_8 : expanded tab2 tbl2 c2_8 = r2_8 := by decide +kernel
def c2_9 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r2_9 : List Nat := List.map unfoldDeck [0xa29a28a27a26a25a24,0xa2ea2da27a2ca2ba2a,0xe98e97a2de96a2ce95,0xe97a2da27e99e96a2c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_9 : expanded tab2 tbl2 c2_9 = r2_9 := by decide +kernel
def c2_14 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r2_14 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_14 : expanded tab2 tbl2 c2_14 = r2_14 := by decide +kernel
def c2_15 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r2_15 : List Nat := List.map unfoldDeck [0xa20a1fa1ea00a06a04,0xa20a1fa1ea00a05a04,0xa20a1fa1ea06a05a04,0xa20a1fa1ea09a08a07,0xa20a1fa1ea099ffa07,0xa20a1fa1ea089ffa07,0xa20a1fa1ea009ff9fe,0xa20a1fa1ea09a089ff,0xa20a1fa1ea00a06a05]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_15 : expanded tab2 tbl2 c2_15 = r2_15 := by decide +kernel
def c2_16 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r2_16 : List Nat := List.map unfoldDeck [0xa20a1fa1ec14c13c12,0xa20a1fa1ec17c16c15]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_16 : expanded tab2 tbl2 c2_16 = r2_16 := by decide +kernel
def c2_17 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r2_17 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_17 : expanded tab2 tbl2 c2_17 = r2_17 := by decide +kernel
def c2_18 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r2_18 : List Nat := List.map unfoldDeck [0xc1ac19c18c14c13c12,0xc1dc1cc1ba2ba2aa24,0xe9dc1cc1ba25e9ca24]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_18 : expanded tab2 tbl2 c2_18 = r2_18 := by decide +kernel
def c2_19 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r2_19 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_19 : expanded tab2 tbl2 c2_19 = r2_19 := by decide +kernel
def c2_26 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r2_26 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_26 : expanded tab2 tbl2 c2_26 = r2_26 := by decide +kernel
def c2_27 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r2_27 : List Nat := List.map unfoldDeck [0xc26c25c24c17c16c15,0xc26c25c24a2ba2aa24]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_27 : expanded tab2 tbl2 c2_27 = r2_27 := by decide +kernel
def c2_28 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r2_28 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_28 : expanded tab2 tbl2 c2_28 = r2_28 := by decide +kernel
def c2_35 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r2_35 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_35 : expanded tab2 tbl2 c2_35 = r2_35 := by decide +kernel
def c2_40 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r2_40 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_40 : expanded tab2 tbl2 c2_40 = r2_40 := by decide +kernel
def c2_41 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r2_41 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_41 : expanded tab2 tbl2 c2_41 = r2_41 := by decide +kernel
def c2_42 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r2_42 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_42 : expanded tab2 tbl2 c2_42 = r2_42 := by decide +kernel
def c2_43 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r2_43 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_43 : expanded tab2 tbl2 c2_43 = r2_43 := by decide +kernel
def c2_44 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r2_44 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_44 : expanded tab2 tbl2 c2_44 = r2_44 := by decide +kernel
def c2_45 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r2_45 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_45 : expanded tab2 tbl2 c2_45 = r2_45 := by decide +kernel
def c2_49 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r2_49 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_49 : expanded tab2 tbl2 c2_49 = r2_49 := by decide +kernel
def c2_50 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r2_50 : List Nat := List.map unfoldDeck [0xa6da6ca72c2ba54c2a,0xa6da6ca72c2da5ac2c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_50 : expanded tab2 tbl2 c2_50 = r2_50 := by decide +kernel
def c2_51 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r2_51 : List Nat := List.map unfoldDeck [0xea2ea1ea0e9fc2bc2c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_51 : expanded tab2 tbl2 c2_51 = r2_51 := by decide +kernel
def c2_56 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r2_56 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_56 : expanded tab2 tbl2 c2_56 = r2_56 := by decide +kernel
def c2_60 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r2_60 : List Nat := List.map unfoldDeck [0xa6da6ca72a6ba6aa68,0xa6da6ca72a71a70a6e]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_60 : expanded tab2 tbl2 c2_60 = r2_60 := by decide +kernel
def c2_61 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r2_61 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_61 : expanded tab2 tbl2 c2_61 = r2_61 := by decide +kernel
def c2_62 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r2_62 : List Nat := List.map unfoldDeck [0xeabeaaea9ea8ea7ea6]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_62 : expanded tab2 tbl2 c2_62 = r2_62 := by decide +kernel
def c2_65 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r2_65 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_65 : expanded tab2 tbl2 c2_65 = r2_65 := by decide +kernel
def c2_68 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r2_68 : List Nat := List.map unfoldDeck [0xeb4eb3eb2eb6eb5eb7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_68 : expanded tab2 tbl2 c2_68 = r2_68 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done2 := [r2_0,r2_1,r2_2,r2_3,r2_4,r2_5,r2_6,r2_7,r2_8,r2_9,r2_14,r2_15,r2_16,r2_17,r2_18,r2_19,r2_26,r2_27,r2_28,r2_35,r2_40,r2_41,r2_42,r2_43,r2_44,r2_45,r2_49,r2_50,r2_51,r2_56,r2_60,r2_61,r2_62,r2_65,r2_68].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front2 : census tab2 tbl2 choices = done2 := by
  have eq : choices = [c2_0,c2_1,c2_2,c2_3,c2_4,c2_5,c2_6,c2_7,c2_8,c2_9,c2_14,c2_15,c2_16,c2_17,c2_18,c2_19,c2_26,c2_27,c2_28,c2_35,c2_40,c2_41,c2_42,c2_43,c2_44,c2_45,c2_49,c2_50,c2_51,c2_56,c2_60,c2_61,c2_62,c2_65,c2_68] := by rfl
  unfold census done2
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j2_0,j2_1,j2_2,j2_3,j2_4,j2_5,j2_6,j2_7,j2_8,j2_9,j2_14,j2_15,j2_16,j2_17,j2_18,j2_19,j2_26,j2_27,j2_28,j2_35,j2_40,j2_41,j2_42,j2_43,j2_44,j2_45,j2_49,j2_50,j2_51,j2_56,j2_60,j2_61,j2_62,j2_65,j2_68]
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
private def tab3_ver (i : Nat) : Nat :=
  (bif Nat.ble i 383 then
  (bif Nat.ble i 191 then
    (bif Nat.ble i 63 then
      ((0x61168331845b0546116435184582d461168171845909c61160a70345868c0d16133034586540d160b50345845c0d160a71065a0cc4196435106582d441964271065829c0996133026582d409960a71909b2146426c151909a21c64265071909a05c64261171909909c64260a70b0996142c261950b09941c2c261170b09829c60a6c151829a05c60a64271829829c0ca61950329845c0ca60a7086990d421a60b50869909c21a60a7016982d405a60a7110da21c4436507110da05c4436117110d909c44360a70a0d941c28361170a0d829c40b6817102d909c40b60a7022d845c08b60a7084d909c21360a7014d829c >>> (i*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 127 then
        ((0x68860a71321a6444c865a1132194c44c869831321868c4c86133132196144c86195132182d44c865071321845c4c860a71941b28465068b1194194c46506c231941a0cc65061331941b0546506435194182d465068171941909c65060a70b4196842d065310b41868c2d061330b4186542d060b50b41845c2d060a71161a2c445865311161a0cc4586133116190d445860b51161909c45860a70a6194c429861330a6182d429860a71a05b40c68169831a05b21468165851a05b05468161951a05a21c68165071a05a05c68161171a05909c68160a71305a60c4c16585130586544c165071305845c4c160a71845b08c >>> ((i-64)*30)) &&& 0x3fffffff)
        else
        ((0x6434888d90d14236434818d90d04636434428d90d02a36434887190d141c6434817190d045c6434427190d029c2c345888b0d06622c34508cb0d04632c340a8cb0d141c2c341170b0d029c60b4c18982d206360b4428d82d02a360b4817182d109c60b40a7032d06620cb4118c32d02a30cb4117032d029c21b4438886d02e221b4428c86d02a321b4427086d029c05b40b8816d02a305b40a71a21b44468869911a21b28468865a11a21a2c468865311a21b40c68869831a21b08c68861a31a21a0cc68861331a21b21468865851a21b05468861951a2190d468860b51a21a21c68865071a21a05c68861171a21909c >>> ((i-128)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 255 then
      ((0x6c849911b2116846c845311b21260c6c841a31b2104cc6c845851b2106546c840b51b21141c6c841171b21029c6584cc09961310a65848c0d96115036584842d961050b6584444d961031365848b1196114c46584833196104cc6584435196102d465844271961029c2d845c08b61070a2d84540cb61050b2d840c4cb6114c42d841330b6102d42d840a71b05380a6c14a02db0518136c14214db05260c6c145851b0506546c145071b05045c6c140a71865310a6194842d865111361940c4d86520cc6194435186502d461944271865029c0d941c28365050b0d940c4c36504cc0d940b50365029c6434c88990d3062 >>> ((i-192)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 319 then
        ((0x68329885a0cb22268325889a0cb06268321989a0ca2236832508da0ca0636832118da0c90a368320a8da0ca21c68325071a0ca05c68321171a0c909c68320a7130ca6214c32588930c86624c32508d30c84634c320a8d30c941c4c32117130c829c6132c28584ca0e16132c18984c90e261320b8984ca0636132428d84c82a36132817184c909c61320a7034c86a10d32138434c86620d320b8834c84630d320a8c34c845c0d320a7106ca0e141b2438906c82e241b2428d06c82a341b2427106c829c09b2138426c82e209b20a8c26c829c6c84e109b21380a6c84a10db2118836c84a02db21088b6c84604db210853 >>> ((i-256)*30)) &&& 0x3fffffff)
        else
        ((0x69820b51a60909c69820a71360a7014d825c09360870a4d82540d360850b4d820c4d36094c44d82133136082d44d820a71b08b8116c22a065b08a6216c22e029b08981a6c222169b0896226c221989b08a80b6c22604db0888536c22508db0884636c220a8db08a60c6c225851b0886546c225071b08845c6c220a71868b11161a28465868a0e161a2c429868911a61a20c6986890e261a20b89868a10b61a2444d868831361a2428d86882a361a2833186890d461a20b51868909c61a20a7036887110da2146436884e10da21c28368831a0da20b88368850b0da20c4c36882a30da2133036882d40da20a71a0cb421 >>> ((i-320)*30)) &&& 0x3fffffff))))
  else
  (bif Nat.ble i 575 then
    (bif Nat.ble i 447 then
      ((0x2d301170b4c029c45b08b8116c14e045b0838516c04e145b0438916c02e245b0428d16c02a345b0427116c029c29b05380a6c04e129b00b88a6c02a329b00a71b40b8816d02a305b40a7016d02e109b4098c26d025c09b40b80a6d022329b40870a6d02a10db4098836d02540db40a80b6d02222db40850b6d02604db4088536d020c4db40a6446d025a11b4094c46d029831b40868c6d021331b4096146d021951b4082d46d025071b40845c6d020a71a60b50169829c05a60b30269825c09a60b10a69821c29a60a3036982540da60a10b6982142da60911369820c4da60a2c469825311a60a0cc69821331a6090d4 >>> ((i-384)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 511 then
        ((0x68b08b81a2c14e068b0d085a2c262168b0c285a2c06a168b08385a2c04e168b0c889a2c162268b0c189a2c066268b04389a2c02e268b0888da2c142368b0818da2c046368b0428da2c02a368b08871a2c141c68b08171a2c045c68b04271a2c029c4cb0998132c16a04cb0538132c26214cb01a8532c04e14cb0588932c06624cb00b8932c14234cb0118d32c02a34cb0507132c045c4cb00a7194c32a065308b8194c14e06530c28594c20e16530138594c30626530438994c02e26530818d94c10a365300a8d94c205c6530427194c029c2d305a80b4c14e02d301a84b4c04e12d301988b4c02e22d30118cb4c02a3 >>> ((i-448)*30)) &&& 0x3fffffff)
        else
        ((0x6ca01a85b2804e16ca0e029b28181a6ca02169b2816226ca01989b2802e26ca0a02db2818136ca0214db2814236ca0118db2802a36ca09831b2816146ca01951b28141c6ca01171b28029c65a0cc41968231865a0546196822e065a05381968311165a08465968051965a0838596804e165a0c429968111a65a00c6996810e265a00b89968210b65a0444d968031365a0428d96802a365a0833196810d465a00b51968109c65a00a70b6817102da05460b6814e02da01c44b6805192da01384b68070a2da00c68b6802e22da0142cb6803132da00a8cb6804cc2da00b50b68029c68b0d181a2c266068b0ca81a2c16a0 >>> ((i-512)*30)) &&& 0x3fffffff)))
    else
    (bif Nat.ble i 639 then
      ((0x69908b81a6414e06990d405a6427016990c445a64071169908465a64051969908385a6404e16990cc09a6417026990c429a64070a69904469a64031a69904389a6402e269908c0da6415036990842da64050b6990444da6403136990428da6402a369908b11a6414c469908331a6404cc69904351a6402d469904271a64029c4d909c2136417104d90546136414e04d909c0536407114d90146536404e14d905c09364070a4d900c6936402e24d90540d364050b4d900c4d36402a34d90531136404cc4d900b51364029c6ca0e141b2828586ca06261b2826606ca05a81b2814e06ca0e045b2828196ca02265b282621 >>> ((i-576)*30)) &&& 0x3fffffff)
      else
      (bif Nat.ble i 703 then
        ((0x6d109c21b4438506d106341b4417106d10a161b4418986d105461b4426606d105a81b4414e06d10e205b4428c16d109c05b4438116d102345b4407116d10a065b4408996d101465b4426216d101a85b4404e16d10e109b4418c26d105c09b44380a6d102329b44070a6d106069b44085a6d100c69b4416226d101989b4402e26d10a10db4418836d10540db44280b6d10222db44050b6d10604db4408536d100c4db4414236d10118db4402a36d109911b4416846d105311b44260c6d101a31b4404cc6d105851b4406546d100b51b44141c6d101171b44029c6990d421a6427086990cc41a64171069908c61a641518 >>> ((i-640)*30)) &&& 0x3fffffff)
        else
        ((0x6d10e221b4428c8 >>> ((i-704)*30)) &&& 0x3fffffff)))))
private def tab3_ent (k : Nat) : Nat :=
  (bif Nat.ble k 175 then
  (bif Nat.ble k 87 then
    (bif Nat.ble k 43 then
      (bif Nat.ble k 21 then
        (bif Nat.ble k 10 then
          (bif Nat.ble k 4 then
            (bif Nat.ble k 1 then
              (bif Nat.ble k 0 then
                0x3ffc000000000003fc00000003c0003f000000f800007000fc0000038007000c03008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0)
              else
              (bif Nat.ble k 2 then
                0x3ffc00000000003fc0000003c0000fc000007c0000e0003f000007000e00300c04000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 3 then
                  0x7000000180001007000070001c0180004030060408000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3ffc0000000003fc000003c00003f000003e0001c0000fc0000e001c00c0302000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 7 then
              (bif Nat.ble k 5 then
                0xfc0000078000c00f8000f8003807800300e018304000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 6 then
                  0xc0000c000c04010083000c0810c200000000000000000000000000000000000000
                  else
                  0x3ffc000000003fc00003c00000fc00001f0003800003f0001c00380300c1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 8 then
                0x3fe00007e0038007e0007c007007e00e01c060c2000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 9 then
                  0x3f0003f0038380e060fc03870c3100000000000000000000000000000000000000
                  else
                  0x3ffc00000003fc0003c000003f00000f8007000000fc003800700c030800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          else
          (bif Nat.ble k 15 then
            (bif Nat.ble k 12 then
              (bif Nat.ble k 11 then
                0x1ffe001fe078001f8003e00e001f81c0381831000000000000000000000000000000000000000000000000000000000000000000
                else
                0xfff00ff0787e1f1c03f070e30c80000000000000000000000000000000000000)
              else
              (bif Nat.ble k 13 then
                0x7fffffffffffffffffffffffffffffffffffff
                else
                (bif Nat.ble k 14 then
                  0x7e381c01e6181a4000000000000000000000000000b0e00b0c0a4000000000000000007e000070070060604000000000000000000000
                  else
                  0x380380380380003030303002222000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 18 then
              (bif Nat.ble k 16 then
                0x1c7038019860520000000000000000000000000004c1c04c30520000000000000000001f8000e00e018182000000000000000000000
                else
                (bif Nat.ble k 17 then
                  0x38000007007007030000c0c0c201110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064190d0000000000000000000000000000600418184200000000000
                  else
                  0x208200021080124000000000000000000000000000000000000084100842024800000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 19 then
                0xe070006180900000000000000000000000000003038030c09000000000000000000007e001c01c06061000000000000000000000
                else
                (bif Nat.ble k 20 then
                  0x7007000000e00e0c0c00030311008800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b06c280000000000000000000000000001e0307063100000000000
                  else
                  0x208006188400c648120000000000000000000000000000000000004030c4031902400000000000000000000000000000000000000000000000000000000000000000000060622640000)))))
        else
        (bif Nat.ble k 32 then
          (bif Nat.ble k 26 then
            (bif Nat.ble k 23 then
              (bif Nat.ble k 22 then
                0xe0000600800000000000000000000000000000070003008000000000000000000001f80380381818800000000000000000000
                else
                0xe00e00e000001c303030000c88804000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e030400000000000000000000000000001f8e0e18c80000000000)
              else
              (bif Nat.ble k 24 then
                0x18618007631801a48100000000000000000000000000000000000026003a60069020000000000000000000000000000000000000000000000000000000000000000000001f9dd9a0000
                else
                (bif Nat.ble k 25 then
                  0xfc003800700c0308000000000000000000000000000001f81c038183100000000000000000003f070e30c8000000000000000000000000000000001ffff
                  else
                  0x1c01c01c01c0000c0c0c0c004444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 29 then
              (bif Nat.ble k 27 then
                0x71c71c018c6301248000000000000000000000000000000000000118e0118c049000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 28 then
                  0xffffff03ffc7ff8ff3fcf0000000000000000000000000001ffe07e3fc7e7ce000000000000000003fc0f8f1cf300000000000000000000000000000000000000
                  else
                  0x7d69a00000001e6186900000000000000000007680002c30a40000000000000000000000798680000058500018400))
              else
              (bif Nat.ble k 30 then
                0xd34d340000000000030c30c049200000000000000000000000000000000000000000000000000004a1240000000000000000000000001861809200000000000000000000000000000
                else
                (bif Nat.ble k 31 then
                  0x49049049049000000000000000000000000000000000000000000000000000000010482480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x2945000000001986148000000000000000000094000130c520000000000000000000000066140000026280006200))))
          else
          (bif Nat.ble k 37 then
            (bif Nat.ble k 34 then
              (bif Nat.ble k 33 then
                0x3400a28a0000000000c0030c320490000000000000000000000000000000000000000000000000000a1812000000000000000000c9a0060018640900000000000000000000033000090
                else
                0x49000204a04a048000000000000000000000000000000000000000000001240a8000082050240000000000000000000000000009215000000000000000000000000000000000000000001205000000004850000000000000)
              else
              (bif Nat.ble k 35 then
                0x2080000000006182400000000000000000000200000c3090000000000000000000000001820000001840001900
                else
                (bif Nat.ble k 36 then
                  0xa280041000000000030c0030d20480000000000000000000000000000000000000000000000000001448100000000000000000036500186001a408000000000000000000000c800068
                  else
                  0x204a0480012052040000000000000000000000000000000000000000000481ba14000401209020000000000000000000000000020dc28000000000000000000000000000000000000000481d0800000010708000000000007)))
            else
            (bif Nat.ble k 40 then
              (bif Nat.ble k 38 then
                0xc0c00044000000000003180090000000000000000000f180000000000060080000000c6012000000000000f3000000003008000304000000003d80000000000000018800000000c800001a0000
                else
                (bif Nat.ble k 39 then
                  0x104100000000000000c30c0009200000000000000000000000000000000000000000000000000000002480000000000000000000000006186012400000000000000000000000000000
                  else
                  0x1205205204000920000000000000000000000000000000000000000000036c0540000248004900000000000000000000000000016028000000000000000000000000000000000000000036c2a00000000b0a0000000000000))
              else
              (bif Nat.ble k 41 then
                0xc0c0c03f044438000000018c60e1246000000000000000003f0e00000000001f807000001183848c0000000000070c0000000fc070001c1800000000c2000000000000007e7000000007300000640000
                else
                (bif Nat.ble k 42 then
                  0x92092092092000000000000000000000000000000000000000000000000000000000124920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3f3f3f3f003bbb800000000e739c06db000000000000000000000000000001ffe01f8000006e701b600000000000000000000ff00f8001e0e0000000000000000000000000000000000000000000000000))))))
      else
      (bif Nat.ble k 65 then
        (bif Nat.ble k 54 then
          (bif Nat.ble k 48 then
            (bif Nat.ble k 45 then
              (bif Nat.ble k 44 then
                0x7d6b40000000003db006a000000000000001da0000000ec0a80000000000000000000001ec068000385000c4
                else
                0x6b5ad0000000000000000db6000aa0000000000000000000000000000000000000000000000004a2a00000000128a00000000000000000db00150000000000025000005000)
              else
              (bif Nat.ble k 46 then
                0xa8a8a8a8000000000000000000000000a28a280000000000000000000001145400000000000000011450000000000000000000000000000000000000000514500000000000045000000000000000000
                else
                (bif Nat.ble k 47 then
                  0x294a00000000002480150000000000000002500000001205400000000000000000000001201400004280022
                  else
                  0xd00a52800000000000000604900215000000000000000000000000000000000000000000000000a185000000002861000000380000000060480428000000000050800070801)))
            else
            (bif Nat.ble k 51 then
              (bif Nat.ble k 49 then
                0xa8021616140000000000000000000000280861840000000000003800000004430a00000000000000044308000000007000000000000000000000000000014043080000000001910800000180000000108
                else
                (bif Nat.ble k 50 then
                  0x24024024000000000000ccc000104100000000db00000000024800005400000002012000000980020800001b60000024000a80000009000009802002c000090050000000000480002800000020028000040800000
                  else
                  0x294000000000000000000120000140000000000000000000000000000000000000000000000000145000000000051400000000000000001200028000000000000a00000a000))
              else
              (bif Nat.ble k 52 then
                0x21614014140000000000000000000000086101450000000000000c00000001028a0000000000000001028a0000000008000000000000000000000000000043080a0000000000640a000000200000000610
                else
                (bif Nat.ble k 53 then
                  0x240240009189180000000000cc330104018600000036240000000091b00005280000009048c0000036000c300000c4800000d800250000024600003600c00500003600a00000000123000290000000c0090000181000000
                  else
                  0x14141400000000000000000000000000051450000000000000000000000000a8000000000000000000a8000000000000000000000000000000000000000028a280000000000002a0000000000000000000))))
          else
          (bif Nat.ble k 59 then
            (bif Nat.ble k 56 then
              (bif Nat.ble k 55 then
                0x9189189180036c000000000033300061860380000004900000000036c00000a8000012401b6000001c01181c000012000000700005000000db00000c00700080000c0010000000006d800054000000700140000602000000
                else
                0x36c36c36c36c00000000000000000038e38e0000000000000000000000000000000006db6c00000000006e7000000000000000000000000ff0000000007800000000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 57 then
                0x1ffe0000000007f80f0000000000000000fc0000001f03800000000000000000000001f8380003860019
                else
                (bif Nat.ble k 58 then
                  0xfff0000000000000003fc0078000000000000000000000000000000000000000000000000005b80000000005b000540000000000001f8038000000000002c0280302
                  else
                  0x1dddc000000000000000000000000036d800000055000000000000005b8000000000000000016c0000150000000000000000000000000000000000006d800000a8000160001400000002820)))
            else
            (bif Nat.ble k 62 then
              (bif Nat.ble k 60 then
                0x36c36c36c36c00545454540000002cb2cb014a52800000514514000024900000000c361b608a2a00029658294a00008a28002480000050db051500096250014500120000028a280002480000022801200002804000000
                else
                (bif Nat.ble k 61 then
                  0x7000000000000000000c00008000000000000000000000000000000000000000000000000000a40000000000a4000a800000000000060004000000000000500500404
                  else
                  0x1c2220000000000000000000000000189200000012a00000000000000a40000000000000000029000002a0000000000000000000000000000000000031200000250000280002800000009040))
              else
              (bif Nat.ble k 63 then
                0x36c001891891890540129292800000b0145142814a5000014049248000109200000006188c4822494000528a052940002249000490000012624124a001284a0049200240000a024900010900000089002400009008000000
                else
                (bif Nat.ble k 64 then
                  0x22000000000000000000000000000024000000002800000000000000100000000000000000004000000400000000000000000000000000000000000048000000500000400004000000014080
                  else
                  0x189189000240240129280282800000145008205281080000492028a000024240000003024120085140003041030420000851400112000002890028a0002409000a28004800024901400024200000214008800014010000000)))))
        else
        (bif Nat.ble k 76 then
          (bif Nat.ble k 70 then
            (bif Nat.ble k 67 then
              (bif Nat.ble k 66 then
                0x240240240000000282828000000000208200008420000000a28a00000004900000000490000015000000480004800000150000028000000c0000c000004010003000008000051450000049000000540014000060020000000
                else
                0x7e381c01e6181a47d69a7d6b5fffe618693db7feafb0e00b0c0a4769dafec30a4edfabfe00007007006060479869edfebd853bd784dd)
              else
              (bif Nat.ble k 68 then
                0x3ffc00000000003fc0000003c0000fc000007c0000e0003f000007000e00300c040e381c0066180a40d69a0d6b43fe6618290db1faa7b0e00b0c0a4769dafec30a4edfabfe00007007006060479869edfebd853bd784dd
                else
                (bif Nat.ble k 69 then
                  0xfff1f807f9e0f60ffdf0fffe3fe7f9e3d8ff9fbf7fcfc0fcf0f67fdfffff3cf6ffffffff8007e07e0787867fe7dffffffe7bfffe6ff
                  else
                  0x38038000000000030300000002200034d00000d680007e00c30000024006c00f0280c000000000000000000000000000000000000000000e8900e8a0f664190d3a28f6c9affe180004806c0785066004181842747b37f4697)))
            else
            (bif Nat.ble k 73 then
              (bif Nat.ble k 71 then
                0x3ffc0000000003fc000003c00003f000003e0001c0000fc0000e001c00c0302003f1f80079e036007df007fe07e079e0d81f878f33cfc03cf0363fcff7cf3c367ef3dfff8007e07e0787867fe7dffffffe7bfffe6ff
                else
                (bif Nat.ble k 72 then
                  0x38038000000000030300000002200034d00000d680007e00c30000024006c00f0280c0fc0000078000c00f8000f8003807800300e0183042890028a0362409050a283648a3de180004806c0785066004181842747b37f4697
                  else
                  0x3ffff007ff83f007ff807fe07e07ff8fc1f878f33fff83ffc3f3feff7cfff3f7ef3dffffe07fc7fc7e7e77ffffffffffffffffffff))
              else
              (bif Nat.ble k 74 then
                0x3f03f03f00000003c3c3c0000333003efbe000fffe007fc0f3cf00036c07fc0fc3f0e0000000000000000000000000000000000000000003fdb03ffc3f3f0fc78fff3f7ef3df9e7806d87fc7e7e77e071f1e737ffffffffff
                else
                (bif Nat.ble k 75 then
                  0x240240240000000282828000033300208200008420004900a28a00036c04900a83f0e4900000150001c048000480012015000702805070c00000000000000000000000000005145006d8490547e754071414736062265ffff
                  else
                  0x3ffc000000003fc00003c00000fc00001f0003800003f0001c00380300c100001ff0001f8070001f8003e00e001f81c038183100ff800fc0707e1f1c03f070e30cffffe07fc7fc7e7e77ffffffffffffffffffff))))
          else
          (bif Nat.ble k 81 then
            (bif Nat.ble k 78 then
              (bif Nat.ble k 77 then
                0x3f03f03f00000003c3c3c0000333003efbe000fffe007fc0f3cf00036c07fc0fc3f0e003fe00007e0038007e0007c007007e00e01c060c200db000fc070701c1803f070e30cf9e7806d87fc7e7e77e071f1e737ffffffffff
                else
                0x240240240000000282828000033300208200008420004900a28a00036c04900a83f0e4900000150001c048000480012015000702805070c3f0003f0038380e060fc03870c315145006d8490547e754071414736062265ffff)
              else
              (bif Nat.ble k 79 then
                0x1ffe001fe078001f8003e00e001f81c038183100fff00ff0787e1f1c03f070e30cffffffffffffffffffffffffffffffffffffff
                else
                (bif Nat.ble k 80 then
                  0x3fe3fe3fe3fe0003f3f3f3f003bbb83fffffc0fffff07ff8ffffff03ffc7ff8ff3fcf00000000000000000000000000000000000000000000fff00ff0787e1f1c03f070e30cffffffffffffffffffffffffffffffffffffff
                  else
                  0x36c36c36c36c0003f3f3f3f003bbb838e38e00e739c06db0ffffff03ffc7ff8ff3fcf6db6c001ffe01f86e7006e701b61ffe07e3fc7e7ce00000000000000000000000000007fffffffffffffffffffffffffffffffffffff)))
            else
            (bif Nat.ble k 84 then
              (bif Nat.ble k 82 then
                0x3fe3fe3fe3fe0003f3f3f3f003bbb83fffffc0fffff07ff8ffffff03ffc7ff8ff3fcf00001ffe001fe078001f8003e00e001f81c0381831000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 83 then
                  0x36c36c36c36c0003f3f3f3f003bbb838e38e00e739c06db0ffffff03ffc7ff8ff3fcf6db6c001ffe01f86e7006e701b61ffe07e3fc7e7ce00fff00ff0787e1f1c03f070e30c80000000000000000000000000000000000000
                  else
                  0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 85 then
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 86 then
                  0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000
                  else
                  0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)))))))
    else
    (bif Nat.ble k 131 then
      (bif Nat.ble k 109 then
        (bif Nat.ble k 98 then
          (bif Nat.ble k 92 then
            (bif Nat.ble k 89 then
              (bif Nat.ble k 88 then
                0x7fc7fc7fc7fc00fcfcfcfc1dddc0ffffff07ffff8fff03fffffc7ff8fff3fcff7fe381c01e6181a4000000000000000000000000000b0e00b0c0a4000000000000000007e000070070060604000000000000000000000
                else
                0x7fc7fc7fc7fc00fcfcfcfc1dddc0ffffff07ffff8fff03fffffc7ff8fff3fcff78000000000000007d69a7d6b5fffe618693db7feaf00000000000769dafec30a4edfab8000000000000000079869edfebd853bd784dd)
              else
              (bif Nat.ble k 90 then
                0xd34d3406b5ad0fff030c30c04920db63fcaa7fe381c01e6181a47d69a7d6b5fffe618693db7feaf000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 91 then
                  0xfc0fc0fc00003c3c3c00ccc001f7df001ef780db000ffffc0ff81ff0fc3f381c7038019860520528a052941b66618290db1faa74c1c04c30521284a2ec30a4edfab81f8000e00e018182198286c7a9d853bd784dd
                  else
                  0x38000007007007030000c0c0c2011100d145140694a50edb030c30c04920db63fcaa78e381c0066180a40528a052941b66618290db1faa70000000000064190d0000000000000000000000000000600418184200000000000)))
            else
            (bif Nat.ble k 95 then
              (bif Nat.ble k 93 then
                0xfc0fc0fc00003c3c3c00ccc001f7df001ef780db000ffffc0ff81ff0fc3f380000000000000007bcf07bde1b67f9e3d8ff9fbf7000000000001bc6f2ff3cf6fffff800000000000000001fe3c7e7bdfe7bfffe6ff
                else
                (bif Nat.ble k 94 then
                  0x34d1e79ed69ef7fedbc30f3cf24db6dffffebff8fff1f807f9e0f607bcf07bde1b67f9e3d8ff9fbf7e8900e8a0f60000003a28f6c9affe180004806c0785060000000000747b37f4697
                  else
                  0x240240240000028282800333000000000000000000000a28a00db01240a83f38924120055140f6000000000000055143d892153f7e8900e8a0f664190d3a28f6c9aff80000000000000000000000000000000000000))
              else
              (bif Nat.ble k 96 then
                0x1c01c0000000c0c0004400001c7000031800900003ffc01f803f03c0f18000e0700061809000c3000c6012079e0d81f878f303038030c0900c0304f3c367ef3d8007e001c01c0606101e0c0e18c9e19d9be6ff
                else
                (bif Nat.ble k 97 then
                  0x7007000000e00e0c0c000303110089451e186529e31b6c9c30f3cf24db6dffffebff803f1f80079e036000c3000c6012079e0d81f878f32890028a0361b06c28a283648a3de180004806c0785061e03070631141911b4697
                  else
                  0x240240240000028282800333208006188400c64812000a28a00db01240a83f38924120055140f64030c4031902455143d892153f72890028a0362409050a283648a3d80000000000000000000000000060622640000))))
          else
          (bif Nat.ble k 103 then
            (bif Nat.ble k 100 then
              (bif Nat.ble k 99 then
                0x1c01c0000000c0c0004400001c7000031800900003ffc01f803f03c0f1800000000000000000e3800c601207ff8fc1f878f30000000000000e0304fff3f7ef3d8000000000000000001f8e0e18c9f9dd9bffff
                else
                0x1e79e1c77bde31b6c9f3cf3fff6dfffffffffff803ffff007ff83f000e3800c601207ff8fc1f878f33fdb03ffc3f0000000fff3f7ef3df9e7806d87fc7e7e700000000001f9dd9bffff)
              else
              (bif Nat.ble k 101 then
                0x24024024036c36c2828283f3f3333b800000000000000000a28a3fff6dfc93fabffffc936db6157ff9ff000000000000157ffffe9fd7fff3fdb03ffc3f3f0fc78fff3f7ef3dd145006d8490547e754071414730000001ffff
                else
                (bif Nat.ble k 102 then
                  0xe00e00e000001c303030000c8880461861c018c6301248f3cf3f036dc7ff8ff3fcf00001ff0001f80700000000000000000000000000000db000fc0700e0304000000000079e7806d87fc7e7e701f8e0e18c80000000000
                  else
                  0x24024024036c36c2828283f3f3333b98618007631801a481a28a3f036dc4938ab3fcf4936db6157ff9ff26003a600690357e07e29c567ce00db000fc070701c1800000000005145006d8490547e754071414731f9dd9a0000)))
            else
            (bif Nat.ble k 106 then
              (bif Nat.ble k 104 then
                0x71c71c018c6301248ffffff03ffc7ff8ff3fcf00001ffe001fe0780000000000000000000000000000fff00ff07800000000000000007ffffffffffffffff800000000000000000000
                else
                (bif Nat.ble k 105 then
                  0x36c36c36c36c3ffff3f3f3f3ffbbbbc00000000000000000ffffff03ffc7ff8ff3fcf6db6dffffffffff8000000000001ffe07e3fc7e7ce00fff00ff0787e1f1c00000000007ffffffffffffffffffffffffff80000000000
                  else
                  0x3ffc00000003fc0003c000003f00000f800700000000000000000000000001ffe001fe078001f8003e00e0000000000000000fff00ff0787e1f1c00000000007ffffffffffffffffffffffffffffffffe0000))
              else
              (bif Nat.ble k 107 then
                0x3ffc00000003fc0003c000003f00000f8007000000fc003800700c03080001ffe001fe078001f8003e00e001f81c038183100fff00ff0787e1f1c03f070e30cffffffffffffffffffffffffffffffffffffff
                else
                (bif Nat.ble k 108 then
                  0x36c36c36c36c3ffff3f3f3f3ffbbbbc71c71c018c63012480000000000000000000006db6dffffffffff918e0118c049000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3ffc00000003fc0003c000003f00000f8007ffffff03ffc7ff8ff3fcf00001ffe001fe078001f8003e00fffe07e3fc7e7ce00fff00ff0787e1f1ffc0f8f1cf300000000000000000000000000000000000000)))))
        else
        (bif Nat.ble k 120 then
          (bif Nat.ble k 114 then
            (bif Nat.ble k 111 then
              (bif Nat.ble k 110 then
                0x3fffffffffffffffffffffffffffffc000000000000000000000000000000000000007ffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                0x3fffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000007ffffffffffffffffffffffffffe00000000000000fffffffffffffffffc000000000000000000000000000000000000000000000000)
              else
              (bif Nat.ble k 112 then
                0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000fffffffffff800000000000000007ffffffffffffffff800000000000000000000
                else
                (bif Nat.ble k 113 then
                  0x36c36c36c36c00fcfcfcfc1dddc02cb2cb07ffff8fff00f3cf3c36d8fff3fcff780c361b619e7e5bfd69a00000001e6186900000000050db4f3f5bf680002c30a4000000079e786d8ff9f9fbf98680000058500018400
                  else
                  0x3ffc36c36c36c36ffcfcfcfcffddddc0d34d340000000000030c30c049200000000007efb7db7fffffff8000000000000000000000000004a1240000000000000000000000001861809200000000000000000000000000000)))
            else
            (bif Nat.ble k 117 then
              (bif Nat.ble k 115 then
                0x36c36c36c36c00fcfcfcfc1dddc02cb2cb07ffff8fff00f3cf3c36d8fff3fcff780c361b619e7e5b800007d6b5ffe0000003db7feaf050db4f3f5b801dafc00000edfab8079e786d8ff9f9fb80001edfeb8003bd600dd
                else
                (bif Nat.ble k 116 then
                  0x3ffc36c36c36c36ffcfcfcfcffddddc000000006b5ad0fff000000000000db63fcaa7fefb7db7ffffffffd69a7d6b5fffe618693db7feaf000004a2a5bf69dafc00000000000000000000db1f953f9869edfeb80000000000
                  else
                  0xa8a8a8a81dddc0d34d3406b5ad0fff00000000000000000000000000000114545bfd69a7d6b5ffe000000000000004a1244a2a5bf69dafc000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 118 then
                0x2402402400003c3c3c00ccc0001041001ef780db0000c30c02480db0543f3800020120061e0982945052941b61986148490aaa700009030f098944a2d30c52245ab80006180480d8287986614242a9a6288d6624d
                else
                (bif Nat.ble k 119 then
                  0x36c36c024024024fcfc3c3c3ddcccf400a28a0694a50edbc0030c320490c92354aa786db2d927fffeff8528a052941b66618290490aaa7a18124a2a5b9284a2c00000c9a006001864090c91a95399828242a980033000090
                  else
                  0x49000204a04a04800a8a8a8a81dddc0d145140694a50edb0000000000001240a800008205024114545bf528a75295db6000000092150004a1244a2a5bf69dafc000000000000000000001205000000004850000000000000))))
          else
          (bif Nat.ble k 125 then
            (bif Nat.ble k 122 then
              (bif Nat.ble k 121 then
                0x2402402400003c3c3c00ccc0001041001ef780db0000c30c02480db0543f3800020120061e098000007bde1b600000006d8abf700009030f098006f2c00000365ff80006180480d8287980000362bd8000cfe006f
                else
                0x36c36c024024024fcfc3c3c3ddcccc0000000d69ef7fedb000000000006cdbf56bff86db2d927fffeff87bcf07bde1b67f9e3d86d8abf700000ebafff9bc6f2fa28f6000ff8000000006cdfad7f9fe3c362bdf47807f4607)
              else
              (bif Nat.ble k 123 then
                0xa8aabebebddffff4d1e79ed69ef7fedb000a28a00db00000003f3800000005575efff7bcf77bdfdb655143d800003f7eb936ebafffffdffffa28f6c9aff80051401b000000799543c0003df47b37e0000
                else
                (bif Nat.ble k 124 then
                  0x240240240000003c3c3c0000ccc00a280041529e0036c030c0030d204a4c0542b0e0009249007ff83f000c300000000079e0d80000000144812bac3f00c0000a283636500186001a40a4c2a56701e0c000001418c814668
                  else
                  0x204a048001205204a8aabeb2b1dffb9451e186529e0036c0000a28a00db481ba143024012090255758ff378c337800d8055143da0dc2b042b9362bac3f3fcfc78a283648a0000051401b481d08611543d070b114191000007)))
            else
            (bif Nat.ble k 128 then
              (bif Nat.ble k 126 then
                0x240240240000003c3c3c0000ccc0000000007bde0036c00000000000036c0543f0e0009249007ff83f000e38000000007ff8fc0000000000003ffc3f00e0000fff3f0000000000000036c2a7e701f8e000001f9c001ff00
                else
                (bif Nat.ble k 127 then
                  0x2bebebff3f3fffb9e79e1c77bde0036c0a28a3fff6df8000003f0e0000000157ff9ff378e3b7800d8157ffffc000070c3fdb73ffc3f3fefc78fff3f7ef0051451fedb800007e755ffe000731f9dd81fff8
                  else
                  0x1c01c00000000000000000001c7000000000000003ffc01f803f03c0000000000e0000000000e38000000007ff8fc1f878000000700000000e0000fff3f7ef0000001f8038038180001f8e0e1801f9dd81ffff))
              else
              (bif Nat.ble k 129 then
                0x1c01c0000000c0c0004400001c7000031800900003ffc01f803f03c0f18000000e0000600800e3800c601207ff8fc1f878f30000700030080e0304fff3f7ef3d80001f8038038181881f8e0e18c9f9dd9bffff
                else
                (bif Nat.ble k 130 then
                  0x1205205204000922b2b2b3f003bbb8061861c00000000000a28a3f036dc36c05400002480049157e01f8118e00000000157e07e1602800000db700000007e0000000000000051451fedbb6c2a00055ffeb0a0000000000000
                  else
                  0x1c01c0c0c0c03f04443800001c718c60e124600003f0001c0038033f0e0000000e001f807000e39183848c07e00e01c0670c0000700fc0700e1c18fc03870cc200001f80380381fe701f8e0e1f31f9dde40000))))))
      else
      (bif Nat.ble k 153 then
        (bif Nat.ble k 142 then
          (bif Nat.ble k 136 then
            (bif Nat.ble k 133 then
              (bif Nat.ble k 132 then
                0x3f3f3f3f003bbb8071c71c00000000000ffffff03ffc000000000000000001ffe01f8118e000000001ffe07e0000000000fff00000007e000000000000007ffffffff800000007fffe0000000000000000
                else
                0x1c01c01c01fffc00000000000000071c71ff0000000000ffffff03ffc7ff8ff000000001ffe0000000118ff80000001ffe07e3fc7e00000fff00000007e0003fc0f8f1c007fffffffffffff8007fffffff807ffff800000)
              else
              (bif Nat.ble k 134 then
                0x1c01c01c01fffc0c0c0c0ffc4447c71c71ff18c63f924ffffffffffffffffffffff80001ffe001fe07918ff918fe49fffffffffffffff00fff00ff0787e1f1fffffffffffffffffffffffffffffffffffffffffffffffff
                else
                (bif Nat.ble k 135 then
                  0x1c01c01c01fffff3f3f3f003bbb8071c71ffe739c06db000000000000000000000000001fffffe01f8118ffee701b600000000000000000fffff00f807fe0e0000000000000000000000000000000000000000000000000
                  else
                  0x3ffffffffffffffc000000000000003fffffff00000000000000000000000000000007ffffffe00000007ffff8000000000000000000000fffff0000007fe0000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 139 then
              (bif Nat.ble k 137 then
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000001ffffffc0000000fffffffffffffe0003fffff000007ffffffffffffffffffffe000007ffc001ff00
                else
                (bif Nat.ble k 138 then
                  0x3fffffffffffffffffffffffffffffffffffff0000000000fffffffffff80000000007fffffffffffffffffff80000001ffffffc0000000fffff0000007fe000000000000007ffffffff800000007fffe0000000000000000
                  else
                  0x36c36c36c36c00545454541dddc02cb2cb014a528fff0051451436d82493fc55780c361b608a2a5b82965fd6b400008a296fdb006a0050db05155b897da001455bec0a80028a286d8249f8ab82297ec06802af8502bc4))
              else
              (bif Nat.ble k 140 then
                0x3ffc36c36c36c36ffc54545457ddddff2cb2cb06b5ad0000fc514517b6d8db6000aa07efb7db7eebabfffffff80000001eebaffc0000000b5edb4a2a007fe000128a00000007e28a2f6d8db001507bafe0000025000005000
                else
                (bif Nat.ble k 141 then
                  0x3fffb6fb6fb6fb6c00a8a8a8a800003fffffff000000000000a28a2800000000000007efb7db611454007ffff8000000011450000000000fffff0000007fe0000000000000000514500000000000045000000000000000000
                  else
                  0x36c36c36c36c00545454541dddc02cb2cb014a528fff0051451436d82493fc55780c361b608a2a5b8296580001ffe08a296c007f80f050db05155b89600fc1455b01f038028a286d8249f8ab8229601f8382ac3862b19))))
          else
          (bif Nat.ble k 147 then
            (bif Nat.ble k 144 then
              (bif Nat.ble k 143 then
                0x3ffc36c36c36c36ffc54545457ddddff2cb2cb0000000ffffc514517b6d80003fc007fefb7db7eebabffffffffd6b5fffeebafffdb7feafb5edb00005bfffdafc0005bedf007e28a2f6d8001f803fbaffedfeb802fb8003d8
                else
                0x3fffb6fb6fb6fb6c00000000001dddffffffff06b5ad0fff0000000036d8db63fc0007efb7db6000005bffffffd6b5ffe000016fdb7f800fffff4a2a5bfffdafd28a5bedf0000000006d8db1f80000017edf80252fb800000)
              else
              (bif Nat.ble k 145 then
                0x36c36c0000000005454000001dc000b2c0000d00a528e0014500001b00604930215406db0d802a8a0f607bcf052940002a8a3d849002a0146c0a185521bc4a0286152240038a28003606049842a0aa3c2402850a88070a41
                else
                (bif Nat.ble k 146 then
                  0x3b6fb6db01b01b00a8021616141d113ffde79e0694a50e00280861843490c92300003f6db0d804430a5277bcf75295c00443094b4960007ffff64a2a527fddad128a52eda001404308690c91800191095a5801a52bb000108
                  else
                  0x36c36c0000000005454000001dc000b2c00000000007e0014500001b000000f0000c06db0d802a8a0f607bcf07bde0002a8a3d86d803f0146c00000f61bc6f00000f6360fc0a2800360000780060aa3c3603c0078c780666)))
            else
            (bif Nat.ble k 150 then
              (bif Nat.ble k 148 then
                0x3b6fb6db01b01b000000000001df333ffde79ed69ef7fe0000000001bdb6cdbf003f076db0d8000000f677bcf77bdfc0000003db6de03f0ffff6ebaff67fdffd3aebf6ffaff80000037b6cdf80780003db783c75fbf7e1867
                else
                (bif Nat.ble k 149 then
                  0x3c3c3c000000000000001ef780000000c30c00000db0003f3800000000061e000000007bde00000618006d803f700000030f000006f000c300360ff80006180000d80079801803603d8180c7e196f
                  else
                  0x2402402400003c3c3c00ccc0001041001ef780db0000c30c02480db0543f3800020120061e098002087bde1b600618246d8abf700009030f098026f2c0c309365ff80006180480d8287980182362bd8184cfe196f))
              else
              (bif Nat.ble k 151 then
                0x1b01b01b00000002161401414113001e79e000529e000000861014512c024c000030c36c00001028a0c03780037800001028a30160003083fdb02bac003f0fc00aeb007e00043080a25824c0006640a30b00321581c001e70
                else
                (bif Nat.ble k 152 then
                  0x2402400091891800003c3030cc3301040186001ec636240000c30c91b00db5283020009048c0061836000c307b18c4800618d86da530400246030c3600c6c500c33636ac200006192300da90610018c369310198d64196f
                  else
                  0x1b01b01b00000000000000000333001e79e0007bde000000000000036c036c0003f0036c0000000001c03780037800000000070160007003fdb03ffc003f0fc00fff007e0000000006d836c007e000070b00701f81c01f8e0)))))
        else
        (bif Nat.ble k 164 then
          (bif Nat.ble k 158 then
            (bif Nat.ble k 155 then
              (bif Nat.ble k 154 then
                0x3c3c3ff3f00000000000007bdfce00000c30fffc00036ff003f0e0000000007ff8000000037f3800007ff8017f8070c000003ffc00000fc00fff007e0c206187f80036f807e701f80be0731f81c65ffff
                else
                0x2402402493c93c3c3c3ffffcccffc10411c77bdfffb6ff0c30fffc93fb6ff57ffff8009249e07ffe3f800e3b7ffedfe07ff8fd7faffff0024f3fff3f80eff7cfff3f7efff86187f927b6fabfff81f8ebebff9f9ddffffff)
              else
              (bif Nat.ble k 156 then
                0x9189189180036c0303033f0033300061860386319c049000c30ff036c036f8a8000012401b6007e01c01181c2670120007e07017c5000000db03f00c0070e080fc0c07100006187fed836fd400001ff0bf4001fe1e000000
                else
                (bif Nat.ble k 157 then
                  0x3f3f3f3f000000000000000e739c00000ffffff000007ff800000000000001ffe0000000006e700001ffe0003fc0000000000ff0000001e003fc000f00007fffff8007ff800007ff81fe0007f83c000000
                  else
                  0x93c93c93c93ffffffffffffffffffc71c71fffffffffffffffffffffffffffffffff92493ffffffffff918ffffffffffffffffffffffff00fffffffff87fffffffffffffffffffffffffffffffffffffffffffffffffffff)))
            else
            (bif Nat.ble k 161 then
              (bif Nat.ble k 159 then
                0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe001fffffffff807f0ffffffffffffffff03ffffffe0fc7ffffffffffffffffffffffe07c7fffc79ffe6
                else
                (bif Nat.ble k 160 then
                  0x3fffffffffffffffffffffffffffffffffffffffffff8000fffffffffffffff003ff07fffffffffffffffffffffffe001fffffffff807f0fffffffff007ffff03fff00fe0007fffffffffff807f87fffffe07c7f83c01f8e0
                  else
                  0x3ffffffffffffffffffffffffc00003fffffffffffff8000fffffffc0007fff0000007fffffffffffe007ffffffffe001ffff803ff80000fffffffff007ffff03fff00fe0007fffff8007ff800007ff81fe0007f83c000000))
              else
              (bif Nat.ble k 162 then
                0x3ffc000000000003fc00000003c0003f000000f800000ffffc00000380070003ff007fe381c01e6181a47d69a7d6b4001e618693db006a0b0e00b0c05bf69da02c305bec0547e00007007001fe03f9869ec068582f82983c2
                else
                (bif Nat.ble k 163 then
                  0x3fff803803803803ff030303001dddffd34d34feb5ad0000ff0c30c036dfdb60005507e381c01e61805bfd69a7d6b4001e61816fdb00150faf24faea00769da03eba00ec0007f861806dfdb000a879817ec0147d038002820
                  else
                  0x3ffc000000000003fc00000003c0003f000000f800000000fc00000380070000030007e381c01e6181a47d69a7d6b5fffe618693db7feafb0e00b0c000769dafec3000edf03fe00007007000060079869edfebd803b8780d9))))
          else
          (bif Nat.ble k 169 then
            (bif Nat.ble k 166 then
              (bif Nat.ble k 165 then
                0x3fff803803803803ff0303030000003fd34d34feb5ad0fffff0c30c00007db63fc007fe381c01e6180007d69a7d6b5fffe618003db7f80ffaf24faea5bf69daffeba5bedf57ff86180007db1f803f9801edf83fd2fbae031b
                else
                0x1dddc00000000000000fff0000000036d80003fc55780000000000005b8000000001ffe000016c007f95f0000000005b80000fc0005b01f5780000006d8001f8ab8001601f97802c3ae2b3b)
              else
              (bif Nat.ble k 167 then
                0x36c36c36c36c00545454541dddc02cb2cb014a528fff0051451436d82493fc55780c361b608a2a5b829658294bffe08a296c24ff95f050db05155b89625fc1455b13f578028a286d8249f8ab8229613f9782ac7ae2b3b
                else
                (bif Nat.ble k 168 then
                  0x38038000000000030300000001c22234d00000d680000e00c30000018926c003012a47000000180000a47000070001c01800029300602a8e8900e8a05264190d3a2852c9a57e180003126c018252600298182a742b32e9253
                  else
                  0x36c00189189189054012929281d110b0145142814a50f241404924834910923a855786188c4822494520528a05295e482249148497515f12624124a521284ad04925225a578a02490691091d0ab8891425d178928b2e2b3b)))
            else
            (bif Nat.ble k 172 then
              (bif Nat.ble k 170 then
                0x38038000000000030300000000000034d00000d680007e00c30000000006c00f0000c7000000180000007000070001c0180000030060008e8900e8a0f664190d3a28f6c9affe180000006c0780066000181802747b37e0617
                else
                (bif Nat.ble k 171 then
                  0x1df33000000000000007f2400000001bdb0000fa97ff8000000000000f60000000001e4800003d800753ff000000000f600000d0000f601aff80000037b0007d2ff8003c01d3f807837ebf7f
                  else
                  0x36c36dbfdbfdbfc54557d7d7ddfffcb2df7df295ef7ffff1455d75dbff92dbffd7ff86dbedfe2aebeff87bef87bdfffe2aebbfc6dffbff176ff175fff9be6ffc5d7ff37fff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7f))
              else
              (bif Nat.ble k 173 then
                0x189189000240240129280282811300145008205281084900492028a12c02424a8170e3024120085140c030410304212008514301125030c2890028a0c02409080a28c0490c2249014258242542e721430894331461264bf7f
                else
                (bif Nat.ble k 174 then
                  0x33300000000000000004900000000036c00000a83f0e0000000000001c000000000012000000700005070c000000000c00000080000c0010c20000006d8000547e700070014730060265ffff
                  else
                  0x1bfdbfdbfffffffd7d7d7fffffffffdf7dffff7bdfffffff5d75fffffffb6ffffffffb6fffffeaffffffb7fffb7fffffeafffffd7ffffff3ffff3fffffbfefffcfffff7ffffaebafffffb6ffffffabffebffff9ffdfffffff))))))))
  else 0)
private def tab3_idx (j : Nat) : Nat :=
  (bif Nat.ble j 191 then
  (bif Nat.ble j 63 then
    ((0x26252423010122212001011f1e1d011c1b1a010119181716010115141301011211100101010f0e010d0c0b0a0101090807010106050401010103020101010100 >>> (j*8)) &&& 0xff)
    else
    (bif Nat.ble j 127 then
      ((0x10101010101010101420101010141400101013f3e3d01013c3b3a39013801010101373601010135343301013231302f01012e2d2c012b2a0101012928270101 >>> ((j-64)*8)) &&& 0xff)
      else
      ((0x5a590101010f5801010101545756555401010d53520a010151504f01014e4d4c01014b4a49010106484701010146450101010344010101014301010101000101 >>> ((j-128)*8)) &&& 0xff)))
  else
  (bif Nat.ble j 319 then
    (bif Nat.ble j 255 then
      ((0x790101787776010175747301011f72710101016e70576f6e01016b6d6c1a016b6a69680101196766160101656463010162616001015f5e5d0101125c5b010101 >>> ((j-192)*8)) &&& 0xff)
      else
      ((0x96989733019695949301013292912f0101908f8e01018d8c8b0101888a89578801010186872a01018685840101818382270181807f7e0101267d7c2301017b7a >>> ((j-256)*8)) &&& 0xff))
    else
    (bif Nat.ble j 383 then
      ((0x42010101afae010101acad400101acabaa0101a7a9a83d01a7a6a5a401013ca3a2390101a1a09f57010101019e380101019e9d0101019b9c3601019b9a990101 >>> ((j-320)*8)) &&& 0xff)
      else
      ((0x570101010157010101015701010101af >>> ((j-384)*8)) &&& 0xff))))
def tab3 : GraphTable := ⟨706,tab3_ver,tab3_ent,tab3_idx,bitsTableFn⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows3 : tab3.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks3 : tab3.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound3 : tab3.Sound := ⟨rows3,masks3⟩
def cs3_3 : List (List Nat) := [[84,31,27],[85,49,28],[89,66,58],[100,69,40],[119,107,75],[122,110,76],[633,576,412],[625,570,411],[624,569,408],[617,564,410],[616,563,407],[600,394,255],[600,549,255],[600,549,394],[600,549,412],[600,576,394],[600,576,412],[596,544,393],[596,544,411],[596,570,393],[596,570,411],[592,564,410],[549,379,255],[549,394,255],[544,393,254],[543,391,251],[527,379,241],[527,379,255],[527,394,255],[493,384,353],[492,383,352],[481,466,314],[478,313,213],[478,463,213],[478,463,313],[475,231,211],[475,373,336],[475,373,353],[475,460,211],[475,460,231],[475,460,353],[475,460,373],[466,301,214],[466,314,214],[463,313,213],[462,311,212],[460,231,211],[460,373,353],[459,230,210],[453,301,191],[453,301,214],[453,314,214],[449,221,203],[449,221,211],[440,287,203],[440,298,203],[440,298,287],[440,373,336],[440,373,353],[434,273,170],[434,273,204],[433,176,169],[433,221,203],[433,221,211],[433,287,203],[433,287,221],[298,287,203],[287,221,203]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all3_3 : tab3.allCliques 3 = cs3_3 := by decide +kernel
def perm3 : List Nat := [667,4251,1115,8283,5147,8731,723,4307,1619,12371,5651,12819,1227,8395,1675,12427,9739,13323,5315,8899,5763,12931,9795,13379,730,4314,1626,12378,5658,12826,1738,12490,13834,5826,12994,13890,1241,8409,1689,12441,9753,13337,1745,12497,13841,9921,13505,13953,5336,8920,5784,12952,9816,13400,5840,13008,13904,9928,13512,13960]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration3 : (List.range tab3.n).map tab3.get = enumerate perm5 perm3 := by decide +kernel
def tbl3 : Lists := ⟨cs3_3,[]⟩
def c3_0 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r3_0 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_0 : expanded tab3 tbl3 c3_0 = r3_0 := by decide +kernel
def c3_1 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r3_1 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_1 : expanded tab3 tbl3 c3_1 = r3_1 := by decide +kernel
def c3_2 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r3_2 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_2 : expanded tab3 tbl3 c3_2 = r3_2 := by decide +kernel
def c3_3 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r3_3 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_3 : expanded tab3 tbl3 c3_3 = r3_3 := by decide +kernel
def c3_4 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r3_4 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_4 : expanded tab3 tbl3 c3_4 = r3_4 := by decide +kernel
def c3_5 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r3_5 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_5 : expanded tab3 tbl3 c3_5 = r3_5 := by decide +kernel
def c3_6 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r3_6 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_6 : expanded tab3 tbl3 c3_6 = r3_6 := by decide +kernel
def c3_7 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r3_7 : List Nat := List.map unfoldDeck [0xec9ec8ec7ec6ec5ec4]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_7 : expanded tab3 tbl3 c3_7 = r3_7 := by decide +kernel
def c3_8 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r3_8 : List Nat := List.map unfoldDeck [0xed2ec8ec7aa3ed1aa1]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_8 : expanded tab3 tbl3 c3_8 = r3_8 := by decide +kernel
def c3_9 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r3_9 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_9 : expanded tab3 tbl3 c3_9 = r3_9 := by decide +kernel
def c3_14 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r3_14 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_14 : expanded tab3 tbl3 c3_14 = r3_14 := by decide +kernel
def c3_15 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r3_15 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_15 : expanded tab3 tbl3 c3_15 = r3_15 := by decide +kernel
def c3_16 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r3_16 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_16 : expanded tab3 tbl3 c3_16 = r3_16 := by decide +kernel
def c3_17 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r3_17 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_17 : expanded tab3 tbl3 c3_17 = r3_17 := by decide +kernel
def c3_18 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r3_18 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_18 : expanded tab3 tbl3 c3_18 = r3_18 := by decide +kernel
def c3_19 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r3_19 : List Nat := List.map unfoldDeck [0xabfabeabdaa3aa2aa0,0xabfabeabdaa3aa1aa0,0xabfabeabdaa2aa1aa0,0xabfabeabdaa3aa2aa1]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_19 : expanded tab3 tbl3 c3_19 = r3_19 := by decide +kernel
def c3_26 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r3_26 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_26 : expanded tab3 tbl3 c3_26 = r3_26 := by decide +kernel
def c3_27 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r3_27 : List Nat := List.map unfoldDeck [0xed9ed8ed7ed6ed5ed4,0xed9ed8ed7edcedbeda]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_27 : expanded tab3 tbl3 c3_27 = r3_27 := by decide +kernel
def c3_28 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r3_28 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_28 : expanded tab3 tbl3 c3_28 = r3_28 := by decide +kernel
def c3_35 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r3_35 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_35 : expanded tab3 tbl3 c3_35 = r3_35 := by decide +kernel
def c3_40 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r3_40 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_40 : expanded tab3 tbl3 c3_40 = r3_40 := by decide +kernel
def c3_41 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r3_41 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_41 : expanded tab3 tbl3 c3_41 = r3_41 := by decide +kernel
def c3_42 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r3_42 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_42 : expanded tab3 tbl3 c3_42 = r3_42 := by decide +kernel
def c3_43 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r3_43 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_43 : expanded tab3 tbl3 c3_43 = r3_43 := by decide +kernel
def c3_44 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r3_44 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_44 : expanded tab3 tbl3 c3_44 = r3_44 := by decide +kernel
def c3_45 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r3_45 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_45 : expanded tab3 tbl3 c3_45 = r3_45 := by decide +kernel
def c3_49 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r3_49 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_49 : expanded tab3 tbl3 c3_49 = r3_49 := by decide +kernel
def c3_50 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r3_50 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_50 : expanded tab3 tbl3 c3_50 = r3_50 := by decide +kernel
def c3_51 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r3_51 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_51 : expanded tab3 tbl3 c3_51 = r3_51 := by decide +kernel
def c3_56 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r3_56 : List Nat := List.map unfoldDeck [0xeedeeceebeeaee9ee8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_56 : expanded tab3 tbl3 c3_56 = r3_56 := by decide +kernel
def c3_60 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r3_60 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_60 : expanded tab3 tbl3 c3_60 = r3_60 := by decide +kernel
def c3_61 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r3_61 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_61 : expanded tab3 tbl3 c3_61 = r3_61 := by decide +kernel
def c3_62 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r3_62 : List Nat := List.map unfoldDeck [0xad4ad3ad2ad1ad0acf]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_62 : expanded tab3 tbl3 c3_62 = r3_62 := by decide +kernel
def c3_65 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r3_65 : List Nat := List.map unfoldDeck [0xefeefdefcefbefaef9]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_65 : expanded tab3 tbl3 c3_65 = r3_65 := by decide +kernel
def c3_68 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r3_68 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_68 : expanded tab3 tbl3 c3_68 = r3_68 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done3 := [r3_0,r3_1,r3_2,r3_3,r3_4,r3_5,r3_6,r3_7,r3_8,r3_9,r3_14,r3_15,r3_16,r3_17,r3_18,r3_19,r3_26,r3_27,r3_28,r3_35,r3_40,r3_41,r3_42,r3_43,r3_44,r3_45,r3_49,r3_50,r3_51,r3_56,r3_60,r3_61,r3_62,r3_65,r3_68].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front3 : census tab3 tbl3 choices = done3 := by
  have eq : choices = [c3_0,c3_1,c3_2,c3_3,c3_4,c3_5,c3_6,c3_7,c3_8,c3_9,c3_14,c3_15,c3_16,c3_17,c3_18,c3_19,c3_26,c3_27,c3_28,c3_35,c3_40,c3_41,c3_42,c3_43,c3_44,c3_45,c3_49,c3_50,c3_51,c3_56,c3_60,c3_61,c3_62,c3_65,c3_68] := by rfl
  unfold census done3
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j3_0,j3_1,j3_2,j3_3,j3_4,j3_5,j3_6,j3_7,j3_8,j3_9,j3_14,j3_15,j3_16,j3_17,j3_18,j3_19,j3_26,j3_27,j3_28,j3_35,j3_40,j3_41,j3_42,j3_43,j3_44,j3_45,j3_49,j3_50,j3_51,j3_56,j3_60,j3_61,j3_62,j3_65,j3_68]
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
private def tab5_ver (i : Nat) : Nat :=
  (bif Nat.ble i 959 then
  (bif Nat.ble i 447 then
    (bif Nat.ble i 191 then
      (bif Nat.ble i 63 then
        ((0x6118833184630546118435184602d461188171846109c61180a70346068c0d18133034606540d180b50346045c0d180a7106620cc4198435106602d441984271066029c0998133026602d409980a7190a32146428c15190a221c6428507190a205c6428117190a109c64280a70b0a16142c281950b0a141c2c281170b0a029c60a8c15182a205c60a8427182a029c0ca8195032a045c0ca80a7086a10d421a80b5086a109c21a80a7016a02d405a80a7110e221c4438507110e205c4438117110e109c44380a70a0e141c28381170a0e029c40b8817102e109c40b80a7022e045c08b80a7084e109c21380a7014e029c >>> (i*30)) &&& 0x3fffffff)
        else
        (bif Nat.ble i 127 then
          ((0x68880a7132226444c885a1132214c44c889831322068c4c88133132216144c88195132202d44c885071322045c4c880a71942328465088b1194214c46508c23194220cc6508133194230546508435194202d465088171942109c65080a70b4216842d085310b42068c2d081330b4206542d080b50b42045c2d080a7116222c44588531116220cc4588133116210d445880b51162109c45880a70a6214c429881330a6202d429880a71a06340c68189831a06321468185851a06305468181951a06221c68185071a06205c68181171a06109c68180a71306260c4c18585130606544c185071306045c4c180a71846308c >>> ((i-64)*30)) &&& 0x3fffffff)
          else
          ((0x2226435088982d422264270889829c06260c4c18982d406260a71111a2234446508d111a0634446118d11190a344460a8d111a21c44465071111a05c44461171111909c44460a70a1194232846118ca1182a328465070a11845c28460a71031a06340c6428d03182a340c68171031909c40c60a70231846308c60a8c231845c08c60a7085190a321460a8c851909c21460a7015182a305460a71a22344468889911a22328468885a11a2222c468885311a22340c68889831a22308c68881a31a2220cc68881331a22321468885851a22305468881951a2210d468880b51a22221c68885071a22205c68881171a22109c >>> ((i-128)*30)) &&& 0x3fffffff)))
      else
      (bif Nat.ble i 319 then
        (bif Nat.ble i 255 then
          ((0x50165851405865450165071405845c50160a72045c08b8117014e045b08c81168332045b0548116435204582d481168172045909c81160a70445888b1116214c445868c11161330445865411160b50445845c11160a71085a10b4216444d08583134216833108590d442160b51085909c42160a70285850b0a160c4c28584cc0a160b50285829c8427084e109c0538426c852109b05484268872109941c84268172109845c84264272109829c3026604cc09885330265850c09865430265070c09845c30260a72029c05380a6c152029a05c80a64272029829c10a6214c429865410a61170429829c2226444c8898313 >>> ((i-192)*30)) &&& 0x3fffffff)
          else
          ((0x8507014e141b28485068b1214194c48506c232141a0cc85061332141b0548506435214182d485068172141909c85060a70c4198833106222cc41885331065a10c4194c431061a30c4184cc31061950c4182d431061170c41829c46068c0d18195034606842d181850b4606444d181831346068b1118194c44606833118184cc4606435118182d446064271181829c2a06540ca81850b2a060c4ca8194c42a061330a8182d42a060a72205c40b8817084e205c0538816d032205a60c8816c85220596148816c152205865488168872205941c88168172205845c88164272205829c5016a02d40598135016214d405a60c >>> ((i-256)*30)) &&& 0x3fffffff))
        else
        (bif Nat.ble i 383 then
          ((0xcc4198833104630cc40a8c331045c0cc40a7087110e221c40b8887110a321c40a8c871109c21c40a7017102e205c40a8c171029c8887110e221c2838887102e221c08b8887084e221c0538886d112221a6448886ca12221968488868b1222194c48886d032221a60c8886c232221868c8886833222184cc8886c85222196148886c15222186548886435222182d488868872221941c88868172221845c88864272221829c5086a10d42198835086a02d421888b5086604d421885350869911421968450865311421a60c50861a3142184cc50865851421865450860b51421941c50861171421829c85070a0e141c08b >>> ((i-320)*30)) &&& 0x3fffffff)
          else
          ((0x80b4c18a02d405380b4818e02d10a380b40a8e02d305480b4817202d109c80b40a7042d085a10b4198842d085310b4118c42d02a310b4195042d045c10b40a7088d111a22340c6888d10e222340b8888d111322340c4c88d10a322340a8c88d10d422340b5088d109c22340a7018d031a06340b8818d031306340a8c18d02d406340a7191132226444c18991122236444508d91120636444118d91110a364440a8d911221c64445071911205c64441171911109c64440a70b1116222c441988b1114232c44118cb1102a32c445070b11045c2c440a71831306260c4818d83110a360c40a8d831205c60c44271831029c >>> ((i-384)*30)) &&& 0x3fffffff))))
    else
    (bif Nat.ble i 703 then
      (bif Nat.ble i 575 then
        (bif Nat.ble i 511 then
          ((0x81944272065029c11942328465070a1194222c465050b1194214c465031311941a3046504cc1194195046502d411941170465029c6214c429885210b6214444d88503136214833188510d462140b51885109c62140a70385070a0e14142c38503130e14133038502d40e140a7210d421a8435016a10d32228434c18a10d42138435014e10d22238434508e10d20638434118e10d10a384340a8e10d32148434c15210d221c8434507210d205c8434117210d109c84340a70c0d181a30342168c0d162230341988c0d18133034214cc0d14233034118cc0d02a330345850c0d065430345070c0d045c30340a7202d405a >>> ((i-448)*30)) &&& 0x3fffffff)
          else
          ((0x6604842d981050b6604444d981031366048b1198114c46604833198104cc6604435198102d466044271981029c2e045c08b81070a2e04540cb81050b2e040c4cb8114c42e041330b8102d42e040a72305460a8c14e02a305440b8c14a02e30542138c14604e30540538c14214e305340c8c14983230532148c14585230530548c141952305221c8c145072305205c8c141172305109c8c140a71c05380a7014a02dc0518137014214dc05260c70145851c05065470145071c05045c70140a7206540ca8194c42a065408b8194842e06540538194444e06503138194c23206520cc8194c15206510d481940b52065205c >>> ((i-512)*30)) &&& 0x3fffffff))
        else
        (bif Nat.ble i 639 then
          ((0x7084620dc21280b7084222dc2118137084214dc21264470845a11c2114c470849831c21068c70841331c21161470841951c2102d470845071c21045c70840a7216142c28584cc0a16140ca8584c42a161428385848c0e16115038585022e161210b8584142e16140538584444e16103138584ca1216122c485845312161308c8584833216104cc8584c15216110d485840b52161205c85844272161029c31846308c61170231842328c61070a3184620cc6115033184222cc61050b3184214cc61031331845a10c6114c431841a30c6104cc31841950c6102d431841170c61029c6604cc09981310a66048c0d9811503 >>> ((i-576)*30)) &&& 0x3fffffff)
          else
          ((0x61424271850829c0d421a8435084e10d42198835082e20d42118c35082a30d421170350829c41c2838507090e241c20b8907090a341c20a8d070909c41c20a7027084e109c20b8827082a309c20a7232146428c84e10a321460a8c84e02a32144438c84a10e32142838c84620e321440b8c84a02e321408b8c84222e32142138c84604e32140538c84214e32134448c84991232132848c845a1232122c48c845312321340c8c849832321308c8c841a3232120cc8c84133232132148c84585232130548c84195232110d48c840b52321221c8c845072321205c8c841172321109c8c840a71c2138427084e029c212843 >>> ((i-640)*30)) &&& 0x3fffffff)))
      else
      (bif Nat.ble i 831 then
        (bif Nat.ble i 767 then
          ((0x1132214c44c846311320a8c44c86541132117044c829c4232846508ca0e14232446908c831a4232438908c82e24232444d08c83134232428d08c82a34232435108c82d44232427108c829c0a32146428c84e10a320c6828c82e20a320c4c28c82a30a320b5028c829c6842d085a10a6216842c889a1096226842c189a1086626842888da1094236842818da1084636842428da1082a368428871a10941c68428171a10845c68424271a10829c4c42988531096224c42198931094234c42118d31082a34c425071310845c4c420a71850b0a161428385850b0626142438985082e26142818d85090a361420a8d850a05c >>> ((i-704)*30)) &&& 0x3fffffff)
          else
          ((0xe220b50388829c8833106620cb4218832988620cc21a8833016a20cb2228832588a20cb0628832198a20cc2138833014e20ca2238832508e20ca0638832118e20c90a388320a8e20cb2148832c15220ca21c8832507220ca05c8832117220c909c88320a7140ca8195032988540c981a5032216940c96225032198940c98135032214d40c94235032118d40c82a35032585140c86545032507140c845c50320a7204cc0998132c28604ca0e18133016a04cb0628132438a04c82e28133014e04ca0638132428e04c82a38132c15204ca05c8132427204c829c1132226444c86a11132138444c885a1132198844c82e2 >>> ((i-768)*30)) &&& 0x3fffffff))
        else
        (bif Nat.ble i 895 then
          ((0x81a20c4e068a06381a2428e06882a381a2c232068a0cc81a2c15206890d481a20b52068a05c81a24272068829c11a22344468871111a22264468851911a21a8446884e111a22328468870a11a22168468831a11a2198846882e211a2222c468850b11a2214c468831311a2118c46882a311a21a3046884cc11a2195046882d411a21170468829c6222c445888a11962228385888b10a62224469888831a6222438988882e26222842d888911362220c4d88890a362220a8d888a0cc6222435188882d462224271888829c0e221c4438885190e221384388870a0e220c6838882e20e22142c38883130e220a8c38884cc >>> ((i-832)*30)) &&& 0x3fffffff)
          else
          ((0x8c22c18a30886628c23102e308a80b8c23084e30898138c23014e30888538c22888e30894238c22818e30884638c22428e30882a38c22d032308a60c8c22c85230896148c22c15230886548c228872308941c8c228172308845c8c224272308829c7022e045c08a81970229885c08b80a70226069c08885a70225889c0886627022a02dc0898137022214dc0894237022118dc0882a370229831c08961470221951c08941c70221171c08829c81a30346068b11181a30266068a11981a2c286068a0e181a3032a068b10a81a3016a068911a81a20c6a068b06281a2438a06882e281a3022e068a10b81a3014e0689113 >>> ((i-896)*30)) &&& 0x3fffffff)))))
  else
  (bif Nat.ble i 1407 then
    (bif Nat.ble i 1151 then
      (bif Nat.ble i 1023 then
        ((0x5182a305460a70151826309460970251822329460870a5182620d46095035182222d460850b5182214d460831351825a1146094c451821a3146084cc5182195146082d451821171460829c6a02d405a80a7016a02cc09a8097026a02c429a80870a6a028c0da8095036a02842da80850b6a02444da8083136a028b11a8094c46a028331a8084cc6a024351a8082d46a024271a80829c4e029c0538097024e021c2938095034e02142d38083134e02531138084cc4e020b51380829c8c231846308b8118c231066308a8198c22d086308a6218c23182a308b80a8c23086a308981a8c23016a308885a8c22c88a3089622 >>> ((i-960)*30)) &&& 0x3fffffff)
        else
        (bif Nat.ble i 1087 then
          ((0x8d028172340845c8d024272340829c7102e205c40a8c171029c05c40b84271026309c4097027102e029c4088ca71021c29c40a8437102620dc4095037102a02dc40888b7102142dc4098137102214dc40831371029911c40968471025311c40a60c71021a31c4084cc71025851c40865471020b51c40941c71021171c40829c89831306260b50189829c06260c2c28982cc0a26097028983032a260b10a89821c2a260c28389828c0e26095038983022e260a10b8982142e260c0538982444e26083138982ca12260a2c489825312260b08c8982833226084cc8982c15226090d489820b52260a05c89824272260829c >>> ((i-1024)*30)) &&& 0x3fffffff)
          else
          ((0x45c00a8d170109c45c00a70a7014e029c01384a7002e229c00a8ca70029c8d031a06340b8818d031306340a8c18d02d406340a7018d03190a340b8428d030b0a34098c28d02cc0a34097028d03182a340b80a8d03032a34088ca8d02c42a340870a8d03110e340a8438d030a0e34098838d028c0e34095038d03102e340a80b8d03022e340888b8d02842e340850b8d03084e34098138d03014e34088538d02444e34083138d02d112340a6448d02ca1234096848d028b1234094c48d02d032340a60c8d02c232340868c8d02833234084cc8d02c85234096148d02c15234086548d02435234082d48d028872340941c >>> ((i-1088)*30)) &&& 0x3fffffff)))
      else
      (bif Nat.ble i 1279 then
        (bif Nat.ble i 1215 then
          ((0x68c05889a30306268c01989a3010e268c00b89a30222368c0508da30206368c0118da3010a368c00a8da30221c68c05071a30205c68c01171a30109c68c00a7133026604cc05a8133014e04cc0988533006a14cc0138533016224cc0198933002e24cc0508d33004634cc00a8d330141c4cc01171330029c6540ca8195022e06540538195030a16540838595004e16540c18995010e265400b8995020636540428d95002a365408171950109c65400a70b5016a02d405380b5006a12d401384b5006622d400b88b5004632d400a8cb50045c2d400a7117022e045c0538117020e145c0138517010e245c00b8917010a3 >>> ((i-1152)*30)) &&& 0x3fffffff)
          else
          ((0x8530428e14c02a38530c15214c205c8530427214c029c31306260c4c16a031305380c4c089931301a84c4c04e131302168c4c066231300b88c4c08533130118cc4c02a331301950c4c045c31300a7118c23184630546118c22e04630538118c21194630146518c20e14630138518c111a46300c6918c10e246300b8918c111346300c4d18c10a346300a8d18c10d446300b5118c109c46300a70a8c15182a305380a8c05192a301384a8c031a2a300b88a8c03132a300a8ca8c02d42a300a71a30346068c09981a3032a068c05a81a3022e068c05381a30342168c09885a3030a168c01a85a3020e168c01385a303222 >>> ((i-1216)*30)) &&& 0x3fffffff))
        else
        (bif Nat.ble i 1343 then
          ((0x88b0138622c421a88b1016a22c322288b0588a22c306288b0198a22c10e288b00b8a22c421388b1014e22c222388b0508e22c206388b0118e22c10a388b00a8e22c321488b0c15222c221c88b0507222c205c88b0117222c109c88b00a7142c285850b0626142c266050b05a8142c14e050b0a06542c089950b0988542c06a150b0138542c181a50b0216942c162250b0198942c02e250b0604d42c085350b0508d42c046350b00a8d42c161450b0195142c141c50b0117142c029c85310a6214c32a085308b8214c14e08531026614c30a18530838614c04e18531016a14c30628530438a14c02e28531014e14c2063 >>> ((i-1280)*30)) &&& 0x3fffffff)
          else
          ((0x31a00c4cc68046331a00a8cc68068c31a01330c68065431a00b50c68045c31a00a71988331066208c61988151866208b8198814e06620c44598821196620146598820e166201385988310a66204469988031a6620438998802e26620842d988111366200c4d98810a366200a8d98820cc6620435198802d466204271988029c2e205c40b8815182e205380b8807112e201464b8804e12e201c28b88031a2e200b88b88050b2e200c4cb8802a32e201330b8802d42e200a7222c445888b10a6222c346088b0998222c32a088b05a8222c22e088b0538222c441988b1026622c342188b0988622c30a188b01a8622c20e1 >>> ((i-1344)*30)) &&& 0x3fffffff))))
    else
    (bif Nat.ble i 1663 then
      (bif Nat.ble i 1535 then
        (bif Nat.ble i 1471 then
          ((0x70a05071c28045c70a00a7216842d085a0cc42168429885a08c62168151885a0ca8216822e085a0538216840d185a0c446168409985a08466168051985a0c28616820e185a0138616840ca85a0c42a168405a85a0446a168031a85a0c18a16810e285a00b8a168408b85a0842e168405385a0444e168031385a0818e16810a385a00a8e168308c85a08332168305485a0435216802d485a08172168109c85a00a70c6818d031a05c40c68189831a05460c6816a031a05380c6808d131a01c44c68089931a01464c6806a131a01384c6808ca31a01c28c68085a31a00c68c68066231a00b88c68088b31a0142cc680853 >>> ((i-1408)*30)) &&& 0x3fffffff)
          else
          ((0x8ca01386328460a8ca0e02a328421a8ca0606a328405a8ca0216a32832228ca0588a32830628ca0198a32810e28ca00b8a328440b8ca0a02e32842138ca0604e32840538ca0214e32822238ca0508e32820638ca0118e32810a38ca00a8e328340c8ca0983232832148ca0585232830548ca01952328221c8ca05072328205c8ca01172328109c8ca00a71c28385070a0a161c28189870a09981c2816a070a05381c28381170a0a065c28089970a09885c2806a170a01385c28380a70a06069c28085a70a05889c28066270a00b89c28280b70a0604dc28085370a0508dc28046370a00a8dc28260c70a05851c280654 >>> ((i-1472)*30)) &&& 0x3fffffff))
        else
        (bif Nat.ble i 1599 then
          ((0x6a101c29a84111a6a100c69a8410e26a100b89a8423036a10540da84210b6a10142da8411136a100c4da8410a36a100a8da8422c46a105311a8420cc6a101331a8410d46a100b51a84109c6a100a7138427084e105c4138415184e10538138427014e101c4538405194e10138538417024e101c29384031a4e100b8938415034e10142d38403134e100a8d38414c44e10133138402d44e100a7232846508ca0e14232844588ca0a16232842988ca0626232834608ca0998232832a08ca05a8232822e08ca0538232846118ca0e04632844198ca0a06632840998ca0226632834218ca0988632830a18ca01a8632820e1 >>> ((i-1536)*30)) &&& 0x3fffffff)
          else
          ((0x8990435226402d489908172264109c89900a7146428c851909c2146418d051905c4146418985190546146416a05190538146428c151909c0546408d151901c4546408995190146546406a15190138546418c251905c0946408ca51901c29464085a51900c69464066251900b8946418835190540d464088b5190142d464085351900c4d464046351900a8d464168451905311464068c51901331464065451900b51464045c51900a71a8435086a109c21a8433106a105c41a8423186a105461a8422e06a105381a8435016a109c05a8431116a101c45a8421196a101465a8420e16a101385a8433026a105c09a84310a >>> ((i-1600)*30)) &&& 0x3fffffff)))
      else
      (bif Nat.ble i 1791 then
        (bif Nat.ble i 1727 then
          ((0x71109831c44068c71101331c44161471101951c4402d471105071c44045c71100a7226444c88990d422264270889910b42264331089905c42264429889908c6226415188990ca8226422e08990538226444c18990d406264270189910346264311189901c4626440998990846626405198990c28626420e18990138626442c28990cc0a26417028991032a264310a89901c2a264405a8990446a264031a8990c18a26410e289900b8a264428389908c0e26415038991022e264210b8990142e26440538990444e26403138990818e26410a389900a8e264328489908b1226414c48990c23226420cc899013322643054 >>> ((i-1664)*30)) &&& 0x3fffffff)
          else
          ((0x8d10133234432148d10585234430548d10195234410d48d100b52344221c8d105072344205c8d101172344109c8d100a71c4438887110a321c4427087110e141c4418d071105c41c44285871106261c44151871109981c4416a071105381c4438817110a305c4427017110e045c4408d171101c45c44281971102265c44051971109885c4406a171101385c44384271106309c4417027110e029c4408ca71101c29c44181a71102169c44031a71105889c44066271100b89c4428437110620dc4415037110a02dc44088b7110142dc4418137110214dc4403137110508dc44046371100a8dc44264471105a11c4414c4 >>> ((i-1728)*30)) &&& 0x3fffffff))
        else
        (bif Nat.ble i 1855 then
          ((0x8d10988634430a18d101a8634420e18d10138634446428d10e10a34442c28d10630a34433028d105c0a344460a8d10e02a34440ca8d10232a344310a8d101c2a344421a8d10606a344405a8d10216a344111a8d100c6a34432228d10588a34430628d10198a34410e28d100b8a34444438d10a10e34442838d10620e34423038d10540e344440b8d10a02e344408b8d10222e344210b8d10142e34442138d10604e34440538d10214e34411138d100c4e34422238d10508e34420638d10118e34410a38d100a8e34434448d10991234432848d105a1234422c48d105312344340c8d109832344308c8d101a3234420cc >>> ((i-1792)*30)) &&& 0x3fffffff)
          else
          ((0x234446888d10e22234444c88d10a32234435088d109c2234446508d10e14234442d08d10634234433108d105c4234444588d10a16234442988d10626234423188d10546234434608d10998234432a08d105a8234422e08d10538234446818d10e20634444c18d10a30634435018d109c0634446118d10e04634440d18d10234634431118d101c4634444198d10a06634440998d10226634421198d1014663443421 >>> ((i-1856)*30)) &&& 0x3fffffff))))))
private def tab5_ent (k : Nat) : Nat :=
  (bif Nat.ble k 216 then
  (bif Nat.ble k 107 then
    (bif Nat.ble k 53 then
      (bif Nat.ble k 26 then
        (bif Nat.ble k 12 then
          (bif Nat.ble k 5 then
            (bif Nat.ble k 2 then
              (bif Nat.ble k 0 then
                0x7fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe00000001f8000007c000038007f800000007c00003c000380078000601f8000007000e0018060100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 1 then
                  0
                  else
                  0x7fffff8000000000000000000007ff8000000000007ff800000000007f800000007f800000078000007ff80000000001f8000001fe00000007e000003e0000700007f80000003e00003c0007000780018007e00000e001c006018080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 3 then
                0xfc0000000000000e00000038000000c0000c0000803f00000000380003f000000fc0000e00038038000018001c003803000c0c0002018030204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 4 then
                  0x7fffff8000000000000000007ff8000000000007ff80000000007f800000007f8000007800000007ff8000000007e0000001fe0000001f800001f0000e000007f8000001f00003c000e000780060001f80001c003801806040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3ffc00000000001f8000007e000003c0003c0006000ffc0000007c0000ff000003f0001f0007007e000078003c00700f00303c00180700c182000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 8 then
              (bif Nat.ble k 6 then
                0x7800000000600007800003c000c000c06000040180030020107800078018060780618006040861000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 7 then
                  0x7fffff8000000000000007ff8000000000007ff8000000007f800000007f80000780000000007ff80000001f80000001fe0000007e00000f8001c0000007f800000f80003c001c0007801800007e0003800700601820000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 10 then
                (bif Nat.ble k 9 then
                  0x7ff8000001f80007fc0003f003f00381f8003807c00f01c0c07f8007c0781c078187e01c38618800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x3f000000fc003800700fc0387000e060181c18c03042309f81c719900000000000000000000000000000000000000)
                else
                (bif Nat.ble k 11 then
                  0x7fffff8000000000007ff8000000000007ff800000007f800000007f800078000000000007ff8000007e00000001fe000001f800007c003800000007f800007c0003c00380007806000001f8007000e0180610000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0xffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))
          else
          (bif Nat.ble k 19 then
            (bif Nat.ble k 15 then
              (bif Nat.ble k 13 then
                0x7fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e38007f803e07838078601f8387186400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 14 then
                  0xffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000000000000000000000000000
                  else
                  0x7fffffffffffffffffffffffffffffffffffff))
              else
              (bif Nat.ble k 17 then
                (bif Nat.ble k 16 then
                  0xfff03f000fc0000fc703803f1c0e00f30c0f30c0d2000000000000000000000000000000000000000000000000000000000000000000000000067807e000058700670380330c0b0c0a4000000000000000000000000000000000000000000000030fc0000c38027004c0c302400000000000000000000000000000007e000070070060604000000000000000000000
                  else
                  0x7e00007e00007e00007e00000007007007007000007007007007000060606060006060606004444000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                else
                (bif Nat.ble k 18 then
                  0xfc0fc003f000038e07000e381c00cc300cc30290000000000000000000000000000000000000000000000000000000000000000000000000187801f800260e018e0700cc304c305200000000000000000000000000000000000000000000000c03f000307010e023030c12000000000000000000000000000000001f8000e00e018182000000000000000000000
                  else
                  0x7e000000000001f80001f80001f8007000000e00e00e07000000e00e00e060001818186000181818402220000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078600641e303cc321a00000000000000000000000000000000000000000000000000004c0090581612140000000000000000000000000000000000600418184200000000000)))
            else
            (bif Nat.ble k 22 then
              (bif Nat.ble k 20 then
                0x6006006000004104000018181800018618001084009200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c03003000420800c0c0c0030c3010840490000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 21 then
                  0x3f000fc00001c0e000070380030c0030c04800000000000000000000000000000000000000000000000000000000000000000000000000078007e00181c001c0e0030c030c09000000000000000000000000000000000000000000000003000fc00c0e081c10c0c30900000000000000000000000000000000007e001c01c06061000000000000000000000
                  else
                  0x1f80001f8000000000007e00007e00e00e000001c01c0e00e000001c01c181800060618180006062201100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000079e01b01ce0330d85000000000000000000000000000000000000000000000000000033c06c27098d8a00000000000000000000000000000000001e0307063100000000000))
              else
              (bif Nat.ble k 24 then
                (bif Nat.ble k 23 then
                  0x6006000001e01e041000c3181800070718600186420063240900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000f00f02018630003838c0030c8063204800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f03c633cc0000000000000000000000000000000000060622640000
                  else
                  0x60600000c6000220012000660140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018180063002200900cc0a00000000000000000000000000000000000000000000000000000000000000000606006304412066140000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                else
                (bif Nat.ble k 25 then
                  0x3f0000001c00000070000300003004000000000000000000000000000000000000000000000000000000000000000000000000000000001f80003800001c000300030080000000000000000000000000000000000000000000000000003f0001c003803000c0800000000000000000000000000000000001f80380381818800000000000000000000
                  else
                  0x7e00007e00007e000000000001f81c01c01c00000381c01c01c0000038606060001860606000191100800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001f80e001c00c0608000000000000000000000000000000000000000000000000000003f0380e06061000000000000000000000000000000000001f8e0e18c80000000000)))))
        else
        (bif Nat.ble k 39 then
          (bif Nat.ble k 32 then
            (bif Nat.ble k 29 then
              (bif Nat.ble k 27 then
                0x1e01e01e000001fb0c3000e707070000e6186001b18c00d2408000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c3c00000fd3001cc38000730c0034c00d204000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc39cc32000000000000000000000000000000000001f9dd9a0000
                else
                (bif Nat.ble k 28 then
                  0x606060001fe31801e2201e481e6601d42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000260007f600f201e40ec03a100000000000000000000000000000000000000000000000000000000000000006001fe00f03c1e01c2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffff
                  else
                  0x1f8007000e01806100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fc0e01c0c188000000000000000000000000000000000000000000000000000000000000000000001f83871864000000000000000000000000000000000000000000000007e38e6680000000000000000000000000000000000000))
              else
              (bif Nat.ble k 30 then
                0x1f80001f80001f80001f8000000038038038038000038038038038000181818180018181818008888000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 31 then
                  0x1f81f81f81f8000e38e3800e0e0e0e0018618600c631809240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000303c0fc0008c70030707000c30c023180920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x1f9f9f9f801ce7381dddc1b6c199982a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019e7e0099c0ddc1b6133054000000000000000000000000000000000000000000000000000000000000000019f8019c0b82c198280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
            else
            (bif Nat.ble k 35 then
              (bif Nat.ble k 33 then
                0x1fffffe07ff8fff1fe7f9e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fff03f1fe3f3e700000000000000000000000000000000000000000000000000000000000000000001fe07c78e7980000000000000000000000000000000000000000000001f81c719900000000000000000000000000000000000000
                else
                (bif Nat.ble k 34 then
                  0x3ff33cc3cc3eb4d0000000000000000000003d96161d528000000000000f30c3480000000000000000000000000000000000000007e798768000000000055858552800000000161852000000000000000000000000000006f30da00000000ac2a000018612000000000000000000000798680000058500018400
                  else
                  0x79879879879801a69a6800000000000000000000000000000585858580294a50000000000000000006186180924000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001866018618250920000000000000000000000000000000000000000000000000000000000000000a030c302849000000000000000000000000000000000000000000001861809200000000000000000000000000000))
              else
              (bif Nat.ble k 37 then
                (bif Nat.ble k 36 then
                  0x18618018618018618018618000092092092092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00c30030c300209049000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0xcc33033014a280000000000000000000002698982a940000000000000cc30a40000000000000000000000000000000000000000186609400000000002a6262a94000000000986290000000000000000000000000000010cc25000000005315000006189000000000000000000000066140000026280006200)
                else
                (bif Nat.ble k 38 then
                  0x798000066066066680145140000000000000000000000000005800262626500a528000000000000000180061864092000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006601e0018650c0900000000000000000000000000000000000000000001e67b000000000064d0021c0030c8604800000000000000000000000000000738000000494060018640900000000000000000000033000090
                  else
                  0x1861800000060018660018660018609200040940940900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033300db0000000000000000000024815000003003000cc0030c1040a04800000000000000000000000000000000000000000000000000000000000000000033306d8000000000000490a800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000081210a00000000000248940000000000000000000000000000001205000000004850000000000000))))
          else
          (bif Nat.ble k 46 then
            (bif Nat.ble k 42 then
              (bif Nat.ble k 40 then
                0x120120120000050505000000000000000000000000000000000000000000484848000514500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040240020a00000000000000000000000024242400a28a000000000000000000000000000000000000000000000000000000000000010090020a0000000000000010902280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 41 then
                  0xc00c0010400000000000000000000000060600420000000000000030c1200000000000000000000000000000000000000000001802000000000000181804200000000006184800000000000000000000000000000003008000000000c0800001864800000000000000000000001820000001840001900
                  else
                  0x66066000001801945000820000000000000000000000000002626000181a94008400000000000000006180061a4090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001981860018a24080000000000000000000000000000000000000000000198480000000001b2801430c00351204000000000000000000000000000000c400000036a0186001a408000000000000000000000c800068))
              else
              (bif Nat.ble k 44 then
                (bif Nat.ble k 43 then
                  0x600186600186000000186001986001c09409000240a4080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003300cf60480000000000000000009037428000c0000c30030c0038024120400000000000000000000000000000000000000000000000000000000000000000180cf02400000000000106e14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003481ea100000000000507420000000000000000001f800000000481d0800000010708000000000007
                  else
                  0x12012000481c8185050050d0800000000000000000000000000000000000004848010706514043080000000000000000000000000000000000000000000000000000000000001e3000000000000000000000000120903028a100000000000000000000000a00838328086100000000000000000000000000000000000000000079800000000000000048240c28a100000000000000420c884000000000000000000000000000001ec00000000000000000000000000000000000000000000000000000000000000000000018800000000c800001a0000)
                else
                (bif Nat.ble k 45 then
                  0x181800088000000000000000000000000000000000000000000018c00480000000000000000000000000001980a000000000000000000000000000000000000000000000000000000000000300400000000000000000000000000000018c0240000000000000000003305000000000000000000000000000000000000000000030080000000000000006080000000000000198a00000000000000000000000000000000c0800000000000610000000320000000000000000000000000000000000000000000000
                  else
                  0x1801801800000020820000000000000000000000000000000181818000042100000000000000000001861800124000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006186000124000000000000000000000000000000000000000000000000000000000000000000c30c00092000000000000000000000000000000000000000000006186012400000000000000000000000000000)))
            else
            (bif Nat.ble k 49 then
              (bif Nat.ble k 47 then
                0x186001986001986001800000061860240a40a4080012400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ccc0092000000000000000000006d80a8000030c3000000c30c0490009200000000000000000000000000000000000000000000000000000000000000000004c00900000000000000b014000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000036c054000000000000b0280000000000000000000000000000036c2a00000000b0a0000000000000
                else
                (bif Nat.ble k 48 then
                  0x481c81c8180036c50d0d0802a0000000000000000000000000000000000000107070600b10c3080a0000000000000000000000000000000000000000000000000000000000007e1c0000000000000000000000248006d8a8054000000000000000000000021830058861014000000000000000000000000000000000000000003860000000000000005001b62805400000000000001016205000000000000000000000000000000610000000000000000000000000000000000000000000000000000000000000000000007e7000000007300000640000
                  else
                  0x18181807e0888700000000000000000000000000000000000000000c630709230000000000000000000000000199862a400000000000000000000000000000000000000000000000000000000000fc0380000000000000000000000000000230709180000000000000000130c52000000000000000000000000000000000000000000fc070000000000000003830000000000000186240000000000000000000000000000003f07000000000003860000000c40000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 51 then
                (bif Nat.ble k 50 then
                  0x618600618600618600618600000001241241241240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c30c30c30000002492400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x36c36c36c36c0002a2a2a2a0000000000000000000000000000000000000000b0b0b0b000a28a280000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b6db00055500000000000000000000000014585800514500000000000000000000000000000000000000000000000000000000000002b6c001550000000000000000ac015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                else
                (bif Nat.ble k 52 then
                  0x7e7e7e7e00777700000000000000000000000000000000000000000739ce036d800000000000000000000000006666055000000000000000000000000000000000000000000000000000000000fff00fc00000000000000000000000000000dce036c000000000000000002cc0a80000000000000000000000000000000000000000ff00f8000000000000003c1c00000000000006605000000000000000000000000000000fc03800000000001c180000003080000000000000000000000000000000000000000000000
                  else
                  0x3ff6f6f6000000fad680000000000001fbb8003aaa000000001ed803500000000000000000000000000000000000000001fbd8003b40000000001f7005550000000760540000000000000000000000000000007ec01b400000782a000006c140000000000000000000001ec068000385000c4))))))
      else
      (bif Nat.ble k 80 then
        (bif Nat.ble k 66 then
          (bif Nat.ble k 59 then
            (bif Nat.ble k 56 then
              (bif Nat.ble k 54 then
                0x1edededec0000000035ad68000000000000000000003bbb800005555000000000000001b6c001540000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018d86d800004a2a000000000000000000002a5250000000000000945000000000000000000018db00028a8000000000000000528000000514000000000000000db00150000000000025000005000
                else
                (bif Nat.ble k 55 then
                  0xdb0db0db0db000000000000151515150000000000000000000000000000000000000000000000000000000002525252500000000000000000000000014514500000000000000000000000000000000000000c361b60000008a2a000000000000000000000000000000000000000249494000000000000000008a280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500a28a0000000000000000108a00000000000000000000000000000514500000000000045000000000000000000
                  else
                  0x514500514500514500514500000000000000000000000000000000000000000000000000000000000450450450450000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028028a00a28a0000000000000000000000000000008822822800000000000000000000000000000000000000000000000000000000000000001100514500000000000000000000000104500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 57 then
                0x90909000000052940000000000000044400055500000000012400a8000000000000000000000000000000000000000004240004a000000000008802aa80000000902a000000000000000000000000000000012004a00000041500000120a00000000000000000000001201400004280022
                else
                (bif Nat.ble k 58 then
                  0x1ec00121212000000068052940000000000000000000380444000502aa80000000000000c0920042a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066070240000a18500000000000000000000550d0800000000007f4308000001c0000000000026048008614000000000000000a8400000f0c20000180000000060480428000000000050800070801
                  else
                  0xdb000604e04e048000000000150042c2c28000000000000000000000000000000000000000000000000000000250050d0d08000000000000000000007e5010c3080000000000007000000000000000000000006181c090000022185000000000000000000000000000000000000000514342000000000000003f22184000000003800000000000000000000000000000000000000000000000000000000000000000000000000000122808610000000000000009a221000000000b000000000000480a014043080000000001910800000180000000108)))
            else
            (bif Nat.ble k 62 then
              (bif Nat.ble k 60 then
                0x514500000014043094043094043080000000000000000000000000000000000000000000000000001998450001109109108000000000000000000000000000000006d8000000000000000000000000000000000000000004900000a800000a00a021280861000000000000000000000000004c02208848840000000000000000000000036c000000000000000000000000000120005400010414043080000000000000000000098411080000000000058000000000000000000000480280000000000000000000000000000000000000000000000000000000000000000480002800000020028000040800000
                else
                (bif Nat.ble k 61 then
                  0x4804804800000000000000000002828280000000000000000000000000000000002082000000000000028a2800000000000000000000001084000000248000000000000000000000000000000000000000000000004024000000000105000000000000000000001040000000005145000000000000000042000012400000000000000000000000000000000048000000010500000000000002000011400000000004200048000000000000000000000000024000005000000000008000a0000000804000000000000000000000000000000000000000000000000
                  else
                  0x1212000000000000014a000000000000000000000000440000002a80000000000000000240000280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000120900000014500000000000000000000000a0a000000000000028a000000000000000000001200005140000000000000000050000000a28000000000000001200028000000000000a00000a000))
              else
              (bif Nat.ble k 64 then
                (bif Nat.ble k 63 then
                  0x604e04800120120000000000042c2802828000000000000000000000000000000000000000000000000000000050d0800a0a000000000000000000007810c2028a00000000000018000000000000000000000030048240000008145000000000000000000000000000000000000000300282800000000000000c08145000000000400000000000000000000000000000000000000000000000000000000000000000000000000000028861014000000000000003648140000000014000000000001b014043080a0000000000640a000000200000000610
                  else
                  0x14043094043080000043080a43080a000000000000000000000000000000000000000000000000001986611091080040a40a00000000000000000000000000000001b12000000000000000000000000000000000000000012360000a5000028002184086101400000000000000000000000001b0a002052050000000000000000000000018900000000000000000000000000006c0012800044043080a00000000000000000000361040a000000000000a0000000000000000000001b005000000000000000000000000000000000000000000000000000000000000000123000290000000c0090000181000000)
                else
                (bif Nat.ble k 65 then
                  0x480480012312300000000000000002828029290000000000000000000000000000000208030c000000000028a024900000000000000000000042031800000909000000000000000000000000000000000000000000000012091800000000145200000000000000000000618000000014049200000000000000018c00008480000000000000000000000000000000123000000014520000000000000c000044800000000018c0009000000000000000000000000091800005200000000003000240000003008000000000000000000000000000000000000000000000000
                  else
                  0x1201201200000000000000000282828000000000000000000000000000000000000000000000000000000000000a0a0a000000000000000000000000000a28a0000000000000000000000000000000000000000920000000000540000000000000000000000000000000000000000008a0000000000000000000054000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005145000000000000000000054000000000000000000000000000028a280000000000002a0000000000000000000))))
          else
          (bif Nat.ble k 73 then
            (bif Nat.ble k 69 then
              (bif Nat.ble k 67 then
                0x43080a43080a43080a00000028a280000000000000000000000000000000000000000000000000006660040a40a40a0002a00000000000000000000000000000000248000000000000000000000000000000000000000006d8000015000008618400005145000000000000000000000000000e02181400150000000000000000000000002400000000000000000000000000003800028000500028a28000000000000000000000c0402a00000000000010000000000000000000000600080000000000000000000000000000000000000000000000000000000000000006d800054000000700140000602000000
                else
                (bif Nat.ble k 68 then
                  0x1231231230006d800000000000000029292900540000000000000000000000000000000c30c070000000000092490140000000000000000000018c60600000124200000000000000000000000000000000000000000000248036c00000000540a80000000000000000008c0e00000000492028000000000000009830000121000000000000000000000000000000006d8000000140a80000000000007000010a0000000001830002200000000000000000000000036c00000a80000000001c00050000000c010000000000000000000000000000000000000000000000000
                  else
                  0x28a28028a28028a28028a28000000000000000000000000000000000000000000000000000000000000002a02a02a02a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000051451451400000000000000000000000000000000014541500000000000000000000000000000000000000000000000000000000000000000002aaa80000000000000000000000000002a80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 71 then
                (bif Nat.ble k 70 then
                  0x6d86d86d86d8000000000000000000545454540000000000000000000000000000000071c71c0000000000014514500000000000000000000006318c000000249000000000000000000000000000000000000000000000db6d80000000000aaa00000000000000000003738000000000a28a000000000000000166000002480000000000000000000000000000007f8000000002aa00000000000007800002a00000000006600005000000000000000000000000fc000000700000000000e0001800000030020000000000000000000000000000000000000000000000000
                  else
                  0xffffff00003ffc00000000000003ffc000ff0000000003fc0780000000000000000000000000000000000000000003ffc01f800000000007f8007e0000000f81c00000000000000000000000000000001fe01f000003c0e000001e1800000000000000000000001f8380003860019)
                else
                (bif Nat.ble k 72 then
                  0x7fffff80000007ff80000000000000000000007ff800001fe0000000000000007f800f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cf3f00005b800000000000000000000002ad600002aa800002d8002a000000000000000033f0001b80000000000000001580150000d800a0000000000001f8038000000000002c0280302
                  else
                  0x1f9f9f9f800000000003bbb800000000000000000000000000000000000000000000000000000000000016b5ac0000000002aaa800000000006db0000000aa00000000000000000000000000000000cf3f000002dc0000000000000000000000000000000000000000002ad600000005550000000b600000a8000000000000000000000000000000000000000000000000000000000000000000000000000000000000001436c00000014540000025800004a000000000028a0120000000006d800000a8000160001400000002820)))
            else
            (bif Nat.ble k 76 then
              (bif Nat.ble k 74 then
                0x6d86d86d86d8000000000000000000000000000a8a8a8a80000000000000000000005965960000000000000000000a529400000000000000000000000000000000000000a28a2800004920000000000000000000000186c36c00000000000004515000000000000014b2c00000000000000529400000000000000000000000000451400124000000000000000286d800000000000515000000009600000004a00000000000000000000a2800900000000000000000000000000000000000000000000000000000000000028a280002480000022801200002804000000
                else
                (bif Nat.ble k 75 then
                  0x28a28028a28028a28028a28000000000000000000248248248248000000000000000000000000000022822822822800000000012121212000000000000000000002828282800000004444000000000000000000000000000000000001401450051450000000002090490000000000000004411411400000009090900000000000000020a0a00000444000000000000000000000000088028a280000002412400000000000082280004240000000028280000880000000000000000000051450000002480000000004500012000000140040000000000000000000000000000000000000000000000000
                  else
                  0x1f80000000000038000000000000000000000003800000006000000000000000018000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000330c00000a4000000000000000000000005528000055500000520005400000000000000004c00002400000000000000002a002a00012001400000000000060004000000000000500500404))
              else
              (bif Nat.ble k 78 then
                (bif Nat.ble k 77 then
                  0x1f806060600000000000384440000000000000000000000000000000000000000000000000000000000002c14a500000000028555000000000031240000002540000000000000000000000000000000330c00000052000000000000000000000000000000000000000000055280000000aaa000000148000015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000498900000004928000004a000009400000000009240240000000031200000250000280002800000009040
                  else
                  0x6d80031231231200000000000000000000000000a802525250000000000000000000016028a2800000000000000000140a5280000000000000000000000000000000000002809249000021240000000000000000000000c3118900000000000001124a00000000000002945000000000000000a52800000000000000000000000001124800248000000000000000931200000000000124a00000001280000000940000000000000000000249001200000000000000000000000000000000000000000000000000000000000a024900010900000089002400009008000000)
                else
                (bif Nat.ble k 79 then
                  0x28a28000000a02490a02490a0249000000000000000024800109109109000000000000000000000000002280008908908900000000120024242400000000000000000028009090900000004088800000000000000000000000000000000005005012140492000000001042212000000000000001104484480000001212120000000000000008242400000888000000000000000000000000820a024900000010884800000000000208900008480000000090900001100000000000000000001404920000010900000000011200024000000480080000000000000000000000000000000000000000000000000
                  else
                  0x606000000000000000004400000000000000000000000000000000000000000000000000000000000000052800000000000055000000000000048000000005000000000000000000000000000000000c00000000080000000000000000000000000000000000000000000180000000003000000000200000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a2400000000a2800000090000012000000000014500480000000048000000500000400004000000014080)))))
        else
        (bif Nat.ble k 93 then
          (bif Nat.ble k 86 then
            (bif Nat.ble k 83 then
              (bif Nat.ble k 81 then
                0x312312000480480000000000000000000000000025250050500000000000000000000028a0104000000000000000000294084000000000000000000000000000000000000092405140000484800000000000000000000060482400000000000000428a00000000000001820800000000000000608400000000000000000000000000428a00089000000000000000144800000000000028a0000000024000000012000000000000000000005140024000000000000000000000000000000000000000000000000000000000024901400024200000214008800014010000000
                else
                (bif Nat.ble k 82 then
                  0xa02490a0249000000249014249014000000000000000109109000242242000000000000000000000000008908900021421400000000242400888800000000000000000090900141400000008811000000000000000000000000000000000140012480492028000000008090484000000000000050010a10a000000500444400000000000000805050000041100000000000000000000000022024901400000024121000000000000821400021100000000141400002200000000000000000004920280000024200000000042800088000000a00100000000000000000000000000000000000000000000000000
                  else
                  0x48048048000000000000000000000000000000005050500000000000000000000000004104000000000000000000000421000000000000000000000000000000000000000145140000000920000000000000000000000092000000000000000000a80000000000000002400000000000000000900000000000000000000000000000a800001400000000000000006000000000000000c000000000040000000020000000000000000000018000040000000000000000000000000000000000000000000000000000000000051450000049000000540014000060020000000))
              else
              (bif Nat.ble k 84 then
                0x249014249014249014000000514500000000000000000242242242000490000000000000000000000000021421421400054000000000888888014000000000000000000141414006000000011102000000000000000000000000000000000492480000a28a0000000001240092000000000000012428002a000000124400a00000000000000114018000009020000000000000000000000028005145000000028024800000000000205400008280000000180600000840000000000000000000a28a0000000490000000000a8000140000003000200000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 85 then
                  0x514500514500514500514500000000000000000000000490490490490000000000000000000000000000054054054054000000000001414141400000000000000000000606060600000000022220000000000000000000000000000000000a28a28a2800000000000002492400000000000000028a82a00000000028a0a000000000000000026180000001220000000000000000000000005555000000000005490000000000000055000001500000000066000000140000000000000000003f000000000038000000000070000060000000c000400000000000000000000000000000000000000000000000000
                  else
                  0xfff03f000fc0000fc703803f1c0e00f30c0f30c0d23ff33cc3cc3eb4d3ff6f6f6fffffffad6bfffd96161d529fbbbfffaaafff30c349edbff57e7807e000058700670380330c0b0c0a47e798769fbdbfffb5fd58585529f77fd557f6185276fd5f0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5fe00007007006060479869edfebd853bd784dd)))
            else
            (bif Nat.ble k 89 then
              (bif Nat.ble k 87 then
                0x7fffff8000000000000000000007ff8000000000007ff800000000007f800000007f800000078000007ff80000000001f8000001fe00000007e000003e0000700007f80000003e00003c0007000780018007e00000e001c0060180803f03f000fc00001c70380071c0e00330c0330c05200f33cc3cc06b4d00f6f6f603ffff1ad687fc59616055283bb87fcaaa3f330c1486d8fd53e7807e000058700670380330c0b0c0a47e798769fbdbfffb5fd58585529f77fd557f6185276fd5f0fc0000c38027004c0c30246f30da7edffb5fac2a7beaf86126df5fe00007007006060479869edfebd853bd784dd
                else
                (bif Nat.ble k 88 then
                  0x3fffffc0fff0001ffe3f007ff8fc03fcf03fcf07b00fffff3ff07fef80ffffff03ffff1fffc7fc7ff9f87fbc3ffc7fcfff3f3fcf1ec7fcfdfbfff87ff8007e7e07fe3f03fcf0fcf0f67fffe7fdffffffffffffe7e7fbdffffffffff9e7b7fffffcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffff8007e07e0787867fe7dffffffe7bfffe6ff
                  else
                  0x7e00007e0000000000000000000000700700000000000700700000000000606000000060600000004400079879800000000069a00001edec000001ffe00006b40003f0058580000005280003b8003f005500078186000004800d801e0501800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fe8c30000a24036c06f0a28364c009058161214fa3f73bff451b495fe180004806c0785066004181842747b37f4697))
              else
              (bif Nat.ble k 91 then
                (bif Nat.ble k 90 then
                  0x7fffff8000000000000000007ff8000000000007ff80000000007f800000007f8000007800000007ff8000000007e0000001fe0000001f800001f0000e000007f8000001f00003c000e000780060001f80001c0038018060400003ffc0fff000007e3f0001f8fc003cf003cf01b00003ff3ff003ef8000ffff000fff00ffc0fc01f9f807bc03fc0fc0ff0f03cf06c0fc3c7987f87ff8001e7e007e3f003cf03cf0361fffe3fc7ffcffdfef87e7e07bc7f9f87f9e79e1b3f79efcfff000f3f037e06f0f3c367ffcff7fffffffff3f7ffffe79b7ffffff8007e07e0787867fe7dffffffe7bfffe6ff
                  else
                  0x7e00007e0000000000000000000000700700000000000700700000000000606000000060600000004400079879800000000069a00001edec000001ffe00006b40003f0058580000005280003b8003f005500078186000004800d801e0501803ffc00000000001f8000007e000003c0003c0006000ffc0000007c0000ff000003f0001f0007007e000078003c00700f00303c00180700c18206606180001448006c36003cf028a036186002406300cc120a0747407bc661b07f9e5141b2451ee8c30000a24036c06f0a28364c009058161214fa3f73bff451b495fe180004806c0785066004181842747b37f4697)
                else
                (bif Nat.ble k 92 then
                  0x3ffffffffc0007fffe001ffff803ffc03ffc1f80003fffffc03ffc000ffff000fff00ffc0fc01fffe07fe03fc0fc0ff0f03ffc7e0fc3c7987ffffffe01fffc07fffe03ffc3ffc3f1ffffbfe7ffcffdfef87fff87fe7f9f87f9e7ff9fbf79effffffc0fffe3ffc7fcfff3f7ffffffffffffffffffffffffffffffffffe07fc7fc7e7e77ffffffffffffffffffff
                  else
                  0x7ff8007ff8007ff8000000000000007e07e07e00000007e07e07e000000078787800007878780000666007fe7fe7fe0000007df7c001fffffe0001ffff8007fff003fe07e7e7e00007bde003ffc03fe07ff807e1e79e0006d80ff81f87e1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fff9e7801fed807fffe03ffc3ffc3f1ffe03f07fe0ff1f8f07fff87fe7f9f87f9e7ff9fbf79efff3cf00ff6c3ffc7fcfff3f7fc0fc7f1f9f9effffffffffffffffff9e7806d87fc7e7e77e071f1e737ffffffffff))))
          else
          (bif Nat.ble k 100 then
            (bif Nat.ble k 96 then
              (bif Nat.ble k 94 then
                0x6180006180006180000000000000004804804800000006c06c06c000000078787800005050500000666006006006000000004104000181818000018618000421000248074747400007bde003330036c07ff807e145140006d809201507e1cc30c00000000000920000036c00000fc000a8000e030c00000002400030c00000c3000090002403740001f801b003603f00f0a80038140283860000000000000000000000000000000000000000000000000000000000000000000000000000003fa28a00ff6c3c907a8fff3f7a80fc741d1f9ef03c633cdffffffffd145006d8490547e754071414736062265ffff
                else
                (bif Nat.ble k 95 then
                  0x7fffff8000000000000007ff8000000000007ff8000000007f800000007f80000780000000007ff80000001f80000001fe0000007e00000f8001c0000007f800000f80003c001c0007801800007e000380070060182000000000ffffc000003fe00000ff8000fc000fc0380000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c1880007fffe0007fc0003fe000fc00fc07007ff87e03fc0fc3e38007f803e07838078601f838718640ffffc003fe07fc0fc03f070fff1f9fe7e3e73fcfbdcf607e38e66ffffe07fc7fc7e7e77ffffffffffffffffffff
                  else
                  0x7ff8007ff8007ff8000000000000007e07e07e00000007e07e07e000000078787800007878780000666007fe7fe7fe0000007df7c001fffffe0001ffff8007fff003fe07e7e7e00007bde003ffc03fe07ff807e1e79e0006d80ff81f87e1c00003ffff000000007fc00001ff00003f0003f001c00003ffc00003f00000ff00000fc000f800e001fe0007c003c00e00f00c03f00700e03061000079e780006d80003fe000fc00fc07007e007003e00f03830007f803e07838078601f838718640f3cf00036c07fc0fc03f070fc01c1f0783863fcfbdcf607e38e66f9e7806d87fc7e7e77e071f1e737ffffffffff))
              else
              (bif Nat.ble k 98 then
                (bif Nat.ble k 97 then
                  0x6180006180006180000000000000004804804800000006c06c06c000000078787800005050500000666006006006000000004104000181818000018618000421000248074747400007bde003330036c07ff807e145140006d809201507e1cc30c00000000000920000036c00000fc000a8000e030c00000002400030c00000c3000090002403740001f801b003603f00f0a800381402838607ff8000001f80007fc0003f003f00381f8003807c00f01c0c07f8007c0781c078187e01c3861880a28a00036c04900a803f070a801c14050386300c210c407e38e66d145006d8490547e754071414736062265ffff
                  else
                  0xffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c1880007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e38007f803e07838078601f838718640ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffffffffffffffffffffffffffff)
                else
                (bif Nat.ble k 99 then
                  0x7fffe07fffe07fffe07fffe00000007fc7fc7fc7fc0007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707fffffffffff8007fffff81fffffffe01fffffe07ffff83ffc7fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e38007f803e07838078601f838718640ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffffffffffffffffffffffffffff
                  else
                  0x79e78079e78079e78079e7800000006d86d86d86d80007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707e07e07e07e000071c71c01f1f1f1f001e79e780739ce036d87fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9ef3cf3cf3c000000db6d8003ffff000fff00fff00fc3cfc3f0000373803cf8f800f3cf00dce036c3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e700000000000000000000000000000000000000000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e66ffffffffffffffffffffffffffffffffffffff)))
            else
            (bif Nat.ble k 103 then
              (bif Nat.ble k 101 then
                0x5145005145005145005145000000006d86d86d86d800049049049049000054545454007e7e7e7e007777054054054054000071c71c0141414140014514500739ce036d860606060006318c022220249066660551fffffe07ff8fff1fe7f9ea28a28a28000000db6d80024924000aaa00fff00fc28a82a00003738028a0a000a28a00dce036c261800166012202482cc0a8fff03f1fe3f3e755550000007f8005490002aa00ff00f8550007815002a03c1c660006601405066051fe07c78e7980000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffff
                else
                (bif Nat.ble k 102 then
                  0x7fffe07fffe07fffe07fffe00000007fc7fc7fc7fc0007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707fffffffffff8007fffff81fffffffe01fffffe07ffff83ffc7fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9e000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03000fc0e01c0c18800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x79e78079e78079e78079e7800000006d86d86d86d80007fc7fc7fc7fc0007e7e7e7e007e7e7e7e00777707e07e07e07e000071c71c01f1f1f1f001e79e780739ce036d87fffffff807ffff83fffc3ffc7fff87f9fffffe07ff8fff1fe7f9ef3cf3cf3c000000db6d8003ffff000fff00fff00fc3cfc3f0000373803cf8f800f3cf00dce036c3fffe01ffc1ffc3fe3ff0fcfff03f1fe3f3e700007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e38007f803e07838078601f8387186400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 105 then
                (bif Nat.ble k 104 then
                  0x5145005145005145005145000000006d86d86d86d800049049049049000054545454007e7e7e7e007777054054054054000071c71c0141414140014514500739ce036d860606060006318c022220249066660551fffffe07ff8fff1fe7f9ea28a28a28000000db6d80024924000aaa00fff00fc28a82a00003738028a0a000a28a00dce036c261800166012202482cc0a8fff03f1fe3f3e755550000007f8005490002aa00ff00f8550007815002a03c1c660006601405066051fe07c78e7980ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf607e38e6680000000000000000000000000000000000000
                  else
                  0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                else
                (bif Nat.ble k 106 then
                  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))
    else
    (bif Nat.ble k 161 then
      (bif Nat.ble k 134 then
        (bif Nat.ble k 120 then
          (bif Nat.ble k 113 then
            (bif Nat.ble k 110 then
              (bif Nat.ble k 108 then
                0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000
                else
                (bif Nat.ble k 109 then
                  0x1ffff81ffff81ffff81ffff8000ff8ff8ff8ff8000ff8ff8ff8ff801f9f9f9f801f9f9f9f83bbb8007fffffffffff81fffffe01fffffffe07fffff83ffffc7ff807fffffff83ffffc3fffc7ff87fff9fe07fffff8fff1ffe7f9feffff03f000fc0000fc703803f1c0e00f30c0f30c0d2000000000000000000000000000000000000000000000000000000000000000000000000067807e000058700670380330c0b0c0a4000000000000000000000000000000000000000000000030fc0000c38027004c0c302400000000000000000000000000000007e000070070060604000000000000000000000
                  else
                  0x1ffff81ffff81ffff81ffff8000ff8ff8ff8ff8000ff8ff8ff8ff801f9f9f9f801f9f9f9f83bbb8007fffffffffff81fffffe01fffffffe07fffff83ffffc7ff807fffffff83ffffc3fffc7ff87fff9fe07fffff8fff1ffe7f9fef0000000000000000000000000000000000000000003ff33cc3cc3eb4d3ff6f6f6fffffffad6bfffd96161d529fbbbfffaaafff30c349edbff57800000000000000000000000000000007e798769fbdbfffb5fd58585529f77fd557f6185276fd5c000000000000000000000006f30da7edffb5fac2a7beaf86126df58000000000000000079869edfebd853bd784dd))
              else
              (bif Nat.ble k 111 then
                0x79879879879801a69a6801edededec07fffff835ad687ff80585858580294a503bbb87ff855551fe061861809241b6c7f954ffff03f000fc0000fc703803f1c0e00f30c0f30c0d23ff33cc3cc3eb4d3ff6f6f6fffffffad6bfffd96161d529fbbbfffaaafff30c349edbff57800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 112 then
                  0x7ff8007ff8007ff80000001f81f81f80000001f81f81f80000787878000078787801998000001ff9ff9ff8003efbe00007e7e7e00079e7800f7bc06d80007fffff801fffc03ffc0ff807ff87e001ffff81ff03fe1f87e7000fc0fc003f000038e07000e381c00cc300cc302900330cc0cc029450036363600f3cf0a52836c59616055283bb87fcaaa3f330c1486d8fd53987801f800260e018e0700cc304c30520619812818d833c945d58585529f77fd557f6185276fd5cc03f000307010e023030c1223304a26c9e94bac2a7beaf86126df581f8000e00e018182198286c7a9d853bd784dd
                  else
                  0x7e000000000001f80001f80001f8007000000e00e00e07000000e00e00e0600018181860001818184022200079819819819801a28a2801ec6c6c6c07e79e7834a52876d80585858580294a503bbb87ff855551fe061861809241b6c7f954f03f03f000fc00001c70380071c0e00330c0330c05200330cc0cc029450036363600f3cf0a52836c59616055283bb87fcaaa3f330c1486d8fd538000000000000000000000000000000078600641e303cc321a00000000000000000000000000000000000000000000000000004c0090581612140000000000000000000000000000000000600418184200000000000)))
            else
            (bif Nat.ble k 116 then
              (bif Nat.ble k 114 then
                0x7ff8007ff8007ff80000001f81f81f80000001f81f81f80000787878000078787801998000001ff9ff9ff8003efbe00007e7e7e00079e7800f7bc06d80007fffff801fffc03ffc0ff807ff87e001ffff81ff03fe1f87e7000000000000000000000000000000000000000000003fcff0ff03de7803f3f3f00f3cf0f7bc36c7ff9f87fbc3ffc7fcfff3f3fcf1ec7fcfdfb80000000000000000000000000000000079fe1bc1cfc33cde5ffe7e7fbdffffffffff9e7b7ffffc0000000000000000000000033fc6f27e9edebff3f7ffffe79b7fff800000000000000001fe3c7e7bdfe7bfffe6ff
                else
                (bif Nat.ble k 115 then
                  0x7987981fe1fe1fe69a3cf3dedec7e7e7fffe79e7eb4f7bff6dd8587e7e7e529ef7bbbffffffd57fffff861e79e49b6dbffffd7ff03fffffc0fff0001ffe3f007ff8fc03fcf03fcf07b003fcff0ff03de7803f3f3f00f3cf0f7bc36c7ff9f87fbc3ffc7fcfff3f3fcf1ec7fcfdfbfe60618000744807ec3603fcf0e8a0f60000000000000000007f4747fbde67b7ffffd147b64d7fe8c30000a24036c06f0a283600000000000000fa3f73bff451b495fe180004806c0785060000000000747b37f4697
                  else
                  0x6180006180006180000000004804804800000006c06c06c00000787878000050505000666000000000000000000000000000000000000000000000000000000747474001ef78033300db007ff87e001451401b602481507e7030c30c00c30000124824006db0d803fcf02a8a07b000000000000000000000000000000000000075d1d07fbc33306d8fff3f2a8a1ec490a9fbfe60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 118 then
                (bif Nat.ble k 117 then
                  0x1f80001f800000000003803800000000003803800000018180000001818000880000000001f81f8000038e0000000e0e0000061800018c0048000001f9f800039c001dc00d8001980a00007ff803f007e0781e300000003f000fc00001c0e000070380030c0030c04800000f00f00061800007070000c30018c024007878018c01dc06c0330503cf06c0fc3c7980078007e00181c001c0e0030c030c090001e00c001c00c06081e1e018c3b8d8198a79e1b3f79ec3000fc00c0e081c10c0c309003c0300e060610f031cc33e79b7fff8007e001c01c0606101e0c0e18c9e19d9be6ff
                  else
                  0x1f80001f8000000000007e00007e00e00e000001c01c0e00e000001c01c18180006061818000606220111981981fe01e01e28a3c30c6c6c7e0e0e79e7861a94f18db64d8587e1e1e529e31bbbddffedd5799feb861e79e49b6dbffffd7ff00003ffc0fff000007e3f0001f8fc003cf003cf01b000000f00f00061800007070000c30018c024007878018c01dc06c0330503cf06c0fc3c7986606180001448006c36003cf028a036079e01b01ce0330d8501414018c22090198a5141b2451ee8c30000a24036c06f0a283633c06c27098d8a0a0310833451b495fe180004806c0785061e03070631141911b4697)
                else
                (bif Nat.ble k 119 then
                  0x6180006180006180000000004804804800000006c06c06c000007878780000505050006666006000001e01e041000c318180007071860018642006324090000741414001e318031100c90079986a001451401b602481507e7030c30c00c30000124824006db0d803fcf02a8a07b30000f00f02018630003838c0030c80632048745050798c3110648f33352a8a1ec490a9fb86606180001448006c36003cf028a036186002406300cc120a01414018c22090198a5141b2451ec0000000000000000000000000000000000000f03c633cc0000000000000000000000000000000000060622640000
                  else
                  0x1f80001f800000000003803800000000003803800000018180000001818000880000000001f81f8000038e0000000e0e0000061800018c0048000001f9f800039c001dc00d8001980a00007ff803f007e0781e3000000000000000000000000000000000000000000000000fc0fc0071c00007070000c30018c024007e7e01ce01dc06c0330503ffc7e0fc3c79800000000000000000000000000000000001f80e001c00c06081f9f81ce3b8d8198a7ff9fbf79ec00000000000000000000000003f0380e060610fc39cc33ffffffff8000000000000000001f8e0e18c9f9dd9bffff))))
          else
          (bif Nat.ble k 127 then
            (bif Nat.ble k 123 then
              (bif Nat.ble k 121 then
                0x1fe1fe1fe01f81fbcf3c38e7e7e7e0e0e79e7861bdef18db64fe7e7e1f9ffbde39fffddffedfff99febe79e7ffedbfffffffffff00003ffffffffc0007fffe001ffff803ffc03ffc1f800000fc0fc0071c00007070000c30018c024007e7e01ce01dc06c0330503ffc7e0fc3c7987fff9e7801fed807fffe03ffc3ffc3f00000000000000000001f9f81ce3b8d8198a7ff9fbf79efff3cf00ff6c3ffc7fcfff3f000000000000000fc39cc33fffffffff9e7806d87fc7e7e700000000001f9dd9bffff
                else
                (bif Nat.ble k 122 then
                  0x61800061800061800079e78079e7804804804806d86d86c06c06c07fc7fc7878787e7e5050507e7e66677000000000000000000000000000000000000000000000000007474741f9ffbde39f331df6cdfff99feb45147ffedbf927f57ffffc30c3cf3cf3cf00926db6c36dffff8ffffcabffcff8000000000000000000000000000000000003747e7ff9cfb1df66ff33f5abfffff4febfff87fff9e7801fed807fffe03ffc3ffc3f1ffe03f07fe0ff1f8f01f9f81ce3b8d8198a7ff9fbf79effa28a00ff6c3c907a8fff3f7a80fc741d1f9e000000001ffffffffd145006d8490547e754071414730000001ffff
                  else
                  0x5145005145000000000006d86d800000000049049000000054540000007e7e0007700000000054054000001c70000001414000005140000e7001b00000000000000000000000000000000000007ff803f007e0781e3000028a28a28a00006db6c0012492002aa803ffc1f80002a02a00038e0000a0a0000a2800e700d8000000000000000000000003ffc7e0fc3c7985555145001fed804924802aa83ffc3f155403f05280aa1f8f0000000000000000007ff9fbf79effa28a00ff6c3c907a8fff3f7a80fc741d1f9ef03c633cdffffffff80000000000000000000000000000000000000))
              else
              (bif Nat.ble k 125 then
                (bif Nat.ble k 124 then
                  0x7e00007e00007e000000000001f81c01c01c00000381c01c01c000003860606000186060600019110081e01e01e01f8000c30c3800e0e0e0e0018618600c631809241e1e1e1f8018c6381dddc1b6c199982a9e79e7e06db8fff1fe7f9e000000000ffffc000003fe00000ff8000fc000fc038000000000000000000000000000000000000000000000000000000000000000000000000000079e780006d80003fe000fc00fc070001f80e001c00c060800000000000000000000000000000f3cf00036c07fc0fc03f07003f0380e060610000000000000000079e7806d87fc7e7e701f8e0e18c80000000000
                  else
                  0x61800061800061800079e78079e7804804804806d86d86c06c06c07fc7fc7878787e7e5050507e7e666771e01e01e000001fb0c3000e707070000e6186001b18c00d2409414141f8018c6381111c124c199982a945147e06db89271567f9ec30c3cf3cf3cf00926db6c36dffff8ffffcabffcff8c3c00000fd3001cc38000730c0034c00d205147e0099c091c126133054abf03f14e2b3e7000079e780006d80003fe000fc00fc07007e007003e00f0383000000000000000000000000000000a28a00036c04900a803f070a801c140503860fc39cc32000000005145006d8490547e754071414731f9dd9a0000)
                else
                (bif Nat.ble k 126 then
                  0x5145005145000000000006d86d800000000049049000000054540000007e7e0007700000000054054000001c70000001414000005140000e7001b606060001fe31801e2201e481e6601d4200007e000380070060182000028a28a28a00006db6c0012492002aa803ffc1f80002a02a00038e0000a0a0000a2800e700da60007f600f201e40ec03a103f00700e0306105555145001fed804924802aa83ffc3f155403f05280aa1f8f6001fe00f03c1e01c27e01c3861880a28a00036c04900a803f070a801c14050386300c210c4000000000000000000000000000000000000000001ffff
                  else
                  0x1f81f81f81f8000e38e3800e0e0e0e0018618600c631809241f9f9f9f801ce7381dddc1b6c199982a9fffffe07ff8fff1fe7f9e000000000ffffff00003ffc0000fff000ff000ff03c00000000000000000000000000000000000000000000000000000000000000000000000000007fffff807ff8003ffc00ff00ff07800000000000000000000000000000000000000000000000ffffff03ffc7ff8ff03fc780000000000000000000000000000007ffffffffffffffff800000000000000000000)))
            else
            (bif Nat.ble k 130 then
              (bif Nat.ble k 128 then
                0x79e78079e78079e78079e7807fffffed86d86d86d87ffffc7fc7fc7fc7fffe7e7e7e7ffe7e7e7e7ff7777800000000000000000000000000000000000000000000000001f9f9f9f801ce7381dddc1b6c199982a9fffffe07ff8fff1fe7f9ef3cf3cf3cffffffdb6dbffffffffffffffffffffffc0000000000000000000000000000000000019e7e0099c0ddc1b6133054fff03f1fe3f3e700007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e3800000000000000000000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e7000000000000000007ffffffffffffffffffffffffff80000000000
                else
                (bif Nat.ble k 129 then
                  0x5145005145005145005145007fffffed86d86d86d87ffc904904904907ffd45454547ffe7e7e7e7ff7777d405405405407fff1c71c7f41414141ff451451ff39ce7f6db800000000000000000000000000000001fffffe07ff8fff1fe7f9ea28a28a28ffffffdb6dbffe4924fffaaafffffffffe8a82a03fff738fe8a0a0ffa28a3fdce7f6dc0000000000000000000000fff03f1fe3f3e755557ffffffffffd493ffeaaffffffffd57fffff53feafffff800000000000000001fe07c78e7980ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf6000000007ffffffffffffffffffffffffffffffffe0000
                  else
                  0x7fffff8000000000007ff8000000000007ff800000007f800000007f800078000000000007ff8000007e00000001fe000001f800007c003800000007f800007c0003c00380007806000000000000000000000000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f030000000000000000007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e38007f803e078380786000000000000ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf6000000007fffffffffffffffffffffffffffffffffffff))
              else
              (bif Nat.ble k 132 then
                (bif Nat.ble k 131 then
                  0x79e78079e78079e78079e7807fffffed86d86d86d87ffffc7fc7fc7fc7fffe7e7e7e7ffe7e7e7e7ff777781f81f81f81f8000e38e3800e0e0e0e0018618600c63180924000000000000000000000000000000000000000000000000000000f3cf3cf3cffffffdb6dbffffffffffffffffffffffc303c0fc0008c70030707000c30c023180920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x5145005145005145005145007fffffed86d86d86d87ffc904904904907ffd45454547ffe7e7e7e7ff7777d405405405407fff1c71c7f41414141ff451451ff39ce7f6db9f9f9f9f801ce7381dddc1b6c199982a8000000000000000000000a28a28a28ffffffdb6dbffe4924fffaaafffffffffe8a82a03fff738fe8a0a0ffa28a3fdce7f6dd9e7e0099c0ddc1b61330540000000000000055557ffffffffffd493ffeaaffffffffd57fffff53feafffff99f8019c0b82c198280000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                else
                (bif Nat.ble k 133 then
                  0x7fffff8000000000007ff8000000000007ff800000007f800000007f800078000000000007ff8000007e00000001fe000001f800007c003800000007f800007c0003c00380007807fffffe07ff8fff1fe7f9e000000000ffffff00003ffc0000fff000ff000ff03c0000003ffc000fc00000ff00003f0007c01c0001fe003e003c01c00f03fff03f1fe3f3e700007fffff807ff8003ffc00ff00ff07807ff87e03fc0fc3e38007f803e078380787fe07c78e7980ffffff03ffc7ff8ff03fc78fff1f9fe7e3e73fcfbdcf7f81c719900000000000000000000000000000000000000
                  else
                  0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))
        else
        (bif Nat.ble k 147 then
          (bif Nat.ble k 140 then
            (bif Nat.ble k 137 then
              (bif Nat.ble k 135 then
                0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff800000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000007fffffffffffffffffffffffffffffffffffffffffffffffff8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 136 then
                  0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000000003fffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000000000000000000000000
                  else
                  0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000007fffffffffffffffffffffffffffffff80000000000000000000000000000000000000000000003fffffffffffffffffffffff80000000000000000000000000000007ffffffffffffffff800000000000000000000))
              else
              (bif Nat.ble k 138 then
                0x79e78079e78079e78079e780006d86d86d86d8000ff8ff8ff8ff801f9f9f9f801f9f9f9f83bbb8000678678678678059659601fffffffe07fffff83ffffc7ff8027a7a7a7816b5ac3fffc7ff87fff9fe01e79e786db1ffe7f9fef0003c03cf00f3cf0186c36c0e3f1ff0cf3f0cf3f2dfff33cc3cc3eb4d0000000000000000000003d96161d528000000000000f30c348000000000198079e78286d98fc7fccf3f4f3f5bfe798768000000000055858552800000000161852000000500f3cf1436d8ffb3f3cfdbef30da00000000ac2a00001861200000079e786d8ff9f9fbf98680000058500018400
                else
                (bif Nat.ble k 139 then
                  0x7fffff8079e78079e78079e78079e7fff86d86d86d86dfff8ff8ff8ff8ffff9f9f9f9fff9f9f9f9ffbbbb80079879879879801a69a6800000000000000000000000000000585858580294a500000000000000000061861809240000000000fff3ff3cffcf3cffdf6fb6ffffffffffffffffffffc0000000000000000000000000000000000000000000000000000000000000000000000001866018618250920000000000000000000000000000000000000000000000000000000000000000a030c302849000000000000000000000000000000000000000000001861809200000000000000000000000000000
                  else
                  0x79e78079e78079e78079e780006d86d86d86d8000ff8ff8ff8ff801f9f9f9f801f9f9f9f83bbb8000678678678678059659601fffffffe07fffff83ffffc7ff8027a7a7a7816b5ac3fffc7ff87fff9fe01e79e786db1ffe7f9fef0003c03cf00f3cf0186c36c0e3f1ff0cf3f0cf3f2dc000000000000003ff6f6f6fffffffad6bffc0000000001fbbbfffaaaff0000001edbff5780198079e78286d98fc7fccf3f4f3f5b80000001fbdbfffb5f800000001f77fd557e0000076fd5c500f3cf1436d8ffb3f3cfdb8000007edffb5f00007beae00006df58079e786d8ff9f9fb80001edfeb8003bd600dd)))
            else
            (bif Nat.ble k 143 then
              (bif Nat.ble k 141 then
                0x7fffff8079e78079e78079e78079e7fff86d86d86d86dfff8ff8ff8ff8ffff9f9f9f9fff9f9f9f9ffbbbb8000000000000000000000001edededec07fffff835ad687ff800000000000000003bbb87ff855551fe000000000001b6c7f954ffff3ff3cffcf3cffdf6fb6fffffffffffffffffffffff33cc3cc3eb4d3ff6f6f6fffffffad6bfffd96161d529fbbbfffaaafff30c349edbff5780000000000000018d86d8cf3f4a2a5bfe798769fbdbfffb5f800000000000000000000000000000000000000018db33f28a9bef30da7edffb5f000000000000000000000000000db1f953f9869edfeb80000000000
                else
                (bif Nat.ble k 142 then
                  0xdb0db0db0db001f9f9f9f801515151503bbb80079879879879801a69a6801edededec07fffff835ad687ff800000000000000000000000000000000000000000000000000000000000000000000000000000c361b60cf3f08a2a2dfff33cc3cc3eb4d3ff6f6f6fffffffad6bffc00000000000000000000000000000000000018660186182509218d86d8cf3f4a2a5bfe798769fbdbfffb5f8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x6180006180006180000000480480480000000d80d80d800002828280000787878019980000000180180180002082000036363600028a2800f7bc06d8000018181800108400ccc024807ff87e0001861804901b60a87e70000000030000c300004024000301b001050030f04c00cc33033014a2801212120051450a52836c2698982a940888124aaa3f0cc30a42485553800000006180004800c06c0105030f09818660940848114945aa6262a941104d557e98629122d5c00000c30002400d8050c3c990cc250240a94b5315086ae618924b580006180480d8287986614242a9a6288d6624d))
              else
              (bif Nat.ble k 145 then
                (bif Nat.ble k 144 then
                  0x79e78079e780006180006180006186d86d8048048048ff8ff80d80d80d9f9f8282829f9f878787bb999f980000660660666801451401ec24242407e28a2834a52876dd800262626500a52838888724855551ff8006186409219246a954f00f3cf3c33cf0c30db65b247ffbfdb3fdf53ffff7fc0330cc0cc02945001212120051450a52836c59616055280888124aaa3f330c1482485553e601e0018650c0918c8648cd354a2a5b861981280848114945800000001e67b000000000064d0021c0030c860490c923528a9ba3304a0240a94b000073800000049406001864090c91a95399828242a980033000090
                  else
                  0x186180000006001866001866001860920004094094090000db0c90c90c9001f9a9a9a801515151503bbb80079819819819801a28a2801ec24242407e28a2834a52876d80000000000000000033300db0000000000000000000024815000003003000cc0030c1040a0480c321920cd3508a2a2dff330cc0cc3a9453f121212fc5145ea52bb6c000000000033306d8000000000000490a80018660186182509218c8648cd354a2a5bfe798769eb4bdd7b5f8000000000000000000000000000000000000000081210a00000000000248940000000000000000000000000000001205000000004850000000000000)
                else
                (bif Nat.ble k 146 then
                  0x6180006180006180000000480480480000000d80d80d800002828280000787878019980000000180180180002082000036363600028a2800f7bc06d8000018181800108400ccc024807ff87e0001861804901b60a87e70000000030000c300004024000301b001050030f04c00000000000000001b1b1b0051450f7bc36c00000000000ccc124fff3f000000036c55fb800000006180004800c06c0105030f09800000000c6c114de58000000001984ffffe000001b2ffc00000c30002400d8050c3c98000000360adeb00000c7fe000036bf80006180480d8287980000362bd8000cfe006f
                  else
                  0x79e78079e780006180006180006186d86d8048048048ff8ff80d80d80d9f9f8282829f9f878787bb99980000000000000000000001edec363637ffe28a2eb4f7bff6d80000000000000003b8ccff24d57ffffe00000000000d9b7ead7ff00f3cf3c33cf0c30db65b247ffbfdb3fdf53ffff7fc03fcff0ff03de7801b1b1b0051450f7bc36c7ff9f87fbc0ccc124fff3f3fcf1ec36c55fb8000000000000007ecf66ffdf5ebafff879fe1bc0c6c114de5ff4747fbc00007ffffd147b0007fc0000000000036cdef5aebffb3fc6f0360adebfa3f003ff451b001f8000000006cdfad7f9fe3c362bdf47807f4607))))
          else
          (bif Nat.ble k 154 then
            (bif Nat.ble k 150 then
              (bif Nat.ble k 148 then
                0xdb0db6cdecdecd9f9ffafafa951557d7d7bbffff987981fe1fe1fe69a3cf3dedec363637ffe28a2eb4f7bff6d8000747474001ef7800000000007ff87e001451401b600000007e7000000000000000000000006db3d9b3fdf52abaf7fff3fcff0ff3bde7bf1b1b1bfc5145ef7bfb6c75d1d07fbc0000000fff3f2a8a1ec00001fbfe67e1879e75c9b7ecf66ffdf5ebafffffffe7fdef6fdd7fffff4747fbde67b7ffffd147b64d7fc3000a280c0d80000000c3c9b2a86f00000debfa3f73bfe0000000000051401b000000799543c0003df47b37e0000
                else
                (bif Nat.ble k 149 then
                  0x51400051400051400000001b01b01b00000000000000000000000000000078787801998000001541541540003cf3c00000000000000000000f7bc06d8000747474001ef78033300db007ff87e000000000000000000000000000028000a28000180d80000000000000030f04c02a8aa0aa03de7800000000000000f7bc36c75d1d07fbc33306d8fff3f0000000000000000050005140181b00000000000030f09851541bc0000000de5ff4747fbde67b7fffe000000000003000a280c0d881210a0c3c9b2a86f24894debfa3f73bfe0000000000000000000000000000000000000000000000
                  else
                  0x6180006180006180000000000000480480480000000d80d80d800000028282800007878780001998006606600000180194500082242436000028a2800294f001b602626000181a94008488c00920557807e06180061a4094980a8561c0000030c30c30c00012492000db6d80155403ffc1f800000f00f000618000000000000000000000007878018c00000000000003cf06c000000001981860018a240824d26015542bac3f0001e00c000000000001414018c1984800005141b1b2801430c0035120424c054aeb3f003c03000000000a030c401451b36a0186001a40a4c2a56701e0c000001418c814668))
              else
              (bif Nat.ble k 152 then
                (bif Nat.ble k 151 then
                  0x600186600186000000186001986001c09409000240a408c90c96cda4c24c1a9afaaa2a151557d6563bff71981981fe01e01e28a3c30c242436000028a2800294f001b600000741414001e31b300cf60480780060001451401b69037428604c0000c30030c003802412046c934983d5542abac7f8f3fc0f00f1bc61851b00001450006f001b00745050798d80cf024f00302a8a1ed06e15820667e1879e15c9b024d26015542bac3f1fffe3fc2d60551f8f01414018c2209000005141b2450003000a280c0db481ea10c30932a86f50742d8a0a03108000000001f80051401b481d08611543d070b114191000007
                  else
                  0x51400051400051400000001b01b01b012012000481c8185050050d08000078606001910000001541541540003cf3c48480107065140430800f6300690000741414001e318031100c9007800600000000000000000001e3000000028000a28000180d80120903028a10030c04802a8aa0aa03de78a0083832808610f630348745050798c3110648f00300000000000007980050005140181b048240c28a1030c09051541bc420c884d8579414798da26978060000000001ec3000a280c0d881210a0c30932a86f24894d8afa3f73bcc0000000000000000000000018800000000c800001a0000)
                else
                (bif Nat.ble k 153 then
                  0x6180006180006180000000000000480480480000000d80d80d800000028282800007878780001998000000000000000000000000363636000028a28003def001b6000000000000000000ccc009207ff807e0000000000006d80a87e1c0000030c30c30c00012492000db6d80155403ffc1f800000fc0fc0071c000000000000000000000007e7e01ce00000000000003ffc7e0000000000000000000000036db6015543ffc3f0001f80e000000000001f9f81ce0000000007ff9f80000000000000000036c054fff3f003f03800000000fc380001ffff800000000000036c2a7e701f8e000001f9c001ff00
                  else
                  0x6cdecdecdb6c36c7afafaaa2a57d7d7fe7e7fff71fe1fe1fe01f81fbcf3c38e363636000028a28003def001b607474741f9ffbde39c000000007ff807e145147ffedbf0000007e1c000000000000000000000036cdb6d8fd554abffcff8f3fc0fc0fdbc71c51b00001450006f001b03747e7ff9ce0000003f00f0abffffe000038607fff9e79f9fedb836db6015543ffc3f1ffffbfe2d60551f8f01f9f81ce3b8d800007ff9fbf7803fa28a3fff6dc000000fff3f7abfff80001f9e0fc39cc01ffffffe051451fedb800007e755ffe000731f9dd81fff8)))
            else
            (bif Nat.ble k 157 then
              (bif Nat.ble k 155 then
                0x51400051400051451451fd1451f81b01b01b6dbedb8000000000000000000000000078787fe7e199f715415415455fd5fbcf3dffe000000000000000003defe71b7b7474741f9ffbde39f331df6cdfff807e000007ff803f007e078000000028a28a28a3f006db6dc00000000000003ffc1f8a2aaafeafdbfffc00000000000006fe71bdb747e7ff9cfb1df66ff00f003ffc7e0fc3c00055551451f9fedb800000000003ffc3f1555fbfe0000001f8f79f9ff9cfbbedf80607ff9fbf7803fa28a3fff6dfc93fabfff3f7abffff4fd7f9efffffffcdffffffff80001f8038038180001f8e0e1801f9dd81ffff
                else
                (bif Nat.ble k 156 then
                  0x1f80001f800000000003803800000000003803800000018180000000000000000000000001f81f8000038e0000000e0e000006180000000000000001f9f800039c001dc00d8000000000007ff803f007e0781e300000000000003f0000001c0000007000030000000000000fc0fc0071c00007070000c300000000007e7e01ce01dc06c0000003ffc7e0fc3c79800000001f80003800001c00030000000001f80e001c00c00001f9f81ce3b8d800007ff9fbf79ec000003f0001c00380300000003f0380e060000fc39cc01ffffffff80001f8038038181881f8e0e18c9f9dd9bffff
                  else
                  0x186001986001986001800000061860240a40a4080012424c24c24c36c0002a2a2a2a005656567e007777001e01e01e01f8000c30c3800000000000000000000000000001414141f8018c6380ccc009200000000145147e06db86d80a8000030c3000000c30c04900092124db00055500abf00fc0303c0fc0008c700000000000000000000001147e0099c04c0090000000abf03f0b014000000079e79f806db80000000000000000007ff87e0000000000000000000000000000000000000000a28a3f036dc36c054000000abf1f8b0280000000000000000000051451fedbb6c2a00055ffeb0a0000000000000))
              else
              (bif Nat.ble k 159 then
                (bif Nat.ble k 158 then
                  0x51400051400051451451fd1451f81b01b01b6dbedbc81c81c8180036c50d0d0802a0606067e001117015415415455fd5fbcf3dfff07070600b10c3080a318ce012581414141f8018c6381111c124c0000000000007e000380070067e1c000028a28a28a3f006db6de48006d8a805403f001c0a2aaafeafdbfffe18300588610144ce012c1147e0099c091c12600000003f00700e03386055551451f9fedbd001b6280543f00381555fbff0162051c0c19f8019c0b82c000007e01c3866100a28a3f036dc4938ab000000abf1f94e560003fcfbdc000000000000001f80380381fe701f8e0e1f31f9dde40000
                  else
                  0x1f80001f8000000000038038000000000038038000000181818181807e0888700000000001f81f8000038e0000000e0e00000618c630709230000001f9f800039c001dc00d999862a400007e00038007006018200000000000003f0000001c000000700003000fc03800000fc0fc0071c00007070000c323070918007e7e01ce01dc06d30c5203f00700e03061000000001f80003800001c000300fc070001f80e001c00c38301f9f81ce3b8d986247e01c386188000003f0001c00380303f07003f0380e063860fc39ccc5f81c719900001f8038038181881f8e0e18c9f9dd9bffff)
                else
                (bif Nat.ble k 160 then
                  0x36c36c36c36c0002a2a2a2a007e7e7e7e007777001f81f81f81f8000e38e3800000000000000000000000000001f9f9f9f801ce73800000000000000001fffffe07ff8000000000000000000000000000000001b6db00055500fff00fc0303c0fc0008c7000000000000000000000019e7e0099c0000000000000fff03f0000000000007fffff807ff80000000000000000007ff87e0000000000000000000000000000000000000000ffffff03ffc000000000000fff1f80000000000000000000000007ffffffff800000007fffe0000000000000000
                  else
                  0x51451fd1451fd1451fd1451fffffffedbedbedbedbfff80000000000000000000000007e7e7e7e007777055fd5fd5fd5fffffffffffe00000000000000000739ce036d81f9f9f9f801ce7381dddc1b6c00000001fffffe07ff8fff1fe0000a28a28a28ffffffdb6dbffc000000000000fff00fc2babeafffffffffc0000000000000dce036c19e7e0099c0ddc1b6000000fff03f1fe3f00055557ffffffffff80000000000ff00f8557ffffe0000003c1c19f8019c0b82c00001fe07c78e0000ffffff03ffc7ff8ff000000fff1f9fe7e0003fcfbdc00000000007fffffffffffff8007fffffff807ffff800000))))))
      else
      (bif Nat.ble k 188 then
        (bif Nat.ble k 174 then
          (bif Nat.ble k 167 then
            (bif Nat.ble k 164 then
              (bif Nat.ble k 162 then
                0x1f80001f80001f80001fffffff803803803803fff803803803803fff81818181ff80000000000000001f81f81f81ffff8e38e3fe0e0e0e0ffe186187f80000000001f9f9f9fff9ce73fddddfdb6f80000001fffffe07ff8fff1fe7f9e000000000ffffff00003ffc0000fff000ff00000000303c0ffffc8c7fc30707ff0c30ff000000019e7ffe99feddfdb7c00000fff03f1fe3f3e700007fffff807ff8003ffc00ff000000007ff87e03fc0fc00019fff99febfaf80001fe07c78e7980ffffff03ffc7ff8ff000000fff1f9fe7e0003fcfbdc01f81c71997fffffffffffffffffffffffffffffffffffff
                else
                (bif Nat.ble k 163 then
                  0x51451fd1451fd1451fd1451fffffffedbedbedbedbfffb6c36c36c36c0002a2a2a2a0000000000000000055fd5fd5fd5fffffffffffeb0b0b0b000a28a2800000000000000000000000000000000000000000000000000000000000000000a28a28a28ffffffdb6dbffdb6db0005550000000002babeafffffffffd45858005145000000000000000000000000000000000000000000000055557ffffffffffab6c0015500000000557ffffeac015000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                  else
                  0x1f80001f80001f80001fffffff803803803803fff803803803803fff81818181fffe7e7e7e007777001f81f81f81ffff8e38e3fe0e0e0e0ffe186187ff39ce036d81f9f9f9fff9ce73fddddfdb6fe6660550000000000000000000000000000000ffffff00003ffc0000fff000fffff00fc0303c0ffffc8c7fc30707ff0c30ffdce036c19e7ffe99feddfdb7ecc0a80000000000000000007fffff807ff8003ffc00ffff00f8007ff87e03fc0ffc1c19fff99febfafe6050000000000000ffffff03ffc7ff8fffc0380fff1f9fe7fc183fcfbdf080000000000000000000000000000000000000000000000))
              else
              (bif Nat.ble k 165 then
                0x7ffffffffffffffffffffffffffffffffffffffffffff80000000000000000000000000000000000000007fffffffffffffffffffffe000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffc00000000000000000003ffffffffffffffc0000000000000000000000000000000000000000000000000000000007ffffffffffffff800000000000000007ffffffe00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 166 then
                  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff8000000000000007fffffffffffffffffffffffffffffffffffffff80000000007ffffffffffffffffffffffff80000000000000000000000000000fffffffffffffffffffffffffffffffffff00000003ffffffffffffffffffffffffffff00000003ffffffffffffffffc00000000000000000007fffffffffffffffffffffffff0000007fffffffffffffc0007ffffffffffff8000000000000003ffffffffffffffffff000007fffffffffe000ffffffc000000000000000000000000000000000000000000000000
                  else
                  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000003fffffffffe000000000000ffffffe00000007ffffffffffffffffffffffffffffffffffffffe00000000007fffffffe000000001fffff800003fffffffffffffffffffffffffffff80000000ffff80001ffff80007ffffffffffffffffffffe000007ffc001ff00)))
            else
            (bif Nat.ble k 170 then
              (bif Nat.ble k 168 then
                0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0000000000000000000000000007fffffffffffffffc0000000000000001fffffffffff0000000000fffffffffffffffffffffffffffffffffffffffffffffffffffffffffc000000000000000000003fffffffffe000000000000ffffffe00000007ffffffffffffff800000000000000007ffffffe000000000000000000000000000000000000003fffffffffffc000000000007fffff80000000000000000000000007ffffffff800000007fffe0000000000000000
                else
                (bif Nat.ble k 169 then
                  0x28a28028a28028a28028a280006d86d86d86d800024824824824801f9f9f9f800a8a8a8a83bbb80002282282282280596596001212121207fffff80a52947ff8002828282816b5ac044447ff82aaa9fe00a28a286db04927f8aaf0001401450051450186c36c02090490cf3f045152dc004411411414b2fff6f6f6000000fad68000020a0a2ad7fbb8003aaa0004514b7ed8035000088028a28286d8024124cf3f05155b80822897fbd8003b4000282aad7f700555000a2adf6054000051451436c024b3f1455b804525fec01b400155f82a028adec140028a286d8249f8ab82297ec06802af8502bc4
                  else
                  0x7fffff8028a28028a28028a28028a2fff86d86d86d86dfff824824824824ff9f9f9f9fff8a8a8a8afbbbbfff822822822822fe59659601edededec0000000035ad680007f82828282fd6b5ac3bbb800005555001f8a28a2f6db1b6c001540fff17f145fc5145fdf6fb6ff3c9e49ffffff75d5fffff77dd7dd7ffffc000000000000000000003db6b6bfffe000000000000f75d7fe00000006788fe28a2daf6d98d86d800004a2a007efbaffe00000000002a5250000000000000945000000030fc5145d7b6d8db00028a806f75ff80000000528000000514000007e28a2f6d8db001507bafe0000025000005000))
              else
              (bif Nat.ble k 172 then
                (bif Nat.ble k 171 then
                  0x7ffffffe28a2fe28a2fe28a2fe28a2ffff6df6df6df6d8000db0db0db0db00000000000015151515000007fffbafbafbafbafffffffe000000000000000000000000000002525252500000000000000000000000014514500000000000000fff17f145fc5145fdf6fb6c0c361b60000008a2a003ff77dd7dd7ffffc000000000000000000000249494000000000000000008a280000000007feeffaebafffff800000000000000007efbaffe000000000000000000000000000000000000000500a28a0000000000000000108a00000000000000000000000000000514500000000000045000000000000000000
                  else
                  0x28a28028a28028a28028a280006d86d86d86d800024824824824801f9f9f9f800a8a8a8a83bbb80002282282282280596596001212121207fffff80a52947ff8002828282816b5ac044447ff82aaa9fe00a28a286db04927f8aaf0001401450051450186c36c02090490cf3f045152dc004411411414b2c0000000ffffff00003ffc020a0a2ad60003ffc000ff04514b6003fc0780088028a28286d8024124cf3f05155b808228960003ffc01f80282aad6007f8007e0a2ad80f81c00051451436c024b3f1455b804525801fe01f015583c0e28ad81e18028a286d8249f8ab8229601f8382ac3862b19)
                else
                (bif Nat.ble k 173 then
                  0x7fffff8028a28028a28028a28028a2fff86d86d86d86dfff824824824824ff9f9f9f9fff8a8a8a8afbbbbfff822822822822fe596596000000000007fffff80000007ffff82828282fd6b5ac000007ff800001fff8a28a2f6db00007f800ffff17f145fc5145fdf6fb6ff3c9e49ffffff75d5fffff77dd7dd7fffffff6f6f6fffffffad6bfffdb6b6bfffffbbbfffaaafff75d7ffedbff57e788fe28a2daf6d8000000cf3f00005bfefbaffffbdbfffb5f800002ad7f77f800000002df6f8030fc5145d7b6c00033f0001bef75fffedffb5f0015fbc00000dede07e28a2f6d8001f803fbaffedfeb802fb8003d8
                  else
                  0x7ffffffe28a2fe28a2fe28a2fe28a2ffff6df6df6df6d800000000000000001f9f9f9f800000000003bbbffffbafbafbafbafffffffe01edededec07fffff835ad687ff8000000000016b5ac3bbb87ff80000000000000006db1b6c7f8000fff17f145fc5145fdf6fb6c00000000cf3f000002dfff77dd7dd7fffffff6f6f6fffffffad6bffc0000002ad7fbbbffc0000000000b7edbfc007feeffaebafffff98d86d8cf3f4a2a5bfefbaffffbdbfffb5faa5252ad7f77f800009452df6f80000000001436d8db33f00000000025fedfe0005295fbc000000000000000006d8db1f80000017edf80252fb800000))))
          else
          (bif Nat.ble k 181 then
            (bif Nat.ble k 177 then
              (bif Nat.ble k 175 then
                0x6d86d86d86d8000db0db0db0db001f9f9f9f8000000000000000000000000000000059659601edededec07fffff80000000000025252525016b5ac3bbb87ff800000000000000000000000000000000000000000000186c36c0c361b60cf3f00000000000000000014b2fff6f6f6ffffff000000002494942ad7fbbbffc000000000000000000000000000000286d98d86d8cf3f00000000000097fbdbffc0002a5252ad7f77f8000000000000000500a28a1436d8db33f00000108a25fedfe0005295fbc000000000000000000000000000000000000000000000000
                else
                (bif Nat.ble k 176 then
                  0x28a28028a280000000000000000006d86d8000000000248248000000001f9f8000000a8a8000003b80002282280000000016580001ec0012121207e0000680529470002828000002d6000380444700502aa98028a00003600c0926042a80051451401450000db61b0012482403fcf0154507b001545505503de7801212120000000a5280000a28287fbc0888000aaa0015451ec248015000880a28000a3606607024cc30a18552028aa1bc0848000940550d0aa9411000007f430a912001c014500051b02604a308615201546f02400940a8550800f0c2924018a28003606049842a0aa3c2402850a88070a41
                  else
                  0x7e28a2fe28a28a28000a28000a280076df6db603603600db000604e04e04801f981818150042c2c283a227bafba8aa0aa0aa7ffbcf3c01ec24242407e0000034a528700250050d0d0816a528388887000000007e5010c3086921924600007fc5145140145000edb61b006181c090cc3022185293f154550553bde7bf121212fc0000ea52b8005143422a95c88b8000003f22184a5a4b0003feeaebaa8a7fffb18c8648cc304a2a527aeaa7fdeb4bcc3b5a2a5252a95f77b000009452976d0012280861143490c923000009a221255a56000b52957b800000480a01404308690c91800191095a5801a52bb000108))
              else
              (bif Nat.ble k 179 then
                (bif Nat.ble k 178 then
                  0x514500000014043094043094043080006d8690690690000db0c90c90c9001f9818180000000000001998450001109109108059451401eda5a5a407f8618000000006d8025252525016a5283bbb87db000000000000000004900000a800000a00a021280861018683480c321920cc300000004c022088488414a2bfd2d2d2ff0c300000036c2494942a95fbbbed8000000000012000540001041404308286918c8648cc3000000984110895eb4bcc0005aa5252a95f77b0000000004802800500a28a143498db33a00000108a257edf400052957b8000000000000000000480002800000020028000040800000
                  else
                  0x28a28028a280000000000000000006d86d8000000000248248000000001f9f8000000a8a8000003b800022822800000000165800000000000001ffe00000000003f0002828000002d6000000003f000000078028a000036000001e000180051451401450000db61b0012482403fcf0154507b001545505503de7801b1b1b0000000f7bc0000a28287fbc0ccc000fff0015451ec36c01f800880a28000a3600000003fcf00000f6028aa1bc0c6c000de0000007fbc19807ff800007b1b07e0014500051b000006f00003601546f03600de0003f0c3f0001b361e0a2800360000780060aa3c3603c0078c780666)
                else
                (bif Nat.ble k 180 then
                  0x7e28a2fe28a28a28000a28000a280076df6db603603600000000000000001f9ff8787800000000003be667bafba8aa0aa0aa7ffbcf3dedec363637ffe00006b4f7bff0000000000002d7ef7bb8ccff00007ff800000000037b6d9b7e007e0fc5145140145000edb61b0000000003fcf0000007b3f154550553bde7bf1b1b1bfc0000ef7bf8000000007fbdcccf800fff0000001edb6f01f87eeaebaa8a7fffb7ecf66ffcf0ebaff67aeaa7fdef6fcc3ffa7f5f5ffbdfffb7ffffd75fb7fd7fc00000005dbdb6cdef00c3c000006f5b760de0faff7fbfe1860361f80000037b6cdf80780003db783c75fbf7e1867
                  else
                  0x6d86db7b37b37b0db0db6cdecdecd9f9ff87878000007878780000000000000000000165bcf3dededb7b7b7fff8618000f7bc000252575f5f5ad7ef7bbbffffdb007ff87e0001861800001b60007e70000000000000000db79bd86db3d9b3fcf00030f00000000000003de7bfdbdbdbff0c300f7bc00075d7d67fbdffffed8fff3f0030c0036c01fb80000000000bb7b7ecf66ffcf0030f00000001bdef6fcc0de07f5f5ffbdfffb7fffe061801b07fd728aaeb5dbdbedfffa0c3c9b2ab6f7fff4debfaff7fbfe1864b6bf80006180000d80079801803603d8180c7e196f)))
            else
            (bif Nat.ble k 184 then
              (bif Nat.ble k 182 then
                0x6180006180006180000000000000000000000d80d80d80000000000000078787801998000000018018018000000000003636360000000000f7bc06d8000018181800000000ccc000007ff87e0001861804901b60a87e70000000030000c300000000000301b000000030f04c000000c00c0000001b1b1b0000000f7bc36c00060600000ccc000fff3f0030c1236c55fb800000006180000000c06c0000030f09800018000c6c000de580181800019807fffe061849b2ffc00000c30000000d8000c3c980030003600deb00c00c3fe1864b6bf80006180480d8287980182362bd8184cfe196f
                else
                (bif Nat.ble k 183 then
                  0xa28000a28000a2800000000000000360360360000000604e04800120120181878000042c2802828226000aa0aa0aa0000003cf3c00024243600000000000294f00000050d0800a0a295e00088c00000007807810c2028a258049800006181451400000000006d80000300482403c000814506005154000001bc00051b00000000006f00000300282878004c00000f00c08145180b00018402aaa8a2801fed8024d26000002bac000aaa03f02d60001f800159580003b8000000575803f000288610145d2c024c0000c33648146c0b000d940ac01c000187b374043080a25824c0006640a30b00321581c001e70
                  else
                  0x14043094043080000043080a43080a06906937b2582580c90c96cda4c24c181878000000000786061986611091080040a40a1453cc31a5a5b6b0b18618000000f631b122525759595a95e003bbddf6c0007800600001861923601b6a506042800218408610140da592c06c934983c0000030c1b0a0020520503d8635db5858c300000f6318907456567801fddf600f00300030c6c36d2982044043080a0ba587a4d263c000030c361040a1b1ad63000d8a79595f801bbe0780600619b1b5611728aaeb5d2c3edffa80c30932ab6c7ffd0d8afafc7f3cc1864b6bf80006192300da90610018c369310198d64196f))
              else
              (bif Nat.ble k 186 then
                (bif Nat.ble k 185 then
                  0x6180006180006180480480012312300000000d80d80d82828029290000078606001910000000018018018208030c000036363628a0249000f6300690000018181842031800ccc909007e60740001861804901b60a87e70000000030000c300120918000301b014520030c048000000c00c0061801b1b1b1404920f630348000606018c0ccc848fcc3a0030c1236c55fb800000006180123000c06c1452030c090000180c0c6c448d8500181818c19897e674061849b2ffc00000c30091800d8520c30900030303624d8a00c30cbcc1864b6bf80006180480d8287980182362bd8184cfe196f
                  else
                  0xa28000a28000a280000000000000036036036000000000000000000000078787800000000000000666000aa0aa0aa0000003cf3c000363636000000000003def00000000000000007bde000ccc000007ff8000000000006d806d80007e001451400000000006d8000000000000fc00000000e005154000001bc00051b00000000006f000000000001f8004c00003f00000000380b00038002aaa8a2801fed8036db6000003ffc000aaa03f02d60001f8001f9f80003b80000007ff803f00000000000ff6c036c000fff000000fc0b001f800fc01c001ffe07e000000006d836c007e000070b00701f81c01f8e0)
                else
                (bif Nat.ble k 187 then
                  0x37b37b37b6d86d86cdecdecdb6c36c7878780000078787fe7e000000000000000000003cf3dc71b7b7b6b0b186180003defe7000075f5f59f9ffbde003ffddf6c07ff807e01861fff80006dfe007e1c0000000000000006dedb6c36cdb6d8fc00003ffc0000000000001bf8e35db5858c300006fe70003747e7ff801fddf603f00f003ffc00bfc038600000000001fed87b6db63c0003ffc00000003f1ad63001f8079f9ff801bbe0780607ff803f0613faebaffff6c3ffffa8fff3f7abffc7ffd1f9efffc7f3cdffffffff86187f80036f807e701f80be0731f81c65ffff
                  else
                  0x6180006180006186187f86187f80000000000000000d80d80db6fb6f8000000000078787fe7e199f700180180181f81f80000000363636bebe00000003defe71b7b0181819f9f8000000ccddc0007ffe67f41861fff927f6dfeafffff0000030c30c30ff0000000000db6df0000003ffc1f800000fc0fc0000051b5f5f0000006fe71bd8007e7e00004ddc003fccfa03ffc7ebfd7fff800006187f80000036db7c00003ffc3f0001f8002d7c001f8f01f9f80003b807e6747ff9fbf7ffc00c30ff0000036f800fff3f003f000be01f9e0fc01c3cdffffffff86187f927b6fabfff81f8ebebff9f9ddffffff)))))
        else
        (bif Nat.ble k 202 then
          (bif Nat.ble k 195 then
            (bif Nat.ble k 191 then
              (bif Nat.ble k 189 then
                0x43080a43080a43080a00000028a2802582582586d800024c24c24c36c00000000000000606067e006660040a40a40a0002a030c31c00b0b0b0b0000000000318ce024801595959f800000001dddc0000000000001861fe06d806df1500000861840000514500496d800124db0000000003f00e0218140015013380145858000000004ce02401147e000000ddc00000000003f0380be28000500028a2801f8002b6c00000003f00c0402a0380ac00001c1019f800000b800000007e0603880000aebaff000007ff800000000abf001fe000003fc03c0000000000006187fed836fd400001ff0bf4001fe1e000000
                else
                (bif Nat.ble k 190 then
                  0x6180006180006186187f86187f9231231230006d800d80d80db6fb6fa9292900540606067e001117000180180181f81f8c30c070363636bebe9249014318ce012580181819f9f98c6060ccddd242666605501861fe012786df0ae7f9e0000030c30c30ff248036c000db6df540a803f001c000000fc0fc8c0e051b5f5f4920284ce012c0007e7e98304ddd212cc0a803f0070be173e7000006187f806d8036db7d40a83f00380001f8702d7d0a1c0c01f9f98303ba2660507e01c38679800c30ff036c036f8a8fc038003f1c0be51c180fcc1d309f81c719906187f927b6fabfff81f8ebebff9f9ddffffff
                  else
                  0x6d86d86d86d800036c36c36c36c00000000000007e7e7e7e000000000000000000000071c71c00b0b0b0b0000000000739ce000001f9f9f9f800000001dddc000000000001fffffe00000fff0000000000000000000000db6d8001b6db00000000fff000000000000003738014585800000000dce000019e7e000000ddc000000000fff0001fe0000000000000007f8002b6c0000000ff000000000780ac00003c0019f800000b80000001fe0007800000ffffff000007ff800000000fff001fe000003fc03c000000000007fffff8007ff800007ff81fe0007f83c000000))
              else
              (bif Nat.ble k 193 then
                (bif Nat.ble k 192 then
                  0x6187f86187f86187f86187fffffff80000000000000036fb6fb6fb6ffff80000000007e7e7e7e007777001f81f81f81ffff80000000bebebebffe0000000739ce036d81f9f9f9fff8000001dddfc00066660551fffffe07ff8fff1fe7f9e0c30c30c3ffffff00000001b6dbfff00000fff00fc0303c0ffffc0000175f5fff000000dce036c19e7ffe0000ddfc002cc0a8fff03f1fe3f3e700007fffff800002b6fffc0000ff00f8007ff800affc003c1c19fff8000bf8066051fe07c78e7980ffffff000007ff800fc0380fff001fe01c183fc03c309f81c71997fffffffffffffffffffffffffffffffffffff
                  else
                  0x6187f86187f86187f86187fffffffed86d86d86d800036fb6fb6fb6ffffd45454540000000000000000001f81f81f81fffff1c71c00bebebebfff451450000000000001f9f9f9fffe318c01dddfe490000000000000000000000000000000c30c30c3ffffffdb6d8001b6dbfffaaa0000000000303c0fffff7380175f5fffa28a00000000019e7fff6600ddfe480000000000000000000000007fffffff8002b6fffeaa00000000007fff80affea0000019fffe600bfd000000000000000000fffffffc0007fff00000000fffe01ff800003ff03e0000000000000000000000000000000000000000000000000)
                else
                (bif Nat.ble k 194 then
                  0x7fffffffffffffffffffffffffffff8000000000000007ffffffffffffff80000000000000000000000007ffffffffffffff80000001fffffffffe000000000000000007fffffffff8000003ffffc00000000000000000000000000000000fffffffffffffff00000003fffffff0000000000003fffffffffc00003fffffff00000000000003fffffe0001fffc00000000000000000000007fffffffff800007fffffc00000000007ffff801fffc0000007ffff8001ff800000000000000003fffffff00003fff800000007fff007fe00000ffc07c0000000000000000000000000000000000000000000000000
                  else
                  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffc003fffffffffffffc003fff00fffffffffc03f87ffffffffffffffffffffffffffffffffffffffffffc003fe07ffffffffff807ff81fffffff07e3fffffffffffffffffffffffffffffffe01fe0fffffc3f1fffffe1e7ffffffffffffffffffffffe07c7fffc79ffe6)))
            else
            (bif Nat.ble k 198 then
              (bif Nat.ble k 196 then
                0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe00000007fffffc0007ffffffffffffffffffffc0007ffff801ffffffffffffffe007fe0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff000000ffffc003fffffffffffffc003fff00fffffffffc03f87ffffffffffffffffffffc0000ffff007ffffffffffc003fe07ffff8001ff8000001fff807f0003fffffffffffffff800fffc07fffffffe01fe0ffc07c001ffe07e007fffffffffff807f87fffffe07c7f83c01f8e0
                else
                (bif Nat.ble k 197 then
                  0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff80000000007fffffffff800007fffffffffffffffffffffffffffffffe00000007fffffc0007fffffffff8000003ffffc00000000001fffffff8000fffe000000ffffffffffffffffffffffffffffff00000fffff003ffffffffffffffffffffff000000ffffc003fffffe0001fffc00000000ffffc01ffc00007ffffffffffffffffffffc0000ffff007ffffffffffc003fe07ffff8001ff8000001fff807f0003fffffff00003fff800000007fff007fe00000ffc07c000000000007fffff8007ff800007ff81fe0007f83c000000
                  else
                  0x7fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe0000000007ffffffc000007ffff800000007c00003c00007fff80001fff8000007000e0007fe00ffff03f000fc0000fc703803f1c0e00f30c0f30c0d23ff33cc3cc3eb4d3ff6f6f6000000fad68003d96161d529fbb8003aaa00f30c349ed8035067807e0000587006703800cf3fb0c05bfe798769fbd8003b40558582ad7f7002aa816182df602a30fc0000c380270033fc301bef30da7ec01b40ac15f8151860dec0a7e00007007001fe03f9869ec068582f82983c2))
              else
              (bif Nat.ble k 200 then
                (bif Nat.ble k 199 then
                  0x7ffffffe00007e00007e00007e00007fff007007007007fff00700700700001f9f9f9fffe060606003bbbffff987987987987fa69a69ffedededec00000007f5ad680007fd8585858016b5affbbb800002aaa801fe1861806dbfb6c000aa0fff03f000fc0000fc703803f1c0e000cf3ff30c02dfff33cc3cc3eb4d3ff6f6f6000000fad68003d961602ad7fbb800055500f30c0b7ed800a87fe67f86187d7927fdbed80000faea007e798769fbd8003b407fd7d0001f70000001f5d00760003aff0c301436ffdb000145406f3025fec004a0fe807800028a012007f861806dfdb000a879817ec0147d038002820
                  else
                  0x7fffffff86187f86187f86187f861800006d86d86d86dffffdb7db7db7db0000000000000a8a8a8a800007fff9879879879800596597ffedededec000000000a52940007ffd7d7d7d0000003fbbb80000000000000a28a280000492000000fffc3fc30ff0c300186c36ffdf6fb60000004515003ff33cc3cc014b2fff6f6f600000005294003fdf5f40001fbb800000000045140012400007fe67f86180286dffdbed800000515007e798097fbd80004a07fd7d0001f700000000a280090003fffaeba00003fdb000000007fba007ec00000fe8078000000000000028a280002480000022801200002804000000)
                else
                (bif Nat.ble k 201 then
                  0x7fffff8000000000000000000000007ff8000000000007ff8000000000007f800000007f80000000780007ff8000000000007e000001fe0000000000000007c000000007f800000007c00003c000000078000001f8000007000e000006000fff03f000fc0000fc703803f1c0e00f30c0f30c0d23ff33cc3cc3eb4d3ff6f6f6fffffffad6bfffd96161d529fbbbfffaaafff30c349edbff57e7807e00005870067038000000b0c0007e798769fbdbfffb5fd58580001f77f8007f6180076f81f0fc0000c3802700000c30006f30da7edffb5fac007bc0f86006de1fe00007007000060079869edfebd803b8780d9
                  else
                  0x7ffffffe00007e00007e00007e00007fff007007007007fff0070070070000000000007fe0606060000007fff987987987987fa69a69ffedededec07fffffff5ad687ffffd85858580000003fbbb87ff800001fffe186180000fb6c7f800ffff03f000fc0000fc703803f1c0e0000000f30c0003ff33cc3cc3eb4d3ff6f6f6fffffffad6bfffd961600001fbbbffc000fff30c001edbfc07ffe67f86187d7927fdbed8cf3ffaea5bfe798769fbdbfffb5fffd7d2ad7f77faaafff5d2df6fabfaff0c3000003fdb33f0001bef30007edfe01ffe95fbd5e000d81ebff86180007db1f803f9801edf83fd2fbae031b))))
          else
          (bif Nat.ble k 209 then
            (bif Nat.ble k 205 then
              (bif Nat.ble k 203 then
                0x7fffffff86187f86187f86187f86180000000000000007fffdb7db7db7db001f9f9f9f800000000003bbbffff9879879879800000001ffedededec07fffff80000007fffffd7d7d7d016b5affbbb87ff82aaa9fe000000006db00007f8aaffffc3fc30ff0c3000000003fdf6fb60cf3f000002dfff33cc3cc000003ff6f6f6ffffff00003ffffdf5f42ad7fbbbffc555ff00000b6003fcafffe67f8618000007fdbed8cf3f00005bfe798001fbdbffc01fffd7d2ad7f77faaafe0002d80fabffffaeba1436ffdb33f1455bffba25fedfe4bffe95fbd5e28ad93eb80000006d8001f8ab8001601f97802c3ae2b3b
                else
                (bif Nat.ble k 204 then
                  0x6d86d86d86d800000000000000001f9f9f9f800a8a8a8a83bbb80000000000000000596596000000000007fffff80a52947ff8000000000016b5ac000007ff82aaa9fe00a28a286db04927f8aaf0000000000000000186c36c00000000cf3f045152dc000000000014b2c0000000ffffff05297ffc0000002ad60003ffc555ff04514b6127fcaf80000000000286d8000000cf3f05155b800000960003ffc4bf800002ad6007faaafe0a2ad89fabc00000001436c00033f1455b800025801fe4bf001583d5e28ad93eb8028a286d8249f8ab8229613f9782ac7ae2b3b
                  else
                  0x7e00007e00000000000000000000007007000000000007007000000000001f8060606060600000003844479879800000000069a00001edec00000007e00006b4000070058580000002c14a53b80007002855518186000003124d800602548fc0000000000000e00000038000000330c0c0000523f00000000380003f000000fc0000e00038038000005529c003800aaac0c00014980301547e60618000744807ec3600cc30e8a05278600641e303cc321a7f4742a95e67b2aaffd142964d2be8c30000498936c0230492924c004a58160954fa157395e9249254be180003126c018252600298182a742b32e9253))
              else
              (bif Nat.ble k 207 then
                (bif Nat.ble k 206 then
                  0x7f86187f861861800061800061800006d8003123123127db7db6c06c06c0001f9818180a8025252503a2279879860060060016028a29eded81818007f8618140a5287927d7d747474016a52bbb3307db02aaa9fe280924906922124750aafff0c30c00c300000c311893edb0d800cc301124a293fc0300300029453fc0c0c0ff0c300a52bc93f5d1d02a95f333ed8555ff11248a424ba8affe60618000093127ec3600cc30124a5278600129e303cc095a7f4742a95e67b2aafe2492912d2bffebaa281434bed233a1455bfea8257c9f44bffa157395e28ad93eb8a02490691091d0ab8891425d178928b2e2b3b
                  else
                  0x28a28000000a02490a02490a024900006d869069069024800109109109001f9d1d1d000a8a8a8a83bbb82280008908908900594514120024242407fd75d00a52947ff8280090909016a528408887db02aaa9fe00a28a286db04927f8aaf0050050121404920186834810422120ce3a045152dc011044844814a280121212ffaeba05297ffc0824242a94088bed8555ff04514b6127fcaf80820a0249028690108848ce3a05155b82089094084bee84bf809092a94117b2aafe0a2ad89fabc01404921434810933a1455b811225025f44bf04950b95e28ad93eb8028a286d8249f8ab8229613f9782ac7ae2b3b)
                else
                (bif Nat.ble k 208 then
                  0x7e00007e0000000000000000000000700700000000000700700000000000000000000060600000000000079879800000000069a00001edec000001ffe00006b40003f0058580000000000003b8003f000000078186000000000d801e00018fc0000000000000e0000003800000000000c0000003f00000000380003f000000fc0000e00038038000000001c003800000c0c00000180300047e60618000744807ec3603fcf0e8a0f678600641e303cc321a7f4747fbde67b7ffffd147b64d7fe8c30000000036c06f0000364c000058160014fa3f73bfe001b015fe180000006c0780066000181802747b37e0617
                  else
                  0x7f86187f86186180006180006180000000000000000007db7db6c06c06c01f9ff8787800000000003be6679879860060060000000001eded818181fff86180000003f927d7d7474742d7ef7bbb333fdb2afffffe000000037b60001f52fffff0c30c00c3000000000003edb0d803fcf0000007b3fc0300300000003fc0c0c0ff0c3000003c93f5d1d07fbdf333ed8fffff00001ec003a9fffe60618000000007ec3603fcf00000f678600001e303cc001a7f4747fbde67b7fffe0007b00d7fffebaa285dbdbed27fa5d7fffea86f7c9f4dfffa3f73bfebaffb7ff80000037b0007d2ff8003c01d3f807837ebf7f)))
            else
            (bif Nat.ble k 212 then
              (bif Nat.ble k 210 then
                0x6d86db7b37b37b0000000000000001f9ffd7d7d0a8aafafafbbfff800000000000000165bcf3c0000000001fffd75d14af7bffff80000000002d7ef7800003fdb2afffffe28abaebb7ff25b7ffafff0000000000000000db79bd800000003fefa1575f7fc00000000003de780000000ffaeba0f7bfffc0000007fbc0003ed8fffff1575dfe36ffdff80000000000bb7b0000003fefa175fff800001bc0003ee8dff800007fbc007b7fffe2ebff9bfffc00000005dbd80007fa5d7ff80006f001f4dff003f03bfebaffb7ff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7f
                else
                (bif Nat.ble k 211 then
                  0x6180006180006180000000000000003123120004804806c06c06c0000000181878000025250050502260060060060000000028a010418181800001861800029408424807474740000295e003330036c02af807e0924051425804849502e1cc30c00000000000604824036c000003c000428a06030c00000001820830c00000c30000608424037400007801b003600f00f0428a18089281867800000000144807800003c00028a0c060000241800300121078000780180607806051460248613fa28a005d2c3c907a85d73f7a806c741d0d9ef03c633ccbaffb7ffa49014258242542e721430894331461264bf7f
                  else
                  0xa02490a024900000024901424901406906937b2582581091090002422421d1d7d54540a8aafae2e3bff70890890002142141453cc302424008889d75d51414af633ffb0909001414295ec60881136d22afe67f428abaebb7ff25b7ffafff1400124804920280da592c080904843eaa81575c7f850010a10a03d8605004444ebaa280f633fd88050507e304113690fccfa1575dfe36ffdff82202490140ba580241213eaa8175cff082141b02113aa0d9f014147e3022727e6742ebff9bfffc04920285d2c02427a85d73f04286c089d0d9e0a3c133ccbaffb7ff8a2aebb7f92dffaff8abbe37fbf8bfcffebf7f))
              else
              (bif Nat.ble k 214 then
                (bif Nat.ble k 213 then
                  0x6180006180006180000000000000000000000000000006c06c06c000000078787800000000000000666006006006000000000000000181818000018618000000000248074747400007bde003330036c07ff807e000000006d800001507e1cc30c00000000000000000036c00000fc00000000e030c00000000000030c00000c3000000002403740001f801b003603f00f0000038000283867800000000000007800003c0000000c060000001800300001078000780180607806000060008613fa28a00ff6c3c907a8fff3f7a80fc741d1f9ef03c633cdffffffff8000006d8000547e700070014730060265ffff
                  else
                  0x37b37b37b6d86d80000000000000007d7d7d54542fafaffe7e7fff70000000000000003cf3dc700000000001d75d5143defe73ffb00000000007bdec60000036d27ffe67f4baebfffffff6dffffffff0000000000000006dedb6c00000000feaa857ffcff80000000001bf8e00000000ebaa286fe73fd8000001fe300003693fccfa57ffffebffffff80000000001fed80000003eaa83ffcff000003f00003aa1f9f000007e3000727e6747ffffbffffc0000000ff6c00007a8fff3f0000fc001d1f9e003c033cdffffffffaebafffffb6ffffffabffebffff9ffdfffffff)
                else
                (bif Nat.ble k 215 then
                  0x2490142490142490140000005145002582582586d800024224224200049054545454002e2e2e7e007777021421421400054030c31c0088888801414514500318ce036d814141400606318c011102249066660550baebfe07ff86df1fe7f9e492480000a28a00496d80012400920aaa0057f00fc12428002a013380124400a0a28a004ce036c114018166009022482cc0a857f03f0be3f3e728005145001f8002802482aa003f00f8205403808282a01c1c1806066008450660507e07c38e7980a28a00fc000490700fc0380a80e014181c18303022309f81c71992ebafffffb6ffffffabffebffff9ffdfffffff
                  else
                  0x6d86d86d86d800000000000000000054545454007e7e7e7e007777000000000000000071c71c0000000000014514500739ce036d800000000006318c000000249066660551fffffe07ff8fff1fe7f9e000000000000000db6d80000000000aaa00fff00fc00000000003738000000000a28a00dce036c000000166000002482cc0a8fff03f1fe3f3e700000000007f8000000002aa00ff00f8000007800002a03c1c000006600005066051fe07c78e7980000000fc000000700fc0380000e000181c18003002309f81c71997fffffffffffffffffffffffffffffffffffff))))))))
  else 0)
private def tab5_idx (j : Nat) : Nat :=
  (bif Nat.ble j 191 then
  (bif Nat.ble j 63 then
    ((0x2c2b2a290128272625010124232221201f1e011d1c1b1a190118171615010114131201010111100f0e0d0c0b010a090807010106050401010103020101010100 >>> (j*8)) &&& 0xff)
    else
    (bif Nat.ble j 127 then
      ((0x101015501010101545301010152515001014f4e4d4c014b4a4948474645010101444342010141403f3e013d3c3b3a390138373635343332010131302f2e012d >>> ((j-64)*8)) &&& 0xff)
      else
      ((0x6f6e010101116d01010101696c6b6a69010f6867660b0165646362010a61605f01015e5d5c0101065b5a01010159580101010357010101015601010101000101 >>> ((j-128)*8)) &&& 0xff)))
  else
  (bif Nat.ble j 319 then
    (bif Nat.ble j 255 then
      ((0x92012891908f01018e8d8c0101248b8a010101868988878601018584831e018281807f011d7e7d7c19017b7a7978011877767501017473720101147170010101 >>> ((j-192)*8)) &&& 0xff)
      else
      ((0xb9b8b73e01b6b5b4b3013db2b1b03901afaeadac0138abaaa90101a5a8a7a6a5010101a4a3320101a2a1a001019f9e9d2e019c9b9a99012d9897962901959493 >>> ((j-256)*8)) &&& 0xff))
    else
    (bif Nat.ble j 383 then
      ((0x53010101d6d5010101d4d3500101d2d1d00101cfcecd4c01cccbcac9014bc8c7c64701c2c5c4c3c201010101c145010101c0bf010101bebd420101bcbbba0101 >>> ((j-320)*8)) &&& 0xff)
      else
      ((0x1010101015501010101d801010101d7 >>> ((j-384)*8)) &&& 0xff))))
def tab5 : GraphTable := ⟨1899,tab5_ver,tab5_ent,tab5_idx,bitsTableFn⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem rows5 : tab5.checkRows = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem masks5 : tab5.checkMasks = true := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem sound5 : tab5.Sound := ⟨rows5,masks5⟩
def cs5_3 : List (List Nat) := [[84,31,27],[85,49,28],[89,66,58],[100,69,40],[119,107,75],[122,110,76],[1774,1714,1552],[1771,1711,1551],[1762,817,543],[1762,1043,665],[1762,1287,665],[1762,1287,818],[1762,1287,1103],[1762,1539,1043],[1762,1702,544],[1762,1702,666],[1762,1702,1540],[1759,1288,666],[1759,1288,1105],[1759,1454,1034],[1759,1699,540],[1759,1699,665],[1759,1699,1539],[1750,818,545],[1750,1283,817],[1750,1283,1102],[1750,1527,1042],[1750,1690,546],[1750,1690,1528],[1747,605,540],[1747,1284,606],[1747,1284,1107],[1747,1528,1032],[1747,1687,539],[1747,1687,1527],[1738,1279,938],[1738,1279,1104],[1738,1332,1034],[1738,1678,545],[1738,1678,939],[1738,1678,1516],[1735,606,544],[1735,1031,939],[1735,1280,605],[1735,1280,939],[1735,1280,1106],[1735,1516,1031],[1735,1675,543],[1735,1675,938],[1735,1675,1515],[1726,1666,1504],[1723,1663,1503],[1703,1544,1125],[1702,1073,666],[1702,1491,1074],[1702,1540,1073],[1702,1540,1107],[1699,1488,1103],[1699,1539,1106],[1691,1532,1123],[1690,924,546],[1690,1485,1073],[1690,1485,1107],[1690,1528,1105],[1687,630,539],[1687,1482,1061],[1687,1482,1102],[1687,1527,1104],[1686,1525,1098],[1678,1479,1106],[1678,1516,1103],[1675,1061,938],[1675,1476,1060],[1675,1515,1061],[1675,1515,1102],[1674,1513,1096],[1656,1497,1356],[1648,532,269],[1648,532,476],[1648,640,363],[1648,779,514],[1648,1073,318],[1648,1073,608],[1648,1073,666],[1648,1288,532],[1648,1288,544],[1648,1288,640],[1648,1288,666],[1648,1288,1073],[1648,1288,1105],[1648,1454,951],[1648,1454,1034],[1648,1454,1073],[1648,1491,1074],[1648,1491,1348],[1648,1540,1073],[1648,1540,1107],[1647,1457,529],[1647,1457,939],[1647,1457,1043],[1647,1457,1064],[1647,1489,1065],[1646,1455,1035],[1640,533,271],[1640,780,516],[1640,924,546],[1640,924,818],[1640,1284,533],[1640,1284,546],[1640,1284,924],[1640,1284,943],[1640,1284,1074],[1640,1284,1107],[1640,1340,1073],[1640,1446,950],[1640,1446,1033],[1640,1485,1034],[1640,1485,1073],[1640,1485,1107],[1640,1485,1340],[1640,1528,1105],[1639,1449,938],[1639,1449,1042],[1639,1483,1043],[1639,1483,1064],[1632,1280,939],[1632,1479,1035],[1632,1479,1332],[1631,1477,1063],[1624,1473,1324],[1613,1494,1462],[1606,1489,1065],[1605,1287,665],[1605,1488,1033],[1605,1488,1454],[1598,1338,666],[1598,1338,1032],[1598,1483,1031],[1598,1483,1064],[1597,314,265],[1597,526,511],[1597,630,539],[1597,630,605],[1597,1283,526],[1597,1283,539],[1597,1283,630],[1597,1283,663],[1597,1283,1060],[1597,1283,1102],[1597,1340,660],[1597,1340,1035],[1597,1446,1061],[1597,1482,1034],[1597,1482,1061],[1597,1482,1102],[1597,1482,1446],[1597,1527,1104],[1591,1331,1033],[1590,1330,529],[1590,1330,665],[1590,1330,1031],[1590,1330,1064],[1590,1477,1063],[1589,315,269],[1589,528,466],[1589,528,514],[1589,915,885],[1589,1061,775],[1589,1061,810],[1589,1061,938],[1589,1279,528],[1589,1279,543],[1589,1279,915],[1589,1279,938],[1589,1279,1061],[1589,1279,1104],[1589,1332,659],[1589,1332,1034],[1589,1332,1061],[1589,1476,1060],[1589,1476,1438],[1589,1515,1061],[1589,1515,1102],[1581,1470,1430],[1577,1397,1292],[1576,1315,1291],[1573,495,246],[1573,495,445],[1573,577,318],[1573,817,543],[1573,996,317],[1573,996,363],[1573,996,665],[1573,1287,665],[1573,1287,818],[1573,1287,996],[1573,1288,997],[1573,1348,996],[1573,1392,269],[1573,1392,363],[1573,1392,997],[1573,1392,1288],[1573,1539,996],[1573,1539,1106],[1572,633,608],[1572,1064,1034],[1572,1287,633],[1572,1288,666],[1572,1310,539],[1572,1310,608],[1572,1310,633],[1572,1310,1034],[1572,1310,1102],[1572,1310,1287],[1572,1454,1034],[1572,1454,1064],[1572,1540,1107],[1569,496,248],[1569,818,545],[1569,850,780],[1569,1283,817],[1569,1340,997],[1569,1387,271],[1569,1387,545],[1569,1387,818],[1569,1387,996],[1569,1387,1106],[1569,1387,1284],[1569,1527,1104],[1568,252,242],[1568,329,314],[1568,605,540],[1568,1284,606],[1568,1305,511],[1568,1305,540],[1568,1305,605],[1568,1305,1009],[1568,1305,1103],[1568,1305,1283],[1568,1446,1008],[1568,1528,1105],[1565,918,810],[1565,1064,1034],[1565,1279,938],[1565,1280,918],[1565,1332,1034],[1565,1332,1064],[1565,1382,546],[1565,1382,810],[1565,1382,918],[1565,1382,1034],[1565,1382,1107],[1565,1382,1280],[1565,1515,1102],[1564,254,213],[1564,254,245],[1564,606,544],[1564,790,775],[1564,1009,776],[1564,1009,885],[1564,1009,939],[1564,1279,1008],[1564,1280,605],[1564,1280,939],[1564,1280,1009],[1564,1300,514],[1564,1300,885],[1564,1300,1008],[1564,1300,1279],[1564,1438,1009],[1564,1516,1009],[1564,1516,1103],[1561,1377,1276],[1560,1295,1275],[1540,1079,1049],[1539,1073,1043],[1516,1061,1031],[1515,1058,1028],[1491,1348,1021],[1490,1042,663],[1490,1346,664],[1490,1457,939],[1490,1457,1043],[1488,1454,951],[1488,1454,1034],[1485,1040,659],[1485,1073,1043],[1485,1340,660],[1485,1340,1015],[1485,1340,1035],[1485,1340,1073],[1484,315,269],[1484,606,544],[1484,779,514],[1484,817,543],[1484,818,605],[1484,1031,939],[1484,1043,665],[1484,1070,200],[1484,1070,269],[1484,1070,315],[1484,1070,514],[1484,1070,543],[1484,1070,544],[1484,1070,605],[1484,1070,779],[1484,1070,818],[1484,1070,1040],[1484,1338,544],[1484,1338,666],[1484,1338,1032],[1484,1338,1070],[1484,1338,1105],[1484,1449,543],[1484,1449,938],[1484,1449,1042],[1484,1449,1070],[1484,1449,1104],[1483,1064,1034],[1482,1040,951],[1482,1061,1031],[1482,1446,950],[1482,1446,994],[1482,1446,1033],[1482,1446,1061],[1479,1332,659],[1479,1332,1034],[1478,1032,943],[1478,1330,665],[1478,1330,1031],[1478,1441,942],[1476,1438,986],[1460,1050,678],[1459,924,546],[1459,1049,640],[1459,1049,666],[1457,929,545],[1457,1043,633],[1457,1043,665],[1457,1073,665],[1457,1073,1043],[1454,1064,1034],[1449,1042,663],[1449,1061,938],[1449,1070,543],[1448,1039,657],[1446,979,950],[1446,1070,950],[1422,780,516],[1422,824,533],[1422,824,546],[1422,924,217],[1422,924,546],[1422,924,818],[1422,1021,608],[1422,1021,640],[1422,1021,666],[1421,1020,617],[1421,1020,634],[1420,784,517],[1420,929,215],[1420,929,824],[1420,1017,609],[1392,800,530],[1392,982,363],[1392,997,361],[1392,997,634],[1392,1288,824],[1392,1288,982],[1392,1288,997],[1392,1310,997],[1387,254,213],[1387,315,269],[1387,605,529],[1387,818,529],[1387,818,545],[1387,818,605],[1387,979,269],[1387,979,315],[1387,979,329],[1387,979,529],[1387,979,605],[1387,979,818],[1387,996,363],[1387,996,633],[1387,996,665],[1387,1008,916],[1387,1064,1034],[1387,1284,546],[1387,1284,606],[1387,1284,979],[1387,1284,1107],[1387,1305,529],[1387,1305,605],[1387,1305,818],[1387,1305,979],[1387,1305,996],[1387,1305,1009],[1387,1305,1034],[1387,1305,1064],[1386,528,514],[1386,779,514],[1386,779,528],[1386,817,543],[1386,817,630],[1386,915,885],[1386,994,199],[1386,994,215],[1386,994,514],[1386,994,543],[1386,994,630],[1386,994,817],[1386,1061,938],[1384,921,893],[1382,918,810],[1382,1009,810],[1382,1009,918],[1382,1280,545],[1382,1280,605],[1382,1280,918],[1382,1280,1009],[1382,1280,1106],[1382,1300,1008],[1381,917,888],[1370,784,496],[1370,818,545],[1370,850,201],[1370,850,780],[1370,982,577],[1370,982,665],[1369,255,215],[1369,633,608],[1369,779,514],[1369,780,516],[1369,818,529],[1369,824,546],[1369,855,200],[1369,855,248],[1369,855,516],[1369,855,784],[1369,980,318],[1369,980,332],[1369,980,608],[1369,980,666],[1369,1064,1034],[1369,1269,514],[1369,1269,516],[1369,1269,529],[1369,1269,608],[1369,1269,779],[1369,1269,800],[1369,1269,818],[1369,1269,855],[1369,1269,938],[1369,1269,980],[1369,1269,1034],[1369,1269,1064],[1366,204,199],[1366,301,200],[1366,584,514],[1366,779,514],[1366,779,584],[1366,780,516],[1366,780,585],[1366,1266,514],[1366,1266,516],[1366,1266,585],[1366,1266,780],[1366,1266,885],[1366,1266,939],[1363,585,441],[1363,1263,584],[1363,1263,888],[1341,1041,955],[1340,979,660],[1340,1070,660],[1338,1032,943],[1338,1070,544],[1338,1073,666],[1332,1064,1034],[1330,627,540],[1330,1031,918],[1330,1031,939],[1330,1061,939],[1330,1061,1031],[1328,630,539],[1328,1028,915],[1328,1028,938],[1327,1027,936],[1312,639,361],[1310,633,608],[1310,996,608],[1310,996,633],[1310,1287,540],[1310,1287,633],[1310,1287,818],[1310,1287,996],[1310,1287,1103],[1308,638,357],[1307,315,269],[1307,532,269],[1307,532,315],[1307,606,544],[1307,640,363],[1307,924,606],[1307,1015,201],[1307,1015,269],[1307,1015,441],[1307,1015,544],[1307,1015,606],[1307,1015,924],[1307,1073,666],[1305,495,445],[1305,605,529],[1305,605,540],[1305,779,514],[1305,818,529],[1305,818,605],[1305,979,514],[1305,979,529],[1305,979,605],[1305,979,779],[1305,979,818],[1305,979,850],[1305,997,634],[1305,1009,885],[1305,1009,918],[1305,1009,939],[1305,1064,1034],[1305,1283,539],[1305,1283,817],[1305,1283,979],[1305,1283,1102],[1300,567,527],[1300,975,885],[1300,1008,888],[1300,1008,916],[1300,1279,602],[1300,1279,975],[1300,1279,1008],[1289,826,552],[1288,824,533],[1288,824,546],[1288,929,546],[1288,929,824],[1288,980,666],[1288,1021,640],[1288,1021,666],[1288,1073,666],[1287,818,529],[1287,818,545],[1287,982,665],[1287,996,633],[1287,996,665],[1287,1079,665],[1285,615,550],[1284,606,544],[1284,924,546],[1284,924,606],[1284,1015,544],[1284,1015,606],[1284,1015,924],[1283,630,539],[1283,817,543],[1283,817,630],[1283,994,543],[1283,994,630],[1283,994,817],[1282,815,541],[1280,605,529],[1280,605,540],[1280,975,939],[1280,1009,918],[1280,1009,939],[1280,1058,939],[1279,602,526],[1279,602,539],[1279,627,539],[1279,627,602],[1279,976,938],[1279,986,915],[1279,986,938],[1279,1061,938],[1278,601,537],[1270,532,269],[1270,802,468],[1270,802,533],[1270,802,546],[1270,1073,318],[1270,1073,666],[1269,495,445],[1269,779,514],[1269,800,476],[1269,800,530],[1269,818,529],[1269,855,516],[1269,980,608],[1269,997,634],[1269,1064,1034],[1267,591,246],[1267,591,532],[1267,924,546],[1266,560,495],[1266,585,511],[1266,585,529],[1266,585,540],[1266,780,516],[1266,780,585],[1266,850,516],[1266,850,585],[1266,850,780],[1263,556,511],[1263,584,514],[1263,584,527],[1250,575,255],[1250,575,315],[1250,980,332],[1250,980,666],[1249,495,254],[1249,529,468],[1249,577,318],[1249,790,775],[1249,979,217],[1249,979,329],[1249,979,440],[1249,979,468],[1249,979,529],[1249,979,850],[1249,996,633],[1249,1009,918],[1247,795,492],[1247,795,779],[1247,976,845],[1247,976,938],[1236,529,468],[1236,577,332],[1236,759,441],[1236,759,496],[1236,996,363],[1236,996,633],[1235,757,445],[1235,757,493],[1234,450,440],[1234,495,301],[1234,496,248],[1234,560,201],[1234,560,269],[1234,560,301],[1234,560,495],[1234,585,441],[1234,585,529],[1234,850,201],[1234,850,206],[1234,850,441],[1234,850,450],[1234,850,517],[1234,850,585],[1234,918,810],[1234,997,361],[1234,997,634],[1233,455,444],[1233,557,492],[1233,557,539],[1233,779,557],[1233,818,557],[1207,311,264],[1207,627,441],[1207,627,602],[1207,988,809],[1206,987,808],[1206,987,916],[1205,314,265],[1205,602,526],[1205,602,539],[1205,630,440],[1205,630,539],[1205,630,605],[1205,986,810],[1205,986,915],[1205,986,938],[1194,732,215],[1194,1179,361],[1194,1179,733],[1191,314,265],[1191,315,269],[1191,389,201],[1191,706,200],[1191,732,314],[1191,733,269],[1191,733,315],[1191,1176,265],[1191,1176,269],[1191,1176,314],[1191,1176,363],[1191,1176,665],[1191,1176,732],[1188,314,265],[1188,315,269],[1188,326,200],[1188,326,242],[1188,326,265],[1188,326,311],[1188,492,441],[1188,602,539],[1188,605,529],[1188,918,810],[1188,976,775],[1188,976,810],[1188,976,845],[1188,976,938],[1188,1064,1034],[1188,1173,265],[1188,1173,269],[1188,1173,315],[1188,1173,326],[1188,1173,529],[1188,1173,567],[1188,1173,605],[1188,1173,666],[1188,1173,810],[1188,1173,976],[1188,1173,1034],[1188,1173,1064],[1187,311,252],[1187,329,199],[1187,329,314],[1187,605,540],[1187,975,790],[1187,975,939],[1179,720,271],[1179,733,269],[1179,733,530],[1176,314,265],[1176,329,265],[1176,329,314],[1176,717,254],[1176,732,271],[1176,732,314],[1176,732,329],[1176,732,529],[1176,732,545],[1175,630,539],[1175,730,245],[1175,730,528],[1173,254,213],[1173,315,269],[1173,326,265],[1173,567,466],[1173,567,527],[1173,605,529],[1173,976,810],[1173,1008,916],[1173,1064,1034],[1172,528,514],[1172,566,468],[1172,566,526],[1172,566,539],[1172,1061,775],[1172,1061,938],[1166,706,200],[1166,706,248],[1166,720,215],[1166,720,410],[1166,720,545],[1166,733,269],[1165,332,317],[1165,709,247],[1165,718,255],[1165,718,546],[1164,707,246],[1163,300,245],[1162,299,243],[1162,557,492],[1162,557,539],[1162,845,776],[1161,301,200],[1161,301,242],[1161,556,441],[1161,556,450],[1161,556,540],[1161,584,514],[1154,408,216],[1154,718,255],[1154,718,315],[1154,718,546],[1154,718,605],[1153,252,242],[1153,329,199],[1153,329,215],[1153,329,264],[1153,388,329],[1153,410,217],[1153,410,329],[1153,633,608],[1153,706,254],[1153,717,199],[1153,717,254],[1153,717,514],[1153,717,706],[1153,732,215],[1153,732,329],[1153,732,529],[1153,1008,888],[1153,1008,916],[1152,285,213],[1152,285,253],[1151,284,215],[1151,284,252],[1151,529,468],[1151,845,790],[1151,1009,885],[1151,1009,918],[1147,255,215],[1147,410,255],[1147,633,608],[1147,692,200],[1147,692,389],[1147,692,516],[1147,732,215],[1147,732,271],[1147,732,529],[1146,204,199],[1146,301,200],[1146,301,242],[1146,301,265],[1146,389,201],[1146,389,301],[1146,395,206],[1146,395,388],[1146,584,514],[1146,584,527],[1146,706,200],[1146,706,204],[1146,706,248],[1146,706,301],[1146,706,516],[1146,706,584],[1146,733,269],[1146,733,301],[1146,733,530],[1146,1064,1034],[1145,276,200],[1145,276,204],[1145,276,265],[1145,492,441],[1145,492,450],[1145,585,441],[1145,585,511],[1145,585,529],[1145,918,810],[1079,1049,666],[1076,1046,660],[1076,1046,961],[1073,1043,665],[1070,315,269],[1070,779,514],[1070,818,605],[1070,1040,659],[1070,1040,951],[1067,1037,653],[1067,1037,950],[1061,1031,939],[1058,1028,938],[1021,640,363],[1019,638,357],[1019,929,215],[1019,929,315],[1019,929,605],[1019,929,824],[1015,606,544],[1015,924,217],[1015,924,468],[1015,924,606],[1015,924,818],[1009,918,810],[996,633,608],[994,630,440],[994,630,468],[994,630,605],[994,817,543],[994,817,630],[992,627,441],[992,627,602],[992,779,627],[992,818,627],[992,921,893],[986,915,885],[982,577,318],[981,575,315],[981,824,575],[981,855,200],[981,855,784],[980,332,317],[979,315,269],[979,329,199],[979,329,215],[979,329,314],[979,529,468],[979,605,529],[979,779,514],[979,818,529],[979,818,605],[979,850,201],[979,850,441],[979,850,780],[978,326,200],[978,326,311],[978,795,602],[978,795,779],[976,845,776],[975,790,775],[929,824,546],[929,824,606],[924,818,545],[924,818,605],[855,301,200],[855,784,517],[850,585,441],[850,780,516],[850,780,585],[837,769,503],[834,766,502],[818,585,529],[818,605,529],[818,630,605],[817,627,602],[802,533,271],[802,591,217],[800,560,476],[795,779,514],[780,557,492],[779,528,514],[779,584,514],[759,496,248],[759,560,201],[759,560,301],[759,585,441],[745,487,238],[733,315,269],[732,277,215],[732,284,215],[732,329,215],[732,329,314],[732,529,468],[732,605,529],[730,528,466],[730,528,514],[730,566,440],[720,410,217],[719,408,216],[718,255,215],[718,301,215],[718,301,255],[718,314,255],[718,557,468],[717,254,213],[717,254,245],[717,284,199],[717,567,466],[717,706,254],[717,706,284],[717,706,492],[706,276,200],[706,276,204],[706,301,200],[706,326,200],[706,492,441],[706,492,450],[706,557,441],[706,557,492],[696,484,432],[692,301,200],[692,389,201],[692,389,301],[692,395,206],[690,228,200],[690,228,204],[690,585,441],[685,382,196],[684,221,195],[630,605,540],[627,602,539],[591,532,269],[591,532,476],[585,529,468],[575,315,269],[566,526,511],[560,301,255],[560,495,246],[560,495,301],[560,495,445],[559,455,444],[557,492,441],[556,450,440],[532,315,269],[410,301,255],[395,388,276],[389,277,228],[329,314,265],[326,311,264],[301,255,215],[284,252,242],[277,228,200],[276,204,199]]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem all5_3 : tab5.allCliques 3 = cs5_3 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem enumeration5 : (List.range tab5.n).map tab5.get = enumerate perm5 perm5 := by decide +kernel
def tbl5 : Lists := ⟨cs5_3,[]⟩
def c5_0 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r5_0 : List Nat := List.map unfoldDeck [0x41003002015001000,0x5003002040001000,0x46045002044043006,0x5003002042007006,0x49003048042007047,0x1e01c01b01a01904a,0x1400c01b01300e04b,0x4e04d01c04c01f04b,0x1e01c01b02001f04b,0x3402c00a03102f008,0xc00b00a015013008,0xd00c00b01500e008,0xd00c00a01500e008,0xd00b00a01500e008,0xc00b00a01500e008,0x1400c00b01300e008,0x1400c00a01300e008,0x1400b00a01300e008,0xc00b00a01300e008,0x1400c00b013024008,0x1400c00b00e024008,0xd00c00b015009008,0x1201000a015009008,0xd00c00a015009008,0x1200b00a015009008,0xd00b00a015009008,0xc00b00a015009008,0x1400c00b013009008,0x1400c00a013009008,0x1400b00a013009008,0xc00b00a013009008,0x1400c00b00e009008,0xd00c00b00e009008,0x1400c00a00e009008,0xd00c00a00e009008,0x1400b00a00e009008,0xd00b00a00e009008,0xc00b00a00e009008,0x1400c00b024009008,0x5000b00a04f009008,0x500b00a04f009008,0x500b00a042009008,0x56055054053052051,0x1e01c05701a024019,0x5d05c05b05a059058,0xc00b00a015013009,0xd00c00b01500e009,0xd00c00a01500e009,0xd00b00a01500e009,0xc00b00a01500e009,0x1400c02301300e009,0x1400c00b01300e009,0x1402300b01300e009,0xc02300b01300e009,0x1400c00a01300e009,0x1400b00a01300e009,0xc00b00a01300e009,0x1400c023013024009,0x1400c00b013024009,0x1402300b013024009,0xc02300b013024009,0x1400c02300e024009,0x1400c00b00e024009,0x1402300b00e024009,0xc02300b00e024009,0x6106005505f05e052,0x1e065064020063062,0x7207a027071077025,0x2c02a02702f06802d,0x2800d02702e01502d,0x7207a027c2fc2e02d,0x6702302706602402d,0x2802302702e02402d,0x5dc33c3205ac31c30,0xc37c3606cc35c34069,0x6e06d06c06b06a069,0x3402c07003102f06f,0x2806007002605e06f,0x2806007002ec39c38,0x67c3c032c3bc3a030,0x3402c03302903c030,0x3402c03202903c030,0x3403303202903c030,0x2c03303202903c030,0x7203303207103c030,0x1403303201303c030,0x67c3c032066c3d035,0x3402c03302f03f035,0x3402c03202f03f035,0x3403303202f03f035,0x2c03303202f03f035,0x34c40074031c3fc3e,0x34c40074036c41073,0x2800d07402e015073,0x7a079078077076075,0x1400c02301300e024,0x1400c00b01300e024,0x1402300b01300e024,0xc02300b01300e024,0x1400c03701300e024,0x1403803701300e024,0x7e07907d07c07607b,0x1400c08001300e07f,0x1400c01b01300e07f,0xc00b00a01501300e,0x9910f10e096c43c42,0x3402c03303602903c,0x3402c03203602903c,0x3403303203602903c,0x2c03303203602903c,0x2803e03302e08103c,0x3402c03303102f03f,0x3402c03203102f03f,0x3403303203102f03f,0x2c03303203102f03f,0x128127098c45c44094,0x118117116c48c47c46,0x122121120c4bc4ac49]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_0 : expanded tab5 tbl5 c5_0 = r5_0 := by decide +kernel
def c5_1 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r5_1 : List Nat := List.map unfoldDeck [0x1e065064c54c53c52,0x1e065064c56c5519e,0x560550540f20f10f0,0xf50f40f30f20f10f0,0x560550540f80f70f6,0xf50f40f30f80f70f6,0x560550540f80f70f9,0x7e07907d0fc0fb0fa,0xff0fe0fd0fc0fb0fa,0x120100fd0e10e5100,0x7e07907d103101100,0x7e07907d102101100,0xff0fe0fd102101100,0x100380370ef0e10e0,0x100380370ef0e50e0,0x120100380e10e50e0,0x120100370e10e50e0,0x120380370e10e50e0,0x100380370e10e50e0,0x120100380e10ee0e0,0x120100380e50ee0e0,0x120100381071040e0,0x120100371071040e0,0x120380371071040e0,0x100380371071040e0,0x890380371071040e0,0x911061050ef0e40e0,0x1400c0370ef0e40e0,0x140380370ef0e40e0,0x100380370ef0e40e0,0x120100380e10e40e0,0x120100370e10e40e0,0x120380370e10e40e0,0x100380370e10e40e0,0x120100380e50e40e0,0x120100370e50e40e0,0x120380370e50e40e0,0x100380370e50e40e0,0x120100380ee0e40e0,0x120100381040e40e0,0x120100371040e40e0,0x120380371040e40e0,0x140380371040e40e0,0x100380371040e40e0,0x890380371040e40e0,0xf50380370f80e40e0,0x120100381091080e2,0x120100371091080e2,0x120380371091080e2,0x100380371091080e2,0x890380371091080e2,0x911061050ef10ac57,0x460450021a5c59c58,0x46045002c5cc5bc5a,0xc62c61c60c5fc5ec5d,0xc62c61c601f91f812e,0x100380370ef0e10e4,0x100380370ef0e50e4,0x120100380e10e50e4,0x120100370e10e50e4,0x120380370e10e50e4,0x100380370e10e50e4,0x120100380e10ee0e4,0x120100380e50ee0e4,0x1400c0230e70e60e4,0x1400c0370e70e60e4,0x140380370e70e60e4,0x8a0380370e70e60e4,0x1400c0230e70e610a,0x9910f10e10d10c10b,0x9910f10e112111110,0xc68c67c66c65c64c63,0xc68c67c66137201200,0x72033c6b131c6ac69,0xc6e02c070c6dc6c134,0x118117116115119113,0x118117116115114113,0x120100380e3107104,0x120100840e3107104,0x120100370e3107104,0x120380370e3107104,0x100380370e3107104,0x120100380e1109108,0x120100840e1109108,0x120100370e1109108,0x120380370e1109108,0x100380370e1109108,0xd00b00a0ed11a0ec,0x120100850ed0e50ec,0x1201000a0ed0e50ec,0x1200b00a0ed0e50ec,0xd00b00a0ed0e50ec,0x11c11b090c6f11a0ee,0x11c11b0900e10e50ee,0x120100380e10e50ee,0x1201000a0e10e50ee,0x1200b00a0e10e50ee,0x100380370ef0e10e5,0x120100380e11090e5,0x120100840e11090e5,0x1201000a0e11090e5,0x120100370e11090e5,0x120380370e11090e5,0x100380370e11090e5,0x12212112011f12311d,0x12212112011f11e11d,0x128127098126125124,0x12812709812b12a129]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_1 : expanded tab5 tbl5 c5_1 = r5_1 := by decide +kernel
def c5_2 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r5_2 : List Nat := List.map unfoldDeck [0x11c11b09021e21c218,0x5000b00a21d21c218,0x11c11b09022222121a,0x5000b00a22021f21a,0x1400c023ca6ca5ca4,0x9910f10e226224223,0x9910f10e225224223,0x1400c023234242223,0x3b038037229228227,0x5000b00a22021f22a,0x1400c08021922822b,0x1400c08022e22d22c,0x1400c08021b22d22c,0x11c11b09021e23022f,0x11c11b09021eca72a5,0x91106105219231228,0x1201101023323221c,0x9110610521b235234,0xd00b00a238250221,0xd00b00acaaca9ca8,0x128127098238237236,0x11811711623b23a239,0xcaccab13c249266251,0x13dcaecad257269254,0x12812709823823723c,0x12212112023f23e23d,0x911061052b7caf231,0x91106105241240231]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_2 : expanded tab5 tbl5 c5_2 = r5_2 := by decide +kernel
def c5_3 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r5_3 : List Nat := List.map unfoldDeck [0x9910f10e35e375346,0x9910f10e348347346,0x11c11b09034b34a349,0x9110610534e34f34c,0x9110610534e34d34c,0x11c11b090352351350,0x122121120cceccdccc,0x122121120ccf3d1b2c,0x12212112034f3d1b2c,0x128127098355354353,0x128127098cd2cd1cd0,0x12812709835537f35b,0x12812709834737f35b,0x118117116b2e3c9cd3,0x118117116b2e3c9356,0x11c11b09034b34a356,0x118117116cd6cd5cd4,0x91106105359358357,0x9910f10e35e375354,0x9910f10ecd9cd8cd7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_3 : expanded tab5 tbl5 c5_3 = r5_3 := by decide +kernel
def c5_4 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r5_4 : List Nat := List.map unfoldDeck [0xc791a21a1c781a019e,0xc7cc7b2700fb0fac7a,0x17117016f16e16d16c,0xae7273c7d0f20f10f0,0x273c7d1840f20f10f0,0x189167c7f1f9104c7e,0x182c811ab0e1c801a8,0x177176175174173172,0x17ac7b2700fc0fb0fa,0xc7b270ae80fc0fb0fa,0x17717a179178101100,0x17f16316217e17d17b,0x17c1631620e70e617b,0x17c1631620e612d17b,0x1b2c831861b0c820e0,0x18016917c0ee0e40e0,0x16516418110912c0e2,0x1651641811091080e2,0x16518216412c1080e2,0x16516418112c1080e2,0x18518416f0f81830f7,0x273c7dc85c840f20f1,0xc88c87c861f41f31f2,0x1801631620e310712d,0x1861631620e310712d,0x1801631620e310412d,0x18016316210710412d,0x18a18818710d10c10b,0x18918818713010c10b,0xc8bc8ac891fc1fb1fa,0xc8d16918bc8c109200,0x16b16918b0ef135134,0x16b18d18b12a135134,0x18c18518b183135134,0x18e18d18b12b12a135,0x1a71a6c8f1a51a4c8e,0x19219119014018f13e,0x189179193131130178,0x1801631620e3107104,0x16516418110912c108,0x1651641951940ed0ec,0x18916716a1311300ee,0x165164198194197196,0x1671811950ef0e10e5,0x1651641951940ed12c,0x18e18d19912b12a129,0x19d19c19b14119a13f,0x18918816a13113010c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_4 : expanded tab5 tbl5 c5_4 = r5_4 := by decide +kernel
def c5_5 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r5_5 : List Nat := List.map unfoldDeck [0xcb52701b1cb426f26e,0x165182164238237216,0x16518216423824c216,0x16518216423724c216,0x1851a619521d21c218,0x1a6195ae621d21c218,0x260186162225224223,0x186163162217224223,0x186163162217245223,0x186163162240245223,0x186163162224245223,0x186163162224262223,0x17f1681672a422f227,0x16518216424c230263,0x17f16816625cae422a,0x16816619822eae525d,0x1691661982412ad25d,0xae917c1a221922822b,0x17c1a217921922822b,0x17f16816725c2a422f,0x165182164238237264,0x16518216423824c230,0x186163162265240245,0x186163162217224245,0x16518216423823724c,0x1691661982332412ad,0x16518225f238237236,0x192191190249248251,0x192191190268267251,0x192191190249266251,0x192191190248266251,0x26018a199249252251,0x18a19925f257253254,0x19d19c19b26a269254,0x19d19c19b257269254,0x19d19c19b257255254,0x19d19c19b269255254,0x19d19c19b257269255,0x1ac273cb7272271cb6,0x19219119026826726b,0x19219119024926626b,0x19d19c19b26a26d26c,0x19d19c19b25726d26c,0x192191190249248266]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_5 : expanded tab5 tbl5 c5_5 = r5_5 := by decide +kernel
def c5_6 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r5_6 : List Nat := List.map unfoldDeck [0xcdbcda1b5b5736d3c7,0x169166198362361360,0x17f168167365364363,0x19d19c19b34a357353,0x19d19c19b35c35a353,0x19d19c19b34a35a353,0x19d19c19b35735a353,0x19d19c19b35c35235b,0x19d19c19b35c34f35b,0x19d19c19b35234f35b,0x1b9cddcdc3d2372b56,0x1b9cddcdc354372b56,0x19219119034835f35d,0x19219119035e35835d,0x19219119035e35635d,0x19219119035835635d,0x19d19c19b34a35735a,0x19219119034835f351,0x19219119034834e351,0x19219119035f34e351,0x19d19c19b35c35234f,0x19219119035e358356,0xcdbcda1b5b5736d347,0x19219119034835f34e]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_6 : expanded tab5 tbl5 c5_6 = r5_6 := by decide +kernel
def c5_7 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r5_7 : List Nat := List.map unfoldDeck [0xcbb2902bccba22d214,0x29c29b29a234242223,0x28928828626522f227,0x28828628a233241263,0x28b28628aae52a4263,0x2892882872adae422a,0x29f29e29d22127425d,0x2bd292cbd21521fcbc,0x2a22a129a2a0234242,0x28f28e28d24924822f,0x28f28e28c24924822f,0x28f28d28c24924822f,0x28e28d28c24924822f,0x28f28e28d24923122f,0x28f28e28c24923122f,0x28f28d28c24923122f,0x28e28d28c24923122f,0x28f28e28d24823122f,0x28f28e28c24823122f,0x28f28d28c24823122f,0x28e28d28c24823122f,0x2a328e28d24023122f,0x29328b286ae52a422f,0x28e28d2862312a422f,0x2a328e28d24023022f,0x2a328e28d23123022f,0x2892882872652adae4,0x2882872912412adae4,0x2aa2a92a82a72a62a5,0x2982972bb21e241230,0x2982972bb21e240230,0x2982972bb241240230,0x2a328e28d240231230,0x2ac29a2ab25c277234,0x28b28628a22eae52a4,0x29829728821e2412ad,0x29d2b22b12b0250221,0x2af29d2ae238250221,0x28f2b3294249248251,0x28f295294249248251,0x28f2b3294249266251,0x28f2b3294248266251,0x2962b4295257269254,0x29929829721e241254,0x29929829521e241254,0x29929729521e241254,0x29829729521e241254,0x2962b4295257255254,0x29628f295257255254,0x2962b4295269255254,0x29929829721e255254,0x29929829521e255254,0x29929729521e255254,0x29829729521e255254,0x299298297241255254,0x299298295241255254,0x299297295241255254,0x298297295241255254,0x2962b4295257269255,0x29929829721e241255,0x29929829521e241255,0x29929729521e241255,0x29829729521e241255,0x2ba2b92b82b72b62b5,0x28f28e28d249248231,0x28f28e28c249248231,0x28f28d28c249248231,0x28e28d28c249248231,0x2982972bb21e241240,0x28f2b3294249248266]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_7 : expanded tab5 tbl5 c5_7 = r5_7 := by decide +kernel
def c5_8 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r5_8 : List Nat := List.map unfoldDeck [0x29229a2ab35c34f386,0x28b28628a389388387,0x29329a2ab34e34d4a4,0x28928828738c38b38a,0x29f29d29134b34a349,0x29f29d29134a4ab349,0x29329229a35c34f34c,0x2932922ab35c34f34c,0x29329a2ab35c34f34c,0x29229a2ab35c34f34c,0x29329a2ab34e34f34c,0x29329a2ab34e34d34c,0x2892952943524d54d4,0x29729d2bb34a357353,0x29729d2bb34a35a353,0x2972922bb34a35a353,0x29729d2bb35735a353,0x29929829736237c384,0x29929829536237c384,0x29929729536237c384,0x29829729536237c384,0x29929829535237c384,0xce32bfce251751636b,0x2ba2b92b838e36c38d,0x2ba2b92b838e39f38d,0x2ba2b92b836c39f38d,0x39439339239139038f,0x28f28e28d385369364,0x28f28e28c385369364,0x28f28d28c385369364,0x28e28d28c385369364,0x29328b28c395369364,0x28f28d28c37036f35d,0x28f28d28c36e36d35d,0x28f28d28c37035835d,0x28f28d28c36e35835d,0x28f28d28c36f35835d,0x28f28d28c36d35835d,0x29f29d29134b35635d,0x29f29d29034b35635d,0x29f29129034b35635d,0x29d29129034b35635d,0x29f29d29039635635d,0x29729d2bb34a35735a,0xce52bece436751d51c,0x2a328e29a34835f351,0x2a328e29a34834e351,0x2a328e29a35f34e351,0x29f29d29134b34a356,0x29929829736d397371,0x29929829535c352371,0x29929829736d372371,0x299298297397372371,0x29929829535c372371,0x299298295352372371,0x29929829535c352378,0x29929829535c379378,0x299298295352379378,0x28f28d28c385358369,0x29928729139836237c,0x39e39d39c39b39a399,0x28e28d28c3a336e372,0x28e28d28c3a336d372,0x28e28d28c36e36d372,0x29929829736d397372,0x29928728c3983f0372,0x29929829535c352372,0x2ba2b92b838e36c39f,0x2aa2a92a83a23a1366,0x2aa2a92a83a23a0366,0x2aa2a92a83a13a0366,0x29929829535c352379,0x2a328e29a34835f34e,0x2a328e29034835f34e,0x28f28d28c37036f358,0x28f28d28c36e36d358,0x29628f28a4dc4db358,0x29928b28c36d3fb395,0x2aa2a92a83a23a13a0,0x28e28d28c3a336e36d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_8 : expanded tab5 tbl5 c5_8 = r5_8 := by decide +kernel
def c5_9 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r5_9 : List Nat := List.map unfoldDeck [0x3ba3c63c534835f346,0x3ba3c63c535f3c4346,0x3cb3ca3b83c93c83c7,0x3cd3cc3bc389388387,0x3be3cf3ce37d362360,0x3be3cf3ce362361360,0x3bf3c63d33d23d13d0,0x3d43cc3b9365364363,0x3d63ca3bd35535a3d5,0x3bb3cf3d738c38b38a,0x3da3ba3d935f351350,0x3da3ba3d835f351350,0x3da3d93d835f351350,0x3ba3d93d835f351350,0x3da3d93d8352351350,0x3db3c13c034e369368,0x3db3c13c034e364368,0x4133c13c034e364368,0x3d43cc3b9365364368,0x3db3c13c0369364368,0x3dc3c23c034a357353,0x3dc3c23c034a35a353,0x4113c23c034a35a353,0x3d63ca3bd35535a353,0x3dc3c23c035735a353,0x3da3be3de36237c384,0x3da3be3dd36237c384,0x3da3de3dd36237c384,0x3be3de3dd36237c384,0x3da3de3dd35237c384,0x3e33e23e13e43663df,0x3e33e23e13e43e03df,0x3e33e23e13663e03df,0x3e73e63e538e36c38d,0x3e73e63e538e39f38d,0x3e73e63e536c39f38d,0x3bb3ba3b935f34e364,0x3bb3ba3b835f34e364,0x3bb3b93b835f34e364,0x3ba3b93b835f34e364,0x3e33e83ea385369364,0x3e33e83b9385369364,0x3e33ea3b9385369364,0x3e83ea3b9385369364,0x3db3c13c034e369364,0x3bf3be3bd36234a35a,0x3bf3be3bc36234a35a,0x3bf3bd3bc36234a35a,0x3be3bd3bc36234a35a,0x3e73e93ea35935735a,0x3e73e93bd35935735a,0x3e73ea3bd35935735a,0x3e93ea3bd35935735a,0x3dc3c23c034a35735a,0x3c33c13e134835f351,0x3c33c13e134834e351,0x3c33c13e135f34e351,0x3e73e93ea359358357,0x3fececceb51e391cea,0x3e33e23e13e43663e0,0x3c33c23c13a336e371,0x3c33c23c03a336e371,0x3c33c13c03a336e371,0x3c23c13c03a336e371,0x3c33c23c13a336d371,0x3c33c23c03a336d371,0x3c33c13c03a336d371,0x3c23c13c03a336d371,0x3c33c23c136e36d371,0x3c33c23c036e36d371,0x3c33c13c036e36d371,0x3c23c13c036e36d371,0x3c33c23c13a3397371,0x3c33c23c03a3397371,0x3c33c13c03a3397371,0x3c23c13c03a3397371,0x3c33c23c136e397371,0x3c33c23c036e397371,0x3c33c13c036e397371,0x3c23c13c036e397371,0x3c33c23c136d397371,0x3c33c23c036d397371,0x3c33c13c036d397371,0x3c23c13c036d397371,0x3c33c23c13a3372371,0x3c33c23c03a3372371,0x3c33c13c03a3372371,0x3c23c13c03a3372371,0x3c33c23c136e372371,0x3c33c23c036e372371,0x3c33c13c036e372371,0x3c23c13c036e372371,0x3c33c23c136d372371,0x3c33c23c036d372371,0x3c33c13c036d372371,0x3c23c13c036d372371,0x3c33c23c1397372371,0x3c33c23c0397372371,0x3c33c13c0397372371,0x3c23c13c0397372371,0x3ef3ee3eb370377373,0x3ef3ee3eb37036f373,0x3ef3ee3eb37736f373,0x3ed3ec3eb376375373,0x3ed3ec3eb376374373,0x3f73ec3eb376374373,0x3ed3ec3eb375374373,0x3f33f23f13f43983a5,0x3f33f23f13f43f03a5,0x3f33f23f13983f03a5,0xcf2cf1cf0cefceeced,0x3f73f63f537b37a378,0x3f73f63f537b379378,0x3f73f63f537a379378,0x3e33e83ea385358369,0x3c33c23e537d36237c,0x3c33c23e537d34a37c,0x3c33c23e536234a37c,0x3f73f93f837b38137f,0x3f73f93f837b38037f,0x3f73f93f838138037f,0x4024013fc4034003fa,0x4024013fc4033ff3fa,0x4024013fc4003ff3fa,0x3fe3fd3fc3aa3fb3fa,0x3fe3fd3fc3aa3953fa,0x3fe3fd3fc3fb3953fa,0x3f33fd3fc3fb3953fa,0x3c33c23c13a336e372,0x3c33c23c03a336e372,0x3c33c13c03a336e372,0x3c23c13c03a336e372,0x3c33c23c13a336d372,0x3c33c23c03a336d372,0x3c33c13c03a336d372,0x3c23c13c03a336d372,0x3c33c23c136e36d372,0x3c33c23c036e36d372,0x3c33c13c036e36d372,0x3c23c13c036e36d372,0x3c33c23c13a3397372,0x3c33c23c03a3397372,0x3c33c13c03a3397372,0x3c23c13c03a3397372,0x3c33c23c136e397372,0x3c33c23c036e397372,0x3c33c13c036e397372,0x3c23c13c036e397372,0x3c33c23c136d397372,0x3c33c23c036d397372,0x3c33c13c036d397372,0x3c23c13c036d397372,0x3e73e63e538e36c39f,0x3db4043d83a23a1366,0x3db4043d83a23a0366,0x3db4043d83a13a0366,0x3dc4073dd40840636c,0x3dc4073dd40840536c,0x3dc4073dd40640536c,0x3dbcf7cf6cf5cf4cf3,0x3f73f63f537b37a379,0x3edcfacf939b518cf8,0x3f340d40c3f440b409,0x3f340d40c3f440a409,0x3f340d40c40b40a409,0xd00cffcfecfdcfccfb,0x3f340d40c3f440b40a,0x3dcd05d04d03d02d01,0x3c33c13e134835f34e,0x3c33c142634835f34e,0x3c33c23e537d36234a,0x3c33c242437d36234a,0xcecceb3f8d0651e391,0x3fe3fd3fc3aa3fb395,0x3f33f23f13f43983f0,0x3f33f23fc3f43983f0,0x3f73f93f837b381380,0x3f73f93eb37b381380,0x3ed3ec3eb376375374,0xcfacf93f1d0739b518,0xcf1cf03e1d08cefcee,0x3c33c23c13a336e397,0x3c33c23c03a336e397,0x3c33c13c03a336e397,0x3c23c13c03a336e397,0x3c33c23c13a336d397,0x3c33c23c03a336d397,0x3c33c13c03a336d397,0x3c23c13c03a336d397,0x3c33c23c136e36d397,0x3c33c23c036e36d397,0x3c33c13c036e36d397,0x3c23c13c036e36d397,0xcffcfe3e5d09cfdcfc,0x3db4043d83a23a13a0,0x3c33c23c13a336e36d,0x3c33c23c03a336e36d,0x3c33c13c03a336e36d,0x3c23c13c03a336e36d,0xcf7cf6d0bd0acf5cf4,0x3ef3ee3eb37037736f,0x3dc4073dd408406405,0xd05d04d0dd0cd03d02,0x4024013fc4034003ff]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_9 : expanded tab5 tbl5 c5_9 = r5_9 := by decide +kernel
def c5_14 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r5_14 : List Nat := List.map unfoldDeck [0xb74b73b7216e16d16c,0xb73b72ca016e16d16c,0xb74b73b720f80f70f6,0xb73b72ca00f80f70f6,0xca1b6bb6a174173172,0xb6bb6ab69174173172,0xca1b6bb6a102101100,0xb6bb6ab69102101100,0x1f71f61f51f41f31f2,0x1f71f61f51f91f812e,0x1ff1fe1fd1fc1fb1fa,0x1ff1fe1fd137201200,0x204203202115114113,0x20720620511f11e11d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_14 : expanded tab5 tbl5 c5_14 = r5_14 := by decide +kernel
def c5_15 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r5_15 : List Nat := List.map unfoldDeck [0xb98b97b03cc2cc1cc0,0xb97b03b02cc2cc1cc0,0xb98b97b0322021f21a,0xb97b03b0222021f21a,0x2fc301303226224223,0x2fc301303225224223,0x302301300229234223,0x302301300229242223,0x302301300234242223,0x30230130022422f227,0x3023013002a422f227,0xb05b04b8fcc5cc4cc3,0xb04b8fb8ecc5cc4cc3,0xb05b04b8f21b22d22c,0xb04b8fb8e21b22d22c,0x302301300229234242,0x3063053042332412ad,0x306305304238250221,0x306305304238232221,0x306305304250232221,0x2f92f82f723f2f52f4,0x2f92f82f623f2f52f4,0x2f92f72f623f2f52f4,0x2f82f72f623f2f52f4,0x2f92f82f7257253236,0x2f92f82f6257253236,0x2f92f72f6257253236,0x2f82f72f6257253236,0x3073062f8238237236,0x20420320223b23a239,0x2fe2fd2fc2ff2fa239,0x2fe2fd2fb2ff2fa239,0x2fe2fc2fb2ff2fa239,0x2fd2fc2fb2ff2fa239,0x204203202249248251,0x204203202249266251,0x204203202248266251,0x2fe2fd2fc225252251,0x2fe2fd2fb225252251,0x2fe2fc2fb225252251,0x2fd2fc2fb225252251,0x207206205257269254,0x207206205257255254,0x207206205269255254,0x3073062f823823723c,0x207206205257269255,0x20720620523f23e23d,0x204203202249248266,0x306305304233241237,0x306305304238250232]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_15 : expanded tab5 tbl5 c5_15 = r5_15 := by decide +kernel
def c5_16 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r5_16 : List Nat := List.map unfoldDeck [0x4a52fc2f834d4a4346,0x4a52fc30e34d4a4346,0x4b1b7f4a249f366386,0x4a52fc2f83883633c7,0x4a52fc30e3883633c7,0x4b1b7f4a23653a9387,0x4a1b7b4b439636c49e,0x2042034aab5738a49e,0x2044a14a037d362360,0x4a1b7b4b438c3a6360,0x2042034aa35e349360,0x4a94a84a74a638f4a4,0x4a94a84a734e364363,0x2fc2f84aa3d236138a,0x30b2f84aa3d236138a,0x2fc2f84aa3554ab349,0x30b2f84aa3554ab349,0x4a34a23034a638f34c,0x4a34a220539038f34c,0x4a34a230339038f34c,0x4a34a230334e369368,0x4a34a230334e364368,0x4a34a2205365364368,0x4a34a2205369364368,0x4a34a2303369364368,0x4ae4ad4acd20d1fd1e,0x4ae4ad4ac3624d54d8,0x4ae4ad4ac3524d54d8,0x4b14b02fb3663e03df,0x4a520620536534d35b,0x4b14b02fb3a9371b0a,0x4a520620549f388b56,0x4ae4ad4ac36234a361,0x4ae4ad4ac39a4af4ab,0x4a94a84a74df4db364,0x4a34a230334e369364,0x2044a14a037d36237c,0x3074a14a037d36237c,0x3074a14a037d34a37c,0x3074a14a036234a37c,0x2044a14a034b39a399,0x3074a14a034b39a399,0x2f94b54b4b0b36e3a6,0x2f94b54b440840636c,0x4a94a84a74df4db358,0x4a94a84a7d23d22d21,0x3074a14a037d36234a,0x3074a14a034b39a4af]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_16 : expanded tab5 tbl5 c5_16 = r5_16 := by decide +kernel
def c5_17 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r5_17 : List Nat := List.map unfoldDeck [0xcc74e04ddcc6228216,0x4d74dacc921721ccc8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_17 : expanded tab5 tbl5 c5_17 = r5_17 := by decide +kernel
def c5_18 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r5_18 : List Nat := List.map unfoldDeck [0xb283333383c43d0386,0xb2833333836138a49e,0x4e233ab293a23fb363,0x333338b2949f388363,0x4e333ab294083763d5,0x333338b293963c83d5,0x3343334cd37b34e34c,0x3343334cd36734e34c,0x3343334cd36736634c,0x3343334cd34e36634c,0x33533433335c34f34c,0x33533433235c34f34c,0x33533333235c34f34c,0x33433333235c34f34c,0x33533433334e34f34c,0x4d73324d63524d54d4,0x4cab2b4e54d338bb2a,0x3354e4b2d34f3d1b2c,0x4c84da4d93524d54d8,0x4c93383373f434a36b,0x4c933833734b34a36b,0x4c933833734b36c36b,0x4c933833734a36c36b,0x4ca4c94c835c4d336b,0x4ca4c933835c4d336b,0x4ca4c833835c4d336b,0x4c94c833835c4d336b,0x4ca4c933834a4d336b,0xb2833b4e43803c43df,0x4d24c833235c35235b,0x4d24c833235c37f35b,0x4d24c833234737f35b,0x4d24c833235c3523a4,0x4d24c833235c3a53a4,0x4d24c83323a63a53a4,0xb2833b4e53f036138d,0x3343334cd35f34e364,0x3343334cd34e369364,0x3394ce4cf3ab3aa35d,0x3394ce4cf35e37535d,0x3394ce4cf36e36d35d,0x3394ce4cf35e35835d,0x3394ce4cf3ab35835d,0x3394ce4cf36e35835d,0x3394ce4cf36d35835d,0x3334ce4cd3674cb35d,0x3334ce4cc3674cb35d,0x3334cd4cc3674cb35d,0x4ce4cd4cc3674cb35d,0x33933833734b35635d,0x33933833634b35635d,0x33933733634b35635d,0x33833733634b35635d,0x4c933833736234a35a,0x4c933833734a35735a,0x3343334cd35f34e351,0xb2f4e3336b2e3c9356,0x33833733634b34a356,0x4d24c833235c352371,0x4d24c833235c372371,0x4d24c8332352372371,0x4c933833734b34a373,0x4e2b314ccb303894cb,0x3334cd4cc36734e4cb,0x4c933833736234a37c,0x3343334cd36734e3fa,0x4d24c833235c352372,0x3343334cd36734e366,0x3394ce4cf3ab3aa3a9,0x3394ce4cf35e375354,0x4c933833734b34a36c,0x3394ce4cf36e36d358,0x4e14ce4e04df4db358,0x4de3394dd4dc4db358]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_18 : expanded tab5 tbl5 c5_18 = r5_18 := by decide +kernel
def c5_19 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r5_19 : List Nat := List.map unfoldDeck [0x5065055043c93c83c7,0x50950850735c4d349e,0x50c50b50a36734e4a4,0x50c50b50a34e34d4a4,0x50f50e50d3d23d13d0,0x51150850734a4ab349,0xd2552ad2439038f34c,0x4ff4fe4fd35f351350,0x4ff4fe4fc35f351350,0x4ff4fd4fc35f351350,0x4fe4fd4fc35f351350,0x4ff4fe4fd352351350,0x50b4fc51034e369368,0x50b4fc51034e364368,0x5094fc51034e364368,0x50b4fc510369364368,0x50f4fd5293524d54d8,0x51150950835c4d336b,0x51150950735c4d336b,0x51150850735c4d336b,0x50950850735c4d336b,0x51150850734a4d336b,0x51150850734a4ab36b,0x5145135123e43663df,0x5145135123e43e03df,0x5145135123663e03df,0x50b4fc51034e369364,0x50250150040340035d,0x50250150036e36d35d,0x50250150040335835d,0x50250150040035835d,0x50250150036e35835d,0x50250150036d35835d,0x50c50b50a3674cb35d,0x50c50b5153674cb35d,0x50c50a5153674cb35d,0x50b50a5153674cb35d,0x50c50b51549f4cb35d,0x50350250135935735a,0x50350250035935735a,0x50350150035935735a,0x50250150035935735a,0x51150650037435735a,0x51b51a519518517516,0x52152051f51e51d51c,0x4ff50d50a38135f351,0x502501500359358357,0x5145135123e43663e0,0x5035015003a336e371,0x5035015003a336d371,0x50350150036e36d371,0x4ff4fe4fc36e397371,0x4ff50d500381380371,0x4ff4fe4fd35c352371,0x4ff4fe4fc36e372371,0x4ff4fe4fc397372371,0x4ff4fe4fd35c372371,0x4ff4fe4fd352372371,0x50c50b50a36734e4cb,0x52250350837d36237c,0x52250350837d34a37c,0x52250350836234a37c,0xd2752bd2634b39a399,0x4ff4fe4fc36e397372,0x4ff4fe4fd35c352372,0x52552452340840636c,0x52552452340840536c,0x52552452340640536c,0x4ff4fe4fd35c352409,0x4ff4fe4fd35c40a409,0x4ff4fe4fd35240a409,0x4ff4fe4fd35c35240a,0x502501500403400358,0x50250150036e36d358,0x5285025044df4db358,0x52250350837d36234a,0x52250351537d36234a,0x4ff50650036e376374,0x5035015003a336e36d,0x525524523408406405]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_19 : expanded tab5 tbl5 c5_19 = r5_19 := by decide +kernel
def c5_26 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r5_26 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_26 : expanded tab5 tbl5 c5_26 = r5_26 := by decide +kernel
def c5_27 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r5_27 : List Nat := List.map unfoldDeck [0x55c57355a34835f346,0x55cbb057a3d2347346,0x5735725613ab4a4346,0x55cbb057a49f366386,0x573572561b0b3d0386,0x571bb355b3553543c7,0x56056355e3c83d5387,0x56055f55e3c83d5387,0x571bb355b39636c49e,0x56056355e4ab349360,0x56055f55e4ab349360,0x56355e56136534d4a4,0x56356256136534d4a4,0x56355e56138c3c43d0,0x56356256138c3c43d0,0x56656556434a35a3d5,0x566565564567516349,0x56c56b56a35f4d54d4,0x56c56b56a3524d54d4,0x56c56b56ad2ed2dd2c,0x55d56855b34a357353,0x55d56855b34a35a353,0x55d56e55b35535a353,0x55d56e55b35735a353,0x55d56855b35735a353,0x55d56855b56751636b,0x55d56e55b51751636b,0x55d56855b51751636b,0x56056f56e3963c8b0a,0x5716a1570354372b56,0x56056f56e3554ab3a4,0x5716a157036c39f38d,0x56c56b56a51d56934d,0x56c56b56a35f34e3c4,0x5665655644dc4db35a,0x55d56855b34a35735a,0x55c57355a36751d51c,0x55c56d55a36751d51c,0x55c57355a34835f351,0x55c56d55a34835f351,0x55c56d55a34834e351,0x55c56d55a35f34e351,0x57b69d57a3a23a1366,0x57b69d57ab5736d347,0x55c56d55a36751d569,0x566565564d31d30d2f,0x55c56d55a34835f34e,0x5665655644dc4db358]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_27 : expanded tab5 tbl5 c5_27 = r5_27 := by decide +kernel
def c5_28 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r5_28 : List Nat := List.map unfoldDeck [0x5a25a15a035f3c4346,0xd33d325adb0b36e387,0x5a55a45a335535a3d5,0x5a85a75a634e369368,0x5a85a75a635c364368,0x5a85a75a634e364368,0x5a85a75a6369364368,0x5acd35d3438c371b0a,0x5acd35d343a9371b0a,0x5a85a75a635c3523a4,0x5a85a75a635c4d33a4,0x5a85a75a63524d33a4,0x5a85a75a634e369364,0x5ab5aa5a937d36235d,0x5ab5aa5a93ab35835d,0x5ab5aa5a93ab4cb35d,0x5ab5aa5a93584cb35d,0x5ab5aa5a93ab3584cb,0x5a85a75a635c3524d3,0x5ab5aa5a937d36237c,0x5ab5aa5a937d34a37c,0x5ab5aa5a936234a37c,0xd33d325adb0b36e3a6,0x5ab5aa5a937d36234a]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_28 : expanded tab5 tbl5 c5_28 = r5_28 := by decide +kernel
def c5_35 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r5_35 : List Nat := List.map unfoldDeck [0x5c65c55c43ab3aa360,0x5c65c55c437d3a6360,0x5c95c85c736734e4a4,0x5cc5cb5ca3653a9368,0x72f72e72dd3a38bb2a,0x72f72e72d4d338bb2a,0x72f72e72dd3dd3cd3b,0x5c95c85c735237c384,0x5cf5ce5cd34a4d336b,0x5cf5ce5cd34a4ab36b,0x5cc5cb5ca3653a53a4,0x5cc5cb5ca3a63a53a4,0x5cc5cb5cad40d3fd3e,0x72b72a729b30389d41,0x72b72a729d44d43d42,0x5cf5ce5cd385358369,0x72b72a729b303894cb,0x5c95c85c736734e4cb,0x5c65c55c4d47d46d45,0x5c65c55c43ab3aa3a9]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_35 : expanded tab5 tbl5 c5_35 = r5_35 := by decide +kernel
def c5_40 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r5_40 : List Nat := List.map unfoldDeck [0xb6bb6ab69b68b67b66,0xb6bb6ab69b6eb6db6c,0xb74b73b72b71b70b6f,0xb74b73b72b77b76b75,0xb05b04b7bb7ab79b78,0x5e15e05df5de5dd5dc,0x1f71f61f55e45e35e2,0x5e83013035e75e65e5,0x1ff1fe1fd5eb5ea5e9,0x3073065ef5ee5ed5ec,0x2f92f82f75f25f15f0,0x2fd2fc2fb5f55f45f3,0x2042032025f85f95f6,0x2fe2fd2fb5f85f75f6,0x5ff5fe5fd5fc5fb5fa,0xb7fb03b02b7eb7db7c,0x207206205602603600,0x2f92f72f6602601600]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_40 : expanded tab5 tbl5 c5_40 = r5_40 := by decide +kernel
def c5_41 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r5_41 : List Nat := List.map unfoldDeck [0xb04b8fb8eb8bb8db8c,0xb04b8fb8eb89b91b90,0xb05b04b7bb8db93b92,0xb05b04b7bb9161e630,0xb98b97b03b96b95b88,0xb05b04b03b89b94b88,0xb04b03b02b8bb9bb8a,0xb98b97b03b9ab99b8a,0xb7fb03b0263362fb99,0xb7fb03b02b9db9cb95,0x204203202613611610,0x204203202612611610,0x204203202616615614,0x207206205619618617,0x20720620561c61b61a,0x20720620561c61b61d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_41 : expanded tab5 tbl5 c5_41 = r5_41 := by decide +kernel
def c5_42 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r5_42 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_42 : expanded tab5 tbl5 c5_42 = r5_42 := by decide +kernel
def c5_43 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r5_43 : List Nat := List.map unfoldDeck [0x4d74da4d0ba4ba3ba2,0x4d74e04dd63162e630,0x4d74da4e063161e630,0x4da4e04dd63362f632,0x4d74da4dd63361f632,0x4d74da4d0b99b94b88,0x4d74da4d062061f61e,0x3334cd623613622621,0x3334cd623612622621,0x4d14e04ddb8bb9bb91,0x4d14e04ddba7ba6ba5,0x626338337613625624,0x62633833761c625624,0x334333629628627610,0x62c4c933862b62a61a,0x62c4c933862b62a61d,0x33433362962862761d,0x4d14e04dd62f62e62d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_43 : expanded tab5 tbl5 c5_43 = r5_43 := by decide +kernel
def c5_44 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r5_44 : List Nat := List.map unfoldDeck [0xd494e04ddd486b66ec,0x4d7d4b4da6f06bbd4a]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_44 : expanded tab5 tbl5 c5_44 = r5_44 := by decide +kernel
def c5_45 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r5_45 : List Nat := List.map unfoldDeck [0xd4f678515d4e72671e,0x50c50b653652651650,0x50f50e50d669bc36e1,0x50e50550464764a646,0x506505504bc265e646,0x50f50e50564964e648,0x658657508656655654,0x509d5167971f720d50,0x4fe4fc51064b673659,0x4fe4fc51064b64a659,0x4fe4fc51067364a659,0x52250350167364f659,0x52250350167364e659,0x52250350164f64e659,0x4ff4fe4fd64b64a642,0x4ff4fe4fc64b64a642,0x4ff4fd4fc64b64a642,0x4fe4fd4fc64b64a642,0x5284fd65b64d65a642,0x5284fd65b64d643642,0x5284fd50264d643642,0x4ff4fe4fd64b643642,0x4ff4fe4fc64b643642,0x4ff4fd4fc64b643642,0x4fe4fd4fc64b643642,0x4ff4fe4fd64a643642,0x4ff4fe4fc64a643642,0x4ff4fd4fc64a643642,0x4fe4fd4fc64a643642,0x5284fd65b65a643642,0x65d50252964565c64c,0x65d50252964564464c,0x4fd50252964564464c,0x65d50252965c64464c,0x50f50e50d649669bc3,0x50e50d50a64a669bc3,0x50350250164564464e,0x50350250064564464e,0x50350150064564464e,0x50250150064564464e,0x50350250164564f64e,0x50350250064564f64e,0x50350150064564f64e,0x50250150064564f64e,0x52250350167364f64e,0x50350250164464f64e,0x50350250064464f64e,0x50350150064464f64e,0x50250150064464f64e,0x511506505bc265e64e,0x50350150564f65e64e,0x66166050865f656655,0x50b668667666662652,0x50b665664663662652,0x4fe50e4fc64b64a669,0x5065055046e0bc265e,0x66c50850766b66a656,0x4ff4fe4fd64b64a643,0x4ff4fe4fc64b64a643,0x4ff4fd4fc64b64a643,0x4fe4fd4fc64b64a643,0x5284fd65b64d65a643,0x52552452366f66e66d,0x514513512672671670,0x50350250164564464f,0x50350250064564464f,0x50350150064564464f,0x50250150064564464f,0x4fe4fc51064b67364a,0x65d50252964565c644]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_45 : expanded tab5 tbl5 c5_45 = r5_45 := by decide +kernel
def c5_49 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r5_49 : List Nat := List.map unfoldDeck [0xb4bbaaba9b9dba5ba8,0xb4bbaaba9ba7b95bab,0xb4bb49b48ba7ba6b92,0xbaebadb48bacba4b92,0xbaebadb48bafb8dba2,0xb4bb4ab48b9dba3ba2,0xb4bb4abb0ba561f632,0xb4bb4abb0b95bb1b8a,0xbb3b49b48b89bb2b8d,0xbb3b49b4863162eba4,0x56f56e638612611610,0x56f56e63863b63a639,0x63f57357263e63d63c,0x63f57357261361b61a,0x63f57357261c61b61a,0x56f56e63861261161d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_49 : expanded tab5 tbl5 c5_49 = r5_49 := by decide +kernel
def c5_50 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r5_50 : List Nat := List.map unfoldDeck [0xbaebadb487217206f4,0xbadb49b487217206f4,0xbaebadb48d56d55d54,0xbadb49b48d56d55d54,0x6aa6a96a86ab64e648,0x6aa6a96a865e64e648,0x56855e6a86ad6ab654,0x56855e6a86a46ab654,0x6aa6a96a86ac656654,0x6aa6a96a86ac655654,0x6aa6a96a8656655654,0xb4bbaab4a6f9726725,0xb4bbaaba96f9726725,0xb4bbaab4ad59d58d57,0xb4bbaaba9d59d58d57,0x56369d69c64d67b69a,0x56369d69b64d67b69a,0x56369c69b64d67b69a,0x69d69c69b64d67b69a,0x6af56356d6636ae69a,0x56369d69c6a069f69e,0x56369d69b6a069f69e,0x56369c69b6a069f69e,0x69d69c69b6a069f69e,0x56f56e63864d65a642,0x56f56e63864d643642,0x56f56e63865a643642,0x63f57357264565c64c,0x63f57357264564464c,0x63f57357265c64464c,0x6a36a26a16a467a64c,0x6a36a255e6a467a64c,0x6a36a155e6a467a64c,0x6a26a155e6a467a64c,0x63f5735726856816a5,0x6a36a26a16a76a66a5,0x6a36a255e6a76a66a5,0x6a36a155e6a76a66a5,0x6a26a155e6a76a66a5,0x6aa6a96a86ac656655,0x6af6b26b1663662652,0x6af6b26b16636b0652,0x6af6b26b16626b0652,0x6af6b26b164764a669,0x56f56e63864d65a643,0x6af56356d6636ae6b3,0x56f56e6386a0680684,0x6af6b26b16636626b0,0x6af6b26b164764a6ae,0x63f57357264565c644]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_50 : expanded tab5 tbl5 c5_50 = r5_50 := by decide +kernel
def c5_51 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r5_51 : List Nat := List.map unfoldDeck [0x7b97ec7df6bd6bb6d8,0x7ecbc47df6bd6bb6d8,0x6df6de6ed6636ae6ec,0x6df6de6ed66367c6ec,0x6df6de6ed6ae67c6ec,0xd5b6fb6fad5a6b76f8,0x5a45a15a06e0bc2650,0x5a25a15a064a669650,0x5a55a45a166bbc36e1,0x6df6de6ed67c659646,0x5a55a45a365e64e648,0x6e56ef6dc6a46ab654,0x6ef6dd6dc6f06ab654,0x6ef6dd6dc673676654,0x6ef6dd6dc6f0676654,0x6ef6dd6dc6ab676654,0x6ef6dd6dc6ab6ee654,0x7bc7f1bc76d96b66b5,0x7bc7f17ad6d96b66b5,0x6df6de6ed6636ae6f1,0x6df6ed6e26636ae69a,0x6df6de6ed66367c659,0x6e46e36e264d67b642,0x5a85a75a66f265a642,0x5a85a75a664d65a642,0x5a85a75a664d643642,0x5a85a75a665a643642,0x5ab5aa5a968968864c,0x5ab5aa5a964565c64c,0x5ab5aa5a964564464c,0x5ab5aa5a965c64464c,0x6e56e46e364567a64c,0x5a55a45a366b65e64e,0x5a25a15a064764a669,0x6df6de6ed6636ae67c,0x6ef6dd6dc649673676,0x6ef6dd6dc6f06ab676,0x6f76f6d5d6f56bcd5c,0x5a85a75a664d65a643,0x5ab5aa5a96896886f3,0x5ab5aa5a964565c6f3,0x5a85a75a66f2687686,0x5a85a75a664d687686,0x5ab5aa5a964565c644]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_51 : expanded tab5 tbl5 c5_51 = r5_51 := by decide +kernel
def c5_56 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r5_56 : List Nat := List.map unfoldDeck [0x5c95c85c77236526f4,0x7227177167217206f4,0x5c95c85c764b6bb6d8,0x7227177166bd6bb6d8,0x7227177167217206e1,0x72471b71a6ac6b6648,0x5c65c55c46ad6ab654,0x5c65c55c46a46ab654,0x719718825656655654,0x719718825d62d61d60,0x7197187276e0726725,0x7197187276f9726725,0x7197187276d96b66b5,0x71d71c7286476b06bb,0x5cf5ce5cd6d964f6b6,0x5cc5cb5ca6636ae69a,0x5c95c85c764b64e659,0x847d64d6364d65a642,0xd66d6584664565c64c,0x72b72a7296856816a5,0x820717716d69d68d67,0x820717716663662652,0x5cf5ce5cd6f972c656,0x5cc5cb5ca6636ae6b3,0x72f72e72d6a0680684,0x5c95c85c764bd6a66d,0x5cf5ce5cd672d6b64f,0x5cf5ce5cd67364a64f]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_56 : expanded tab5 tbl5 c5_56 = r5_56 := by decide +kernel
def c5_60 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r5_60 : List Nat := List.map unfoldDeck [0xbd7bd6bd5bd4bd3bd2,0xbd7bd6bd5bdabd9bd8,0xbe0bdfbdebddbdcbdb,0xbe0bdfbdebe3be2be1,0xb4bb4abb0be6be5be4,0x6c0754753752751750,0x75a759758757756755,0x56369d69c75d75c75b,0x7627616b876075f75e,0x6af56d766765764763,0x76a5686a8769768767,0x63f57357276e76c76b,0x6a36a26a176d76c76b,0x6a26a155e77177076f,0x777776775774773772,0xbb3b49b48be9be8be7,0x69d69c69b77a779778,0x56f56e63877a77977b]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_60 : expanded tab5 tbl5 c5_60 = r5_60 := by decide +kernel
def c5_61 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r5_61 : List Nat := List.map unfoldDeck [0xbe0bdfbde7b77b57e8,0xbdfd70bde7b77b57e8,0xbe0bdfbde7a67a57a4,0xbdfd70bde7a67a57a4,0xbd7bd6d717f07ab7aa,0xbd7bd6bd57f07ab7aa,0xbd7bd6d717b27b17b0,0xbd7bd6bd57b27b17b0,0x6c075475378e78d78c,0x6c075475379179078f,0x7627616b8794793792,0x7627616b8797796795,0x63f57357279a799798,0x56f56e63879d79c79b]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_61 : expanded tab5 tbl5 c5_61 = r5_61 := by decide +kernel
def c5_62 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r5_62 : List Nat := List.map unfoldDeck [0xbc56f6d7482e82d82c,0x6f67b8d7482e82d82c,0x7a97a87a77a67a57a4,0xd77d766fb838837d75,0xd797f16ffd787ef7ed,0x6edd7b7f57e2d7a7f2,0x7d55a3d7d7947c0d7c,0x7af7ae7ad7ac7ab7aa,0xd766fb7ae839838837,0xd766fbbc6839838837,0x7af7b47b37b27b17b0,0x6f6d74d7fd7e82e82d,0x7b97b87a77b77b67b5,0xd815a27c5d807ca78c,0xd84d83d8279179078f,0x7bd7bc5a27a27bb7ba,0x6ef6dd6dc7c27c179e,0x7bd6dd6dc7c27c179e,0x7bd6dd6dc7c27c079e,0x7bd6dd6dc7c17c079e,0x7bc6dd6dc7bf7be79e,0xd87d86d85797796795,0x6e85a27c57a37c47c3,0x6e86e77c57c77c47c3,0x7c67b97c57b67c47c3,0x6df6de7cb79f7ca7c8,0x6df6de6ed79f7c97c8,0x6df6de7cb79f7c97c8,0x6df6de7cb7ca7c97c8,0x7fdd896ef7fcd887bb,0x5a56dd6dc7ce7cd7be,0x7bc6dd6dc7cc7bf7be,0x6fd7ecd8b7eb7ead8a,0x6e77d07c57cf7c77c4,0x7d46e36ea7d67d27d1,0x7d57d46ea7d37d27d1,0x5ab5aa5a97d97d87d7,0x7d57ad7db7da7d37ac,0x6df6de7df7de7dd7dc,0x6df6de7cb79f7ca7c9,0x7bd6dd6dc7c27c17c0,0x6df6de5a07e17de7e0,0x7d55a36e97da7d37a2,0x6df6de7df79f7de7dd,0x5a37cb7df7a37e37e2,0x6e76e47d07cf7e47c7,0x7d56ea6e97da7d37d2,0x5a85a75a67e77e67e5]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_62 : expanded tab5 tbl5 c5_62 = r5_62 := by decide +kernel
def c5_65 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r5_65 : List Nat := List.map unfoldDeck [0x82b82a8297b77b57e8,0x8288278267b77b57e8,0x82b82a82982e82d82c,0x82882782682e82d82c,0x86d8bb8bad9dd9c7ed,0x86d8bb8bada0d9fd9e,0x82b82a8297b77b582f,0x71d71c8307e37e27aa,0x8358348338367ab7aa,0x8358348337f07ab7aa,0x8328318307f07ab7aa,0x835834833839838837,0x832831830839838837,0x898897862da3da2da1,0x8988978627ebda5da4,0xda8da7da678e78d78c,0xda8da7da6dabdaada9,0x71c71b71a7a37e37ba,0x71c71b71a7a37e27ba,0x71d71c71b7e37e27ba,0x71d71c71a7e37e27ba,0x71d71b71a7e37e27ba,0x71c71b71a7e37e27ba,0x71d71c71b7e37a27ba,0x71d71c71b7e27a27ba,0x7197188257cc7bf7ba,0x71971871a7cc7bf7ba,0x71971b71a7cc7bf7ba,0x83b71b71a7cc7bf7ba,0x5cf5ce5cd7a37bb7ba,0x71971871a7a37bb7ba,0x71971b71a7a37bb7ba,0x71c71b71a7a37bb7ba,0x71d71c71b7e37bb7ba,0x71d71c71a7e37bb7ba,0x71d71b71a7e37bb7ba,0x71c71b71a7e37bb7ba,0x71d71c71b7e27bb7ba,0x71d71c71a7e27bb7ba,0x71d71b71a7e27bb7ba,0x71c71b71a7e27bb7ba,0x71d71c71b7a27bb7ba,0x71d71c71b7c07bb7ba,0x71d71c71a7c07bb7ba,0x71971b71a7c07bb7ba,0x71d71b71a7c07bb7ba,0x71c71b71a7c07bb7ba,0x83a71b71a7c07bb7ba,0x82871b71a7b77bb7ba,0xdaedaddac794793792,0xdaedaddacdb1db0daf,0xdb48808bddb3db27c3,0x8c488adb77dadb6db5,0x71d71c71b7ca7c97c8,0x71d71c71a7ca7c97c8,0x71d71b71a7ca7c97c8,0x71c71b71a7ca7c97c8,0x83a71b71a7ca7c97c8,0x71c71b71a7a37e37bb,0x71c71b71a7a37e27bb,0x71d71c71b7e37e27bb,0x71d71c71a7e37e27bb,0x71d71b71a7e37e27bb,0x71c71b71a7e37e27bb,0x71d71c71b7e37a27bb,0x71d71c71b7e27a27bb,0x71d71c71b7c17c07bb,0x71d71c71a7c17c07bb,0x71d71b71a7c17c07bb,0x71c71b71a7c17c07bb,0x83a71b71a7c17c07bb,0x5c65c55c480283c7fe,0x5c65c55c47d67d27d1,0x72b72a72983d799798,0x72b72a72979a799798,0x5cf5ce5cd7a383edb8,0x7197188257cc7bf83e,0x8207177168407dd7dc,0x71d71c83f7e37dd7dc,0x71d71c7167e37dd7dc,0x71d7177167e37dd7dc,0x8207177167e37dd7dc,0x71d71c71b7e27ca7c9,0x71d71c71a7e27ca7c9,0x71d71b71a7e27ca7c9,0x71c71b71a7e27ca7c9,0x71d71c8417e27ca7c9,0x71d71c71b7c27c17c0,0x71d71c71a7c27c17c0,0x71d71b71a7c27c17c0,0x71c71b71a7c27c17c0,0x71d71c8417c27c17c0,0x5c95c85c7db98407a2,0x5c95c85c77e37e27a2,0x71d71c71b7e37e27a2,0x71d71c7167e37e27a2,0x71d7177167e37e27a2,0x71d71c71b7e37e27ca,0x71d71c71a7e37e27ca,0x71d71b71a7e37e27ca,0x71c71b71a7e37e27ca,0x71d71c7167e37e27ca,0x71d71c8417e37e27ca,0x71c71b71a7a37e37e2,0x5cc5cb5ca7cf7e47c7,0x72f72e72d79d79c79b,0x5cc5cb5ca7ff842803,0x72f72e72d79d79c843]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_65 : expanded tab5 tbl5 c5_65 = r5_65 := by decide +kernel
def c5_68 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r5_68 : List Nat := List.map unfoldDeck [0x898897862896895860,0x865863862894861860,0x89a863862875867866,0x865863862899867866,0x89d86389c89486189b,0x71971886a87487389e,0x8a18a086b89f86889e,0x86d86b86a86986889e,0x86d86b86a86f86e8a2,0x86d86b8a386f87286e,0x8aa8a982a8a88a78a4,0x82b82a8298a68a58a4,0x718820717875874870,0x718820716875874870,0x718717716875874870,0x820717716875874870,0x718717716875873870,0x719718825874873870,0x719718717874873870,0x719825717874873870,0x718825717874873870,0x719718716874873870,0x719717716874873870,0x718717716874873870,0x719718825874872870,0x719718717874872870,0x719825717874872870,0x718825717874872870,0x719718825873872870,0x719718717873872870,0x719825717873872870,0x718825717873872870,0x718820717875871870,0x71d71c716875871870,0x718820716875871870,0x71d717716875871870,0x718717716875871870,0x820717716875871870,0x719718717874871870,0x718820717874871870,0x719718716874871870,0x718820716874871870,0x719717716874871870,0x718717716874871870,0x820717716874871870,0x719718717873871870,0x719718716873871870,0x719717716873871870,0x718717716873871870,0x719718717872871870,0x7227177168ab871870,0x8657177168ab871870,0x865717716894871870,0x8b18b08af8ae8ad8ac,0xdc5dc48b5dc3dc28b2,0x8b78b68b58b48b38b2,0x8b1dc9dc88aedc7dc6,0x88b88071688d87d871,0x718820717875874871,0x718820716875874871,0x718717716875874871,0x820717716875874871,0x718717716875873871,0x719718717874873871,0x719718716874873871,0x719717716874873871,0x718717716874873871,0x719718717874872871,0x719718717873872871,0x86d8bb8ba8698b98b8,0x8838a98bd882dcbdca,0x88b8808bd88d87d8bc,0x8838a98bd8868a78bc,0x88087f87e8c087d87c,0x88382087e88287587c,0x8c48c987edcddcc87c,0x8bf82587e8be87287c,0x88382587e88287287c,0x8c48c987e8c38c6884,0x8838208c28828758c1,0x88bdcf8c2888dce8c1,0x88bdcf8c288ddd1dd0,0x8bfdd38898bedd2887,0x88b88a88087d890887,0x88b88a88987d890887,0x88b88088987d890887,0x88a88088987d890887,0x8bfdd3889dd5dd488c,0x88b88a88088589388c,0x88b88a88988589388c,0x88b88088988589388c,0x88a88088988589388c,0x8c488a8898938c388c,0x71988a88989387388c,0x719718825874873872,0x719718717874873872,0x719825717874873872,0x718825717874873872,0x71971871a874873872,0x71971b71a874873872,0x8c98348c88c78c68c5,0x718717716875874873,0x7197187278748ca873,0x71971886a8748ca873,0x8358348338c78cc8cb,0x88389288a8828938cd,0x5c65c55c4dd78dcdd6,0x88b88a88088d87d890,0x88b88a88988d87d890,0x88b88088988d87d890,0x88a88088988d87d890,0x88b88a880888885893,0x88b88a889888885893,0x88b880889888885893,0x88a880889888885893,0x5cc5cb5cadd98d2dd8,0x72b72a729ddcddbdda,0x72f72e72dddfddeddd]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_68 : expanded tab5 tbl5 c5_68 = r5_68 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done5 := [r5_0,r5_1,r5_2,r5_3,r5_4,r5_5,r5_6,r5_7,r5_8,r5_9,r5_14,r5_15,r5_16,r5_17,r5_18,r5_19,r5_26,r5_27,r5_28,r5_35,r5_40,r5_41,r5_42,r5_43,r5_44,r5_45,r5_49,r5_50,r5_51,r5_56,r5_60,r5_61,r5_62,r5_65,r5_68].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front5 : census tab5 tbl5 choices = done5 := by
  have eq : choices = [c5_0,c5_1,c5_2,c5_3,c5_4,c5_5,c5_6,c5_7,c5_8,c5_9,c5_14,c5_15,c5_16,c5_17,c5_18,c5_19,c5_26,c5_27,c5_28,c5_35,c5_40,c5_41,c5_42,c5_43,c5_44,c5_45,c5_49,c5_50,c5_51,c5_56,c5_60,c5_61,c5_62,c5_65,c5_68] := by rfl
  unfold census done5
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j5_0,j5_1,j5_2,j5_3,j5_4,j5_5,j5_6,j5_7,j5_8,j5_9,j5_14,j5_15,j5_16,j5_17,j5_18,j5_19,j5_26,j5_27,j5_28,j5_35,j5_40,j5_41,j5_42,j5_43,j5_44,j5_45,j5_49,j5_50,j5_51,j5_56,j5_60,j5_61,j5_62,j5_65,j5_68]
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
def verified := (q2 ++ rectangles.map Prod.fst) ++ templates2
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
def combined : List Nat := done5 ++ done0 ++ done1 ++ done2 ++ done3
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
inductive VerTree where
  | leaf : List Nat → VerTree
  | node : VerTree → VerTree → VerTree
def VerTree.elems : VerTree → List Nat
  | .leaf xs => xs
  | .node l r => l.elems ++ r.elems
def VerTree.get : VerTree → Nat → Nat → List Nat
  | .leaf xs, _, _ => xs
  | .node l _, 0, _ => l.elems
  | .node l r, n+1, i => bif Nat.blt i (1 <<< n) then l.get n i else r.get n (i - (1 <<< n))
def buildT : Nat → List Nat → VerTree × List Nat
  | 0, x :: xs => (.leaf [x], xs)
  | 0, [] => (.leaf [], [])
  | n+1, xs =>
    let p := buildT n xs
    let q := buildT n p.2
    (.node p.1 q.1, q.2)
theorem mem_buildT (n : Nat) (xs : List Nat) :
    (∀ m ∈ (buildT n xs).1.elems, m ∈ xs) ∧ (∀ m ∈ (buildT n xs).2, m ∈ xs) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [buildT, VerTree.elems]
    | cons x xs =>
      constructor
      · intro m hm; simp only [buildT, VerTree.elems, List.mem_singleton] at hm; simp [hm]
      · intro m hm; simp only [buildT] at hm; exact List.mem_cons_of_mem x hm
  | succ n ih =>
    have h1 := ih xs
    have h2 := ih (buildT n xs).2
    refine ⟨?_, fun m hm => h1.2 m (h2.2 m hm)⟩
    intro m hm
    simp only [buildT, VerTree.elems, List.mem_append] at hm
    exact hm.elim (h1.1 m) (fun h => h1.2 m (h2.1 m h))
theorem mem_verGet (t : VerTree) (n i m : Nat) (h : m ∈ t.get n i) : m ∈ t.elems := by
  induction n generalizing t i with
  | zero =>
    cases t with
    | leaf xs => exact h
    | node l r => simp only [VerTree.elems, List.mem_append]; exact Or.inl h
  | succ n ih =>
    cases t with
    | leaf xs => exact h
    | node l r =>
      simp only [VerTree.get] at h
      simp only [VerTree.elems, List.mem_append]
      cases hb : Nat.blt i (1 <<< n)
      · rw [hb] at h; exact Or.inr (ih r (i - (1 <<< n)) h)
      · rw [hb] at h; exact Or.inl (ih l i h)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
def order : List Nat := [741,740,743,742,744,745,0,747,746,762,18,761,760,759,758,17,16,15,14,13,12,757,11,756,10,755,754,9,8,7,6,5,753,4,752,3,751,750,2,749,748,1,763,764,765,22,781,780,779,778,777,776,775,774,21,20,19,773,772,771,770,769,768,767,766,782,783,394,787,786,395,785,784,396,397,788,789,398,399,400,25,24,23,792,791,790,401,28,27,26,793,402,403,794,795,799,798,797,796,30,29,800,802,801,31,404,804,34,33,32,803,805,37,36,35,405,406,407,408,409,807,806,809,808,810,812,811,38,815,814,813,63,823,62,61,60,59,58,57,56,55,54,822,821,820,53,52,819,51,50,49,48,47,46,45,818,44,43,42,41,40,817,816,39,66,65,64,825,824,410,411,412,413,414,72,831,830,71,70,69,829,828,827,68,67,826,832,833,834,415,416,417,418,836,835,838,837,75,74,73,840,839,78,77,76,843,842,80,79,841,419,845,844,82,81,87,847,846,86,85,84,83,849,848,850,851,893,892,895,894,442,897,896,443,898,899,900,902,901,903,444,904,905,906,445,446,907,908,447,448,909,910,449,911,480,1034,1035,1037,1036,1038,481,483,482,1039,484,486,485,487,488,1040,489,1041,490,491,420,421,852,423,422,424,425,853,427,426,854,857,856,855,428,858,862,861,860,859,863,429,430,867,866,865,864,869,868,431,432,872,871,870,873,433,874,875,876,877,878,879,880,881,882,883,884,885,450,914,913,912,452,451,453,919,918,917,916,915,454,920,88,89,455,457,456,458,921,922,924,923,925,459,460,929,928,927,926,90,91,933,932,931,930,934,461,936,935,938,937,939,492,1042,1043,1044,495,494,493,1047,1046,1045,497,496,498,1050,1049,1048,1051,499,1053,1052,1054,1055,500,501,462,940,92,93,463,464,941,465,942,956,955,954,953,952,951,950,949,948,947,946,945,95,466,944,94,943,468,467,957,99,98,97,96,958,469,959,961,960,964,100,963,962,979,978,977,976,975,974,101,973,972,971,970,969,968,967,966,965,984,983,982,981,980,985,989,988,987,986,990,991,1056,1057,102,1058,1059,103,106,105,104,1062,1061,1060,107,1066,1065,1064,1063,504,503,1068,1067,502,505,1069,507,506,1070,1073,1072,509,508,1071,1081,1080,1079,1078,1077,1076,110,1075,109,108,1074,1082,510,1085,1084,1083,1086,112,1090,111,1089,1088,1087,1093,1092,1091,511,1094,1095,117,116,115,114,113,1096,1097,512,1099,1098,1100,1102,1101,1104,1103,118,119,513,1105,120,1106,1107,1108,121,1109,1110,1111,1112,1113,124,123,122,1115,1114,1118,1117,126,125,1116,1121,1120,128,127,1119,131,130,129,1123,1122,1126,1125,1124,1129,1128,1127,1135,1134,1133,1132,134,1131,133,132,1130,1141,1140,1139,1138,137,1137,136,135,1136,1144,1143,1142,1145,514,1146,1186,1185,1184,1183,1182,1181,1180,1179,1178,1177,1176,1175,1174,1173,1172,1171,1170,1169,1168,1167,1166,1165,1164,1163,1162,1161,1160,1159,1158,1157,1156,1155,1154,1153,1152,1151,1150,1149,1148,1147,1192,1191,1190,1189,1188,138,1187,1195,1194,1193,515,1198,1197,1196,1199,1202,1201,1200,1205,1204,1203,1211,1210,1209,1208,1207,1206,139,1235,1234,1233,1232,1231,1230,1229,1228,1227,1226,1225,1224,1223,1222,1221,1220,1219,1218,1217,1216,1215,1214,1213,1212,1236,1239,1238,1237,1242,1241,1240,516,1243,517,1246,1245,1244,518,1247,519,1248,140,1249,141,520,1250,1251,142,1252,143,1253,521,522,1265,1264,1263,1262,1261,1260,1259,1258,1257,1256,1255,1254,523,1266,1270,1269,1268,1267,524,1271,1272,525,1273,435,434,437,436,439,438,441,440,886,887,888,889,890,891,471,470,473,472,996,995,994,993,992,998,997,475,474,477,476,999,1000,1003,1002,1001,1007,1006,1005,1004,1012,1011,1010,1009,1008,1017,1016,1015,1014,1013,1024,1023,1022,1021,1020,1019,1018,1027,1026,1025,1028,1029,1030,1031,1032,1033,144,1274,526,145,1275,527,529,528,146,531,530,1276,1277,147,1278,148,1279,1281,149,1280,1284,1283,151,150,1282,532,534,533,152,535,153,536,1285,1286,537,1287,154,1290,1289,1288,155,1291,156,157,538,539,1292,1293,478,479,158,159,540,160,541,161,1299,1298,1297,1296,544,543,1295,1294,542,1300,162,163,1301,1307,1306,1305,1304,547,546,1303,1302,545,548,166,165,164,169,168,167,549,171,170,175,174,1314,173,172,1313,1312,1311,1310,553,552,1309,1308,551,550,177,176,178,179,554,1317,1316,1315,1318,180,555,181,1319,1320,1321,182,183,1322,1325,1324,1323,1326,1327,1328,184,1329,185,556,559,558,1331,1330,557,1335,1334,1333,1332,186,189,188,187,1338,1337,1336,1339,561,560,1340,1348,1347,1346,1345,1344,1343,192,1342,191,190,1341,1351,1350,563,562,1349,1352,1353,1354,564,1355,198,197,196,195,194,1359,193,1358,1357,1356,1360,1363,1362,1361,565,199,1364,566,1366,1365,1369,1368,1367,1370,1372,1371,200,1374,1373,201,1375,567,202,569,568,571,570,572,203,1376,573,204,1377,205,1378,206,1379,1380,1381,575,574,576,1384,1383,208,207,1382,1386,209,1385,577,210,578,211,1387,1388,579,1389,212,1390,213,1393,1392,1391,214,215,1394,580,1395,581,1396,582,1397,1398,585,584,583,587,586,1401,1400,1399,1402,588,1405,1404,1403,1406,1407,589,1409,1408,590,591,592,1410,1411,1412,594,593,595,1413,1415,1414,597,596,598,599,600,1416,601,1417,602,603,216,217,218,219,220,1418,1419,1420,1421,1422,1423,1424,1426,1425,1427,221,1429,1428,222,223,224,225,227,226,229,228,230,231,1431,1430,1432,1433,1434,1435,232,234,233,236,235,237,1436,1438,1437,238,239,1440,1439,1441,1442,1444,1443,1445,604,605,606,1452,607,250,608,251,1453,609,256,255,254,253,252,1454,1469,1468,1467,1466,1465,1464,257,1463,1462,1461,1460,1459,1458,1457,1456,1455,1472,1471,258,1470,611,610,1485,1484,1483,1482,1481,1480,1479,1478,259,1477,1476,1475,1474,612,1473,1486,1488,1487,1489,613,1490,1495,1494,1493,1492,1491,1496,1497,1501,1500,1499,1498,1502,1503,240,241,243,242,245,244,246,247,248,249,1446,1447,1448,1450,1449,1451,615,614,617,616,1505,1504,1510,1509,1508,1507,1506,619,618,621,620,1515,1514,1513,1512,1511,1519,1518,1517,1516,1522,1521,1520,1529,1528,1527,1526,1525,1524,1523,1534,1533,1532,1531,1530,1535,1538,1537,1536,1539,1540,1541,1542,1543,1544,1545,623,622,1548,1547,1546,624,260,625,261,1549,626,627,1554,1553,1552,1551,1550,629,628,1555,630,1556,262,1560,1559,1558,1557,1564,1563,1562,1561,263,631,632,1565,1567,1566,633,1568,1570,1569,1572,1571,1573,1575,1574,1577,1576,1578,1579,1581,1580,634,635,1583,1582,1584,1585,1586,1587,1588,636,637,1589,638,639,1590,1591,1592,640,641,1593,264,265,266,267,268,1594,1595,1596,1597,1598,1599,1601,1600,1602,1603,269,1604,1605,643,642,645,644,647,646,649,648,1606,1607,1608,1609,1610,1611,651,650,1612,652,653,654,655,1613,657,656,1614,658,1615,659,660,1616,1621,1620,1619,1618,1617,661,1624,1623,1622,1628,1627,1626,1625,662,1630,1629,663,1631,1633,1632,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1647,1646,1649,1648,664,665,1650,270,1653,1652,1651,1655,1654,666,667,668,669,1666,291,1665,290,289,288,1664,1663,1662,287,286,1661,1660,285,284,1659,283,282,281,1658,280,279,278,277,276,275,274,273,272,1657,1656,271,670,671,672,673,294,293,292,1668,1667,1671,304,303,302,301,300,299,298,297,296,295,1670,1669,1672,1673,1675,1674,674,1676,1679,1678,306,305,1677,1681,309,308,307,1680,1683,312,311,310,1682,675,1685,1684,314,313,1687,318,317,316,315,1686,319,1688,1689,1690,1691,1693,1692,1695,1694,1696,320,1698,1697,1699,1700,1702,1701,1728,1727,1726,1725,335,1724,1723,1722,1721,334,333,332,1720,1719,1718,1717,1716,1715,1714,1713,1712,331,1711,330,1710,1709,329,1708,328,1707,327,1706,1705,326,325,324,323,322,1704,1703,321,1729,676,1730,677,1735,1734,1733,1732,1731,342,341,340,339,338,337,336,1736,678,1737,679,1741,1740,680,1739,1738,681,1742,682,683,684,345,344,343,1743,685,348,347,346,1746,1745,1744,1750,1749,1748,1747,350,349,1751,351,1753,1752,1754,1755,686,1756,354,353,352,1757,357,356,355,687,688,689,690,691,1758,692,1760,1759,693,694,695,696,697,698,699,700,1761,1762,701,702,358,359,360,361,703,362,363,704,364,365,705,706,707,708,709,366,367,1765,1764,1763,1766,1767,370,369,368,373,1768,372,371,374,375,1769,1770,1771,1772,714,710,711,712,713,716,715,718,717,719,1773,1774,1775,1776,720,722,721,724,723,1777,1780,1779,1778,1781,725,1783,1784,726,727,378,377,376,381,380,379,1782,382,383,384,385,386,387,728,388,389,390,391,729,392,393,730,731,732,733,1785,735,734,1786,736,737,738,1787,739]
def checkOrder (c v o : List Nat) : Bool :=
  let t := (buildT 11 v).1
  c == o.flatMap (t.get 11)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
theorem compare : checkOrder combined verified order = true := by decide +kernel
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
theorem match_entries {m : Nat} (hm : m ∈ combined) : m ∈ verified := by
  have eq : combined = order.flatMap ((buildT 11 verified).1.get 11) := by
    have h := compare; unfold checkOrder at h; exact beq_iff_eq.mp h
  rw [eq] at hm
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hm
  exact (mem_buildT 11 verified).1 m (mem_verGet _ 11 i m hi)
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Affine
abbrev Point := Fin 7
abbrev Arc := Point × Point × Point × Point
structure Bare where
  key : Nat × Nat × Nat × Nat
  ties : List Arc
def atDigit (i x : Nat) := x / 21^i % 21
def leftAxis (s : Bare) (i : Point) (j : Fin s.key.2.1) :=
  let k := s.key.2.1
  if j.val < k/2 then atDigit ((k/2)*i.val+j.val) s.key.2.2.2
  else if j.val+1 = k ∧ 7 ≤ i.val+s.key.1 then 11 else 10
def rightAxis (s : Bare) (i : Point) (j : Fin s.key.2.1) :=
  let k := s.key.2.1
  if k/2 ≤ j.val ∧ j.val+1 < k then
    atDigit ((k/2)*(i.val+6)+j.val) s.key.2.2.2
  else 10
def base : Nat := 65536
structure Sig where
  pos : Nat
  neg : Nat
  lim : Nat
def Sig.plus (x y : Sig) : Sig := ⟨x.pos+y.pos,x.neg+y.neg,x.lim+y.lim⟩
def Sig.flip (x : Sig) : Sig := ⟨x.neg,x.pos,x.lim⟩
def Sig.scale (x : Sig) (d : Nat) : Sig := ⟨d*x.pos,d*x.neg,d*x.lim⟩
def Sig.diff (x y : Sig) := x.plus y.flip
def Sig.empty : Sig := ⟨0,0,0⟩
def Sig.check (x : Sig) := (x.pos == x.neg) && decide (x.lim < base)
def slot (a b : Bool) (i : Point) : Fin 28 :=
  ⟨(if a then 14 else 0)+(if b then 7 else 0)+i.val,by cases a <;> cases b <;> simp <;> omega⟩
def atom (a b : Bool) (i : Point) : Sig := ⟨base^(slot a b i).val,0,1⟩
def tie (a : Bool) (e : Arc) :=
  ((atom a false e.1).plus (atom a true e.2.1)).diff
    ((atom a false e.2.2.1).plus (atom a true e.2.2.2))
def ties (a : Bool) : List Arc → Nat → Sig
  | [],_ => Sig.empty
  | e::es,m =>
    let tail := ties a es (m >>> 8)
    if m % 256 = 0 then tail else
      let u := (tie a e).scale (m % 256 / 2)
      (if m % 2 = 0 then u else u.flip).plus tail
abbrev Axis := Bool × Point × Point × Nat
def basis (b : Axis) : Sig :=
  ((atom b.1 (!b.1) b.2.1).diff (atom b.1 (!b.1) b.2.2.1)).scale b.2.2.2
def term (x : Sig) (d : Nat) : Sig :=
  if d = 10 then Sig.empty else if 10 < d then x.scale (d-10) else x.flip.scale (10-d)
variable {n : Nat}
def combination (B : List Axis) (T : Fin n → Nat) : List (Fin n) → Sig
  | [] => Sig.empty
  | j::js => (term (basis (B.getD j.val (false,0,0,0))) (T j)).plus (combination B T js)
structure Cert where
  denom : Nat
  axes : List Axis
  weights : Nat
def target (s : Bare) (a : Bool) (i : Point) : Fin s.key.2.1 → Nat :=
  if a then leftAxis s i else rightAxis s i
def residual (s : Bare) (c : Cert) (a : Bool) (i : Point) : Sig :=
  let lhs := ((atom a (!a) i).diff (atom a (!a) 0)).scale c.denom
  let rhs := combination c.axes (target s a i) (List.finRange _)
  let w := c.weights >>> (96 * (i.val + if a then 0 else 7))
  (lhs.diff rhs).diff (ties a s.ties w)
def valid (s : Bare) (c : Cert) : Bool :=
  decide (0 < c.denom) &&
  (List.finRange 7).all fun i => (residual s c true i).check && (residual s c false i).check
def checked : List Bare → List Cert → Bool
  | [],_ => true
  | _::_,[] => false
  | s::ss,c::cs => valid s c && checked ss cs
def All (L : List Bare) := ∀ s ∈ L, ∃ c, valid s c = true
theorem list_sound {L : List Bare} (C : List Cert) (h : checked L C = true) :
    All L := by
  induction L generalizing C with
  | nil => simp [All]
  | cons t ts ih =>
    cases C with
    | nil => contradiction
    | cons c cs =>
      rw [checked,Bool.and_eq_true] at h
      intro s hs
      rcases List.mem_cons.mp hs with rfl | mem
      · exact ⟨c,h.1⟩
      exact ih cs h.2 s mem
theorem join {L R : List Bare} (l : All L) (r : All R) : All (L ++ R) :=
  fun s h => (List.mem_append.mp h).elim (l s) (r s)
end J.Cut.Ordered.Two.Affine
namespace J.Cut.Ordered.Two.Affine.Packets
private def wDFn (j : Nat) : Nat :=
  (bif Nat.ble j 127 then
  (bif Nat.ble j 63 then
    ((0x502050004110410040d040c040a040904080407040604050404040304020400030d030a030903080307030603050304030303020300020d020b020a020902080207020602050204020302020200002800240020001e00190018001500140013001200110010000d000c000b000a000900080007000600050004000300020000 >>> (j*16)) &&& 0xffff)
    else
    ((0x90609050904090309020900082908200819081808110810080d080c080a08090808080608050804080308020800071e071807130712070d070c07090708070707060705070407030702070006130612060d060c0609060806070606060506040603060206000515051405110510050d050c0509050805070506050505040503 >>> ((j-64)*16)) &&& 0xffff))
  else
  (bif Nat.ble j 191 then
    ((0x100c100910081005100410000e060d190d180d130d120d110d0d0d0c0d090d080d070d060d050d040d000c1f0c190c130c120c110c0d0c0c0c090c080c070c060c050c040c000b320b280b1f0b150b140b0e0b0b0b0a0b050b040b030b000a150a140a0b0a0a0a040a020a0009200919091809110910090d090c090909080907 >>> ((j-128)*16)) &&& 0xffff)
    else
    (bif Nat.ble j 255 then
      ((0x1913191219111910190d190c1909190819071906190018191810180d180c180918081800151e15151514150c150b150a150815001429141f141e14151414140c140b140a140814001319131813131312130d130c1307130613001219120d120c1207120612001120111911181110110d11091108110010211019101810111010 >>> ((j-192)*16)) &&& 0xffff)
      else
      ((0x2929291529142911290b290028152811250d250021102100200920081f1e1f151f0b1f001e071e06192119181914 >>> ((j-256)*16)) &&& 0xffff))))
private def wIFn (r : Nat) : Nat :=
  (bif Nat.ble r 1791 then
  (bif Nat.ble r 895 then
    (bif Nat.ble r 447 then
      (bif Nat.ble r 191 then
        (bif Nat.ble r 63 then
          ((0xc8c691baac6041000000837181180000020d07441060015e5a00014b40c2680000062d000b40000014c89d26800003e0d8006200001040030020f80004038c010000000006000200000001a0000604000f80000180000000138000400000004c040100c005a298189a060016c3400010a000010e80006270000434000109c00040d018063200180c60029148000631800005200014ae5a0318000002f800000500104f440000680004348dc00820200060000001008411980000300180084041f0cc00411f008681a000007c3e000000400130000000 >>> (r*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 127 then
            ((0x1569d2d2ac004d528000a4d001355600581a4183a628000630061a4f400021213a3034800083e000c07c00010d4b45b0c8000430000047c0002078005d1280008190000c4a052d0189a00000000c6003149560000134005a268000c0000000b4007abd400b305aac180001a080e000190406380201c84030001102a2212b00842018015e5200014a6af2901800052f818a40600018a6062f81800075f2057cc7383198200041bce06f432190a70000398081411c000f76a14d5ca000018b253502b8000b59a94180b00014c05f57ad40003360f8fc00 >>> ((r-64)*27)) &&& 0x7ffffff)
            else
            ((0x2898b6010009406251f8004e020d0984a000d8040026020080002001083400190c000451f00006380211400001f0980802180f804030010800000080832000107408321a00060000100832030100002010c810040023108da0b1b80006033d02084302281c0004020c006030017c004d0317c000618094004f000006c302682032060089400020c80008002f9353a0031934005f300000c5a2d00000ac18294e47a001815e4d2934c0004180d000000000032000000800040e8c00602000007e300000800411810400070001006001f0e016644e800009d >>> ((r-128)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 319 then
          (bif Nat.ble r 255 then
            ((0x10640400000c8320212894021d1f0006000000044a020c8f80600020c0080057a74160502801665703168a60c0180c00031d0015a044e80d62000182000ab0002c000000001660002aad5606028001638018c08c071f1f80000198107c34000008a031d90400b300000006357134be062697c000059000000b000f86041018f800010000032041f0a000001280000460000cf43e000c006001f0f8005a5a9340a0b0000c3600020b0a604008000226000040800010700006029340c000018000000001800002b97c00600009c081920818521b1901c4c7d >>> ((r-192)*27)) &&& 0x7ffffff)
            else
            ((0x1a4006c002086600230c0004200104ba603d1384e3e0d098081a130004c0002b3c9ab84e8001ed469275560005a955600000000c522d275564d4eaac00fd42b150e79000218c7a34a0800083a9e8d2850001d04693d3188403180200669000f8b4320207400000e80800250000468020c87404250c8000403008944a300200000482081d567d208f87c00018000830000000841018f87c19010003225000003202128047c25000940000211b06804000980400138040000128c036023f0f806001f1048400000040400000644a1a010080002128684e1a >>> ((r-256)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 383 then
            ((0xc00c2694c004d2f8f8009d000d00800208d0001b000004c3e0206c06000317cb4632694800602d17c9a0500018b45a269089033138ac3427180fc3a19138f80069180f88434000f83200140a0081900168b40001808627a0000002250c8f832191f00000271309c32191289c0000128944e0000000be02001044a007cb18f4764100084191900032300200cb428000144e5a000680c001f80000010c8004e000017da64d32018000650800a400000189a06290000c5f290140c062d0009a000014c0c5f02800be5b02100ba010d80804262d8086204 >>> ((r-320)*27)) &&& 0x7ffffff)
            else
            ((0xc7c373f0000629008dcbc01199080000210c00800020006041198d00e02000644e260c8000228138fc32000c80400020d80480251286800000297838280206c64040001404261f808621d0106c4e01001809a4d268009a05002bcc05f1f00c760055a14086c0005148a900104703040aac005f298b45e201f01082301f00c323e0089408012100c100c05800000c4e8013aab0615818005591406340000000385811816081a000067e0000018bd09b218c0000204003e36800006c05a10fa00000dc003e210000041000c07000592cc28a452aac9a53 >>> ((r-384)*27)) &&& 0x7ffffff))))
      else
      (bif Nat.ble r 639 then
        (bif Nat.ble r 511 then
          ((0x3b1cf4003d1e80005128d432441a8f87c301f0643c25158644a25579680a9d29934c000000001a813b051ea080380000073d1bc107a00020e00e06af80007409d01cc5002004c7e018c008041800cfc45002c80800062b826002d2ad560b000015c0b0016800ab2680164a60a370980c349193a48360007c3602000d207211e8003e1a0fc0025010c0323e000f800043e80082691f0a06000128c000413a800fc7a001087c00290300c0201934045c00180c000290400005061680a060010408001801000040080c6042001048c001f0107c00020107c04 >>> ((r-448)*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 575 then
            ((0x181600502cc00a1000015a0700118600c3620c000052abc16000580156005591c8203041f96007208200600001e8680402304e8770001d7ac9431e800083a204e0c563af4f400072f592c13d001ec5f59190cea56b135e8ab4e8000a665298cb405002ac000c05acc160b0302c0000060140cb2058180000002b010040227c00080181008070001160080180c08040230de8c665405886900208f5013a9e800755ab6142a129ad416b305ab8beae34a08007c2a07c044d0f800046a009684e00010040219138106034001e8006f7c9e800080001d8a82 >>> ((r-512)*27)) &&& 0x7ffffff)
            else
            ((0xd0004e000006c0419000000432020680002000000200010a0001a010940004138004c000080156ab4e83000ad2380006300601c7cab019e800041f00000ae7aa84c800000194a0526800000c000189a00001e8de82381e8603e34870500814874001c14800603e00001107665b0cf400070350c753d02000000001c100740800b44d00000065d289440c01009680801000089e0601008005a268140006030155600000140a6067814067e1a000d23e0210400423e8c00803000007c0302a006c04361140402008048002002b158001a1a40005002755e9d >>> ((r-576)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 767 then
          (bif Nat.ble r 703 then
            ((0x1f8084e3e2687c560018000045d1f014323e00064006005aad9a524eb54b4ab4e9349a5a2d00c064204020d803229080808198000029008084e3f010980402131ec58270001c66041f1080a190f800001a008944e003d208e8703781c000706800de0000208267037801001c0005218bd63428000738000e07a00051f8bd633c000083d1a40069000398c6f40af8008422904fa3400018ba272187c343f1390800300c81002331801000043d0dc60040e0000430018008400021f87c0418000823300108003e008c00040000106633021080003569080034 >>> ((r-640)*27)) &&& 0x7ffffff)
            else
            ((0x1f0006830000f850000e80004420c8004a30158a83227008c05203268b458001286c7c190f8f8360601004023021104f407180a002260c80854250106c0a53302753ab350339b206291800c5f298016200021186600038314637210000426130a03600018643a061407408280d8104c001306c361b130040402130083a000086c3600130108433020100603000f810081b8fc0228010043a0001064843e028008c6900020da3318104603000004b40101800b800000a00200020000c282700008002d18c0a4d028140c051800c08332290882041f0040426 >>> ((r-704)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 831 then
            ((0x188fc0202010fc02010107c644f128680819138084a1a2886464022f814004d03018b4522f804003e010f806010200006001c1040004030180003018300e045580c10000201000ab05a740c05000155c001810800300201000400000002410c8080625010003a0201814a65a269680c6002934a406301340006030009a002f98050511f8a0083f1f8085027008fc00060c894501d0c8744e190d09c0000370ac701d128c83a002f9689a4d31968b4572d1680c1b0d068be533017c9a6029ab8a46350accbea132000b8250d8683a1b21068801d0d0a46428 >>> ((r-768)*27)) &&& 0x7ffffff)
            else
            ((0x18c85a000009a00590c07c3421274fa303d0d0003f0d10800261981034301800c020212800041a018744e02008005004128086201021b0320218800f46f231440c19128c45200349140069208f8d23e0016c020500978004d0000018532d0180c031a0f83834010a0683f0181000ad208ecfc41040c008020200002001f2b47c330400c00411289460001386400250c8084c000d10006000001c7c333f00006421810406001f8a04c1b1f86c54020d098041b1300808001a1186804198f806000427c8a070600c060800010da03208100600020008019 >>> ((r-832)*27)) &&& 0x7ffffff)))))
    else
    (bif Nat.ble r 1343 then
      (bif Nat.ble r 1087 then
        (bif Nat.ble r 959 then
          ((0x104fa012d0a47e191400832252110406331a1087c41000c068042090408341a0cc4a1b0007436030086c4c02000c050021f004b43e021a860251f0684a000d86400271a0008441000f8000436114087a010c03401018ac0003218f8a65d180983a4238104001b1280068000010866c51a108d23e1800002360090c0800008148006180040204000d006030000c0600000004a01130044e2600008000034914687e018107c001f064623e140040828008f85000200a06201008000e3a3d03008305581c0003348f800083980006300001000ae6b95c160c >>> ((r-896)*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 1023 then
            ((0x5228566062f9349a4d301349a06000140c5229980b406000048028010987e9e1c0f8f403021a40800360107c3401014da421b8084a01000944c0213004001a0009432010c86c0425130004a000006c0401199088230128fcde7e40908fa3d210f876000181c5a1a20000067a2696c6419138fc6041020c08403001f810451e8d00004040f870343d0200030229044a010009c061913804321a200984e300c86c003f00898001a0100032010009c4c250c864003b1800cd23e568c0600800010de303d0200003198f87c04000155e5a2d0149a57028200069 >>> ((r-960)*27)) &&& 0x7ffffff)
            else
            ((0x210cc1801128080a6003148c0600089c00030e800b62702970004f00018665e0027c005a2c94c0060030180c19008100400008680002008644a03020108403019088233190c47e74381a46a2b01000022a1f064b6190c8104a3001000b40503148be0002ab89a4d2f8047c250c89c00340190400031d9b008340e010f600038f86e082080162303e8107000040c104041c2ad56002100c84001f174da401c8640402008940800010a89e192e0009a06008c0080557818be5a030189a0504108de70211a4107a37800fc3e010cc347b1989c0800208001664 >>> ((r-1024)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 1215 then
          (bif Nat.ble r 1151 then
            ((0x1f0cc8200020c408251800c320400000620412800844100108823e0410800081f0f832191386400260c86c0800018a43226000943a3e128940000019153a30599f87c6f1f0f866281a0684a0013000041d150040427010044c0101098040100118d87d0182c7c03018d0084250000c0602d1489a002d180004d00170a627298687e001387400280c9a4041918008004101aacf4081f0f87c25128684a000c8003200010c850040c8c87c1c3e0f8384000108683e361f47cab5100c68421f1e8d80018108001913010000020908825d2110c5042008008403 >>> ((r-1088)*27)) &&& 0x7ffffff)
            else
            ((0x180f808301f0c06000018087c3018800083e180f88403020704a400c8940219128080830180f88403000300e87632c0f46f0211cfaac181b408005903152a552968a4062d14c0a572981974077eb1410f044039de00072f97407071a4100855819a0137d2ad56102b2ac0c6300004383e2d0c86c001f8000431128003a002d1809a4d2d0000ca02d0000a000c89c361a138043229021086041180f966b20580000a10595c180b5283018630000156044f8cc06041c00c00000400c84040411560301a108523f188947e0112804040021030d2461c0f86603 >>> ((r-1152)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 1279 then
            ((0x2d280285a268300004268c084320001cb404180fc0045000f8d8831f0c08a691c1187c41018008404181086825188044a0200894623f001804e020d0000e08040206e7d04114060218814f632008048001198000833181080008209087c04210006651199806003210d00604238ec00071c0008e3b18098040313808003e1f00036011f07400250001d063803ab40000368f81033381bd043e001040082000a80c1a000003e1a0109c82041a114600400010e40c558cc00034102cd242041e8603018108003e0d0000242018d04e3e268fc665a010004a02 >>> ((r-1216)*27)) &&& 0x7ffffff)
            else
            ((0x20a7470007604400000880000964b001208e09260000046a58009100010863056014060020000fa031f0c0003e3680c4c010000400000006432020106400011f8fc0600000fc04314a010083001800067e5103000070003000031a0000e4101aac000057014b4b20034000ab32000001c0e81004280089c4c260009800020c804041b0c8107c300109c323f008947c300200402270106c3a020d8083240190a002041280c0019148004a19000000e0737a090482379a4f46f0001c00823d01c0034210cc4e1f0d07c4e2a02894b800030c89a1f00800b4b3 >>> ((r-1280)*27)) &&& 0x7ffffff))))
      else
      (bif Nat.ble r 1535 then
        (bif Nat.ble r 1407 then
          ((0x69b599aab57274005f030743e280087004250f010a22b180703600042acde00019b5640b59820006d002740000018fc7c001c014005a2d02c005a31814b4050013418060017400363114400010306408030f81004483691c0e3e041086041198f80830198c06030180c832010000ce0ac392086804001e8de083482000003f0005026040f86800288ac0e1d0d80006340101ce03e000f81804208ec0841041004c3113898342712868629220068b827038c104002109404250d808521a1f8644e020c8980000399c87c7e510c158000900022e6000d0d248 >>> ((r-1344)*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 1471 then
            ((0x210c068331f0f8d83e1f1bc7c7a1f0100027148644e191280004040d8943200208dc7c9f038004e1a019f84a602f9353a0600168be00001800228131087e1b138743628190a43407020004a3e0080060020d8040419129a4663e348644a300e09c00290d8f800040e00c0802001055a040182152a554948a606290000c5c130fca21c1401036280c9040219210049a34010c0100300208608200000d200408f868410001488192687c000202894521a12864366962ab47c69198983600130643200410d066041a00c00020d8004a0401094003e3f0000c65 >>> ((r-1408)*27)) &&& 0x7ffffff)
            else
            ((0x12e605244000904c191ce64880122040c9ac6025200c04a02018c1023334a0c0634228000e86609e97a00001bd0200411c000693a800de003f9786869190cc1032000045234000fc6e38210dc10001b8e008000c86c8433210103227002acfa0451011580801800007d001f88200410084e1a0d0c00c020c96802602f948000b181e86842349186669381f4607e22801664d5594cc0b32f94d3a0b001c102070001cd28104020007a1414cd4011a010064e009ec360201000b406010206205000fc0200201b4f4030401c907a0002000081f2fcfaab >>> ((r-1472)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 1663 then
          (bif Nat.ble r 1599 then
            ((0x128a0023e348ec607a1f0001037348f8f4301d8f8b49d2d15c005a000144c25001f4000313000005b000a400000c8743600150c07e28018a0f6040e0080008199b452010207404003d0d0084238000e007020d00033020ccac5332018b40500168be32150fc3a191409c601d000a4024012800a660269355e002d2800c4d30000005e190c04c000c86c0000020c84a31000000227128c4b4001f09464040c8944a263f01c0642198008403000a07e050e80804002faad3aa05b9a87e550d970641b1917000042894c381f0000c6c34368a4009546c49bf05 >>> ((r-1536)*27)) &&& 0x7ffffff)
            else
            ((0xd864002513094000c5902d64000001cda03042b000046300c1a08000108a00041f40e07020015c5a032800c00000300c05030643240128640425128047c34018d07c0402800b8002d0040a002f000c85703000a60029814b400030f8687d0011468001a0f800400d8003426000984e001309802320200436270006c041a3f09d3a843e83060be002ac18ab05830000c29094060200068041b0c864025f00800be6300004061a020a434001489c0019378c0f433000f8660020830005300105561a128944a26008a44e311f108662513804321d010643a40 >>> ((r-1600)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 1727 then
            ((0x1956ab00030080302148c00029030b4600594c000b0328018ab29018b4062916800032d8c806430e8044a27018f83202348c060040c80860ab041e87c041f0d08a031580434300090800010f86406270c8084e0030334be0529168b4521a1b08200061bd06075a0f958033d01c083e018214a0c521680c052b8180a5a02ab88400212dcbea90597c1813590501600060015a9f4f90558043800c10345802068041286c60040002c08000381000030e940501d268a04a19128944a1d190d47e0059a9418000006432291289432190e89460301f0d0603e >>> ((r-1664)*27)) &&& 0x7ffffff)
            else
            ((0x198108a002f814b46026808001b0002d5c522b9813a0055948b46029968be0059a88de7241000189e3e8c08442348e00841180085219348f88469000f8f43e1a00c3a011f0940400181007c41008008e41180d00e341a00c040300000841c1f0c0060036aad3a42000000847000cc18001c00000ab59030a40b0d06c52310e8a4806a0e09c9c1a148e404410e96c52330106c3404130c8044d03014a64d02800b457000c4f4000c8f804312d0004a1d0013c5c2519014001b018007c331288cf49d01aac000806830100b0001d3e005680000ae062ac0aaa >>> ((r-1728)*27)) &&& 0x7ffffff))))))
  else
  (bif Nat.ble r 2687 then
    (bif Nat.ble r 2239 then
      (bif Nat.ble r 1983 then
        (bif Nat.ble r 1855 then
          ((0x23000de38001a4007e348c4f4271902034010c9ec000227818320101094046b1680800823d01cd20e001e80e00042090269070187c051f80c04041f00c043e0080c0803002bcbe002fa7468692f0c060290001084ba4e904f47e18098001a0001484500f81036320406cb8011a1b40c6a2a8080096002291400000251b1283254000a053711a0048a4400271f07004400e0084a1a0d1e8520059a753a0b558f87c03348c0086d19810f442020106642020c07c522d168b430010140c5a03078080030168a6ae06014a66300134044d03008844118800080b >>> ((r-1792)*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 1919 then
            ((0xd0084a2500864c0050336cb05a000199cb62b168c8522d00018f16da9d56002f06c6433218743425000048033138f80002148683a25002ac16004e82c4c000c9080069001207c04018ec08001c000004e0213448000013c065a12a74b45a01800f407000f800ab8704e1ab200001e2147927564ab000313a000003068ac5f9080007000c0fc000002c069f6400c7c6c0200082411a01060303e8d000a301800da00181f408001f80c003f20000841e128a0627a4f81c061b2009c00300222c6204348c48441181a41003348e07c33210dc7c19138c0521e >>> ((r-1856)*27)) &&& 0x7ffffff)
            else
            ((0x1f208d200220684a270c87434280c8984a25138944a5a018f8000129800ae5300030345a00068005a1f8000028000180060329489a002901800002301036000ca78003b4f2ac6000060cc080b1f010003e670309a60001696600000c0da7a231b0f400409c0d2703d000d27a001e88200040d0601a160c04e191f00c0ec20a051e713878001081798381cc106850000d7ec24100800455d71100000001271000149576048220004a39d8118a0c0843e30020a21e018944e040c8980025002c9b2d1082808c0434918109d1980c8433000004e02128687e28 >>> ((r-1920)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 2111 then
          (bif Nat.ble r 2047 then
            ((0x8b8070e8cc06270d0043a281f00860300c87432000d8080226022880e41019080e03410040027002acc0ab2b14c7e03128fc0028004492aec08844003e0e005283e1389802271f80400271286404190f8084a0030174da4019800060b3f0306634558cc68001c1b0004238000da0057830a40b3000018b35202d660003030c0002f8c03204562c8747a408dc526a1f80c7c00190007e340210484001d9080008181086030041a460084e80060300200450005a0100005200003a0100018dc04128d8006c0180158ab4f9d1043e210c06033210f88c69 >>> ((r-1984)*27)) &&& 0x7ffffff)
            else
            ((0x29680aae2d018000319004007a400000e023d01c0000380001ac6040202c000003800401817052190611c0e371c1187e40190acd4012f934b40002ac8180026800b8340200054022d06404060c878005e290180c00300149a0626934b4053d88008273524c00010f09c4c0621140041a0d81000964c379201800029308d48054000a04a2814090024414323d0b062002d000027f1b01cb43200094d208069093c41140a44c1d0006c180723a75587a002bd640b05995560c528000cb200000ca0529180be0503018b40005948c00630134005e008084e1a >>> ((r-2048)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 2175 then
            ((0x180d07c3e361e8e66c3d000b4ee001693a0026830004c800008cb0529b0080020804000b5902d4af5032ad3a054eacc00b34f00dc07a561a4f4ce061680060278fc0425138047c272707c7c4200000001c0e86c081b0d8080004029f4605a180003a4100094fc3e1f1e8083e128c002002fadc1653058cc083e1981004331a1009aab298000c5700334b40026968009d2d000b631220648600011006a2b1800008290c864322512894323014800622912934382518068001b0d28c60ac000008c07348100630040001641021200e071f01000ab2fab8b4a1 >>> ((r-2112)*27)) &&& 0x7ffffff)
            else
            ((0x10007e04000a174817a0000ec0629c1ea00041e0f4c17ab14e0003d30400007b18d56536d0514a9d4eb549a9d2f9680004560f8780418108103e198114a0c001a47004002c94aab4e82d569d028000e34181e808b1349b5046938118006d002087e26268a04c2514108703000000801b0c97406001f810003b0000cfa451f0004a3f0c8947e000005026f50000000003240d520667a742052558194800060020282000018c083d01c00003abc174f803b1410031a02008410181c7046018e010001f89c041a008084e011f86c0400059809a5332134c05a >>> ((r-2176)*27)) &&& 0x7ffffff))))
      else
      (bif Nat.ble r 2431 then
        (bif Nat.ble r 2303 then
          ((0x1f40041019f46604019040804019081000002c0d2b21c1e80042348007030559b400ab528014a0b4ea9416b30017c0c2518000321f00180ae005093484040213802061981008ef409bcd20003ae80e0777a040e5300165083e37a087c37210f86600210c44c300d098601b138103400230f808031c09804281f00c64001f0dc60042380c7c450e0000801008003a03009f8063b3f00c1000211a4603003800165f26a81ea002d2849a4d55800b84d2d0ac60060c90c0041148007c0b229b0f403180f8c8005000018a1030013a062d148005c0f940001d >>> ((r-2240)*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 2367 then
            ((0x2b8195057030180006570648431348c08e691811468031a1b00849360108a6c0211c683e1980084320e00c7e19180fc00270d89c9c1c14098087e2281c003e2290466031800c8227000040c002d0009aaf0018064000f90cb43e0c8c0d2424f0d08e9e1a11418562d02cc8570003156081a11408413e8007c461f00c706901914189d5206460401f1f406ab3d0d13e6d019a468030000c5000021404a021f8e006040c804803e019f40081609a41abe00204d27a041e8823e00000823b210f8007e018e0007a042f4f469008943403000686804008ccfc01 >>> ((r-2304)*27)) &&& 0x7ffffff)
            else
            ((0xb25f031800042208cc604712800340c329480a0c03018c60500148be5b0200c04502d8644e19001813a190e09c52250d0f884341f09834000d86c001b138007ca301a118c00211f400412100000d607968b46002800180529800b41d011544a01008f804031280804250201c8230020d0320101000847a4f00c6e0005968a4533217cbe5a29180b400000ec663423908e0301c0d07c0080b181b0b070c0321f0c8a84a000300860430ca749a5255980b45a00168a64d2680006bc3f0f466000027c843b198f870030010850281f9087c03020015e06 >>> ((r-2368)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 2559 then
          (bif Nat.ble r 2495 then
            ((0x19047c01138040a261f81068341f0d066001f0743232000e0f46f190003e40380687c690189c8031000cc52000d09c3438200046c40000980200031599e606a14c005a509695ca1002ac005c2e89ca41d139343430210107c07000007c510c8c8061d01000003e0100404031f808061a1309c4a01008a000190024400000c2141cbd81051e0f0000010a0e5eb1000005e820ea7506bc18e008b39431150880000e60004822000024228df76800009809379d07d40800d270020a44c04128987c501a1015a411a1f87c340116c340300908000622804ba32 >>> ((r-2432)*27)) &&& 0x7ffffff)
            else
            ((0x144eab0014d425a26830009d02934c806321580c5a2680156a3581ccfcac18118083e4080cf441038c0f4010c8a084031d800c65200168161a0d89c00261280010223d89c046b0d1ec0000150083e010089c0400408200e7a0381d040d002901800558cc160c21274007d00274a49d0019400421c064b82534a0482020c864645a0d00c60291f9684e261f09cd2461f8000c03042746c003d010f437180000e7d000c08a7a180c0d28200800007b001a408003f0c0f4bd019e8d203041a4da00008c006421f8100031040cce6424f00c8469018106041 >>> ((r-2496)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 2623 then
            ((0x734211e0004a69140075800148a488012a00209141c7a1f0206e45001081042020004e26188692440009704e191f010011648045d2e3138980008018c00642208200e301f80854020106cfc331e910004e000183425268080a4d2d168b40b010043227000944a271306c3226571340025128a036320ca7562330600c66000390956a45c2ac16b3140040204198f84a1b0c8647e013f010080400818020000800b41a03000640001984b400300cc8442198f8841d010c850011f800002b180140400028f8324d2f0c09a5c00169404d0302c60002e07c0001 >>> ((r-2560)*27)) &&& 0x7ffffff)
            else
            ((0x38208261c12801420c2d2b81600508300c00300a07e03268fc04001380400300c908003e238f8d8331f0c066191406800ae4eaad5ea113008361b008a4620220104082602818000031abc000b5795c0a640003daea531998a605301340c5a2699000002d87c7c01268f802000f8100a02140640630208c08433208c0fc3e181087c303f0644a26148644e72060306e08041f408041f8080402188fd3a05298000a522d018b400060313a5f4e934004d0f8086030008f8000f4eab800660002d56da0015cac00579902ad432801520083399c8004a80024dc >>> ((r-2624)*27)) &&& 0x7ffffff)))))
    else
    (bif Nat.ble r 3135 then
      (bif Nat.ble r 2879 then
        (bif Nat.ble r 2751 then
          ((0x4537d363319904603320864063f1800060411f10464250c86c4a001286c4c9d558000a05303b9560002818c0060294c00ab1a2b13e4a5601084080211438331f9bd9674000357cc634b1c00073aa1574860003504c6349c00008429bd8a70003dcc6525b95d64005594956d6302acc63200068008203af8d289000f890191f0940033210108c371f068500013074005a1b0d80a7e2d0013a60002809a0057800be3618014fc192d070320020008500000864080112800004139820fc00208c006042100000041f8005800000a00000410104e4e0c8010274 >>> ((r-2688)*27)) &&& 0x7ffffff)
          else
          (bif Nat.ble r 2815 then
            ((0x180007e1c000a400040d8700629000f9047d181b47c04180d0007d0c818086c00104322c0006450001a0c006535902d48005594800ab2982c00530000000ab040d14407000015a700180c6804038784e06180fc003e13801ea642d2ac0c5a29948001b01000363102068043e130100000010d03441018c03a04021a460002101c0634038d06834003d400000004c50011f0c008072d0f862000c8a40c3020000b826000744c00228c400280d918de820c8000002128744639138949a7b0000cbe3e0c8d80001100947c210c8c04e0905024000a000011498 >>> ((r-2752)*27)) &&& 0x7ffffff)
            else
            ((0x29190ce4d0318c024113800841d008704e1a1289c4c000d8cc00403480c0881211e976731f00006e71e20860a2211e8000c021c866ab00398251070b71c48d00000000a0025400e600048003f1f8f84e19010fc021b1f0984c250106864401f104680218864160c2d2753a0c4ea74c800589c14a3a1a030603400010fc9d1f1b000421d0cc0847190047e00019440a4003000180605a74c800592b000303f0f860300c8003a192d0684a00138c000270000c8869000755e00300000047180108aab41000000707310f4c2660019677001d0e069018e01035 >>> ((r-2816)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 3007 then
          (bif Nat.ble r 2943 then
            ((0xd8f8d2262e06400ae50831569d0002c189d2d29400ad559c8d23e349a47c7a1da0c00011909c001b0d0184c32001000a002f80018a029000c6522d17c7c030c800bc03211384aa02998000ad0580008ab4f1f8de00018740008028c00640348c0f47d021b482001a2c000a3158f832271f06434001400c060402800080312808003e2180464030c8c008010009882081f104f44513000b40040a218207619c00070040006800138c034910300018695f9d5f0302501cd238561a50403002c9ead732bd1660b528a09c3e0001436270087c344f12948c065 >>> ((r-2880)*27)) &&& 0x7ffffff)
            else
            ((0x3902c637af8341a138000c262d8684e271507c345b13a80a6af2f814a63f0c8c86000130000c01298000440000c00041010044a3e0001464002d00c004d2e1680a0c199b4840003810107a36010f43313904345c1f09800021f1386027002bcc84d05800d233199c00e001c00060343600c00003f0cc067d0d0088633210cc00b155afc60301a0106630181040008613be22f5413b8d2693d1e8f4ba382f5eac5201c0603f000f84c690306c7c01130c04e1b1801436190186404010d864021d1f0043a001f8cc080719800061b1f1340425180000221 >>> ((r-2944)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 3071 then
            ((0x318c9a320c8a84e44180c832250d0947c021806c004504000b4562f800ca002e06c60301500c3242001348442018040041238083425128644c50030089c06020149a5f2d014c0a12682c0225130000601000d0803202004023e01000323f18010600030148a4062f800bc610e81450002381108341d8cc68330d80c040055a7d583020808004f001695064028300000280a83e44128f8329d029359e4d502108e470190884032090800083482102070210482003d8a4d440190186432001703a190e0000826018047c2734820f4000a215f06f781e8d269 >>> ((r-3008)*27)) &&& 0x7ffffff)
            else
            ((0x470241200052446004348cc189d0001c80301200c0003188f84a040000c6e483d01cf43e0180164f17aac82e0005a7556005ba7400140d800006f41058009146c19cc091f1046004198d04a041f894003f21010823e211047e3e018984a260d8940425000049aab318f84e300006808041980c680434904d881000f84e000d07400065b9580af7000413ad10301400105bb41fc10000193a57028193a0b06001f88863039e800071a5040d001d40e000001cee82040000002198640804000c44c00180044a4e008020e91450011e002f964ae57319493aaf >>> ((r-3072)*27)) &&& 0x7ffffff))))
      else
      (bif Nat.ble r 3391 then
        (bif Nat.ble r 3263 then
          (bif Nat.ble r 3199 then
            ((0x1f0ccf428130f8007e198c08445140040a426e8cc00ec001b070460e9006430000006026020103e301f1f418001f020763e0211c76031f1e8063e182b0160b0014cb4062f9340c002d14836011f9700a022b0181606000187c320c8c068001f0a004420c8080028010007c69229b0fa0055aa13aa52c10408000d8c480021f864025c1280120123d1bce07004000b44e0c800025b1286c4a3e198f8f4a218010686900134c0005714800533000080322d06c50001486800311f8f866000001812ae4b80800074893804041480c0432008187e0702001200a >>> ((r-3136)*27)) &&& 0x7ffffff)
            else
            ((0x25905d400020e87c41040c0680c0039800006e045229509000129148a38001200048827e3600cda7e1a0cc7c001f0ec001c138f8381b000f864a31b91d4637229480c5800180a27d008f80827180684e1b0089c36ab55a94005f08339eaab1a288086c04000de08020008033558140c0418038c0632900164b141210de4013804007e1c000605b269100400128100031210089e33002bd500655a90160c000141800002ac70044e9b558003e8100042020008a3a001087c0c199e8006d2d000be57001809aab2f8949c034fa1060003d098381b22974363e >>> ((r-3200)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 3327 then
            ((0x3480c10470402060b00200156a47daac18b3030193a05570016c0c2902ccc00592adae657917c0c9d00014ca4d2d34cb44d5093400ab15ae4603e18064566918008041a52019561d0109400ae57b4016001f9404a331a01000030d0f84a25368cc609f181b0d2001989800001b8f8666000294c0ab4e801640021030d2384e8c084001f07c4a040010410411f0f4a406028c0604500808360059814b25a0301400002696c32251809c8025128f88025001100a00130a400340300036041f0100630001148403060000e8534ac40800041b13a84018000838 >>> ((r-3264)*27)) &&& 0x7ffffff)
            else
            ((0x1580c60250109400f83ba0810ee2f800b4002d808025c15000025d010103202008f800fa55ac8269d128984c19130044e1b0d868b429001094604558e07c6c4100cd282001a50400131084a8c01800827e1f01c183e1f0c04e191500166414f80c6600231147c34042ac0c00000a800030d1080041380013c00060e868000116c604f01010060300104184520a0882003d8000a45209e8044200004680001001083e1a000e63400010680001a7c6608188d04e4100108063e2106c641d0000d46ab5280000ae002aca69d0614c001d0009c0000560e80804 >>> ((r-3328)*27)) &&& 0x7ffffff)))
        else
        (bif Nat.ble r 3519 then
          (bif Nat.ble r 3455 then
            ((0x200c68410180c00b21f094521900094345a2e09c7e03298989a2902a749a004b2551adf4e00018cd5594c0a5302830005e128643601000106c1e2018400020f8c04c0312898043e0094c0042360000e0302274de00029640c063001800603d0ec10002f1b47c5c1a800c0531f0c0341d1f0c04c25128008a300016886010097400056a801d29048a3400002081c0034038149aaf032ad40002f00002250d80888312d8c080ac3f1149a00028686c400c8000230018f800b31f004002a0e000025703284566e1b168b4cd268155e002d8f84a55128f80219 >>> ((r-3392)*27)) &&& 0x7ffffff)
            else
            ((0xe809220a48800140a000015cb3003553a0402298d6013f0080c0300808087a4e9b00eb1021e8600300399cce6733884a40010d0006d2080c18270d099406434000681d128c8046c1801cbe522f8044a1c208ccfa302101c000f3181418af0003da2ff05a8418000601816a80002d520c003c800fd3a82010c10701ce0087e304100d4081ce08243214de820381d048137801042e0e178a228148743a1d140c07c3e041e8e028150744a4f12804042a00170521a0e8a88230210cc7c4127894b61a0c89c007a349a4e085001a502002e9346c08288943219 >>> ((r-3456)*27)) &&& 0x7ffffff))
          else
          (bif Nat.ble r 3583 then
            ((0x480281200209000064670009a0b010c47c282d0f8645e0c8f83601568f87c4119908005a3341140ce010c43a071800c00461a0c00007041a406002281006001daad48b30e00806003681c7c40208c852190010804030009800af509589a05000f80e030201c84001c000f4c7411d028003e074d6311880104262d148c06b4000ce00840814020400208de0038214f40704000100700104b425000a4f430360684a1b1f1f484bc199b00086348000077210f860031f010e007380089e25018c00e6f040f8686c02010023214004144f030006204000000871 >>> ((r-3520)*27)) &&& 0x7ffffff)
            else
            ((0x59908003e268fc0628019087c0806af40669418013291 >>> ((r-3584)*27)) &&& 0x7ffffff)))))))
def weights (v : Nat) :=
  let r := v % 4096
  bif Nat.blt r 3591 then
    let e := wIFn r
    wDFn (e % 512) + (wDFn ((e >>> 9) % 512) <<< 16) + (wDFn (e >>> 18) <<< 32)
  else 0
def expandW : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => weights x + (expandW n (x >>> 12) <<< 48)
def axis (x : Nat) : Axis :=
  (x%2 == 1,Two.cell ((x >>> 1)%8),Two.cell ((x >>> 4)%8),(x >>> 7)%128)
def piece (d n x y : Nat) : Cert :=
  ⟨d,(List.range n).map fun j => axis (x >>> (14*j)),expandW 28 y⟩
def simplify (l : List Orbit.Template) : List Bare := l.map fun t => ⟨t.key,t.ties⟩
def keys := (Two.groups.map simplify).flatten
def batch0 := simplify Two.batch0
def cert0 : List Cert := [
piece 2 3 0x10b0408083 0xd00c00000b00a009008007000006000000000000005002000000000004003002000001000000000000,
piece 6 3 0x30b0408183 0x5e05f05e05d05b05c05b05a03c059000000000000058054000000057056055054053052000000000000,
piece 6 3 0x30b0408183 0xe80e40e30e70e50e60e50e40e30e20000000000000e10000000000e00df0630de0dd0dc000000000000,
piece 2 5 0x10b02101020414103 0xfe0fd0fa0fc0000fb0fa0f900000000000000000007400000000002b0f80000f7000000000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00010400010300010200000000000000000010100000000008a1000000ff000000000000000000,
piece 2 5 0x10b02101020414103 0x10d10c08b10b08b10a109108000000000000000000083107000000000106000105000000000000000000,
piece 1 5 0x8b02100820214083 0x1120fa0d610911100011000000000000000000002410f00000000010e000001000000000000000000,
piece 12 3 0x60b0808183 0x5121404e21304e21204b21104b21000000000000004920f00000004720e04520d04320c000000000000,
piece 6 3 0x30b0608103 0x1022222122021e21f21e21d01021c00000000000021b21a0000002192182172160ee215000000000000,
piece 6 3 0x30b0608103 0x1942410641c924023f23e0ea23d0000000000002432420000000a123b02d23a02d00f000000000000,
piece 1 3 0x8b0208083 0x2e42e31512ad2e22e11512e01512df0000000000002de2dd0000001012dc1012db2da2d9000000000000,
piece 6 3 0x30b0608103 0x2412ed0002ec0ea2eb2412ea2412e90000000000002e80090000002012e72e62e502a1e8000000000000,
piece 2 3 0x10b0408083 0x1250000f800802e0082f202a2f10000000000001582f00000001212ef1092ee00300a000000000000,
piece 3 3 0x18b0608083 0x7c30906630817630707c30607c30500000000000030430300000010130206b301151300000000000000,
piece 3 3 0x18b0208183 0x31531400831310931231131008b30f00000000000030e30d00000006330d0c630c00030b000000000000,
piece 6 3 0x30b0408183 0xe832b0e332e0e532d0e332c0e532b0000000000000e10000000000dd32a0633290e0328000000000000,
piece 2 5 0x10b02101020414103 0xfe0fd0fa0fc0000fb0fa0f900000000000000000007424800000002b0f80000f7000000000000000000,
piece 3 3 0x18b0208183 0x10933c08b33b00833a3153391093380000000000001a733700000017f336063064066335000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00010400010300010200000000000000000010135300000008a1000000ff000000000000000000,
piece 3 3 0x18b0208183 0xcc3670cc0cb0cf0aa0cc3660ca0aa00000000000003436500000036436306406405332f000000000000,
piece 2 3 0x10b0408083 0x3a24c1bf37c00007334337b05e37a00000000000037937800000001a3770a13761b1023000000000000,
piece 1 5 0x8b02100820214083 0x1120fa0d61091110001100000000000000000001010d900000000010e000001000000000000000000,
piece 1 5 0x8b02100820214083 0x11200039408b08a0000be00000000000000000002439300000008a27d000392000000000000000000,
piece 2 3 0x10b0408083 0x600838f0083aa3a93a800000b00000000000002702600000010d3a600300a000001000000000000,
piece 2 5 0x10b02101020414103 0x10d10c08b10b08b10a109108000000000000000000083105000000000106000105000000000000000000,
piece 1 5 0x8b02100820214083 0x1093ce27e27d08b27a0001100000000000000000000243cd00000008b3cc1093cb000000000000000000,
piece 1 5 0x8b0210082021c083 0x27e27e0fa1090002fb0fa3d00000000000000000001010000000000003cf00000008a08a000000000000,
piece 1 5 0x8b02100820214083 0x1100003d51093d40003d30000000000000000002063d200000008a3d108a27d000000000000000000,
piece 1 5 0x8b02100820214083 0x233eb0003d508b3ea0001030000000000000000000240fa00000027e3e90233e8000000000000000000,
piece 3 3 0x18b0208183 0x6b0ff15140f40e40d01140c06f40b0000000000001a701000000004340a04340914b408000000000000,
piece 1 5 0x8b02100820214083 0xfa4100003940fa08a08b0fd0000000000000000001b110900000027e02408b3e8000000000000000000,
piece 6 3 0x30b0208103 0x41a41e41d41c07841b00031c41a419000000000000418417000000416415000414074413000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch0_ok : All batch0 := list_sound cert0 (by decide +kernel)
def batch32 := simplify Two.batch32
def cert32 : List Cert := [
piece 1 5 0x8b02100820214083 0x8a4300001030000ad10942f0000000000000000002060ff00000000010a0000ff000000000000000000,
piece 1 5 0x8b0210082021c083 0x1b600011027e10308b10900000000000000000002411b00000000041f00000000015e000000000000,
piece 3 3 0x18b0608083 0x4314a01443d0140c706603401443c0000000000000c700000000008743b02543a2a8439000000000000,
piece 2 3 0x10b0208103 0xe54430000ad00035f03c44202b44100000000000044002b00000000015610d43f00a00a000000000000,
piece 2 3 0x10b0408083 0x3a44902b4480294470000db02b44600000000000002f00000000018444500a4440003ef000000000000,
piece 1 5 0x8b02100820214083 0x45202327f0fa3ac000451000000000000000000206450000000000253000275000000000000000000,
piece 2 3 0x10b0408083 0x46e46d02946c00046b0000fb02b13c00000000000044b02700000018446a000469184026000000000000,
piece 2 3 0x10b0208103 0x47e47d08a47c47b47a0e54790fa0d600000000000045547800000000026e18447702b476000000000000,
piece 2 3 0x10b0208103 0x11644608b11b00a11608b11d08b4940000000000001ba395000000003493008492003444000000000000,
piece 1 5 0x8b02100820214083 0xfa4100003940fa08a08b0fd00000000000000000027c11200000027e02408b3e8000000000000000000,
piece 1 5 0x8b02100820214083 0xfa4960003550004950003720000000000000000000aa0000000000233ef00010a000000000000000000,
piece 12 3 0x60b0808183 0x514a904e4a804b4a74a64a504e4a40000000000000494a30000000454a20434a11304a0000000000000,
piece 2 5 0x10b02101020414103 0xfa4b808a4b70e51c20fa4b60000000000000000000a14b500000002b4b400a115000000000000000000,
piece 2 5 0x10b02100820414103 0x8b4bc1094bb08b27a02900b00000000000000000002a4ba0000000004b90001d6000000000000000000,
piece 4 3 0x20b0408083 0x781c20001f23524ed1bf4ec1bf4eb0000000000004044ea0000000744e90002d708d4e8000000000000,
piece 2 5 0x10b02101020414103 0xfa4b808a4b70e51c20fa4b60000000000000000000a120400000002b4b400a115000000000000000000,
piece 2 3 0x10b0208083 0x1c600000b02a1db08b3e912150f00000000000002702b00000010950e10950d0000d2000000000000,
piece 1 5 0x8b02100820214083 0x11200039408b08a0000be00000000000000000002451000000008a27d000392000000000000000000,
piece 1 5 0x8b02100820214083 0x2351408b2450002060000ad0000000000000000001b15130000000000ff27e512000000000000000000,
piece 1 5 0x8b0210082021c083 0x10951e08a51d0003720003ee0000000000000000002d251c00000000000100000000046f000000000000,
piece 6 3 0x30b0408183 0x5285275255265254443a925c5245230000000000005225210000003c35200c951f251069000000000000,
piece 1 3 0x8b0208083 0x27e3d300027902458427e37208b27a0000000000000d6583000000000277109253023582000000000000,
piece 2 5 0x10b02100820414103 0x8b4bc1094bb08b27a02900b00000000000000000002a5900000000004b90001d6000000000000000000,
piece 2 3 0x10b0208083 0x10d5a60004263d95a500a5a400011100000000000044b5a300000002b5a20000740003ea000000000000,
piece 3 3 0x18b0208183 0x2a84382ca2c94374362ca2cc2a80b80000000000005c845d0000000c54330c6063011010000000000000,
piece 4 3 0x20b0808083 0x1f41f30001f21f11f01ef1ee1ed1ec0000000000005df0000000001b11e90cc1e803a000000000000000,
piece 1 5 0x8b02100820214083 0x8a4300001030000ad10942f0000000000000000002e461000000000010a0000ff000000000000000000,
piece 3 3 0x18b0208183 0x11c2be0a82bd2bc2bb0a810e11c2ba0000000000000340100000001c92b70c92b60c62b5000000000000,
piece 2 3 0x10b0208083 0x27e6452a86442836432a86420002480000000000000b264100000002564002363f0000a1000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000001b12c000000002337227e3e9000000000000000000,
piece 1 5 0x8b02100820214083 0x8b0240006540000ae08a6530000000000000000002e43ef00000008a65208a27e000000000000000000,
piece 1 3 0x8b0208083 0xcc6db0d94101643eb0001b60cc6da0000000000000d641f0000001b16d900015e1b16d8000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch32_ok : All batch32 := list_sound cert32 (by decide +kernel)
def batch64 := simplify Two.batch64
def cert64 : List Cert := [
piece 2 3 0x10b0408083 0x3433c00003ba02900b0002d60001c400000000000000511b00000000311b0003bd0003bc000000000000,
piece 2 3 0x10b0208103 0x1bf1250fa5350000f81667010fa08a0000000000000db2480000007006ff02b08300a444000000000000,
piece 2 5 0x10b02101020414103 0x35f0233552a815e02363200000000000000000011470c00000000353318470b000000000000000000,
piece 5 3 0x28b0208283 0x72372201b72101b72025871f01a71e00000000000071d71c00000071b71a719718000717000000000000,
piece 1 3 0x8b0208083 0x27f27e27d27c27b08b27a0002790000000000000d6724000000109277023276000275000000000000,
piece 6 3 0x30b0408183 0x786e20780af41d6e16e06df41a6de00000000000072b72a0000000530c75806dc17609f000000000000,
piece 2 3 0x10b0208103 0x6e073000072f0e372e02b72d0002790000000000001c700a00000000a00a00072c0006ff000000000000,
piece 4 3 0x20b0208203 0x52572e73973a73973801b73701b736000000000000735734000000352733732731232489000000000000,
piece 4 3 0x20b0408083 0x3e073f1160020004050ee73e0003c000000000000073d73c00000000d73b02a459000401000000000000,
piece 1 5 0x8b02100820214083 0xfa0240000ae00010427e16400000000000000000010153000000027e0d600076d000000000000000000,
piece 1 5 0x8b02100820224083 0x8a0d900011010977e00045100000000000000000020615000000000000000015e00051a000000000000,
piece 2 3 0x10b0408083 0xe578500000b02d78400a78302b1e90000000000001cf7820000000fa78108a78008a77f000000000000,
piece 2 3 0x10b0408083 0x2a2c30082b30081e90032c20082b100000000000015b2ae0000002b02c01092bf08b2ad000000000000,
piece 4 3 0x20b0408083 0x297a40e57a30007a20007a10007a000000000000079f79c00000079e79d10d79c000005000000000000,
piece 1 5 0x8b02100820214083 0x1040fa10902377f0002790000000000000000002e47ad0000000005310003ef000000000000000000,
piece 2 3 0x10b0408083 0x1bf7cf00008d0083500037ce10d7cd00000000000044b7cc00000008b7cb02a002109101000000000000,
piece 2 5 0x10b02100820414103 0x8a7d80fa47d1840db0fa0d600000000000000000002a02b0000000001d60003b9000000000000000000,
piece 6 3 0x30b0408183 0x7e47e31167e21167e102a7e002a7df0000000000007de7dd0000007dc7db7da1742417d9000000000000,
piece 1 3 0x8b0208083 0x15167e0001100fa7eb0a87ea0fa3f00000000000007e97e800000008a24410141f00051a000000000000,
piece 20 3 0xa0b0808283 0x29d79a79879979879729d7967957940000000000007ef7ee00000079100079078f78e78d000000000000,
piece 6 3 0x30b0408183 0x18865918a1891846581861851841830000000000007f37f200000065562317f18001117d000000000000,
piece 1 5 0x8b02100820214083 0x1040257fa0000ad08a7f90000000000000000000247f80000000000010fa46f000000000000000000,
piece 1 5 0x8b02100820214083 0x8a0d90000ad00037208b3e90000000000000000002067fb0000000000f90003ef000000000000000000,
piece 4 3 0x20b0208203 0x2068160ae8158148130a47a820681200000000000020313f0000002018114892100005c2000000000000,
piece 3 3 0x18b0208183 0x2ca8282a85dc2ca0972a80980c98270000000000008268250000000e08240c637e0c51f5000000000000,
piece 2 3 0x10b0208103 0x7c97c87c77c60ae11049c4c028300a0000000000001ba1160000000290d3008533003003000000000000,
piece 6 3 0x30b0408183 0x2984884784602984584484318484200000000000084184000000014683f26967201183e000000000000,
piece 6 3 0x30b0408183 0x5b80d05e80c05e3e005b41a03c0740000000000000ed0ec000000239809808807064011000000000000,
piece 2 5 0x10b0210102041c103 0x35a400042600011100000b00000000000000000008d1d600000000086900000000a027000000000000,
piece 2 5 0x10b02100820414103 0x8a7d80fa47d1840db0fa0d600000000000000000002a0a40000000001d60003b9000000000000000000,
piece 2 3 0x10b0408083 0x28342e28388a02888903c88803c88700000000000088688500000061488437488308d026000000000000,
piece 1 5 0x8b02100820214083 0x1100003d51093d40003d30000000000000000000240fa00000008a3d108a27d000000000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch64_ok : All batch64 := list_sound cert64 (by decide +kernel)
def batch96 := simplify Two.batch96
def cert96 : List Cert := [
piece 1 3 0x8b0208083 0xcc8990001100d93ea0d90d60a889800000000000035515e00000002415000051a00015e000000000000,
piece 2 3 0x10b0208103 0xfe0871847d489b89a0fa08a0875840000000000000d202900000028352902b08300300a000000000000,
piece 4 3 0x20b0408083 0x8a88a70e58a63528a50e51c10e58a40000000000008a38a20000000878a102b8a089f89e000000000000,
piece 2 3 0x10b0208103 0x24815108a2d21c50ca2d11640860000000000001ba3a00000002cf2ce03a2cd08d000000000000000,
piece 2 3 0x10b0408083 0x10d7590a478c0002fe00a1160002860000000000000db7890000000a178a000789000788000000000000,
piece 1 5 0x8b02100820214083 0xfa4960003550004950003720000000000000000000aa08b0000000233ef00010a000000000000000000,
piece 4 3 0x20b0208103 0x6b9014fd90000800a41a5e006c85b0000000000008ff8fe0000003d98fd02a8fc201489000000000000,
piece 1 3 0x8b0208083 0x4512a82af49c00708b7f40002790000000000000d64d8000000109903025902000120000000000000,
piece 1 5 0x8b02100820214083 0x8a7f908b4f10000ad08b92a0000000000000000002063e90000000fa6831092fb000000000000000000,
piece 3 3 0x18b0208183 0x2ca2cc2a82cb2ca2c92c82c72a80b80000000000000343650000000112c40c50930c621c000000000000,
piece 2 3 0x10b0208103 0x58f58e58d58c20658b0281c60ae4750000000000000db0d200000002a5890000d2000529000000000000,
piece 2 3 0x10b0208103 0x3a53a408a3a30a43a20fa3a10003a00000000000001d90ab00000002a1c100a39d0001d6000000000000,
piece 5 3 0x28b0208283 0x1a60801b60701b60660560460360200000000000099b5ff0000005ff5fe5fd5fc0005fb000000000000,
piece 1 5 0x8b02100820214083 0x45202327f0fa3ac0004510000000000000000000240ff000000000253000275000000000000000000,
piece 1 5 0x8b02100820214083 0xfa11b0000ae02399e0001b600000000000000000010141000000000099d08a372000000000000000000,
piece 2 3 0x10b0408083 0x2b6bd02a5540003620034de00035f0000000000009a19a000000008a99f08a25300a027000000000000,
piece 3 3 0x18b0608083 0x9ae9ad0109ac23f9ab00014723f9aa0000000000009a99a80000002bc9a70cb4591c5458000000000000,
piece 1 3 0x8b0208083 0x3748990001100fa3ea2a88980fa0d600000000000051b15e00000008a15000015e00051a000000000000,
piece 4 3 0x20b0208103 0x64f9d59d49d311600a11c6ea02a9cb0000000000009d29d10000009d09cf00a9ce00a0d2000000000000,
piece 1 3 0x8b0208083 0x1100001b60cc1b50cc11d1b41b30000000000000d60fa0000001b11b00231af00015e000000000000,
piece 4 3 0x20b0208103 0x41a5c71905c60085c50005c40003410000000000005939db0000000005c241610d003184000000000000,
piece 3 3 0x18b0608083 0xc659c06359b0000650003fe0003fa0000000000004243f70000000645990005980003f7000000000000,
piece 2 3 0x10b0208103 0x746b100a6b00036af00011200043200000000000002f6ad0000000006ad02b6ac00034f000000000000,
piece 2 3 0x10b0208103 0x3620000ad00a36108d36000035f0000000000001ba02b00000000028900300a00035d000000000000,
piece 1 5 0x8b02100820214083 0x233eb0003d508b3ea0001030000000000000000002e42f900000027e3e90233e8000000000000000000,
piece 1 5 0x8b02100820214083 0xfa11b0000ae02399e0001b600000000000000000002445000000000099d08a372000000000000000000,
piece 2 5 0x10b02101020414103 0x35f0233552a815e023632000000000000000000114a1600000000353318470b000000000000000000,
piece 2 3 0x10b0208083 0x1c600000b0ae51905e5180a851700000000000002702b0000002065160aa1b00000d2000000000000,
piece 1 5 0x8b0210082021c083 0x27e4260003940faa1e0000ad0000000000000000002e446f00000008aa1d00000008a3cb000000000000,
piece 3 3 0x18b0208183 0x2a82cb2ca2cc2c82c72ca2c92a80b80000000000005c831b0000000c50930112c40c621c000000000000,
piece 1 5 0x8b02100820214083 0x1093ce27e27d08b27a0001100000000000000000002d2a2f00000008b3cc1093cb000000000000000000,
piece 20 3 0xa0b0808283 0x99a99988d99899799699599488d993000000000000a31a3000000099098f98e98d98c98b000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch96_ok : All batch96 := list_sound cert96 (by decide +kernel)
def batch128 := simplify Two.batch128
def cert128 : List Cert := [
piece 2 3 0x10b0208103 0x2b02a00000b08b28508b08a02a1db00000000000018502800000010d00a003002008184000000000000,
piece 2 3 0x10b0208103 0x8b49406ca5e08b11b0000f808b11d00000000000002702b000000029a5d003493003444000000000000,
piece 2 3 0x10b0208083 0x1bf24908b47300802a47247108b41f0000000000009baa7e00000010947008d11610946f000000000000,
piece 1 5 0x8b02100820214083 0xfa0240000ae00010427e1640000000000000000000aa02400000027e0d600076d000000000000000000,
piece 1 5 0x8b02100820214083 0x8a7f908b4f10000ad08b92a0000000000000000002064510000000fa6831092fb000000000000000000,
piece 1 5 0x8b02100820214083 0x3550230ae0fa27a000279000000000000000000206ab9000000000ab8000ab7000000000000000000,
piece 2 3 0x10b0208103 0xb0001c601c96f02396e2a896d0000000000001c7aba00000008d07402996a184525000000000000,
piece 1 3 0x8b0208083 0x1645500001100ae54f0d954e0004510000000000002f61f800000002454c00015e00051a000000000000,
piece 6 3 0x30b0408183 0xd9e20789e100d19007810d0749e00000000000000ed5730000007da9de07f685064011000000000000,
piece 2 3 0x10b0208103 0x5e9090002fe2061112064260a846f0000000000000824440000000ee86908302600a444000000000000,
piece 3 3 0x18b0208083 0x2da2f649cad349cad200006549fad1000000000000ad0acf000000771ace000035773acd000000000000,
piece 2 3 0x10b0208103 0xd92850d908a0033f400011a00000b0000000000000af20400000002a1c1028ad4116184000000000000,
piece 1 5 0x8b02100820214083 0x1040fa10902377f0002790000000000000000000248d60000000005310003ef000000000000000000,
piece 1 5 0x8b02100820214083 0x8a0d90000ad00037208b3e900000000000000000020615d0000000000f90003ef000000000000000000,
piece 3 3 0x18b0208183 0x151a01070a00151098070097072af700000000000016714700000014b8243c337e06337e000000000000,
piece 2 3 0x10b0208103 0x11602e0001250fa08a0000f80fa285000000000000a3791b000000b086ff02b083352b07000000000000,
piece 1 5 0x8b0210082021c083 0xfa0d60000be1095300fa08a00000000000000000002450d00000008a32200000008a27a000000000000,
piece 2 5 0x10b02101020414103 0xb2400046400832600010200000000000000000002ab2300000000a11a0003b9000000000000000000,
piece 2 3 0x10b0208103 0x24b380d9285074b370d908a0240860000000000001cf9390000000005bb0a134902a289000000000000,
piece 3 3 0x18b0208183 0x89fb44b43b422b0b4127ead502377f0000000000000346d2000000011b400e0b3f011b3e000000000000,
piece 2 3 0x10b0208103 0x8d08c08b08a08908806b08706c086000000000000185b5c00000000808307408202a00a000000000000,
piece 2 3 0x10b0208103 0xb66b65109b641162d708b08a08b1c500000000000024824900000008d1160031c20005bb000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000001b12c000000002337227e3e9000000000000000000,
piece 3 3 0x18b0608083 0x3fb6bc6b96bb0c96ba6b96b83fb6b7000000000000b6cb6b0000006b56b40ae6b32066b2000000000000,
piece 1 5 0x8b02100820214083 0x3d30fa4100003d5109b6d0000000000000000000aa0be00000008a66f08a109000000000000000000,
piece 3 3 0x18b0208183 0x37464db75b741b4b74374b731b4b7200000000000003401000000014bb71b70b6f130b6e000000000000,
piece 2 3 0x10b0208103 0x8b35c08b35b00a02611600708b08a00000000000002f0da000000008248003002008358000000000000,
piece 2 3 0x10b0208103 0xdb02934100d3300080980000ad000000000000027b96000000184a36003289000287000000000000,
piece 3 3 0x18b0208183 0x1ae1ad0fa1ac1ab1aa08a1a90fa1a80000000000000650000000000c61a50101a4000092000000000000,
piece 1 3 0x8b0208083 0x2e4a3500011002354f0237140fa3f000000000000051b15e00000027ea3300015e00051a000000000000,
piece 1 5 0x8b02100820224083 0x45100011008a0d90251510000000000000000000241f800000000000000015e00051a000000000000,
piece 6 3 0x30b0408183 0x38838708d3863853841bf38308d382000000000000ba3ba200000037f06914b37e14b37d000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch128_ok : All batch128 := list_sound cert128 (by decide +kernel)
def batch160 := simplify Two.batch160
def cert160 : List Cert := [
piece 2 3 0x10b0408083 0x2abab116518baa577116ba9116ba8000000000000152ba70000000d9ba6ba5ba40004da000000000000,
piece 3 3 0x18b0208183 0x206121206a1064f02564fa0fa0e12100000000000009f21c0000001c9a0d0c50350c6063000000000000,
piece 1 5 0x8b0210082021c083 0x10951e08a51d0003720003ee0000000000000000002d246f00000000000100000000046f000000000000,
piece 2 3 0x10b0208083 0x47e4bc0fa2c90fabb20080270fa27a000000000000bb1bb00000000000af08abb008a27d000000000000,
piece 3 3 0x18b0208183 0xcfbb40cc08a0cebb30ca00a0c931c0000000000000c73fb0000000c530b0110100c50c4000000000000,
piece 2 3 0x10b0408083 0x3504cc0e526e4cb4ca4c94c83c74c7000000000000325bb50000000704c54c44c3024023000000000000,
piece 2 3 0x10b0208103 0x80270d958364f64e0d964d0d964c00000000000010617b0000001bf64a02864902a002000000000000,
piece 1 3 0x8b0208083 0x11027e43127cbc508b54e08b3f00000000000000d60fa000000023244109bc400051a000000000000,
piece 3 3 0x18b0208183 0x2d2b0f2d2b0e9c6b0d164b0cb0bb0a00000000000009f94a000000010ae4037b0900094a000000000000,
piece 6 3 0x30b0608103 0x1e39fd0009fc6b99fb0109fa0109f9000000000000bdabd900000000a9f602b9f500a9f4000000000000,
piece 2 5 0x10b04100820424103 0xfe28500000b0fa08a0fa1c50000000000000000000741c600000000000002b18400300a000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00037208abdb0005a7000000000000000000101ae100000000010a0003f8000000000000000000,
piece 5 3 0x28b0208283 0x1e82301d8228218206b581f01e81e00000000000099b81800000081b81a819818000817000000000000,
piece 3 3 0x18b0208183 0x1fd7090084c001070808b70708b0d8000000000000be2be10000000645c8066666066704000000000000,
piece 2 3 0x10b0408083 0x46e8e502928646e8e402b8e302b2900000000000002851370000006168e00fa8df08d026000000000000,
piece 2 3 0x10b0208103 0x6b08a06b6ea3507c108b08a1bf4c60000000000000af0000000000080830034440741c2000000000000,
piece 2 3 0x10b0208103 0x4fd4fc4fb4fa06b08708b08a1bf07300000000000000547f0000000281b81164f702a00a000000000000,
piece 4 3 0x20b0208203 0x9139119129110089105a190f63c90e0000000000004d100000000020123229d90b79890a000000000000,
piece 2 3 0x10b0408083 0x60087f600800700d7f500000b000000000000027bfa00000010d7f400302a000001000000000000,
piece 15 3 0x78b0608283 0xa49a48a47a46037a4514ba4414ba43000000000000c04c03000000a40a3fa3ea3da3ca3b000000000000,
piece 2 3 0x10b0208103 0x3509860009180283ba00a4e60000ad0000000000000db0000000000009840001560004da000000000000,
piece 1 5 0x8b02100820214083 0x8b08a000c2208a0d900010300000000000000000001a0ae00000000010a00067f000000000000000000,
piece 2 5 0x10b02101020414103 0xb2400046400832600010200000000000000000002ac2b00000000a11a0003b9000000000000000000,
piece 1 5 0x8b02100820214083 0x3d30fa4100003d5109b6d0000000000000000000aabe900000008a66f08a109000000000000000000,
piece 1 5 0x8b02100820214083 0x3550230ae0fa27a000279000000000000000000024c2f000000000ab8000ab7000000000000000000,
piece 2 3 0x10b0208103 0x838f00a1db0d908a0d928500000b0000000000008de8dd0000005c176902a002116184000000000000,
piece 4 3 0x20b0208103 0x18462f18462e62d62c0e562b0001c600000000000062ac500000000005c2000628029627000000000000,
piece 2 5 0x10b02100820414103 0x184c5c000249000c5b0005a700000000000000000008d00000000000a08c00a027000000000000000000,
piece 6 3 0x30b0408183 0x757c7100ac7002b4bf352c6f352c6e0000000000000e100000000007fc6d0c6c6c0c6c6b000000000000,
piece 2 3 0x10b0408083 0xe57c200008d3507c13a97c03c77bf000000000000027c760000006147bc6147bb3747ba000000000000,
piece 2 3 0x10b0408083 0xf80002d60283ba116282525c78000000000000027b8800000002ac770004f100060b000000000000,
piece 1 5 0x8b0210082021c083 0x2790fa41f2a815000011100000000000000000002492a00000008a3cb00000000015d000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch160_ok : All batch160 := list_sound cert160 (by decide +kernel)
def batch192 := simplify Two.batch192
def cert192 : List Cert := [
piece 6 3 0x30b0408183 0x217c8a0a4c8902dc880a457102d13c0000000000008f56850000003fbc87251c86251c85000000000000,
piece 1 3 0x8b0208083 0x2ca6cf0d92f60fa6ce0fa6cd0001030000000000002f651a0000001216ca08a6c90004c0000000000000,
piece 1 3 0x8b0208083 0xae3550fa4966a9b8201db81b80b7f00000000000015000000000001ab7e00067f08a0d6000000000000,
piece 6 3 0x30b0608103 0x1e687c0dc6561e387b01087a0100340000000000001e787800000000a87800a87700a1c7000000000000,
piece 2 5 0x10b02100820414103 0x184c5c000249000c5b0005a700000000000000000003a00a00000000a08c00a027000000000000000000,
piece 6 3 0x30b0208303 0xc3bc3ac39c38c37c36010034524c350000000000000e1b7b000000c32c317dcc30269672000000000000,
piece 3 3 0x18b0208183 0x2ca2cc2a82cb0000c82ca2c92a80b8000000000000034365000000053beb0c50930c621c000000000000,
piece 2 3 0x10b0208103 0x2a8ca9023179023c1f08308d2a81500000000000000af35f0000001844801901cf184116000000000000,
piece 2 3 0x10b0208083 0x87cb11c5cb00000f80fa4960001c6000000000000caf0b70000000000af00052908a023000000000000,
piece 2 3 0x10b0208103 0x1bf4c608b10925872908b38e1097280000000000000af2cd0000007277260087250004da000000000000,
piece 1 3 0x8b0208083 0xae9d91099d800020500011100011000000000000010a9d60000000001500249d600051a000000000000,
piece 1 5 0x8b02100820214083 0x2351408b2450002060000ad0000000000000000001b1d080000000000ff27e512000000000000000000,
piece 2 3 0x10b0408083 0x10dc3d00008d28dc3c008350003be300000000000044035f00000000010508b34e109101000000000000,
piece 1 5 0x8b02100820224083 0x8a0d900011010977e0004510000000000000000002060d600000000000000015e00051a000000000000,
piece 2 3 0x10b0208103 0x3c640cc65b2e4108008113d1ad19000000000000027116000000028d1802834f02a00a000000000000,
piece 6 3 0x30b0608103 0x55b21672b20053b1f0550630551e1000000000000b1ed1b0000001efb1cb1bb1a03a106000000000000,
piece 6 3 0x30b0608103 0xab6011ab5269ab4014ab3011ab2000000000000d24d23000000029aaf1842b1029aae000000000000,
piece 1 5 0x8b02100820214083 0x8b0240006540000ae08a65300000000000000000010102400000008a65208a27e000000000000000000,
piece 2 3 0x10b0408083 0x10d7590a478c0002fe00a1160002860000000000000db7890000000a178a000789000788000000000000,
piece 2 3 0x10b0408083 0xdb1164460a4d2d05ed2c0a4d2b0000000000000274450000000a1c4a0005e40003ef000000000000,
piece 1 5 0x8b02100820214083 0x8b65b00051b0fad330003eb00000000000000000001ad320000000fad310fa322000000000000000000,
piece 2 3 0x10b0208103 0x2a8c2002317908308d023c1f2a81500000000000000af11a0000001901cf184c1e184116000000000000,
piece 12 3 0x60b0608203 0xc19c18c17c16c15c14c13c12269c11000000000000d3dd3c000000c0ec0d299c0cc0bc0a000000000000,
piece 2 3 0x10b0208103 0x8d42d0fa6ea0febf20fa08a00024900000000000002f0000000000e372c02b08300a027000000000000,
piece 2 5 0x10b0210102041c103 0x35a400042600011100000b00000000000000000008d00200000000086900000000a027000000000000,
piece 1 3 0x8b0208083 0xcc8990001100d93ea0d90d60a889800000000000035515e00000002415000051a00015e000000000000,
piece 2 3 0x10b0208103 0x8d34108b0d62ca0d608bbf408b0d800000000000002f1150000000030af00a002008529000000000000,
piece 2 3 0x10b0208103 0x81980001991160030000ad00000b000000000000005d4a00000000300a00aaf6000287000000000000,
piece 2 3 0x10b0208103 0xafdd1f27ed1e00a11627ec1f27e51b0000000000001c7026000000029026184869184059000000000000,
piece 1 5 0x8b0210082021c083 0x27e4260003940faa1e0000ad0000000000000000002e402400000008aa1d00000008a3cb000000000000,
piece 2 3 0x10b0208103 0xd91c500a4e700a4e60d908a0240860000000000000271160000004e50e402a4442194e4000000000000,
piece 10 3 0x50b0408283 0xcc4cc3cc2cc1cc0cbfcbecbd46ecbc000000000000d58d57000000c3ecb9cb8cb7000cb6000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch192_ok : All batch192 := list_sound cert192 (by decide +kernel)
def batch224 := simplify Two.batch224
def cert224 : List Cert := [
piece 1 5 0x8b0210082021c083 0xfa0d60000be1095300fa08a00000000000000000002445000000008a32200000008a27a000000000000,
piece 1 3 0x8b0208083 0x11cd5e0001100001b60fa11d023b8100000000000065fce000000008a1b008ad5d00015e000000000000,
piece 3 3 0x18b0208183 0x25866b0a866a16608a0a86690a800a000000000000d6031b00000024f66625166525121c000000000000,
piece 1 3 0x8b0208083 0x2e4b5b0003d5109584000279023b5a00000000000051b39400000027ea1100025308b023000000000000,
piece 1 5 0x8b02100820214083 0x8b08a000c2208a0d900010300000000000000000010139400000000010a00067f000000000000000000,
piece 3 3 0x18b0608083 0xd74d7303731c1954ab6fbd7214b259000000000000d71d70000000d6fd6ed6dd6c2d2d6b000000000000,
piece 2 3 0x10b0208103 0x19a8c0002d6023a8b023a8a2a827700000000000017aa86000000184a87029a86184026000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00037208abdb0005a700000000000000000010100000000000010a0003f8000000000000000000,
piece 2 3 0x10b0208103 0x1bf02f0002d61660d60fa0d60fa0d800000000000044b02a00000002a0020a10af02b115000000000000,
piece 2 3 0x10b0208103 0x11c5a00d92850d908a11c08a67702900000000000097dd7f00000002a1c10a11b900a003000000000000,
piece 4 3 0x20b0408083 0x1160023e016c0004050ee9b80003c000000000000055aa9e00000002d9b602a459000401000000000000,
piece 3 3 0x18b0608083 0x57006456f06456e00056d07c56c000000000000d82d810000005695680244f10d9567000000000000,
piece 3 3 0x18b0608083 0x1477d77877c77b77a498779778777000000000000d8bd8a0000002e4774773772771770000000000000,
piece 2 3 0x10b0208103 0x286f10039240002490009180000ad000000000000440b9600000002a9220001560004da000000000000,
piece 6 3 0x30b0408183 0x4d576310d7ac10d7ab7aa7a90e57a800000000000084145c00000017f7a70117a60007a5000000000000,
piece 3 3 0x18b0608083 0x241c4f241d540c624114bd53241872000000000000d52da8000000024d500d9d4f024546000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000002e4d3200000002337227e3e9000000000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000002e4d3200000002337227e3e9000000000000000000,
piece 2 3 0x10b0208103 0x2da08a37408a6145a81bf11528300200000000000044002b00000003f8fb35018500a00a000000000000,
piece 4 3 0x20b0208103 0x9c6d15d14d139c6d1211600a070d11000000000000404db0000000074d0ecc0d0d201201000000000000,
piece 3 3 0x18b0208183 0x2ca2c92ca2cc000147a27bd82a80b8000000000000034010000000d66d650c5d64011010000000000000,
piece 1 5 0x8b02100820214083 0xfa3e90000be0237f40003940000000000000000000aa4b600000008a08a000245000000000000000000,
piece 1 5 0x8b02100820214083 0xfa6fc0001b6023dc40000ad0000000000000000000aa38b0000000003f80003ef000000000000000000,
piece 6 3 0x30b0408183 0xd01d0000acff4b3cfe02bcfd02b326000000000000712000000000010cfa0c60c90c6cf9000000000000,
piece 2 3 0x10b0408083 0x3b6302bb62000b61083b600002fe0000000000000dbdcb000000000b5e00ab5d000788000000000000,
piece 3 3 0x18b0208183 0x702cc1512cb0000c80702c91510b8000000000000034365000000d596480ea09306321c000000000000,
piece 1 5 0x8b02100820214083 0xfa3e90000be0237f40003940000000000000000001012d900000008a08a000245000000000000000000,
piece 4 3 0x20b0208103 0x9e9db9766db88a818d2a8db702935f0000000000009d2dd100000000adb500adb400a1c2000000000000,
piece 2 3 0x10b0208103 0x294f50d96ea0d908a0706e90000f800000000000024800000000011608341a6e602a027000000000000,
piece 2 3 0x10b0208083 0x1bf9bf27e9be2a85120259bd0089bc000000000000de7de60000000299bb08702508a023000000000000,
piece 1 3 0x8b0208083 0x8b2450fa43e20634108b92a0002790000000000000d653100000008aa111090b8000120000000000000,
piece 3 3 0x18b0208183 0x2a8a012caa009ff5db2ca0972a80980000000000005c81470000000536650116d20c637e000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch224_ok : All batch224 := list_sound cert224 (by decide +kernel)
def batch256 := simplify Two.batch256
def cert256 : List Cert := [
piece 6 3 0x30b0408183 0xa1aa1ca1aa1ba1a62d3c572789b343000000000000712dec000000195a180c906442223f000000000000,
piece 2 3 0x10b0208103 0xa4c2902bc283c5c270000ad3c5c260000000000000db2480000007271a300015600a00a000000000000,
piece 2 3 0x10b0408083 0x3a44902b4480294470000db02b44600000000000002f00000000018444500a4440003ef000000000000,
piece 1 5 0x8b02100820214083 0xfa6fc0001b6023dc40000ad000000000000000000101df30000000003f80003ef000000000000000000,
piece 1 5 0x8b02100820214083 0x8b65b00051b0fad330003eb0000000000000000001010000000000fad310fa322000000000000000000,
piece 12 3 0x60b0608203 0xda5da4da3da2c32da1013da0d9fd9e000000000000d9de02000000732d9baa9d9aaa9d99000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch256_ok : All batch256 := list_sound cert256 (by decide +kernel)
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem good : All keys := by
  have hkeys : keys = batch0 ++ (batch32 ++ (batch64 ++ (batch96 ++ (batch128 ++ (batch160 ++ (batch192 ++ (batch224 ++ (batch256)))))))) := by
    simp only [keys, Two.groups, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl
  rw [hkeys]; exact join batch0_ok (join batch32_ok (join batch64_ok (join batch96_ok (join batch128_ok (join batch160_ok (join batch192_ok (join batch224_ok (batch256_ok))))))))
end J.Cut.Ordered.Two.Affine.Packets
namespace J.Pack
variable {m r x : ℕ}
theorem code_add (L : ℕ) (x y : Vec m) :
    code L x + code L y = code L (fun i => x i + y i) := by
  simp only [code, add_mul, Finset.sum_add_distrib]
theorem code_sub (L : ℕ) (x y : Vec m) (h : ∀ i, y i ≤ x i) :
    code L x - code L y = code L (fun i => x i - y i) := by
  apply Nat.sub_eq_of_eq_add
  rw [code_add]
  simp only [Nat.sub_add_cancel (h _)]
theorem guard (u v : ℕ) (hu : u < 2^r) (hv : v < 2^r) :
    ((u + (2^r-v)) &&& (2^r+v-u) &&& 2^r) = (if u = v then 1 else 0) * 2^r := by
  by_cases eq : u = v
  · rw [eq,if_pos rfl, Nat.add_sub_of_le hv.le, Nat.add_sub_cancel, Nat.and_self,
      Nat.and_self, one_mul]
  · rw [if_neg eq, zero_mul]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases same : r = i
    · subst i
      rcases lt_or_gt_of_ne eq with a|a
      · rw [Nat.testBit_lt_two_pow (show u + (2^r-v) < 2^r by omega), Bool.false_and,
          Bool.false_and]
      · rw [Nat.testBit_lt_two_pow (show 2^r+v-u < 2^r by omega), Bool.and_false,
          Bool.false_and]
    · rw [decide_eq_false same, Bool.and_false]
def hits (m A x w : ℕ) : ℕ :=
  let B := spread (A*2) m
  ((w+B*(A-x)) &&& (B*(A+x)-w) &&& (B*A)) / A
theorem hits_code (v : Vec m) (hv : ∀ i, v i < 2^r) (hx : x < 2^r) :
    hits m (2^r) x (code (2^(r+1)) v) = code (2^(r+1)) (fun i => if v i = x then 1 else 0) := by
  have h1 (i) : v i + (2^r-x) < 2^(r+1) := by rw [pow_succ]; have := hv i; omega
  have h2 (i) : 2^r+x-v i < 2^(r+1) := by rw [pow_succ]; omega
  have h3 : 2^r < (2:ℕ)^(r+1) := by rw [pow_succ]; have : 0 < (2:ℕ)^r := (by positivity); omega
  rw [hits,← pow_succ,← code_const,← code_const,← code_const,code_add,
    code_sub _ _ _ (fun i => (hv i).le.trans (Nat.le_add_right _ _)),
    code_and _ _ h1 h2, code_and _ _ (fun i => Nat.and_lt_two_pow _ (h2 i)) (fun _ => h3)]
  simp only [guard _ _ (hv _) hx]
  apply Nat.div_eq_of_eq_mul_right (by positivity)
  simp only [code, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem code_bound {R b : ℕ} (pos : 0 < R) (low : 2*b < R)
    (v : Vec m) (hv : ∀ i, v i ≤ b) :
    2 * code R v < R^m := by
  have h := code_small pos (fun i => 2 * v i)
    (fun i => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hv i)) low)
  simpa only [code,Finset.mul_sum,mul_assoc] using h
end J.Pack
namespace J.Pack
open Finset
variable {m r x : ℕ}
def at7 (h : Fin m) (i : Fin 7) : Fin (m*7) := ⟨h.val*7+i.val,by omega⟩
theorem code_blocks (L : ℕ) (u : Vec (m*7)) :
    code L u = code (L^7) (fun h => code L (fun i : Fin 7 => u (at7 h i))) := by
  symm
  simp only [code,Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  apply Finset.sum_bij (fun p _ => at7 p.1 p.2)
  · exact fun _ _ => mem_univ _
  · rintro ⟨h,i⟩ _ ⟨j,k⟩ _ eq
    have a := congrArg Fin.val eq
    simp only [at7] at a
    exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  · intro i _
    exact ⟨(⟨i.val / 7,by omega⟩,⟨i.val % 7,by omega⟩),mem_univ _,
      Fin.ext (by simp only [at7]; omega)⟩
  · intro p _
    simp only [at7, pow_add, mul_assoc]
    rw [mul_comm (L^p.2.val),← pow_mul,Nat.mul_comm 7 p.1.val]
def total (m L w : ℕ) := ∑ i : Fin 7, gather (L^7) m L i.val w
theorem total_code (v : Vec (m*7)) (hv : ∀ i, v i < 2^r) :
    total m (2^r) (code (2^r) v) =
      code ((2^r)^7) (fun h => ∑ i : Fin 7, v (at7 h i)) := by
  rw [total, code_blocks]
  simp_rw [gather_code (fun h i => v (at7 h i)) (fun _ _ => hv _)]
  simp only [code,Finset.sum_mul]
  rw [Finset.sum_comm]
def indices (u : Vec (m*7)) (x : ℕ) (h : Fin m) :=
  univ.filter (fun i : Fin 7 => u (at7 h i) = x)
theorem total_hits (u : Vec (m*7)) (hu : ∀ i, u i < 2^r) (hx : x < 2^r) :
    total m (2^(r+1)) (hits (m*7) (2^r) x (code (2^(r+1)) u)) =
      code ((2^(r+1))^7) (fun h => (indices u x h).card) := by
  have lo : 1 < (2:ℕ)^(r+1) := by exact one_lt_pow₀ (by decide) (by omega)
  rw [hits_code _ hu hx,total_code _ (fun i => by split <;> omega)]
  simp only [indices,card_filter]
end J.Pack
namespace J.Pack
variable {m r x t : ℕ}
def threshold (m A t w : ℕ) : ℕ :=
  let M := spread (A*2) m
  (w + M * (A-t)) &&& (M*A)
theorem threshold_code (u : Vec m) (hu : ∀ i, u i < 2^r) (ht : t ≤ 2^r) :
    threshold m (2^r) t (code (2^(r+1)) u) =
    code (2^(r+1)) (fun i => if t ≤ u i then 2^r else 0) := by
  have h1 (i) : u i + (2^r-t) < 2^(r+1) := by rw [pow_succ]; have := hu i; omega
  have h2 : 2^r < (2:ℕ)^(r+1) := by rw [pow_succ]; have : 0 < (2:ℕ)^r := (by positivity); omega
  rw [threshold,← pow_succ,← code_const,← code_const,code_add,code_and _ _ h1 (fun _ => h2)]
  apply congrArg (code _)
  funext i
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases eq : r = j
  · subst j
    rw [decide_eq_true rfl,Bool.and_true]
    have := hu i
    split
    · rw [show u i + (2^r-t) = 2^r + (u i - t) by omega,
        Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega),Nat.testBit_two_pow_self]
      rfl
    · rw [Nat.testBit_lt_two_pow (by omega),Nat.zero_testBit]
  · rw [decide_eq_false eq,Bool.and_false]
    split
    · exact (Nat.testBit_two_pow_of_ne eq).symm
    · exact (Nat.zero_testBit _).symm
def mask (m A x t w : ℕ) : ℕ :=
  threshold m ((A*2)^7/2) t (total m (A*2) (hits (m*7) A x w))
theorem mask_code (u : Vec (m*7)) (hu : ∀ i, u i < 2^r) (hx : x < 2^r) (ht : t ≤ 7) :
    mask m (2^r) x t (code (2^(r+1)) u) =
      code ((2^(r+1))^7) (fun h => if t ≤ (indices u x h).card then (2^(r+1))^7/2 else 0) := by
  let k := (r+1)*7 - 1
  have eq : ((2:ℕ)^(r+1))^7 = 2^(k+1) := by
    rw [← pow_mul,show (r+1)*7 = k+1 by dsimp [k]; omega]
  have h : 7 < (2:ℕ)^k :=
    lt_of_lt_of_le (show 7 < (2:ℕ)^3 by decide)
      (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega))
  have low (j) : (indices u x j).card < 2^k := lt_of_le_of_lt
    (by simpa only [Fintype.card_fin] using Finset.card_le_univ (indices u x j)) h
  rw [mask, ← pow_succ,total_hits u hu hx,eq,show (2:ℕ)^(k+1)/2 = 2^k by
    rw [pow_succ,Nat.mul_div_cancel _ (by decide)]]
  exact threshold_code _ low (ht.trans h.le)
end J.Pack
namespace J.Pack
variable {m n r x : ℕ}
theorem prefix_code (L : ℕ) (pos : 0 < L) (u : Vec (m+n)) (hu : ∀ i, u i < L) :
    code L u % L^m = code L (fun i => u (Fin.castAdd n i)) := by
  have split : code L u =
      code L (fun i => u (Fin.castAdd n i)) +
      code L (fun i => u (Fin.natAdd m i)) * L^m := by
    simp only [code, Fin.sum_univ_add, Fin.val_castAdd, Fin.val_natAdd, pow_add,Finset.sum_mul]
    apply congrArg (_ + ·)
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [split,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (code_small pos _ (fun i => hu _))]
theorem mask_exists (u : Vec (m*7)) (hu : ∀ i, u i < 2^r) (hx : x < 2^r) :
    mask m (2^r) x 1 (code (2^(r+1)) u) =
      code ((2^(r+1))^7) (fun h =>
        if ∃ i, u (at7 h i) = x then (2^(r+1))^7/2 else 0) := by
  rw [mask_code u hu hx (by decide)]
  simp only [indices, Finset.one_le_card, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and]
theorem mask_twice (u : Vec (m*7)) (hu : ∀ i, u i < 2^r) (hx : x < 2^r) :
    mask m (2^r) x 2 (code (2^(r+1)) u) =
      code ((2^(r+1))^7) (fun h =>
        if ∃ i j, i ≠ j ∧ u (at7 h i) = x ∧ u (at7 h j) = x then (2^(r+1))^7/2 else 0) := by
  rw [mask_code u hu hx (by decide)]
  apply congrArg (code _)
  funext h
  have eq : 2 ≤ (indices u x h).card ↔
      ∃ i j, i ≠ j ∧ u (at7 h i) = x ∧ u (at7 h j) = x := by
    change 1 < (indices u x h).card ↔ _
    simp only [indices, Finset.one_lt_card_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [and_comm,and_left_comm]
  simp only [eq]
end J.Pack
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def pack : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 8*pack xs
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem pack_lt {L : List ℕ} (h : ∀ x ∈ L, x < 8) : pack L < 8^L.length := by
  induction L with
  | nil => decide
  | cons x L ih =>
    have a := h x (by simp)
    have b := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [pack,List.length_cons,pow_succ]
    omega
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem pack_get {L : List ℕ} (h : ∀ x ∈ L, x < 8) {k : ℕ} (hk : k < L.length) :
    coord (pack L) k = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x L ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [coord,pack,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,← ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) (by simpa using hk)]
      simp only [coord,pack,Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_succ 3 k,pow_add,Nat.mul_comm _ (2^3),← Nat.div_div_eq_div_mul]
      have e : (x + 8 * pack L) / 2^3 = pack L := by omega
      rw [e]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem union_exists {f : ℕ → ℕ} {n j : ℕ} (b : (union f n).testBit j = true) :
    ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [union] at b
  | succ n ih =>
    rw [union,Nat.testBit_or,Bool.or_eq_true] at b
    rcases b with e|e
    · obtain ⟨i,hi,h⟩ := ih e
      exact ⟨i,by omega,h⟩
    exact ⟨n,by omega,e⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def Increases (p s : ℕ) :=
  ∀ i < 5, ∀ j < 5, i < j → coord p i < coord p j → coord s i < coord s j
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem increases_mask {p s : ℕ} (h : Increases p s) : ups p &&& ups s = ups p := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [Nat.testBit_and]
  by_cases b : (ups p).testBit r = true
  · have z : (ups s).testBit r = true := by
      obtain ⟨i,hi,k⟩ := union_exists b
      obtain ⟨j,hj,w⟩ := union_exists k
      split at w
      · rename_i e
        apply union_mem hi
        apply union_mem hj
        rw [if_pos ⟨e.1,h _ hi _ hj e.1 e.2⟩]
        exact w
      simp at w
    rw [b,z]; decide
  simp [b]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem enumerate_mem {p s : ℕ} {P S : List ℕ}
    (hp : p ∈ P) (hs : s ∈ S) (h : Increases p s) :
    p+32768*s ∈ enumerate P S :=
  List.mem_flatMap.mpr ⟨s,hs,List.mem_filterMap.mpr ⟨p,hp,if_pos (increases_mask h)⟩⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def rankTag (t i : ℕ) := if t < i then i-1 else i
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
def complete (t : ℕ) (L : List ℕ) :=
  (List.range 5).permutations'.all fun xs => L.contains (pack (xs.map (rankTag t)))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem complete_mem {t : ℕ} {L : List ℕ} (h : complete t L = true) {xs : List ℕ}
    (p : xs.Perm (List.range 5)) : pack (xs.map (rankTag t)) ∈ L := by
  have b := List.all_eq_true.mp h xs (List.mem_permutations'.mpr p)
  exact List.contains_iff_mem.mp b
structure Atlas (G : GraphTable) (t : ℕ) (P S : List ℕ) : Prop where
  ok : G.Sound
  pp : complete 5 P = true
  ss : complete t S = true
  table : (List.range G.n).map G.get = enumerate P S
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16384 in
theorem Atlas.find {G : GraphTable} {t : ℕ} {P S : List ℕ} (A : Atlas G t P S)
    {p s : List ℕ} (hp : p.Perm (List.range 5)) (hs : s.Perm (List.range 5))
    (inc : Increases (pack p) (pack (s.map (rankTag t)))) :
    ∃ i < G.n, G.get i = pack p + 32768*pack (s.map (rankTag t)) := by
  have e : p.map (rankTag 5) = p := by
    refine (List.map_congr_left ?_).trans (List.map_id p)
    intro j hj
    have w := List.mem_range.mp (hp.mem_iff.mp hj)
    exact if_neg (by omega)
  have pp := complete_mem A.pp hp
  rw [e] at pp
  have m := enumerate_mem pp (complete_mem A.ss hs) inc
  rw [← A.table] at m
  obtain ⟨i,hi,z⟩ := List.mem_map.mp m
  exact ⟨i,List.mem_range.mp hi,z⟩
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection Function Finset GraphTable
open scoped Classical
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def Side.Uses (a : Side) (P : Fam) (h : H) := P h 5 = a.u ∧ P h 6 = a.v
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def Side.Ends (a : Side) (S : Fam) (h : H) :=
  S h 5 = (if a.outer then 6 else 5) ∧ S h 6 = (if a.outer then 5 else 6)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem fill_spec (a : Side) (ne : a.u ≠ a.v) :
    (∀ i j : Fin 5, i < j → a.fill i.val < a.fill j.val) ∧
    (∀ x : I, x ≠ a.u → x ≠ a.v → ∃ i : Fin 5, a.fill i.val = x.val) := by
  have spec : ∀ u v : I, u ≠ v →
      (∀ i j : Fin 5, i < j → (Side.mk u v true).fill i.val < (Side.mk u v true).fill j.val) ∧
      (∀ x : I, x ≠ u → x ≠ v → ∃ i : Fin 5, (Side.mk u v true).fill i.val = x.val) := by
    decide +kernel
  exact spec a.u a.v ne
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def start (i : Fin 5) : I := ⟨i.val,by omega⟩
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem start_inj : Injective start := fun i j e => Fin.ext (show (start i).val = (start j).val from congrArg Fin.val e)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
def seq5 (σ : Equiv.Perm (Fin 5)) := List.ofFn fun i => (σ i).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem seq_perm (σ : Equiv.Perm (Fin 5)) : (seq5 σ).Perm (List.range 5) := by
  have e : List.ofFn (@Fin.val 5) = List.range 5 := by decide
  rw [← e]
  exact σ.ofFn_comp_perm Fin.val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem seq_get (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    coord (pack (seq5 σ)) i.val = (σ i).val := by
  have b : ∀ x ∈ seq5 σ, x < 8 := fun _ hx => (List.mem_range.mp
    ((seq_perm σ).mem_iff.mp hx)).trans (by decide)
  rw [pack_get b (k:=i.val) (by simpa only [seq5,List.length_ofFn] using i.isLt)]
  fin_cases i <;> rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem tag_get (σ : Equiv.Perm (Fin 5)) (t : ℕ) (i : Fin 5) :
    coord (pack ((seq5 σ).map (rankTag t))) i.val = rankTag t (σ i).val := by
  have b : ∀ x ∈ (seq5 σ).map (rankTag t), x < 8 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have w := List.mem_range.mp ((seq_perm σ).mem_iff.mp hy)
    unfold rankTag
    split <;> omega
  rw [pack_get b (k:=i.val) (by simp [seq5])]
  fin_cases i <;> rfl
variable {G : GraphTable} {t : ℕ} {CP CS : List ℕ}
    {P S : Fam} {R C U : Seq}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem mark_lt (h : Profile P S t) {i j : I} (l : merge t i < merge t j) :
    mark t i < mark t j := by
  have f : ∀ (u : Fin 6) (x y : I), u.val ≠ 4 →
      merge u.val x < merge u.val y → mark u.val x < mark u.val y := by decide +kernel
  have ht := h.shape
  exact f ⟨t,by omega⟩ i j (show t ≠ 4 by omega) l
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem side_perm {a : Side} {h : H} (ha : a.Uses P h) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i, a.fill (σ i).val = (P h (start i)).val := by
  have ns : a.u ≠ a.v := by rw [← ha.1,← ha.2]; exact (P h).injective.ne (by decide)
  have f (i : Fin 5) : ∃ j : Fin 5, a.fill j.val = (P h (start i)).val := by
    apply (fill_spec a ns).2
    · rw [← ha.1]; exact (P h).injective.ne (show start i ≠ (5 : I) by fin_cases i <;> decide)
    rw [← ha.2]; exact (P h).injective.ne (show start i ≠ (6 : I) by fin_cases i <;> decide)
  choose σ eq using f
  have inj : Injective σ := by
    intro i j e
    apply start_inj
    apply (P h).injective
    apply Fin.ext
    rw [← eq,← eq,e]
  exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp inj),eq⟩
structure Represents (a : Side) (P S : Fam) (t x : ℕ) (h : H) : Prop where
  uses : a.Uses P h
  ends : a.Ends S h
  columns : ∀ i : Fin 5, a.fill (col x i.val) = (P h (start i)).val
  symbols : ∀ i : Fin 5, sym x i.val = (mark t (S h (start i))).val
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem Atlas.locate (A : Atlas G t CP CS) (d : Deck 5 P S R C U) (pr : Profile P S t)
    {a : Side} {h : H} (ha : a.Uses P h) (hs : a.Ends S h) :
    ∃ u < G.n, Represents a P S t (G.get u) h := by
  obtain ⟨σ,eq⟩ := side_perm ha
  let τ := d.s h
  have lab (i : Fin 5) : rankTag t (τ i).val = (mark t (S h (start i))).val := by
    have b := (d.stable h (start i)).mpr i.isLt
    rw [mark,dif_pos b]
    rfl
  have inc : Increases (pack (seq5 σ)) (pack ((seq5 τ).map (rankTag t))) := by
    intro i hi j hj l lt
    let x : Fin 5 := ⟨i,hi⟩
    let y : Fin 5 := ⟨j,hj⟩
    have w : σ x < σ y := by rw [Fin.lt_def,← seq_get,← seq_get]; exact lt
    have ns : a.u ≠ a.v := by rw [← ha.1,← ha.2]; exact (P h).injective.ne (by decide)
    have q := (fill_spec a ns).1 _ _ w
    rw [eq,eq] at q
    have p := mark_lt pr (pr.inc h h (start x) (start y) hi hj
      (show start x ≤ start y from Nat.le_of_lt l) (Fin.le_def.mpr q.le)
      (.inl (start_inj.ne (show x ≠ y from (show x < y from l).ne))))
    rw [tag_get τ t x,tag_get τ t y,lab,lab]
    exact p
  obtain ⟨u,hu,f⟩ := A.find (seq_perm σ) (seq_perm τ) inc
  have hbound : pack (seq5 σ) < 32768 := by
    have b := pack_lt (L:=seq5 σ) (fun _ hx =>
      (List.mem_range.mp ((seq_perm σ).mem_iff.mp hx)).trans (by decide))
    have len : (seq5 σ).length = 5 := List.length_ofFn
    rw [len] at b
    exact b
  have l : G.get u % 32768 = pack (seq5 σ) := by rw [f]; omega
  have r : G.get u / 32768 = pack ((seq5 τ).map (rankTag t)) := by rw [f]; omega
  refine ⟨u,hu,ha,hs,?_,?_⟩
  · intro i; rw [col,l,seq_get,eq]
  intro i; rw [sym,r,tag_get,lab]
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection Function Finset GraphTable
open scoped Classical
structure Cross (a b : Side) (m : ℕ) : Prop where
  bound : ValidMap m
  le : ∀ i < 5, ∀ j < 5, level m i ≤ 2*j+1 ↔ a.fill i ≤ b.fill j
  ge : ∀ i < 5, ∀ j < 5, 2*j+1 ≤ level m i ↔ b.fill j ≤ a.fill i
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem Cross.self (a : Side) (ne : a.u ≠ a.v) : Cross a a localMap := by
  have t : ∀ i : Fin 5, level localMap i.val = 2*i.val+1 := by decide
  have f : StrictMono (fun i : Fin 5 => a.fill i.val) := fun i j lt => (fill_spec a ne).1 i j lt
  have ord (i j : Fin 5) : a.fill i.val ≤ a.fill j.val ↔ i ≤ j := f.le_iff_le
  refine ⟨local_valid,?_,?_⟩
  · intro i hi j hj
    rw [t ⟨i,hi⟩,ord ⟨i,hi⟩ ⟨j,hj⟩]
    change 2*i+1 ≤ 2*j+1 ↔ i ≤ j
    omega
  intro i hi j hj
  rw [t ⟨i,hi⟩,ord ⟨j,hj⟩ ⟨i,hi⟩]
  change 2*j+1 ≤ 2*i+1 ↔ j ≤ i
  omega
variable {G : GraphTable} {P S : Fam} {t m x y : ℕ} {a b : Side} {h k : H}
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem Represents.cross (pr : Profile P S t) (ab : Cross a b m)
    (p : Represents a P S t x h) (q : Represents b P S t y k)
    (cx : ∀ r < 5, col x r < 5) (cy : ∀ r < 5, col y r < 5) : Related x y m := by
  intro i hi j hj
  let r : Fin 5 := ⟨i,hi⟩
  let z : Fin 5 := ⟨j,hj⟩
  have le := ab.le _ (cx i hi) _ (cy j hj)
  have ge := ab.ge _ (cx i hi) _ (cy j hj)
  rw [p.columns r,q.columns z] at le ge
  rw [compatible,p.symbols r,q.symbols z]
  split
  · rename_i e
    have d : r = z := Fin.ext e.1
    have f : P h (start r) = P k (start z) :=
      Fin.ext (le_antisymm (le.mp e.2.le) (ge.mp e.2.ge))
    rw [d] at f ⊢
    have w := (markMerge pr.shape).mpr (pr.same h k (start z) hj f)
    exact beq_iff_eq.mpr (congrArg Fin.val w)
  rename_i ne
  split
  · rename_i e
    have u : start r ≠ start z ∨ P h (start r) ≠ P k (start z) := by
      by_contra! he
      apply ne
      exact ⟨congrArg Fin.val (start_inj he.1),
        le_antisymm (le.mpr (congrArg Fin.val he.2).le) (ge.mpr (congrArg Fin.val he.2).ge)⟩
    exact decide_eq_true (mark_lt pr (pr.inc h k (start r) (start z) hi hj e.1 (le.mp e.2) u))
  split
  · rename_i e
    have u : start z ≠ start r ∨ P k (start z) ≠ P h (start r) := by
      by_contra! he
      apply ne
      exact ⟨congrArg Fin.val (start_inj he.1.symm),
        le_antisymm (le.mpr (congrArg Fin.val he.2).ge) (ge.mpr (congrArg Fin.val he.2).le)⟩
    exact decide_eq_true (mark_lt pr (pr.inc k h (start z) (start r) hj hi e.1 (ge.mp e.2) u))
  rfl
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem col_lt (ok : G.Sound) {u : ℕ} (hu : u < G.n) :
    ∀ r < 5, col (G.get u) r < 5 := by
  have hr := ok.rows
  simp only [checkRows,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq] at hr
  exact fun _ h' => (hr u hu _ h').1.1
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem Represents.unique (pr : Profile P S t)
    (p : Represents a P S t x h) (q : Represents a P S t x k) : h = k := by
  apply pr.distinct
  intro i hi
  exact Fin.ext ((p.columns ⟨i.val,hi⟩).symm.trans (q.columns ⟨i.val,hi⟩))
structure Batch (G : GraphTable) (P S : Fam) (t : ℕ) (a : Side) (L : List ℕ) : Prop where
  clique : G.Clique L
  sound : ∀ i ∈ L, ∃ h, Represents a P S t (G.get i) h
  total : ∀ h, a.Uses P h → ∃ i ∈ L, Represents a P S t (G.get i) h
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem Batch.related (pr : Profile P S t) (ok : G.Sound) (ab : Cross a b m)
    {L R : List ℕ} (l : Batch G P S t a L) (r : Batch G P S t b R) :
    ∀ i ∈ L, ∀ j ∈ R, Related (G.get i) (G.get j) m := by
  intro i hi j hj
  obtain ⟨h,u⟩ := l.sound i hi
  obtain ⟨k,v⟩ := r.sound j hj
  exact u.cross pr ab v (col_lt ok (l.clique.bounds i hi)) (col_lt ok (r.clique.bounds j hj))
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem Atlas.group {CP CS : List ℕ} {X Y Z : Seq} (A : Atlas G t CP CS)
    (d : Deck 5 P S X Y Z) (pr : Profile P S t) (ne : a.u ≠ a.v)
    (ends : ∀ h, a.Uses P h → a.Ends S h) :
    ∃ L, Batch G P S t a L ∧ L.length = (univ.filter (a.Uses P)).card := by
  let T := univ.filter (a.Uses P)
  have hit (h : H) (hh : h ∈ T) : ∃ i < G.n, Represents a P S t (G.get i) h :=
    A.locate d pr (mem_filter.mp hh).2 (ends h (mem_filter.mp hh).2)
  choose f bound repr using hit
  let g (h : H) := if hh : h ∈ T then f h hh else 0
  have info (h : H) (hh : h ∈ T) : g h < G.n ∧ Represents a P S t (G.get (g h)) h := by
    rw [show g h = f h hh from dif_pos hh]
    exact ⟨bound h hh,repr h hh⟩
  have inj : Set.InjOn g (↑T) := by
    intro h hh k hk e
    have z := (info h hh).2
    rw [e] at z
    exact z.unique pr (info k hk).2
  let L := (T.image g).sort (· ≥ ·)
  have desc : L.Pairwise (· > ·) := (sortedGT_sort (T.image g)).pairwise
  have vertexInfo (i : ℕ) (hi : i ∈ L) : i < G.n ∧ ∃ h, Represents a P S t (G.get i) h := by
    obtain ⟨h,hh,rfl⟩ := mem_image.mp ((mem_sort _).mp hi)
    exact ⟨(info h hh).1,h,(info h hh).2⟩
  refine ⟨L,⟨⟨desc,fun i hi => (vertexInfo i hi).1,?_⟩,fun i hi => (vertexInfo i hi).2,?_⟩,?_⟩
  · intro i hi j hj
    obtain ⟨h,u⟩ := (vertexInfo i hi).2
    obtain ⟨k,v⟩ := (vertexInfo j hj).2
    exact u.cross pr (Cross.self a ne) v (col_lt A.ok (vertexInfo i hi).1)
      (col_lt A.ok (vertexInfo j hj).1)
  · intro h hh
    have tmem : h ∈ T := mem_filter.mpr ⟨mem_univ _,hh⟩
    exact ⟨g h,(mem_sort _).mpr (mem_image_of_mem g tmem),(info h tmem).2⟩
  exact (length_sort _).trans (card_image_of_injOn inj)
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection Function Finset GraphTable
open scoped Classical
variable {a b : Side} {v t : ℕ} {P S : Fam} {h : H}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem Represents.cell (r : Represents a P S t v h) (i : I) :
    a.cell v i.val = (P h i).val + 8*(mark t (S h i)).val := by
  by_cases hi : i.val < 5
  · rw [Side.cell,if_pos hi,r.columns ⟨i.val,hi⟩,r.symbols ⟨i.val,hi⟩]
    rfl
  rcases last_two i (le_of_not_gt hi) with rfl | rfl
  · rw [r.uses.1,r.ends.1]
    cases e : a.outer <;> simp [Side.cell,e,mark]
  rw [r.uses.2,r.ends.2]
  cases e : a.outer <;> simp [Side.cell,e,mark]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem digits_lt {L : List ℕ} {w : ℕ} (h : ∀ x ∈ L, x < 2^w) :
    digits w L < 2^(w * L.length) := by
  induction L with
  | nil => simp [digits]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun u hu => h _ (List.mem_cons_of_mem _ hu))
    rw [digits,List.length_cons,Nat.mul_succ,pow_add,mul_comm (2^(w*xs.length)) _]
    have d := Nat.mul_le_mul_left (2^w) b
    calc x + 2^w * digits w xs < 2^w + 2^w * digits w xs := Nat.add_lt_add_right a _
         _ = 2^w * (digits w xs + 1) := by ring
         _ ≤ _ := d
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem digits_get {L : List ℕ} {w k : ℕ} (h : ∀ x ∈ L, x < 2^w) (hk : k < L.length) :
    digits w L / 2^(w*k) % 2^w = L[k] := by
  induction L generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have a := h x (by simp)
    cases k with
    | zero => simp [digits,Nat.mod_eq_of_lt a]
    | succ k =>
      rw [List.getElem_cons_succ,digits,Nat.mul_succ,pow_add,Nat.mul_comm _ (2^w),
        ← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt a,zero_add]
      exact ih (fun u hu => h _ (List.mem_cons_of_mem _ hu)) (by simpa using hk)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem line_bound (a : Side) (v : ℕ) : line a v < 2^42 := by
  have b : ∀ x ∈ ((List.range 7).map fun i => a.cell v i % 64), x < 2^6 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (by decide)
  have q := digits_lt b
  rw [List.length_map,List.length_range] at q
  exact q
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem Represents.line (r : Represents a P S t v h) (i : I) :
    Local.line a v / 2^(6*i.val) % 64 = (P h i).val + 8*(mark t (S h i)).val := by
  let L := (List.range 7).map fun j => a.cell v j % 64
  have b : ∀ x ∈ L, x < 2^6 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ (by decide)
  have e := digits_get b (k:=i.val) (by simp [L])
  simp only [L,List.getElem_map,List.getElem_range,r.cell i] at e
  rwa [Nat.mod_eq_of_lt (show (P h i).val + 8*(mark t (S h i)).val < 64 by omega)] at e
variable {G : GraphTable} {L R : List ℕ}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem message_member (L : List ℕ) (size : L.length = 6)
    (b : ∀ x ∈ L, x < 2^42) {x : ℕ} (hx : x ∈ L) :
    ∃ j : H, ∀ i : I, (digits 42 L >>> (6*(7*j.val+i.val))) % 64 = x / 2^(6*i.val) % 64 := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
  have z := digits_get b hj
  refine ⟨⟨j,by omega⟩,fun i => ?_⟩
  change (digits 42 L >>> (6*(7*j+i.val))) % 64 = _
  rw [Nat.shiftRight_eq_div_pow,show 6*(7*j+i.val) = 42*j+6*i.val by omega,pow_add,
    ← Nat.div_div_eq_div_mul,← z]
  have div : 2^(6*i.val)*64 ∣ 2^42 := by
    rw [show 64 = 2^6 by decide,← pow_add]
    exact pow_dvd_pow _ (by omega)
  have lookup (y : ℕ) : y / 2^(6*i.val) % 64 = y % 2^42 / 2^(6*i.val) % 64 := by
    rw [← Nat.mod_mul_right_div_self y,← Nat.mod_mul_right_div_self (y % 2^42),Nat.mod_mod_of_dvd _ div]
  exact lookup _
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection Function Finset GraphTable
open scoped Classical
variable {a b : Side} {G : GraphTable} {P S : Fam} {t : ℕ} {L R : List ℕ}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem Batch.row (u : Batch G P S t a L) (h : H) (ha : a.Uses P h) :
    ∃ x ∈ lines G a L, ∀ i : I, x / 2^(6*i.val) % 64 =
      (P h i).val + 8*(mark t (S h i)).val := by
  obtain ⟨i,hi,r⟩ := u.total h ha
  exact ⟨line a (G.get i),List.mem_map.mpr ⟨i,hi,rfl⟩,r.line⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem encode (pr : Profile P S t) (u : Batch G P S t a L) (w : Batch G P S t b R)
    (both : ∀ h : H, a.Uses P h ∨ b.Uses P h) (size : L.length + R.length = 6) :
    ∃ e : Equiv.Perm H, Encodes (message G a b L R) (P ∘ e) (S ∘ e) (mark t) := by
  let rows := lines G a L ++ lines G b R
  have len : rows.length = 6 := by simpa only [rows,lines,List.length_append,List.length_map] using size
  have bound : ∀ x ∈ rows, x < 2^42 := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact line_bound _ _
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact line_bound _ _
  have pick (h : H) : ∃ j : H, ∀ i : I,
      (message G a b L R >>> (6*(7*j.val+i.val))) % 64 =
        (P h i).val + 8*(mark t (S h i)).val := by
    rcases both h with l|r
    · obtain ⟨x,hx,eq⟩ := u.row h l
      obtain ⟨j,z⟩ := message_member rows len bound (List.mem_append.mpr (.inl hx))
      exact ⟨j,fun i => (z i).trans (eq i)⟩
    obtain ⟨x,hx,eq⟩ := w.row h r
    obtain ⟨j,z⟩ := message_member rows len bound (List.mem_append.mpr (.inr hx))
    exact ⟨j,fun i => (z i).trans (eq i)⟩
  choose f eq using pick
  have inj : Injective f := by
    intro h k e
    apply pr.distinct
    intro i _
    have cmp := eq h i
    rw [e,eq] at cmp
    exact Fin.ext (by omega)
  let m := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨m.symm,fun h i => ?_⟩
  have e : f (m.symm h) = h := m.apply_symm_apply _
  have z := eq (m.symm h) i
  rw [e] at z
  exact z
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection Finset GraphTable
open scoped Classical
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem testCross_ok {a b : Side} {m : ℕ} (h : testCross a b m = true) : Cross a b m := by
  simp only [testCross,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq,decide_eq_decide] at h
  exact ⟨fun i hi => (h i hi).1,fun i hi j hj => ((h i hi).2 j hj).1,
    fun i hi j hj => ((h i hi).2 j hj).2⟩
structure Cases (D : List Choice) : Prop where
  all : D.map Choice.x = small
  ok : D.all Choice.valid = true
structure Partition (a : Choice) (P S : Fam) : Prop where
  both : ∀ h, a.o.Uses P h ∨ a.i.Uses P h
  oends : ∀ h, a.o.Uses P h → a.o.Ends S h
  iends : ∀ h, a.i.Uses P h → a.i.Ends S h
  total : (univ.filter (a.o.Uses P)).card + (univ.filter (a.i.Uses P)).card = 6
  lower : 2 ≤ (univ.filter (a.i.Uses P)).card
  upper : (univ.filter (a.i.Uses P)).card ≤ 4
  kcls : (univ.filter (a.i.Uses P)).card = 3
variable {P S : Fam} {t : ℕ} {D : List Choice} {R C U : Seq}
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem Cases.partition (ds : Cases D) (pr : Profile P S t)
    (a0 b c d : I) (ha : a0 < b) (hb : a0 < c) (hbc : b < c) (hbd : b < d) (hcd : c < d)
    (hall : ∀ h, (P h 5 = b ∧ P h 6 = c) ∨ (P h 5 = d ∧ P h 6 = a0))
    (hk : (univ.filter fun h : H => P h 5 = b).card = 3) :
    ∃ a ∈ D, Partition a P S := by
  have hx : (a0,b,c,d) ∈ small :=
    List.mem_flatMap.mpr ⟨a0,List.mem_finRange _,List.mem_flatMap.mpr
      ⟨b,List.mem_finRange _,List.mem_flatMap.mpr ⟨c,List.mem_finRange _,List.mem_filterMap.mpr
      ⟨d,List.mem_finRange _,if_pos ⟨ha,hb,hbc,hbd,hcd⟩⟩⟩⟩⟩
  rw [← ds.all] at hx
  obtain ⟨a,ha',heq⟩ := List.mem_map.mp hx
  have valid := List.all_eq_true.mp ds.ok a ha'
  simp only [Choice.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  have lt := valid.1.1.2
  have split : ∀ h, a.i.Uses P h ∨ a.o.Uses P h := by
    intro h; simp only [Choice.i,Choice.o,Side.Uses,heq]; exact hall h
  have both (h : H) : a.o.Uses P h ∨ a.i.Uses P h := (split h).symm
  have ein : univ.filter (a.i.Uses P) = univ.filter fun h => P h 5 = a.i.u := by
    ext h; simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun e => e.1,fun e => (both h).resolve_left fun dd => lt.ne (e.symm.trans dd.1)⟩
  have eo : univ.filter (a.o.Uses P) = univ.filter fun h => ¬ P h 5 = a.i.u := by
    ext h; simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun e dd => lt.ne (dd.symm.trans e.1),fun dd => (both h).resolve_right fun e => dd e.1⟩
  have tot := card_filter_add_card_filter_not (s := (univ : Finset H)) (fun h => P h 5 = a.i.u)
  rw [card_univ,Fintype.card_fin] at tot
  have hi_eq : (univ.filter (a.i.Uses P)).card = (univ.filter fun h => P h 5 = b).card := by
    rw [ein]; simp only [Choice.i,heq]
  have lo : 2 ≤ (univ.filter (a.i.Uses P)).card := by rw [hi_eq]; omega
  have hi : (univ.filter (a.i.Uses P)).card ≤ 4 := by rw [hi_eq]; omega
  have o : ∃ h, a.o.Uses P h := by
    have positive : 0 < (univ.filter (a.o.Uses P)).card := by rw [eo]; rw [← ein] at tot; omega
    obtain ⟨h,hh⟩ := card_pos.mp positive; exact ⟨h,(mem_filter.mp hh).2⟩
  have i : ∃ h, a.i.Uses P h := by
    have positive : 0 < (univ.filter (a.i.Uses P)).card := by omega
    obtain ⟨h,hh⟩ := card_pos.mp positive; exact ⟨h,(mem_filter.mp hh).2⟩
  refine ⟨a,ha',both,?_,?_,by rw [eo,ein,add_comm]; exact tot,lo,hi,by rw [hi_eq]; exact hk⟩
  · intro h hh; obtain ⟨k,hk'⟩ := i
    exact (pr.orient k h (by rw [hk'.1,hh.1]; exact lt)).2.2
  · intro h hh; obtain ⟨k,hk'⟩ := o
    have z := pr.orient h k (by rw [hh.1,hk'.1]; exact lt); exact ⟨z.1,z.2.1⟩
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection Finset GraphTable
open scoped Classical
structure Exhausts (G : GraphTable) (T : Lists) : Prop where
  triples : G.allCliques 3 = T.triples
variable {G : GraphTable} {T : Lists} {D : List Choice} {P S : Fam} {R C U : Seq}
  {t : ℕ} {CP CS : List ℕ}
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem join_complete (pr : Profile P S t) (ok : G.Sound) (ex : Exhausts G T)
    {a : Choice} {L R : List ℕ} (val : a.valid = true)
    (l : Batch G P S t a.o L) (r : Batch G P S t a.i R)
    (sz : L.length + R.length = 6) (hkR : R.length = 3) :
    (L,R) ∈ joins G T a := by
  simp only [Choice.valid,Bool.and_eq_true] at val
  have u := testCross_ok val.1.2
  have v := testCross_ok val.2
  have lr := l.related pr ok u r
  have rl := r.related pr ok v l
  rw [joins]
  exact l.clique.pair r.clique ok hkR u.bound lr (by rw [← ex.triples]; exact l.clique.all ok (by omega))
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem Atlas.coverage (A : Atlas G t CP CS) (ds : Cases D) (ex : Exhausts G T)
    (pr : Profile P S t) (d : Deck 5 P S R C U)
    (a0 b c d0 : I) (ha : a0 < b) (hb : a0 < c) (hbc : b < c) (hbd : b < d0) (hcd : c < d0)
    (hall : ∀ h, (P h 5 = b ∧ P h 6 = c) ∨ (P h 5 = d0 ∧ P h 6 = a0))
    (hk : (univ.filter fun h : H => P h 5 = b).card = 3) :
    ∃ m ∈ census G T D, ∃ e : Equiv.Perm H, Encodes m (P ∘ e) (S ∘ e) (mark t) := by
  obtain ⟨a,ha',p⟩ := ds.partition pr a0 b c d0 ha hb hbc hbd hcd hall hk
  have val := List.all_eq_true.mp ds.ok a ha'
  have valid := val
  simp only [Choice.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨L,l,e⟩ := A.group d pr valid.1.1.1.1 p.oends
  obtain ⟨M,r,f⟩ := A.group d pr valid.1.1.1.2 p.iends
  have sz : L.length + M.length = 6 := by rw [e,f]; exact p.total
  have mem := join_complete pr A.ok ex val l r sz (by rw [f]; exact p.kcls)
  exact ⟨message G a.o a.i L M,List.mem_flatMap.mpr ⟨a,ha',List.mem_map.mpr
    ⟨(L,M),mem,rfl⟩⟩,encode pr l r p.both sz⟩
end J.Cut.Ordered.Two.Local

namespace J.Cut.Ordered.Two.Local
open Projection
variable {P S : Fam} {t : ℕ} {M : ℕ} {f : I → I}
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem rectCol_eq (h : Encodes M P S f) (k : H) (i : I) :
    rectCol M k i = (P k i).val := by
  unfold rectCol
  rw [← Nat.mod_mod_of_dvd _ (show 8 ∣ 64 by decide),h k i,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem rect_false (pr : Profile P S t) (e : Equiv.Perm H)
    (h : Encodes M (P ∘ e) (S ∘ e) f) (r : Rect) (hr : rect M r = true) : False := by
  rcases r with ⟨a,b,c,d⟩
  simp only [rect,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,beq_iff_eq,
    decide_eq_true_eq,rectCol_eq h,Function.comp_apply,Fin.val_inj] at hr
  exact hr.1.2 (e.injective (pr.rect (e a) (e b) (e c) (e d) (e.injective.ne hr.1.1)
    (fun i => hr.2 i (List.mem_finRange _))))
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open Projection
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem no_rectangle {P S : Fam} {t M : ℕ} {f : I → I} (pr : Profile P S t)
    (e : Equiv.Perm H) (h : Encodes M (P ∘ e) (S ∘ e) f)
    (mem : M ∈ rectangles.map Prod.fst) : False := by
  obtain ⟨⟨m,r⟩,hm,rfl⟩ := List.mem_map.mp mem
  exact rect_false pr e h r (List.all_eq_true.mp rectangles_ok (m,r) hm)
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Local
open GraphTable
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem choices_ok : Cases choices := ⟨by decide +kernel,choices_checked⟩
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem perm5_complete : complete 5 perm5 = true := by decide +kernel
end J.Cut.Ordered.Two.Local
namespace J.Cut.Ordered.Two.Affine
open J.Pack J.Projection J.Probe Orbit
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
abbrev Input := Fin 28 → ℚ
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def dot (V : Input) (p : Vec 28) := ∑ i, (p i : ℚ) * V i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def Represents (V : Input) (x : Sig) (v : ℚ) : Prop :=
  ∃ p n : Vec 28, code base p = x.pos ∧ code base n = x.neg ∧
    (∀ i, p i ≤ x.lim) ∧ (∀ i, n i ≤ x.lim) ∧ dot V p - dot V n = v
variable {V : Input} {x y : Sig} {v w : ℚ}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Represents.plus (hx : Represents V x v) (hy : Represents V y w) :
    Represents V (x.plus y) (v+w) := by
  obtain ⟨a,b,h₁,h₂,h₃,h₄,rfl⟩ := hx
  obtain ⟨c,d,k₁,k₂,k₃,k₄,rfl⟩ := hy
  refine ⟨fun i => a i+c i,fun i => b i+d i,?_,?_,fun i => Nat.add_le_add (h₃ i) (k₃ i),
    fun i => Nat.add_le_add (h₄ i) (k₄ i),?_⟩
  · rw [← code_add,h₁,k₁]; rfl
  · rw [← code_add,h₂,k₂]; rfl
  simp only [dot,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  ring
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Represents.flip (hx : Represents V x v) : Represents V x.flip (-v) := by
  obtain ⟨a,b,h₁,h₂,h₃,h₄,rfl⟩ := hx
  exact ⟨b,a,h₂,h₁,h₄,h₃,(neg_sub _ _).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Represents.diff (hx : Represents V x v) (hy : Represents V y w) :
    Represents V (x.diff y) (v-w) := by
  rw [sub_eq_add_neg]
  exact hx.plus hy.flip
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Represents.scale (hx : Represents V x v) (d : ℕ) :
    Represents V (x.scale d) ((d:ℚ)*v) := by
  obtain ⟨a,b,h₁,h₂,h₃,h₄,rfl⟩ := hx
  refine ⟨fun i => d*a i,fun i => d*b i,?_,?_,fun i => Nat.mul_le_mul_left _ (h₃ i),
    fun i => Nat.mul_le_mul_left _ (h₄ i),?_⟩
  · simp only [Sig.scale,← h₁,code,Finset.mul_sum,mul_assoc]
  · simp only [Sig.scale,← h₂,code,Finset.mul_sum,mul_assoc]
  simp only [dot,Nat.cast_mul,mul_assoc,mul_sub,Finset.mul_sum]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Represents.empty : Represents V Sig.empty 0 := by
  refine ⟨fun _ => 0,fun _ => 0,?_,?_,fun _ => le_rfl,fun _ => le_rfl,sub_self _⟩ <;>
    simp [Sig.empty,code]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem Represents.test (h : Represents V x v) (ok : x.check = true) : v = 0 := by
  obtain ⟨a,b,h₁,h₂,h₃,h₄,rfl⟩ := h
  simp only [Sig.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  have e := (code_inj (fun i => (h₃ i).trans_lt ok.2)
    (fun i => (h₄ i).trans_lt ok.2)).mp (h₁.trans (ok.1.trans h₂.symm))
  rw [e,sub_self]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def input (X Y Z W : Seq) : Input := fun k =>
  let i : I := ⟨k.val%7,Nat.mod_lt _ (by decide)⟩
  if k.val < 7 then X i else if k.val < 14 then Y i else if k.val < 21 then Z i else W i
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem atom_ok (a b : Bool) (i : I) :
    Represents V (atom a b i) (V (slot a b i)) := by
  refine ⟨fun j => if j = slot a b i then 1 else 0,fun _ => 0,?_,?_,fun j => ?_,fun _ => by simp [atom],?_⟩
  · simp [atom,code]
  · simp [atom,code]
  · change (if j = slot a b i then 1 else 0) ≤ 1
    split <;> decide
  simp [dot]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem input_ok (X Y Z W : Seq) (a b : Bool) (i : I) : input X Y Z W (slot a b i) =
    (if a then (if b then W else Z) else (if b then Y else X)) i := by
  cases a <;> cases b <;> fin_cases i <;> rfl
end J.Cut.Ordered.Two.Affine
namespace J.Cut.Ordered.Two.Affine
open J.Pack J.Projection J.Probe Orbit
variable {V : Input}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem ties_ok (X Y Z W : Seq) (a : Bool) (E : List Edge)
    (h : ∀ e ∈ E, rel (if a then Z else X) (if a then W else Y) e) (m : ℕ) :
    Represents (input X Y Z W) (ties a E m) 0 := by
  induction E generalizing m with
  | nil => exact Represents.empty
  | cons e es ih =>
    have z := h e (by simp)
    have p := ((atom_ok (V:=input X Y Z W) a false e.1).plus (atom_ok a true e.2.1)).diff
      ((atom_ok a false e.2.2.1).plus (atom_ok a true e.2.2.2))
    have t : Represents (input X Y Z W) (tie a e) 0 := by
      unfold rel at z
      unfold tie
      cases a <;> simp only [Bool.false_eq_true,if_false,if_true,input_ok] at p z <;>
        rw [z,sub_self] at p <;> exact p
    have q := ih (fun f hf => h f (List.mem_cons_of_mem _ hf)) (m >>> 8)
    rw [ties]
    dsimp only
    split
    · exact q
    have s := t.scale (m % 256 / 2)
    rw [mul_zero] at s
    split
    · simpa only [zero_add] using s.plus q
    simpa only [neg_zero,zero_add] using s.flip.plus q
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def coeff (V : Input) (b : Axis) : ℚ :=
  b.2.2.2 * (V (slot b.1 (!b.1) b.2.1) - V (slot b.1 (!b.1) b.2.2.1))
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem basis_ok (b : Axis) : Represents V (basis b) (coeff V b) :=
  ((atom_ok _ _ _).diff (atom_ok _ _ _)).scale _
variable {n : ℕ}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem term_ok {x : Sig} {v : ℚ} (h : Represents V x v) (d : ℕ) :
    Represents V (term x d) (v*((d:ℚ)-10)) := by
  unfold term
  split
  · subst d
    norm_num
    exact Represents.empty
  split
  · rename_i hd
    have q := h.scale (d-10)
    rw [Nat.cast_sub hd.le,Nat.cast_ofNat,mul_comm] at q
    exact q
  rename_i hd
  have q := h.flip.scale (10-d)
  rw [Nat.cast_sub (le_of_not_gt hd),Nat.cast_ofNat] at q
  convert q using 1
  ring
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
def form (V : Input) (B : List Axis) : List (Fin n) → Form n
  | [] => 0
  | j::js => (coeff V (B.getD j.val (false,0,0,0))) •
    (LinearMap.proj j : Form n) + form V B js
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem combination_ok (B : List Axis) (T : Vec n) (L : List (Fin n)) :
    Represents V (combination B T L) (form V B L (centre T)) := by
  induction L with
  | nil => exact Represents.empty
  | cons j js ih =>
    rw [combination,form,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    exact (term_ok (basis_ok _) _).plus ih
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
abbrev rawTemplate (s : Template) : Bare := ⟨s.key,s.ties⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem sound {s : Template} {c : Cert} (h : valid (rawTemplate s) c = true) : s.good := by
  intro X Y Z W left right
  let V := input X Y Z W
  let F := form V c.axes (List.finRange (rawTemplate s).key.2.1)
  let g := (c.denom : ℚ)⁻¹ • F
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  have d : (0 : ℚ) < c.denom := by exact_mod_cast h.1
  have eq (a : Bool) (i : I) :
      V (slot a (!a) i) = g (centre (target (rawTemplate s) a i)) + V (slot a (!a) 0) := by
    have ok : (residual (rawTemplate s) c a i).check = true := by
      cases a
      · exact (h.2 i (List.mem_finRange i)).2
      exact (h.2 i (List.mem_finRange i)).1
    have z := (((atom_ok (V:=V) a (!a) i).diff (atom_ok a (!a) 0)).scale c.denom).diff
      (combination_ok c.axes (target (rawTemplate s) a i) (List.finRange _))
    have p : ∀ e ∈ s.ties, rel (if a then Z else X) (if a then W else Y) e := by
      cases a
      · exact left
      exact right
    have u := (z.diff (ties_ok X Y Z W a s.ties p
      (c.weights >>> (96 * (i.val + if a then 0 else 7))))).test ok
    rw [sub_zero,sub_eq_zero] at u
    apply sub_eq_iff_eq_add.mp
    unfold g F
    rw [LinearMap.smul_apply,smul_eq_mul,← u,inv_mul_cancel_left₀ d.ne']
  refine ⟨g,Z 0,Y 0,fun i => ?_,fun i => ?_⟩
  · have u := eq true i
    simp only [V,input_ok,Bool.not_true,Bool.false_eq_true,if_true,if_false] at u
    exact u
  have u := eq false i
  simp only [V,input_ok,Bool.not_false,Bool.false_eq_true,if_true,if_false] at u
  exact u
end J.Cut.Ordered.Two.Affine
namespace J.Cut.Ordered.Two.Affine
open Orbit
end J.Cut.Ordered.Two.Affine
namespace J.Cut.Ordered.Two.Affine
open Orbit
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem all_good {K : List Bare} (b : All K) (eq : K = Two.keys.map rawTemplate) :
    ∀ s ∈ Two.keys, Template.good s := by
  rw [eq] at b
  intro s hs
  obtain ⟨c,hc⟩ := b _ (List.mem_map.mpr ⟨s,hs,rfl⟩)
  exact sound hc
end J.Cut.Ordered.Two.Affine
namespace J.Cut.Ordered.Two
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 40000 in
theorem good : ∀ s ∈ keys, Orbit.Template.good s :=
  Affine.all_good Affine.Packets.good rfl
end J.Cut.Ordered.Two
namespace J.Cut.Ordered.Two.Local
open Projection Finset GraphTable Orbit
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 32768 in
theorem no_trade {P S : Fam} {t : ℕ} (pr : Profile P S t) (e : Equiv.Perm H) :
    NoCancel (P ∘ e) (S ∘ e) (mark t) 4 := by
  intro X Y f g j rows syms cols
  let rename := fun x : H × I => (e x.1,x.2)
  exact pr.cancel4 (rename ∘ X) (rename ∘ Y) f g j rows
    (fun i => (markMerge pr.shape).mp (syms i)) cols
def CheckedShape (t : ℕ) :=
  ∃ G T D CP CS, Atlas G t CP CS ∧ Cases D ∧ Exhausts G T ∧ ∀ m ∈ census G T D, m ∈ verified
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem atlas5 : Atlas tab5 5 perm5 perm5 := ⟨sound5,perm5_complete,by decide +kernel,enumeration5⟩
theorem exhausts5 : Exhausts tab5 tbl5 := ⟨all5_3⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem atlas0 : Atlas tab0 0 perm5 perm0 := ⟨sound0,perm5_complete,by decide +kernel,enumeration0⟩
theorem exhausts0 : Exhausts tab0 tbl0 := ⟨all0_3⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem atlas1 : Atlas tab1 1 perm5 perm1 := ⟨sound1,perm5_complete,by decide +kernel,enumeration1⟩
theorem exhausts1 : Exhausts tab1 tbl1 := ⟨all1_3⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem atlas2 : Atlas tab2 2 perm5 perm2 := ⟨sound2,perm5_complete,by decide +kernel,enumeration2⟩
theorem exhausts2 : Exhausts tab2 tbl2 := ⟨all2_3⟩
set_option maxHeartbeats 16000000 in
set_option maxRecDepth 32768 in
theorem atlas3 : Atlas tab3 3 perm5 perm3 := ⟨sound3,perm5_complete,by decide +kernel,enumeration3⟩
theorem exhausts3 : Exhausts tab3 tbl3 := ⟨all3_3⟩
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
theorem allShapes (t : ℕ) (ht : t = 5 ∨ t+1 < 5) : CheckedShape t := by
  rcases (show t = 5 ∨ t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl|rfl|rfl|rfl|rfl
  · refine ⟨_,_,_,_,_,atlas5,choices_ok,exhausts5,?_⟩
    rw [front5]; exact fun m hm => match_entries (by simp only [combined,List.mem_append]; exact .inl (.inl (.inl (.inl hm))))
  · refine ⟨_,_,_,_,_,atlas0,choices_ok,exhausts0,?_⟩
    rw [front0]; exact fun m hm => match_entries (by simp only [combined,List.mem_append]; exact .inl (.inl (.inl (.inr hm))))
  · refine ⟨_,_,_,_,_,atlas1,choices_ok,exhausts1,?_⟩
    rw [front1]; exact fun m hm => match_entries (by simp only [combined,List.mem_append]; exact .inl (.inl (.inr hm)))
  · refine ⟨_,_,_,_,_,atlas2,choices_ok,exhausts2,?_⟩
    rw [front2]; exact fun m hm => match_entries (by simp only [combined,List.mem_append]; exact .inl (.inr hm))
  refine ⟨_,_,_,_,_,atlas3,choices_ok,exhausts3,?_⟩
  rw [front3]; exact fun m hm => match_entries (by simp only [combined,List.mem_append]; exact .inr hm)
set_option maxHeartbeats 100000000 in
set_option maxRecDepth 60000 in
theorem solve_leaf : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨P,S,R,C,U,X,Y,Z,W,c,a0,b,d0,e0,
    st,law,row,col,sym,ri,ci,cnt,dist,mv,rect,left,right,xi,yi,zi,wi,cic,cov,apt,
    hab,had,hbd,hbe,hde,hall,hord,hk⟩
  have deck : Deck 5 P S R C U := ⟨by decide,st,law,row,col,sym,ri,cnt,dist,mv,rect⟩
  have hcard : (univ.filter fun h => P h 5 = b).card = 3 := by
    convert hk
  have pairs : Pairs P := ⟨a0,b,d0,e0,hab,had,hbd,hbe,hde,hall,
    by convert (show 2 ≤ (univ.filter fun h => P h 5 = b).card by omega),
    by convert (show (univ.filter fun h => P h 5 = b).card ≤ 4 by omega)⟩
  obtain ⟨t,pr,eq⟩ := deck.profile pairs
  obtain ⟨G,T,D,CP,CS,A,ds,ex,mem⟩ := allShapes t pr.shape
  obtain ⟨m,hm,pe,fit⟩ := A.coverage ds ex pr deck a0 b d0 e0 hab had hord hbe hde hall hk
  have ok := mem m hm
  rw [verified,List.mem_append,List.mem_append] at ok
  let L : List {s : Template // s.good} := Two.keys.attachWith Template.good Two.good
  have kl : L.map Subtype.val = Two.keys := List.attachWith_map_subtype_val Two.good
  have real : Realises L P R C := by
    rcases ok with (q|r)|s
    · exact (Cycle.exclude2 q (no_trade pr pe) fit).elim
    · exact (no_rectangle pr pe fit r).elim
    exact templates2_realises deck pe pr eq kl m fit s
  obtain ⟨s,hs,pm,rx,cy,matchers,ties⟩ := real
  have hp : s.val.key ∈ Atlas2.catalog := by
    rw [← Two.decode]
    exact List.mem_map.mpr ⟨s.val,by rw [← kl]; exact List.mem_map_of_mem (f := Subtype.val) hs,rfl⟩
  obtain ⟨g,u,v,rows,cols⟩ := s.property (X ∘ rx) (Y ∘ cy) (Z ∘ rx) (W ∘ cy)
    (fun f hf => left _ _ _ _ (ties f hf)) (fun f hf => right _ _ _ _ (ties f hf))
  have fit0 : Fits (fun h i => Z i + Y (P h i)) id c := ⟨cov,apt⟩
  apply Atlas2.excludes s.val.key hp g (fun h => c (pm h) - (u+v))
  · intro i j eq0; apply rx.injective; apply zi; change (Z ∘ rx) i = (Z ∘ rx) j; rw [rows,rows,eq0]
  · intro i j eq0; apply cy.injective; apply yi; change (Y ∘ cy) i = (Y ∘ cy) j; rw [cols,cols,eq0]
  · apply J.Chart.reorder fit0 pm (fun _ => rx) (fun z => z - (u+v))
      (fun _ _ eq0 => sub_left_inj.mp eq0)
    intro h i; simp only [J.Probe.Chart.cells,matchers]; have hr := rows i; have hc := cols ((chart s.val.key).P h i); simp only [Function.comp_apply] at hr hc; linarith
end J.Cut.Ordered.Two.Local

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H3 := J.Cut.Ordered.Two.Local.solve_leaf
