import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1
import Mathlib

/-!
# Leaf H4 for the two-point cut split (fibre class 3+3, d < b)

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
⟨2,3,23,2,0x1a9b2a28e0b36bdd70513d99db6ada,0x104d2a12ed5cc7d3,2,9,0,4,0xc056fffa814000,19632⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validated0 : ∀ a ∈ group0, a.chart.avoids := by
  apply group_sound
  decide +kernel
end J.Probe.Canonical
namespace J.Probe.Canonical
def groupShallow0 : List Hint := [
⟨2,3,23,2,0x22c404081c29b8af23a7c18d6d3f98,0x1f35d9431af38aed,2,9,0,5,0x36b1c99302ba770000,1890710⟩,
⟨2,3,23,2,0x92d20d0d5f467f77ee54bf93b70e6,0x2104f37596371979,3,11,0,5,0x36f7dac7119a71c000,44926353⟩,
⟨2,5,23,2,0x203195fa9288e1d4f798ff5e6fc1e,0x399a3335ca722a0080c5673bb611d00,2,7,0,4,0xdde305dac48000,15888⟩,
⟨2,5,23,2,0x1b58180029cf592ac8a7e909ad25a0,0x399685ee060c18cd8c8ed812b0521a2,2,7,0,4,0xddf305da860000,1731⟩,
⟨2,5,23,2,0x1a15cca779c81685c85e8c4270ec9a,0x3392121ab4a0abd645f42d5824985f4,2,9,0,4,0xdacb05ea72c000,51312⟩,
⟨2,5,23,2,0x23b81710982c42b3990cdd82ef0772,0x3f089193998e928f155f0b404abc80c,2,5,0,4,0xdacf366a6fc000,945⟩,
⟨2,3,46,3,0x22e514ec7d4e910d14d0fadd12fd64,0x1251c938bc9c3e10,5,29,145,11,0x3717dbf36fbc58713fc4670dfa986a3da8ec000,0xc3eb0a4fedc1b282030159d7b⟩,
⟨2,3,46,3,0x203360fdaf2d8349ed0c6d1660690,0x1496ffd18370297f,5,27,1,10,0xdc63703dbf36fbc6c3049a98aa3ea8f0000,0x2ebc576915306c359bd6050⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validatedShallow0 : ∀ a ∈ groupShallow0, a.chart.avoids := by
  apply group_sound
  decide +kernel
def groupShallow8 : List Hint := [
⟨2,3,46,3,0x116f341cb8319523b123195992bc86,0xbfda11846e09317,9,27,31396491108,10,0xdc5f709dc0b6fcdbdea33a8ca9dea6b8000,0x2e9311d915af3efcf2c610e⟩,
⟨2,3,46,3,0x11f70631f7e6d476cdc0952d7ac4c8,0x1258f12d58508861,5,25,650,7,0x377adbdf6b1bfd2a0ca770000,0x3e5da167feade965f0⟩,
⟨2,3,46,3,0x1dcc60bacdf8d53a99a83fee0bc7e,0x128d812a9a960645,9,25,640898438200,12,0xddf3718dc276f7dac7223c87705da976a09a81c000,0x2fcd84f78bc6a9257629e8⟩,
⟨2,3,46,3,0x33c178e95c7a56f93a9eecf01c07e,0x14c8798b070746b2,5,15,13725,8,0xdde76f7dac7162c092aa6a774000,25752457261113⟩,
⟨2,3,46,3,0x906cd6edbb753ba64976c8e231a8a,0x1efc8aedf08c3bea,4,17,1445,7,0x377cdbdf6b1cd9ab06a7b8000,0x9723c5db9291⟩,
⟨2,3,46,3,0x22ee7ce0edd1d0c066742aded44392,0x1eff7183fc098ca9,4,17,289,7,0x377adbdf162c17ab00a77c000,0x7987ac0cb465⟩,
⟨2,3,46,3,0x12011c13c24fc0bb1203c3c06b593a,0x12235dc7a44566b9,5,17,5627,7,0x377bdbdf6b1c07ab61a7ac000,0xa3752d80145c⟩,
⟨2,3,46,3,0x92d20d0d5f4f520802d5b01893ee0,0x2104e502eea0504d,6,25,2351875,11,0x3717dc43702dbf36f7bf42a39a8caa0fa7ac000,0x5f1b5b2c951b3b00d5fff⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validatedShallow8 : ∀ a ∈ groupShallow8, a.chart.avoids := by
  apply group_sound
  decide +kernel
def groupShallow16 : List Hint := [
⟨2,5,46,3,0x95e8c4732a9b9629e4e3d55899774,0x399a3335ca722a00601acbaa67973ac,3,11,154,8,0xdde3700dbe76b3dac6b12a78c000,5235290025⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem validatedShallow16 : ∀ a ∈ groupShallow16, a.chart.avoids := by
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
⟨2,5,13,4,0xca1323116cd02a02afe8e4a67eef4,0x399685ee060c18cd4cdbc250f0e310b,4,17,2,9,0x377cdbe76b4dacafd0b176aaea860000,617925521020507⟩,
⟨2,3,21,4,0x1ed724c5ab878cd1e95004fc6c5036,0x14b0d33290f34a13,31,83,0x9f3917850a9ac4d873f89493710ee43b4a62cec28e48fb83,23,0x377bdc5f711dc27703dc0b6fcdbef6f7c197015b106c3eb06aa39a8daa2ca6ea9b9a6b2995a5c4000,0x43928d65587d015c8188fc91cbc717adc0cc4a1fe2fcc970ce0666f972091fd2ca306c6d9382feb71a995e280ade0a⟩,
⟨2,3,23,4,0x1b0b37e7bec400ede0658f5f8fe89e,0xe0545e41e6ba081,31,95,0x231e4f2843e06f9426b111ecdc8e7c2553299f2ed21d4826f8,31,0x377edc47709dc0b6fcdbef6f7ced70e5c2b3088c193039c0c6fcdb4ead35b446ab8aa52a7aa986a37a866a0fa8029efa6e2994a5c0000,0x1380b6524e82cb7cf9fb937d9ed45af128ff58865fc13254387e95d20b766f7f61097d857535ff29c35920efce34911114b53583f7878a4b61d169⟩,
⟨2,3,22,4,0x46f981919da8ba4e74ce55d20571c,0x14e1b76bee1c6b56,33,89,0x2760f95c36ff28b9eca7b5782f4f57ec02fbfb85077a739ce7410,21,0x3718dc47709dc0b6fcdbef6f7c3f2c41a98aa60a976a51a942a3ea8f2a39a8daa2c17cc000,0x41c49851485653c4cd5ec4e6e0432d807afc142e860ba6074f133b558938240f36a875a071ada9dc56635b88f4b8d9deb⟩,
⟨2,5,14,4,0xda5be59fba8c0e3ac8ed564073570,0x3f089193998e928f5b9aa68580440e7,4,19,3249,9,0x3701dbe36d9daceffaa856a13a6fc000,77127005328653187⟩,
⟨2,5,37,6,0xd2920fc11a89b473f78ce6723fbba,0x3f0f67b5fcb1257158551a9e8bbc680,89,303,0xfd225d177028683e2f1b339d99a3c94e2b63dc120949e30a60c0383c556266470635189e6c67e171d17d800832581e1ef7c8425ac6c08520011850cc512be8d4d477ec69b12e50169132f9b086539acfc26ad5c7e8beb8b2ee84,65,0x377ddc63717dc4370adc27703dc036fcdbef6f9dbe36f7db0b6b5dacf6b2dac7041c0e7015bfd2ff3bfc6fe9bf76fcebf36d8bb502d36b4d6d1cb462d11b326ba9adaab61aabaa8caa2aa66a976a57a95aa39a8dea33a8caa15a7969e4a7469c7a6e2996a65697fa5d697018246051424000,0x19528046174c9d4032c57ed31521db1bf41c4664c4699d5e58ef01e6282e212427778451e4e2ce6e7b7c7d320bfd5d64f1a25ecd369efbf8cfc7ae5e75caf5a20f28651dea995172df8c37c1305dea39d6fbf4893b2c6e2bee9d10095349b6ee5993c59d397b202d49ab46e1e116a58c92a7b0519e24c7926064f212019d64c47cdf12d4431928958b802987474590c217ebc1195be19950a00d213e5727644eeaab7c41bd127764ab03fe8db850d3a13a6c37b5abdf4d93959fc6f402dc455a07cbb6fe46b5c2c9273ddd647da723b9165c2f390776341df018aac76bf2aef7549408838⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup0 : ∀ a ∈ tests0, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests6 : List Hint := [
⟨2,3,21,4,0x241876e5e2cbbfdae5aca89cb6231e,0x10290fce49d06cd8,31,93,0x31ba8616818ef46dd8b373e887faa1f89e13873f554c91b3dce,27,0x3718dc5f710dc2b709dc0b6fcdbef6f7c9c71f7c006ba9a9eaa67a98aa5da946a50a8faa39a8b6a2ca79e985a5c4000,0x332e27acedf54f2a14c4887db5b7fc1b863ed1bb1687e075644c7f7109866c10a5e53f1067ca3c1025f33a1efbcd92fe9f291ce1da78f2c⟩,
⟨2,3,24,4,0x93b5c3aeb83222d13add52f516a72,0x1cbb0179453346bc,15,61,0x107b00877e337982eba65f,18,0xddef70adc0b6fbdbdf6b1bea6d1daf56b0ca98aa56a8faa3da8e6a32a7a0000,0x2f00aaa3b29d32de8b89684fcb0bdb0fdee63b2611531de5e29eabb6a2417831⟩,
⟨2,3,22,4,0x24eab39beb849f6409a317e2627cfe,0x1ca4c5bc187bee44,27,89,0x2c188463d8be75845671a42b2f5715d3f15a1137,24,0xddf7718dc5f710dc2b702dbf36fbdbdf13cc1cab1cac6eabea97ea51a936a2da8a6a27a68e99fa654000,0xae478404dc6e5d7cbf0027c67717e2a616e228f8265b7c411784b5efab4cf7995fccd7d61e4f0f836e6eaab9514e6c7c3946b7⟩,
⟨2,5,17,4,0x40373f0dd685cd8245de06d58d038,0x3392121ab4a0abd66840ea4a5099159,5,25,62502,11,0x370adbf36fbdacaff3a976a3ba8e6a35a72c000,0x28bfc3ff36268e66556d0d⟩,
⟨2,5,27,6,0x524e9aea31fc0f7c8425552388138,0x399db189ad064138a91fcb650f29b57,79,265,0x4a0a25b32d92527f7ef8415be00978ef70369227c4a610859ae147549d2c43cc0bc9a04fdedbbf5e4ed8e280d9032d55581bfa9f14a9c39205ae1a2acb3956dc934e43361c958dfbf4dd9c426fa2a3,65,0x377cdc63717dc47710dc3f70adc27703dc0b6ffdbf36fbdbe76f8dbdf6d9daf36badacf6b2dac70f4c0e7016bfd2fd0bf3efb8beaafa9b0e6c15ab4eabcaac2aaeaa2ea86a9a2a67a96aa50a8f2a39a8daa2da8b2a1aa8229f5a7ce9dfa7769b9a6b29aba676995a5e69712838a082418000,0xba6671b6c60021e8523ab5ca05c2d4fe71c55b36cfb157a7de9c24544caf77efbde9d3f026fc1658f640d5a4503870388b6cd1f62e162c8764f5a1dd6dea8cef780fc12a3712a4a36c4563e96915b0baf939a74e234c0b17d0d4f29ea44ec151f268f51c2416fa850341ecf2aba83d5303537cec13e234a7ee7bbc0a2b9621e5d4bf9ee9daf0eaf9bb4bb3362dea1bd8ad01ad0e2cf46ae244f736bfad9b4350a4a29100ee5e286131490886b0e1df85b98697c099c4b873a0f09dea372020e93776ba2cfa88234⟩,
⟨2,5,29,6,0x203361ad9d3bc550833d012ec391c,0x3950d66bbe52a22e776df00f1eb2d51,31,97,0x148026f208f5467cf186d1cb888d3ca808caf321b338cf2282e,39,0x3707dc0f702dbf36fbdbe76f8dbdf6d2db2f6b9dad36b3dacb03dbfc6fabb09ac1db05ec15af7aaeeab56a3ca8e6a2ca84ea01a79e9e4a7769b8a6b299da6703fd0be0000,0xfe688da3ba5c2c87a4ce7a1a041c4aa0997f4ff07c86ba190c5b5bcc57b3e2b9291e2da9e1b47cfa2646cb55ffe8057bae3f0f8f0f2fb284b7bb034334304bc0⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup6 : ∀ a ∈ tests6, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests12 : List Hint := [
⟨2,5,15,4,0x12077f5bbbadc08cd322eb47a93286,0x44caa9b797cea9d4200c5254f0740fd,6,23,4769,15,0x3710dbef6f9dacf6b1c49b040bfcafd1b09a9dfa69e99f0c04000,0x2d96bf4d290257254dca7e⟩,
⟨2,5,31,6,0xcfc4db7a3dbf5187b7c425f65f872,0x3907488ba3e3b1107af026558197ebf,73,237,0xb315d046d0c188457203e2b2c700d124fc1361138a9aa626dadd2978f2d8ce36de9924ec3db4196279bdd8a1d4e77d510f9d77dd3edcfdc264fd409b571e5f1bbc125ac10a0aed1,66,0xddf777adc4770adc27703dc076fcdbef6fadbe76f8dbdf6c4daf76b9dad76b2dac731fc50f0d0c23f06bc19f015bfc6fe2bf3ad67b382cd8b32abd2ad9ab61ac1aaafaabaaa3aa2ea70a986a5da95ea56a8faa3da8cea32a7aa9cfa7369caa7269c0a6f69ada6969a2a5c060b17e04fd13f0000,0x1424e165103cd2efc8fb54e95a1935e1ed0ea4e37f0130c79a203550324daef53e23e7d906599a1a91ba1bbb985260bb3498b3cc308d5990ff399108d6850b26b605513e8ccb7d1b0dc659f4c9baa7cecb1c673d556513bd1a624a8307f4e5dc37ca04fb3838e50e93af1d87a3d0fa46cd261de33c2220174e8924f495c7ba92208959b75d590e63d8736bde0be52c35e13f593d55ae14efbad4a3e11e9f4052ed2108738a5f480d8ca0aac7e5bda8994a2c9a3⟩,
⟨2,5,24,5,0x95e8c4a53fb16aeec0820fc9a02b0,0x3fe82c7b0f8aac8045a9f5a0b4c1d9d,17,57,0x527d16249f061fd9d92b8902,32,0xdc63709dc0b6fbdbeb6f9dbdf6bbdacf6b1cbeb088c13afcdb446aeeab56a62a976a57a95aa3ea8f6a39a8dea33a8caa02a71a9b813dc000,0x67829b6d1a0180fb7386e929bc446a04968767872c000b9ab3b030068ffdb737d17400⟩,
⟨2,5,23,5,0x1f0635d4a87eb0bcca6ddcdf72539c,0x39507ada7b0ea38dd5dc9a735ac623e,29,95,0x1460faa984c74b82ba24f7f771a1e069dd89b8d7b5f68fda,49,0x3778dc63710dc27708dc0b700dbf36fbdbe76f8dbdf6c9daf76b4dacb6b1c3df0dec17b03ac05b00dbfeaff3bfc6fcebecefacbeaeb4eacfeb3eacaab1aaa2aa67a89ea0fa83a9eda6f69a5a68299ba65a97c1004000,0x25513ecae0eeba7829534bae0c4f015ab3bc96cf10e7cb526272006d7c769997dd1fb70f41bc7a829700541aa6f70b42d013e08d65b0cbd6b2c651ac604b8823594b54⟩,
⟨2,3,21,4,0x95e8c4dd09d90539c9f02dded1ec8,0x1f01c1308a4eb455,23,53,0x1383397a035b497476711693e3a53ed6,18,0xdc47710dc27702dbf36f7c23eff2a986a5da8faa3da8e6a32a7aa9dc0fe0000,0xe29187ed03b579632c34724941619f6a7fb8aefc0394b6b62823134⟩,
⟨2,5,39,6,0x1ed7418ae429bcd4b598ba89864768,0x45ecc7501bd8c45da121ed0a24bdd09,69,229,0x8aa9832f322a21cbe916afc64e94faefca67d9309f5e42dab178f4227a14652ea1a89160cc1fad52483a4c5eb7ab52e5b225687ad6788203456cd4092928291c0293f5,61,0x377bdc63717dc47710dc2b709dc0f702dbff6fcdbef6f9dbe36f7db0f6b6dacf6b2dac7064c07b001bfe6ff3bfcaff1bf3afaaad3ab3facfab2aac9eb1bac6aa8aa9a2a67a98aa5fa976a59a8faa3ba8d6a19a83aa0ba7969baa66e997a5f2977a5ccd14182c5f513e4000,0x38d5671f57e3e7ef5e6ae284a6a05698aeccc01be8d230e2179a35b2b4c4dd1c57b7dd6696d8c64882bb0360904972028dbdf8eb5a79b8011040e7eff41c28cdbfdc2d772c4823673881a6187ac92287dc7268c089d0b38885188bb971f30f8a4994124561923cd37f9904a59c625ebbca6ca44de452c54f5e6ba2f5e84612040773bcaf6eafd6d389758e60dfc86048a18848f71a5eab731ee70d78a66ea53664ec986066a9a6dc16fb⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup12 : ∀ a ∈ tests12, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests18 : List Hint := [
⟨2,3,22,4,0x1a4414e32b07e1913afd4e2b092350,0x1257d3d4ea2df08b,6,31,1847045,11,0x377cdc27702dbdf015bf76b00a946a2da8b0000,0x8c3e44ba4185b17d0b1e35f69a⟩,
⟨2,5,31,6,0x1bb33386b6de4ba319259d1eab2f1e,0x3907488ba3e3b110bf89a039d999589,63,197,0x387a3f7adac9b5143510d618a826f102a2963fac685f9215ff0c8b17a8ff9bf90568fadbbf4e874abeacb950a398806b00392ab256c23a667c81d722,61,0x377dddeb718dc47710dc2b703dc0b701dbf36fbdbeb6f9dbe36f7db136b9dacb6b1cd0b31fc37f0d3c23f015bf3ad11b3dece0b34acc9af36b0cabe2ab8aabeaa0aa52a8ba98aa61a976a57a95aa3ea8cea32a84ea08a7da9cda72a9b8a6969a2a5d460b17e050813f0000,0xdba668fe19095f16ca5f9af81109c9fa96e3ec8456aba8e4f8d7a5419abb3c5197c0bb2ef150b036fb1ddb017856d4b9ef945f22c7a1a5d291a66b9981f5626757ade23ab0aa1ca4c3acdef455f0aa3379cce645b5c1e3bf9579c8398237a90e1a48d2e9b4e1c72afe727d302f357c94cbbd04d28f4f7e4fd1ebb0d841debd6864b5f746e72b31f60fd9e70f21c05a163545⟩,
⟨2,5,38,6,0x2031966471bb902fa0e1baaff2746,0x3950d4190462cab37d213b528fc01ae,29,103,0x543237b88f30a19c94eb3bb2b15276da8ba9a1c0b9a9ca46,31,0x377cdc5f70adc27701dbf36f9dbdf6badad76b2dac7064c103039c0c6ff5a98aa61a95ea56a8faa3da8e6a37a8cea07a77a9c6141c000,0x2319be9ed972c65d0976e712c905854c1132b8b0cfc5c3e4a7a363958ad5bc3e8643a1cdbb8384bd89dc0df3fbcfa82c0cae2c4bd6b60dfbcbc201565d2f90b7⟩,
⟨2,3,19,4,0xbd088b037be245b32375256e81586,0x1f2e51f355f5de9b,16,67,0x3eab9b88801bc758747cfdd,23,0x3711dc2b703dc0b6fcdbef6f7c6bf0d8c067015b4f2d3aabdaad2a98aa61a976a3da8e69dea770000,0x3c70585ca7be81d82dfbf48a67c6bc5bfb0d54c16b617706e34556ec1196484f6ea68197e6c⟩,
⟨2,5,47,6,0x907b6d62d83a673a7a22b623808b2,0x3950d6202d2015795e954deb8a03140,61,211,0x43797a8c656cda278ddfae672964173c3333abad2422b21155142b67cdfe4da42d8a661d78e665fb3bc7c02822104828eb7c97f95c070011314e2,51,0x377bdc63710dc2b708dc1f703dc0b6fcdbef6f9dbe36f7daeb6b2dac7263c11f040c0e6ff3bf3efcebf36c39b06ac18ab52ab0aa82a8ca986a60a946a4fa8f6a3ca8b6a2ba8569e3a7729c9a7069a3a66e99414244f70fd0000,0x15e2d36bec6a6d6d2aeebb68318cc68de06c6d5cb718d0a13f5f020d65f850045032e695440cd17477f877e42f2f0c726f9ff7b4a1cd58a582b1f4a648f54956941535e8cac91f15ada64997758b3bed7b73c835cc5e1efb67a9b05063b636bccfddf55ed460a4ef0ed0139e6ec5825998b14fe31ea4ea521b7912b8b3998b29257191f32b55a933e6798329212bed9a82ab9bf9450a⟩,
⟨2,5,43,6,0x2031960290143c0d411e19edb1f52,0x4636530ddd450997c1c12dfec6b98af,31,103,0xd240eca45d85507200139011b4b7239675bc7acc83e9a3c540,41,0x377adc4370adc27707dc0f6fcdbef6fadbdf6d9db136c3dae76b2c46b0d1c22305dc056ff9bfd6ff1b586d3cb45ab8dae2ab00a98aa5da8f6a39a8cea13a8029efa7aa9dca700000,0xac9a723474a5d8426d51f882dc877397443cb13a3669571878a7dcfb57aa2487b8fc4c9218d00dcf58ea1482d23f9a1e677545d34bdb89a3ff0dfe76c752579332ab64062d⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup18 : ∀ a ∈ tests18, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests24 : List Hint := [
⟨2,3,21,4,0x1c3f81330d7263f72037e7024a133a,0x1aae41e6c223d01d,15,61,0xb249825c91b2b99e04a92,20,0xdc47710dc27702dbf36fbdbdf040b4f2d16af4abaeaa2aa5ba7729a3a6529701424000,0x8b691d467a2a3421ee3d86267b8f610dcf99ccd5d9a7a50533eb4ffd4f760f0c91⟩,
⟨2,3,21,4,0xbc1a12f765610b26ce12fb5643e36,0x1cb78f773a50def8,22,59,0x97a20cc69e106fb4c317c0ca7093f1,20,0xdc43703dc0b6fcdbef6f7c223039bf36fbebeb2fa9aeb6a8aa976a5ba8e6a37a77c000,0x23ae2178b283d1e37641808ac919e757fcd374f97dbb394b012f65b47a394db6⟩,
⟨2,3,24,4,0x95e8c4b914f6e196d1ea79888da1a,0x1ec495cc0ad6a5e9,9,27,30844017,10,0xdc436fcdbdf6b1b4f2a39a8caa00a70c000,0x2eee5476a33d99fdb809678⟩,
⟨2,5,48,6,0x1ac448485941317463e9788462c7c,0x3950d6202d2015793c4890f95e025db,69,389,0x425b2c1aad9a50aa16203a3f3b31dad112d3c1a7700aedb170af3031b48a1ac60b78e0ef1249502e67907178bf667a8882d92a67569041c5c8d0d001bb36faa7034fbd860564ad56366,47,0x3718dc4370adc27707dc0f702dc076fcdbef6f9dbe36f7daeb6b4dacb6b1c86f109c27705dc11f040c0e6fcdb0b2c1eaeeababa9a2a61a982a57a946a4fa8f6a3ca8cea2da8aea15a7069baa6e050913dc000,0x2c24d0bea42729c5194e7bfa6a120d7e1fd8e15d62a76ba2a4b8e4188f429f921f74370f330c6762ef45dc85631077e5c66ca9845943c4d0d524c53df776a91010be419240a1d99957b0130bd949736a3d1200896e10ae14b0b46426aed82886a10508fddb47376601e78b137b71046c3c1d861e4b8052cca128ee38912dcca36d311230d0d6ff2d5a593f031a00f3dfcc94cd60db932f08d45be94cea7f33ae9f7feadb5de046aac4c6417d56abe819192516f4b749f78f5110ca9bdf2b268eb4825c8acd8d68a8d83a9ee2259b73e33dfafb03d7499f913f21801a4af20f5af5258645ab3c7bfb76868651203ea8e97c014ca19c0c50f9ae8c04424d5355c29f607f662388768d20c131c3de⟩,
⟨2,3,22,4,0xbb6c272076054dced4fac0e80de70,0x1ca1286244d74056,27,93,0xb651cdb892a3cb310864ce5de336e39ad56c90817,25,0x3718dc47710dc27703dc0b6fbdbdf06cc193039c0c6d6baa52a8aa976a57a95aa39a8cea32a7ae9dca5c0000,0xc2eecd48ceb777ebb22e7bccc76206e7538a7573596545202f8e6e0172f6906d1734951ffbccf2ed4ae53d01c9bdb534f1c5700f7d43⟩,
⟨2,5,39,6,0x1be006cb24aaf1d1dd222926693266,0x3f0f67b5fcb125719b4c73220637b39,59,191,0x18f5c6bd0632f0ef3116238befb24088de0eeea622695956904c2b4d179cd9126afcc01b7d739ba97b40a9a09d532a99628a0e9ebea8fc4,60,0xdc63711dc4370adc27708dc0f702dc036fcdbef6f9dbe36f7db0b6b3dacb6b1cd9b088c11f043c07b01dbfcaff1bf36fa9b5fad40b4ead36b4d6d1cb446cc9af3ebabad86ab0aabaa8aa99aa39a8dea32a8569e5a78e9d1a71e9bda6e2997a65a995a5c050813f4000,0xdfabe1466fb6b626f6e05aee2209c096dc1cf127ac37b6a85ba17ca68158a09ed6b44e56621d12c893a1b07b21513aa34e21724872ed38a0ce095a600eb29e545068fa58ef9fd9da997b6f5a6f5380ad0412cc4b2f4dddef6d83771cade36e1cb63b4257b2f449acbdba828b99072b816a21a717ddd24e95605c6c48dedbcf506ce93f884e1f4d72b8f72ae3c7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup24 : ∀ a ∈ tests24, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests30 : List Hint := [
⟨2,5,36,6,0x1c87c908cef13f9be6cb850ff60c0e,0x390777631642b6f57c083dd6f146568,31,89,0x15b522ff4a825bcafcbc95838bc99a7b556fa0f4d3239403d,39,0x3718dc2b709dc0b6fcdbef6fadbe76f8dbdf6b3dacb6b1c19f065c193040c056ff1bf36d65b0fac1ab056bd2a99ea5da946a50a8e6a2da8b2a15a6e699da66e995a650000,0x190b9559e6e6810a2b1db453500ea3073d98cde0e91fca6dd4a2ecb9f3943f3d2b45b02f7d3692922d44ad322879f24b4f36d331e4bb0164f5c3fd⟩,
⟨2,3,21,4,0x2031966471c650e5bf55902cec092,0x14cc709321d78678,16,61,0x1892cd7e58065d638e6341,16,0xdc63711dc4370adc276fcdbded40a986a5da8faa3da8e6a32a7a8000,0x90daf9a9098bb249e00c09050930909a7b9998e6597dfd9b0f09009994901⟩,
⟨2,3,21,4,0x203360fdaf2d8349ed0c593e765f4,0x12a2e88e38ab08e8,11,23,13620701527,12,0xdde7703dbef6f7dac705dc126a39a7869caa6e4000,0x21e4e199f8f1edc5abb85⟩,
⟨2,5,37,6,0x9885cda72eb3eada925daa91be2ec,0x3302d8b292f6e6f786802dfe0b626eb,27,101,0xdb60c9fc8485c47a59ba276b262faaa80bb65f7839a,41,0x377dddeb718dc5f70adc23707dc0f702dbf36fbdbe76f7db4b6c4dad36b3dacb6b1c3d706cc11f041ac22ab8aac2a70a97ea57a94ea3ba8cea2fa7d69e4a68e9a2a67e9970fe8000,0x2011d582689c4b34f78d06d9fa3d4abc66b8e049db28ae3e960845c7d055610c95fa3d8d040373b11a04dc61644557192af3eba47b25ea2a68d588566ab98662a2034a4f⟩,
⟨2,3,22,4,0x2370edf78a01ee1f76d729277cef3c,0x234b77cd4446f101,20,59,0xb1bdfe92e94053b6de4b70fae0c,18,0xdc43709dc0b6f7c1cb06bac1aaa3a976a4ba92aa3ba8e6a27a89a9f1a734000,0x35a3d0feced00e3b025aa01f87f22736b852b415d53a1f6d23d9cbc75f8be3⟩,
⟨2,3,22,4,0x162741e46cd05557b470ee0b825eb2,0x14b10dad4fb72fd7,27,83,0xdbf6ed2039409ca5da61656e00e4fd6f3caffa7807,24,0xdc5f711dc4370adc0b6fcdbef6f7c1b2b56ad52b48acfab30ac6aa49a856a13a7ba9dda67298207e8000,0x136aaff125fed7d659a228b2449720277783ffd85f58cce4f28930fbde7c9e7f0db94730b0ec4c7ba58960e7da3fad93⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup30 : ∀ a ∈ tests30, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests36 : List Hint := [
⟨2,3,20,4,0x25e34ed389ea2f47438087c8c625e,0x12a51c0598291032,19,67,0x102bce40ac4d7437090e2a5077249,17,0x3710dc27702dbef6f7c76f05dbfc6a5da96ea57a95aa39a8dea33a6fc000,0x2ed3bae4da2f9bb317101f45cf47bddda957492c96ae4cfcb38a7debc3f20ad82d8b0⟩,
⟨2,3,22,4,0x1bde3e286a6a2437aa705d88d5c152,0x10637e686bec7230,31,101,0x453a913fef587246db8b8c6cc970f53c1e3cb6eafd26653ef29,23,0x377ddc5f711dc4370adc27703dc0b6fcdbef6f7c5bf119c1b2b24aa82a5fa95ea53a8cea2fa5e0000,0x5c2f090385d48ae139daacd2224fff3e1f9a6d53fcc5df67829d1a3e2eda830d3bbfbff3f630e63f1fb3265416e1cee78620771f7252eaf40a⟩,
⟨2,5,43,6,0x95e8c47b2826f0622e68efe7dbaa8,0x4636530ddd450997a116926d783ef5b,27,95,0x38f0841a88bb22f10155e501ab76ec47faf390722f,43,0x377adde7717dc47707dc0f702dbff6fcdbef6fadbe36f7db0f6b9dadb6b3dacb064c056ff9bfe2ff5b4f2d16aebab85ac02a62a976a5ba8f6a39a8dea13a83aa00a7be9dca702994a5f8000,0x3336b049fdf3843e0de8062e63ac19b70f960e842d593f055f1d47ec633b1e5f46a3e5721484a68f5619cb6707430f312ac9c95a0d421f4c6d670c949923651d⟩,
⟨2,3,19,4,0x11f2fd5e9867521335cca2b60f24de,0x12214ad200923fa5,19,57,0x2061bdc8082bdc5134ae666089c,20,0xdc47703dc0b6fcdbef6f7c756ff5bea6c39b056bbaab4ea67a8e6a08a8069e4a5e0000,0x42efbe7a3b0ef0bf28ca062a4d5b0f2cfc2d1aa9be0fbffc8d4f1e84eda270⟩,
⟨2,3,22,4,0x1b0b37dc84b9414f954a030fae1a06,0x14ad18431a8ad182,27,89,0x52b1da06b94cf2bde2ed08ceeff4afbcd53cbbae2f,26,0xdc63717dc47710dc27702dbef6f7c1cb065beaec4ab09abe3aabaa50a8b6a2ca83aa0ba70e98aa60a97b0804000,0x3e4688cbe1b5fbab052782835c976638e39380d5db66c108b4e7a0679c6f80d194e9a7127dfeaab73cfa2536a1063d48714c068d2⟩,
⟨2,3,20,4,0x2033612e9a4f851f484cb46cf1908,0x190e8ea433d5793c,15,53,0x4988fdc911f95c8c1a299,24,0xddef710dc2b709dc0f702dbf36fbdbdf023bfd6ff1bf3afabb4dad1cafc6a3da8e6a0ea8169bfa6f4000,0x2f9b0401d4b8082e65aad7c9fa67672dfe93082d77a241a6d721af13230⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup36 : ∀ a ∈ tests36, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests42 : List Hint := [
⟨2,3,20,4,0x9b816317c40ac3092a50dd128449a,0x2107142511799d0e,9,27,565247026404,12,0xdc43709dbef6f7c34f064c05ea5da8e69c9a680000,0x2d836f7334cfda87dd8148⟩,
⟨2,5,28,6,0x2661a8bc31f3eea1566e16267a5d12,0x39507ada7b0ea38d709884fdb44a220,29,97,0x1190fad6ec3790e53d352e66587ad98956cb4a50f578f23a,38,0xddef718dc47709dc036fcdbef6f8dbdf6bddad36b2dac70f7c37b08fc0e700dbfc6fcead42b4eacfeb3eacaab1aaafaa8aa99ea39a7b69bda68299ba65a97c0fcc000,0x51092335f6d9e4baa7d510036a17b5c87618a59b0494e06d4fa943dfd9a87b6e05a9d7e70b5d4d3abb76f472b7f1a6458122d43f087970d0467413409d517e⟩,
⟨2,3,23,4,0x907b2fd1efb08abe183ec6912f1ea,0x1f48bd1a0e16ce35,31,97,0x240527921b8061c82937284d55cb0f7f49eb9afc9d0974a1f93,24,0xdc63710dc0f6fcdbef6f7c05eff1bf3efaab12ac39b09ac15a98aa60a8f2a0fa77a9c7a5ec3ff0bec000,0x5868d5e9d4e317852becb6462cf5afd44a6bdf72e3055418288878debf3e43dbc7925bb4a827194ef71bad94d476d5f4c2f3dde6d885842⟩,
⟨2,3,22,4,0x20578480cdb8c23972377cb3104a0,0x18f1c4bfa8adf7e4,33,89,0x9dd76e4c6507b7e8653cf01717f5497db11d8f435dedbed1157c,21,0x3717dc2b709dc0b6fbdbdf03bb056a60a95ea4fa8cea2ba816a00a7869dea7729c71010000,0x5a8545d6abf748919281b9421505fdb6b7c582988096eb70f42de54cefe1a9481387f7230646681487036698b8d4ee72a7⟩,
⟨2,5,27,5,0x131dfca8b862a5849661e1785de3a2,0x3302ae0245842dcf670070112760f7a,29,89,0x4ff01ff42a8db66263c46e6ce16c8c00b9790ae2bcab11,34,0xdc4370adc0f6fbdbeb6f9dbdf6badad36b3c7df0d9c19303bbfc6fe2bf36fa9ab8aa9aa95ea54a946a4fa8cea2da8aea07a7969dea7729c6a704000,0x11cd9797d9f77d2df56917bfd69165e94685c4c09e44899a54c610b524a0fa3c3eb4fb4fd25504e56011c8c4a0cf3152b15afcda90abeafd47⟩,
⟨2,3,21,4,0x1fd9baf008ccb9daad371f5179320,0x14c3ac19203c428e,22,53,0x11ac80331f2870b927a5c98327f25e,18,0xddeb710dc2b709dc0b6fcdbdeff4aabea62a982a50a8faa3ca8b29f6a740000,0x1c9fd47db1bbfbd7f76525d684438b4d94e550eb7e560f4493a53e48⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup42 : ∀ a ∈ tests42, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests48 : List Hint := [
⟨2,3,23,4,0x249ef26662f1d61ca26acd6cba6820,0x124f1dcd9a833735,11,31,0xadc1bbf27a3b,13,0x3702dbdf6b1c22b023bfc6b78ab52a3ca8ae9bf17dc000,0x353a22976966bf03aa148d2b13f1⟩,
⟨2,5,28,5,0x98b42e931eef4b6af927375f748a4,0x4b154f6d645e39882e744fdcf3f49c5,31,99,0x14b6d94c8f9d8f90e0e8b8dd45345c4869ca836287433871f7d5,41,0x377adc47710dc0f702dc036fcdbeb6f9dbe36c3db076b4dacf6b2c19303ac0e7015beaac41b0fabc7af1aa5da946a50a8f2a39a8daa2ca8569eea7aa9e8a72a9baa5c460b17f0000,0x206f0cd2219318bc985bd34e076eac79c0302a10410239054c2079d2e64e1eff61978a59cef396f7977ba552b47f944953be3bd06e312664eb977c009a09c31492d23⟩,
⟨2,3,23,4,0x20573d4c93758b0171f971cedd5fe,0x14cc62207a3a871f,31,83,0x372d45951cef5c9a7cebd05fb3879d83b3b956eb655ff520,21,0x377adc43709dc0b6fbdbdf6b1c107039a986a5ba95ea56a8f6a39a8caa08a7aa9e1a734000,0x1173bfe573488ccc8e95909e87c2f84c54c439c5e49d9f4da35b704eb25d25df49f9af3ab7fe83a5515db7329230⟩,
⟨2,3,24,4,0x2300961f428e90241a111c1f2abb4,0x14c8782ac65cc8bf,8,37,7697179240,11,0x3779dc0f702dbef6f7c0e6d11aa2aa39a868000,0x61576b796c690fd86d3c26b4bbef⟩,
⟨2,3,23,4,0x11cc8d5c3795b97833273bd850ec9c,0x1f321f039c0bfe3b,8,33,15420240,12,0xddeb702dbef6f7c192ff9b446c5dabe2a39a800000,0x35086c4b9db52c144271e759a10b18⟩,
⟨2,3,21,4,0x22942c07d4e069a8b9727306e2cf68,0x2109dd1cabc54a8d,22,59,0x1929ec11e59fe705ef10d20ecba3b7c,16,0xdc43709dc0b6fbdbdefa9b142c3eb06aa68a946a2ba6e2996a5c8000,0xeae60404bbbbbb9bbbbcbb2f8bdfbe000bbbb73b0080bcb00bbb00e15bb⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup48 : ∀ a ∈ tests48, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests54 : List Hint := [
⟨2,3,22,4,0x3ed815661d747cfded9583972b568,0x1412a7904952a92a,17,53,0x32619ac475c1d23985eef2fa,19,0x377adc5f711dc436fbdbdf1d4c177041b10ac3eb07aab0a856a12a8269c11018000,0x19f58115b94f85ef984e656b09a53c6170e93d9f4cb057cf4ba81c07b⟩,
⟨2,3,22,4,0x3a2ef338d294302d0a31f5f331ef4e,0x21255d8f19f0230d,31,93,0x1da0e49a60c16150035003a237e51659c657c7ca5d93d3857a9,23,0x3718dc5f711dc43709dc0b6fcdbdf067ad06b1dab26a8ba96ea59a95aa35a8ca9eaa7969b917d4000,0x9bbb215577427f45bd3c7d8ad6a396d79a5981c9e84d1453b5e13e87573554ac77357216026625e1c3308dd2fa4f42a09c997c980⟩,
⟨2,3,22,4,0x1bd425db1da3b385828dd7bd4de5b4,0xe20c59507ac7c8f,27,93,0xc69ddd5e0227a7ffe7397e9521533b984ee7ccb783f,21,0x3718dc5f711dc43709dc0f6fbdbdf102ae2aa62a986a5da95ea56a8f6a39a8de9b817b4000,0xe1182e43a8772909cf6f23633fb844a09758958ecb0287cd4b5cc4b352674192b2091209daf01941cab50f98880227310b5aad⟩,
⟨2,3,22,4,0x3402054f9349767adc2ee7dd45604,0x1497efb8cb44cb6d,8,37,7499382,13,0x377adc63702dbef6f7dac6ff4a8faa12a7769a2a650000,0x12b3d7afad8385a46023ee73a48a992ea65⟩,
⟨2,3,21,4,0x19fe4423bb47eb0f1a69b2f92702b6,0x23468e266c14eccc,23,53,0x3330b1c51e69110134fb3d3d4de0beddc,20,0xdc5f711dc27702dbef6f7c487091c056fb3beaaa73a92ea4aa8e6a27a89aa15a78c000,0x11f3cdca6527d939c140a06f18ebc91a06cad556dbb73cb44eb2cea526⟩,
⟨2,3,23,4,0x260c27b533603626e7f910cec548e6,0x148e56237dd07347,31,101,0x2a348ff5a771e9a4a4da25fd3222fa363abc4e3a9360f8bb306,20,0xdc4370adc27702dbf36f7bfc6fcdb4d6d11ab4aaaea99aa62a95aa39a8cea320fe0000,0x10d7a1a4b5e02fe70b257d36b6d900aca6ef2eb5ac1cfd501d2e908933c5a661c9ee0c217b488fc5d90be54a6d33f98a08696e645868c6⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup54 : ∀ a ∈ tests54, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests60 : List Hint := [
⟨2,5,46,6,0x48997b277d9862749964123d0b0cc,0x3348b51decd6aef69373814d902aed1,17,59,0x163643ce822aaa4c87924f133,26,0xdc27702dc036fbdbe76f8dbdf6bddae76b5dacf6b1c2b2a67a976a5aa946a39a8b6a12a822a01a6f69a6a670000,0xbdbb58f6f072f70ef516907753c08129880004703c22621a6fe7c1d45b6b5a089e09c⟩,
⟨2,3,24,4,0x11f620b33e1b32fa5400956f49afe4,0x124f57982eb90625,17,53,0x12feeba12b2b26efa21b7da,15,0x377cddeb702dbef6f7ad2eb48acfab24ac6aa35a80a9e3a66c000,0x71711057c9f09dbea5f3c9d95e25d8db0ea306d20425ee518⟩,
⟨2,3,24,4,0x216d28526fda401b0682f39dd27c6,0x14cc6220a3148d31,17,61,0x3e611f73e06fe7f603c7217,17,0x377cdde7709dc0f6f7dac7264c05aff4aabea50a8e6a2da8b2a07a734000,0x23a2304086dae6875c9d9118ad6b29f04be95e8884b7f2a5da34570dc921d96⟩,
⟨2,3,22,4,0x3a2a3bf8d008669f91a48032bf4f3c,0x19317a288d6f2b46,31,93,0x52d4c9509561aa7168dd58abe2d933519e14177b7eb14a868,22,0xdc63709dc0f6fcdbef6f7c05ab64ad22b41acfab24ac76a56a8d6a0fa6fe99ba5e44070800000,0x2a101c66cc58abf2de8d1647c0b07e42be082a8b991247c1caaf4ce3f723aa31c820e5b15c6cf208656a135203ae70c8351caaab⟩,
⟨2,5,39,6,0xd92d1794fac1d0d13801e17e182d0,0x4b18a8f9c8233936b8655113b4d4be2,47,167,0x267a94297b654456609a54f80fc611ffc1a21cc7e08d4b45019033aa9e93e8a563c0079013a799d99313d7a,57,0x3779dc63711dc4370adc0f702dc076fcdbef6fadbe76f8dbdf6c9db076bbdad36b2dac70b3c277064c0e7018c05f015bfc6fcdb236c3eb0e6c1ab056bf1aac6aafaa32a57a952a51a93ea33a8aea0ca81e9e4a7869baa6e2996a5fe977a5c8a0e17f0000,0x60dccfd5136780262ae82a3fc9682ee73e463d2bd4bdd447a5fb3ee8e6116636b0a9a66bf6b224ead3c70ee9c659f3ee1d40e1c4380d58584b33d558e55068bb2416e604f65abc781764491fa051d17654793c5d697f6ea7dd96982fd340e947bf1bb5b9d248d36299637b727793de2a5273f982e43c7347e2⟩,
⟨2,3,21,4,0x34024b42e7db23195832cdb4d6682,0x13f12a329cff18f3,31,83,0xb7ab10f087b794e35709d01418a0215ab5a1925b207a50baa,24,0xdc63717dc4770adc0f702dbf36fbdbdf120c346fcdb0e6c15abe2ad5aac2a8ca9a2a3da7b69e3a664000,0x16eb5569ebfca6fb1d14339d6b414c7a99a5e681e16da93eea8d0686f415c43c11f0542e7b0ab6fe9463206f46806f76⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup60 : ∀ a ∈ tests60, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests66 : List Hint := [
⟨2,5,28,6,0x2031966471ce03aec250b32dd235e,0x45a3709f045a3946a4d42699def890a,19,61,0x115a8b6353991cf7424ed92ade6b,30,0xdc63710dc3f703dc076fcdbef6fadbdf6badacb6b1c177015bfe2faaaa9aa82a98aa57a8cea0ca82ea05a7aa9e1a6e85f8141c000,0x8553d771023c201ab925c6df0c3114549fcd9c12b75ce4cca160047184d7ea8ec4f52ffa2f7⟩,
⟨2,3,22,4,0x1cee6f77f2c12877b14cd424a59e24,0x1ca13784d9b13278,29,103,0x61f1b57eaf439c8d802511148f5f327970eff7e3a1ef78,25,0x3718dc5f711dc43709dc0b6fcdbef6f7c24703dacaaa5fa92ea4aa8eea39a89aa07a80a9e5a5de972182c000,0x335e75aea2a675ab1234d9809094be9a8a1d94b666423f83fc1076ffdad7a6299acd231858b608d244d2e7f4e2208d001e2fe0214d6b97523f5f6552⟩,
⟨2,3,22,4,0x1ab3dd6c0e4bf73e59444be24f430,0x14fbda4c827e79a6,32,89,0x4d4bedd7e1a5ed5c93883cbda39bffab718b8a6efde09fd3bd,21,0x3711dc43709dc0b6fcdbdf24dc873064afdab85a986a5da96ea3da8e6a32a8169ef1824000,0x56487778093f3b715988f872ab0a365447f39265b35d56288994c7e1ff55b67f8066fc08f53c23529dbd7e134ec0fb5c18⟩,
⟨2,3,20,4,0x2b9fc9b7a507ff360bace9403dd2c,0x14984abe3d25a6ea,8,31,4437521289,11,0x3711dbf36fbdbdf175a97ea3ba86a9c9181c000,0x167bf32532e89629fa4a2575377⟩,
⟨2,5,41,6,0x169aabfad77bea9ebf4c3d970e25b4,0x39e00799bfb760bd297eab605a8207a,47,147,0x397a27b8fc784d4eceef316bc1492d5f57693a5a903fad9e2a6a40a43a72333469aee1206a5dfab7c647,44,0xddfb70fdc2b707dc0b6fcdbef6f9dbe36f7db0f6b6dacf6b2dac7040c0c702abf5afacbeaefa9ad3ab4bad22b3facfab2aac92b1aaa6aa76a976a39a89aa15a846a03a6b29a0a5fa97ca5c0000,0x10c5f1bbd71660d812589db52f9a265f351ce39604b2e806c9c7c3fbe89ef16afd790c4989063a8d2638c7bc6681534525446d4aaf631e0b8617ce09ead52efa24f0bcddc1687002a0151705ce7ac74c425ccdf0f40120eebdfcb4574520c930b014b1a7a⟩,
⟨2,3,21,4,0x1385857c5c4acc1439cf3181021802,0x10638cdb13770d5a,31,89,0x3093d01d518917755f1823dbbb276321b3265cefac1658e876,23,0x3718dc47709dc0b6fbdbdf2fbc1b7039aae2a61a976a57a95aa3ea8e6a33a8ca9dca6a6970182c000,0x4acfd4bb25e9d848025dd473147964d441dccd372597c8a68b0478b6a233a9ed556d0e4339d6e14a934a3de6a5a7720735652⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup66 : ∀ a ∈ tests66, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests72 : List Hint := [
⟨2,3,19,4,0x11f2fd5da871051672a83be41df0c4,0x1d22c6c5875f525f,19,53,0x81a70090dcf087d3eec5f2f14e7,17,0x3710dc27702dbf36fbdbdf088bf36aa6a986a5da8f6a39a8469ca1420000,0x118762315d74f1c49d03099da0a610648989027a1f0749cbcc9aa57⟩,
⟨2,3,24,4,0x5798542f5c014ba0b4fe63be17ce0,0x1425a1b1b63adb7d,9,31,915903888165,12,0xdde76f7dac72fbc177016b4d6d16a856a0ea68c000,0x5102c9443aa3d12c0186eb8b217b⟩,
⟨2,3,22,4,0xc30591a82a6b712c5d2a8f34c4c7a,0x1ca38731c4136fc2,31,109,0x42210dc98a024396c4863b87c1c78b807974a5eea62b6c2595c0,21,0x3718dc5f711dc43709dc0b6fbdbdf1b0c196c1aae2aa5da96aa39a8daa09a8069a21828000,0x29f482d6a44979e1bc0351f55d963f09962155126e8de610d47368cbce7245022e4b8f73222671e043c6f97f5e39a6a47117e8e8c11b5f40beeaedd⟩,
⟨2,5,41,6,0x11f70631485f5890858a722f4d7a1c,0x390e4f902c4c95e22c5e5f0a33ca59a,29,103,0x8c99df539e7e807b41878cf8e3cea09882c482ffacc4f55e,35,0x377adc63711dc27702dbf36fbdbe76f8dbdf6bddae76b5dacf6b1c0e6fd4bf36fa9ab8aad3a976a5aa946a50a8e6a2da8b2a08a8069e4a6e29a72bf8000,0x106a8b49e528cdf145bb6b01add8aaf07205224fc386718f19d0c2fa7dff4a732fbc6885144e394533732d8481917fde9cdbe39c19ec46628cce49e7e92189c325c58⟩,
⟨2,3,20,4,0x1a85f98f2c26c43f15e6699ddb63aa,0x1ef91afc18b4b9de,15,57,0x1306c1a6a7f4735ef1b5a7,16,0xdc63711dc43702dbf36fbdbdeb1ba976a59a92ea3ba8e6a35a734000,0x9005d0c999998996aa7dab100003e999a09923c0c990490d0f000906c⟩,
⟨2,5,27,6,0x95e8c47c4c58944851ed5ca020368,0x3fe82c93c84e62beb28703546117097,31,95,0x675500f6689cb33d5fe68f6e70e1ad0744230553dd9a867a67,39,0x3711dc43709dc0f702dc036fcdbef6fadbe76f7daeb6b4dacf2d7c52b0b3c19b02bbfd6ff1beaafa9ac02a81a986a57a95aa33a8caa0ea806a00a7929c6a6e69b8182c000,0x3d4c1b916e9f9e2e1db98ad19d4f4ab512d0d7b0f8fb1d11e452dbb28d94c8703d076a6f1927185f9d669f2ecec0036d17a106e9b00b2ceeb72a9b045e9698⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup72 : ∀ a ∈ tests72, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests78 : List Hint := [
⟨2,3,19,4,0x11f31a15b76fe3ea55f13071b52524,0x1cd3e4fbfd0d8bc0,11,31,0x663f377c763fb,12,0xdc63709dbef6f7c05aff1ab4aa62a986a3da5fc000,0x634bce6af73ccedcc594fd053d44⟩,
⟨2,5,36,6,0x2383c367ab060643e126f8a33c1d4a,0x4b6230c1d4c39088e9479bb683331bc,31,89,0x2b7829ec625af4991b697cd15012ad4e2cff65a4d30231cae7,38,0xddf3779dc47710dc2b702dc076fbdbe76f7daf76badad36b3dacb6b1c587160c4ff04ec0eb016b192b56accaaf6a986a5fa8f6a3ba896a19a80ea01a7469aba698000,0xa3ba712ea31efb1667d04132a3d622d3b1125d3c0744c1d57d41d9259e4f4f25c509a2e628a19f2670305c75511077c25d076b658457bd40ad86⟩,
⟨2,3,23,4,0x9bf258c070f1a1502faabfcc45526,0x234a2978e03f31eb,31,89,0x78c2603382667de2e50d628b5c220fb6996317c52065ffc6bd,26,0xdc5f711dc43709dc0f702dbef6f7c23eff2bfc6fa9ad22ab1aa52a5da966a4aa8e6a35a89ea15a83297c182c000,0x386049d661f716b3dfd092ff73ef5063e836bcffedc60bc801313d503fed5ca357c8e9a1856ccc665c47e8ee90db6cccaef863b23⟩,
⟨2,3,22,4,0x203196a45dee245a856777012160a,0x14c7a4817bce27f0,19,57,0x3fa5a2269e37df971fcf3881d2b,15,0x3710dc276fcdbdf6b1aebaa61a95ea3da8cea13a7729701010000,0x4a355c366e3f4931c40a670e0653017772936be6dfb0d30fa06b41a6⟩,
⟨2,5,28,6,0x20319610b5f69d4bdf41bad1a5088,0x45a36e7df629e8c1be8d8a3dc7a3f1e,15,47,0x108d6e740e11573707,24,0xdde7711dc1f6fcdbef6f9dbdf6b3dacb102c3f3065c126ab1a976a51a8faa3ca83a9e1a7005f217b4000,0x7faa8b7fe558253f9c3782a8460975eb6df51c76c127069ac422c0⟩,
⟨2,5,30,6,0x34020623574dcc58793551106eaa8,0x390e4f902c4c95e22e00806b11507ab,31,107,0xb556c514b807a28e8828d1d854492066be4a41f1017894555,35,0x3718dc4770adc27703dbf36fbdbe76f8dbdf6b9dad76b3dac71f8c23eff3bf52fd1b0e6a5da96aa51a942a39a8b6a2ca82ea08a7929dda6e29a7a5c4000,0x1971a3448d8da77a8eee840415969d7e54b992f62f7bc6f9685ec6f605bb2232337af01be4c28e8920404bfd8e1f4da4691d4b455b89cd08f559bdcbd6b6b9e4e29e6b8970⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup78 : ∀ a ∈ tests78, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests84 : List Hint := [
⟨2,3,23,4,0x2298181d576ea1ba639e0008e47cd6,0x2109c0375c91c8fd,19,59,0x2a3f04e3ab14072f3e1af1862ea,22,0xdc4370adc27702dbf36fbdbdf0acc192fcdbea6aaaa986a51a93ea3da8b6a2ba6ea99d182c000,0x832a1e1a62b03b7ec09d8c4168c8491ca2cae7d3e1652c444e529c3be6546789ee⟩,
⟨2,5,33,6,0x95ea9026348fa3a872f5ea20f80d6,0x3950d66bbe52a22e586575deadbe60e,31,103,0x1dbad62f73819a56b4a7d8a1c8a99e5c8fcd4a42f7ecef272357,42,0xdc5f711dc4370adc27707dbef6fadbe76f8dbdf6d2dad36b3dacb0acc12703bc0eaff3beaec4ab0eec39b09ac1ab05ec15ab56a60a976a5aa946a39a8b2a13a8069e7a6e04fa0ff4000,0xa6a5a16a8c0e18fbd25ca541ce1a6905d9decd95608162812409129af5a0d13f8ce5ad7dbd1cc3f49cfd38b8bd534ac557a61737b73001b3c99964268dacd40f719d9dd89f6⟩,
⟨2,3,22,4,0x2b9507f2dec586593c4485797351a,0x142cc8ed4ebc0f1a,11,31,0xbbec34d1ca783,9,0x3779dbef6f7dac6c5dacfea0fa790000,0x394178d09d89bdef3174a7389⟩,
⟨2,3,21,4,0x22ea929e560c3dc1fae9e1b10610e0,0x232ff6a224c362c4,18,53,0x89e4f11d6ddb0ba1c12073fb,16,0xdc5f710dc27702dbef6f7c342ff1a92ea48a8f2a3ba892a0ea740000,0xa00ad1aba3db002a0daa9c5a005a8aaa697aa6040aaae0d0a0a0f⟩,
⟨2,5,40,6,0x95e8c4dd09ce44848e2c90aa1c29c,0x3950d4190462cab39f6df844bbc0d13,31,101,0x230b414c231e31b99ecd8a02ae07359ffda83d1ea3101cb7e,33,0x377cdc63711dc27702dc076fcdbef6f9dbe36f7dad76b2c193040c0e7031bfd6a62a986a3ea8f6a39a8dea33a81e9eda77a9c6a7029bd141c000,0x212683dc31b0c3e0de6996809296e9d4d3eb29e4d22c03639b4296275748b13578c05a51ed0c55e1588719c722ee62bfef08d505ef337b74b7c3691f99aa99e6⟩,
⟨2,3,22,4,0x236b36cdda6103e5baeefbf33cefee,0x21255e3f6d77fa31,27,89,0x55d8c744aa5e5e199f09739d7190d71539cc5852,26,0xdc63711dc4370adc27702dbef6f7c3d30d2c0eab24aabea62a966a4ba8eea39a89ea26a7ce9baa6ae977181c000,0x3d67aa0ace8b450680a1f76b035669b9bfb5cbf93d830b797b84d1aa2698920c70ad7a97c5d8917b2c80c0292eb97b626ce50caba⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup84 : ∀ a ∈ tests84, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests90 : List Hint := [
⟨2,3,20,4,0xbc00f91033e2e123ebd1850bf2c22,0x1890fcc00d2c88b1,25,79,0x11ea2a0e0f3e21b00b0a67bcdfb569f68af720,25,0x3710dc2b709dc0b6fcdbef6f7cb5f017bfeaff3af4aa8aaa0aa57a95aa33a8caa00a7da9f1a7729d0a5c0000,0x4e04435f87034cfde9405a28afb02a861130e85b788607867bbed09e0a95b1b61d6a349d47878376461e91fb40fa⟩,
⟨2,3,22,4,0x9085f1ef9586ce42dddcbc0a58c82,0x1ee278b3707e4faa,41,193,0x16d77b600fb6364b392d49b050e10abfc13df606adcd01350150cee8391ed506f299faaa6,25,0x3710dc2b709dc0f702dbef6f7cb5f03ab262b85ab72a62a986a5da95ea56a8e6a33a8caa11a7b69eaa71c000,0xdfb4ab801aa474b10d6e7789ce53877e649e3b39da79f797fda3554b51e07446aad6fabd95bf31dcaa13e01c8fda44ad132dc101d64198af67f76ad7275fe4f8d66c4edb2a64ea62bd1970ec1bd16f8688e8bd929d6542258fb45d17b1c1dec4154be6f95d4ba78c94cb98204973cac4⟩,
⟨2,3,20,4,0x2bdcc0a9c9f825c9663ae5fe32d9e,0x192c815eafe21552,25,95,0x377557e7f3c92756f571b0dadcce9febf08ab5f5,25,0x3718dc47710dc27702dbf36fbdbdf342c49f0acc227072b462adca9daa5da95ea56a8f6a32a7729970fdc000,0x998669daf9de7b0c78cb871ca573787009e7dae135200d177b94c71700e157962cf80f564305de89567e6b577c1713078abe4fbbc746a0⟩,
⟨2,3,22,4,0x236b7208e5a1c8250b78464d9e56d2,0x232fca9a0d9ffa53,23,83,0x63bef53cdb15ba0ed02d825062ac08380af,21,0x377ddc43709dc0b6f7cc7b167bfc6a51a936a4ba922a3ba8b6a27a8929eaa7969bfa5f8000,0x120ac8303f2f503269dc2b694f9d51324bce05158da7ae4f59ad7e6793a60aa7d9e14fa34a9d1157e90ef300f1ce⟩,
⟨2,5,42,6,0x2065962cee2d4ef7b7c105affa91a,0x39e38a01d95cafe32d6d9725234ba5b,17,43,0x40957cd1718f81e8dd0f8df,21,0x3702dbf36fbdbeb6f8dbdf6b3dacb0b4c102fcea98aa60a8faa3ca8b2a13a77297f1420000,0x162a50f2b1a20e0839e60a7736e20ebebea019488d8d76e6⟩,
⟨2,3,21,4,0x124254a47d950acdf6d9755e31f364,0xdd2a8490dd49d94,22,71,0x21622a48c9e3b30bd5065b7c549e9fe7a,15,0x3710dc0b6fbdbdf343c6db0d3bf36d40b472a5ba7869ad0ff4000,0x216dec9640ab9ddc303de71188cebe8b09090db8f824cd6f33587d2d2fc03db43b504⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup90 : ∀ a ∈ tests90, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests96 : List Hint := [
⟨2,3,21,4,0x1d15aa9c7a1a4f9bcc62eeffb9360e,0x1ca13784d9b13278,33,97,0x2e6eaff628acc925be4aa4a2fca3aa79626c00a4c3e4d0e4804e5e,29,0x377ddc5f711dc4370adc0b6fcdbef6f7c46706cc062fcfb3d2b30aca2b1aac4aac4aaf2a57a92ea49a89ea25a7729aba65c000,0x9aab79e1b7fc4d98c23d4ef58670c05c99d4bfc227bf85ce807b7e68294240aa3af9e7ec29379d948c6230072435f1f9bd5c3a50f43c587ba⟩,
⟨2,3,22,4,0x39aa614b4ceb63d5f0c7263e1e63f8,0x1ee5114d89075c12,33,101,0x1cba961d60e243d3d7d9066534ba7fdf6737744f1326d939d89a95b,23,0x3718dc47710dc27702dbdf192c5a303aacdaa82a966a56a94ea49a8dea35a8caa15a7be9ea1828000,0x158688cec87a87e42e59f4212e5adb5c38a400b6fa0dc8be7bbe7a4b2d62933331b51045833260fd7136eb4e6909961eaaec2348cb16cf702f4⟩,
⟨2,3,19,4,0x95e8c4732f92da687d254a39619e6,0x1ab719e1fce75896,10,37,2571351630,17,0x3702dbf36fbdbdf295c34b089c19301cc056b05a96aa39a84a9ca182c000,0x744182843bd25c3cd3b3c178ed32cea5e0a478⟩,
⟨2,3,18,4,0x22e514ec7d4e910a0f0dc3fbcf9db2,0xff4bea16e4bb19d,9,27,57732426,16,0xdc47709dbef6f7c9af06cc19b039bfd2fcda986a60a8f6a3ca6fc000,0xad9e060b445c7d10cd2c00e83cf⟩,
⟨2,3,23,4,0x1dca95511fee3fc920a3ed39ab7a0,0x14ff763d7a272a49,31,97,0x2c24008ff4ebcebe7b3c07ee0ad67a0d7d12a1ea3ca37ba76,24,0xdc47709dc0f702dbf36fbdbdf2d7c91f08fc056bf6a9a2a57a95aa3ea8cea32a78e9c4a6e29991828000,0xca2c7f6959c83870b2aba0502f98ccf222e6e3357f6a489d18b86e46e85ee1b27b70d8883f27a4bac4ffd27409249b566029c5e831279a⟩,
⟨2,5,27,6,0x2632b4726d9efab94198f3d08e50de,0x45ecc7501bd8c45d7b90ed563db0d82,47,141,0x48a979560994b0e3448b0039facc06d1019cb425e060290edc4a649d808f5d8bd48d45a114dba573583e,47,0x377cdc0f702dbff6fcdbef6f9dbe36f7db0f6b6dacf6b2dac7162c006ff9bfcaff1bf42fcead3ab48acfeb3eacaab1aabdea67a966a4aa8faa39a89aa0ba7969e1a6ea9a0a66e997a61e977a5cc5f817bc000,0x186abe43d188949b683f29b17ffc50c10d09460dab4bcb978f726f11aff038a35f7e0d2ffc3c3f8cfd9955f56c7e9e8e84cf1cea77adda232aef6b1ebb99362b8fadeec8a18576f273c4479c3af9166aed829e354637ce8131e0daa187f95d881909⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup96 : ∀ a ∈ tests96, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests102 : List Hint := [
⟨2,5,23,5,0x16532ce664f1fa4ac377d1801c8e8e,0x3f083a14787b6a1ef15aa90e7d95785,33,115,0x714f7138e699527fffcd891c747ade6702c969ace348034fdaa982,44,0xdde3711dc4370fdc2b703dbf36f9dbe36f7db2f6b3dacb6b1cb5f126c223064c102fcebf36d3cb4ead35b45acc9b222b8aadf6b61aa52a8aa9c2a3ea866a15a7729baa652983a5c0a0e0c04000,0x4f3c81b2b7ce5bc7dae667d9fb8e834b42889b112f6ce7f2ab06924bd351b93c2e7f799f05256d424109b7ce37d47d865a90745089facb6d567408e31076af3ce82be889648bd60bdb03429086c0⟩,
⟨2,3,21,4,0x368ce340354627ac1c79d6eb2813c,0x18fd545375b2f9f0,31,107,0x879eeb882c56e0ae7b9f04336de5514aed6be01c71d3c140,23,0x370adc27702dbf36f7ce47039bfd6d36b4d6d1cafc6bcdadfaa8aa99aa32a81e9e3a6169751010000,0x2db50a6762e911876d5d4f71e326c031cedb27b4e4060fa1a05d68fc46bd0437b34f248186a3db8f2e715d16f3c5042be44f1cc422361870c6404fc0⟩,
⟨2,3,17,4,0x1b58180029cf592abf3ad3ad129e20,0x1f2e9ae0a7f84507,9,27,1418805791767,0,0,0x306bbfc704e0003710c01eff3dbf3710abdb6f7a8f6a56dc276f7dbdf31ec52f6f7bf3712d0002a56a8cb6fc⟩,
⟨2,3,23,4,0x1a15ebe20f3ef9e7d273cc211b51c2,0x22f43b01c7b98bee,19,41,0x10f597c45af93ecb67f4ae8090,15,0x3717dc27702dbdf21bbea6c8da95ea51a93ea33a8b6a2ba78c000,0xe6d8fb99e7179cfe8246bb978dd4c3963fa79923⟩,
⟨2,3,21,4,0x1a44fcecfb30611b45340147284e0a,0x21242ed77aad4acd,31,83,0x98dfc65d6751731c88b15f8951420a5c9de982fb4c9fedf9,24,0xdde7718dc47710dc27702dbf36fbdbdf23fc19ac1ab056a94a986a4fa8f2a33a8ae9e3a71e99ba658000,0xf4e5d6f5d0cd19aa8b181669229ed31d0ed814d9d8b33edd66832e82a1397f65a8d51411c712124b6435368da4454bf⟩,
⟨2,3,23,4,0x134839057b6057a30d81088849a5fc,0xc50e4c2741d98ff,19,47,0x15bd0e858c81c7ea68edca46352,16,0xdc5f711dc27703dc0b6f7aa36a61a976a5ba8f6a39a8de9f6a770000,0xdaa2da0d04ab08bacaa0db0000adfc5d37f46aae19faaaa⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup102 : ∀ a ∈ tests102, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests108 : List Hint := [
⟨2,3,20,4,0x9592b46bd6ae24bcd3f618576f1a6,0x21089e92575f0f05,9,31,1822932594440,13,0x3710dc276fbdbdf2d6c2b3039a976a3ea8dea07a744000,0x3e24bdd434175581ee6d2089cced8⟩,
⟨2,3,21,4,0x4c3c0eea8bd0f26270075c3ee0d9c,0x190ebfa9359fd5aa,31,89,0x4d480f556f898310c7d8359e0b03261a2a91234e037f1aeb23,21,0x3717dc4370adc27702dbf36f7c1af040c0eacafad3ab3eacaab1aa976a3ba83a9c9a680000,0x16a751bedb2a3eac3268b47d0c6668fe69cc94c08aa18d08d7db8514dc78838668d7c184b9aaf054ddf6ac18b98eb07c64⟩,
⟨2,3,21,4,0x1fd9baf00328b61972fe0f700ced0,0x14c3ac19203f3a3f,22,55,0xc68d9744cce4f57bc0dd8e0969b8b,17,0x3717dc4370adc27702dbf36f7c0e6a62a986a5ba8faa3da8de9f6a744000,0x13e191099288d876daba2be41eea04904c0935034039588a578a5b3e5⟩,
⟨2,5,22,5,0x350998ca8c344c1d52bce2962a312,0x44caa9b797cea9d3dd14f9d175f8c44,8,33,15511865193,19,0x377edc63709dc0f702dbf36b3dac7040c0e6fd1b12ec26aafaa9aa77e99fa5ec000,0xc1bbd660f973a77bb52e5320e4c76dde6a2⟩,
⟨2,5,23,5,0x250a12b577f450d561212c3f61c53a,0x3f083a14787b6a1f16eba8c264a270c,17,57,0x7e50080ef0786827a2b340be,30,0xdde3709dc0f702dbf36fbdbe76f7db2f6c2dacf6b2dac72d7c25efffbfcad3cb45ab7dad9ab61aa52a70a786994a60e981a5c0000,0x531436f639d61336449234587bc88b41f7b015085dc995d8ea43e0a5b8731807c481c3⟩,
⟨2,3,18,4,0x1bb0103ad0bd0081f1cfab46931706,0x190e8e92a132fd17,15,57,0x21618ef4d8a172ba793f,19,0x3717dc27703dc0b6fbdbdf222c193015bfd6d40b4dad12afc6a5da78e9bda5d4000,0x301d2f47161af67cfaf96633ac2dc926bad240938d0b9d446f3ca3987b310⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup108 : ∀ a ∈ tests108, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests114 : List Hint := [
⟨2,3,20,4,0x20336167ad32d532b9a14ee534530,0x12a8d594f6b50ffe,9,27,42588618939,13,0x3779dc0f6fbdbdf6b1ae6ea56a8f6a39a82e9eaa718000,0x16ac01908c0a857102ead4ed7⟩,
⟨2,3,22,4,0x1f03129b7a1e0a660661e075cd7082,0x1a9420899df34eb3,41,131,0x12f059adb60acc1d45fcda65aa7f2b9cfe89eadc25bd77063e112aaca17ec80f1b3cf9b3,32,0xddf3717dc47710dc2b709dc0b6fcdbef6f7cd0f12dc0e6d36b4d6d11ae2aad2aabaa5da95aa3da8e6a33a81e9d1a6e29aca652975a5c0000,0x58f6b80d6cef3bb437a2eec0b5a76b36d6b02d6ddaca05adfb26d62e6d6cdbb645bdbb63760587606015f5ac0f82c0b4876c005c0db3ecdac003bbec5ad9b59e4b60b606580b7b565c6d6a02d6b5adad5ac0⟩,
⟨2,5,43,6,0x1a9bf06914393fd7c688ecd13a87fa,0x3348b51decd6aef69515a2ae6db10e2,21,67,0x127394d2803baa221c2b81aa84790,25,0x3709dc0f702dbef6f8dbdf6d9daf76b9dacf6b1c192a8ba976a5aa946a50a8e6a2da84aa08a6f69a6a670000,0x4f640fee8cccc10be05f10797ac4c8f2e0c856a80123014d49840fe90ac50ef100b8b6fe969b1⟩,
⟨2,3,22,4,0x31bee1f098327e8e1698ce2c04cba,0x12a27dacd2b68a9b,31,95,0x40cfcc35fb92e8bd4f7ae06024b383f6aeff0bd3d80dcf0b7b8,23,0x3710dc27703dc0b6fcdbdf2d7c222fcdb262baea98aa61a95ea56a8cea32a7da9f1a68e994a628000,0x174a0b4fdb4b1a4539d766c1e074aceed4f3e3185d469b45355e8a33b12c29c3900f7ba5f2c0119710d2c26bc61ab92d0093939b3b7d⟩,
⟨2,5,43,6,0x1a249786c4fe235b8a68f477d1e748,0x3348b7264243493d4c901b5d1c3b67c,29,83,0xc20cfb1c4b9933cd4441f868fb9057486d762c59e4d984,32,0xdc43703dc0b701dc036fcdbef6f9dbdf6bddad76b3dacb0afc05f015bfc6aaea986a5da96ea57a95aa37a8cea32a85e9eba7369b8a6a4000,0x7ae7feb9deeb8bf1c81d1b341f31d0013cdf7e1bfdc305c13bcbff0619dd7715d034007cace9d190c5be558df7f443e5e1a182f9⟩,
⟨2,3,18,4,0x20012ce11b165524fe4c8e2c5c3e4,0x14984c1e92429db6,9,27,3023156873565,12,0xdc63702dbf36fbdbdf039a98aa60a976a3ea8f0000,0x18788f10f7c97dc1f1d7fda8b⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup114 : ∀ a ∈ tests114, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests120 : List Hint := [
⟨2,3,20,4,0x229a70b75cf3e68a369e7f78f2aa8e,0x1f512ab7f11008cb,19,67,0x1dd2aebe81ae40040bf961be83589,20,0xdc5f710dc27702dbef6f7c6db040c0c6d40b4d6d12b2b2bcda8caa0ea6fe999a650000,0x465650aef10ba30e8d6b2e6aba0a40c056841fae87cfe965ff133589f77d7ad152058698⟩,
⟨2,3,20,4,0x1b0b37dca47eeb40860c1482c0faac,0xe0683be85ad8501,19,41,0x302845f36095c6478a9a260c0,21,0x3711dc2b702dbf36fbdbdf36dc223064c05aadca976a39a8cea32a8569eaa7429701824000,0x10274af820da97a5f2c2952f75bbf0a9b9d6ee92ca2b83⟩,
⟨2,5,27,6,0x2292b54cc8f4b88dc4308f8ec5a020,0x399db189ad064138838ecbb1281cbd0,43,149,0x2e2c0162b4d11fdd4d7407ee9beab1978ab088e4a8cfbda89bd8928b49b121772ec5fbd62e1b8,53,0x3717dc2b703dc0b6ffdbf36fbdbe76f8dbdf6d9daf36b3dacb6b1ca57103c3d70d3c227043c056ff4bfc6fcdbeaac39b056b85ab4eabcaabaa68a99ea5da942a36a8b6a2ca7d69f3a7769c1a6e69aba676995a60e973a5c43ff0bfc000,0x12fdbe8ad33c0c29083adb02297faf19eb766d66cd22ca0f838e7e8c1bcbf03d036834abf2a410404f676bec4dd59e0c520af11a81221046ea06af10aa7a30e8c1755b65dd6379c71527493a14bba2c3c1be03e5b06e69cee603b9f3df3d96f723a56da9e21c729884aa1b⟩,
⟨2,3,18,4,0x3a3602940f9a75a64de8bfb89c0420,0x234b7886330ea0f6,22,71,0x93600b7b89213adc1b4a7ce9c5,19,0x3711dc43709dc0b6fbdbdf1b6c4fb015ad86b2aac76af9a8d69eba71e9c6a5f8000,0x283b38ed0ec125cbab56e3f5df692d5e52dce53331736a375aa3ae81e01f51af9e704b85d6f4⟩,
⟨2,3,20,4,0x93b5c385e97149bedf3f2fc7b2818,0x1edc3e610de025c2,18,47,0x12551ca1aaa8d284893a1a30,16,0xdc2b703dbef6f7c76b127c396a5da96ea56a8faa37a8cea03a6a4000,0xae70cfcbcd0c84ccc0300c0c965c0d20cccedf0cc19ccca⟩,
⟨2,3,21,4,0x1a0c62d890f82d131ea65935c4fc50,0x21242e275a534bac,31,83,0x72b7c04daee81201d04b3dcd92d05f971d69606a127e62d35,24,0xdc5f711dc4370adc0b6fbdbdf199c1ceff2ad42ac6a976a59a92aa39a8d6a27a856a0ca6ee973182c000,0x115727139262ecb82e8ca8faeec2c603d2dc46a030ad9e1438ba286c18ff869832b26325862661484dd10a5b47da7640⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup120 : ∀ a ∈ tests120, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests126 : List Hint := [
⟨2,3,21,4,0x205784c79342277de9923161aac86,0x1912114c8642e7f7,17,59,0x3d1a46bfe22537ede8607e3a9,24,0xdc6370adc27702dbf36f7c8ff1d5c2cf0adc1b3019aba2a61a982a54a946a4fa8f2a2ba84699b182c000,0x1224df096f479dc6a61d425fb49e580629a207d55f63b3d3da55a6b0caf9f654f480⟩,
⟨2,3,22,4,0xb21d3d8dcd7f46d4ed0042e2cbc1e,0x1ab59a6543cdf506,41,137,0x10968c81d74d5b8ba0b845f32d45bb0d5b7b5dbff194b3df2affc9c67a7b7fe6ef19c5c8,24,0xdc43709dc0f6fcdbdf006bfc6d36b4d6d11afc6bcdaea6b61ab56ad2aa2aa66a986a32a6fe9960ff8000,0x965f2c1896fa96a7dabf7d7603da294fee2843e56fb92c8115c03fc2f9cd6917c4594688feb4fb4e177686805474dcdf26e26ed81fa7a8d83e989c62f5d02a34f035c4e20933c9f03e12cd5ec5ccb⟩,
⟨2,5,37,6,0x23a5286e477ad72237aad9a5b71772,0x4b18a8f9c8233936d5cba9e34843114,31,107,0x4eaa9198b073832ecdb78ac18f31d9b80c36ddc9f20071d1caf,43,0x3710dc2b709dc0f702dc076fcdbeb6f9dbe36f7db076b4dacb6b1c3ef09dc19305dc0e6fcdbee2c8db056bf1ab8aaafaa7ea8ca95ea4fa8cea2da8aea0ca7869dea6ea9b8a5fe977a5c8000,0xf04f3fdb94726f3c16dcf434d55a4499eba17348414b8e634783fd3395d1a2db4a315cd268949ca33f5897f6d7ff5764e637af8994732306d74fb67d4579cffce663b2cfbab7d3678⟩,
⟨2,3,20,4,0x11e801f7281e1beeb59f2d3f0a648c,0x2104e5b30ef991db,15,53,0xa460c83359b9471426a90,16,0xdc4770adc276fcdbef6f7c0f2facbea6d35b446a61a976a01a650000,0xc6408090a00aafaaa5aaaaa3d006daea201af0ae30060af07b00c⟩,
⟨2,3,23,4,0x116f34106c00da22680637ac7732f6,0x12580d9f88979c5d,11,37,467177735157129,10,0xdc43703dbdf6b1a976a32a86a9eea6b8000,0x58ce89a431ea602171f57fbcfc7710e⟩,
⟨2,5,33,6,0x961cc4a585812d4fa779eea22f0d4,0x39e38a01d95cafe34fba54174f4c5c0,17,51,0x6ca0aa48996c813745eb001,21,0x377cdc2b702dbef6fadbe36f7dacf6b2bf3aa62a982a5da946a3ea8f2a2ca84e9dc1420000,0x7132802a65c541fb54fe00670ef3b3c90bd699317fddf6fc4834d16c⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup126 : ∀ a ∈ tests126, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests132 : List Hint := [
⟨2,5,23,5,0x95e8c4732aa09ddd05a8b895c0fb2,0x3fe82cc59022f37694b87cb520ad859,10,37,66747376301730,18,0xdc63701dbf36fbdad36b2c37b02ac056d18ac02a3da8e6a0ea7a29e3a6e8000,0x233ba20f054d40d75d11cb6cb427d7912f338e⟩,
⟨2,3,22,4,0x93e9c2be43b52bb5d6bed4930637a,0x21240fe1fd8e6a4f,31,101,0x226614f7ee3bfcb5d35f9a7886616622caa7d24aa25a0fd423a7,26,0xdc63717dc43709dc0f702dbf36fbdbdf06cc192fcea976a5ba95ea39a8dea33a83e9f1a7869cba6e69b817e0000,0x2b996bfbf3a012cf48663dc6ef9b5fc06a3044277dd1b791cf14c1db299fe57595f10f643d7e2387b56325b47600448f28380345117126c72ac847⟩,
⟨2,3,22,4,0x2377c3e94ff8b1ecef325bca5491ea,0x215c210ce1250478,23,83,0x143ae31c53a2b6a1bf6272e7b81f1e587eed,19,0x370adc27703dbef6f7c873015b296c15adfab65a982a50a8f29c0a6e460b13d8000,0xed27fd596d570a69aa92c9836932328b561a7f34573c8ee03b98e02a18f7fc21c7cf49f965f2e22bc5a26b9⟩,
⟨2,3,19,4,0x24e149dae0914838ca976df6b427c4,0x124ddf3a1676eba2,9,41,9870383255,13,0x3709dc0b6f7c2b6ff9bf36b40acfab24ac72a25a670000,0x93162643dd5051d5abb16334062f1e42fce387⟩,
⟨2,5,30,6,0xe8c5e94b18f1ac938ab56e2e40690,0x45a6c40eea0397757896d3548072b63,43,131,0x2e74f29f5b1f84e7c999977d38c6e91e8c93eb8c70499ba0f1afc9ce4e1fb0428dd268d57f,49,0x377bdc63711dc4370adc1f703dc0b6fcdbef6f9dbe36f7daef6b6dacf6b2dac706cc197064c177039c056ff1bf3efcdb3b6bc7aeb6ae2ab4ead2aa32a7fa98aa60a942a3ca8e6a2ca77e9cba62060b18285f60bec000,0x199ce47ff00569c3425578761f004664846d11128203bbd9c1d6da3616dc331d2e91057fbaf2e98de38bbef28590ad287d277c65b75b15b7a95be21646f5497ec0e27ca7cc0c49bbcf617f8c8f6cf8692835a6e9e16927c886a62ccd⟩,
⟨2,5,39,6,0x255191c9ea666667d74cb0251e38a0,0x39e00799bfb760bce9cb959e9b12fe3,41,139,0x32fcbbd5af57f1887dd6b303466ad8efae52c7a6a2c966d5de3a7e78ecd553778c4dba,40,0xdc47709dc23703dc0b6fbdbe76f8dbdf6c3dacf6b2dac70d0c10302abfcafd0bf36facbeaefa9ad3ab48acfeb3eacaab24a976a39a89aa15a8469c6a68299ba5f2977a5d4000,0xba016b56f15e0369f58085caba1bff8c6bd78089a55559b27be77bf986b3f7feb2dc0527c1a150ef77a9934aca533457519221512840445fae99f1f309093c4bcae493f314dbb9de5677fb8ecd2d4ccdaf3e80617a1906d9158f770ab⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup132 : ∀ a ∈ tests132, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests138 : List Hint := [
⟨2,5,41,6,0x615fa210b47b8d62785fe5be1a582,0x4b6230c1d4c39088a650433308b7d03,31,105,0xc37df11faaa30df66c68f9a75fd92bbc2c2c9e230ca7ec3520e,43,0x377cdc47710dc2b709dc076fcdbef6f8dbdf6bddaeb6b4dacf6b2dac704ec056ff1bf3ec64ad5ab4cad02b32abdaa61a97ea4ba926a3da8eea25a866a03a8069f1a7be9d1a72a9ab1804000,0x260c908ed9b4d15b36d3a18ed7de5033324584d5cf29e1ffdeace0277844d03ff4bc902eb9f3a93da877fecc24c6c2795d7f60d2a1bbd4eba7ce947b71c4309b42bc28ce2b2cedd⟩,
⟨2,3,21,4,0x24de2687ba675791337394099c44a6,0x14a98b6c1c71a0d7,19,61,0x7db5ad62e085dd468591e48e4ac,22,0xdc63711dc4370adc27703dc0b6fcdbef6f7c2b306cacfab1cac6aa7ca8f6a25a67e99c0fd0000,0x8e1c573cdf3e27959287dc919a3dd0215afc6c4a15c9d2bf597cf436daf1cb6ddade⟩,
⟨2,3,21,4,0x23a543652ae6f7d8d1bf00704f1a74,0x19121cc9e00eadfb,13,53,0x85a8acd1fc74f0f3a5,18,0xdc47702dbf36fbdbdf1d3c10b031c0aaff1bea6a5da96aa39a8da9caa718000,0x456274bb489fd151e533ee250ceac688954d3892688f0f08e9e73c0⟩,
⟨2,5,42,6,0x96b195ac620409e46180e71141d5e,0x39e38fe5dfff1cc2dcc43e0cf680247,25,83,0x432223963dd4b76551eb677a5717dc17f5c4fdf,31,0x3717dc47709dc0f701dc036fcdbef6fadbe76f7dadb6b3dacb151c19b015becab06a95ea56a8e6a37a8cea32a80a9f4a6e2977140c000,0x5da9d76b1d989036c81bb7268e2b6bba75f3293f597fdafb7f6a1153f1803db186e13a0ff52cce9e9a5621ea7918cd4c073e622⟩,
⟨2,3,22,4,0x1ad5fcf4961ec45e0baf0eacfe07a6,0x234a47b5a1c0f6fa,19,73,0x5571c5a9cd0b96e1eecb4d1c974dc,19,0x3710dc276fbdbdf064c056ff5afc6a60a976a51a942a3ea8f2a39a8b29caa654000,0x388eaf1a04dda980990803116fb1c5b092d1137cb25ac5a4cb6fa99bc4e5e3d27dc1606b253a5d⟩,
⟨2,3,18,4,0x5798542f614a3380f213816f62fd0,0x1425a1b1b63adb7d,18,51,0x6c6b56b7a3b1ec6bebcfb9c,18,0xdc6370adc0f6fcdbef6f7bfd2fd0b0e6c27a96aa50a8e6a2ca7969c1a674000,0x119c3b7302692a4ce5fbfb5a49e7acd40c84b16c73db73fbbd4e6f⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup138 : ∀ a ∈ tests138, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests144 : List Hint := [
⟨2,5,34,6,0x1bd867f9327039d8f7420d1493aea,0x3950d6202d2015793c4885f75837e47,35,111,0x8978035041038ac406a5325b65012db3eac3ba6db35f721e860b5abe545,32,0xdc63710dc2b709dc1f703dc0b701dbef6f9dbe36f7daeb6b2c11f018c05ac2daf36a57a952a33a8c2a2da8aea1aa7429c9a7069810bec000,0x70fd8496ca32aa63316bab74a7bb68e4ac2968ae70003e6c08418ab7000a29c07d80bf8c00b02c648000000a33dafb4340200281cd33a62b4452ed6e529bdcd8ce307c1da7c⟩,
⟨2,3,22,4,0x1a0f6bf495f56e518082ec37c92f44,0xffe92ba25403a1b,19,61,0x471ee431ef603749700d9e88361,19,0x377cdc27703dc0b6fcdbdeff3b07ac1aafe6ab0a93ea30a8b6a1aa84aa09a6e4000,0x34d02f847eadf9cac39fb72e475ce534d193de7513792e952e3b46b7c47abd132⟩,
⟨2,3,21,4,0xc65cd743c2a69434fdbe258241c62,0x1a60bfeb851416fa,31,83,0x3bac5ac7119b847da1d2614aadc19cbad23f314c9028f9328,21,0x3718dc5f710dc27703dbf36f7cacabf6aea6aa5a976a5ba8faa39a8dea33a6e29701824000,0xe50d18fc1cbf1ff04b343d20f526030ecd06fdf693303f48f346d72c6816c755416568235db365081800e6f6a5⟩,
⟨2,3,21,4,0x131df99bf7f7c8043f44162dfd2710,0xe20e27a56df937b,23,67,0x1085244ea46361c5895e472c538b0eee8e6,19,0x3718dc47710dc2b709dc0f6fbdbdf2d7c192a62a95ea56a8e6a32a83a9b817b4000,0x103d46a0844da35a5e631f844f1a0a3f79429eb3b3af4f51728c6c8d9d47e4ea63af03ea⟩,
⟨2,3,24,4,0x34a365639de9661275df85f94d352,0x190d64309071358d,13,41,0x1506bfb97dafe6fb5,21,0x377cddef717dc476f7dac71b6c17704fc0e7018bfcab65aae2a56a8caa07a71a9bba5fc000,0x3e10c943a591a29b3dbba57c9a1788baf1fffd2c18a63⟩,
⟨2,3,22,4,0x1b24d3f59a28f91cff66a9f0d7a6e,0x1289f2f33d17ac0e,27,83,0x2bd7261487e68e902b23903cb7c7a32fe98c2b87e87,26,0xdc5f711dc27702dbf36fbdbdf1afc37b06bc193039c056fcfafc6b9cad86a5da96ea56a8dea0ea7969e313f4000,0xcfbcbe46b43c8d3be8c0b5cb3840b4bb1cce54c886cf344aeca1c91457dd31e95cdcf7ad239a0b8b41f715adf517af9ef⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup144 : ∀ a ∈ tests144, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests150 : List Hint := [
⟨2,5,36,6,0x131dfca8b862a5899116098830c61c,0x3302ae0245842dcf670070112760f7a,41,135,0x780059a58bb7bf8f8ce4ff91cc10ea460fcf0182dd102d14c76dce8a394c8dbaed,41,0x3711dc4370adc27702dbf36fbdbeb6f9dbe36f7daeb6b4dacf6b1c3df088c08f016bfc6fe2bf3ab66aa52a70a97ea57a94ea4ba8eea33a8be9dfa73e9b9a672997a65697ba5c4000,0x4b6cf3a682fa1a9e5d2dc1fa1ad73241850152152484d3ca74efbd89b56263f92cbf654a54b7fbf8e7eab77fa22a3fb25d7ae04daa8e8cd79ed822ad0bbaae70831c67654c2a207f26ef1a1bba1a53d95a3ed4cdb4e6b813b6d1b⟩,
⟨2,5,25,5,0x203195fa928de987d36f5a131f1b2,0x45eccb7acba6beaec114aa3c26d2428,13,47,0x32f234a37931782f44,21,0x3718dc27707dc0f6fcdbef6fadbdf6badacf6b2c0aaff9bfd6a61a8faa3da84e9dda700000,0x39ae318d269577509df7877ca73512ffdb63bb651aba80fe3f35⟩,
⟨2,3,21,4,0x11eab283419b72f251d0370e0edb76,0x212411f22b7a33e1,31,101,0x2c9ad3484f8e6436423e1750750338ca8ca1c41383493fc408b0,27,0x3718dc4370adc27702dbf36fbdbdf271c19aaf6aa66a67a98aa60a976a51a942a39a8b6a2ca8229f1a65697e17cc000,0x3635f14716b1c7b9754a45f3cbeae43261aa4597996c3b3073dcb1ea5523e8c5bd0c599842f17a182d5a793c5420ec314a8b6393c50cf251b98cbb2⟩,
⟨2,3,21,4,0x95e8c4894d4a7ba3cefaa279fc306,0x1ab6fcfcadae7675,18,47,0x1d4fe20fcb7c51a394d717f,20,0xdc47702dbf36fbdbdf264c1cb06cc056ff1bf3ea62a982a51a8faa3ca8b2a0ea700000,0x7767979a3e0a824e9cf05cb2bb38152a76077259857ed802733⟩,
⟨2,5,26,6,0x1592fc849cb7e51ed1d35f813c4408,0x4517b37de375e4bc7fe6921e6ce21ce,26,83,0x120482df0f114c9754373df2b55456205046380f,41,0x3709dc0f702dc076fcdbef6fadbdf6b6dad76b3dacb6b1c42703ac036ff2bfc6fd1bf36d40b4d6d18afdab66ac02aa6aa6aa8ba9c2a62a95ea3ea8f6a0ea7da9e3a71e9a01810000,0xc6a17893a17f03f94f7bb118766b4c41de2a9e07646dbf3db70c5981afe3fd4951be330b7486116885fd79b486e2775a77e33e2f0fc463a⟩,
⟨2,3,20,4,0x1ac06aa9c6f7106fa7efb0451fbfc,0x18d8c0b22e679d3c,19,67,0xdecc000613abfa99faa0440eb41d,22,0xdc5f710dc2b703dc0b6fcdbef6f7c1af064bfc6d41b4f2d18afeab66ac02a5da8cea32a7a8000,0x3b428d79627c3604f023017237a23e9271340ea2a62b9964257368d8545612fe800515⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup150 : ∀ a ∈ tests150, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests156 : List Hint := [
⟨2,5,38,6,0x22cea88cafbab523abd9c174544fa,0x3302d8b292f6e6f7a72ac98f59dd03f,31,97,0x89a5bcc90fef38ff7b09a6a6404cd16de04953a5cbab69bd7e,45,0x377ddc5f711dc3f709dc1f703dc0b6fcdbef6fadbdf6c4dae76b4dacf6b2dac708fc1af066bf3ad7eacfab24ac22ab8aac2aaea9d2a70a97ea57a94ea3ba8cea2fa7d69e4a68e99f0fe82f607e8000,0x11c94ee0f7fb544f6e1e098b7879e64418926ff03c8f9b72ad93c8fa7d4eda33601e9fc4c8abef9a4e9d672ad8f21c4799df867eb067cc2f183326b09f628bfe5c78e4⟩,
⟨2,5,35,6,0x3f6ca3a067484a68afbc75405d040,0x394d7abac183fde83e434a57d6e2930,9,31,854676203575,0,0,0x36b1a726fcea8caa08dc5f6fba6bb6f9b448000dc0b717dc036b2dc036b9bfc400000001ffdc08000dbf2a3300036f7dbe2a61dbf29ae⟩,
⟨2,3,18,4,0x1732da72c4f0f1b33ce76e07db3ba8,0xdd2a9bae127a2b3,9,27,376962263155,14,0xdc5f703dc0b6f7c9071f8bf46fcdb05ec15a8b69e7a790000,0x3669e84c8957bd0e4656bdfccc⟩,
⟨2,3,18,4,0x130bd218835481d14cf7f3d32c4728,0x1d227a32adccdcc3,19,61,383468680157826,13,0x3710dc276fcdbef6f7c34703cb4ead16b296a00a5c0000,0x7a69a81a7af72340d924624047325e804c8090db53d3e94aeb3⟩,
⟨2,3,26,4,0x96b195b35fd99219162431f55afee,0x1ef7be235bac363d,16,47,0x12fc122c75d43ce330,15,0x377bdc27703dbef6f7c0e6b61a986a39a8cea32a80a9f1a6e0000,0x4f9a975bf5f09727ad1af523c2308c45634d2a77b6cef⟩,
⟨2,3,23,4,0x22b927210b55e1f396d0aea2a0c89e,0x234b4bc56a8a7820,19,69,0xba294d81e03b6d399f5e1b16f2dfd,18,0xdc63711dc276fbdbdf145c11f03ac0e6ff2a92ea49a8cea27a8969eba6e4000,0xa1c4c6e55a5ef65e0431bc29bacd9301c9cdb39a7a7f899066c0dd26d8c7a2e98e1cf10c⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup156 : ∀ a ∈ tests156, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests162 : List Hint := [
⟨2,3,21,4,0x12545f660ad67398529fd326d60960,0x12567406ac507f17,11,31,79407048199629,13,0x3702dbef6f7dac7039c056d1cad86a32a7ae999a5f8000,0x57766e85ad4bc52a1a7b402898575⟩,
⟨2,3,22,4,0x22b1f85fd1ac1866b5e926b3acda0,0x14e1a849262ee4e2,31,101,0x78df63a53e29362bcaa1286ba58f39498bab219e847059941d8,18,0xdc5f70adc0b6fcdbdeab0a9a2a61a982a57a946a4fa8b6a2ba7969de182c000,0x1b632e9215e7a607b3e69128efa2f108d9c0a3719d769cac06e8c70ba845c4889df358bfea528045bba8ec5a4afc16b48e3a29238b⟩,
⟨2,3,18,4,0x23ec89149039d42da2401697d2d8b0,0x2159667ec3deb1aa,12,47,0x175ddc29acb886c4,17,0x3703dc0b6fcdbef6f7c34705dbfe6fd0b4f2d3ab45abd2aeba9dca5c0000,0xf86839d4438ba61e6f821b16512dc03ed472e6f0ddf2faae⟩,
⟨2,5,30,6,0x52a4ab822f4a18788b105b4d3aad2,0x399db189ad064138a297466e7fc1b74,39,137,0x10b9a11e41dc0223796c57697084e2bf4c2c426ae5d6c6afbfa73a615e0d7ddfa6ec1,41,0x377eddef710dc2b709dc23703dc0b6fcdbeb6f9dbe36f7daf36b4dacf6b2dac70b3c223064c0aad41b4f2d35b462d11ae16ad2aa52a8aa9a6a33a77a9dda6e29a3a67e994a5c0000,0x9a74f16ddcf874d9070054cfb2b1de7835cb3c41f397b7288f768cb39d88b4affaf84d1b53ae64704f84e45681f7c289e55d2bd8ed4e8c7a0d8bc6a9a190ebdbf246b7f4c01fe3eb3c9667342b06bc5d173f2d329fb6d410f641e6⟩,
⟨2,3,20,4,0x2033612f9fb8ec1156e40e53f2cfc,0x14984c1e92429db6,23,81,0x1d463485645ebe4208d9d94e5ad4e1223680,21,0x3718dc43703dc0b6fcdbef6f7c4b6fd1bf3aa62a982a5da96aa39a8da9eea79e9caa6e4000,0x3d4ec301a872fc2909d53791c3f29fee02f3262efd15eede3b9a190a1eaf762d87b3040eeee91e4c3f1957e1⟩,
⟨2,3,21,4,0x11f623e4554cb1b633f94891ea3f48,0xff765ae3382d188,13,41,0x1486efac5f582ac96,18,0xdc2b709dc0b6fcdbdf16fc0e7016bf46fada9a6a5fa95ea3da8eea2fa67c000,0x2a155a82e1496e5203e977b603370d5396eefc4cd95⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup162 : ∀ a ∈ tests162, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests168 : List Hint := [
⟨2,5,34,6,0x918f8d13b1696f9f0d7b4ab3b1720,0x3950d6202d2015795e9542e984389ac,33,107,0x11633e76f82d1d90460fb6668ac7ac53b2f2cae9c22c0bacc4ae072c,34,0xdc4370adc0f702dbf36fbdbe76f8dbdf6d9dad76b2c88f065c11f018c05afceaf36ad4aa82a7ca986a57a952a51a8f2a33a8c2a2da8aea1aa704000,0x1e5c68a5132d20d5367bb77387e55ae8e2d286765807d15c08b19cc90bfc6d5773e5b19c08d22de5162d3c3824b444343e8651c9c17e0ed029bf464ff527b4c1ec98baff⟩,
⟨2,3,21,4,0x11f620a402d24e92346c8597d0bbcc,0x1d127a5d4781f6d0,31,83,0x396321054413a3b6c77d7c482e073f944712fa04479254b32,26,0xdc4770adc0b6fcdbef6f7c10f03bc0e701cc056ff2bfc6bfbafdab3facfab1aa97ea07a77699ba5dcd140c0c000,0x4e35ee266c9eeceb989448914523c9b91732d2f36d94f3752d12c5d50b5c1ac8804ae9481fbc7ebef45eeeff68844ec⟩,
⟨2,5,25,5,0x95e8c4732aa09ddcc0ba300d48d08,0x45eccb7acba6beaea06a0eaad857ad4,12,49,0x28f8d8085d555a50,20,0xdc47702dbf36fadbdf6badacf6b2c092ff9bfd6ff1a986a3ea8f6a13a7769c0a614000,0x1e2b357d8131a71aed2158e2af54235d59c67ec2039e207545⟩,
⟨2,3,19,4,0x1ab5a8d94d7ce007a7a256f2f0062,0x14984c1e92407844,11,33,7659313002246943,14,0xdc0b6fcdbef6f7cacaff1a98aa5da8faa19a83ea03a650000,0x288b6c419b4fbcb3316e63376f013f55⟩,
⟨2,5,23,5,0x249eb74b4deed479b59e02904dddbe,0x45a6c40eea03977554a7f50176ebded,33,111,0x30dc5c550a925e463c318461e7f35404b5b8f1094f1fd10845397890,44,0xdc47709dc1f702dbf36fbdbe76f8dbdf6d9daef6b6dacf6b2dac7295c223067c193039c0ab015bf3efcdb3b6bc7aea6b66ab4ead2a9fea7ca98aa60a942a3ca8e6a2ca72a99ca65e9791828000,0x59ea5d8c10efb412c603cb8c797e99c4287a4ab9764ba9e7280d3aa24c6bda04a24d7de3b846840b1a72133d9498923d4175a33737ad7755c7637b1cf542694f9264275511df2a84e39689a⟩,
⟨2,3,21,4,0x95e8c4a53fb16aee630e8592b0d70,0x2159a297913f4ed2,23,71,0x279e0b8a5afbc4a53c77566c396c0067f3d,27,0x3718dc4370adc0f702dbf36fbdbdf366c88b0acc1af03bbeaab0baae2a61a976a5ba95ea56a8dea33a84a9e1a5f0000,0x1fce302fa0df9242d9371038861c04be7089d0422c95357d0f0bdd6aca72f9356895b4b78e254ce0a588b⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup168 : ∀ a ∈ tests168, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests174 : List Hint := [
⟨2,3,20,4,0x22bb7fcc8b72c9144a59131db8383e,0x1f512ab7f10d0da8,19,41,0x655c60a43c8f92b58d99bdd2,17,0x370adc0b6fbdbdf089c10f016bfc6fa9b506d3ab462a70a84e994a5c0000,0x9c1ddb8da7e14b172ca82904e1e138cf897f53eb81⟩,
⟨2,3,22,4,0x2b9fc949eb996257eb7e39c569c52,0x185b2e386733f23f,19,61,0x188a83975ff391802000c807d194,20,0xdc5f711dc43703dbef6f7c1cafd4bf36cd0a99ea50a8b6a2ca7769a3a68a971182c000,0x8dc2ded12719fb87d177937de46dce92d6c15f2b961ecd2b39ce72a16fb3bed5e6⟩,
⟨2,5,37,6,0x1170ff1faada84744e77c4d61d699e,0x3ec98b2e6fa48fa38110b53d3c64021,39,121,0x604405847ab7bb718bb00d3ef3fd9dc4ad7e372ede5986a71ce07dda194bfa391,47,0x3711dc43709dc0f702dc036fcdbef6fadbe36f7db2f6b4dacf6b2c7e3065c002ff2bfc6fcfb05ec11b03ebfbaf7ebbaaeaead3aa6aa62a982a5da96aa50a8faa3ca8daa09a77a9d0a6a6995182c6080bec000,0xdd005964307991314da8417b1b7767b2d852a23ccb07ed7f801949499e144800d38167057fc8aa0f81a4312d289982eca67500078eff52c94fcbd34ac7cd0c6c66ea9e9f1edf4afc667d4fc43df94164329460fd⟩,
⟨2,3,22,4,0x39aa7b595cb2e9ca07a6a6356e66ee,0x14e1b81c41a35d48,23,71,0x984998cc3b986a59499fa7b9ebbc9d16d2a,17,0x3710dc27703dc0b6fcdbdf0acc222c3ea95aa54a93ea32a8c2a081828000,0x1cc9347ba5bab06faeb6f434ee6131900a40687a79321dd5e64039e634a06f1f84e30e59⟩,
⟨2,3,18,4,0x11f2fd5da87037faaa8abcddcd595e,0x1d22c6c5875ee5d8,11,33,6226172322799704,18,0xdc63711dc27702dbf36fbdbdf04fbfc6facb4eaa62a976a3ea8dea02182c000,0x152a63ea3b58afc8702e02058777d442433⟩,
⟨2,5,38,6,0x562c58f61faa57142d1a74adaa714,0x450d305e3d34da6bdcf9dbb6ff94181,35,121,0x97b33550d5aa818feee0157143e78866b0fe224680255198c85cd48579c6,49,0x3717dc47710dc23703dc0b700dbf36fbdbe76f8dbdf6c3daf36b4dacf21dc7570d9c343039bfcaff1bf36fb9bec2c6cb0e6b88ae16ab1aa06a67a976a51a942a39a8b29e5a7769c7a70e99fa67699ba65697913f4000,0x69f1c3f8861ea7057e8af83eed7d098129aacf8164867fa9b2c75c86c7c5cce039984600dc56b5855fea0abc4d613c155e98d784e59051dc5a968d2ae76c64042d860aa30566d7b4a63474ed01d639f213c6c4f33c⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup174 : ∀ a ∈ tests174, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests180 : List Hint := [
⟨2,3,19,4,0x95ea8f8e6399fa86b74cea7ab9044,0x1aaf2402d2e488e2,22,79,0x3f40934d351b98adb8a82a20633306aa7,23,0x3710dc2b709dc0b6fcdbef6f7c37b015b056b96abdea62a976a5aa946a39a8daa2da84a9eea700000,0x1a484dafe070224343732814de3447df481a36d08e1a7a7269e98b0438b90d628fa97a0c5f57b0cc3ddb953094⟩,
⟨2,3,22,4,0x1bd655b1540ad468723f7318ae7d8,0x12c08846b1d180bb,23,73,0x617497b237c930c8662ec30ad5611f,20,0xdc27702dbef6f7c0e6ff1bf36d11aea6b8aa98aa5da96ea57a8faa3da8caa19a744000,0x9861274509eae2ceb37cfe114db79c89d5af4668858865a6fcef089f4ece2c5172c73c6f63d9ed3⟩,
⟨2,5,28,6,0x5772acbb6aec672294dd5ddb7cfe2,0x450d305e3d34da6c1b0adc34025ef10,25,91,0xce1f5be5669c3d7483f7008800af481182ab3c,32,0xdc1f703dc0b700dbf36fbdbe76f7db0f6bcdad36b2dac718dc5a7017bfd2fceae3ab0cabdaaaea98aa5fa976a3ea7ce9aba68c60a17fc000,0x6f8fea7b2068188000040300b6c00662bd29c044011bec8000201c2703e2605a6c7a7c7ee3c67b8dd2b8d95cbc7413c2ba01801b06c069e6f6⟩,
⟨2,3,22,4,0x23a13aa3280d98477f531a1c53dc9c,0x105fd34bddd77988,41,137,0x1ebfe59514338952aa5fe280e2c60f9c6cd6921cc77e2b18e5ae2a54feaf0f54c86a16cb,28,0xdc63717dc4370adc27703dc0b6fcdbef6f7c193039c056ff4afaea8ba976a5aa8e6a2ca83ea0ca7069b9a6e299d1828000,0x153a557e9b85e99a0403981611ecb917104f4262eebe1aecb7d85c905953140c4a2f9c4e0b4a124f9484868e685c49e4f68ab77e1de7c1ea06918fc3bc6d756e90bf1b602c2583b867060f0861296c98d1b⟩,
⟨2,5,39,6,0x2ba195097f008a95080a7b7d6da2a,0x3ec98b2e6fa48fa35d21d6ea32dd2ab,46,229,0x2d913f1cbdef9d0792b85271cc9ad998a474f0cc772ba937541f37266df9fc05c99d9340f9285e896bc12533,49,0x3717dc47710dc27708dc0f702dc036fcdbef6fadbe36f7dad36b3dacb06bc197064c05aff1bf3ac11b03ec0eafeeba9aa6aa76a98aa60a976a5aa942a3ea8f2a36a8269eea77a9d0a73e9aea6a460b18205f90c04000,0x9f61a49bc629823b7168651d0bf5ea56eea63cecaf429045a22f23f4fe169ff5a44b858e9f28051edee8568b2c99e23e9112f7071cc13434e1454c6161eb55ee34038037610a4993c16d080a3ac9c7b8ed605a2b179e3ba7dbdad2465ae3605b7dd5029e621249885119b8051176982c850702beee739d0c1aaedd7157dc901458e0597db3e07e920e8323a83b1c6b1846b72fe8aa7a9b3db3ffc6d1ded4c0f90⟩,
⟨2,3,21,4,0x22fd00058e1c7fc0468d2b2983c86,0x14c8782ac659f709,23,83,0x76dbe08c97742d827cb594f83cbf69232a,16,0xdc2b703dc0b6fcdbef6f7bea6aafa976a51a942a39a8b6a2ca854000,0xc00000000a00c000a00b0a50000ad3700000baa3a0a04a0009000800e0600001daf00f00009aad200a7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup180 : ∀ a ∈ tests180, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests186 : List Hint := [
⟨2,3,22,4,0x9be5cb58c04efdb2a1e253845aa34,0x1ee5114d8e23e7ce,41,115,0xac208d00c82875740a03e1931ef7e69a0193d3986b30a7268f0df063900ac0fbd4567,21,0x3718dc27702dbef6f7c462c98ab9aaaea98aa61a95ea56a8faa33a8caa0fa71a9bfa6e4000,0x225c6296704188620bd2fd2722a3d2c0ffcee11181c1694356cbd8269d04c210549b1181baa0e3d12141afa312cac179d6f828ddfbcb0760c9ffd267dc64010⟩,
⟨2,3,25,4,0x2033612e9a4f851f484cae1c9b762,0x14c7741b266e1222,23,79,0x1513820625039ac6a08cf3ebd90709fa60,11,0x3702dbdf6b1b506d1ca8f6a05a7aa9bda5d4000,0x3e8ef8534ab97aab429f23374c023d7b64c8a548c18aeedad5584375726cb⟩,
⟨2,3,24,4,0x960e6c504993670723c9f160f6668,0x1f2d5f4b96f19dbf,25,71,0xfd924b16e59685a8c844f6f6c682e71a7e0e8d,17,0x377adc47710dbdf6b1c6db08abf36cd4a95aa39a8cea32a8469a2a5c0000,0xb7a4adcc6c29c9ecae64ef166f22592243e31d526c84761ac8951966133838cf242fc82b⟩,
⟨2,3,20,4,0x11f31d41ce2621d7dc1559b843920e,0x1d05cbd345830a7b,13,37,0x27fc3c5602dc262a0,20,0xdc4370adc27703dc0b6fbdbdf0b3c22b088c13f03cb06aa9aa95ea4fa8cea2ba770000,0x1878ee6d9af7b102b709b912f741dac53cc06865⟩,
⟨2,3,22,4,0x1fd9bb1af5d58142bfc02aebdd2b2,0x12bccb1ad250fc89,23,69,0x9df7527a5a1082d2c9c82ada559aeb4921b,21,0x3711dc2b709dc0b6fcdbdf0b4c227067c0e7016a98aa61a96ea3ea8f6a37a7d69b81828000,0x7598419ff64029ddec7a609c60cde30a7d8a49fa2f35b4e01ba988a3dff775c0d9c5d38b86e2⟩,
⟨2,3,22,4,0x116f53f64ee306df36f1c02f58ecf8,0x2122c4450f1e050c,23,81,0x59133927746ae8d6bb209d7ba5ed862d2572,23,0x3718dc5f710dc27703dbef6f7c5a7066c066b30a986a5fa94ea49a8f6a3ba8cea03a7769c313dc000,0x786d9f421784a6fe6abeb4610b709cec252c9c8371e55b337d77f867fc4ae872225edbe71ff38ad1b325cf092b9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup186 : ∀ a ∈ tests186, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests192 : List Hint := [
⟨2,3,21,4,0x38ac2b591e8c89ec9d8a44bf36a3c,0x14e2c9ee5e825785,23,79,0x1cc83d90cc48d134baeb26bd8dd890263a7,22,0xddef718dc5f711dc43709dc0b6fcdbef6f7bee6a60a976a50a8faa36a8b6a0ca7da995a620000,0xae317210dfd9c1befe4953d6b5d613d46771eb8d216ed6947e8bb064330ced91347f229e8f3c11ea2eca56c1⟩,
⟨2,3,25,4,0x26247a95486801ada0eebab406c9b6,0x12684bc0fff2593d,23,79,0x2689c8b2a4198ca58ddbbe025f2228f57316,15,0x377adc27702dbdf6b1b07ac1ab056a4fa8aea0fa81e9c11424000,0xf02d330ef0ffce58bdfaeb8f0fa09c3726674eab2aa0370d23e746e41775a3ff2f8c67b70625a⟩,
⟨2,3,24,4,0x33c1796455637b927932237e7d014,0x1a773572fe719bbe,12,51,0x13d368c6cc093479,16,0xdde770adbf36fbdbdf6b1c8171b6a95ea39a8cea32a8469aca5fc000,0x704bb002b00b005abbbebfa0bfb980c63bdb0d1b00cb000400b⟩,
⟨2,5,37,6,0x152c5621457c01b667cff680d2c454,0x390777631642b6f59ff71c29facd2de,37,115,0xf40b9317e7740e8091b2076474f5cb8c656f9416b61feb2a72b3bf23e2cbfd4,40,0xdc5f711dc27702dc036fbdbeb6f9dbe36f7dad36b3dacb6b1c227067c197040c056fcdb596c15af4aa67a98aa5da946a50a8e6a2da8b2a15a6e699da66e995a6529711828000,0x285053312cb5da7346d3b52850b66f116161cff04f0e61d85a57ee16ba44e3c119ecc782af1010441a81ad96ab57951d8ec0a16c80e6195568bcbd4ccbc02ffaa4eb4029c08be6e5aee77a047⟩,
⟨2,5,21,5,0x95e8c4dd09e0b803af9b8927fbeb4,0x45a3709f045a3946c720e38c0af946f,11,37,9624196616392420,20,0xdc43702dbf36f7daeb6b2c177039c01efaab462aa6a95ea33a832a05a6e85f8141c000,0xcb3dbfc4d4c8972d9d0aca624d8b9c6ae12ce580⟩,
⟨2,3,22,4,0x1b995fbc24735245f4763665c7c16,0x14e4158b4cf9170d,41,115,0x11a631feeb7a25013a49446e8dae0725711782fcb0018614e0a2506b06b347bc0880a8,19,0x3718dc4370adc0b6f7c192ff1b4f2a66a98aa5da96ea39a8dea02a6fe9991828000,0x11104e67ca2d960e2e94aa0940fbd7a2885c39c5c5bac30a2eeeb6756cce37cfea5a364eb6fd07ac9dc187fb8bbc34b3614e7559b1db4a3a870b918a6cc⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup192 : ∀ a ∈ tests192, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests198 : List Hint := [
⟨2,3,21,4,0x39e214e8da23e38dbf881f347c1058,0x212540a9fde4676b,41,121,0x2015e60b5b32e571140c35b7371c561abebd48b13a9d25c8d3d8d7f9869f74e4e7aa65a,20,0xddfb718dc43709dc0f6f7c066b41ad02b35acc2b05a936a49a922a2ba896a24a6a4000,0x5c5d4c184fc94a9ae537260b93234f458067b7befea85852ca8fe1a99b2b768a23c3378ca4e151cc22c13ec7d3f7dddb172b810c3c816616c4c4df5090ce755e0ca⟩,
⟨2,3,25,4,0x11bdc27a6cf2eede9a659c23a160f2,0x1f334e628d409b6a,31,83,0x4375798e753b6fadfdcf3288e528fb63237bd5eb5a01ad76d,18,0xddef779dc2b709dbdf6b1bfcad1dac32a5da96ea56a8e6a32a7ae97fa5f8000,0x34a353155105f177ea0a91bdba91504a0bb916078ef2b15094cd41d5c15406a51273780ea62acb7c483f37d⟩,
⟨2,3,20,4,0x11d52e59c8e60d5e2ff937dd0ee94c,0x121ffd24b1026303,23,69,0x87e7b4382613d7ed4ca18e4a2a38bd31d,23,0x3710dc27703dc0b6fbdbdf0d2c2b3064c123024b0fac15a976a5aa8faa39a8daa01a7769b9a650000,0x4564f3577747b0e2dc0f9f81a2c54db91c09e54c4985d9ad534239026b0bd0b7e72138a0cab21a⟩,
⟨2,5,32,6,0x22fd001a879b6d13096e4e6d400ea,0x4b154f6d645e39884d7cca0d64e9108,39,139,0x895231a7cf56866bb1254cd5f275037c2e1396662f99e5d7692e0fa57803c21518a,45,0x3711dc2b709dc0f702dc036fcdbeb6f9dbe36f7db0f6c1dad36b3c9931fec3f3072c19703ac0e6ff1b06abd2af1ebc6aecea60a976a51a942a3ca8e6a36a8b2a15a7aa9caa6ea9b8a65c60b17f0000,0x6e6c61fa143ed5dcbb257e8b7a23c92fe7ac843fc6a23535289467f55c1684616f6737dc642af9436c7e9089a91b0bf2678e5e673ee9fcd82163622e73f7563f766912c3cc41e4f0521bbd3796b844e568af263cba169fda441f0ec29b0e6⟩,
⟨2,3,20,4,0x95e8c481264bab5dedb1a9a551830,0x1ae38750a6f60e4c,23,83,0xbacff75837a4c0c4a46c53c70ed9abed13,24,0xdc43703dc0b6fcdbef6f7c76b1d4c056d40b44accaafcebf1ae8aa61a95aa3ea83a9eaa7869dca664000,0x83085be8fb260416456dcabf66d3282f6834b45d4db5642b71eaab9b8f5c84a32946753ea0c460f42f38970c61b52⟩,
⟨2,5,44,6,0x95e8c4dd77644d4858ff0ea1ad7ec,0x3950d64f503e5d666c1aa48e4d58612,23,83,0x1c9bb6a516128dac0a829698e09db2379fef0,39,0x377eddf3703dc076fcdbef6f9dbdf6d2daeb6b4dacf05dc123039c056ff1bea6d3cb4dad1cb44abcdaea6b12ab2aa62a8e6a01a7929cba71a9b8a68a97e0fdc30207fc000,0x5422b2c32ef5aca8dff882cb56300aa5b15428b03236113b4f3d838bb24d1187b802bfd22125f8482f2abf826ab5fdf02890c6a3509a40⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup198 : ∀ a ∈ tests198, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests204 : List Hint := [
⟨2,5,30,6,0x95e8c4894d4a7ba3cefaa3c3d9842,0x45a36e7df629e8c1e0da472ff3a4a83,23,73,0x363d6ec03efbccab3d172212c2dd3eef3c5,29,0x3779dc4370adc1f702dbf36fbdbe76f7dadb6b3dacb6b1c40b05dab2aab1a99ea62a982a51a8faa3ca83a9e1a70060b17c8000,0x170145d7aabdc47fcd695db313dd096d83536a51683be86967fea8d48d563a3d78d586fe1f61e05ce9fbf3724⟩,
⟨2,3,20,4,0x95ea8f771cb423b1b434502a2438a,0x1aaf15902b4a84d6,13,47,0x8af20a2db1c06146,19,0x3718dc4770adc27702dbef6f7c362ff1beaea62a976a5ba8e6a37a84e9cb182c000,0x4a400d8af351310e2265c80244eb8eff4657e9e1ba6448a24a⟩,
⟨2,5,26,5,0x4123ed0287aa18b9deaec58ea1546,0x3348b7264243493d2d87a12cab46f39,23,87,0xb1c16ca1b2d754d559c4a982ca3ba533b3,27,0x3718dc3f709dc0b701dc036fcdbef6f7dad76b2dac7064abdaa61a976a5ba95ea56a8dea33a8caa17a7ae9cda6a4000,0x8aa32dd68e435efa7b4afb38b30032b07ef08213af922610e30ddfb943bfeb7ea33677d095c01b1c9ef41e48a1f8795e3f2f⟩,
⟨2,3,24,4,0x2b84e4b25f48182faba6fed84c2ae,0x142c03b6abc96778,11,37,0xf66a1f50ca73,12,0xdc436f7dac6ff4bfc6d12aa7aa32a866a05a78c000,0xadb3a9f9239f1b13dcbb2c7bd8b55021⟩,
⟨2,5,26,5,0x20fa6733c9f1558f7436111718208,0x39e38fe5dfff1cc2ff10faff2280dac,23,71,0x131b23fb62900aa191626d94099c743bbf1e,30,0xdc63717dc47710dc0b701dc036fcdbef6fadbe76f7dadb6b3c0ab015becab06a976a57a95aa39a8dea33a8caa02a7d29e5140c000,0x2758119a84bbf889dc0f7ba79a887f2859188d632a9c195d554c5b00887c24d2b584dbc7f46b64c1cde9f4⟩,
⟨2,3,24,4,0x96b1965e0669bda75eda4b53fad4a,0x1ef7be235ba646db,11,37,5219547381227434,13,0x3709dc0f6f7dac6a57a8f6a37a80a9f1a71a9bda60c000,0xb957cfca67666d9d23916a7575b71245e7⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup204 : ∀ a ∈ tests204, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests210 : List Hint := [
⟨2,3,21,4,0x6047ebc947d9f7fce83c8ae9c7940,0x18fa77d1c958121f,23,73,0x232669ca143c152a5acbd983734b1a140c2f,25,0x3718dc27703dc0b6fcdbef6f7c19305ec056fb1bea6b1aaa32a61a95ea4ba926a33a89ea25a83a9b9a670000,0x602e1c4b774b60f66c694c2a73d1deef92c2c403bee8d2f6d9272197f32bb3ec5ac8f31ff04f88d1c4f1a⟩,
⟨2,3,25,4,0x319b0528b4b48b0dbe8eb546db62a,0x14998951a7817c39,13,31,0x919927a91017a8,11,0x377cdc0b6fbdbdeff3a8eea39a8d6a09a78c000,0x4a14df80d2dcfe11c8f964a712⟩,
⟨2,3,21,4,0x39fcbeea7e0891fb65ff3b5a392240,0x212540a9fde4676b,31,73,0x7ae6f7598f40aa7da62d139a50aa8cb8c6b3a74f8705542,18,0xdc63710dc27703dc0b6fcdbdf0acaec6b41a92aa48a89aa24a77a9c01820000,0x4f3b4c17cd429ddcbf70b3c2ac156f1226a3ceb3e1902bf5a1a4257ec41a72a8c179c8608e25⟩,
⟨2,5,28,6,0x2298165648f94e9cc403bb335e182a,0x399db189ad064138838ecc3e0ecd431,21,73,0x1261572cfed44b796cd7398c8f2e28b64,36,0xddfb77bdc47702dbf36fbdbeb6f9dbe36f7daf36b3dac7366cb5f088c0e7015beb6d41b4d6d18b446b85ab72ad4ab4aa56a7769bfa68e99fa67699417f8000,0x67b6187ef5e2689edddcf61bf36f05e7ebc6e3ee2f7aeb1e066f43c40ff8b50d18a076876b24cb48e8ee60e6e234⟩,
⟨2,3,22,4,0x5772acafd6dd5b46c0388c8156b9c,0x14e546534d5b1c6f,23,73,0x1fafe66dafe79b22ef4b2a3fa96e2825d3b9,21,0x3718dc5f710dc2b702dbf36fbdbdf066b75abcda9a2a61a95ea56a8cea32a7c69dc1828000,0x6b4502c600ce2ce122a12ed5e70a2f5705d8689061b5d772c9f6a506790d5bae7da6e9f220f498d0⟩,
⟨2,5,25,5,0x1a0922f0a2f806767779cf72eda242,0x394d7abac183fde7fb4bf1d45c67477,11,37,0x1bc2cb6478bfe50,23,0x3717dc43700dbf36fbdbe76f8dae76b3dacb6b1c192fcebeaaa57a95aa33a8caa08a7269ae07fc000,0x282ebf1c1179aec3d1fea2e64dfcfb8d6e632f7618⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup210 : ∀ a ∈ tests210, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests216 : List Hint := [
⟨2,3,20,4,0x2b84e4b25f4775686965ceee7b0a4,0x140cb9207c0fa1d3,11,41,93958615171066807,17,0x3717dc47710dc0b6fcdbdf0e5c223039bf3aa61a976a39a8de9ad1828000,0xa715a2a3a0f431c817736403c02dcaba8f6867d82⟩,
⟨2,3,22,4,0x906cd7878bd3f2116872667b8763e,0x21076f2a97b43f7d,23,81,0xb3a4b2ac1981fb83ae098a3d098ab9e60c1,17,0x3711dc27703dbef6f7c6bf015bf3aad2a976a5ba95ea39a8ca9e7a71c000,0x65e13c62dab37088145d2e8dc3238b6fb7033561c00cea5b7bb9197264e2fdda64bf056908073bd2759⟩,
⟨2,3,16,4,0x33c179f6523ffe20b2dfda8e14a5a,0x192c815e7cc2fa17,11,31,9126793211833421,16,0xdc47710dc27702dbef6f7c23eff1a8eea39a89aa11a83299ba5ec000,0xacda10e8afabc96c1d2783d0045dacd⟩,
⟨2,3,23,4,0x25cbff99f77269551f1dfdd701d9e,0xe8d68520751b284,23,67,0x20e3a24bab3a5297c6b541703abc4666b8d,17,0x3710dc27702dbdf342bfc6aaea986a5da8faa3da8e6a32a7aa9c6a6f4000,0x2c91d2f76594f9f11914452fc0ca1665c39c5b64415af24329eb1fa793ce1b3f35a51⟩,
⟨2,5,27,5,0xbc28a571073122e22adcaf65a282a,0x3302ae0245842dcf28ef7bb045780f4,41,131,0x1992379684af4b0d0694d0b2eb3bb0b4c455fbf7a75437467d21ebfec752710bc3b1c2a4,34,0xddfb717dc0f702dbf36fbdbeb6f9dbe36f7db0b6b4dacf6b1c227088c193023c05ab66ad86a5fa95ea53a92ea3ba8cea2fa73e9b9a65697ba5c4000,0x40078ff014dd2bc06de5ca7bdb18053aad8d1996b4e0934ca20caabc2ec028f99aad88174b231e494b220a84d11ea5620d5dfef3aed2fd174ce832439044447a94b4dbc26ddb38746b8f4653d700db8c212ec4e⟩,
⟨2,3,21,4,0x1d08526484ef7ac18c972eca417df4,0x215378c804212c7e,41,107,0x30293422782a4e01c4b615c317ad94d669d1d9924ceff56dfcf18bfb7adff70e67fe2,25,0x3710dc0f702dbef6f7c397088bfc6d16b21aadcaae2a61a976a57a95aa39a8cea32a83aa01a79e9de182c000,0x17c3e611cd1c0417dd5aa5b3ab6e490e274300b39546ee4ca30d4a5ec2a029cb30374f97e300266c4007462c2467cea3636b46dbde2bee70b7272513e822f⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup216 : ∀ a ∈ tests216, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests222 : List Hint := [
⟨2,5,38,6,0xbc28a571073122834fe4d9e6c076c,0x3302ae0245842dcf28ef7bb045780f4,23,79,0x7a2293b427f3c0f59e3fa859847a3a24e0be,32,0xddeb717dc3f6fbdbeb6f9dbdf6d2dad36b3c223066c193017bfc6fcdbea6ae2a95ea51a93ea33a8b6a2ba81e9e5a77a9dca71a9c1100c000,0x687b0281b00000e6f4e5f000600004ef7ca973ccb6fbb51f2f800d15d393127a3acdbbde78f06fb8d55606ea0a5910ef29e⟩,
⟨2,3,22,4,0x2376fb1185a5d992a72e4b1d4eb1a4,0x21254e6c852554e5,41,109,0xc04b8df1cb8fb1d8615c25946438fe66f216a7ad78a354168c51bce1f6c81fbb92190,25,0x3718dc47710dc27702dbef6f7c13f03aacaab0ca976a59a92ea4aa8e6a35a89ea03a7129bba6e297c181c000,0x36457350961095851cb18b607ac36add031ad80e533b59eb838d0e72e54e62f0aa84a49d17669d4e30f9165b8898c69d7568ed8b11781c661f4de0991140198⟩,
⟨2,3,19,4,0x1b0ce63d412c02608d7031d760d334,0x14ae561d81ca2082,25,71,0x3d3543c504918570c65a526feefdd4c0a35fda,23,0x3718dc4770adc27702dbef6f7cdb706bc19abcdad9aa8aa95ea33a8caa0fa78e9cda7029b8a6ac000,0x2fb49d808279b87c13918c6a1e9b920bb53f536c0e5b53e151f1b76dd698bd305b93a16ff36f8c13⟩,
⟨2,3,22,4,0x369078661be2fc8f82caf01cb9556,0x14b37ea6b4887c8d,27,73,0xf4cbf0ae57d3e7b0f8384675b505cceecc4bb5d8e,20,0xdc47710dc0f6fcdbef6f7c9ab1b1c177040b06abeda946a50a8b6a2ca68a971182c000,0x8efa2600cbe31f17c4f2332c63f9f8bebf5e8e8568b290e8446974893a1b4d75c7f5c98503650c⟩,
⟨2,3,22,4,0x52a4aa811679c9e13ee59c29eba46,0x14ca20e66a948a4f,11,41,0xeeaa1045d0117b,14,0xdde7710dc0b6f7dac701cac4aa51a8faa3ca7be9c0a6e4000,0xd3465e4607ca550f50e8215fd81b8b88a9ac65e⟩,
⟨2,3,21,4,0x11d6f96468ee16bedac51f6b2bd864,0x212411f22b7a33e1,41,121,0xaea22db0185c0d33f576ff33d749a321de8a82425e026cfa33c02c06d02c2f239cde,32,0xdde7718dc5f710dc2b709dc0b6fcdbef6f7c4fb06bbfcadcaacaab1aaafaa66a97ea5da966a4ba92aa39a89ea26a7da9f1a69699ba658000,0xbdd896137f4b6ac6066d6df82405808002dbb5a2cb781600016b5bf6b3ec085816058f6b2ad2b3ac000016b17d6f5b8007816e66d605ad6d02c0b5ac0b76f6c0356f5816b6476b5716dcec9⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup222 : ∀ a ∈ tests222, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests228 : List Hint := [
⟨2,3,22,4,0x22ea929e55e60aad0856ec685c3366,0x232ff6a224c362c4,23,73,0x37d2faf13c5bdecc270a7ea40a3aa241c55,18,0xdc63710dc276fbdbdf0d1c0eb039c05aa4ba926a3da8cea27a8969dda71c000,0x59aec55178952f3fd5c35d891efaafb676b558859c67177b7fc15482419d44bfdbc4828a8f89⟩,
⟨2,5,22,5,0x260c27b5aa3617bccaf897ae786b84,0x399a023c28d8562e75dfcefe7d6196d,21,79,0x3b4b5d28e9779ae009cf00dfd8b84484b,38,0xdc47710dc27702dbf36fbdbe76f8dbdf6bcdaef6b5dacb6b1c4270d2c2bb064c056fdcbea6c4bb09aa9aaa2aa76a856a12a7aa9c3a6f69aba6a699fa616982a5ec000,0x3dc21386f97639617cfb681cc8e5ccfc65f38c63068124acebd236a2b8125a53e5a00445e5f3c8999ae3cd5fc2af67252d46a428⟩,
⟨2,5,35,6,0x234af0abefd7931852fb09127ccac8,0x39e089f99c2590f85f598a0d7cb2659,11,49,0x2e48e299aa9cc5,25,0x377eddeb708dc0b701dbf36fbdbe76f7dadb6b4dacf6b2bffed35b462d12af36aaea976a15a7929b9a664000,0x755f518cca882186fdfd4533e062130a560e8f312b436fccdf18129c4⟩,
⟨2,5,36,6,0x1eb0b4ce20c0d9d74bfd091f5523ca,0x399a023c28d8562e37ceda9d9b78ae7,47,229,0x92462c1f1e0768c5e778541356df3e2da38b7ac82fb1600d41361bdf9d3d2d4db4d7164e42e84b908b3ce3775f3,41,0x3718dc5f711dc2b707dc0f702dbe76f8dbdf6bcdad76b2dac7109c2d304ec056ff3b63ec4bb12ac26b06ac03af56b7eaae2a9aaa2aa82a9daa15a84a9c3a6a69a5a67e97b0c0c000,0x4d888a503e59726fb0f538324e7bdd8f57bdf83ac12bb89dfd39ed50c7dcfa45ed6c61dd3719faffe6b60ce813d8bb5ba53a565ab8446421aab83d03a5cdb191107153d01db3b9eb1de879df4987d7c5522e1afcce98aa92639e308dc392515d602e8129f4a05bbeb712498a5a8c0521c3343e8ee72b81eafbb3c9348e37ffe35940c912be16ffa582830f9406beb93e2303374af4f71f2c225⟩,
⟨2,3,23,4,0x413079c347ecc77ef36e84e44e680,0x1b325935d50615ee,31,81,0x19587260635264e89aa5305c8d6db0714d58c2faf524e718,23,0x3717dc43709dc0f702dbf36fbdbdf223c6bf199c3db064ac92ac3a98aa59a8faa3ba8d69a3a66c000,0x2d49472a3680141c285a2b5a5731eab35dc64c59b374ad3dbba56b974194234455a5fad0d5bd0c48ecbd18bd9b2e⟩,
⟨2,3,21,4,0x23b81703c0b761fc277c132f441b60,0x105ff0312d0a5cc6,41,103,0x18c64eaa554a80837e9f26a056431befa14f8636a3802e1354c5085bc8ac95db97ed4,24,0xdc63711dc2b709dc0b6fbdbdf343c1b6fcdb4d6af6a986a57a95aa3ea8f6a32a6e29a9a682970182c000,0x12966453a577f65a07d9401dac3d823eb87c40a738bc43c68e813d16be8f3d4d531f0866ebe842ba9123ed12bb2d237473b99ba129621be3ce58d71⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup228 : ∀ a ∈ tests228, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests234 : List Hint := [
⟨2,3,21,4,0x1c7b3e4eba1b41e54d24d92628853e,0x126b9eaa5e49bc1b,44,229,0x1a19abc2f20a0a3734bdfab97e414ec23d9327b898e37bb7e35188f5394d1b32f29c47c3283aabe06a46,25,0x3718dc5f711dc2b709dc0f702dbef6f7c19ac42b0fac39b06abaeabe2ad4a8cea02a77299da65a972100c000,0x6f5eaf8c10cb1a5d78a8f77e21b547f462ee919b1ce98bc7e99cedf62ce0483035fa0525e40b8004d373f8625ad5e497647253807d15708725457f5a69e3b032dd607f8625948113c5d417d43b13787699766f8d49ae5047e39277950da891bd6a5a941f75389ce735fbc0898362d2fc3083ade9c261bcba479ea91d1fcdb7b56b18e5fb2c⟩,
⟨2,3,21,4,0x36f14b91317e0f55e05691f8f1846,0x14cda163f09ba0b0,23,71,0x20fa2741d9960cf98f49c672b28fc89637aa,22,0xdc6370adc27703dc0b6fcdbef6f7bf42b61aba2a8aa9d2a5da95aa39a8dea01a7ae9a3a650000,0x1179709a3e8589bddf7063d49fb1c1e4b2845719d6e89a5b2d79a5b7adcc0e6f9fa0a88f09b8043b⟩,
⟨2,5,27,5,0x5dd250dc9d2e60317a85393f25d70,0x39e089f99c2590f8e3a619b39422dba,13,37,0x34c7156fc5509b2ea,0,0,0xa856975dac76f9dac4000c0c6bcddbdf6bb000370ab4db702dbdc000a6e6d18a793708dacf6fcdacb6b1dc0f77adadb77cdbe2a0fddf2d12dacb02b⟩,
⟨2,3,19,4,0x22e4f65bd0b8047939dac0e7a1b204,0x1eff0802d6cde6d1,11,41,0xa2ac424aedcbb,15,0x3709dc0b6fcdbdf016c01ab8fa95aa3ea8cea32a7ae9e1a718000,0x136379eef5e68f7ae73f2ea1870286b8b3fba260⟩,
⟨2,3,22,4,0x124c8742417411169372dec7bca60c,0x2122e28a6bd9fd88,27,89,0xceaca53bf0aaa7b3011e1daf12c749d0562f756905a,20,0xdc63711dc4370adc0f702dbef6f7c90706bb12aa5da96aa50a8f2a39a8da99d1408000,0xea3c4f00e673989c7bcc8dda54dfc50ae117129c893b8408dd7446a480541a4863ee1df58cc56f48ca76c131d15a0508⟩,
⟨2,3,23,4,0x1d276be156c263bd43224bdac2310,0xe8d76c4af0696da,19,53,0x147b23989d66458daf4d68b32d2a,15,0x3717dc47710dc27703dbdea5da96ea56a8e6a32a83e9eba71c000,0x296cde858560f7e1af4758bf5239e32550e313b27de88e3254bb⟩]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 100000000 in
theorem safeGroup234 : ∀ a ∈ tests234, a.chart.avoids := by
  apply group_turbo
  decide +kernel
def tests240 : List Hint := [
⟨2,3,22,4,0x1a15ebdfc0296c787afc2c9499dc78,0x21242e275a50a195,27,93,0x61a6e2751b032494009a98bbc9d952ff3b9cfd17cbeb,20,0xdc63717dc47709dc0b6fbdbdf0acacaaa86a982a5fa946a3ca8eea09a77a9b817d4000,0x14757b57024e6514af55b0f5b6097abff94fca40ee8c01e3c80bb140cbb6562004df75b865a4ec7931ef0752e9b36e6e47f91⟩,
⟨2,5,46,6,0x20319664df5198f36bb438a783c96,0x3950d64f503e5d668b231ebebe4cd55,31,97,0x162b6132f58d5347c6212e763c3a75fc9b71403327609ce4a,43,0x377cdc5f710dc2b703dc07700dbf36fbdbe76f8dbdf6d2dad36b2c343031c056ff4bfc6d36b4d6d1caf36af6ab2aaaea99aa61a976a39a8cea32a8069e4a72e9bda6e29a2a5d43f707fc000,0x203bf73ed60edb5f8067188920492283122eddb1cccab0f09497f535830c3e3e6e2b13cda08ba26e78efc5d0a418f566561cfb81abbdede3959a36ee70b7e980d144⟩,
⟨2,3,21,4,0x1fd9bb12f84f2ebdb813f803d1e48,0x14c8a382bd243caf,16,59,0xd216128c8b40ea4b112e34,16,0xdc47710dc2b709dc0b6fcdbdf089aae2a62a986a5ba8faa3da8dc000,0xb7afcd999c99909b0f0290091c399009e030f0c99b0b4005056890f3ff0⟩,
⟨2,3,20,4,0x1b0b37e8ee6614c948d9b150d9537a,0x2153797805e040fe,27,101,0x17dd6db62c0916d48d6bfa84371d9935e5aa9d9aed261,22,0xddfb718dc27702dbf36fbdbdf066c176fa9b4ead16b18aaaea976a39a866a00a72a9b8a614000,0xa781b9be4a283813e2303e1ec9bc9f2e32b51ee2974fc4b847eb67ac65bc084f7e71a825766e2e097b1a2bcea292fe0faed950b3d0fa8db5⟩]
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
def proofs : Bank := (Bank.join (Bank.join (Bank.join (Bank.join (Bank.join ⟨group0,validated0⟩ ⟨groupShallow0,validatedShallow0⟩) (Bank.join ⟨groupShallow8,validatedShallow8⟩ (Bank.join ⟨groupShallow16,validatedShallow16⟩ ⟨tests0,safeGroup0⟩))) (Bank.join (Bank.join ⟨tests6,safeGroup6⟩ (Bank.join ⟨tests12,safeGroup12⟩ ⟨tests18,safeGroup18⟩)) (Bank.join ⟨tests24,safeGroup24⟩ (Bank.join ⟨tests30,safeGroup30⟩ ⟨tests36,safeGroup36⟩)))) (Bank.join (Bank.join (Bank.join ⟨tests42,safeGroup42⟩ ⟨tests48,safeGroup48⟩) (Bank.join ⟨tests54,safeGroup54⟩ (Bank.join ⟨tests60,safeGroup60⟩ ⟨tests66,safeGroup66⟩))) (Bank.join (Bank.join ⟨tests72,safeGroup72⟩ (Bank.join ⟨tests78,safeGroup78⟩ ⟨tests84,safeGroup84⟩)) (Bank.join ⟨tests90,safeGroup90⟩ (Bank.join ⟨tests96,safeGroup96⟩ ⟨tests102,safeGroup102⟩))))) (Bank.join (Bank.join (Bank.join (Bank.join ⟨tests108,safeGroup108⟩ ⟨tests114,safeGroup114⟩) (Bank.join ⟨tests120,safeGroup120⟩ (Bank.join ⟨tests126,safeGroup126⟩ ⟨tests132,safeGroup132⟩))) (Bank.join (Bank.join ⟨tests138,safeGroup138⟩ (Bank.join ⟨tests144,safeGroup144⟩ ⟨tests150,safeGroup150⟩)) (Bank.join ⟨tests156,safeGroup156⟩ (Bank.join ⟨tests162,safeGroup162⟩ ⟨tests168,safeGroup168⟩)))) (Bank.join (Bank.join (Bank.join ⟨tests174,safeGroup174⟩ (Bank.join ⟨tests180,safeGroup180⟩ ⟨tests186,safeGroup186⟩)) (Bank.join ⟨tests192,safeGroup192⟩ (Bank.join ⟨tests198,safeGroup198⟩ ⟨tests204,safeGroup204⟩))) (Bank.join (Bank.join ⟨tests210,safeGroup210⟩ (Bank.join ⟨tests216,safeGroup216⟩ ⟨tests222,safeGroup222⟩)) (Bank.join ⟨tests228,safeGroup228⟩ (Bank.join ⟨tests234,safeGroup234⟩ ⟨tests240,safeGroup240⟩))))))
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
    if a < b ∧ a < c ∧ c < b ∧ b < d ∧ c < d then some (a,b,c,d) else none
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
record 3 0x1a9b2a28e0b36bdd70513d99db6ada 0x104d2a12ed5cc7d3 0xd85cd82589086c8a88448500280a40,
record 3 0x22c404081c29b8af23a7c18d6d3f98 0x1f35d9431af38aed 0xd850a8268910290c506c8300680a40,
record 3 0x92d20d0d5f467f77ee54bf93b70e6 0x2104f37596371979 0xd85270a980581086c88884488c0a40,
record 5 0x203195fa9288e1d4f798ff5e6fc1e 0x399a3335ca722a0080c5673bb611d00 0xd8d2708589080c8a88648500a40,
record 5 0x1b58180029cf592ac8a7e909ad25a0 0x399685ee060c18cd8c8ed812b0521a2 0xd8d270918a580c8488ac0880440,
record 5 0x1a15cca779c81685c85e8c4270ec9a 0x3392121ab4a0abd645f42d5824985f4 0xd854a0cd82586c8a88848300a40,
record 5 0x23b81710982c42b3990cdd82ef0772 0x3f089193998e928f155f0b404abc80c 0xd8d9012681086c8448d00280640,
record 3 0x22e514ec7d4e910d14d0fadd12fd64 0x1251c938bc9c3e10 0xd850a0c60710250b084886482c0a80,
record 3 0x203360fdaf2d8349ed0c6d1660690 0x1496ffd18370297f 0xd8dae06d0850908a88048700280c40,
record 3 0x116f341cb8319523b123195992bc86 0xbfda11846e09317 0xd854b0870890250b086c8300a80640,
record 3 0x11f70631f7e6d476cdc0952d7ac4c8 0x1258f12d58508861 0xd853284a8c682606c8088b00c80640,
record 3 0x1dcc60bacdf8d53a99a83fee0bc7e 0x128d812a9a960645 0xd8d8d8258b08488048700ac0c80440,
record 3 0x33c178e95c7a56f93a9eecf01c07e 0x14c8798b070746b2 0xd95ce0a609100d0a906c8448280840,
record 3 0x906cd6edbb753ba64976c8e231a8a 0x1efc8aedf08c3bea 0xd856e08902500c8488c48500a80840,
record 3 0x22ee7ce0edd1d0c066742aded44392 0x1eff7183fc098ca9 0xd850a9068cd02506c8c88848700280,
record 3 0x12011c13c24fc0bb1203c3c06b593a 0x12235dc7a44566b9 0xd85b306f0260ac8488c48300680440,
record 3 0x92d20d0d5f4f520802d5b01893ee0 0x2104e502eea0504d 0xd852706d00509084c80886488c0a40,
record 5 0x95e8c4732a9b9629e4e3d55899774 0x399a3335ca722a00601acbaa67973ac 0xd852708589080c8a88648500a40,
record 5 0xca1323116cd02a02afe8e4a67eef4 0x399685ee060c18cd4cdbc250f0e310b 0xd9d270918a580c8488ac0880440,
record 3 0x1ed724c5ab878cd1e95004fc6c5036 0x14b0d33290f34a13 0xda54982509084c8a48300cc0a80440,
record 3 0x1b0b37e7bec400ede0658f5f8fe89e 0xe0545e41e6ba081 0xd8d6f00e88a8268108488500c80a40,
record 3 0x46f981919da8ba4e74ce55d20571c 0x14e1b76bee1c6b56 0xd9d4e02609102d06c8a48d00280440,
record 5 0xda5be59fba8c0e3ac8ed564073570 0x3f089193998e928f5b9aa68580440e7 0xda59012681086c8448d00280640,
record 5 0xd2920fc11a89b473f78ce6723fbba 0x3f0f67b5fcb1257158551a9e8bbc680 0xd9d260b100c8488a48cc0680440,
record 3 0x241876e5e2cbbfdae5aca89cb6231e 0x10290fce49d06cd8 0xd8d728d184980589100d02c0680a40,
record 3 0x93b5c3aeb83222d13add52f516a72 0x1cbb0179453346bc 0xd857200d0b088c8488c48ac0280440,
record 3 0x24eab39beb849f6409a317e2627cfe 0x1ca4c5bc187bee44 0xd95d201189084c8088648ac0680440,
record 5 0x40373f0dd685cd8245de06d58d038 0x3392121ab4a0abd66840ea4a5099159 0xd9d4a0cd82586c8a88848300a40,
record 5 0x524e9aea31fc0f7c8425552388138 0x399db189ad064138a91fcb650f29b57 0xda54e0aa02600c8488c48d00680,
record 5 0x203361ad9d3bc550833d012ec391c 0x3950d66bbe52a22e776df00f1eb2d51 0xd8d918098b106d0050300ac0c40,
record 5 0x12077f5bbbadc08cd322eb47a93286 0x44caa9b797cea9d4200c5254f0740fd 0xd85aa0260b08cc8488300680c40,
record 5 0xcfc4db7a3dbf5187b7c425f65f872 0x3907488ba3e3b1107af026558197ebf 0xd9dca00609084c8a48d00680440]
def batch32 : List Template := [
record 5 0x95e8c4a53fb16aeec0820fc9a02b0 0x3fe82c7b0f8aac8045a9f5a0b4c1d9d 0xd854988586c8c88048700280a40,
record 5 0x1f0635d4a87eb0bcca6ddcdf72539c 0x39507ada7b0ea38dd5dc9a735ac623e 0xda56e8ce02600c8488300a80440,
record 3 0x95e8c4dd09d90539c9f02dded1ec8 0x1f01c1308a4eb455 0xd858f0a90050cc84886483004c0a40,
record 5 0x1ed7418ae429bcd4b598ba89864768 0x45ecc7501bd8c45da121ed0a24bdd09 0xda5aa02606c8088c483004c0640,
record 3 0x1a4414e32b07e1913afd4e2b092350 0x1257d3d4ea2df08b 0xd850e02606d0890cc8488048500a80,
record 5 0x1bb33386b6de4ba319259d1eab2f1e 0x3907488ba3e3b110bf89a039d999589 0xd8dca00609084c8a48d00680440,
record 5 0x2031966471bb902fa0e1baaff2746 0x3950d4190462cab37d213b528fc01ae 0xd8d5302706606d0a904c0280a40,
record 3 0xbd088b037be245b32375256e81586 0x1f2e51f355f5de9b 0xd95060ad0250908a88c488c0680a40,
record 5 0x907b6d62d83a673a7a22b623808b2 0x3950d6202d2015795e954deb8a03140 0xd85660a982586d0a50500cc0280,
record 5 0x2031960290143c0d411e19edb1f52 0x4636530ddd450997c1c12dfec6b98af 0xd8d5206e0060908cc8a888c0a40,
record 3 0x1c3f81330d7263f72037e7024a133a 0x1aae41e6c223d01d 0xd954a8868118c982589002c0a80440,
record 3 0xbc1a12f765610b26ce12fb5643e36 0x1cb78f773a50def8 0xd95258910ad00506c8a88c48880640,
record 3 0x95e8c4b914f6e196d1ea79888da1a 0x1ec495cc0ad6a5e9 0xd852701086c8a888487008c0480a40,
record 5 0x1ac448485941317463e9788462c7c 0x3950d6202d2015793c4890f95e025db 0xd8d660a982586d0a50500cc0280,
record 3 0xbb6c272076054dced4fac0e80de70 0x1ca1286244d74056 0xd950982581106d0a90850cc0880640,
record 5 0x1be006cb24aaf1d1dd222926693266 0x3f0f67b5fcb125719b4c73220637b39 0xd8d260b100c8488a48cc0680440,
record 5 0x1c87c908cef13f9be6cb850ff60c0e 0x390777631642b6f57c083dd6f146568 0xd959282e8258108488848cc0440,
record 3 0x2031966471c650e5bf55902cec092 0x14cc709321d78678 0xd8d6b02706d0a908509084c0280a40,
record 3 0x203360fdaf2d8349ed0c593e765f4 0x12a2e88e38ab08e8 0xd8dae06d0850908a880484c0280c40,
record 5 0x9885cda72eb3eada925daa91be2ec 0x3302d8b292f6e6f786802dfe0b626eb 0xd85c89b184989106503004c0840,
record 3 0x2370edf78a01ee1f76d729277cef3c 0x234b77cd4446f101 0xd85498d109084c8a880487002c0a40,
record 3 0x162741e46cd05557b470ee0b825eb2 0x14b10dad4fb72fd7 0xda5ad8250b086c80888482c0c80a40,
record 3 0x25e34ed389ea2f47438087c8c625e 0x12a51c0598291032 0xd8d4a82581086c8a88848d00280640,
record 3 0x1bde3e286a6a2437aa705d88d5c152 0x10637e686bec7230 0xd8d918cd83106d0890050b004c0840,
record 5 0x95e8c47b2826f0622e68efe7dbaa8 0x4636530ddd450997a116926d783ef5b 0xd855206e0060908cc8a888c0a40,
record 3 0x11f2fd5e9867521335cca2b60f24de 0x12214ad200923fa5 0xd85910ad0c900506c88888c0280640,
record 3 0x1b0b37dc84b9414f954a030fae1a06 0x14ad18431a8ad182 0xd8d0e04a0a60110250700cc0880440,
record 3 0x2033612e9a4f851f484cb46cf1908 0x190e8ea433d5793c 0xd8d728ce84a00606c8a88500880c40,
record 3 0x9b816317c40ac3092a50dd128449a 0x2107142511799d0e 0xd85d09928ae04a06d0050300a80840,
record 5 0x2661a8bc31f3eea1566e16267a5d12 0x39507ada7b0ea38d709884fdb44a220 0xd9d6e8ce02600c8488300a80440,
record 3 0x907b2fd1efb08abe183ec6912f1ea 0x1f48bd1a0e16ce35 0xd850b14a0a98258d086c8500880640,
record 3 0x20578480cdb8c23972377cb3104a0 0x18f1c4bfa8adf7e4 0xd8d918ad8098110a902502c0c80440]
def batch64 : List Template := [
record 5 0x131dfca8b862a5849661e1785de3a2 0x3302ae0245842dcf670070112760f7a 0xd8d0a88680e09184d8058300c80,
record 3 0x1fd9baf008ccb9daad371f5179320 0x14c3ac19203c428e 0xd8d918690250108488a484c0c80640,
record 3 0x249ef26662f1d61ca26acd6cba6820 0x124f1dcd9a833735 0xd8d2501086c8488a48d008c0a80640,
record 5 0x98b42e931eef4b6af927375f748a4 0x4b154f6d645e39882e744fdcf3f49c5 0xd854706e0a60b100d0250680840,
record 3 0x20573d4c93758b0171f971cedd5fe 0x14cc62207a3a871f 0xd8d518a982586d0890a50cc0280440,
record 3 0x2300961f428e90241a111c1f2abb4 0x14c8782ac65cc8bf 0xd8d260c588500c8488a48b00680440,
record 3 0x11cc8d5c3795b97833273bd850ec9c 0x1f321f039c0bfe3b 0xd858708d02509080c8c88a48700a80,
record 3 0x22942c07d4e069a8b9727306e2cf68 0x2109dd1cabc54a8d 0xd85d20918a98058ac8488648300440,
record 3 0x3ed815661d747cfded9583972b568 0x1412a7904952a92a 0xd9d0689184d8a980d0c90250280840,
record 3 0x3a2ef338d294302d0a31f5f331ef4e 0x21255d8f19f0230d 0xd85918cd86d00907084880482c0a80,
record 3 0x1bd425db1da3b385828dd7bd4de5b4 0xe20c59507ac7c8f 0xd8d268ce04a0d106d00908c0280440,
record 3 0x3402054f9349767adc2ee7dd45604 0x1497efb8cb44cb6d 0xd953284a80682606c8a88500c80640,
record 3 0x19fe4423bb47eb0f1a69b2f92702b6 0x23468e266c14eccc 0xd85260498c585086c8888300a80840,
record 3 0x260c27b533603626e7f910cec548e6 0x148e56237dd07347 0xd9d1282684a0d106d0a502c0680440,
record 5 0x48997b277d9862749964123d0b0cc 0x3348b51decd6aef69373814d902aed1 0xd9daa02609100d0a50cc0280640,
record 3 0x11f620b33e1b32fa5400956f49afe4 0x124f57982eb90625 0xd854b02a8d182589086882c0a80440,
record 3 0x216d28526fda401b0682f39dd27c6 0x14cc6220a3148d31 0xd8d4989100d06c8a88448300680c40,
record 3 0x3a2a3bf8d008669f91a48032bf4f3c 0x19317a288d6f2b46 0xda59180d8c58cd0b08488048700280,
record 5 0xd92d1794fac1d0d13801e17e182d0 0x4b18a8f9c8233936b8655113b4d4be2 0xda50b04706e0060110250680a40,
record 3 0x34024b42e7db23195832cdb4d6682 0x13f12a329cff18f3 0xd95aa0118898258910ad06502c0c80,
record 5 0x2031966471ce03aec250b32dd235e 0x45a3709f045a3946a4d42699def890a 0xd8d918d106d0a900503004c0a40,
record 3 0x1cee6f77f2c12877b14cd424a59e24 0x1ca13784d9b13278 0xd95918cd86c8088848b002c0880440,
record 3 0x1ab3dd6c0e4bf73e59444be24f430 0x14fbda4c827e79a6 0xd8d9304705202606c8a88cc0880640,
record 3 0x2b9fc9b7a507ff360bace9403dd2c 0x14984abe3d25a6ea 0xd957100d0c90250488848300cc0a40,
record 5 0x169aabfad77bea9ebf4c3d970e25b4 0x39e00799bfb760bd297eab605a8207a 0xda59280a8d102506c8c48280640,
record 3 0x1385857c5c4acc1439cf3181021802 0x10638cdb13770d5a 0xd8d2604980581086c8a48cc0680840,
record 3 0x11f2fd5da871051672a83be41df0c4 0x1d22c6c5875f525f 0xd85270a586d0c509080c8a88280840,
record 3 0x5798542f5c014ba0b4fe63be17ce0 0x1425a1b1b63adb7d 0xda52709282e8668708488d00680440,
record 3 0xc30591a82a6b712c5d2a8f34c4c7a 0x1ca38731c4136fc2 0xd953180589100d0a90650d00680840,
record 5 0x11f70631485f5890858a722f4d7a1c 0x390e4f902c4c95e22c5e5f0a33ca59a 0xd859182d8098b106d0050700c80,
record 3 0x1a85f98f2c26c43f15e6699ddb63aa 0x1ef91afc18b4b9de 0xd858682506c8c880483004c0680a40,
record 5 0x95e8c47c4c58944851ed5ca020368 0x3fe82c93c84e62beb28703546117097 0xd852700a84a06607008c0280a40]
def batch96 : List Template := [
record 3 0x11f31a15b76fe3ea55f13071b52524 0x1cd3e4fbfd0d8bc0 0xd856e0060908ac8488c488c0280440,
record 5 0x2383c367ab060643e126f8a33c1d4a 0x4b6230c1d4c39088e9479bb683331bc 0xd85058d10250908ac8500280a40,
record 3 0x9bf258c070f1a1502faabfcc45526 0x234a2978e03f31eb 0xd85ce06a0260d106d0090300a80440,
record 3 0x203196a45dee245a856777012160a 0x14c7a4817bce27f0 0xd8d530270b204a06606c84c0880a40,
record 5 0x20319610b5f69d4bdf41bad1a5088 0x45a36e7df629e8c1be8d8a3dc7a3f1e 0xd8dce04a00606d08505002c0a40,
record 5 0x34020623574dcc58793551106eaa8 0x390e4f902c4c95e22e00806b11507ab 0xd959182d8098b106d0050700c80,
record 3 0x2298181d576ea1ba639e0008e47cd6 0x2109c0375c91c8fd 0xd85d20910090a50ac8488648300680,
record 5 0x95ea9026348fa3a872f5ea20f80d6 0x3950d66bbe52a22e586575deadbe60e 0xd85918098b106d0050300ac0c40,
record 3 0x2b9507f2dec586593c4485797351a 0x142cc8ed4ebc0f1a 0xd95ca0260b100c8488c48300680a40,
record 3 0x22ea929e560c3dc1fae9e1b10610e0 0x232ff6a224c362c4 0xd85c607102509084c8688ac0280640,
record 5 0x95e8c4dd09ce44848e2c90aa1c29c 0x3950d4190462cab39f6df844bbc0d13 0xd855302706606d0a904c0280a40,
record 3 0x236b36cdda6103e5baeefbf33cefee 0x21255e3f6d77fa31 0xd856a8268d10908c886482c0880440,
record 3 0xbc00f91033e2e123ebd1850bf2c22 0x1890fcc00d2c88b1 0xd952b00700a84686a02607008c0a40,
record 3 0x9085f1ef9586ce42dddcbc0a58c82 0x1ee278b3707e4faa 0xd858d0c902500c8488848500ac0640,
record 3 0x2bdcc0a9c9f825c9663ae5fe32d9e 0x192c815eafe21552 0xd950702683184988586d0a50d00680,
record 3 0x236b7208e5a1c8250b78464d9e56d2 0x232fca9a0d9ffa53 0xd85918a98d102508c84882c0680440,
record 5 0x2065962cee2d4ef7b7c105affa91a 0x39e38a01d95cafe32d6d9725234ba5b 0xd8d0e0ca02606d0d00ac0280440,
record 3 0x124254a47d950acdf6d9755e31f364 0xdd2a8490dd49d94 0xd854a8868898d086c80485002c0c80,
record 3 0x1d15aa9c7a1a4f9bcc62eeffb9360e 0x1ca13784d9b13278 0xd95918cd86c8088848b002c0880440,
record 3 0x39aa614b4ceb63d5f0c7263e1e63f8 0x1ee5114d89075c12 0xd951106d0a50908cc80886482c0a80,
record 3 0x95e8c4732f92da687d254a39619e6 0x1ab719e1fce75896 0xd858586d0290908a88048500cc0a40,
record 3 0x22e514ec7d4e910a0f0dc3fbcf9db2 0xff4bea16e4bb19d 0xd856e0c60710250b084882c0a80440,
record 3 0x1dca95511fee3fc920a3ed39ab7a0 0x14ff763d7a272a49 0xd8d8b0918a588d0a90250700280840,
record 5 0x2632b4726d9efab94198f3d08e50de 0x45ecc7501bd8c45d7b90ed563db0d82 0xd9daa02606c8088c483004c0640,
record 5 0x16532ce664f1fa4ac377d1801c8e8e 0x3f083a14787b6a1ef15aa90e7d95785 0xda5930098b106d0c900502c0a40,
record 3 0x368ce340354627ac1c79d6eb2813c 0x18fd545375b2f9f0 0xd950f0ab06e0cc8488848700280440,
record 3 0x1b58180029cf592abf3ad3ad129e20 0x1f2e9ae0a7f84507 0xd8d2700e04a0918298a58ac0880440,
record 3 0x1a15ebe20f3ef9e7d273cc211b51c2 0x22f43b01c7b98bee 0xd856e0aa0cd8258488048300880440,
record 3 0x1a44fcecfb30611b45340147284e0a 0x21242ed77aad4acd 0xd85cd8858250908a880485002c0a40,
record 3 0x134839057b6057a30d81088849a5fc 0xc50e4c2741d98ff 0xd8d4b08902506c8a88848b002c0640,
record 3 0x9592b46bd6ae24bcd3f618576f1a6 0x21089e92575f0f05 0xd858982589100906c8c48ac0680840,
record 3 0x4c3c0eea8bd0f26270075c3ee0d9c 0x190ebfa9359fd5aa 0xd9d260d10a90108ac84886482c0440]
def batch128 : List Template := [
record 3 0x1fd9baf00328b61972fe0f700ced0 0x14c3ac19203f3a3f 0xd8d110690250488a489004c0c80640,
record 5 0x350998ca8c344c1d52bce2962a312 0x44caa9b797cea9d3dd14f9d175f8c44 0xd95aa0260b08cc8488300680c40,
record 5 0x250a12b577f450d561212c3f61c53a 0x3f083a14787b6a1f16eba8c264a270c 0xd95930098b106d0c900502c0a40,
record 3 0x1bb0103ad0bd0081f1cfab46931706 0x190e8e92a132fd17 0xd8dc894a0060908688a484c0880c40,
record 3 0x20336167ad32d532b9a14ee534530 0x12a8d594f6b50ffe 0xd8d8a80d85086c8a88048700280c40,
record 3 0x1f03129b7a1e0a660661e075cd7082 0x1a9420899df34eb3 0xda59102d05086c8048b00cc0280440,
record 5 0x1a9bf06914393fd7c688ecd13a87fa 0x3348b51decd6aef69515a2ae6db10e2 0xd85aa02609100d0a50cc0280640,
record 3 0x31bee1f098327e8e1698ce2c04cba 0x12a27dacd2b68a9b 0xd950d8498858908ac8d008c0280440,
record 5 0x1a249786c4fe235b8a68f477d1e748 0x3348b7264243493d4c901b5d1c3b67c 0xd850b0a98258908a48ac0880440,
record 3 0x20012ce11b165524fe4c8e2c5c3e4 0x14984c1e92429db6 0xd8d660910290a506c8c88048b004c0,
record 3 0x229a70b75cf3e68a369e7f78f2aa8e 0x1f512ab7f11008cb 0xd85911a70a90250b086c8088300640,
record 3 0x1b0b37dca47eeb40860c1482c0faac 0xe0683be85ad8501 0xd8d6b04e80a82681204a0300cc0a40,
record 5 0x2292b54cc8f4b88dc4308f8ec5a020 0x399db189ad064138838ecbb1281cbd0 0xd854e0aa02600c8488c48d00680,
record 3 0x3a3602940f9a75a64de8bfb89c0420 0x234b7886330ea0f6 0xd85ce06d0290908a880487002c0a40,
record 3 0x93b5c385e97149bedf3f2fc7b2818 0x1edc3e610de025c2 0xd858d8058ad02506c8c88b00280440,
record 3 0x1a0c62d890f82d131ea65935c4fc50 0x21242e275a534bac 0xd85ca02603106d00505008c0280a40,
record 3 0x205784c79342277de9923161aac86 0x1912114c8642e7f7 0xd8d4b0a704e0aa0260918098880440,
record 3 0xb21d3d8dcd7f46d4ed0042e2cbc1e 0x1ab59a6543cdf506 0xd95918098c586c8888d004c0a80640,
record 5 0x23a5286e477ad72237aad9a5b71772 0x4b18a8f9c8233936d5cba9e34843114 0xd8d0b04706e0060110250680a40,
record 3 0x11e801f7281e1beeb59f2d3f0a648c 0x2104e5b30ef991db 0xd85cd06902509080886482c0a80840,
record 3 0x116f34106c00da22680637ac7732f6 0x12580d9f88979c5d 0xd854b02589080c8688a48300a80440,
record 5 0x961cc4a585812d4fa779eea22f0d4 0x39e38a01d95cafe34fba54174f4c5c0 0xd850e0ca02606d0d00ac0280440,
record 5 0x95e8c4732aa09ddd05a8b895c0fb2 0x3fe82cc59022f37694b87cb520ad859 0xd856e0908cc8a880485002c0a40,
record 3 0x93e9c2be43b52bb5d6bed4930637a 0x21240fe1fd8e6a4f 0xd85498910ad00906c8c48700a80440,
record 3 0x2377c3e94ff8b1ecef325bca5491ea 0x215c210ce1250478 0xd850e8c686d0ac8488848d00280440,
record 3 0x24e149dae0914838ca976df6b427c4 0x124ddf3a1676eba2 0xd95930ad8258108488d002c0a80440,
record 5 0xe8c5e94b18f1ac938ab56e2e40690 0x45a6c40eea0397757896d3548072b63 0xda5ae0060c90250d086c8500640,
record 5 0x255191c9ea666667d74cb0251e38a0 0x39e00799bfb760bce9cb959e9b12fe3 0xd959280a8d102506c8c48280640,
record 5 0x615fa210b47b8d62785fe5be1a582 0x4b6230c1d4c39088a650433308b7d03 0xda5058d10250908ac8500280a40,
record 3 0x24de2687ba675791337394099c44a6 0x14a98b6c1c71a0d7 0xd950a01184d8258488a48d00280640,
record 3 0x23a543652ae6f7d8d1bf00704f1a74 0x19121cc9e00eadfb 0xd8dca02604980586c8a48500680c40,
record 5 0x96b195ac620409e46180e71141d5e 0x39e38fe5dfff1cc2dcc43e0cf680247 0xd858902500c8488c48500a80640]
def batch160 : List Template := [
record 3 0x1ad5fcf4961ec45e0baf0eacfe07a6 0x234a47b5a1c0f6fa 0xd85928d102508c84887002c0a80440,
record 3 0x5798542f614a3380f213816f62fd0 0x1425a1b1b63adb7d 0xda52e86e0aa0060708488d00680440,
record 5 0x1bd867f9327039d8f7420d1493aea 0x3950d6202d2015793c4885f75837e47 0xd8d660518a982586d0a50cc0280,
record 3 0x1a0f6bf495f56e518082ec37c92f44 0xffe92ba25403a1b 0xd859304f0cd8058ad0090250280840,
record 3 0xc65cd743c2a69434fdbe258241c62 0x1a60bfeb851416fa 0xd9daa0690250d080c84884c0880c40,
record 3 0x131df99bf7f7c8043f44162dfd2710 0xe20e27a56df937b 0xd8dd18858908ac80485002c0880640,
record 3 0x34a365639de9661275df85f94d352 0x190d64309071358d 0xd95ab0470260d08ac84882c0680a40,
record 3 0x1b24d3f59a28f91cff66a9f0d7a6e 0x1289f2f33d17ac0e 0xd8d6e0d108d0090250500ac0280840,
record 5 0x131dfca8b862a5899116098830c61c 0x3302ae0245842dcf670070112760f7a 0xd8d0a88680e09184d8058300c80,
record 5 0x203195fa928de987d36f5a131f1b2 0x45eccb7acba6beaec114aa3c26d2428 0xd8d6e0060908cc8a885008c0a40,
record 3 0x11eab283419b72f251d0370e0edb76 0x212411f22b7a33e1 0xd85258c90850908ac8048700280a40,
record 3 0x95e8c4894d4a7ba3cefaa279fc306 0x1ab6fcfcadae7675 0xd85270ce04a06606d0850500280a40,
record 5 0x1592fc849cb7e51ed1d35f813c4408 0x4517b37de375e4bc7fe6921e6ce21ce 0xd9d0a0260910ad0c906502c0840,
record 3 0x1ac06aa9c6f7106fa7efb0451fbfc 0x18d8c0b22e679d3c 0xd8d2b02684986d0c900507008c0a80,
record 5 0x22cea88cafbab523abd9c174544fa 0x3302d8b292f6e6f7a72ac98f59dd03f 0xd8dc89b184989106503004c0840,
record 5 0x3f6ca3a067484a68afbc75405d040 0x394d7abac183fde83e434a57d6e2930 0xd9d070918a58b08488300ac0440,
record 3 0x1732da72c4f0f1b33ce76e07db3ba8 0xdd2a9bae127a2b3 0xda54a89180986c8a88848d002c0440,
record 3 0x130bd218835481d14cf7f3d32c4728 0x1d227a32adccdcc3 0xd8d4a80a0908ac8c886482c0a80840,
record 3 0x96b195b35fd99219162431f55afee 0x1ef7be235bac363d 0xd859286902500c8488c488c0a80640,
record 3 0x22b927210b55e1f396d0aea2a0c89e 0x234b4bc56a8a7820 0xd85c605182589084c86882c0a80640,
record 3 0x12545f660ad67398529fd326d60960 0x12567406ac507f17 0xd85ca80682608c8488a48300680440,
record 3 0x22b1f85fd1ac1866b5e926b3acda0 0x14e1a849262ee4e2 0xd8db182d84983106d0890a50c80640,
record 3 0x23ec89149039d42da2401697d2d8b0 0x2159667ec3deb1aa 0xd8d928a90250d086c8088a48500640,
record 5 0x52a4ab822f4a18788b105b4d3aad2 0x399db189ad064138a297466e7fc1b74 0xda5270910a50ac8488300680440,
record 3 0x2033612f9fb8ec1156e40e53f2cfc 0x14984c1e92429db6 0xd8d910290a506c8c88048b004c0c40,
record 3 0x11f623e4554cb1b633f94891ea3f48 0xff765ae3382d188 0xd85af0d180982589085002c0a80640,
record 5 0x918f8d13b1696f9f0d7b4ab3b1720 0x3950d6202d2015795e9542e984389ac 0xd85660518a982586d0a50cc0280,
record 3 0x11f620a402d24e92346c8597d0bbcc 0x1d127a5d4781f6d0 0xd854b06a8ce02606c8888448300a80,
record 5 0x95e8c4732aa09ddcc0ba300d48d08 0x45eccb7acba6beaea06a0eaad857ad4 0xd856e0060908cc8a885008c0a40,
record 3 0x1ab5a8d94d7ce007a7a256f2f0062 0x14984c1e92407844 0xd8d6a80d0890250708488c48500a80,
record 5 0x249eb74b4deed479b59e02904dddbe 0x45a6c40eea03977554a7f50176ebded 0xd8dae0060c90250d086c8500640,
record 3 0x95e8c4a53fb16aee630e8592b0d70 0x2159a297913f4ed2 0xd850a84680d84988586c8c88700a40]
def batch192 : List Template := [
record 3 0x22bb7fcc8b72c9144a59131db8383e 0x1f512ab7f10d0da8 0xd85929068c902505086c8a88280640,
record 3 0x2b9fc949eb996257eb7e39c569c52 0x185b2e386733f23f 0xd952603184986d0a90050cc0680840,
record 5 0x1170ff1faada84744e77c4d61d699e 0x3ec98b2e6fa48fa38110b53d3c64021 0xd85c81498a58b106d03008c0640,
record 3 0x39aa7b595cb2e9ca07a6a6356e66ee 0x14e1b81c41a35d48 0xd9dad0250d086c84888482c0880c40,
record 3 0x11f2fd5da87037faaa8abcddcd595e 0x1d22c6c5875ee5d8 0xd856e8068498a58908cc8a88280840,
record 5 0x562c58f61faa57142d1a74adaa714 0x450d305e3d34da6bdcf9dbb6ff94181 0xda5ae06a02605086c8d00280440,
record 3 0x95ea8f8e6399fa86b74cea7ab9044 0x1aaf2402d2e488e2 0xd85a58850908cc80887002c0a80c40,
record 3 0x1bd655b1540ad468723f7318ae7d8 0x12c08846b1d180bb 0xd8d858cd02509080c8688a48500640,
record 5 0x5772acbb6aec672294dd5ddb7cfe2 0x450d305e3d34da6c1b0adc34025ef10 0xda5a60710250488648b002c0c80,
record 3 0x23a13aa3280d98477f531a1c53dc9c 0x105fd34bddd77988 0xd8dd20918110ad02507002c0a80440,
record 5 0x2ba195097f008a95080a7b7d6da2a 0x3ec98b2e6fa48fa35d21d6ea32dd2ab 0xd95c81498a58b106d03008c0640,
record 3 0x22fd00058e1c7fc0468d2b2983c86 0x14c8782ac659f709 0xd8d0e0a60b100902503006c0c80840,
record 3 0x9be5cb58c04efdb2a1e253845aa34 0x1ee5114d8e23e7ce 0xd85260cd80589080886488c0a80440,
record 3 0x2033612e9a4f851f484cae1c9b762 0x14c7741b266e1222 0xd8dce82680609084c8088648500c40,
record 3 0x960e6c504993670723c9f160f6668 0x1f2d5f4b96f19dbf 0xd85b301182586d0090c50ac0880440,
record 3 0x11f31d41ce2621d7dc1559b843920e 0x1d05cbd345830a7b 0xd85268918ad8108488c48700280a40,
record 3 0x1fd9bb1af5d58142bfc02aebdd2b2 0x12bccb1ad250fc89 0xd8d070b200e06a02606c8a484c0880,
record 3 0x116f53f64ee306df36f1c02f58ecf8 0x2122c4450f1e050c 0xd852a00d88982588c8488c48300ac0,
record 3 0x38ac2b591e8c89ec9d8a44bf36a3c 0x14e2c9ee5e825785 0xd95460d180d8258488a48cc0680840,
record 3 0x26247a95486801ada0eebab406c9b6 0x12684bc0fff2593d 0xd9d911d10ad02501086c84c0280a40,
record 3 0x33c1796455637b927932237e7d014 0x1a773572fe719bbe 0xd958d84986c8c88048700ac0280440,
record 5 0x152c5621457c01b667cff680d2c454 0x390777631642b6f59ff71c29facd2de 0xd9d9282e8258108488848cc0440,
record 5 0x95e8c4dd09e0b803af9b8927fbeb4 0x45a3709f045a3946c720e38c0af946f 0xd85918d106d0a900503004c0a40,
record 3 0x1b995fbc24735245f4763665c7c16 0x14e4158b4cf9170d 0xd8d2581106d0850908ac8688d00640,
record 3 0x39e214e8da23e38dbf881f347c1058 0x212540a9fde4676b 0xd85d108509080c8688448300a80640,
record 3 0x11bdc27a6cf2eede9a659c23a160f2 0x1f334e628d409b6a 0xd850680e0ca02609102d0c50700a80,
record 3 0x11d52e59c8e60d5e2ff937dd0ee94c 0x121ffd24b1026303 0xd854a88d82586c8888300ac0c80840,
record 5 0x22fd001a879b6d13096e4e6d400ea 0x4b154f6d645e39884d7cca0d64e9108 0xd8d4706e0a60b100d0250680840,
record 3 0x95e8c481264bab5dedb1a9a551830 0x1ae38750a6f60e4c 0xd852e8ad80586d0850500cc0880a40,
record 5 0x95e8c4dd77644d4858ff0ea1ad7ec 0x3950d64f503e5d666c1aa48e4d58612 0xd85270498058908ac84c0880a40,
record 5 0x95e8c4894d4a7ba3cefaa3c3d9842 0x45a36e7df629e8c1e0da472ff3a4a83 0xd85ce04a00606d08505002c0a40,
record 3 0x95ea8f771cb423b1b434502a2438a 0x1aaf15902b4a84d6 0xd852686d0a509080c8c88500280c40]
def batch224 : List Template := [
record 5 0x4123ed0287aa18b9deaec58ea1546 0x3348b7264243493d2d87a12cab46f39 0xd9d0b0a98258908a48ac0880440,
record 3 0x2b84e4b25f48182faba6fed84c2ae 0x142c03b6abc96778 0xd954b02589080c8c88a48300a80440,
record 5 0x20fa6733c9f1558f7436111718208 0x39e38fe5dfff1cc2ff10faff2280dac 0xd8d8902500c8488c48500a80640,
record 3 0x96b1965e0669bda75eda4b53fad4a 0x1ef7be235ba646db 0xd85690250b080c8488c488c0a80640,
record 3 0x6047ebc947d9f7fce83c8ae9c7940 0x18fa77d1c958121f 0xda5aa0d184989084c8048300680440,
record 3 0x319b0528b4b48b0dbe8eb546db62a 0x14998951a7817c39 0xd956d0c900508c8488a487002c0c40,
record 3 0x39fcbeea7e0891fb65ff3b5a392240 0x212540a9fde4676b 0xd85518258d102909080c8448a80640,
record 5 0x2298165648f94e9cc403bb335e182a 0x399db189ad064138838ecc3e0ecd431 0xd85270910a50ac8488300680440,
record 3 0x5772acafd6dd5b46c0388c8156b9c 0x14e546534d5b1c6f 0xda5470918a58b084885002c0680840,
record 5 0x1a0922f0a2f806767779cf72eda242 0x394d7abac183fde7fb4bf1d45c67477 0xd85070918a58b08488300ac0440,
record 3 0x2b84e4b25f4775686965ceee7b0a4 0x140cb9207c0fa1d3 0xd95070258910a506c8c88300a80640,
record 3 0x906cd7878bd3f2116872667b8763e 0x21076f2a97b43f7d 0xd856a06d0090908c48b002c0880640,
record 3 0x33c179f6523ffe20b2dfda8e14a5a 0x192c815e7cc2fa17 0xd95270d204a0a609182d8458280640,
record 3 0x25cbff99f77269551f1dfdd701d9e 0xe8d68520751b284 0xd8d260110a908c8488648d00280840,
record 5 0xbc28a571073122e22adcaf65a282a 0x3302ae0245842dcf28ef7bb045780f4 0xd950a88680e09184d8058300c80,
record 3 0x1d08526484ef7ac18c972eca417df4 0x215378c804212c7e 0xd956a8060110ad0c902508c0280a40,
record 5 0xbc28a571073122834fe4d9e6c076c 0x3302ae0245842dcf28ef7bb045780f4 0xd950a88680e09184d8058300c80,
record 3 0x2376fb1185a5d992a72e4b1d4eb1a4 0x21254e6c852554e5 0xd85068d18910cd02903008c0680440,
record 3 0x1b0ce63d412c02608d7031d760d334 0x14ae561d81ca2082 0xd8d0a02609100d0c90a50cc0680840,
record 3 0x369078661be2fc8f82caf01cb9556 0x14b37ea6b4887c8d 0xd952603184986d0a90050b00cc0680,
record 3 0x52a4aa811679c9e13ee59c29eba46 0x14ca20e66a948a4f 0xda59102d0090a50488648300c80840,
record 3 0x11d6f96468ee16bedac51f6b2bd864 0x212411f22b7a33e1 0xd85258c90850908ac8048700280a40,
record 3 0x22ea929e55e60aad0856ec685c3366 0x232ff6a224c362c4 0xd85c607102509084c8688ac0280640,
record 5 0x260c27b5aa3617bccaf897ae786b84 0x399a023c28d8562e75dfcefe7d6196d 0xd9d929110d084886482c0a80440,
record 5 0x234af0abefd7931852fb09127ccac8 0x39e089f99c2590f85f598a0d7cb2659 0xd85930a70258ac8488b002c0440,
record 5 0x1eb0b4ce20c0d9d74bfd091f5523ca 0x399a023c28d8562e37ceda9d9b78ae7 0xda5929110d084886482c0a80440,
record 3 0x413079c347ecc77ef36e84e44e680 0x1b325935d50615ee 0xd9d9300b0d18a985086c80482c0880,
record 3 0x23b81703c0b761fc277c132f441b60 0x105ff0312d0a5cc6 0xd8d258910cd0050488a48500c80640,
record 3 0x1c7b3e4eba1b41e54d24d92628853e 0x126b9eaa5e49bc1b 0xd95ce88d0a902506c8088700880c40,
record 3 0x36f14b91317e0f55e05691f8f1846 0x14cda163f09ba0b0 0xd95b18098258910290a502c0c80640,
record 5 0x5dd250dc9d2e60317a85393f25d70 0x39e089f99c2590f8e3a619b39422dba 0xda5930a70258ac8488b002c0440,
record 3 0x22e4f65bd0b8047939dac0e7a1b204 0x1eff0802d6cde6d1 0xd858b0270ae00606d0290a50700a80]
def batch256 : List Template := [
record 3 0x124c8742417411169372dec7bca60c 0x2122e28a6bd9fd88 0xd85cd84988586c8888048700280a40,
record 3 0x1d276be156c263bd43224bdac2310 0xe8d76c4af0696da 0xd8d0b0b202606c8a884482c0680840,
record 3 0x1a15ebdfc0296c787afc2c9499dc78 0x21242e275a50a195 0xd85cd82580908c84880483004c0a80,
record 5 0x20319664df5198f36bb438a783c96 0x3950d64f503e5d668b231ebebe4cd55 0xd8d270498058908ac84c0880a40,
record 3 0x1fd9bb12f84f2ebdb813f803d1e48 0x14c8a382bd243caf 0xd8d6a02606c8888a489004c0c80640,
record 3 0x1b0b37e8ee6614c948d9b150d9537a 0x2153797805e040fe 0xd8d6e8a90250908cc8088a484c0840]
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
  0xc01e0f0981b09d09b09a040001000,
  0xc801000a0640b809b09a015001000,
  0xc01f1c0980509d09b09a042007006,
  0xd020010a8240ba0b909a044043006,
  0xd821000b0ab0bc09b0bb042007047,
  0xe0221e0b8030a90a70a601a01904a,
  0xe0231d0b8110a90a70a602001f04b,
  0xe824010c0bd0be0bd0a704c01f04b,
  0xf0251f0b06409d09f09e04f009008,
  0xf8082b0c8dd0bf09f09e04f009008,
  0x10026200d0200a009f09e00e009008,
  0x10824210a8890a109f09e00e009008,
  0x11024210a8b80a10a009e00e009008,
  0x11827220a8740a10a009f00e009008,
  0x12021230785f0a009f09e015009008,
  0x128281e0d81b0a109f09e015009008,
  0x13029220e0ad0a10a009e015009008,
  0x1382a0f0e8570a10a009f015009008,
  0x1402b250f0c50a009f09e01500e008,
  0x14805080305b0a109f09e01500e008,
  0x15005080f8a10a10a009e01500e008,
  0x1582c26100b00a10a009f01500e008,
  0x1602d220b8260b20af09e03102f008,
  0xf8002b0c8dd0c20c10c0053052051,
  0x1682e3e108540a90a70c301a024019,
  0x1702510078290c60c50c405a059058,
  0x1782f281106a0a00aa09f00e024009,
  0x180300f118da0a50aa09f00e024009,
  0x188310b120c80a50a009f00e024009,
  0x1903229128070a50a00aa00e024009,
  0x1983320130830a00aa09f013024009,
  0x1a0343f138390a50aa09f013024009,
  0x1a83500140ac0a50a009f013024009,
  0x1b036191487a0a50a00aa013024009,
  0x1b83712078df0a00aa09f01300e009,
  0x1c0380d150c60a50aa09f01300e009,
  0x1c82722140960a50a009f01300e009,
  0x1d039010b0080a50a00aa01300e009,
  0x1d82f281585f0a009f09e01500e009,
  0x1e03a0f160b10a109f09e01500e009,
  0x1e80001168dc0a10a009e01500e009,
  0x1f03b10170a90a10a009f01500e009,
  0x1f82a24178e50c80c70c105f05e052,
  0x2003c01180940a90ca0c9020063062,
  0x2080920188a90ac0aa0ab02e02402d,
  0x2100920188290cb0aa0ab06602402d,
  0x1603d240b86a0ac0a10ab02e01502d,
  0x2183e111505d0af0ad0ab02f06802d]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part0_ok : part0.all (test data) = true := by decide +kernel
def part1 : List Nat := List.map inflate [
  0x2203f1b190280ce0cd0cc06b06a069,
  0x2281d151982d0b20af0cf03102f06f,
  0x208082e188bc0a50b10b001303c030,
  0x210082e188380d00b10b007103c030,
  0x23013051a0650af0b10b002903c030,
  0x23014071a05d0af0b10b002f03f035,
  0x228192c198280ac0a10d102e015073,
  0x23840151a8e10d40d30d2077076075,
  0x24041231b09e0a00aa09f01300e024,
  0x248422e1b8270a50aa09f01300e024,
  0x2502b111c0c80a50a009f01300e024,
  0x2584319110030a50a00aa01300e024,
  0x260372f100670d60d30d507c07607b,
  0x26844301c8540a50a00a601300e07f,
  0x2602f2f100670a50a00d701300e07f,
  0x2703f1b190ba0ac0b70b102e08103c,
  0x278192c198ba0b20af0b103602903c,
  0x2781d15198a20b20af0b103102f03f,
  0xc05a0f0981b1461451440f20f10f0,
  0x3581019258040c20c10c00f20f10f0,
  0xc05b1c098051461451440f80f70f6,
  0x3585c18258120c20c10c00f80f70f6,
  0x3605d012602d0c20c10c00f80f70f9,
  0xe05e1e0b8031491481470fc0fb0fa,
  0x3685f05268160d60d30d50fc0fb0fa,
  0xe0601d0b811149148147102101100,
  0x3686105268060d60d30d5102101100,
  0x3706233270380d60d30d5103101100,
  0x3786310279030da0b40b31040e40e0,
  0x380622d150de0a20b40b31040e40e0,
  0x10064200d0200a20b40b30e50e40e0,
  0x12065230785f0a20b40b30ef0e40e0,
  0x3886624280650dd14b14a0ef0e40e0,
  0x3905333288ca0da0b40b31071040e0,
  0x39867402903d0a20b40b31071040e0,
  0x14068250f0c50a20b40b30ef0e50e0,
  0x3905221288c20da0b40b31091080e2,
  0x3986940290210a20b40b31091080e2,
  0x1686a49108d60db0b40b30e70e60e4,
  0x3a06b27108820a50a00aa0e70e60e4,
  0x1886c0b120c80a40a20b40e50ee0e4,
  0x1a86d00140ac0a40a20b40e10ee0e4,
  0x1c86e22140960a40a20b40e10e50e4,
  0x1d86f281585f0a20b40b30ef0e50e4,
  0x3a87042298330a50a00aa0e70e610a,
  0x3b0714a2a0160df14d14c10d10c10b,
  0x3b872402a8050df14d14c112111110,
  0x3b0734b2a00615014f14e115114113]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part1_ok : part1.all (test data) = true := by decide +kernel
def part2 : List Nat := List.map inflate [
  0x3b872452a80515014f14e115119113,
  0x3c074292b0330a40a20d80e3107104,
  0x3c875111b8820a40a20b40e3107104,
  0x3c0760b2b0ae0a40a20d80e1109108,
  0x3c877111b8780a40a20b40e1109108,
  0x3d0781e2b8210a109f09e0ed0e50ec,
  0xc879010a0de0a40a20d90ed0e50ec,
  0x3d858282c0c20a109f09e0ed11a0ec,
  0x25068111c0c80a40a20b40e10e50ee,
  0x3e05d01260a21521510dc0e10e50ee,
  0x3e87a212c81d0a40a20d80e11090e5,
  0x3f07b332d0d60a40a20b40e11090e5,
  0x3f87c462d81215515415311f11e11d,
  0x4007d462e01115515415311f12311d,
  0x4007d462e0111571560de126125124,
  0x3f87e462d8041571560de12b12a129,
  0xc08d1c098051c61c51c416e16d16c,
  0xe08e1d0b8111c91c81c7174173172,
  0x4488f19278791c91cb1ca178101100,
  0x3789010279031cc1bb1ba0e612d17b,
  0x3908933288ca1cc1bb1ba0e70e617b,
  0x45091230583b1cd1bb1ba17e17d17b,
  0x45892203086c1ce1c11cc0ee0e40e0,
  0x4609342310b91bd1bc1cf12c1080e2,
  0x4689418318fa1bd1d01bc12c1080e2,
  0x4709503268b61bd1bc1cf1091080e2,
  0x4789632269051bd1bc1cf10912c0e2,
  0x4809700098bb1d21d11c40f81830f7,
  0x1689849108d61ce1bb1ba10710412d,
  0x4889924320ef1ce1bb1ba0e310412d,
  0x4909a023283e1d31bb1ba0e310712d,
  0x4989b1c330ea1ce1bb1ba0e310712d,
  0x4a09c57328861d61d51d413010c10b,
  0x4a89d58328671d71d51d410d10c10b,
  0x4b09e2a338481d91d21d8183135134,
  0x4b89f3b338a31c31da1d812a135134,
  0x4c0a04f2c0c11c31c11d80ef135134,
  0x4c88c32340881db1da1d812b12a135,
  0x4d0a151348861de1dd1dc14018f13e,
  0x4d8a2171e03f1d61ca1df131130178,
  0x4e0a342350751ce1bb1ba0e3107104,
  0xc89a010a0de1bd1bc1cf10912c108,
  0x3c0a40b2b0ae1bd1bc1e01940ed0ec,
  0x4e8a50d358f31d61bf1c21311300ee,
  0x4f0a6491a8711bd1bc1e1194197196,
  0x4f8a708360e41bf1cf1e00ef0e10e5,
  0x3e8a8212c81d1bd1bc1e01940ed12c,
  0x5007c52320dd1db1da1e212b12a129]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part2_ok : part2.all (test data) = true := by decide +kernel
def part3 : List Nat := List.map inflate [
  0x5087e46368881e51e41e314119a13f,
  0x510a9591e0cf1d61d51c213113010c,
  0x4a0b75b3284e20a2092081f41f31f2,
  0x4a0b85a3288620a2092081f91f812e,
  0x4c8b950340e020d20c20b1fc1fb1fa,
  0x4c8ba323408820d20c20b137201200,
  0x4a8bb5d3286721020f20e115114113,
  0x5007e52320dd21321221111f11e11d,
  0x3581a19258040bf09f09e21d21c218,
  0x3d0c01d2b83d1521510dc21e21c218,
  0x3581b18258120bf09f09e22021f21a,
  0x3d8c1282c0c21521510dc22222121a,
  0x5b0c25e130e90df14d14c225224223,
  0x5b8c35f148880df14d14c226224223,
  0x5c0c43f2e0260b50b40b3229228227,
  0x360c5012602d0bf09f09e22021f22a,
  0x368c605268160a50a00d721922822b,
  0x368c705268060a50a00d721b22d22c,
  0x370c833270380a50a00d722e22d22c,
  0x388c924280651521510dc21e23022f,
  0x3a0ca41108780dd14b14a219231228,
  0x5c8cb33320bc0a40a30a223323221c,
  0x3a8cc60298330dd14b14a21b235234,
  0x5d0cd643c0f81571560de238237236,
  0x5b8c3621488815014f14e23b23a239,
  0x5d8ce633c8861571560de23823723c,
  0x5d8ce633c88615515415323f23e23d,
  0x3e0c501260a20dd14b14a241240231,
  0x650de34410ac1bd1d01bc23724c216,
  0x658df28418c81bd1d01bc23824c216,
  0x660e069420c81bd1d01bc238237216,
  0x5c0e13f2e0261d31bb1ba224262223,
  0x668e22d130201d31bb1ba224245223,
  0xf0e3200b0de1d31bb1ba240245223,
  0x670e4374285f1d31bb1ba217245223,
  0x678e5562185f1d31bb1ba217224223,
  0x680e628430781bd1d01bc24c230263,
  0x5c8e733320bc1bd1d01bc238237264,
  0x688e822320d61bd1d01bc23824c230,
  0x690df351d8c51d31bb1ba217224245,
  0x698e9452383d1d31bb1ba265240245,
  0x6a0e733110961bd1d01bc23823724c,
  0x6a8ea47438841de1dd1dc248266251,
  0x5b0eb6a130e91de1dd1dc249266251,
  0x6b0ec62320111de1dd1dc268267251,
  0x6b8ed640c0361de1dd1dc249248251,
  0x6c0ee42168c01e51e41e3269255254,
  0x6c8ef214408e1e51e41e3257255254]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part3_ok : part3.all (test data) = true := by decide +kernel
def part4 : List Nat := List.map inflate [
  0x5d0f0643c0f81e51e41e3257269254,
  0x6d0f1291c03c1e51e41e326a269254,
  0x6d8e10c1d0321e51e41e3257269255,
  0x6e0f25e130091de1dd1dc24926626b,
  0x6e8f362218121de1dd1dc26826726b,
  0x6f0f46b448051e51e41e325726d26c,
  0x6f8f5640b8061e51e41e326a26d26c,
  0x700ee061608a1de1dd1dc249248266,
  0x80111764c0cd2d82d72d6234242223,
  0x680c128430782db2da2d922127425d,
  0x8091270348ca2dd2dc2d62a0234242,
  0x81113304c8a22de2ca2c923123022f,
  0x81913304d02d2ca2c92c22312a422f,
  0x82114773d85e2ca2c92c824823122f,
  0x259155f110112cb2c92c824823122f,
  0x82916071a8462cb2ca2c824823122f,
  0x83117784d8262cb2ca2c924823122f,
  0x838c979440312ca2c92c824923122f,
  0x84118364c0ff2cb2c92c824923122f,
  0x848d07a480442cb2ca2c824923122f,
  0x850d77b2c8f42cb2ca2c924923122f,
  0x85919084e0232ca2c92c824924822f,
  0x8611a89058b72cb2c92c824924822f,
  0x8691a084e81c2cb2ca2c824924822f,
  0x8710a440f89a2cb2ca2c924924822f,
  0x6e91b5f218122e12e02df2a72a62a5,
  0x6991c452383d2e32d62e225c277234,
  0x3711554270382d42d32c421e2412ad,
  0x8791d0b4f0452e52d92e4238250221,
  0x8811e694f8ae2d92e72e62b0250221,
  0x8891f021b8b22cb2e82d0248266251,
  0x8912011500d92cb2e82d0249266251,
  0x898ea28428fd2cb2e82d0249248251,
  0x8a10166508922d42d32d1241255254,
  0x8a9213a510db2d52d32d1241255254,
  0x8b12227518612d52d42d1241255254,
  0x8b923165202f2d52d42d3241255254,
  0x6892422320d62d42d32d121e255254,
  0x8c1251a4907f2d52d32d121e255254,
  0x8c92611428af2d52d42d121e255254,
  0x8d0e77c3d80e2d52d42d321e255254,
  0x8d9277d0782b2d22e92d1269255254,
  0x8e12815528a62d22e92d1257255254,
  0x8e9297e3980c2d42d32d121e241254,
  0x8f0d001530502d52d32d121e241254,
  0x8f92a294400d2d52d42d121e241254,
  0x9012422538222d52d42d321e241254,
  0x9092b0d540ce2d22e92d1257269254]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part4_ok : part4.all (test data) = true := by decide +kernel
def part5 : List Nat := List.map inflate [
  0x9111554270bc2d42d32d121e241255,
  0x9192c29548012d52d32d121e241255,
  0x6f12d64448052d52d42d121e241255,
  0x9211300550412d52d42d321e241255,
  0x9291f2b158e32d22e92d1257269255,
  0x6f92e640b8062ec2eb2ea2b72b62b5,
  0x9310e752d0632ca2c92c8249248231,
  0x9392f5c558fe2cb2c92c8249248231,
  0x941308a560532cb2ca2c8249248231,
  0x94931233c8de2cb2ca2c9249248231,
  0x389324a280652d42d32ed21e241240,
  0x951214e198902cb2e82d0249248266,
  0xa28c7155b89c32031f31e234242223,
  0xa3112705c01732031f31e229242223,
  0xa394a521d04332031f31e229234223,
  0xa414b805c88131b31f321225224223,
  0xa48ff745d09f31b31f321226224223,
  0xa294c155b86132031f31e2a422f227,
  0xa313b705c02f32031f31e22422f227,
  0xa514d2e5d85232031f31e229234242,
  0xa58cc03320b73243233222332412ad,
  0xa6137425e0be324323322250232221,
  0xa68f18f0f08c324323322238232221,
  0xa58f103320e7324323322238250221,
  0xa714e035e87731831731623f2f52f4,
  0xa794f8f0c8e731931731623f2f52f4,
  0xa814f035f08c31931831623f2f52f4,
  0xa8947435f8be31931831723f2f52f4,
  0xa91503d60081325324318238237236,
  0xa7151385e823318317316257253236,
  0xa7952690c8b7319317316257253236,
  0xa8152385f01c319318316257253236,
  0xa89464a5f89a319318317257253236,
  0xa9953906085231c31b31a2ff2fa239,
  0xaa154146104331d31b31a2ff2fa239,
  0xaa952306189c31d31c31a2ff2fa239,
  0xab148392781731d31c31b2ff2fa239,
  0xa48ff7d5d09f21020f20e23b23a239,
  0xa9937906089231c31b31a225252251,
  0xaa15537610db31d31b31a225252251,
  0xaa94f2f6186131d31c31a225252251,
  0xab149042782f31d31c31b225252251,
  0xab91b115d0d421020f20e248266251,
  0xa4156925c81e21020f20e249266251,
  0xac0d3060c0a721020f20e249248251,
  0xac9561e540c4213212211269255254,
  0xad157212d00b213212211257255254,
  0xa91583d6001e213212211257269254]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part5_ok : part5.all (test data) = true := by decide +kernel
def part6 : List Nat := List.map inflate [
  0xad959420b09532532431823823723c,
  0xae14a122d019213212211257269255,
  0xad959420b09521321221123f23e23d,
  0xae956565285a21020f20e249248266,
  0xaf1158f29023324323322233241237,
  0xaf15a8f29077324323322238250232,
  0x88164834f8ae0df14d14c348347346,
  0xba1656b6504e1521510dc34b34a349,
  0xba966662e0e00dd14b14a34e34d34c,
  0xbb167362d0af0dd14b14a34e34f34c,
  0xbb168362d0af1521510dc352351350,
  0xbb96956658ca1571560de355354353,
  0xbc16a940e0fe1521510dc34b34a356,
  0xbc16b940e0fe0dd14b14a359358357,
  0xbe96e6b6784e1c11be1e1362361360,
  0xba96f032e0e01cd1c01bf365364363,
  0xbf17016680401e51e41e334a357353,
  0xbf971522e1011e51e41e335234f35b,
  0xbb97256658ca1e51e41e335c34f35b,
  0xc0170464407d1e51e41e335c35235b,
  0xc097343250f71de1dd1dc35835635d,
  0x881747b4f8ae1de1dd1dc35e35635d,
  0xc11756b6887b1de1dd1dc35e35835d,
  0xc197016690a81e51e41e334a35735a,
  0xc217692698ee1de1dd1dc35f34e351,
  0xc2976926a0f01de1dd1dc34834e351,
  0xc31774c1e8f91e51e41e335c35234f,
  0xc397864268ed1de1dd1dc35e358356,
  0xd018c326f82d2ce2d62e235c34f386,
  0xbe9726b6784e2c72c22c6389388387,
  0xba969032e0e02c52c42c338c38b38a,
  0xd098d49700952db2d92cd34b34a349,
  0xd118e0c6c89f2cf2d62e234e34d34c,
  0xd198f3e510812cf2d62e234e34f34c,
  0xd21901d3c0122ce2d62e235c34f34c,
  0xd299103628472d32d92ed35735a353,
  0xd3192640a8f72d32ce2ed34a35a353,
  0xd39057a708302d32d92ed34a35a353,
  0xd419306608662d32d92ed34a357353,
  0xd49941e710a82d42d32d136237c384,
  0xd49941e718402d52d32d136237c384,
  0xbf19516680402ec2eb2ea38e36c38d,
  0x809960a348ca3b03af3ae39139038f,
  0x819973e4d02d2cf2c72c8395369364,
  0xd519826720f02cb2ca2c8385369364,
  0xd519826728ee2cb2ca2c9385369364,
  0xd599930538382db2d92cc39635635d,
  0xd619a13110062db2d92cc34b35635d]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part6_ok : part6.all (test data) = true := by decide +kernel
def part7 : List Nat := List.map inflate [
  0xd699b9d730302cb2c92c836d35835d,
  0xd719c4b738f72cb2c92c836f35835d,
  0xd799d43740992cb2c92c836e35835d,
  0xd819e25718d32cb2c92c837035835d,
  0xd898197440c72cb2c92c836e36d35d,
  0xd9193937486f2cb2c92c837036f35d,
  0xd999e357504d2d32d92ed34a35735a,
  0xda19f1d500912de2ca2d635f34e351,
  0xda9a09c430d02de2ca2d634834e351,
  0xdb18732268932de2ca2d634835f351,
  0xdb96801758812db2d92cd34b34a356,
  0xdc1a12c5e0652d52d42d1352372371,
  0xdc9a23d170eb2d52d42d135c372371,
  0x81197304c8a22d52d42d3397372371,
  0xdd1a3262e07e2d52d42d135c352371,
  0xdd9103c7603d2d52d42d1352379378,
  0xde1a426768f62d52d42d135c379378,
  0xde9a426770692d52d42d135c352378,
  0xdf1a254268382d52c32cd39836237c,
  0x881a5694f8ae3b33b23b139b39a399,
  0xdf9a673318582d52d42d135c352372,
  0xc199516690a82ec2eb2ea38e36c39f,
  0xc21838e698ee2e12e02df3a13a0366,
  0xc29838e6a0f02e12e02df3a23a0366,
  0xe01a7a8778f92d52d42d135c352379,
  0xe09a8332c8f92de2ca2cc34835f34e,
  0xe11a99f230582de2ca2d634835f34e,
  0xe198c54780a22cb2c92c836e36d358,
  0xe21194e030782cb2c92c837036f358,
  0x389aa4a280652ca2c92c83a336e36d,
  0xa49cd1d5d09f44444f44e35f3c4346,
  0xa49ce1d5d09f4514504423c93c83c7,
  0x1001cf4955095453452446389388387,
  0x1001d04955095448455454362361360,
  0x1009cd502c89544944f4563d23d13d0,
  0xd11cf296c89f457452443365364363,
  0x1009ce502c89545845044735535a3d5,
  0xd11d0296c89f44545545938c38b38a,
  0xd19d13e5108145c45b45a352351350,
  0xd21d21d3c01244445b45a35f351350,
  0x1011b37f8582345d44b44a369364368,
  0x1019a1480d0b745d44b44a34e364368,
  0x1021a17f6501c45d44b44a34e369368,
  0x1029d31e2182f45e44c44a35735a353,
  0x1031d4427906145e44c44a34a35a353,
  0x1039d59c658db45e44c44a34a357353,
  0x1041d64c0f08145c46045f35237c384,
  0x1049ba632e00644846045f36237c384]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part7_ok : part7.all (test data) = true := by decide +kernel
def part8 : List Nat := List.map inflate [
  0x1011d7a1858234634624613663e03df,
  0x101968360d0b74634624613e43e03df,
  0x102168a16501c4634624613e43663df,
  0x1029d81e2182f46646546436c39f38d,
  0x1031d9427906146646546438e39f38d,
  0x1039da9c658db46646546438e36c38d,
  0x1051ad277a09a45d44b44a34e369364,
  0x1059db2952012463467443385369364,
  0x1061dc1d2e8bf44444344235f34e364,
  0x1069c8915006e44544344235f34e364,
  0x1071bca88606e44544444235f34e364,
  0x1079dd29058bf44544444335f34e364,
  0x1081de068689245e44c44a34a35735a,
  0xd61df131100646646844735935735a,
  0x1089e0265c89844844744636234a35a,
  0x1091e14c6685144944744636234a35a,
  0x1099e2018705144944844636234a35a,
  0x10a1e3186109844944844736234a35a,
  0x10a9a99f5309a44d44b46135f34e351,
  0x10b1e48a2201c44d44b46134834e351,
  0x10b9e58a2382344d44b46134835f351,
  0xdb9670175881466468469359358357,
  0x10518e2f7a09a4634624613e43663e0,
  0x10c1e6038789d44c44b44a397372371,
  0x10c9e7191c05544d44b44a397372371,
  0x10d1e7198807244d44c44a397372371,
  0x10d99a2d4c02544d44c44b397372371,
  0x10e1e8108890244c44b44a36d372371,
  0x10e9e97e8904944d44b44a36d372371,
  0x10f1ea228987c44d44c44a36d372371,
  0x10f9eb00358aa44d44c44b36d372371,
  0x1101ecab320e844c44b44a36e372371,
  0x1109edac8a0f144d44b44a36e372371,
  0x1111ee10730d244d44c44a36e372371,
  0x1119efa72406b44d44c44b36e372371,
  0x1121ac492d0a544c44b44a3a3372371,
  0x11296f65368d744d44b44a3a3372371,
  0x1131f01d008d844d44c44a3a3372371,
  0x1139f1ad8a8b544d44c44b3a3372371,
  0x1141b2188b0d144c44b44a36d397371,
  0x1149f21d2d89744d44b44a36d397371,
  0x1151eb00178f544d44c44a36d397371,
  0x1159f3200f10044d44c44b36d397371,
  0x1161f488440fb44c44b44a36e397371,
  0x1169f5c9068f244d44b44a36e397371,
  0x1171f6541a01344d44c44a36e397371,
  0x1179f7ae110a444d44c44b36e397371,
  0x11817c257a01544c44b44a3a3397371]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part8_ok : part8.all (test data) = true := by decide +kernel
def part9 : List Nat := List.map inflate [
  0x1189f8313c85c44d44b44a3a3397371,
  0x1191f90b5588544d44c44a3a3397371,
  0x1199facf8b8fc44d44c44b3a3397371,
  0x11a1fb421b0aa44c44b44a36e36d371,
  0x11a9fc9d8c04944d44b44a36e36d371,
  0x11b1fd644c87c44d44c44a36e36d371,
  0x11b9feb06310244d44c44b36e36d371,
  0x11c1ffa46590044c44b44a3a336d371,
  0x11ca00294109744d44b44a3a336d371,
  0x11d1fb428c8f544d44c44a3a336d371,
  0x11da01268d0d144d44c44b3a336d371,
  0x11e202935704a44c44b44a3a336e371,
  0x11ea03b08d83a44d44b44a3a336e371,
  0x11f204005f01844d44c44a3a336e371,
  0x11f9916b8e07344d44c44b3a336e371,
  0x1202051e8e88b46c46b46a375374373,
  0x1209a4584209b46c46b46a376374373,
  0x1211ef648f08d46c46b46a376375373,
  0x1219ef642a83446e46d46a37736f373,
  0x1221fe93550a046e46d46a37036f373,
  0x122a065d8f89b46e46d46a370377373,
  0x1231f2316486247147046f3983f03a5,
  0x123a07220208d47147046f3f43f03a5,
  0x1242080b3408b47147046f3f43983a5,
  0x124a09399003d47447347237a379378,
  0x1251d9938d0b347447347237b379378,
  0x125a0ab22c8d547447347237b37a378,
  0x12620b5490881463467469385358369,
  0x126a0c173389244d44c46436234a37c,
  0x12716f191d8db44d44c46437d34a37c,
  0x127a0d0b4382f44d44c46437d36237c,
  0x12816fb30d07647447647538138037f,
  0x1289f10a1705647447647537b38037f,
  0x12920e861601447447647537b38137f,
  0x1299c2b8088d54794784773fb3953fa,
  0x12a20f842a0144794784773aa3953fa,
  0x12a97240320564794784773aa3fb3fa,
  0x12b210138a04c47b47a4774003ff3fa,
  0x12ba11b60a8d547b47a4774033ff3fa,
  0x12c1f0313b8b347b47a4774034003fa,
  0x12ca12339107344c44b44a36d397372,
  0x12d213109183a44d44b44a36d397372,
  0x12da14429201844d44c44a36d397372,
  0x12e215310c04a44d44c44b36d397372,
  0x12ea167b9283544c44b44a36e397372,
  0x12f1ba353c8c944d44b44a36e397372,
  0x12f992069301a44d44c44a36e397372,
  0x1301fea39388f44d44c44b36e397372]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part9_ok : part9.all (test data) = true := by decide +kernel
def part10 : List Nat := List.map inflate [
  0x1309d929940e644c44b44a3a3397372,
  0x131217633682e44d44b44a3a3397372,
  0x131a18419483744d44c44a3a3397372,
  0x132219b74c05944d44c44b3a3397372,
  0x132a07b89506b44c44b44a36e36d372,
  0x13321a96958f144d44b44a36e36d372,
  0x133965b0580d244d44c44a36e36d372,
  0x134168752d0e844d44c44b36e36d372,
  0x134976b90d0a444c44b44a3a336d372,
  0x13521bc5258f244d44b44a3a336d372,
  0x135a1c3e0881344d44c44a3a336d372,
  0x13621d774c0fb44d44c44b3a336d372,
  0x1369e8372308f44c44b44a3a336e372,
  0x1371df3c358c944d44b44a3a336e372,
  0x137a1e179601a44d44c44a3a336e372,
  0x13821fad9683544d44c44b3a336e372,
  0x108220068689246646546438e36c39f,
  0x10aa21725309a45d47c45a3a13a0366,
  0x10b1ecba2201c45d47c45a3a23a0366,
  0x10ba22ba2382345d47c45a3a23a1366,
  0x126a23173389245e47d45f40640536c,
  0x12716d191d8db45e47d45f40840536c,
  0x127a240b4382f45e47d45f40840636c,
  0x138a25639504c47447347237b37a379,
  0x1392263f1a87847147f47e40b40a409,
  0x1399e8310b0a047147f47e3f440a409,
  0x13a2272a9709b47147f47e3f440b409,
  0x13aa07229783447147f47e3f440b40a,
  0x13b1e4bb1c8b744d44b46134835f34e,
  0x13ba28002986144d44c46437d36234a,
  0x13c1d5851c8764794784773aa3fb395,
  0x13ca290e9809b47147046f3f43983f0,
  0x13d22aa7988d547447647537b381380,
  0x13da00938586246c46b46a376375374,
  0x13e1727b990b544c44b44a36e36d397,
  0x13e9d5bc638d744d44b44a36e36d397,
  0x13f1d929998d844d44c44a36e36d397,
  0x13fa2b505d0a544d44c44b36e36d397,
  0x14022cd09a0fc44c44b44a3a336d397,
  0x140a2d933585c44d44b44a3a336d397,
  0x14122e1e0e08544d44c44a3a336d397,
  0x141a2f399a81544d44c44b3a336d397,
  0x142230232d05944c44b44a3a336e397,
  0x142a31136382e44d44b44a3a336e397,
  0x143232329b03744d44c44a3a336e397,
  0x1439f01d9b8e644d44c44b3a336e397,
  0x13b1ecbe1c8b745d47c45a3a23a13a0,
  0x144233a21802544c44b44a3a336e36d]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part10_ok : part10.all (test data) = true := by decide +kernel
def part11 : List Nat := List.map inflate [
  0x144a349c9785544d44b44a3a336e36d,
  0x1452349c9487244d44c44a3a336e36d,
  0x145a35539c09d44d44c44b3a336e36d,
  0x1462365c8e87846e46d46a37037736f,
  0x13b9f0002986145e47d45f408406405,
  0x146a37259c83d47b47a4774034003ff,
  0x1a227250b30584ba31b32a34d4a4346,
  0x1a225d50b309b4ba31b32a3883633c7,
  0x12b981b70a8d54bd4bc4bb4a638f4a4,
  0x12b966b70a8304bd4bc4bb34e364363,
  0xd38b772708d53283184be3d236138a,
  0xd38b87a708303283184be3554ab349,
  0xa2a181a5b89c4b94b832139038f34c,
  0xa31960a5c0174b94b83214a638f34c,
  0xa2a471a5b8614b94b8321369364368,
  0xa32730a5c02f4b94b832134e364368,
  0xa3a6c461d0db4b94b832134e369368,
  0x1a2a7494900584c14c04bf36234a361,
  0x1a2a75939009b4c14c04bf39a4af4ab,
  0xa52761f5d8924b94b832134e369364,
  0x1a31b6426509a3254b74b636234a37c,
  0x1a39838f7a01c3254b74b637d34a37c,
  0x1a418303210b73254b74b637d36237c,
  0x1a417d03210e73254b74b634b39a399,
  0x1a49a28f448233254b74b637d36234a,
  0x1a49a38f448773254b74b634b39a4af,
  0xd4a8018710ee33e33d33c35c34f34c,
  0xd4a8018718f033f33d33c35c34f34c,
  0x1b19b6c94305f33e33d4ea34e36634c,
  0x1b223e1d150c533e33d4ea36736634c,
  0x1b2987654302033e33d4ea36734e34c,
  0x1b31afd24402633e33d4ea37b34e34c,
  0xd32176b0a8f94f133c4f03524d54d4,
  0xd322d640a8f74e64f34f23524d54d8,
  0xd4a811e710a84e74e634235c4d336b,
  0xd4a811e718404e84e634235c4d336b,
  0x1b3a6c562a8c84e734234134a36c36b,
  0x1b42828c440ac4e734234134b36c36b,
  0x1b4a4b30440964e734234134b34a36b,
  0x1b524c7a130bc4e73423413f434a36b,
  0xd52830b7204034334234034b35635d,
  0xd52830b728a834334234134b35635d,
  0xd528426720f033d4eb4e93674cb35d,
  0xd528426728ee33d4eb4ea3674cb35d,
  0x1b59d325538873434eb4ec36d35835d,
  0x1b61916b180cc3434eb4ec36e35835d,
  0x1b69b6421806d3434eb4ec36e36d35d,
  0x1b72521f0c0254ef4e633c352372371]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part11_ok : part11.all (test data) = true := by decide +kernel
def part12 : List Nat := List.map inflate [
  0x1b7a85005d06d4ef4e633c35c372371,
  0x1b820d39078874ef4e633c35c352371,
  0x1b8a4b30140bc4e734234134b34a373,
  0x1b9286d34282633e33d4ea36734e3fa,
  0x1b9a12330d0cc4ef4e633c35c352372,
  0x1ba285c50c05f33e33d4ea36734e366,
  0x1baa3e89978c84e734234134b34a36c,
  0x1bb1f822150f74f53434f44dc4db358,
  0xe0a31332c8f94f74eb4f64df4db358,
  0x1bba66a0570253434eb4ec36e36d358,
  0x5ba8253148e05385375363c93c83c7,
  0x1cda687a4803853b53a53935c4d349e,
  0x1ce221aa4c09f53e53d53c36734e4a4,
  0x1ce9f1332c04e54154053f3d23d13d0,
  0xd4a8c18710ee53052f52e35f351350,
  0xd4a8c18718f053152f52e35f351350,
  0x1cf28d412d09353d52e542369364368,
  0xd31846b0a8f953b52e54234e364368,
  0x1cf9ad274485853d52e54234e364368,
  0x1d028e195c0d053d52e54234e369368,
  0x100a6b502c89554353a53934a4ab36b,
  0x1041ec4c0f08154353a53934a4d336b,
  0x104a33632e00653b53a53935c4d336b,
  0x1d0a8fc3b70f05465455443e43663df,
  0x1d1290292a09153d52e54234e369364,
  0x1d1a3b418a82d53e53d54749f4cb35d,
  0x105a91295201253e53d5473674cb35d,
  0x1d2292181107e53453353236d35835d,
  0x1d2a93114e05853453353236e35835d,
  0x1d329491050f953453353240035835d,
  0x1d3a2918a386953453353240335835d,
  0x1d424f08218eb53453353236e36d35d,
  0x1d4a2918b78f653453353240340035d,
  0x1d524f3e1803854353853237435735a,
  0xd52950b7204053553453235935735a,
  0xd52950b728a853553453335935735a,
  0x1d5a960f128ae54a549548518517516,
  0x1d617b40220ca54d54c54b51e51d51c,
  0x1d6a3a54af82d53153f53c38135f351,
  0x1d728fc38d0ee5465455443e43663e0,
  0x1d7a3b3e7c8a253153052f352372371,
  0x1d82973a480c753153052f35c372371,
  0x1d8a611b7586553153052e397372371,
  0x1d92987e5303053153052f35c352371,
  0x126299549088153e53d53c36734e4cb,
  0x1d9a9a3c0604d54e53553a36234a37c,
  0x1da23c171906654e53553a37d34a37c,
  0x1daa12531904754e53553a37d36237c]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part12_ok : part12.all (test data) = true := by decide +kernel
def part13 : List Nat := List.map inflate [
  0x1db29b1ab809953153052f35c352372,
  0x1dba9c953b8a855155054f40640536c,
  0x1dc29c95af84055155054f40840536c,
  0x1dca9d3bb887853153052f35240a409,
  0x1dd23c31b906f53153052f35c40a409,
  0x1dda9a39b98d353153052f35c352409,
  0x1de29e15048f753153052f35c35240a,
  0x1de9e4449d06553453353236e36d358,
  0x1df29f35ba03d534533532403400358,
  0x1bb21e22150f754e53554737d36234a,
  0x1dfaa0301383054e53553a37d36234a,
  0x1e023a7aba8a25355335323a336e36d,
  0x1dfaa72f138d55845835823c83d5387,
  0x1dfaa830138305845835824ab349360,
  0x1cfaa9494485858758658536534d4a4,
  0x1cfa5b494489b58758658538c3c43d0,
  0x122aaa288f85858a58958834a35a3d5,
  0x122aab318f89b58a589588567516349,
  0x1f5a8f53170b758158b57f35735a353,
  0x1f624f1cb302358158b57f34a35a353,
  0x1f6a8f1c9a81c58158b57f34a357353,
  0x1f5aac53170e758158b57f51751636b,
  0x1f62921cb307758158b57f56751636b,
  0x1f729723580d558e58d58c51d56934d,
  0x1f72a3235803058e58d58c35f34e3c4,
  0x1f7a85009d09a58158b57f34a35735a,
  0x1f823243bf09c58058f57e36751d51c,
  0x1f8aada0bf89258058f57e35f34e351,
  0x1f923ed1600db58058f57e34834e351,
  0x1f825a43bf06158058f57e34835f351,
  0x1f997b404401758058f57e36751d569,
  0x1f996c404402f58058f57e34835f34e,
  0x5b9d553148e05b45b35b235f3c4346,
  0x1cea71332c04e5b75b65b535535a3d5,
  0x1d09f7dab70f05ba5b95b834e369368,
  0x2092b022570ed5ba5b95b83524d33a4,
  0x209ab1adc10ae5ba5b95b835c4d33a4,
  0x20a2b2337c87b5ba5b95b835c3523a4,
  0x1d71f7da8d0ee5ba5b95b834e369364,
  0x20aab301118f95bd5bc5bb3584cb35d,
  0x1d61f189220ca5bd5bc5bb3ab4cb35d,
  0x20b2b4d14287d5bd5bc5bb3ab35835d,
  0x20ba6adb321015bd5bc5bb3ab3584cb,
  0x20c2b51a828f75ba5b95b835c3524d3,
  0x1dbab4953b8a85bd5bc5bb36234a37c,
  0x1dc2b495af8405bd5bc5bb37d34a37c,
  0x1d628289220ca5d25d15d037d3a6360,
  0x2162a3dd320e05d55d45d336734e4a4]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part13_ok : part13.all (test data) = true := by decide +kernel
def part14 : List Nat := List.map inflate [
  0x209a5cdec10ae5d85d75d63653a9368,
  0x216abb28540fe5d55d45d335237c384,
  0x1ce9ee332c04e5db5da5d934a4ab36b,
  0x216abc28540fe5db5da5d934a4d336b,
  0x2171ecbe210af5db5da5d9385358369,
  0x2171d6be210af5d55d45d336734e4cb,
  0x219909290d84f60a6096085de5dd5dc,
  0x21a2bedf0f89520a2092085e45e35e2,
  0x21a2bf6a0f87060b31f3215e75e65e5,
  0x21aac0002e89f20d20c20b5eb5ea5e9,
  0x21aac1012e8e232532460c5ee5ed5ec,
  0x21b2c23d4f04b3193183175f25f15f0,
  0x21b948390986831c31b31a5f55f45f3,
  0x21c14904b080f31d31c31a5f85f75f6,
  0x21c99c437a07021020f20e5f85f95f6,
  0x21d12324130b460f60e60d5fc5fb5fa,
  0x21d9233d4f00a319317316602601600,
  0x21e2c30d1c8e2213212211602603600,
  0x21f9c479438fe21020f20e612611610,
  0x2201cab54390321020f20e613611610,
  0x21fa2c79438f821020f20e616615614,
  0x220ac56b330e9213212211619618617,
  0x220ac699330af21321221161c61b61a,
  0x221143947081d21321221161c61b61d,
  0x221ac7171c81f4f14f34ed62061f61e,
  0x2201f6a54390333d4ea634612622621,
  0x21fac8d2438fe33d4ea634613622621,
  0x2222c9280881d63534234161c625624,
  0x222aca21c30af635342341613625624,
  0x22321c805c10333e33d636628627610,
  0x2212cb947081d6374e734262b62a61a,
  0x223accd35c0fe33e33d63662862761d,
  0x220acd99330af6374e734262b62a61d,
  0x2242ce064801f4ee4f64f462f62e62d,
  0x2239c0785c0fe591590640612611610,
  0x2239fa785c0f859159064063b63a639,
  0x222ad133c30e964159559463e63d63c,
  0x222ad221c30af64159559461c61b61a,
  0x2222d3280881d64159559461361b61a,
  0x2231c7a95c10359159064061261161d,
  0x22fae4708583d53e53d68a652651650,
  0x2302e51e4284568c68b53a656655654,
  0x1d8ae61b7586554e53553364f64e659,
  0x230ae73b9a09055452f68d65a643642,
  0x2312e12c1e89a53052f52e64a643642,
  0x231ae83d5101c53152f52e64a643642,
  0x23229d3d3182353153052e64a643642,
  0x232ae8562e8b753153052f64a643642]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part14_ok : part14.all (test data) = true := by decide +kernel
def part15 : List Nat := List.map inflate [
  0x2332e9b7550de53052f52e64b643642,
  0x233aea7fc705353152f52e64b643642,
  0x2342daab2686353153052e64b643642,
  0x234aeb3fb08fe53153052f64b643642,
  0x2352ec94438fd55452f68d64d643642,
  0x235aed73540d955452f68d64d65a642,
  0x2362eead678f453052f52e64b64a642,
  0x236aef304384453152f52e64b64a642,
  0x2372f0782103153153052e64b64a642,
  0x237af1be6c8ff53153052f64b64a642,
  0x2382f2c72d8e368e53455565c64464c,
  0x238af34b058a668e53455564564464c,
  0x2392f4d6500ce68e53455564565c64c,
  0x1d52f53e1803853553353764f65e64e,
  0x3baf6222a80553453353264464f64e,
  0x239af7422c84153553353264464f64e,
  0x23a2f81d0880153553453264464f64e,
  0x23aaf53e4d8bc53553453364464f64e,
  0x23b2f91d4800d53453353264564f64e,
  0x23bafa644282253553353264564f64e,
  0x23c2ef4c5785053553453264564f64e,
  0x23cafb9dc080c53553453364564f64e,
  0x23d2fc9fc786153453353264564464e,
  0x23dafd953c02f53553353264564464e,
  0x23e2e7974e8db53553453264564464e,
  0x23eafeddc809253553453364564464e,
  0x1d5aff0f128ae69068f53a65f656655,
  0x23f300e1430cd53d692691663662652,
  0x1d630145220ca53d694693666662652,
  0x1d6af77ac882d53054052e64b64a669,
  0x23fb02943687869553a53966b66a656,
  0x2402f2cb368b255452f68d64d65a643,
  0x240b03792702653052f52e64b64a643,
  0x2413048c2784653152f52e64b64a643,
  0x241b05882385e53153052e64b64a643,
  0x2422f5e21701153153052f64b64a643,
  0x242b06220280655155054f66f66e66d,
  0x243307e243812546545544672671670,
  0x243b0873440af53453353264564464f,
  0x244309c14780e53553353264564464f,
  0x244b0a43c907f53553453264564464f,
  0x2452fa640d0d653553453364564464f,
  0x1e02f77aba8a253052e54264b67364a,
  0x245b0bb41802b68e53455564565c644,
  0x1f5b2553170b76ce6cd6cc65e64e648,
  0x1f62f51cb30236ce6cd6cc6ab64e648,
  0x1f5b2653170e76ce6cd6cc656655654,
  0x1f63271cb30776ce6cd6cc6ac655654]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part15_ok : part15.all (test data) = true := by decide +kernel
def part16 : List Nat := List.map inflate [
  0x1f6b261c9a88c6ce6cd6cc6ac656654,
  0x252b28083c88158b5826cc6a46ab654,
  0x25332900c989558b5826cc6ad6ab654,
  0x253b2aa58d8816cf58758f6636ae69a,
  0x25432b72ca0616c86c76c664d67b69a,
  0x254b1f9e1682f5876c76c664d67b69a,
  0x25532ca35f0db5876c86c664d67b69a,
  0x255b0de76a0925876c86c764d67b69a,
  0x25432d7aca09c6c86c76c66a069f69e,
  0x254b1d25168175876c76c66a069f69e,
  0x25532ee65f0435876c86c66a069f69e,
  0x255b2fe76a0525876c86c76a069f69e,
  0x256330894a85a59159064065a643642,
  0x256b31172e0a759159064064d643642,
  0x253b30da8d81e59159064064d65a642,
  0x25731c1b8289a6ca6c95826a467a64c,
  0x257b2d596101c6cb6c95826a467a64c,
  0x25833259ca8236cb6ca5826a467a64c,
  0x258b2d0f108b76cb6ca6c96a467a64c,
  0x259333b14381964159559465c64464c,
  0x259b34992d80b64159559464564464c,
  0x252b35083c81e64159559464565c64c,
  0x25731a1a828be6ca6c95826a76a66a5,
  0x257b2b536108c6cb6c95826a76a66a5,
  0x25833653ca8776cb6ca5826a76a66a5,
  0x258b2b1c108e76cb6ca6c96a76a66a5,
  0x25332900c98956415955946856816a5,
  0x1f7b0d009d0be6ce6cd6cc6ac656655,
  0x1f8b37dcbf8526cf6d16d06626b0652,
  0x1f9333db600436cf6d16d06636b0652,
  0x1f83384bbf09c6cf6d16d0663662652,
  0x1f83394bbf0616cf6d16d064764a669,
  0x25a307734d8d459159064064d65a643,
  0x25ab3a9b4d89f6cf58758f6636ae6b3,
  0x25ab3ab44d89f5915906406a0680684,
  0x1f9b0145440176cf6d16d06636626b0,
  0x1f9b17454402f6cf6d16d064764a6ae,
  0x25b3300bc30c464159559464565c644,
  0x263b4f3c658c570370270e6ae67c6ec,
  0x264350a34405f70370270e66367c6ec,
  0x264b51894385f70370270e6636ae6ec,
  0x22fb52708583d70370270e67c659646,
  0x2653096b078bc70f7017006ab6ee654,
  0x265b533e2e09670f7017006ab676654,
  0x26634f94980c870f7017006f0676654,
  0x245354640d0d670f701700673676654,
  0x266b550fcb8c870f7017006f06ab654,
  0x2673565c3202670370270e6636ae6f1]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part16_ok : part16.all (test data) = true := by decide +kernel
def part17 : List Nat := List.map inflate [
  0x233357a4550de70370270e66367c659,
  0x267b58172a08a5ba5b95b865a643642,
  0x268359226c8365ba5b95b864d643642,
  0x268b5a5b140e95ba5b95b864d65a642,
  0x26935b4d140095ba5b95b86f265a642,
  0x269b56aa730325bd5bc5bb65c64464c,
  0x26a341994288e5bd5bc5bb64564464c,
  0x26ab5c22520f85bd5bc5bb64565c64c,
  0x26b30c33230055bd5bc5bb68968864c,
  0x26bb5da22d02070370270e6636ae67c,
  0x26c30273368ac70f7017006f06ab676,
  0x23fb5e943687870f701700649673676,
  0x26caece8218845ba5b95b864d65a643,
  0x26d3261dcc03c5bd5bc5bb64565c6f3,
  0x242b5f22028065bd5bc5bb6896886f3,
  0x242353e9170115ba5b95b864d687686,
  0x243360e9438125ba5b95b86f2687686,
  0x26db5800520c05bd5bc5bb64565c644,
  0x2783388b2d0067407397387217206f4,
  0x278b25347a8335d55d45d37236526f4,
  0x2783698b2d0167407397386bd6bb6d8,
  0x27936a32058785d55d45d364b6bb6d8,
  0x1736b6b078387407397387217206e1,
  0x26536c6b078bc74173d73c6ac6b6648,
  0x26ab6d22520f85d25d15d06a46ab654,
  0xbeb6e13678865d25d15d06ad6ab654,
  0x279b6f260601273b73a7426f9726725,
  0x223704c1902d73b73a7426e0726725,
  0x279b719c0600473b73a7426d96b66b5,
  0x2673135c3202673f73e7436476b06bb,
  0x27a372299703d5db5da5d96d964f6b6,
  0x268b734d140e95d85d75d66636ae69a,
  0x1e03704cba8a25d55d45d364b64e659,
  0xbeb6e13678867467457446856816a5,
  0x27ab0294650c25db5da5d96f972c656,
  0x27b340e24d8885d85d75d66636ae6b3,
  0x27b340e94d8887497487476a0680684,
  0x27baf061cd0655db5da5d967364a64f,
  0x28037a820a0956d6781780752751750,
  0x280afd61140b4784783782757756755,
  0x28131d25ce8685876c86c775d75c75b,
  0x281b7b424a89f7867856d276075f75e,
  0x28037c5b0a0706cf58f787765764763,
  0x281b7d4c4a8e278858b6cc769768767,
  0x2822fd084c00a6cb6ca6c976d76c76b,
  0x282b7ed6638e264159559476e76c76b,
  0x28337f084284b6ca6c958277177076f,
  0x283add1d8c84f78b78a789774773772]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part17_ok : part17.all (test data) = true := by decide +kernel
def part18 : List Nat := List.map inflate [
  0x28431f9e3300f6c86c76c677a779778,
  0x284a9e1a2807059159064077a77977b,
  0x2862a8d4548866d678178078e78d78c,
  0x2862a76a5484e6d678178079179078f,
  0x286aa541b08887867856d2794793792,
  0x286aa649b08e07867856d2797796795,
  0x287381db6c8dd64159559479a799798,
  0x287b822a1186759159064079d79c79b,
  0x28a38729028118088078067a67a57a4,
  0x28ab8842cf0bb80b80a8097ac7ab7aa,
  0x28b3898fcf80580b80d80c7b27b17b0,
  0x28bb8a9cc387980f80e8067b77b67b5,
  0x28c38b3d7f0e48118105b47a27bb7ba,
  0x28cb8c997a01d8107017007bf7be79e,
  0x28d38d4c288de8117017007c17c079e,
  0x28db8e41141058117017007c27c079e,
  0x28e38f00d00b98117017007c27c179e,
  0x28eb9026d08fa70f7017007c27c179e,
  0x28f39106cd83f81380f8127b67c47c3,
  0x28fb9238cd8cf70a7098127c77c47c3,
  0x290393d62c0f370a5b48127a37c47c3,
  0x290b9400aa8757037028147ca7c97c8,
  0x2913958f0e0ea70370281479f7c97c8,
  0x291b8dcbd103e70370270e79f7c97c8,
  0x29239661170ef70370281479f7ca7c8,
  0x292b971ed18ae8107017007cc7bf7be,
  0x29339850308715b77017007ce7cd7be,
  0x286399c2548867098158127cf7c77c4,
  0x286b8641b088881781670c7d37d27d1,
  0x293b9adb430dd81670570c7d67d27d1,
  0x294381d1638885bd5bc5bb7d97d87d7,
  0x294b4d5dd20488178098187da7d37ac,
  0x2953846b548ca7037028197de7dd7dc,
  0x295b9b500c8d670370281479f7ca7c9,
  0x29639c532d0b68117017007c27c17c0,
  0x296b9db70403b7037025b27e17de7e0,
  0x29739e55358c18175b570b7da7d37a2,
  0x297b9fb03c10370370281979f7de7dd,
  0x2983a0a48606c5b58148197a37e37e2,
  0x287ba10e118677097068157cf7e47c7,
  0x298ba24ed20a381770c70b7da7d37d2,
  0x2993a3ea228865ba5b95b87e77e67e5,
  0x28a3b9290281184e84d84c7b77b57e8,
  0x2783a48b2d00685185084f7b77b57e8,
  0x28a3ba0b0280384e84d84c82e82d82c,
  0x2783bb8b2d01685185084f82e82d82c,
  0x173bc6b0783885185084f7b77b582f,
  0x28b3bd8fcf8058548538527f07ab7aa]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part18_ok : part18.all (test data) = true := by decide +kernel
def part19 : List Nat := List.map inflate [
  0x279bbe26060128578568557f07ab7aa,
  0x223bf4c1902d8578568558367ab7aa,
  0x28b3c069cf81b854853852839838837,
  0x279bc19c06004857856855839838837,
  0x28cbc2997a01d85873d73c7c07bb7ba,
  0x2a0bc36b1b8d673e73d73c7c07bb7ba,
  0x2a13c4412d09673e73d73c7e37bb7ba,
  0x2a1bc573448c873e73d73c7a37bb7ba,
  0x1e03bf4cba8a25db5da5d97a37bb7ba,
  0x28d3c64c288de85973d73c7cc7bf7ba,
  0x27a3c70b9702173b73a84b7cc7bf7ba,
  0x2a23c8689d0c573f73e73d7e27a27ba,
  0x2a2bc9940d05f73f73e73d7e37a27ba,
  0x2a33ca730782073f73e73d7e37e27ba,
  0x2a3bc81e398c873e73d73c7a37e37ba,
  0x292bcb1dd183385873d73c7ca7c97c8,
  0x2a43cc731808273e73d73c7ca7c97c8,
  0x292bcd1ed18ae85873d73c7c17c07bb,
  0x2a43ce731807873e73d73c7c17c07bb,
  0x2a4bcf94180ac73e73d73c7a37e37bb,
  0x2a53c4d1148115d25d15d080283c7fe,
  0x2a5b81d1638045d25d15d07d67d27d1,
  0x2a639ad14101274674574479a799798,
  0x2a53c4d11481174674574483d799798,
  0x27abb794650c273b73a84b7cc7bf83e,
  0x2a6bd09f0c88284a7397387e37dd7dc,
  0x295bd1500c8d673f73e85a7e37dd7dc,
  0x2a73d2007903384a7397388407dd7dc,
  0x2953b26b548ca73f73e85b7e27ca7c9,
  0x2a7bd30ab303d73f73e73d7e27ca7c9,
  0x2953b399548c273f73e85b7c27c17c0,
  0x2a7bd40ab302173f73e73d7c27c17c0,
  0x2a83d5b74f05f73f73e73d7e37e27a2,
  0x27bbd661cd0655d55d45d37e37e27a2,
  0x297bd7b03c10373f73e85b7e37e27ca,
  0x2333bca2600de73f73e73d7e37e27ca,
  0x2a8bd81b500165d85d75d67cf7e47c7,
  0x2a8bd9155000674974874779d79c79b,
  0x2a93da0a978055d85d75d67ff842803,
  0x2a93da709780574974874779d79c843,
  0x28a3fe29028118e18df8de894861860,
  0x2ba3ff4c480948f18f08de896895860,
  0x28a4000b028038e18df8de899867866,
  0x2bac0154058548f28df8de875867866,
  0x2bb4024c2d0bd8f48df8f389486189b,
  0x28b4038fcf8058e58e38e286986889e,
  0x2bbc0442678ab8f68f58e389f86889e,
  0x28b40569cf81b8e58e38e286f86e8a2]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part19_ok : part19.all (test data) = true := by decide +kernel
def part20 : List Nat := List.map inflate [
  0x28d3e642288648e58e38f786f87286e,
  0x2bc406726786785185084f8a68a58a4,
  0x2bcc074bb08e18f98f88508a88a78a4,
  0x2bd4087a5d0548e17397388ab871870,
  0x2bc40972678677407397388ab871870,
  0x2bdc0a4c7a00884a739738874871870,
  0x2a140b412d09673a739738874871870,
  0x2be40cd6380c673a84a738874871870,
  0x2bec06b11c8df73a84a739874871870,
  0x2bf40d9c4d80384a739738875871870,
  0x2a1c0e73448c873a739738875871870,
  0x2bfc0fdc5382773a84a738875871870,
  0x2c0410b70a89e73a84a739875871870,
  0x2c0c1118550b073a84b739873872870,
  0x2c13f63d828a173b84b739873872870,
  0x2a2412689d0c573b73a739873872870,
  0x2c1bf63d1a85b73b73a84b873872870,
  0x91413b0270a973a84b739874872870,
  0x2c23e74c0c8dc73b84b739874872870,
  0x2a2c09940d05f73b73a739874872870,
  0x2c2c1469028b173b73a84b874872870,
  0x2c341564cd07473a84b739874873870,
  0x2c3c0299cd0b873b84b739874873870,
  0x2a3416730782073b73a739874873870,
  0x2c4402991b08973b73a84b874873870,
  0x2c4c171da100784a739738875874870,
  0x2a3c121e398c873a739738875874870,
  0x2c541869048da73a84a738875874870,
  0x2c5c09941706a73a84a739875874870,
  0x364194a260288fc8fb8fa8ae8ad8ac,
  0x3741ab0270298ff8fe8fd8b48b38b2,
  0x2c641b9c3687a84a739738875874871,
  0x2a4c1c94180ac73a739738875874871,
  0x2c6c1d5c5483973a84a738875874871,
  0x2c741ea41808373a84a739875874871,
  0x2c7be5dc528bc8ed8e873888d87d871,
  0x2c841f4c0b0248e59019008698b98b8,
  0x2c8be5dc528388ed8e890288d87d8bc,
  0x2c9420610286a8ea84b8e688287287c,
  0x2c9be844d402890384b8e68be87287c,
  0x2c7be4a4528a98ea84a8e688287587c,
  0x2ca4194ab20ba8e88e78e68c087d87c,
  0x2c8be4a4528298ea84a9048828758c1,
  0x2cabe844d48ba8ec8e88eb87d890887,
  0x2cb421641882673b8ec8eb89387388c,
  0x2cbbf44b3502d9058ec8eb8938c388c,
  0x2cabf44bd48a28ec8e88eb88589388c,
  0x2cc42269d505773a84b739874873872]
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 40000 in
theorem part20_ok : part20.all (test data) = true := by decide +kernel
def part21 : List Nat := List.map inflate [
  0x2ccc2364860ad73b84b739874873872,
  0x2a8404b74f05f73b73a739874873872,
  0x2cd4240b3701b73b73a84b874873872,
  0x2cdc2261370e59078569068c78c68c5,
  0x2ce41aa07006473b73a8e28748ca873,
  0x2cebe5c71a8dd73b73a7428748ca873,
  0x2cebe7c71a8dd8578568558c78cc8cb,
  0x2cf425733805d8ea8ef8ec8828938cd,
  0x2cfbfc8b8d8658ed8ec8e888d87d890,
  0x2cfbfd8c8d85d8ed8ec8e8888885893,
  0x2d7431124386091391291190a909908,
  0x2d918eb51800292e92d92c923922921,
  0x2d99ad463681092e92d92c927922921,
  0x2e317129d78c39a59a49a3994993992,
  0x2e39bc393e8ec9a59a79a699a999998,
  0x2e62f742480809cf9ce9cd9c29c19c0,
  0x2e6ae09c5282a9cf9ce9cd9c69c19c0,
  0x2e729b13d80429cf9ce9cd9c69c29c0,
  0x2e7ae51e1d8cb9d29d19d09c99c89c7,
  0x2e82ff1e211049cf9ce9cd9c69c29c1,
  0x25332900c98959de9dd9dc9d59d49d3,
  0xbeb6e13678869eb9ea9e99d59d49d3,
  0x2eac3b854382c9eb9ea9e99e89e79e6,
  0x2a53c4d1148119eb9ea9e99ee9ed9ec,
  0x2eb43d9c898009eb9ea9e99f19f09ef,
  0x4007d462e0119fd9fc9fb9f49f39f2,
  0x2ebc3e19260009fd9fc9fb9fa9f99f8,
  0x5d8ce633c8869fd9fc9fba009ff9fe,
  0x2ec43fb32182c9fd9fc9fba03a02a01,
  0x2ec91d0b658cba1aa19a18a0ea06a07,
  0x2ed19d636d042a1da1ca1ba08a13a12,
  0x2ed91e0b57104a1da1ca1ba17a13a12,
  0x2ee10c190282aa1da1ca1ba17a08a12,
  0x2ee9130044080a1da1ca1ba17a08a13,
  0xad959420b095a23a22a21a009ff9fe,
  0x2f126a1dd90c3a37a36a35a26a25a24,
  0x2f19c825d98eca39a38a35a2ca2ba2a,
  0x2fa9a9d141010ac4ac3ac2aa3aa2aa0,
  0x2fb221a91b802ac4ac3ac2aa3aa2aa1,
  0x2ff44bb121860adaad9ad8ad1ad0acf]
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
def q2 : List Nat := List.map unfoldDeck [0xa50a00a601300e04b,0x9d09f09e042009008,0xa50a009f024009008,0xa509f09e00e009008,0xa50a009e00e009008,0xa50a009f00e009008,0xa009f09e013009008,0xa509f09e013009008,0xa50a009e013009008,0xa50a009f013009008,0xa409f09e015009008,0xa40a209e015009008,0xa50a009f00e024008,0xa50a009f013024008,0xa009f09e01300e008,0xa509f09e01300e008,0xa50a009e01300e008,0xa50a009f01300e008,0xa009f09e015013008,0xa009f09e01300e009,0xa509f09e01300e009,0xa50a009e01300e009,0xa009f09e015013009,0xb20b10b002903c030,0xb20af0b002903c030,0xb20af0b102903c030,0xb20b10b002f03f035,0xb20af0b002f03f035,0xb20af0b102f03f035,0xa50b40b301300e024,0xa50a00b301300e024,0xa009f09e01501300e,0xaf0b10b003602903c,0xb20b10b003602903c,0xb20af0b003602903c,0xaf0b10b003102f03f,0xb20b10b003102f03f,0xb20af0b003102f03f,0xa40a21470e10e5100,0x1460b40b30f80e40e0,0xa50b40b31040e40e0,0xa40b40b31040e40e0,0xa40a20b31040e40e0,0xa40a20b41040e40e0,0xa40a20b40ee0e40e0,0xa40b40b30e50e40e0,0xa40a20b30e50e40e0,0xa40a20b40e50e40e0,0xa20b40b30e10e40e0,0xa40b40b30e10e40e0,0xa40a20b30e10e40e0,0xa40a20b40e10e40e0,0xa50b40b30ef0e40e0,0xa50a00b30ef0e40e0,0xa40b40b31071040e0,0xa40a20b31071040e0,0xa40a20b41071040e0,0xa40a20b40e50ee0e0,0xa40a20b40e10ee0e0,0xa20b40b30e10e50e0,0xa40b40b30e10e50e0,0xa40a20b30e10e50e0,0xa40a20b40e10e50e0,0xa20b40b30ef0e10e0,0xa40b40b31091080e2,0xa40a20b31091080e2,0xa40a20b41091080e2,0xa50b40b30e70e60e4,0xa50a00b30e70e60e4,0xa20b40b30e10e50e4,0xa40b40b30e10e50e4,0xa40a20b30e10e50e4,0xa20b40b30ef0e10e4,0xa20b40b30e3107104,0xa40b40b30e3107104,0xa40a20b30e3107104,0xa20b40b30e1109108,0xa40b40b30e1109108,0xa40a20b30e1109108,0xa409f09e0ed0e50ec,0xa40a209e0ed0e50ec,0xa409f09e0e10e50ee,0xa40a209e0e10e50ee,0xa20b40b30e11090e5,0xa40b40b30e11090e5,0xa40a20b30e11090e5,0xa40a209e0e11090e5,0xa20b40b30ef0e10e5,0x1cd1c01be25cae422a,0x1c01be1e122eae525d,0x2801d71e2249252251,0x1d71e227f257253254,0x2c52c42c226522f227,0x2c42c22c6233241263,0x2de2ca2c924023022f,0x2de2ca2c924023122f,0x2de2ca2c9240231230,0x2d42d32ed241240230,0x2d42d32ed21e240230,0x2d42d32ed21e241230,0x2cb2d12d0249248251,0x2d22cb2d1257255254,0x2cf2d62e234e34d4a4,0x2db2d92cd34a4ab349,0x2cf2d62e235c34f34c,0x2cf2ce2e235c34f34c,0x2cf2ce2d635c34f34c,0x2c52d12d03524d54d4,0x2d92cd2cc34b35635d,0x2db2cd2cc34b35635d,0x2db2d92cd34b35635d,0x2d52d42d336d372371,0x2d52d42d336d397371,0x2d52c32c83983f0372,0x2d52d42d336d397372,0x2ca2c92c836e36d372,0x2ca2c92c83a336d372,0x2ca2c92c83a336e372,0x2d22cb2c64dc4db358,0x2d52c72c836d3fb395,0x44444f44e34835f346,0x44845545437d362360,0x45c45b45a35f351350,0x45c44445a35f351350,0x45c44445b35f351350,0x457452443365364368,0x48544b44a34e364368,0x45845044735535a353,0x48344c44a34a35a353,0x45c46045f36237c384,0x45c44845f36237c384,0x45c44846036237c384,0x467469443385369364,0x463469443385369364,0x463467469385369364,0x46846944735935735a,0x46646944735935735a,0x46646846935935735a,0x47446b46a376374373,0x4714784773fb3953fa,0x44d44b49434835f34e,0x44d44c49237d36234a,0x4714704773f43983f0,0x47447646a37b381380,0x4ba31b31834d4a4346,0x4ba31b3183883633c7,0x2104b74b637d362360,0x31b3184be3d236138a,0x31b3184be3554ab349,0x4b94b821139038f34c,0x4b94b8211369364368,0x4b94b8211365364368,0x4c34c231a3663e03df,0x4c34c231a3a9371b0a,0x2104b74b637d36237c,0x2104b74b634b39a399,0x3194c74c6b0b36e3a6,0x3194c74c640840636c,0xb4233d3423c43d0386,0xb4233d34236138a49e,0x33d342b4349f388363,0x33d342b433963c83d5,0x4e8b444fb4d338bb2a,0x33f4fab4534f3d1b2c,0x4ef4e633c34737f35b,0x4ef4e633c35c37f35b,0x4ef4e633c35c35235b,0x4ef4e633c3a63a53a4,0x4ef4e633c35c3a53a4,0x4ef4e633c35c3523a4,0x33e33d4ea34e369364,0x33e33d4ea35f34e364,0x3434eb4ec3ab35835d,0x3434eb4ec35e35835d,0x3434eb4ec35e37535d,0x3434eb4ec3ab3aa35d,0x4e734234134a35735a,0x4e734234136234a35a,0x33e33d4ea35f34e351,0xb464f9340b2e3c9356,0x4f8b474e9b303894cb,0x4e734234136234a37c,0x3434eb4ec3ab3aa3a9,0x3434eb4ec35e375354,0x53e53d53c34e34d4a4,0x54353a53934a4ab349,0x54152f5553524d54d8,0x54353a53935c4d336b,0x54353b53935c4d336b,0x54353b53a35c4d336b,0x53d53c5473674cb35d,0x53e53c5473674cb35d,0x53e53d53c3674cb35d,0x53153052e36e372371,0x53153f532381380371,0x53153052e36e397371,0x53553353236e36d371,0x5355335323a336d371,0x5355335323a336e371,0x53153052e36e397372,0x5545345364df4db358,0x53153853236e376374,0x58059557e34835f346,0x5845875823c83d5387,0x5845875824ab349360,0x58758258536534d4a4,0x58758258538c3c43d0,0x58159057f35735a353,0x58159057f35535a353,0x58159057f51751636b,0x5936c9592354372b56,0x5936c959236c39f38d,0x58059557e36751d51c,0x58059557e34835f351,0x59d6c859c3a23a1366,0x59d6c859cb5736d347,0xb82b81b80b68b67b66,0xb82b81b80b6eb6db6c,0xb85b84b83b71b70b6f,0xb85b84b83b77b76b75,0xb0fb0eb86b7ab79b78,0xb87b0db0cb7eb7db7c,0xb0eb9fb9eb8bb8db8c,0xb0eb9fb9eb89b91b90,0xb0fb0eb86b8db93b92,0xb0fb0eb86b9161e630,0xb0fb0eb0db89b94b88,0xba1ba0b0db96b95b88,0xba1ba0b0db9ab99b8a,0xb0eb0db0cb8bb9bb8a,0xb87b0db0c63362fb99,0xb87b0db0cb9db9cb95,0x4f14f34edba4ba3ba2,0x4f14f34f663161e630,0x4f14f64f463162e630,0x4f14f34f463361f632,0x4f34f64f463362f632,0x4f14f34edb99b94b88,0x4ee4f64f4b8bb9bb91,0x4ee4f64f4ba7ba6ba5,0xb5bbb5bb4b9dba5ba8,0xb5bbb5bb4ba7b95bab,0xbb7bb6b58bacba4b92,0xb5bb59b58ba7ba6b92,0xb5bb5ab58b9dba3ba2,0xbb7bb6b58bafb8dba2,0xb5bb5abb8ba561f632,0xb5bb5abb8b95bb1b8a,0xbb9b59b58b89bb2b8d,0xbb9b59b5863162eba4,0x54053753664764a646,0x54154053764964e648,0x54e53553367364e659,0x54e53553367364f659,0x53052e54267364a659,0x53052e54264b64a659,0x53052e54264b673659,0x55452f53464d643642,0x52f53455564564464c,0x54e53553367364f64e,0x5b65b35b26e0bc2650,0x5b75b65b366bbc36e1,0x70670570464d67b642,0x70770670564567a64c,0xbecbebbeabd4bd3bd2,0xbecbebbeabdabd9bd8,0xbefbeebedbddbdcbdb,0xbefbeebedbe3be2be1,0xb5bb5abb8be6be5be4,0xbb9b59b58be9be8be7,0x73f73e8527e37e27aa,0x84e73d73c7b77bb7ba,0x73f73d73c7c07bb7ba,0x73b73d73c7c07bb7ba,0x73f73e73c7c07bb7ba,0x73f73e73d7c07bb7ba,0x73f73e73d7a27bb7ba,0x73e73d73c7e27bb7ba,0x73f73d73c7e27bb7ba,0x73f73e73c7e27bb7ba,0x73f73e73d7e27bb7ba,0x73f73d73c7e37bb7ba,0x73f73e73c7e37bb7ba,0x73f73e73d7e37bb7ba,0x73b73d73c7a37bb7ba,0x73b73a73c7a37bb7ba,0x73b73d73c7cc7bf7ba,0x73b73a73c7cc7bf7ba,0x73e73d73c7e37e27ba,0x73f73d73c7e37e27ba,0x73f73e73c7e37e27ba,0x73e73d73c7a37e27ba,0x73f73d73c7ca7c97c8,0x73f73e73c7ca7c97c8,0x73f73e73d7ca7c97c8,0x73f73d73c7c17c07bb,0x73f73e73c7c17c07bb,0x73f73e73d7c17c07bb,0x73f73e73d7e27a27bb,0x73f73e73d7e37a27bb,0x73e73d73c7e37e27bb,0x73f73d73c7e37e27bb,0x73f73e73c7e37e27bb,0x73f73e73d7e37e27bb,0x73e73d73c7a37e27bb,0x73f7397387e37dd7dc,0x73f73e7387e37dd7dc,0x73e73d73c7e27ca7c9,0x73f73d73c7e27ca7c9,0x73f73e73c7e27ca7c9,0x73e73d73c7c27c17c0,0x73f73d73c7c27c17c0,0x73f73e73c7c27c17c0,0x73f7397387e37e27a2,0x73f73e7387e37e27a2,0x73f73e7387e37e27ca,0x73e73d73c7e37e27ca,0x73f73d73c7e37e27ca,0x73f73e73c7e37e27ca,0x73e73d73c7a37e37e2,0x73b73a8e287487389e,0x8e1739738894871870,0x73b73a739872871870,0x73a739738873871870,0x73b739738873871870,0x73b73a738873871870,0x73b73a739873871870,0x73b739738874871870,0x73b73a738874871870,0x73b73a739874871870,0x73f739738875871870,0x73f73e738875871870,0x73a739738874873870,0x73b739738874873870,0x73b73a738874873870,0x73a739738875873870,0x73b73a739873872871,0x73b73a739874872871,0x73a739738874873871,0x73b739738874873871,0x73b73a738874873871,0x73b73a739874873871,0x73a739738875873871,0x8ed8e88eb87d890887,0x8ed8ec8eb87d890887,0x8ed8ec8e887d890887,0x8ed8e88eb88589388c,0x8ed8ec8eb88589388c,0x8ed8ec8e888589388c,0x73b73d73c874873872,0x73b73a73c874873872,0x73a739738875874873,0x8ec8e88eb88d87d890,0x8ed8e88eb88d87d890,0x8ed8ec8eb88d87d890,0x8ec8e88eb888885893,0x8ed8e88eb888885893,0x8ed8ec8eb888885893,0x9be9bf9bdbf796ebf6,0x9be9bf9bdbf9974bf8,0xc02c01c00bfcbfbbfa,0xc02c01c00994999998,0xc0ec0dc0cc05c04c03,0xc11c10c0f994999998,0x9de9dd9dcc05c04c03,0x9de9dd9dcbfcbfbbfa,0x9be9bf9bd9b59b39b2,0x9be9bf9bd9bb9b99b8,0x9de9dd9dc9d49c09d9,0x9de9dd9dc9c99c09d9,0x9de9dd9dc9c99d49d9,0x9de9dd9dc9da9c79d3,0x9de9dd9dc9db9c79d3,0x9de9dd9dc9db9da9d3,0x9de9dd9dc9c99d49c0,0x9de9dd9dc9db9da9c7,0xa23a22a21a06a05a04,0xa23a22a21a00a05a04,0xa23a22a21a00a06a04,0xa23a22a21a089ffa07,0xa23a22a21a099ffa07,0xa23a22a21a09a08a07,0xa23a22a21a09a089ff,0xa23a22a21a00a06a05,0xa23a22a21c14c13c12,0xa23a22a21c17c16c15,0xc20c1fc1ec14c13c12,0xc23c22c21a2ba2aa24,0xc29c28c27c17c16c15,0xc29c28c27a2ba2aa24,0xa74a73a75c2ba54c2a,0xa74a73a75c2da5ac2c,0xa74a73a75a6ba6aa68,0xa74a73a75a71a70a6e]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def wit2 : List Nat := [0x24f1de242040,0x2842de4112d2,0x3e4397264040,0x4248d80de200,0x4248d80de200,0x2912e40510d2,0x3e339e241380,0x982e421e0d2,0x3e471e264040,0x3e4717264040,0x41e3a72de080,0x41e3a02de080,0x6d968a0c6105,0x6d968a0c6105,0x3c1398281200,0x3c1398281200,0x3c1398281200,0x9811709028b,0x9908d8983240,0x98f39898a040,0x98f39898a040,0x7cf3987ca040,0x2231de0961c0,0x95b7da149183,0x95b99a149183,0x95b61a149183,0x94a60481e603,0x3d16049e4603,0x9422846425c3,0x40e7e4582003,0x216295396043,0x5d149e5c90c4,0x7d55d17c3002,0x7d55d17c3002,0x9955d1983002,0x7d55d17c3002,0x7d55d17c3002,0x9955d1983002,0x24f1de242040,0x2842de4112d2,0x3c18c42c1200,0x3c18c42c1200,0x3c18c42c1200,0x3c18c42c1200,0x3e4397264040,0x4248d80de200,0x4248d80de200,0x2912e40510d2,0x3e339e241380,0x982e421e0d2,0x3e471e264040,0x3e4717264040,0x41e3a72de080,0x41e3a02de080,0x91b99a148183,0x91b7da148183,0x91b7da148183,0x6d968a0c6105,0x6d968a0c6105,0x3c1398281200,0x3c1398281200,0x3c1398281200,0x9811709028b,0x9908d8983240,0x4116049e5603,0x411604825603,0x402444802943,0x9823a764a240,0x7c23a064a240,0x98f39898a040,0x98f39898a040,0x7cf3987ca040,0x2231de0961c0,0x995591983001,0x995591983001,0x7d55917c3001,0x995591983001,0x995591983001,0x7d55917c3001,0x990584643941,0x54e59078e001,0x40e7e4582003,0x216295396043,0x787289797003,0x2e6910099601,0x2df910099601,0x787289797003,0x5d149e5c90c4,0x401383297580,0x2161c9796740,0x4115521027c0,0x41c1c32971c0,0x401383297580,0x2161c9796740,0x29941539f2c2,0x49f955019442,0x29f21501f441,0x4279174022c1,0x4993d70992c1,0x2523d72422c1,0x41c1c32971c0,0x4115521027c0,0x3c88ca0c8740,0x2427444825c1,0x9cf78e004042,0x74478e8cf642,0x9cf5ce004042,0x2c44036049c2,0x95074e010081,0x8c390978e441,0x8de58e8c0081,0x29941539f2c2,0x49f955019442,0x4843c36049c1,0x29f21501f441,0x4279174022c1,0x4993d70992c1,0x2523d72422c1,0x95054f050080,0x94954f049080,0x942384642240,0x4028c32825c0,0x9cf78e004042,0x74478e8cf642,0x9cf5ce004042,0x3c88cb108740,0x2c44036049c2,0x94938a7c9080,0x4022849c25c3,0x78e98f042003,0x64f609944043,0x5ce98f042003,0x70e94f04e002,0x90494a44f802,0x91578f901002,0x95074e010081,0x8c390978e441,0x8de58e8c0081,0x4024449c25c3,0x4843c36049c1,0x54e91008e001,0x95054f050080,0x94954f049080,0x5479110c7001,0x75154b1010c0,0x75154b1010c0,0x4098cb1095c0,0x7c18c464a580,0x7da8db18a140,0x7515521010c0,0x7515521010c0,0x3c8712108580,0x750552101080,0x750552101080,0x4098c48095c0,0x7da8db191140,0x4098c48095c0,0x7da8db191140,0x75154b1010c0,0x75154b1010c0,0x7c18c464a580,0x7da8db18a140,0x7515521010c0,0x750552101080,0x750552101080,0x5c9392809080,0x2011c3981900,0x750552101080,0x3c8712108580,0x2011c3981900,0x3c15449c1200,0x267917242481,0x40f391609580,0x7da8db191140,0x7ca38b64a0c0,0x4098cb1095c0,0x5e48c3290580,0x6405917d28c1,0x46790a443101,0x7da8db191140,0x4098c48095c0,0x91694b116042,0x4098c48095c0,0x7da8db191140,0x7c3204643441,0x94938a7c9080,0x4022849c25c3,0x78e98f042003,0x64f609944043,0x5ce98f042003,0x70e94f04e002,0x90494a44f802,0x91578f901002,0x255617250003,0x4024449c25c3,0x1dc29741c003,0x9169992d6043,0x3d64592d6043,0x3d64592d6043,0x91c497416004,0x54e91008e001,0x5479110c7001,0x7ca38b64a0c0,0x75154b1010c0,0x75154b1010c0,0x7c18c464a580,0x7da8db18a140,0x750552101080,0x5c9392809080,0x750552101080,0x750552101080,0x750552101080,0x7c18c4651580,0x7da8db191140,0x7c28c46515c0,0x7da8db191140,0x21d25539d042,0x21d25539d042,0x417398297080,0x417398297080,0x5813987c1200,0x256219110201,0x21d25539d042,0x21d25539d042,0x7908d2110080,0x7908d2110080,0x9083837c8580,0x417398297080,0x417398297080,0x78974b649081,0x4021c48025c0,0x4021c48025c0,0x7908d2110080,0x9083837c8580,0x7a520b665081,0x91a71b181140,0x78974b649081,0x7908d2110080,0x4021c48025c0,0x2423848025c0,0x255456065003,0x255456065003,0x3d6399116200,0x7a520b665081,0x91a71b181140,0x3d6399116200,0x7908d2110080,0x7908d2110080,0x2423848025c0,0x2423848025c0,0x91a8db188140,0x75a71b188140,0x255617250003,0x1dc29741c003,0x9169992d6043,0x3d64592d6043,0x3d64592d6043,0x74f54994f040,0x91038b801080,0x91c497416004,0x91a8db188140,0x75a71b188140,0x91038b801080,0x74f54994f040,0x255456065003,0x255456065003,0x3d6399116200,0x3d6399116200,0x5813987c1200,0x45e39f44a080,0x24f1de242040,0x2842de4112d2,0x94938a0c9080,0x94938a0c9080,0x94938a0c9080,0x94938a0c9080,0x94f397949040,0x42439e409040,0x58a2e45810d2,0x41d39e409040,0x41d397409040,0x3c1398981200,0x3c1398981200,0x58a2e45810d2,0x41e3a72de080,0x41e3a02de080,0x4018e72c9580,0x4017202c9580,0x24f1de257040,0x24f1de257040,0x24f1de257040,0x90f1de5cf040,0x8db91a147181,0x71b91a147181,0x71b91a147181,0x48f5839a7581,0x48f5839a0581,0x48f5839a0581,0x65046420408a,0x6659a420408a,0x2421d8442400,0x26439845e040,0x26439845e040,0xd911740a10b,0x90e8d82818c0,0x5c88c3982580,0x5d538805e380,0x5c954f049080,0x91754f901080,0x91754f901080,0x5c954f049080,0x91754f901080,0x91754f901080,0x8c82958ce043,0x70829570e043,0x44a38b64a0c0,0x44a38b64a0c0,0x44a38b64a0c0,0x44a38b64a0c0,0x45849e2580c4,0x24f1de242040,0x2842de4112d2,0x94f397949040,0x42439e409040,0x58a2e45810d2,0x41d39e409040,0x41d397409040,0x3c1398981200,0x3c1398981200,0x58a2e45810d2,0x41e3a72de080,0x41e3a02de080,0x24f1de257040,0x24f1de257040,0x24f1de257040,0x90f1de5cf040,0x65046420408a,0x6659a420408a,0x2421d8442400,0x26439845e040,0x26439845e040,0xd911740a10b,0x90e8d82818c0,0x8db91a147181,0x71b91a147181,0x71b91a147181,0x48f582967581,0x2a458279f581,0x2a45825df581,0x8c82958ce043,0x70829570e043,0x45849e2580c4,0x60a54f04a0c0,0x91854f9010c0,0x91854f9010c0,0x60a54f04a0c0,0x91854f9010c0,0x91854f9010c0,0x41558241e001,0x41558241e001,0x4098c48095c0,0x7da8db191140,0x4098c48095c0,0x5a5808581404,0x5a5808581404,0x5a5808581404,0x75b95a148182,0x617252826242,0x5c938a989080,0x5c938a989080,0x5de1ca99e080,0x5c938a989080,0x5c938a989080,0x5de1ca99e080,0x2018c3601580,0x5da8db189140,0x547408907002,0x5475c8907002,0x547248907002,0x547408907002,0x5475c8907002,0x547248907002,0x60a3cb9ca0c1,0x60a3cb9ca0c1,0x94954a449080,0x94954a449080,0x750552101080,0x94954a449080,0x750552101080,0x750552101080,0x5c938a7c9080,0x5c938a7c9080,0x45d1ca458040,0x45d1ca458040]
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
⟨(0,2,1,3),0x97522,0x97540⟩,
⟨(0,2,1,4),0x97322,0x97650⟩,
⟨(0,2,1,5),0x95322,0x98750⟩,
⟨(0,2,1,6),0x75322,0xa9750⟩,
⟨(0,3,1,4),0x97432,0x97630⟩,
⟨(0,3,1,5),0x95432,0x98730⟩,
⟨(0,3,1,6),0x75432,0xa9730⟩,
⟨(0,3,2,4),0x97443,0x97610⟩,
⟨(0,3,2,5),0x95443,0x98710⟩,
⟨(0,3,2,6),0x75443,0xa9710⟩,
⟨(0,4,1,5),0x96532,0x98530⟩,
⟨(0,4,1,6),0x76532,0xa9530⟩,
⟨(0,4,2,5),0x96543,0x98510⟩,
⟨(0,4,2,6),0x76543,0xa9510⟩,
⟨(0,4,3,5),0x96653,0x98310⟩,
⟨(0,4,3,6),0x76653,0xa9310⟩,
⟨(0,5,1,6),0x87532,0xa7530⟩,
⟨(0,5,2,6),0x87543,0xa7510⟩,
⟨(0,5,3,6),0x87653,0xa7310⟩,
⟨(0,5,4,6),0x88753,0xa5310⟩,
⟨(1,3,2,4),0x97441,0x97621⟩,
⟨(1,3,2,5),0x95441,0x98721⟩,
⟨(1,3,2,6),0x75441,0xa9721⟩,
⟨(1,4,2,5),0x96541,0x98521⟩,
⟨(1,4,2,6),0x76541,0xa9521⟩,
⟨(1,4,3,5),0x96651,0x98321⟩,
⟨(1,4,3,6),0x76651,0xa9321⟩,
⟨(1,5,2,6),0x87541,0xa7521⟩,
⟨(1,5,3,6),0x87651,0xa7321⟩,
⟨(1,5,4,6),0x88751,0xa5321⟩,
⟨(2,4,3,5),0x96631,0x98431⟩,
⟨(2,4,3,6),0x76631,0xa9431⟩,
⟨(2,5,3,6),0x87631,0xa7431⟩,
⟨(2,5,4,6),0x88731,0xa5431⟩,
⟨(3,5,4,6),0x88531,0xa6531⟩]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem choices_checked : choices.all Choice.valid = true := by decide +kernel
def perm5 : List Nat := [668,4252,1116,8284,5148,8732,724,4308,1620,12372,5652,12820,1228,8396,1676,12428,9740,13324,5316,8900,5764,12932,9796,13380,675,4259,1123,8291,5155,8739,787,4371,2131,16467,6163,16915,1291,8459,2187,16523,10251,17419,5379,8963,6275,17027,10307,17475,738,4322,1634,12386,5666,12834,794,4378,2138,16474,6170,16922,1802,12554,2250,16586,14346,17930,5890,13058,6338,17090,14402,17986,1249,8417,1697,12449,9761,13345,1305,8473,2201,16537,10265,17433,1809,12561,2257,16593,14353,17937,9985,13569,10433,17601,14465,18049,5344,8928,5792,12960,9824,13408,5400,8984,6296,17048,10328,17496,5904,13072,6352,17104,14416,18000,9992,13576,10440,17608,14472,18056]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def rectangles : List (Nat × Rect) := List.map (fun p : Nat × Rect => (unfoldDeck p.1,p.2)) [
(0xd00d40ab071077025,1,2,4,5),
(0xd00d40abc2fc2e02d,1,2,4,5),
(0xc6c4dc4c05ac31c30,1,2,4,5),
(0xc4fc4e0ccc35c34069,0,1,3,4),
(0xac0c70cf02605e06f,0,1,3,4),
(0xac0c70cf02ec39c38,0,1,3,4),
(0xcbc500b0c3bc3a030,1,2,4,5),
(0xcbc500b0066c3d035,1,2,4,5),
(0xb2c510d1031c3fc3e,0,1,3,4),
(0xb2c510d1036c41073,0,1,3,4),
(0xdf14d14c096c43c42,1,2,4,5),
(0x1571560dec45c44094,0,1,3,4),
(0x15014f14ec48c47c46,1,2,4,5),
(0x155154153c4bc4ac49,0,1,3,4),
(0xa90ca0c9c54c53c52,1,2,3,4),
(0xa90ca0c9c56c5519e,1,2,3,4),
(0xdd14b14a0ef10ac57,0,1,3,4),
(0xba0b909a1a5c59c58,0,1,4,5),
(0xba0b909ac5cc5bc5a,0,1,4,5),
(0xc72c71c70c5fc5ec5d,1,2,4,5),
(0xc72c71c701f91f812e,1,2,4,5),
(0xc75c74c73c65c64c63,0,1,3,4),
(0xc75c74c73137201200,0,1,3,4),
(0xd00b1c76131c6ac69,1,2,4,5),
(0xc770af0cfc6dc6c134,0,1,3,4),
(0x1521510dcc6f11a0ee,1,2,4,5),
(0xc901e71e6c781a019e,1,2,4,5),
(0xc92c912820fb0fac7a,1,2,3,4),
(0x283c931d10f20f10f0,1,2,4,5),
(0xaeb283c930f20f10f0,1,2,3,4),
(0x1d61bfc941f9104c7e,1,2,4,5),
(0x1d0c951ea0e1c801a8,1,2,4,5),
(0xc91282aec0fc0fb0fa,0,1,4,5),
(0x1cbc912820fc0fb0fa,0,1,3,4),
(0x1eec961d31b0c820e0,0,1,3,4),
(0x283c93c97c840f20f1,0,1,4,5),
(0xc9ac99c981f41f31f2,1,2,4,5),
(0xc9dc9cc9b1fc1fb1fa,0,1,3,4),
(0xc9e1c11d8c8c109200,0,1,3,4),
(0x1e91e8c9f1a51a4c8e,0,1,3,4),
(0xb84b83ca216e16d16c,1,2,4,5),
(0xb85b84b8316e16d16c,1,2,3,4),
(0xb84b83ca20f80f70f6,1,2,4,5),
(0xb85b84b830f80f70f6,1,2,3,4),
(0xb82b81b80174173172,0,1,4,5),
(0xca3b82b81174173172,0,1,3,4),
(0xb82b81b80102101100,0,1,4,5),
(0xca3b82b81102101100,0,1,3,4),
(0xa50a00aaca6ca5ca4,1,2,3,4),
(0xa50a00aa234242223,1,2,3,4),
(0x1521510dc21eca72a5,0,1,3,4),
(0xa109f09e238250221,0,1,4,5),
(0xa109f09ecaaca9ca8,0,1,4,5),
(0xcb1cb015c249266251,1,2,4,5),
(0x15dcb3cb2257269254,0,1,3,4),
(0xdd14b14a2b7caf231,1,2,4,5),
(0xcb82821edcb426f26e,1,2,4,5),
(0x1e81e0aea21d21c218,1,2,4,5),
(0x1d21e81e021d21c218,1,2,3,4),
(0x2801d31ba225224223,1,2,4,5),
(0x1cd1c01bf2a422f227,1,2,3,4),
(0x1c11be1e12412ad25d,1,2,4,5),
(0x1cc1e71ca21922822b,0,1,4,5),
(0xaed1cc1e721922822b,0,1,3,4),
(0x1cd1c01bf25c2a422f,0,1,3,4),
(0x1c11be1e12332412ad,0,1,4,5),
(0x1bd1d027f238237236,0,1,3,4),
(0x1eb283cb9272271cb6,0,1,3,4),
(0xcbe2cc2eecba22d214,1,2,4,5),
(0x2c72c22c6ae52a4263,1,2,4,5),
(0x2c52c42c32adae422a,1,2,3,4),
(0x2ef2cecbf21521fcbc,0,1,3,4),
(0x2cf2c72c2ae52a422f,1,2,3,4),
(0x2c42c32cd2412adae4,0,1,4,5),
(0x2c52c42c32652adae4,0,1,3,4),
(0x2c72c22c622eae52a4,0,1,4,5),
(0xba0b0db0ccc2cc1cc0,1,2,4,5),
(0xba1ba0b0dcc2cc1cc0,1,2,3,4),
(0xba0b0db0c22021f21a,1,2,4,5),
(0xba1ba0b0d22021f21a,1,2,3,4),
(0xb0eb9fb9ecc5cc4cc3,0,1,4,5),
(0xb0fb0eb9fcc5cc4cc3,0,1,3,4),
(0xb0eb9fb9e21b22d22c,0,1,4,5),
(0xb0fb0eb9f21b22d22c,0,1,3,4),
(0xcca4f64f4cc6228216,1,2,4,5),
(0x4f14f3ccb21721ccc8,0,1,3,4),
(0xdf14d14c35e375346,1,2,3,4),
(0x155154153cceccdccc,0,1,4,5),
(0x15515415334f3d1b2c,0,1,4,5),
(0x155154153ccf3d1b2c,0,1,4,5),
(0x1571560decd2cd1cd0,0,1,4,5),
(0x1571560de34737f35b,0,1,4,5),
(0x1571560de35537f35b,0,1,4,5),
(0x15014f14eb2e3c9cd3,1,2,3,4),
(0x15014f14eb2e3c9356,1,2,3,4),
(0x15014f14ecd6cd5cd4,1,2,3,4),
(0xdf14d14c35e375354,1,2,3,4),
(0xdf14d14ccd9cd8cd7,1,2,3,4),
(0xcdfcde1efb5736d3c7,1,2,3,4),
(0x1e51e41e335735a353,0,1,4,5),
(0x1e51e41e334a35a353,0,1,4,5),
(0x1e51e41e335c35a353,0,1,4,5),
(0x1f1ce1ce0354372b56,0,1,4,5),
(0x1f1ce1ce03d2372b56,0,1,4,5),
(0x1de1dd1dc34835f35d,1,2,3,4),
(0x1de1dd1dc34835f351,1,2,3,4),
(0xcdfcde1efb5736d347,1,2,3,4),
(0x1de1dd1dc34835f34e,1,2,3,4),
(0x2d52d42d135237c384,0,1,4,5),
(0x2d52d42d136237c384,0,1,4,5),
(0x2d52d42d336237c384,0,1,4,5),
(0xce72f1ce651751636b,0,1,4,5),
(0x2ec2eb2ea36c39f38d,0,1,4,5),
(0x2ec2eb2ea38e39f38d,0,1,4,5),
(0x2ca2c92c8385369364,1,2,3,4),
(0x2cb2c92c8385369364,1,2,3,4),
(0xce92f0ce836751d51c,1,2,3,4),
(0x2cb2c92c8385358369,0,2,3,4),
(0x2e12e02df3a23a1366,1,2,3,4),
(0x2e12e02df3a23a13a0,1,2,3,4),
(0x479d0fd0e51e391cea,1,2,3,4),
(0xd12d11d10cefceeced,1,2,3,4),
(0x45dd14d13cf5cf4cf3,1,2,3,4),
(0x46cd16d1539b518cf8,1,2,3,4),
(0xd19d18d17cfdcfccfb,1,2,3,4),
(0x45ed1bd1ad03d02d01,1,2,3,4),
(0xd0fd0e475d0651e391,0,1,4,5),
(0xd16d1546fd0739b518,0,1,4,5),
(0xd11d10461d08cefcee,0,1,4,5),
(0xd18d17464d09cfdcfc,0,1,4,5),
(0xd14d13d1cd0acf5cf4,0,1,4,5),
(0xd1bd1ad1dd0cd03d02,0,1,4,5),
(0x4c3b874b849f366386,0,1,4,5),
(0x4c3b874b83653a9387,0,1,4,5),
(0x21020f4beb5738a49e,1,2,3,4),
(0x4b7b864c639636c49e,1,2,3,4),
(0x21020f4be35e349360,1,2,3,4),
(0x4b7b864c638c3a6360,1,2,3,4),
(0x4c14c04bfd20d1fd1e,0,1,4,5),
(0x4c14c04bf3524d54d8,0,1,4,5),
(0x4c14c04bf3624d54d8,0,1,4,5),
(0x4ba21221136534d35b,0,1,4,5),
(0x4ba21221149f388b56,0,1,4,5),
(0x4bd4bc4bb4df4db364,1,2,3,4),
(0x4bd4bc4bb4df4db358,1,2,3,4),
(0x4bd4bc4bbd23d22d21,1,2,3,4),
(0x4f8344b433a23fb363,0,2,3,4),
(0x4f9344b434083763d5,0,2,3,4),
(0x33f33e33d34e34f34c,0,1,4,5),
(0x33f33e33c35c34f34c,0,1,4,5),
(0x33f33e33d35c34f34c,0,1,4,5),
(0x4e84e734234a4d336b,0,1,4,5),
(0x4e84e734235c4d336b,0,1,4,5),
(0x4e84e74e635c4d336b,0,1,4,5),
(0xb423454fa3803c43df,0,1,4,5),
(0xb423454fb3f036138d,0,1,4,5),
(0x34234134034b35635d,1,2,3,4),
(0x34334134034b35635d,1,2,3,4),
(0x4eb4ea4e93674cb35d,1,2,3,4),
(0x33d4ea4e93674cb35d,1,2,3,4),
(0x34234134034b34a356,0,2,3,4),
(0x33d4ea4e936734e4cb,0,2,3,4),
(0xd29556d2839038f34c,0,1,4,5),
(0x53153052f352351350,0,1,4,5),
(0x53153052e35f351350,0,1,4,5),
(0x53153052f35f351350,0,1,4,5),
(0x5465455443663e03df,0,1,4,5),
(0x5465455443e43e03df,0,1,4,5),
(0x53453353235935735a,1,2,3,4),
(0x53553353235935735a,1,2,3,4),
(0x534533532359358357,0,2,3,4),
(0xd2b557d2a34b39a399,1,2,3,4),
(0x55155054f40840636c,1,2,3,4),
(0x55155054f408406405,1,2,3,4),
(0x5955945853ab4a4346,1,2,3,4),
(0x580bb859c3d2347346,1,2,3,4),
(0x595594585b0b3d0386,1,2,3,4),
(0x580bb859c49f366386,1,2,3,4),
(0x593bb957f3553543c7,0,1,4,5),
(0x593bb957f39636c49e,0,1,4,5),
(0x58e58d58c3524d54d4,0,1,4,5),
(0x58e58d58c35f4d54d4,0,1,4,5),
(0x58e58d58cd2ed2dd2c,0,1,4,5),
(0x5845915903963c8b0a,0,1,4,5),
(0x5845915903554ab3a4,0,1,4,5),
(0x58a5895884dc4db35a,1,2,3,4),
(0x58a589588d31d30d2f,1,2,3,4),
(0x58a5895884dc4db358,1,2,3,4),
(0xd37d365bfb0b36e387,1,2,3,4),
(0x5ba5b95b8369364368,0,1,4,5),
(0x5ba5b95b834e364368,0,1,4,5),
(0x5ba5b95b835c364368,0,1,4,5),
(0x5bed39d383a9371b0a,0,1,4,5),
(0x5bed39d3838c371b0a,0,1,4,5),
(0x5bd5bc5bb37d36235d,1,2,3,4),
(0x5bd5bc5bb37d36237c,1,2,3,4),
(0xd37d365bfb0b36e3a6,1,2,3,4),
(0x5bd5bc5bb37d36234a,1,2,3,4),
(0x5d25d15d03ab3aa360,1,2,3,4),
(0x7497487474d338bb2a,0,1,4,5),
(0x749748747d3a38bb2a,0,1,4,5),
(0x749748747d3dd3cd3b,0,1,4,5),
(0x5d85d75d63a63a53a4,0,1,4,5),
(0x5d85d75d63653a53a4,0,1,4,5),
(0x5d85d75d6d40d3fd3e,0,1,4,5),
(0x746745744b30389d41,1,2,3,4),
(0x746745744d44d43d42,1,2,3,4),
(0x746745744b303894cb,1,2,3,4),
(0x5d25d15d0d47d46d45,1,2,3,4),
(0x5d25d15d03ab3aa3a9,1,2,3,4),
(0xd4c4f64f4d486b66ec,1,2,3,5),
(0x4f1d4d4f36f06bbd4a,0,1,4,5),
(0xd52696547d4e72671e,1,2,3,5),
(0x54154053f669bc36e1,1,2,3,4),
(0x538537536bc265e646,1,2,4,5),
(0x53bd5369771f720d50,0,1,4,5),
(0x54053f53c64a669bc3,0,1,4,5),
(0x54154053f649669bc3,0,1,3,4),
(0x543538537bc265e64e,1,2,3,4),
(0x5385375366e0bc265e,0,1,4,5),
(0xbb6b59b587217206f4,1,2,3,5),
(0xbb7bb6b587217206f4,1,2,3,4),
(0xbb6b59b58d56d55d54,1,2,3,5),
(0xbb7bb6b58d56d55d54,1,2,3,4),
(0xb5bbb5bb46f9726725,0,1,4,5),
(0xb5bbb5b5a6f9726725,0,1,4,5),
(0xb5bbb5bb4d59d58d57,0,1,4,5),
(0xb5bbb5b5ad59d58d57,0,1,4,5),
(0x81abc88196bd6bb6d8,1,2,3,5),
(0x80f81a8196bd6bb6d8,1,2,3,4),
(0xd5e713712d5a6b76f8,1,2,4,5),
(0x5b45b35b264a669650,1,2,4,5),
(0x5b75b65b565e64e648,1,2,3,4),
(0x70770f7006a46ab654,1,2,4,5),
(0x81081b8096d96b66b5,0,1,4,5),
(0x81081bbcb6d96b66b5,0,1,4,5),
(0x70370e7046636ae69a,0,1,3,4),
(0x5b75b65b566b65e64e,0,1,3,4),
(0x5b45b35b264764a669,0,1,4,5),
(0x711710d5f6f56bcd5c,0,1,3,4),
(0x73b73a84b656655654,1,2,3,4),
(0x73b73a84bd62d61d60,1,2,3,4),
(0x85dd6dd6c64d65a642,0,1,3,4),
(0xd6fd6e85c64565c64c,1,2,4,5),
(0x84a739738d69d68d67,0,1,4,5),
(0x84a739738663662652,0,1,4,5),
(0x5d55d45d364bd6a66d,0,1,3,4),
(0x5db5da5d9672d6b64f,1,2,4,5),
(0xbeed72bed7b77b57e8,1,2,3,5),
(0xbefbeebed7b77b57e8,1,2,3,4),
(0xbeed72bed7a67a57a4,1,2,3,5),
(0xbefbeebed7a67a57a4,1,2,3,4),
(0xbecbebbea7f07ab7aa,0,1,4,5),
(0xbecbebd737f07ab7aa,0,1,4,5),
(0xbecbebbea7b27b17b0,0,1,4,5),
(0xbecbebd737b27b17b0,0,1,4,5),
(0x71080ed8c82e82d82c,1,2,3,5),
(0xbc9710d8c82e82d82c,1,2,3,4),
(0xd8ed8d713838837d75,1,2,3,4),
(0xd8f81b715d787ef7ed,1,2,4,5),
(0x70ed9081c7e2d7a7f2,1,2,4,5),
(0x8175b5d917947c0d7c,1,2,4,5),
(0xd8d713bca839838837,0,1,4,5),
(0xd8d71380a839838837,0,1,4,5),
(0x710d8cd92d7e82e82d,0,1,4,5),
(0xd935b4812d807ca78c,0,1,3,4),
(0xd96d95d9479179078f,0,1,3,4),
(0xd99d98d97797796795,1,2,4,5),
(0x81fd9a70f7fcd887bb,0,1,3,4),
(0x71481ad9b7eb7ead8a,0,1,3,4),
(0x8e5901900d9dd9c7ed,1,2,3,4),
(0x8e5901900da0d9fd9e,1,2,3,4),
(0x8f18f08deda3da2da1,0,1,4,5),
(0x8f18f08de7ebda5da4,0,1,4,5),
(0xdbcdbbdba78e78d78c,0,1,3,4),
(0xdbcdbbdbadabdaada9,0,1,3,4),
(0xdbfdbedbd794793792,1,2,4,5),
(0xdbfdbedbddb1db0daf,1,2,4,5),
(0xdc08e8902db3db27c3,0,1,3,4),
(0x9058ecdc17dadb6db5,1,2,4,5),
(0x5db5da5d97a383edb8,0,1,3,4),
(0x5d55d45d3db98407a2,1,2,4,5),
(0xde1de08fddc3dc28b2,0,1,3,4),
(0x8fcde3de28aedc7dc6,1,2,4,5),
(0x8ea8f8902882dcbdca,0,1,3,4),
(0x8ea8f89028868a78bc,0,1,3,4),
(0x9059078e6dcddcc87c,1,2,4,5),
(0x9059078e68c38c6884,1,2,4,5),
(0x8edde4904888dce8c1,0,1,3,4),
(0x8edde490488ddd1dd0,0,1,3,4),
(0x903de58eb8bedd2887,1,2,4,5),
(0x903de58ebdd5dd488c,1,2,4,5),
(0x5d25d15d0dd78dcdd6,0,1,4,5),
(0x5d85d75d6dd98d2dd8,1,2,3,4),
(0x746745744ddcddbdda,0,1,4,5),
(0x749748747ddfddeddd,1,2,3,4),
(0xdeededdecde8de7de6,1,2,4,5),
(0xdffdfedfddf9df8df7,1,2,4,5),
(0x92e92d92c927923921,1,2,3,4),
(0x92e92d92c927923922,1,2,3,4),
(0xe13e12e11e0ae09e08,1,2,3,4),
(0xe13e12e11e10e0fe0e,1,2,3,4),
(0xe1ae19e18e14923921,0,2,3,4),
(0xe1ae19e23e21e20e1f,0,2,3,4),
(0xe37e36e35e34e33e32,0,1,3,4),
(0xe41e40e3fe3be3ae39,0,1,3,4),
(0xe48e47e46bf9bf6e42,0,1,3,4),
(0x9a59a7e4e99ae4ae49,1,2,3,4),
(0x9a7e4ee4fe4c99ae4a,0,1,4,5),
(0xc10c0fe52994993e50,0,2,3,4),
(0xe58e57e56994999998,1,2,3,4),
(0x9e29e1e5bbfcbfbe59,1,2,3,4),
(0x9e29e1e5bbfcbfbbfa,1,2,3,4),
(0x9eb9ea9e9c05c04e5c,1,2,3,4),
(0x9eb9ea9e9e5fe5ee5d,1,2,3,4),
(0x9eb9ea9e9c05c04c03,1,2,3,4),
(0xe72e71e70e62e61e60,1,2,4,5),
(0xe72e71e70e68e67e66,1,2,4,5),
(0xe72e71e73e68e67e69,1,2,4,5),
(0xe72e71e73e62e61e6b,1,2,4,5),
(0x9eb9ea9e9e6ee6de6c,0,1,4,5),
(0xe86e85e84e76e75e74,0,1,3,4),
(0xe87e85e84e7ae75e74,0,1,3,4),
(0xe86e85e84e7ee7de7c,0,1,3,4),
(0xe87e85e84e7fe7de7c,0,1,3,4),
(0x9fd9fc9fbe82e81e80,0,1,3,4),
(0x9fd9fc9fbe8ae89e88,0,1,4,5),
(0x9fd9fc9fbc14c13c12,0,1,4,5),
(0x9fd9fc9fbe8bc13c12,0,1,4,5),
(0xe8ea0da0cc17c16c15,0,1,4,5),
(0xe8ea0da0ce8dc16c15,0,1,4,5),
(0xe94e93e92a2ba2aa24,0,1,4,5),
(0xe9be9aa38e96a2ce95,1,2,3,4),
(0xe9aa38a35e99e96a2c,0,1,4,5),
(0xe9ec22c21a25e9ca24,0,1,4,5),
(0xea5ea4ea3e9fc2bc2c,1,2,4,5),
(0xeaeeadeacea8ea7ea6,1,2,4,5),
(0xebbebaeb9eb6eb5eb7,1,2,4,5),
(0xeccecbecaec6ec5ec4,1,2,4,5),
(0xed3ecbecaaa3ed1aa1,1,2,4,5),
(0xac4ac3ac2aa2aa1aa0,0,1,4,5),
(0xac4ac3ac2aa3aa1aa0,0,1,4,5),
(0xedfedeedded6ed5ed4,0,1,4,5),
(0xedfedeeddedcedbeda,0,1,4,5),
(0xef0eefeeeeeaee9ee8,0,1,3,4),
(0xf01f00effefbefaef9,0,1,3,4)]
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
def c0_10 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r0_10 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_10 : expanded tab0 tbl0 c0_10 = r0_10 := by decide +kernel
def c0_11 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r0_11 : List Nat := List.map unfoldDeck [0xdeededdecde8de7de6]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_11 : expanded tab0 tbl0 c0_11 = r0_11 := by decide +kernel
def c0_12 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r0_12 : List Nat := List.map unfoldDeck [0xdffdfedfddf9df8df7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_12 : expanded tab0 tbl0 c0_12 = r0_12 := by decide +kernel
def c0_13 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r0_13 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_13 : expanded tab0 tbl0 c0_13 = r0_13 := by decide +kernel
def c0_20 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r0_20 : List Nat := List.map unfoldDeck [0x91391291190a909908]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_20 : expanded tab0 tbl0 c0_20 = r0_20 := by decide +kernel
def c0_21 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r0_21 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_21 : expanded tab0 tbl0 c0_21 = r0_21 := by decide +kernel
def c0_22 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r0_22 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_22 : expanded tab0 tbl0 c0_22 = r0_22 := by decide +kernel
def c0_23 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r0_23 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_23 : expanded tab0 tbl0 c0_23 = r0_23 := by decide +kernel
def c0_24 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r0_24 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_24 : expanded tab0 tbl0 c0_24 = r0_24 := by decide +kernel
def c0_25 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r0_25 : List Nat := List.map unfoldDeck [0xe13e12e11e0ae09e08,0xe13e12e11e10e0fe0e]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_25 : expanded tab0 tbl0 c0_25 = r0_25 := by decide +kernel
def c0_29 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r0_29 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_29 : expanded tab0 tbl0 c0_29 = r0_29 := by decide +kernel
def c0_30 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r0_30 : List Nat := List.map unfoldDeck [0x92e92d92c927923921,0x92e92d92c927922921,0x92e92d92c923922921,0x92e92d92c927923922]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_30 : expanded tab0 tbl0 c0_30 = r0_30 := by decide +kernel
def c0_31 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r0_31 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_31 : expanded tab0 tbl0 c0_31 = r0_31 := by decide +kernel
def c0_32 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r0_32 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_32 : expanded tab0 tbl0 c0_32 = r0_32 := by decide +kernel
def c0_33 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r0_33 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_33 : expanded tab0 tbl0 c0_33 = r0_33 := by decide +kernel
def c0_34 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r0_34 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_34 : expanded tab0 tbl0 c0_34 = r0_34 := by decide +kernel
def c0_36 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r0_36 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_36 : expanded tab0 tbl0 c0_36 = r0_36 := by decide +kernel
def c0_37 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r0_37 : List Nat := List.map unfoldDeck [0xe1ae19e18e14923921]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_37 : expanded tab0 tbl0 c0_37 = r0_37 := by decide +kernel
def c0_38 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r0_38 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_38 : expanded tab0 tbl0 c0_38 = r0_38 := by decide +kernel
def c0_39 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r0_39 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_39 : expanded tab0 tbl0 c0_39 = r0_39 := by decide +kernel
def c0_46 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r0_46 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_46 : expanded tab0 tbl0 c0_46 = r0_46 := by decide +kernel
def c0_47 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r0_47 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_47 : expanded tab0 tbl0 c0_47 = r0_47 := by decide +kernel
def c0_48 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r0_48 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_48 : expanded tab0 tbl0 c0_48 = r0_48 := by decide +kernel
def c0_52 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r0_52 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_52 : expanded tab0 tbl0 c0_52 = r0_52 := by decide +kernel
def c0_53 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r0_53 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_53 : expanded tab0 tbl0 c0_53 = r0_53 := by decide +kernel
def c0_54 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r0_54 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_54 : expanded tab0 tbl0 c0_54 = r0_54 := by decide +kernel
def c0_55 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r0_55 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_55 : expanded tab0 tbl0 c0_55 = r0_55 := by decide +kernel
def c0_57 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r0_57 : List Nat := List.map unfoldDeck [0xe1ae19e23e21e20e1f]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_57 : expanded tab0 tbl0 c0_57 = r0_57 := by decide +kernel
def c0_58 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r0_58 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_58 : expanded tab0 tbl0 c0_58 = r0_58 := by decide +kernel
def c0_59 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r0_59 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_59 : expanded tab0 tbl0 c0_59 = r0_59 := by decide +kernel
def c0_63 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r0_63 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_63 : expanded tab0 tbl0 c0_63 = r0_63 := by decide +kernel
def c0_64 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r0_64 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_64 : expanded tab0 tbl0 c0_64 = r0_64 := by decide +kernel
def c0_66 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r0_66 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_66 : expanded tab0 tbl0 c0_66 = r0_66 := by decide +kernel
def c0_67 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r0_67 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_67 : expanded tab0 tbl0 c0_67 = r0_67 := by decide +kernel
def c0_69 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r0_69 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j0_69 : expanded tab0 tbl0 c0_69 = r0_69 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done0 := [r0_10,r0_11,r0_12,r0_13,r0_20,r0_21,r0_22,r0_23,r0_24,r0_25,r0_29,r0_30,r0_31,r0_32,r0_33,r0_34,r0_36,r0_37,r0_38,r0_39,r0_46,r0_47,r0_48,r0_52,r0_53,r0_54,r0_55,r0_57,r0_58,r0_59,r0_63,r0_64,r0_66,r0_67,r0_69].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front0 : census tab0 tbl0 choices = done0 := by
  have eq : choices = [c0_10,c0_11,c0_12,c0_13,c0_20,c0_21,c0_22,c0_23,c0_24,c0_25,c0_29,c0_30,c0_31,c0_32,c0_33,c0_34,c0_36,c0_37,c0_38,c0_39,c0_46,c0_47,c0_48,c0_52,c0_53,c0_54,c0_55,c0_57,c0_58,c0_59,c0_63,c0_64,c0_66,c0_67,c0_69] := by rfl
  unfold census done0
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j0_10,j0_11,j0_12,j0_13,j0_20,j0_21,j0_22,j0_23,j0_24,j0_25,j0_29,j0_30,j0_31,j0_32,j0_33,j0_34,j0_36,j0_37,j0_38,j0_39,j0_46,j0_47,j0_48,j0_52,j0_53,j0_54,j0_55,j0_57,j0_58,j0_59,j0_63,j0_64,j0_66,j0_67,j0_69]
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
def c1_10 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r1_10 : List Nat := List.map unfoldDeck [0xe37e36e35e34e33e32]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_10 : expanded tab1 tbl1 c1_10 = r1_10 := by decide +kernel
def c1_11 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r1_11 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_11 : expanded tab1 tbl1 c1_11 = r1_11 := by decide +kernel
def c1_12 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r1_12 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_12 : expanded tab1 tbl1 c1_12 = r1_12 := by decide +kernel
def c1_13 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r1_13 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_13 : expanded tab1 tbl1 c1_13 = r1_13 := by decide +kernel
def c1_20 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r1_20 : List Nat := List.map unfoldDeck [0xe41e40e3fe3be3ae39]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_20 : expanded tab1 tbl1 c1_20 = r1_20 := by decide +kernel
def c1_21 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r1_21 : List Nat := List.map unfoldDeck [0xe48e47e46bf9bf6e42]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_21 : expanded tab1 tbl1 c1_21 = r1_21 := by decide +kernel
def c1_22 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r1_22 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_22 : expanded tab1 tbl1 c1_22 = r1_22 := by decide +kernel
def c1_23 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r1_23 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_23 : expanded tab1 tbl1 c1_23 = r1_23 := by decide +kernel
def c1_24 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r1_24 : List Nat := List.map unfoldDeck [0x9be9bf9bdbf796ebf6,0x9be9bf9bdbf9974bf8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_24 : expanded tab1 tbl1 c1_24 = r1_24 := by decide +kernel
def c1_25 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r1_25 : List Nat := List.map unfoldDeck [0xc02c01c00bfcbfbbfa,0xc02c01c00994999998]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_25 : expanded tab1 tbl1 c1_25 = r1_25 := by decide +kernel
def c1_29 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r1_29 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_29 : expanded tab1 tbl1 c1_29 = r1_29 := by decide +kernel
def c1_30 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r1_30 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_30 : expanded tab1 tbl1 c1_30 = r1_30 := by decide +kernel
def c1_31 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r1_31 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_31 : expanded tab1 tbl1 c1_31 = r1_31 := by decide +kernel
def c1_32 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r1_32 : List Nat := List.map unfoldDeck [0xc10c0fe52994993e50,0xc0ec0dc0cc05c04c03,0xc11c10c0f994999998]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_32 : expanded tab1 tbl1 c1_32 = r1_32 := by decide +kernel
def c1_33 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r1_33 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_33 : expanded tab1 tbl1 c1_33 = r1_33 := by decide +kernel
def c1_34 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r1_34 : List Nat := List.map unfoldDeck [0x9de9dd9dcc05c04c03,0x9de9dd9dcbfcbfbbfa]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_34 : expanded tab1 tbl1 c1_34 = r1_34 := by decide +kernel
def c1_36 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r1_36 : List Nat := List.map unfoldDeck [0x9a59a49a3994993992,0x9a59a79a699a999998,0x9a59a7e4e99ae4ae49,0x9a7e4ee4fe4c99ae4a]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_36 : expanded tab1 tbl1 c1_36 = r1_36 := by decide +kernel
def c1_37 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r1_37 : List Nat := List.map unfoldDeck [0xe58e57e56994999998]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_37 : expanded tab1 tbl1 c1_37 = r1_37 := by decide +kernel
def c1_38 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r1_38 : List Nat := List.map unfoldDeck [0x9e29e1e5bbfcbfbe59,0x9e29e1e5bbfcbfbbfa]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_38 : expanded tab1 tbl1 c1_38 = r1_38 := by decide +kernel
def c1_39 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r1_39 : List Nat := List.map unfoldDeck [0x9eb9ea9e9c05c04e5c,0x9eb9ea9e9e5fe5ee5d,0x9eb9ea9e9c05c04c03]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_39 : expanded tab1 tbl1 c1_39 = r1_39 := by decide +kernel
def c1_46 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r1_46 : List Nat := List.map unfoldDeck [0x9be9bf9bd9b59b39b2,0x9be9bf9bd9bb9b99b8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_46 : expanded tab1 tbl1 c1_46 = r1_46 := by decide +kernel
def c1_47 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r1_47 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_47 : expanded tab1 tbl1 c1_47 = r1_47 := by decide +kernel
def c1_48 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r1_48 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_48 : expanded tab1 tbl1 c1_48 = r1_48 := by decide +kernel
def c1_52 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r1_52 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_52 : expanded tab1 tbl1 c1_52 = r1_52 := by decide +kernel
def c1_53 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r1_53 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_53 : expanded tab1 tbl1 c1_53 = r1_53 := by decide +kernel
def c1_54 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r1_54 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_54 : expanded tab1 tbl1 c1_54 = r1_54 := by decide +kernel
def c1_55 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r1_55 : List Nat := List.map unfoldDeck [0x9de9dd9dc9c99d49d9,0x9de9dd9dc9c99c09d9,0x9de9dd9dc9d49c09d9,0x9de9dd9dc9db9da9d3,0x9de9dd9dc9d59d49d3,0x9de9dd9dc9db9c79d3,0x9de9dd9dc9da9c79d3,0x9de9dd9dc9c99d49c0,0x9de9dd9dc9db9da9c7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_55 : expanded tab1 tbl1 c1_55 = r1_55 := by decide +kernel
def c1_57 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r1_57 : List Nat := List.map unfoldDeck [0x9cf9ce9cd9c69c29c0,0x9cf9ce9cd9c69c19c0,0x9cf9ce9cd9c29c19c0,0x9d29d19d09c99c89c7,0x9cf9ce9cd9c69c29c1]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_57 : expanded tab1 tbl1 c1_57 = r1_57 := by decide +kernel
def c1_58 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r1_58 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_58 : expanded tab1 tbl1 c1_58 = r1_58 := by decide +kernel
def c1_59 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r1_59 : List Nat := List.map unfoldDeck [0x9eb9ea9e99d59d49d3,0x9eb9ea9e99e89e79e6]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_59 : expanded tab1 tbl1 c1_59 = r1_59 := by decide +kernel
def c1_63 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r1_63 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_63 : expanded tab1 tbl1 c1_63 = r1_63 := by decide +kernel
def c1_64 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r1_64 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_64 : expanded tab1 tbl1 c1_64 = r1_64 := by decide +kernel
def c1_66 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r1_66 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_66 : expanded tab1 tbl1 c1_66 = r1_66 := by decide +kernel
def c1_67 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r1_67 : List Nat := List.map unfoldDeck [0x9eb9ea9e99ee9ed9ec,0x9eb9ea9e99f19f09ef]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_67 : expanded tab1 tbl1 c1_67 = r1_67 := by decide +kernel
def c1_69 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r1_69 : List Nat := List.map unfoldDeck [0x9eb9ea9e9e6ee6de6c,0xe72e71e70e62e61e60,0xe72e71e70e68e67e66,0xe72e71e73e68e67e69,0xe72e71e73e62e61e6b]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j1_69 : expanded tab1 tbl1 c1_69 = r1_69 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done1 := [r1_10,r1_11,r1_12,r1_13,r1_20,r1_21,r1_22,r1_23,r1_24,r1_25,r1_29,r1_30,r1_31,r1_32,r1_33,r1_34,r1_36,r1_37,r1_38,r1_39,r1_46,r1_47,r1_48,r1_52,r1_53,r1_54,r1_55,r1_57,r1_58,r1_59,r1_63,r1_64,r1_66,r1_67,r1_69].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front1 : census tab1 tbl1 choices = done1 := by
  have eq : choices = [c1_10,c1_11,c1_12,c1_13,c1_20,c1_21,c1_22,c1_23,c1_24,c1_25,c1_29,c1_30,c1_31,c1_32,c1_33,c1_34,c1_36,c1_37,c1_38,c1_39,c1_46,c1_47,c1_48,c1_52,c1_53,c1_54,c1_55,c1_57,c1_58,c1_59,c1_63,c1_64,c1_66,c1_67,c1_69] := by rfl
  unfold census done1
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j1_10,j1_11,j1_12,j1_13,j1_20,j1_21,j1_22,j1_23,j1_24,j1_25,j1_29,j1_30,j1_31,j1_32,j1_33,j1_34,j1_36,j1_37,j1_38,j1_39,j1_46,j1_47,j1_48,j1_52,j1_53,j1_54,j1_55,j1_57,j1_58,j1_59,j1_63,j1_64,j1_66,j1_67,j1_69]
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
def c2_10 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r2_10 : List Nat := List.map unfoldDeck [0xe87e85e84e7ae75e74,0xe86e85e84e76e75e74,0xe87e85e84e7fe7de7c,0xe86e85e84e7ee7de7c,0x9fd9fc9fbe82e81e80]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_10 : expanded tab2 tbl2 c2_10 = r2_10 := by decide +kernel
def c2_11 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r2_11 : List Nat := List.map unfoldDeck [0x9fd9fc9fb9f49f39f2,0x9fd9fc9fb9fa9f99f8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_11 : expanded tab2 tbl2 c2_11 = r2_11 := by decide +kernel
def c2_12 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r2_12 : List Nat := List.map unfoldDeck [0x9fd9fc9fba009ff9fe,0x9fd9fc9fba03a02a01]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_12 : expanded tab2 tbl2 c2_12 = r2_12 := by decide +kernel
def c2_13 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r2_13 : List Nat := List.map unfoldDeck [0x9fd9fc9fbe8ae89e88,0x9fd9fc9fbe8bc13c12,0x9fd9fc9fbc14c13c12]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_13 : expanded tab2 tbl2 c2_13 = r2_13 := by decide +kernel
def c2_20 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r2_20 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_20 : expanded tab2 tbl2 c2_20 = r2_20 := by decide +kernel
def c2_21 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r2_21 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_21 : expanded tab2 tbl2 c2_21 = r2_21 := by decide +kernel
def c2_22 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r2_22 : List Nat := List.map unfoldDeck [0xe8ea0da0ce8dc16c15,0xe8ea0da0cc17c16c15]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_22 : expanded tab2 tbl2 c2_22 = r2_22 := by decide +kernel
def c2_23 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r2_23 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_23 : expanded tab2 tbl2 c2_23 = r2_23 := by decide +kernel
def c2_24 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r2_24 : List Nat := List.map unfoldDeck [0xa23a22a21a00a06a04,0xa23a22a21a00a05a04,0xa23a22a21a06a05a04,0xa23a22a21a09a08a07,0xa23a22a21a099ffa07,0xa23a22a21a089ffa07,0xa23a22a21a009ff9fe,0xa23a22a21a09a089ff,0xa23a22a21a00a06a05]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_24 : expanded tab2 tbl2 c2_24 = r2_24 := by decide +kernel
def c2_25 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r2_25 : List Nat := List.map unfoldDeck [0xa23a22a21c14c13c12,0xa23a22a21c17c16c15]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_25 : expanded tab2 tbl2 c2_25 = r2_25 := by decide +kernel
def c2_29 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r2_29 : List Nat := List.map unfoldDeck [0xa1aa19a18a0ea06a07,0xa1da1ca1ba17a08a12,0xa1da1ca1ba17a13a12,0xa1da1ca1ba08a13a12,0xa1da1ca1ba17a08a13]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_29 : expanded tab2 tbl2 c2_29 = r2_29 := by decide +kernel
def c2_30 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r2_30 : List Nat := List.map unfoldDeck [0xe94e93e92a2ba2aa24]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_30 : expanded tab2 tbl2 c2_30 = r2_30 := by decide +kernel
def c2_31 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r2_31 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_31 : expanded tab2 tbl2 c2_31 = r2_31 := by decide +kernel
def c2_32 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r2_32 : List Nat := List.map unfoldDeck [0xc20c1fc1ec14c13c12,0xc23c22c21a2ba2aa24,0xe9ec22c21a25e9ca24]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_32 : expanded tab2 tbl2 c2_32 = r2_32 := by decide +kernel
def c2_33 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r2_33 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_33 : expanded tab2 tbl2 c2_33 = r2_33 := by decide +kernel
def c2_34 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r2_34 : List Nat := List.map unfoldDeck [0xc29c28c27c17c16c15,0xc29c28c27a2ba2aa24]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_34 : expanded tab2 tbl2 c2_34 = r2_34 := by decide +kernel
def c2_36 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r2_36 : List Nat := List.map unfoldDeck [0xa37a36a35a26a25a24,0xa39a38a35a2ca2ba2a,0xe9be9aa38e96a2ce95,0xe9aa38a35e99e96a2c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_36 : expanded tab2 tbl2 c2_36 = r2_36 := by decide +kernel
def c2_37 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r2_37 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_37 : expanded tab2 tbl2 c2_37 = r2_37 := by decide +kernel
def c2_38 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r2_38 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_38 : expanded tab2 tbl2 c2_38 = r2_38 := by decide +kernel
def c2_39 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r2_39 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_39 : expanded tab2 tbl2 c2_39 = r2_39 := by decide +kernel
def c2_46 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r2_46 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_46 : expanded tab2 tbl2 c2_46 = r2_46 := by decide +kernel
def c2_47 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r2_47 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_47 : expanded tab2 tbl2 c2_47 = r2_47 := by decide +kernel
def c2_48 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r2_48 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_48 : expanded tab2 tbl2 c2_48 = r2_48 := by decide +kernel
def c2_52 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r2_52 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_52 : expanded tab2 tbl2 c2_52 = r2_52 := by decide +kernel
def c2_53 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r2_53 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_53 : expanded tab2 tbl2 c2_53 = r2_53 := by decide +kernel
def c2_54 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r2_54 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_54 : expanded tab2 tbl2 c2_54 = r2_54 := by decide +kernel
def c2_55 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r2_55 : List Nat := List.map unfoldDeck [0xa74a73a75c2ba54c2a,0xa74a73a75c2da5ac2c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_55 : expanded tab2 tbl2 c2_55 = r2_55 := by decide +kernel
def c2_57 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r2_57 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_57 : expanded tab2 tbl2 c2_57 = r2_57 := by decide +kernel
def c2_58 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r2_58 : List Nat := List.map unfoldDeck [0xea5ea4ea3e9fc2bc2c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_58 : expanded tab2 tbl2 c2_58 = r2_58 := by decide +kernel
def c2_59 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r2_59 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_59 : expanded tab2 tbl2 c2_59 = r2_59 := by decide +kernel
def c2_63 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r2_63 : List Nat := List.map unfoldDeck [0xa74a73a75a6ba6aa68,0xa74a73a75a71a70a6e]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_63 : expanded tab2 tbl2 c2_63 = r2_63 := by decide +kernel
def c2_64 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r2_64 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_64 : expanded tab2 tbl2 c2_64 = r2_64 := by decide +kernel
def c2_66 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r2_66 : List Nat := List.map unfoldDeck [0xeaeeadeacea8ea7ea6]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_66 : expanded tab2 tbl2 c2_66 = r2_66 := by decide +kernel
def c2_67 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r2_67 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_67 : expanded tab2 tbl2 c2_67 = r2_67 := by decide +kernel
def c2_69 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r2_69 : List Nat := List.map unfoldDeck [0xebbebaeb9eb6eb5eb7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j2_69 : expanded tab2 tbl2 c2_69 = r2_69 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done2 := [r2_10,r2_11,r2_12,r2_13,r2_20,r2_21,r2_22,r2_23,r2_24,r2_25,r2_29,r2_30,r2_31,r2_32,r2_33,r2_34,r2_36,r2_37,r2_38,r2_39,r2_46,r2_47,r2_48,r2_52,r2_53,r2_54,r2_55,r2_57,r2_58,r2_59,r2_63,r2_64,r2_66,r2_67,r2_69].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front2 : census tab2 tbl2 choices = done2 := by
  have eq : choices = [c2_10,c2_11,c2_12,c2_13,c2_20,c2_21,c2_22,c2_23,c2_24,c2_25,c2_29,c2_30,c2_31,c2_32,c2_33,c2_34,c2_36,c2_37,c2_38,c2_39,c2_46,c2_47,c2_48,c2_52,c2_53,c2_54,c2_55,c2_57,c2_58,c2_59,c2_63,c2_64,c2_66,c2_67,c2_69] := by rfl
  unfold census done2
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j2_10,j2_11,j2_12,j2_13,j2_20,j2_21,j2_22,j2_23,j2_24,j2_25,j2_29,j2_30,j2_31,j2_32,j2_33,j2_34,j2_36,j2_37,j2_38,j2_39,j2_46,j2_47,j2_48,j2_52,j2_53,j2_54,j2_55,j2_57,j2_58,j2_59,j2_63,j2_64,j2_66,j2_67,j2_69]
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
def c3_10 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r3_10 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_10 : expanded tab3 tbl3 c3_10 = r3_10 := by decide +kernel
def c3_11 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r3_11 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_11 : expanded tab3 tbl3 c3_11 = r3_11 := by decide +kernel
def c3_12 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r3_12 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_12 : expanded tab3 tbl3 c3_12 = r3_12 := by decide +kernel
def c3_13 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r3_13 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_13 : expanded tab3 tbl3 c3_13 = r3_13 := by decide +kernel
def c3_20 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r3_20 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_20 : expanded tab3 tbl3 c3_20 = r3_20 := by decide +kernel
def c3_21 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r3_21 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_21 : expanded tab3 tbl3 c3_21 = r3_21 := by decide +kernel
def c3_22 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r3_22 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_22 : expanded tab3 tbl3 c3_22 = r3_22 := by decide +kernel
def c3_23 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r3_23 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_23 : expanded tab3 tbl3 c3_23 = r3_23 := by decide +kernel
def c3_24 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r3_24 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_24 : expanded tab3 tbl3 c3_24 = r3_24 := by decide +kernel
def c3_25 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r3_25 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_25 : expanded tab3 tbl3 c3_25 = r3_25 := by decide +kernel
def c3_29 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r3_29 : List Nat := List.map unfoldDeck [0xeccecbecaec6ec5ec4]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_29 : expanded tab3 tbl3 c3_29 = r3_29 := by decide +kernel
def c3_30 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r3_30 : List Nat := List.map unfoldDeck [0xed3ecbecaaa3ed1aa1]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_30 : expanded tab3 tbl3 c3_30 = r3_30 := by decide +kernel
def c3_31 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r3_31 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_31 : expanded tab3 tbl3 c3_31 = r3_31 := by decide +kernel
def c3_32 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r3_32 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_32 : expanded tab3 tbl3 c3_32 = r3_32 := by decide +kernel
def c3_33 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r3_33 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_33 : expanded tab3 tbl3 c3_33 = r3_33 := by decide +kernel
def c3_34 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r3_34 : List Nat := List.map unfoldDeck [0xedfedeedded6ed5ed4,0xedfedeeddedcedbeda]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_34 : expanded tab3 tbl3 c3_34 = r3_34 := by decide +kernel
def c3_36 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r3_36 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_36 : expanded tab3 tbl3 c3_36 = r3_36 := by decide +kernel
def c3_37 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r3_37 : List Nat := List.map unfoldDeck [0xac4ac3ac2aa3aa2aa0,0xac4ac3ac2aa3aa1aa0,0xac4ac3ac2aa2aa1aa0,0xac4ac3ac2aa3aa2aa1]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_37 : expanded tab3 tbl3 c3_37 = r3_37 := by decide +kernel
def c3_38 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r3_38 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_38 : expanded tab3 tbl3 c3_38 = r3_38 := by decide +kernel
def c3_39 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r3_39 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_39 : expanded tab3 tbl3 c3_39 = r3_39 := by decide +kernel
def c3_46 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r3_46 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_46 : expanded tab3 tbl3 c3_46 = r3_46 := by decide +kernel
def c3_47 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r3_47 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_47 : expanded tab3 tbl3 c3_47 = r3_47 := by decide +kernel
def c3_48 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r3_48 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_48 : expanded tab3 tbl3 c3_48 = r3_48 := by decide +kernel
def c3_52 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r3_52 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_52 : expanded tab3 tbl3 c3_52 = r3_52 := by decide +kernel
def c3_53 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r3_53 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_53 : expanded tab3 tbl3 c3_53 = r3_53 := by decide +kernel
def c3_54 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r3_54 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_54 : expanded tab3 tbl3 c3_54 = r3_54 := by decide +kernel
def c3_55 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r3_55 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_55 : expanded tab3 tbl3 c3_55 = r3_55 := by decide +kernel
def c3_57 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r3_57 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_57 : expanded tab3 tbl3 c3_57 = r3_57 := by decide +kernel
def c3_58 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r3_58 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_58 : expanded tab3 tbl3 c3_58 = r3_58 := by decide +kernel
def c3_59 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r3_59 : List Nat := List.map unfoldDeck [0xef0eefeeeeeaee9ee8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_59 : expanded tab3 tbl3 c3_59 = r3_59 := by decide +kernel
def c3_63 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r3_63 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_63 : expanded tab3 tbl3 c3_63 = r3_63 := by decide +kernel
def c3_64 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r3_64 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_64 : expanded tab3 tbl3 c3_64 = r3_64 := by decide +kernel
def c3_66 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r3_66 : List Nat := List.map unfoldDeck [0xadaad9ad8ad1ad0acf]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_66 : expanded tab3 tbl3 c3_66 = r3_66 := by decide +kernel
def c3_67 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r3_67 : List Nat := List.map unfoldDeck [0xf01f00effefbefaef9]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_67 : expanded tab3 tbl3 c3_67 = r3_67 := by decide +kernel
def c3_69 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r3_69 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j3_69 : expanded tab3 tbl3 c3_69 = r3_69 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done3 := [r3_10,r3_11,r3_12,r3_13,r3_20,r3_21,r3_22,r3_23,r3_24,r3_25,r3_29,r3_30,r3_31,r3_32,r3_33,r3_34,r3_36,r3_37,r3_38,r3_39,r3_46,r3_47,r3_48,r3_52,r3_53,r3_54,r3_55,r3_57,r3_58,r3_59,r3_63,r3_64,r3_66,r3_67,r3_69].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front3 : census tab3 tbl3 choices = done3 := by
  have eq : choices = [c3_10,c3_11,c3_12,c3_13,c3_20,c3_21,c3_22,c3_23,c3_24,c3_25,c3_29,c3_30,c3_31,c3_32,c3_33,c3_34,c3_36,c3_37,c3_38,c3_39,c3_46,c3_47,c3_48,c3_52,c3_53,c3_54,c3_55,c3_57,c3_58,c3_59,c3_63,c3_64,c3_66,c3_67,c3_69] := by rfl
  unfold census done3
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j3_10,j3_11,j3_12,j3_13,j3_20,j3_21,j3_22,j3_23,j3_24,j3_25,j3_29,j3_30,j3_31,j3_32,j3_33,j3_34,j3_36,j3_37,j3_38,j3_39,j3_46,j3_47,j3_48,j3_52,j3_53,j3_54,j3_55,j3_57,j3_58,j3_59,j3_63,j3_64,j3_66,j3_67,j3_69]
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
def c5_10 : Choice := choices.getD 0 ⟨(0,0,0,0),0,0⟩
def r5_10 : List Nat := List.map unfoldDeck [0xb809b09a015001000,0x9d09b09a040001000,0xba0b909a044043006,0x9d09b09a042007006,0xbc09b0bb042007047,0xa90a70a601a01904a,0xa50a00a601300e04b,0xbe0bd0a704c01f04b,0xa90a70a602001f04b,0xb20af09e03102f008,0xa009f09e015013008,0xa10a009f01500e008,0xa10a009e01500e008,0xa109f09e01500e008,0xa009f09e01500e008,0xa50a009f01300e008,0xa50a009e01300e008,0xa509f09e01300e008,0xa009f09e01300e008,0xa50a009f013024008,0xa50a009f00e024008,0xa10a009f015009008,0xa40a209e015009008,0xa10a009e015009008,0xa409f09e015009008,0xa109f09e015009008,0xa009f09e015009008,0xa50a009f013009008,0xa50a009e013009008,0xa509f09e013009008,0xa009f09e013009008,0xa50a009f00e009008,0xa10a009f00e009008,0xa50a009e00e009008,0xa10a009e00e009008,0xa509f09e00e009008,0xa109f09e00e009008,0xa009f09e00e009008,0xa50a009f024009008,0xbf09f09e04f009008,0x9d09f09e04f009008,0x9d09f09e042009008,0xc20c10c0053052051,0xa90a70c301a024019,0xc60c50c405a059058,0xa009f09e015013009,0xa10a009f01500e009,0xa10a009e01500e009,0xa109f09e01500e009,0xa009f09e01500e009,0xa50a00aa01300e009,0xa50a009f01300e009,0xa50aa09f01300e009,0xa00aa09f01300e009,0xa50a009e01300e009,0xa509f09e01300e009,0xa009f09e01300e009,0xa50a00aa013024009,0xa50a009f013024009,0xa50aa09f013024009,0xa00aa09f013024009,0xa50a00aa00e024009,0xa50a009f00e024009,0xa50aa09f00e024009,0xa00aa09f00e024009,0xc80c70c105f05e052,0xa90ca0c9020063062,0xd00d40ab071077025,0xaf0ad0ab02f06802d,0xac0a10ab02e01502d,0xd00d40abc2fc2e02d,0xcb0aa0ab06602402d,0xac0aa0ab02e02402d,0xc6c4dc4c05ac31c30,0xc4fc4e0ccc35c34069,0xce0cd0cc06b06a069,0xb20af0cf03102f06f,0xac0c70cf02605e06f,0xac0c70cf02ec39c38,0xcbc500b0c3bc3a030,0xb20af0b102903c030,0xb20af0b002903c030,0xb20b10b002903c030,0xaf0b10b002903c030,0xd00b10b007103c030,0xa50b10b001303c030,0xcbc500b0066c3d035,0xb20af0b102f03f035,0xb20af0b002f03f035,0xb20b10b002f03f035,0xaf0b10b002f03f035,0xb2c510d1031c3fc3e,0xb2c510d1036c41073,0xac0a10d102e015073,0xd40d30d2077076075,0xa50a00aa01300e024,0xa50a009f01300e024,0xa50aa09f01300e024,0xa00aa09f01300e024,0xa50a00b301300e024,0xa50b40b301300e024,0xd60d30d507c07607b,0xa50a00d701300e07f,0xa50a00a601300e07f,0xa009f09e01501300e,0xdf14d14c096c43c42,0xb20af0b103602903c,0xb20af0b003602903c,0xb20b10b003602903c,0xaf0b10b003602903c,0xac0b70b102e08103c,0xb20af0b103102f03f,0xb20af0b003102f03f,0xb20b10b003102f03f,0xaf0b10b003102f03f,0x1571560dec45c44094,0x15014f14ec48c47c46,0x155154153c4bc4ac49]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_10 : expanded tab5 tbl5 c5_10 = r5_10 := by decide +kernel
def c5_11 : Choice := choices.getD 1 ⟨(0,0,0,0),0,0⟩
def r5_11 : List Nat := List.map unfoldDeck [0xa90ca0c9c54c53c52,0xa90ca0c9c56c5519e,0xc20c10c00f20f10f0,0x1461451440f20f10f0,0xc20c10c00f80f70f6,0x1461451440f80f70f6,0xc20c10c00f80f70f9,0xd60d30d50fc0fb0fa,0x1491481470fc0fb0fa,0xa40a21470e10e5100,0xd60d30d5103101100,0xd60d30d5102101100,0x149148147102101100,0xa20b40b30ef0e10e0,0xa20b40b30ef0e50e0,0xa40a20b40e10e50e0,0xa40a20b30e10e50e0,0xa40b40b30e10e50e0,0xa20b40b30e10e50e0,0xa40a20b40e10ee0e0,0xa40a20b40e50ee0e0,0xa40a20b41071040e0,0xa40a20b31071040e0,0xa40b40b31071040e0,0xa20b40b31071040e0,0xda0b40b31071040e0,0xdd14b14a0ef0e40e0,0xa50a00b30ef0e40e0,0xa50b40b30ef0e40e0,0xa20b40b30ef0e40e0,0xa40a20b40e10e40e0,0xa40a20b30e10e40e0,0xa40b40b30e10e40e0,0xa20b40b30e10e40e0,0xa40a20b40e50e40e0,0xa40a20b30e50e40e0,0xa40b40b30e50e40e0,0xa20b40b30e50e40e0,0xa40a20b40ee0e40e0,0xa40a20b41040e40e0,0xa40a20b31040e40e0,0xa40b40b31040e40e0,0xa50b40b31040e40e0,0xa20b40b31040e40e0,0xda0b40b31040e40e0,0x1460b40b30f80e40e0,0xa40a20b41091080e2,0xa40a20b31091080e2,0xa40b40b31091080e2,0xa20b40b31091080e2,0xda0b40b31091080e2,0xdd14b14a0ef10ac57,0xba0b909a1a5c59c58,0xba0b909ac5cc5bc5a,0xc72c71c70c5fc5ec5d,0xc72c71c701f91f812e,0xa20b40b30ef0e10e4,0xa20b40b30ef0e50e4,0xa40a20b40e10e50e4,0xa40a20b30e10e50e4,0xa40b40b30e10e50e4,0xa20b40b30e10e50e4,0xa40a20b40e10ee0e4,0xa40a20b40e50ee0e4,0xa50a00aa0e70e60e4,0xa50a00b30e70e60e4,0xa50b40b30e70e60e4,0xdb0b40b30e70e60e4,0xa50a00aa0e70e610a,0xdf14d14c10d10c10b,0xdf14d14c112111110,0xc75c74c73c65c64c63,0xc75c74c73137201200,0xd00b1c76131c6ac69,0xc770af0cfc6dc6c134,0x15014f14e115119113,0x15014f14e115114113,0xa40a20b40e3107104,0xa40a20d80e3107104,0xa40a20b30e3107104,0xa40b40b30e3107104,0xa20b40b30e3107104,0xa40a20b40e1109108,0xa40a20d80e1109108,0xa40a20b30e1109108,0xa40b40b30e1109108,0xa20b40b30e1109108,0xa109f09e0ed11a0ec,0xa40a20d90ed0e50ec,0xa40a209e0ed0e50ec,0xa409f09e0ed0e50ec,0xa109f09e0ed0e50ec,0x1521510dcc6f11a0ee,0x1521510dc0e10e50ee,0xa40a20b40e10e50ee,0xa40a209e0e10e50ee,0xa409f09e0e10e50ee,0xa20b40b30ef0e10e5,0xa40a20b40e11090e5,0xa40a20d80e11090e5,0xa40a209e0e11090e5,0xa40a20b30e11090e5,0xa40b40b30e11090e5,0xa20b40b30e11090e5,0x15515415311f12311d,0x15515415311f11e11d,0x1571560de126125124,0x1571560de12b12a129]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_11 : expanded tab5 tbl5 c5_11 = r5_11 := by decide +kernel
def c5_12 : Choice := choices.getD 2 ⟨(0,0,0,0),0,0⟩
def r5_12 : List Nat := List.map unfoldDeck [0x1521510dc21e21c218,0xbf09f09e21d21c218,0x1521510dc22222121a,0xbf09f09e22021f21a,0xa50a00aaca6ca5ca4,0xdf14d14c226224223,0xdf14d14c225224223,0xa50a00aa234242223,0xb50b40b3229228227,0xbf09f09e22021f22a,0xa50a00d721922822b,0xa50a00d722e22d22c,0xa50a00d721b22d22c,0x1521510dc21e23022f,0x1521510dc21eca72a5,0xdd14b14a219231228,0xa40a30a223323221c,0xdd14b14a21b235234,0xa109f09e238250221,0xa109f09ecaaca9ca8,0x1571560de238237236,0x15014f14e23b23a239,0xcb1cb015c249266251,0x15dcb3cb2257269254,0x1571560de23823723c,0x15515415323f23e23d,0xdd14b14a2b7caf231,0xdd14b14a241240231]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_12 : expanded tab5 tbl5 c5_12 = r5_12 := by decide +kernel
def c5_13 : Choice := choices.getD 3 ⟨(0,0,0,0),0,0⟩
def r5_13 : List Nat := List.map unfoldDeck [0xdf14d14c35e375346,0xdf14d14c348347346,0x1521510dc34b34a349,0xdd14b14a34e34f34c,0xdd14b14a34e34d34c,0x1521510dc352351350,0x155154153cceccdccc,0x155154153ccf3d1b2c,0x15515415334f3d1b2c,0x1571560de355354353,0x1571560decd2cd1cd0,0x1571560de35537f35b,0x1571560de34737f35b,0x15014f14eb2e3c9cd3,0x15014f14eb2e3c9356,0x1521510dc34b34a356,0x15014f14ecd6cd5cd4,0xdd14b14a359358357,0xdf14d14c35e375354,0xdf14d14ccd9cd8cd7]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_13 : expanded tab5 tbl5 c5_13 = r5_13 := by decide +kernel
def c5_20 : Choice := choices.getD 4 ⟨(0,0,0,0),0,0⟩
def r5_20 : List Nat := List.map unfoldDeck [0xc901e71e6c781a019e,0xc92c912820fb0fac7a,0x1c61c51c416e16d16c,0xaeb283c930f20f10f0,0x283c931d10f20f10f0,0x1d61bfc941f9104c7e,0x1d0c951ea0e1c801a8,0x1c91c81c7174173172,0x1cbc912820fc0fb0fa,0xc91282aec0fc0fb0fa,0x1c91cb1ca178101100,0x1cd1bb1ba17e17d17b,0x1cc1bb1ba0e70e617b,0x1cc1bb1ba0e612d17b,0x1eec961d31b0c820e0,0x1ce1c11cc0ee0e40e0,0x1bd1bc1cf10912c0e2,0x1bd1bc1cf1091080e2,0x1bd1d01bc12c1080e2,0x1bd1bc1cf12c1080e2,0x1d21d11c40f81830f7,0x283c93c97c840f20f1,0xc9ac99c981f41f31f2,0x1ce1bb1ba0e310712d,0x1d31bb1ba0e310712d,0x1ce1bb1ba0e310412d,0x1ce1bb1ba10710412d,0x1d71d51d410d10c10b,0x1d61d51d413010c10b,0xc9dc9cc9b1fc1fb1fa,0xc9e1c11d8c8c109200,0x1c31c11d80ef135134,0x1c31da1d812a135134,0x1d91d21d8183135134,0x1db1da1d812b12a135,0x1e91e8c9f1a51a4c8e,0x1de1dd1dc14018f13e,0x1d61ca1df131130178,0x1ce1bb1ba0e3107104,0x1bd1bc1cf10912c108,0x1bd1bc1e01940ed0ec,0x1d61bf1c21311300ee,0x1bd1bc1e1194197196,0x1bf1cf1e00ef0e10e5,0x1bd1bc1e01940ed12c,0x1db1da1e212b12a129,0x1e51e41e314119a13f,0x1d61d51c213113010c]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_20 : expanded tab5 tbl5 c5_20 = r5_20 := by decide +kernel
def c5_21 : Choice := choices.getD 5 ⟨(0,0,0,0),0,0⟩
def r5_21 : List Nat := List.map unfoldDeck [0xcb82821edcb426f26e,0x1bd1d01bc238237216,0x1bd1d01bc23824c216,0x1bd1d01bc23724c216,0x1d21e81e021d21c218,0x1e81e0aea21d21c218,0x2801d31ba225224223,0x1d31bb1ba217224223,0x1d31bb1ba217245223,0x1d31bb1ba240245223,0x1d31bb1ba224245223,0x1d31bb1ba224262223,0x1cd1c01bf2a422f227,0x1bd1d01bc24c230263,0x1cd1c01be25cae422a,0x1c01be1e122eae525d,0x1c11be1e12412ad25d,0xaed1cc1e721922822b,0x1cc1e71ca21922822b,0x1cd1c01bf25c2a422f,0x1bd1d01bc238237264,0x1bd1d01bc23824c230,0x1d31bb1ba265240245,0x1d31bb1ba217224245,0x1bd1d01bc23823724c,0x1c11be1e12332412ad,0x1bd1d027f238237236,0x1de1dd1dc249248251,0x1de1dd1dc268267251,0x1de1dd1dc249266251,0x1de1dd1dc248266251,0x2801d71e2249252251,0x1d71e227f257253254,0x1e51e41e326a269254,0x1e51e41e3257269254,0x1e51e41e3257255254,0x1e51e41e3269255254,0x1e51e41e3257269255,0x1eb283cb9272271cb6,0x1de1dd1dc26826726b,0x1de1dd1dc24926626b,0x1e51e41e326a26d26c,0x1e51e41e325726d26c,0x1de1dd1dc249248266]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_21 : expanded tab5 tbl5 c5_21 = r5_21 := by decide +kernel
def c5_22 : Choice := choices.getD 6 ⟨(0,0,0,0),0,0⟩
def r5_22 : List Nat := List.map unfoldDeck [0xcdfcde1efb5736d3c7,0x1c11be1e1362361360,0x1cd1c01bf365364363,0x1e51e41e334a357353,0x1e51e41e335c35a353,0x1e51e41e334a35a353,0x1e51e41e335735a353,0x1e51e41e335c35235b,0x1e51e41e335c34f35b,0x1e51e41e335234f35b,0x1f1ce1ce03d2372b56,0x1f1ce1ce0354372b56,0x1de1dd1dc34835f35d,0x1de1dd1dc35e35835d,0x1de1dd1dc35e35635d,0x1de1dd1dc35835635d,0x1e51e41e334a35735a,0x1de1dd1dc34835f351,0x1de1dd1dc34834e351,0x1de1dd1dc35f34e351,0x1e51e41e335c35234f,0x1de1dd1dc35e358356,0xcdfcde1efb5736d347,0x1de1dd1dc34835f34e]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_22 : expanded tab5 tbl5 c5_22 = r5_22 := by decide +kernel
def c5_23 : Choice := choices.getD 7 ⟨(0,0,0,0),0,0⟩
def r5_23 : List Nat := List.map unfoldDeck [0xb85b84b8316e16d16c,0xb84b83ca216e16d16c,0xb85b84b830f80f70f6,0xb84b83ca20f80f70f6,0xca3b82b81174173172,0xb82b81b80174173172,0xca3b82b81102101100,0xb82b81b80102101100,0x20a2092081f41f31f2,0x20a2092081f91f812e,0x20d20c20b1fc1fb1fa,0x20d20c20b137201200,0x21020f20e115114113,0x21321221111f11e11d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_23 : expanded tab5 tbl5 c5_23 = r5_23 := by decide +kernel
def c5_24 : Choice := choices.getD 8 ⟨(0,0,0,0),0,0⟩
def r5_24 : List Nat := List.map unfoldDeck [0xba1ba0b0dcc2cc1cc0,0xba0b0db0ccc2cc1cc0,0xba1ba0b0d22021f21a,0xba0b0db0c22021f21a,0x31b31f321226224223,0x31b31f321225224223,0x32031f31e229234223,0x32031f31e229242223,0x32031f31e234242223,0x32031f31e22422f227,0x32031f31e2a422f227,0xb0fb0eb9fcc5cc4cc3,0xb0eb9fb9ecc5cc4cc3,0xb0fb0eb9f21b22d22c,0xb0eb9fb9e21b22d22c,0x32031f31e229234242,0x3243233222332412ad,0x324323322238250221,0x324323322238232221,0x324323322250232221,0x31931831723f2f52f4,0x31931831623f2f52f4,0x31931731623f2f52f4,0x31831731623f2f52f4,0x319318317257253236,0x319318316257253236,0x319317316257253236,0x318317316257253236,0x325324318238237236,0x21020f20e23b23a239,0x31d31c31b2ff2fa239,0x31d31c31a2ff2fa239,0x31d31b31a2ff2fa239,0x31c31b31a2ff2fa239,0x21020f20e249248251,0x21020f20e249266251,0x21020f20e248266251,0x31d31c31b225252251,0x31d31c31a225252251,0x31d31b31a225252251,0x31c31b31a225252251,0x213212211257269254,0x213212211257255254,0x213212211269255254,0x32532431823823723c,0x213212211257269255,0x21321221123f23e23d,0x21020f20e249248266,0x324323322233241237,0x324323322238250232]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_24 : expanded tab5 tbl5 c5_24 = r5_24 := by decide +kernel
def c5_25 : Choice := choices.getD 9 ⟨(0,0,0,0),0,0⟩
def r5_25 : List Nat := List.map unfoldDeck [0x4ba31b31834d4a4346,0x4ba31b32a34d4a4346,0x4c3b874b849f366386,0x4ba31b3183883633c7,0x4ba31b32a3883633c7,0x4c3b874b83653a9387,0x4b7b864c639636c49e,0x21020f4beb5738a49e,0x2104b74b637d362360,0x4b7b864c638c3a6360,0x21020f4be35e349360,0x4bd4bc4bb4a638f4a4,0x4bd4bc4bb34e364363,0x31b3184be3d236138a,0x3283184be3d236138a,0x31b3184be3554ab349,0x3283184be3554ab349,0x4b94b83214a638f34c,0x4b94b821139038f34c,0x4b94b832139038f34c,0x4b94b832134e369368,0x4b94b832134e364368,0x4b94b8211365364368,0x4b94b8211369364368,0x4b94b8321369364368,0x4c14c04bfd20d1fd1e,0x4c14c04bf3624d54d8,0x4c14c04bf3524d54d8,0x4c34c231a3663e03df,0x4ba21221136534d35b,0x4c34c231a3a9371b0a,0x4ba21221149f388b56,0x4c14c04bf36234a361,0x4c14c04bf39a4af4ab,0x4bd4bc4bb4df4db364,0x4b94b832134e369364,0x2104b74b637d36237c,0x3254b74b637d36237c,0x3254b74b637d34a37c,0x3254b74b636234a37c,0x2104b74b634b39a399,0x3254b74b634b39a399,0x3194c74c6b0b36e3a6,0x3194c74c640840636c,0x4bd4bc4bb4df4db358,0x4bd4bc4bbd23d22d21,0x3254b74b637d36234a,0x3254b74b634b39a4af]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_25 : expanded tab5 tbl5 c5_25 = r5_25 := by decide +kernel
def c5_29 : Choice := choices.getD 10 ⟨(0,0,0,0),0,0⟩
def r5_29 : List Nat := List.map unfoldDeck [0xcbe2cc2eecba22d214,0x2d82d72d6234242223,0x2c52c42c226522f227,0x2c42c22c6233241263,0x2c72c22c6ae52a4263,0x2c52c42c32adae422a,0x2db2da2d922127425d,0x2ef2cecbf21521fcbc,0x2dd2dc2d62a0234242,0x2cb2ca2c924924822f,0x2cb2ca2c824924822f,0x2cb2c92c824924822f,0x2ca2c92c824924822f,0x2cb2ca2c924923122f,0x2cb2ca2c824923122f,0x2cb2c92c824923122f,0x2ca2c92c824923122f,0x2cb2ca2c924823122f,0x2cb2ca2c824823122f,0x2cb2c92c824823122f,0x2ca2c92c824823122f,0x2de2ca2c924023122f,0x2cf2c72c2ae52a422f,0x2ca2c92c22312a422f,0x2de2ca2c924023022f,0x2de2ca2c923123022f,0x2c52c42c32652adae4,0x2c42c32cd2412adae4,0x2e12e02df2a72a62a5,0x2d42d32ed21e241230,0x2d42d32ed21e240230,0x2d42d32ed241240230,0x2de2ca2c9240231230,0x2e32d62e225c277234,0x2c72c22c622eae52a4,0x2d42d32c421e2412ad,0x2d92e72e62b0250221,0x2e52d92e4238250221,0x2cb2e82d0249248251,0x2cb2d12d0249248251,0x2cb2e82d0249266251,0x2cb2e82d0248266251,0x2d22e92d1257269254,0x2d52d42d321e241254,0x2d52d42d121e241254,0x2d52d32d121e241254,0x2d42d32d121e241254,0x2d22e92d1257255254,0x2d22cb2d1257255254,0x2d22e92d1269255254,0x2d52d42d321e255254,0x2d52d42d121e255254,0x2d52d32d121e255254,0x2d42d32d121e255254,0x2d52d42d3241255254,0x2d52d42d1241255254,0x2d52d32d1241255254,0x2d42d32d1241255254,0x2d22e92d1257269255,0x2d52d42d321e241255,0x2d52d42d121e241255,0x2d52d32d121e241255,0x2d42d32d121e241255,0x2ec2eb2ea2b72b62b5,0x2cb2ca2c9249248231,0x2cb2ca2c8249248231,0x2cb2c92c8249248231,0x2ca2c92c8249248231,0x2d42d32ed21e241240,0x2cb2e82d0249248266]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_29 : expanded tab5 tbl5 c5_29 = r5_29 := by decide +kernel
def c5_30 : Choice := choices.getD 11 ⟨(0,0,0,0),0,0⟩
def r5_30 : List Nat := List.map unfoldDeck [0x2ce2d62e235c34f386,0x2c72c22c6389388387,0x2cf2d62e234e34d4a4,0x2c52c42c338c38b38a,0x2db2d92cd34b34a349,0x2db2d92cd34a4ab349,0x2cf2ce2d635c34f34c,0x2cf2ce2e235c34f34c,0x2cf2d62e235c34f34c,0x2ce2d62e235c34f34c,0x2cf2d62e234e34f34c,0x2cf2d62e234e34d34c,0x2c52d12d03524d54d4,0x2d32d92ed34a357353,0x2d32d92ed34a35a353,0x2d32ce2ed34a35a353,0x2d32d92ed35735a353,0x2d52d42d336237c384,0x2d52d42d136237c384,0x2d52d32d136237c384,0x2d42d32d136237c384,0x2d52d42d135237c384,0xce72f1ce651751636b,0x2ec2eb2ea38e36c38d,0x2ec2eb2ea38e39f38d,0x2ec2eb2ea36c39f38d,0x3b03af3ae39139038f,0x2cb2ca2c9385369364,0x2cb2ca2c8385369364,0x2cb2c92c8385369364,0x2ca2c92c8385369364,0x2cf2c72c8395369364,0x2cb2c92c837036f35d,0x2cb2c92c836e36d35d,0x2cb2c92c837035835d,0x2cb2c92c836e35835d,0x2cb2c92c836f35835d,0x2cb2c92c836d35835d,0x2db2d92cd34b35635d,0x2db2d92cc34b35635d,0x2db2cd2cc34b35635d,0x2d92cd2cc34b35635d,0x2db2d92cc39635635d,0x2d32d92ed34a35735a,0xce92f0ce836751d51c,0x2de2ca2d634835f351,0x2de2ca2d634834e351,0x2de2ca2d635f34e351,0x2db2d92cd34b34a356,0x2d52d42d336d397371,0x2d52d42d135c352371,0x2d52d42d336d372371,0x2d52d42d3397372371,0x2d52d42d135c372371,0x2d52d42d1352372371,0x2d52d42d135c352378,0x2d52d42d135c379378,0x2d52d42d1352379378,0x2cb2c92c8385358369,0x2d52c32cd39836237c,0x3b33b23b139b39a399,0x2ca2c92c83a336e372,0x2ca2c92c83a336d372,0x2ca2c92c836e36d372,0x2d52d42d336d397372,0x2d52c32c83983f0372,0x2d52d42d135c352372,0x2ec2eb2ea38e36c39f,0x2e12e02df3a23a1366,0x2e12e02df3a23a0366,0x2e12e02df3a13a0366,0x2d52d42d135c352379,0x2de2ca2d634835f34e,0x2de2ca2cc34835f34e,0x2cb2c92c837036f358,0x2cb2c92c836e36d358,0x2d22cb2c64dc4db358,0x2d52c72c836d3fb395,0x2e12e02df3a23a13a0,0x2ca2c92c83a336e36d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_30 : expanded tab5 tbl5 c5_30 = r5_30 := by decide +kernel
def c5_31 : Choice := choices.getD 12 ⟨(0,0,0,0),0,0⟩
def r5_31 : List Nat := List.map unfoldDeck [0xcca4f64f4cc6228216,0x4f14f3ccb21721ccc8]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_31 : expanded tab5 tbl5 c5_31 = r5_31 := by decide +kernel
def c5_32 : Choice := choices.getD 13 ⟨(0,0,0,0),0,0⟩
def r5_32 : List Nat := List.map unfoldDeck [0xb4233d3423c43d0386,0xb4233d34236138a49e,0x4f8344b433a23fb363,0x33d342b4349f388363,0x4f9344b434083763d5,0x33d342b433963c83d5,0x33e33d4ea37b34e34c,0x33e33d4ea36734e34c,0x33e33d4ea36736634c,0x33e33d4ea34e36634c,0x33f33e33d35c34f34c,0x33f33e33c35c34f34c,0x33f33d33c35c34f34c,0x33e33d33c35c34f34c,0x33f33e33d34e34f34c,0x4f133c4f03524d54d4,0x4e8b444fb4d338bb2a,0x33f4fab4534f3d1b2c,0x4e64f34f23524d54d8,0x4e73423413f434a36b,0x4e734234134b34a36b,0x4e734234134b36c36b,0x4e734234134a36c36b,0x4e84e74e635c4d336b,0x4e84e734235c4d336b,0x4e84e634235c4d336b,0x4e74e634235c4d336b,0x4e84e734234a4d336b,0xb423454fa3803c43df,0x4ef4e633c35c35235b,0x4ef4e633c35c37f35b,0x4ef4e633c34737f35b,0x4ef4e633c35c3523a4,0x4ef4e633c35c3a53a4,0x4ef4e633c3a63a53a4,0xb423454fb3f036138d,0x33e33d4ea35f34e364,0x33e33d4ea34e369364,0x3434eb4ec3ab3aa35d,0x3434eb4ec35e37535d,0x3434eb4ec36e36d35d,0x3434eb4ec35e35835d,0x3434eb4ec3ab35835d,0x3434eb4ec36e35835d,0x3434eb4ec36d35835d,0x33d4eb4ea3674cb35d,0x33d4eb4e93674cb35d,0x33d4ea4e93674cb35d,0x4eb4ea4e93674cb35d,0x34334234134b35635d,0x34334234034b35635d,0x34334134034b35635d,0x34234134034b35635d,0x4e734234136234a35a,0x4e734234134a35735a,0x33e33d4ea35f34e351,0xb464f9340b2e3c9356,0x34234134034b34a356,0x4ef4e633c35c352371,0x4ef4e633c35c372371,0x4ef4e633c352372371,0x4e734234134b34a373,0x4f8b474e9b303894cb,0x33d4ea4e936734e4cb,0x4e734234136234a37c,0x33e33d4ea36734e3fa,0x4ef4e633c35c352372,0x33e33d4ea36734e366,0x3434eb4ec3ab3aa3a9,0x3434eb4ec35e375354,0x4e734234134b34a36c,0x3434eb4ec36e36d358,0x4f74eb4f64df4db358,0x4f53434f44dc4db358]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_32 : expanded tab5 tbl5 c5_32 = r5_32 := by decide +kernel
def c5_33 : Choice := choices.getD 14 ⟨(0,0,0,0),0,0⟩
def r5_33 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_33 : expanded tab5 tbl5 c5_33 = r5_33 := by decide +kernel
def c5_34 : Choice := choices.getD 15 ⟨(0,0,0,0),0,0⟩
def r5_34 : List Nat := List.map unfoldDeck [0x58059557e34835f346,0x580bb859c3d2347346,0x5955945853ab4a4346,0x580bb859c49f366386,0x595594585b0b3d0386,0x593bb957f3553543c7,0x5845875823c83d5387,0x5845835823c83d5387,0x593bb957f39636c49e,0x5845875824ab349360,0x5845835824ab349360,0x58758258536534d4a4,0x58758658536534d4a4,0x58758258538c3c43d0,0x58758658538c3c43d0,0x58a58958834a35a3d5,0x58a589588567516349,0x58e58d58c35f4d54d4,0x58e58d58c3524d54d4,0x58e58d58cd2ed2dd2c,0x58158b57f34a357353,0x58158b57f34a35a353,0x58159057f35535a353,0x58159057f35735a353,0x58158b57f35735a353,0x58158b57f56751636b,0x58159057f51751636b,0x58158b57f51751636b,0x5845915903963c8b0a,0x5936c9592354372b56,0x5845915903554ab3a4,0x5936c959236c39f38d,0x58e58d58c51d56934d,0x58e58d58c35f34e3c4,0x58a5895884dc4db35a,0x58158b57f34a35735a,0x58059557e36751d51c,0x58058f57e36751d51c,0x58059557e34835f351,0x58058f57e34835f351,0x58058f57e34834e351,0x58058f57e35f34e351,0x59d6c859c3a23a1366,0x59d6c859cb5736d347,0x58058f57e36751d569,0x58a589588d31d30d2f,0x58058f57e34835f34e,0x58a5895884dc4db358]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_34 : expanded tab5 tbl5 c5_34 = r5_34 := by decide +kernel
def c5_36 : Choice := choices.getD 16 ⟨(0,0,0,0),0,0⟩
def r5_36 : List Nat := List.map unfoldDeck [0x44444f44e34835f346,0x44444f44e35f3c4346,0x4514504423c93c83c7,0x453452446389388387,0x44845545437d362360,0x448455454362361360,0x44944f4563d23d13d0,0x457452443365364363,0x45845044735535a3d5,0x44545545938c38b38a,0x45c44445b35f351350,0x45c44445a35f351350,0x45c45b45a35f351350,0x44445b45a35f351350,0x45c45b45a352351350,0x45d44b44a34e369368,0x45d44b44a34e364368,0x48544b44a34e364368,0x457452443365364368,0x45d44b44a369364368,0x45e44c44a34a357353,0x45e44c44a34a35a353,0x48344c44a34a35a353,0x45845044735535a353,0x45e44c44a35735a353,0x45c44846036237c384,0x45c44845f36237c384,0x45c46045f36237c384,0x44846045f36237c384,0x45c46045f35237c384,0x4634624613e43663df,0x4634624613e43e03df,0x4634624613663e03df,0x46646546438e36c38d,0x46646546438e39f38d,0x46646546436c39f38d,0x44544444335f34e364,0x44544444235f34e364,0x44544344235f34e364,0x44444344235f34e364,0x463467469385369364,0x463467443385369364,0x463469443385369364,0x467469443385369364,0x45d44b44a34e369364,0x44944844736234a35a,0x44944844636234a35a,0x44944744636234a35a,0x44844744636234a35a,0x46646846935935735a,0x46646844735935735a,0x46646944735935735a,0x46846944735935735a,0x45e44c44a34a35735a,0x44d44b46134835f351,0x44d44b46134834e351,0x44d44b46135f34e351,0x466468469359358357,0x479d0fd0e51e391cea,0x4634624613e43663e0,0x44d44c44b3a336e371,0x44d44c44a3a336e371,0x44d44b44a3a336e371,0x44c44b44a3a336e371,0x44d44c44b3a336d371,0x44d44c44a3a336d371,0x44d44b44a3a336d371,0x44c44b44a3a336d371,0x44d44c44b36e36d371,0x44d44c44a36e36d371,0x44d44b44a36e36d371,0x44c44b44a36e36d371,0x44d44c44b3a3397371,0x44d44c44a3a3397371,0x44d44b44a3a3397371,0x44c44b44a3a3397371,0x44d44c44b36e397371,0x44d44c44a36e397371,0x44d44b44a36e397371,0x44c44b44a36e397371,0x44d44c44b36d397371,0x44d44c44a36d397371,0x44d44b44a36d397371,0x44c44b44a36d397371,0x44d44c44b3a3372371,0x44d44c44a3a3372371,0x44d44b44a3a3372371,0x44c44b44a3a3372371,0x44d44c44b36e372371,0x44d44c44a36e372371,0x44d44b44a36e372371,0x44c44b44a36e372371,0x44d44c44b36d372371,0x44d44c44a36d372371,0x44d44b44a36d372371,0x44c44b44a36d372371,0x44d44c44b397372371,0x44d44c44a397372371,0x44d44b44a397372371,0x44c44b44a397372371,0x46e46d46a370377373,0x46e46d46a37036f373,0x46e46d46a37736f373,0x46c46b46a376375373,0x46c46b46a376374373,0x47446b46a376374373,0x46c46b46a375374373,0x47147046f3f43983a5,0x47147046f3f43f03a5,0x47147046f3983f03a5,0xd12d11d10cefceeced,0x47447347237b37a378,0x47447347237b379378,0x47447347237a379378,0x463467469385358369,0x44d44c46437d36237c,0x44d44c46437d34a37c,0x44d44c46436234a37c,0x47447647537b38137f,0x47447647537b38037f,0x47447647538138037f,0x47b47a4774034003fa,0x47b47a4774033ff3fa,0x47b47a4774003ff3fa,0x4794784773aa3fb3fa,0x4794784773aa3953fa,0x4794784773fb3953fa,0x4714784773fb3953fa,0x44d44c44b3a336e372,0x44d44c44a3a336e372,0x44d44b44a3a336e372,0x44c44b44a3a336e372,0x44d44c44b3a336d372,0x44d44c44a3a336d372,0x44d44b44a3a336d372,0x44c44b44a3a336d372,0x44d44c44b36e36d372,0x44d44c44a36e36d372,0x44d44b44a36e36d372,0x44c44b44a36e36d372,0x44d44c44b3a3397372,0x44d44c44a3a3397372,0x44d44b44a3a3397372,0x44c44b44a3a3397372,0x44d44c44b36e397372,0x44d44c44a36e397372,0x44d44b44a36e397372,0x44c44b44a36e397372,0x44d44c44b36d397372,0x44d44c44a36d397372,0x44d44b44a36d397372,0x44c44b44a36d397372,0x46646546438e36c39f,0x45d47c45a3a23a1366,0x45d47c45a3a23a0366,0x45d47c45a3a13a0366,0x45e47d45f40840636c,0x45e47d45f40840536c,0x45e47d45f40640536c,0x45dd14d13cf5cf4cf3,0x47447347237b37a379,0x46cd16d1539b518cf8,0x47147f47e3f440b409,0x47147f47e3f440a409,0x47147f47e40b40a409,0xd19d18d17cfdcfccfb,0x47147f47e3f440b40a,0x45ed1bd1ad03d02d01,0x44d44b46134835f34e,0x44d44b49434835f34e,0x44d44c46437d36234a,0x44d44c49237d36234a,0xd0fd0e475d0651e391,0x4794784773aa3fb395,0x47147046f3f43983f0,0x4714704773f43983f0,0x47447647537b381380,0x47447646a37b381380,0x46c46b46a376375374,0xd16d1546fd0739b518,0xd11d10461d08cefcee,0x44d44c44b3a336e397,0x44d44c44a3a336e397,0x44d44b44a3a336e397,0x44c44b44a3a336e397,0x44d44c44b3a336d397,0x44d44c44a3a336d397,0x44d44b44a3a336d397,0x44c44b44a3a336d397,0x44d44c44b36e36d397,0x44d44c44a36e36d397,0x44d44b44a36e36d397,0x44c44b44a36e36d397,0xd18d17464d09cfdcfc,0x45d47c45a3a23a13a0,0x44d44c44b3a336e36d,0x44d44c44a3a336e36d,0x44d44b44a3a336e36d,0x44c44b44a3a336e36d,0xd14d13d1cd0acf5cf4,0x46e46d46a37037736f,0x45e47d45f408406405,0xd1bd1ad1dd0cd03d02,0x47b47a4774034003ff]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_36 : expanded tab5 tbl5 c5_36 = r5_36 := by decide +kernel
def c5_37 : Choice := choices.getD 17 ⟨(0,0,0,0),0,0⟩
def r5_37 : List Nat := List.map unfoldDeck [0x5385375363c93c83c7,0x53b53a53935c4d349e,0x53e53d53c36734e4a4,0x53e53d53c34e34d4a4,0x54154053f3d23d13d0,0x54353a53934a4ab349,0xd29556d2839038f34c,0x53153052f35f351350,0x53153052e35f351350,0x53152f52e35f351350,0x53052f52e35f351350,0x53153052f352351350,0x53d52e54234e369368,0x53d52e54234e364368,0x53b52e54234e364368,0x53d52e542369364368,0x54152f5553524d54d8,0x54353b53a35c4d336b,0x54353b53935c4d336b,0x54353a53935c4d336b,0x53b53a53935c4d336b,0x54353a53934a4d336b,0x54353a53934a4ab36b,0x5465455443e43663df,0x5465455443e43e03df,0x5465455443663e03df,0x53d52e54234e369364,0x53453353240340035d,0x53453353236e36d35d,0x53453353240335835d,0x53453353240035835d,0x53453353236e35835d,0x53453353236d35835d,0x53e53d53c3674cb35d,0x53e53d5473674cb35d,0x53e53c5473674cb35d,0x53d53c5473674cb35d,0x53e53d54749f4cb35d,0x53553453335935735a,0x53553453235935735a,0x53553353235935735a,0x53453353235935735a,0x54353853237435735a,0x54a549548518517516,0x54d54c54b51e51d51c,0x53153f53c38135f351,0x534533532359358357,0x5465455443e43663e0,0x5355335323a336e371,0x5355335323a336d371,0x53553353236e36d371,0x53153052e36e397371,0x53153f532381380371,0x53153052f35c352371,0x53153052e36e372371,0x53153052e397372371,0x53153052f35c372371,0x53153052f352372371,0x53e53d53c36734e4cb,0x54e53553a37d36237c,0x54e53553a37d34a37c,0x54e53553a36234a37c,0xd2b557d2a34b39a399,0x53153052e36e397372,0x53153052f35c352372,0x55155054f40840636c,0x55155054f40840536c,0x55155054f40640536c,0x53153052f35c352409,0x53153052f35c40a409,0x53153052f35240a409,0x53153052f35c35240a,0x534533532403400358,0x53453353236e36d358,0x5545345364df4db358,0x54e53553a37d36234a,0x54e53554737d36234a,0x53153853236e376374,0x5355335323a336e36d,0x55155054f408406405]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_37 : expanded tab5 tbl5 c5_37 = r5_37 := by decide +kernel
def c5_38 : Choice := choices.getD 18 ⟨(0,0,0,0),0,0⟩
def r5_38 : List Nat := List.map unfoldDeck [0x5b45b35b235f3c4346,0xd37d365bfb0b36e387,0x5b75b65b535535a3d5,0x5ba5b95b834e369368,0x5ba5b95b835c364368,0x5ba5b95b834e364368,0x5ba5b95b8369364368,0x5bed39d3838c371b0a,0x5bed39d383a9371b0a,0x5ba5b95b835c3523a4,0x5ba5b95b835c4d33a4,0x5ba5b95b83524d33a4,0x5ba5b95b834e369364,0x5bd5bc5bb37d36235d,0x5bd5bc5bb3ab35835d,0x5bd5bc5bb3ab4cb35d,0x5bd5bc5bb3584cb35d,0x5bd5bc5bb3ab3584cb,0x5ba5b95b835c3524d3,0x5bd5bc5bb37d36237c,0x5bd5bc5bb37d34a37c,0x5bd5bc5bb36234a37c,0xd37d365bfb0b36e3a6,0x5bd5bc5bb37d36234a]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_38 : expanded tab5 tbl5 c5_38 = r5_38 := by decide +kernel
def c5_39 : Choice := choices.getD 19 ⟨(0,0,0,0),0,0⟩
def r5_39 : List Nat := List.map unfoldDeck [0x5d25d15d03ab3aa360,0x5d25d15d037d3a6360,0x5d55d45d336734e4a4,0x5d85d75d63653a9368,0x749748747d3a38bb2a,0x7497487474d338bb2a,0x749748747d3dd3cd3b,0x5d55d45d335237c384,0x5db5da5d934a4d336b,0x5db5da5d934a4ab36b,0x5d85d75d63653a53a4,0x5d85d75d63a63a53a4,0x5d85d75d6d40d3fd3e,0x746745744b30389d41,0x746745744d44d43d42,0x5db5da5d9385358369,0x746745744b303894cb,0x5d55d45d336734e4cb,0x5d25d15d0d47d46d45,0x5d25d15d03ab3aa3a9]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_39 : expanded tab5 tbl5 c5_39 = r5_39 := by decide +kernel
def c5_46 : Choice := choices.getD 20 ⟨(0,0,0,0),0,0⟩
def r5_46 : List Nat := List.map unfoldDeck [0xb82b81b80b68b67b66,0xb82b81b80b6eb6db6c,0xb85b84b83b71b70b6f,0xb85b84b83b77b76b75,0xb0fb0eb86b7ab79b78,0x60a6096085de5dd5dc,0x20a2092085e45e35e2,0x60b31f3215e75e65e5,0x20d20c20b5eb5ea5e9,0x32532460c5ee5ed5ec,0x3193183175f25f15f0,0x31c31b31a5f55f45f3,0x21020f20e5f85f95f6,0x31d31c31a5f85f75f6,0x60f60e60d5fc5fb5fa,0xb87b0db0cb7eb7db7c,0x213212211602603600,0x319317316602601600]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_46 : expanded tab5 tbl5 c5_46 = r5_46 := by decide +kernel
def c5_47 : Choice := choices.getD 21 ⟨(0,0,0,0),0,0⟩
def r5_47 : List Nat := List.map unfoldDeck [0xb0eb9fb9eb8bb8db8c,0xb0eb9fb9eb89b91b90,0xb0fb0eb86b8db93b92,0xb0fb0eb86b9161e630,0xba1ba0b0db96b95b88,0xb0fb0eb0db89b94b88,0xb0eb0db0cb8bb9bb8a,0xba1ba0b0db9ab99b8a,0xb87b0db0c63362fb99,0xb87b0db0cb9db9cb95,0x21020f20e613611610,0x21020f20e612611610,0x21020f20e616615614,0x213212211619618617,0x21321221161c61b61a,0x21321221161c61b61d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_47 : expanded tab5 tbl5 c5_47 = r5_47 := by decide +kernel
def c5_48 : Choice := choices.getD 22 ⟨(0,0,0,0),0,0⟩
def r5_48 : List Nat := []
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_48 : expanded tab5 tbl5 c5_48 = r5_48 := by decide +kernel
def c5_52 : Choice := choices.getD 23 ⟨(0,0,0,0),0,0⟩
def r5_52 : List Nat := List.map unfoldDeck [0x4f14f34edba4ba3ba2,0x4f14f64f463162e630,0x4f14f34f663161e630,0x4f34f64f463362f632,0x4f14f34f463361f632,0x4f14f34edb99b94b88,0x4f14f34ed62061f61e,0x33d4ea634613622621,0x33d4ea634612622621,0x4ee4f64f4b8bb9bb91,0x4ee4f64f4ba7ba6ba5,0x635342341613625624,0x63534234161c625624,0x33e33d636628627610,0x6374e734262b62a61a,0x6374e734262b62a61d,0x33e33d63662862761d,0x4ee4f64f462f62e62d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_52 : expanded tab5 tbl5 c5_52 = r5_52 := by decide +kernel
def c5_53 : Choice := choices.getD 24 ⟨(0,0,0,0),0,0⟩
def r5_53 : List Nat := List.map unfoldDeck [0xd4c4f64f4d486b66ec,0x4f1d4d4f36f06bbd4a]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_53 : expanded tab5 tbl5 c5_53 = r5_53 := by decide +kernel
def c5_54 : Choice := choices.getD 25 ⟨(0,0,0,0),0,0⟩
def r5_54 : List Nat := List.map unfoldDeck [0xb5bbb5bb4b9dba5ba8,0xb5bbb5bb4ba7b95bab,0xb5bb59b58ba7ba6b92,0xbb7bb6b58bacba4b92,0xbb7bb6b58bafb8dba2,0xb5bb5ab58b9dba3ba2,0xb5bb5abb8ba561f632,0xb5bb5abb8b95bb1b8a,0xbb9b59b58b89bb2b8d,0xbb9b59b5863162eba4,0x591590640612611610,0x59159064063b63a639,0x64159559463e63d63c,0x64159559461361b61a,0x64159559461c61b61a,0x59159064061261161d]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_54 : expanded tab5 tbl5 c5_54 = r5_54 := by decide +kernel
def c5_55 : Choice := choices.getD 26 ⟨(0,0,0,0),0,0⟩
def r5_55 : List Nat := List.map unfoldDeck [0xbb7bb6b587217206f4,0xbb6b59b587217206f4,0xbb7bb6b58d56d55d54,0xbb6b59b58d56d55d54,0x6ce6cd6cc6ab64e648,0x6ce6cd6cc65e64e648,0x58b5826cc6ad6ab654,0x58b5826cc6a46ab654,0x6ce6cd6cc6ac656654,0x6ce6cd6cc6ac655654,0x6ce6cd6cc656655654,0xb5bbb5b5a6f9726725,0xb5bbb5bb46f9726725,0xb5bbb5b5ad59d58d57,0xb5bbb5bb4d59d58d57,0x5876c86c764d67b69a,0x5876c86c664d67b69a,0x5876c76c664d67b69a,0x6c86c76c664d67b69a,0x6cf58758f6636ae69a,0x5876c86c76a069f69e,0x5876c86c66a069f69e,0x5876c76c66a069f69e,0x6c86c76c66a069f69e,0x59159064064d65a642,0x59159064064d643642,0x59159064065a643642,0x64159559464565c64c,0x64159559464564464c,0x64159559465c64464c,0x6cb6ca6c96a467a64c,0x6cb6ca5826a467a64c,0x6cb6c95826a467a64c,0x6ca6c95826a467a64c,0x6415955946856816a5,0x6cb6ca6c96a76a66a5,0x6cb6ca5826a76a66a5,0x6cb6c95826a76a66a5,0x6ca6c95826a76a66a5,0x6ce6cd6cc6ac656655,0x6cf6d16d0663662652,0x6cf6d16d06636b0652,0x6cf6d16d06626b0652,0x6cf6d16d064764a669,0x59159064064d65a643,0x6cf58758f6636ae6b3,0x5915906406a0680684,0x6cf6d16d06636626b0,0x6cf6d16d064764a6ae,0x64159559464565c644]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_55 : expanded tab5 tbl5 c5_55 = r5_55 := by decide +kernel
def c5_57 : Choice := choices.getD 27 ⟨(0,0,0,0),0,0⟩
def r5_57 : List Nat := List.map unfoldDeck [0xd52696547d4e72671e,0x53e53d68a652651650,0x54154053f669bc36e1,0x54053753664764a646,0x538537536bc265e646,0x54154053764964e648,0x68c68b53a656655654,0x53bd5369771f720d50,0x53052e54264b673659,0x53052e54264b64a659,0x53052e54267364a659,0x54e53553367364f659,0x54e53553367364e659,0x54e53553364f64e659,0x53153052f64b64a642,0x53153052e64b64a642,0x53152f52e64b64a642,0x53052f52e64b64a642,0x55452f68d64d65a642,0x55452f68d64d643642,0x55452f53464d643642,0x53153052f64b643642,0x53153052e64b643642,0x53152f52e64b643642,0x53052f52e64b643642,0x53153052f64a643642,0x53153052e64a643642,0x53152f52e64a643642,0x53052f52e64a643642,0x55452f68d65a643642,0x68e53455564565c64c,0x68e53455564564464c,0x52f53455564564464c,0x68e53455565c64464c,0x54154053f649669bc3,0x54053f53c64a669bc3,0x53553453364564464e,0x53553453264564464e,0x53553353264564464e,0x53453353264564464e,0x53553453364564f64e,0x53553453264564f64e,0x53553353264564f64e,0x53453353264564f64e,0x54e53553367364f64e,0x53553453364464f64e,0x53553453264464f64e,0x53553353264464f64e,0x53453353264464f64e,0x543538537bc265e64e,0x53553353764f65e64e,0x69068f53a65f656655,0x53d694693666662652,0x53d692691663662652,0x53054052e64b64a669,0x5385375366e0bc265e,0x69553a53966b66a656,0x53153052f64b64a643,0x53153052e64b64a643,0x53152f52e64b64a643,0x53052f52e64b64a643,0x55452f68d64d65a643,0x55155054f66f66e66d,0x546545544672671670,0x53553453364564464f,0x53553453264564464f,0x53553353264564464f,0x53453353264564464f,0x53052e54264b67364a,0x68e53455564565c644]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_57 : expanded tab5 tbl5 c5_57 = r5_57 := by decide +kernel
def c5_58 : Choice := choices.getD 28 ⟨(0,0,0,0),0,0⟩
def r5_58 : List Nat := List.map unfoldDeck [0x80f81a8196bd6bb6d8,0x81abc88196bd6bb6d8,0x70370270e6636ae6ec,0x70370270e66367c6ec,0x70370270e6ae67c6ec,0xd5e713712d5a6b76f8,0x5b65b35b26e0bc2650,0x5b45b35b264a669650,0x5b75b65b366bbc36e1,0x70370270e67c659646,0x5b75b65b565e64e648,0x70770f7006a46ab654,0x70f7017006f06ab654,0x70f701700673676654,0x70f7017006f0676654,0x70f7017006ab676654,0x70f7017006ab6ee654,0x81081bbcb6d96b66b5,0x81081b8096d96b66b5,0x70370270e6636ae6f1,0x70370e7046636ae69a,0x70370270e66367c659,0x70670570464d67b642,0x5ba5b95b86f265a642,0x5ba5b95b864d65a642,0x5ba5b95b864d643642,0x5ba5b95b865a643642,0x5bd5bc5bb68968864c,0x5bd5bc5bb64565c64c,0x5bd5bc5bb64564464c,0x5bd5bc5bb65c64464c,0x70770670564567a64c,0x5b75b65b566b65e64e,0x5b45b35b264764a669,0x70370270e6636ae67c,0x70f701700649673676,0x70f7017006f06ab676,0x711710d5f6f56bcd5c,0x5ba5b95b864d65a643,0x5bd5bc5bb6896886f3,0x5bd5bc5bb64565c6f3,0x5ba5b95b86f2687686,0x5ba5b95b864d687686,0x5bd5bc5bb64565c644]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_58 : expanded tab5 tbl5 c5_58 = r5_58 := by decide +kernel
def c5_59 : Choice := choices.getD 29 ⟨(0,0,0,0),0,0⟩
def r5_59 : List Nat := List.map unfoldDeck [0x5d55d45d37236526f4,0x7407397387217206f4,0x5d55d45d364b6bb6d8,0x7407397386bd6bb6d8,0x7407397387217206e1,0x74173d73c6ac6b6648,0x5d25d15d06ad6ab654,0x5d25d15d06a46ab654,0x73b73a84b656655654,0x73b73a84bd62d61d60,0x73b73a7426e0726725,0x73b73a7426f9726725,0x73b73a7426d96b66b5,0x73f73e7436476b06bb,0x5db5da5d96d964f6b6,0x5d85d75d66636ae69a,0x5d55d45d364b64e659,0x85dd6dd6c64d65a642,0xd6fd6e85c64565c64c,0x7467457446856816a5,0x84a739738d69d68d67,0x84a739738663662652,0x5db5da5d96f972c656,0x5d85d75d66636ae6b3,0x7497487476a0680684,0x5d55d45d364bd6a66d,0x5db5da5d9672d6b64f,0x5db5da5d967364a64f]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_59 : expanded tab5 tbl5 c5_59 = r5_59 := by decide +kernel
def c5_63 : Choice := choices.getD 30 ⟨(0,0,0,0),0,0⟩
def r5_63 : List Nat := List.map unfoldDeck [0xbecbebbeabd4bd3bd2,0xbecbebbeabdabd9bd8,0xbefbeebedbddbdcbdb,0xbefbeebedbe3be2be1,0xb5bb5abb8be6be5be4,0x6d6781780752751750,0x784783782757756755,0x5876c86c775d75c75b,0x7867856d276075f75e,0x6cf58f787765764763,0x78858b6cc769768767,0x64159559476e76c76b,0x6cb6ca6c976d76c76b,0x6ca6c958277177076f,0x78b78a789774773772,0xbb9b59b58be9be8be7,0x6c86c76c677a779778,0x59159064077a77977b]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_63 : expanded tab5 tbl5 c5_63 = r5_63 := by decide +kernel
def c5_64 : Choice := choices.getD 31 ⟨(0,0,0,0),0,0⟩
def r5_64 : List Nat := List.map unfoldDeck [0xbefbeebed7b77b57e8,0xbeed72bed7b77b57e8,0xbefbeebed7a67a57a4,0xbeed72bed7a67a57a4,0xbecbebd737f07ab7aa,0xbecbebbea7f07ab7aa,0xbecbebd737b27b17b0,0xbecbebbea7b27b17b0,0x6d678178078e78d78c,0x6d678178079179078f,0x7867856d2794793792,0x7867856d2797796795,0x64159559479a799798,0x59159064079d79c79b]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_64 : expanded tab5 tbl5 c5_64 = r5_64 := by decide +kernel
def c5_66 : Choice := choices.getD 32 ⟨(0,0,0,0),0,0⟩
def r5_66 : List Nat := List.map unfoldDeck [0xbc9710d8c82e82d82c,0x71080ed8c82e82d82c,0x8088078067a67a57a4,0xd8ed8d713838837d75,0xd8f81b715d787ef7ed,0x70ed9081c7e2d7a7f2,0x8175b5d917947c0d7c,0x80b80a8097ac7ab7aa,0xd8d71380a839838837,0xd8d713bca839838837,0x80b80d80c7b27b17b0,0x710d8cd92d7e82e82d,0x80f80e8067b77b67b5,0xd935b4812d807ca78c,0xd96d95d9479179078f,0x8118105b47a27bb7ba,0x70f7017007c27c179e,0x8117017007c27c179e,0x8117017007c27c079e,0x8117017007c17c079e,0x8107017007bf7be79e,0xd99d98d97797796795,0x70a5b48127a37c47c3,0x70a7098127c77c47c3,0x81380f8127b67c47c3,0x70370281479f7ca7c8,0x70370270e79f7c97c8,0x70370281479f7c97c8,0x7037028147ca7c97c8,0x81fd9a70f7fcd887bb,0x5b77017007ce7cd7be,0x8107017007cc7bf7be,0x71481ad9b7eb7ead8a,0x7098158127cf7c77c4,0x81670570c7d67d27d1,0x81781670c7d37d27d1,0x5bd5bc5bb7d97d87d7,0x8178098187da7d37ac,0x7037028197de7dd7dc,0x70370281479f7ca7c9,0x8117017007c27c17c0,0x7037025b27e17de7e0,0x8175b570b7da7d37a2,0x70370281979f7de7dd,0x5b58148197a37e37e2,0x7097068157cf7e47c7,0x81770c70b7da7d37d2,0x5ba5b95b87e77e67e5]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_66 : expanded tab5 tbl5 c5_66 = r5_66 := by decide +kernel
def c5_67 : Choice := choices.getD 33 ⟨(0,0,0,0),0,0⟩
def r5_67 : List Nat := List.map unfoldDeck [0x85185084f7b77b57e8,0x84e84d84c7b77b57e8,0x85185084f82e82d82c,0x84e84d84c82e82d82c,0x8e5901900d9dd9c7ed,0x8e5901900da0d9fd9e,0x85185084f7b77b582f,0x73f73e8527e37e27aa,0x8578568558367ab7aa,0x8578568557f07ab7aa,0x8548538527f07ab7aa,0x857856855839838837,0x854853852839838837,0x8f18f08deda3da2da1,0x8f18f08de7ebda5da4,0xdbcdbbdba78e78d78c,0xdbcdbbdbadabdaada9,0x73e73d73c7a37e37ba,0x73e73d73c7a37e27ba,0x73f73e73d7e37e27ba,0x73f73e73c7e37e27ba,0x73f73d73c7e37e27ba,0x73e73d73c7e37e27ba,0x73f73e73d7e37a27ba,0x73f73e73d7e27a27ba,0x73b73a84b7cc7bf7ba,0x73b73a73c7cc7bf7ba,0x73b73d73c7cc7bf7ba,0x85973d73c7cc7bf7ba,0x5db5da5d97a37bb7ba,0x73b73a73c7a37bb7ba,0x73b73d73c7a37bb7ba,0x73e73d73c7a37bb7ba,0x73f73e73d7e37bb7ba,0x73f73e73c7e37bb7ba,0x73f73d73c7e37bb7ba,0x73e73d73c7e37bb7ba,0x73f73e73d7e27bb7ba,0x73f73e73c7e27bb7ba,0x73f73d73c7e27bb7ba,0x73e73d73c7e27bb7ba,0x73f73e73d7a27bb7ba,0x73f73e73d7c07bb7ba,0x73f73e73c7c07bb7ba,0x73b73d73c7c07bb7ba,0x73f73d73c7c07bb7ba,0x73e73d73c7c07bb7ba,0x85873d73c7c07bb7ba,0x84e73d73c7b77bb7ba,0xdbfdbedbd794793792,0xdbfdbedbddb1db0daf,0xdc08e8902db3db27c3,0x9058ecdc17dadb6db5,0x73f73e73d7ca7c97c8,0x73f73e73c7ca7c97c8,0x73f73d73c7ca7c97c8,0x73e73d73c7ca7c97c8,0x85873d73c7ca7c97c8,0x73e73d73c7a37e37bb,0x73e73d73c7a37e27bb,0x73f73e73d7e37e27bb,0x73f73e73c7e37e27bb,0x73f73d73c7e37e27bb,0x73e73d73c7e37e27bb,0x73f73e73d7e37a27bb,0x73f73e73d7e27a27bb,0x73f73e73d7c17c07bb,0x73f73e73c7c17c07bb,0x73f73d73c7c17c07bb,0x73e73d73c7c17c07bb,0x85873d73c7c17c07bb,0x5d25d15d080283c7fe,0x5d25d15d07d67d27d1,0x74674574483d799798,0x74674574479a799798,0x5db5da5d97a383edb8,0x73b73a84b7cc7bf83e,0x84a7397388407dd7dc,0x73f73e85a7e37dd7dc,0x73f73e7387e37dd7dc,0x73f7397387e37dd7dc,0x84a7397387e37dd7dc,0x73f73e73d7e27ca7c9,0x73f73e73c7e27ca7c9,0x73f73d73c7e27ca7c9,0x73e73d73c7e27ca7c9,0x73f73e85b7e27ca7c9,0x73f73e73d7c27c17c0,0x73f73e73c7c27c17c0,0x73f73d73c7c27c17c0,0x73e73d73c7c27c17c0,0x73f73e85b7c27c17c0,0x5d55d45d3db98407a2,0x5d55d45d37e37e27a2,0x73f73e73d7e37e27a2,0x73f73e7387e37e27a2,0x73f7397387e37e27a2,0x73f73e73d7e37e27ca,0x73f73e73c7e37e27ca,0x73f73d73c7e37e27ca,0x73e73d73c7e37e27ca,0x73f73e7387e37e27ca,0x73f73e85b7e37e27ca,0x73e73d73c7a37e37e2,0x5d85d75d67cf7e47c7,0x74974874779d79c79b,0x5d85d75d67ff842803,0x74974874779d79c843]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_67 : expanded tab5 tbl5 c5_67 = r5_67 := by decide +kernel
def c5_69 : Choice := choices.getD 34 ⟨(0,0,0,0),0,0⟩
def r5_69 : List Nat := List.map unfoldDeck [0x8f18f08de896895860,0x8e18df8de894861860,0x8f28df8de875867866,0x8e18df8de899867866,0x8f48df8f389486189b,0x73b73a8e287487389e,0x8f68f58e389f86889e,0x8e58e38e286986889e,0x8e58e38e286f86e8a2,0x8e58e38f786f87286e,0x8f98f88508a88a78a4,0x85185084f8a68a58a4,0x73a84a739875874870,0x73a84a738875874870,0x73a739738875874870,0x84a739738875874870,0x73a739738875873870,0x73b73a84b874873870,0x73b73a739874873870,0x73b84b739874873870,0x73a84b739874873870,0x73b73a738874873870,0x73b739738874873870,0x73a739738874873870,0x73b73a84b874872870,0x73b73a739874872870,0x73b84b739874872870,0x73a84b739874872870,0x73b73a84b873872870,0x73b73a739873872870,0x73b84b739873872870,0x73a84b739873872870,0x73a84a739875871870,0x73f73e738875871870,0x73a84a738875871870,0x73f739738875871870,0x73a739738875871870,0x84a739738875871870,0x73b73a739874871870,0x73a84a739874871870,0x73b73a738874871870,0x73a84a738874871870,0x73b739738874871870,0x73a739738874871870,0x84a739738874871870,0x73b73a739873871870,0x73b73a738873871870,0x73b739738873871870,0x73a739738873871870,0x73b73a739872871870,0x7407397388ab871870,0x8e17397388ab871870,0x8e1739738894871870,0x8fc8fb8fa8ae8ad8ac,0xde1de08fddc3dc28b2,0x8ff8fe8fd8b48b38b2,0x8fcde3de28aedc7dc6,0x8ed8e873888d87d871,0x73a84a739875874871,0x73a84a738875874871,0x73a739738875874871,0x84a739738875874871,0x73a739738875873871,0x73b73a739874873871,0x73b73a738874873871,0x73b739738874873871,0x73a739738874873871,0x73b73a739874872871,0x73b73a739873872871,0x8e59019008698b98b8,0x8ea8f8902882dcbdca,0x8ed8e890288d87d8bc,0x8ea8f89028868a78bc,0x8e88e78e68c087d87c,0x8ea84a8e688287587c,0x9059078e6dcddcc87c,0x90384b8e68be87287c,0x8ea84b8e688287287c,0x9059078e68c38c6884,0x8ea84a9048828758c1,0x8edde4904888dce8c1,0x8edde490488ddd1dd0,0x903de58eb8bedd2887,0x8ed8ec8e887d890887,0x8ed8ec8eb87d890887,0x8ed8e88eb87d890887,0x8ec8e88eb87d890887,0x903de58ebdd5dd488c,0x8ed8ec8e888589388c,0x8ed8ec8eb88589388c,0x8ed8e88eb88589388c,0x8ec8e88eb88589388c,0x9058ec8eb8938c388c,0x73b8ec8eb89387388c,0x73b73a84b874873872,0x73b73a739874873872,0x73b84b739874873872,0x73a84b739874873872,0x73b73a73c874873872,0x73b73d73c874873872,0x9078569068c78c68c5,0x73a739738875874873,0x73b73a7428748ca873,0x73b73a8e28748ca873,0x8578568558c78cc8cb,0x8ea8ef8ec8828938cd,0x5d25d15d0dd78dcdd6,0x8ed8ec8e888d87d890,0x8ed8ec8eb88d87d890,0x8ed8e88eb88d87d890,0x8ec8e88eb88d87d890,0x8ed8ec8e8888885893,0x8ed8ec8eb888885893,0x8ed8e88eb888885893,0x8ec8e88eb888885893,0x5d85d75d6dd98d2dd8,0x746745744ddcddbdda,0x749748747ddfddeddd]
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem j5_69 : expanded tab5 tbl5 c5_69 = r5_69 := by decide +kernel
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
def done5 := [r5_10,r5_11,r5_12,r5_13,r5_20,r5_21,r5_22,r5_23,r5_24,r5_25,r5_29,r5_30,r5_31,r5_32,r5_33,r5_34,r5_36,r5_37,r5_38,r5_39,r5_46,r5_47,r5_48,r5_52,r5_53,r5_54,r5_55,r5_57,r5_58,r5_59,r5_63,r5_64,r5_66,r5_67,r5_69].flatten
set_option maxHeartbeats 80000000 in
set_option maxRecDepth 60000 in
theorem front5 : census tab5 tbl5 choices = done5 := by
  have eq : choices = [c5_10,c5_11,c5_12,c5_13,c5_20,c5_21,c5_22,c5_23,c5_24,c5_25,c5_29,c5_30,c5_31,c5_32,c5_33,c5_34,c5_36,c5_37,c5_38,c5_39,c5_46,c5_47,c5_48,c5_52,c5_53,c5_54,c5_55,c5_57,c5_58,c5_59,c5_63,c5_64,c5_66,c5_67,c5_69] := by rfl
  unfold census done5
  rw [eq]
  simp only [List.flatMap_cons,List.flatMap_nil,List.flatten_cons,List.flatten_nil,j5_10,j5_11,j5_12,j5_13,j5_20,j5_21,j5_22,j5_23,j5_24,j5_25,j5_29,j5_30,j5_31,j5_32,j5_33,j5_34,j5_36,j5_37,j5_38,j5_39,j5_46,j5_47,j5_48,j5_52,j5_53,j5_54,j5_55,j5_57,j5_58,j5_59,j5_63,j5_64,j5_66,j5_67,j5_69]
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
def order : List Nat := [741,740,743,742,744,745,0,747,746,762,18,761,760,759,758,17,16,15,14,13,12,757,11,756,10,755,754,9,8,7,6,5,753,4,752,3,751,750,2,749,748,1,763,764,765,22,781,780,779,778,777,776,775,774,21,20,19,773,772,771,770,769,768,767,766,782,783,394,787,786,395,785,784,396,397,788,789,398,399,400,25,24,23,792,791,790,401,28,27,26,793,402,403,794,795,799,798,797,796,30,29,800,802,801,31,404,804,34,33,32,803,805,37,36,35,405,406,407,408,409,807,806,809,808,810,812,811,38,815,814,813,63,823,62,61,60,59,58,57,56,55,54,822,821,820,53,52,819,51,50,49,48,47,46,45,818,44,43,42,41,40,817,816,39,66,65,64,825,824,410,411,412,413,414,72,831,830,71,70,69,829,828,827,68,67,826,832,833,834,415,416,417,418,836,835,838,837,75,74,73,840,839,78,77,76,843,842,80,79,841,419,845,844,82,81,87,847,846,86,85,84,83,849,848,850,851,893,892,895,894,442,897,896,443,898,899,900,902,901,903,444,904,905,906,445,446,907,908,447,448,909,910,449,911,480,1034,1035,1037,1036,1038,481,483,482,1039,484,486,485,487,488,1040,489,1041,490,491,420,421,852,423,422,424,425,853,427,426,854,857,856,855,428,858,862,861,860,859,863,429,430,867,866,865,864,869,868,431,432,872,871,870,873,433,874,875,876,877,878,879,880,881,882,883,884,885,450,914,913,912,452,451,453,919,918,917,916,915,454,920,88,89,455,457,456,458,921,922,924,923,925,459,460,929,928,927,926,90,91,933,932,931,930,934,461,936,935,938,937,939,492,1042,1043,1044,495,494,493,1047,1046,1045,497,496,498,1050,1049,1048,1051,499,1053,1052,1054,1055,500,501,435,434,437,436,439,438,441,440,886,887,888,889,890,891,471,470,473,472,996,995,994,993,992,998,997,475,474,477,476,999,1000,1003,1002,1001,1007,1006,1005,1004,1012,1011,1010,1009,1008,1017,1016,1015,1014,1013,1024,1023,1022,1021,1020,1019,1018,1027,1026,1025,1028,1029,1030,1031,1032,1033,144,1274,526,145,1275,527,529,528,146,531,530,1276,1277,147,1278,148,1279,1281,149,1280,1284,1283,151,150,1282,532,534,533,152,535,153,536,1285,1286,537,1287,154,1290,1289,1288,155,1291,156,157,538,539,1292,1293,462,940,92,93,463,464,941,465,942,956,955,954,953,952,951,950,949,948,947,946,945,95,466,944,94,943,468,467,957,99,98,97,96,958,469,959,961,960,964,100,963,962,979,978,977,976,975,974,101,973,972,971,970,969,968,967,966,965,984,983,982,981,980,985,989,988,987,986,990,991,1056,1057,102,1058,1059,103,106,105,104,1062,1061,1060,107,1066,1065,1064,1063,504,503,1068,1067,502,505,1069,507,506,1070,1073,1072,509,508,1071,1081,1080,1079,1078,1077,1076,110,1075,109,108,1074,1082,510,1085,1084,1083,1086,112,1090,111,1089,1088,1087,1093,1092,1091,511,1094,1095,117,116,115,114,113,1096,1097,512,1099,1098,1100,1102,1101,1104,1103,118,119,513,1105,478,479,158,159,540,160,541,161,1299,1298,1297,1296,544,543,1295,1294,542,1300,162,163,1301,1307,1306,1305,1304,547,546,1303,1302,545,548,166,165,164,169,168,167,549,171,170,175,174,1314,173,172,1313,1312,1311,1310,553,552,1309,1308,551,550,177,176,178,179,554,1317,1316,1315,1318,180,555,181,1319,1320,1321,182,183,1322,1325,1324,1323,202,569,568,571,570,572,203,1376,573,204,1377,205,1378,206,1379,1380,1381,575,574,576,1384,1383,208,207,1382,1386,209,1385,577,210,578,211,1387,1388,579,1389,212,1390,213,1393,1392,1391,214,215,1394,580,1395,581,120,1106,1107,1108,121,1109,1110,1111,1112,1113,124,123,122,1115,1114,1118,1117,126,125,1116,1121,1120,128,127,1119,131,130,129,1123,1122,1126,1125,1124,1129,1128,1127,1135,1134,1133,1132,134,1131,133,132,1130,1141,1140,1139,1138,137,1137,136,135,1136,1144,1143,1142,1145,514,1146,1186,1185,1184,1183,1182,1181,1180,1179,1178,1177,1176,1175,1174,1173,1172,1171,1170,1169,1168,1167,1166,1165,1164,1163,1162,1161,1160,1159,1158,1157,1156,1155,1154,1153,1152,1151,1150,1149,1148,1147,1192,1191,1190,1189,1188,138,1187,1195,1194,1193,515,1198,1197,1196,1199,1202,1201,1200,1205,1204,1203,1211,1210,1209,1208,1207,1206,139,1235,1234,1233,1232,1231,1230,1229,1228,1227,1226,1225,1224,1223,1222,1221,1220,1219,1218,1217,1216,1215,1214,1213,1212,1236,1239,1238,1237,1242,1241,1240,516,1243,517,1246,1245,1244,518,1247,519,1248,140,1249,141,520,1250,1251,142,1252,143,1253,521,522,1265,1264,1263,1262,1261,1260,1259,1258,1257,1256,1255,1254,523,1266,1270,1269,1268,1267,524,1271,1272,525,1273,1326,1327,1328,184,1329,185,556,559,558,1331,1330,557,1335,1334,1333,1332,186,189,188,187,1338,1337,1336,1339,561,560,1340,1348,1347,1346,1345,1344,1343,192,1342,191,190,1341,1351,1350,563,562,1349,1352,1353,1354,564,1355,198,197,196,195,194,1359,193,1358,1357,1356,1360,1363,1362,1361,565,199,1364,566,1366,1365,1369,1368,1367,1370,1372,1371,200,1374,1373,201,1375,567,1396,582,1397,1398,585,584,583,587,586,1401,1400,1399,1402,588,1405,1404,1403,1406,1407,589,1409,1408,590,591,592,1410,1411,1412,594,593,595,1413,1415,1414,597,596,598,599,600,1416,601,1417,602,603,216,217,218,219,220,1418,1419,1420,1421,1422,1423,1424,1426,1425,1427,221,1429,1428,222,223,224,225,227,226,229,228,230,231,1431,1430,1432,1433,1434,1435,232,234,233,236,235,237,1436,1438,1437,238,239,1440,1439,1441,1442,1444,1443,1445,604,605,240,241,243,242,245,244,246,247,248,249,1446,1447,1448,1450,1449,1451,615,614,617,616,1505,1504,1510,1509,1508,1507,1506,619,618,621,620,1515,1514,1513,1512,1511,1519,1518,1517,1516,1522,1521,1520,1529,1528,1527,1526,1525,1524,1523,1534,1533,1532,1531,1530,1535,1538,1537,1536,1539,1540,1541,1542,1543,1544,1545,606,1452,607,250,608,251,1453,609,256,255,254,253,252,1454,1469,1468,1467,1466,1465,1464,257,1463,1462,1461,1460,1459,1458,1457,1456,1455,1472,1471,258,1470,611,610,1485,1484,1483,1482,1481,1480,1479,1478,259,1477,1476,1475,1474,612,1473,1486,1488,1487,1489,613,1490,1495,1494,1493,1492,1491,1496,1497,1501,1500,1499,1498,1502,1503,623,622,1548,1547,1546,624,260,625,261,1549,626,627,1554,1553,1552,1551,1550,629,628,1555,630,1556,262,1560,1559,1558,1557,1564,1563,1562,1561,263,631,632,1565,1567,1566,633,1568,1570,1569,1572,1571,1573,1575,1574,1577,1576,1578,1579,1581,1580,634,635,1583,1582,1584,1585,1586,1587,1588,636,637,1589,638,639,1590,1591,1592,640,641,1593,264,265,266,267,268,1594,1595,1596,1597,1598,1599,1601,1600,1602,1603,269,1604,1605,643,642,645,644,647,646,649,648,1606,1607,1608,1609,1610,1611,651,650,1612,652,653,654,655,1613,657,656,1614,658,1615,659,660,1616,1621,1620,1619,1618,1617,661,1624,1623,1622,1628,1627,1626,1625,662,1630,1629,663,1631,1633,1632,1634,1635,1636,1637,1638,1639,1640,1641,1642,1643,1644,1645,1647,1646,1649,1648,664,665,1650,270,1653,1652,1651,1655,1654,666,667,668,669,1666,291,1665,290,289,288,1664,1663,1662,287,286,1661,1660,285,284,1659,283,282,281,1658,280,279,278,277,276,275,274,273,272,1657,1656,271,670,671,672,673,294,293,292,1668,1667,1671,304,303,302,301,300,299,298,297,296,295,1670,1669,1672,1673,1675,1674,674,1676,1679,1678,306,305,1677,1681,309,308,307,1680,1683,312,311,310,1682,675,1685,1684,314,313,1687,318,317,316,315,1686,319,1688,1689,1690,1691,1693,1692,1695,1694,1696,320,1698,1697,1699,1700,1702,1701,1728,1727,1726,1725,335,1724,1723,1722,1721,334,333,332,1720,1719,1718,1717,1716,1715,1714,1713,1712,331,1711,330,1710,1709,329,1708,328,1707,327,1706,1705,326,325,324,323,322,1704,1703,321,1729,676,1730,677,1735,1734,1733,1732,1731,342,341,340,339,338,337,336,1736,678,1737,679,1741,1740,680,1739,1738,681,1742,682,683,684,345,344,343,1743,685,348,347,346,1746,1745,1744,1750,1749,1748,1747,350,349,1751,351,1753,1752,1754,1755,686,1756,354,353,352,1757,357,356,355,687,688,689,690,691,1758,694,695,692,1760,1759,693,696,697,698,699,700,358,359,360,361,703,362,363,364,365,1761,1762,701,702,704,705,706,707,708,709,366,367,370,369,368,373,1768,372,371,374,375,1765,1764,1763,1766,1767,1769,1770,1771,1772,714,710,711,712,713,716,715,718,717,719,1773,1774,1775,1776,720,722,721,724,723,378,377,376,381,380,379,1782,382,383,384,385,1777,1780,1779,1778,1781,725,386,387,728,388,389,1783,1784,726,727,390,391,729,392,393,730,731,732,733,736,737,1785,735,734,1786,738,1787,739]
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
piece 2 3 0x10b0408083 0xd00c00000b00a00900800700000600000000000000f00e000000000004003002000001000000000000,
piece 2 3 0x10b0208103 0x8d08c08b08a08908806b08706c08600000000000008508400000000808307408202a00a000000000000,
piece 6 3 0x30b0408183 0xe80e40e30e70e50e60e50e40e30e20000000000000f40f30000000e00df0630de0dd0dc000000000000,
piece 2 5 0x10b02101020414103 0xfe0fd0fa0fc0000fb0fa0f900000000000000000007400000000002b0f80000f7000000000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00010400010300010200000000000000000010100000000008a1000000ff000000000000000000,
piece 2 5 0x10b02101020414103 0x10d10c08b10b08b10a109108000000000000000000083107000000000106000105000000000000000000,
piece 1 5 0x8b02100820214083 0x1120fa0d610911100011000000000000000000002410f00000000010e000001000000000000000000,
piece 3 3 0x18b0208183 0x1ae1ad0fa1ac1ab1aa08a1a90fa1a80000000000001a71a60000000c61a50101a4000092000000000000,
piece 1 3 0x8b0208083 0x1100001b60cc1b50cc11d1b41b30000000000000d61b20000001b11b00231af00015e000000000000,
piece 4 3 0x20b0808083 0x1f41f30001f21f11f01ef1ee1ed1ec0000000000001eb1ea0000001b11e90cc1e803a000000000000000,
piece 6 3 0x30b0608103 0x1942410641c924023f23e0ea23d00000000000023c0850000000a123b02d23a02d00f000000000000,
piece 1 3 0x8b0208083 0x27f27e27d27c27b08b27a0002790000000000000d6278000000109277023276000275000000000000,
piece 2 3 0x10b0408083 0x2a2c30082b30081e90032c20082b10000000000000052c10000002b02c01092bf08b2ad000000000000,
piece 3 3 0x18b0208183 0x2ca2cc2a82cb2ca2c92c82c72a80b80000000000002c62c50000000112c40c50930c621c000000000000,
piece 2 3 0x10b0208103 0x24815108a2d21c50ca2d11640860000000000002d00d30000002cf2ce03a2cd08d000000000000000,
piece 3 3 0x18b0608083 0x7c30906630817630707c30607c30500000000000030430a00000010130206b301151300000000000000,
piece 6 3 0x30b0408183 0xe832b0e332e0e532d0e332c0e532b0000000000000f432f0000000dd32a0633290e0328000000000000,
piece 2 5 0x10b02101020414103 0xfe0fd0fa0fc0000fb0fa0f900000000000000000007424800000002b0f80000f7000000000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00010400010300010200000000000000000010135300000008a1000000ff000000000000000000,
piece 2 3 0x10b0208103 0x8b35c08b35b00a02611600708b08a00000000000035a359000000008248003002008358000000000000,
piece 2 3 0x10b0208103 0x3620000ad00a36108d36000035f00000000000002735e00000000028900300a00035d000000000000,
piece 6 3 0x30b0408183 0x38838708d3863853841bf38308d38200000000000038138000000037f06914b37e14b37d000000000000,
piece 1 5 0x8b02100820214083 0x1120fa0d61091110001100000000000000000001010d900000000010e000001000000000000000000,
piece 1 5 0x8b02100820214083 0x11200039408b08a0000be00000000000000000002439300000008a27d000392000000000000000000,
piece 2 3 0x10b0208103 0x3a53a408a3a30a43a20fa3a10003a000000000000039f39e00000002a1c100a39d0001d6000000000000,
piece 2 3 0x10b0408083 0x600838f0083aa3a93a800000b0000000000000273a700000010d3a600300a000001000000000000,
piece 2 3 0x10b0408083 0x3433c00003ba02900b0002d60001c40000000000003bf3be00000000311b0003bd0003bc000000000000,
piece 2 5 0x10b02101020414103 0x10d10c08b10b08b10a109108000000000000000000083105000000000106000105000000000000000000,
piece 1 5 0x8b02100820214083 0x1093ce27e27d08b27a0001100000000000000000000243cd00000008b3cc1093cb000000000000000000,
piece 1 5 0x8b02100820214083 0x1100003d51093d40003d30000000000000000002063d200000008a3d108a27d000000000000000000,
piece 1 5 0x8b02100820214083 0x233eb0003d508b3ea0001030000000000000000000240fa00000027e3e90233e8000000000000000000,
piece 1 5 0x8b02100820214083 0xfa4100003940fa08a08b0fd0000000000000000001b110900000027e02408b3e8000000000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch0_ok : All batch0 := list_sound cert0 (by decide +kernel)
def batch32 := simplify Two.batch32
def cert32 : List Cert := [
piece 1 5 0x8b0210082021c083 0x1b600011027e10308b10900000000000000000002442000000000041f00000000015e000000000000,
piece 1 5 0x8b02100820214083 0x8a4300001030000ad10942f0000000000000000002060ff00000000010a0000ff000000000000000000,
piece 3 3 0x18b0208183 0x2a84382ca2c94374362ca2cc2a80b80000000000004354340000000c54330c6063011010000000000000,
piece 1 5 0x8b02100820214083 0x45202327f0fa3ac000451000000000000000000206450000000000253000275000000000000000000,
piece 2 3 0x10b0208083 0x1bf24908b47300802a47247108b41f0000000000001ba39500000010947008d11610946f000000000000,
piece 1 5 0x8b02100820214083 0xfa4100003940fa08a08b0fd00000000000000000027c11200000027e02408b3e8000000000000000000,
piece 1 5 0x8b02100820214083 0xfa4960003550004950003720000000000000000000aa0000000000233ef00010a000000000000000000,
piece 3 3 0x18b0208183 0xcc3670cc0cb0cf0aa0cc3660ca0aa00000000000042436500000036436306406405332f000000000000,
piece 2 5 0x10b02101020414103 0xfa4b808a4b70e51c20fa4b60000000000000000000a14b500000002b4b400a115000000000000000000,
piece 2 5 0x10b02100820414103 0x8b4bc1094bb08b27a02900b00000000000000000002a4ba0000000004b90001d6000000000000000000,
piece 2 3 0x10b0408083 0x3504cc0e526e4cb4ca4c94c83c74c70000000000001854c60000000704c54c44c3024023000000000000,
piece 2 3 0x10b0208103 0xd91c500a4e700a4e60d908a02408600000000000002f0a00000004e50e402a4442194e4000000000000,
piece 3 3 0x18b0608083 0x4314a01443d0140c706603401443c0000000000004ef4ee00000008743b02543a2a8439000000000000,
piece 2 5 0x10b02101020414103 0xfa4b808a4b70e51c20fa4b60000000000000000000a120400000002b4b400a115000000000000000000,
piece 2 3 0x10b0208103 0x4fd4fc4fb4fa06b08708b08a1bf0730000000000004f94f80000000281b81164f702a00a000000000000,
piece 1 5 0x8b02100820214083 0x11200039408b08a0000be00000000000000000002451000000008a27d000392000000000000000000,
piece 1 5 0x8b02100820214083 0x2351408b2450002060000ad0000000000000000001b15130000000000ff27e512000000000000000000,
piece 12 3 0x60b0808183 0x514a904e4a804b4a74a64a504e4a40000000000000620000000000454a20434a11304a0000000000000,
piece 2 3 0x10b0208083 0x1c600000b0ae51905e5180a85170000000000000270d30000002065160aa1b00000d2000000000000,
piece 1 5 0x8b0210082021c083 0x10951e08a51d0003720003ee0000000000000000002d251c00000000000100000000046f000000000000,
piece 1 3 0x8b0208083 0x1645500001100ae54f0d954e00045100000000000035654d00000002454c00015e00051a000000000000,
piece 3 3 0x18b0608083 0x57006456f06456e00056d07c56c00000000000056b56a0000005695680244f10d9567000000000000,
piece 2 3 0x10b0208103 0x2b02a00000b08b28508b08a02a1db0000000000005810ee00000010d00a003002008184000000000000,
piece 2 3 0x10b0208103 0x58f58e58d58c20658b0281c60ae47500000000000017a58a00000002a5890000d2000529000000000000,
piece 2 5 0x10b02100820414103 0x8b4bc1094bb08b27a02900b00000000000000000002a5900000000004b90001d6000000000000000000,
piece 3 3 0x18b0608083 0xc659c06359b0000650003fe0003fa00000000000042459a0000000645990005980003f7000000000000,
piece 4 3 0x20b0208103 0x41a5c71905c60085c50005c40003410000000000005935c30000000005c241610d003184000000000000,
piece 5 3 0x28b0208283 0x1a60801b60701b6066056046036020000000000006016000000005ff5fe5fd5fc0005fb000000000000,
piece 3 3 0x18b0208183 0x31531400831310931231131008b30f00000000000060a60900000006330d0c630c00030b000000000000,
piece 1 5 0x8b02100820214083 0x8a4300001030000ad10942f0000000000000000002e461000000000010a0000ff000000000000000000,
piece 6 3 0x30b0208103 0x41a41e41d41c07841b00031c41a419000000000000418626000000416415000414074413000000000000,
piece 4 3 0x20b0208103 0x18462f18462e62d62c0e562b0001c600000000000062a6290000000005c2000628029627000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch32_ok : All batch32 := list_sound cert32 (by decide +kernel)
def batch64 := simplify Two.batch64
def cert64 : List Cert := [
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000001b12c000000002337227e3e9000000000000000000,
piece 3 3 0x18b0208183 0x2a82cb2ca2cc2c82c72ca2c92a80b80000000000004356480000000c50930112c40c621c000000000000,
piece 2 3 0x10b0208103 0x80270d958364f64e0d964d0d964c0000000000000b564b0000001bf64a02864902a002000000000000,
piece 1 5 0x8b02100820214083 0x8b0240006540000ae08a6530000000000000000002e43ef00000008a65208a27e000000000000000000,
piece 6 3 0x30b0408183 0x18865918a18918465818618518418300000000000065765600000065562317f18001117d000000000000,
piece 3 3 0x18b0208183 0x25866b0a866a16608a0a86690a800a00000000000066866700000024f66625166525121c000000000000,
piece 6 3 0x30b0408183 0x5e05f05e05d05b05c05b05a03c059000000000000686685000000057056055054053052000000000000,
piece 2 3 0x10b0208103 0x746b100a6b00036af0001120004320000000000000856ae0000000006ad02b6ac00034f000000000000,
piece 3 3 0x18b0608083 0x3fb6bc6b96bb0c96ba6b96b83fb6b70000000000004246b60000006b56b40ae6b32066b2000000000000,
piece 2 3 0x10b0208083 0x10d5a60004263d95a500a5a40001110000000000006c86c700000002b5a20000740003ea000000000000,
piece 1 3 0x8b0208083 0x2ca6cf0d92f60fa6ce0fa6cd0001030000000000006cc6cb0000001216ca08a6c90004c0000000000000,
piece 6 3 0x30b0408183 0x786e20780af41d6e16e06df41a6de0000000000006dd0800000000530c75806dc17609f000000000000,
piece 2 3 0x10b0208103 0x294f50d96ea0d908a0706e90000f80000000000006e86e700000011608341a6e602a027000000000000,
piece 3 3 0x18b0208183 0x1fd7090084c001070808b70708b0d80000000000007067050000000645c8066666066704000000000000,
piece 2 5 0x10b02101020414103 0x35f0233552a815e02363200000000000000000011470c00000000353318470b000000000000000000,
piece 2 3 0x10b0208103 0x1bf4c608b10925872908b38e1097280000000000000af3760000007277260087250004da000000000000,
piece 3 3 0x18b0208183 0x11c2be0a82bd2bc2bb0a810e11c2ba0000000000002b92b80000001c92b70c92b60c62b5000000000000,
piece 2 3 0x10b0208083 0x27e6452a86442836432a864200024800000000000074c74b00000002564002363f0000a1000000000000,
piece 1 5 0x8b02100820214083 0xfa0240000ae00010427e16400000000000000000010153000000027e0d600076d000000000000000000,
piece 3 3 0x18b0608083 0x1477d77877c77b77a4987797787770000000000007767750000002e4774773772771770000000000000,
piece 1 5 0x8b02100820224083 0x8a0d900011010977e00045100000000000000000020615000000000000000015e00051a000000000000,
piece 2 3 0x10b0408083 0x10d7590a478c0002fe00a1160002860000000000006c878b0000000a178a000789000788000000000000,
piece 20 3 0xa0b0808283 0x29d79a79879979879729d79679579400000000000079379200000079100079078f78e78d000000000000,
piece 6 3 0x30b0408183 0x4d576310d7ac10d7ab7aa7a90e57a800000000000076f7a500000017f7a70117a60007a5000000000000,
piece 1 5 0x8b02100820214083 0x1040fa10902377f0002790000000000000000002e47ad0000000005310003ef000000000000000000,
piece 2 3 0x10b0208103 0x11c5a00d92850d908a11c08a6770290000000000007ae59e00000002a1c10a11b900a003000000000000,
piece 2 3 0x10b0408083 0xe57c200008d3507c13a97c03c77bf0000000000007be7bd0000006147bc6147bb3747ba000000000000,
piece 6 3 0x30b0608103 0x2412ed0002ec0ea2eb2412ea2412e90000000000007c47c30000002012e72e62e502a1e8000000000000,
piece 2 3 0x10b0208103 0x7c97c87c77c60ae11049c4c028300a0000000000001897c50000000290d3008533003003000000000000,
piece 2 5 0x10b02100820414103 0x8a7d80fa47d1840db0fa0d600000000000000000002a02b0000000001d60003b9000000000000000000,
piece 1 3 0x8b0208083 0x27e3d300027902458427e37208b27a0000000000003ef7e7000000000277109253023582000000000000,
piece 1 5 0x8b0210082021c083 0x27e27e0fa1090002fb0fa3d000000000000000000001a27e0000000003cf00000008a08a000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch64_ok : All batch64 := list_sound cert64 (by decide +kernel)
def batch96 := simplify Two.batch96
def cert96 : List Cert := [
piece 2 3 0x10b0408083 0x60087f600800700d7f500000b0000000000000273a700000010d7f400302a000001000000000000,
piece 1 5 0x8b02100820214083 0x8a0d90000ad00037208b3e90000000000000000002067fb0000000000f90003ef000000000000000000,
piece 5 3 0x28b0208283 0x1e82301d8228218206b581f01e81e00000000000081d81c00000081b81a819818000817000000000000,
piece 12 3 0x60b0808183 0x5121404e21304e21204b21104b21000000000000006200000000004720e04520d04320c000000000000,
piece 2 5 0x10b0210102041c103 0x35a400042600011100000b00000000000000000008d1d600000000086900000000a027000000000000,
piece 2 5 0x10b02100820414103 0x8a7d80fa47d1840db0fa0d600000000000000000002a0a40000000001d60003b9000000000000000000,
piece 6 3 0x30b0608103 0x1e687c0dc6561e387b01087a0100340000000000001e087900000000a87800a87700a1c7000000000000,
piece 1 5 0x8b02100820214083 0x1100003d51093d40003d30000000000000000000240fa00000008a3d108a27d000000000000000000,
piece 2 3 0x10b0408083 0x28342e28388a02888903c88803c88700000000000000544400000061488437488308d026000000000000,
piece 2 3 0x10b0408083 0x3a44902b4480294470000db02b4460000000000007544bd00000018444500a4440003ef000000000000,
piece 1 5 0x8b02100820214083 0xfa4960003550004950003720000000000000000000aa08b0000000233ef00010a000000000000000000,
piece 2 3 0x10b0408083 0x46e8e502928646e8e402b8e302b2900000000000008e28e10000006168e00fa8df08d026000000000000,
piece 2 3 0x10b0208103 0x2da08a37408a6145a81bf1152830020000000000000d21c100000003f8fb35018500a00a000000000000,
piece 2 3 0x10b0208103 0x5e9090002fe2061112064260a846f0000000000009089070000000ee86908302600a444000000000000,
piece 4 3 0x20b0208203 0x9139119129110089105a190f63c90e00000000000090d90c00000020123229d90b79890a000000000000,
piece 2 3 0x10b0208103 0x286f10039240002490009180000ad00000000000044092300000002a9220001560004da000000000000,
piece 1 5 0x8b02100820214083 0x8a7f908b4f10000ad08b92a0000000000000000002063e90000000fa6831092fb000000000000000000,
piece 1 3 0x8b0208083 0xcc6db0d94101643eb0001b60cc6da0000000000009319300000001b16d900015e1b16d8000000000000,
piece 2 3 0x10b0408083 0x10d7590a478c0002fe00a1160002860000000000006c878b0000000a178a000789000788000000000000,
piece 2 3 0x10b0208103 0xb0001c601c96f02396e2a896d00000000000096c96b00000008d07402996a184525000000000000,
piece 1 3 0x8b0208083 0x15167e0001100fa7eb0a87ea0fa3f00000000000007e997400000008a24410141f00051a000000000000,
piece 2 3 0x10b0208103 0x3509860009180283ba00a4e60000ad00000000000039f9850000000009840001560004da000000000000,
piece 20 3 0xa0b0808283 0x99a99988d99899799699599488d99300000000000099299100000099098f98e98d98c98b000000000000,
piece 1 5 0x8b02100820214083 0x45202327f0fa3ac0004510000000000000000000240ff000000000253000275000000000000000000,
piece 1 5 0x8b02100820214083 0xfa11b0000ae02399e0001b600000000000000000010141000000000099d08a372000000000000000000,
piece 4 3 0x20b0408083 0x1160023e016c0004050ee9b80003c000000000000055a9b700000002d9b602a459000401000000000000,
piece 2 3 0x10b0208083 0x1bf9bf27e9be2a85120259bd0089bc0000000000000af0000000000299bb08702508a023000000000000,
piece 1 3 0x8b0208083 0xae9d91099d800020500011100011000000000000010a9d70000000001500249d600051a000000000000,
piece 1 3 0x8b0208083 0x3748990001100fa3ea2a88980fa0d600000000000065f9dc00000008a15000015e00051a000000000000,
piece 2 3 0x10b0408083 0x46e46d02946c00046b0000fb02b13c0000000000009dd02700000018446a000469184026000000000000,
piece 6 3 0x30b0408183 0xd9e20789e100d19007810d0749e00000000000000f69df0000007da9de07f685064011000000000000,
piece 6 3 0x30b0608103 0x1e39fd0009fc6b99fb0109fa0109f90000000000009f89f700000000a9f602b9f500a9f4000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch96_ok : All batch96 := list_sound cert96 (by decide +kernel)
def batch128 := simplify Two.batch128
def cert128 : List Cert := [
piece 3 3 0x18b0208183 0x2a8a012caa009ff5db2ca0972a80980000000000004359fe0000000536650116d20c637e000000000000,
piece 1 5 0x8b02100820214083 0x233eb0003d508b3ea0001030000000000000000002e42f900000027e3e90233e8000000000000000000,
piece 1 5 0x8b02100820214083 0xfa11b0000ae02399e0001b600000000000000000002445000000000099d08a372000000000000000000,
piece 3 3 0x18b0208183 0x206121206a1064f02564fa0fa0e12100000000000057d0630000001c9a0d0c50350c6063000000000000,
piece 2 3 0x10b0208083 0x1c600000b02a1db08b3e912150f0000000000000270d300000010950e10950d0000d2000000000000,
piece 1 3 0x8b0208083 0x8b2450fa43e20634108b92a000279000000000000161a1200000008aa111090b8000120000000000000,
piece 2 5 0x10b02101020414103 0x35f0233552a815e023632000000000000000000114a1600000000353318470b000000000000000000,
piece 6 3 0x30b0408183 0xa1aa1ca1aa1ba1a62d3c572789b343000000000000712a19000000195a180c906442223f000000000000,
piece 1 5 0x8b0210082021c083 0x27e4260003940faa1e0000ad0000000000000000002e446f00000008aa1d00000008a3cb000000000000,
piece 1 3 0x8b0208083 0x2e42e31512ad2e22e11512e01512df0000000000002dea200000001012dc1012db2da2d9000000000000,
piece 2 3 0x10b0408083 0xe578500000b02d78400a78302b1e90000000000001065bb0000000fa78108a78008a77f000000000000,
piece 2 3 0x10b0208103 0xe54430000ad00035f03c44202b441000000000000185a2900000000015610d43f00a00a000000000000,
piece 1 5 0x8b02100820214083 0x1093ce27e27d08b27a0001100000000000000000002d2a2f00000008b3cc1093cb000000000000000000,
piece 1 3 0x8b0208083 0x2e4a3500011002354f0237140fa3f00000000000002dea3400000027ea3300015e00051a000000000000,
piece 2 3 0x10b0208103 0xdb02934100d3300080980000ad00000000000002793a000000184a36003289000287000000000000,
piece 2 3 0x10b0208103 0x47e47d08a47c47b47a0e54790fa0d6000000000000a3aa3900000000026e18447702b476000000000000,
piece 15 3 0x78b0608283 0xa49a48a47a46037a4514ba4414ba43000000000000a42a41000000a40a3fa3ea3da3ca3b000000000000,
piece 4 3 0x20b0208203 0x52572e73973a73973801b73701b736000000000000a80a7f000000352733732731232489000000000000,
piece 1 5 0x8b02100820214083 0xfa0240000ae00010427e1640000000000000000000aa02400000027e0d600076d000000000000000000,
piece 2 3 0x10b0208103 0x19a8c0002d6023a8b023a8a2a8277000000000000a89a88000000184a87029a86184026000000000000,
piece 2 3 0x10b0208103 0x11644608b11b00a11608b11d08b4940000000000001ba396000000003493008492003444000000000000,
piece 1 5 0x8b02100820214083 0x8a7f908b4f10000ad08b92a0000000000000000002064510000000fa6831092fb000000000000000000,
piece 1 5 0x8b02100820224083 0x45100011008a0d9025151000000000000000000024a9a00000000000000015e00051a000000000000,
piece 4 3 0x20b0208203 0x2068160ae8158148130a47a8206812000000000000a9da9c0000002018114892100005c2000000000000,
piece 4 3 0x20b0408083 0x3e073f1160020004050ee73e0003c000000000000073da9e00000000d73b02a459000401000000000000,
piece 6 3 0x30b0608103 0xab6011ab5269ab4014ab3011ab2000000000000ab1ab0000000029aaf1842b1029aae000000000000,
piece 1 5 0x8b02100820214083 0x3550230ae0fa27a000279000000000000000000206ab9000000000ab8000ab7000000000000000000,
piece 1 5 0x8b02100820214083 0x1040fa10902377f0002790000000000000000000248d60000000005310003ef000000000000000000,
piece 1 5 0x8b02100820214083 0x8a0d90000ad00037208b3e900000000000000000020615d0000000000f90003ef000000000000000000,
piece 2 3 0x10b0208103 0x81980001991160030000ad00000b0000000000000d28d400000000300a00aaf6000287000000000000,
piece 3 3 0x18b0208183 0x2d2b0f2d2b0e9c6b0d164b0cb0bb0a00000000000030e94a000000010ae4037b0900094a000000000000,
piece 1 5 0x8b0210082021c083 0xfa0d60000be1095300fa08a00000000000000000002450d00000008a32200000008a27a000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch128_ok : All batch128 := list_sound cert128 (by decide +kernel)
def batch160 := simplify Two.batch160
def cert160 : List Cert := [
piece 2 3 0x10b0208103 0x1bf1250fa5350000f81667010fa08a000000000000b19b180000007006ff02b08300a444000000000000,
piece 6 3 0x30b0608103 0x55b21672b20053b1f0550630551e1000000000000b1eb1d0000001efb1cb1bb1a03a106000000000000,
piece 2 5 0x10b02101020414103 0xb2400046400832600010200000000000000000002ab2300000000a11a0003b9000000000000000000,
piece 4 3 0x20b0408083 0x297a40e57a30007a20007a10007a000000000000079fb2800000079e79d10d79c000005000000000000,
piece 2 3 0x10b0408083 0x2b6bd02a5540003620034de00035f000000000000b59b5800000008a99f08a25300a027000000000000,
piece 1 3 0x8b0208083 0x2e4b5b0003d5109584000279023b5a0000000000002de39600000027ea1100025308b023000000000000,
piece 4 3 0x20b0408083 0x781c20001f23524ed1bf4ec1bf4eb0000000000001fe0000000000744e90002d708d4e8000000000000,
piece 2 3 0x10b0408083 0x3b6302bb62000b61083b600002fe0000000000000dbb5f000000000b5e00ab5d000788000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000001b12c000000002337227e3e9000000000000000000,
piece 1 5 0x8b02100820214083 0x3d30fa4100003d5109b6d0000000000000000000aa0be00000008a66f08a109000000000000000000,
piece 1 3 0x8b0208083 0xcc8990001100d93ea0d90d60a88980000000000009319dc00000002415000051a00015e000000000000,
piece 1 3 0x8b0208083 0xae3550fa4966a9b8201db81b80b7f0000000000000bc35500000001ab7e00067f08a0d6000000000000,
piece 2 5 0x10b04100820424103 0xfe28500000b0fa08a0fa1c500000000000000000007417b00000000000002b18400300a000000000000,
piece 3 3 0x18b0208183 0x6b0ff15140f40e40d01140c06f40b00000000000016706a00000004340a04340914b408000000000000,
piece 1 5 0x8b0210082021c083 0x10951e08a51d0003720003ee0000000000000000002d246f00000000000100000000046f000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00037208abdb0005a7000000000000000000101ae100000000010a0003f8000000000000000000,
piece 3 3 0x18b0608083 0x9ae9ad0109ac23f9ab00014723f9aa000000000000be0bdf0000002bc9a70cb4591c5458000000000000,
piece 2 3 0x10b0408083 0x1250000f800802e0082f202a2f10000000000000d23410000001212ef1092ee00300a000000000000,
piece 3 3 0x18b0208183 0x2ca2cc2a82cb0000c82ca2c92a80b80000000000002c62c5000000053beb0c50930c621c000000000000,
piece 2 3 0x10b0208103 0x8d42d0fa6ea0febf20fa08a000249000000000000bf1b840000000e372c02b08300a027000000000000,
piece 2 3 0x10b0208103 0x8d34108b0d62ca0d608bbf408b0d800000000000002f5290000000030af00a002008529000000000000,
piece 12 3 0x60b0608203 0xc19c18c17c16c15c14c13c12269c11000000000000c10c0f000000c0ec0d299c0cc0bc0a000000000000,
piece 2 3 0x10b0208103 0x2a8c2002317908308d023c1f2a815000000000000008278c0000001901cf184c1e184116000000000000,
piece 1 5 0x8b02100820214083 0x8b08a000c2208a0d900010300000000000000000001a0ae00000000010a00067f000000000000000000,
piece 1 3 0x8b0208083 0x11027e43127cbc508b54e08b3f00000000000000d61b2000000023244109bc400051a000000000000,
piece 2 3 0x10b0208103 0xa4c2902bc283c5c270000ad3c5c260000000000004f491b0000007271a300015600a00a000000000000,
piece 2 5 0x10b02101020414103 0xb2400046400832600010200000000000000000002ac2b00000000a11a0003b9000000000000000000,
piece 5 3 0x28b0208283 0x72372201b72101b72025871f01a71e000000000000c2dc2c00000071b71a719718000717000000000000,
piece 1 5 0x8b02100820214083 0x3d30fa4100003d5109b6d0000000000000000000aabe900000008a66f08a109000000000000000000,
piece 2 3 0x10b0408083 0x2abab116518baa577116ba9116ba80000000000000271160000000d9ba6ba5ba40004da000000000000,
piece 1 5 0x8b02100820214083 0x3550230ae0fa27a000279000000000000000000024c2f000000000ab8000ab7000000000000000000,
piece 6 3 0x30b0208303 0xc3bc3ac39c38c37c36010034524c35000000000000c34c33000000c32c317dcc30269672000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch160_ok : All batch160 := list_sound cert160 (by decide +kernel)
def batch192 := simplify Two.batch192
def cert192 : List Cert := [
piece 2 3 0x10b0408083 0x10dc3d00008d28dc3c008350003be30000000000001065bb00000000010508b34e109101000000000000,
piece 4 3 0x20b0208103 0x64f9d59d49d311600a11c6ea02a9cb0000000000009d2c510000009d09cf00a9ce00a0d2000000000000,
piece 2 5 0x10b02100820414103 0x184c5c000249000c5b0005a700000000000000000008d00000000000a08c00a027000000000000000000,
piece 2 3 0x10b0208103 0x8b49406ca5e08b11b0000f808b11d000000000000c60c5f000000029a5d003493003444000000000000,
piece 2 3 0x10b0408083 0x1bf7cf00008d0083500037ce10d7cd00000000000054ac6500000008b7cb02a002109101000000000000,
piece 1 5 0x8b02100820214083 0x1040257fa0000ad08a7f9000000000000000000024c690000000000010fa46f000000000000000000,
piece 2 3 0x10b0408083 0xf80002d60283ba116282525c7800000000000002702b00000002ac770004f100060b000000000000,
piece 6 3 0x30b0408183 0x217c8a0a4c8902dc880a457102d13c000000000000c93c860000003fbc87251c86251c85000000000000,
piece 1 5 0x8b0210082021c083 0x2790fa41f2a8150000111000000000000000000374c9a00000008a3cb00000000015d000000000000,
piece 2 3 0x10b0208103 0x6e073000072f0e372e02b72d000279000000000000908c9e00000000a00a00072c0006ff000000000000,
piece 2 5 0x10b02100820414103 0x184c5c000249000c5b0005a700000000000000000003a00a00000000a08c00a027000000000000000000,
piece 6 3 0x30b0408183 0x298488478460298458448431848420000000000006ddca600000014683f26967201183e000000000000,
piece 2 3 0x10b0208103 0x1bf02f0002d61660d60fa0d60fa0d80000000000009dd0af00000002a0020a10af02b115000000000000,
piece 3 3 0x18b0208183 0x37464db75b741b4b74374b731b4b72000000000000be2b6f00000014bb71b70b6f130b6e000000000000,
piece 10 3 0x50b0408283 0xcc4cc3cc2cc1cc0cbfcbecbd46ecbc000000000000cbbcba000000c3ecb9cb8cb7000cb6000000000000,
piece 2 3 0x10b0208103 0xd92850d908a0033f400011a00000b00000000000002f0d300000002a1c1028ad4116184000000000000,
piece 6 3 0x30b0408183 0x757c7100ac7002b4bf352c6f352c6e000000000000cd2cd100000007fc6d0c6c6c0c6c6b000000000000,
piece 6 3 0x30b0408183 0x5285275255265254443a925c524523000000000000ce9ce80000003c35200c951f251069000000000000,
piece 6 3 0x30b0408183 0x7e47e31167e21167e102a7e002a7df000000000000cf8cf70000007dc7db7da1742417d9000000000000,
piece 6 3 0x30b0408183 0xd01d0000acff4b3cfe02bcfd02b326000000000000cfccfb000000010cfa0c60c90c6cf9000000000000,
piece 1 3 0x8b0208083 0x4512a82af49c00708b7f40002790000000000000d6d02000000109903025902000120000000000000,
piece 1 5 0x8b02100820214083 0x2351408b2450002060000ad0000000000000000001b1d080000000000ff27e512000000000000000000,
piece 1 5 0x8b02100820224083 0x8a0d900011010977e0004510000000000000000002060d600000000000000015e00051a000000000000,
piece 4 3 0x20b0208103 0x9c6d15d14d139c6d1211600a070d11000000000000d10d0f000000074d0ecc0d0d201201000000000000,
piece 2 3 0x10b0208103 0xafdd1f27ed1e00a11627ec1f27e51b000000000000d1dd1c000000029026184869184059000000000000,
piece 2 3 0x10b0208103 0x3c640cc65b2e4108008113d1ad19000000000000d22d21000000028d1802834f02a00a000000000000,
piece 3 3 0x18b0208183 0x2ca8282a85dc2ca0972a80980c98270000000000006d045c0000000e08240c637e0c51f5000000000000,
piece 1 5 0x8b02100820214083 0x8b0240006540000ae08a65300000000000000000010102400000008a65208a27e000000000000000000,
piece 3 3 0x18b0208183 0xcfbb40cc08a0cebb30ca00a0c931c00000000000062324f0000000c530b0110100c50c4000000000000,
piece 1 5 0x8b02100820214083 0x8b65b00051b0fad330003eb00000000000000000001ad320000000fad310fa322000000000000000000,
piece 2 5 0x10b0210102041c103 0x35a400042600011100000b00000000000000000008d00200000000086900000000a027000000000000,
piece 2 3 0x10b0408083 0xdb1164460a4d2d05ed2c0a4d2b00000000000002702b0000000a1c4a0005e40003ef000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch192_ok : All batch192 := list_sound cert192 (by decide +kernel)
def batch224 := simplify Two.batch224
def cert224 : List Cert := [
piece 1 5 0x8b0210082021c083 0x27e4260003940faa1e0000ad0000000000000000002e402400000008aa1d00000008a3cb000000000000,
piece 3 3 0x18b0608083 0x241c4f241d540c624114bd53241872000000000000d52d51000000024d500d9d4f024546000000000000,
piece 1 5 0x8b0210082021c083 0xfa0d60000be1095300fa08a00000000000000000002445000000008a32200000008a27a000000000000,
piece 3 3 0x18b0208183 0x702cc1512cb0000c80702c91510b80000000000009732c5000000d596480ea09306321c000000000000,
piece 2 3 0x10b0208083 0x87cb11c5cb00000f80fa4960001c6000000000000cafd5f0000000000af00052908a023000000000000,
piece 3 3 0x18b0208183 0x2ca2c92ca2cc000147a27bd82a80b8000000000000424010000000d66d650c5d64011010000000000000,
piece 2 3 0x10b0208103 0xb66b65109b641162d708b08a08b1c5000000000000d69d6800000008d1160031c20005bb000000000000,
piece 1 5 0x8b02100820214083 0x8b08a000c2208a0d900010300000000000000000010139400000000010a00067f000000000000000000,
piece 4 3 0x20b0408083 0x8a88a70e58a63528a50e51c10e58a40000000000008a3d780000000878a102b8a089f89e000000000000,
piece 1 5 0x8b02100820214083 0x8b08a00037208abdb0005a700000000000000000010100000000000010a0003f8000000000000000000,
piece 2 3 0x10b0208103 0x6b08a06b6ea3507c108b08a1bf4c60000000000000dbb960000000080830034440741c2000000000000,
piece 6 3 0x30b0408183 0x5b80d05e80c05e3e005b41a03c07400000000000080b80a000000239809808807064011000000000000,
piece 12 3 0x60b0608203 0xda5da4da3da2c32da1013da0d9fd9e000000000000d9dd9c000000732d9baa9d9aaa9d99000000000000,
piece 2 3 0x10b0208103 0x838f00a1db0d908a0d928500000b00000000000076b76a0000005c176902a002116184000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000002e4d3200000002337227e3e9000000000000000000,
piece 3 3 0x18b0208183 0x10933c08b33b00833a315339109338000000000000065da900000017f336063064066335000000000000,
piece 1 5 0x8b02180820214083 0x27e5140fa52e0001b60000000006460000000000002e4d3200000002337227e3e9000000000000000000,
piece 3 3 0x18b0208183 0x89fb44b43b422b0b4127ead502377f0000000000002c6dad000000011b400e0b3f011b3e000000000000,
piece 4 3 0x20b0208103 0x6b9014fd90000800a41a5e006c85b0000000000001d0daf0000003d98fd02a8fc201489000000000000,
piece 4 3 0x20b0208103 0x9e9db9766db88a818d2a8db702935f0000000000009d2db600000000adb500adb400a1c2000000000000,
piece 6 3 0x30b0608103 0x1022222122021e21f21e21d01021c00000000000021bdba0000002192182172160ee215000000000000,
piece 1 3 0x8b0208083 0xcc8990001100d93ea0d90d60a88980000000000009319dc00000002415000051a00015e000000000000,
piece 2 3 0x10b0408083 0x3a44902b4480294470000db02b4460000000000007544bd00000018444500a4440003ef000000000000,
piece 1 5 0x8b02100820214083 0xfa3e90000be0237f40003940000000000000000000aa4b600000008a08a000245000000000000000000,
piece 1 5 0x8b02100820214083 0xfa6fc0001b6023dc40000ad0000000000000000000aa38b0000000003f80003ef000000000000000000,
piece 1 5 0x8b02100820214083 0xfa3e90000be0237f40003940000000000000000001012d900000008a08a000245000000000000000000,
piece 3 3 0x18b0208083 0x2da2f649cad349cad200006549fad1000000000000ad0ace000000771ace000035773acd000000000000,
piece 2 3 0x10b0208103 0x24b380d9285074b370d908a0240860000000000000d5de10000000005bb0a134902a289000000000000,
piece 2 3 0x10b0408083 0x3a24c1bf37c00007334337b05e37a000000000000661bf500000001a3770a13761b1023000000000000,
piece 2 3 0x10b0208103 0xfe0871847d489b89a0fa08a087584000000000000581ded00000028352902b08300300a000000000000,
piece 1 5 0x8b02100820214083 0xfa6fc0001b6023dc40000ad000000000000000000101df30000000003f80003ef000000000000000000,
piece 3 3 0x18b0608083 0xd74d7303731c1954ab6fbd7214b259000000000000d71df8000000d6fd6ed6dd6c2d2d6b000000000000]
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 32768 in
theorem batch224_ok : All batch224 := list_sound cert224 (by decide +kernel)
def batch256 := simplify Two.batch256
def cert256 : List Cert := [
piece 1 3 0x8b0208083 0x11cd5e0001100001b60fa11d023b810000000000000b9dfa00000008a1b008ad5d00015e000000000000,
piece 2 3 0x10b0208103 0x11602e0001250fa08a0000f80fa2850000000000004821a3000000b086ff02b083352b07000000000000,
piece 2 3 0x10b0208083 0x47e4bc0fa2c90fabb20080270fa27a000000000000dfe3b00000000000af08abb008a27d000000000000,
piece 1 5 0x8b02100820214083 0x8b65b00051b0fad330003eb0000000000000000001010000000000fad310fa322000000000000000000,
piece 3 3 0x18b0208183 0x151a01070a00151098070097072af700000000000014f9fe00000014b8243c337e06337e000000000000,
piece 2 3 0x10b0208103 0x2a8ca9023179023c1f08308d2a8150000000000000082e030000001844801901cf184116000000000000]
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
    (a0 b c d : I) (ha : a0 < b) (hb : a0 < c) (hbc : c < b) (hbd : b < d) (hcd : c < d)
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
    (a0 b c d0 : I) (ha : a0 < b) (hb : a0 < c) (hbc : c < b) (hbd : b < d0) (hcd : c < d0)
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
theorem solve_leaf : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := by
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

theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1.H4 := J.Cut.Ordered.Two.Local.solve_leaf
