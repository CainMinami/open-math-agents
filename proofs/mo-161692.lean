import OMAStatements.S_mo_161692
import Mathlib

section

open OMA.S_mo_161692

namespace OMA

def plen {G : RGraph} : ∀ {x y : G.V}, IdFreePath G x y → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ p => plen p + 1

theorem hom_ext' {X Y : RGraph} (F G : RGraphHom X Y) (hV : ∀ x, F.toV x = G.toV x)
    (hE : ∀ (x y : X.V) (e : X.E x y), HEq (F.toE e) (G.toE e)) : F = G := by
  obtain ⟨FV, FE, _⟩ := F
  obtain ⟨GV, GE, _⟩ := G
  obtain rfl : FV = GV := funext hV
  obtain rfl : @FE = @GE := by funext x y e; exact eq_of_heq (hE x y e)
  rfl

theorem isId_map {G H : RGraph} (F : RGraphHom G H) {x y : G.V} (e : G.E x y) (h : IsIdEdge e) :
    IsIdEdge (F.toE e) := by
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, F.map_id x⟩

theorem isId_heq {G : RGraph} {x y a : G.V} {e : G.E x y} (h : IsIdEdge e) (ha : a = x) :
    HEq (G.idEdge a) e := by
  obtain ⟨rfl, rfl⟩ := h
  subst ha
  rfl

theorem mcons_nid {G H : RGraph} (f : RGraphHom G H) {x y z : G.V} (e : G.E x y) (he : ¬ IsIdEdge e)
    (p : IdFreePath G y z) (h : ¬ IsIdEdge (f.toE e)) :
    freeCatMapPath f (.cons e he p) = .cons (f.toE e) h (freeCatMapPath f p) := dif_neg h

theorem mcons_id {G H : RGraph} (f : RGraphHom G H) {x y z : G.V} (e : G.E x y) (he : ¬ IsIdEdge e)
    (p : IdFreePath G y z) (h : IsIdEdge (f.toE e)) :
    HEq (freeCatMapPath f (.cons e he p)) (freeCatMapPath f p) := by
  simp [freeCatMapPath, dif_pos h]

theorem map_heq {G H : RGraph} (f : RGraphHom G H) {a b c : G.V} {q : IdFreePath G a b}
    {q' : IdFreePath G c b} (h : a = c) (hq : HEq q q') :
    HEq (freeCatMapPath f q) (freeCatMapPath f q') := by
  subst h hq; rfl

theorem len_heq {D : RGraph} {x y x' y' : D.V} {p : IdFreePath D x y} {p' : IdFreePath D x' y'}
    (hx : x = x') (hy : y = y') (h : HEq p p') : plen p = plen p' := by
  subst hx hy h; rfl

theorem len_zero' {G : RGraph} : ∀ {a b : G.V} (α : IdFreePath G a b), plen α = 0 →
    HEq α (IdFreePath.nil a)
  | _, _, .nil _, _ => .rfl

theorem map_comp {G H K : RGraph} (f : RGraphHom H K) (g : RGraphHom G H) :
    ∀ {x y : G.V} (e : IdFreePath G x y),
      HEq (freeCatMapPath f (freeCatMapPath g e)) (freeCatMapPath (RGraphHom.comp f g) e)
  | _, _, .nil _ => .rfl
  | _, _, .cons e he p => by
    have ih := map_comp f g p
    by_cases h1 : IsIdEdge (g.toE e)
    · exact (map_heq f h1.1 (mcons_id g e he p h1)).trans
        (ih.trans (mcons_id (.comp f g) e he p (isId_map f _ h1)).symm)
    · rw [mcons_nid g e he p h1]
      by_cases h2 : IsIdEdge (f.toE (g.toE e))
      · exact (mcons_id f _ h1 _ h2).trans (ih.trans (mcons_id (.comp f g) e he p h2).symm)
      · rw [mcons_nid f _ h1 _ h2, mcons_nid (.comp f g) e he p h2, eq_of_heq ih]
        rfl

theorem cons_inj_heq {D : RGraph} {x y z x' y' z' : D.V} {e : D.E x y} {he : ¬ IsIdEdge e}
    {p : IdFreePath D y z} {e' : D.E x' y'} {he' : ¬ IsIdEdge e'} {p' : IdFreePath D y' z'}
    (hx : x = x') (hz : z = z') (h : HEq (IdFreePath.cons e he p) (IdFreePath.cons e' he' p')) :
    y = y' ∧ HEq e e' ∧ HEq p p' := by
  subst hx hz
  cases eq_of_heq h
  exact ⟨rfl, .rfl, .rfl⟩

def PB {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraph where
  V := {bc : B.V × C.V // f.toV bc.1 = g.toV bc.2}
  E a a' := {ee : B.E a.1.1 a'.1.1 × C.E a.1.2 a'.1.2 // HEq (f.toE ee.1) (g.toE ee.2)}
  idEdge a := ⟨(B.idEdge a.1.1, C.idEdge a.1.2), by rw [f.map_id, g.map_id, a.2]⟩

def pr1 {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraphHom (PB f g) B :=
  ⟨(·.1.1), (·.1.1), fun _ => rfl⟩

def pr2 {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) : RGraphHom (PB f g) C :=
  ⟨(·.1.2), (·.1.2), fun _ => rfl⟩

theorem merge {B C D : RGraph} (f : RGraphHom B D) (g : RGraphHom C D) {b1 b2 : B.V} {c1 c2 : C.V}
    (β : IdFreePath B b1 b2) (γ : IdFreePath C c1 c2) (h1 : f.toV b1 = g.toV c1)
    (h2 : f.toV b2 = g.toV c2) (h : HEq (freeCatMapPath f β) (freeCatMapPath g γ)) :
    ∃ α : IdFreePath (PB f g) ⟨(b1, c1), h1⟩ ⟨(b2, c2), h2⟩,
      freeCatMapPath (pr1 f g) α = β ∧ freeCatMapPath (pr2 f g) α = γ ∧
      plen α ≤ plen β + plen γ := by
  rcases γ with _ | @⟨_, c, _, c0, hc, γ'⟩
  rotate_left
  by_cases hg : IsIdEdge (g.toE c0)
  · obtain ⟨α, a, d, l⟩ := merge f g β γ' (h1.trans hg.1) h2 (h.trans (mcons_id g c0 hc γ' hg))
    let pe : (PB f g).E ⟨(b1, c1), h1⟩ ⟨(b1, c), h1.trans hg.1⟩ :=
      ⟨(B.idEdge b1, c0), by rw [f.map_id]; exact isId_heq hg h1⟩
    refine ⟨.cons pe (fun i => hc (isId_map (pr2 f g) pe i)) α,
      (eq_of_heq (mcons_id _ pe _ α ⟨rfl, rfl⟩)).trans a,
      (mcons_nid (pr2 f g) pe _ α hc).trans (congrArg _ d), by simp only [plen] at l ⊢; omega⟩
  all_goals
    rcases β with _ | @⟨_, b, _, b0, hb, β'⟩
    rotate_left
    by_cases hf : IsIdEdge (f.toE b0)
    · obtain ⟨α, a, d, l⟩ := merge f g β' _ (hf.1.symm.trans h1) h2 ((mcons_id f b0 hb β' hf).symm.trans h)
      let pe : (PB f g).E ⟨(b1, _), h1⟩ ⟨(b, _), hf.1.symm.trans h1⟩ :=
        ⟨(b0, C.idEdge _), by rw [g.map_id]; exact (isId_heq hf h1.symm).symm⟩
      refine ⟨.cons pe (fun i => hb (isId_map (pr1 f g) pe i)) α,
        (mcons_nid (pr1 f g) pe _ α hb).trans (congrArg _ a),
        (eq_of_heq (mcons_id _ pe _ α ⟨rfl, rfl⟩)).trans d, by simp only [plen] at l ⊢; omega⟩
  · rw [mcons_nid f b0 hb β' hf, mcons_nid g c0 hc γ' hg] at h
    obtain ⟨hm, he, ht⟩ := cons_inj_heq h1 h2 h
    obtain ⟨α, a, d, l⟩ := merge f g β' γ' hm h2 ht
    let pe : (PB f g).E ⟨(b1, c1), h1⟩ ⟨(b, c), hm⟩ := ⟨(b0, c0), he⟩
    refine ⟨.cons pe (fun i => hb (isId_map (pr1 f g) pe i)) α,
      (mcons_nid (pr1 f g) pe _ α hb).trans (congrArg _ a),
      (mcons_nid (pr2 f g) pe _ α hc).trans (congrArg _ d), by simp only [plen] at l ⊢; omega⟩
  all_goals first
    | exact ⟨.nil _, rfl, rfl, le_rfl⟩
    | (have := len_heq h1 h2 h; simp [plen, freeCatMapPath, *] at this)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_161692.main := by
  intro A B C D p q f g ⟨hpq, hfac⟩
  refine ⟨hom_ext' _ _ (congrFun (congrArg RGraphHom.toV hpq) :) fun x y e =>
    (map_comp f p e).trans (hpq ▸ (map_comp g q e).symm), fun X u v huv => ?_⟩
  have hV := congrFun (congrArg RGraphHom.toV huv)
  have m := fun x y (e : X.E x y) => merge f g (u.toE e) (v.toE e) (hV x) (hV y)
    (congr_arg_heq (fun F : RGraphHom X (freeCat D) => F.toE e) huv)
  obtain ⟨s, hs1, hs2⟩ := hfac (PB f g) (pr1 f g) (pr2 f g) (hom_ext' _ _ (·.2) fun _ _ e => e.2)
  refine ⟨⟨fun x => s.toV ⟨(u.toV x, v.toV x), hV x⟩, fun e => freeCatMapPath s (m _ _ e).choose,
    fun x => ?_⟩, hom_ext' _ _ (fun _ => congrFun (congrArg RGraphHom.toV hs1) _) fun x y e =>
    (map_comp p s _).trans (by rw [hs1, (m _ _ e).choose_spec.1]; rfl),
    hom_ext' _ _ (fun _ => congrFun (congrArg RGraphHom.toV hs2) _) fun x y e =>
    (map_comp q s _).trans (by rw [hs2, (m _ _ e).choose_spec.2.1]; rfl)⟩
  have := Nat.le_zero.1 ((m x x (X.idEdge x)).choose_spec.2.2.trans_eq (by rw [u.map_id, v.map_id]; rfl))
  show freeCatMapPath s _ = IdFreePath.nil _
  rw [eq_of_heq (len_zero' _ this)]
  rfl

end
