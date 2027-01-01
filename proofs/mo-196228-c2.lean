import OMAStatements.S_mo_196228_c2

open OMA.S_mo_196228_c2

namespace DerHomology
variable {V : Type} [AddCommGroup V] [Module ℚ V] {L : DGLA V} {i j n : ℤ}

def inner (x : V) (hx : x ∈ L.g i) : Der L i where
  op := L.br x
  graded k y hy := by
    rw [add_comm]
    exact L.graded i k x y hx hy
  rule k y z hy := L.jacobi i k x y z hx hy

theorem diffInner (x : V) (hx : x ∈ L.g i) (y : V) :
    comm L (inner x hx) y = L.br (L.d x) y := by
  change L.d (L.br x y) - sign i • L.br x (L.d y) = _
  rw [L.leib i x y hx, add_sub_cancel_right]

def adjCycle (x : Z L i) : DZ L i :=
  ⟨inner x.val x.property.1, fun y => by
    rw [diffInner, x.property.2, map_zero, LinearMap.zero_apply]⟩

def adj (x : H L i) : HDer L i :=
  Quot.lift (fun a : Z L i => dcls L (adjCycle a)) (by
    intro a b h
    obtain ⟨z, hz, he⟩ := h
    apply Quot.sound
    refine ⟨inner z hz, fun y => ?_⟩
    change L.br a.val y - L.br b.val y = _
    rw [diffInner, ← he, map_sub, LinearMap.sub_apply]) x

theorem closed (f : DZ L n) (x : V) :
    L.d (f.val.op x) = sign n • f.val.op (L.d x) :=
  sub_eq_zero.mp (f.property x)

def ev (f : DZ L n) (x : Z L i) : Z L (i+n) :=
  ⟨f.val.op x.val, f.val.graded i _ x.property.1, by
    rw [closed, x.property.2, map_zero, smul_zero]⟩

def action (f : HDer L n) (x : H L i) : H L (i+n) :=
  Quot.lift₂ (fun a : DZ L n => fun b : Z L i => cls L (ev a b)) (by
    intro a b c h
    obtain ⟨z, hz, he⟩ := h
    apply Quot.sound
    refine ⟨sign n • a.val.op z, ?_, ?_⟩
    · apply Submodule.smul_mem
      rw [show i+n+1 = i+1+n by omega]
      exact a.val.graded _ _ hz
    · change a.val.op b.val - a.val.op c.val = _
      rw [← map_sub, he, map_smul, closed, smul_smul]
      have hs : sign n * sign n = 1 := by unfold sign; split <;> norm_num
      rw [hs, one_smul]) (by
    intro a b c h
    obtain ⟨t, ht⟩ := h
    apply Quot.sound
    refine ⟨t.op c.val, ?_, ?_⟩
    · rw [add_assoc]
      exact t.graded _ _ c.property.1
    · change a.val.op c.val - b.val.op c.val = _
      rw [ht, OMA.S_mo_196228_c2.comm, c.property.2, map_zero, smul_zero, sub_zero]) f x

def combo (x : Z L i) (r : ℚ) (y : Z L i) : Z L i :=
  ⟨x.val + r • y.val, (L.g i).add_mem x.property.1 ((L.g i).smul_mem r y.property.1),
    by rw [map_add, map_smul, x.property.2, y.property.2, smul_zero, add_zero]⟩

def lin (x : H L i) (r : ℚ) (y : H L i) : H L i :=
  Quot.lift₂ (fun a b : Z L i => cls L (combo a r b)) (by
    intro a b c h
    obtain ⟨z, hz, he⟩ := h
    apply Quot.sound
    refine ⟨r • z, (L.g _).smul_mem r hz, ?_⟩
    change (a.val + r • b.val) - (a.val + r • c.val) = _
    rw [map_smul, ← he, smul_sub]
    abel) (by
    intro a b c h
    obtain ⟨z, hz, he⟩ := h
    apply Quot.sound
    refine ⟨z, hz, ?_⟩
    change (a.val + r • c.val) - (b.val + r • c.val) = _
    rw [← he]
    abel) x y

def bracket (x : H L i) (y : H L j) : H L (i+j) :=
  (show j+i = i+j by omega) ▸ action (adj x) y

def regrade (h : i = j) (x : Z L i) : Z L j :=
  ⟨x.val, h ▸ x.property⟩

theorem moveClass (h : i = j) (x : Z L i) :
    (h ▸ cls L x : H L j) = cls L (regrade h x) := by
  subst j
  rfl

def bracketCycle (x : Z L i) (y : Z L j) : Z L (i+j) :=
  regrade (add_comm j i) (ev (adjCycle x) y)

theorem brCls (x : Z L i) (y : Z L j) :
    bracket (cls L x) (cls L y) = cls L (bracketCycle x y) :=
  moveClass (add_comm j i) (ev (adjCycle x) y)

theorem actCls (f : DZ L n) (x : Z L i) :
    action (dcls L f) (cls L x) = cls L (ev f x) := rfl

theorem linCls (x : Z L i) (r : ℚ) (y : Z L i) :
    lin (cls L x) r (cls L y) = cls L (combo x r y) := rfl

end DerHomology

open DerHomology

theorem OMA.solution : type_of% @OMA.S_mo_196228_c2.main := by
  intro V instV instQ L
  refine ⟨fun _ => lin, fun _ _ => bracket, fun _ => adj, fun _ _ => action,
    fun _ x y r => ⟨combo x r y, rfl, rfl⟩,
    fun _ _ x y => ⟨bracketCycle x y, rfl, brCls x y⟩,
    fun _ x => ⟨adjCycle x, rfl, rfl⟩,
    fun _ _ f x => ⟨ev f x, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro i j x y
    unfold bracket
    exact (show ∀ (a b : ℤ) (h : a = b) (w : H L a),
      w = (h.symm ▸ (h ▸ w : H L b) : H L a) from by
        intro a b h w
        subst b
        rfl) _ _ (add_comm j i) (action (adj x) y)
  · intro n i f x y r
    refine Quot.inductionOn f fun a => Quot.inductionOn x fun b => Quot.inductionOn y fun c => ?_
    apply congrArg (cls L (i := i+n))
    apply Subtype.ext
    change a.val.op (b.val + r • c.val) = a.val.op b.val + r • a.val.op c.val
    rw [map_add, map_smul]
  · intro n i j f x y
    refine Quot.inductionOn f fun a => Quot.inductionOn x fun b => Quot.inductionOn y fun c => ?_
    change action (dcls L a) (bracket (cls L b) (cls L c)) =
      lin ((show i+n+j = i+j+n by omega) ▸ bracket (action (dcls L a) (cls L b)) (cls L c))
        (sign (n*i)) ((show i+(j+n) = i+j+n by omega) ▸
          bracket (cls L b) (action (dcls L a) (cls L c)))
    simp only [brCls, actCls, moveClass, linCls]
    apply congrArg (cls L (i := i+j+n))
    apply Subtype.ext
    exact a.val.rule i b.val c.val b.property.1
