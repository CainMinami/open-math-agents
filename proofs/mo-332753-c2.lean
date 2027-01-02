import OMAStatements.S_mo_332753_c2

open OMA.S_mo_332753_c2
namespace Count332753
noncomputable section
variable {n : ℕ} {d : Bool} {H : Sub n}

abbrev Fixed (d : Bool) (H : Sub n) :=
  {R : Fin n → Fin n → Prop // Valid d R ∧ H ≤ aut R}

abbrev Exact (d : Bool) (H : Sub n) :=
  {R : Fin n → Fin n → Prop // Valid d R ∧ aut R = H}

def project (R : Fixed d H) : Quot (step d H) → Prop :=
  Quot.lift (fun e : Arc n => R.val e.val.1 e.val.2) (by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨u,v⟩,k⟩ hstep
    rcases hstep with ⟨p,hp,hx,hy⟩ | ⟨hd,hx,hy⟩
    · change p x = u at hx
      change p y = v at hy
      subst u v
      exact propext ((R.property.2 hp : ∀ a b, R.val (p a) (p b) ↔ R.val a b) x y).symm
    · change x = v at hx
      change y = u at hy
      subst u v
      exact propext ⟨R.property.1.2 hd x y, R.property.1.2 hd y x⟩)

def expand (f : Quot (step d H) → Prop) : Fixed d H :=
  ⟨fun x y => if h : x ≠ y then f (Quot.mk _ ⟨(x,y),h⟩) else False, by
    refine ⟨⟨by simp, ?_⟩, ?_⟩
    · intro hd x y
      by_cases h : x = y
      · subst y; simp
      simp only [dif_pos (show x ≠ y from h), dif_pos (Ne.symm h)]
      exact (congrArg f (Quot.sound (r := step d H)
        (a := ⟨(x,y),h⟩) (b := ⟨(y,x),Ne.symm h⟩) (.inr ⟨hd,rfl,rfl⟩))).mp
    · intro p hp x y
      by_cases h : x = y
      · subst y; simp
      have k := p.injective.ne h
      simp only [dif_pos k, dif_pos (show x ≠ y from h)]
      exact (congrArg f (Quot.sound (r := step d H)
        (a := ⟨(x,y),h⟩) (b := ⟨(p x,p y),k⟩) (.inl ⟨p,hp,rfl,rfl⟩))).symm.to_iff⟩

theorem fixedCard : Nat.card (Fixed d H) = 2 ^ Nat.card (Quot (step d H)) := by
  let e : Fixed d H ≃ (Quot (step d H) → Prop) :=
    { toFun := project
      invFun := expand
      left_inv := by
        intro R
        apply Subtype.ext
        funext x y
        by_cases h : x = y
        · subst y; simp [expand, R.property.1.1]
        simp [expand, h, project]
      right_inv := by
        intro f
        funext q
        refine Quot.inductionOn q ?_
        rintro ⟨⟨x,y⟩,h⟩
        change x ≠ y at h
        simp [project, expand, h] }
  have hp : Nat.card Prop = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_prop]
  rw [Nat.card_congr e, Nat.card_fun, hp]

@[simp] theorem memAbove {K : Sub n} : K ∈ above H ↔ H < K := by
  simp [above]

theorem partitionCard (d : Bool) (H : Sub n) :
    Nat.card (Fixed d H) = Nat.card (Exact d H) + ∑ K ∈ above H, Nat.card (Exact d K) := by
  classical
  let s := insert H (above H)
  have hs (K : Sub n) : K ∈ s ↔ H ≤ K := by
    simp only [s, Finset.mem_insert, memAbove]
    exact ⟨by rintro (rfl | h); exact le_rfl; exact h.le,
      fun h => h.eq_or_lt.imp Eq.symm id⟩
  let e : Fixed d H ≃ Σ K : ↥s, Exact d K.val :=
    { toFun := fun R => ⟨⟨aut R.val, (hs _).mpr R.property.2⟩, R.val, R.property.1, rfl⟩
      invFun := fun ⟨K,R⟩ => ⟨R.val, R.property.1, R.property.2.symm ▸ (hs _).mp K.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨K,hK⟩,⟨R,hR,hEq⟩⟩
        change aut R = K at hEq
        subst K
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  change (∑ K ∈ s.attach, Nat.card (Exact d K.val)) = _
  rw [Finset.sum_attach s (fun K => Nat.card (Exact d K))]
  exact Finset.sum_insert (by simp)

theorem compute (d : Bool) (t : ℕ) (H : Sub n) (ht : (above H).card < t) :
    frequency d t H = Nat.card (Exact d H) := by
  induction t generalizing H with
  | zero => omega
  | succ t ih =>
    rw [frequency, ← fixedCard, partitionCard]
    have he : (∑ K ∈ above H, frequency d t K) = ∑ K ∈ above H, Nat.card (Exact d K) := by
      refine Finset.sum_congr rfl fun K hk => ih K ?_
      have hl : above K ⊂ above H := by
        refine ⟨fun L hL => memAbove.mpr ((memAbove.mp hk).trans (memAbove.mp hL)),
          fun h => ?_⟩
        exact (lt_irrefl K) (memAbove.mp (h hk))
      have := Finset.card_lt_card hl
      omega
    rw [he, Nat.add_sub_cancel]

theorem full (d : Bool) (H : Sub n) :
    Nat.card (Exact d H) = frequency d (Nat.card (Sub n) + 1) H := by
  apply Eq.symm
  apply compute
  let := Fintype.ofFinite (Sub n)
  rw [Nat.card_eq_fintype_card]
  exact Nat.lt_succ_of_le (Finset.card_le_univ _)

theorem spec (d : Bool) (n : ℕ) : occurs d n = spectrum d n := by
  ext H
  change (∃ R, Valid d R ∧ aut R = H) ↔ 0 < frequency d (Nat.card (Sub n) + 1) H
  rw [← full, Nat.card_pos_iff]
  exact ⟨fun ⟨R,h⟩ => ⟨⟨R,h⟩,inferInstance⟩, fun ⟨⟨R,h⟩,_⟩ => ⟨R,h⟩⟩

end
end Count332753

namespace Frame332753
open Sum
noncomputable section
variable {n t q : ℕ}

abbrev A (n t : ℕ) := Fin (n + 5 + t)
abbrev D (n q : ℕ) := Fin n ⊕ (Fin n × Fin n) ⊕ Equiv.Perm (Fin n) ⊕ Fin q
abbrev V (n t q : ℕ) := A n t ⊕ A n t ⊕ D n q

/- 路径上每个点带一片叶子。其余顶点分别代表值、位置与值的配对、
排列和至多一个补点。每个这样的顶点连到路径起点和一个正编号。 -/
open Classical in
def tag (H : Sub n) : D n q → ℕ
  | inl _ => 1
  | inr (inl ix) => 5 + ix.1.val
  | inr (inr (inl p)) => if p ∈ H then 2 else 3
  | inr (inr (inr _)) => 4

def incidence : D n q → D n q → Prop
  | inl x, inr (inl ix) => x = ix.2
  | inr (inl ix), inl x => x = ix.2
  | inr (inr (inl p)), inr (inl ix) => p ix.1 = ix.2
  | inr (inl ix), inr (inr (inl p)) => p ix.1 = ix.2
  | _, _ => False

def edge (H : Sub n) : V n t q → V n t q → Prop
  | inl i, inl j => i.val + 1 = j.val ∨ j.val + 1 = i.val
  | inl i, inr (inl j) => i = j
  | inr (inl j), inl i => i = j
  | inl i, inr (inr x) => i.val = 0 ∨ i.val = tag H x
  | inr (inr x), inl i => i.val = 0 ∨ i.val = tag H x
  | inr (inr x), inr (inr y) => incidence x y
  | _, _ => False

variable (H : Sub n)

theorem valid (d : Bool) : Valid d (edge (t := t) (q := q) H) := by
  constructor
  · rintro (i | i | x | ix | p | a) <;> simp [edge, incidence]
  · rintro _ (i | i | x | ix | p | a) (j | j | y | jy | r | b) <;>
      simp [edge, incidence, or_comm]

theorem tagBounds (x : D n q) : 0 < tag H x ∧ tag H x < n + 5 + t := by
  rcases x with x | ix | p | a <;> simp only [tag]
  · omega
  · omega
  · split <;> omega
  · omega

def leaf (x : V n t q) := ∀ y z, edge H x y → edge H x z → y = z

theorem pendant (i : A n t) : leaf (q := q) H (inr (inl i)) := by
  rintro (a | a | a) (b | b | b) <;> simp [edge]; grind

theorem notLeaf (i : A n t) : ¬ leaf (q := q) H (inl i) := by
  intro h
  let j : A n t := ⟨if i.val = 0 then 1 else i.val - 1, by split <;> omega⟩
  have e : (edge (t := t) (q := q) H) (inl i) (inl j) := by simp only [edge, j]; split <;> omega
  have := h _ _ e (show (edge (t := t) (q := q) H) (inl i) (inr (inl i)) from rfl)
  contradiction

theorem dataNotLeaf (x : D n q) : ¬ leaf (t := t) H (inr (inr x)) := by
  intro h
  have b := tagBounds (t := t) H x
  let i : A n t := ⟨tag H x, b.2⟩
  have e := h (inl (⟨0, by omega⟩ : A n t)) (inl i) (.inl rfl) (.inr rfl)
  exact b.1.ne (congrArg Fin.val (Sum.inl.inj e))

variable {H}
abbrev Auto (H : Sub n) (t q : ℕ) := ↥(aut (edge (t := t) (q := q) H))
variable (p : Auto H t q)

theorem adj (x y : V n t q) : (edge (t := t) (q := q) H) (p.val x) (p.val y) ↔ (edge (t := t) (q := q) H) x y := p.property x y

theorem mapLeaf (x : V n t q) (hx : leaf H x) : leaf H (p.val x) := by
  intro y z
  obtain ⟨u,rfl⟩ := p.val.surjective y
  obtain ⟨v,rfl⟩ := p.val.surjective z
  exact fun a b => congrArg p.val (hx _ _ ((adj p _ _).mp a) ((adj p _ _).mp b))

theorem mapPendant (i : A n t) : ∃ j : A n t, p.val (inr (inl i)) = inr (inl j) := by
  have h := mapLeaf p _ (pendant H i)
  rcases e : p.val (inr (inl i)) with j | j | x <;> rw [e] at h
  · exact (notLeaf H j h).elim
  · exact ⟨j,rfl⟩
  · exact (dataNotLeaf H x h).elim

theorem mapAnchor (i : A n t) : ∃ j : A n t, p.val (inl i) = inl j := by
  obtain ⟨j,hj⟩ := mapPendant p i
  have h := (adj p (inl i) (inr (inl i))).mpr rfl
  rw [hj] at h
  rcases e : p.val (inl i) with a | b | x <;> rw [e] at h
  · exact ⟨a,rfl⟩
  · exact False.elim h
  · exact False.elim h

theorem mapData (x : D n q) : ∃ y : D n q, p.val (inr (inr x)) = inr (inr y) := by
  generalize he : p.val (inr (inr x)) = z
  have h : (p⁻¹ : Auto H t q).val z = inr (inr x) := by
    rw [← he]; exact p.val.symm_apply_apply _
  rcases z with a | b | y
  · obtain ⟨j,hj⟩ := mapAnchor p⁻¹ a
    rw [hj] at h; contradiction
  · obtain ⟨j,hj⟩ := mapPendant p⁻¹ b
    rw [hj] at h; cases h
  · exact ⟨y,rfl⟩

variable (hn : 1 ≤ n)
include hn

theorem fixRoot : p.val (inl (⟨0, by omega⟩ : A n t)) = inl (⟨0, by omega⟩ : A n t) := by
  obtain ⟨j,hj⟩ := mapAnchor p (⟨0, by omega⟩ : A n t)
  have all (x : D n q) : j.val = 0 ∨ j.val = tag H x := by
    obtain ⟨y,hy⟩ := mapData p⁻¹ x
    have he : p.val (inr (inr y)) = inr (inr x) := by
      rw [← hy]; exact p.val.apply_symm_apply _
    have h := (adj p (inl (⟨0, by omega⟩ : A n t)) (inr (inr y))).mpr (.inl rfl)
    rw [hj, he] at h
    exact h
  have a := all (inl ⟨0,hn⟩)
  have b := all (inr (inr (inl 1)))
  simp only [tag, H.one_mem, if_true] at a b
  rw [hj]
  exact congrArg Sum.inl (Fin.ext (show j.val = 0 by omega))

theorem fixAnchor (i : A n t) : p.val (inl i) = inl i := by
  suffices ∀ k : ℕ, ∀ j : A n t, j.val < k → p.val (inl j) = inl j from
    this _ i i.isLt
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases z : j.val = 0
    · rw [show j = (⟨0, by omega⟩ : A n t) from Fin.ext z]
      exact fixRoot p hn
    let u : A n t := ⟨j.val - 1, by omega⟩
    have hu : u.val + 1 = j.val := Nat.sub_add_cancel (by omega)
    obtain ⟨v,hv⟩ := mapAnchor p j
    have he := (adj p (inl u) (inl j)).mpr (.inl hu)
    rw [ih u (by omega),hv] at he
    change u.val + 1 = v.val ∨ v.val + 1 = u.val at he
    rcases he with h | h
    · exact hv.trans (congrArg Sum.inl (Fin.ext (h.symm.trans hu)))
    · have eq := p.val.injective (hv.trans (ih v (by omega)).symm)
      have := congrArg Fin.val (Sum.inl.inj eq)
      omega

theorem fixPendant (i : A n t) : p.val (inr (inl i)) = inr (inl i) := by
  obtain ⟨j,hj⟩ := mapPendant p i
  have he := (adj p (inl i) (inr (inl i))).mpr rfl
  rw [fixAnchor p hn, hj] at he
  change i = j at he
  rw [hj, he]

theorem sameTag (x : D n q) : ∃ y : D n q, p.val (inr (inr x)) = inr (inr y) ∧
    tag H x = tag H y := by
  obtain ⟨y,hy⟩ := mapData p x
  refine ⟨y,hy,?_⟩
  have b := tagBounds (t := t) H x
  let i : A n t := ⟨tag H x, b.2⟩
  have he := (adj p (inl i) (inr (inr x))).mpr (.inr rfl)
  rw [fixAnchor p hn,hy] at he
  exact Or.resolve_left he b.1.ne'

abbrev value (x : Fin n) : V n t q := inr (inr (inl x))
abbrev cell (i x : Fin n) : V n t q := inr (inr (inr (inl (i,x))))
abbrev row (r : Equiv.Perm (Fin n)) : V n t q := inr (inr (inr (inr (inl r))))
abbrev pad (a : Fin q) : V n t q := inr (inr (inr (inr (inr a))))

theorem onValue (x : Fin n) : ∃ y : Fin n, p.val (value x) = value y := by
  obtain ⟨y,hy,h⟩ := sameTag p hn (inl x)
  rcases y with y | iy | r | a
  · exact ⟨y,hy⟩
  all_goals simp only [tag] at h; first | omega | split at h <;> omega

theorem onCell (i x : Fin n) : ∃ y : Fin n, p.val (cell i x) = cell i y := by
  obtain ⟨u,hu,h⟩ := sameTag p hn (inr (inl (i,x)))
  rcases u with y | ⟨j,y⟩ | r | a
  · simp only [tag] at h; omega
  · simp [tag] at h
    have hij : i = j := Fin.ext h
    subst j
    exact ⟨y,hu⟩
  · simp only [tag] at h; split at h <;> omega
  · simp only [tag] at h; omega

theorem onRow (r : Equiv.Perm (Fin n)) :
    ∃ s : Equiv.Perm (Fin n), p.val (row r) = row s ∧ (r ∈ H ↔ s ∈ H) := by
  obtain ⟨u,hu,h⟩ := sameTag p hn (inr (inr (inl r)))
  rcases u with y | iy | s | a
  · simp only [tag] at h; split at h <;> omega
  · simp only [tag] at h; split at h <;> omega
  · refine ⟨s,hu,?_⟩
    simp only [tag] at h
    split_ifs at h <;> simp_all
  · simp only [tag] at h; split at h <;> omega

theorem onPad (hq : q ≤ 1) (a : Fin q) : p.val (pad a) = pad a := by
  obtain ⟨u,hu,h⟩ := sameTag p hn (inr (inr (inr a)))
  rcases u with y | iy | s | b
  · simp [tag] at h
  · simp only [tag] at h; omega
  · simp only [tag] at h; split at h <;> omega
  · have : a = b := by omega
    subst b
    exact hu

omit hn

def shift (g : H) : Equiv.Perm (D n q) :=
  Equiv.sumCongr g.val (Equiv.sumCongr (Equiv.prodCongr (Equiv.refl _) g.val)
    (Equiv.sumCongr (Equiv.mulLeft g.val) (Equiv.refl _)))

def move (g : H) : Equiv.Perm (V n t q) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (shift g))

theorem tagShift (g : H) (x : D n q) : tag H (shift g x) = tag H x := by
  rcases x with x | ⟨i,x⟩ | r | a
  · rfl
  · rfl
  · change tag H (inr (inr (inl (g.val * r))) : D n q) = _
    simp only [tag]
    have hh : g.val * r ∈ H ↔ r ∈ H := H.mul_mem_cancel_left g.property
    split_ifs <;> tauto
  · rfl

theorem incShift (g : H) (x y : D n q) : incidence (shift g x) (shift g y) ↔ incidence x y := by
  rcases x with x | ⟨i,x⟩ | r | a <;> rcases y with y | ⟨j,y⟩ | s | b <;>
    first | exact Iff.rfl | exact g.val.injective.eq_iff

theorem moveAut (g : H) : move g ∈ aut (edge (t := t) (q := q) H) := by
  rintro (i | i | x) (j | j | y) <;> try exact Iff.rfl
  · change (i.val = 0 ∨ i.val = tag H (shift g y)) ↔ _
    rw [tagShift]; rfl
  · change (j.val = 0 ∨ j.val = tag H (shift g x)) ↔ _
    rw [tagShift]; rfl
  · exact incShift g x y

def liftGroup (H : Sub n) (t q : ℕ) : H →* Auto H t q where
  toFun g := ⟨move g, moveAut g⟩
  map_one' := by
    apply Subtype.ext
    apply Equiv.ext
    rintro (i | i | x | ⟨i,x⟩ | r | a) <;> rfl
  map_mul' := by
    intro g h
    apply Subtype.ext
    apply Equiv.ext
    rintro (i | i | x | ⟨i,x⟩ | r | a) <;> rfl

theorem faithful : Function.Injective (liftGroup H t q) := by
  intro g h he
  apply Subtype.ext
  apply Equiv.ext
  intro x
  have e := congrArg (fun a : Auto H t q => a.val (value x)) he
  change value (t := t) (q := q) (g.val x) = value (h.val x) at e
  simpa [value] using e

include hn
theorem onto (hq : q ≤ 1) : Function.Surjective (liftGroup H t q) := by
  intro a
  obtain ⟨s,hs,hm⟩ := onRow a hn 1
  have hv (x : Fin n) : a.val (value x) = value (s x) := by
    obtain ⟨y,hy⟩ := onValue a hn x
    obtain ⟨z,hz⟩ := onCell a hn x x
    have e := (adj a (row 1) (cell x x)).mpr rfl
    have f := (adj a (value x) (cell x x)).mpr rfl
    rw [hs,hz] at e
    rw [hy,hz] at f
    change s x = z at e
    change y = z at f
    rw [hy,f,e]
  have hc (i x : Fin n) : a.val (cell i x) = cell i (s x) := by
    obtain ⟨z,hz⟩ := onCell a hn i x
    have e := (adj a (value x) (cell i x)).mpr rfl
    rw [hv,hz] at e
    change s x = z at e
    rw [hz,e]
  have hr (r : Equiv.Perm (Fin n)) : a.val (row r) = row (s * r) := by
    obtain ⟨w,hw,_⟩ := onRow a hn r
    suffices w = s * r by rw [hw,this]
    apply Equiv.ext
    intro i
    have e := (adj a (row r) (cell i (r i))).mpr rfl
    rw [hw,hc] at e
    exact e
  refine ⟨⟨s,hm.mp H.one_mem⟩,?_⟩
  apply Subtype.ext
  apply Equiv.ext
  rintro (i | i | x | ⟨i,x⟩ | r | b)
  · exact (fixAnchor a hn i).symm
  · exact (fixPendant a hn i).symm
  · exact (hv x).symm
  · exact (hc i x).symm
  · exact (hr r).symm
  · exact (onPad a hn hq b).symm

omit hn

theorem transport {X : Type} {k : ℕ} (e : X ≃ Fin k) (R : X → X → Prop)
    (d : Bool) (hR : Valid d R) : ∃ K ∈ occurs d k, ∃ u : aut R ≃* K,
      ∀ (g : aut R) x, (u g).val (e x) = e (g.val x) := by
  let T (x y : Fin k) := R (e.symm x) (e.symm y)
  let f : aut R →* Equiv.Perm (Fin k) := e.permCongrHom.toMonoidHom.comp (aut R).subtype
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (e.permCongrHom.injective h)
  refine ⟨f.range, ⟨T,⟨fun x => hR.1 _, fun hd x y => hR.2 hd _ _⟩,?_⟩,
    MonoidHom.ofInjective hf,?_⟩
  swap
  · intro g x
    change e (g.val (e.symm (e x))) = _
    rw [Equiv.symm_apply_apply]
  ext u
  constructor
  · intro hu
    let v := e.permCongrHom.symm u
    have hv : v ∈ aut R := by
      intro x y
      have h : T (u (e x)) (u (e y)) ↔ T (e x) (e y) := hu _ _
      simp only [T, Equiv.symm_apply_apply] at h
      exact h
    exact ⟨⟨v,hv⟩,e.permCongrHom.apply_symm_apply u⟩
  · rintro ⟨v,rfl⟩ x y
    change R (e.symm (e (v.val (e.symm x)))) (e.symm (e (v.val (e.symm y)))) ↔ _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact v.property _ _

theorem realizes (hn : 1 ≤ n) (d c : Bool) {k : ℕ} (hk : bound n ≤ k) :
    covers c n k (occurs d k) := by
  let t := (k - bound n) / 2
  let q := (k - bound n) % 2
  have hq : q ≤ 1 := by unfold q; omega
  have hcard : Nat.card (V n t q) = k := by
    simp only [V, D, A, Nat.card_sum, Nat.card_prod, Nat.card_perm, Nat.card_fin]
    unfold t q
    unfold bound at *
    omega
  intro H
  let a := Finite.equivFinOfCardEq hcard
  obtain ⟨K,hK,e,he⟩ := transport a (edge H) d (valid H d)
  let g := MulEquiv.ofBijective (liftGroup H t q) ⟨faithful, onto hn hq⟩
  let i : Fin n ↪ Fin k := ⟨fun x => a (value x), by
    intro x y h
    simpa [value] using a.injective h⟩
  refine ⟨K,hK,g.trans e,fun _ => ⟨i,?_⟩⟩
  intro h x
  exact he (g h) (value x)

theorem embed {m : ℕ} (H : Sub n) (h : Nat.card H = m) :
    ∃ L : Sub m, Nonempty (H ≃* L) := by
  let e := Finite.equivFinOfCardEq h
  let f := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom H H)
  refine ⟨f.range, ⟨MonoidHom.ofInjective (f := f) ?_⟩⟩
  intro a b he
  have hab : MulAction.toPermHom H H a = MulAction.toPermHom H H b :=
    e.permCongrHom.injective he
  have eq : a * (1 : H) = b * 1 := DFunLike.congr_fun hab 1
  simpa using eq

def changeDegree {k : ℕ} (S : Set (Sub n)) : Set (Sub k) :=
  {K | ∃ H ∈ S, Nonempty (H ≃* K)}

theorem typeBound {k m : ℕ} {S : Set (Sub n)} {T : Set (Sub k)}
    (h : ∀ H ∈ S, Nat.card H = m → ∃ K ∈ T, Nonempty (H ≃* K)) :
    (types m S).ncard ≤ (types m T).ncard := by
  have key {H : Sub n} {K : Sub k} (e : H ≃* K) :
      changeDegree {P : Sub n | Nonempty (H ≃* P)} =
        {Q : Sub k | Nonempty (K ≃* Q)} := by
    ext Q
    constructor
    · rintro ⟨P,⟨u⟩,⟨v⟩⟩
      exact ⟨(e.symm.trans u).trans v⟩
    · rintro ⟨v⟩
      exact ⟨H,⟨MulEquiv.refl _⟩,⟨e.trans v⟩⟩
  refine Set.ncard_le_ncard_of_injOn (changeDegree (n := n) (k := k)) ?_ ?_
  · rintro _ ⟨H,⟨hH,hc⟩,rfl⟩
    obtain ⟨K,hK,⟨e⟩⟩ := h H hH hc
    exact ⟨K,⟨hK,(Nat.card_congr e.toEquiv).symm.trans hc⟩,(key e).symm⟩
  · rintro _ ⟨H,⟨hH,hc⟩,rfl⟩ _ ⟨J,⟨hJ,hj⟩,rfl⟩ he
    obtain ⟨K,_,⟨e⟩⟩ := h H hH hc
    obtain ⟨L,_,⟨f⟩⟩ := h J hJ hj
    have eq := (key e).symm.trans (he.trans (key f))
    have hK : K ∈ {Q : Sub k | Nonempty (K ≃* Q)} := ⟨MulEquiv.refl _⟩
    rw [eq] at hK
    obtain ⟨u⟩ := hK
    let g := (f.trans u).trans e.symm
    ext P
    exact ⟨fun ⟨v⟩ => ⟨g.trans v⟩, fun ⟨v⟩ => ⟨g.symm.trans v⟩⟩

theorem stable (d : Bool) {m : ℕ} (hm : 1 ≤ m) (hnm : bound m ≤ n) :
    (types m (occurs d n)).ncard = (types m (Set.univ : Set (Sub m))).ncard := by
  apply Nat.le_antisymm
  · apply typeBound
    intro H _ hc
    obtain ⟨K,e⟩ := embed H hc
    exact ⟨K,Set.mem_univ _,e⟩
  · apply typeBound
    intro H _ _
    obtain ⟨K,hK,e,_⟩ := realizes hm d false hnm H
    exact ⟨K,hK,⟨e⟩⟩

theorem least (hn : 1 ≤ n) (d c : Bool) :
    IsLeast {k : ℕ | 0 < k ∧ covers c n k (occurs d k)} (minimumSize d c n) := by
  let s := {k : ℕ | 0 < k ∧ k ≤ bound n ∧ covers c n k (spectrum d k)}
  have hb : bound n ∈ s :=
    ⟨by unfold bound; omega, le_rfl, by rw [← Count332753.spec]; exact realizes hn d c le_rfl⟩
  have hs : sInf s ∈ s := Nat.sInf_mem ⟨_,hb⟩
  refine ⟨⟨hs.1,?_⟩,?_⟩
  · rw [Count332753.spec]; exact hs.2.2
  · intro k hk
    by_cases h : k ≤ bound n
    · exact Nat.sInf_le (s := s) ⟨hk.1,h,by rw [← Count332753.spec]; exact hk.2⟩
    · exact hs.2.1.trans (le_of_not_ge h)

theorem directed : occurs false n ⊆ occurs true n := by
  rintro _ ⟨R,hR,rfl⟩
  exact ⟨R,⟨hR.1,by simp⟩,rfl⟩

end
end Frame332753

namespace Comparison332753
noncomputable section
variable {n k : ℕ} {Z : Type}

/- 换标号后仍可在指定的置换上测试群成员关系。 -/
def relabel (e : Z ≃ Fin k) (R : Z → Z → Prop) :=
  fun x y => R (e.symm x) (e.symm y)

theorem labelTest (e : Z ≃ Fin k) (R : Z → Z → Prop) (g : Equiv.Perm Z) :
    e.permCongrHom g ∈ aut (relabel e R) ↔ g ∈ aut R := by
  constructor
  · intro h x y
    have h' := (show ∀ u v, relabel e R (e (g (e.symm u))) (e (g (e.symm v))) ↔
      relabel e R u v from h) (e x) (e y)
    simpa [relabel] using h'
  · intro h x y
    change R (e.symm (e (g (e.symm x)))) (e.symm (e (g (e.symm y)))) ↔ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact h _ _

/- 三个点上的有向圈。无向图若允许这个旋转，就也允许反射。 -/
open Sum

def cyclePart (R : Fin n → Fin n → Prop) : Fin 3 ⊕ Fin n → Fin 3 ⊕ Fin n → Prop
  | inl i, inl j => j = i + 1
  | inr x, inr y => R x y
  | _,_ => False

def rot : Equiv.Perm (Fin 3) := Equiv.addRight 1
def flip3 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def firstThree (n : ℕ) (g : Equiv.Perm (Fin 3)) :=
  Equiv.sumCongr g (Equiv.refl (Fin n))

theorem rotMem (R : Fin n → Fin n → Prop) : firstThree n rot ∈ aut (cyclePart R) := by
  rintro (i|x) (j|y)
  · change (rot j = rot i + 1) ↔ j = i + 1
    exact rot.injective.eq_iff
  all_goals exact Iff.rfl

theorem noFlip (R : Fin n → Fin n → Prop) : firstThree n flip3 ∉ aut (cyclePart R) := by
  intro h
  have bad := (h (inl 0) (inl 1)).mpr (by exact rfl)
  exact (by decide : ¬ (flip3 1 = flip3 0 + 1)) bad

theorem forced {R : (Fin 3 ⊕ Fin n) → (Fin 3 ⊕ Fin n) → Prop}
    (hv : Valid false R) (hr : firstThree n rot ∈ aut R) : firstThree n flip3 ∈ aut R := by
  have a (x y : Fin 3 ⊕ Fin n) : R x y ↔ R y x :=
    ⟨hv.2 rfl x y,hv.2 rfl y x⟩
  have b (i j : Fin 3) : R (inl (rot i)) (inl (rot j)) ↔ R (inl i) (inl j) :=
    hr (inl i) (inl j)
  have c (i : Fin 3) (x : Fin n) : R (inl (rot i)) (inr x) ↔ R (inl i) (inr x) :=
    hr (inl i) (inr x)
  have inter (i : Fin 3) (x : Fin n) :
      R (inl (flip3 i)) (inr x) ↔ R (inl i) (inr x) := by
    fin_cases i
    · exact c 0 x
    · exact (c 0 x).symm
    · exact Iff.rfl
  rintro (i|x) (j|y)
  · change R (inl (flip3 i)) (inl (flip3 j)) ↔ R (inl i) (inl j)
    have e : R (inl 0) (inl 2) ↔ R (inl 1) (inl 2) :=
      (a _ _).trans (b 1 2)
    fin_cases i <;> fin_cases j <;>
      first | exact Iff.rfl | exact iff_of_false (hv.1 _) (hv.1 _) | exact a _ _ |
        exact e | exact e.symm | exact (a _ _).trans (e.trans (a _ _)) |
        exact (a _ _).trans (e.symm.trans (a _ _))
  · exact inter i y
  · exact (a _ _).trans ((inter j x).trans (a _ _))
  · exact Iff.rfl

def labels (n : ℕ) : (Fin 3 ⊕ Fin n) ≃ Fin (n+3) :=
  Finite.equivFinOfCardEq (by simp [add_comm])

theorem newGroup {R : Fin n → Fin n → Prop} (hv : Valid true R) :
    aut (relabel (labels n) (cyclePart R)) ∈ occurs true (n+3) \ occurs false (n+3) := by
  let e := labels n
  constructor
  · refine ⟨_,⟨?_,by simp⟩,rfl⟩
    intro x
    change ¬ cyclePart R (e.symm x) (e.symm x)
    rcases e.symm x with i|y
    · change ¬ i = i + 1
      fin_cases i <;> decide
    · exact hv.1 y
  · rintro ⟨T,hT,he⟩
    let U := fun x y => T (e x) (e y)
    have hU : Valid false U := ⟨fun x => hT.1 _,fun h x y => hT.2 h _ _⟩
    have test (g : Equiv.Perm (Fin 3 ⊕ Fin n)) : g ∈ aut U ↔ g ∈ aut (cyclePart R) := by
      rw [← labelTest e (cyclePart R) g, ← show aut T = aut (relabel e (cyclePart R)) from he]
      constructor
      · intro h x y
        exact h (e.symm x) (e.symm y) |>.trans (by simp [U])
      · intro h x y
        have h' : T (e (g (e.symm (e x)))) (e (g (e.symm (e y)))) ↔ T (e x) (e y) :=
          h (e x) (e y)
        simpa only [Equiv.symm_apply_apply] using h'
    exact noFlip R ((test _).mp (forced hU ((test _).mpr (rotMem R))))

theorem recoverCycle (R : Fin n → Fin n → Prop) (g : Equiv.Perm (Fin n)) :
    (labels n).permCongrHom (Equiv.sumCongr (Equiv.refl (Fin 3)) g) ∈
      aut (relabel (labels n) (cyclePart R)) ↔ g ∈ aut R := by
  rw [labelTest]
  constructor
  · exact fun h x y => h (inr x) (inr y)
  · rintro h (i|x) (j|y)
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact h x y


/- 用六个带标记的副本编码有向关系。每个点对应三角形 A X B，
A 侧挂一片叶子，B 侧挂长度为二的路径，弧对应额外的 A-B 边。 -/
inductive Role where
  | L | A | X | B | P | Q
  deriving DecidableEq
open Role
instance : Fintype Role := ⟨{L,A,X,B,P,Q}, by intro a; cases a <;> decide⟩
abbrev Node (n : ℕ) := Role × Fin n
variable (R : Fin n → Fin n → Prop)

def six : Node n → Node n → Prop
  | (L,i), (A,j) | (A,i), (L,j)
  | (A,i), (X,j) | (X,i), (A,j)
  | (B,i), (X,j) | (X,i), (B,j)
  | (B,i), (P,j) | (P,i), (B,j)
  | (P,i), (Q,j) | (Q,i), (P,j) => i = j
  | (A,i), (B,j) => i = j ∨ R i j
  | (B,i), (A,j) => j = i ∨ R j i
  | _, _ => False

theorem sixValid : Valid false (six R) := by
  constructor
  · rintro ⟨a,i⟩; cases a <;> simp [six]
  · rintro _ ⟨a,i⟩ ⟨b,j⟩; cases a <;> cases b <;> simp [six,eq_comm]

def thin (v : Node n) := ∀ y z, six R v y → six R v z → y = z
def near (v : Node n) := ∃ y, six R v y ∧ thin R y
def wide (v : Node n) := ∃ x y z, six R v x ∧ six R v y ∧ six R v z ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

theorem thinIff (a : Role) (i : Fin n) : thin R (a,i) ↔ a = L ∨ a = Q := by
  constructor
  · intro h
    cases a
    · exact .inl rfl
    · have := h (L,i) (X,i) rfl rfl; simp at this
    · have := h (A,i) (B,i) rfl rfl; simp at this
    · have := h (X,i) (P,i) rfl rfl; simp at this
    · have := h (B,i) (Q,i) rfl rfl; simp at this
    · exact .inr rfl
  · rintro (rfl|rfl) ⟨b,j⟩ ⟨c,k⟩ <;> cases b <;> cases c <;> simp [six] <;> grind

theorem nearIff (a : Role) (i : Fin n) : near R (a,i) ↔ a = A ∨ a = P := by
  constructor
  · rintro ⟨⟨b,j⟩,h,h'⟩
    rcases (thinIff R b j).mp h' with rfl|rfl <;> cases a <;> simp_all [six]
  · rintro (rfl|rfl)
    · exact ⟨(L,i),rfl,(thinIff ..).mpr (.inl rfl)⟩
    · exact ⟨(Q,i),rfl,(thinIff ..).mpr (.inr rfl)⟩

theorem wideIff (a : Role) (i : Fin n) : wide R (a,i) ↔ a = A ∨ a = B := by
  have small (u v : Node n) (h : ∀ y, six R (a,i) y → y = u ∨ y = v) :
      ¬ wide R (a,i) := by
    rintro ⟨x,y,z,hx,hy,hz,hxy,hyz,hxz⟩
    exact absurd (And.intro (h x hx) (And.intro (h y hy) (h z hz))) (by grind)
  constructor
  · intro h
    cases a
    · exfalso; apply small (A,i) (A,i) _ h
      rintro ⟨b,j⟩; cases b <;> simp [six,eq_comm]
    · exact .inl rfl
    · exfalso; apply small (A,i) (B,i) _ h
      rintro ⟨b,j⟩; cases b <;> simp [six,eq_comm]
    · exact .inr rfl
    · exfalso; apply small (B,i) (Q,i) _ h
      rintro ⟨b,j⟩; cases b <;> simp [six,eq_comm]
    · exfalso; apply small (P,i) (P,i) _ h
      rintro ⟨b,j⟩; cases b <;> simp [six,eq_comm]
  · rintro (rfl|rfl)
    · exact ⟨(L,i),(X,i),(B,i),rfl,rfl,.inl rfl,by simp⟩
    · exact ⟨(P,i),(X,i),(A,i),rfl,rfl,.inl rfl,by simp⟩

variable {R} (p : ↥(aut (six R)))

theorem preserveThin (v : Node n) (h : thin R v) : thin R (p.val v) := by
  intro x y
  obtain ⟨a,rfl⟩ := p.val.surjective x
  obtain ⟨b,rfl⟩ := p.val.surjective y
  exact fun hx hy => congrArg p.val (h a b ((p.property v a).mp hx) ((p.property v b).mp hy))

theorem preserveNear (v : Node n) (h : near R v) : near R (p.val v) := by
  obtain ⟨u,hu,t⟩ := h
  exact ⟨p.val u,(p.property _ _).mpr hu,preserveThin p u t⟩

theorem preserveWide (v : Node n) (h : wide R v) : wide R (p.val v) := by
  obtain ⟨x,y,z,hx,hy,hz,hxy,hyz,hxz⟩ := h
  exact ⟨p.val x,p.val y,p.val z,(p.property _ _).mpr hx,(p.property _ _).mpr hy,
    (p.property _ _).mpr hz,p.val.injective.ne hxy,p.val.injective.ne hyz,p.val.injective.ne hxz⟩

theorem roleMap (a : Role) (i : Fin n) (ha : a ≠ L) (ha' : a ≠ Q) :
    ∃ j, p.val (a,i) = (a,j) := by
  have prop (f : Node n → Prop)
      (hf : ∀ g : ↥(aut (six R)), ∀ v, f v → f (g.val v)) : f (a,i) ↔ f (p.val (a,i)) := by
    refine ⟨hf p _,fun h => ?_⟩
    have e := hf p⁻¹ _ h
    rwa [show (p⁻¹ : ↥(aut (six R))).val (p.val (a,i)) = (a,i) from p.val.symm_apply_apply _] at e
  have ht := prop (thin R) preserveThin
  have hw := prop (wide R) preserveWide
  have hn := prop (near R) preserveNear
  obtain ⟨b,j,hj⟩ : ∃ b j, p.val (a,i) = (b,j) := ⟨_,_,rfl⟩
  rw [hj,thinIff,thinIff] at ht
  rw [hj,wideIff,wideIff] at hw
  rw [hj,nearIff,nearIff] at hn
  have : a = b := by cases a <;> cases b <;> simp_all
  subst b
  exact ⟨j,hj⟩

theorem bundle (i : Fin n) : ∃ j, ∀ a, p.val (a,i) = (a,j) := by
  obtain ⟨j,hA⟩ := roleMap p A i (by decide) (by decide)
  obtain ⟨x,hX⟩ := roleMap p X i (by decide) (by decide)
  obtain ⟨b,hB⟩ := roleMap p B i (by decide) (by decide)
  obtain ⟨u,hP⟩ := roleMap p P i (by decide) (by decide)
  have e := (p.property (A,i) (X,i)).mpr rfl
  rw [hA,hX] at e
  change j = x at e
  subst x
  have e := (p.property (X,i) (B,i)).mpr rfl
  rw [hX,hB] at e
  change j = b at e
  subst b
  have e := (p.property (B,i) (P,i)).mpr rfl
  rw [hB,hP] at e
  change j = u at e
  subst u
  refine ⟨j,?_⟩
  intro a
  cases a
  · have ht := preserveThin p _ ((thinIff R L i).mpr (.inl rfl))
    have he := (p.property (A,i) (L,i)).mpr rfl
    rw [hA] at he
    rcases hv : p.val (L,i) with ⟨a,k⟩
    rw [hv,thinIff] at ht
    rw [hv] at he
    rcases ht with rfl | rfl
    · exact congrArg (fun z => (L,z)) (show j = k from he).symm
    · exact False.elim he
  · exact hA
  · exact hX
  · exact hB
  · exact hP
  · have ht := preserveThin p _ ((thinIff R Q i).mpr (.inr rfl))
    have he := (p.property (P,i) (Q,i)).mpr rfl
    rw [hP] at he
    rcases hv : p.val (Q,i) with ⟨a,k⟩
    rw [hv,thinIff] at ht
    rw [hv] at he
    rcases ht with rfl | rfl
    · exact False.elim he
    · exact congrArg (fun z => (Q,z)) (show j = k from he).symm

def copyPerm (g : Equiv.Perm (Fin n)) : Equiv.Perm (Node n) :=
  Equiv.prodCongr (Equiv.refl _) g

theorem copyMem (hR : Valid true R) (g : Equiv.Perm (Fin n)) :
    copyPerm g ∈ aut (six R) ↔ g ∈ aut R := by
  constructor
  · intro h i j
    have he : (g i = g j ∨ R (g i) (g j)) ↔ (i = j ∨ R i j) := h (A,i) (B,j)
    by_cases eq : i = j
    · subst j; simp [hR.1]
    simpa only [g.injective.eq_iff,eq,false_or] using he
  · rintro h ⟨a,i⟩ ⟨b,j⟩
    change six R (a,g i) (b,g j) ↔ six R (a,i) (b,j)
    cases a <;> cases b <;> simp [six,h i j,h j i]

def copyHom (hR : Valid true R) : aut R →* aut (six R) where
  toFun g := ⟨copyPerm g.val,(copyMem hR _).mpr g.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem copyIso (hR : Valid true R) : ∃ g : aut R ≃* aut (six R),
    ∀ (u : aut R) x, (g u).val (A,x) = (A,u.val x) := by
  refine ⟨MulEquiv.ofBijective (copyHom hR) ⟨?_,?_⟩,fun _ _ => rfl⟩
  · intro a b he
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact congrArg (fun g : ↥(aut (six R)) => (g.val (A,i)).2) he
  · intro g
    choose f hf using bundle g
    have inj : Function.Injective f := by
      intro x y he
      have eq : (A,x) = (A,y) := g.val.injective (by rw [hf,hf,he])
      exact congrArg Prod.snd eq
    let u := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    have hu : copyPerm u = g.val := by
      apply Equiv.ext
      rintro ⟨a,i⟩
      exact (hf i a).symm
    exact ⟨⟨u,(copyMem hR _).mp (hu.symm ▸ g.property)⟩,Subtype.ext hu⟩

def sixLabels (n : ℕ) : Node n ≃ Fin (6*n) := by
  have hc : Nat.card Role = 6 := by rw [Nat.card_eq_fintype_card]; decide
  exact Finite.equivFinOfCardEq (by rw [Node,Nat.card_prod,hc,Nat.card_fin])

/- 只需能从新群在若干指定置换上的成员关系恢复旧群。 -/
theorem countInjection {S : Set (Sub k)}
    (F : (Fin n → Fin n → Prop) → Sub k)
    (test : Equiv.Perm (Fin n) → Equiv.Perm (Fin k))
    (hF : ∀ R, Valid true R → F R ∈ S)
    (hTest : ∀ R, Valid true R → ∀ g, test g ∈ F R ↔ g ∈ aut R) :
    (occurs true n).ncard ≤ S.ncard := by
  classical
  have existsR (H : Sub n) : ∃ R, H ∈ occurs true n → Valid true R ∧ aut R = H := by
    by_cases h : H ∈ occurs true n
    · obtain ⟨R,hR,e⟩ := h
      exact ⟨R,fun _ => ⟨hR,e⟩⟩
    · exact ⟨fun _ _ => False,fun he => (h he).elim⟩
  choose r hr using existsR
  refine Set.ncard_le_ncard_of_injOn (fun H => F (r H)) (fun H h => hF _ (hr H h).1) ?_
  intro H hH K hK h
  change F (r H) = F (r K) at h
  ext g
  rw [← (hr H hH).2,← (hr K hK).2,← hTest _ (hr H hH).1,← hTest _ (hr K hK).1,h]

theorem gap (n : ℕ) :
    (occurs false (n+3)).ncard + (occurs true n).ncard ≤ (occurs true (n+3)).ncard := by
  have h : (occurs true n).ncard ≤ (occurs true (n+3) \ occurs false (n+3)).ncard :=
    countInjection (fun R => aut (relabel (labels n) (cyclePart R)))
      (fun g => (labels n).permCongrHom (Equiv.sumCongr (Equiv.refl (Fin 3)) g))
      (fun _ hR => newGroup hR) (fun R _ => recoverCycle R)
  have e := Set.ncard_sdiff_add_ncard_of_subset (Frame332753.directed (n := n+3))
  omega

theorem scaled (n : ℕ) : (occurs true n).ncard ≤ (occurs false (6*n)).ncard := by
  refine countInjection (fun R => aut (relabel (sixLabels n) (six R)))
    (fun g => (sixLabels n).permCongrHom (copyPerm g)) ?_ ?_
  · intro T _
    exact ⟨_,⟨fun x => (sixValid T).1 _,fun hd x y => (sixValid T).2 hd _ _⟩,rfl⟩
  · intro T hT g
    exact (labelTest _ _ _).trans (copyMem hT g)

open Frame332753 in
theorem boundFactor (hn : 1 ≤ n) (c : Bool) : minimumSize false c n ≤ 6 * minimumSize true c n := by
  have h := (least hn true c).1
  refine (least hn false c).2 ⟨Nat.mul_pos (by decide) h.1,?_⟩
  intro H
  obtain ⟨K,⟨T,hT,rfl⟩,e,he⟩ := h.2 H
  obtain ⟨g,hg⟩ := copyIso hT
  let a := sixLabels (minimumSize true c n)
  obtain ⟨L,hL,f,hf⟩ := transport a (six T) false (sixValid T)
  refine ⟨L,hL,(e.trans g).trans f,?_⟩
  intro hc
  obtain ⟨i,hi⟩ := he hc
  refine ⟨⟨fun x => a (Role.A,i x),?_⟩,?_⟩
  · intro x y heq
    exact i.injective (congrArg Prod.snd (a.injective heq))
  · intro u x
    change (f (g (e u))).val (a (Role.A,i x)) = a (Role.A,i (u.val x))
    rw [hf,hg,hi]

end
end Comparison332753

open Count332753 Frame332753 Comparison332753

theorem OMA.solution : type_of% @OMA.S_mo_332753_c2.main := by
  intro n hn
  refine ⟨?_,directed,?_,gap,scaled n,?_⟩
  · intro d
    refine ⟨full d,?_,by rw [spec],fun c => ⟨fun _ h => realizes hn d c h, least hn d c⟩⟩
    exact fun m hm _ => ⟨by rw [spec],stable d hm⟩
  · rintro m _ ⟨H,⟨h,hc⟩,rfl⟩
    exact ⟨H,⟨directed h,hc⟩,rfl⟩
  · intro c
    refine ⟨?_,boundFactor hn c⟩
    have h := (least hn false c).1
    refine (least hn true c).2 ⟨h.1,?_⟩
    intro H
    obtain ⟨K,hK,e⟩ := h.2 H
    exact ⟨K,directed hK,e⟩
