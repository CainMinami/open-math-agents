import OMAStatements.S_mo_202601_c2

open SimpleGraph OMA.S_mo_202601_c2

namespace AbelCriterion

variable {G : Type} [Group G]

abbrev V (G : Type) [Group G] := {x : G // x ≠ 1}
abbrev Pr (G : Type) := {p : ℕ // p.Prime ∧ p ∣ Nat.card G}

lemma propagate {α : Type} {Γ : SimpleGraph α} (P : α → Prop)
    (step : ∀ x y, Γ.Adj x y → P x → P y) {x y : α}
    (h : Γ.Reachable x y) (hx : P x) : P y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hx
  | tail _ e ih => exact step _ _ e ih

lemma link {x y : V G} (h : Commute x.val y.val) : (commGraph G).Reachable x y := by
  by_cases e : x = y
  · rw [e]
  exact Adj.reachable (show (commGraph G).Adj x y from ⟨e, Or.inl h⟩)

lemma commuting {x y : V G} (h : (commGraph G).Adj x y) : Commute x.val y.val :=
  h.2.elim id fun e => e.symm

lemma divisor (x : V G) : ∃ p : Pr G, p.val ∣ orderOf x.val := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp x.property)
  exact ⟨⟨p,hp,hd.trans (orderOf_dvd_natCard _)⟩,hd⟩

lemma vertex (p : Pr G) (x : G) (h : orderOf x = p.val) : x ≠ 1 :=
  fun e => p.property.1.ne_one (h.symm.trans (orderOf_eq_one_iff.mpr e))

section
variable [Finite G]

lemma realize (p : Pr G) : ∃ x : V G, orderOf x.val = p.val := by
  let : Fact p.val.Prime := ⟨p.property.1⟩
  obtain ⟨x,h⟩ := exists_prime_orderOf_dvd_card' (G := G) p.val p.property.2
  exact ⟨⟨x,vertex p x h⟩,h⟩

lemma primeLink {x y : G} (h : Commute x y) {p q : Pr G}
    (hp : p.val ∣ orderOf x) (hq : q.val ∣ orderOf y) :
    (primeGraph G).Reachable p q := by
  by_cases e : p = q
  · rw [e]
  have a := orderOf_pow_orderOf_div (orderOf_pos x).ne' hp
  have b := orderOf_pow_orderOf_div (orderOf_pos y).ne' hq
  have cop := (Nat.coprime_primes p.property.1 q.property.1).mpr
    (fun he => e (Subtype.ext he))
  apply Adj.reachable
  refine ⟨e, Or.inl ⟨x ^ (orderOf x / p.val) * y ^ (orderOf y / q.val), ?_⟩⟩
  exact ((h.pow_pow (orderOf x / p.val) (orderOf y / q.val)).orderOf_mul_eq_mul_orderOf_of_coprime
    (by rwa [a,b])).trans (by rw [a,b])

lemma forward (h : (commGraph G).Connected) : (primeGraph G).Connected := by
  obtain ⟨x,hx⟩ := (connected_iff_exists_forall_reachable _).mp h
  obtain ⟨p,hp⟩ := divisor x
  refine (connected_iff_exists_forall_reachable _).mpr ⟨p, fun q => ?_⟩
  obtain ⟨y,hy⟩ := realize q
  refine propagate (Γ := commGraph G)
    (fun z => ∀ r : Pr G, r.val ∣ orderOf z.val → (primeGraph G).Reachable p r)
    ?_ (hx y) ?_ q hy.symm.dvd
  · intro u v e ih r hr
    obtain ⟨s,hs⟩ := divisor u
    exact (ih s hs).trans (primeLink (commuting e) hs hr)
  · exact fun _ hr => primeLink (Commute.refl _) hp hr

end

def cj (g : G) (x : V G) : V G :=
  ⟨MulAut.conj g x.val, fun h => x.property ((MulAut.conj g).injective
    (h.trans (map_one _).symm))⟩

lemma transport (g : G) {x y : V G} (h : (commGraph G).Reachable x y) :
    (commGraph G).Reachable (cj g x) (cj g y) :=
  propagate (fun z => (commGraph G).Reachable (cj g x) (cj g z))
    (fun _ _ e ih => ih.trans (link ((commuting e).map (MulAut.conj g)))) h .rfl

lemma cj_mul (g k : G) (x : V G) : cj (g*k) x = cj g (cj k x) := by
  apply Subtype.ext
  simp [cj, MulAut.conj_apply, mul_assoc]

lemma cj_one (x : V G) : cj 1 x = x := by
  apply Subtype.ext
  simp [cj]

def stabilizer (a : V G) : Subgroup G where
  carrier := {g | (commGraph G).Reachable a (cj g a)}
  one_mem' := by change (commGraph G).Reachable a (cj 1 a); rw [cj_one]
  mul_mem' := by
    intro g k hg hk
    change (commGraph G).Reachable a (cj (g*k) a)
    rw [cj_mul]
    exact Reachable.trans hg (transport g hk)
  inv_mem' := by
    intro g hg
    have h := (transport g⁻¹ (x := a) (y := cj g a) hg).symm
    rwa [← cj_mul, inv_mul_cancel, cj_one] at h

variable [Finite G]

/-- A component containing one element of order p contains the nonidentity
part of a whole Sylow p-subgroup. -/
def covers (a : V G) (p : Pr G) : Prop :=
  ∃ P : Sylow p.val G, ∀ y : V G, y.val ∈ P → (commGraph G).Reachable a y

omit [Finite G] in
lemma inSylow {p : Pr G} {x : V G} (hx : orderOf x.val = p.val) :
    ∃ P : Sylow p.val G, x.val ∈ P := by
  have h : IsPGroup p.val (Subgroup.zpowers x.val) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hx, pow_one])
  obtain ⟨P,hP⟩ := h.exists_le_sylow
  exact ⟨P,hP (Subgroup.mem_zpowers _)⟩

lemma coverOfOrder {a x : V G} {p : Pr G} (hx : orderOf x.val = p.val)
    (h : (commGraph G).Reachable a x) : covers a p := by
  let : Fact p.val.Prime := ⟨p.property.1⟩
  obtain ⟨P,hP⟩ := inSylow (p := p) (x := x) hx
  have : Nontrivial P := P.toSubgroup.nontrivial_iff_ne_bot.mpr (P.ne_bot_of_dvd_card p.property.2)
  have : Nontrivial (Subgroup.center P) := P.isPGroup'.center_nontrivial
  obtain ⟨z,hz⟩ := exists_ne (1 : Subgroup.center P)
  let w : V G := ⟨z.val.val, fun e => hz (Subtype.ext (Subtype.ext e))⟩
  have hw (u : V G) (hu : u.val ∈ P) : (commGraph G).Reachable u w :=
    link (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨u.val,hu⟩))
  exact ⟨P,fun y hy => (h.trans (hw x hP)).trans (hw y hy).symm⟩

lemma align {a x : V G} {p : Pr G} (h : covers a p) (hx : orderOf x.val = p.val) :
    ∃ g : G, (commGraph G).Reachable a (cj g x) := by
  let : Fact p.val.Prime := ⟨p.property.1⟩
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := inSylow (p := p) (x := x) hx
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G Q P
  refine ⟨g,hP _ ?_⟩
  rw [← hg]
  exact (Q.equivSMul g ⟨x.val,hQ⟩).property

lemma powerVertex (z : G) {p : Pr G} (hd : p.val ∣ orderOf z) :
    ∃ x : V G, orderOf x.val = p.val ∧ Commute x.val z := by
  have hx := orderOf_pow_orderOf_div (orderOf_pos z).ne' hd
  exact ⟨⟨_,vertex p _ hx⟩,hx,(Commute.refl z).pow_left _⟩

lemma crossEdge (a : V G) (p q : Pr G) (e : (primeGraph G).Adj p q)
    (h : covers a p) : covers a q := by
  have hex : ∃ z : G, orderOf z = p.val * q.val := by
    rcases e.2 with h' | ⟨z,hz⟩
    · exact h'
    · exact ⟨z,hz.trans (Nat.mul_comm _ _)⟩
  obtain ⟨z,hz⟩ := hex
  obtain ⟨x,hx,cx⟩ := powerVertex z (p := p) (hz ▸ dvd_mul_right _ _)
  obtain ⟨y,hy,cy⟩ := powerVertex z (p := q) (hz ▸ dvd_mul_left _ _)
  let w : V G := ⟨z,fun ez => p.property.1.not_dvd_one (by
    rw [← orderOf_eq_one_iff.mpr ez, hz]; exact dvd_mul_right _ _)⟩
  obtain ⟨g,hg⟩ := align (x := x) h hx
  apply coverOfOrder (x := cj g y) ((MulAut.conj g).orderOf_eq y.val |>.trans hy)
  exact hg.trans (transport g ((link (y := w) cx).trans (link cy.symm)))

lemma fullStabilizer {a : V G} (h : ∀ p : Pr G, covers a p) : stabilizer a = ⊤ := by
  apply Subgroup.index_eq_one.mp
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P,hP⟩ := h ⟨p,hp,hd.trans (stabilizer a).index_dvd_card⟩
  have le : P.toSubgroup ≤ stabilizer a := by
    intro g hg
    by_cases e : g = 1
    · exact e.symm ▸ (stabilizer a).one_mem
    let x : V G := ⟨g,e⟩
    have fixed : cj g x = x := by
      apply Subtype.ext
      simp [cj,x,MulAut.conj_apply]
    have hx := hP x hg
    have t := transport g hx.symm
    rw [fixed] at t
    exact hx.trans t
  exact P.not_dvd_index (hd.trans (Subgroup.index_dvd_of_le le))

lemma backward (h : (primeGraph G).Connected) : (commGraph G).Connected := by
  obtain ⟨p,hp⟩ := (connected_iff_exists_forall_reachable _).mp h
  obtain ⟨a,ha⟩ := realize p
  have allP (q : Pr G) : covers a q :=
    propagate (covers a) (crossEdge a) (hp q) (coverOfOrder (x := a) ha .rfl)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨a,fun y => ?_⟩
  obtain ⟨q,hq⟩ := divisor y
  obtain ⟨x,hx,cx⟩ := powerVertex y.val (p := q) hq
  obtain ⟨g,hg⟩ := align (x := x) (allP q) hx
  have hs : g⁻¹ ∈ stabilizer a := by rw [fullStabilizer allP]; trivial
  have t := transport g⁻¹ hg
  rw [← cj_mul, inv_mul_cancel, cj_one] at t
  exact (Reachable.trans hs t).trans (link cx)

end AbelCriterion

theorem OMA.solution : type_of% @OMA.S_mo_202601_c2.main := by
  intro G _ _
  exact ⟨AbelCriterion.forward, AbelCriterion.backward⟩
