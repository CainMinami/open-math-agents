import OMAStatements.S_mo_470992_c2

open OMA.S_mo_470992_c2

namespace AtomicForcing

variable {X Y : Type}

def atom (x : X) : Cond X := ⟨{x}, Set.singleton_nonempty x⟩
def atPoint (x : X) : Set (Cond X) := {p | x ∈ p.val}

lemma below (x : X) (p : Cond X) : atom x ≤ p ↔ x ∈ p.val :=
  Set.singleton_subset_iff

lemma pointGeneric (x : X) : Generic (atPoint x) := by
  have hx : atom x ∈ atPoint x := Set.mem_singleton x
  refine ⟨⟨_, hx⟩, fun p hp q hpq => hpq hp, ?_, ?_⟩
  · exact fun p hp q hq => ⟨_, hx, (below x p).mpr hp, (below x q).mpr hq⟩
  · intro D hd
    obtain ⟨q, hq, hle⟩ := hd (atom x)
    obtain ⟨y, hy⟩ := q.property
    have he : y = x := hle hy
    exact ⟨q, show x ∈ q.val from he ▸ hy, hq⟩

lemma principal {G : Set (Cond X)} (hg : Generic G) : ∃ x, G = atPoint x := by
  obtain ⟨_, up, dir, meet⟩ := hg
  obtain ⟨_, ha, x, rfl⟩ := meet (Set.range atom) (by
    intro p
    obtain ⟨x, hx⟩ := p.property
    exact ⟨_, ⟨x, rfl⟩, (below x p).mpr hx⟩)
  refine ⟨x, Set.ext fun p => ⟨fun hp => ?_, fun hp => up _ ha p ((below x p).mpr hp)⟩⟩
  obtain ⟨r, _, hr, hs⟩ := dir p hp _ ha
  obtain ⟨y, hy⟩ := r.property
  have he : y = x := hs hy
  exact show x ∈ p.val from he ▸ hr hy

lemma eval (f : X → Y) (x : X) : evalName f (atPoint x) = atPoint (f x) := by
  ext p
  change (∃ y, x ∈ ({y} : Set X) ∧ f y ∈ p.val) ↔ f x ∈ p.val
  simp

lemma proj (f : X → Y) (x : X) : projected f (atPoint x) = atPoint (f x) := by
  apply Set.ext
  intro a
  constructor
  · rintro ⟨p, hp, hle⟩
    exact hle (show f x ∈ f '' p.val from ⟨x, hp, rfl⟩)
  · intro ha
    refine ⟨atom x, Set.mem_singleton x, ?_⟩
    change f '' {x} ⊆ a.val
    rw [Set.image_singleton, Set.singleton_subset_iff]
    exact ha

lemma joinRule (f : X → Y) (a : Cond Y) (R : Cond X → Prop)
    (hr : ∀ p, R p ↔ ∀ x ∈ p.val, f x ∈ a.val) :
    CompleteLatticeHom.setPreimage f a.val = ⨆ p : Cond X, ⨆ _ : R p, p.val := by
  apply le_antisymm
  · intro x hx
    have h : R (atom x) := (hr _).mpr (by
      intro y hy
      have he : y = x := hy
      exact he.symm ▸ (show f x ∈ a.val from hx))
    exact (le_iSup₂_of_le (atom x) h le_rfl : (atom x).val ≤
      ⨆ p : Cond X, ⨆ _ : R p, p.val) (Set.mem_singleton x)
  · exact iSup₂_le fun p hp x hx => (hr p).mp hp x hx

lemma nameRule (f : X → Y) (a : Cond Y) :
    CompleteLatticeHom.setPreimage f a.val = ⨆ p : Cond X, ⨆ _ : forcesMem p a f, p.val := by
  apply joinRule
  intro p
  constructor
  · intro hf x hx
    have h := hf _ (pointGeneric x) hx
    rw [eval] at h
    exact h
  · intro h G hg hp
    obtain ⟨x, rfl⟩ := principal hg
    rw [eval]
    exact h x hp

lemma inj {f : X → Y} (hf : Function.Surjective f) :
    Function.Injective (CompleteLatticeHom.setPreimage f) := by
  intro a b hab
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact Set.ext_iff.mp hab x

end AtomicForcing

open AtomicForcing

theorem OMA.solution : type_of% @OMA.S_mo_470992_c2.main := by
  let p : Fin 3 → Bool := ![true, true, false]
  let q : Fin 4 → Fin 3 := ![0, 0, 1, 2]
  let u : Fin 3 → Bool := ![true, false, false]
  let v : Fin 4 → Fin 3 := ![0, 1, 2, 2]
  have hp : Function.Surjective p := by unfold Function.Surjective; decide
  have hq : Function.Surjective q := by unfold Function.Surjective; decide
  have hu : Function.Surjective u := by unfold Function.Surjective; decide
  have hv : Function.Surjective v := by unfold Function.Surjective; decide
  have comm : ∀ x, p (v x) = u (q x) := by decide
  refine ⟨p, q, u, v, CompleteLatticeHom.setPreimage (p ∘ q),
    CompleteLatticeHom.setPreimage u, CompleteLatticeHom.setPreimage v,
    hp, hq, ?_, ?_, inj (hp.comp hq), inj hu, inj hv, ?_, nameRule u, nameRule v, ?_⟩
  · intro G hg
    obtain ⟨x, rfl⟩ := principal hg
    rw [eval]
    exact pointGeneric _
  · intro G hg
    obtain ⟨x, rfl⟩ := principal hg
    rw [proj, eval, eval, ← comm]
    refine ⟨pointGeneric _, pointGeneric _, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨v x, ha, rfl⟩
  · intro a
    apply joinRule
    exact fun b => Set.image_subset_iff
  · rintro ⟨k, hk, fac⟩
    have small : k (u ⁻¹' {false}) = {3} := by
      rw [show k (u ⁻¹' {false}) = (p ∘ q) ⁻¹' {false} from fac {false}]
      ext x
      change (p (q x) = false) ↔ x = 3
      fin_cases x <;> decide
    have sub : ({1} : Set (Fin 3)) < u ⁻¹' {false} := by
      refine lt_of_le_not_ge (Set.singleton_subset_iff.mpr rfl) ?_
      intro h
      have bad : (2 : Fin 3) = 1 := h (show (2 : Fin 3) ∈ u ⁻¹' {false} from rfl)
      exact (by decide : (2 : Fin 3) ≠ 1) bad
    have ne : k {1} ≠ ⊥ := by
      rw [← map_bot k]
      exact fun he => Set.singleton_ne_empty _ (hk he)
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr ne
    have le := OrderHomClass.mono k sub.le
    rw [small] at le
    have he : x = 3 := le hx
    exact sub.ne (hk (le_antisymm (OrderHomClass.mono k sub.le) (by
      rw [small]
      apply Set.singleton_subset_iff.mpr
      exact he ▸ hx)))
