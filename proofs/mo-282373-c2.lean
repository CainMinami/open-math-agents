import OMAStatements.S_mo_282373_c2

open OMA.S_mo_282373_c2

namespace ThinModel

/-- Every descending membership path of length n ends at an ordinal. -/
def depth : ℕ → V → Prop
  | 0, x => x.IsOrdinal
  | n+1, x => ∀ y ∈ x, depth n y

lemma descend {n : ℕ} {x y : V} (hx : depth n x) (hy : y ∈ x) : depth n y := by
  induction n generalizing x y with
  | zero => exact ZFSet.IsOrdinal.mem hx hy
  | succ n ih =>
    rw [depth] at hx ⊢
    exact fun _ hz => ih (hx y hy) hz

lemma increase {m n : ℕ} {x : V} (hx : depth m x) (h : m ≤ n) : depth n x := by
  induction h with
  | refl => exact hx
  | step _ ih =>
    rw [depth]
    exact fun _ hy => descend ih hy

def bounded (A : Set V) : Prop := ∀ x ∈ A, ∃ n, depth n x

lemma stepBound (a : Ordinal.{0}) (A : Set V) (ha : bounded A) :
    bounded (step a A) := by
  have h0 : bounded (tall a A) := by
    rintro x (rfl | hx)
    · exact ⟨0, ZFSet.isOrdinal_toZFSet _⟩
    · exact ha x hx
  have h1 : bounded (pairs (tall a A)) := by
    rintro z (hz | ⟨x, hx, y, hy, rfl⟩)
    · exact h0 z hz
    obtain ⟨m, hm⟩ := h0 x hx
    obtain ⟨n, hn⟩ := h0 y hy
    refine ⟨max m n + 1, ?_⟩
    rw [depth]
    intro w hw
    rcases ZFSet.mem_pair.mp hw with rfl | rfl
    · exact increase hm (le_max_left _ _)
    · exact increase hn (le_max_right _ _)
  have h2 : bounded (unions (pairs (tall a A))) := by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact h1 z hz
    obtain ⟨n, hn⟩ := h1 x hx
    refine ⟨n+1, ?_⟩
    rw [depth]
    intro y hy
    obtain ⟨w, hw, hyw⟩ := ZFSet.mem_sUnion.mp hy
    exact descend (descend hn hw) hyw
  have h3 : bounded (separate (unions (pairs (tall a A)))) := by
    rintro z (hz | ⟨x, hx, p, v, _, rfl⟩)
    · exact h2 z hz
    obtain ⟨n, hn⟩ := h2 x hx
    refine ⟨n+1, ?_⟩
    rw [depth]
    exact fun _ hy => descend hn (ZFSet.mem_sep.mp hy).1
  rintro z (hz | ⟨x, hx, rfl⟩)
  · exact h3 z hz
  obtain ⟨n, hn⟩ := h3 x hx
  refine ⟨n+2, ?_⟩
  rw [depth]
  intro y hy
  have hs := ZFSet.mem_powerset.mp (ZFSet.mem_sep.mp hy).1
  rw [depth]
  exact fun _ hw => descend hn (ZFSet.subset_def.mp hs hw)

lemma stageBound (a : Ordinal.{0}) : bounded (stage a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    rw [stage]
    rintro x ⟨b, hb, hx⟩
    exact stepBound b _ (ih b hb) x hx

lemma enters {a : Ordinal.{0}} {x : V} (hx : x ∈ step a (stage a)) : G x := by
  refine ⟨Order.succ a, ?_⟩
  rw [stage]
  exact ⟨a, Order.lt_succ a, hx⟩

lemma obstruction (s : V) (ne : ∃ x : V, x ∈ s)
    (cl : ∀ x ∈ s, ({x} : V) ∈ s) (n : ℕ) : ∃ y ∈ s, ¬ depth n y := by
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := ne
    refine ⟨{{x}}, cl _ (cl _ hx), ?_⟩
    rw [depth]
    intro h
    have he : x ∈ ({{x}} : V) :=
      h.mem_trans (ZFSet.mem_singleton.mpr rfl) (ZFSet.mem_singleton.mpr rfl)
    have hm : x ∈ ({x} : V) := ZFSet.mem_singleton.mpr rfl
    rw [← ZFSet.mem_singleton.mp he] at hm
    exact ZFSet.mem_irrefl x hm
  | succ n ih =>
    obtain ⟨x, hx, hn⟩ := ih
    refine ⟨{x}, cl x hx, ?_⟩
    rw [depth]
    exact fun h => hn (h x (ZFSet.mem_singleton.mpr rfl))

end ThinModel

open ThinModel

theorem OMA.solution : type_of% @OMA.S_mo_282373_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · apply enters (a := 0)
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl Ordinal.toZFSet_zero.symm))))
  · rintro x ⟨a, hx⟩
    apply enters (a := a)
    exact Or.inl (Or.inl (Or.inl (Or.inr
      ⟨x, Or.inr hx, x, Or.inr hx, (ZFSet.pair_eq_singleton x).symm⟩)))
  · rintro ⟨s, ⟨a, hs⟩, ne, cl⟩
    obtain ⟨n, hn⟩ := stageBound a s hs
    obtain ⟨y, hy, bad⟩ := obstruction s ne cl n
    exact bad (descend hn hy)
