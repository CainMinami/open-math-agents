import OMAStatements.S_mo_68586_c2

open Set Filter Topology OMA.S_mo_68586_c2
noncomputable section
namespace Comb68586

def C : Set (ℝ × ℝ) := {p | p.2 = 0 ∨ p.1 ∈ range (Rat.cast : ℚ → ℝ)}

instance : PathConnectedSpace C := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  refine ⟨(0,0), Or.inl rfl, ?_⟩
  rintro ⟨x,y⟩ h
  apply JoinedIn.trans (y := (x,0))
  · apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,_,_,_,rfl⟩
    left
    simp
  · apply JoinedIn.of_segment_subset
    rintro _ ⟨a,b,_,_,hab,rfl⟩
    change y = 0 ∨ x ∈ range (Rat.cast : ℚ → ℝ) at h
    rcases h with rfl | hx
    · left
      simp
    · right
      simpa [← add_mul, hab] using hx

def q (n : ℕ) : ℝ := ((Denumerable.eqv ℚ).symm n : ℚ)
def tip (n : ℕ) : C :=
  ⟨(1 / ((n : ℝ) + 1),1), Or.inr ⟨1 / ((n : ℚ) + 1), by simp⟩⟩
def z : C := ⟨(0,1), Or.inr ⟨0, by simp⟩⟩

open Classical in
def f (x : ℝ) : C := if h : ∃ n, q n = x then tip h.choose else z

lemma fq (n : ℕ) : f (q n) = tip n := by
  have hi : Function.Injective q :=
    Rat.cast_injective.comp (Denumerable.eqv ℚ).symm.injective
  have h : ∃ m, q m = q n := ⟨n,rfl⟩
  simp [f, h, hi h.choose_spec]

lemma small : Tendsto tip atTop (𝓝 z) := by
  apply tendsto_subtype_rng.mpr
  exact tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds

lemma ban : Banach 1 f := by
  intro s hs
  have hg : IsGδ (f ⁻¹' s)ᶜ := by
    by_cases hz : z ∈ s
    · obtain ⟨N,hN⟩ := eventually_atTop.1 (small.eventually (hs.mem_nhds hz))
      apply Set.Finite.isClosed _ |>.isGδ
      apply ((finite_lt_nat N).image q).subset
      intro x hx
      change f x ∉ s at hx
      by_cases he : ∃ n, q n = x
      · obtain ⟨n,rfl⟩ := he
        rw [fq] at hx
        exact ⟨n,lt_of_not_ge (fun hn => hx (hN n hn)),rfl⟩
      · exact (hx (by simpa [f,he] using hz)).elim
    · apply Set.Countable.isGδ_compl
      apply (countable_range q).mono
      intro x hx
      by_contra hn
      exact hz (by simpa [mem_preimage, f, show ¬ ∃ n, q n = x from hn] using hx)
  obtain ⟨u,hu,he⟩ := hg.eq_iInter_nat
  have e : f ⁻¹' s = ⋃ n, (u n)ᶜ := by rw [← compl_iInter, ← he, compl_compl]
  rw [e]
  exact .union (by simp) _ (fun _ => 1) (by simp)
    (fun n => .base (by simpa using hu n))
end Comb68586

namespace Comb68586

lemma contZero {g : ℝ → C} (h : Baire ℝ C 0 g) : Continuous g := by
  cases h with
  | base hg => exact hg
  | lim _ _ hb _ _ => exact (not_lt_of_ge zero_le (hb 0)).elim

lemma impossible (g : ℕ → ℝ → C) (hc : ∀ n, Continuous (g n))
    (ht : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : False := by
  let E (N : ℕ) := ⋂ n ≥ N, {x : ℝ | (1:ℝ)/2 ≤ (g n x).val.2}
  have closed : ∀ N, IsClosed (E N) := fun N =>
    isClosed_iInter fun n => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hc n).subtype_val.snd
  have cover : ⋃ N, E N = univ := by
    apply eq_univ_of_forall
    intro x
    have h : (1:ℝ)/2 < (f x).val.2 := by
      unfold f
      split <;> norm_num [tip,z]
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (((continuous_snd.comp continuous_subtype_val).continuousAt.tendsto.comp
        (ht x)).eventually (le_mem_nhds h))
    exact mem_iUnion.mpr ⟨N, mem_iInter₂.mpr hN⟩
  obtain ⟨N,hN⟩ := nonempty_interior_of_iUnion_of_closed closed cover
  obtain ⟨a,b,hab,hi⟩ := isOpen_interior.exists_Ioo_subset hN
  obtain ⟨r,hr,hr'⟩ := exists_rat_btwn hab
  obtain ⟨t,htirr,h1,h2⟩ := exists_irrational_btwn hab
  let k := Denumerable.eqv ℚ r
  have hk : q k ∈ Ioo a b := by simpa [q,k] using (show (r:ℝ) ∈ Ioo a b from ⟨hr,hr'⟩)
  have hz : f t = z := by
    have hn : ¬ ∃ n, q n = t := fun ⟨n,hn⟩ => htirr ⟨_,hn⟩
    simp [f,hn]
  let p : C → ℝ := fun v => v.val.1
  have cp : Continuous p := continuous_subtype_val.fst
  have hlt : p (f t) < p (f (q k)) := by
    rw [hz,fq]
    change 0 < 1 / ((k:ℝ) + 1)
    positivity
  obtain ⟨d,hd,hd'⟩ := exists_between hlt
  have ev : ∀ᶠ n in atTop, p (g n t) < p (g n (q k)) := by
    filter_upwards [(cp.continuousAt.tendsto.comp (ht t)).eventually (gt_mem_nhds hd),
      (cp.continuousAt.tendsto.comp (ht (q k))).eventually (lt_mem_nhds hd')]
      with n hn hm using lt_trans hn hm
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop N).and ev).exists
  obtain ⟨w,hw,hw1,hw2⟩ := exists_irrational_btwn hn'
  have hconn := (isPreconnected_Ioo : IsPreconnected (Ioo a b)).image (p ∘ g n) (cp.comp (hc n)).continuousOn
  obtain ⟨x,hx,hxe⟩ := hconn.ordConnected.out
    (mem_image_of_mem _ (show t ∈ Ioo a b from ⟨h1,h2⟩))
    (mem_image_of_mem _ hk) (show w ∈ Icc _ _ from ⟨hw1.le,hw2.le⟩)
  have hh : (1:ℝ)/2 ≤ (g n x).val.2 :=
    mem_iInter₂.mp (show x ∈ E N from interior_subset (hi hx)) n hn
  apply hw
  rw [← hxe]
  exact (show (g n x).val.2 = 0 ∨ (g n x).val.1 ∈ range (Rat.cast : ℚ → ℝ) from (g n x).property).resolve_left (by linarith)

lemma noBaire : ¬ Baire ℝ C 1 f := by
  intro h
  generalize he : (1 : Ordinal.{0}) = a at h
  cases h with
  | base _ => simp at he
  | lim g b hb hg ht =>
    apply impossible g _ ht
    intro n
    have hn := hg n
    rw [Order.lt_one_iff.mp (he.symm ▸ hb n : b n < 1)] at hn
    exact contZero hn

end Comb68586

open Comb68586 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_68586_c2.main) := by
  intro h
  exact noBaire ((h ℝ C 1 (by simp) f).mpr ban)
