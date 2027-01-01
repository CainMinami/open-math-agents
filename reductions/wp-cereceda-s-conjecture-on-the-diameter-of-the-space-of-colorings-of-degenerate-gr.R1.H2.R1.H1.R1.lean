import OMAReductions.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1

-- Credit: @djinyus
-- Source: https://arxiv.org/abs/1903.05619 (color elimination and independent sets)
/-
Separate the task of reaching a four-coloring from connecting two such endpoints.
A greedy independent set reduces the degeneracy by one. Paint this set with
the unused color, lift a four-color walk on its complement, then undo the
painting. The overhead besides the two eliminations is at most 2n.
-/

namespace OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1_H1_R1

open OMA.S_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr

/-- One-sided elimination, with no prescribed endpoint. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsDegenerate G 3 →
    ∀ a : G.Coloring (Fin 5), ∃ b : G.Coloring (Fin 5),
      (∀ v, b v ≠ 4) ∧ (recoloringGraph G 5).edist a b ≤ (A * n ^ 2 : ℕ)

/-- The lower degeneracy case, applied only to the complement. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsDegenerate G 2 →
    ∀ a b : G.Coloring (Fin 4),
      (recoloringGraph G 4).edist a b ≤ (B * (Fintype.card V) ^ 2 : ℕ)

variable {V : Type} {G : SimpleGraph V}

private theorem peel [Fintype V] (hg : IsDegenerate G 3) (S : Finset V) :
    ∃ I : Finset V, I ⊆ S ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      ∀ T : Finset V, T ⊆ S → (∀ t ∈ T, t ∉ I) → T.Nonempty →
        ∃ v ∈ T, ((T : Set V) ∩ G.neighborSet v).ncard ≤ 2 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · obtain ⟨v,hv,hd⟩ := hg S h
      obtain ⟨I,hi,ind,good⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
      by_cases hit : ∃ w ∈ I, G.Adj v w
      · refine ⟨I, hi.trans (Finset.erase_subset _ _), ind, ?_⟩
        intro T sub away ne
        by_cases ht : v ∈ T
        · obtain ⟨w,hw,hadj⟩ := hit
          have lt : ((T : Set V) ∩ G.neighborSet v) ⊂ (S : Set V) ∩ G.neighborSet v := by
            refine ⟨fun x hx => ⟨sub hx.1, hx.2⟩, fun back => ?_⟩
            exact away w (back ⟨(Finset.mem_erase.mp (hi hw)).2, hadj⟩).1 hw
          have := Set.ncard_lt_ncard lt
          exact ⟨v,ht,by omega⟩
        · exact good T (fun x hx => Finset.mem_erase.mpr
            ⟨fun e => ht (e ▸ hx),sub hx⟩) away ne
      · refine ⟨insert v I, Finset.insert_subset_iff.mpr
          ⟨hv, hi.trans (Finset.erase_subset _ _)⟩, ?_, ?_⟩
        · intro x hx y hy adj
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact adj.ne rfl
          · exact hit ⟨_,hy,adj⟩
          · exact hit ⟨_,hx',adj.symm⟩
          · exact ind _ hx' _ hy adj
        · intro T sub away ne
          exact good T (fun x hx => Finset.mem_erase.mpr
            ⟨fun e => away x hx (Finset.mem_insert.mpr (.inl e)),sub hx⟩)
            (fun t ht hi' => away t ht (Finset.mem_insert_of_mem hi')) ne
    · exact ⟨∅, Finset.empty_subset _, by simp, fun T sub _ ne => (h (ne.mono sub)).elim⟩

private theorem drop_one [Fintype V] (hg : IsDegenerate G 3) :
    ∃ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      IsDegenerate (G.comap (Subtype.val : {x // x ∉ I} → V)) 2 := by
  classical
  obtain ⟨I,_,hi,good⟩ := peel hg Finset.univ
  refine ⟨I,hi,?_⟩
  intro S hs
  let f : {x // x ∉ I} → V := Subtype.val
  obtain ⟨v,hv,hd⟩ := good (S.image f) (Finset.subset_univ _) (by
    intro x hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hx
    exact w.property) (hs.image f)
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  refine ⟨w, hw, ?_⟩
  rw [← Set.ncard_image_of_injective _ (show Function.Injective f from Subtype.val_injective)]
  refine le_trans (Set.ncard_le_ncard ?_) hd
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨Finset.mem_image_of_mem f hx.1,hx.2⟩

private theorem join_bound {X : Type} {R : SimpleGraph X} {x y z : X} {s t : ℕ}
    (h : R.edist x y ≤ (s : ℕ∞)) (k : R.edist y z ≤ (t : ℕ∞)) :
    R.edist x z ≤ ((s + t : ℕ) : ℕ∞) := by
  rw [Nat.cast_add]
  exact SimpleGraph.edist_triangle.trans (add_le_add h k)

private theorem paint (I : Finset V) (a b : G.Coloring (Fin 5))
    (avoid : ∀ x, a x ≠ 4) (onI : ∀ x ∈ I, b x = 4) (offI : ∀ x ∉ I, b x = a x) :
    (recoloringGraph G 5).edist a b ≤ (I.card : ℕ∞) := by
  classical
  induction I using Finset.induction_on generalizing b with
  | empty =>
    have : b = a := RelHom.ext (fun x => offI x (by simp))
    subst b
    simp
  | @insert v I hv ih =>
    have ok : ∀ w, G.Adj v w → a v ≠ b w := by
      intro w hw
      by_cases h : w ∈ insert v I
      · rw [onI w h]
        exact avoid v
      · rw [offI w h]
        exact a.valid hw
    let c : G.Coloring (Fin 5) := SimpleGraph.Coloring.mk
      (fun x => if x = v then a v else b x) (by
        intro x y h
        by_cases hx : x = v
        · subst x
          rw [if_pos rfl, if_neg h.ne.symm]
          exact ok y h
        · rw [if_neg hx]
          by_cases hy : y = v
          · subst y
            rw [if_pos rfl]
            exact (ok x h.symm).symm
          · rw [if_neg hy]
            exact b.valid h)
    have hc (x) : c x = if x = v then a v else b x := rfl
    have ne : c v ≠ b v := by
      rw [hc, if_pos rfl, onI v (Finset.mem_insert_self _ _)]
      exact avoid v
    have step : (recoloringGraph G 5).Adj c b :=
      ⟨fun h => ne (congrArg (fun d => d v) h),
       Or.inl ⟨v,ne,fun w hw => (hc w).trans (if_neg hw)⟩⟩
    have tail := ih c (by
      intro x hx
      rw [hc, if_neg (show x ≠ v from fun h => hv (h ▸ hx))]
      exact onI x (Finset.mem_insert_of_mem hx)) (by
      intro x hx
      rw [hc]
      split
      · subst x
        rfl
      · exact offI x (by simp [*]))
    rw [Finset.card_insert_of_notMem hv]
    exact join_bound tail (by rw [Nat.cast_one, SimpleGraph.edist_eq_one_iff_adj.mpr step])

private theorem bridge (I : Finset V) (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (a b : G.Coloring (Fin 5)) (ha : ∀ x, a x ≠ 4) (hb : ∀ x, b x ≠ 4)
    (L : ℕ)
    (bound : ∀ c d : (G.comap (Subtype.val : {x // x ∉ I} → V)).Coloring (Fin 4),
      (recoloringGraph (G.comap Subtype.val) 4).edist c d ≤ (L : ℕ∞)) :
    (recoloringGraph G 5).edist a b ≤ ((I.card + L + I.card : ℕ) : ℕ∞) := by
  classical
  let W := {x // x ∉ I}
  let F := G.comap (Subtype.val : W → V)
  let extend : F.Coloring (Fin 4) → G.Coloring (Fin 5) := fun c =>
    SimpleGraph.Coloring.mk (fun v => if h : v ∈ I then 4 else (c ⟨v,h⟩).castSucc) (by
      intro x y adj
      by_cases hx : x ∈ I
      · rw [dif_pos hx, dif_neg (show y ∉ I from fun hy => hi x hx y hy adj)]
        exact (Fin.castSucc_ne_last _).symm
      · rw [dif_neg hx]
        by_cases hy : y ∈ I
        · rw [dif_pos hy]
          exact Fin.castSucc_ne_last _
        · rw [dif_neg hy]
          exact fun e => c.valid (show F.Adj ⟨x,hx⟩ ⟨y,hy⟩ from adj) (Fin.castSucc_injective 4 e))
  have inI (c) (x) (hx : x ∈ I) : extend c x = 4 := dif_pos hx
  have outI (c) (x) (hx : x ∉ I) : extend c x = (c ⟨x,hx⟩).castSucc := dif_neg hx
  have step (c d : F.Coloring (Fin 4)) (v : W) (h : c v ≠ d v)
      (k : ∀ w ≠ v, c w = d w) : (recoloringGraph G 5).Adj (extend c) (extend d) := by
    have ne : extend c v.val ≠ extend d v.val := by
      rw [outI c _ v.property, outI d _ v.property]
      exact fun e => h (Fin.castSucc_injective 4 e)
    refine ⟨fun e => ne (congrArg (fun f => f v.val) e), Or.inl ⟨v.val,ne,?_⟩⟩
    intro w hw
    by_cases hwi : w ∈ I
    · rw [inI c _ hwi, inI d _ hwi]
    · rw [outI c _ hwi, outI d _ hwi, k ⟨w,hwi⟩ (fun e => hw (congrArg Subtype.val e))]
  let f : recoloringGraph F 4 →g recoloringGraph G 5 := {
    toFun := extend
    map_rel' := by
      intro c d h
      rcases h.2 with ⟨v,h,k⟩ | ⟨v,h,k⟩
      · exact step c d v h k
      · exact (step d c v h k).symm }
  have park (x : G.Coloring (Fin 5)) (hx : ∀ v, x v ≠ 4) :
      ∃ c : F.Coloring (Fin 4), (recoloringGraph G 5).edist x (f c) ≤ (I.card : ℕ∞) := by
    let c : F.Coloring (Fin 4) := SimpleGraph.Coloring.mk
      (fun w : W => ⟨(x w.val).val, by
        have h : (x w.val).val ≠ 4 := fun e => hx w.val (Fin.ext e)
        omega⟩)
      (fun {u v} huv e => x.valid huv (Fin.ext (congrArg (@Fin.val 4) e)))
    refine ⟨c,paint I x (extend c) hx (inI c) ?_⟩
    intro v hv
    rw [outI c _ hv]
    exact Fin.ext rfl
  obtain ⟨c,hc⟩ := park a ha
  obtain ⟨d,hd⟩ := park b hb
  have middle : (recoloringGraph G 5).edist (f c) (f d) ≤ (L : ℕ∞) := by
    refine le_trans ?_ (bound c d)
    apply le_iInf
    intro p
    simpa only [SimpleGraph.Walk.length_map] using (p.map f).edist_le
  rw [SimpleGraph.edist_comm] at hd
  exact join_bound (join_bound hc middle) hd

theorem main : H1 → H2 → OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1.H1 := by
  classical
  rintro ⟨A,elim⟩ ⟨B,lower⟩
  refine ⟨A + (1 + B + 1) + A,by omega,?_⟩
  intro n G _ hg a b _
  obtain ⟨u,hu,au⟩ := elim n G hg a
  obtain ⟨v,hv,bv⟩ := elim n G hg b
  obtain ⟨I,hi,deg⟩ := drop_one hg
  let W := {x : Fin n // x ∉ I}
  have hw : Fintype.card W ≤ n := (Fintype.card_subtype_le _).trans (by simp)
  have size : I.card ≤ n ^ 2 := by
    rw [sq]
    exact (I.card_le_univ.trans (by simp : Fintype.card (Fin n) ≤ n)).trans (Nat.le_mul_self _)
  have mid := bridge I hi u v hu hv (B * n ^ 2) (fun c d =>
    (lower W _ deg c d).trans (Nat.cast_le.mpr
      (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hw 2))))
  rw [SimpleGraph.edist_comm] at bv
  refine (join_bound (join_bound au mid) bv).trans (Nat.cast_le.mpr ?_)
  simp only [Nat.add_mul, one_mul]
  omega

end OMA.R_wp_cereceda_s_conjecture_on_the_diameter_of_the_space_of_colorings_of_degenerate_gr_R1_H2_R1_H1_R1
